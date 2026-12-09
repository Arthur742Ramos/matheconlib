#!/usr/bin/env python3
"""Read-only reviewer router pilot for MathEconLib pull requests.

Given a PR number, this script reads public GitHub data with GET-only
``gh api`` calls and reports:

* which review lanes the change engages, with changed-file and declaration
  evidence: ``econ-math-semantics`` (statements, definitions, docstrings,
  witnesses) versus ``lean-api-design`` (instances, imports, attributes,
  renames, pins, build files);
* which files were ignored as generated-only churn;
* human review coverage on the current head, kept separate from pending
  review requests (bots and the PR author are excluded);
* at most one complementary candidate per lane that has no attributable
  current-head coverage, each with linked public commit history, or an
  explicit abstention when the evidence is insufficient.

It is advisory only. It never requests reviewers, posts comments, changes
labels, or evaluates or enforces an approval policy. Recent public activity is
neither availability nor proof of expertise. PR titles and bodies are never
read; patches, file names, and declaration names are treated as untrusted
data, and no PR code is checked out or executed. No language model is used.

Usage:
  python3 scripts/reviewer_router.py 386 [--repo matheconlib/matheconlib]
      [--format md|json] [--record FILE | --replay FILE]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import urllib.parse
from typing import Any, Callable

DEFAULT_REPO = "matheconlib/matheconlib"
SEMANTICS = "econ-math-semantics"
API = "lean-api-design"
LANES = (SEMANTICS, API)

MAX_PAGES_FILES = 30  # GitHub lists at most 3000 files per PR.
MAX_PAGES_REVIEWS = 10
MAX_HISTORY_FILES = 6  # per lane, to bound API calls
HISTORY_PER_PAGE = 30
MIN_CANDIDATE_COMMITS = 2
MAX_LINKS = 3

DISCLAIMER = (
    "Advisory only: no reviewers were requested and no approval policy was "
    "evaluated or enforced. Public commit activity is not availability or "
    "proof of expertise."
)

EXIT_OK = 0
EXIT_USAGE = 2
EXIT_BLOCKED = 3


# --------------------------------------------------------------------------
# GET-only API access


class ApiError(Exception):
    """A GitHub read failed or was refused."""


_SEG = r"[A-Za-z0-9_.-]+"
_ALLOWED_PATH = re.compile(
    rf"^repos/{_SEG}/{_SEG}/(?:pulls/[1-9][0-9]*(?:/files|/reviews)?|commits)"
    r"(?:\?[A-Za-z0-9_.~%=&-]*)?$"
)


def check_path(path: str) -> str:
    """Allow only the read endpoints this tool needs."""
    if not isinstance(path, str) or not _ALLOWED_PATH.match(path):
        raise ApiError(f"refused non-allowlisted API path: {path!r}")
    return path


class GhApi:
    """Calls ``gh api --method GET`` for allowlisted paths; nothing else."""

    def __init__(self, runner: Callable[..., Any] = subprocess.run):
        self._runner = runner

    @staticmethod
    def argv(path: str) -> list[str]:
        return ["gh", "api", "--method", "GET", check_path(path)]

    def get(self, path: str) -> Any:
        argv = self.argv(path)
        proc = self._runner(argv, capture_output=True, text=True, timeout=120, check=False)
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip().splitlines()
            raise ApiError(f"GET {path} failed: {detail[0][:300] if detail else 'no output'}")
        try:
            return json.loads(proc.stdout)
        except json.JSONDecodeError as err:
            raise ApiError(f"GET {path} returned non-JSON output") from err


class ReplayApi:
    """Serves recorded responses keyed by API path (offline runs and tests)."""

    def __init__(self, responses: dict[str, Any]):
        self._responses = responses

    def get(self, path: str) -> Any:
        check_path(path)
        if path not in self._responses:
            raise ApiError(f"GET {path}: not in replay data")
        value = self._responses[path]
        if isinstance(value, dict) and "__error__" in value:
            raise ApiError(f"GET {path} failed: {value['__error__']}")
        return value


class RecordingApi:
    """Wraps another client and keeps every successful response."""

    def __init__(self, inner: Any):
        self._inner = inner
        self.responses: dict[str, Any] = {}

    def get(self, path: str) -> Any:
        try:
            value = self._inner.get(path)
        except ApiError as err:
            self.responses[path] = {"__error__": str(err)}
            raise
        self.responses[path] = value
        return value


def get_paged(api: Any, path: str, max_pages: int) -> list[Any]:
    items: list[Any] = []
    for page in range(1, max_pages + 1):
        batch = api.get(f"{path}?per_page=100&page={page}")
        if not isinstance(batch, list):
            raise ApiError(f"GET {path}: expected a list")
        items.extend(batch)
        if len(batch) < 100:
            break
    return items


# --------------------------------------------------------------------------
# Untrusted text handling


def clean(text: Any, limit: int = 120) -> str:
    """Make untrusted text printable, single-line, backtick-free, bounded."""
    s = "".join(ch if ch.isprintable() else "?" for ch in str(text))
    s = s.replace("`", "'")
    return s if len(s) <= limit else s[: limit - 1] + "…"


def login_of(user: Any) -> str | None:
    if not isinstance(user, dict):
        return None
    login = user.get("login")
    return login if isinstance(login, str) and re.fullmatch(r"[A-Za-z0-9-]+(\[bot\])?", login) else None


def is_bot(user: Any) -> bool:
    login = login_of(user)
    return login is None or user.get("type") == "Bot" or login.endswith("[bot]")


# --------------------------------------------------------------------------
# Change classification

GENERATED_EXACT = {"lake-manifest.json"}
UMBRELLA_ROOTS = {"MathEconLib.lean", "MathEconLibTest.lean", "MathEconLibExamples.lean"}
BUILD_FILES = {"lakefile.toml", "lakefile.lean", "lean-toolchain"}

_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|public|meta|noncomputable|partial|unsafe|nonrec|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|instance|opaque|axiom)\b"
    r"\s*(?P<name>[^\s:({\[]*)"
)
_IMPORT = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s")
_HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@ ?(?P<ctx>.*)$")
_BINDER = re.compile(r"^\s*(?:[({\[⦃]\s*[^\s:]+[^:]*:|:\s*\S|→|∀|∃)")

SEMANTIC_KINDS = {"theorem", "lemma"}
BOTH_KINDS = {"def", "abbrev", "structure", "class", "class inductive", "inductive", "opaque", "axiom"}


def changed_lines(patch: str) -> list[tuple[str, str, str]]:
    """Return (sign, text, hunk context) for each added or removed line."""
    out: list[tuple[str, str, str]] = []
    ctx = ""
    for raw in patch.splitlines():
        m = _HUNK.match(raw)
        if m:
            ctx = m.group("ctx")
            continue
        if raw[:1] in "+-":
            out.append((raw[0], raw[1:], ctx))
    return out


def area(path: str) -> str:
    if path.startswith("MathEconLib/ForMathlib/"):
        return "formathlib"
    if path.startswith("MathEconLibTest/") or path == "ApiStability.lean":
        return "pins"
    if path.startswith("MathEconLibExamples/"):
        return "examples"
    if path.startswith("MathEconLib/"):
        return "core"
    return "other"


def is_generated(f: dict[str, Any]) -> str | None:
    name = f.get("filename", "")
    if name in GENERATED_EXACT:
        return "lockfile managed by lake"
    if name in UMBRELLA_ROOTS and isinstance(f.get("patch"), str):
        lines = [t.strip() for _, t, _ in changed_lines(f["patch"])]
        if all(t == "" or _IMPORT.match(t) for t in lines):
            return "import list regenerated by scripts/update-imports.sh"
    return None


def classify_file(f: dict[str, Any]) -> tuple[list[dict[str, str]], str | None]:
    """Return (evidence items, note) for one changed file."""
    name = str(f.get("filename", ""))
    shown = clean(name)
    status = f.get("status")
    ev: list[dict[str, str]] = []

    def add(lane: str, kind: str, detail: str) -> None:
        ev.append({"lane": lane, "file": shown, "kind": kind, "detail": detail})

    if status == "renamed":
        add(API, "module-rename", f"renamed from {clean(f.get('previous_filename', '?'))}")
    if name in BUILD_FILES:
        add(API, "build-config", "Lean build or toolchain configuration changed")
        return ev, None
    if not name.endswith(".lean"):
        if name.endswith(".md") or name.startswith("docs/") or name.startswith("website/"):
            return ev, "prose or website only: no declaration evidence"
        return ev, "not Lean source: outside both lanes"
    patch = f.get("patch")
    if not isinstance(patch, str):
        if ev:
            return ev, "patch unavailable from the API; only the rename is visible"
        return ev, "patch unavailable from the API (binary or too large): not classified"

    where = area(name)
    added: dict[str, str] = {}
    removed: dict[str, str] = {}
    seen: set[tuple[str, str, str]] = set()

    def once(lane: str, kind: str, detail: str) -> None:
        key = (lane, kind, detail)
        if key not in seen:
            seen.add(key)
            add(lane, kind, detail)

    for sign, text, ctx in changed_lines(patch):
        s = text.strip()
        m = _DECL.match(s)
        if m:
            kind = " ".join(m.group("kind").split())
            decl = clean(m.group("name") or "(anonymous)", 80)
            private = "private" in m.group("mods")
            (added if sign == "+" else removed)[decl] = kind
            verb = "added/changed" if sign == "+" else "removed/changed"
            label = f"{kind} {decl} {verb}"
            if where == "pins":
                once(API, "pin", f"API pin {label}")
            elif where == "examples":
                once(SEMANTICS, "witness", f"example {label}")
            elif kind == "instance":
                once(API, "instance", label)
            elif kind in SEMANTIC_KINDS:
                once(SEMANTICS, "statement", label)
            elif kind in BOTH_KINDS:
                once(SEMANTICS, "definition", label)
                if not private:
                    once(API, "public-definition", label)
            continue
        if _IMPORT.match(s):
            once(API, "import", f"{'adds' if sign == '+' else 'drops'} {clean(s, 80)}")
        elif (
            s.startswith(("export ", "attribute ", "@[deprecated", "@[expose]", "public section"))
            or (s.startswith("@[") and "simp" in s)
        ):
            once(API, "attribute-or-export", clean(s, 80))
        elif s.startswith("/--") and where in ("core", "formathlib"):
            hint = _DECL.match(ctx.strip())
            near = f" near {clean(hint.group('name'), 60)}" if hint else ""
            once(SEMANTICS, "docstring", f"docstring edited{near}")
        elif _BINDER.match(text) and where in ("core", "formathlib"):
            hint = _DECL.match(ctx.strip())
            if hint and " ".join(hint.group("kind").split()) in SEMANTIC_KINDS | BOTH_KINDS:
                once(
                    SEMANTICS,
                    "signature-heuristic",
                    f"binder-like line in hunk of {clean(hint.group('name'), 60)} (heuristic)",
                )
    for decl in sorted(set(removed) - set(added)):
        if where != "pins":
            add(API, "removed-name", f"{removed[decl]} {decl} removed or renamed")
    note = None if ev else "proof-body or comment edits only: no statement or API evidence"
    return ev, note


# --------------------------------------------------------------------------
# Review coverage

DECISIVE = {"APPROVED", "CHANGES_REQUESTED", "DISMISSED"}


def review_state(pr: dict[str, Any], reviews: list[dict[str, Any]]) -> dict[str, Any]:
    author = login_of(pr.get("user"))
    head = (pr.get("head") or {}).get("sha")
    latest: dict[str, dict[str, Any]] = {}
    commented: set[str] = set()
    excluded: set[str] = set()
    ordered = sorted(
        (r for r in reviews if isinstance(r, dict)),
        key=lambda r: (str(r.get("submitted_at") or ""), r.get("id") or 0),
    )
    for r in ordered:
        user = r.get("user")
        login = login_of(user)
        if is_bot(user) or login == author:
            if login:
                excluded.add(login)
            continue
        state = r.get("state")
        if state in DECISIVE:
            latest[login] = r
        elif state == "COMMENTED":
            commented.add(login)
    out: dict[str, Any] = {
        "current_approvals": [],
        "stale_approvals": [],
        "changes_requested": [],
        "commented_only": sorted(commented - set(latest)),
        "excluded_bots_or_author": sorted(excluded),
    }
    for login in sorted(latest):
        r = latest[login]
        item = {"login": login, "commit": str(r.get("commit_id") or "")[:12], "url": r.get("html_url")}
        if r.get("state") == "APPROVED":
            out["current_approvals" if r.get("commit_id") == head else "stale_approvals"].append(item)
        elif r.get("state") == "CHANGES_REQUESTED":
            item["on_head"] = r.get("commit_id") == head
            out["changes_requested"].append(item)
    pending = []
    for u in pr.get("requested_reviewers") or []:
        login = login_of(u)
        if login and not is_bot(u) and login != author:
            pending.append(login)
    out["pending_users"] = sorted(set(pending))
    out["pending_teams"] = sorted(
        {clean(t.get("slug"), 60) for t in pr.get("requested_teams") or [] if isinstance(t, dict)}
    )
    out["covering"] = sorted(
        {a["login"] for a in out["current_approvals"]}
        | {c["login"] for c in out["changes_requested"] if c["on_head"]}
    )
    return out


# --------------------------------------------------------------------------
# Historical evidence and candidates


def lane_history(
    api: Any, repo: str, files: list[str], until: str | None
) -> tuple[dict[str, dict[str, Any]], list[str], int]:
    """Collect commit authors per login for the given files, before ``until``."""
    by_login: dict[str, dict[str, Any]] = {}
    errors: list[str] = []
    seen_sha: set[str] = set()
    unattributed = 0
    queried: set[str] = set()

    def fetch(path: str) -> list[Any] | None:
        queried.add(path)
        q = {"path": path, "per_page": str(HISTORY_PER_PAGE)}
        if until:
            q["until"] = until
        api_path = f"repos/{repo}/commits?" + urllib.parse.urlencode(q, quote_via=urllib.parse.quote, safe="")
        try:
            commits = api.get(api_path)
        except ApiError as err:
            errors.append(clean(str(err), 200))
            return None
        return commits if isinstance(commits, list) else []

    for path in files:
        scope = path
        commits = fetch(path)
        if commits == [] and "/" in path:
            # New files, and files whose path history does not survive a rename
            # or squash, have no file history: fall back to the parent directory.
            scope = path.rsplit("/", 1)[0] + "/"
            commits = fetch(scope[:-1]) if scope[:-1] not in queried else None
        for c in commits or []:
            sha = c.get("sha")
            author = c.get("author")
            login = login_of(author)
            if not login:
                unattributed += 1
                continue
            entry = by_login.setdefault(login, {"bot": is_bot(author), "files": set(), "shas": [], "links": []})
            entry["files"].add(scope)
            if sha in seen_sha:
                continue
            seen_sha.add(sha)
            entry["shas"].append(sha)
            if len(entry["links"]) < MAX_LINKS and c.get("html_url"):
                entry["links"].append(c["html_url"])
    return by_login, errors, unattributed


def pick_candidate(
    history: dict[str, dict[str, Any]], exclude: set[str]
) -> tuple[dict[str, Any] | None, str | None]:
    pool = [
        (len(h["files"]), len(h["shas"]), login, h)
        for login, h in history.items()
        if not h["bot"] and login not in exclude and len(h["shas"]) >= MIN_CANDIDATE_COMMITS
    ]
    if not pool:
        return None, (
            f"no eligible account with at least {MIN_CANDIDATE_COMMITS} attributed commits on this "
            "lane's changed files (after excluding bots, the author, reviewers, and pending requests)"
        )
    pool.sort(key=lambda t: (-t[0], -t[1], t[2]))
    if len(pool) > 1 and pool[0][:2] == pool[1][:2]:
        return None, "top accounts are tied on files and commits; evidence does not separate them"
    files, commits, login, h = pool[0]
    return {
        "login": login,
        "paths_touched": files,
        "paths": sorted(clean(x) for x in h["files"]),
        "commits": commits,
        "evidence": h["links"],
    }, None


# --------------------------------------------------------------------------
# Report


def route(api: Any, repo: str, number: int) -> dict[str, Any]:
    pr = api.get(f"repos/{repo}/pulls/{number}")
    files = get_paged(api, f"repos/{repo}/pulls/{number}/files", MAX_PAGES_FILES)
    reviews = get_paged(api, f"repos/{repo}/pulls/{number}/reviews", MAX_PAGES_REVIEWS)
    author = login_of(pr.get("user"))
    report: dict[str, Any] = {
        "repo": repo,
        "pr": number,
        "url": pr.get("html_url"),
        "state": "merged" if pr.get("merged_at") else pr.get("state"),
        "draft": bool(pr.get("draft")),
        "author": author,
        "head": str((pr.get("head") or {}).get("sha") or "")[:12],
        "changed_files": len(files),
        "ignored_generated": [],
        "unrouted_files": [],
        "lanes": {},
        "coverage": review_state(pr, reviews),
        "disclaimer": DISCLAIMER,
    }
    if pr.get("changed_files") and pr["changed_files"] > len(files):
        report["unrouted_files"].append(
            {"file": "(listing truncated)", "note": f"API listed {len(files)} of {pr['changed_files']} files"}
        )
    lane_ev: dict[str, list[dict[str, str]]] = {lane: [] for lane in LANES}
    lane_paths: dict[str, dict[str, int]] = {lane: {} for lane in LANES}
    for f in files:
        reason = is_generated(f)
        if reason:
            report["ignored_generated"].append({"file": clean(f.get("filename")), "reason": reason})
            continue
        ev, note = classify_file(f)
        if note:
            report["unrouted_files"].append({"file": clean(f.get("filename")), "note": note})
        for item in ev:
            lane_ev[item["lane"]].append(item)
            raw = str(f.get("filename"))
            lane_paths[item["lane"]][raw] = lane_paths[item["lane"]].get(raw, 0) + 1

    cov = report["coverage"]
    reviewers = (
        set(cov["covering"])
        | {a["login"] for a in cov["stale_approvals"]}
        | {c["login"] for c in cov["changes_requested"]}
        | set(cov["commented_only"])
    )
    exclude = reviewers | set(cov["pending_users"]) | ({author} if author else set())
    shortlisted: set[str] = set()
    active = [lane for lane in LANES if lane_ev[lane]]
    if not active:
        report["abstain"] = "no statement, definition, or API evidence in non-generated changes"
    for lane in active:
        ranked = sorted(lane_paths[lane], key=lambda p: (-lane_paths[lane][p], p))
        hist_files = ranked[:MAX_HISTORY_FILES]
        history, errors, unattributed = lane_history(api, repo, hist_files, pr.get("created_at"))
        covered_by = sorted(login for login in cov["covering"] if login in history)
        entry: dict[str, Any] = {
            "evidence": lane_ev[lane],
            "history_files": [clean(p) for p in hist_files],
            "history_until": pr.get("created_at"),
            "history_errors": errors,
            "unattributed_commits": unattributed,
        }
        if covered_by:
            entry["status"] = "covered"
            entry["covered_by"] = covered_by
        else:
            entry["status"] = "uncovered" if not cov["covering"] else "reviewed, lane not attributable"
            if errors and not history:
                entry["candidate"] = None
                entry["abstain"] = "history unavailable: " + errors[0]
            else:
                cand, why = pick_candidate(history, exclude | shortlisted)
                entry["candidate"] = cand
                if cand:
                    shortlisted.add(cand["login"])
                else:
                    entry["abstain"] = why
        report["lanes"][lane] = entry
    return report


def render_md(r: dict[str, Any]) -> str:
    out = [f"## Reviewer routing for {r['repo']}#{r['pr']}", ""]
    out.append(
        f"State: {r['state']}{' (draft)' if r['draft'] else ''}; author `{r['author']}`; "
        f"head `{r['head']}`; {r['changed_files']} changed files."
    )
    out.append("")
    cov = r["coverage"]

    def names(items: list[Any]) -> str:
        if not items:
            return "none"
        return ", ".join(
            f"`{i['login']}` (at `{i['commit']}`)" if isinstance(i, dict) else f"`{i}`" for i in items
        )

    out += [
        "### Human review coverage (current head)",
        f"- Approvals on head: {names(cov['current_approvals'])}",
        f"- Stale approvals (older commit, not counted): {names(cov['stale_approvals'])}",
        f"- Changes requested: {names(cov['changes_requested'])}",
        f"- Comment-only reviews: {names(cov['commented_only'])}",
        "",
        "### Pending review requests (not coverage)",
        f"- Users: {names(cov['pending_users'])}",
        f"- Teams: {names(cov['pending_teams'])}",
        "",
    ]
    if cov["excluded_bots_or_author"]:
        out += [f"Excluded reviews from bots or the author: {names(cov['excluded_bots_or_author'])}", ""]
    out.append("### Lanes")
    if r.get("abstain"):
        out.append(f"Abstain: {r['abstain']}.")
    for lane, e in r["lanes"].items():
        out.append(f"#### {lane}: {e['status']}")
        for item in e["evidence"][:12]:
            out.append(f"- `{item['file']}`: {item['kind']}: `{item['detail']}`")
        if len(e["evidence"]) > 12:
            out.append(f"- ... {len(e['evidence']) - 12} more evidence items (see --format json)")
        if e.get("covered_by"):
            out.append(f"- Covered by: {names(e['covered_by'])}")
        cand = e.get("candidate")
        if cand:
            links = ", ".join(cand["evidence"])
            out.append(
                f"- Candidate: `{cand['login']}`: {cand['commits']} commits before {e['history_until']} "
                f"on {', '.join(cand['paths'])} (a trailing / marks directory fallback): {links}"
            )
        elif e.get("abstain"):
            out.append(f"- Candidate: abstain ({e['abstain']})")
        for err in e["history_errors"]:
            out.append(f"- History read error: {err}")
        out.append("")
    if r["ignored_generated"]:
        out.append("### Ignored generated churn")
        out += [f"- `{i['file']}`: {i['reason']}" for i in r["ignored_generated"]]
        out.append("")
    if r["unrouted_files"]:
        out.append("### Files without lane evidence")
        out += [f"- `{i['file']}`: {i['note']}" for i in r["unrouted_files"][:20]]
        if len(r["unrouted_files"]) > 20:
            out.append(f"- ... {len(r['unrouted_files']) - 20} more")
        out.append("")
    out.append(f"_{r['disclaimer']}_")
    return "\n".join(out) + "\n"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("pr", type=int)
    p.add_argument("--repo", default=DEFAULT_REPO)
    p.add_argument("--format", choices=("md", "json"), default="md")
    src = p.add_mutually_exclusive_group()
    src.add_argument("--replay", help="read API responses from a recorded JSON file")
    src.add_argument("--record", help="save API responses to a JSON file for later replay")
    args = p.parse_args(argv)
    if args.pr < 1 or not re.fullmatch(rf"{_SEG}/{_SEG}", args.repo):
        p.error("invalid PR number or --repo")
    if args.replay:
        with open(args.replay, encoding="utf-8") as fh:
            api: Any = ReplayApi(json.load(fh))
    else:
        api = GhApi()
    recorder = RecordingApi(api) if args.record else None
    try:
        report = route(recorder or api, args.repo, args.pr)
    except ApiError as err:
        print(f"Blocked: could not read {args.repo}#{args.pr}: {clean(str(err), 400)}", file=sys.stderr)
        return EXIT_BLOCKED
    finally:
        if recorder:
            with open(args.record, "w", encoding="utf-8") as fh:
                json.dump(recorder.responses, fh, indent=1, sort_keys=True)
    sys.stdout.write(json.dumps(report, indent=2) + "\n" if args.format == "json" else render_md(report))
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
