"""Validate one area of named results and emit Markdown on stdout (Python 3.11+)."""

import argparse
from contextlib import closing
from pathlib import Path
import sqlite3
import sys
import tomllib
from urllib.parse import quote

from build_docs import open_readonly

REPO = "https://github.com/matheconlib/matheconlib"
FIELDS = {"name", "source", "relationship", "status", "declarations"}
TRACKERS = {"merged": None, "in review": "pr", "designed": "issue"}


def label(value):
    return isinstance(value, str) and bool(value.strip()) and value == value.strip() and "\n" not in value


def validate(item):
    if not isinstance(item, dict):
        raise ValueError("expected a [[result]] table")
    for field in sorted(FIELDS - {"declarations"}):
        if not label(item.get(field)):
            raise ValueError(f"{field} must be a nonempty single line")
    status = item["status"]
    if status not in TRACKERS:
        raise ValueError(f"unknown status {status!r}")
    tracker = TRACKERS[status]
    if tracker and (type(item.get(tracker)) is not int or item[tracker] <= 0):
        raise ValueError(f"{status} requires a positive {tracker} number")
    extra = item.keys() - FIELDS - ({tracker} if tracker else set())
    if extra:
        raise ValueError(f"unexpected fields {sorted(extra)}")
    names = item.get("declarations")
    if not isinstance(names, list) or not names or not all(
        label(n) and n.startswith("MathEconLib.") and all(p.isidentifier() for p in n.split("."))
        for n in names
    ):
        raise ValueError("declarations must list fully qualified MathEconLib names")
    if len(set(names)) != len(names):
        raise ValueError("duplicate declaration")


def render(data, db, area):
    entries = data.get("result")
    if set(data) != {"result"} or not isinstance(entries, list) or not entries:
        raise ValueError("expected one or more [[result]] tables")
    # Same public surface as extract_signatures.py, restricted to library modules.
    modules = dict(db.execute(
        "SELECT name, module_name FROM name_info WHERE render = 1 "
        "AND (module_name = 'MathEconLib' OR module_name GLOB 'MathEconLib.*')"
    ))
    seen = set()
    sections = []
    for index, entry in enumerate(entries, 1):
        try:
            validate(entry)
            name = entry["name"]
            if name.casefold() in seen:
                raise ValueError(f"duplicate result {name}")
            seen.add(name.casefold())
            status = entry["status"]
            tracker = TRACKERS[status]
            if tracker:
                number = entry[tracker]
                path = "pull" if tracker == "pr" else "issues"
                status += f" [#{number}]({REPO}/{path}/{number})"
            links = []
            for decl in sorted(entry["declarations"]):
                if tracker:
                    links.append(f"`{decl}` (proposed)")
                else:
                    if decl not in modules:
                        raise ValueError(f"missing public declaration {decl}")
                    module = modules[decl].replace(".", "/")
                    url = f"https://mathecon.dev/docs/{quote(module)}.html#{quote(decl)}"
                    links.append(f"[`{decl}`]({url})")
            sections.append((name.casefold(), [
                f"### {name}", "", f"**{status[0].upper() + status[1:]}** · {entry['source']}", "",
                entry["relationship"], "", *[f"- {link}" for link in links], "",
            ]))
        except ValueError as exc:
            raise ValueError(f"result {index}: {exc}") from exc
    lines = ["# Named results", "", f"## {area}", "",
             "Follow the declaration links for exact hypotheses. Proposed names are unverified.", ""]
    for _, section in sorted(sections):
        lines.extend(section)
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", required=True, type=Path)
    parser.add_argument("area", type=Path, help="one area TOML file")
    args = parser.parse_args()
    try:
        with args.area.open("rb") as stream, closing(open_readonly(args.db)) as db:
            output = render(tomllib.load(stream), db, args.area.stem)
    except (OSError, ValueError, sqlite3.Error) as exc:
        parser.exit(1, f"{args.area}: {exc}\n")
    sys.stdout.write(output)


if __name__ == "__main__":
    main()
