# Reviewer router pilot

Status: **pilot, read-only, not deployed.** It is not wired into CI and has no
workflow, token, or schedule. Its output is advisory. It does not request
reviewers and does not evaluate any approval policy. The two-approval
recommendation in #570 is out of scope here: this tool neither applies nor
enforces it.

`scripts/reviewer_router.py` is a Python standard-library CLI. For one PR it
reports:

1. **Lanes** engaged by the change, each backed by changed-file and
   declaration evidence:
   - `econ-math-semantics`: added, changed, or removed `theorem`/`lemma`
     statements; definitional core (`def`, `structure`, `class`, `inductive`,
     `abbrev`); docstrings in `MathEconLib/`; binder-like lines inside a
     theorem's hunk (labelled heuristic); witnesses in `MathEconLibExamples/`.
   - `lean-api-design`: public definitions, `instance`s, `import` direction
     (including `public`/`meta import`), `@[simp]`/`attribute`/`export`/
     `@[deprecated]`/`@[expose]`/`public section`, removed or renamed names,
     module renames, pins in `MathEconLibTest/` and `ApiStability.lean`, and
     `lakefile`/`lean-toolchain`.
   - Proof-body-only edits carry no lane, because CI checks proofs
     (REVIEWING.md step 6). Docs, website, and scripts carry no lane either.
2. **Ignored generated churn**: `lake-manifest.json`, and the root umbrella
   files (`MathEconLib.lean`, `MathEconLibTest.lean`, `MathEconLibExamples.lean`)
   when only their import lines change.
3. **Human coverage, kept separate from pending requests.** Coverage counts
   only an approval or change request on the current head commit. An approval
   on an older commit is listed as stale and does not count. Comment-only
   reviews are listed but do not count. Requested users and teams are listed
   separately as pending. Bots (`type: Bot` or `[bot]` logins) and the PR
   author are excluded everywhere.
4. **At most one complementary candidate per lane without attributable
   coverage.** Candidates come from commit authors on the lane's changed files
   before the PR was created. When a file has no path history (a new file, or
   one renamed or squashed), the tool falls back to its parent directory,
   marked with a trailing `/`. Every candidate comes with commit links. The
   tool excludes the author, bots, everyone who already reviewed, pending
   requestees, and anyone already shortlisted for the other lane. It
   **abstains** when no account has at least 2 attributed commits, when the
   top accounts tie, or when history cannot be read.

Recent public activity is not availability or proof of expertise. A candidate
is a pointer to evidence for a maintainer to weigh. It is not a
recommendation to request anyone.

## Usage

```sh
python3 scripts/reviewer_router.py 386                      # Markdown report
python3 scripts/reviewer_router.py 386 --format json
python3 scripts/reviewer_router.py 386 --record out.json    # save API responses
python3 scripts/reviewer_router.py 386 --replay out.json    # rerun offline
python3 scripts/tests/test_reviewer_router.py               # offline tests
```

Exit codes: `0` for a report (abstentions included), `2` for a usage error,
`3` when the PR itself could not be read (access blocker).

## Safety properties

- Every request is `gh api --method GET` against an allowlist of PR, PR
  files, PR reviews, and commits endpoints. Any other path is refused before
  `gh` runs. The tool has no write path.
- PR titles and bodies are never read. File names, patches, and declaration
  names are untrusted data: they are made printable, stripped of backticks,
  and truncated. Patch text is only matched with regular expressions.
- It never checks out, builds, or runs PR code, and it uses no LLM.

## Limitations

- Classification works on lines in the diff. A hypothesis changed on a
  continuation line is caught only by the binder heuristic, and only when the
  hunk header names the declaration. Multi-line docstrings are detected by
  their opening `/--` only.
- GitHub omits patches for large or binary files. Such files are listed as
  unclassified.
- History is capped at 6 paths per lane and 30 commits per path. Commits
  whose email is not linked to an account are counted as unattributed and
  dropped. Path history does not follow renames, which is why the directory
  fallback exists.
- Lane attribution of a reviewer is a proxy: a reviewer covers a lane if they
  appear in that lane's path history. Both lanes often share paths, so the
  history mostly separates them through the complementary-candidate rule,
  not through distinct expertise.
- A merged PR is judged against its current review state and its final head
  commit.

## Owner approvals needed before any deployment

1. Agreement from maintainers that advisory routing output is wanted at all,
   and where it may appear (local CLI only, a PR comment, or a check summary).
2. For any automation: a workflow change, which needs CI and branch-protection
   owner review, and a token with the narrowest read scope. Any posting
   permission needs separate approval.
3. Confirmation that naming individuals from public commit history is
   acceptable to the people named, with an opt-out list.
4. A decision kept separate from this tool on the #570 approval policy. The
   router must not count toward or gate merges unless maintainers decide
   otherwise.
