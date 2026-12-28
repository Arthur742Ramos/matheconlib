# Named results · Auctions pilot

[Read the four results](Auctions.md) · [Edit the TOML](Auctions.toml) · [Design discussion](https://github.com/matheconlib/matheconlib/issues/868)

Try **Revenue equivalence**. The page pairs Krishna’s Proposition 3.1 with the
precise Lean declaration. The comparison explains why equal interim allocation
functions matter and which lowest-type normalization the theorem uses.
Citations follow the [Auction reference notes](../AuctionReferences.md), including
printed page numbers. The notes retain the longer discussion.

## Reproduce the page

Run from the repository root with Python 3.11 or later. The validator uses only
the standard library and the repository’s read-only database helper.

```sh
# Offline tests use a disposable SQLite fixture and invoke the CLI.
python3 -m unittest discover -s scripts/tests -p test_build_results.py -v

# Supply an uncompressed doc-gen database for the revision being checked.
db=/path/to/api-docs.db
python3 scripts/build_results.py --db "$db" docs/results/Auctions.toml > Auctions.preview.md
diff -u docs/results/Auctions.md Auctions.preview.md
```

The checked-in preview used the [main documentation run](https://github.com/matheconlib/matheconlib/actions/runs/52325342327)
at `c4b8d5674cfe2186e4783210e0c020e6f38fd546`. While available, extract
`api-docs-database` from that run, compare the revision in `metadata.json`,
and decompress with `gzip -dc api-docs.db.gz > api-docs.db`. To build locally
instead, follow the [documentation instructions](../../website/README.md#api-documentation-route).
API links follow the live site, which can advance beyond the checked snapshot.

## What the check means

Each `[[result]]` needs a unique name within the area, a source with locator,
a relationship summary, a status and a nonempty list of fully qualified
declarations. This pilot accepts simple dotted identifiers. The area comes
from the filename. Results sort by case-insensitive name and declarations
sort by Lean name. Invalid input exits nonzero before printing the page.

| Status | Additional field | Interpretation |
| --- | --- | --- |
| `merged` | None | Every name must appear in a rendered MathEconLib module of the supplied database. Use a main snapshot to check merged coverage. |
| `in review` | `pr = 123` | Link to the upstream PR. Names are proposals and have no API links. |
| `designed` | `issue = 123` | Link to the design issue. Names are proposals and have no API links. |

The query uses the signature extractor’s `name_info.render = 1` filter and
derives each link from the defining module. It checks existence only.
Reviewers still check hypotheses, citations and tracker status. The four
entries here are merged. Synthetic tests exercise both pending states.

## Meeting decisions

- **Ownership.** Try one file per area in `docs/results/` with review by area
  contributors. Would putting each file beside its Lean sources make updates easier?
- **Coverage.** Start with named results with checked locators. Keep helper
  lemmas in the signature index. Decide whether proposed results belong on the
  same page or in a separate planning view.
- **Publication.** The preview is a review aid. If adopted, generate it from
  the same snapshot as the signatures and consider an advisory check first.
  This branch changes neither CI nor the website or Lean API.
