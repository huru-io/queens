# N-Queens

This repository contains Lean proofs about finishing an *n* × *n* chessboard puzzle. For all sufficiently large *n*, you can keep any nonattacking start of at most **11.23095% of *n* queens** and add more to reach *n* nonattacking queens. This is a modest improvement in the guaranteed number of pre-placed queens, not a breakthrough.

* [Current paper (PDF, v0.2.3)](https://github.com/huru-io/queens/releases/download/v0.2.3/bounds.pdf) covers 11.23095% and the blocking bound. The paper is a draft and has not been peer reviewed.
* [Earlier paper (PDF, v0.2.0)](https://github.com/huru-io/queens/releases/download/v0.2.0/bounds.pdf) gives the earlier 10.168% guarantee. That paper overstates what Lean checks. The step from real to rational weights is proved by hand.
* [English briefings](#english-briefings) include a [small puzzle](docs/completion.md) and [how the guarantee changed](docs/completion-history.md).

**Main theorem** [`Queens.Joint206.board`](Queens/Bounds/Joint206/Board.lean#L957-L961) gives no numerical starting size. [Run the checks](#run-the-checks-locally) or [cite Queens](#citation-and-license).

## Completion bounds

The guarantee improves on *n*/60 proved by Glock, Munhá Correia and Sudakov and *n*/52 reported in Eitelmann’s unpublished bachelor’s thesis. See the [paper’s comparison](papers/bounds/bounds.tex#L57). The threshold is not known even asymptotically; Glock, Munhá Correia and Sudakov posed this as an open problem.

On an *n* × *n* board, a legal start has no two queens in the same row, column or diagonal. A solution has *n* queens.

For every *n* ≥ 61,030,304, [some legal start](Queens/Bounds/Headline.lean#L45-L47) with fewer than 0.211966 × *n* queens blocks every solution. Even splitting the remaining queens into rational weights cannot rescue that start. Earlier blocking bounds, for large *n*, were 0.241 × *n* by Glock, Munhá Correia and Sudakov and 0.216 × *n* by Nielsen.

The [count certificate](Queens/Counts.lean) checks arithmetic on supplied five-queen counts. It makes no claim about how many starts can be completed.

Math Foundry is an experimental Huru project.

## Quick start

Use Lean 4.35.0 and the pinned Mathlib revision. Add this to your project's `lakefile.toml`.

```toml
[[require]]
name = "queens"
git = "https://github.com/huru-io/queens.git"
rev = "v0.2.3"
```

Run `lake update queens` and commit the resolved manifest. Try this in a Lean file with `lake env lean Example.lean`.

```lean
import Queens

example : Queens.validPlacement [1, 3, 0, 2] = true := Queens.fourQueens
#check Queens.Headline.bounds
#check Queens.Joint206.board
```

### Run the checks locally

With Git, elan and Python 3 installed, run the [CI checks](.github/workflows/ci.yml) from a clean checkout of the Queens repository.

```sh
python3 Tests/references.py
python3 Tests/audit.py
lean --version
lake exe cache get
lake build
python3 Tests/counts.py
python3 Tests/rotations.py
lake env lean -DwarningAsError=true Tests/Smoke.lean
lake env lean -DwarningAsError=true Tests/Axioms.lean
git diff --exit-code HEAD -- lean-toolchain lakefile.toml lake-manifest.json
```

## Repository map

* [Queens.lean](Queens.lean) imports the library. [Placement](Queens/Placement.lean) checks a full board given its columns in row order.
* [Bounds](Queens/Bounds) contains 237 proof modules. Start with [Headline](Queens/Bounds/Headline.lean).
* [Counts](Queens/Counts.lean) records five-queen populations. [Tests](Tests) contains examples, the axiom audit and an independent count check.

## Read more

### Docs

[Guide to the Lean proofs](docs/guide.md) explains the coordinates, theorem names and checks.

### Papers

[Reading the completion proofs](papers/README.md) links the extended paper, supporting arguments and reproducible arithmetic checks.

[How a partial board can block completion](docs/blocking.md) derives the decimal bound from a checked construction.

### English briefings

* [Can these queens stay?](docs/completion.md) walks through two starts on a tiny board.
* [From 10.168% to 11.23095%](docs/completion-history.md) explains how the completion guarantee improved.
* [What do the counts count?](docs/counts.md) explains why rotating a board matters.
* [Which boards stay the same when turned?](docs/rotations.md) works through a five-queen example and checks the rotation counts.

## Citation and license

J. and Huru (2026). *Queens. N-Queens completion bounds*, v0.2.3. See [CITATION.cff](CITATION.cff) and include the revision and declaration you used.

Licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.

AI agents helped adapt and package the proofs, write tests and documentation, and configure CI.
