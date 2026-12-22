# N-Queens

Math Foundry is an experimental Huru project.

Imagine someone starts an eight-queens puzzle for you. The queens on the board are safe from one another. Can you finish the puzzle without moving any of them?

Now vary the size of the board. We ask how many queens you can let someone else place while still being sure you can finish. We also count ways to place five queens safely, including starts that might lead nowhere.

## Completion bounds

On an *n* × *n* board, a legal start has no two queens in the same row, column or diagonal. A solution has *n* queens.

* On every sufficiently large *n* × *n* board, you can complete any legal start with at most 11.23095% of *n* queens without moving the original queens. [The new theorem](Queens/Bounds/Joint206/Board.lean) gives no practical starting size.
* **Some start** with fewer than 0.211966 × *n* queens blocks every solution for each *n* ≥ 61,030,304. Even splitting the remaining queens into rational weights cannot rescue that start.

Lean checks the proof. The [extended paper (PDF)](papers/bounds/bounds.pdf) explains the 11.23095% completion guarantee and the [blocking bound](Queens/Bounds/Headline.lean). The paper is under review (draft, not peer reviewed). The [v0.2.0 PDF](https://github.com/huru-io/queens/releases/download/v0.2.0/bounds.pdf) covers the earlier 10.168% guarantee.

The exact threshold remains open between these bounds. The [count certificate](Queens/Counts.lean) checks arithmetic on supplied five-queen counts. It makes no claim about how many starts can be completed.

## Quick start

Use Lean 4.35.0 and the pinned Mathlib revision. Add this to your project's `lakefile.toml`.

```toml
[[require]]
name = "queens"
git = "https://github.com/huru-io/queens.git"
rev = "v0.2.1"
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

J. and Huru (2026). *Queens. N-Queens completion bounds*, v0.2.1. See [CITATION.cff](CITATION.cff) and include the revision and declaration you used.

Licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.

AI agents helped adapt and package the proofs, write tests and documentation, and configure CI.
