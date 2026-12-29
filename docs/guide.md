# Guide to the Lean proofs

Rows and columns start at zero. In [Placement](../Queens/Placement.lean), the list `[1, 3, 0, 2]` puts the first queen in column 1 of row 0. Read down the rows. Each column occurs once. The row plus column values are 1, 4, 2, 5 and the differences are −1, −2, 2, 1. Neither list repeats a value, so no diagonal contains two queens.

On every sufficiently large board of side *n*, [`Queens.Joint206.board`](../Queens/Bounds/Joint206/Board.lean) guarantees completion of any legal start with at most 11.23095% of *n* queens. [Headline](../Queens/Bounds/Headline.lean) holds an earlier guarantee of 10.168% and the upper bound. The [paper](https://github.com/huru-io/queens/releases/download/v0.2.2/bounds.pdf) is a draft and has not been peer reviewed. After `import Queens`, run these commands.

```lean
#check Queens.Joint206.board
#check Queens.Headline.lower
#check Queens.Headline.upper
#print axioms Queens.Joint206.board
#print axioms Queens.Headline.bounds
```

* `Queens.Joint206.board` takes a legal set of at most 11.23095% of n queens and proves that a full board contains it, beyond an unspecified cutoff.
* `lower` is the earlier 10.168% guarantee. It takes legal clues and proves existence of a completion beyond an unspecified cutoff. Multiplying by 100,000 expresses the inclusive bound exactly.
* For each *n* ≥ 61,030,304, `upper` gives a legal start with fewer than 21.1966% of *n* queens that blocks both ordinary completion and fractional completion with rational weights. For *k* starting queens, Lean writes the strict bound as 1,000,000 × *k* < 211,966 × *n*.
* `bounds` combines the ordinary conclusions only.

[Smoke tests](../Tests/Smoke.lean) exercise valid and invalid placements. The [axiom audit](../Tests/Axioms.lean) checks transitive dependencies of the headline results, eleven helper theorems, the four-queen example and the [count certificate](../Queens/Counts.lean). It permits only `propext`, `Classical.choice` and `Quot.sound`. Review the statements too. An axiom audit cannot tell you whether the formal question matches your own.
