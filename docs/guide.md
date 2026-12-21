# Guide to the Lean proofs

Rows and columns start at zero. In [Placement](../Queens/Placement.lean), the list `[1, 3, 0, 2]` puts the first queen in column 1 of row 0. Read down the rows. Each column occurs once. The row plus column values are 1, 4, 2, 5 and the differences are −1, −2, 2, 1. Neither list repeats a value, so no diagonal contains two queens.

For partial boards, use the declarations in [Headline](../Queens/Bounds/Headline.lean). After `import Queens`, run these commands.

```lean
#check Queens.Headline.lower
#check Queens.Headline.upper
#print axioms Queens.Headline.bounds
```

* `lower` takes legal clues and proves existence of a completion beyond an unspecified cutoff. Multiplying by 100,000 expresses the inclusive bound exactly.
* `upper` produces clues that block ordinary and rational fractional completion. Multiplying by 1,000,000 preserves the strict inequality.
* `bounds` combines the ordinary conclusions only.

[Smoke tests](../Tests/Smoke.lean) exercise valid and invalid placements. The [axiom audit](../Tests/Axioms.lean) checks transitive dependencies of the headline results, four-queen example and [count certificate](../Queens/Counts.lean). It permits only `propext`, `Classical.choice` and `Quot.sound`. Review the statements too. An axiom audit cannot tell you whether the formal question matches your own.
