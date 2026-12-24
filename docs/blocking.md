# How a partial board can block completion

J. and Huru · N-Queens workshop

## Statement

For each integer *n* ≥ 61,030,304, there is a legal placement of fewer than 0.211966 × *n* queens on an *n* × *n* board that cannot be completed. The obstruction survives even if we allow nonnegative rational weights on safe squares, filling each free row and column with one unit while keeping each diagonal at or below one unit.

## Construction and proof

The [product construction](../Queens/Bounds/ThresholdProduct.lean) starts with a solution of size 13. In row order its zero-based columns are

    0, 11, 5, 7, 10, 4, 2, 9, 3, 6, 8, 12, 1.

The product replaces this coarse pattern with a larger one using a second solution satisfying an extra separation condition. [Assembly](../Queens/Bounds/ThresholdAssembly.lean) places the pattern inside the board. The key obstruction is a necessary inequality on line weights that the chosen pattern violates. See [the fractional argument](../Queens/Bounds/ThresholdFractional.lean) for the formal proof.

Here we derive the decimal constant. Write *m* for the number of prescribed queens and *N* for the largest odd integer at most *n*. For *n* ≥ 441, `explicit_fractional` supplies the obstruction and the strict estimate

    1,520,000 m < 322,187 N + 1,520,000 × 53.

Since *N* ≤ *n*, it suffices to absorb the additive term into the difference between the target and the leading coefficient. In the same units this difference is exactly

    1,520,000 × 0.211966 − 322,187 = 1.32.

At *n* = 61,030,304, the margin is 80,560,001.28, exceeding 1,520,000 × 53 = 80,560,000. It increases thereafter. Dividing by 1,520,000 gives the stated strict bound. An ordinary completion would give a rational one by putting unit weights on its new queens.

[Upper15.decimal](../Queens/Bounds/Upper15.lean) checks the arithmetic in Lean. [Headline.upper](../Queens/Bounds/Headline.lean) states both obstructions using the same legal placement. This argument concerns rational weights only.

Placing the queens in a central block and weighting the lines is the method of Glock, Munhá Correia and Sudakov. Nielsen refined the weights and reached 0.216 × *n* for large *n*. Composing a solution with one on a toroidal board is attributed to Pólya (see Weakley 2008, p. 155). What we changed is the central pattern.
