# What do the counts count?

Place five queens on a 25 × 25 board so that none attack. The [table](../Queens/Counts.lean) lists 190,849,299,076 such starts. A start counts even if you never place another queen. Swapping two identical queens changes nothing.

Now turn the board upside down. Usually you see a different arrangement. Sometimes you see exactly the same one. That is why counting shapes up to rotations and reflections takes more care than dividing by eight.

For side 25 the supplied counts include 26,116 starts unchanged by a half turn and 132 unchanged by a quarter turn in either direction. A reflection would pair attacking queens or put all five along its axis. Averaging the fixed counts across the eight symmetries gives

    (190849299076 + 26116 + 2 × 132) / 8 = 23856165682

Lean checks this arithmetic for sides 25 through 28 and sums the four board counts to 1,648,766,872,888. A [Python check](../Tests/counts.py) independently computes the board counts from the generating function for [OEIS A108792](https://oeis.org/A108792). The [rotation checker](rotations.md) recomputes the rotation inputs separately. None of these checks establishes how many starts extend to full solutions.
