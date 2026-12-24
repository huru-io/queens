# Which boards stay the same when turned?

Place five queens on a 5 × 5 board. Read the columns from top to bottom, starting at zero. This board gives `[1, 4, 2, 0, 3]`.

    . Q . . .
    . . . . Q
    . . Q . .
    Q . . . .
    . . . Q .

Give the middle square coordinates (0, 0), with rows increasing downwards. A clockwise quarter turn sends (r, c) to (c, −r). Follow the top queen through four turns.

    (−2, −1) → (−1, 2) → (2, 1) → (1, −2) → (−2, −1)

The four squares form one orbit. The middle queen stays put. Every row and column occurs once, and the sums and differences of the coordinates each run through −3, −1, 0, 1 and 3 in some order. So the board is legal and each turn leaves the same five squares occupied.

## Counting without trying every start

A half turn pairs each square with its opposite. Five is odd, so an unchanged five-set needs a square that stays put. Only the center can do that. On an even board there is no center square, ruling out both half turns and quarter turns since two quarter turns make a half turn.

On an odd board, put one queen in the center. Choose two different squares below it and add their opposites. Skip squares attacked by the center. Each half-turn invariant legal board appears exactly once because its two lower queens determine the rest. The [checker](../Tests/rotations.py) tests all rows, columns and diagonals for conflicts, then counts how often a quarter turn preserves the board. A turn in the reverse direction fixes exactly the same boards.

A reflection contributes zero. A queen off the mirror line would need a partner across it, and that pair attacks along a row, column or diagonal. If all five lay on the line, they would attack each other there.

## Why divide by eight?

Group boards that differ only by a rotation or reflection. If a group has k distinct boards, each board in it is fixed by 8/k symmetries. Indeed, the eight symmetries send it to each of the k boards equally often, since composing with a symmetry carrying one target to another pairs up the ways to reach them. So every group contributes eight to the sum of fixed counts. This way of counting is known as Burnside's lemma.

For side 25, the identity counts every legal start. Add the half turn, both quarter turns and the four reflections, then divide by eight.

    (190849299076 + 26116 + 2 × 132 + 4 × 0) / 8 = 23856165682

Run `python3 Tests/rotations.py` from the repository root. It compares the rotation counts for sides 25–28 with the [table](../Queens/Counts.lean) and checks its method against direct enumeration on sides 4–8. [The labelled totals](../Tests/counts.py) have a separate check. Lean verifies the arithmetic on supplied numbers. The enumeration and symmetry argument here are outside that proof. These counts say nothing about which starts can be completed.
