# Can these queens stay?

Put a queen in the top left corner of a four-by-four board. In the second row, only columns three and four are safe, counting from the left.

Try column three. Every square in row three is now under attack. Try column four instead. Row three forces you into column two, leaving column three for the last queen. Those last two queens touch diagonally. Neither choice works.

Move the first queen one square to the right and start again. This time the columns **2, 4, 1, 3** give a solution. The same number of starting queens can lead to different answers.

On very large boards we can ask for a guarantee that works wherever the first queens go, provided they are safe. The [current theorem](../Queens/Bounds/Joint206/Board.lean) guarantees completion through 11.23095% of the board's side length for all sufficiently large boards. The proof leaves the cutoff unspecified. An [earlier proof](../Queens/Bounds/Headline.lean) reached 10.168%, and [a short history](completion-history.md) explains what changed. The [blocking construction](blocking.md) shows where a guarantee can fail. The gap between the two is still open.
