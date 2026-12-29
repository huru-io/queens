# From 10.168% to 11.23095%

Someone places a few queens on a huge board, none attacking another. How many can they place while you are still sure to finish? An earlier Lean proof guaranteed 10.168% of the board's side length. The current one guarantees **11.23095%**.

Picture a board with a million rows. The guarantee would grow from 101,680 starting queens to 112,309. We can't promise that a million rows is enough, because both theorems hold only for "sufficiently large" boards and neither proof gives a practical size.

## The shared idea

Neither proof places the missing queens directly. Both spread weight over safe squares. The earlier table proof gets close to one unit per free row and column. In the later proofs each free row and column gets exactly one unit. Fix a starting fraction below one fifth. On sufficiently large boards, rounding works if every diagonal stays a fixed amount below one and each square gets at most a fixed constant divided by the number of free rows. The later proofs all use [this rounding theorem](../Queens/Bounds/Audit159/Ordinary.lean). The improvement comes from choosing better weights.

This plan follows Glock, Munhá Correia and Sudakov, who used it to prove that *n*/60 queens can always be completed on sufficiently large boards. They in turn built on earlier work on rainbow subgraphs.

## Where the gain came from

| Guarantee | What changed | Lean theorem |
|---|---|---|
| 10.168% | One fixed table of weights, repaired around each start | [Headline.lower](../Queens/Bounds/Headline.lean) |
| 11.111…% (one ninth) | Weights calculated from the start itself | [Join168.ninth](../Queens/Bounds/Join168/Ninth.lean) |
| 11.21368% | Limits on how blocked lines can line up with waves | [Signal175.ordinary](../Queens/Bounds/Signal175/Final.lean) |
| 11.23029% | A limit on the combined strength of all strong waves | [Dense204.ordinary](../Queens/Bounds/Dense204/Board.lean) |
| 11.23095% | A tighter total, and a limit on each wave paired with its double | [Joint206.board](../Queens/Bounds/Joint206/Board.lean) |

The table skips some smaller steps. Reaching one ninth accounts for about 89% of the whole gain.

**One table for every start.** The earlier proof stretches a 64 × 64 table over the free rows and columns. Glock, Munhá Correia and Sudakov also began with a stretched table, of size 3 × 3. Our earlier proof then moves the weight that landed on attacked squares. The [paper](../papers/bounds/bounds.tex) explains, in an argument not checked in Lean, why square tables used this way cannot get past about 10.175%. Going further needed another method.

**Weights that react to the start.** The next proof gives each usable row, column and diagonal its own number. A square's weight comes from adding the numbers of its four lines. Solving a system of linear equations balances the totals. To make the counting regular, the proof works on a slightly larger board whose edges wrap around, then uses only squares of the original.

The equations have a suitable solution if a certain quantity stays positive. For *k* starting queens on a board of side *n*, simple counting keeps it positive while 9*k* is safely below *n*. At exactly one ninth, that count alone is no longer enough. The [one-ninth proof](../papers/lower-ninth/ninth-proof.md) recovers what is missing from terms the count leaves out. These measure how much the numbers on different kinds of lines disagree.

**Making disagreement count.** To go beyond one ninth, the proof splits the line numbers into waves, as you might split a sound into pure tones. A wave adds little disagreement only where the blocked lines line up with it. They cannot line up strongly with too many waves at once, so some disagreement always remains. The [notes on frequencies](../papers/lower-ninth/fourier-proof.md) prove a rate of 11.21553% this way. Later Lean files sharpen the limits to reach 11.23095%.

## What remains open

The [v0.2.3 PDF](https://github.com/huru-io/queens/releases/download/v0.2.3/bounds.pdf) explains the 11.23095% guarantee. It is a draft, not peer reviewed. The [v0.2.0 PDF](https://github.com/huru-io/queens/releases/download/v0.2.0/bounds.pdf) covers the earlier 10.168% guarantee. That paper overstates what Lean checks. The step from real to rational weights is proved by hand.

For every side of at least 61,030,304, [some start](blocking.md) with fewer than 21.1966% of *n* queens cannot be finished. We do not know whether the largest guaranteed fraction converges as the board grows, or what its limit would be.
