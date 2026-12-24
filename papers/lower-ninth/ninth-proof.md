# How one ninth became inclusive

[Exact theorem](../../Queens/Bounds/Join168/Ninth.lean) · [Strict improvement](../../Queens/Bounds/Join168/Strict.lean) · [Later harmonic improvement](fourier-proof.md)

For all sufficiently large n, take **any** k nonattacking queens on the ordinary n × n square with 9k ≤ n. We can complete this placement. The key difference between this and a theorem for each fixed rate below one ninth is uniformity. A cutoff that depends on the distance from one ninth could run away as the side grows. Here a single cutoff covers equality too.

### 1. Build some room for rounding

Write m = n − k. We want to distribute unit weight along each unused row and column, using only squares safe from the clues. Each ordinary diagonal should carry at most 1 − σ and each square at most U/m for fixed positive σ and U. The [ordinary rounding theorem](../../Queens/Bounds/Audit159/Ordinary.lean) then gives whole queens for large sides. Its degree condition follows because in a free row or column the k fixed queens can exclude at most 2k of the m choices.

Temporarily calculate modulo N = n + h. Choose padding with n/10000000 ≤ h ≤ n/5000000 and no prime factor of N at most 20. The interval eventually contains a number congruent to 1 modulo the product of those primes. Keep m free rows and m free columns. Keep m + h labels of each diagonal type, excluding occupied residues. This is possible even if some clues share a residue. Every physical diagonal belongs to one residue, so the modular restriction safely bounds each physical load. We only assign mass inside the original square.

### 2. The losses have to fit together

Use one unknown per retained line. Let A be the line by cell incidence matrix times its transpose, with 1 subtracted across every pair of distinct line families. Two different families meet at most once on this odd torus, so the off-diagonal entries are nonpositive. Let M be the sum of the squares of an arbitrary line vector x. The [accounting identity and inequality](../../Queens/Bounds/Links168/Payment.lean) give

    xᵀAx ≥ (n − 9k − 5h) M + sum of twelve nonnegative link energies.

At equality 9k = n the first term alone is negative. Dropping the energies would lose the theorem. Each link measures disagreement between values on two families, extended by zero at removed labels. An almost invariant vector would also have to agree with its many forced zeros. The quantitative [shift estimate](../../Queens/Bounds/Endpoint168/Link.lean) bounds each energy from below by k²/(12800 N) times its pair's squared mass when k/N ≥ 1/10. The [pair masses](../../Queens/Bounds/Links168/Twelve.lean) add to 6M. The gain therefore pays for the padding even at equality,

    xᵀAx ≥ (3N/640000 − 5h) M ≥ (59/16000000) n M.

When k/N < 1/10 the first term alone is at least (N/10 − 6h) M. Neither case needs division by M.

### 3. Convert agreement into actual queens

This positive lower bound makes A invertible. Solve Ay = 1. If the negative part z of y is nonzero, the sign of the off-diagonal entries gives zᵀA(y+z) ≤ 0, contradicting zᵀAy ≥ 0 and zᵀAz > 0. Thus y is nonnegative. This is a proposition of Stieltjes (1887, Section 1, p. 385) on symmetric positive definite matrices with no positive entry off the diagonal, and the argument is essentially his. The [inverse estimate](../../Queens/Bounds/Inverse168/Peak.lean) also gives yᵢ ≤ 5000002/n.

Add the four line values at each retained cell and normalize as in the [plan proof](../../Queens/Bounds/Real168/Plan.lean). The margins are one on free coordinates. The extra diagonal labels supply uniform slack σ = 1/20000000 and we may take U = 5000002. Rounding on the physical board and restoring the clues yields the required ordinary solution. The auxiliary torus disappears.

A finer split at k/N = 111/1000 already preserves a positive reserve through **11.11112%**. [Later calculations](../../Queens/Bounds/Joint206/Board.lean) strengthen the energy estimate further. This is a proof map for the Lean sources, with no numerical starting side or executable time bound. A later proof uses nine times a frequency ([Ninth204.expansion](../../Queens/Bounds/Ninth204/Final.lean)); this is a separate choice, not the one-ninth of the theorem above.
