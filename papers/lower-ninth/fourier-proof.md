# Why coupled frequencies improve the one-ninth guarantee

### 1 · The quantity to recover

**Theorem.** For every sufficiently large $n$, every legal set of $k\le\lfloor0.1121553n\rfloor$ clues on an ordinary square extends to a permutation preserving the clues with distinct integer sums and distinct integer differences. Legality requires distinct rows, columns and both diagonal labels. See [Tight177.ordinary](../../Queens/Bounds/Tight177/Final.lean). All theorem names below omit the namespace *Queens*. Decimals denote exact rationals. Ranks here start at one, in Lean at zero.

Use the padded board of the one-ninth proof. Choose $N=n+h$ odd with $n/10^7\le h\le n/5000000$ and least prime divisor $p>10000$ ([Reflect174.padding](../../Queens/Bounds/Reflect174/Pad.lean)). On $G=\mathbb Z/N$ write $\ell_i$ for the four labels $r,c,r+c,r-c$. Keep $n-k$ labels on each axis and $N-k$ on each diagonal family. For real functions $y_i$ supported on the retained labels put $m=\sum_{i,t}y_i(t)^2$, $T_i=\sum_t y_i(t)$. The earlier counting lemma [Links168.payment](../../Queens/Bounds/Links168/Payment.lean) gives

$$
 Q=\sum_{\text{cells with all labels kept}}\left(\sum_i y_i(\ell_i)\right)^2
 -2\sum_{i<j}T_iT_j
 \ \ge\ (n-9k-5h)m+C .
$$

For each unordered pair $i,j$ and each third family $b$, sum $(y_i(\ell_i)-y_j(\ell_j))^2$ over **all** cells of $G^2$ with $\ell_b$ deleted. These twelve sums form [Links168.charges](../../Queens/Bounds/Links168/Charges.lean), denoted by $C$. Keep just $k$ deleted labels $D_b$ per family, reusing them throughout. This decreases the sum weakly ([Board171.shared, compare](../../Queens/Bounds/Board171/Join.lean)).

Discarding $C$ costs nearly all the margin at one ninth. We recover $C\ge\beta k m$ in two regimes, both requiring $8k\le N$. The last two columns bound the second and fourth moments defined below.

| Regime and Lean result | Conditions | $\delta$ | $\beta$ | $B_2$ | $B_4$ |
|---|---|---:|---:|---:|---:|
| [I · Signal175.bound](../../Queens/Bounds/Signal175/Bound.lean) | $p>1000,\ k\ge .1111N$ | .315 | .08237 | 8.01 | 2.501 |
| [II · Tight177.bound](../../Queens/Bounds/Tight177/Final.lean) | $p>10000,\ 5000001k\ge560684N$ | .318 | .08384 | 7.917681 | 2.472564 |

<div style="break-before: page"></div>

### 2 · How a diagonal couples two frequencies

Write $\widehat f(a)=\sum_t f(t)e^{-2\pi iat/N}$, $X_i=|\widehat y_i|$, $\nu_b=|\widehat{1_{D_b}}|/k$ and $c_b=\min(1-\nu_b,\delta)$. A large $\nu_b(a)$ makes one comparison cheap. Our leverage comes from requiring many such comparisons simultaneously.

**One comparison.** After changing signs and rescaling labels by units, each sum compares $f(t)$ with $g(t+s)$ for deleted shifts $s$. Parseval and the triangle inequality bound its contribution at frequency $a$, after multiplication by $N/k$, below by

$$
 X^2+Y^2-2\nu XY
 \ \ge\ c(X^2+Y^2)+(1-\delta)(X-Y)^2 .
$$

Indeed the left side is $(1-\nu)(X^2+Y^2)+\nu(X-Y)^2$, and $X,Y\ge0$. Here the frequencies of the three factors follow the rescaling ([Edge176.energy, physical, payable](../../Queens/Bounds/Edge176/Fourier.lean)).

**Regrouping.** For example compare $r$ and $r+c$. Deleting $c$ compares $X_r(a)$ with $X_+(a)$. Deleting $r-c=2r-(r+c)$ compares $X_r(2a)$ with $X_+(a)$. Half the two squared differences pays at least $(X_r(a)-X_r(2a))^2/4$. Reindexing by doubling, the other half pays the corresponding diagonal difference. Each family occurs in two mixed pairs ([Edge176.pair, mixed](../../Queens/Bounds/Edge176/Regroup.lean)).

Let $i'$ be the other family of the same type (axis or diagonal), and $b$ range over the two opposite families. Set $\lambda_i=1/2$ in $G$ for axes and $2$ for diagonals. With $\gamma=(1-\delta)/2$ we obtain

$$
 d_i(a)=2c_{i'}(a)+\sum_b\big(c_b(a)+c_b(\lambda_i a)\big),
 \qquad
 E_i=\sum_{a\ne0}\left[d_i(a)X_i(a)^2+\gamma(X_i(a)-X_i(2a))^2\right].
$$

Thus $NC\ge k\sum_i E_i$ ([Edge176.total, of_lines](../../Queens/Bounds/Edge176/Total.lean)). We need $E_i\ge\beta N\sum_t y_i(t)^2$ for each family. The missing zero frequency will be recovered using $y_i=0$ on $D_i$.

**Coupling.** Fix $S=D_b$ and sort $\nu_b(a)$ decreasingly as $u_1,u_2,\dots$, one representative per nonzero pair $\{\pm a\}$. Phase-align characters $U,V$ of frequencies $a,b$ to have nonnegative averages on $S$. Average $|1-xU-y\overline V|^2\ge0$ for $x,y\ge0$ ([Signal175.signal](../../Queens/Bounds/Signal175/Linear.lean)). For positive $i,j$ with $i+j\le10$, take the first $i$ signed pairs together with zero and the first $j$ signed pairs together with zero. By the small-set Cauchy–Davenport bound their sumset has at least $2(i+j)+1$ elements. Thus some sum avoids zero and the first $i+j-1$ pairs. This yields ([Arc175.bridge](../../Queens/Bounds/Arc175/Rank.lean), [Signal175.actual](../../Queens/Bounds/Signal175/Actual.lean))

$$
 2xu_i+2yu_j\le1+x^2+y^2+2xyu_{i+j}.
$$

<div style="break-before: page"></div>

### 3 · Why the strongest frequencies cannot all be cheap

**Pair-sum count.** For $r(t)$ the number of ordered pairs in $S^2$ summing to $t$, Parseval on $1_S$ and its convolution gives ([Mask173.mass](../../Queens/Bounds/Mask173/Transform.lean), [Poll174.fourth](../../Queens/Bounds/Poll174/Identity.lean))

$$
 2\sum_j u_j^2=N/k-1\le B_2,\qquad
 1+2\sum_j u_j^4=N\sum_t r(t)^2/k^4.
$$

Put $H=N/p$. For $|A|+|B|\le N$ and $1\le l\le\min(|A|,|B|)$, [Poll174.clipped](../../Queens/Bounds/Poll174/Clipped.lean) gives
$\sum_t\min(l,r_{A,B}(t))\ge l(|A|+|B|-l)-H^2/4$. This is a variant of Pollard's theorem (1974, as quoted in Grynkiewicz and Wang, arXiv:2601.17922). Green and Ruzsa (2005) extended that theorem to finite abelian groups, and a bound with the same kind of loss is attributed to Hamidoune and Serra (Grynkiewicz and Wang, Theorem 1.6).

Indeed if $|B|\le H$, the sum is at least $l|A|$. Otherwise translate $B$ to overlap $A$ in $0<i<|B|$ elements. Without a partial overlap $A$ would be invariant under $B-B$, which generates $G$ since every proper subgroup has size at most $H$. Translating only reorders counts. The histogram splits into the counts for (union, intersection) and the two differences paired together. If $i\ge l$, induct on the smaller second set in the first pair. Otherwise take all $i(|A|+|B|-i)$ contributions there and induct on the differences with cap $l-i$. The error is incurred once.

Sum over $l=1,\dots,k-1$ for $A=B=S$, using $\sum_l\min(l,r)=kr-(r^2+r)/2$. Hence $6\sum_t r(t)^2\le4k^3+2k+3(k-1)H^2$ and $\sum_j u_j^4\le B_4$ ([Poll174.collision](../../Queens/Bounds/Poll174/Cap.lean), [Poll174.budget](../../Queens/Bounds/Poll174/Budget.lean), [Tight177.rounded](../../Queens/Bounds/Tight177/Budget.lean)).

**Prefix bounds.** Combine the preceding inequalities with $4t^3u\le u^4+3t^4$. The rational multipliers appear in [Signal175.prefix1–6](../../Queens/Bounds/Signal175/Prefixes.lean) and [Tight177.prefix1–6](../../Queens/Bounds/Tight177/Prefixes.lean). They give $\sum_{i\le j}(1-u_i)\ge s(j)$ with $s(0)=0$ and the following first six values.

| $j$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| I | .01915 | .0952 | .261 | .513 | .828 | 1.143 |
| II | .0195 | .097 | .2656 | .5209 | .8389 | 1.1569 |

Continue by increments $\delta$ using $3u\le2u^2+9/8$ and $B_2$. Clipping preserves the bound since the clipped suffix contributes $\delta$ per term. Sorting gives the same lower bound on any $j$ distinct pairs ([Signal175.clipped](../../Queens/Bounds/Signal175/Loss.lean), [Tight177.cost](../../Queens/Bounds/Tight177/Prices.lean)).

<div style="break-before: page"></div>

### 4 · Finite inequalities and return to the board

**Doubling.** For $1\le j\le4$ doubling sends some pair outside the list since $2^d\pm1$ are units for $1\le d\le9$. Transfer that occurrence to the original list, retaining multiplicities. Together the lists pay $J(j)=s(j-1)+s(j+1)$ or more. Otherwise use $J(j)=2s(j)$ ([Joint177.joint9](../../Queens/Bounds/Joint177/Joint.lean), [paid, paidHalf](../../Queens/Bounds/Joint177/Paired.lean)).

**Energy certificate.** Order pairs by decreasing $x_j=X_i(a_j)$. Summation by parts bounds the first term of $E_i/2$ below by $\sum_j L_jx_j^2$ with $L_j=\Delta(2s+2J)(j)$, using backward differences ([Signal175.payments](../../Queens/Bounds/Signal175/Combined.lean), [Tight177.payments](../../Queens/Bounds/Tight177/Prices.lean)). The doubling gradient dominates the squared differences on cycle $(1,2,4,6,8,10,9,7,5,3)$. Expand in adjacent gaps. Each initial cut through rank nine is crossed twice or more, each consecutive pair of cuts jointly at least once, since a permutation on which no orbit closes within nine steps must leave each such prefix in both directions, and a single intervening vertex cannot be the sole passage in both directions without closing a short orbit ([Orbit171.crossings](../../Queens/Bounds/Orbit171/Doubling.lean), [Fourier171.gradient](../../Queens/Bounds/Fourier171/Gaps.lean)).

The exact positive prices $P_j$ and scales $w_j$ in [Fourier171.Fifth](../../Queens/Bounds/Signal175/Price.lean) and [Fourier171.Sixth](../../Queens/Bounds/Tight177/Prices.lean) satisfy (*cap*, *row*, *tail*)

$$
 2\beta\sum_j P_j\nu_i(a_j)^2\le1,\qquad
 L_j+\gamma\sum_{l\sim j}(1-w_l/w_j)\ge\beta+1/P_j .
$$

The first uses $B_2$ and the first four prefix bounds. Indeed $u$ is weakly majorized through rank four by $1-\Delta s$, so its squared prefixes are also bounded after squaring that comparator. Prices decrease then stay constant. Summing the second against $x_j^2$ and completing squares on edges gives $E_i/2\ge\sum_j(\beta+1/P_j)x_j^2$. By [Mask173.ranked](../../Queens/Bounds/Mask173/Transform.lean), $X_i(0)\le2\sum_j\nu_i(a_j)x_j$. Weighted Cauchy and Parseval now give the required energy (*zero_mode*, *endpoint*).

**Transfer.** Below $.1111N$ use $C\ge0$, then I through $k/n=.1121368$, then II through $.1121553$. The second density condition follows from $k>.1121368n$ and the upper bound on $h$. In both dense regimes $(9-\beta)k+5h+59n/16000000\le n$. Thus $Q\ge59nm/16000000$ ([Signal175.coercive](../../Queens/Bounds/Signal175/Final.lean), [Tight177.coercive, above_plan](../../Queens/Bounds/Tight177/Final.lean)). [Inverse168.response](../../Queens/Bounds/Inverse168/Response.lean) and [Real168.plan](../../Queens/Bounds/Real168/Plan.lean) give the fractional plan. [Audit159.ordinary](../../Queens/Bounds/Audit159/Ordinary.lean) supplies integral rounding.

**Scope.** The later [Joint206.permutation](../../Queens/Bounds/Joint206/Board.lean) reaches 11.23095% with additional estimates beyond this argument. These existence statements give neither a practical cutoff nor a running-time bound.
