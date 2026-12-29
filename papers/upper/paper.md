# A product construction for the fractional n-queens completion threshold

*Draft · 12 December 2026*

**Abstract.** On every ordinary \(n\times n\) board with \(n\ge441\) we construct a legal partial configuration of fewer than \(\alpha n+53\) queens admitting no fractional completion, where \(\alpha=1/(3+\sqrt{1496/507})=0.211965119116\ldots\). In particular the configuration has fewer than \(0.212n\) queens for \(n\ge1\,520\,000\). We reduce the sum of the absolute diagonal offsets of a central configuration by composing a fixed ordinary solution of order 13 with a toroidal solution. Exact discrete line weights handle both board parities.

## 1. Statement and context

Coordinates start at zero. A legal placement uses each row, column and ordinary diagonal at most once. A completion extends it to \(n\) queens. For \(m\) prescribed queens, a fractional completion assigns nonnegative real weights of total \(n-m\) to the squares sharing no line with any prescribed queen. Each line may receive at most one unit. Consequently each of the \(n-m\) free rows and each of the \(n-m\) free columns receives exactly one unit.

Real feasibility here implies rational feasibility. The finitely many constraints have integer coefficients and bound each variable between zero and one. If the resulting polytope is nonempty, it has a vertex. Independent tight equations determine that vertex by rational elimination. Clearing denominators gives a single positive integer denominator as in the formal model. This argument connecting the two domains is written here and remains outside Lean.

For \(n\ge4\), following [Glock, Munhá Correia and Sudakov, §§1 and 5](https://arxiv.org/pdf/2111.11402), define \(q_c(n)\) and \(q_c^*(n)\) to be the largest \(k\in\{0,\dots,n\}\) for which every legal placement of **at most** \(k\) queens admits, respectively, an ordinary or fractional completion.

**Theorem 1.** Let \(N\) be the largest odd integer at most \(n\). For every \(n\ge441\) there is a legal placement of \(m<\alpha N+53\) queens admitting no fractional completion. Thus
\[
q_c(n)\le q_c^*(n)<\alpha N+52,\qquad
\limsup_{n\to\infty}q_c^*(n)/n\le\alpha.
\]
For \(n\ge1\,520\,000\) the placement has \(m<(53/250)n=0.212n\).

[Glock, Munhá Correia and Sudakov, §4](https://arxiv.org/pdf/2111.11402#page=14) obtain \(241/1000=0.241\) in their upper-bound argument, sharpening the \(1/4=0.25\) of their Theorem 1.2. Their central doubling configuration and diagonal weights exploit proximity to the main diagonals. [Nielsen, Theorem 2](https://arxiv.org/pdf/2606.24400#page=8) gives \(27/125=0.216\) for large boards using a refined weight profile with the doubling configuration. We use the same general weighting idea. The improvement comes from the central configuration. The composition itself is classical and attributed to Pólya by [Weakley, p. 155](https://ajc.maths.uq.edu.au/pdf/42/ajc_v42_p141.pdf#page=15).

## 2. A permutation with small diagonal offsets

For a permutation \(P\) of \(0,\dots,m-1\) write
\[
 E(P)=\sum_{i=0}^{m-1}(|i-P(i)|+|i+P(i)-(m-1)|).
\]
Take the order 13 permutation
\[
 p=(0,11,5,7,10,4,2,9,3,6,8,12,1).
\]
Its sorted difference and centered sum labels are
\[
\begin{aligned}
&-10,-6,-4,-3,-2,-1,0,1,2,3,4,5,11,\\
&-12,-5,-4,-3,-2,-1,0,1,2,3,4,6,11.
\end{aligned}
\]
They are distinct within each family and have absolute sums 52 and 54.

For a positive integer \(b\) coprime to 6, put \(m=13b\), \(f(i)=(2i+1)\bmod b\), and
\[
 P(bj+i)=bp(j)+f(i)\qquad(0\le j<13,\ 0\le i<b).
\]
The fine column, difference and sum labels have slopes \(2,-1,3\) modulo \(b\), each invertible for \(b>1\). Equality of two product labels of the same type forces equality of the fine indices modulo \(b\), then equality of the coarse indices by inspection of the lists and permutation. The case \(b=1\) reduces to \(p\). Hence \(P\) is a legal configuration.

**Lemma 2.** Its energy is
\[
 E(P)=106b^2+\tfrac23(b^2-1)=\tfrac{320}{507}m^2-\tfrac23.
\]

*Proof.* Each diagonal label is \(bL+\ell\), with \(L\) the coarse label and \(\ell\) the corresponding fine label. For \(L\ne0\) these labels have constant sign since \(|\ell|<b\). Their absolute sum for that block is \(b^2|L|\), since each fine list has sum zero. The two coarse zeros contribute exactly \(E(f)\).

For any toroidal fine solution, each fine list is a permutation modulo \(b\). Replace each \(\ell\) by its congruent representative \(z\) in \([-(b-1)/2,(b-1)/2]\). Since either \(|\ell|=|z|\) or \(|\ell|+|z|=b\),
\[
 \ell^2-z^2=b(|\ell|-|z|).
\]
Over the two lists, \(\sum z^2=b(b^2-1)/6\) and \(\sum|z|=(b^2-1)/2\) by summing the centered interval twice. The actual labels are \(x-y,x+y\) for the centered row and column coordinates \(x,y\), each of which runs over that same interval. Hence \(\sum\ell^2=2\sum(x^2+y^2)=b(b^2-1)/3\). Substitution gives \(E(f)=2(b^2-1)/3\), proving the lemma. \(\square\)

The leading coefficient drops from \(2/3=0.666666\ldots\) for a toroidal configuration of order \(m\) to \(320/507=0.631163708086\ldots\). The exact saving is \(6b^2\). Replacing only the common toroidal fine solution cannot improve it.

## 3. A necessary inequality for fractional completion

Suppose \(3m\le N\). Set \(t=(N-m)/2\), \(h=\lfloor(t+m)/2\rfloor\), so \(h\ge m\). Prescribe \((t+i,t+P(i))\) for each \(i\). For a free row or column of index \(j<N\) put \(u(j)=\min(j,N-1-j)\) and assign the signed weight
\[
 A(j)=|2u(j)-(t-1)|-h.
\]
An additional row or column of index \(N\) has weight \(h\). A diagonal unoccupied by the prescribed queens has weight \(T(z)=2\max(0,h-|z|)\), using \(z=r-c\) or \(z=r+c-(N-1)\). The sum label retains the old center for even \(n\).

For an available square with both coordinates below \(N\), one diagonal has absolute label \(|u(r)-u(c)|\). Use the difference when the two coordinates fold from the same end, and the centered sum otherwise. The two absolute terms in \(A(r)+A(c)\) sum to at least \(2|u(r)-u(c)|\). The indicated diagonal therefore makes the total weight at the square nonnegative. If one coordinate equals \(N\), its weight \(h\) offsets the other axis weight, at least \(-h\).

Summing against a fractional completion shows that the total line weight is nonnegative. Indeed every signed axis weight is used with mass one, and each nonnegative diagonal weight with mass at most one. Each old free axis contributes two copies of \(\sum_{u=0}^{t-1}|2u-(t-1)|=\lfloor t^2/2\rfloor\) before subtracting \(h\) on each line. Each full diagonal family contributes \(2h^2\) since its labels include the entire positive support. The blocked diagonals remove \(4mh-2E(P)\), since their absolute labels are below \(m\). Dividing by two gives the necessary inequality
\[
 0\le H:=t^2-(t\bmod2)-2ht+2h^2-2mh+E(P)+(n-N)h. \tag{1}
\]

## 4. Sizes and strictness of the bound

Write \(s=\sqrt{1496/507}=1.717757356353\ldots\). Substituting Lemma 2 in (1) and using \(2h=t+m-((t+m)\bmod2)\) gives
\[
 H=\frac{(N-(3+s)m)(N-(3-s)m)}8
 -\frac23-(t\bmod2)+\frac{(t+m)\bmod2}{2}+(n-N)h. \tag{2}
\]
Here \(s^2=8(1-320/507)\), explaining the coefficient \(\alpha=1/(3+s)\).

Choose the least admissible \(m=13b\) with \(m\ge\alpha N+1\). The residues \(b\equiv1,5\bmod6\) leave gaps at most \(4\cdot13=52\) in \(m\), so \(m<\alpha N+53\). Since \(s>12/7\), \(\alpha<7/33\). For \(N\ge441\), \((7/33)N+53\le N/3\), as needed in §3.

The first factor in (2) is at most \(-33/7\), the second at least \(4N/7\), and \(h\le N/3\). Thus
\[
 H\le -33N/98-1/6+N/3=-N/294-1/6<0.
\]
This contradicts (1). The threshold is at most \(m-1\), giving the stated additive constant.

For the uniform decimal bound set \(a=322187/1520000=0.211965131578\ldots\). We have \(a<1/3\) and
\[
 1496\cdot322187^2-507(1520000-3\cdot322187)^2=50154077>0.
\]
Hence \(\alpha<a\). The gap \(53/250-a=53/1520000=0.000034868421\ldots\) absorbs 53 for \(n\ge1\,520\,000\). Thus \(m<aN+53\le(53/250)n\). For a purely rational construction, replace \(\alpha\) by \(a\) **in the rounding rule**. Since \(a<7/33\), exactly the same sign proof works, with \(m<aN+53\). This alternative need not realize the sharper additive bound with \(\alpha\). \(\square\)

## 5. Scope of the improvement

For a central pattern with \(E=cm^2+O(m)\), (1) has leading term \(((N-3m)^2-8(1-c)m^2)/8\). For doubling, the smaller zero as a fraction of \(N\) is \((9-2\sqrt6)/19=0.215843184970\ldots\). Thus the new template improves the leading crossing even against this choice of height on the old pattern.

[Nielsen, p. 8](https://arxiv.org/pdf/2606.24400#page=8) suggests retaining the largest weights per line type or adding row and column constraints. Neither refinement is needed here. Adding \(h\) to each free axis weight and dividing all weights by \(2h\) gives a nonnegative cover. Each diagonal family has \(2h-1-m\le t-1\) positive entries after deleting occupied labels. Thus keeping the largest \(n-m\) entries in each family changes nothing. We make no optimality claim about unrestricted covers, central configurations, or the threshold itself. No convergence of the threshold ratio is assumed.

**Verification.** [Run the arithmetic checks](verify.py). The real-weight argument here is distinct from the [Lean theorem](../../Queens/Bounds/Headline.lean) for ordinary boards and rational weights.
