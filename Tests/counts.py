"""Cross-check the Lean inputs against A108792 revision 29 as in the curated check.py."""
import re
from pathlib import Path

# Numerator after shifting by x^5, truncated through degree 23.
coeff = [10, 258, 4836, 50540, 341612, 1672768, 6376140, 19855936,
         52176470, 118533110, 236939238, 422347390, 677994354, 987611934,
         1312598856, 1598078300, 1786911600, 1837742548, 1738866194,
         1512654886, 1207443842, 881664746, 586165718, 352607230]
# Divide successively by each denominator factor, constant coefficient one.
for tail, power in [([-1], 11), ([1], 6), ([0, 1], 2), ([1, 1], 4), ([1]*4, 2)]:
    for _ in range(power):
        for k in range(1, len(coeff)):
            coeff[k] -= sum(a * coeff[k-j] for j, a in enumerate(tail, 1) if j <= k)

source = (Path(__file__).resolve().parents[1] / "Queens/Counts.lean").read_text()
rows = [tuple(map(int, row.split(", "))) for row in re.findall(r"⟨([0-9, ]+)⟩", source)]
if [row[0] for row in rows] != list(range(25, 29)):
    raise ValueError("expected exactly sides 25 through 28")
for n, labelled, half, quarter, orbits in rows:
    if labelled != coeff[n-5] or labelled + half + 2*quarter != 8*orbits:
        raise ValueError(f"count mismatch at side {n}")
    print(n, labelled, orbits)
