"""Recompute rotation-fixed legal five-sets using only the standard library."""

from itertools import combinations, permutations, product
from pathlib import Path
import re


def legal(board):
    return all(len(set(line)) == 5 for line in zip(
        *((r, c, r+c, r-c) for r, c in board)
    ))


def fixed(n):
    # A half-turn invariant set of five squares consists of the center
    # and two opposite pairs. A quarter-turn invariant set is also half-turn invariant.
    if n % 2 == 0:
        return 0, 0
    m = n // 2
    # Centered coordinates. Pick the positive-row member of each pair.
    # A zero row, zero column or diagonal through the center is illegal.
    representatives = [(r, c) for r in range(1, m+1) for c in range(-m, m+1)
                       if c and abs(c) != r]
    half = quarter = 0
    for (r, c), (s, t) in combinations(representatives, 2):
        board = {(0, 0), (r, c), (-r, -c), (s, t), (-s, -t)}
        if legal(board):
            half += 1
            quarter += {(y, -x) for x, y in board} == board
    return half, quarter


def direct(n):
    # Independent small-board oracle with ordinary zero-based coordinates.
    half = quarter = 0
    for rows, cols in product(combinations(range(n), 5), permutations(range(n), 5)):
        board = set(zip(rows, cols))
        if any(abs(r-s) == abs(c-t) for (r, c), (s, t) in combinations(board, 2)):
            continue
        half += {(n-1-r, n-1-c) for r, c in board} == board
        quarter += {(n-1-c, r) for r, c in board} == board
    return half, quarter


def main():
    for n in range(4, 9):
        expected, actual = direct(n), fixed(n)
        if expected != actual:
            raise SystemExit(f"side {n}: direct {expected}, computed {actual}")
        print(f"side {n}: direct enumeration agrees {actual}")

    source = Path(__file__).resolve().parents[1] / "Queens" / "Counts.lean"
    table = source.read_text(encoding="utf-8").split("def records : List Record := [", 1)[1].split("]", 1)[0]
    records = [tuple(map(int, row.split(","))) for row in re.findall("⟨([^⟩]+)⟩", table)]
    if [row[0] for row in records] != [25, 26, 27, 28]:
        raise SystemExit("Unexpected sides in Counts.lean")
    for n, _, half, quarter, _ in records:
        actual = fixed(n)
        if actual != (half, quarter):
            raise SystemExit(f"side {n}: recorded {(half, quarter)}, computed {actual}")
        print(f"side {n}: half {half}, quarter {quarter}")


if __name__ == "__main__":
    main()
