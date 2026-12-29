# Reading the completion proofs

How many queens can you place before a legal start might become impossible to finish?
A lower bound must handle **every** legal start up to a given size. An upper bound
needs just **one** start that cannot be finished for each board size in its range.

* The [extended paper (PDF)](bounds/bounds.pdf) ([TeX source](bounds/bounds.tex)) proves completion up to 11.23095% of the board side for sufficiently large boards. It also constructs blockers with fewer than 21.1966% of the side for every side of at least 61,030,304.
* The [blocking argument](upper/paper.md) explains how a central pattern obstructs even a fractional completion.
* [Reaching one ninth](lower-ninth/ninth-proof.md) and [coupling frequencies](lower-ninth/fourier-proof.md) explain intermediate steps toward 11.23095%. The [v0.2.0 PDF](https://github.com/huru-io/queens/releases/download/v0.2.0/bounds.pdf) covers the earlier 10.168% guarantee. See the [package overview](../README.md) for the headline guarantees.

## Check the arithmetic

From the package root, run Python 3 with assertions enabled.

```sh
python3 papers/bounds/anc/table_check.py
python3 papers/upper/verify.py
```

The first script reflects a quadrant to reconstruct the weight table and checks
its sums and chain weights. The second checks the sizing rules for sides 441
through 1,520,000. The [paper supplement](bounds/anc/upper_check.py) contains
the same second script. Lean checks the upper bound for ordinary completions
and fractional completions with rational weights. The paper proves the
reduction from real to rational weights by hand in Lemma 2.1.

## Typeset the combined paper

With a full TeX Live 2026 installation, run the following in a clean copy.

```sh
cd papers/bounds
export TZ=UTC SOURCE_DATE_EPOCH=1798511805 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error bounds.tex
pdflatex -no-shell-escape -halt-on-error bounds.tex
pdflatex -no-shell-escape -halt-on-error bounds.tex
```

Check the log for unresolved references before reading the generated PDF.
The expected SHA256 checksum of `bounds.pdf` is `c20b90a6827be98800fc4da56dbcf6766556de620cd8d63cdf2fc19f8b427772`.
