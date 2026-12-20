# A sharp linear charge for dyadic splits and finite progression-free examples

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington

**Version 1.1.0** · Lean 4.35.0 without Mathlib · AI-assisted preprint, unrefereed. Erdős problem 142 remains open.

[Paper](dist/Donahue_2026_dyadic_split_slope_decoupling.pdf) · [LaTeX](paper/main.tex) · [Claims and proofs](CLAIMS.md) · [Limitations](LIMITATIONS.md) · [Replication](REPLICATION.md)

At cap $4/5$, the potential $2b$ gives the least possible one-step slope $34/5$ for this linear charge. The block theorem includes an initial inequality on $b_0$ and a terminal loss. A periodic function attains the endpoint equality in the abstract model. Separate finite examples compare triangular weights, extension of an optimal prefix, and cardinalities at small lengths.

The [nonlinear companion](https://github.com/0thernes/erdos142-nonlinear-split-sa3) uses a different potential and gives $169/25$ for bounded states. The [smaller-cap study](https://github.com/0thernes/erdos142-universal-cut-split-sa3) uses $31/40$ in place of $4/5$.

## Verification

Run the following in a clean checkout with Lean 4.35.0, Git and Python 3.11 or newer.

~~~sh
lake build
lake env leanchecker --fresh SplitDecoupling
python3 -B -O scripts/check_release.py
python3 -B -O scripts/verify_split_decoupling_oracle.py
~~~

The checker compares 14 library dependency reports with the [recorded output](axioms.txt) and inspects both solution declarations. The [statement template](lean/Challenge.lean) intentionally has two proof holes. The [solution](lean/Solution.lean) imports the library and supplies the proofs. See [statement scope](STATEMENT_FIDELITY.md) before interpreting historical theorem names.

Code uses [Apache-2.0](LICENSE). Documentation and the manuscript use [CC BY 4.0](LICENSE-DOCS). See [changes](CHANGELOG.md) and [citation](CITATION.cff).
