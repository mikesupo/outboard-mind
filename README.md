# The Outboard Mind
## How many checks does a saved label buy?

**Michael S. Moniz** · Solo Artificial Intelligence Laboratory (S.A.I.L.) · 21 December 2026 · v1.0

A clue narrows a search to three records. Their labels are 0, 0, 1. If you saved label 1, one inspection confirms the match. If you saved 0, you may need two. How well can one labeling rule work when you have to choose it before you know the clue?

[Read the paper](SAIL_Outboard_Mind_v1_0.pdf) · [Every Clue Matters](SAIL_Every_Clue_Matters_v1_0.pdf) · [Zenodo record and verification ZIP](https://doi.org/10.5281/zenodo.25473433) · [Author ORCID](https://orcid.org/0009-0002-7869-5183)

The paper proves two interval results. The first varies the archive and optimizes the rule on each one. The second fixes the archive and varies the balanced labeling rule. The supplement studies a connected example with 21 records and 105 clues. With balance imposed, exactly 21 three-clue deletions work. Of the 2,226 successful four-clue deletions, 84 contain no successful triple.

## Reproduce the results

Use Python 3.12 with NumPy and pypdf. Run from a fresh checkout with the original line endings. Use Lean 4.19.0 with Std for the formal proofs.

```sh
python -I -X utf8 verify.py
python -I -X utf8 main/build.py "/absolute/path/to/lean"
python -I -X utf8 verify.py "/absolute/path/to/lean"
```

The first command checks the file digests, examples and Python outputs. The second rebuilds the two main modules only. The third performs all checks, including the complete 35-module build and negative controls. See [reproduction notes](README.txt) for details.

## What the proofs cover

The main modules use no native decisions. The supplement uses 21 compiled decisions that trust the Lean compiler and runtime. The results for 223 covers apply to the supplied list. The retrospective case illustration uses aggregate counts from private records. It does not measure changes in memory or intelligence.

Open preprint with AI assistance and review documented in the papers. No human peer review or priority claim.

© 2026 Michael S. Moniz. Papers and documentation [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Lean and Python code [Apache 2.0](LICENSE).
