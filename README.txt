THE OUTBOARD MIND  /  EVERY CLUE MATTERS
Michael S. Moniz  •  Solo Artificial Intelligence Laboratory
21 December 2026  /  Open preprint and supplement, v1.0

Read The Outboard Mind first for the inspection model. Proposition 1
on page 2 gives the cost of confirming a match. Every Clue Matters
studies how this cost changes when you remove clues. The worked
example on its first page returns on pages 6 and 7 under balance.

REPRODUCTION

Extract the ZIP to a fresh directory without changing line endings.
Use Python 3.12 with NumPy and pypdf. From the extracted directory run

    python -I -X utf8 verify.py

This checks SHA256SUMS, the main numerical examples and aggregate
case arithmetic, the supplement PDF and its references, the graph
counts and witnesses, the compiled-decision sites, and the outputs
of nine scripts against the included logs or CSV files.

To include both Lean builds and the negative controls, use the full
path to the Lean 4.19.0 executable (commit 6caaee842e94, with Std).

    python -I -X utf8 verify.py "FULL_PATH_TO_LEAN"

For just the main proof, use

    python -I -X utf8 main/build.py "FULL_PATH_TO_LEAN"

For all 35 modules including the same two main modules, use

    python -I -X utf8 verify_freeze.py "FULL_PATH_TO_LEAN"

The Lean build scripts use fresh temporary directories. All 35 Lean
sources and the original build scripts under proof/ retain their
reviewed bytes. The 65 retained files omit four historical notes
from evidence v0.14. The digest table and outer wrappers describe
this selection. The original private freeze is held separately.

EVIDENCE AND LIMITS

main/combined-lean.log lists 30 declarations. Outboard.handoff_iff,
Outboard.all_cover_spectrum and Outboard.fixed_spectrum_ceiling
correspond to Proposition 1 and Theorems 2 and 3. None of the 30
reports lists Lean.ofReduceBool. The case uses supplied counts.
check_main.py checks their arithmetic. The manuscript quotes the
author. The source records and private review exchanges are withheld.

proof/checked.log contains 160 reports across the complete build,
including the main declarations. Of these, 79 list Lean.ofReduceBool.
The 21 native_decide sites rely on the compiler and runtime.
The three controls scripts test changes to the evidence separately.

The scope is the literal 223-row list. check_rows.py ties it to
cover33_sym.txt. No completeness claim is made about the search
that produced this list. The supplementary graph counts are checked
by check.py, the witness total by proof/check_deletions.py and
the four-subset enumeration by proof/check_four.py. The Lean proofs
establish the absence of a closed three-step walk and the deletion
classifications stated in the supplement.

AI review is recorded in the manuscripts. Human peer review and
priority remain open. 
Copyright 2026 Michael S. Moniz
Papers, text companions and documentation are licensed under
Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International.
https://creativecommons.org/licenses/by-nc-sa/4.0/
Lean and Python source code is licensed under Apache 2.0.
See LICENSE for the full software license.

Author ORCID    https://orcid.org/0009-0002-7869-5183

