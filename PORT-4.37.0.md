# Port to Lean 4.37.0

This branch ports the proof of LPS Theorem 4.4 (`LPS1988.projective_line_square` and
`LPS1988.projective_line_nonsquare`, in `LPS1988/OriginalProof/Section2/ProjectiveLinePaper.lean`)
from Lean 4.35.0-rc2 to Lean and Mathlib v4.37.0. It is based on commit `6221bfc` of
https://github.com/xliu2022/LPS1988Ramanujan-Lean. The original licence, notices and copyright headers are kept.

## What builds

`lake build LPS1988.OriginalProof.Section2.ProjectiveLinePaper`

That module and the 2,331 project modules it imports compile. They were built with a sandboxed builder that
compiles each module separately; the Lake command above has not been run on this commit. An independent kernel check accepted all of them,
permitting only `propext`, `Classical.choice` and `Quot.sound`. The port adds no `sorry`, axiom or `native_decide`.

Not ported or built: every module that the theorem does not import, including the audit files under `verification/`
and the Bruhat–Tits files. The default targets (`LPS1988`, `LPS`, `Challenge`, `Solution`) may therefore fail.

## What changed

- Proofs and definitions were repaired for renamed or changed Lean and Mathlib declarations.
- `import Mathlib` was replaced by specific imports in the 546 modules that used it.
- `#print axioms` commands, with their `#guard_msgs` wrappers, were removed; the check above replaces them.
- Five vendored files in `LPS1988/OriginalProof/Vendor/Mathlib/` were removed, because Mathlib v4.37.0 contains the
  same results (`Mathlib.NumberTheory.LSeries.WeakPNT` and the files it uses).
- `SHA256SUMS`, `SOURCE-MODULES.tsv`, `BUILD-INPUTS.json` and the verification records still describe the original
  sources. They were not regenerated.
