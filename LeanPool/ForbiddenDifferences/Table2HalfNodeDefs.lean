/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

public import LeanPool.ForbiddenDifferences.Table2HalfCertDefs

/-!
# Shallow Branch Combinator for Halved Shifted-Prime Certificate Nodes

Provides `exists_checkPm1Half_branch`, combining two existential `checkNatCert` subcertificates
using shallow `clearPm1HalfAdj` equality checks.
-/

public section

namespace ForbiddenDifferences

private lemma checkPm1HalfCert_branch_def (N cand bound v : Nat) (inc exc : NatCert) :
    checkPm1HalfCert N cand bound (.branch v inc exc) =
      (if cand == 0 then true
       else if v < N && 1 ≤ bound then
         let candExc := clearNatBit cand v
         let candInc := clearPm1HalfAdj N v candExc
         checkPm1HalfCert N candInc (bound - 1) inc &&
         checkPm1HalfCert N candExc bound exc
       else false) :=
  rfl

/-- Combines two existential `pm1HalfDiffs250` certificates at a `.branch v` node using
`clearPm1HalfAdj` so kernel `decide` checks stay within default recursion limits. -/
theorem exists_checkPm1Half_branch {N cand candInc candExc bound v : Nat}
    (hv : v < N) (hb : 1 ≤ bound)
    (hexc : (clearNatBit cand v == candExc) = true)
    (hinc : (clearPm1HalfAdj N v candExc == candInc) = true)
    (h1 : ∃ inc : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 candInc (bound - 1) inc = true)
    (h2 : ∃ exc : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 candExc bound exc = true) :
    ∃ cert : NatCert,
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound cert = true := by
  rcases h1 with ⟨inc, h1⟩
  rcases h2 with ⟨exc, h2⟩
  refine ⟨.branch v inc exc, ?_⟩
  rw [← checkPm1HalfCert_eq_checkNatCert, checkPm1HalfCert_branch_def]
  rw [beq_iff_eq] at hexc hinc
  dsimp only
  rw [hexc, hinc]
  rw [← checkPm1HalfCert_eq_checkNatCert] at h1 h2
  by_cases hc : cand == 0 <;> simp [hc, hv, hb, h1, h2]

end ForbiddenDifferences
