/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Readout

/-! # The even-period obstruction and a single-mode control -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

/-- On period two an axis label equals its own negative, so using the odd
midpoint chart there would conflate distinct input pairs. -/
theorem even_period_endpoint_alias :
    ∃ a b : Site 2 × Site 2, a ≠ b ∧
      (a.1 + a.2, a.1 - a.2) = (b.1 + b.2, b.1 - b.2) := by
  let e : Site 2 := fun i => if i = 0 then 1 else 0
  refine ⟨(0,0), (e,e), ?_, ?_⟩
  · intro h
    have hh := congrArg (fun p : Site 2 × Site 2 => p.1 0) h
    norm_num [e] at hh
  · have h : e + e = 0 := by
      funext i
      fin_cases i <;> decide
    simp [h]

/-- The zero-separation mode of the native Wigner coherence is the site-
independent diagonal momentum power. -/
theorem coherence_zero (L : ℕ) (a : PacketMode L → ℂ) (j : Fin 2) (k : Site L) :
    coherence L a j k 0 = (normSq (a (k,j)) : ℂ) := by
  simp [coherence, Complex.mul_conj]

end
end C19Wigner
