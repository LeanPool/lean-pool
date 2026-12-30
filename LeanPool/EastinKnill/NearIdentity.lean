/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.EastinKnill.PiKron
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

-- Modified by Lean Pool contributors for this port.

/-!
# Transversal gates near the identity act on the code as a phase

This is the error-detection step of Eastin and Knill's proof. A unitary `U` on one site with
`‖U - 1‖ < 2` is `exp (i H)` for the selfadjoint `H = argSelfAdjoint U`, obtained from `U` by the
continuous functional calculus. For a transversal gate `U₁ ⊗ ⋯ ⊗ Uₙ` close enough to the identity,
the operators `Hᵢ` on different sites commute, so the gate is `exp (i Σ Hᵢ)`, and `Σ Hᵢ` is again
obtained from the gate by the functional calculus. If the gate preserves the code, so does `Σ Hᵢ`.
Error detection makes `P Hᵢ P` a multiple of `P`, so `Σ Hᵢ` acts on the code as a scalar `c`, and
the gate acts on the code as the phase `exp (i c)`.

The matrices carry the L2 operator norm, which makes them a C⋆-algebra; its topology is the usual
one on matrices.
-/

@[expose] public section

open Matrix NormedSpace Unitary selfAdjoint
open scoped Matrix.Norms.L2Operator Real

namespace EastinKnill

/-- The rational scalars on matrices, needed by the general facts about `exp`. -/
noncomputable local instance matrixNormedAlgebraRat {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℚ (Matrix n n ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- If `A P = c P` then `exp A P = exp c P`. -/
lemma exp_mul_of_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℂ}
    {c : ℂ} (h : A * P = c • P) : exp A * P = NormedSpace.exp c • P := by
  have hpow : ∀ k : ℕ, A ^ k * P = c ^ k • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm]
  rw [exp_eq_tsum ℂ, exp_eq_tsum ℂ]
  simp only
  rw [← (expSeries_summable' (𝕂 := ℂ) A).tsum_mul_right P]
  simp only [smul_mul_assoc, hpow, smul_smul]
  exact (expSeries_summable' (𝕂 := ℂ) c).tsum_smul_const P

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- `exp (Σ_{i ∈ s} Mᵢ on site i)` is the tensor product of the `exp Mᵢ`, for `i ∈ s`. -/
lemma exp_sum_onSite (M : (i : ι) → Matrix (X i) (X i) ℂ) (s : Finset ι) :
    exp (∑ i ∈ s, onSite i (M i)) = piKron fun i => if i ∈ s then exp (M i) else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [piKron_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, exp_add_of_commute, ih, piKron_insert ha fun i => exp (M i)]
    · congr 1
      exact (map_exp (onSiteHom a) (continuous_onSite a) (M a)).symm
    · exact Commute.sum_right _ _ _ fun i hi =>
        onSite_commute (by rintro rfl; exact ha hi) _ _

/-- **Error detection near the identity.** A logical transversal gate whose single-site factors
are close enough to the identity acts on the code as a scalar. -/
theorem exists_transversal_mul_eq_smul {P : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ}
    (hP : IsCodeProjector P) (hdet : DetectsSingleSiteErrors P)
    {g : (i : ι) → Matrix.unitaryGroup (X i) ℂ} (hg : IsLogical P g)
    (h2 : ∀ i, ‖((g i : Matrix (X i) (X i) ℂ) - 1)‖ < 2)
    (hsum : ∑ i, ‖argSelfAdjoint (g i)‖ < π) :
    ∃ z : ℂ, transversal g * P = z • P := by
  set H : (i : ι) → Matrix (X i) (X i) ℂ := fun i => (argSelfAdjoint (g i) : _)
  have hgi : ∀ i, (g i : Matrix (X i) (X i) ℂ) = exp (Complex.I • H i) := by
    intro i
    have := congrArg Subtype.val (expUnitary_argSelfAdjoint (A := Matrix (X i) (X i) ℂ) (h2 i))
    rw [expUnitary_coe] at this
    exact this.symm
  set Hs := ∑ i, onSite i (H i) with hHs
  -- the transversal gate is `exp (i Σ Hᵢ)`
  have hT : transversal g = exp (Complex.I • Hs) := by
    have := exp_sum_onSite (fun i => Complex.I • H i) Finset.univ
    simp only [Finset.mem_univ, ite_true, onSite_smul] at this
    rw [hHs, Finset.smul_sum, this, transversal]
    exact congrArg piKron (funext fun i => hgi i)
  -- `Σ Hᵢ` is selfadjoint, of norm less than `π`
  have hsa : Hs ∈ selfAdjoint (Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) := by
    refine sum_mem fun i _ => ?_
    have : H i ∈ selfAdjoint _ := (argSelfAdjoint (g i)).property
    rw [selfAdjoint.mem_iff] at this ⊢
    rw [← onSiteHom_apply, ← map_star, this]
  have hnorm : ‖Hs‖ < π := by
    refine lt_of_le_of_lt (norm_sum_le _ _) (lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hsum)
    rw [← onSiteHom_apply]
    exact NonUnitalStarAlgHom.norm_apply_le (onSiteHom i) (H i)
  set x : selfAdjoint (Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) := ⟨Hs, hsa⟩
  have hxu : (expUnitary x : Matrix ((i : ι) → X i) ((i : ι) → X i) ℂ) = transversal g := by
    rw [expUnitary_coe, hT]
  -- so `Σ Hᵢ` is a continuous function of the gate, and commutes with `P`
  have hcfc : Hs = cfc (fun z : ℂ => (Complex.arg z : ℂ)) (transversal g) := by
    have := congrArg Subtype.val (argSelfAdjoint_expUnitary (x := x) (by simpa using hnorm))
    rw [argSelfAdjoint_coe, hxu] at this
    exact this.symm
  have hcomm : Commute (transversal g) P := hg
  have hcomm' : Commute (star (transversal g)) P := by
    have := hcomm.star_star
    rwa [hP.isSelfAdjoint.star_eq] at this
  have hHsP : Commute Hs P := by
    rw [hcfc]
    exact Commute.cfc hcomm hcomm' _
  -- error detection: `P Σ Hᵢ P` is a multiple of `P`
  choose c hc using fun i => hdet i (H i)
  have hPHP : P * Hs * P = (∑ i, c i) • P := by
    rw [hHs, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hc i
  have hHP : Hs * P = (∑ i, c i) • P := by
    rw [← hPHP, ← hP.isIdempotentElem.eq, ← mul_assoc, hHsP.eq, hP.isIdempotentElem.eq]
  refine ⟨NormedSpace.exp (Complex.I * ∑ i, c i), ?_⟩
  rw [hT]
  apply exp_mul_of_mul_eq_smul
  rw [smul_mul_assoc, hHP, smul_smul]

end EastinKnill
