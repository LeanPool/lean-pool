/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffContractionScalar
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Transport of the cone order bounds in Birkhoff's theorem

If the residuals \(u=x-my\) and \(v=My-x\) satisfy
\(\alpha v\le_C u\le_C\beta v\), solving these inequalities for \(x\) gives
the two fractional-linear endpoints of the Birkhoff argument. Applying the
sharp scalar bound to the logarithm of their ratio yields a quantitative
order comparison. This is the finite residual step of the proof of
Reeb, Kastoryano and Wolf, *Hilbert's projective metric in quantum
information theory*, Theorem 4; it does not assume residuals are interior
or identify the map's projective diameter.
-/

@[expose] public section

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem birkhoff_scale_lower (x y : E) {m M a : ℝ} (ha : 0 ≤ a) :
    (1 + a) • (x - ((M * a + m) / (1 + a)) • y) =
      (x - m • y) - a • (M • y - x) := by
  have h : 1 + a ≠ 0 := by positivity
  have hmul : (1 + a) * ((M * a + m) / (1 + a)) = M * a + m := by
    field_simp
  simp only [smul_sub, smul_smul, hmul]
  module

private theorem birkhoff_scale_upper (x y : E) {m M b : ℝ} (hb : 0 ≤ b) :
    (1 + b) • (((M * b + m) / (1 + b)) • y - x) =
      b • (M • y - x) - (x - m • y) := by
  have h := congrArg Neg.neg (birkhoff_scale_lower x y (m := m) (M := M) hb)
  simpa only [← smul_neg, neg_sub] using h

/-- Two-sided bounds on the residuals give the fractional-linear order
bounds on the original pair. -/
theorem birkhoff_endpoints_mem_of_residual_order (C : ProperCone ℝ E)
    {x y : E} {m M α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hl : (x - m • y) - α • (M • y - x) ∈ C)
    (hu : β • (M • y - x) - (x - m • y) ∈ C) :
    x - ((M * α + m) / (1 + α)) • y ∈ C ∧
      ((M * β + m) / (1 + β)) • y - x ∈ C := by
  have ha₁ : 0 < 1 + α := by positivity
  have hb₁ : 0 < 1 + β := by positivity
  have hLo := C.smul_mem hl (inv_nonneg.mpr ha₁.le)
  have hHi := C.smul_mem hu (inv_nonneg.mpr hb₁.le)
  rw [← birkhoff_scale_lower x y hα, smul_smul, inv_mul_cancel₀ ha₁.ne', one_smul] at hLo
  rw [← birkhoff_scale_upper x y hβ, smul_smul, inv_mul_cancel₀ hb₁.ne', one_smul] at hHi
  exact ⟨hLo, hHi⟩

/-- The explicit positive order scales have a contracted logarithmic ratio.
The hypotheses compare the two scaled residuals in the cone order.
The scales need not be optimal. -/
theorem exists_birkhoff_order_sandwich (C : ProperCone ℝ E)
    {x y : E} {m M α β Δ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hm : 0 < m) (hmM : m ≤ M) (hΔ : Real.log (β / α) ≤ Δ)
    (hl : (x - m • y) - α • (M • y - x) ∈ C)
    (hu : β • (M • y - x) - (x - m • y) ∈ C) :
    ∃ L U : ℝ, 0 < L ∧ L ≤ U ∧ x - L • y ∈ C ∧ U • y - x ∈ C ∧
      Real.log (U / L) ≤ Real.tanh (Δ / 4) * Real.log (M / m) := by
  let L := (M * α + m) / (1 + α)
  let U := (M * β + m) / (1 + β)
  have hβ := hα.trans_le hαβ
  have hM := hm.trans_le hmM
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLU : L ≤ U := by
    dsimp only [L, U]
    apply (div_le_div_iff₀ (by positivity : 0 < 1 + α) (by positivity : 0 < 1 + β)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmM) (sub_nonneg.mpr hαβ)]
  obtain ⟨hLo, hHi⟩ := C.birkhoff_endpoints_mem_of_residual_order hα.le hβ.le hl hu
  exact ⟨L, U, hL, hLU, hLo, hHi, Real.birkhoff_endpoint_log_ratio_le hα hαβ hm hmM hΔ⟩

/-- Adding a positive multiple of an interior cone vector to a cone vector
places the sum in the interior. -/
theorem add_pos_smul_mem_interior (C : ProperCone ℝ E) {z y : E} {ε : ℝ}
    (hz : z ∈ C) (hy : y ∈ interior (C : Set E)) (hε : 0 < ε) :
    z + ε • y ∈ interior (C : Set E) := by
  let f (w : E) := ε⁻¹ • (w - z)
  have hf : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have hfy : f (z + ε • y) = y := by
    simp only [f, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hpre : z + ε • y ∈ f ⁻¹' interior (C : Set E) := by
    change f (z + ε • y) ∈ interior (C : Set E)
    rwa [hfy]
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((isOpen_interior.preimage hf).mem_nhds hpre) ?_
  intro w hw
  have hwC : f w ∈ C := interior_subset hw
  have h := C.smul_mem hwC hε.le
  have hwz : w - z ∈ C := by
    simpa only [f, smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using h
  change w ∈ C
  rw [← sub_add_cancel w z]
  exact C.add_mem hwz hz

/-- Enlarging an admissible order interval by a strictly positive amount at
both ends puts both residuals in the interior if the denominator is interior. -/
theorem birkhoff_relaxed_residuals_mem_interior (C : ProperCone ℝ E)
    {x y : E} {m M ε : ℝ} (hy : y ∈ interior (C : Set E)) (hε : 0 < ε)
    (hl : x - m • y ∈ C) (hu : M • y - x ∈ C) :
    x - (m - ε) • y ∈ interior (C : Set E) ∧
      (M + ε) • y - x ∈ interior (C : Set E) := by
  have h₁ : x - (m - ε) • y = (x - m • y) + ε • y := by module
  have h₂ : (M + ε) • y - x = (M • y - x) + ε • y := by module
  rw [h₁, h₂]
  exact ⟨C.add_pos_smul_mem_interior hl hy hε, C.add_pos_smul_mem_interior hu hy hε⟩

end ProperCone
