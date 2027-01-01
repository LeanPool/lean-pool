/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LogTimeUpper

/-! # Quadratic remainder for regularized entropy pairings -/

@[expose] public section

open MeasureTheory Set Topology Filter Asymptotics
open scoped NNReal
namespace LiYau.FormData.IsDirichlet
noncomputable section

theorem scalar_lip {M : ℝ} {φ ψ : ℝ → ℝ}
    (a : ∀ x ∈ Icc 0 M, HasDerivAt φ (ψ x) x)
    (b : ContinuousOn ψ (Icc 0 M)) :
    ∃ k : ℝ≥0, 0 < (k:ℝ) ∧ LipschitzOnWith k φ (Icc 0 M) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn b
  refine ⟨⟨|C|+1,by positivity⟩,by change 0 < |C|+1; positivity,
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (a x hx).hasDerivWithinAt) ?_⟩
  intro x hx
  change ‖ψ x‖ ≤ |C|+1
  linarith [hC x hx,le_abs_self C]

theorem entropy_lipschitz {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∃ k l : ℝ≥0, 0 < (k:ℝ) ∧ 0 < (l:ℝ) ∧
      LipschitzOnWith k (Fe ε) (Icc 0 M) ∧ LipschitzOnWith l (Fe1 ε) (Icc 0 M) := by
  have i : Icc 0 M ⊆ Ioi (-ε) := fun _ hx => (neg_neg_of_pos he).trans_le hx.1
  obtain ⟨k,p,a⟩ := scalar_lip (fun _ hx => Fe_hasDerivAt (add_pos_of_nonneg_of_pos hx.1 he))
    (EntropyKernel.Fe1_continuousOn.mono i)
  obtain ⟨l,q,b⟩ := scalar_lip (fun _ hx =>
    EntropyKernel.Fe1_hasDerivAt (add_pos_of_nonneg_of_pos hx.1 he))
    (EntropyKernel.Fe2_continuousOn.mono i)
  exact ⟨k,l,p,q,a,b⟩

theorem entropy_taylor {ε M N : ℝ} (he : 0 < ε) {k l : ℝ≥0}
    (a : LipschitzOnWith k (Fe ε) (Icc 0 M)) (b : LipschitzOnWith l (Fe1 ε) (Icc 0 M))
    {u v w z : ℝ} (hu : u ∈ Icc 0 M) (hv : v ∈ Icc 0 M) (hw : |w| ≤ N) :
    |z * Fe ε v - z * Fe ε u - w * Fe1 ε u * (v-u)| ≤
      ((k:ℝ)+N*l)*((z-w)^2+(v-u)^2) := by
  have hn := (abs_nonneg w).trans hw
  have g := a.dist_le_mul v hv u hu
  have j := b.dist_le_mul v hv u hu
  rw [Real.dist_eq,Real.dist_eq] at g j
  have e : |Fe ε v - Fe ε u - Fe1 ε u * (v-u)| ≤ (l:ℝ)*(v-u)^2 := by
    rw [abs_of_nonneg (by linarith [Fe_tangent he hu.1 hv.1])]
    calc
      _ ≤ (Fe1 ε v - Fe1 ε u)*(v-u) := by linarith [Fe_tangent he hv.1 hu.1]
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        simpa [mul_assoc,← sq,sq_abs] using mul_le_mul_of_nonneg_right j (abs_nonneg (v-u))
  rw [show z * Fe ε v - z * Fe ε u - w * Fe1 ε u * (v-u) =
    (z-w)*(Fe ε v - Fe ε u)+w*(Fe ε v - Fe ε u - Fe1 ε u*(v-u)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left g (abs_nonneg _))
    (mul_le_mul hw e (abs_nonneg _) hn)).trans
  have h : |z-w| *|v-u| ≤ (z-w)^2+(v-u)^2 := by
    nlinarith [sq_nonneg (|z-w|-|v-u|),sq_abs (z-w),sq_abs (v-u)]
  linarith [mul_le_mul_of_nonneg_left h k.coe_nonneg,
    mul_nonneg (mul_nonneg hn l.coe_nonneg) (sq_nonneg (z-w))]

theorem quadratic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u b : ℝ → E} {s C a : ℝ} {g f : ℝ → ℝ} {u' b' : E}
    (hu : HasDerivAt u u' s) (hb : HasDerivAt b b' s) (hf : HasDerivAt f a s)
    (hC : 0 ≤ C) (h : ∀ᶠ r in 𝓝 s, |g r - g s - (f r - f s)| ≤
      C * (‖b r - b s‖ ^ 2 + ‖u r - u s‖ ^ 2)) : HasDerivAt g a s := by
  obtain ⟨A,p,i⟩ := hu.isBigO_sub.exists_pos
  obtain ⟨B,q,j⟩ := hb.isBigO_sub.exists_pos
  have l : (fun r => g r - g s - (f r - f s)) =O[𝓝 s] fun r => (r-s)^2 := by
    refine isBigO_iff.mpr ⟨C*(B^2+A^2),?_⟩
    filter_upwards [h,i.bound,j.bound] with r hr h1 h2
    rw [Real.norm_eq_abs, norm_pow]
    apply hr.trans
    rw [mul_assoc,add_mul,← mul_pow,← mul_pow]
    exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      (pow_le_pow_left₀ (norm_nonneg _) h1 2)) hC
  have t : Tendsto (fun r => r-s) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 s)).sub_const s
  have v := l.trans_isLittleO ((isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).comp_tendsto t)
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  convert v.add hf using 1 <;> try rfl
  ext
  abel

end
end LiYau.FormData.IsDirichlet
