/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualQuotaDomains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cor3 Native Width Support -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise InnerProductSpace Topology

namespace C181Broader

/-- The support function of the original spatial body in the actual
physical Euclidean coordinates, without a prior translation. -/
@[expose] def cor3NativeBodySupport {d : ℕ} (A : Set (PhysicalSpace d)) (y : PhysicalSpace d) : ℝ
  :=
  sSup ((fun x => inner ℝ x y) '' A)

/-- The manuscript directional width; averaging both antipodal support
values in the spherical law produces twice the averaged support. -/
@[expose] def cor3NativeDirectionalWidth {d : ℕ} (A : Set (PhysicalSpace d))
    (y : PhysicalSpace d) : ℝ :=
  cor3NativeBodySupport A y + cor3NativeBodySupport A (-y)

/-- Exact attaining support of the compact observed body. -/
theorem cor3_native_body_support_attained {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) (y : PhysicalSpace d) :
    ∃ x ∈ A, cor3NativeBodySupport A y = inner ℝ x y ∧
      ∀ z ∈ A, inner ℝ z y ≤ cor3NativeBodySupport A y := by
  have cont : Continuous (fun x : PhysicalSpace d => inner ℝ x y) :=
    continuous_id.inner continuous_const
  obtain ⟨x, hx, hm⟩ := hA.exists_isMaxOn nA cont.continuousOn
  have lb : IsLUB ((fun x => inner ℝ x y) '' A) (inner ℝ x y) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hm hz
    · intro r hr
      exact hr ⟨x, hx, rfl⟩
  have h : cor3NativeBodySupport A y = inner ℝ x y := lb.csSup_eq ⟨_, x, hx, rfl⟩
  exact ⟨x, hx, h, fun z hz => h.symm ▸ hm hz⟩

/-- Support adds under the genuine Minkowski sum of native compact bodies. -/
theorem cor3_native_body_support_add {d : ℕ} (A B : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) (hB : IsCompact B) (nB : B.Nonempty)
    (y : PhysicalSpace d) :
    cor3NativeBodySupport (A + B) y = cor3NativeBodySupport A y + cor3NativeBodySupport B y := by
  obtain ⟨a, ha, ea, ma⟩ := cor3_native_body_support_attained A hA nA y
  obtain ⟨b, hb, eb, mb⟩ := cor3_native_body_support_attained B hB nB y
  obtain ⟨c, hc, ec, mc⟩ := cor3_native_body_support_attained (A + B) (hA.add hB)
    ⟨a + b, add_mem_add ha hb⟩ y
  apply le_antisymm
  · obtain ⟨a', ha', b', hb', rfl⟩ := hc
    rw [ec, inner_add_left]
    exact add_le_add (ma a' ha') (mb b' hb')
  · rw [ea, eb, ← inner_add_left]
    exact mc (a + b) (add_mem_add ha hb)

/-- Support scales by the literal nonnegative Minkowski weight. -/
theorem cor3_native_body_support_smul {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) (c : ℝ) (hc : 0 ≤ c) (y : PhysicalSpace d) :
    cor3NativeBodySupport (c • A) y = c * cor3NativeBodySupport A y := by
  obtain ⟨x, hx, ex, mx⟩ := cor3_native_body_support_attained A hA nA y
  obtain ⟨z, hz, ez, mz⟩ := cor3_native_body_support_attained (c • A) (hA.smul c)
    ⟨c • x, smul_mem_smul_set hx⟩ y
  apply le_antisymm
  · obtain ⟨w, hw, rfl⟩ := hz
    rw [ez, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (mx w hw) hc
  · rw [ex, ← real_inner_smul_left]
    exact mz (c • x) (smul_mem_smul_set hx)

/-- A uniform support cap on the actual unit sphere yields literal
containment in the correspondingly normalized Euclidean closed ball.
No separation lemma or changed center is used. -/
theorem cor3_native_body_subset_closedBall_of_support {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y : PhysicalSpace d, ‖y‖ = 1 → cor3NativeBodySupport A y ≤ r) :
    A ⊆ Metric.closedBall (0 : PhysicalSpace d) r := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hzero : x = 0
  · simpa only [hzero, norm_zero] using hr
  · let y := ‖x‖⁻¹ • x
    have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx₀.le), inv_mul_cancel₀
        hx₀.ne']
    obtain ⟨_, _, _, hm⟩ := cor3_native_body_support_attained A hA nA y
    have he : inner ℝ x y = ‖x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ hx₀.ne', one_mul]
    exact he ▸ (hm x hx).trans (h y hy)

end C181Broader
