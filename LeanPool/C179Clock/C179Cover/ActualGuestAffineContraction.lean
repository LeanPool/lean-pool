/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestNullAffineChart
public import LeanPool.C179Clock.C179Fold.OrbitDiam
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Affine Contraction. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The guest deck action expressed in the chart selected by the projective transformation. -/
def originalGuestChartAction (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ))
    (g : Λ) (z : ℍ) : ℍ :=
  (q⁻¹ * (g : PGL(2, ℝ)) * q) • z

theorem original_guest_chart_action_mul (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ))
    (a b : Λ) (z : ℍ) :
    originalGuestChartAction Λ q (a * b) z =
      originalGuestChartAction Λ q a (originalGuestChartAction Λ q b z) := by
  simp only [originalGuestChartAction, Subgroup.coe_mul, ← mul_smul]
  congr 1
  group

theorem original_guest_chart_action_one (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ)) (z : ℍ) :
    originalGuestChartAction Λ q 1 z = z := by
  simp [originalGuestChartAction]

theorem original_guest_chart_action_back (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ))
    (g : Λ) (z : ℍ) :
    g • (q • z) = q • originalGuestChartAction Λ q g z := by
  change (g : PGL(2, ℝ)) • (q • z) = _
  simp only [originalGuestChartAction, ← mul_smul]
  congr 1
  group

theorem original_guest_chart_conjugate_translation
    (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ)) (a c : Λ) (s t b : ℝ)
    (ha : ∀ z : ℍ, (originalGuestChartAction Λ q a z).re = s * z.re + t ∧
      (originalGuestChartAction Λ q a z).im = s * z.im)
    (hc : ∀ z : ℍ, (originalGuestChartAction Λ q c z).re = z.re + b ∧
      (originalGuestChartAction Λ q c z).im = z.im) (z : ℍ) :
    (originalGuestChartAction Λ q (a * c * a⁻¹) z).re = z.re + s * b ∧
      (originalGuestChartAction Λ q (a * c * a⁻¹) z).im = z.im := by
  let w := originalGuestChartAction Λ q a⁻¹ z
  have hw : originalGuestChartAction Λ q a w = z := by
    change originalGuestChartAction Λ q a (originalGuestChartAction Λ q a⁻¹ z) = z
    rw [← original_guest_chart_action_mul, mul_inv_cancel, original_guest_chart_action_one]
  have he : originalGuestChartAction Λ q (a * c * a⁻¹) z =
      originalGuestChartAction Λ q a (originalGuestChartAction Λ q c w) := by
    rw [original_guest_chart_action_mul, original_guest_chart_action_mul]
  have hAw := ha w
  rw [hw] at hAw
  have hCw := hc w
  have hAC := ha (originalGuestChartAction Λ q c w)
  rw [he]
  constructor
  · rw [hAC.1, hCw.1]
    calc
      _ = (s * w.re + t) + s * b := by ring
      _ = _ := by rw [← hAw.1]
  · rw [hAC.2, hCw.2, ← hAw.2]

theorem original_guest_chart_contraction_forbids_translation
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (q : PGL(2, ℝ)) (a c : Λ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (t b : ℝ)
    (ha : ∀ z : ℍ, (originalGuestChartAction Λ q a z).re = s * z.re + t ∧
      (originalGuestChartAction Λ q a z).im = s * z.im)
    (hc : ∀ z : ℍ, (originalGuestChartAction Λ q c z).re = z.re + b ∧
      (originalGuestChartAction Λ q c z).im = z.im) :
    b = 0 := by
  by_contra hb
  let f : ℕ → Λ := Nat.rec c (fun _ g => a * g * a⁻¹)
  have hF (n : ℕ) (z : ℍ) :
      (originalGuestChartAction Λ q (f n) z).re = z.re + s ^ n * b ∧
      (originalGuestChartAction Λ q (f n) z).im = z.im := by
    induction n generalizing z with
    | zero => simpa only [f, Nat.rec_zero, pow_zero, one_mul] using hc z
    | succ n ih =>
      change (originalGuestChartAction Λ q (a * f n * a⁻¹) z).re = z.re + s ^ (n+1) * b ∧
        (originalGuestChartAction Λ q (a * f n * a⁻¹) z).im = z.im
      simpa only [pow_succ', mul_assoc] using
        original_guest_chart_conjugate_translation Λ q a (f n) s t (s ^ n * b) ha ih z
  have hPow (n : ℕ) : s ^ n ≤ 1 := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      calc
        s ^ (n+1) = s ^ n * s := pow_succ s n
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right ih hs₀.le
        _ ≤ 1 := by simpa only [one_mul] using hs₁.le
  have hAnti : StrictAnti (fun n : ℕ => s ^ n) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    rw [pow_succ]
    exact (mul_lt_mul_of_pos_left hs₁ (pow_pos hs₀ n)).trans_eq (mul_one _)
  let H : ℝ → ℍ := fun x => ⟨(x : ℂ) + Complex.I, by simp⟩
  have hH : Continuous H := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.continuous_ofReal.add (continuous_const : Continuous (fun _ : ℝ => Complex.I))
  have hRe (x : ℝ) : (H x).re = x := by simp [H, UpperHalfPlane.re]
  have hIm (x : ℝ) : (H x).im = 1 := by simp [H, UpperHalfPlane.im]
  let z₀ : ℍ := H 0
  have hzRe : z₀.re = 0 := hRe 0
  have hzIm : z₀.im = 1 := hIm 0
  have hAt (n : ℕ) : originalGuestChartAction Λ q (f n) z₀ = H (s ^ n * b) := by
    apply UpperHalfPlane.ext_re_im
    · rw [(hF n z₀).1, hzRe, zero_add, hRe]
    · rw [(hF n z₀).2, hzIm, hIm]
  have hinj : Function.Injective f := by
    intro k l h
    have he := congrArg (fun j : Λ => (originalGuestChartAction Λ q j z₀).re) h
    rw [(hF k z₀).1, (hF l z₀).1] at he
    exact hAnti.injective ((mul_left_inj' hb).mp (add_left_cancel he))
  have hBound (n : ℕ) : s ^ n * b ∈ Set.Icc (-|b|) |b| := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs₀.le _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hPow n) (abs_nonneg b)
  have hq : Isometry (fun z : ℍ => q • z) := by
    apply Isometry.of_dist_eq
    intro z w
    exact subgroup_dist (⊤ : Subgroup PGL(2, ℝ)) ⟨q, trivial⟩ z w
  let K : Set ℍ := (fun x : ℝ => q • H x) '' Set.Icc (-|b|) |b|
  have hK : IsCompact K := isCompact_Icc.image (hq.continuous.comp hH)
  let S : Set Λ := {g | ((g • ·) '' ({q • z₀} : Set ℍ) ∩ K).Nonempty}
  have hS : S.Finite := finite_disjoint_inter_image (Γ := Λ) isCompact_singleton hK
  have hSub : Set.range f ⊆ S := by
    rintro _ ⟨n, rfl⟩
    refine ⟨f n • (q • z₀), ⟨⟨q • z₀, Set.mem_singleton _, rfl⟩, ?_⟩⟩
    rw [original_guest_chart_action_back Λ q (f n) z₀, hAt]
    exact ⟨s ^ n * b, hBound n, rfl⟩
  exact (Set.infinite_range_of_injective hinj) (hS.subset hSub)

end
end C179Cover
