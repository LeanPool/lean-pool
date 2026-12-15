/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NativeWidthSupport
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Nonballs have a genuinely nonhomothetic orthogonal image -/
@[expose] public section
noncomputable section
open Set
open scoped Pointwise InnerProductSpace
namespace C181Broader

private theorem cor3_translate_comp {d : ℕ} (A : Set (PhysicalSpace d)) (a b : PhysicalSpace d) :
    physicalTranslate a (physicalTranslate b A) = physicalTranslate (a + b) A := by
  change (fun x : PhysicalSpace d ↦ a + x) '' ((fun x : PhysicalSpace d ↦ b + x) '' A) =
    (fun x : PhysicalSpace d ↦ (a + b) + x) '' A
  rw [image_image]
  exact image_congr (fun x _ ↦ (add_assoc a b x).symm)

private theorem cor3_translate_zero {d : ℕ} (A : Set (PhysicalSpace d)) :
    physicalTranslate 0 A = A := by
  change ((0 : PhysicalSpace d)+·) '' A = A
  simp only [zero_add, image_id']

private theorem cor3_neg_translate {d : ℕ} (A : Set (PhysicalSpace d)) (a : PhysicalSpace d) :
    -(physicalTranslate a A) = physicalTranslate (-a) (-A) := by
  rw [← image_neg_eq_neg, ← image_neg_eq_neg]
  change (fun x : PhysicalSpace d ↦ -x) '' ((fun x : PhysicalSpace d ↦ a + x) '' A) =
    (fun x : PhysicalSpace d ↦ -a + x) '' ((fun x : PhysicalSpace d ↦ -x) '' A)
  rw [image_image, image_image]
  exact image_congr (fun x _ ↦ by abel)

private theorem cor3_orthogonal_translate {d : ℕ} (A : Set (PhysicalSpace d))
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (a : PhysicalSpace d) :
    Q '' physicalTranslate a A = physicalTranslate (Q a) (Q '' A) := by
  change Q '' ((fun x : PhysicalSpace d ↦ a + x) '' A) =
    (fun x : PhysicalSpace d ↦ Q a + x) '' (Q '' A)
  rw [image_image, image_image]
  exact image_congr (fun x _ ↦ Q.map_add a x)

private theorem cor3_no_nonzero_period {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nonempty) {v : PhysicalSpace d} (h : physicalTranslate v A = A) :
    v = 0 := by
  obtain ⟨x, hx, he, hm⟩ := cor3_native_body_support_attained A hA nA v
  have hmem : v + x ∈ A := h ▸ (show v + x ∈ physicalTranslate v A from ⟨x, hx, rfl⟩)
  have H := hm _ hmem
  rw [inner_add_left, he] at H
  by_contra! nz
  have hp : 0 < inner ℝ v v := real_inner_self_pos.mpr nz
  linarith only [H, hp]

/-- If a compact nonsingleton body and an orthogonal image happen to
be positive homothets, the ratio is one (the original Euclidean diameter
is unchanged); thus the image can differ only by a translation. -/
theorem cor3_actual_orthogonal_homothety_is_translation {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (nA : A.Nontrivial)
    (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) {b : ℝ} (hb : 0 < b)
    {v : PhysicalSpace d} (h : Q '' A = (fun x ↦ b • x + v) '' A) :
    b = 1 := by
  have him : (fun x : PhysicalSpace d ↦ b • x + v) '' A =
      (fun y : PhysicalSpace d ↦ y + v) '' (b • A) := by rw [← image_smul, image_image]
  have ht : Isometry (fun y : PhysicalSpace d ↦ y + v) :=
    isometry_iff_dist_eq.2 (fun x y ↦ dist_add_right x y v)
  have he := congrArg Metric.diam h
  rw [Q.isometry.diam_image, him, ht.diam_image, diam_smul₀, Real.norm_of_nonneg hb.le] at he
  have hd := Metric.diam_pos nA hA.isBounded
  have he' : (1 : ℝ) * Metric.diam A = b * Metric.diam A := by simpa only [one_mul] using he
  exact (mul_right_cancel₀ hd.ne' he').symm

private theorem cor3_actual_fixed_orthogonal_is_ball {d : ℕ} (A : Set (PhysicalSpace d))
    (hA : IsCompact A) (cA : Convex ℝ A) (nA : A.Nontrivial)
    (h₀ : 0 ∈ A) (hQ : ∀ Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d, Q '' A = A) :
    ∃ r > 0, A = Metric.closedBall 0 r := by
  obtain ⟨v, hv, hm⟩ := hA.exists_isMaxOn nA.nonempty continuous_norm.continuousOn
  have hp : 0 < ‖v‖ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := nA
    by_contra! hn
    have hx₀ := norm_le_zero_iff.mp ((hm hx).trans hn)
    have hy₀ := norm_le_zero_iff.mp ((hm hy).trans hn)
    exact hxy (hx₀.trans hy₀.symm)
  refine ⟨‖v‖, hp, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hm hx
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    by_cases h : y = 0
    · simpa only [h] using h₀
    let z := (‖v‖/‖y‖) • y
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr h
    have hz : ‖z‖ = ‖v‖ := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hp.le hy'.le), div_mul_cancel₀ _ hy'.ne']
    let Q := (ℝ ∙ (v-z))ᗮ.reflection
    have hQv : Q v = z := Submodule.reflection_sub hz.symm
    have hzmem : z ∈ A := (hQ Q) ▸ (show z ∈ Q '' A from ⟨v, hv, hQv⟩)
    have hyMem := cA.smul_mem_of_zero_mem h₀ hzmem
      (t:=‖y‖/‖v‖) ⟨div_nonneg hy'.le hp.le, (div_le_one hp).mpr hy⟩
    have hmul : ‖y‖/‖v‖*(‖v‖/‖y‖) = 1 := by field_simp
    dsimp only [z] at hyMem
    rwa [smul_smul, hmul, one_smul] at hyMem

/-- A nonball original aperture has an orthogonal image which is not
a positive homothet. The result uses the full orthogonal group (including
negation even in odd dimension) and is independent of Haar averaging. -/
theorem cor3_actual_nonball_has_nonhomothetic_orthogonal {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty)
    (hn : ¬ ∃ (a : PhysicalSpace d) (r : ℝ), 0 < r ∧ A = Metric.closedBall a r) :
    ∃ Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d,
      ¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ Q '' A = (fun x => b • x + t) '' A := by
  by_contra! no
  have tQ (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) : ∃ t, Q '' A = physicalTranslate t A := by
    obtain ⟨t, b, hb, h⟩ := no Q
    have b1 := cor3_actual_orthogonal_homothety_is_translation A hA
      (cor3_actual_interior_body_nontrivial hd A iA) Q hb h
    refine ⟨t, ?_⟩
    change Q '' A = (fun x : PhysicalSpace d ↦ t + x) '' A
    simpa only [b1, one_smul, add_comm] using h
  obtain ⟨t, ht⟩ := tQ (LinearIsometryEquiv.neg ℝ)
  change (fun x : PhysicalSpace d ↦ -x) '' A = physicalTranslate t A at ht
  rw [image_neg_eq_neg] at ht
  let a := (1 / 2 : ℝ) • t
  let V := physicalTranslate a A
  have aa : a + a=t := by
    dsimp only [a]
    rw [← add_smul]
    norm_num
  have hVn : -V = V := by
    change -(physicalTranslate a A) = physicalTranslate a A
    rw [cor3_neg_translate, ht, cor3_translate_comp, ← aa, neg_add_cancel_left]
  have Vc : IsCompact V := hA.image (continuous_const.add continuous_id)
  have Vv : Convex ℝ V := cA.translate a
  have Vi : (interior V).Nonempty := by
    change (interior ((Homeomorph.addLeft a) '' A)).Nonempty
    rw [← (Homeomorph.addLeft a).image_interior]
    exact iA.image _
  have Vn := cor3_actual_interior_body_nontrivial hd V Vi
  obtain ⟨x, hx⟩ := Vn.nonempty
  have opp : -x ∈ V := hVn ▸ neg_mem_neg.mpr hx
  have origin : 0 ∈ V := by
    have leg := Vv hx opp (a:=(1 / 2 : ℝ)) (b:=(1 / 2 : ℝ)) (by norm_num) (by norm_num) (by
      norm_num)
    simpa only [smul_neg, add_neg_cancel] using leg
  have inv (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) : Q '' V = V := by
    obtain ⟨s, hs⟩ := tQ Q
    let v := Q a + s-a
    have E : Q '' V = physicalTranslate v V := by
      change Q '' physicalTranslate a A = physicalTranslate v (physicalTranslate a A)
      rw [cor3_orthogonal_translate, hs, cor3_translate_comp, cor3_translate_comp]
      dsimp only [v]
      rw [sub_add_cancel]
    have EqN : -(Q '' V) = Q '' (-V) := by
      rw [← image_neg_eq_neg, ← image_neg_eq_neg, image_image, image_image]
      exact image_congr (fun x _ ↦ (Q.map_neg x).symm)
    have N : -(Q '' V) = Q '' V := EqN.trans (congrArg (fun S ↦ Q '' S) hVn)
    rw [E, cor3_neg_translate, hVn] at N
    have htr : physicalTranslate (v + v) V = V := calc
      physicalTranslate (v + v) V = physicalTranslate v (physicalTranslate v V) :=
        (cor3_translate_comp V v v).symm
      _ = physicalTranslate v (physicalTranslate (-v) V) := congrArg (physicalTranslate v) N.symm
      _ = physicalTranslate (v + (-v)) V := cor3_translate_comp V v (-v)
      _ = V := by rw [add_neg_cancel, cor3_translate_zero]
    have h₂ := cor3_no_nonzero_period V Vc Vn.nonempty htr
    have h₂' : (2 : ℝ) • v = 0 := by simpa only [two_smul] using h₂
    have v₀ := (smul_eq_zero.1 h₂').resolve_left (by norm_num)
    rw [E, v₀, cor3_translate_zero]
  obtain ⟨r, hr, ball⟩ := cor3_actual_fixed_orthogonal_is_ball V Vc Vv Vn origin inv
  apply hn
  refine ⟨-a, r, hr, ?_⟩
  have e : physicalTranslate (-a) V = A := by
    change physicalTranslate (-a) (physicalTranslate a A) = A
    rw [cor3_translate_comp, neg_add_cancel, cor3_translate_zero]
  rw [← e, ball]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change dist (-a + z) (-a) ≤ r
    calc
      _ = dist (-a + z) (-a + 0) := by rw [add_zero]
      _ = dist z 0 := dist_add_left _ _ _
      _ ≤ r := hz
  · intro hy
    refine ⟨a + y, ?_, neg_add_cancel_left a y⟩
    change dist (a + y) 0 ≤ r
    have he : (0 : PhysicalSpace d) = a + (-a) := (add_neg_cancel a).symm
    rw [he, dist_add_left]
    exact hy

end C181Broader
