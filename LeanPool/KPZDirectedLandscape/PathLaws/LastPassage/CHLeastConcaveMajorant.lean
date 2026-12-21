/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # CH least concave majorant -/

@[expose] public section
noncomputable section

namespace PathLaws.DL

-- Lowering an extreme point preserves concavity, including zero weights.
private theorem concave_update_extreme {s : Set ℝ} {g : ℝ → ℝ} {e v : ℝ}
    (hg : ConcaveOn ℝ s g) (hv : v ≤ g e)
    (he : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → a * x + b * y = e →
      (a = 0 ∨ x = e) ∧ (b = 0 ∨ y = e)) :
    ConcaveOn ℝ s (Function.update g e v) := by
  classical
  refine ⟨hg.1, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * Function.update g e v x + b * Function.update g e v y ≤
    Function.update g e v (a * x + b * y)
  by_cases h : a * x + b * y = e
  · obtain ⟨hx', hy'⟩ := he hx hy ha hb hab h
    rw [h, Function.update_self]
    rcases hx' with ha0 | rfl <;> rcases hy' with hb0 | rfl
    · simp only [ha0, hb0, add_zero] at hab
      norm_num at hab
    · simp only [ha0, zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul, Function.update_self]
    · simp only [hb0, zero_mul, add_zero] at hab ⊢
      rw [hab, one_mul, Function.update_self]
    · simp only [Function.update_self]
      calc
        a * v + b * v = (a + b) * v := by ring
        _ = v := by rw [hab, one_mul]
        _ ≤ v := le_rfl
  · rw [Function.update_of_ne h]
    have hx' : Function.update g e v x ≤ g x := by
      by_cases hxe : x = e
      · subst x; simpa using hv
      · simp [hxe]
    have hy' : Function.update g e v y ≤ g y := by
      by_cases hye : y = e
      · subst y; simpa using hv
      · simp [hye]
    have hconc := hg.2 hx hy ha hb hab
    dsimp only [smul_eq_mul] at hconc
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx'), mul_nonneg hb (sub_nonneg.mpr hy')]

/-- Endpoint contact in Definition 5.3: a least concave majorant meets its floor. -/
theorem ch_leastConcaveMajorant_endpoints {l r : ℝ} (hlr : l < r)
    (f g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Icc l r) g)
    (hfg : ∀ t ∈ Set.Icc l r, f t ≤ g t)
    (hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Set.Icc l r) u →
      (∀ t ∈ Set.Icc l r, f t ≤ u t) →
      ∀ t ∈ Set.Icc l r, g t ≤ u t) :
    g l = f l ∧ g r = f r := by
  classical
  have hl : l ∈ Set.Icc l r := ⟨le_rfl, hlr.le⟩
  have hr : r ∈ Set.Icc l r := ⟨hlr.le, le_rfl⟩
  -- A positive weight on a nonendpoint puts the combination inside the interval.
  have he (e : ℝ) (hleft : e = l ∨ e = r) :
      ∀ ⦃x⦄, x ∈ Set.Icc l r → ∀ ⦃y⦄, y ∈ Set.Icc l r → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → a * x + b * y = e →
      (a = 0 ∨ x = e) ∧ (b = 0 ∨ y = e) := by
    intro x hx y hy a b ha hb hab h
    have hh : a * (x - e) + b * (y - e) = 0 := by
      nlinarith [congrArg (fun z : ℝ => z * e) hab]
    rcases hleft with rfl | rfl
    · have hx0 : a * (x - e) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.1), mul_nonneg hb (sub_nonneg.mpr hy.1)]
      have hy0 : b * (y - e) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.1), mul_nonneg hb (sub_nonneg.mpr hy.1)]
      exact ⟨(mul_eq_zero.mp hx0).imp id (sub_eq_zero.mp),
        (mul_eq_zero.mp hy0).imp id (sub_eq_zero.mp)⟩
    · have hx0 : a * (x - e) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]
      have hy0 : b * (y - e) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg hb (sub_nonneg.mpr hy.2)]
      exact ⟨(mul_eq_zero.mp hx0).imp id (sub_eq_zero.mp),
        (mul_eq_zero.mp hy0).imp id (sub_eq_zero.mp)⟩
  -- Each updated function still dominates the floor, so leastness gives contact.
  have contact (e : ℝ) (he' : e ∈ Set.Icc l r) (hex : e = l ∨ e = r) : g e = f e := by
    have hc := concave_update_extreme hg (hfg e he') (he e hex)
    have hm : ∀ t ∈ Set.Icc l r, f t ≤ Function.update g e (f e) t := by
      intro t ht
      by_cases h : t = e
      · subst t; simp
      · simpa [Function.update_of_ne h] using hfg t ht
    have hle := hleast _ hc hm e he'
    simp only [Function.update_self] at hle
    exact le_antisymm hle (hfg e he')
  exact ⟨contact l hl (Or.inl rfl), contact r hr (Or.inr rfl)⟩

/-- Definition 5.3 and (36): a Lipschitz least concave majorant bounds the floor
by the two endpoint slopes. -/
theorem ch_leastConcaveMajorant_endpoint_bound {l r : ℝ} (hlr : l < r)
    (f g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Icc l r) g)
    (hfg : ∀ t ∈ Set.Icc l r, f t ≤ g t)
    (hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Set.Icc l r) u →
      (∀ t ∈ Set.Icc l r, f t ≤ u t) → ∀ t ∈ Set.Icc l r, g t ≤ u t)
    (K : NNReal) (hLip : LipschitzWith K (fun t : Set.Icc l r => g t))
    (t : ℝ) (ht : t ∈ Set.Icc l r) :
    f t ≤ min (f l + (K : ℝ) * (t - l)) (f r + (K : ℝ) * (r - t)) := by
  obtain ⟨hl, hr⟩ := ch_leastConcaveMajorant_endpoints hlr f g hg hfg hleast
  have h₁ := hLip.le_add_mul ⟨t, ht⟩ ⟨l, ⟨le_rfl, hlr.le⟩⟩
  have h₂ := hLip.le_add_mul ⟨t, ht⟩ ⟨r, ⟨hlr.le, le_rfl⟩⟩
  simp only [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h₁
  simp only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h₂
  rw [hl] at h₁
  rw [hr] at h₂
  exact le_min ((hfg t ht).trans h₁) ((hfg t ht).trans h₂)

end PathLaws.DL
