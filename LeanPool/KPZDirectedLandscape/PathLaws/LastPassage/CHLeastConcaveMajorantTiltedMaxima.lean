/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppingDomainSupport
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! # CH least concave majorant tilted maxima -/

@[expose] public section
noncomputable section

open Set

namespace PathLaws.DL

-- Every affine function is concave on an interval.
private theorem affine_concave (a b c d : ℝ) :
    ConcaveOn ℝ (Icc a b) (fun x => c + d * x) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy p q hp hq hpq
  dsimp only [smul_eq_mul]
  nlinarith [congrArg (fun z : ℝ => z * c) hpq]

/-- The affine comparison used in the contact argument for Corwin–Hammond
Lemma 5.5, equation (30), preserves both extreme tilted maximizers. -/
theorem ch_leastConcaveMajorant_tilted_extrema {a b : ℝ} (hab : a ≤ b)
    (f : C(Icc a b, ℝ)) (g : ℝ → ℝ) (m : ℝ)
    (hfg : ∀ x ∈ Icc a b, f (Set.projIcc a b hab x) ≤ g x)
    (hleast : ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc a b) u →
      (∀ x ∈ Icc a b, f (Set.projIcc a b hab x) ≤ u x) →
      ∀ x ∈ Icc a b, g x ≤ u x) :
    let l := leftSupport hab f (-m)
    let r := rightSupport hab f m
    let S := {x : ℝ | x ∈ Icc a b ∧
      IsMaxOn (fun y : ℝ => g y + m * y) (Icc a b) x}
    IsLeast S (l : ℝ) ∧ IsGreatest S (r : ℝ) ∧
      g (l : ℝ) = f l ∧ g (r : ℝ) = f r := by
  classical
  let l := leftSupport hab f (-m)
  let r := rightSupport hab f m
  let F : ℝ → ℝ := fun x => f (projIcc a b hab x) + m * x
  let H : ℝ := F l
  have hF : Continuous F := f.continuous.comp continuous_projIcc |>.add
    (continuous_const.mul continuous_id)
  have hlmax (x : ℝ) (hx : x ∈ Icc a b) : F x ≤ H := by
    have h := (support_spec hab f (-m)).1 ⟨x, hx⟩
    simp only [neg_mul, sub_neg_eq_add] at h
    simpa only [F, H, l, projIcc_of_mem hab hx, projIcc_of_mem hab l.property] using h
  have hrmax (x : ℝ) (hx : x ∈ Icc a b) : F x ≤ F r := by
    have h := (support_spec hab f m).2.1 ⟨x, hx⟩
    simpa only [F, r, projIcc_of_mem hab hx, projIcc_of_mem hab r.property] using h
  have hrH : F r = H := le_antisymm (hlmax r r.property) (hrmax l l.property)
  -- The constant tilted height is an admissible affine majorant.
  have hupper (x : ℝ) (hx : x ∈ Icc a b) : g x + m * x ≤ H := by
    have hc : ConcaveOn ℝ (Icc a b) (fun y => H + (-m) * y) := affine_concave a b H (-m)
    have hm : ∀ y ∈ Icc a b, f (projIcc a b hab y) ≤ H + (-m) * y := by
      intro y hy
      have h := hlmax y hy
      dsimp only [F] at h
      linarith
    have h := hleast _ hc hm x hx
    linarith
  have hcontact (x : Icc a b) (hx : F x = H) : g x = f x := by
    have h₁ := hfg x x.property
    rw [projIcc_of_mem hab x.property] at h₁
    have h₂ := hupper x x.property
    have he : F x = f x + m * x := by simp only [F, projIcc_of_mem hab x.property]
    linarith
  have hlcontact : g l = f l := hcontact l rfl
  have hrcontact : g r = f r := hcontact r hrH
  have hlG : g l + m * l = H := by
    dsimp only [H, F]
    rw [projIcc_of_mem hab l.property, hlcontact]
  have hrG : g r + m * r = H := by
    rw [hrcontact, ← hrH]
    simp only [F, projIcc_of_mem hab r.property]
  -- A strict compact maximum gap to the left gives a rising affine majorant.
  have left_gap (t : ℝ) (ht : t ∈ Icc a b) (htl : t < l) : g t + m * t < H := by
    obtain ⟨z, htz, hzl⟩ := exists_between htl
    have haz : a < z := lt_of_le_of_lt ht.1 htz
    have hzb : z ≤ b := le_trans hzl.le l.property.2
    obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr haz.le) hF.continuousOn
    have hvab : v ∈ Icc a b := ⟨hv.1, hv.2.trans hzb⟩
    have hgap : F v < H := by
      refine lt_of_le_of_ne (hlmax v hvab) ?_
      intro he
      have hmin := (support_spec hab f (-m)).2.2.1 ⟨v, hvab⟩
      have hmax : ∀ u : Icc a b, f u - (-m) * (u : ℝ) ≤
          f ⟨v, hvab⟩ - (-m) * v := by
        intro u
        have hu := hlmax u u.property
        simp only [F, projIcc_of_mem hab u.property] at hu
        simp only [F, projIcc_of_mem hab hvab] at he
        simp only [neg_mul, sub_neg_eq_add]
        linarith
      have := hmin hmax
      dsimp only [l] at *
      linarith [hv.2]
    let η : ℝ := (H - F v) / (2 * (z - a))
    have heta : 0 < η := div_pos (sub_pos.mpr hgap) (by positivity)
    have hη : η * (z - a) = (H - F v) / 2 := by
      dsimp [η]
      field_simp [ne_of_gt (sub_pos.mpr haz)]
    have hm : ∀ x ∈ Icc a b, f (projIcc a b hab x) ≤
        (H - η * z) + (η - m) * x := by
      intro x hx
      have htop := hlmax x hx
      dsimp only [F] at htop
      by_cases hxz : x ≤ z
      · have hvx := hvmax (show x ∈ Icc a z from ⟨hx.1, hxz⟩)
        change F x ≤ F v at hvx
        dsimp only [F] at hvx
        have hp := mul_nonneg heta.le (sub_nonneg.mpr hx.1)
        nlinarith
      · have hp := mul_nonneg heta.le (sub_nonneg.mpr (le_of_not_ge hxz))
        nlinarith
    have hc := affine_concave a b (H - η * z) (η - m)
    have h := hleast _ hc hm t ht
    have hp := mul_pos heta (sub_pos.mpr htz)
    nlinarith
  -- The symmetric gap to the right gives a falling affine majorant.
  have right_gap (t : ℝ) (ht : t ∈ Icc a b) (hrt : (r : ℝ) < t) : g t + m * t < H := by
    obtain ⟨z, hrz, hzt⟩ := exists_between hrt
    have hzb : z < b := lt_of_lt_of_le hzt ht.2
    have haz : a ≤ z := le_trans r.property.1 hrz.le
    obtain ⟨v, hv, hvmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hzb.le) hF.continuousOn
    have hvab : v ∈ Icc a b := ⟨haz.trans hv.1, hv.2⟩
    have hgap : F v < H := by
      refine lt_of_le_of_ne (hlmax v hvab) ?_
      intro he
      have hmax : ∀ u : Icc a b, f u + m * (u : ℝ) ≤ f ⟨v, hvab⟩ + m * v := by
        intro u
        have hu := hlmax u u.property
        simp only [F, projIcc_of_mem hab u.property] at hu
        simp only [F, projIcc_of_mem hab hvab] at he
        linarith
      have hh := (support_spec hab f m).2.2.2 ⟨v, hvab⟩ hmax
      dsimp only [r] at *
      linarith [hv.1]
    let η : ℝ := (H - F v) / (2 * (b - z))
    have heta : 0 < η := div_pos (sub_pos.mpr hgap) (by positivity)
    have hη : η * (b - z) = (H - F v) / 2 := by
      dsimp [η]
      field_simp [ne_of_gt (sub_pos.mpr hzb)]
    have hm : ∀ x ∈ Icc a b, f (projIcc a b hab x) ≤
        (H + η * z) + (-η - m) * x := by
      intro x hx
      have htop := hlmax x hx
      dsimp only [F] at htop
      by_cases hzx : z ≤ x
      · have hvx := hvmax (show x ∈ Icc z b from ⟨hzx, hx.2⟩)
        change F x ≤ F v at hvx
        dsimp only [F] at hvx
        have hp := mul_nonneg heta.le (sub_nonneg.mpr hx.2)
        nlinarith
      · have hp := mul_nonneg heta.le (sub_nonneg.mpr (le_of_not_ge hzx))
        nlinarith
    have hc := affine_concave a b (H + η * z) (-η - m)
    have h := hleast _ hc hm t ht
    have hp := mul_pos heta (sub_pos.mpr hzt)
    nlinarith
  -- Contact points attain the majorant maximum; the gaps give the tie breaks.
  change IsLeast _ (l : ℝ) ∧ IsGreatest _ (r : ℝ) ∧ _
  refine ⟨⟨⟨l.property, ?_⟩, ?_⟩, ⟨⟨r.property, ?_⟩, ?_⟩, hlcontact, hrcontact⟩
  · intro x hx
    change g x + m * x ≤ g l + m * l
    rw [hlG]
    exact hupper x hx
  · intro x hx
    by_contra h
    have hg := left_gap x hx.1 (lt_of_not_ge h)
    have hm := hx.2 l.property
    change g l + m * l ≤ g x + m * x at hm
    rw [hlG] at hm
    linarith
  · intro x hx
    change g x + m * x ≤ g r + m * r
    rw [hrG]
    exact hupper x hx
  · intro x hx
    by_contra h
    have hg := right_gap x hx.1 (lt_of_not_ge h)
    have hm := hx.2 r.property
    change g r + m * r ≤ g x + m * x at hm
    rw [hrG] at hm
    linarith

end PathLaws.DL
