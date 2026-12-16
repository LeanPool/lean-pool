/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks

/-! Selection of short charged options with the required labels (pl:4280–4286). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem strict_arrival_succ_le {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} (J : Cls) (y w : ℤ) :
    arrival μ t L pr J ω (i + 1) w ≤
      arrival μ t L pr J ω i y + layerKernel μ t L i ω y w :=
  iInf_le _ y

/-- A low charged cost at an exit can be approached through an entrance with the same label. -/
theorem strict_charged_crossing_lt_of_selected {μ : PtNorm 1} {t : ℝ} {L i : ℕ}
    {pr : LayerProblem} {ω : Config 1} {b : ℝ} {w : ℤ} {H : EReal} {r : ℝ}
    (hi : 1 ≤ i) (hHbot : H ≠ ⊥) (hHtop : H ≠ ⊤)
    (hstrict : arrival μ t L pr .A ω (i + 1) w ≠ arrival μ t L pr .B ω (i + 1) w + (b : EReal))
    (h : classMin μ t L pr ω (i + 1) b w + H < (r : EReal)) :
    ∃ y : ℤ, (LabelOne μ t L pr ω i b y ↔ LabelOne μ t L pr ω (i + 1) b w) ∧
      classMin μ t L pr ω i b y + layerKernel μ t L i ω y w + H < (r : EReal) := by
  let A (y : ℤ) := arrival μ t L pr .A ω i y
  let B (y : ℤ) := arrival μ t L pr .B ω i y
  let K (y : ℤ) := layerKernel μ t L i ω y w
  have ha : arrival μ t L pr .A ω (i + 1) w = ⨅ y, A y + K y := rfl
  have hb : arrival μ t L pr .B ω (i + 1) w = ⨅ y, B y + K y := rfl
  have hlabel {j : ℕ} (hj : 1 ≤ j) (y : ℤ) :
      LabelOne μ t L pr ω j b y ↔
        arrival μ t L pr .A ω j y < arrival μ t L pr .B ω j y + (b : EReal) := by
    have hn : j ≠ 0 := by omega
    exact ⟨fun h => (h.resolve_left fun h' => hn h'.1).2, fun h => Or.inr ⟨hn, h⟩⟩
  have hsub {v : EReal} : v < (r : EReal) - H ↔ v + H < (r : EReal) :=
    EReal.lt_sub_iff_add_lt (.inl hHbot) (.inl hHtop)
  by_cases hw : LabelOne μ t L pr ω (i + 1) b w
  · have hs := (hlabel (by omega) w).mp hw
    have hval : arrival μ t L pr .A ω (i + 1) w + H < (r : EReal) := by
      simpa only [classMin, min_eq_left hs.le] using h
    have hboth : arrival μ t L pr .A ω (i + 1) w <
        min (arrival μ t L pr .B ω (i + 1) w + (b : EReal))
          ((r : EReal) - H) := lt_min hs (hsub.mpr hval)
    rw [ha] at hboth
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hboth
    have hgood : A y < B y + (b : EReal) := by
      by_contra! hbad
      have hB := add_le_add (strict_arrival_succ_le (μ := μ) (t := t) (L := L) (i := i) (pr :=
        pr) (ω := ω) .B y w)
        (le_refl (b : EReal))
      have hc : B y + K y + (b : EReal) = B y + (b : EReal) + K y := add_right_comm ..
      rw [hc] at hB
      exact (lt_min_iff.mp hy).1.not_ge (hB.trans (add_le_add hbad le_rfl))
    refine ⟨y, iff_of_true ((hlabel hi y).mpr hgood) hw, ?_⟩
    rw [show classMin μ t L pr ω i b y = A y from min_eq_left hgood.le]
    exact hsub.mp (lt_min_iff.mp hy).2
  · have hs : arrival μ t L pr .B ω (i + 1) w + (b : EReal) <
        arrival μ t L pr .A ω (i + 1) w :=
      lt_of_le_of_ne (le_of_not_gt fun h' => hw ((hlabel (by omega) w).mpr h')) hstrict.symm
    have hval : arrival μ t L pr .B ω (i + 1) w + (b : EReal) + H < (r : EReal) := by
      simpa only [classMin, min_eq_right hs.le] using h
    have hbase : arrival μ t L pr .B ω (i + 1) w + (b : EReal) =
        ⨅ y, B y + (b : EReal) + K y := by
      rw [hb, options_iInf_add_coe]
      exact iInf_congr fun y => add_right_comm ..
    have hboth : arrival μ t L pr .B ω (i + 1) w + (b : EReal) <
        min (arrival μ t L pr .A ω (i + 1) w)
          ((r : EReal) - H) := lt_min hs (hsub.mpr hval)
    rw [hbase] at hboth
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hboth
    have hgood : ¬A y < B y + (b : EReal) := by
      intro hbad
      have hA := strict_arrival_succ_le (μ := μ) (t := t) (L := L) (i := i) (pr := pr) (ω :=
        ω) .A y w
      exact (lt_min_iff.mp hy).1.not_ge (hA.trans (add_le_add hbad.le le_rfl))
    refine ⟨y, iff_of_false (fun h' => hgood ((hlabel hi y).mp h')) hw, ?_⟩
    rw [show classMin μ t L pr ω i b y = B y + (b : EReal) from min_eq_right (le_of_not_gt hgood)]
    exact hsub.mp (lt_min_iff.mp hy).2

/-- A strictly subthreshold plus value has a subthreshold option minimum with equal labels
at both ends of the crossing. -/
theorem strict_exists_plus_optionMin_of_lt {μ : PtNorm 1} {t : ℝ} {L d : ℕ}
    {pr : LayerProblem} {ω : RSample} {i : ℕ} {b r : ℝ} (hi : 1 ≤ i)
    (hstrict : ∀ w : ℤ, arrival μ t L pr .A (primaryField ω) (i + 1) w ≠
      arrival μ t L pr .B (primaryField ω) (i + 1) w + (b : EReal))
    (hH : ∀ w : ℤ, continuation μ t L pr (primaryField ω) (i + 1) w ≠ ⊥ ∧
      continuation μ t L pr (primaryField ω) (i + 1) w ≠ ⊤)
    (h : vPlus μ t L d pr ω i b < (r : EReal)) :
    ∃ (y w : ℤ),
      (LabelOne μ t L pr (primaryField ω) i b y ↔ LabelOne μ t L pr (primaryField ω) (i + 1) b w) ∧
      classMin μ t L pr (primaryField ω) i b y + layerKernel μ t L i (primaryField ω) y w +
        continuation μ t L pr (primaryField ω) (i + 1)
          (w - labelShift μ t L d pr (primaryField ω) (i + 1) b w) < (r : EReal) := by
  rw [vPlus, dispMin] at h
  obtain ⟨w, hw⟩ := iInf_lt_iff.mp h
  obtain ⟨y, hlabels, hy⟩ := strict_charged_crossing_lt_of_selected hi (hH _).1 (hH _).2 (hstrict w)
    hw
  exact ⟨y, w, hlabels, hy⟩

end FPPCurvature
