/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/-! # CH right derivative thresholds -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws.DL

/-- Corwin–Hammond Definition 5.4 motivates this analytic result: the Lean
derivation identifies the secant limit with the supremum of forward secants.
It uses extended-real slopes and the guarded endpoint interval `Ioc x b`; the
source-facing identification is a separate later gate. The point `x` lies in
`Ico a b` and `g` is concave on `Icc a b`. -/
theorem ch_rightDerivative_iff_eq_sSup_slope {a b x : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc a b) g) (hx : x ∈ Ico a b) (d : EReal) :
    Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d) ↔
      d = sSup ((fun y : ℝ => (slope g x y : EReal)) '' Ioc x b) := by
  let F : ℝ → EReal := fun y => (slope g x y : EReal)
  have hxmem : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  -- Concavity makes forward secants antitone.
  have hanti : AntitoneOn F (Ioc x b) := by
    intro y hy z hz hyz
    change (slope g x z : EReal) ≤ (slope g x y : EReal)
    exact_mod_cast hg.antitoneOn_slope_gt hxmem ⟨⟨hx.1.trans hy.1.le, hy.2⟩, hy.1⟩
      ⟨⟨hx.1.trans hz.1.le, hz.2⟩, hz.1⟩ hyz
  -- Replacing the right endpoint by an interior point preserves the supremum.
  have hsup : sSup (F '' Ioo x b) = sSup (F '' Ioc x b) := by
    apply le_antisymm
    · exact sSup_le_sSup (Set.image_mono Ioo_subset_Ioc_self)
    · apply sSup_le
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hxz, hzy⟩ := exists_between hy.1
      exact le_trans (hanti ⟨hxz, hzy.le.trans hy.2⟩ hy hzy.le)
        (le_sSup ⟨z, ⟨hxz, hzy.trans_le hy.2⟩, rfl⟩)
  -- The monotone one-sided limit is this supremum.
  have hlim : Tendsto F (𝓝[Ioc x b] x) (𝓝 (sSup (F '' Ioc x b))) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hx.2, ← hsup]
    exact (hanti.mono Ioo_subset_Ioc_self).tendsto_nhdsWithin_Ioo_right
      (nonempty_Ioo.mpr hx.2) (OrderTop.bddAbove _)
  constructor
  · intro h
    exact tendsto_nhds_unique' (by rw [nhdsWithin_Ioc_eq_nhdsGT hx.2]; infer_instance) h hlim
  · rintro rfl
    exact hlim

/-- Corwin–Hammond Definition 5.4 motivates this analytic result: the Lean
derivation identifies the guarded threshold infimum and supremum, with inserted
endpoint conventions, as the earliest and latest tilted maximizers. It uses
extended-real slopes and the guarded endpoint interval `Ioc x b`; the
source-facing identification is a separate later gate. -/
theorem ch_derivativeThresholds_eq_tilted_extrema {a b K l r : ℝ}
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc a b) g)
    (hl : IsLeast {x : ℝ | x ∈ Icc a b ∧
      IsMaxOn (fun y : ℝ => g y - K * y) (Icc a b) x} l)
    (hr : IsGreatest {x : ℝ | x ∈ Icc a b ∧
      IsMaxOn (fun y : ℝ => g y + K * y) (Icc a b) x} r) :
    let D := fun (x : ℝ) (d : EReal) =>
      Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d)
    sInf (insert b {x : ℝ | x ∈ Ico a b ∧
      ∃ d : EReal, D x d ∧ d ≤ (K : EReal)}) = l ∧
    sSup (insert a {x : ℝ | x ∈ Ico a b ∧
      ∃ d : EReal, D x d ∧ ((-K : ℝ) : EReal) ≤ d}) = r := by
  let L : Set ℝ := insert b {x : ℝ | x ∈ Ico a b ∧
    ∃ d : EReal, Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d) ∧ d ≤ (K :
      EReal)}
  let R : Set ℝ := insert a {x : ℝ | x ∈ Ico a b ∧
    ∃ d : EReal, Tendsto (fun y : ℝ => (slope g x y : EReal)) (𝓝[Ioc x b] x) (𝓝 d) ∧ ((-K : ℝ) :
      EReal) ≤ d}
  change sInf L = l ∧ sSup R = r
  -- Before the earliest maximizer, its secant is strictly above the tilt.
  have hL : ∀ x ∈ L, l ≤ x := by
    intro x hx
    rcases hx with rfl | ⟨hxi, d, hd, hdK⟩
    · exact hl.1.1.2
    · by_contra h
      have hxl : x < l := lt_of_not_ge h
      have hxmem : x ∈ Icc a b := ⟨hxi.1, hxi.2.le⟩
      have hstrict : g x - K * x < g l - K * l := by
        have hle := hl.1.2 hxmem
        have hne : g x - K * x ≠ g l - K * l := by
          intro heq
          have hm : IsMaxOn (fun y : ℝ => g y - K * y) (Icc a b) x := by
            intro y hy
            change g y - K * y ≤ g x - K * x
            rw [heq]
            exact hl.1.2 hy
          exact (not_le_of_gt hxl) (hl.2 ⟨hxmem, hm⟩)
        exact lt_of_le_of_ne hle hne
      have hs : K < slope g x l := by
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hxl)]
        nlinarith
      have hd' := (ch_rightDerivative_iff_eq_sSup_slope hg hxi d).mp hd
      have hle : (slope g x l : EReal) ≤ d := by
        rw [hd']
        exact le_sSup ⟨l, ⟨hxl, hl.1.1.2⟩, rfl⟩
      have : (K : EReal) < (slope g x l : EReal) := by exact_mod_cast hs
      exact (not_lt_of_ge (hle.trans hdK)) this
  -- At the earliest maximizer, every forward secant is at most the tilt.
  have hlL : l ∈ L := by
    by_cases hlb : l = b
    · exact Or.inl hlb
    · right
      have hli : l ∈ Ico a b := ⟨hl.1.1.1, lt_of_le_of_ne hl.1.1.2 hlb⟩
      refine ⟨hli, sSup ((fun y : ℝ => (slope g l y : EReal)) '' Ioc l b), ?_, ?_⟩
      · exact (ch_rightDerivative_iff_eq_sSup_slope hg hli _).mpr rfl
      · apply sSup_le
        rintro _ ⟨y, hy, rfl⟩
        have hmax := hl.1.2 ⟨hl.1.1.1.trans hy.1.le, hy.2⟩
        change g y - K * y ≤ g l - K * l at hmax
        have hs : slope g l y ≤ K := by
          rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy.1)]
          nlinarith
        change (slope g l y : EReal) ≤ (K : EReal)
        exact_mod_cast hs
  -- After the latest maximizer, one backward secant uniformly bounds all forward secants.
  have hR : ∀ x ∈ R, x ≤ r := by
    intro x hx
    rcases hx with rfl | ⟨hxi, d, hd, hdK⟩
    · exact hr.1.1.1
    · by_contra h
      have hrx : r < x := lt_of_not_ge h
      have hxmem : x ∈ Icc a b := ⟨hxi.1, hxi.2.le⟩
      have hstrict : g x + K * x < g r + K * r := by
        have hle := hr.1.2 hxmem
        have hne : g x + K * x ≠ g r + K * r := by
          intro heq
          have hm : IsMaxOn (fun y : ℝ => g y + K * y) (Icc a b) x := by
            intro y hy
            change g y + K * y ≤ g x + K * x
            rw [heq]
            exact hr.1.2 hy
          exact (not_le_of_gt hrx) (hr.2 ⟨hxmem, hm⟩)
        exact lt_of_le_of_ne hle hne
      have hs : slope g r x < -K := by
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hrx)]
        nlinarith
      have hbound : d ≤ (slope g r x : EReal) := by
        rw [(ch_rightDerivative_iff_eq_sSup_slope hg hxi d).mp hd]
        apply sSup_le
        rintro _ ⟨y, hy, rfl⟩
        have hsec := hg.slope_anti_adjacent hr.1.1
          ⟨hxi.1.trans hy.1.le, hy.2⟩ hrx hy.1
        rw [← slope_def_field, ← slope_def_field] at hsec
        change (slope g x y : EReal) ≤ (slope g r x : EReal)
        exact_mod_cast hsec
      have : (slope g r x : EReal) < ((-K : ℝ) : EReal) := by exact_mod_cast hs
      exact (not_lt_of_ge (hdK.trans hbound)) this
  -- Every point before the latest maximizer has a sufficiently large secant to it.
  have hRbelow : ∀ x, a ≤ x → x < r → x ∈ R := by
    intro x hax hxr
    have hxi : x ∈ Ico a b := ⟨hax, hxr.trans_le hr.1.1.2⟩
    right
    refine ⟨hxi, sSup ((fun y : ℝ => (slope g x y : EReal)) '' Ioc x b), ?_, ?_⟩
    · exact (ch_rightDerivative_iff_eq_sSup_slope hg hxi _).mpr rfl
    · have hmax := hr.1.2 ⟨hax, hxi.2.le⟩
      change g x + K * x ≤ g r + K * r at hmax
      have hs : -K ≤ slope g x r := by
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxr)]
        nlinarith
      have hs' : ((-K : ℝ) : EReal) ≤ (slope g x r : EReal) := by exact_mod_cast hs
      exact hs'.trans (le_sSup ⟨r, ⟨hxr, hr.1.1.2⟩, rfl⟩)
  constructor
  · exact le_antisymm (csInf_le ⟨l, hL⟩ hlL) (le_csInf ⟨l, hlL⟩ hL)
  · apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨a, Or.inl rfl⟩ hR
    intro w hw
    by_cases hwa : w < a
    · exact ⟨a, Or.inl rfl, hwa⟩
    · obtain ⟨x, hwx, hxr⟩ := exists_between (max_lt (lt_of_le_of_lt (le_of_not_gt hwa) hw) hw)
      exact ⟨x, hRbelow x ((le_max_left a w).trans hwx.le) hxr,
        (le_max_right a w).trans_lt hwx⟩

end PathLaws.DL
