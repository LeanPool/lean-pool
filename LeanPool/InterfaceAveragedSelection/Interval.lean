/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Basic

/-! # Interval readouts

Interval effective-fitness readouts intersected
with the feasible range above the interface fitness
and at or below the sharp fitness force sharp
recovered-width bounds: the lower bound is cut at
zero, never a raw negative inverse above sharp,
endpoints and every width between are attained by
feasible readouts, and disjoint recovered intervals
falsify a common width with errors included. The
width law behind the readout is derived from
measure averaging in Basic. Candidate only, no
added numbers, declared inputs only.
-/

namespace LeanPool.InterfaceAveragedSelection

public section

theorem recSigma_sub {a c H x y : Rat} (hx : x ≠ c)
    (hy : y ≠ c) :
    recSigma a c H x - recSigma a c H y
      = H * (a - c) * (y - x) / ((x - c) * (y - c)) := by
  unfold recSigma; grind

theorem recSigma_strict_antitone {a c H r1 r2 : Rat}
    (hca : c < a) (hH : 0 < H) (h1 : c < r1)
    (h : r1 < r2) :
    recSigma a c H r2 < recSigma a c H r1 := by
  have e := recSigma_sub (a := a) (c := c) (H := H)
    (x := r1) (y := r2) (by grind) (by grind)
  have hpos : (0:Rat)
      < H * (a - c) * (r2 - r1) / ((r1 - c) * (r2 - c)) :=
    div_pos_of_pos
      (Rat.mul_pos (Rat.mul_pos hH (by grind)) (by grind))
      (Rat.mul_pos (by grind) (by grind))
  grind

theorem recSigma_nonneg_iff {a c H r : Rat} (hH : 0 < H)
    (hr : c < r) : 0 ≤ recSigma a c H r ↔ r ≤ a := by
  unfold recSigma
  rw [le_div_iff_of_pos (by grind : (0:Rat) < r - c)]
  constructor <;> intro h
  · apply Classical.byContradiction; intro hcon
    have hneg : H * (a - r) < 0 := by
      have hh := Rat.mul_lt_mul_of_pos_left
        (show a - r < 0 by grind) hH
      grind
    grind
  · have hh := Rat.mul_le_mul_of_nonneg_left
      (show (0:Rat) ≤ a - r by grind) (by grind : (0:Rat) ≤ H)
    grind

theorem effFit_antitone_le {a c H s1 s2 : Rat}
    (hca : c ≤ a) (hH : 0 < H) (h1 : 0 ≤ s1)
    (h : s1 ≤ s2) : effFit a c H s2 ≤ effFit a c H s1 := by
  by_cases he : s1 = s2
  · subst he; grind
  · by_cases hca' : c = a
    · subst hca'
      rw [effFit_eq (by grind : H + s2 ≠ 0),
        effFit_eq (by grind : H + s1 ≠ 0)]
      have hd1 : H + s2 ≠ 0 := by grind
      have hd2 : H + s1 ≠ 0 := by grind
      grind
    · have hlt : s1 < s2 := by grind
      have := effFit_antitone (by grind : c < a) hH h1 hlt
      grind

theorem balance_antitone_le {a b c H s1 s2 : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a)
    (hH : 0 < H) (h1 : 0 ≤ s1) (h : s1 ≤ s2) :
    balanceShare a b c H s2 ≤ balanceShare a b c H s1 := by
  have he1 : (0:Rat) < effFit a c H s1 :=
    effFit_pos ha hc hH h1
  have he2 : (0:Rat) < effFit a c H s2 :=
    effFit_pos ha hc hH (by grind)
  have hle : effFit a c H s2 ≤ effFit a c H s1 :=
    effFit_antitone_le hca hH h1 h
  unfold balanceShare
  rw [div_le_div_of_pos (by grind) (by grind)]
  have hh := Rat.mul_le_mul_of_nonneg_right hle
    (by grind : (0:Rat) ≤ b)
  grind

theorem interval_bounds_of_readout {a c H sigma lo hi : Rat}
    (hca : c < a) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo : c < lo) (h1 : lo ≤ effFit a c H sigma)
    (h2 : effFit a c H sigma ≤ hi) :
    max 0 (recSigma a c H hi) ≤ sigma ∧
    sigma ≤ recSigma a c H lo := by
  have heff : c < effFit a c H sigma :=
    effFit_gt_interface hca hH hs
  have hrec : recSigma a c H (effFit a c H sigma) = sigma :=
    recSigma_effFit (by grind) (by grind) (by grind)
  have hupper : sigma ≤ recSigma a c H lo := by
    have hh := recSigma_antitone hca hH hlo h1
    rw [hrec] at hh; exact hh
  have hlower : recSigma a c H hi ≤ sigma := by
    have hh := recSigma_antitone hca hH heff h2
    rw [hrec] at hh; exact hh
  constructor
  · grind
  · exact hupper

theorem interval_attains {a c H lo hi w : Rat}
    (hca : c < a) (hH : 0 < H) (hlo : c < lo)
    (_hlohi : lo ≤ hi)
    (hw1 : max 0 (recSigma a c H hi) ≤ w)
    (hw2 : w ≤ recSigma a c H lo) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ c < r ∧ r ≤ a ∧
      recSigma a c H r = w := by
  have hw0 : (0:Rat) ≤ w := by grind
  refine ⟨effFit a c H w, ?_, ?_,
    effFit_gt_interface hca hH hw0,
    effFit_le_sharp (by grind) hH hw0,
    recSigma_effFit (by grind) (by grind) (by grind)⟩
  · apply Classical.byContradiction; intro hcon
    have hlt : effFit a c H w < lo := by grind
    have heff : c < effFit a c H w :=
      effFit_gt_interface hca hH hw0
    have hh := recSigma_strict_antitone hca hH heff hlt
    rw [recSigma_effFit (by grind) (by grind) (by grind)] at hh
    grind
  · apply Classical.byContradiction; intro hcon
    have hlt : hi < effFit a c H w := by grind
    have hhi : c < hi := by grind
    have hh := recSigma_strict_antitone hca hH hhi hlt
    rw [recSigma_effFit (by grind) (by grind) (by grind)] at hh
    grind

/-! ## Main declarations -/

theorem interval_readout_bounds :
    ∀ {a c H lo hi : Rat}
    (_hca : c < a) (_hH : 0 < H) (_hlo : c < lo)
    (_hlohi : lo ≤ hi) (_hfeas : lo ≤ a),
    (∀ sigma, 0 ≤ sigma → lo ≤ effFit a c H sigma →
      effFit a c H sigma ≤ hi →
      max 0 (recSigma a c H hi) ≤ sigma ∧
      sigma ≤ recSigma a c H lo) ∧
    (∀ w, max 0 (recSigma a c H hi) ≤ w →
      w ≤ recSigma a c H lo →
      ∃ r, lo ≤ r ∧ r ≤ hi ∧ c < r ∧ r ≤ a ∧
        recSigma a c H r = w) ∧
    (hi ≤ a → recSigma a c H lo - recSigma a c H hi
      = H * (a - c) * (hi - lo) / ((lo - c) * (hi - c))) ∧
    (a ≤ hi → max 0 (recSigma a c H hi) = 0) ∧
    (a ≤ hi → ∃ r, lo ≤ r ∧ r ≤ hi ∧ c < r ∧ r ≤ a ∧
      recSigma a c H r = 0) := by
  intro a c H lo hi hca hH hlo hlohi hfeas
  refine ⟨fun sigma hs h1 h2 =>
      interval_bounds_of_readout hca hH hs hlo h1 h2,
    fun w hw1 hw2 => interval_attains hca hH hlo hlohi hw1 hw2,
    fun _ => recSigma_sub (by grind) (by grind), ?_, ?_⟩
  · intro hhi
    have hrec : recSigma a c H hi ≤ 0 := by
      by_cases he : hi = a
      · unfold recSigma; rw [he]; grind
      · have hlt : a < hi := by grind
        have hh := recSigma_strict_antitone hca hH hca hlt
        have e : recSigma a c H a = 0 := by
          unfold recSigma; grind
        rw [e] at hh; grind
    grind
  · intro hhi
    refine ⟨a, hfeas, hhi, hca, by grind, ?_⟩
    unfold recSigma; grind

theorem interval_width_bounds :
    ∀ {a b c H x y sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c ≤ a) (_hH : 0 < H) (_hx : 0 ≤ x)
    (_h1 : x ≤ sigma) (_h2 : sigma ≤ y),
    effFit a c H y ≤ effFit a c H sigma ∧
    effFit a c H sigma ≤ effFit a c H x ∧
    fitRatio a b c H y ≤ fitRatio a b c H sigma ∧
    fitRatio a b c H sigma ≤ fitRatio a b c H x ∧
    balanceShare a b c H y ≤ balanceShare a b c H sigma ∧
    balanceShare a b c H sigma ≤ balanceShare a b c H x ∧
    selMargin a b c H y ≤ selMargin a b c H sigma ∧
    selMargin a b c H sigma ≤ selMargin a b c H x ∧
    widthMargin a b c H y ≤ widthMargin a b c H sigma ∧
    widthMargin a b c H sigma ≤ widthMargin a b c H x := by
  intro a b c H x y sigma ha hb hc hca hH hx h1 h2
  have hs : (0:Rat) ≤ sigma := by grind
  have he1 := effFit_antitone_le hca hH hs h2
  have he2 := effFit_antitone_le hca hH hx h1
  refine ⟨he1, he2, ?_, ?_,
    balance_antitone_le ha hb hc hca hH hs h2,
    balance_antitone_le ha hb hc hca hH hx h1,
    by unfold selMargin; grind, by unfold selMargin; grind,
    by unfold widthMargin; grind, by unfold widthMargin; grind⟩
  · unfold fitRatio
    rw [div_le_div_same_pos hb]; exact he1
  · unfold fitRatio
    rw [div_le_div_same_pos hb]; exact he2

theorem interval_common_width :
    ∀ {a1 a2 c H sigma lo1 hi1 lo2 hi2 : Rat}
    (_hca1 : c < a1) (_hca2 : c < a2) (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_hlo1 : c < lo1) (_hlo2 : c < lo2)
    (_ha1 : lo1 ≤ effFit a1 c H sigma)
    (_hb1 : effFit a1 c H sigma ≤ hi1)
    (_ha2 : lo2 ≤ effFit a2 c H sigma)
    (_hb2 : effFit a2 c H sigma ≤ hi2),
    max 0 (recSigma a1 c H hi1) ≤ sigma ∧
    sigma ≤ recSigma a1 c H lo1 ∧
    max 0 (recSigma a2 c H hi2) ≤ sigma ∧
    sigma ≤ recSigma a2 c H lo2 ∧
    max 0 (recSigma a1 c H hi1) ≤ recSigma a2 c H lo2 ∧
    max 0 (recSigma a2 c H hi2) ≤ recSigma a1 c H lo1 := by
  intro a1 a2 c H sigma lo1 hi1 lo2 hi2 hca1 hca2 hH hs
    hlo1 hlo2 ha1 hb1 ha2 hb2
  have b1 := interval_bounds_of_readout hca1 hH hs hlo1 ha1 hb1
  have b2 := interval_bounds_of_readout hca2 hH hs hlo2 ha2 hb2
  exact ⟨b1.1, b1.2, b2.1, b2.2, by grind, by grind⟩
