/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma6_3.Defs
public import LeanPool.PlanarHalvingLines.Packing
public import LeanPool.PlanarHalvingLines.Lemma6_3.Lemma6_2
public import LeanPool.PlanarHalvingLines.Lemma6_3.Dispersed
public import LeanPool.PlanarHalvingLines.Lemma6_3.OtherLeaves

/-! # The segment estimate of Lemma 6.3 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Process Packing LowerBound Rectangles

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

section One

variable {π : Proc N Φ C} (hH : π.Hyp)

open Classical in
theorem over_iff_heavy (l : ℕ) (g : Φ) : Proc.Over hH l g ↔ heavyLab (π.recOf l g).lab := by
  constructor
  · intro ho
    rw [Proc.recOf_over hH l g ho]
    trivial
  · intro h
    by_cases hs : π.selected l g
    · rw [Proc.recOf_sel hH l g hs] at h
      unfold Proc.selRec at h
      split_ifs at h with hr hm
      · simp [heavyLab] at h
      · refine ⟨hs, hm, ?_⟩
        unfold Proc.Reg at hr
        push Not at hr
        exact hr hm
      · simp [heavyLab] at h
    · rw [π.recOf_unsel l g hs] at h
      simp [Proc.recUnsel, heavyLab] at h

variable (π)

open Classical in
theorem recOf_meas {l : ℕ} {g g' : Φ}
    (h : π.model.obs (3 * (l + 1)) g = π.model.obs (3 * (l + 1)) g') : π.recOf l g = π.recOf l g' :=
  (π.hist_succ_inj ((π.obs3_eq (l + 1) g g').1 h)).2.2

open Classical in
/-- The dl given by `π.Dsc (l - 1) g`. -/
def Dl (l : ℕ) (g : Φ) : ℝ := π.Dsc (l - 1) g

open Classical in
/-- The oc given by `1 ≤ l ∧ heavyLab (π.recOf (l - 1) g).lab`. -/
def Oc (l : ℕ) (g : Φ) : Prop := 1 ≤ l ∧ heavyLab (π.recOf (l - 1) g).lab

open Classical in
/-- The numerical good c used in the lemma6 3 estimate. -/
def goodC (α : ℝ) (l : ℕ) (g : Φ) : Prop :=
  Oc π l g ∧ ∃ (x0 y0 : ℝ) (Fs : Finset Φ),
    DispHyp (condH π l g) Fs (Yof π x0 y0) α (π.Cc * Dl π l g / 2)

open Classical in
theorem Dl_meas : MeasR π.model (Dl π) := by
  intro l ω ω' h
  have h' := π.model.toFilt.obs_le (show 3 * (l - 1) ≤ 3 * l by omega) h
  unfold Dl Proc.Dsc
  rw [(π.obs3_eq (l - 1) ω ω').1 h']

open Classical in
theorem Oc_meas : MeasP π.model (Oc π) := by
  intro l ω ω' h
  unfold Oc
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [recOf_meas π h]

open Classical in
theorem good_meas (α : ℝ) : MeasP π.model (goodC π α) := by
  intro l ω ω' h
  have e1 : condH π l ω = condH π l ω' := by
    unfold condH
    rw [(hAt_eq_iff π.model).2 h, π.model.toFilt.am_congr (3 * l) h]
  have e2 : Dl π l ω = Dl π l ω' := Dl_meas π l ω ω' h
  unfold goodC
  rw [e1, e2, Oc_meas π l ω ω' h]

end One

open Classical in
/-- The numerical err eq6 3 used in the lemma6 3 estimate. -/
def errorEq63 (q Cq c3 c5 α ctK Cc δK : ℝ) (n : ℕ) (eNear eSmall X : ℝ) : ℝ :=
  n * ((1 / q) * Real.logb 2 Cq + c5)
    + c3 / 2 * Cc * (δK + eNear + eSmall + δK * ((4 / α) * (1 + (6 / ctK) * X)))

open Classical in
/-- The xpos given by `Ex π (fun g => ∑ l ∈ range n, max (π.model.al l g - π.model.tl l g) 0)`. -/
def Xpos (π : Proc N Φ C) (n : ℕ) : ℝ :=
  Ex π (fun g => ∑ l ∈ range n, max (π.model.al l g - π.model.tl l g) 0)

open Classical in
theorem Dover_le_Osum {π : Proc N Φ C} (hH : π.Hyp) (hδ : 0 < π.δK) (n : ℕ) :
    Dover hH n ≤ ∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
  have hpt : ∀ g, ∑ l ∈ range n, (if Proc.Over hH l g then π.Dsc l g else 0) ≤
      ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
    intro g
    rcases n with _ | m
    · simpa only [Finset.sum_range_zero, zero_add] using hδ.le
    · rw [sum_range_succ, sum_range_succ' (fun l => if Oc π l g then Dl π l g else 0)]
      have e0 : (if Oc π 0 g then Dl π 0 g else 0) = 0 := by simp [Oc]
      have e1 : ∀ l, (if Oc π (l + 1) g then Dl π (l + 1) g else 0) =
          (if Proc.Over hH l g then π.Dsc l g else 0) := by
        intro l
        have : Oc π (l + 1) g ↔ Proc.Over hH l g := by
          unfold Oc; simp only [Nat.add_sub_cancel]
          rw [over_iff_heavy hH]; simp
        by_cases ho : Proc.Over hH l g
        · rw [ite_eq_left (this.2 ho), ite_eq_left ho]; simp [Dl]
        · rw [ite_eq_right (fun h => ho (this.1 h)), ite_eq_right ho]
      rw [e0, add_zero, sum_congr rfl fun l _ => e1 l]
      have hlast : (if Proc.Over hH m g then π.Dsc m g else 0) ≤ π.δK := by
        split_ifs
        · exact π.Dsc_le hδ m g
        · exact hδ.le
      linarith
  unfold Dover Ex
  calc ∑ g, π.μ g * ∑ l ∈ range n, (if Proc.Over hH l g then π.Dsc l g else 0)
      ≤ ∑ g, π.μ g * (∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (π.μ_pos g).le
    _ = ∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0) + π.δK := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, π.μ_sum, one_mul]

open Classical in
theorem eq6_3_proc {π : Proc N Φ C} (hH : π.Hyp) {q Cq Cv C8 : ℝ} (R : π.model.RData q Cq Cv C8)
    (hR : R.rr = π.rr) (hq : 0 < q) (hCq : 1 ≤ Cq) (n : ℕ) (c2 c3 c5 α ctK : ℝ)
    (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2) (hC : 0 ≤ π.Cc) (hδ : 0 < π.δK)
    (hctK : 0 < ctK) (hthr : c2 * (π.Cc * π.δK / 2) < ctK / 6)
    (hL62 : HypL62 π q c2 c3 c5 α) (hDisp : HypDisp π hH α)
    (hnext : ∀ g, ∑ l ∈ range n, (if π.selected l g ∧ π.model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : ℝ)
    (hNear : ∑ g, π.μ g * ∑ l ∈ range n,
      (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) ≤ eNear)
    (hSmall : ∑ g, π.μ g * ∑ l ∈ range n,
      (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g)) then π.Dsc l g else 0)
        ≤ eSmall) :
    (1 / q) * Et π n + (c3 / 2) * π.Cc * Dover hH n
        - errorEq63 q Cq c3 c5 α ctK π.Cc π.δK n eNear eSmall (Xpos π n)
      ≤ Ang π n := by
  have hDsc0 : ∀ l g, 0 ≤ π.Dsc l g := fun l g => π.Dsc_nonneg hδ.le l g
  have hNG : ∑ g, π.model.μ g * ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0)
      ≤ eNear + eSmall := by
    have hpt : ∀ g, ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0) ≤
        ∑ l ∈ range n, (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
        ∑ l ∈ range n, (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
          then π.Dsc l g else 0) := by
      intro g
      set f : ℕ → ℝ := fun l => if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0 with hf
      have hf0 : ∀ l, 0 ≤ f l := fun l => by
        simp only [hf]; split_ifs
        · exact hDsc0 _ _
        · exact le_rfl
      have hstep : ∀ l, f (l + 1) ≤
          (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
          (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
            then π.Dsc l g else 0) := by
        intro l
        have key : Oc π (l + 1) g ∧ ¬ goodC π α (l + 1) g →
            (Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab) ∨
            (Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))) := by
          rintro ⟨⟨_, hheavy⟩, hng⟩
          simp only [Nat.add_sub_cancel] at hheavy
          have ho := (over_iff_heavy hH l g).2 hheavy
          by_contra hcon
          push Not at hcon
          obtain ⟨x0, y0, Fs, hD⟩ := hDisp l g (π.μ_pos g) ho (hcon.1 ho) (hcon.2 ho)
          have hDl : Dl π (l + 1) g = π.Dsc l g := by simp [Dl]
          refine hng ⟨⟨by omega, by simpa using hheavy⟩, x0, y0, Fs, ?_⟩
          rw [hDl]; exact hD
        simp only [hf]
        have hD := hDsc0 l g
        by_cases h1 : Oc π (l + 1) g ∧ ¬ goodC π α (l + 1) g
        · rw [ite_eq_left h1]
          have hDl : Dl π (l + 1) g = π.Dsc l g := by simp [Dl]
          rw [hDl]
          rcases key h1 with h | h
          · rw [ite_eq_left h]; split_ifs <;> linarith
          · rw [ite_eq_left h]; split_ifs <;> linarith
        · rw [ite_eq_right h1]; split_ifs <;> linarith
      calc ∑ l ∈ range n, f l ≤ ∑ l ∈ range (n + 1), f l :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun l _ _ => hf0 l
        _ = ∑ l ∈ range n, f (l + 1) + f 0 := sum_range_succ' f n
        _ ≤ _ := by
          have e0 : f 0 = 0 := by simp [hf, Oc]
          rw [e0, add_zero, ← sum_add_distrib]
          exact sum_le_sum fun l _ => hstep l
    calc ∑ g, π.model.μ g * ∑ l ∈ range n, (if Oc π l g ∧ ¬ goodC π α l g then Dl π l g else 0)
        ≤ ∑ g, π.μ g * (∑ l ∈ range n,
            (if Proc.Over hH l g ∧ ¬ farLab (π.recOf l g).lab then π.Dsc l g else 0) +
          ∑ l ∈ range n, (if Proc.Over hH l g ∧ classMass π l g < (2 : ℝ) ^ (-(2 * π.Dsc l g))
            then π.Dsc l g else 0)) :=
          sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (π.μ_pos g).le
      _ ≤ eNear + eSmall := by
          simp only [mul_add, sum_add_distrib]
          linarith
  have hgood : ∀ l < n, ∀ ω, 0 < π.model.μ ω → goodC π α l ω →
      ∃ (Fs : Finset Φ) (Y : Φ → ℝ),
        DispHyp (fun ω' => if ω' ∈ hAt π.model l ω then π.model.μ ω' / π.model.toFilt.am
            (3 * l) ω else 0) Fs Y α
          (π.Cc * Dl π l ω / 2) := by
    intro l _ ω _ hg
    obtain ⟨_, x0, y0, Fs, hD⟩ := hg
    exact ⟨Fs, Yof π x0 y0, hD⟩
  have hL5 : ∀ l < n, ∀ ω, 0 < π.model.μ ω → goodC π α l ω →
      (∑ ω' ∈ hAt π.model l ω with (2 : ℝ) ^ (-(c2 * (π.Cc * Dl π l ω / 2))) <
          π.model.toFilt.cond (3 * l) ω',
          π.model.μ ω') ≤ α / 4 * π.model.toFilt.am (3 * l) ω →
      (1 / q) * (∑ ω' ∈ hAt π.model l ω, π.model.μ ω' * π.model.tl l ω')
        + (c3 * (π.Cc * Dl π l ω / 2) - c5) * π.model.toFilt.am (3 * l) ω
        ≤ ∑ ω' ∈ hAt π.model l ω, π.model.μ ω' * Real.logb 2 (R.rr (3 * l) ω' / R.rr (3 * l +
            1) ω') := by
    intro l _ ω hω hg h57
    obtain ⟨_, x0, y0, Fs, hD⟩ := hg
    rw [hR]
    have hu : 0 ≤ π.Cc * Dl π l ω / 2 := by
      have := hDsc0 (l - 1) ω
      unfold Dl; positivity
    exact hL62 l ω _ hu hω x0 y0 Fs hD h57
  have hnextO : ∀ g, ∑ l ∈ range n,
      (if Oc π l g ∧ π.model.al l g < ctK / 3 then (1 : ℝ) else 0) ≤ 1 := by
    intro g
    set f : ℕ → ℝ := fun l => if Oc π l g ∧ π.model.al l g < ctK / 3 then (1 : ℝ) else 0 with hf
    have hf0 : ∀ l, 0 ≤ f l := fun l => by simp only [hf]; split_ifs <;> norm_num
    have hstep : ∀ l, f (l + 1) ≤
        (if π.selected l g ∧ π.model.al (l + 1) g < ctK / 3 then (1 : ℝ) else 0) := by
      intro l
      simp only [hf]
      by_cases h1 : Oc π (l + 1) g ∧ π.model.al (l + 1) g < ctK / 3
      · have hheavy := h1.1.2
        simp only [Nat.add_sub_cancel] at hheavy
        have hsel : π.selected l g := ((over_iff_heavy hH l g).2 hheavy).1
        rw [ite_eq_left h1, ite_eq_left ⟨hsel, h1.2⟩]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    calc ∑ l ∈ range n, f l ≤ ∑ l ∈ range (n + 1), f l :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun l _ _ => hf0 l
      _ = ∑ l ∈ range n, f (l + 1) + f 0 := sum_range_succ' f n
      _ ≤ 1 := by
          have e0 : f 0 = 0 := by simp [hf, Oc]
          rw [e0, add_zero]
          exact (sum_le_sum fun l _ => hstep l).trans (hnext g)
  have main := eq6_3_seg R hq hCq n c3 c5 α c2 π.Cc π.δK ctK hc5 hc3 hα hc2 hC hδ.le hctK hthr
    (Dl π) (Dl_meas π) (fun l g => hDsc0 _ _) (fun l g => π.Dsc_le hδ _ _)
    (Oc π) (goodC π α) (Oc_meas π) (good_meas π α) (eNear + eSmall) hNG hnextO hgood hL5
  rw [hR] at main
  have hO := Dover_le_Osum hH hδ n
  have eOs : (∑ g, π.μ g * ∑ l ∈ range n, (if Oc π l g then Dl π l g else 0)) =
      ∑ ω, π.model.μ ω * ∑ l ∈ range n, (if Oc π l ω then Dl π l ω else 0) := rfl
  rw [eOs] at hO
  have hk : 0 ≤ c3 * (π.Cc / 2) := by positivity
  have hO' := mul_le_mul_of_nonneg_left hO hk
  have eEt : Et π n = ∑ ω, π.model.μ ω * π.model.t n ω := rfl
  have eAng : Ang π n = ∑ ω, π.model.μ ω * ∑ l ∈ range n,
      Real.logb 2 (π.rr (3 * l) ω / π.rr (3 * l + 1) ω) := rfl
  have eX : Xpos π n = ∑ ω, π.model.μ ω * ∑ l ∈ range n, max (π.model.al l ω - π.model.tl l ω) 0 :=
    rfl
  rw [eEt, eAng]
  unfold errorEq63
  rw [eX]
  set Os := ∑ ω, π.model.μ ω * ∑ l ∈ range n, (if Oc π l ω then Dl π l ω else 0) with hOs
  set X := ∑ ω, π.model.μ ω * ∑ l ∈ range n, max (π.model.al l ω - π.model.tl l ω) 0 with hX
  set Z := π.δK * (4 / α * (1 + 6 / ctK * X)) with hZ
  have e1 : c3 * (π.Cc / 2 * (Os - (eNear + eSmall) - Z)) =
      c3 * (π.Cc / 2) * Os - c3 / 2 * π.Cc * (eNear + eSmall + Z) := by ring
  have e2 : c3 * (π.Cc / 2) * Dover hH n = c3 / 2 * π.Cc * Dover hH n := by ring
  have e3 : c3 * (π.Cc / 2) * (Os + π.δK) = c3 * (π.Cc / 2) * Os + c3 / 2 * π.Cc * π.δK := by ring
  have e4 : c3 / 2 * π.Cc * (π.δK + eNear + eSmall + Z) =
      c3 / 2 * π.Cc * π.δK + c3 / 2 * π.Cc * (eNear + eSmall + Z) := by ring
  rw [e1] at main
  rw [e2, e3] at hO'
  rw [e4]
  linarith

open Classical in
/-- The bump r data in the lemma6 3 construction. -/
def bumpR {Ω : Type*} [Fintype Ω] {K A : Type*}
    {M : SegModel Ω K A} {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8) :
    M.RData q (max Cq 1) Cv C8 :=
  { R with
    ang_eq5_1 := fun l ω S hS hinj =>
      (R.ang_eq5_1 l ω S hS hinj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (R.pos _ _).le _)) }

open Classical in
theorem bumpR_rr {Ω : Type*} [Fintype Ω] {K A : Type*}
    {M : SegModel Ω K A} {q Cq Cv C8 : ℝ} (R : M.RData q Cq Cv C8) : (bumpR R).rr = R.rr := rfl

variable {Θ : Type} [Fintype Θ] {w : Θ → ℝ}

open Classical in
theorem h_eq6_3_family (hw : ∀ θ, 0 ≤ w θ)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL62 : ∀ θ, HypL62 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hnext : ∀ θ g, ∑ l ∈ range n, (if (π θ).selected l g ∧ (π θ).model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ) :
    (1 / q) * avg w (fun θ => Et (π θ) n) + (c3 / 2) * Pa.Cc * avg w (fun θ => Dover (H.hH θ) n)
        - avg w (fun θ => errorEq63 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
            (Xpos (π θ) n))
      ≤ avg w (fun θ => Ang (π θ) n) := by
  have hθ : ∀ θ, (1 / q) * Et (π θ) n + (c3 / 2) * Pa.Cc * Dover (H.hH θ) n
      - errorEq63 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ) (Xpos (π θ) n)
      ≤ Ang (π θ) n := by
    intro θ
    have e1 : (π θ).Cc = Pa.Cc := congrArg Params.Cc (H.hPa θ)
    have e2 : (π θ).δK = Pa.δK := congrArg Params.δK (H.hPa θ)
    have := eq6_3_proc (H.hH θ) (bumpR (R θ)) (by rw [bumpR_rr]; exact hR θ) H.hq (le_max_right _ _)
      n c2 c3 c5 α ctK hc5 hc3 hα hc2 (by rw [e1]; linarith [H.hC]) (by rw [e2]; exact H.hδ) hctK
      (by rw [e1, e2]; exact hthr) (hL62 θ) (hDisp θ) (hnext θ) (eNear θ) (eSmall θ) (hNear θ)
      (hSmall θ)
    rw [e1, e2] at this
    exact this
  have := avg_mono hw hθ
  rw [avg_sub, avg_add, avg_smul, avg_smul] at this
  linarith

open Classical in
theorem Xpos_le (π : Proc N Φ C) (n : ℕ) : Xpos π n ≤ Ev π n + Ez π n + n / Real.log 2 := by
  have := π.model.eq5_10_pos n (fun g => π.μ_pos g)
  unfold Xpos Ev Ez Ex
  rw [← sum_add_distrib]
  simp only [← mul_add]
  exact this

open Classical in
theorem err_eq6_3_mono {q Cq c3 c5 α ctK Cc δK : ℝ} {n : ℕ} {eNear eSmall X X' : ℝ} (hc3 : 0 ≤ c3)
    (hC : 0 ≤ Cc) (hδ : 0 ≤ δK) (hα : 0 < α) (hctK : 0 < ctK) (hX : X ≤ X') :
    errorEq63 q Cq c3 c5 α ctK Cc δK n eNear eSmall X ≤
        errorEq63 q Cq c3 c5 α ctK Cc δK n eNear eSmall X' := by
  unfold errorEq63
  have h1 : (6 / ctK) * X ≤ (6 / ctK) * X' := mul_le_mul_of_nonneg_left hX (by positivity)
  have h2 : (4 / α) * (1 + (6 / ctK) * X) ≤ (4 / α) * (1 + (6 / ctK) * X') :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : δK * ((4 / α) * (1 + (6 / ctK) * X)) ≤ δK * ((4 / α) * (1 + (6 / ctK) * X')) :=
    mul_le_mul_of_nonneg_left h2 hδ
  have h4 : 0 ≤ c3 / 2 * Cc := by positivity
  nlinarith

open Classical in
theorem h_eq6_3_family' (hw : ∀ θ, 0 ≤ w θ)
    {π : Θ → Proc N Φ C} {Pa : Params} {n : ℕ} {q Cq Cv C8 d L E52 a0 epsC43 ellMax s x : ℝ}
    (H : HypEq5_7 π Pa q Cq Cv C8 n d L E52 a0 epsC43 ellMax s x)
    (R : ∀ θ, (π θ).model.RData q Cq Cv C8) (hR : ∀ θ, (R θ).rr = (π θ).rr)
    (c2 c3 c5 α ctK : ℝ) (hc5 : 0 ≤ c5) (hc3 : 0 ≤ c3) (hα : 0 < α) (hc2 : 0 ≤ c2)
    (hctK : 0 < ctK) (hthr : c2 * (Pa.Cc * Pa.δK / 2) < ctK / 6)
    (hL62 : ∀ θ, HypL62 (π θ) q c2 c3 c5 α) (hDisp : ∀ θ, HypDisp (π θ) (H.hH θ) α)
    (hnext : ∀ θ g, ∑ l ∈ range n, (if (π θ).selected l g ∧ (π θ).model.al (l + 1) g < ctK / 3
      then (1 : ℝ) else 0) ≤ 1)
    (eNear eSmall : Θ → ℝ)
    (hNear : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ ¬ farLab ((π θ).recOf l g).lab then (π θ).Dsc l g else 0)
        ≤ eNear θ)
    (hSmall : ∀ θ, ∑ g, (π θ).μ g * ∑ l ∈ range n,
      (if Proc.Over (H.hH θ) l g ∧ classMass (π θ) l g < (2 : ℝ) ^ (-(2 * (π θ).Dsc l g))
        then (π θ).Dsc l g else 0) ≤ eSmall θ) :
    (1 / q) * avg w (fun θ => Et (π θ) n) + (c3 / 2) * Pa.Cc * avg w (fun θ => Dover (H.hH θ) n)
        - avg w (fun θ => errorEq63 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
            (Ev (π θ) n + Ez (π θ) n + n / Real.log 2))
      ≤ avg w (fun θ => Ang (π θ) n) := by
  have h := h_eq6_3_family hw H R hR c2 c3 c5 α ctK hc5 hc3 hα hc2 hctK hthr hL62 hDisp hnext
    eNear eSmall hNear hSmall
  have hle : avg w (fun θ => errorEq63 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ) (eSmall θ)
      (Xpos (π θ) n)) ≤ avg w (fun θ => errorEq63 q (max Cq 1) c3 c5 α ctK Pa.Cc Pa.δK n (eNear θ)
        (eSmall θ) (Ev (π θ) n + Ez (π θ) n + n / Real.log 2)) :=
    avg_mono hw fun θ => err_eq6_3_mono hc3 (by linarith [H.hC]) H.hδ.le hα hctK (Xpos_le (π θ) n)
  linarith

end Lemma63
end Halving
