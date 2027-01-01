/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceSameC
public import LeanPool.MandelbrotLocalConnectivity.AlignCutA

/-!
# A path that is cut in a disk

`run_split`: a path along `g` over `[c, e]`, prolonged to the holes at both ends, is the
concatenation, through a disk `W`, of the prolonged paths over `[c, d]` and `[c₂, e]`, if the part
over `[d, c₂]` can
be pushed into `W`. This is the shape of the runs of `MLC/AlignActualA.lean`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.AlignCut
open AlignM (i0 i1 io)

/-! ## Paths in three parts -/

/-- the path `A`, then `g` over `[c, e]`, then `B` backwards -/
def wr (A : ℝ → ℂ) (g : ℝ → ℂ) (c e : ℝ) (B : ℝ → ℂ) (u : ℝ) : ℂ := if u ≤ 1 / 3 then A u else if
    u ≤ 2 / 3 then g (c + (3 * u - 1) * (e - c)) else B (1 - u)

/-- a path on `(0, 1/3]` in `Ω` that starts at `E` -/
structure Leg (Ω E : Set ℂ) (A : ℝ → ℂ) : Prop where
  cont : ContinuousOn A (Ioc 0 (1 / 3))
  mem : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A t ∈ Ω
  src : ∀ O, IsOpen O → E ⊆ O → ∃ d > 0, ∀ t ∈ Ioc (0 : ℝ) (1 / 3), t < d → A t ∈ O

variable {Ω E E' W : Set ℂ} {A B A₂ B₁ A' g : ℝ → ℂ} {c d c₂ e : ℝ}

lemma Leg.congr' (h : Leg Ω E A) (e : ∀ t ∈ Ioo (0 : ℝ) (1 / 3), A t = A' t) (e' : A (1 / 3) =
    A' (1 / 3)) : Leg Ω E A' := by
  have e1 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A t = A' t := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    exacts [e t ⟨ht.1, h⟩, h ▸ e']
  refine ⟨h.cont.congr fun t ht => (e1 t ht).symm, fun t ht => e1 t ht ▸ h.mem t ht,
      fun O hO hE => ?_⟩
  obtain ⟨d, d1, d2⟩ := h.src O hO hE; exact ⟨d, d1, fun t ht hd => e1 t ht ▸ d2 t ht hd⟩

lemma Leg.congr (h : Leg Ω E A) (e : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A t = A' t) : Leg Ω E A' :=
    h.congr' (fun t ht => e t ⟨ht.1, ht.2.le⟩) (e _ third)

lemma Leg.of {γ δ : ℝ → ℂ} (h : EHom Ω E E' γ δ) : Leg Ω E γ := by
  have hs : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨h.cont.mono hs, fun t ht => h.mem (hs t ht), fun O hO hE => ?_⟩
  obtain ⟨d, d1, d2⟩ := h.src hO hE; exact ⟨d, d1, fun t ht hd => d2 t (hs t ht) hd⟩

lemma r1 {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (h' : t ≤ 1 / 3) : t ∈ Ioc (0 : ℝ) (1 / 3) := ⟨h.1, h'⟩
lemma r2 {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (h' : 2 / 3 ≤ t) : 1 - t ∈ Ioc (0 : ℝ) (1 / 3) :=
    ⟨by linarith [h.2], by linarith⟩

/-- a homotopy that moves the middle part only -/
lemma mid_htpy (hA : Leg Ω E A) (hB : Leg Ω E' B) {m m' : ℝ → ℂ} (h : Surf.Sqr Ω (1 / 3) (2 / 3)
    m m' (fun _ => A (1 / 3)) fun _ => B (1 / 3)) : EHom Ω E E' (St A m B) (St A m' B) := by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h
  refine ⟨fun q => if q.2 ≤ 1 / 3 then A q.2 else if q.2 ≤ 2 / 3 then H q else B (1 - q.2), ⟨?_,
      fun s hs t ht => ?_, fun O hO hE => ?_, fun O hO hE => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · refine AlignM.glue_on (k := fun q : ℝ × ℝ => q.2) (by fun_prop) (c := 1 / 3) (hA.cont.comp
      continuousOn_snd fun q hq => r1 hq.1.2 hq.2) (AlignM.glue_on (k := fun q : ℝ × ℝ => q.2)
      (by fun_prop) (c := 2 / 3)
      (k1.mono fun q hq => ⟨hq.1.1.1, hq.1.2, hq.2⟩) (hB.cont.comp (by fun_prop) fun q hq => r2
          hq.1.1.2 hq.2) ?_) ?_
    · rintro ⟨s, t⟩ hq (rfl : t = 2 / 3)
      rw [k6 s hq.1.1]; norm_num
    · rintro ⟨s, t⟩ hq (rfl : t = 1 / 3)
      rw [ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3), k5 s hq.1]
  · simp only; split_ifs with h h'
    exacts [hA.mem t (r1 ht h), k2 s hs t ⟨(not_le.1 h).le, h'⟩, hB.mem _ (r2 ht (not_le.1 h').le)]
  · obtain ⟨d, d1, d2⟩ := hA.src O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => ?_⟩
    have h : t ≤ 1 / 3 := (hd.trans_le (min_le_right _ _)).le
    simp only; rw [ite_eq_left h]; exact d2 t (r1 ht h) (hd.trans_le (min_le_left _ _))
  · obtain ⟨d, d1, d2⟩ := hB.src O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun s hs t ht hd => ?_⟩
    have h : 1 - t < 1 / 3 := hd.trans_le (min_le_right _ _)
    simp only; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact d2 _ (r2 ht (by linarith)) (hd.trans_le (min_le_left _ _))
  · simp only [St]; split_ifs with h h'
    exacts [rfl, k3 t ⟨(not_le.1 h).le, h'⟩, rfl]
  · simp only [St]; split_ifs with h h'
    exacts [rfl, k4 t ⟨(not_le.1 h).le, h'⟩, rfl]

lemma third_mem {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hce : c ≤ e) : c + (3 * u - 1)
    * (e - c) ∈ Icc c e := by
  have h1 : 0 ≤ 3 * u - 1 := by linarith [hu.1]
  have h2 : 3 * u - 1 ≤ 1 := by linarith [hu.2]
  constructor <;> nlinarith

/-- the three parts give a path -/
private lemma wr_two_thirds (A g B : ℝ → ℂ) (c d : ℝ) :
    wr A g c d B (2 / 3) = g d := by
  have h : ¬(2 / 3 : ℝ) ≤ 1 / 3 := by norm_num
  rw [wr, ite_eq_right h, ite_eq_left le_rfl]
  congr 1
  ring

lemma wr_path (hA : Leg Ω E A) (hB : Leg Ω E' B) (hce : c ≤ e) (hg : ContinuousOn g (Icc c e))
    (hm : ∀ y ∈ Icc c e, g y ∈ Ω) (h1 : A (1 / 3) = g c) (h2 : B (1 / 3) = g e) :
    EHom Ω E E' (wr A g c e B) (wr A g c e B) := by
  refine mid_htpy (m := fun u => g (c + (3 * u - 1) * (e - c))) (m' := fun u => g (c + (3 * u - 1)
      * (e - c))) hA hB ((Surf.Sqr.refl (hg.comp (by fun_prop) fun u hu => third_mem hu hce)
      fun u hu => hm _ (third_mem hu hce)).congr
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ?_) fun _ _ => ?_)
  · change g (c + (3 * (1 / 3) - 1) * (e - c)) = _; rw [h1]; congr 1; ring
  · change g (c + (3 * (2 / 3) - 1) * (e - c)) = _; rw [h2]; congr 1; ring

/-- the change of the time that makes a part of `[c, e]` as long as it was -/
def ρ (κ v : ℝ) : ℝ := if v ≤ 1 / 3 then v else 1 / 3 + (v - 1 / 3) * κ

lemma ρ_cont (κ : ℝ) : Continuous (ρ κ) := by
  unfold ρ
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun v hv => ?_
  have hv : v = 1 / 3 := hv
  rw [hv]; ring

private lemma wr_cut_left {A g B B₁ : ℝ → ℂ} {c d e α v : ℝ}
    (hcd : c < d) (hL : 0 < e - c) (hv : v ≤ α) (hα : α ≤ 2 / 3)
    (hκ₁ : (α - 1 / 3) * ((e - c) / (d - c)) = 1 / 3) :
    wr A g c e B v = wr A g c d B₁ (ρ ((e - c) / (d - c)) v) := by
  have hκ : 0 < (e - c) / (d - c) := div_pos hL (sub_pos.mpr hcd)
  by_cases h' : v ≤ 1 / 3
  · unfold wr ρ; rw [ite_eq_left h', ite_eq_left h', ite_eq_left h']
  · have h4 : 0 < v - 1 / 3 := by linarith [not_le.1 h']
    have h5 : 0 < (v - 1 / 3) * ((e - c) / (d - c)) := mul_pos h4 hκ
    have h6 : (v - 1 / 3) * ((e - c) / (d - c)) ≤ 1 / 3 :=
      by rw [← hκ₁]; exact mul_le_mul_of_nonneg_right (by linarith [hv]) hκ.le
    have h7 : (v - 1 / 3) * ((e - c) / (d - c)) * (d - c) = (v - 1 / 3) * (e - c) :=
        by rw [mul_assoc, div_mul_cancel₀ _ (by linarith)]
    have hv' : v ≤ 2 / 3 := hv.trans hα
    have hlower : ¬ 1 / 3 + (v - 1 / 3) * ((e - c) / (d - c)) ≤ 1 / 3 := by
      linarith
    have hupper : 1 / 3 + (v - 1 / 3) * ((e - c) / (d - c)) ≤ 2 / 3 := by
      linarith
    simp only [wr, ρ, ite_eq_right h', ite_eq_left hv', ite_eq_right hlower, ite_eq_left hupper]
    congr 1
    linear_combination -3 * h7

private lemma wr_cut_right {A A₂ g B : ℝ → ℂ} {c c₂ e β v : ℝ}
    (hce : c₂ < e) (hL : 0 < e - c) (hv : v < β) (hβ : β < 2 / 3)
    (hκ₂ : (β - 1 / 3) * ((e - c) / (e - c₂)) = 1 / 3) :
    wr A g c e B (1 - v) = wr A₂ g c₂ e B (1 - ρ ((e - c) / (e - c₂)) v) := by
  have hκ : 0 < (e - c) / (e - c₂) := div_pos hL (sub_pos.mpr hce)
  by_cases h' : v ≤ 1 / 3
  · have hr : ρ ((e - c) / (e - c₂)) v = v := ite_eq_left h'
    have n1 : ¬ 1 - v ≤ 1 / 3 := by linarith
    rw [hr]; simp only [wr, ite_eq_right n1]
    split_ifs with h2
    · have : v = 1 / 3 := le_antisymm h' (by linarith)
      rw [this]; congr 1; ring
    · rfl
  · have h4 : 0 < v - 1 / 3 := by linarith [not_le.1 h']
    have h5 : 0 < (v - 1 / 3) * ((e - c) / (e - c₂)) := mul_pos h4 hκ
    have h6 : (v - 1 / 3) * ((e - c) / (e - c₂)) < 1 / 3 :=
        by rw [← hκ₂]; exact mul_lt_mul_of_pos_right (by linarith [hv]) hκ
    have h7 : (v - 1 / 3) * ((e - c) / (e - c₂)) * (e - c₂) = (v - 1 / 3) * (e - c) :=
        by rw [mul_assoc, div_mul_cancel₀ _ (by linarith)]
    have hr : ρ ((e - c) / (e - c₂)) v = 1 / 3 + (v - 1 / 3) * ((e - c) / (e - c₂)) :=
        ite_eq_right h'
    have n1 : ¬ 1 - v ≤ 1 / 3 := by linarith [hv, hβ]
    have n2 : 1 - v ≤ 2 / 3 := by linarith
    have n3 : ¬ 1 - (1 / 3 + (v - 1 / 3) * ((e - c) / (e - c₂))) ≤ 1 / 3 := by linarith
    have n4 : 1 - (1 / 3 + (v - 1 / 3) * ((e - c) / (e - c₂))) ≤ 2 / 3 := by linarith
    rw [hr]; simp only [wr, ite_eq_right n1, ite_eq_left n2, ite_eq_right n3, ite_eq_left n4]
    congr 1; linear_combination 3 * h7

private def cutParameter (α β : ℝ) (t : ℝ) : ℝ :=
   if t ≤ 1 / 3 then 3 * α * t else if t ≤ 2 / 3 then α + (3 * t - 1)
      * (1 - β - α) else 1 - 3 * β * (1 - t)

private lemma continuous_cutParameter (α β : ℝ) : Continuous (cutParameter α β) := by
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const fun u hu => ?_) continuous_id continuous_const fun u hu => ?_
  · have hu : u = 2 / 3 := hu
    rw [hu]; ring
  · have hu : u = 1 / 3 := hu
    rw [hu, ite_eq_left (by norm_num)]; ring

private lemma cutParameter_bounds {α β t : ℝ} (a5 : α + β ≤ 1)
    (a6 : 1 / 3 < α) (a7 : 1 / 3 < β) (ht : t ∈ Ioo (0 : ℝ) 1) :
    cutParameter α β t ∈ Ioo (0 : ℝ) 1 ∧ cutParameter α β t ≤ 3 * t ∧
      1 - cutParameter α β t ≤ 3 * (1 - t) := by
  have ht0 := ht.1; have ht1 := ht.2
  simp only [cutParameter]; split_ifs with h h'
  · refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have h3 : 0 ≤ 3 * t - 1 := by linarith [not_le.1 h]
    have h4 : 3 * t - 1 ≤ 1 := by linarith
    have h5 : 0 ≤ (3 * t - 1) * (1 - β - α) := mul_nonneg h3 (by linarith)
    have h6 : (3 * t - 1) * (1 - β - α) ≤ 1 - β - α := by nlinarith
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have h3 : 0 < 1 - t := by linarith
    have h5 : 0 < 3 * β * (1 - t) := by positivity
    have h6 : 3 * β * (1 - t) ≤ β := by nlinarith [not_le.1 h']
    refine ⟨⟨by linarith, by linarith⟩, by linarith [not_le.1 h'], by nlinarith⟩

private lemma cutReparam {β κ : ℝ} (hβ : 1 / 3 < β)
    (hκ : 0 < κ) (hk : (β - 1 / 3) * κ = 1 / 3) :
    ContinuousOn (fun t => ρ κ (3 * β * t)) (Icc 0 (1 / 3)) ∧ ρ κ (3 * β * 0) = 0 ∧
      (∀ t ∈ Ioc (0 : ℝ) (1 / 3), ρ κ (3 * β * t) ∈ Ioo (0 : ℝ) 1) ∧
      ρ κ (3 * β * (1 / 3)) = 2 / 3 := by
  refine ⟨((ρ_cont κ).comp (by fun_prop)).continuousOn, by simp [ρ], fun t ht => ?_, ?_⟩
  · have h0 : 0 < 3 * β * t := by have := ht.1; positivity
    unfold ρ; split_ifs with h
    · exact ⟨h0, by linarith⟩
    · have h3 : 0 < 3 * β * t - 1 / 3 := by linarith [not_le.1 h]
      have h4 : 3 * β * t ≤ β := by nlinarith [ht.2]
      refine ⟨by positivity, ?_⟩
      have : (3 * β * t - 1 / 3) * κ ≤ (β - 1 / 3) * κ := mul_le_mul_of_nonneg_right (by
          linarith) hκ.le
      linarith
  · unfold ρ; rw [show 3 * β * (1 / 3) = β by ring, ite_eq_right (by linarith), hk]; norm_num

private lemma wr_cut_middle {A g B : ℝ → ℂ} {c d c₂ e α β t : ℝ}
    (a5 : α + β ≤ 1) (a6 : 1 / 3 < α) (a7 : 1 / 3 < β)
    (a1' : (α - 1 / 3) * (3 * (e - c)) = d - c)
    (a2' : (β - 1 / 3) * (3 * (e - c)) = e - c₂)
    (h : 1 / 3 < t) (h' : t ≤ 2 / 3) :
    wr A g c e B (cutParameter α β t) = g (d + (3 * t - 1) * (c₂ - d)) := by
  have hΦ : cutParameter α β t = α + (3 * t - 1) * (1 - β - α) :=
    (ite_eq_right h.not_ge).trans (ite_eq_left h')
  have hwidth : 0 ≤ 1 - β - α := by linarith only [a5]
  have h5 : 0 ≤ (3 * t - 1) * (1 - β - α) := mul_nonneg (by linarith only [h]) hwidth
  have h6 : (3 * t - 1) * (1 - β - α) ≤ 1 - β - α :=
    mul_le_of_le_one_left hwidth (by linarith only [h'])
  have hleft : ¬ cutParameter α β t ≤ 1 / 3 := by rw [hΦ]; linarith only [a6, h5]
  have hright : cutParameter α β t ≤ 2 / 3 := by rw [hΦ]; linarith only [a7, h6]
  rw [wr, ite_eq_right hleft, ite_eq_left hright, hΦ]
  congr 1
  linear_combination (1 - (3 * t - 1)) * a1' - (3 * t - 1) * a2'

/-- **A path that is cut in the disk `W`**: `δ` runs along `g` over `[c, e]`, and the part of `g`
over `[d, c₂]` can be pushed into `W`. -/
theorem run_split (hA : Leg Ω E A) (hB : Leg Ω E' B) (hcd : c < d) (hdc : d ≤ c₂) (hce : c₂ < e)
    (hg : ContinuousOn g (Icc c e)) (hm : ∀ y ∈ Icc c e, g y ∈ Ω) (h1 : A (1 / 3) = g c)
    (h2 : B (1 / 3) = g e) (h3 : A₂ (1 / 3) = g c₂)
    (hB₁ : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), B₁ t ∈ W) (hA₂ : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), A₂ t ∈ W)
        {γ₀ : ℝ → ℂ} (k1 : ContinuousOn γ₀ (Icc d c₂)) (k2 : ∀ y ∈ Icc d c₂, γ₀ y ∈ W)
    (k3 : Surf.Sqr Ω d c₂ g γ₀ (fun _ => g d) fun _ => g c₂) :
    ∃ a b m, Cut W (wr A g c d B₁) a ∧ Cut W (AlignM.flip (wr A₂ g c₂ e B)) b ∧ Mid W (a (1 / 3))
        (b (1 / 3)) m ∧ EHom Ω E E' (St a m b) (wr A g c e B) := by
  have hL : 0 < e - c := by linarith
  have eg : γ₀ d = g d ∧ γ₀ c₂ = g c₂ := by
    obtain ⟨-, e1, -, e2⟩ := k3.corners hdc; exact ⟨e1.symm, e2.symm⟩
  set α := 1 / 3 + (d - c) / (3 * (e - c)) with hα
  set β := 1 / 3 + (e - c₂) / (3 * (e - c)) with hβ
  have a1 : (d - c) / (3 * (e - c)) * (3 * (e - c)) = d - c := div_mul_cancel₀ _ (by positivity)
  have a2 : (e - c₂) / (3 * (e - c)) * (3 * (e - c)) = e - c₂ := div_mul_cancel₀ _ (by positivity)
  have a3 : 0 < (d - c) / (3 * (e - c)) := div_pos (by linarith) (by positivity)
  have a4 : 0 < (e - c₂) / (3 * (e - c)) := div_pos (by linarith) (by positivity)
  have a5 : α + β ≤ 1 := by
    have : (d - c) / (3 * (e - c)) + (e - c₂) / (3 * (e - c)) ≤ 1 / 3 :=
        by rw [← add_div, div_le_iff₀ (by positivity)]; linarith
    simp only [hα, hβ]; linarith
  have a1' : (α - 1 / 3) * (3 * (e - c)) = d - c := by rw [hα, add_sub_cancel_left]; exact a1
  have a2' : (β - 1 / 3) * (3 * (e - c)) = e - c₂ := by rw [hβ, add_sub_cancel_left]; exact a2
  have a6 : 1 / 3 < α := by linarith
  have a7 : 1 / 3 < β := by linarith
  -- the parameter of the cut path
  let Φ := cutParameter α β
  have P := wr_path hA hB (by linarith) hg hm h1 h2
  have P' := P.reparam (continuous_cutParameter α β).continuousOn
    (fun _ ht => (cutParameter_bounds a5 a6 a7 ht).1)
    fun _ ht => (cutParameter_bounds a5 a6 a7 ht).2
  -- the two cuts
  have hκ₁ : (α - 1 / 3) * ((e - c) / (d - c)) = 1 / 3 := by
    have : d - c ≠ 0 := by linarith
    field_simp; linarith
  have hκ₂ : (β - 1 / 3) * ((e - c) / (e - c₂)) = 1 / 3 := by
    have : e - c₂ ≠ 0 := by linarith
    field_simp; linarith
  obtain ⟨f1, f2, f3, f4⟩ := cutReparam a6 (div_pos hL (sub_pos.mpr hcd)) hκ₁
  obtain ⟨f1', f2', f3', f4'⟩ := cutReparam a7 (div_pos hL (sub_pos.mpr hce)) hκ₂
  set φ : ℝ → ℝ := fun t => ρ ((e - c) / (d - c)) (3 * α * t)
  set φ' : ℝ → ℝ := fun t => ρ ((e - c) / (e - c₂)) (3 * β * t)
  have w1 : Cut W (wr A g c d B₁) fun t => wr A g c d B₁ (φ t) := ⟨φ, f1, f2, fun t ht => ⟨f3 t
      ht, rfl⟩, fun t ht => by
    have ht' : 2 / 3 ≤ t := by have := ht.1; rwa [show φ (1 / 3) = 2 / 3 from f4] at this
    unfold wr; rw [ite_eq_right (by linarith)]; split_ifs with h
    · rw [le_antisymm h ht', show c + (3 * (2 / 3) - 1) * (d - c) = d by ring, ← eg.1]; exact k2 d
        ⟨le_rfl, hdc⟩
    · exact hB₁ _ ⟨by linarith [ht.2], by linarith⟩⟩
  have w2 : Cut W (AlignM.flip (wr A₂ g c₂ e B)) fun t => AlignM.flip (wr A₂ g c₂ e B) (φ' t) :=
      ⟨φ', f1', f2', fun t ht => ⟨f3' t ht, rfl⟩, fun t ht => by
    have ht' : 2 / 3 ≤ t := by have := ht.1; rwa [show φ' (1 / 3) = 2 / 3 from f4'] at this
    unfold AlignM.flip wr; rw [ite_eq_left (by linarith)]; exact hA₂ _ ⟨by linarith [ht.2],
        by linarith⟩⟩
  have q1 : wr A g c d B₁ (φ (1 / 3)) = g d :=
    by rw [show φ (1 / 3) = 2 / 3 from f4, wr_two_thirds]
  have q2 : AlignM.flip (wr A₂ g c₂ e B) (φ' (1 / 3)) = g c₂ := by
    rw [show φ' (1 / 3) = 2 / 3 from f4', AlignM.flip]
    have he : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [he, wr, ite_eq_left le_rfl, h3]
  have z1 {t : ℝ} (_ht : t ∈ Ioo (0 : ℝ) 1) (h : t ≤ 1 / 3) :
      wr A g c e B (Φ t) = wr A g c d B₁ (φ t) := by
    have ht' : Φ t = 3 * α * t := ite_eq_left h
    have hv : 3 * α * t ≤ α := by
      calc
        3 * α * t ≤ 3 * α * (1 / 3) :=
          mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * α by linarith only [a6])
        _ = α := by ring
    have ha : α ≤ 2 / 3 := by linarith only [a5, a7]
    exact (congrArg (wr A g c e B) ht').trans (wr_cut_left hcd hL hv ha hκ₁)
  have z2 {t : ℝ} (h : 1 / 3 < t) (h' : t ≤ 2 / 3) :
      wr A g c e B (Φ t) = g (d + (3 * t - 1) * (c₂ - d)) :=
    wr_cut_middle a5 a6 a7 a1' a2' h h'
  have z3 {t : ℝ} (_ht : t ∈ Ioo (0 : ℝ) 1) (h : 2 / 3 < t) :
      wr A g c e B (Φ t) = AlignM.flip (wr A₂ g c₂ e B) (φ' (1 - t)) := by
    have ht' : Φ t = 1 - 3 * β * (1 - t) :=
      (ite_eq_right (not_le.2 (by linarith))).trans (ite_eq_right (not_le.2 h))
    have hv : 3 * β * (1 - t) < β := by
      calc
        3 * β * (1 - t) < 3 * β * (1 / 3) :=
          mul_lt_mul_of_pos_left (by linarith only [h]) (show 0 < 3 * β by linarith only [a7])
        _ = β := by ring
    exact (congrArg (wr A g c e B) ht').trans
      (wr_cut_right hce hL hv (by linarith only [a5, a6]) hκ₂)
  have hda : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), d + (3 * t - 1) * (c₂ - d) ∈ Icc d c₂ :=
      fun t ht => third_mem ht hdc
  have La : Leg Ω E fun t => wr A g c d B₁ (φ t) := (Leg.of P'.symm).congr fun t ht => z1 ⟨ht.1,
      by linarith [ht.2]⟩ ht.2
  have Lb : Leg Ω E' fun t => AlignM.flip (wr A₂ g c₂ e B) (φ' t) := by
    refine Leg.congr' (Leg.of P'.symm.flip) (fun t ht => ?_) ?_
    · have := z3 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2])
      rw [sub_sub_cancel] at this; exact this
    · change wr A g c e B (Φ (1 - 1 / 3)) = _
      rw [q2, z2 (by norm_num) (by norm_num)]; congr 1; ring
  have M := (k3.pull (a := 1 / 3) (b := 2 / 3) (α := fun t => d + (3 * t - 1) * (c₂ - d))
      (by fun_prop) hda (by ring) (by ring)).congr (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => q1.symm) fun _ _ => q2.symm
  refine ⟨_, _, fun t => γ₀ (d + (3 * t - 1) * (c₂ - d)), w1, w2, ⟨k1.comp (by fun_prop) hda,
      fun t ht => k2 _ (hda t ht), ?_, ?_⟩,
    (((mid_htpy La Lb M).symm.congr (fun _ _ => rfl) fun t ht => ?_)).trans P'.symm⟩
  · rw [q1, ← eg.1]; congr 1; ring
  · rw [q2, ← eg.2]; congr 1; ring
  · simp only [St]; split_ifs with h h'
    exacts [(z1 ht h).symm, (z2 (not_le.1 h) h').symm, (z3 ht (not_le.1 h')).symm]

end MLC.AlignCut
