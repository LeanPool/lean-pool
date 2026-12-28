/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReG

/-! # The end of Part B, X: calculus for homotopies of paths

`Lnd.symm`, `Lnd.trans`, `Lnd.map`, `Lnd.cat`, `Lnd.comp`: calculus for `PBw.Lnd`; `push`: out of
a disk.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Re
open MLC.PBw MLC.Rd MLC.Gehr

variable {P P' : Set ℂ} {α β γ δ α' β' : ℝ → ℂ}

lemma _root_.MLC.PBw.Lnd.cont (h : Lnd P γ δ) :
    ContinuousOn γ (Icc 0 1) ∧ ContinuousOn δ (Icc 0 1) :=
  by
  obtain ⟨k, k1, k2, -, -⟩ := h
  exact
    ⟨(k1.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨i0, ht⟩).congr
        fun t ht => (k2 t ht).1.symm,
      (k1.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨i1, ht⟩).congr
        fun t ht => (k2 t ht).2.symm⟩

lemma _root_.MLC.PBw.Lnd.mem (h : Lnd P γ δ) :
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P) ∧ ∀ t ∈ Ico (0 : ℝ) 1, δ t ∈ P :=
  by
  obtain ⟨k, k1, k2, -, k4⟩ := h
  exact
    ⟨fun t ht => by rw [← (k2 t (Ico_subset_Icc_self ht)).1]; exact k4 0 i0 t ht,
      fun t ht => by rw [← (k2 t (Ico_subset_Icc_self ht)).2]; exact k4 1 i1 t ht⟩

lemma _root_.MLC.PBw.Lnd.ends (h : Lnd P γ δ) : δ 0 = γ 0 ∧ δ 1 = γ 1 := by
  obtain ⟨k, k1, k2, k3, -⟩ := h
  exact ⟨by rw [← (k2 0 i0).2, (k3 1 i1).1], by rw [← (k2 1 i1).2, (k3 1 i1).2]⟩

lemma _root_.MLC.PBw.Lnd.symm (h : Lnd P γ δ) : Lnd P δ γ :=
  by
  obtain ⟨e0, e1⟩ := h.ends
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine
    ⟨fun q => k (1 - q.1, q.2), k1.comp (by fun_prop) fun q hq => ⟨hs _ hq.1, hq.2⟩,
      fun t ht => ?_, fun s h => ?_, fun s h t ht => k4 _ (hs s h) t ht⟩
  · simp only [sub_zero, sub_self]; exact ⟨(k2 t ht).2, (k2 t ht).1⟩
  · simp only [e0, e1]; exact k3 _ (hs s h)

/-- `k₁` where `σ ≤ 1/2` and `k₂` where `σ ≥ 1/2` -/
lemma cut_cont {k₁ k₂ : ℝ × ℝ → ℂ} {σ : ℝ × ℝ → ℝ} (hσ : Continuous σ)
    (h1 : ContinuousOn k₁ ((Icc 0 1 ×ˢ Icc 0 1) ∩ {q | σ q ≤ 1 / 2}))
    (h2 : ContinuousOn k₂ ((Icc 0 1 ×ˢ Icc 0 1) ∩ {q | 1 / 2 ≤ σ q}))
    (e : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, σ q = 1 / 2 → k₁ q = k₂ q) :
    ContinuousOn (fun q => if σ q ≤ 1 / 2 then k₁ q else k₂ q) (Icc 0 1 ×ˢ Icc 0 1) :=
  by
  have hc : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isClosed_Icc.prod isClosed_Icc
  have hu :
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 =
      ((Icc 0 1 ×ˢ Icc 0 1) ∩ {q | σ q ≤ 1 / 2}) ∪
        ((Icc 0 1 ×ˢ Icc 0 1) ∩ {q | 1 / 2 ≤ σ q}) :=
    by
    rw [← inter_union_distrib_left]
    refine (inter_eq_left.2 fun q _ => ?_).symm
    exact le_total (σ q) (1 / 2)
  rw [hu]
  refine
    ContinuousOn.union_of_isClosed (h1.congr fun q hq => ite_eq_left hq.2)
      (h2.congr fun q hq => ?_) (hc.inter (isClosed_le hσ continuous_const))
      (hc.inter (isClosed_le continuous_const hσ))
  rcases (show 1 / 2 ≤ σ q from hq.2).eq_or_lt with h | h
  · rw [ite_eq_left h.symm.le]; exact e q hq.1 h.symm
  · exact ite_eq_right (not_le.2 h)

lemma _root_.MLC.PBw.Lnd.trans (h : Lnd P α β) (h' : Lnd P β γ) : Lnd P α γ :=
  by
  obtain ⟨e0, e1⟩ := h.ends
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  obtain ⟨m, m1, m2, m3, m4⟩ := h'
  refine
    ⟨fun q => if q.1 ≤ 1 / 2 then k (2 * q.1, q.2) else m (2 * q.1 - 1, q.2),
      cut_cont (σ := Prod.fst) continuous_fst
        (k1.comp (by fun_prop) fun q hq =>
          ⟨⟨by linarith [hq.1.1.1], by have : q.1 ≤ 1 / 2 := hq.2; linarith⟩, hq.1.2⟩)
        (m1.comp (by fun_prop) fun q hq =>
          ⟨⟨by have : 1 / 2 ≤ q.1 := hq.2; linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩)
        (fun q hq e => ?_),
      fun t ht => ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · rw [e]; norm_num; rw [(k2 _ hq.2).2, (m2 _ hq.2).1]
  · norm_num; exact ⟨(k2 t ht).1, (m2 t ht).2⟩
  · simp only
    split_ifs with h1
    · exact k3 _ ⟨by linarith [hs.1], by linarith⟩
    · rw [← e0, ← e1]; exact m3 _ ⟨by linarith, by linarith [hs.2]⟩
  · simp only
    split_ifs with h1
    · exact k4 _ ⟨by linarith [hs.1], by linarith⟩ t ht
    · exact m4 _ ⟨by linarith, by linarith [hs.2]⟩ t ht

lemma _root_.MLC.PBw.Lnd.map {F : ℂ → ℂ} (h : Lnd P γ δ) (hF : Continuous F)
    (hm : MapsTo F P P') : Lnd P' (F ∘ γ) (F ∘ δ) :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  exact
    ⟨F ∘ k, hF.comp_continuousOn k1, fun t ht =>
      ⟨congrArg F (k2 t ht).1, congrArg F (k2 t ht).2⟩, fun s hs =>
      ⟨congrArg F (k3 s hs).1, congrArg F (k3 s hs).2⟩, fun s hs t ht => hm (k4 s hs t ht)⟩

lemma _root_.MLC.PBw.Lnd.congr (h : Lnd P γ δ) (e : EqOn γ α (Icc 0 1))
    (e' : EqOn δ β (Icc 0 1)) : Lnd P α β :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  exact
    ⟨k, k1, fun t ht => ⟨(k2 t ht).1.trans (e ht), (k2 t ht).2.trans (e' ht)⟩, fun s hs =>
      ⟨(k3 s hs).1.trans (e i0), (k3 s hs).2.trans (e i1)⟩, k4⟩

lemma _root_.MLC.PBw.Lnd.cat (h : Lnd P α α') (h' : Lnd P β β') (e : α 1 = β 0)
    (hP : α 1 ∈ P) : Lnd P (cat α β) (PBw.cat α' β') :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  obtain ⟨m, m1, m2, m3, m4⟩ := h'
  refine
    ⟨fun q => if q.2 ≤ 1 / 2 then k (q.1, 2 * q.2) else m (q.1, 2 * q.2 - 1),
      cut_cont (σ := Prod.snd) continuous_snd
        (k1.comp (by fun_prop) fun q hq =>
          ⟨hq.1.1, ⟨by linarith [hq.1.2.1], by have : q.2 ≤ 1 / 2 := hq.2; linarith⟩⟩)
        (m1.comp (by fun_prop) fun q hq =>
          ⟨hq.1.1, ⟨by have : 1 / 2 ≤ q.2 := hq.2; linarith, by linarith [hq.1.2.2]⟩⟩)
        (fun q hq e' => ?_),
      fun t ht => ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · rw [e']; norm_num; rw [(k3 _ hq.1).2, (m3 _ hq.1).1, e]
  · simp only [PBw.cat]
    split_ifs with h1
    · exact k2 _ ⟨by linarith [ht.1], by linarith⟩
    · exact m2 _ ⟨by linarith, by linarith [ht.2]⟩
  · norm_num [PBw.cat]; exact ⟨(k3 s hs).1, (m3 s hs).2⟩
  · simp only
    split_ifs with h1
    · rcases h1.eq_or_lt with h2 | h2
      · rw [h2]; norm_num; rw [(k3 s hs).2]; exact hP
      · exact k4 s hs _ ⟨by linarith [ht.1], by linarith⟩
    · exact m4 s hs _ ⟨by linarith, by linarith [ht.2]⟩

/-- the same change of the parameter in both paths -/
lemma _root_.MLC.PBw.Lnd.comp {u : ℝ → ℝ} (h : Lnd P γ δ) (hu : Continuous u) (h0 : u 0 = 0)
    (h1 : u 1 = 1) (hm : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1)
    (hm' : ∀ t ∈ Ico (0 : ℝ) 1, u t < 1) : Lnd P (γ ∘ u) (δ ∘ u) :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  exact
    ⟨fun q => k (q.1, u q.2), k1.comp (by fun_prop) fun q hq => ⟨hq.1, hm _ hq.2⟩,
      fun t ht => k2 _ (hm t ht), fun s hs => by
        simp only [h0, h1, Function.comp_apply]
        exact k3 s hs, fun s hs t ht =>
      k4 s hs _ ⟨(hm t (Ico_subset_Icc_self ht)).1, hm' t ht⟩⟩

/-- out of the disk `‖χ‖ < 1` -/
theorem push {χ : ℂ ≃ₜ ℂ} {a : ℂ} (h0 : χ a = 0) (h : Lnd { a }ᶜ γ δ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖χ (γ t)‖) (hδ : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖χ (δ t)‖) :
    Lnd {z | 1 ≤ ‖χ z‖} γ δ :=
  by
  set f : ℂ → ℂ := fun z => χ.symm (((max 1 ‖χ z‖⁻¹ : ℝ) : ℂ) * χ z) with hf
  have fo : ∀ z, 1 ≤ ‖χ z‖ → f z = z := fun z hz => by
    rw [hf]
    simp only [max_eq_left (inv_le_one_of_one_le₀ hz), ofReal_one, one_mul,
      Homeomorph.symm_apply_apply]
  have hne : ∀ z ∈ ({ a }ᶜ : Set ℂ), χ z ≠ 0 := fun z hz h1 =>
    hz (χ.injective (h1.trans h0.symm))
  have fc : ContinuousOn f { a }ᶜ :=
    by
    refine
      χ.symm.continuous.comp_continuousOn
        (ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_)
          χ.continuous.continuousOn)
    exact
      continuousOn_const.sup
        (χ.continuous.norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz))
  have fm : ∀ z ∈ ({ a }ᶜ : Set ℂ), 1 ≤ ‖χ (f z)‖ := fun z hz =>
    by
    have h1 := norm_pos_iff.2 (hne z hz)
    rw [hf];
    simp only [Homeomorph.apply_symm_apply, norm_mul, norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 ‖χ z‖⁻¹))]
    calc
      (1 : ℝ) = ‖χ z‖⁻¹ * ‖χ z‖ := (inv_mul_cancel₀ h1.ne').symm
      _ ≤ _ := by gcongr; exact le_max_right _ _
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  have k5 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, k q ∈ ({ a }ᶜ : Set ℂ) := fun q hq =>
    by
    rcases hq.2.2.eq_or_lt with h2 | h2
    · have e : k q = γ 1 := by rw [← (k3 q.1 hq.1).2, ← h2]
      rw [e]; intro h3
      have := hγ 1 i1; rw [show γ 1 = a from h3, h0, norm_zero] at this; linarith
    · exact k4 _ hq.1 _ ⟨hq.2.1, h2⟩
  exact
    ⟨fun q => f (k q), fc.comp k1 k5, fun t ht => by
      simp only [k2 t ht]
      exact ⟨fo _ (hγ t ht), fo _ (hδ t ht)⟩, fun s hs => by
        simp only [k3 s hs]
        exact ⟨fo _ (hγ 0 i0), fo _ (hγ 1 i1)⟩, fun s hs t ht =>
      fm _ (k5 _ ⟨hs, Ico_subset_Icc_self ht⟩)⟩

end MLC.Re
