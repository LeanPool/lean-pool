/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Defs

/-! # Mass and divergence in the increment estimate -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71
namespace Inc

open Finset

section Bridge

variable {Ω : Type*} [Fintype Ω]

open Classical in
theorem massJ_eq (μ : Ω → ℝ) (E : Ω → Prop) : Likelihood.mass μ E =
    Covariance.mass μ {ω | E ω} := by
  unfold Likelihood.mass Likelihood.ex Likelihood.ind Covariance.mass
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

open Classical in
theorem cavg_ind_eq (μ : Ω → ℝ) {β : Type*} (G : Ω → β) (Q : Ω → Prop) (ω : Ω) :
    Likelihood.cavg μ G (Likelihood.ind Q) ω =
      Covariance.mass μ {y | G y = G ω ∧ Q y} / Covariance.mass μ {y | G y = G ω} := by
  unfold Likelihood.cavg Likelihood.amass
  rw [massJ_eq μ (fun y => G y = G ω), ← massJ_eq μ (fun y => G y = G ω ∧ Q y)]
  congr 1
  unfold Likelihood.mass
  exact Likelihood.ex_congr fun x => (Likelihood.ind_and _ _ x).symm

open Classical in
theorem pv_eq (μ : Ω → ℝ) {β κ : Type*} (G : Ω → β) (s : Ω → κ) (v : κ) (ω : Ω) :
    Likelihood.pv μ G s v ω =
      Covariance.mass μ {y | G y = G ω ∧ s y = v} / Covariance.mass μ {y | G y = G ω} :=
  cavg_ind_eq μ G (fun x => s x = v) ω

open Classical in
theorem massI_eq {β : Type*} [DecidableEq β] (μ : Ω → ℝ) (W : Ω → β) (b : β) (S : Set Ω)
    (h : ∀ ω, μ ω ≠ 0 → (W ω = b ↔ ω ∈ S)) : MutualInfo.mass μ W b = Covariance.mass μ S := by
  unfold MutualInfo.mass Covariance.mass
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : μ ω = 0
  · simp [h0, Set.indicator_apply]
  · by_cases hw : W ω = b
    · rw [ite_eq_left hw, Set.indicator_apply, ite_eq_left ((h ω h0).1 hw)]
    · rw [ite_eq_right hw, Set.indicator_apply, ite_eq_right (fun hs => hw ((h ω h0).2 hs))]

open Classical in
theorem klCond_eq_kl {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : Ω) (E F : Set Ω)
    (hE : ∀ ω, μ ω ≠ 0 → (ω ∈ E ↔ Y ω = Y f ∧ Z ω = Z f))
    (hF : ∀ ω, μ ω ≠ 0 → (ω ∈ F ↔ Z ω = Z f)) :
    MutualInfo.klCond μ A Y Z f = Covariance.kl μ A E F := by
  have hEa : ∀ a, MutualInfo.mass μ (MutualInfo.pr A (MutualInfo.pr Y Z)) (a, MutualInfo.pr Y Z f) =
      Covariance.mass μ (E ∩ A ⁻¹' {a}) := fun a => massI_eq μ _ _ _ fun ω h0 => by
    simp only [MutualInfo.pr, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, hE ω h0]
    tauto
  have hFa : ∀ a, MutualInfo.mass μ (MutualInfo.pr A Z) (a, Z f) = Covariance.mass μ
      (F ∩ A ⁻¹' {a}) :=
    fun a => massI_eq μ _ _ _ fun ω h0 => by
      simp only [MutualInfo.pr, Prod.mk.injEq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, hF ω h0]
      tauto
  have hEc : MutualInfo.cell μ (MutualInfo.pr Y Z) f = Covariance.mass μ E := massI_eq μ _ _ _
      fun ω h0 => by
    simp only [MutualInfo.pr, Prod.mk.injEq, hE ω h0]
  have hFc : MutualInfo.cell μ Z f = Covariance.mass μ F := massI_eq μ _ _ _ fun ω h0 =>
      (hF ω h0).symm
  unfold MutualInfo.klCond MutualInfo.condProb Covariance.kl Covariance.avg
  rw [Covariance.sum_indicator_comp A E (fun a => Real.logb 2
    ((Covariance.mass μ (E ∩ A ⁻¹' {a}) / Covariance.mass μ E) /
      (Covariance.mass μ (F ∩ A ⁻¹' {a}) / Covariance.mass μ F))), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : MutualInfo.mass μ (MutualInfo.pr A (MutualInfo.pr Y Z)) (a, MutualInfo.pr Y Z f) =
      MutualInfo.mass μ (MutualInfo.pr A (MutualInfo.pr Y Z)) (a, MutualInfo.pr Y Z f) := rfl
  rw [hEa a, hEc]
  change _ * Real.logb 2 (_ / (MutualInfo.mass μ (MutualInfo.pr A Z) (a,
      Z f) / MutualInfo.cell μ Z f)) = _
  rw [hFa a, hFc]
  ring

open Classical in
theorem condExp_eq_avg {β : Type*} [DecidableEq β] (μ : Ω → ℝ) (G : Ω → β) (Fn Ψ : Ω → ℝ)
    (f : Ω) (E : Set Ω) (hE : ∀ ω, μ ω ≠ 0 → (ω ∈ E ↔ G ω = G f))
    (hΨ : ∀ ω ∈ E, μ ω ≠ 0 → Fn ω = Ψ ω) :
    MutualInfo.condExp μ G Fn f = Covariance.avg μ E Ψ := by
  unfold MutualInfo.condExp Covariance.avg
  have hc : MutualInfo.cell μ G f = Covariance.mass μ E := massI_eq μ _ _ _ fun ω h0 =>
      (hE ω h0).symm
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : μ ω = 0
  · simp [h0, Set.indicator_apply]
  · by_cases hg : G ω = G f
    · have hm : ω ∈ E := (hE ω h0).2 hg
      rw [ite_eq_left hg, Set.indicator_apply, ite_eq_left hm, hΨ ω hm h0]
    · have hm : ω ∉ E := fun hm => hg ((hE ω h0).1 hm)
      rw [ite_eq_right hg, Set.indicator_apply, ite_eq_right hm, zero_mul]

end Bridge

section Cells

open Classical in
theorem dcell_nonneg_lt {k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    0 ≤ Covariance.dcell k t ∧ Covariance.dcell k t < 2 ^ k := by
  unfold Covariance.dcell
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨Int.floor_nonneg.2 (by positivity), ?_⟩
  have : ⌊(2 : ℝ) ^ k * t⌋ < ((2 ^ k : ℤ) : ℝ) := by
    calc (⌊(2 : ℝ) ^ k * t⌋ : ℝ) ≤ 2 ^ k * t := Int.floor_le _
      _ < 2 ^ k := by nlinarith
      _ = ((2 ^ k : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast this

open Classical in
theorem ccell_cast {k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ((ccell k t : ℕ) : ℤ) = Covariance.dcell k t := by
  unfold ccell
  rw [ite_eq_left ⟨h0, h1⟩]
  exact Int.toNat_of_nonneg (dcell_nonneg_lt h0 h1).1

open Classical in
theorem ccell_eq_iff {k : ℕ} {t t' : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (h0' : 0 ≤ t') (h1' : t' < 1) :
    ccell k t = ccell k t' ↔ Covariance.dcell k t = Covariance.dcell k t' := by
  rw [← ccell_cast h0 h1, ← ccell_cast h0' h1']
  exact Nat.cast_inj.symm

open Classical in
theorem dleft_le_dleft {i n : ℕ} (hin : i ≤ n) (t : ℝ) : Covariance.dleft i t ≤
    Covariance.dleft n t := by
  have hc : Covariance.dcell n (Covariance.dleft n t) = Covariance.dcell n t := by
    unfold Covariance.dleft Covariance.dcell
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), Int.floor_intCast]
  have := Covariance.dleft_le i (Covariance.dleft n t)
  rwa [Covariance.dleft_eq_of_dcell_eq (Covariance.dcell_mono hin hc)] at this

end Cells

section MoreCells

open Classical in
theorem dcell_div_pow (i d : ℕ) (t : ℝ) : Covariance.dcell i t = Covariance.dcell (i +
    d) t / 2 ^ d := by
  unfold Covariance.dcell
  have h : ((2 : ℤ) ^ d) = (((2 ^ d : ℕ) : ℤ)) := by push_cast; ring
  rw [h, ← Int.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

open Classical in
theorem ccell_div_pow {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (t d : ℕ) :
    ccell t u = ccell (t + d) u / 2 ^ d := by
  rw [← Nat.cast_inj (R := ℤ), Int.natCast_div, ccell_cast h0 h1, ccell_cast h0 h1]
  push_cast
  exact dcell_div_pow t d u

open Classical in
theorem gcell_eq_of_close {θ δ v v' A : ℝ} {B i j : ℕ}
    (hI : Covariance.Interior θ (2 ^ ((B : ℤ) - i - j)) δ v)
    (hd : |v - v'| ≤ (A + 3) / (2 ^ i * 2 ^ j)) (hA : A + 4 < δ * 2 ^ B) :
    Covariance.gcell θ (2 ^ ((B : ℤ) - i - j)) v' = Covariance.gcell θ (2 ^
        ((B : ℤ) - i - j)) v := by
  apply Covariance.gcell_eq_of_interior (by positivity) hI
  rw [abs_sub_comm]
  refine hd.trans ?_
  have e := Covariance.two_pow_mul_zpow i j B
  have hp : (0 : ℝ) < 2 ^ i * 2 ^ j := by positivity
  rw [div_le_iff₀ hp]
  have : δ * 2 ^ ((B : ℤ) - i - j) * (2 ^ i * 2 ^ j) = δ * 2 ^ B := by
    rw [← e, pow_add]; ring
  linarith

end MoreCells

variable {Ω ρ : Type} [Fintype Ω]
variable {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω → ℕ} {balanced : ℕ → ℤ → Prop} {K : ℕ}

open Classical in
theorem Sn_eq_iff (hH : Hyp σ P x y S n balanced K) (t : ℕ) (f f' : Ω) :
    Sn S t f = Sn S t f' ↔ Covariance.dcell t (S f) = Covariance.dcell t (S f') :=
  ccell_eq_iff (hH.S_mem f).1 (hH.S_mem f).2 (hH.S_mem f').1 (hH.S_mem f').2

open Classical in
theorem Xn_eq_iff (hH : Hyp σ P x y S n balanced K) (t : ℕ) (f f' : Ω) :
    Xn x t f = Xn x t f' ↔ Covariance.dcell t (x f) = Covariance.dcell t (x f') :=
  ccell_eq_iff (hH.x_mem f).1 (hH.x_mem f).2 (hH.x_mem f').1 (hH.x_mem f').2

open Classical in
theorem Sn_cast (hH : Hyp σ P x y S n balanced K) (t : ℕ) (f : Ω) :
    ((Sn S t f : ℕ) : ℤ) = Covariance.dcell t (S f) :=
  ccell_cast (hH.S_mem f).1 (hH.S_mem f).2

open Classical in
theorem Sn_meas (hH : Hyp σ P x y S n balanced K) (t : ℕ) : Likelihood.Meas (Sn S (t + 1))
    (Sn S t) := by
  intro ω ω' h
  rw [Sn_eq_iff hH] at h ⊢
  exact Covariance.dcell_mono (Nat.le_succ t) h

open Classical in
theorem cand_iff_dcell (hH : Hyp σ P x y S n balanced K) (r0 t : ℕ) (m : Fin (2 ^ (r0 + 1)))
    (ω : Ω) : cand S r0 t m ω ↔
      Covariance.dcell (t + 1 + r0) (S ω) = 2 ^ (r0 + 1) * Covariance.dcell t (S ω) +
          ((m : ℕ) : ℤ) := by
  unfold cand
  rw [← Nat.cast_inj (R := ℤ)]
  push_cast
  rw [Sn_cast hH, Sn_cast hH]

open Classical in
theorem cand_iff_mem (hH : Hyp σ P x y S n balanced K) {f ω : Ω} (r0 t : ℕ)
    (m : Fin (2 ^ (r0 + 1))) (hω : Covariance.dcell t (S ω) = Covariance.dcell t (S f)) :
    cand S r0 t m ω ↔ 2 ^ t * (S ω - Covariance.dleft t (S f)) ∈
      Set.Ico ((m : ℕ) / (2 : ℝ) ^ (r0 + 1)) (((m : ℕ) + 1) / (2 : ℝ) ^ (r0 + 1)) := by
  rw [cand_iff_dcell hH, ← Covariance.dleft_eq_of_dcell_eq hω]
  set u := S ω
  set M : ℝ := 2 ^ (r0 + 1)
  have hM : 0 < M := by positivity
  have hdl : 2 ^ t * (u - Covariance.dleft t u) = 2 ^ t * u - Covariance.dcell t u := by
    unfold Covariance.dleft
    field_simp
  have hfl : Covariance.dcell (t + 1 + r0) u =
      ⌊M * (2 ^ t * (u - Covariance.dleft t u))⌋ + 2 ^ (r0 + 1) * Covariance.dcell t u := by
    rw [hdl]
    unfold Covariance.dcell
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    rw [show t + 1 + r0 = (r0 + 1) + t by omega, pow_add]
    ring
  set φ := 2 ^ t * (u - Covariance.dleft t u)
  rw [hfl]
  have e1 : (⌊M * φ⌋ + 2 ^ (r0 + 1) * Covariance.dcell t u =
      2 ^ (r0 + 1) * Covariance.dcell t u + ((m : ℕ) : ℤ)) ↔ ⌊M * φ⌋ = ((m : ℕ) : ℤ) := by
    constructor <;> intro h <;> omega
  rw [e1, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hM, lt_div_iff₀ hM]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩

open Classical in
theorem gPS_iff (hH : Hyp σ P x y S n balanced K) (t : ℕ) (f ω : Ω) :
    gPS P S t ω = gPS P S t f ↔ P ω = P f ∧ scell S t ω = scell S t f := by
  unfold gPS scell
  rw [Prod.mk.injEq, Sn_eq_iff hH]

open Classical in
theorem cand_set (hH : Hyp σ P x y S n balanced K) {f : Ω} {r0 t : ℕ} {k d : ℤ} (hd0 : 0 ≤ d)
    (hd1 : d < 2 ^ (r0 + 1)) (hk : k = 2 ^ (r0 + 1) * scell S t f + d)
    (m : Fin (2 ^ (r0 + 1))) (hm : ((m : ℕ) : ℤ) = d) (Q : Ω → Prop)
    (hQ : ∀ y, P y = P f → scell S t y = scell S t f → (Q y ↔ cand S r0 t m y)) :
    ({y | gPS P S t y = gPS P S t f ∧ Q y} : Set Ω) =
      {f' | P f' = P f ∧ scell S (t + 1 + r0) f' = k} := by
  have hpos : (0 : ℤ) < 2 ^ (r0 + 1) := by positivity
  have hdiv : k / 2 ^ (r0 + 1) = scell S t f := by
    rw [hk, show 2 ^ (r0 + 1) * scell S t f + d = d + 2 ^ (r0 + 1) * scell S t f by ring,
      Int.add_mul_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
  ext y
  simp only [Set.mem_ofPred_eq]
  rw [gPS_iff hH]
  constructor
  · rintro ⟨⟨hP, hs⟩, hQy⟩
    refine ⟨hP, ?_⟩
    have hc := (cand_iff_dcell hH r0 t m y).1 ((hQ y hP hs).1 hQy)
    unfold scell at hs ⊢
    rw [hc, hs, hm, hk]
    rfl
  · rintro ⟨hP, hc⟩
    have hs : scell S t y = scell S t f := by
      unfold scell at hc ⊢
      rw [dcell_div_pow t (r0 + 1), show t + (r0 + 1) = t + 1 + r0 by omega, hc]
      exact hdiv
    refine ⟨⟨hP, hs⟩, (hQ y hP hs).2 ?_⟩
    rw [cand_iff_dcell hH]
    unfold scell at hs hc
    rw [hc, hs, hm, hk]
    rfl

open Classical in
theorem good_cands (hH : Hyp σ P x y S n balanced K) {α γ : ℝ} {r0 t : ℕ} {f : Ω} (hf : σ f ≠ 0)
    (hG : good σ P S balanced α γ r0 t f) :
    ∃ m₁ m₂ : Fin (2 ^ (r0 + 1)), (m₁ : ℕ) < 2 ^ r0 ∧ 2 ^ r0 ≤ (m₂ : ℕ) ∧
      γ * 2 ^ (r0 + 1) ≤ ((m₂ : ℕ) : ℝ) - (m₁ : ℕ) - 1 ∧
      (∀ Q : Ω → Prop, (∀ y, P y = P f → scell S t y = scell S t f → (Q y ↔ cand S r0 t m₁ y)) →
        α ≤ Likelihood.cavg σ (gPS P S t) (Likelihood.ind Q) f) ∧
      (∀ Q : Ω → Prop, (∀ y, P y = P f → scell S t y = scell S t f → (Q y ↔ cand S r0 t m₂ y)) →
        α ≤ Likelihood.cavg σ (gPS P S t) (Likelihood.ind Q) f) := by
  obtain ⟨-, kL, kR, hkL, hkR, hmL, hmR, hsep⟩ := hG
  set K0 := scell S t f
  have h2 : (0 : ℤ) < 2 ^ r0 := by positivity
  have eL := Int.emod_add_mul_ediv kL (2 ^ r0)
  have eR := Int.emod_add_mul_ediv kR (2 ^ r0)
  rw [hkL] at eL
  rw [hkR] at eR
  have aL0 := Int.emod_nonneg kL h2.ne'
  have aL1 := Int.emod_lt_of_pos kL h2
  have aR0 := Int.emod_nonneg kR h2.ne'
  have aR1 := Int.emod_lt_of_pos kR h2
  have hpow : (2 : ℤ) ^ (r0 + 1) = 2 * 2 ^ r0 := by ring
  have hpowN : (2 : ℕ) ^ (r0 + 1) = 2 * 2 ^ r0 := by ring
  set d₁ := kL % 2 ^ r0
  set d₂ := 2 ^ r0 + kR % 2 ^ r0
  have hd₁ : ((d₁.toNat : ℕ) : ℤ) = d₁ := Int.toNat_of_nonneg aL0
  have hd₂ : ((d₂.toNat : ℕ) : ℤ) = d₂ := Int.toNat_of_nonneg (by positivity)
  have b1 : d₁.toNat < 2 ^ r0 := by
    have : ((d₁.toNat : ℕ) : ℤ) < ((2 ^ r0 : ℕ) : ℤ) := by rw [hd₁]; push_cast; exact aL1
    exact_mod_cast this
  have b2 : 2 ^ r0 ≤ d₂.toNat := by
    have : ((2 ^ r0 : ℕ) : ℤ) ≤ ((d₂.toNat : ℕ) : ℤ) := by rw [hd₂]; push_cast; linarith
    exact_mod_cast this
  have b2' : d₂.toNat < 2 ^ (r0 + 1) := by
    have : ((d₂.toNat : ℕ) : ℤ) < ((2 ^ (r0 + 1) : ℕ) : ℤ) := by
      rw [hd₂]; push_cast; rw [hpow]; linarith
    exact_mod_cast this
  have hkLe : kL = 2 ^ (r0 + 1) * K0 + d₁ := by rw [hpow]; linarith
  have hkRe : kR = 2 ^ (r0 + 1) * K0 + d₂ := by rw [hpow]; linarith
  have hσ := hH.nonneg
  have hden : 0 < Covariance.mass σ {f' | P f' = P f ∧ scell S t f' = scell S t f} :=
    Covariance.mass_pos_of_mem hσ ⟨rfl, rfl⟩ hf
  have hden' : Covariance.mass σ {y | gPS P S t y = gPS P S t f} =
      Covariance.mass σ {f' | P f' = P f ∧ scell S t f' = scell S t f} := by
    congr 1; ext y; simp only [Set.mem_ofPred_eq]; exact gPS_iff hH t f y
  refine ⟨⟨d₁.toNat, by rw [hpowN]; omega⟩, ⟨d₂.toNat, b2'⟩, b1, b2, ?_, ?_, ?_⟩
  · have e : ((d₂.toNat : ℕ) : ℝ) - (d₁.toNat : ℕ) = (kR : ℝ) - kL := by
      have : ((d₂.toNat : ℕ) : ℤ) - (d₁.toNat : ℕ) = kR - kL := by
        rw [hd₁, hd₂]; linarith
      exact_mod_cast this
    simp only
    rw [e]
    linarith
  · intro Q hQ
    rw [cavg_ind_eq, hden', cand_set hH aL0 (by rw [hpow]; linarith) hkLe _ hd₁ Q hQ,
      le_div_iff₀ hden]
    exact hmL
  · intro Q hQ
    rw [cavg_ind_eq, hden', cand_set hH (by positivity) (by rw [hpow]; linarith) hkRe _ hd₂ Q hQ,
      le_div_iff₀ hden]
    exact hmR

open Classical in
omit [Fintype Ω] in
theorem pair_close' {A : ℝ} (hA : 0 ≤ A) {f f' : Ω} {j i : ℕ}
    (hR : f' ∈ Rset x y S n A j f) (hi : i ≤ n f) :
    Covariance.dcell i (S f') = Covariance.dcell i (S f) ∧ Covariance.dcell j (x f') =
        Covariance.dcell j (x f) ∧
    |Zv x y S i f - Zv x y S i f'| ≤ (A + 3) / (2 ^ i * 2 ^ j) ∧
    |Wv x y S j f - Wv x y S j f'| ≤ (A + 3) / (2 ^ i * 2 ^ j) := by
  obtain ⟨hSn, hxj, hZn⟩ := hR
  have hSn' : Covariance.dcell (n f) (S f') = Covariance.dcell (n f) (S f) := hSn
  have hxj' : Covariance.dcell j (x f') = Covariance.dcell j (x f) := hxj
  have hsi := Covariance.dcell_mono hi hSn'
  refine ⟨hsi, hxj', ?_⟩
  have hdn : Covariance.dleft (n f) (S f') = Covariance.dleft (n f)
      (S f) := Covariance.dleft_eq_of_dcell_eq hSn'
  have hdi : Covariance.dleft i (S f') = Covariance.dleft i
      (S f) := Covariance.dleft_eq_of_dcell_eq hsi
  have hdj : Covariance.dleft j (x f') = Covariance.dleft j
      (x f) := Covariance.dleft_eq_of_dcell_eq hxj'
  have hv : |(y f - Covariance.dleft (n f) (S f) * x f) - (y f' - Covariance.dleft (n f)
      (S f) * x f')| ≤
      A * (1 / 2 ^ j) * (1 / 2 ^ n f) := by
    unfold Zv Covariance.Zfun at hZn
    rw [hdn, abs_sub_comm] at hZn
    refine hZn.trans (le_of_eq ?_)
    rw [pow_add]
    field_simp
  have hx : Covariance.dleft j (x f) ≤ x f ∧ x f ≤ Covariance.dleft j (x f) + 1 / 2 ^ j :=
    ⟨Covariance.dleft_le _ _, (Covariance.lt_dleft_add _ _).le⟩
  have hx' : Covariance.dleft j (x f) ≤ x f' ∧ x f' ≤ Covariance.dleft j (x f) + 1 / 2 ^ j := by
    rw [← hdj]; exact ⟨Covariance.dleft_le _ _, (Covariance.lt_dleft_add _ _).le⟩
  have hs : Covariance.dleft i (S f) ≤ S f ∧ S f ≤ Covariance.dleft i (S f) + 1 / 2 ^ i :=
    ⟨Covariance.dleft_le _ _, (Covariance.lt_dleft_add _ _).le⟩
  have hs' : Covariance.dleft i (S f) ≤ S f' ∧ S f' ≤ Covariance.dleft i (S f) + 1 / 2 ^ i := by
    rw [← hdi]; exact ⟨Covariance.dleft_le _ _, (Covariance.lt_dleft_add _ _).le⟩
  have hsn : Covariance.dleft i (S f) ≤ Covariance.dleft (n f) (S f) ∧
      Covariance.dleft (n f) (S f) ≤ Covariance.dleft i (S f) + 1 / 2 ^ i :=
    ⟨dleft_le_dleft hi _, (Covariance.dleft_le _ _).trans (Covariance.lt_dleft_add _ _).le⟩
  obtain ⟨h1, h2⟩ := MutualInfo.pair_close hA hi hx hx' hs hs' hsn hv
  have hp : (0 : ℝ) < 2 ^ i * 2 ^ j := by positivity
  have eZ : Zv x y S i f - Zv x y S i f' =
      (y f - Covariance.dleft i (S f) * x f) - (y f' - Covariance.dleft i (S f) * x f') := by
    unfold Zv Covariance.Zfun; rw [hdi]
  have eW : Wv x y S j f - Wv x y S j f' =
      (y f - S f * (x f - Covariance.dleft j (x f)) - Covariance.dleft i
          (S f) * Covariance.dleft j (x f)) -
        (y f' - S f' * (x f' - Covariance.dleft j (x f)) -
          Covariance.dleft i (S f) * Covariance.dleft j (x f)) := by
    unfold Wv Covariance.Wfun; rw [hdj]; ring
  constructor
  · rw [eZ, le_div_iff₀ hp]
    rw [← mul_sub, abs_mul, abs_of_pos hp] at h1
    rw [mul_comm]; exact h1
  · rw [eW, le_div_iff₀ hp]
    rw [← mul_sub, abs_mul, abs_of_pos hp] at h2
    rw [mul_comm]; exact h2

open Classical in
theorem sepB (hH : Hyp σ P x y S n balanced K) {f f' : Ω} {j r : ℕ} {κ : ℝ}
    (hκ : 4 / 2 ^ r ≤ κ / 2) (hfar : κ / 2 ^ j ≤ |x f - x f'|) {ω ω' : Ω}
    (h1 : Xn x (j + r) ω = Xn x (j + r) f) (h2 : Xn x (j + r) ω' = Xn x (j + r) f') :
    κ / 2 ≤ 2 ^ j * |x ω - x ω'| := by
  have d1 := Covariance.abs_sub_lt_of_dcell_eq ((Xn_eq_iff hH (j + r) ω f).1 h1)
  have d2 := Covariance.abs_sub_lt_of_dcell_eq ((Xn_eq_iff hH (j + r) ω' f').1 h2)
  have t1 : |x f - x f'| ≤ |x ω - x f| + |x ω - x ω'| + |x ω' - x f'| := by
    have a := abs_sub_le (x f) (x ω) (x f')
    have b := abs_sub_le (x ω) (x ω') (x f')
    rw [abs_sub_comm (x f) (x ω)] at a
    linarith
  have key : κ / 2 ^ j - 2 * (1 / 2 ^ (j + r)) ≤ |x ω - x ω'| := by linarith
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e : (2 : ℝ) ^ j * (κ / 2 ^ j - 2 * (1 / 2 ^ (j + r))) = κ - 2 / 2 ^ r := by
    rw [pow_add]; field_simp
  have hr : 2 / (2 : ℝ) ^ r ≤ 4 / 2 ^ r := by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  calc κ / 2 ≤ κ - 2 / 2 ^ r := by linarith
    _ = 2 ^ j * (κ / 2 ^ j - 2 * (1 / 2 ^ (j + r))) := e.symm
    _ ≤ 2 ^ j * |x ω - x ω'| := mul_le_mul_of_nonneg_left key hp.le

open Classical in
theorem lU_iff (hH : Hyp σ P x y S n balanced K) (θW : ℕ → ℝ) (B j i : ℕ) (f ω : Ω) :
    lU x y S θW B j i ω = lU x y S θW B j i f ↔
      ω ∈ Covariance.Pev S x i j f ∩ Covariance.Hev S x y (θW j) B i j f := by
  unfold lU
  simp only [Prod.mk.injEq]
  rw [Xn_eq_iff hH, Sn_eq_iff hH]
  simp only [Covariance.Pev, Covariance.Hev, Covariance.cellEv, Covariance.gridEv,
      Set.mem_inter_iff,
    Set.mem_ofPred_eq, gc, Wv]
  tauto

open Classical in
theorem lV_iff (hH : Hyp σ P x y S n balanced K) (θZ : ℕ → ℝ) (B i j : ℕ) (f ω : Ω) :
    lV x y S θZ B i j ω = lV x y S θZ B i j f ↔
      ω ∈ Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f := by
  unfold lV
  simp only [Prod.mk.injEq]
  rw [Xn_eq_iff hH, Sn_eq_iff hH]
  simp only [Covariance.Pev, Covariance.Tev, Covariance.cellEv, Covariance.gridEv,
      Set.mem_inter_iff,
    Set.mem_ofPred_eq, gc, Zv]
  tauto

open Classical in
theorem lR_iff (hH : Hyp σ P x y S n balanced K) (θZ : ℕ → ℝ) (B c k i j : ℕ) (f ω : Ω) :
    lR x y S θZ B c k i j ω = lR x y S θZ B c k i j f ↔
      ω ∈ Covariance.Gev S x y (θZ k) B c i j k f := by
  unfold lR
  simp only [Prod.mk.injEq]
  rw [Xn_eq_iff hH, Sn_eq_iff hH]
  simp only [Covariance.Gev, Covariance.cellEv, Covariance.gridEv, Set.mem_inter_iff,
      Set.mem_ofPred_eq, gc, Zv]
  tauto

open Classical in
theorem kl_terms (hH : Hyp σ P x y S n balanced K) (θW θZ : ℕ → ℝ) (B r i j : ℕ) {χ : ℝ}
    {f f₀ : Ω} (hP : f₀ ∈ Covariance.Pev S x i j f) (hHc : f₀ ∈ Covariance.Hev S x y (θW j) B i j f)
    (hTc : f₀ ∈ Covariance.Tev S x y (θZ i) B i j f) (hk : Dij σ x y S θW θZ B r i j f₀ ≤ χ) :
    Covariance.kl σ (fun ω => (Sn S (i + r) ω, gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j ω)))
        (Covariance.Pev S x i j f ∩ (Covariance.Hev S x y (θW j) B i j f ∩
          {ω | Xn x (j + r) ω = Xn x (j + r) f₀}))
        (Covariance.Pev S x i j f ∩ Covariance.Hev S x y (θW j) B i j f) ≤ χ ∧
    Covariance.avg σ (Covariance.Pev S x i j f ∩ (Covariance.Hev S x y (θW j) B i j f ∩
          {ω | Xn x (j + r) ω = Xn x (j + r) f₀}))
        ((Covariance.Tev S x y (θZ i) B i j f).indicator fun ω =>
          Covariance.kl σ (Sn S (i + r))
            (Covariance.Pev S x i j f ∩ (Covariance.Tev S x y (θZ i) B i j f ∩
              {ω' | Xn x (j + r) ω' = Xn x (j + r) ω ∧
                gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i ω') =
                  gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i ω)}))
            (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f)) ≤ χ := by
  have hσ : ∀ ω, 0 ≤ σ ω := hH.nonneg
  unfold Dij at hk
  have hA0 := MutualInfo.klCond_nonneg hσ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f₀
  have hB0 := MutualInfo.condExp_nonneg hσ (lG x y S θW B r i j) (F := fun ω' =>
      if lV x y S θZ B i j ω' = lV x y S θZ B i j f₀ then
        MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) ω'
      else 0) (fun ω' => by
        split_ifs
        · exact MutualInfo.klCond_nonneg hσ _ _ _ _
        · exact le_refl 0) f₀
  have hUf : lU x y S θW B j i f₀ = lU x y S θW B j i f := (lU_iff hH θW B j i f f₀).2 ⟨hP, hHc⟩
  have hVf : lV x y S θZ B i j f₀ = lV x y S θZ B i j f := (lV_iff hH θZ B i j f f₀).2 ⟨hP, hTc⟩
  constructor
  · have e := klCond_eq_kl σ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f₀
      (Covariance.Pev S x i j f ∩ (Covariance.Hev S x y (θW j) B i j f ∩
          {ω | Xn x (j + r) ω = Xn x (j + r) f₀}))
      (Covariance.Pev S x i j f ∩ Covariance.Hev S x y (θW j) B i j f)
      (fun ω _ => by
        rw [hUf, lU_iff hH]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto)
      (fun ω _ => by rw [hUf, lU_iff hH])
    change Covariance.kl σ (lA x y S θW r j i) _ _ ≤ χ
    rw [← e]
    linarith
  · have e := condExp_eq_avg σ (lG x y S θW B r i j) (fun ω' =>
        if lV x y S θZ B i j ω' = lV x y S θZ B i j f₀ then
          MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) ω'
        else 0)
      ((Covariance.Tev S x y (θZ i) B i j f).indicator fun ω =>
          Covariance.kl σ (Sn S (i + r))
            (Covariance.Pev S x i j f ∩ (Covariance.Tev S x y (θZ i) B i j f ∩
              {ω' | Xn x (j + r) ω' = Xn x (j + r) ω ∧
                gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i ω') =
                  gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i ω)}))
            (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f))
      f₀
      (Covariance.Pev S x i j f ∩ (Covariance.Hev S x y (θW j) B i j f ∩
          {ω | Xn x (j + r) ω = Xn x (j + r) f₀}))
      (fun ω _ => by
        have hl : lG x y S θW B r i j ω = lG x y S θW B r i j f₀ ↔
            lU x y S θW B j i ω = lU x y S θW B j i f₀ ∧
              Xn x (j + r) ω = Xn x (j + r) f₀ := by
          unfold lG lU; simp only [Prod.mk.injEq]; tauto
        rw [hl, hUf, lU_iff hH]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto)
      (fun ω hωE _ => by
        by_cases hT : ω ∈ Covariance.Tev S x y (θZ i) B i j f
        · have hVω : lV x y S θZ B i j ω = lV x y S θZ B i j f :=
            (lV_iff hH θZ B i j f ω).2 ⟨hωE.1, hT⟩
          rw [ite_eq_left (hVω.trans hVf.symm), Set.indicator_apply, ite_eq_left hT]
          refine klCond_eq_kl σ (Sn S (i + r)) (lY x y S θZ r i j)
            (lV x y S θZ B i j) ω _ _ (fun y' _ => ?_) (fun y' _ => ?_)
          · rw [hVω, lV_iff hH]
            unfold lY
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
            tauto
          · rw [hVω, lV_iff hH]
        · rw [Set.indicator_apply, ite_eq_right hT, ite_eq_right]
          intro he
          exact hT ((lV_iff hH θZ B i j f ω).1 (he.trans hVf)).2)
    rw [← e]
    linarith

end Inc
end Prop71
end Halving
