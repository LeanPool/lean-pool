/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.IncrementAux

/-! # The covering increment under good grid events -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

variable {Ω ρ : Type} [Fintype Ω]

open Classical in
theorem exists_Eq7_13Concl (c : ℕ) (ε₀ γ κ₀ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hκ₀ : 0 < κ₀) :
    ∃ C12 : ℝ, 0 < C12 ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∀ ω : ℝ, 0 < ω →
      ∃ r : ℕ, ∃ χ : ℝ, 0 < χ ∧ ∀ (Ω : Type) [Fintype Ω], Eq713Concl Ω c ε₀ γ κ₀ ω χ C12 B r := by
  obtain ⟨C12, hC, B₀, hB⟩ := Covariance.eq7_13.{0, 0, 0, 0, 0} c ε₀ γ κ₀ hε₀ hγ hκ₀
  refine ⟨C12, hC, B₀, fun B hB0 ω hω => ?_⟩
  obtain ⟨r, χ, hχ, h⟩ := hB B hB0 ω hω
  refine ⟨r, χ, hχ, fun Ω _ => ?_⟩
  intro σ s x y f i j k θW θZi θZk ah bh wh zh β₁ β₂ J₁ J₂ hL hBi hki hik h1 h2
  exact h σ s x y f i j k θW θZi θZk ah bh wh zh β₁ β₂ J₁ J₂ hL hBi hki hik h1 h2

open Classical in
private theorem covariance_candidate_mass_bound
    {Ω ρ : Type}
    [Fintype Ω]
    (σ : Ω → ℝ)
    (P : Ω → ρ)
    (x y S : Ω → ℝ)
    (n : Ω → ℕ)
    (balanced : ℕ → ℤ → Prop)
    (K : ℕ)
    (hH : Hyp σ P x y S n balanced K)
    (α ω : ℝ)
    (B Nj : ℕ)
    {r0 : ℕ}
    (f : Ω)
    (hf : σ f ≠ 0)
    (j : ℕ)
    (hj : j ≤ Nj)
    (θZ : ℕ → ℝ)
    (i : ℕ)
    (hσ : ∀ (ω' : Ω), 0 ≤ σ ω')
    (hsep' : ∀ (m : Fin (2 ^ (r0 + 1))),
    α ≤ Likelihood.cavg σ (gPS P S i) (Likelihood.ind (cand S r0 i m)) f →
    ∀ j' ≤ Nj, ω ≤ Likelihood.cavg σ (lV x y S θZ B i j') (Likelihood.ind (cand S r0 i m)) f) :
    ∀ (m : Fin (2 ^ (r0 + 1))),
      α ≤ Likelihood.cavg σ (gPS P S i) (Likelihood.ind (cand S r0 i m)) f →
        ω * Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f) ≤
          Covariance.mass σ
            (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f ∩
              {ω' | 2 ^ i * (S ω' - Covariance.dleft i (S f)) ∈ Set.Ico (↑↑m / 2 ^ (r0 + 1))
                  ((↑↑m + 1) / 2 ^ (r0 + 1))}) := by
  intro m hm
  have hw := hsep' m hm j hj
  rw [Inc.cavg_ind_eq] at hw
  have e1 : Covariance.mass σ {y' | lV x y S θZ B i j y' = lV x y S θZ B i j f} =
      Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f) := by
    congr 1; ext y'; exact Inc.lV_iff hH θZ B i j f y'
  have e2 : Covariance.mass σ {y' | lV x y S θZ B i j y' = lV x y S θZ B i j f ∧ cand S r0 i m y'} =
      Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f ∩
        {ω' | 2 ^ i * (S ω' - Covariance.dleft i (S f)) ∈
          Set.Ico ((m : ℕ) / (2 : ℝ) ^ (r0 + 1)) (((m : ℕ) + 1) / (2 : ℝ) ^ (r0 + 1))}) := by
    congr 1; ext y'
    change (lV x y S θZ B i j y' = lV x y S θZ B i j f ∧ cand S r0 i m y') ↔ _
    rw [Inc.lV_iff hH]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hP, hT⟩, hc⟩
      exact ⟨⟨hP, hT⟩, (Inc.cand_iff_mem hH r0 i m hP.1).1 hc⟩
    · rintro ⟨⟨hP, hT⟩, hc⟩
      exact ⟨⟨hP, hT⟩, (Inc.cand_iff_mem hH r0 i m hP.1).2 hc⟩
  have hpos : 0 < Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y
      (θZ i) B i j f) :=
    Covariance.mass_pos_of_mem hσ ⟨⟨rfl, rfl⟩, rfl⟩ hf
  rw [e1, e2, le_div_iff₀ hpos] at hw
  exact hw

open Classical in
theorem eq7_14_of_good {σ : Ω → ℝ} {P : Ω → ρ} {x y S : Ω → ℝ} {n : Ω → ℕ}
    {balanced : ℕ → ℤ → Prop} {K : ℕ} (hH : Hyp σ P x y S n balanced K)
    {α γ χ ω ε₀ κx C12 A : ℝ} {B c r r0 Nj : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hcB : c ≤ B) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (h8 : Eq713Concl Ω c ε₀ γ (κx / 2) ω χ C12 B r)
    (hpair : A + 4 < ε₀ * 2 ^ B) (hr : 4 / 2 ^ r ≤ κx / 2)
    {f f' : Ω} (hf : σ f ≠ 0) (hf' : σ f' ≠ 0) {j : ℕ} (hj : j ≤ Nj)
    (hR : f' ∈ Rset x y S n A j f) (hsep : κx / 2 ^ j ≤ |x f - x f'|) (θW θZ : ℕ → ℝ)
    {i : ℕ} (hgood : i ∈ Gset σ P S n balanced α γ r0 f) (hBi : B ≤ i)
    (hD : Dij σ x y S θW θZ B r i j f ≤ χ) (hD' : Dij σ x y S θW θZ B r i j f' ≤ χ)
    (hsepF : ¬ SepFail σ P x y S θZ B r0 Nj i α ω f)
    (hrat : hasBalanced S balanced B i f → ¬ RatFail σ P x y S θZ B c Nj (kOf S balanced B i f) i f)
    (hint : ¬ IntE x y S θW θZ ε₀ B c i j (kOf S balanced B i f) f) :
    SatEq714 (fun i => fij x y S σ (θW j) c j i f)
      (fun i => i ∈ Gset σ P S n balanced α γ r0 f) B (Real.logb 2 C12) (cstar α) i := by
  have hσ : ∀ ω', 0 ≤ σ ω' := hH.nonneg
  have hσf0 : 0 < σ f := lt_of_le_of_ne (hσ f) (Ne.symm hf)
  have hgood' := hgood
  unfold Gset at hgood'
  rw [Finset.mem_filter, Finset.mem_range] at hgood'
  obtain ⟨hin, hGi⟩ := hgood'
  unfold IntE at hint
  simp only [not_or, not_not] at hint
  obtain ⟨hIH, hIT, hIZk, hIW⟩ := hint
  obtain ⟨hsi, hxj, hZc, hWc⟩ := Inc.pair_close' hA hR hin.le
  have hHg' : Covariance.gcell (θW j) (2 ^ ((B : ℤ) - i - j)) (Wv x y S j f') =
      Covariance.gcell (θW j) (2 ^ ((B : ℤ) - i - j)) (Wv x y S j f) :=
    Inc.gcell_eq_of_close hIH hWc hpair
  have hTg' : Covariance.gcell (θZ i) (2 ^ ((B : ℤ) - i - j)) (Zv x y S i f') =
      Covariance.gcell (θZ i) (2 ^ ((B : ℤ) - i - j)) (Zv x y S i f) :=
    Inc.gcell_eq_of_close hIT hZc hpair
  obtain ⟨m₁, m₂, -, -, hγm, hc₁, hc₂⟩ := Inc.good_cands hH hf hGi
  have hsep' : ∀ m, α ≤ Likelihood.cavg σ (gPS P S i) (Likelihood.ind (cand S r0 i m)) f →
      ∀ j' ≤ Nj, ω ≤ Likelihood.cavg σ (lV x y S θZ B i j') (Likelihood.ind (cand S r0 i m)) f := by
    intro m hm j' hj'
    by_contra hlt
    exact hsepF ⟨m, hm, j', hj', not_le.1 hlt⟩
  have hM : (0 : ℝ) < 2 ^ (r0 + 1) := by positivity
  have hmassJ : ∀ m : Fin (2 ^ (r0 + 1)),
      α ≤ Likelihood.cavg σ (gPS P S i) (Likelihood.ind (cand S r0 i m)) f →
      ω * Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f) ≤
        Covariance.mass σ (Covariance.Pev S x i j f ∩ Covariance.Tev S x y (θZ i) B i j f ∩
          {ω' | 2 ^ i * (S ω' - Covariance.dleft i (S f)) ∈
            Set.Ico ((m : ℕ) / (2 : ℝ) ^ (r0 + 1)) (((m : ℕ) + 1) / (2 : ℝ) ^ (r0 + 1))}) := by
    exact covariance_candidate_mass_bound σ P x y S n balanced K hH α ω B Nj f hf j hj θZ i hσ
      hsep'
  have hL7 : Covariance.Lemma7_2Local ε₀ γ (κx / 2) ω χ B r σ S x y f i j (θW j) (θZ i)
      (Sn S (i + r)) (Xn x (j + r))
      (fun ω' => gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j ω'))
      (fun ω' => gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i ω'))
      (Xn x (j + r) f) (Xn x (j + r) f')
      (Set.Ico ((m₁ : ℕ) / (2 : ℝ) ^ (r0 + 1)) (((m₁ : ℕ) + 1) / (2 : ℝ) ^ (r0 + 1)))
      (Set.Ico ((m₂ : ℕ) / (2 : ℝ) ^ (r0 + 1)) (((m₂ : ℕ) + 1) / (2 : ℝ) ^ (r0 + 1))) :=
    { nonneg := hσ
      sample := hf
      fine_a := by
        intro ω₁ _ ω₂ _ he
        exact (Covariance.abs_sub_lt_of_dcell_eq ((Inc.Sn_eq_iff hH (i + r) ω₁ ω₂).1 he)).le
      fine_b := by
        intro ω₁ _ ω₂ _ he
        exact (Covariance.abs_sub_lt_of_dcell_eq ((Inc.Xn_eq_iff hH (j + r) ω₁ ω₂).1 he)).le
      fine_w := by
        intro ω₁ _ ω₂ _ he
        have h := Covariance.abs_sub_lt_of_gcell_eq (by positivity) he
        rw [zpow_neg, zpow_natCast, ← one_div] at h
        exact h.le
      fine_z := by
        intro ω₁ _ ω₂ _ he
        have h := Covariance.abs_sub_lt_of_gcell_eq (by positivity) he
        rw [zpow_neg, zpow_natCast, ← one_div] at h
        exact h.le
      interior_H := hIH
      interior_T := hIT
      sep_J := by
        intro u hu v hv
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        have hu2 := hu.2
        have hv1 := hv.1
        have e : ((m₂ : ℕ) : ℝ) / 2 ^ (r0 + 1) - (((m₁ : ℕ) : ℝ) + 1) / 2 ^ (r0 + 1) =
            (((m₂ : ℕ) : ℝ) - (m₁ : ℕ) - 1) / 2 ^ (r0 + 1) := by ring
        have : γ ≤ (((m₂ : ℕ) : ℝ) - (m₁ : ℕ) - 1) / 2 ^ (r0 + 1) := by
          rw [le_div_iff₀ hM]; linarith
        linarith
      mass_J₁ := hmassJ m₁ (hc₁ _ (fun _ _ _ => Iff.rfl))
      mass_J₂ := hmassJ m₂ (hc₂ _ (fun _ _ _ => Iff.rfl))
      sep_B := by
        intro ω₁ _ ω₂ _ h1 h2
        exact Inc.sepB hH hr hsep h1 h2
      pos₁ := Covariance.mass_pos_of_mem hσ ⟨⟨rfl, rfl⟩, rfl, rfl⟩ hf
      pos₂ := Covariance.mass_pos_of_mem hσ ⟨⟨hsi, hxj⟩, hHg', rfl⟩ hf'
      kl₁ := (Inc.kl_terms hH θW θZ B r i j ⟨rfl, rfl⟩ rfl rfl hD).1
      kl₂ := (Inc.kl_terms hH θW θZ B r i j ⟨hsi, hxj⟩ hHg' hTg' hD').1
      kl₁' := (Inc.kl_terms hH θW θZ B r i j ⟨rfl, rfl⟩ rfl rfl hD).2
      kl₂' := (Inc.kl_terms hH θW θZ B r i j ⟨hsi, hxj⟩ hHg' hTg' hD').2 }
  have hS : ∀ t, Likelihood.Meas (Sn S (t + 1)) (Sn S t) := Inc.Sn_meas hH
  set goods := (Ico (i - B) i).filter (fun t => t ∈ Gset σ P S n balanced α γ r0 f) with hgoods
  have hgoods_mem : ∀ t ∈ goods, t ∈ Ico (i - B) i ∧ balanced t (scell S t f) ∧
      good σ P S balanced α γ r0 t f := by
    intro t ht
    rw [hgoods, Finset.mem_filter] at ht
    have h2 := ht.2
    unfold Gset at h2
    rw [Finset.mem_filter] at h2
    exact ⟨ht.1, h2.2.1, h2.2⟩
  have hinter : Ico (i - B) i ∩ goods = goods :=
    Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  unfold SatEq714
  refine ⟨hBi, ?_⟩
  by_cases hex : ∃ k, k ∈ Ico (i - B) i ∧ balanced k (scell S k f)
  · have hk : kOf S balanced B i f = Nat.find hex := by unfold kOf; rw [dite_eq_left hex]
    obtain ⟨hkI, hkm⟩ := Nat.find_spec hex
    have hkI' := Finset.mem_Ico.1 hkI
    rw [hk] at hIZk hrat
    have hratk := hrat ⟨Nat.find hex, hkI, hkm⟩
    have h39 := h8 σ S x y f i j (Nat.find hex) (θW j) (θZ i) (θZ (Nat.find hex)) _ _ _ _ _ _ _ _
      hL7 hBi (by omega) (by omega) hIZk hIW
    have hpv : Likelihood.pv σ (lR x y S θZ B c (Nat.find hex) i j) (Sn S i) (Sn S i f) f =
        Covariance.mass σ (Covariance.cellEv S i f ∩
          Covariance.Gev S x y (θZ (Nat.find hex)) B c i j (Nat.find hex) f) /
        Covariance.mass σ (Covariance.Gev S x y (θZ (Nat.find hex)) B c i j (Nat.find hex) f) := by
      rw [Inc.pv_eq]
      congr 1
      · congr 1
        ext ω'
        change (_ ∧ _) ↔ _
        rw [Inc.lR_iff hH, Inc.Sn_eq_iff hH, Set.mem_inter_iff]
        exact and_comm
      · congr 1
        ext ω'
        exact Inc.lR_iff hH θZ B c (Nat.find hex) i j f ω'
    have hsepG : ∀ t ∈ goods, Nat.find hex ≤ t → t < i →
        Likelihood.pv σ (fun x' => (P x', Sn S t x')) (Sn S (t + 1)) (Sn S (t + 1) f) f ≤
            1 - α := by
      intro t ht _ _
      obtain ⟨-, -, hGt⟩ := hgoods_mem t ht
      obtain ⟨n₁, n₂, hn₁, hn₂, -, hd₁, hd₂⟩ := Inc.good_cands hH hf hGt
      have hcell : ∀ y', P y' = P f → scell S t y' = scell S t f → Sn S t y' = Sn S t f :=
        fun y' _ hs => (Inc.Sn_eq_iff hH t y' f).2 hs
      have hV : ∀ (m : Fin (2 ^ (r0 + 1))) (q : ℕ), (m : ℕ) / 2 ^ r0 = q → ∀ x',
          (cand S r0 t m x' ∧ Sn S t x' = Sn S t f) → Sn S (t + 1) x' = 2 * Sn S t f + q := by
        intro m q hq x' hx'
        obtain ⟨hc, he⟩ := hx'
        unfold cand at hc
        have h1 := Inc.ccell_div_pow (hH.S_mem x').1 (hH.S_mem x').2 (t + 1) r0
        change ccell (t + 1) (S x') = _
        rw [h1]
        change Sn S (t + 1 + r0) x' / 2 ^ r0 = _
        rw [hc, he, ← hq,
          show 2 ^ (r0 + 1) * Sn S t f + (m : ℕ) = (m : ℕ) + 2 ^ r0 * (2 * Sn S t f) by ring,
          Nat.add_mul_div_left _ _ (by positivity)]
        ring
      have hq1 : (n₁ : ℕ) / 2 ^ r0 = 0 := Nat.div_eq_of_lt hn₁
      have hq2 : (n₂ : ℕ) / 2 ^ r0 = 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [one_mul]; exact hn₂
        · have h1 := n₂.isLt
          have h2 : (2 : ℕ) ^ (r0 + 1) = (1 + 1) * 2 ^ r0 := by ring
          omega
      exact Likelihood.pv_le_of_sep hσ (gPS P S t) (Sn S (t + 1))
        (V₁ := fun x' => cand S r0 t n₁ x' ∧ Sn S t x' = Sn S t f)
        (V₂ := fun x' => cand S r0 t n₂ x' ∧ Sn S t x' = Sn S t f)
        (h₁ := 2 * Sn S t f + 0) (h₂ := 2 * Sn S t f + 1) (by omega)
        (hV n₁ 0 hq1) (hV n₂ 1 hq2) f
        (hd₁ _ (fun y' hP hs => ⟨fun h => h.1, fun h => ⟨h, hcell y' hP hs⟩⟩))
        (hd₂ _ (fun y' hP hs => ⟨fun h => h.1, fun h => ⟨h, hcell y' hP hs⟩⟩))
    have hfirst : ∀ t ∈ goods, i - B ≤ t → t < i → Nat.find hex ≤ t := by
      intro t ht _ _
      obtain ⟨htI, htm, -⟩ := hgoods_mem t ht
      exact Nat.find_min' hex ⟨htI, htm⟩
    have h47 := Likelihood.eq7_14 hσ P (Sn S) hS (lR x y S θZ B c (Nat.find hex) i) Nj B
      (Nat.find hex) i (by omega) hσf0 hratk hj goods hα0.le hα1 hsepG hfirst
      (C₁₂ := C12) (fi := fij x y S σ (θW j) c j i f) (fiB := fij x y S σ (θW j) c j (i - B) f)
      (by rw [hpv]; exact h39)
    rw [hinter] at h47
    exact h47
  · have hk : kOf S balanced B i f = i := by unfold kOf; rw [dite_eq_right hex]
    rw [hk] at hIZk
    have h39 := h8 σ S x y f i j i (θW j) (θZ i) (θZ i) _ _ _ _ _ _ _ _
      hL7 hBi le_rfl (by omega) hIZk hIW
    have hr0 : 0 < Covariance.mass σ (Covariance.cellEv S i f ∩ Covariance.Gev S x y
        (θZ i) B c i j i f) :=
      Covariance.mass_pos_of_mem hσ ⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩⟩ hf
    have hr1 : Covariance.mass σ (Covariance.cellEv S i f ∩ Covariance.Gev S x y
        (θZ i) B c i j i f) ≤
        Covariance.mass σ (Covariance.Gev S x y (θZ i) B c i j i f) :=
      Covariance.mass_mono hσ Set.inter_subset_right
    have hlog : Real.logb 2 (Covariance.mass σ (Covariance.cellEv S i f ∩ Covariance.Gev S x y
        (θZ i) B c i j i f) /
        Covariance.mass σ (Covariance.Gev S x y (θZ i) B c i j i f)) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (div_nonneg hr0.le (hr0.trans_le hr1).le)
        ((div_le_one (hr0.trans_le hr1)).2 hr1)
    have hnone : Ico (i - B) i ∩ goods = ∅ := by
      rw [hinter, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨htI, htm, -⟩ := hgoods_mem t ht
      exact hex ⟨t, htI, htm⟩
    have h47 := Likelihood.eq7_14_noBalanced B i hB goods hnone α (C₁₂ := C12)
      (fi := fij x y S σ (θW j) c j i f) (fiB := fij x y S σ (θW j) c j (i - B) f)
      (by unfold fij; linarith)
    rw [hinter] at h47
    exact h47

end Prop71
end Halving
