/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop7_1.Lemma7_3
public import LeanPool.PlanarHalvingLines.Prop7_1.Lemma7_5
public import LeanPool.PlanarHalvingLines.Prop7_1.GridShifts
public import LeanPool.PlanarHalvingLines.Prop7_1.Monotone
public import LeanPool.PlanarHalvingLines.Prop7_1.Increment
public import LeanPool.PlanarHalvingLines.Prop7_1.Constants
public import LeanPool.PlanarHalvingLines.Prop7_1.Exceptions
public import LeanPool.PlanarHalvingLines.Prop7_1.Covering

/-! # The covering estimate of Proposition 7.1 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

namespace Main

open Classical in
theorem sum_ind_lt_le {ι : Type*} [Fintype ι] (w F : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ i, 0 ≤ F i) {t : ℝ} (ht : 0 < t) :
    ∑ i, w i * (if t < F i then (1 : ℝ) else 0) ≤ (∑ i, w i * F i) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · nlinarith [hw i]
  · have := hw i; have := hF i; nlinarith

open Classical in
theorem exists_lt_one {ι : Type*} [Fintype ι] (w h : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hlt : ∑ i, w i * h i < ∑ i, w i) : ∃ i, h i < 1 := by
  by_contra hne
  push Not at hne
  have : ∑ i, w i ≤ ∑ i, w i * h i :=
    Finset.sum_le_sum fun i _ => by nlinarith [hw i, hne i]
  linarith

open Classical in
theorem exists_sep {Ω : Type*} [Finite Ω] (x : Ω → ℝ) :
    ∃ J : ℕ, ∀ f f', x f ≠ x f' → 1 / (2 : ℝ) ^ J ≤ |x f - x f'| := by
  classical
  let := Fintype.ofFinite Ω
  set D := ((univ ×ˢ univ : Finset (Ω × Ω)).filter (fun p => x p.1 ≠ x p.2)).image
    (fun p => |x p.1 - x p.2|) with hD
  by_cases hne : D.Nonempty
  · set δ := D.min' hne with hδ
    have hδpos : 0 < δ := by
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 (D.min'_mem hne)
      rw [Finset.mem_filter] at hp
      rw [hδ, ← hpe]
      exact abs_pos.2 (sub_ne_zero.2 hp.2)
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / δ) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨J, fun f f' hff => ?_⟩
    have hmem : |x f - x f'| ∈ D :=
      Finset.mem_image.2 ⟨(f, f'), Finset.mem_filter.2 ⟨by simp, hff⟩, rfl⟩
    have h1 : δ ≤ |x f - x f'| := D.min'_le _ hmem
    have h2 : 1 / (2 : ℝ) ^ J ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδpos] at hJ
      linarith
    linarith
  · refine ⟨0, fun f f' hff => ?_⟩
    exact absurd ⟨_, Finset.mem_image.2 ⟨(f, f'), Finset.mem_filter.2 ⟨by simp, hff⟩, rfl⟩⟩ hne

open Classical in
theorem abs_lt_of_dcell {t t' : ℝ} {j : ℕ} (h : Covariance.dcell j t' = Covariance.dcell j t) :
    |t - t'| < 1 / 2 ^ j := by
  have e := Covariance.dleft_eq_of_dcell_eq h
  have a1 := Covariance.dleft_le j t
  have a2 := Covariance.lt_dleft_add j t
  have b1 := Covariance.dleft_le j t'
  have b2 := Covariance.lt_dleft_add j t'
  rw [e] at b1 b2
  rw [abs_lt]; constructor <;> linarith

open Classical in
theorem Eq7_13Concl_mono {Ω : Type} [Fintype Ω] {c : ℕ} {ε₀ γ κ₀ ω χ C12 : ℝ} {B r r' : ℕ}
    (hrr : r ≤ r') (h : Eq713Concl Ω c ε₀ γ κ₀ ω χ C12 B r) :
    Eq713Concl Ω c ε₀ γ κ₀ ω χ C12 B r' := by
  intro σ s x y f i j k θW θZi θZk ah bh wh zh β₁ β₂ J₁ J₂ hL
  have hle : ∀ m : ℕ, (1 : ℝ) / 2 ^ (m + r') ≤ 1 / 2 ^ (m + r) := fun m =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine h σ s x y f i j k θW θZi θZk ah bh wh zh β₁ β₂ J₁ J₂
    { hL with
      fine_a := fun ω hω ω' hω' he => (hL.fine_a ω hω ω' hω' he).trans (hle i)
      fine_b := fun ω hω ω' hω' he => (hL.fine_b ω hω ω' hω' he).trans (hle j)
      fine_w := fun ω hω ω' hω' he => (hL.fine_w ω hω ω' hω' he).trans (hle (i + j))
      fine_z := fun ω hω ω' hω' he => (hL.fine_z ω hω ω' hω' he).trans (hle (i + j)) }

end Main

open Main Asm

open Classical in
private theorem covering_bad_level_bound
    (α γ : ℝ)
    (r0 : ℕ)
    (ω : ℝ)
    (ε₀ : ℝ)
    (c : ℕ)
    (B : ℕ)
    (χ : ℝ)
    (r : ℕ)
    {Ω ρ : Type}
    [Fintype Ω]
    (σ : Ω → ℝ)
    (P : Ω → ρ)
    (x y S : Ω → ℝ)
    (n : Ω → ℕ)
    (balanced : ℕ → ℤ → Prop)
    (Jmax : ℕ)
    (Imax : ℕ)
    (hnI : ∀ (f : Ω), n f < Imax)
    (q : ℕ)
    (p : ℕ)
    (f : Ω)
    (j : ℕ)
    (f' : Ω)
    (hscell : ∀ i ≤ n f, scell S i f' = scell S i f)
    (G : Finset ℕ) (hGdef : G = Gset σ P S n balanced α γ r0 f)
    (hGn : ∀ i ∈ G, i < n f)
    (hGmaj : ∀ i ∈ G, balanced i (scell S i f))
    (Fl : Grid Jmax Imax q p → Finset ℕ)
    (hFl : Fl = fun ζ ↦
    {i ∈ G |
    i < B ∨
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f ∨
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f' ∨
    SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f ∨
    hasBalanced S balanced B i f ∧ RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f ∨
    IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f})
    (NI : Grid Jmax Imax q p → ℝ)
    (hNI : NI = fun ζ ↦ ↑(#({i ∈ G | IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j
        (kOf S balanced B i f) f}))) :
    ∀ (ζ : Grid Jmax Imax q p),
      ↑(#(Fl ζ)) ≤
        ↑B + Dcnt σ x y S balanced χ B r Jmax Imax ζ j f +
            Dcnt σ x y S balanced χ B r Jmax Imax ζ j f' +
            fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f +
          NI ζ := by
  intro ζ
  obtain ⟨A1, hA1d⟩ : ∃ s : Finset ℕ, s = G.filter (fun i => i < B) := ⟨_, rfl⟩
  obtain ⟨A2, hA2d⟩ : ∃ s : Finset ℕ, s = (range Imax).filter (fun i => balanced i (scell S i f) ∧
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f) := ⟨_, rfl⟩
  obtain ⟨A3, hA3d⟩ : ∃ s : Finset ℕ, s = (range Imax).filter (fun i => balanced i (scell S i f') ∧
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f') := ⟨_, rfl⟩
  obtain ⟨A4, hA4d⟩ : ∃ s : Finset ℕ, s = (range Imax).filter (fun i =>
    good σ P S balanced α γ r0 i f ∧ SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f) := ⟨_, rfl⟩
  obtain ⟨A5, hA5d⟩ : ∃ s : Finset ℕ, s = (range Imax).filter
      (fun i => hasBalanced S balanced B i f ∧
    RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f) := ⟨_, rfl⟩
  obtain ⟨A6, hA6d⟩ : ∃ s : Finset ℕ, s = G.filter (fun i =>
    IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f) := ⟨_, rfl⟩
  have hsub : Fl ζ ⊆ (((A1 ∪ A2) ∪ A3) ∪ (A4 ∪ A5)) ∪ A6 := by
    intro i hi
    rw [hFl] at hi
    obtain ⟨hiG, hfail⟩ := Finset.mem_filter.1 hi
    have hiI : i < Imax := lt_trans (hGn i hiG) (hnI f)
    rw [hA1d, hA2d, hA3d, hA4d, hA5d, hA6d]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases hfail with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hiG, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hiI, hGmaj i hiG, h⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨hiI, ?_, h⟩))
      rw [hscell i (hGn i hiG).le]; exact hGmaj i hiG
    · rw [hGdef] at hiG
      exact Or.inl (Or.inr (Or.inl ⟨hiI, (Finset.mem_filter.1 hiG).2, h⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hiI, h⟩))
    · exact Or.inr ⟨hiG, h⟩
  have c0 := Finset.card_le_card hsub
  have c1 := Finset.card_union_le (((A1 ∪ A2) ∪ A3) ∪ (A4 ∪ A5)) A6
  have c2 := Finset.card_union_le ((A1 ∪ A2) ∪ A3) (A4 ∪ A5)
  have c3 := Finset.card_union_le (A1 ∪ A2) A3
  have c4 := Finset.card_union_le A1 A2
  have c5 := Finset.card_union_le A4 A5
  have hA1 : A1.card ≤ B := by
    have : A1 ⊆ range B := fun i hi => by
      rw [hA1d] at hi; exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    exact (Finset.card_le_card this).trans (Finset.card_range B).le
  have hN : (Fl ζ).card ≤ B + A2.card + A3.card + (A4.card + A5.card) + A6.card := by omega
  have hN' : ((Fl ζ).card : ℝ) ≤ B + A2.card + A3.card + (A4.card + A5.card) + A6.card := by
    exact_mod_cast hN
  have e2 : (A2.card : ℝ) = Dcnt σ x y S balanced χ B r Jmax Imax ζ j f := by rw [hA2d]; rfl
  have e3 : (A3.card : ℝ) = Dcnt σ x y S balanced χ B r Jmax Imax ζ j f' := by rw [hA3d]; rfl
  have e45 : (A4.card : ℝ) + A5.card = fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f := by
    rw [hA4d, hA5d]; rfl
  have e6 : (A6.card : ℝ) = NI ζ := by rw [hA6d, hNI]
  rw [← e2, ← e3, ← e45, ← e6]
  exact hN'

open Classical in
private theorem covering_bad_level_average {ι : Type*} [Fintype ι]
    (w count bad badOther failure error : ι → ℝ) {B K η : ℝ}
    (hw : ∀ ζ, 0 ≤ w ζ) (hwSum : ∑ ζ, w ζ = 1) (hηK : 0 ≤ η * K) (hB : B ≤ η * K / 16)
    (hcount : ∀ ζ, count ζ ≤ B + bad ζ + badOther ζ + failure ζ + error ζ)
    (hbad : ∑ ζ, w ζ * bad ζ ≤ η * K / 16)
    (hbadOther : ∑ ζ, w ζ * badOther ζ ≤ η * K / 16)
    (hfailure : ∑ ζ, w ζ * failure ζ ≤ η * K / 16)
    (herror : ∑ ζ, w ζ * error ζ ≤ K * (6 * η / 256)) :
    ∑ ζ, w ζ * count ζ ≤ 5 * (η * K) / 16 := by
  have hsum : ∑ ζ, w ζ * count ζ ≤ ∑ ζ, w ζ * (B + bad ζ + badOther ζ + failure ζ + error ζ) :=
    Finset.sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left (hcount ζ) (hw ζ)
  have hconst : ∑ ζ, w ζ * B = B := by rw [← Finset.sum_mul, hwSum, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, hconst] at hsum
  have hsmall : K * (6 * η / 256) ≤ η * K / 16 := by
    calc K * (6 * η / 256) = 6 / 256 * (η * K) := by ring
      _ ≤ η * K / 16 := by linarith only [hηK]
  linarith only [hsum, hB, hbad, hbadOther, hfailure, herror, hsmall]

open Classical in
private theorem covering_discarded_level_bound
    (α γ κx A : ℝ)
    (r0 : ℕ)
    (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 2)
    (hA : 1 ≤ A)
    (cs : ℝ) (hcs_def : cs = cstar α)
    (η : ℝ)
    (ω : ℝ)
    (ε₀ : ℝ)
    (c : ℕ)
    (C12 : ℝ)
    (B : ℕ)
    (hB4' : A + 4 < ε₀ * 2 ^ B)
    (hcB : c ≤ B)
    (hB1n : 1 ≤ B)
    (χ : ℝ)
    (r : ℕ)
    (hr : 4 / 2 ^ r ≤ κx / 2)
    (hL8 : ∀ (Ω : Type) [Fintype Ω], Eq713Concl Ω c ε₀ γ (κx / 2) ω χ C12 B r)
    (K : ℕ)
    {Ω ρ : Type}
    [Fintype Ω]
    (σ : Ω → ℝ)
    (P : Ω → ρ)
    (x y S : Ω → ℝ)
    (n : Ω → ℕ)
    (balanced : ℕ → ℤ → Prop)
    (hHyp : Hyp σ P x y S n balanced K)
    (Jmax : ℕ)
    (Imax : ℕ)
    (q : ℕ)
    (p : ℕ)
    (f : Ω)
    (hf : σ f ≠ 0)
    (j : ℕ)
    (f' : Ω)
    (hf' : σ f' ≠ 0)
    (hR : f' ∈ Rset x y S n A j f)
    (hsepx : κx / 2 ^ j ≤ |x f - x f'|)
    (hjJ : j < Jmax)
    (G : Finset ℕ) (hGdef : G = Gset σ P S n balanced α γ r0 f)
    (Fl : Grid Jmax Imax q p → Finset ℕ)
    (hFl : Fl = fun ζ ↦
    {i ∈ G |
    i < B ∨
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f ∨
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f' ∨
    SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f ∨
    hasBalanced S balanced B i f ∧ RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f ∨
    IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f})
    (ζ : Grid Jmax Imax q p)
    (hζ1 : ↑(#(Fl ζ)) ≤ η * ↑K)
    (F : ℕ → ℝ) (hFdef : F = fun i ↦ fij x y S σ (θW ζ j) c j i f)
    (Sg : Finset ℕ)
    (hSg : Sg = {i ∈ G | SatEq714 F (fun i ↦ i ∈ G) B (Real.logb 2 C12) cs i}) :
    ↑(#(G \ Sg)) ≤ η * ↑K := by
  have hsub : G \ Sg ⊆ Fl ζ := by
    intro i hi
    obtain ⟨hiG, hiS⟩ := Finset.mem_sdiff.1 hi
    rw [hFl]
    simp only [Finset.mem_filter]
    refine ⟨hiG, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hno
    apply hiS
    rw [hSg, Finset.mem_filter]
    refine ⟨hiG, ?_⟩
    have hgood := eq7_14_of_good hHyp hα0 (by linarith only [hα1]) hcB hB1n
      (by linarith only [hA]) (hL8 Ω) hB4' hr hf hf' hjJ.le hR hsepx
      (θW ζ) (θZ ζ) (hGdef ▸ hiG) h1 h2 h3 h4 h5 h6
    simpa only [hcs_def, hFdef, hGdef] using hgood
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hζ1

open Classical in
private theorem covering_good_pairs
    (α γ g κx : ℝ) (hκ0 : 0 < κx) (A Λ : ℝ)
    (r0 : ℕ)
    (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 2)
    (hA : 1 ≤ A)
    (hΛ : 1 ≤ Λ)
    (cs : ℝ) (hcs_def : cs = cstar α)
    (hcs : 0 < cs)
    (ν : ℝ)
    (hν0 : 0 < ν)
    (hνg : cs * g = 8 * ν)
    (hΛ0 : 0 ≤ Λ)
    (η : ℝ) (hη0 : 0 < η)
    (hηΛ : (Λ + cs) * η = ν / 2)
    (hη1 : η ≤ 1 / 16)
    (ω : ℝ)
    (ε₀ : ℝ)
    (hε₀_def : ε₀ = η / 256)
    (hε₀0 : 0 < ε₀)
    (m : ℕ)
    (c : ℕ) (hc_def : c = 2 * m)
    (hm1 : 6 / (2 : ℝ) ^ m + 2 * ((2 ^ m + 2) / 2 ^ (2 * m)) ≤ η / 256)
    (hm2 : 2 * ((A + 2) / 2 ^ (2 * m)) ≤ 1 / 16)
    (hc2 : c / 2 = m)
    (C12 : ℝ)
    (L : ℝ) (hL : L = Real.logb 2 C12)
    (B : ℕ)
    (hB1' : ↑B / 2 ≤ ↑B - L - 10 * Real.logb 2 ↑B)
    (hB2' : 2 * (Λ + 4 * ν) * (|L| + cs + Λ + 1) * (1 + 14 * Real.logb 2 ↑B) ≤ ν * ↑B)
    (hB4' : A + 4 < ε₀ * 2 ^ B)
    (hcB : c ≤ B)
    (hB1n : 1 ≤ B) (hlogB : 0 ≤ Real.logb 2 (B : ℝ))
    (χ : ℝ)
    (r : ℕ)
    (hr : 4 / 2 ^ r ≤ κx / 2)
    (hL8 : ∀ (Ω : Type) [Fintype Ω], Eq713Concl Ω c ε₀ γ (κx / 2) ω χ C12 B r)
    (K : ℕ)
    (hK0 : (0 : ℝ) < K)
    (hKB : ↑B ≤ η * ↑K / 16)
    {Ω ρ : Type}
    [Fintype Ω]
    (σ : Ω → ℝ)
    (P : Ω → ρ)
    (x y S : Ω → ℝ)
    (n : Ω → ℕ)
    (balanced : ℕ → ℤ → Prop)
    (hHyp : Hyp σ P x y S n balanced K)
    (hσ : ∀ (f : Ω), 0 ≤ σ f)
    (Jmax : ℕ)
    (hJsep : ∀ (f f' : Ω), x f ≠ x f' → 1 / 2 ^ Jmax ≤ |x f - x f'|)
    (Imax : ℕ)
    (hnI : ∀ (f : Ω), n f < Imax)
    (q : ℕ)
    (p : ℕ)
    (hp_def : p = B + c)
    (hqI : Imax + Jmax ≤ q)
    (hcp : c ≤ p)
    (hdisc : 8 * 2 ^ (Imax + Jmax) / 2 ^ q ≤ η / 256)
    (hpG1 : ∑ _ : Grid Jmax Imax q p, pG Jmax Imax q p = 1)
    (hpG0 : 0 ≤ pG Jmax Imax q p) :
    ∀ (f : Ω),
      σ f ≠ 0 →
        f ∉ {f | η * ↑K / 16 < ∑ ζ : Grid Jmax Imax q p,
            pG Jmax Imax q p * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f} →
          g * ↑K ≤ ↑(#(Gset σ P S n balanced α γ r0 f)) →
            ∀ (a : ℝ),
              0 ≤ a →
                a ≤ Λ * ↑K →
                  Cover σ P S n balanced α γ r0 B ν Λ K f a →
                    ∀ (j : ℕ),
                      Admissible σ x Λ K j f →
                        ∀ (f' : Ω),
                          σ f' ≠ 0 →
                            f' ∈ Rset x y S n A j f →
                              κx / 2 ^ j ≤ |x f - x f'| →
                                j ∉
                                    (fun f ↦
                                        {j ∈ range Jmax |
                                          Admissible σ x Λ K j f ∧
                                            η * ↑K / 16 <
                                              ∑ ζ : Grid Jmax Imax q p,
                                                  pG Jmax Imax q p * Dcnt σ x y S balanced χ B r
                                                      Jmax Imax ζ j f})
                                      f →
                                  j ∉
                                      (fun f ↦
                                          {j ∈ range Jmax |
                                            Admissible σ x Λ K j f ∧
                                              η * ↑K / 16 <
                                                ∑ ζ : Grid Jmax Imax q p,
                                                    pG Jmax Imax q p * Dcnt σ x y S balanced χ B
                                                        r Jmax Imax ζ j f})
                                        f' →
                                    a + 4 * ν * ↑K ≤ -Real.logb 2 (Covariance.mass σ
                                        (Rset x y S n A j f)) := by
  intro f hf hfE hG a ha0 haΛ hcov j hadm f' hf' hR hsepx hjX hjX'
  have hxne : x f ≠ x f' := by
    intro h
    rw [h, sub_self, abs_zero] at hsepx
    have : 0 < κx / 2 ^ j := by positivity
    linarith only [this, hsepx]
  have hRx : xcell x j f' = xcell x j f := hR.2.1
  have hjJ : j < Jmax := by
    by_contra hj
    push Not at hj
    have h1 := hJsep f f' hxne
    have h2 := abs_lt_of_dcell (t := x f) (t' := x f') hRx
    have h3 : (1 : ℝ) / 2 ^ j ≤ 1 / 2 ^ Jmax :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
    linarith only [h1, h2, h3]
  have hadm' : Admissible σ x Λ K j f' := by
    unfold Admissible; rw [hRx]; exact hadm
  have hEf : ∑ ζ : Grid Jmax Imax q p,
      pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f ≤ η * K / 16 := by
    by_contra h
    push Not at h
    exact hjX (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjJ, hadm, h⟩)
  have hEf' : ∑ ζ : Grid Jmax Imax q p,
      pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f' ≤ η * K / 16 := by
    by_contra h
    push Not at h
    exact hjX' (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjJ, hadm', h⟩)
  have hE75 : ∑ ζ : Grid Jmax Imax q p,
      pG Jmax Imax q p * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f ≤ η * K / 16 := by
    by_contra h
    push Not at h
    exact hfE h
  have hscell : ∀ i, i ≤ n f → scell S i f' = scell S i f := fun i hi =>
    Covariance.dcell_mono hi hR.1
  set G := Gset σ P S n balanced α γ r0 f with hGdef
  have hGn : ∀ i ∈ G, i < n f := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hGmaj : ∀ i ∈ G, balanced i (scell S i f) := fun i hi => (Finset.mem_filter.1 hi).2.1
  have hGcard : (G.card : ℝ) ≤ K := by
    have hsub : G ⊆ (range (n f)).filter (fun i => balanced i (scell S i f)) := fun i hi =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, hGmaj i hi⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (hHyp.balanced_K f)
  have hkOf : ∀ i, kOf S balanced B i f ≤ i := by
    intro i
    unfold kOf
    split_ifs with h
    · exact (Finset.mem_Ico.1 (Nat.find_spec h).1).2.le
    · exact le_rfl
  obtain ⟨Fl, hFl⟩ : ∃ Fl : Grid Jmax Imax q p → Finset ℕ, Fl = fun ζ => G.filter (fun i =>
    i < B ∨
    χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f ∨ χ < Dij σ x y S (θW ζ) (θZ ζ) B r i j f' ∨
    SepFail σ P x y S (θZ ζ) B r0 Jmax i α ω f ∨
    (hasBalanced S balanced B i f ∧ RatFail σ P x y S (θZ ζ) B c Jmax (kOf S balanced B i f) i f) ∨
    IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f) := ⟨_, rfl⟩
  obtain ⟨NI, hNI⟩ : ∃ NI : Grid Jmax Imax q p → ℝ, NI = fun ζ =>
    ((G.filter (fun i => IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f)).card : ℝ) :=
    ⟨_, rfl⟩
  have hFlb : ∀ ζ : Grid Jmax Imax q p, ((Fl ζ).card : ℝ) ≤ B +
      Dcnt σ x y S balanced χ B r Jmax Imax ζ j f + Dcnt σ x y S balanced χ B r Jmax Imax ζ j f' +
      fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f + NI ζ := by
    exact covering_bad_level_bound α γ r0 ω ε₀ c B χ r σ P x y S n balanced Jmax Imax hnI q p f
      j f' hscell G hGdef hGn hGmaj Fl hFl NI hNI
  have hpInt : 4 * ε₀ + 6 / 2 ^ (c / 2) + 2 * ((2 ^ (c / 2) + 2) / 2 ^ c) +
      8 * 2 ^ (Imax + Jmax) / 2 ^ q ≤ 6 * η / 256 := by
    rw [hc2]
    have : (2 : ℝ) ^ c = 2 ^ (2 * m) := by rw [hc_def]
    rw [this]
    rw [hε₀_def]
    linarith only [hm1, hdisc]
  have hENI : ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * NI ζ ≤ K * (6 * η / 256) := by
    have e : ∀ ζ : Grid Jmax Imax q p, NI ζ = ∑ i ∈ G,
        (if IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f then (1 : ℝ) else 0) := by
      intro ζ
      rw [hNI]
      simp only [Finset.card_filter]
      push_cast
      rfl
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i ∈ G, ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j (kOf S balanced B i f) f then (1 : ℝ) else 0)
        ≤ ∑ i ∈ G, (6 * η / 256) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiI : i < Imax := lt_trans (hGn i hi) (hnI f)
          exact (sum_pG_IntE_le x y S f hε₀0.le hp_def.ge hqI hiI hjJ
            (lt_of_le_of_lt (hkOf i) hiI)).trans hpInt
      _ = G.card * (6 * η / 256) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (6 * η / 256) := mul_le_mul_of_nonneg_right hGcard (by positivity)
  have hEFl : ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * ((Fl ζ).card : ℝ) ≤
      5 * (η * K) / 16 := by
    exact covering_bad_level_average (fun _ : Grid Jmax Imax q p => pG Jmax Imax q p)
      (fun ζ => (Fl ζ).card)
      (fun ζ => Dcnt σ x y S balanced χ B r Jmax Imax ζ j f)
      (fun ζ => Dcnt σ x y S balanced χ B r Jmax Imax ζ j f')
      (fun ζ => fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f) NI (fun _ => hpG0)
      hpG1 (mul_nonneg hη0.le hK0.le) hKB hFlb hEf hEf' hE75 hENI
  have hlast : ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
      (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - n f - j)) ((A + 2) / 2 ^ c) (Wv x y S j f)
        then (1 : ℝ) else 0) ≤ 1 / 8 := by
    have h := sum_pG_lastE_le x y S f (by linarith only [hA] : (0 : ℝ) ≤ A) hcp hqI (hnI f) hjJ
      (Jmax := Jmax) (Imax := Imax) (q := q) (p := p) (c := c) (nn := n f) (j := j)
    have h2 : 2 * (2 : ℝ) ^ (Imax + Jmax) / 2 ^ q ≤ η / 1024 := by
      have : 2 * (2 : ℝ) ^ (Imax + Jmax) / 2 ^ q = (8 * 2 ^ (Imax + Jmax) / 2 ^ q) / 4 := by ring
      rw [this]; linarith only [hdisc]
    have hm2' : 2 * ((A + 2) / (2 : ℝ) ^ c) ≤ 1 / 16 := by
      simpa only [hc_def] using hm2
    refine h.trans ?_
    linarith only [h2, hm2', hη1]
  have hMk : ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
      (if η * K < ((Fl ζ).card : ℝ) then (1 : ℝ) else 0) ≤ 5 / 16 := by
    have hηK : 0 < η * K := by positivity
    have := sum_ind_lt_le (fun ζ : Grid Jmax Imax q p => pG Jmax Imax q p)
      (fun ζ => ((Fl ζ).card : ℝ)) (fun _ => hpG0) (fun _ => Nat.cast_nonneg _) hηK
    refine this.trans ?_
    rw [div_le_iff₀ hηK]
    exact hEFl.trans (le_of_eq (by ring))
  obtain ⟨ζ, hζ⟩ := exists_lt_one (fun ζ : Grid Jmax Imax q p => pG Jmax Imax q p)
    (fun ζ => (if η * K < ((Fl ζ).card : ℝ) then (1 : ℝ) else 0) +
      (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - n f - j)) ((A + 2) / 2 ^ c) (Wv x y S j f)
        then (1 : ℝ) else 0)) (fun _ => hpG0) (by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hpG1]
      calc _ ≤ 5 / 16 + 1 / 8 := add_le_add hMk hlast
        _ < 1 := by norm_num)
  have hζ1 : ((Fl ζ).card : ℝ) ≤ η * K := by
    by_contra h
    push Not at h
    rw [ite_eq_left h] at hζ
    have : (0 : ℝ) ≤ (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - n f - j)) ((A + 2) / 2 ^ c)
      (Wv x y S j f) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact absurd hζ (not_lt.2 (le_add_of_nonneg_right this))
  have hζ2 : Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - n f - j)) ((A + 2) / 2 ^ c)
      (Wv x y S j f) := by
    by_contra h
    rw [ite_eq_left h] at hζ
    have : (0 : ℝ) ≤ (if η * K < ((Fl ζ).card : ℝ) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact absurd hζ (not_lt.2 (le_add_of_nonneg_left this))
  set F : ℕ → ℝ := fun i => fij x y S σ (θW ζ j) c j i f with hFdef
  set Sg := G.filter (fun i => SatEq714 F (fun i => i ∈ G) B (Real.logb 2 C12) cs i) with hSg
  have hbad : ((G \ Sg).card : ℝ) ≤ η * K := by
    exact covering_discarded_level_bound α γ κx A r0 hα0 hα1 hA cs hcs_def η ω ε₀ c C12 B
      hB4' hcB hB1n χ r hr hL8 K σ P x y S n balanced hHyp Jmax Imax q p f hf j f' hf'
      hR hsepx hjJ G hGdef Fl hFl ζ hζ1 F hFdef Sg hSg
  have hcov' : ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) →
      (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
      a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
        Λ * ((G.filter (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card) := hcov
  have hB2'' : 2 * (Λ + 4 * ν) * (|L| + cs + Λ + 14 * Real.logb 2 B) ≤ ν * B := by
    have h1 : 0 ≤ 2 * (Λ + 4 * ν) := by positivity
    have h2 : |L| + cs + Λ + 14 * Real.logb 2 B ≤
        (|L| + cs + Λ + 1) * (1 + 14 * Real.logb 2 B) := by
      have hp : 0 ≤ 14 * Real.logb 2 B * (|L| + cs + Λ) := by
        have := abs_nonneg L
        have : 0 ≤ |L| + cs + Λ := by linarith only [this, hcs, hΛ]
        positivity
      have e : (|L| + cs + Λ + 1) * (1 + 14 * Real.logb 2 B) = |L| + cs + Λ +
          14 * Real.logb 2 B + 1 + 14 * Real.logb 2 B * (|L| + cs + Λ) := by ring
      rw [e]; linarith only [hp]
    calc 2 * (Λ + 4 * ν) * (|L| + cs + Λ + 14 * Real.logb 2 B)
        ≤ 2 * (Λ + 4 * ν) * ((|L| + cs + Λ + 1) * (1 + 14 * Real.logb 2 B)) :=
          mul_le_mul_of_nonneg_left h2 h1
      _ = 2 * (Λ + 4 * ν) * (|L| + cs + Λ + 1) * (1 + 14 * Real.logb 2 B) := by ring
      _ ≤ ν * B := hB2'
  have hfin := cover_arith G Sg (n f) B hGn F
    (fun i i' hii' _ => fij_mono hσ x y S (θW ζ j) c j hf hii')
    (fij_nonneg hσ hHyp.total x y S (θW ζ j) c j 0 f) hcs.le hΛ0 hν0.le
    hK0.le
    (fun s hs => (Finset.mem_filter.1 hs).2) hbad hG hcov' haΛ hνg (le_of_eq hηΛ)
    (by simpa only [hL] using hB1')
    (by simpa only [hL] using hB2'') hB1n
  exact hfin.trans (fij_le_R hσ x y S n (by linarith only [hA]) (θW ζ j)
    c j hf hζ2)

theorem prop7_1 {α γ g κx A Λ ε : ℝ} {r0 : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hg : g ∈ Set.Ioo (0 : ℝ) 1) (hκ : κx ∈ Set.Ioo (0 : ℝ) 1)
    (hA : 1 ≤ A) (hΛ : 1 ≤ Λ) (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∃ CB : ℝ, ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    ∀ {Ω ρ : Type} [Fintype Ω] [DecidableEq ρ] (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ)
      (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop),
      Hyp σ P x y S n balanced K →
      ∃ (E : Set Ω) (X : Ω → Finset ℕ),
        Covariance.mass σ E ≤ ε ∧ ∑ f, σ f * ((X f).card : ℝ) ≤ CB ∧
        ∀ f, σ f ≠ 0 → f ∉ E → g * K ≤ ((Gset σ P S n balanced α γ r0 f).card : ℝ) →
        ∀ a : ℝ, 0 ≤ a → a ≤ Λ * K → Cover σ P S n balanced α γ r0 B (nu α g) Λ K f a →
        ∀ j, Admissible σ x Λ K j f → ∀ f', σ f' ≠ 0 → f' ∈ Rset x y S n A j f →
        κx / 2 ^ j ≤ |x f - x f'| → j ∉ X f → j ∉ X f' →
          a + 4 * nu α g * K ≤ -Real.logb 2 (Covariance.mass σ (Rset x y S n A j f)) := by
  classical
  obtain ⟨hg0, hg1⟩ := hg
  have hκ0 := hκ.1
  have hcs : 0 < cstar α := by
    unfold cstar
    have := Real.logb_neg (b := 2) (by norm_num) (by linarith : (0 : ℝ) < 1 - α)
      (by linarith : 1 - α < 1)
    linarith
  have hν0 : 0 < nu α g := by unfold nu; positivity
  have hνg : cstar α * g = 8 * nu α g := by unfold nu; ring
  set cs := cstar α with hcs_def
  set ν := nu α g with hν_def
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛcs : 0 < Λ + cs := add_pos_of_nonneg_of_pos hΛ0 hcs
  set η := ν / (2 * (Λ + cs)) with hη_def
  have hη0 : 0 < η := by positivity
  have hηΛ : (Λ + cs) * η = ν / 2 := by rw [hη_def]; field_simp
  have hη1 : η ≤ 1 / 16 := by
    rw [hη_def, div_le_iff₀ (by positivity)]
    have hνcs : ν ≤ cs / 8 := by
      rw [hν_def]; unfold nu; rw [← hcs_def]
      have h := mul_le_mul_of_nonneg_left hg1.le hcs.le
      linarith only [h]
    linarith only [hνcs, hΛ0]
  set ω := ε * α * η / 2 ^ (r0 + 7) with hω_def
  have hω0 : 0 < ω := by positivity
  set ε₀ := η / 256 with hε₀_def
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨m, hm1, hm2⟩ := num_c A (η / 256) (by positivity)
  set c := 2 * m with hc_def
  have hc2 : c / 2 = m := by omega
  obtain ⟨C12, -, B8, hB8⟩ := exists_Eq7_13Concl c ε₀ γ (κx / 2) hε₀0 hγ.1 (by positivity)
  set L := Real.logb 2 C12 with hL
  obtain ⟨B1, hB1⟩ := num_half L
  obtain ⟨B2, hB2⟩ := num_log (2 * (Λ + 4 * ν) * (|L| + cs + Λ + 1)) ν hν0
  obtain ⟨B3, hB3⟩ := num_pow7 (ε / 2 * η) (16 * 27) (by positivity)
  obtain ⟨B4, hB4⟩ := num_two_pow ε₀ (A + 4) hε₀0
  refine ⟨max (max (max B8 B1) (max B2 B3)) (max B4 (c + 1)), fun B hB => ?_⟩
  have hB8' : B8 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hB)
  have hB1' := hB1 B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hB))
  obtain ⟨hBge1, hB2'⟩ := hB2 B (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hB))
  have hB3' := hB3 B (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hB))
  have hB4' := hB4 B (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB))
  have hcB1 : c + 1 ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB)
  have hcB : c ≤ B := (Nat.le_succ c).trans hcB1
  have hB1n : 1 ≤ B := (Nat.le_add_left 1 c).trans hcB1
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1n
  have hlogB : 0 ≤ Real.logb 2 (B : ℝ) := Real.logb_nonneg one_lt_two hBR
  obtain ⟨r1, χ, hχ, hL8r⟩ := hB8 B hB8' ω hω0
  obtain ⟨rk, hrk⟩ := pow_unbounded_of_one_lt (8 / κx) (one_lt_two : (1 : ℝ) < 2)
  set r := max r1 rk with hr_def
  have hr : 4 / (2 : ℝ) ^ r ≤ κx / 2 := by
    have h2 : (2 : ℝ) ^ rk ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hκ0] at hrk
    have hmul := mul_le_mul_of_nonneg_right h2 hκ0.le
    linarith only [hrk, hmul]
  have hL8 : ∀ (Ω : Type) [Fintype Ω], Eq713Concl Ω c ε₀ γ (κx / 2) ω χ C12 B r :=
    fun Ω _ => Eq7_13Concl_mono (le_max_left _ _) (hL8r Ω)
  set CB := 16 * ((((B + r : ℕ) : ℝ) * (r * Λ + 2 ^ (r + 1) / Real.log 2 + r)) / (χ * η))
    with hCB
  refine ⟨CB, ⌈16 * (B : ℝ) / η⌉₊ + 1, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ K := le_trans (Nat.le_add_left 1 _) hK
    exact_mod_cast this
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hKB : (B : ℝ) ≤ η * K / 16 := by
    have h1 : 16 * (B : ℝ) / η ≤ ⌈16 * (B : ℝ) / η⌉₊ := Nat.le_ceil _
    have h2 : ((⌈16 * (B : ℝ) / η⌉₊ : ℕ) : ℝ) ≤ K := by
      have : ⌈16 * (B : ℝ) / η⌉₊ ≤ K := le_trans (Nat.le_succ _) hK
      exact_mod_cast this
    rw [div_le_iff₀ hη0] at h1
    have hmul := mul_le_mul_of_nonneg_right h2 hη0.le
    linarith only [h1, hmul]
  intro Ω ρ _ _ σ P x y S n balanced hHyp
  have hσ := hHyp.nonneg
  obtain ⟨Jmax, hJsep⟩ := exists_sep x
  set Imax := (univ.sup n) + 1 with hImax_def
  have hnI : ∀ f, n f < Imax := fun f =>
    Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ f))
  obtain ⟨k8, hk8⟩ := num_q (η / 256) (by positivity)
  set q := Imax + Jmax + k8 with hq_def
  set p := B + c with hp_def
  have hqI : Imax + Jmax ≤ q := Nat.le_add_right _ _
  have hcp : c ≤ p := Nat.le_add_left _ _
  have hdisc : 8 * (2 : ℝ) ^ (Imax + Jmax) / 2 ^ q ≤ η / 256 := by
    have e : (2 : ℝ) ^ q = 2 ^ (Imax + Jmax) * 2 ^ k8 := by rw [hq_def, pow_add]
    have e2 : 8 * (2 : ℝ) ^ (Imax + Jmax) / 2 ^ q = 8 / 2 ^ k8 := by
      rw [e]; field_simp
    rw [e2]; exact hk8
  clear_value Imax q p
  have hpG1 := sum_pG Jmax Imax q p
  have hpG0 := pG_nonneg Jmax Imax q p
  refine ⟨{f | η * K / 16 < ∑ ζ : Grid Jmax Imax q p,
      pG Jmax Imax q p * fail75 σ P x y S balanced α γ ω r0 B c Jmax Imax ζ f},
    fun f => (range Jmax).filter (fun j => Admissible σ x Λ K j f ∧ η * K / 16 <
      ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * Dcnt σ x y S balanced χ B r Jmax Imax ζ j f),
    ?_, ?_, ?_⟩
  · refine (massE_le hσ hη0 hK0 r0 B c Jmax Imax q p hpG1
      (fun θZ => lemma7_5_i hHyp hα0 hω0.le r0 θZ B Jmax Imax)
      (fun θZ => lemma7_5_ii hHyp θZ B c Jmax Imax hB1n)).trans ?_
    have h1 : (2 : ℝ) ^ (r0 + 1) * (ω / α) = ε * η / 64 := by
      rw [hω_def, pow_add, pow_add]; field_simp; ring
    have h2 : 27 / (B : ℝ) ^ 7 ≤ ε * η / 32 := by
      rw [div_le_iff₀ (by positivity)]
      calc (27 : ℝ) = (16 * 27) / 16 := by norm_num
        _ ≤ (ε / 2 * η * (B : ℝ) ^ 7) / 16 := by gcongr
        _ = ε * η / 32 * (B : ℝ) ^ 7 := by ring
    have hεη : 0 < ε * η := mul_pos hε hη0
    rw [h1, div_le_iff₀ hη0]
    linarith only [h2, hεη]
  · exact sumX_le hσ hΛ0 hχ hη0 hK1 B r Jmax Imax q p hpG1
      (fun θW θZ => lemma7_3 hHyp hΛ0 θW θZ B r Imax Jmax)
  · exact covering_good_pairs α γ g κx hκ0 A Λ r0 hα0 hα1 hA hΛ cs hcs_def hcs ν hν0 hνg hΛ0 η hη0
      hηΛ hη1 ω ε₀ hε₀_def hε₀0 m c hc_def hm1 hm2 hc2 C12 L hL B hB1' hB2' hB4' hcB
      hB1n hlogB χ r hr hL8 K hK0 hKB σ P x y S n
      balanced hHyp hσ Jmax hJsep Imax hnI q p hp_def hqI hcp hdisc hpG1 hpG0

end Prop71
end Halving
