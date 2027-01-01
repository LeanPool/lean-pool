/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop71.Defs

/-! # Counting bad periodic grid shifts -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop71

open Finset

variable {Ω : Type}

namespace Grid

open Classical in
/-- The bad p given by `Int.fract ((W - a) / P) < δ ∨ 1 ≤ Int.fract ((W - a) / P) + δ`. -/
def badP (P : ℕ) (W δ : ℝ) (a : ℕ) : Prop :=
  Int.fract ((W - a) / P) < δ ∨ 1 ≤ Int.fract ((W - a) / P) + δ

open Classical in
theorem card_bad_period (P : ℕ) (hP : 0 < P) (W δ : ℝ) (hδ : 0 ≤ δ) :
    (((range P).filter (fun a : ℕ => badP P W δ a)).card : ℝ) ≤ 2 * δ * P + 2 := by
  classical
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  set N : ℤ := ⌊W⌋ with hN
  set φ : ℝ := W - N with hφ
  have hφ0 : 0 ≤ φ := by
    have := Int.floor_le W
    simp only [hφ, hN]; linarith
  have hφ1 : φ < 1 := by
    have := Int.lt_floor_add_one W
    simp only [hφ, hN]; linarith
  set mm : ℕ → ℤ := fun a => (N - a) % (P : ℤ) with hmmdef
  have hPZ : (0 : ℤ) < P := by exact_mod_cast hP
  have hmm0 : ∀ a, 0 ≤ mm a := fun a => Int.emod_nonneg _ hPZ.ne'
  have hmmP : ∀ a, mm a < P := fun a => Int.emod_lt_of_pos _ hPZ
  have hfr : ∀ a : ℕ, Int.fract ((W - a) / P) = ((mm a : ℝ) + φ) / P := by
    intro a
    rw [Int.fract_eq_iff]
    have hm0 : (0:ℝ) ≤ (mm a : ℝ) := by exact_mod_cast hmm0 a
    refine ⟨by positivity, ?_, ⟨(N - a) / (P : ℤ), ?_⟩⟩
    · rw [div_lt_one hPR]
      have : mm a + 1 ≤ (P : ℤ) := hmmP a
      have : (mm a : ℝ) + 1 ≤ P := by exact_mod_cast this
      linarith
    · have key : (N : ℤ) - a = mm a + P * ((N - a) / (P : ℤ)) := by
        simp only [hmmdef]; exact (Int.emod_add_mul_ediv _ _).symm
      have key' : (N : ℝ) - a = (mm a : ℝ) + P * (((N - a) / (P : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast key
      have hW : W = N + φ := by simp only [hφ]; ring
      rw [hW]
      field_simp
      linarith
  set c : ℕ := ⌈δ * P⌉₊ with hc
  have hcle : (c : ℝ) ≤ δ * P + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set S := (range P).filter (fun a : ℕ => badP P W δ a) with hS
  set T : Finset ℕ := range c ∪ (range c).image (fun s => P - 1 - s) with hT
  have hmap : Set.MapsTo (fun a => (mm a).toNat) (S : Set ℕ) (T : Set ℕ) := by
    intro a ha
    rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨haP, hbad⟩ := ha
    have hM' : (((mm a).toNat : ℕ) : ℤ) = mm a := Int.toNat_of_nonneg (hmm0 a)
    have hMP : (mm a).toNat < P := by have := hmmP a; omega
    have hMR : (((mm a).toNat : ℕ) : ℝ) = (mm a : ℝ) := by exact_mod_cast hM'
    simp only [Finset.mem_coe, hT, Finset.mem_union, Finset.mem_range, Finset.mem_image]
    unfold badP at hbad
    rw [hfr a] at hbad
    rcases hbad with h | h
    · left
      rw [Nat.lt_ceil, hMR]
      rw [div_lt_iff₀ hPR] at h
      nlinarith
    · right
      refine ⟨P - 1 - (mm a).toNat, ?_, by omega⟩
      rw [Nat.lt_ceil, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hMR]
      have h2 : 1 - δ ≤ ((mm a : ℝ) + φ) / P := by linarith
      rw [le_div_iff₀ hPR] at h2
      push_cast
      nlinarith
  have hinj : Set.InjOn (fun a => (mm a).toNat) (S : Set ℕ) := by
    intro a ha a' ha' h
    rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_range] at ha ha'
    have h1 : mm a = mm a' := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [Int.toNat_of_nonneg (hmm0 a), Int.toNat_of_nonneg (hmm0 a')] at this
      exact this
    have h2 : (P : ℤ) ∣ (a : ℤ) - a' := by
      have h3 : (N - a : ℤ) ≡ N - a' [ZMOD P] := h1
      have := h3.dvd
      have e : (N - a' : ℤ) - (N - a) = (a : ℤ) - a' := by ring
      rwa [e] at this
    have h4 : (a : ℤ) - a' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]; constructor <;> omega
    omega
  have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmap hinj
  have hT : T.card ≤ c + c := by
    calc T.card ≤ (range c).card + ((range c).image (fun s => P - 1 - s)).card := card_union_le _ _
      _ ≤ c + c := by
        apply add_le_add (by simp) (le_trans card_image_le (by simp))
  have : (S.card : ℝ) ≤ (c + c : ℕ) := by exact_mod_cast hcard.trans hT
  push_cast at this
  nlinarith

open Classical in
theorem sum_bad_range (R P : ℕ) (hP : 0 < P) (W δ : ℝ) (hδ : 0 ≤ δ) :
    ∑ a ∈ range (R * P), (if badP P W δ a then (1 : ℝ) else 0) ≤ R * (2 * δ * P + 2) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hper : ∀ (R x : ℕ), badP P W δ (R * P + x) ↔ badP P W δ x := by
    intro R x
    unfold badP
    have e : (W - ((R * P + x : ℕ) : ℝ)) / P = (W - x) / P - R := by
      push_cast; field_simp; ring
    rw [e, Int.fract_sub_natCast]
  have hone : ∑ a ∈ range P, (if badP P W δ a then (1 : ℝ) else 0) ≤ 2 * δ * P + 2 := by
    rw [Finset.sum_boole]
    exact card_bad_period P hP W δ hδ
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show (R + 1) * P = R * P + P by ring, Finset.sum_range_add]
    have : ∑ x ∈ range P, (if badP P W δ (R * P + x) then (1 : ℝ) else 0) =
        ∑ x ∈ range P, (if badP P W δ x then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hper]
    rw [this]
    push_cast
    nlinarith

open Classical in
theorem single_coord (v δ : ℝ) (e : ℤ) (p q M : ℕ) (hδ : 0 ≤ δ) (hep : e ≤ p)
    (hM : -(M : ℤ) ≤ e) (hMq : M ≤ q) :
    (∑ x : Fin (2 ^ (q + p)),
        if ¬ Covariance.Interior ((x : ℕ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0) /
        2 ^ (q + p) ≤ 2 * δ + 2 * 2 ^ M / 2 ^ q := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = q + e := ⟨(q + e).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = p - e := ⟨(p - e).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hqp : q + p = n + m' := by omega
  have hP : 0 < 2 ^ n := by positivity
  have hPR : (0 : ℝ) < 2 ^ n := by positivity
  have h2e : (2 : ℝ) ^ e = 2 ^ n / 2 ^ q := by
    have : e = (n : ℤ) - q := by omega
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have hfr : ∀ a : ℕ, (¬ Covariance.Interior ((a : ℝ) / 2 ^ q) (2 ^ e) δ v) ↔
      badP (2 ^ n) (v * 2 ^ q) δ a := by
    intro a
    have e1 : (v - (a : ℝ) / 2 ^ q) / 2 ^ e = (v * 2 ^ q - a) / ((2 ^ n : ℕ) : ℝ) := by
      rw [h2e]; push_cast; field_simp
    unfold Covariance.Interior badP
    rw [e1]
    simp only [not_and_or, not_le, not_lt]
  have hsum : ∑ x : Fin (2 ^ (q + p)), (if ¬ Covariance.Interior ((x : ℕ) / 2 ^ q)
      (2 ^ e) δ v then (1 : ℝ) else 0)
      = ∑ a ∈ range (2 ^ (q + p)), (if ¬ Covariance.Interior ((a : ℝ) / 2 ^ q) (2 ^ e) δ v then
          (1 : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range
      (fun a : ℕ => if ¬ Covariance.Interior ((a : ℝ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0) _
  have hK : 2 ^ (q + p) = 2 ^ m' * 2 ^ n := by rw [hqp, pow_add, mul_comm]
  have hbd := sum_bad_range (2 ^ m') (2 ^ n) hP (v * 2 ^ q) δ hδ
  have hsum2 : ∑ x : Fin (2 ^ (q + p)), (if ¬ Covariance.Interior ((x : ℕ) / 2 ^ q)
      (2 ^ e) δ v then (1 : ℝ) else 0)
      ≤ ((2 ^ m' : ℕ) : ℝ) * (2 * δ * ((2 ^ n : ℕ) : ℝ) + 2) := by
    rw [hsum, hK]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hbd
    simp only [hfr a]
  have h2 : (2 : ℝ) ^ q ≤ 2 ^ M * 2 ^ n := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ≤ 2 * 2 ^ M / 2 ^ q * ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith [h2]
  have hR0 : (0 : ℝ) ≤ ((2 ^ m' : ℕ) : ℝ) := by positivity
  have hKR : (2 : ℝ) ^ (q + p) = ((2 ^ m' : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
    rw [hqp]; push_cast; ring
  rw [div_le_iff₀ (by positivity), hKR]
  nlinarith [mul_le_mul_of_nonneg_left h3 hR0, hsum2]

open Classical in
theorem avg_pi {n M : ℕ} (hM : 0 < M) (j : Fin n) (G : Fin M → ℝ) :
    (∑ φ : Fin n → Fin M, G (φ j)) / (M : ℝ) ^ n = (∑ x, G x) / M := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  have hc : Fintype.card {i : Fin (n' + 1) // i ≠ j} = n' := by simp
  have h1 : ∑ φ : Fin (n' + 1) → Fin M, G (φ j) = (∑ x, G x) * (M : ℝ) ^ n' := by
    calc ∑ φ : Fin (n' + 1) → Fin M, G (φ j)
        = ∑ p : Fin M × ({i // i ≠ j} → Fin M), G p.1 :=
          Fintype.sum_equiv (Equiv.piSplitAt j (fun _ => Fin M)) _ _
            (fun φ => by simp [Equiv.piSplitAt_apply])
      _ = ∑ x : Fin M, ∑ r : ({i // i ≠ j} → Fin M), G x := Fintype.sum_prod_type _
      _ = (∑ x, G x) * (M : ℝ) ^ n' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Finset.sum_const, Fintype.card_pi, Finset.prod_const, hc]
          ring
  rw [h1]
  have : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp
  ring

open Classical in
theorem card_Grid (Jmax Imax q p : ℕ) :
    (Fintype.card (Grid Jmax Imax q p) : ℝ) = ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax) := by
  simp [Fintype.card_prod, Fintype.card_pi, pow_add]

open Classical in
theorem sum_pG_fst {Jmax Imax q p : ℕ} (j : Fin Jmax) (G : Fin (2 ^ (q + p)) → ℝ) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * G (ζ.1 j) = (∑ x, G x) / 2 ^ (q + p) := by
  have hM : 0 < 2 ^ (q + p) := by positivity
  have h := avg_pi hM j G
  push_cast at h
  rw [Fintype.sum_prod_type]
  have hK : (0 : ℝ) < 2 ^ (q + p) := by positivity
  calc ∑ φ : Fin Jmax → Fin (2 ^ (q + p)), ∑ ψ : Fin Imax → Fin (2 ^ (q + p)),
        pG Jmax Imax q p * G (φ j)
      = ∑ φ : Fin Jmax → Fin (2 ^ (q + p)),
          ((2 : ℝ) ^ (q + p)) ^ Imax * pG Jmax Imax q p * G (φ j) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp [Fintype.card_pi, mul_assoc]
    _ = ((2 : ℝ) ^ (q + p)) ^ Imax * pG Jmax Imax q p * ∑ φ : Fin Jmax → Fin (2 ^ (q + p)), G
        (φ j) := by
        rw [Finset.mul_sum]
    _ = (∑ x, G x) / 2 ^ (q + p) := by
        rw [← h]
        have key : ((2 : ℝ) ^ (q + p)) ^ Imax * pG Jmax Imax q p = 1 / ((2 : ℝ) ^ (q +
            p)) ^ Jmax := by
          unfold pG; rw [pow_add]; field_simp
          ring
        rw [key]; ring

open Classical in
theorem sum_pG_snd {Jmax Imax q p : ℕ} (i : Fin Imax) (G : Fin (2 ^ (q + p)) → ℝ) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p * G (ζ.2 i) = (∑ x, G x) / 2 ^ (q + p) := by
  have hM : 0 < 2 ^ (q + p) := by positivity
  have h := avg_pi hM i G
  push_cast at h
  rw [Fintype.sum_prod_type]
  have hK : (0 : ℝ) < 2 ^ (q + p) := by positivity
  calc ∑ φ : Fin Jmax → Fin (2 ^ (q + p)), ∑ ψ : Fin Imax → Fin (2 ^ (q + p)),
        pG Jmax Imax q p * G (ψ i)
      = ∑ φ : Fin Jmax → Fin (2 ^ (q + p)),
          pG Jmax Imax q p * ∑ ψ : Fin Imax → Fin (2 ^ (q + p)), G (ψ i) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [Finset.mul_sum]
    _ = ((2 : ℝ) ^ (q + p)) ^ Jmax * pG Jmax Imax q p * ∑ ψ : Fin Imax → Fin (2 ^ (q + p)), G
        (ψ i) := by
        simp [Fintype.card_pi, mul_assoc]
    _ = (∑ x, G x) / 2 ^ (q + p) := by
        rw [← h]
        have key : ((2 : ℝ) ^ (q + p)) ^ Jmax * pG Jmax Imax q p = 1 / ((2 : ℝ) ^ (q +
            p)) ^ Imax := by
          unfold pG; rw [pow_add]; field_simp
          ring
        rw [key]; ring

open Classical in
theorem bound_fst {Jmax Imax q p : ℕ} (j : Fin Jmax) (v δ : ℝ) (e : ℤ) (M : ℕ) (hδ : 0 ≤ δ)
    (hep : e ≤ p) (hM : -(M : ℤ) ≤ e) (hMq : M ≤ q) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        (if ¬ Covariance.Interior (((ζ.1 j : ℕ) : ℝ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0) ≤
      2 * δ + 2 * 2 ^ M / 2 ^ q := by
  have h := sum_pG_fst (Jmax := Jmax) (Imax := Imax) (q := q) (p := p) j
    (fun x => if ¬ Covariance.Interior (((x : ℕ) : ℝ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0)
  exact le_trans (le_of_eq h) (single_coord v δ e p q M hδ hep hM hMq)

open Classical in
theorem bound_snd {Jmax Imax q p : ℕ} (i : Fin Imax) (v δ : ℝ) (e : ℤ) (M : ℕ) (hδ : 0 ≤ δ)
    (hep : e ≤ p) (hM : -(M : ℤ) ≤ e) (hMq : M ≤ q) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        (if ¬ Covariance.Interior (((ζ.2 i : ℕ) : ℝ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0) ≤
      2 * δ + 2 * 2 ^ M / 2 ^ q := by
  have h := sum_pG_snd (Jmax := Jmax) (Imax := Imax) (q := q) (p := p) i
    (fun x => if ¬ Covariance.Interior (((x : ℕ) : ℝ) / 2 ^ q) (2 ^ e) δ v then (1 : ℝ) else 0)
  exact le_trans (le_of_eq h) (single_coord v δ e p q M hδ hep hM hMq)

end Grid

open Classical in
theorem sum_pG (Jmax Imax q p : ℕ) : ∑ _ζ : Grid Jmax Imax q p, pG Jmax Imax q p = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Grid.card_Grid]
  unfold pG
  have : (0 : ℝ) < ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax) := by positivity
  field_simp

open Classical in
theorem sum_pG_IntE_le (x y S : Ω → ℝ) (f : Ω) {Jmax Imax q p B c : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hp : B + c ≤ p) (hq : Imax + Jmax ≤ q) {i j k : ℕ} (hi : i < Imax) (hj : j < Jmax)
    (hk : k < Imax) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        (if IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j k f then (1 : ℝ) else 0) ≤
      4 * ε₀ + 6 / 2 ^ (c / 2) + 2 * ((2 ^ (c / 2) + 2) / 2 ^ c) + 8 * 2 ^ (Imax +
          Jmax) / 2 ^ q := by
  have hp0 : 0 ≤ pG Jmax Imax q p := by unfold pG; positivity
  have hW : ∀ ζ : Grid Jmax Imax q p, θW ζ j = (((ζ.1 ⟨j, hj⟩ : ℕ) : ℝ)) / 2 ^ q := by
    intro ζ; simp [θW, hj]
  have hZi : ∀ ζ : Grid Jmax Imax q p, θZ ζ i = (((ζ.2 ⟨i, hi⟩ : ℕ) : ℝ)) / 2 ^ q := by
    intro ζ; simp [θZ, hi]
  have hZk : ∀ ζ : Grid Jmax Imax q p, θZ ζ k = (((ζ.2 ⟨k, hk⟩ : ℕ) : ℝ)) / 2 ^ q := by
    intro ζ; simp [θZ, hk]
  have hle : ∀ ζ : Grid Jmax Imax q p,
      (if IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j k f then (1 : ℝ) else 0) ≤
      (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) then
          (1 : ℝ) else 0) +
      (if ¬ Covariance.Interior (θZ ζ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) then
          (1 : ℝ) else 0) +
      (if ¬ Covariance.Interior (θZ ζ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
          (Zv x y S k f) then (1 : ℝ) else 0) +
      (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j))
          ((2 ^ (c / 2) + 2) / 2 ^ c) (Wv x y S j f) then (1 : ℝ) else 0) := by
    intro ζ
    by_cases h1 : Covariance.Interior (θW ζ j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) <;>
    by_cases h2 : Covariance.Interior (θZ ζ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) <;>
    by_cases h3 : Covariance.Interior (θZ ζ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^
        (c / 2))
          (Zv x y S k f) <;>
    by_cases h4 : Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j))
          ((2 ^ (c / 2) + 2) / 2 ^ c) (Wv x y S j f) <;>
    simp only [IntE, h1, h2, h3, h4, not_true_eq_false, not_false_eq_true, or_false,
      or_true, ↓reduceIte] <;> norm_num
  have hδ3 : (0 : ℝ) ≤ 3 / 2 ^ (c / 2) := by positivity
  have hδ4 : (0 : ℝ) ≤ (2 ^ (c / 2) + 2) / 2 ^ c := by positivity
  have e1 := Grid.bound_fst (Imax := Imax) (q := q) (p := p) ⟨j, hj⟩ (Wv x y S j f) ε₀
    ((B : ℤ) - i - j) (Imax + Jmax) hε₀ (by omega) (by omega) hq
  have e2 := Grid.bound_snd (Jmax := Jmax) (q := q) (p := p) ⟨i, hi⟩ (Zv x y S i f) ε₀
    ((B : ℤ) - i - j) (Imax + Jmax) hε₀ (by omega) (by omega) hq
  have e3 := Grid.bound_snd (Jmax := Jmax) (q := q) (p := p) ⟨k, hk⟩ (Zv x y S k f)
    (3 / 2 ^ (c / 2)) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Imax + Jmax) hδ3 (by omega) (by omega) hq
  have e4 := Grid.bound_fst (Imax := Imax) (q := q) (p := p) ⟨j, hj⟩ (Wv x y S j f)
    ((2 ^ (c / 2) + 2) / 2 ^ c) ((c : ℤ) - ((i - B : ℕ) : ℤ) - j) (Imax + Jmax) hδ4
    (by omega) (by omega) hq
  calc ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if IntE x y S (θW ζ) (θZ ζ) ε₀ B c i j k f then (1 : ℝ) else 0)
      ≤ ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          ((if ¬ Covariance.Interior (θW ζ j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) then
              (1 : ℝ) else 0) +
          (if ¬ Covariance.Interior (θZ ζ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) then
              (1 : ℝ) else 0) +
          (if ¬ Covariance.Interior (θZ ζ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
            (Zv x y S k f) then (1 : ℝ) else 0) +
          (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j))
            ((2 ^ (c / 2) + 2) / 2 ^ c) (Wv x y S j f) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left (hle ζ) hp0
    _ = (∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) then
              (1 : ℝ) else 0)) +
        (∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if ¬ Covariance.Interior (θZ ζ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) then
              (1 : ℝ) else 0)) +
        (∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if ¬ Covariance.Interior (θZ ζ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
            (Zv x y S k f) then (1 : ℝ) else 0)) +
        (∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
          (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j))
            ((2 ^ (c / 2) + 2) / 2 ^ c) (Wv x y S j f) then (1 : ℝ) else 0)) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ (2 * ε₀ + 2 * 2 ^ (Imax + Jmax) / 2 ^ q) + (2 * ε₀ + 2 * 2 ^ (Imax + Jmax) / 2 ^ q) +
        (2 * (3 / 2 ^ (c / 2)) + 2 * 2 ^ (Imax + Jmax) / 2 ^ q) +
        (2 * ((2 ^ (c / 2) + 2) / 2 ^ c) + 2 * 2 ^ (Imax + Jmax) / 2 ^ q) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · simpa only [hW] using e1
        · simpa only [hZi] using e2
        · simpa only [hZk] using e3
        · simpa only [hW] using e4
    _ = 4 * ε₀ + 6 / 2 ^ (c / 2) + 2 * ((2 ^ (c / 2) + 2) / 2 ^ c) +
        8 * 2 ^ (Imax + Jmax) / 2 ^ q := by ring

open Classical in
theorem sum_pG_lastE_le (x y S : Ω → ℝ) (f : Ω) {Jmax Imax q p c : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hp : c ≤ p) (hq : Imax + Jmax ≤ q) {nn j : ℕ} (hn : nn < Imax) (hj : j < Jmax) :
    ∑ ζ : Grid Jmax Imax q p, pG Jmax Imax q p *
        (if ¬ Covariance.Interior (θW ζ j) (2 ^ ((c : ℤ) - nn - j)) ((A + 2) / 2 ^ c) (Wv x y S j f)
          then (1 : ℝ) else 0) ≤
      2 * ((A + 2) / 2 ^ c) + 2 * 2 ^ (Imax + Jmax) / 2 ^ q := by
  have hW : ∀ ζ : Grid Jmax Imax q p, θW ζ j = (((ζ.1 ⟨j, hj⟩ : ℕ) : ℝ)) / 2 ^ q := by
    intro ζ; simp [θW, hj]
  have hδ : (0 : ℝ) ≤ (A + 2) / 2 ^ c := div_nonneg (by linarith) (by positivity)
  have e1 := Grid.bound_fst (Imax := Imax) (q := q) (p := p) ⟨j, hj⟩ (Wv x y S j f)
    ((A + 2) / 2 ^ c) ((c : ℤ) - nn - j) (Imax + Jmax) hδ (by omega) (by omega) hq
  simpa only [hW] using e1

end Prop71
end Halving
