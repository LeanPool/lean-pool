/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ascent.Word
public import LeanPool.OrdinaryChowla.Rows.Fits
public import LeanPool.OrdinaryChowla.Rows.Training
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized fixed-bin estimate -/

@[expose] public section
noncomputable section

/-! ## Averaging a family of weighted errors -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι : Type*} {Ω : ι → ℕ → ℝ} {a b : Block N}

theorem err_average_over (u : Cut) (k : ℕ) (s : Finset ι)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j ∈ s, Ω j n) a b = 𝔼 j ∈ s, err u k (Ω j) a b := by
  have he (X n) : distance (fun n => 𝔼 j ∈ s, Ω j n) n (a X n) (b X n) =
      𝔼 j ∈ s, distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp_rw [expect_mul]
    exact expect_comm _ _ _
  unfold err
  simp_rw [he]
  exact I_expect u k s
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j hj => bdd_distance (hb j hj) ha hc)

theorem err_weighted (u : Cut) (k : ℕ) (s : Finset ι) (w : ι → ℝ)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => ∑ j ∈ s, w j * Ω j n) a b =
      ∑ j ∈ s, w j * err u k (Ω j) a b := by
  have he (X n) : distance (fun n => ∑ j ∈ s, w j * Ω j n) n (a X n) (b X n) =
      ∑ j ∈ s, w j * distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp only [sum_mul, mul_assoc, mul_expect]
    exact expect_sum_comm _ _ _
  unfold err
  simp_rw [he]
  rw [I_sum u k s (fun j X n => w j * distance (Ω j) n (a X n) (b X n))
    (fun j hj => (bdd_const _).mul (bdd_distance (hb j hj) ha hc))]
  exact sum_congr rfl fun j hj => I_const_mul u k _ (bdd_distance (hb j hj) ha hc)

theorem err_scale (u : Cut) (k : ℕ) (c : ℝ) {W : ℕ → ℝ}
    (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k (fun n => c * W n) a b = c * err u k W a b := by
  unfold err distance
  simp only [mul_assoc, ← mul_expect]
  exact I_const_mul u k c (bdd_distance hw ha hb)

end Chowla.Rows

end

/-! ## Inserting the top prime by averaging the composite rows -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

/-- The cost of one fitting operation, before time normalization. -/
def charge (P k : ℕ) (δ E₀ E₁ : ℝ) : ℝ :=
  32 * (18 * P * E₀ + E₁) + 138 * k * δ

theorem charge_mono {P k : ℕ} {δ a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    charge P k δ a x ≤ charge P k δ b y :=
  add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hx) (by norm_num)) le_rfl

theorem charge_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P k : ℕ) (δ : ℝ)
    (a b : ι → ℝ) :
    (𝔼 i ∈ s, charge P k δ (a i) (b i)) =
      charge P k δ (𝔼 i ∈ s, a i) (𝔼 i ∈ s, b i) := by
  simp only [charge, expect_add_distrib, ← mul_expect, expect_const hs]

theorem charge_limit {P e k : ℕ} {x : ℝ} (he : e ≤ 3 * P) (hx : 0 ≤ x) (δ y : ℝ) :
    32 * (6 * (e : ℝ) * x + y) + 138 * k * δ ≤ charge P k δ x y := by
  have hh : (e : ℝ) ≤ 3 * P := by exact_mod_cast he
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hx]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P * H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s

theorem lowerD_err (u : Cut) (l : ℕ) {a Y : Block H} (ha : One a) (hy : One Y) :
    (𝔼 c, err u l (full W (Fixed.U b c) (top P)) a Y) ≤ err u l (lowerW b W P) a Y := by
  have hh (c : Fixed.Choice b) (_ : c ∈ univ) :=
    (s.composite c).full_bdd (s.U_aux c) (s.top_aux c)
  have hm := bdd_expect univ (fun c _ n => full W (Fixed.U b c) (top P) n) hh
  rw [← err_avg u l (Ω := fun c => full W (Fixed.U b c) (top P)) (fun c => hh c (mem_univ c))
    ha hy]
  exact err_mono u l hm s.lower_bdd ha hy s.lowerD

theorem upperD_err (u : Cut) (k : ℕ) {a Y : Block (P * H)} (ha : One a) (hy : One Y) :
    (𝔼 c, err u k (trainD b W c) Y a) = err u k (upperW b W) a Y := by
  rw [← err_avg u k s.trainD_bdd hy ha, funext s.upperD, err_comm]

omit [DecidableEq J] in
theorem swapped_err (u : Cut) (k : ℕ) (c : Fixed.Choice b)
    {a Y : Block (P * H)} (ha : One a) (hy : One Y) :
    (𝔼 p ∈ primes P, err u k (trainP b W p c) Y a) ≤
      err u k (out (Fixed.d b c) W (top P)) a Y := by
  rw [← err_average_over u k (primes P) (Ω := fun p => trainP b W p c)
    (fun _ h => s.trainP_bdd h c) hy ha, funext (prime_swap (W := W) (P := P) c),
    err_comm u k _ Y a, (s.composite c).err_out (s.top_aux c) u k ha hy]
  exact le_add_of_nonneg_left <| err_nonneg u k (s.composite c).mark_bdd
    (s.composite c).mark_nonneg ha hy

include ha hu in
theorem insert_prime (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t * H * δ)
    (hkl : k ≤ P * l) (hl : 3 * P * l ≤ F) :
    (𝔼 p ∈ primes P, 𝔼 c, err u k (trainP b W p c) (view (P * H) Y) (s.Dblock A U z c)) ≤
      charge P k δ
        (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4 * τ))
        (err u k (upperW b W) (select U z) (view (P * H) Y)) := by
  let X (c : Fixed.Choice b) := err u l (full W (Fixed.U b c) (top P)) (select A a)
    (view H Y) + maxWeight P B R * (4 * τ)
  let Z (c : Fixed.Choice b) := err u k (trainD b W c) (view (P * H) Y) (select U z)
  have hx (c) : 0 ≤ X c :=
    add_nonneg (err_nonneg u l ((s.composite c).full_bdd (s.U_aux c) (s.top_aux c))
      ((s.composite c).full_nonneg (s.U_aux c) (s.top_aux c))
      (one_select ha a) (one_view hy.bound H))
      (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num) hy.nonneg))
  rw [expect_comm]
  refine le_trans (b := 𝔼 c, charge P k δ (X c) (Z c)) ?_ ?_
  · refine expect_le_expect fun c _ => ?_
    refine (s.swapped_err u k c (s.one_D ha U z c) (one_view hy.bound _)).trans ?_
    refine (s.composite_fit ha hu a z hy hr hc c
      (hkl.trans (Nat.mul_le_mul_right _ (s.lo c)))
      ((Nat.mul_le_mul_right _ (s.hi c)).trans hl)).trans ?_
    exact charge_limit (s.hi c) (hx c) _ _
  rw [charge_avg univ univ_nonempty]
  unfold X Z
  rw [expect_add_distrib, Fintype.expect_const,
    s.upperD_err u k (one_select hu z) (one_view hy.bound _)]
  exact charge_mono (add_le_add (s.lowerD_err u l (one_select ha a)
    (one_view hy.bound _)) le_rfl) le_rfl

end Setting
end Chowla.Rows

end

/-! ## Fitting the prime rows on the common public record -/

section

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (before otherMark)

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P * H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
theorem decode_err (U : β → Fin (P * H) → ℝ) (u : Cut) (k : ℕ)
    (hp : p ∈ primes P) (Y : Obs) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P * H) Y) =
      err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P * H) Y) := by
  refine I_congr u k fun X n _ _ => expect_congr rfl fun v _ => ?_
  by_cases h : p ∣ n + v.val
  · simp only [s.decode_hit U z A X n hp v h]
  simp [out, rowWeight, Erase.mark, h]

include ha

theorem before_eq (U : β → Fin (P * H) → ℝ) (u : Cut) (T : ℕ) (hy : UnitBound Y) :
    before u T P H W (s.record z) (s.decode A U) Y =
    1 / (T * P : ℝ) * (𝔼 p ∈ primes P, err u (T * P * 32) (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P * H) Y)) := by
  have hd := s.decodes U z ha
  unfold before
  congr 1
  refine I_expect u (T * P * 32) (primes P)
    (fun p X n => distance (out p W (otherMark P p)) n
      (s.decode A U (s.record z X n) p) (view (P * H) Y X n)) ?_
  intro p hp
  exact bdd_distance ((s.prime hp).out_bdd (s.other_aux hp))
    (a := fun X n => s.decode A U (s.record z X n) p)
    (fun _ _ _ => hd.bound _ _ hp _) (one_view hy _)

theorem prime_one_err (U : β → Fin (P * H) → ℝ) (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t * H * δ)
    (hkl : k ≤ P * l) (hl : 3 * P * l ≤ F) (hp : p ∈ primes P) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P * H) Y) ≤
    charge P k δ
      (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4 * τ))
      (𝔼 c, err u k (trainP b W p c) (view (P * H) Y) (s.Dblock A U z c)) := by
  rw [s.decode_err z U u k hp]
  have hp₁ := (mem_primes.mp hp).1.1
  have hp₂ : p ≤ 3 * P := by have := (mem_primes.mp hp).1.2; omega
  have hW := (s.prime hp).full_bdd (s.V_aux hp) (s.other_aux hp)
  have hN := (s.prime hp).full_nonneg (s.V_aux hp) (s.other_aux hp)
  have hlo := one_select ha a
  have hv := one_view hy.bound H
  have h0 := add_nonneg (err_nonneg u l hW hN hlo hv)
    (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hy.nonneg))
  refine (s.prime_fit ha a z U hy hr hc hp
    (hkl.trans (Nat.mul_le_mul_right _ hp₁))
    ((Nat.mul_le_mul_right _ hp₂).trans hl)).trans ?_
  refine (charge_limit hp₂ h0 _ _).trans ?_
  exact charge_mono (add_le_add (err_mono u l hW s.lower_bdd hlo hv (s.lowerP p))
    le_rfl) le_rfl

include hu in
theorem before_raw {T : ℕ} (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t * H * δ) (hl : 3 * P * (T * 128) ≤ F) :
    before u T P H W (s.record z) (s.decode A U) Y ≤
      (1 / (T * P : ℝ)) * charge P (T * P * 32) δ
        (err u (T * 128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4 * τ))
        (charge P (T * P * 32) δ
          (err u (T * 128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4 * τ))
          (err u (T * P * 32) (upperW b W) (select U z) (view (P * H) Y))) := by
  have hkl : T * P * 32 ≤ P * (T * 128) := by
    rw [Nat.mul_comm T P, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [s.before_eq ha z U u T hy.bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let X := err u (T * 128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4 * τ)
  let E (p) := 𝔼 c, err u (T * P * 32) (trainP b W p c) (view (P * H) Y) (s.Dblock A U z c)
  refine le_trans (b := 𝔼 p ∈ primes P, charge P (T * P * 32) δ X (E p)) ?_ ?_
  · exact expect_le_expect (fun _ hp => s.prime_one_err ha a z U hy hr hc hkl hl hp)
  rw [charge_avg _ s.band, expect_const s.band]
  exact charge_mono le_rfl (s.insert_prime ha hu a z hy hr hc hkl hl)

end Setting
end Chowla.Rows

end

open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

theorem charge_twice {T P : ℕ} {δ x y c : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hd : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ δ) :
    (1 / (T * P : ℝ)) * charge P (T * P * 32) δ (x + 4 * c)
      (charge P (T * P * 32) δ (x + 4 * c) y) ≤
      250000 * (x / T + y / (T * P) + δ) := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0 : ℝ) < P := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left hd ht)) hp.le
  unfold charge
  push_cast
  field_simp
  linarith only [h₁, mul_nonneg hx hp.le, hy,
    mul_nonneg (mul_nonneg hp.le (zero_le_one.trans ht)) hd]

/-- Rates admitting a fixed dictionary. The cost includes the square of the
number of words because the two selected labels can depend on the same data. -/
def FitsCost (B R δ : ℝ) (H L : ℕ) : Prop :=
  160 * B * R * (log ((L * L : ℕ) : ℝ) + 18) ≤ δ ^ 3 * H

theorem rate_of_cost {B R δ : ℝ} {H L : ℕ} (hB : 0 < B) (hR : 1 ≤ R)
    (hd : 0 < δ) (h1 : δ ≤ 1) (h : FitsCost B R δ H L) :
    ∃ D t, Rate B R δ D t ∧ log ((L * L : ℕ) : ℝ) + 18 ≤ t * H * δ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / δ, δ ^ 2 / (160 * B * R), ⟨hd, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · exact (one_le_div hd).mpr (h1.trans hR)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl
  unfold FitsCost at h
  field_simp
  linarith only [h]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P * H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
include ha hu

theorem before_rate {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hcost : log (Fintype.card (α × α)) + 18 ≤ t * H * δ)
    (hl : 3 * P * (T * 128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T * 128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T * P * 32) (upperW b W) (select U z) (view (P * H) Y) / (T * P) + δ) := by
  have h := s.before_raw ha hu a z hy hr hcost hl
  rw [mul_left_comm (maxWeight P B R) 4 τ] at h
  exact h.trans <| charge_twice hT s.P_pos hr.small.le
    (err_nonneg _ _ s.lower_bdd s.lower_nonneg (one_select ha a) (one_view hy.bound H))
    (err_nonneg _ _ s.upper_bdd s.upper_nonneg (one_select hu z) (one_view hy.bound _)) hc

theorem before_bound {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ) (hd : 0 < δ)
    (h1 : δ ≤ 1) (hB : 0 < B) (hcost : FitsCost B R δ H (Fintype.card α))
    (hl : 3 * P * (T * 128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T * 128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T * P * 32) (upperW b W) (select U z) (view (P * H) Y) / (T * P) + δ) := by
  have hR : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans s.band_bound
  obtain ⟨D, t, hr, ht⟩ := rate_of_cost hB hR hd h1 hcost
  rw [← Fintype.card_prod] at ht
  exact s.before_rate ha hu a z hT hy hr ht hl hc

end Setting

theorem ascent_err (u : Cut) (k : ℕ) (a : Ascent.Code H) (hy : UnitBound Y)
    (hw : Bdd fun _ n => W n) :
    err u k W a.read (view H Y) = k * Ascent.err u k Y W a := by
  have hb := Ascent.blockLoss_bdd a hy.bdd hw
  rw [err_comm]
  unfold err distance Ascent.err
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change I u k (fun X n => Ascent.blockLoss Y W a X n / (H : ℝ)) = _
  simp only [div_eq_mul_inv]
  rw [I_mul_const u k hb]
  by_cases hk : k = 0
  · subst k
    obtain ⟨C, hc⟩ := hb
    have hz := I_abs_bound u 0 hc
    rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hz
    simp [hz]
  rw [mul_inv_rev]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

end Chowla.Rows
