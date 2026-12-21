/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint prime bands, increasing by repeated squaring -/

@[expose] public section
noncomputable section

/-! ## Finite Euler-product lower bounds

Remove multiples of one prime at a time from the harmonic sum.
Division by that prime injects the removed integers into the preceding
sifted set, with an exact change of their reciprocal weights.
No infinite product or asymptotic prime distribution is involved.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve

/-- Positive integers up to `n` with no divisor in `T`. -/
def survivors (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a => ∀ p ∈ T, ¬ p ∣ a

lemma mem_survivors {n a : ℕ} {T : Finset ℕ} :
    a ∈ survivors n T ↔ (1 ≤ a ∧ a ≤ n) ∧ ∀ p ∈ T, ¬ p ∣ a := by
  simp [survivors]

lemma removed_sum (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (∑ a ∈ survivors n T with p ∣ a, (a : ℝ)⁻¹) ≤
      (p : ℝ)⁻¹ * ∑ a ∈ survivors n T, (a : ℝ)⁻¹ := by
  let M := (survivors n T).filter fun a => p ∣ a
  have he (a : ℕ) (ha : a ∈ M) : p * (a / p) = a :=
    Nat.mul_div_cancel' (mem_filter.mp ha).2
  have hin : Set.InjOn (fun a => a / p) M := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hsub : M.image (fun a => a / p) ⊆ survivors n T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha1, ha2⟩ := mem_survivors.mp (mem_filter.mp ha).1
    refine mem_survivors.mpr ⟨⟨?_, (Nat.div_le_self _ _).trans ha1.2⟩, ?_⟩
    · by_contra! h
      have hz : a / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      have := he a ha
      rw [hz, mul_zero] at this
      omega
    · intro q hq hd
      apply ha2 q hq
      exact (he a ha) ▸ dvd_mul_of_dvd_right hd p
  calc
    _ = (p : ℝ)⁻¹ * ∑ b ∈ M.image (fun a => a / p), (b : ℝ)⁻¹ := by
      rw [sum_image hin, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_inv, ← Nat.cast_mul, he a ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

/-- Harmonic mass of the surviving positive integers. -/
def siftMass (n : ℕ) (T : Finset ℕ) : ℝ := ∑ a ∈ survivors n T, (a : ℝ)⁻¹

lemma sift_insert (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (1 - (p : ℝ)⁻¹) * siftMass n T ≤ siftMass n (insert p T) := by
  have h : survivors n (insert p T) = (survivors n T).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_survivors, mem_filter, forall_mem_insert]
    tauto
  have hsplit := sum_filter_add_sum_filter_not (survivors n T) (fun a => p ∣ a)
    (fun a => (a : ℝ)⁻¹)
  have hrem := removed_sum n p hp T
  unfold siftMass
  rw [h]
  linarith

lemma sift_density (n : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    density id T * (harmonic n : ℝ) ≤ siftMass n T := by
  induction T using Finset.induction_on with
  | empty =>
    simp [density, siftMass, survivors, harmonic_eq_sum_Icc]
  | @insert p T hpt ih =>
    have h := hp p (mem_insert_self _ _)
    have h1 : (p : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
    unfold density
    rw [prod_insert hpt, id_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => hp q (mem_insert_of_mem hq))
      (sub_nonneg.mpr h1)).trans (sift_insert n p (by omega) T)

theorem euler_lower (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ (density id (Nat.primesLE n))⁻¹ := by
  have h2 : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
  have hd : 0 < density id (Nat.primesLE n) :=
    prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast show 1 < id p from h2 p hp))
  have h : survivors n (Nat.primesLE n) = {1} := by
    ext a
    rw [mem_survivors, mem_singleton]
    constructor
    · rintro ⟨⟨ha, ha'⟩, h⟩
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hd).trans ha', hp⟩) hd
    · rintro rfl
      refine ⟨⟨le_rfl, hn⟩, fun p hp hdiv => ?_⟩
      exact (Nat.prime_of_mem_primesLE hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
  have hmass := sift_density n (Nat.primesLE n) h2
  rw [siftMass, h, sum_singleton, Nat.cast_one, inv_one] at hmass
  have hh : Real.log n ≤ (harmonic n : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr hn) ?_).trans (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  rw [← one_div, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans hmass

end Chowla.Sieve

end

/-! ## A uniform reciprocal-prime bound on a band from x to its square -/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve

/-- Sum of reciprocal primes up to `n`. -/
def recip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma recip_sub {a b : ℕ} (h : a ≤ b) :
    recip b - recip a = ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (p : ℝ)⁻¹ := by
  unfold recip
  rw [← sum_sdiff (Nat.primesLE_mono h), add_sub_cancel_right]

lemma dyadic_recip {m : ℕ} (hm : 0 < m) :
    recip (2 ^ (m + 1)) - recip (2 ^ m) ≤ 4 / m := by
  let T := Nat.primesLE (2 ^ (m + 1)) \ Nat.primesLE (2 ^ m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [recip_sub (Nat.pow_le_pow_right (by decide : (0 : ℕ)<2) (Nat.le_succ m))]
  rw [← mul_le_mul_iff_right₀ (mul_pos (mul_pos h2 hm') hlog), mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
      have hlt : 2 ^ m < p := lt_of_not_ge (fun hle =>
        hp2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp1⟩))
      have hle : (2 : ℝ) ^ m ≤ p := by exact_mod_cast hlt.le
      have hpl : (0 : ℝ) < p := h2.trans_le hle
      calc
        _ ≤ (p : ℝ) * m * Real.log 2 * (p : ℝ)⁻¹ := by gcongr
        _ = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]; field_simp
        _ ≤ _ := Real.log_le_log h2 hle
    _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (m + 1)), Real.log p := by
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    _ = Chebyshev.theta ((2 ^ (m + 1) : ℕ) : ℝ) :=
      (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, pow_succ]
      push_cast
      field_simp

lemma recip_band_aux {m : ℕ} (hm : 0 < m) (d : ℕ) :
    recip (2 ^ (m + d)) - recip (2 ^ m) ≤ d * (4 / (m : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := dyadic_recip (m := m + d) (by omega)
    have h' : (4 : ℝ) / (↑(m + d) : ℝ) ≤ 4 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.le_add_right m d)
    rw [← add_assoc, Nat.cast_succ]
    linarith

theorem recip_band {m : ℕ} (hm : 0 < m) :
    recip (2 ^ (2 * m)) - recip (2 ^ m) ≤ 4 := by
  rw [two_mul]
  refine (recip_band_aux hm m).trans ?_
  field_simp
  exact le_rfl

lemma recip_prefix (m : ℕ) :
    recip (2 ^ (m + 1)) ≤ 1 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [recip, h]
  | succ m ih =>
    have h := dyadic_recip (m := m + 1) (Nat.succ_pos m)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [div_eq_mul_inv] at h
    linarith

lemma inv_density_bound {κ : Type*} (q : κ → ℕ) (B : Finset κ)
    (hq : ∀ p ∈ B, 2 ≤ q p) :
    (density q B)⁻¹ ≤ Real.exp (2 * ∑ p ∈ B, (q p : ℝ)⁻¹) := by
  rw [density, ← prod_inv_distrib, mul_sum]
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum B
    (f := fun p => 2 * (q p : ℝ)⁻¹) (fun _ => by positivity))
  have hhalf (p : κ) (hp : p ∈ B) : (q p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
         (show (2 : ℝ) ≤ q p by exact_mod_cast hq p hp)
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h := hhalf p hp
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have h := hhalf p hp
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (q p : ℝ)⁻¹)]
    nlinarith [show (0 : ℝ) ≤ (q p : ℝ)⁻¹ by positivity]

theorem inv_density_prefix {R : ℕ} (hR : 0 < R) :
    (density id (Nat.primesLE (2 ^ R)))⁻¹ ≤ Real.exp 10 * (R : ℝ) ^ 8 := by
  have h1 := recip_prefix R
  have h2 : recip (2 ^ R) ≤ recip (2 ^ (R + 1)) :=
    sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide : (0 : ℕ)<2) (Nat.le_succ R)))
      (fun _ _ _ => by positivity)
  refine (inv_density_bound id _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).two_le)).trans ?_
  change Real.exp (2 * recip (2 ^ R)) ≤ _
  calc
    _ ≤ Real.exp (10 + (8 : ℕ) * Real.log (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [harmonic_le_one_add_log R]
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]

end Chowla.Sieve

end

open Finset
open scoped BigOperators

namespace Chowla.Sieve

/-- Endpoint at level `j` in the doubly exponential sieve partition. -/
def edge (R j : ℕ) : ℕ := 2 ^ (R * 2 ^ j)

lemma edge_pos (R j : ℕ) : 0 < edge R j := by unfold edge; positivity

lemma edge_mono (R : ℕ) : Monotone (edge R) := by
  intro a b hab
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R (Nat.pow_le_pow_right
    (by decide) hab))

@[simp] lemma edge_zero (R : ℕ) : edge R 0 = 2 ^ R := by simp [edge]

lemma edge_succ (R j : ℕ) : edge R (j + 1) = 2 ^ (2 * (R * 2 ^ j)) := by
  unfold edge
  rw [pow_succ]
  congr 1
  ring

/-- Prime with a specified upper bound `z`. -/
abbrev PrimesTo (z : ℕ) := ↥(Nat.primesLE z)

variable {R k j z : ℕ}

lemma index_prime (p : PrimesTo z) : Nat.Prime p.val := Nat.prime_of_mem_primesLE p.property

lemma index_coprime (p q : PrimesTo z) (h : p ≠ q) : p.val.Coprime q.val :=
  (Nat.coprime_primes (index_prime p) (index_prime q)).mpr (fun h' => h (Subtype.ext h'))

/-- Primes up to the cutoff between two successive sieve endpoints. -/
def band (R z j : ℕ) : Finset (PrimesTo z) :=
  univ.filter fun p => edge R j < p.val ∧ p.val ≤ edge R (j + 1)

lemma mem_band (p : PrimesTo z) :
    p ∈ band R z j ↔ edge R j < p.val ∧ p.val ≤ edge R (j + 1) := by simp [band]

lemma image_band (h : edge R (j + 1) ≤ z) :
    (band R z j).image Subtype.val =
    Nat.primesLE (edge R (j + 1)) \ Nat.primesLE (edge R j) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hl, hr⟩ := (mem_band _).mp ha
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hr, index_prime a⟩,
      fun h' => hl.not_ge (Nat.mem_primesLE.mp h').1⟩
  · intro hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp h₁
    let a : PrimesTo z := ⟨p, Nat.mem_primesLE.mpr ⟨hle.trans h, hp'⟩⟩
    refine mem_image.mpr ⟨a, (mem_band _).mpr ⟨?_, hle⟩, rfl⟩
    exact lt_of_not_ge fun ha => h₂ (Nat.mem_primesLE.mpr ⟨ha, hp'⟩)

lemma band_disjoint {a b : ℕ} (R z : ℕ) (h : a ≠ b) :
    Disjoint (band R z a) (band R z b) := by
  refine disjoint_left.mpr fun p ha hb => ?_
  obtain ⟨hal, har⟩ := (mem_band _).mp ha
  obtain ⟨hbl, hbr⟩ := (mem_band _).mp hb
  rcases lt_or_gt_of_ne h with hab | hba
  · exact hbl.not_ge (har.trans (edge_mono R hab))
  · exact hal.not_ge (hbr.trans (edge_mono R hba))

lemma card_band_le (R z j : ℕ) : (band R z j).card ≤ edge R (j + 1) := by
  calc
    _ = ((band R z j).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Icc 1 (edge R (j + 1))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact mem_Icc.mpr ⟨(index_prime a).one_le, ((mem_band _).mp ha).2⟩
    _ = _ := by simp

lemma band_recip (hR : 0 < R) (h : edge R (j + 1) ≤ z) :
    (∑ p ∈ band R z j, (p.val : ℝ)⁻¹) ≤ 4 := by
  rw [← sum_image (f := fun p : ℕ => (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h,
    ← recip_sub (edge_mono R (Nat.le_succ j)), edge_succ]
  exact recip_band (m := R * 2 ^ j) (by positivity)

lemma band_density (h : edge R (j + 1) ≤ z) :
    density Subtype.val (band R z j) * density id (Nat.primesLE (edge R j)) =
      density id (Nat.primesLE (edge R (j + 1))) := by
  unfold density
  rw [← prod_image (f := fun p : ℕ => 1 - (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h]
  exact prod_sdiff (Nat.primesLE_mono (edge_mono R (Nat.le_succ j)))

lemma band_density_prod (h : edge R k ≤ z) :
    (∏ j ∈ range k, density Subtype.val (band R z j)) * density id (Nat.primesLE (2 ^ R)) =
      density id (Nat.primesLE (edge R k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm _ (density _ (band R z k)), mul_assoc,
      ih ((edge_mono R (Nat.le_succ k)).trans h), band_density h]

/-- The blocks are indexed upwards from the small-prime end. -/
def bands (R k : ℕ) (i : Fin k) : Finset (PrimesTo (edge R k)) := band R (edge R k) i.val

/-- Truncation depth for the band at index `i`, decreasing toward the larger primes. -/
def depth (R k : ℕ) (i : Fin k) : ℕ := R + (k - 1 - i.val)

/-- Sieve majorant built from the prime bands and their respective depths. -/
def sieve (R k : ℕ) : ℕ → ℝ := majorant Subtype.val (bands R k) (depth R k)

lemma bands_disjoint (R k : ℕ) (i j : Fin k) (h : i ≠ j) :
    Disjoint (bands R k i) (bands R k j) :=
  band_disjoint _ _ (fun he => h (Fin.ext he))

lemma sieve_nonneg (R k n : ℕ) : 0 ≤ sieve R k n :=
  majorant_nonneg (fun p => (index_prime p).two_le) _ _ _

/-- Explicit domination in terms of the top prime cut-off. -/
theorem sieve_prime {n : ℕ} (hR : 0 < R) (hp : n.Prime) (hn : edge R k < n) :
    Real.log (edge R k) ≤ sieve R k n * (Real.exp 10 * (R : ℝ) ^ 8) := by
  have he : sieve R k n = (∏ i : Fin k, density Subtype.val (bands R k i))⁻¹ :=
    majorant_prime _ (fun p => (index_prime p).two_le) hp
      (fun _ p _ => (Nat.le_of_mem_primesLE p.property).trans_lt hn)
  have hd : (∏ i : Fin k, density Subtype.val (bands R k i)) *
      density id (Nat.primesLE (2 ^ R)) = density id (Nat.primesLE (edge R k)) := by
    unfold bands
    rw [Fin.prod_univ_eq_prod_range (fun i => density Subtype.val (band R (edge R k) i))]
    exact band_density_prod le_rfl
  refine (euler_lower _ (edge_pos R k)).trans ?_
  rw [← hd, mul_inv, ← he]
  exact mul_le_mul_of_nonneg_left (inv_density_prefix hR) (sieve_nonneg R k n)

end Chowla.Sieve
