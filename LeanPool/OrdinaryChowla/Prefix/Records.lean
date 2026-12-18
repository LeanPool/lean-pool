/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Prefix.Average
public import LeanPool.OrdinaryChowla.Prefix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the record alphabet to a prefix budget -/

@[expose] public section
noncomputable section

/-! ## Reading all prefix dilations from a short dictionary

A record stores one common residue and three consecutive sliding words for
every bin prefix and possible divisor. The cardinality of the conditional
label type does not enter the estimate.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

private abbrev Record (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) :=
  Fin A.M × ((b : B) → Fin (3 * K) → Fin 3 → ↥(D b))

private def record (K : ℕ) (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (X n : ℕ) : A.Record K D :=
  (⟨n % A.M, Nat.mod_lt _ A.hM⟩, fun b d k =>
    ⟨word (P * A.H b) (C b) X ((d.val + 1) * n + k.val * (P * A.H b)), hD b X _⟩)

private def divisorIndex (hK : ∀ b, A.H b ≤ K) (b : B) (i : ι b) : Fin (3 * K) :=
  ⟨A.d b i - 1, by
    have := A.d_pos b i
    have := A.d_hi b i
    have := (A.T_le b).trans (hK b)
    omega⟩

private def blockIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin 3 :=
  ⟨(A.d b i * v.val) / (P * A.H b), by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP (A.H_pos b))]
    calc
      A.d b i * v.val < A.d b i * P := Nat.mul_lt_mul_of_pos_left v.isLt (A.d_pos b i)
      _ ≤ (3 * A.H b) * P := Nat.mul_le_mul_right P <|
        (A.d_hi b i).trans (Nat.mul_le_mul_left _ (A.T_le b))
      _ = 3 * (P * A.H b) := by ring⟩

private def slotIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin (P * A.H b) :=
  ⟨(A.d b i * v.val) % (P * A.H b), Nat.mod_lt _ (Nat.mul_pos hP (A.H_pos b))⟩

private def decode (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (z : A.Record K D) (v : Fin P) : ℝ :=
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i (z.1.val + v.val) *
    (L (A.d b i) * (z.2 b (A.divisorIndex hK b i) (A.blockIndex hP b i v)).val
      (A.slotIndex hP b i v))))

private theorem decode_record (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) (X n : ℕ) :
    A.decode hP hK (A.record K hD X n) = word P (A.prediction C) X n := by
  funext v
  unfold decode word prediction
  apply congrArg clip
  refine sum_congr rfl fun b _ => congrArg (A.q b * ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [record, divisorIndex, blockIndex, slotIndex, word]
  rw [A.U_mod b i _ _ ((Nat.mod_modEq n A.M).add_right v.val), Nat.sub_add_cancel (A.d_pos b i),
    Nat.add_assoc, Nat.div_add_mod', ← Nat.mul_add]

/-- Three sliding words per possible dilation suffice. No factor involving
the number of choices of the hidden labels occurs. -/
theorem slides_count (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      S.card ≤ A.M * ∏ b, (D b).card ^ (9 * K) := by
  classical
  let S := univ.image (A.decode (D := D) hP hK)
  refine ⟨S, fun X n => mem_image.mpr ⟨A.record K hD X n, mem_univ _,
    A.decode_record hP hK hD X n⟩, ?_⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  change Fintype.card (Fin A.M × ((b : B) → Fin (3 * K) → Fin 3 → ↥(D b))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  exact le_of_eq (congrArg (A.M * ·) (prod_congr rfl fun b _ => by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, show 3 * (3 * K) = 9 * K by omega]))

theorem slides_log (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      Real.log S.card ≤ Real.log A.M + ∑ b, 9 * (K : ℝ) * Real.log (D b).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_count hP hK hD
  have hs₀ : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_, hS 0 0⟩)
  have hM : 0 < (A.M : ℝ) := Nat.cast_pos.mpr A.hM
  have hd (b : B) : 0 < ((D b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (D b).Nonempty from ⟨_, hD b 0 0⟩)
  have hn (b : B) (_ : b ∈ univ) : ((D b).card : ℝ) ^ (9 * K) ≠ 0 :=
    (pow_pos (hd b) _).ne'
  refine ⟨S, hS, (Real.log_le_log hs₀ (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_mul hM.ne' (prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A numerical version of the prefix budget. One power of the largest
prefix length remains in reserve after the words are assembled. -/
theorem slides_budget (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hK₀ : 0 < K) (hB : Fintype.card B ≤ K)
    (hM : Real.log A.M ≤ (K : ℝ) ^ 3) (hN : (K : ℝ) ^ 4 ≤ (primes P).card)
    (hL : ∀ b, (K : ℝ) ^ 3 * Real.log (D b).card ≤ (primes P).card) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      (K : ℝ) * Real.log S.card ≤ 10 * (primes P).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_log hP hK hD
  refine ⟨S, hS, (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_⟩
  let N : ℝ := (primes P).card
  have hpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK₀
  have hm : (K : ℝ) * Real.log A.M ≤ N :=
    (mul_le_mul_of_nonneg_left hM hpos.le).trans ((by ring : (K : ℝ) * K ^ 3 = K ^ 4).le.trans hN)
  have hc : (K : ℝ) * (∑ b, 9 * (K : ℝ) * Real.log (D b).card) ≤ 9 * N := by
    apply le_of_mul_le_mul_left _ hpos
    simp only [mul_sum]
    calc
      _ ≤ ∑ _b : B, 9 * N := sum_le_sum fun b _ => by
        convert mul_le_mul_of_nonneg_left (hL b) (by norm_num : (0 : ℝ) ≤ 9) using 1
        ring
      _ = Fintype.card B * (9 * N) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (9 * N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold N; positivity)
  rw [mul_add]
  exact (add_le_add hm hc).trans_eq (by unfold N; ring)

end Family

end Chowla.Prefix

end

/-! ## Recovery after removing the prefix

The tolerances and length thresholds are chosen explicitly. The global
fit is needed only at the precision prescribed by the prefix modulus.
The proof takes the ordinary cutoff limit before increasing any parameters.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- Quantitative length and record budget for the fixed common suffix. -/
structure Budget (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card B ≤ K
  period : Real.log A.M ≤ (K : ℝ) ^ 3
  band : (K : ℝ) ^ 4 ≤ (primes P).card
  words : ∀ b, (K : ℝ) ^ 3 * Real.log (D b).card ≤ (primes P).card

/-- Prefix and suffix estimates at a single choice of parameters. -/
structure Estimates (u : Cut) (ε : ℝ) (K F : ℕ) (t : ℝ) (f : Obs)
    (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  mass : A.Mass ε
  budget : A.Budget K D
  fit : Fit u F f (t ^ 2)
  time : ∀ b, 6 * A.T b ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  bound : ∀ b, UnitBound (C b)
  slides : ∀ b, Slides (P * A.H b) (C b) (D b)
  cost : A.cost u f C ≤ ε

include A in
theorem has_bin : Nonempty B := by
  by_contra! h
  have hh := A.q_sum
  simp at hh

variable {u : Cut} {K F : ℕ} {t ε η : ℝ} {f : Obs} {C : B → Obs}
  {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The ordinary conclusion at one scale. The error constant is `38` and
the logarithmic cost constant is `10`. -/
theorem remove (h : A.Estimates u ε K F t f C D) (hP : 0 < P)
    (hK : 0 < K) (hε : 0 ≤ ε) (he : 38 * ε ≤ η) (hn : 10 ≤ η * K) :
    ∃ S : Finset (Fin P → ℝ), UnitBound (A.prediction C) ∧ Slides P (A.prediction C) S ∧
      Real.log S.card ≤ η * (primes P).card ∧
      Fit u 2 f (η ^ 2) ∧ recoveryCost u P f (A.prediction C) ≤ η := by
  obtain ⟨S, hS, hs⟩ := A.slides_budget hP h.budget.length h.slides hK h.budget.bins
    h.budget.period h.budget.band h.budget.words
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hprime : (primes P).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos hK' 4).trans_le h.budget.band))
  refine ⟨S, A.prediction_unit C, hS, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hK'
    exact hs.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq (by ring))
  · obtain ⟨b⟩ := A.has_bin
    have hF := h.time b
    have hT := A.T_pos b
    have hm : (1 : ℝ) ≤ A.M := by exact_mod_cast A.hM
    have ht := (le_mul_of_one_le_left h.tol hm).trans h.precise
    exact (h.fit.restrict (show 2 ≤ F by omega)).weaken
      (pow_le_pow_left₀ h.tol (by linarith only [ht, he, hε] : t ≤ η) 2)
  · exact (A.recovery_bound h.mass hε hprime h.fit h.tol h.time h.bound).trans
      (by linarith only [h.cost, h.precise, he])

end Family

/-- Arbitrarily precise prefix estimates with arbitrarily large prefix
and final scales. The finite alphabets can change with each choice. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
    ∃ (B : Type) (ι : B → Type) (_ : Fintype B) (_ : ∀ b, Fintype (ι b))
      (A : Family B ι P) (F : ℕ) (t : ℝ) (f : Obs)
      (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)),
      A.Estimates u ε K F t f C D

/-- Removing the prefix produces ordinary recovery at every requested
tolerance and above every requested threshold. -/
theorem recovery {u : Cut} (h : Supply u) : Recovery u := by
  intro η hη N
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / η)
  let n := max (N + 1) k
  obtain ⟨P, K, hP, hK, B, ι, finB, finι, A, F, t, f, C, D, est⟩ :=
    h (η / 38) (by positivity) n
  have hkK : k ≤ K := (le_max_right _ _).trans hK
  have hn : 10 ≤ η * K := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.le.trans (Nat.cast_le.mpr hkK)
  have hn₀ : N + 1 ≤ n := le_max_left _ _
  obtain ⟨S, hC, hD, hsize, hf, herr⟩ :=
    A.remove est (by omega) (by omega) (by positivity) (by linarith) hn
  exact ⟨P, by omega, A.prediction C, S, f, hC, hD, hsize, hf, herr⟩

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- Storing one residue modulo the factorial suffices for every prime
and every initial divisor below `3 * K`. -/
theorem log_factorial_bound {K : ℕ} (hk : 9 ≤ K) :
    Real.log ((3 * K).factorial : ℝ) ≤ (K : ℝ) ^ 3 := by
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos (3 * K)))
    (Nat.cast_le.mpr (Nat.factorial_le_pow (3 * K)))
  rw [Nat.cast_pow, Real.log_pow] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (3 * K)))
    (Nat.cast_nonneg _)).trans ?_)
  have hk' : (9 : ℝ) ≤ K := by exact_mod_cast hk
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk' (sq_nonneg (K : ℝ))]

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The input is an aligned record alphabet of size `L b`. One offset and
two such records give the sliding dictionary for that bin prefix. -/
theorem budget_of_records (hP : 0 < P) (hK : 9 ≤ K) (hH : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hB : Fintype.card B ≤ K) (hM : A.M ≤ (3 * K).factorial)
    (hlog : Real.log P ≤ K) (hN : 4 * (K : ℝ) ^ 4 ≤ (primes P).card)
    (L : B → ℕ) (hcard : ∀ b, (D b).card ≤ P * A.H b * (L b) ^ 2)
    (hL : ∀ b, 4 * (K : ℝ) ^ 3 * Real.log (L b) ≤ (primes P).card) :
    A.Budget K D := by
  refine ⟨hH, hB,
    (Real.log_le_log (Nat.cast_pos.mpr A.hM) (Nat.cast_le.mpr hM)).trans (log_factorial_bound hK),
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans hN, ?_⟩
  intro b
  have hd : 0 < (D b).card := card_pos.mpr ⟨_, hD b 0 0⟩
  have hR := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hd) (Nat.cast_le.mpr (hcard b))
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hh : 0 < (A.H b : ℝ) := Nat.cast_pos.mpr (A.H_pos b)
  have hl : 0 < L b := by
    by_contra! hl
    have h := hd.trans_le (hcard b)
    simp [Nat.eq_zero_of_le_zero hl] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hh.ne', Real.log_pow,
    Nat.cast_ofNat] at hR
  have h₀ := (Real.log_le_self hh.le).trans (Nat.cast_le.mpr (hH b))
  have h₁ := hR.trans (add_le_add (add_le_add hlog h₀) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (K : ℝ) ^ 3), hL b, hN]

theorem W_mass_le {ε : ℝ} (hm : A.Mass ε) (u : Cut) (k : ℕ) (b : B) :
    I u k (fun _ n => A.W b n) ≤ k :=
  (I_mono u k (A.W_bdd b) (A.full_bdd b) (fun _ n => A.W_le b n)).trans_eq
    (A.full_mass u k b hm.unit)

end Family

end Chowla.Prefix
