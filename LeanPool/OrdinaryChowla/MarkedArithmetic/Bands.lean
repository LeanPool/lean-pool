/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bands -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels

/-- Constant family using the same prime band at every index. -/
def repeatBand (S : Finset ℕ) (k : ℕ) (_i : Fin k) := S
/-- Family assigning one prime band to each side of a sum type. -/
def bands (S T : Finset ℕ) (j l : ℕ) : Fin j ⊕ Fin l → Finset ℕ :=
  Sum.elim (fun _ => S) (fun _ => T)

lemma ρ_repeat (S : Finset ℕ) (k n : ℕ) :
    ρ (repeatBand S k) n = Band.ν S k n := by
  simp only [ρ, repeatBand, combined, modulus, prod_const, card_univ, Fintype.card_fin,
    inv_pow, Int.natCast_dvd_natCast, Band.ν, Band.count]
  rfl

variable {S T : Finset ℕ}

lemma ρ_bands (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j l n : ℕ) : ρ (bands S T j l) n = Band.ν S j n * Band.ν T l n := by
  let A := bands S T j l
  let e : Tuple A ≃ (Fin j → ↥S) × (Fin l → ↥T) :=
    Equiv.sumPiEquivProdPi (fun i => ↥(A i))
  have he (u : Fin j → ↥S) (v : Fin l → ↥T) :
      modulus (e.symm (u, v)) = (∏ i, (u i : ℕ)) * (∏ i, (v i : ℕ)) := by
    rw [modulus, Fintype.prod_sum_type]
    rfl
  have hc (u : Fin j → ↥S) (v : Fin l → ↥T) :
      (∏ i, (u i : ℕ)).Coprime (∏ i, (v i : ℕ)) := by
    refine Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun k _ => ?_))
    apply (Nat.coprime_primes (hS _ (u i).property) (hT _ (v k).property)).mpr
    intro h
    exact disjoint_left.mp hd (u i).property (h.symm ▸ (v k).property)
  have hsum : (∑ v : Tuple A, if (modulus v : ℤ) ∣ n then (1 : ℝ) else 0) =
      Band.count S j n * Band.count T l n := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Band.count, Band.count, sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [he]
    have hf : (∏ i, (u i : ℕ)) * (∏ i, (v i : ℕ)) ∣ n ↔
        (∏ i, (u i : ℕ)) ∣ n ∧ (∏ i, (v i : ℕ)) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun h => (hc u v).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Int.natCast_dvd_natCast, hf]
    split_ifs <;> grind
  have hmass : combined A = (Band.mass S) ^ j * (Band.mass T) ^ l := by
    rw [combined, Fintype.prod_sum_type]
    simp [A, bands]
  rw [ρ, hsum, hmass, Band.ν, Band.ν, mul_inv, inv_pow, inv_pow]
  ring

lemma ρ_mark (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ρ (repeatBand S 1) n = Band.mark S n := by rw [ρ_repeat, Band.nu_one hS]

lemma ρ_joint (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j n : ℕ) : ρ (bands S T j 1) n = Band.ν S j n * Band.mark T n := by
  rw [ρ_bands hS hT hd, Band.nu_one hT]

/-- Dyadic prime band with reciprocal mass at least 1/H. -/
structure BandBounds (S : Finset ℕ) (P Y H : ℝ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  span : ∀ p ∈ S, Y ≤ p ∧ (p : ℝ) < 2 * Y
  mass : 1 / H ≤ Band.mass S
  ppos : 1 ≤ P
  ple : P ≤ Y
  hpos : 1 ≤ H

variable {P Y Z H : ℝ}

lemma BandBounds.card (h : BandBounds S P Y H) : (S.card : ℝ) ≤ 2 * Y := by
  have hsub : S ⊆ Ioc 0 ⌊2 * Y⌋₊ := fun p hp => mem_Ioc.mpr
    ⟨(h.prime _ hp).pos, Nat.le_floor (h.span _ hp).2.le⟩
  have he := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith only [h.ppos, h.ple]))

lemma BandBounds.mass_le (h : BandBounds S P Y H) : Band.mass S ≤ 2 := by
  have hY : 0 < Y := by linarith only [h.ppos, h.ple]
  calc
    _ ≤ ∑ _p ∈ S, 1 / Y := sum_le_sum fun p hp => one_div_le_one_div_of_le hY (h.span _ hp).1
    _ = (S.card : ℝ) / Y := by rw [sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hY).mpr h.card

lemma BandBounds.mass_pos (h : BandBounds S P Y H) : 0 < Band.mass S :=
  lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass

lemma BandBounds.inv_le (h : BandBounds S P Y H) : (Band.mass S)⁻¹ ≤ H := by
  have hh := inv_anti₀ (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass
  simpa using hh

lemma BandBounds.repeat (h : BandBounds S P Y H) (j : ℕ) :
    Data (repeatBand S j) P 2 H (2 * Y) where
  prime _ := h.prime
  minimum _ p hp := h.ple.trans (h.span p hp).1
  massPos _ := h.mass_pos
  massLe _ := h.mass_le
  invLe _ := h.inv_le
  count _ := h.card
  ppos := h.ppos
  upos := by norm_num
  hpos := h.hpos
  npos := by linarith only [h.ppos, h.ple]

lemma BandBounds.pair (hs : BandBounds S P Y H) (ht : BandBounds T P Z H)
    (hyz : Y ≤ Z) (j l : ℕ) :
    Data (bands S T j l) P 2 H (2 * Z) where
  prime i := by
    cases i
    · exact hs.prime
    · exact ht.prime
  minimum i p hp := by
    cases i
    · exact hs.ple.trans (hs.span p hp).1
    · exact ht.ple.trans (ht.span p hp).1
  massPos i := by
    cases i
    · exact hs.mass_pos
    · exact ht.mass_pos
  massLe i := by
    cases i
    · exact hs.mass_le
    · exact ht.mass_le
  invLe i := by
    cases i
    · exact hs.inv_le
    · exact ht.inv_le
  count i := by
    cases i
    · exact hs.card.trans (by linarith only [hyz])
    · exact ht.card
  ppos := hs.ppos
  upos := by norm_num
  hpos := hs.hpos
  npos := by linarith only [ht.ppos, ht.ple]

end Chowla.MarkedArithmetic
