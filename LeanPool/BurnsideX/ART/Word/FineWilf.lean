/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Word: FineWilf

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Literal repetitions have the length of their repeated block as a period. -/
theorem hasPeriod_flatten_replicate {α : Type*} (L : List α) (k : ℕ) :
    List.HasPeriod (List.replicate k L).flatten L.length := by
  cases k with
  | zero => exact List.hasPeriod_empty _
  | succ k =>
    change (List.replicate (k + 1) L).flatten <+:
      List.take L.length (List.replicate (k + 1) L).flatten ++
        (List.replicate (k + 1) L).flatten
    have htake : List.take L.length (List.replicate (k + 1) L).flatten = L := by
      rw [List.replicate_succ, List.flatten_cons, List.take_left]
    rw [htake]
    simpa only [List.replicate_succ, List.flatten_cons] using
      (flatten_replicate_prefix L (show k + 1 ≤ k + 2 by omega))

/-- The Fine--Wilf step for the paper's overlapping literal powers. Its period
conclusion is already in mathlib; only the occurrence bridge is supplied here. -/
theorem common_period_of_power_overlap {α : Type*} (a b c : List α) (k l : ℕ)
    (ha : c <:+: (List.replicate k a).flatten)
    (hb : c <:+: (List.replicate l b).flatten)
    (hlen : a.length + b.length - Nat.gcd a.length b.length ≤ c.length) :
    List.HasPeriod c (Nat.gcd a.length b.length) := by
  have hpa := (hasPeriod_flatten_replicate a k).infix ha
  have hpb := (hasPeriod_flatten_replicate b l).infix hb
  exact hpa.gcd hpb hlen

/-- If a word's length is a multiple of one of its periods, it is a literal
repetition of its initial period block. This bridges Fine--Wilf to group powers. -/
theorem eq_replicate_take_of_hasPeriod {α : Type*} {w : List α} {d k : ℕ}
    (hp : w.HasPeriod d) (hlen : w.length = k * d) :
    w = (List.replicate k (w.take d)).flatten := by
  induction k generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp only [hw, List.replicate_zero, List.flatten_nil]
  | succ k ih =>
    have htailp : (w.drop d).HasPeriod d :=
      hp.infix ⟨w.take d, [], by simp⟩
    have htaillen : (w.drop d).length = k * d := by
      simp only [List.length_drop, hlen, Nat.succ_mul]
      omega
    have htail := ih htailp htaillen
    cases k with
    | zero =>
      have hw : w.take d = w := (List.take_eq_self_iff w).mpr (by simpa using hlen.le)
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, hw]
    | succ k =>
      have hd : d ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
      have hdtail : d ≤ (w.drop d).length := by
        rw [htaillen, Nat.succ_mul]
        omega
      have ht : (w.drop d).take d = w.take d := by
        apply ((hp.drop_prefix d).take d).eq_of_length
        rw [List.length_take, List.length_take, Nat.min_eq_left hdtail,
          Nat.min_eq_left hd]
      calc
        w = w.take d ++ w.drop d := (List.take_append_drop _ _).symm
        _ = w.take d ++ (List.replicate (k + 1) ((w.drop d).take d)).flatten :=
          congrArg (fun t => w.take d ++ t) htail
        _ = (List.replicate (k + 2) (w.take d)).flatten := by
          simp only [ht, List.replicate_succ, List.flatten_cons]

/-- A sufficiently long common prefix of powers forces the two cyclically
reduced free-group words to commute. Fine--Wilf supplies a common period dividing
both lengths; both words are therefore powers of the same initial block. -/
theorem exists_common_root_of_common_prefix_powers {α : Type*} [DecidableEq α]
    (x y : FreeGroup α) (hxcyc : FreeGroup.IsCyclicallyReduced x.toWord)
    (hycyc : FreeGroup.IsCyclicallyReduced y.toWord) (k : ℕ) (hk : 0 < k)
    (c : List (α × Bool)) (hcx : c <+: (x ^ k).toWord)
    (hcy : c <+: (y ^ k).toWord)
    (hlen : x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length ≤ c.length) :
    ∃ z : FreeGroup α, ∃ u v : ℕ, x = z ^ u ∧ y = z ^ v := by
  by_cases hx : x = 1
  · exact ⟨y, 0, 1, by simpa only [pow_zero] using hx, (pow_one y).symm⟩
  by_cases hy : y = 1
  · exact ⟨x, 1, 0, (pow_one x).symm, by simpa only [pow_zero] using hy⟩
  have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
    (fun h => hx (FreeGroup.toWord_eq_nil_iff.mp h))
  have hypos : 0 < y.toWord.length := List.length_pos_iff.mpr
    (fun h => hy (FreeGroup.toWord_eq_nil_iff.mp h))
  let d := Nat.gcd x.toWord.length y.toWord.length
  have hdx : d ≤ x.toWord.length := Nat.gcd_le_left _ hxpos
  have hdy : d ≤ y.toWord.length := Nat.gcd_le_right _ hypos
  have hxl : x.toWord.length ≤ c.length := by change _ + _ - d ≤ _ at hlen; omega
  have hyl : y.toWord.length ≤ c.length := by change _ + _ - d ≤ _ at hlen; omega
  rw [word_pow_of_cyclicallyReduced x hxcyc k] at hcx
  rw [word_pow_of_cyclicallyReduced y hycyc k] at hcy
  have hxpref : x.toWord <+: (List.replicate k x.toWord).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      (flatten_replicate_prefix x.toWord (show 1 ≤ k by omega))
  have hypref : y.toWord <+: (List.replicate k y.toWord).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      (flatten_replicate_prefix y.toWord (show 1 ≤ k by omega))
  have hxc : x.toWord <+: c := List.prefix_of_prefix_length_le hxpref hcx hxl
  have hyc : y.toWord <+: c := List.prefix_of_prefix_length_le hypref hcy hyl
  have hpc := common_period_of_power_overlap x.toWord y.toWord c k k
    hcx.isInfix hcy.isInfix hlen
  have hpx : x.toWord.HasPeriod d := hpc.infix hxc.isInfix
  have hpy : y.toWord.HasPeriod d := hpc.infix hyc.isInfix
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left x.toWord.length y.toWord.length
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right x.toWord.length y.toWord.length
  have htakeX : x.toWord.take d = c.take d := by
    apply (hxc.take d).eq_of_length
    rw [List.length_take, List.length_take, Nat.min_eq_left hdx,
      Nat.min_eq_left (hdx.trans hxl)]
  have htakeY : y.toWord.take d = c.take d := by
    apply (hyc.take d).eq_of_length
    rw [List.length_take, List.length_take, Nat.min_eq_left hdy,
      Nat.min_eq_left (hdy.trans hyl)]
  have hwordx := eq_replicate_take_of_hasPeriod hpx
    (show x.toWord.length = u * d by simpa only [Nat.mul_comm] using hu)
  have hwordy := eq_replicate_take_of_hasPeriod hpy
    (show y.toWord.length = v * d by simpa only [Nat.mul_comm] using hv)
  rw [htakeX] at hwordx
  rw [htakeY] at hwordy
  have hxpow : x = FreeGroup.mk (c.take d) ^ u := by
    rw [FreeGroup.pow_mk, ← hwordx, FreeGroup.mk_toWord]
  have hypow : y = FreeGroup.mk (c.take d) ^ v := by
    rw [FreeGroup.pow_mk, ← hwordy, FreeGroup.mk_toWord]
  exact ⟨FreeGroup.mk (c.take d), u, v, hxpow, hypow⟩

/-- The common root obtained from Fine--Wilf makes the bases commute. -/
theorem commute_of_common_prefix_powers {α : Type*} [DecidableEq α]
    (x y : FreeGroup α) (hxcyc : FreeGroup.IsCyclicallyReduced x.toWord)
    (hycyc : FreeGroup.IsCyclicallyReduced y.toWord) (k : ℕ) (hk : 0 < k)
    (c : List (α × Bool)) (hcx : c <+: (x ^ k).toWord)
    (hcy : c <+: (y ^ k).toWord)
    (hlen : x.toWord.length + y.toWord.length -
      Nat.gcd x.toWord.length y.toWord.length ≤ c.length) : Commute x y := by
  obtain ⟨z, u, v, hx, hy⟩ := exists_common_root_of_common_prefix_powers
    x y hxcyc hycyc k hk c hcx hcy hlen
  rw [hx, hy]
  exact Commute.pow_pow_self _ _ _

end ART
