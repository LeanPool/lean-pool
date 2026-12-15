/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodSymmetry
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Periodic

/-! # Two positioned periods at the two ends of one primitive word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The literal window of a ray at the given offset and length. -/
def periodicWindow {α : Type*} (x : ℕ → α) (start length : ℕ) : List α :=
  List.ofFn (fun i : Fin length => x (start + i))

theorem periodicWindow_length {α : Type*} (x : ℕ → α) (start length : ℕ) :
    (periodicWindow x start length).length = length :=
  List.length_ofFn

theorem periodicWindow_hasPeriod_iff {α : Type*} (x : ℕ → α) (start length period : ℕ) :
    (periodicWindow x start length).HasPeriod period ↔
      ∀ i, i + period < length → x (start + i) = x (start + (i + period)) := by
  rw [List.hasPeriod_iff_getElem?, periodicWindow_length]
  constructor
  · intro h i hi
    have heq := h i (Nat.lt_sub_of_add_lt hi)
    have hil : i < length := (Nat.le_add_right i period).trans_lt hi
    simpa only [periodicWindow, List.getElem?_ofFn, dite_eq_left hil, dite_eq_left hi,
      Option.some.injEq] using heq
  · intro h i hi
    have hip : i + period < length := Nat.add_lt_of_lt_sub hi
    have hil : i < length := (Nat.le_add_right i period).trans_lt hip
    simpa only [periodicWindow, List.getElem?_ofFn, dite_eq_left hil, dite_eq_left hip,
      Option.some.injEq] using h i hip

private theorem periodicWindow_append {α : Type*} (x : ℕ → α) (a b c : ℕ) :
    periodicWindow x a (b + c) = periodicWindow x a b ++ periodicWindow x (a + b) c := by
  unfold periodicWindow
  simp only [List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

private theorem hasPeriod_of_long_periodic_prefix {α : Type*} (A B : List α) {p q : ℕ}
    (hp : (A ++ B).HasPeriod p) (hq : A.HasPeriod q)
    (hp0 : 0 < p) (hq0 : 0 < q) (hdvd : q ∣ p) (hlen : p ≤ A.length) :
    (A ++ B).HasPeriod q := by
  apply List.hasPeriod_iff_forall_getElem?_mod.mpr
  intro i hi
  have hip : i % p < A.length := (Nat.mod_lt i hp0).trans_le hlen
  have hiq : i % q < A.length :=
    (Nat.mod_lt i hq0).trans_le ((Nat.le_of_dvd hp0 hdvd).trans hlen)
  calc
    (A ++ B)[i]? = (A ++ B)[i % p]? := (hp.getElem?_mod p i _ hi).symm
    _ = A[i % p]? := List.getElem?_append_left hip
    _ = A[(i % p) % q]? := (hq.getElem?_mod q (i % p) _ hip).symm
    _ = A[i % q]? := by rw [Nat.mod_mod_of_dvd i hdvd]
    _ = (A ++ B)[i % q]? := (List.getElem?_append_left hiq).symm

private theorem hasPeriod_of_long_periodic_suffix {α : Type*} (A B : List α) {p q : ℕ}
    (hp : (A ++ B).HasPeriod p) (hq : B.HasPeriod q)
    (hp0 : 0 < p) (hq0 : 0 < q) (hdvd : q ∣ p) (hlen : p ≤ B.length) :
    (A ++ B).HasPeriod q := by
  have hrev : (B.reverse ++ A.reverse).HasPeriod p := by
    simpa only [List.reverse_append] using hasPeriod_reverse (A ++ B) p hp
  have h := hasPeriod_of_long_periodic_prefix B.reverse A.reverse hrev
    (hasPeriod_reverse B q hq) hp0 hq0 hdvd (by rwa [List.length_reverse])
  simpa only [List.reverse_append, List.reverse_reverse] using
    hasPeriod_reverse (B.reverse ++ A.reverse) q h

private theorem periodic_of_long_periodicWindow {α : Type*} (x : ℕ → α)
    (d g start length : ℕ) (hd : 0 < d) (h : Function.Periodic x d)
    (hlen : d + g ≤ length) (hperiod : (periodicWindow x start length).HasPeriod g) :
    Function.Periodic x g := by
  let y := fun i => x (start + i)
  have hy : Function.Periodic y d := fun i => by
    change x (start + (i + d)) = x (start + i)
    rw [← Nat.add_assoc]
    exact h (start + i)
  have hg : Function.Periodic y g := by
    intro i
    have hi : i % d + g < length :=
      (Nat.add_lt_add_right (Nat.mod_lt i hd) g).trans_le hlen
    have hlocal := (periodicWindow_hasPeriod_iff x start length g).mp hperiod (i % d) hi
    change y (i % d) = y (i % d + g) at hlocal
    calc
      y (i + g) = y (i % d + g) := by
        rw [← hy.map_mod_nat (i + g), ← hy.map_mod_nat (i % d + g),
          Nat.add_comm (i % d) g, Nat.add_mod_mod, Nat.add_comm g i]
      _ = y (i % d) := hlocal.symm
      _ = y i := hy.map_mod_nat i
  intro i
  let s := start * d
  have his : start ≤ i + s :=
    (Nat.le_mul_of_pos_right start hd).trans (Nat.le_add_left s i)
  let j := i + s - start
  have hstart : start + j = i + s := Nat.add_sub_of_le his
  calc
    x (i + g) = x (i + g + s) := (h.nat_mul start (i + g)).symm
    _ = y (j + g) := by
      change x (i + g + s) = x (start + (j + g))
      rw [← Nat.add_assoc, hstart, Nat.add_right_comm i s g]
    _ = y j := hg j
    _ = x (i + s) := congrArg x hstart
    _ = x i := h.nat_mul start i

/-- Above-period overlap excesses at the two ends of the same observer have
sum less than one period plus the observer's endpoint residue. The period
windows use the observer's starting phase as origin and are translated by
one full period so that both offsets are natural numbers. -/
theorem twoEnded_period_excess_lt {α : Type*} (x : ℕ → α)
    (d ρ sL sR tL tR : ℕ) (hρ : ρ < d)
    (hPeriod : Function.Periodic x d)
    (hPrimitive : ∀ g, 0 < g → g < d → ¬ Function.Periodic x g)
    (hsL : 0 < sL) (hsR : 0 < sR)
    (hsmallL : tL + sL < d) (hsmallR : tR + sR < d)
    (hLeft : (periodicWindow x (d - sL) (tL + sL + sL)).HasPeriod sL)
    (hRight : (periodicWindow x (d + ρ - (tR + sR)) (tR + sR + sR)).HasPeriod sR) :
    tL + tR < d + ρ := by
  apply lt_of_not_ge
  intro hbad
  let aL := d - sL
  let aR := d + ρ - (tR + sR)
  let nL := tL + sL + sL
  let nR := tR + sR + sR
  let c := ρ + sL + sR
  have hdL : sL ≤ d := (Nat.le_add_left sL tL).trans hsmallL.le
  have hpL : ρ + sR ≤ tL := by
    apply Nat.le_of_add_le_add_right (b := tR)
    calc
      ρ + sR + tR = ρ + (tR + sR) := by rw [Nat.add_assoc, Nat.add_comm sR tR]
      _ ≤ ρ + d := Nat.add_le_add_left hsmallR.le _
      _ = d + ρ := Nat.add_comm _ _
      _ ≤ tL + tR := hbad
  have hpR : ρ + sL ≤ tR := by
    apply Nat.le_of_add_le_add_left (a := tL)
    calc
      tL + (ρ + sL) = (tL + sL) + ρ := by rw [← Nat.add_assoc, Nat.add_right_comm tL ρ sL]
      _ ≤ d + ρ := Nat.add_le_add_right hsmallL.le _
      _ ≤ tL + tR := hbad
  have hcL : c ≤ nL := by
    have h := Nat.add_le_add_right hpL sL
    rw [Nat.add_right_comm ρ sR sL] at h
    exact h.trans (Nat.le_add_right _ _)
  have hcR : c ≤ nR :=
    (Nat.add_le_add_right hpR sR).trans (Nat.le_add_right _ _)
  let a := nR - c
  let b := nL - c
  have ha : a + c = nR := Nat.sub_add_cancel hcR
  have hb : c + b = nL := Nat.add_sub_of_le hcL
  have hEndR : aR + nR = d + ρ + sR := by
    dsimp [aR, nR]
    rw [← Nat.add_assoc, Nat.sub_add_cancel (hsmallR.le.trans (Nat.le_add_right d ρ))]
  have hEndL : aL + c = d + ρ + sR := by
    dsimp [aL, c]
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm (d - sL) ρ sL,
      Nat.sub_add_cancel hdL]
  have hStarts : aR + a = aL := by
    have h : (aR + a) + c = aL + c := by
      rw [Nat.add_assoc, ha, hEndR, hEndL]
    exact Nat.le_antisymm (Nat.le_of_add_le_add_right h.le) (Nat.le_of_add_le_add_right h.ge)
  let A := periodicWindow x aR a
  let B := periodicWindow x aL c
  let C := periodicWindow x (aL + c) b
  have hAB : periodicWindow x aR nR = A ++ B := by
    rw [← ha, periodicWindow_append, hStarts]
  have hBC : periodicWindow x aL nL = B ++ C := by
    rw [← hb, periodicWindow_append]
  have hRight' : (A ++ B).HasPeriod sR := hAB ▸ hRight
  have hLeft' : (B ++ C).HasPeriod sL := hBC ▸ hLeft
  have hBlen : B.length = c := periodicWindow_length _ _ _
  have hLongB : sL + sR ≤ B.length := by
    rw [hBlen]
    change sL + sR ≤ ρ + sL + sR
    rw [Nat.add_assoc]
    exact Nat.le_add_left _ _
  let g := Nat.gcd sL sR
  have hg : 0 < g := Nat.gcd_pos_of_pos_left sR hsL
  have hgL : g ≤ sL := Nat.gcd_le_left _ hsL
  have hgS : g ≤ sL + sR := hgL.trans (Nat.le_add_right _ _)
  have hBg : B.HasPeriod g :=
    (hLeft'.infix (List.prefix_append B C).isInfix).gcd
      (hRight'.infix (List.suffix_append A B).isInfix)
      ((Nat.sub_le _ _).trans hLongB)
  have hABg := hasPeriod_of_long_periodic_suffix A B hRight' hBg hsR hg
    (Nat.gcd_dvd_right sL sR) ((Nat.le_add_left sR sL).trans hLongB)
  have hBCg := hasPeriod_of_long_periodic_prefix B C hLeft' hBg hsL hg
    (Nat.gcd_dvd_left sL sR) ((Nat.le_add_right sL sR).trans hLongB)
  have hUnion := hasPeriod_append_of_overlap A B C g hABg hBCg (hgS.trans hLongB)
  have hWord : periodicWindow x aR (a + c + b) = A ++ B ++ C := by
    rw [periodicWindow_append, periodicWindow_append, hStarts, ← Nat.add_assoc aR a c, hStarts]
  have hLength : d + g ≤ a + c + b := by
    apply Nat.le_of_add_le_add_right (b := c)
    calc
      d + g + c = (d + ρ) + (g + (sL + sR)) := by
        dsimp [c]
        rw [Nat.add_assoc ρ sL sR, ← Nat.add_assoc, Nat.add_right_comm d g ρ, Nat.add_assoc]
      _ ≤ (tL + tR) + ((sL + sR) + (sL + sR)) :=
        Nat.add_le_add hbad (Nat.add_le_add_right hgS _)
      _ = nL + nR := by
        dsimp [nL, nR]
        rw [Nat.add_assoc tL sL sL, Nat.add_assoc tR sR sR,
          Nat.add_add_add_comm tL (sL + sL) tR (sR + sR), Nat.add_add_add_comm sL sL sR sR]
      _ = a + c + b + c := by
        rw [← hb, ← ha, Nat.add_comm (c + b) (a + c), ← Nat.add_assoc,
          Nat.add_right_comm (a + c) c b]
  exact hPrimitive g hg (hgL.trans_lt ((Nat.le_add_left sL tL).trans_lt hsmallL))
    (periodic_of_long_periodicWindow x d g aR (a + c + b)
      ((Nat.zero_le ρ).trans_lt hρ) hPeriod hLength (hWord.symm ▸ hUnion))

end BurnsideX.Proof
