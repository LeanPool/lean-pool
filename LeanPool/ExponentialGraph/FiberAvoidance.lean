/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Counting a fixed evaluation fiber inside an integer box -/

public section
namespace ExponentialGraph
open Finset

/-- If differences within one fiber always lie in a rational subspace on
which projection to `s` is injective, that fiber contains at most
`(H+1)^|s|` points of the coefficient box. -/
theorem card_box_fiber_le_of_projection {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (f : (ι → ℤ) → A) (b : A) (H : ℕ) (s : Finset ι)
    (V : Submodule ℚ (ι → ℚ))
    (hinj : ∀ v ∈ V, (∀ i ∈ s, v i = 0) → v = 0)
    (hV : ∀ x y : ι → ℤ, f x = b → f y = b →
      (fun i ↦ ((x i : ℤ) : ℚ) - (y i : ℚ)) ∈ V) :
    ((Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))).filter (fun x ↦ f x = b)).card ≤
      (H + 1) ^ s.card := by
  classical
  let T := (Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))).filter (fun x ↦ f x = b)
  let U := Finset.Icc (0 : s → ℤ) (fun _ ↦ (H : ℤ))
  have hcard : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x : ι → ℤ ↦ fun i : s ↦ x i)
    · intro x hx
      have hbox := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_Icc.mpr ⟨fun i ↦ hbox.1 i, fun i ↦ hbox.2 i⟩
    · intro x hx y hy hxy
      have he := hinj _ (hV x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
        (fun i hi ↦ by rw [show x i = y i from congrFun hxy ⟨i, hi⟩, sub_self])
      funext i
      have hh : (x i : ℚ) - (y i : ℚ) = 0 := congrFun he i
      exact_mod_cast sub_eq_zero.mp hh
  calc
    T.card ≤ U.card := hcard
    _ = (H + 1) ^ s.card := by simp [U, Pi.card_Icc]

/-- Pigeonhole in an integer coefficient box: a uniform bound on the number
of images and an injective coordinate projection on the excluded subspace
force an integral difference outside that subspace. The two input bounds are
stated separately so that the lattice estimate can be supplied independently. -/
theorem exists_difference_outside_of_card {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (f : (ι → ℤ) → A) (H : ℕ) (s : Finset ι)
    (V : Submodule ℚ (ι → ℚ))
    (hinj : ∀ v ∈ V, (∀ i ∈ s, v i = 0) → v = 0)
    (hcard : ((Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))).image f).card *
      (H + 1) ^ s.card < (H + 1) ^ Fintype.card ι) :
    ∃ x y : ι → ℤ, (∀ i, |x i - y i| ≤ (H : ℤ)) ∧
      f x = f y ∧ (fun i ↦ (x i : ℚ) - (y i : ℚ)) ∉ V := by
  classical
  let T := Finset.Icc (0 : ι → ℤ) (fun _ ↦ (H : ℤ))
  by_contra! h
  have hfib (b : A) : (T.filter (fun x ↦ f x = b)).card ≤ (H + 1) ^ s.card := by
    -- Use the same coordinate projection argument, but only on box points.
    let U := Finset.Icc (0 : s → ℤ) (fun _ ↦ (H : ℤ))
    have hc : (T.filter (fun x ↦ f x = b)).card ≤ U.card := by
      apply Finset.card_le_card_of_injOn (fun x : ι → ℤ ↦ fun i : s ↦ x i)
      · intro x hx
        have hbox := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_Icc.mpr ⟨fun i ↦ hbox.1 i, fun i ↦ hbox.2 i⟩
      · intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hxb := Finset.mem_Icc.mp hx'.1
        have hyb := Finset.mem_Icc.mp hy'.1
        have hd : ∀ i, |x i - y i| ≤ (H : ℤ) := by
          intro i
          have hl : (0 : ℤ) ≤ x i := hxb.1 i
          have hu : x i ≤ (H : ℤ) := hxb.2 i
          have hl' : (0 : ℤ) ≤ y i := hyb.1 i
          have hu' : y i ≤ (H : ℤ) := hyb.2 i
          exact abs_le.mpr ⟨by omega, by omega⟩
        have he := hinj _ (h x y hd (hx'.2.trans hy'.2.symm))
          (fun i hi ↦ by rw [show x i = y i from congrFun hxy ⟨i, hi⟩, sub_self])
        funext i
        have hh : (x i : ℚ) - (y i : ℚ) = 0 := congrFun he i
        exact_mod_cast sub_eq_zero.mp hh
    exact hc.trans_eq (by simp [U, Pi.card_Icc])
  have hcount := Finset.card_le_mul_card_image (f := f) T ((H + 1) ^ s.card)
    (fun b _ ↦ hfib b)
  have hT : T.card = (H + 1) ^ Fintype.card ι := by simp [T, Pi.card_Icc]
  rw [hT, mul_comm] at hcount
  exact hcard.not_ge hcount

end ExponentialGraph
