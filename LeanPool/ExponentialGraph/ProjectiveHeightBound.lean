/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.HeightFinite
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # A local-to-global estimate for projective height -/

public section
namespace ExponentialGraph
open NumberField Finset

private theorem finite_max_support {K : Type*} [Field K] [NumberField K] (x : K) :
    (fun v : FinitePlace K ↦ max (v x) 1).HasFiniteMulSupport := by
  by_cases hx : x = 0
  · simp [hx, Function.HasFiniteMulSupport]
  · apply (FinitePlace.hasFiniteMulSupport hx).subset
    intro v hv
    change max (v x) 1 ≠ 1 at hv
    intro h
    change v x = 1 at h
    exact hv (by rw [h, max_self])

private theorem finite_iSup_support {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    {x : ι → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  let : Nonempty ι := ⟨i₀⟩
  let S : Set ι := {i | x i ≠ 0}
  have hS : S.Finite := Set.toFinite _
  refine (hS.biUnion (fun i hi ↦ FinitePlace.hasFiniteMulSupport hi)).subset ?_
  intro v hv
  by_contra hn
  have h (i : ι) (hi : x i ≠ 0) : v (x i) = 1 := by
    by_contra hc
    exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, hc⟩)
  apply hv
  apply le_antisymm
  · apply ciSup_le
    intro i
    by_cases hi : x i = 0
    · simp [hi]
    · rw [h i hi]
  · exact Finite.le_ciSup_of_le i₀ ((h i₀ hi₀).ge)

/-- A local bound by a product of powers of coordinate heights globalizes.
The constant `C` occurs only at the archimedean places. -/
theorem mulHeight_le_of_local {K ι J : Type*} [Field K] [NumberField K] [Finite ι]
    [Fintype J] [Nonempty ι] (x : ι → K) (hx : x ≠ 0) (z : J → K) (a : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hArch : ∀ (v : InfinitePlace K) i, v (x i) ≤ C * ∏ j, max (v (z j)) 1 ^ a)
    (hFin : ∀ (v : FinitePlace K) i, v (x i) ≤ ∏ j, max (v (z j)) 1 ^ a) :
    Height.mulHeight x ≤ C ^ Module.finrank ℚ K * ∏ j, Height.mulHeight₁ (z j) ^ a := by
  classical
  let A := fun v : InfinitePlace K ↦ (⨆ i, v (x i)) ^ v.mult
  let B := fun v : FinitePlace K ↦ ⨆ i, v (x i)
  let G := fun v : FinitePlace K ↦ ∏ j, max (v (z j)) 1 ^ a
  have hs (j : J) : (fun v : FinitePlace K ↦ max (v (z j)) 1 ^ a).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.pow (finite_max_support (z j)) a
  have hG : G.HasFiniteMulSupport := Function.HasFiniteMulSupport.prod hs univ
  have hArch' : (∏ v, A v) ≤
      C ^ Module.finrank ℚ K * ∏ j : J, (∏ v : InfinitePlace K, max (v (z j)) 1 ^ v.mult) ^ a := by
    calc
      _ ≤ ∏ v : InfinitePlace K, (C * ∏ j, max (v (z j)) 1 ^ a) ^ v.mult := by
        apply Finset.prod_le_prod₀
        · intro v _
          exact pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _
        · intro v _
          exact pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass v _) (ciSup_le (hArch v)) _
      _ = _ := by
        simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq (K := K)]
        congr 1
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro j _
        apply Finset.prod_congr rfl
        intro v _
        rw [← pow_mul, ← pow_mul, Nat.mul_comm a v.mult]
  have hFin' : (∏ᶠ v, B v) ≤ ∏ j : J, (∏ᶠ v : FinitePlace K, max (v (z j)) 1) ^ a := by
    calc
      _ ≤ ∏ᶠ v, G v := finprod_le_finprod₀ (finite_iSup_support hx)
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _) hG (fun v ↦ ciSup_le (hFin v))
      _ = _ := by
        unfold G
        calc
          _ = ∏ j : J, ∏ᶠ v : FinitePlace K, max (v (z j)) 1 ^ a :=
            finprod_prod_comm univ (fun (v : FinitePlace K) (j : J) ↦ max (v (z j)) 1 ^ a)
              (fun j _ ↦ hs j)
          _ = _ := Finset.prod_congr rfl fun j _ ↦ (finprod_pow (finite_max_support (z j)) a).symm
  rw [NumberField.mulHeight_eq hx]
  change (∏ v, A v) * (∏ᶠ v, B v) ≤ _
  calc
    _ ≤ _ := mul_le_mul hArch' hFin' (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v
      _) (by positivity)
    _ = _ := by
      simp only [NumberField.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib, mul_assoc]

end ExponentialGraph
