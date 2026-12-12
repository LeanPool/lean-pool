/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.LatticeIndex
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Counting points in an inverse image lattice -/

public section
namespace ExponentialGraph
open Matrix Finset

/-- Let `A` be a nonsingular integer matrix and `M` its rational extension.
A finite set of integer vectors whose images under `M⁻¹` are in `[-H,H]^r`
has cardinality at most `|det A| (2H+1)^r`. A vector is identified by its
coset modulo the integer image of `A` and the floors of its rational
coordinates in this basis. -/
theorem card_lattice_box_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) (H : ℕ)
    (s : Finset (ι → ℤ))
    (hs : ∀ v ∈ s, ∀ j, |((A.map (Int.castRingHom ℚ))⁻¹.mulVec (fun i ↦ (v i : ℚ))) j| ≤ (H : ℚ)) :
    s.card ≤ A.det.natAbs * (2 * H + 1) ^ Fintype.card ι := by
  classical
  let M : Matrix ι ι ℚ := A.map (Int.castRingHom ℚ)
  let G := (LinearMap.range A.toLin').toAddSubgroup
  let t := Finset.Icc (fun _ : ι ↦ -(H : ℤ)) (fun _ ↦ (H : ℤ))
  let c := fun v : ι → ℤ ↦ M⁻¹.mulVec (fun i ↦ (v i : ℚ))
  have hidx : G.index = A.det.natAbs := index_mulVec_range A hA
  have hCard : Nat.card ((ι → ℤ) ⧸ G) = A.det.natAbs := hidx
  have : Finite ((ι → ℤ) ⧸ G) := Nat.finite_of_card_ne_zero (hCard.trans_ne (by simpa using hA))
  let : Fintype ((ι → ℤ) ⧸ G) := Fintype.ofFinite _
  have hM : M.det ≠ 0 := by
    rw [show M.det = (A.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) A).symm]
    exact_mod_cast hA
  have hlin (w : ι → ℤ) (i : ι) : M.mulVec (fun j ↦ (w j : ℚ)) i = (A.mulVec w i : ℚ) := by
    simp [M, Matrix.mulVec, dotProduct]
  let f : (ι → ℤ) → ((ι → ℤ) ⧸ G) × (ι → ℤ) :=
    fun v ↦ (QuotientAddGroup.mk v, fun i ↦ ⌊c v i⌋)
  have hc : s.card ≤ ((Finset.univ : Finset ((ι → ℤ) ⧸ G)).product t).card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · intro j
        change -(H : ℤ) ≤ ⌊c v j⌋
        apply Int.le_floor.mpr
        exact_mod_cast (abs_le.mp (hs v hv j)).1
      · intro j
        change ⌊c v j⌋ ≤ (H : ℤ)
        exact Int.floor_le_floor ((abs_le.mp (hs v hv j)).2) |>.trans_eq (by simp)
    · intro x _ y _ hxy
      have hq : (QuotientAddGroup.mk x : (ι → ℤ) ⧸ G) = QuotientAddGroup.mk y := congrArg
        Prod.fst hxy
      have hfloor (i : ι) : ⌊c x i⌋ = ⌊c y i⌋ := congrFun (congrArg Prod.snd hxy) i
      have hmem : x - y ∈ G := QuotientAddGroup.eq_iff_sub_mem.mp hq
      obtain ⟨w, hw⟩ := hmem
      have hcxy : c x - c y = fun i ↦ (w i : ℚ) := by
        unfold c
        rw [← mulVec_sub]
        have hw' : (fun i ↦ (x i : ℚ)) - (fun i ↦ (y i : ℚ)) = M.mulVec (fun i ↦ (w i : ℚ)) := by
          funext i
          rw [hlin]
          have hi := congrFun hw i
          change A.mulVec w i = x i - y i at hi
          change (x i : ℚ) - (y i : ℚ) = _
          exact_mod_cast hi.symm
        rw [hw', mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), one_mulVec]
      have hw₀ : w = 0 := by
        funext i
        have hi : c x i - c y i = (w i : ℚ) := congrFun hcxy i
        have he : c x i = c y i + (w i : ℚ) := by linarith only [hi]
        have hflo := hfloor i
        rw [he, Int.floor_add_intCast] at hflo
        change w i = 0
        omega
      rw [hw₀, map_zero] at hw
      exact sub_eq_zero.mp hw.symm
  have ht : t.card = (2 * H + 1) ^ Fintype.card ι := by
    have hI : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
      have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
      omega
    simp [t, Pi.card_Icc, hI]
  have hc' : Fintype.card ((ι → ℤ) ⧸ G) = A.det.natAbs :=
    (Nat.card_eq_fintype_card (α := (ι → ℤ) ⧸ G)).symm.trans hCard
  calc
    s.card ≤ ((Finset.univ : Finset ((ι → ℤ) ⧸ G)) ×ˢ t).card := hc
    _ = _ := by rw [Finset.card_product, Finset.card_univ, hc', ht]

end ExponentialGraph
