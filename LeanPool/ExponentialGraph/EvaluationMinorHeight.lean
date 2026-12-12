/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.EmbeddingMinor
public import LeanPool.ExponentialGraph.IntegralProjectiveHeight
public import LeanPool.ExponentialGraph.HeightConjugation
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
import Mathlib.Tactic.TypeStar

/-! # Height of an integer presentation of monomial evaluations -/

public section
namespace ExponentialGraph
open Matrix NumberField IntermediateField Finset

/-- A monomial with coordinate exponents bounded by `a` has this local bound. -/
theorem local_monomial_bound {K J : Type*} [Field K] [Fintype J]
    (v : AbsoluteValue K ℝ) (z : J → K) (e : J → ℕ) (a : ℕ) (he : ∀ j, e j ≤ a) :
    v (∏ j, z j ^ e j) ≤ ∏ j, max (v (z j)) 1 ^ a := by
  simp only [v.map_prod, v.map_pow]
  apply Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (v.nonneg (z j)) _)
  intro j _
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (he j))

/-- The absolute value of a maximal integer minor is controlled by the
coordinate heights, with a factorial archimedean factor. -/
theorem log_maximal_eval_minor_le {K I J V : Type*} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype V] [Nonempty (I → J)]
    (z : V → K) (e : J → V → ℕ) (a : ℕ) (he : ∀ j v, e j v ≤ a)
    (b : I → K) (hb : LinearIndependent ℚ b)
    (A : Matrix I J ℤ) (hA : Function.Surjective A.mulVec)
    (hu : ∀ j, (∏ v, z v ^ e j v) = ∑ i, (A i j : ℚ) • b i)
    (p₀ : I → J) (hp₀ : (A.submatrix id p₀).det ≠ 0)
    (hmax : ∀ p : I → J, (A.submatrix id p).det.natAbs ≤ (A.submatrix id p₀).det.natAbs) :
    Real.log ((A.submatrix id p₀).det.natAbs : ℝ) ≤
      Real.log ((Fintype.card I).factorial : ℝ) + (Fintype.card I : ℝ) * a *
        (∑ v, Height.logHeight₁ (z v)) / (Module.finrank ℚ K : ℝ) := by
  classical
  let L := normalClosure ℚ K ℂ
  let : NumberField L := {}
  obtain ⟨τ, hτ⟩ := exists_embedding_minor b hb
  let Y : I × V → L := fun q ↦ τ q.1 (z q.2)
  let U : Matrix I J L := Matrix.of fun i j ↦ ∏ v, Y (i, v) ^ e j v
  let D : Matrix I I L := Matrix.of fun i j ↦ τ i (b j)
  let A' : Matrix I J L := A.map (Int.castRingHom L)
  have hUA : U = D * A' := by
    apply Matrix.ext
    intro i j
    have h := congrArg (τ i) (hu j)
    simp only [map_prod, map_pow, map_sum] at h
    change (∏ v, τ i (z v) ^ e j v) = ∑ l, τ i (b l) * (A l j : L)
    rw [h]
    apply Finset.sum_congr rfl
    intro l _
    rw [Int.cast_smul_eq_zsmul ℚ, map_zsmul, ← Int.cast_smul_eq_zsmul L, smul_eq_mul, mul_comm]
  let X : (I → J) → L := fun p ↦ (U.submatrix id p).det
  let Z : (I → J) → L := fun p ↦ ((A.submatrix id p).det : L)
  have hXZ : X = D.det • Z := by
    funext p
    have hmat : U.submatrix id p = D * (A.submatrix id p).map (Int.castRingHom L) := by
      rw [hUA]
      rfl
    change (U.submatrix id p).det = D.det * ((A.submatrix id p).det : L)
    rw [hmat, Matrix.det_mul]
    exact congrArg (D.det * ·) (RingHom.map_det (Int.castRingHom L) (A.submatrix id p)).symm
  have hX : X ≠ 0 := by
    refine Function.ne_iff.mpr ⟨p₀, ?_⟩
    rw [hXZ]
    change D.det * ((A.submatrix id p₀).det : L) ≠ 0
    exact mul_ne_zero hτ (by exact_mod_cast hp₀)
  have harch (v : InfinitePlace L) (p : I → J) :
      v (X p) ≤ ((Fintype.card I).factorial : ℝ) * ∏ q : I × V, max (v (Y q)) 1 ^ a := by
    rw [Fintype.prod_prod_type]
    exact abv_det_le_rowBounds v.val (U.submatrix id p) (fun i ↦ ∏ k, max (v (Y (i, k))) 1 ^ a)
      (fun i ↦ by positivity) (fun i j ↦ local_monomial_bound v.val (fun k ↦ Y (i, k)) (e
        (p j)) a (he (p j)))
  have hfin (v : FinitePlace L) (p : I → J) :
      v (X p) ≤ ∏ q : I × V, max (v (Y q)) 1 ^ a := by
    rw [Fintype.prod_prod_type]
    exact nonarch_det_le_rowBounds v.val (FinitePlace.add_le v) (U.submatrix id p)
      (fun i ↦ ∏ k, max (v (Y (i, k))) 1 ^ a) (fun i ↦ by positivity)
      (fun i j ↦ local_monomial_bound v.val (fun k ↦ Y (i, k)) (e (p j)) a (he (p j)))
  have H := mulHeight_le_of_local X hX Y a ((Fintype.card I).factorial : ℝ) (by positivity) harch
    hfin
  rw [hXZ, Height.mulHeight_smul_eq_mulHeight _ hτ,
    mulHeight_integral_minors (K := L) A hA p₀ hp₀ hmax] at H
  let h : ℝ := ((A.submatrix id p₀).det.natAbs : ℝ)
  let f : ℝ := ((Fintype.card I).factorial : ℝ)
  have hh : 0 < h := by
    change (0 : ℝ) < ((A.submatrix id p₀).det.natAbs : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (by simpa using hp₀ : (A.submatrix id p₀).det.natAbs ≠ 0)
  have hf : 0 < f := by positivity
  have hp : 0 < ∏ q : I × V, Height.mulHeight₁ (Y q) ^ a := Finset.prod_pos fun q _ ↦ pow_pos
    (Height.mulHeight₁_pos _) _
  have hdL : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 <
    Module.finrank ℚ L)
  have hdK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos : 0 <
    Module.finrank ℚ K)
  have Hlog := Real.log_le_log (pow_pos hh (Module.finrank ℚ L)) H
  change Real.log (h ^ Module.finrank ℚ L) ≤
    Real.log (f ^ Module.finrank ℚ L * ∏ q : I × V, Height.mulHeight₁ (Y q) ^ a) at Hlog
  rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hf.ne') hp.ne', Real.log_pow,
    Real.log_prod (fun q _ ↦ pow_ne_zero _ (Height.mulHeight₁_ne_zero (Y q)))] at Hlog
  simp_rw [Real.log_pow, ← Height.logHeight₁_eq_log_mulHeight₁] at Hlog
  have hY (q : I × V) : Height.logHeight₁ (Y q) =
      (Module.finrank ℚ L : ℝ) * (Height.logHeight₁ (z q.2) / (Module.finrank ℚ K : ℝ)) := by
    have hL := absLogHeight_algHom L.val (Y q)
    have hK := absLogHeight_algHom (L.val.comp (τ q.1)) (z q.2)
    change absLogHeight₁ (L.val (Y q)) = _ at hK
    rw [hL] at hK
    exact (div_eq_iff hdL.ne').mp hK |>.trans (mul_comm _ _)
  simp_rw [hY, Fintype.sum_prod_type] at Hlog
  have hs : (∑ i : I, ∑ v : V, (a : ℝ) * ((Module.finrank ℚ L : ℝ) *
      (Height.logHeight₁ (z v) / (Module.finrank ℚ K : ℝ)))) = (Module.finrank ℚ L : ℝ) *
      ((Fintype.card I : ℝ) * a * (∑ v, Height.logHeight₁ (z v)) / (Module.finrank ℚ K : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  rw [hs, ← mul_add] at Hlog
  exact (mul_le_mul_iff_right₀ hdL).mp Hlog

end ExponentialGraph
