/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSixReflectionOperator
public import LeanPool.C173.C173NativeCoordinateRectangle
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Equation (B6): the six reflected jets glue across the quartic zero face -/
@[expose] public section
noncomputable section

open Filter Set Finset
open scoped BigOperators ContDiff Topology

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Artificial Hilbert-valued extension (B6), retaining the original
map on the physical half. All six source evaluations on the negative
slab are at nonnegative quartic parameters. -/
def nativeGraphSixReflection (f : NativeGraphParams → F) (x : NativeGraphParams) : F :=
  if 0 ≤ x.2.2 then f x else ∑ j : Fin 6,
    nativeGraphReflectionWeight j • f (nativeGraphQuarticScale (nativeGraphReflectionScale j) x)

/-- The assembled operator field of (B6), with the exact reflected
linear map applied in every derivative slot. -/
def nativeGraphSixReflectionSeries
    (p : NativeGraphParams → FormalMultilinearSeries ℝ NativeGraphParams F)
    (x : NativeGraphParams) : FormalMultilinearSeries ℝ NativeGraphParams F :=
  if 0 ≤ x.2.2 then p x else fun n ↦ ∑ j : Fin 6, nativeGraphReflectionWeight j •
    (p (nativeGraphQuarticScale (nativeGraphReflectionScale j) x) n).compContinuousLinearMap
      (fun _ ↦ nativeGraphQuarticScale (nativeGraphReflectionScale j))

private theorem nativeTaylor_closed_union {s t : Set NativeGraphParams}
    (hs : IsClosed s) (ht : IsClosed t) {f : NativeGraphParams → F}
    {p : NativeGraphParams → FormalMultilinearSeries ℝ NativeGraphParams F}
    (h₁ : HasFTaylorSeriesUpToOn 5 f p s) (h₂ : HasFTaylorSeriesUpToOn 5 f p t) :
    HasFTaylorSeriesUpToOn 5 f p (s ∪ t) := by
  refine ⟨fun x hx ↦ hx.elim (h₁.zero_eq x) (h₂.zero_eq x), ?_, ?_⟩
  · intro n hn x _
    apply HasFDerivWithinAt.union
    · by_cases h : x ∈ s
      · exact h₁.fderivWithin n hn x h
      · have hbot : 𝓝[s] x = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hs.closure_eq])
        rw [hasFDerivWithinAt_iff_isLittleO, hbot, Asymptotics.isLittleO_iff]
        simp
    · by_cases h : x ∈ t
      · exact h₂.fderivWithin n hn x h
      · have hbot : 𝓝[t] x = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [ht.closure_eq])
        rw [hasFDerivWithinAt_iff_isLittleO, hbot, Asymptotics.isLittleO_iff]
        simp
  · intro n hn
    exact (h₁.cont n hn).union_of_isClosed (h₂.cont n hn) hs ht

private theorem nativeTaylor_finset_sum {I : Type*} {s : Set NativeGraphParams}
    (f : I → NativeGraphParams → F)
    (p : I → NativeGraphParams → FormalMultilinearSeries ℝ NativeGraphParams F)
    (hf : ∀ i, HasFTaylorSeriesUpToOn 5 (f i) (p i) s) (u : Finset I) :
    HasFTaylorSeriesUpToOn 5 (∑ i ∈ u, f i) (∑ i ∈ u, p i) s := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      simp [ContinuousMultilinearMap.curry0_apply]
    · intro n _ x _
      have h0 : ((0 : NativeGraphParams [×(n + 1)]→L[ℝ] F)).curryLeft = 0 := by
        exact (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (n + 1) ↦ NativeGraphParams) F).map_zero
      change HasFDerivWithinAt (fun _ : NativeGraphParams ↦ (0 : NativeGraphParams [×n]→L[ℝ] F))
        ((0 : NativeGraphParams [×(n + 1)]→L[ℝ] F)).curryLeft s x
      rw [h0]
      exact hasFDerivWithinAt_const _ x s
    · intro n _
      exact continuousOn_const
  | insert i u hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

private theorem isClosed_nativeGraphRectangle (lo hi : NativeGraphParams) :
    IsClosed (nativeGraphRectangle lo hi) :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

/-- The literal artificial extension glues to a joint fifth-order
Fréchet Taylor family on the two-sided rectangle. The source of every
reflected value is in the physical rectangle. -/
theorem nativeGraphSixReflection_hasFTaylorSeries (alo ahi klo khi U : ℝ)
    {f : NativeGraphParams → F}
    {p : NativeGraphParams → FormalMultilinearSeries ℝ NativeGraphParams F}
    (hf : HasFTaylorSeriesUpToOn 5 f p (nativeGraphRectangle (alo, klo, 0) (ahi, khi, U))) :
    HasFTaylorSeriesUpToOn 5 (nativeGraphSixReflection f) (nativeGraphSixReflectionSeries p)
      (nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, U)) := by
  classical
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let t := nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, 0)
  let L (j : Fin 6) := nativeGraphQuarticScale (nativeGraphReflectionScale j)
  let e := nativeGraphReflectionWeight
  let g (j : Fin 6) (x : NativeGraphParams) := e j • f (L j x)
  let q (j : Fin 6) (x : NativeGraphParams) : FormalMultilinearSeries ℝ NativeGraphParams F :=
    fun n ↦ e j • (p (L j x) n).compContinuousLinearMap (fun _ ↦ L j)
  have hL (j : Fin 6) : MapsTo (L j) t s := by
    intro x hx
    have hxu : x.2.2 ∈ Icc (-U/6) (0 : ℝ) := hx.2.2
    have hle : (j.val : ℝ) + 1 ≤ 6 := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hc : (0 : ℝ) ≤ (j.val : ℝ) + 1 := by positivity
    change L j x ∈ s
    rw [show L j x = (x.1, x.2.1, -((j.val : ℝ) + 1) * x.2.2) by
      exact nativeGraphQuarticScale_apply _ _]
    refine ⟨hx.1, hx.2.1, ?_⟩
    have hv : 0 ≤ -x.2.2 := neg_nonneg.mpr hxu.2
    change 0 ≤ -((j.val : ℝ) + 1) * x.2.2 ∧ -((j.val : ℝ) + 1) * x.2.2 ≤ U
    rw [neg_mul, ← mul_neg]
    exact ⟨mul_nonneg hc hv,
      (mul_le_mul_of_nonneg_right hle hv).trans (by linarith [hxu.1])⟩
  have hj (j : Fin 6) : HasFTaylorSeriesUpToOn 5 (g j) (q j) t := by
    have h := ((hf.compContinuousLinearMap (L j)).mono (hL j)).continuousLinearMap_comp
      (ContinuousLinearMap.lsmul ℝ ℝ (e j) : F →L[ℝ] F)
    convert h using 1
    rfl
  have ht := nativeTaylor_finset_sum g q hj Finset.univ
  have hR : HasFTaylorSeriesUpToOn 5 (nativeGraphSixReflection f)
      (nativeGraphSixReflectionSeries p) s := by
    apply (hf.congr (fun x hx ↦ ite_eq_left hx.2.2.1)).congr_series
    intro n _ x hx
    have hpos : 0 ≤ x.2.2 := hx.2.2.1
    have hh : nativeGraphSixReflectionSeries p x = p x := ite_eq_left hpos
    exact congrArg (fun S : FormalMultilinearSeries ℝ NativeGraphParams F ↦ S n) hh.symm
  have hLt : HasFTaylorSeriesUpToOn 5 (nativeGraphSixReflection f)
      (nativeGraphSixReflectionSeries p) t := by
    have hz (x : NativeGraphParams) (hx : x.2.2 = 0) (j : Fin 6) : L j x = x := by
      rcases x with ⟨a, k, u⟩
      change u = 0 at hx
      subst u
      change nativeGraphQuarticScale (nativeGraphReflectionScale j) (a, k, 0) = _
      rw [nativeGraphQuarticScale_apply, mul_zero]
    have he : (∑ j : Fin 6, e j) = 1 := by
      simpa only [pow_zero, mul_one] using (nativeGraphReflection_moments (r := 0) (by decide))
    apply (ht.congr ?_).congr_series
    · intro n hn x hx
      have hn' : n ≤ 5 := by exact_mod_cast hn
      have hu : x.2.2 ≤ 0 := hx.2.2.2
      by_cases h : 0 ≤ x.2.2
      · have h0 : x.2.2 = 0 := le_antisymm hu h
        have heq : nativeGraphSixReflectionSeries p x = p x := ite_eq_left h
        change (∑ j : Fin 6, q j x n) = nativeGraphSixReflectionSeries p x n
        have hmatch : (∑ j : Fin 6, q j x n) = p x n := by
          simp only [q, hz x h0]
          exact nativeGraphReflection_operator hn' (p x n)
        exact hmatch.trans (congrArg (fun S : FormalMultilinearSeries ℝ NativeGraphParams F
          ↦ S n) heq.symm)
      · change (∑ j : Fin 6, q j x n) = nativeGraphSixReflectionSeries p x n
        have heq : nativeGraphSixReflectionSeries p x = (fun m ↦ ∑ j : Fin 6, q j x m) :=
          ite_eq_right h
        exact congrArg (fun S : FormalMultilinearSeries ℝ NativeGraphParams F ↦ S n) heq.symm
    · intro x hx
      have hu : x.2.2 ≤ 0 := hx.2.2.2
      unfold nativeGraphSixReflection
      by_cases h : 0 ≤ x.2.2
      · have h0 : x.2.2 = 0 := le_antisymm hu h
        rw [ite_eq_left h]
        change f x = ∑ j : Fin 6, e j • f (L j x)
        simp only [hz x h0, ← sum_smul, he, one_smul]
      · rw [ite_eq_right h]
        rfl
  have hUnion : s ∪ t = nativeGraphRectangle (alo, klo, -U/6) (ahi, khi, U) := by
    ext x
    have hsx : x ∈ s ↔ x.1 ∈ Icc alo ahi ∧ x.2.1 ∈ Icc klo khi ∧ x.2.2 ∈ Icc 0 U := Iff.rfl
    have htx : x ∈ t ↔ x.1 ∈ Icc alo ahi ∧ x.2.1 ∈ Icc klo khi ∧ x.2.2 ∈ Icc (-U/6) 0 := Iff.rfl
    rw [mem_union, hsx, htx]
    change (_ ∨ _) ↔ x.1 ∈ Icc alo ahi ∧ x.2.1 ∈ Icc klo khi ∧ x.2.2 ∈ Icc (-U/6) U
    constructor
    · rintro (⟨ha, hk, hlo, hhi⟩ | ⟨ha, hk, hlo, hhi⟩)
      · exact ⟨ha, hk, by linarith, hhi⟩
      · exact ⟨ha, hk, hlo, by linarith⟩
    · rintro ⟨ha, hk, hlo, hhi⟩
      rcases le_total 0 x.2.2 with h | h
      · exact Or.inl ⟨ha, hk, h, hhi⟩
      · exact Or.inr ⟨ha, hk, hlo, h⟩
  rw [← hUnion]
  exact nativeTaylor_closed_union (isClosed_nativeGraphRectangle _ _)
    (isClosed_nativeGraphRectangle _ _) hR hLt

end C173.Call47
