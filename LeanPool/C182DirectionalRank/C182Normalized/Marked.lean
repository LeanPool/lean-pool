/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Strict
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Marked -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace C182TriadOp

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- The actual coordinate projection in L² of a measure space. -/
def indicatorL2 (G : Set Y) (mG : MeasurableSet G) : H2 μ →L[ℂ] H2 μ := by
  let mem (v : H2 μ) := (Lp.memLp v).indicator mG.nullMeasurableSet
  refine LinearMap.mkContinuous
    { toFun := fun v => (mem v).toLp (G.indicator v)
      map_add' := ?_
      map_smul' := ?_ } 1 ?_
  · intro v w
    apply Lp.ext
    filter_upwards [(mem (v+w)).coeFn_toLp,(mem v).coeFn_toLp,(mem w).coeFn_toLp,
      Lp.coeFn_add v w,
      Lp.coeFn_add ((mem v).toLp (G.indicator v)) ((mem w).toLp (G.indicator w))]
      with y a b c hz hs
    simp only [a,hs,Pi.add_apply,b,c]
    by_cases h : y ∈ G
    · simp only [Set.indicator_of_mem h, hz, Pi.add_apply]
    · simp [h]
  · intro a v
    apply Lp.ext
    filter_upwards [(mem (a • v)).coeFn_toLp,(mem v).coeFn_toLp,Lp.coeFn_smul a v,
      Lp.coeFn_smul a ((mem v).toLp (G.indicator v))] with y b c hv ht
    change ((mem (a • v)).toLp (G.indicator (a • v))) y =
      (a • (mem v).toLp (G.indicator v)) y
    rw [b,ht,Pi.smul_apply,c]
    by_cases h : y ∈ G
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,hv]
      rfl
    · simp [h]
  · intro v
    change ‖(mem v).toLp (G.indicator v)‖ ≤ 1 * ‖v‖
    rw [one_mul,Lp.norm_toLp,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top
    exact eLpNorm_mono (mem v).aestronglyMeasurable (fun y => by
      by_cases h : y ∈ G <;> simp [h])

theorem indicatorL2_rep (G : Set Y) (mG : MeasurableSet G) (v : H2 μ) :
    ⇑(indicatorL2 G mG v) =ᵐ[μ] G.indicator v :=
  MemLp.coeFn_toLp ((Lp.memLp v).indicator mG.nullMeasurableSet)

theorem indicatorL2_selfAdjoint (G : Set Y) (mG : MeasurableSet G) :
    IsSelfAdjoint (indicatorL2 (μ:=μ) G mG) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro v w
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorL2_rep G mG v,indicatorL2_rep G mG w] with y a b
  change ⟪(indicatorL2 G mG v) y, w y⟫_ℂ = ⟪v y, (indicatorL2 G mG w) y⟫_ℂ
  rw [a,b]
  by_cases h : y ∈ G <;> simp [h]

variable {ι Z : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Z] {m : Measure (ι × Z)}

/-- Marked pocket i, using the existing tag coordinate, not spin orthogonality. -/
def markProj (i : ι) : H2 m →L[ℂ] H2 m :=
  indicatorL2 (Prod.fst ⁻¹' {i}) (measurable_fst (measurableSet_singleton i))

theorem markProj_rep [DecidableEq ι] (i : ι) (f : H2 m) :
    ∀ᵐ p ∂m, markProj i f p = if p.1 = i then f p else 0 := by
  classical
  filter_upwards [indicatorL2_rep (Prod.fst ⁻¹' {i})
    (measurable_fst (measurableSet_singleton i)) f] with p h
  change (indicatorL2 (Prod.fst ⁻¹' {i})
    (measurable_fst (measurableSet_singleton i)) f) p = _
  rw [h]
  by_cases e : p.1 = i <;> simp [e]

theorem markProj_selfAdjoint (i : ι) : IsSelfAdjoint (markProj (m:=m) i) :=
  indicatorL2_selfAdjoint _ _

theorem markProj_mul (i j : ι) [DecidableEq ι] :
    markProj (m:=m) i * markProj j = if i = j then markProj i else 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [markProj_rep i (markProj j f), markProj_rep j f,markProj_rep i f,
    Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=m)] with p a b c h0
  change (markProj i (markProj j f)) p = _
  rw [a,b]
  by_cases hi : i = j
  · subst j
    rw [ite_eq_left rfl,c]
    split <;> rfl
  · rw [ite_eq_right hi]
    change _ = (0 : H2 m) p
    rw [h0]
    by_cases h : p.1 = i
    · have hz : p.1 ≠ j := by simpa only [h] using hi
      rw [ite_eq_left h,ite_eq_right hz]
      rfl
    · simp [h]

theorem sum_markProj [Fintype ι] : (∑ i : ι, markProj (m:=m) i) = 1 := by
  classical
  ext f : 1
  apply Lp.ext
  have rep : ∀ᵐ p ∂m, ∀ i : ι, markProj i f p = if p.1 = i then f p else 0 :=
    ae_all_iff.2 (fun i => markProj_rep i f)
  rw [sum_apply]
  filter_upwards [rep,Lp.coeFn_finsetSum (s:=Finset.univ) (f:=fun i : ι => markProj i f)]
    with p h hs
  rw [hs]
  simp only [Finset.sum_apply]
  simp [h]

end C182TriadOp
