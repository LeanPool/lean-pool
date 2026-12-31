/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.StoppingDomainPath
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.ConditioningTests
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Suffix conditioning at deterministic times and on finite stopping partitions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓟[" T "]" => C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)
local notation "𝓤" => C(Set.Icc (0 : ℝ) 1, ℝ)
local notation "𝓦" => C(ℝ≥0, ℝ)

/-- Observing the moving suffix is linear time parametrization of the
ordinary suffix. Source: KM-OUTLINE-INT, §2, conditioning in Rise. -/
theorem movingSuffix_eq_timeChange {T A : ℝ≥0} (hA : A < T) (c : Iic A) (p : 𝓟[T]) :
    movingSuffix hA c p = bridgeTimeChange (show (c.val : ℝ) < T from c.property.trans_lt hA)
      (bridgeSuffix (c := c.val) p) := by
  ext u
  rfl

/-- The moving kernel agrees with the deterministic conditional suffix
kernel on each fixed time fiber. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem movingSuffixKernel_fixed (W : ProbabilityMeasure 𝓦) {T A : ℝ≥0}
    (hA : A < T) (y : ℝ) (c : Iic A) (p : 𝓟[T]) :
    movingSuffixKernel W hA y (c, p) =
      unitSuffixKernel W (c.property.trans_lt hA) y (prefixPath (c.property.trans hA.le) p) := by
  exact (unitSuffixKernel_apply W (T := T) (c := c.val) (c.property.trans_lt hA) y
    (prefixPath (T := T) (a := c.val) (c.property.trans hA.le) p)).symm

/-- The deterministic suffix conditioning identity remains valid after
restriction to any event observed by the split time.
Source: KM-OUTLINE-INT, §2, conditioning at grid values in Rise. -/
theorem map_movingSuffix_restrict (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ) (c : Iic A)
    (E : Set 𝓟[T]) (hE : MeasurableSet[bridgePathFiltration T c.val] E) :
    ((brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E).map (movingSuffix hA c) =
      ((movingSuffixKernel W hA y).comap (fun p => (c, p))
        (measurable_const.prodMk measurable_id)) ∘ₘ
          (brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E := by
  rw [bridgePathFiltration_eq_comap_prefix (c.property.trans hA.le)] at hE
  obtain ⟨D, hD, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have hc : c.val < T := c.property.trans_lt hA
  have hi := map_restrict_of_hasCondDistrib
    (brownianBridgeLaw hT x y W : Measure 𝓟[T]) (prefixPath hc.le)
    (fun p => bridgeTimeChange (show (c.val : ℝ) < T from hc) (bridgeSuffix p))
    (measurable_prefixPath hc.le)
    ((continuous_bridgeTimeChange _).measurable.comp measurable_bridgeSuffix)
    (unitSuffixKernel W hc y) (hasCondDistrib_unitSuffix_brownianBridgeLaw W hW hT hc x y) D hD
  have hfun : movingSuffix hA c =
      (fun p => bridgeTimeChange (show (c.val : ℝ) < T from hc) (bridgeSuffix p)) := by
    funext p
    exact movingSuffix_eq_timeChange hA c p
  have hκ : (movingSuffixKernel W hA y).comap (fun p => (c, p))
      (measurable_const.prodMk measurable_id) =
      (unitSuffixKernel W hc y).comap (prefixPath hc.le) (measurable_prefixPath hc.le) := by
    apply Kernel.ext
    intro p
    exact movingSuffixKernel_fixed W hA y c p
  rw [hfun, hκ]
  exact hi

/-- Sum deterministic suffix conditioning over the finite stopping fibers.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem map_stoppingSuffix_restrict_of_finite_range (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T A : ℝ≥0} (hT : (0 : ℝ) < T) (hA : A < T) (x y : ℝ)
    (τ : 𝓟[T] → ℝ≥0)
    (hτ : IsStoppingTime (bridgePathFiltration T) (fun p => (τ p : WithTop ℝ≥0)))
    (hcap : ∀ p, τ p ≤ A) (hfinite : (range τ).Finite)
    (E : Set 𝓟[T]) (hE : MeasurableSet[hτ.measurableSpace] E) :
    ((brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E).map
        (fun p => movingSuffix hA (boundedStopTime τ hcap p) p) =
      stoppingSuffixKernel W hA y τ hτ hcap ∘ₘ
        (brownianBridgeLaw hT x y W : Measure 𝓟[T]).restrict E := by
  classical
  let μ : Measure 𝓟[T] := brownianBridgeLaw hT x y W
  let : Countable (range τ) := hfinite.countable.to_subtype
  let S : range τ → Set 𝓟[T] := fun r => E ∩ {p | τ p = r.val}
  have hcount : (range (fun p => (τ p : WithTop ℝ≥0))).Countable := by
    change (range ((fun r : ℝ≥0 => (r : WithTop ℝ≥0)) ∘ τ)).Countable
    rw [range_comp]
    exact hfinite.countable.image _
  have hS_past (r : range τ) : MeasurableSet[bridgePathFiltration T r.val] (S r) := by
    have ha := hτ.measurableSet_eq_of_countable_range' hcount r.val
    have hi := (hτ.measurableSet_inter_eq_iff E r.val).mp (hE.inter ha)
    simpa only [WithTop.coe_inj] using hi
  have hS (r : range τ) : MeasurableSet (S r) :=
    (bridgePathFiltration T).le r.val _ (hS_past r)
  have hdis : Pairwise (fun r s => Disjoint (S r) (S s)) := by
    intro r s hrs
    exact (pairwiseDisjoint_fiber τ (range τ) r.property s.property
      (Subtype.coe_ne_coe.mpr hrs)).mono inter_subset_right inter_subset_right
  have hcover : (⋃ r, S r) = E := by
    change (⋃ r : range τ, E ∩ τ ⁻¹' {r.val}) = E
    rw [← inter_iUnion, ← biUnion_eq_iUnion (range τ) (fun r _ => τ ⁻¹' {r}),
      biUnion_range_preimage_singleton, inter_univ]
  have hsplit : μ.restrict E = Measure.sum (fun r : range τ => μ.restrict (S r)) := by
    rw [← hcover]
    exact Measure.restrict_iUnion hdis hS
  have hrA (r : range τ) : r.val ≤ A := by
    obtain ⟨p, hp⟩ := r.property
    exact hp ▸ hcap p
  have heq (r : range τ) :
      (fun p => movingSuffix hA (boundedStopTime τ hcap p) p) =ᵐ[μ.restrict (S r)]
        movingSuffix hA ⟨r.val, hrA r⟩ := by
    apply ae_restrict_of_forall_mem (hS r)
    intro p hp
    have ht : boundedStopTime τ hcap p = ⟨r.val, hrA r⟩ := Subtype.ext hp.2
    exact congrArg (fun t : Iic A => movingSuffix hA t p) ht
  have hatom (r : range τ) :
      (μ.restrict (S r)).map (fun p => movingSuffix hA (boundedStopTime τ hcap p) p) =
        stoppingSuffixKernel W hA y τ hτ hcap ∘ₘ μ.restrict (S r) := by
    rw [Measure.map_congr (heq r)]
    have hd := map_movingSuffix_restrict W hW hT hA x y ⟨r.val, hrA r⟩ (S r) (hS_past r)
    apply hd.trans
    apply Measure.comp_congr
    apply ae_restrict_of_forall_mem (hS r)
    intro p hp
    change movingSuffixKernel W hA y (⟨r.val, hrA r⟩, p) =
      movingSuffixKernel W hA y (boundedStopTime τ hcap p, p)
    exact congrArg (fun t : Iic A => movingSuffixKernel W hA y (t, p))
      (show boundedStopTime τ hcap p = ⟨r.val, hrA r⟩ from Subtype.ext hp.2).symm
  rw [hsplit, Measure.map_sum (measurable_stoppingSuffix hA τ hτ hcap).aemeasurable]
  apply Measure.ext
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_sum_measure]
  apply tsum_congr
  intro r
  rw [hatom r, Measure.bind_apply hB (Kernel.aemeasurable _)]

end PathLaws.BrownianBridgeGibbs
