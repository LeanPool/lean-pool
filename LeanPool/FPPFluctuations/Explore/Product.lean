/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
import LeanPool.FPPFluctuations.Explore.Defs
import Mathlib.MeasureTheory.Integral.Indicator

/-! Product laws under coordinate projections, predictable swaps, and coordinate stabilization. -/

@[expose] public section

namespace FPPFluctuations.Explore

open MeasureTheory Set Filter
open scoped Topology Function

variable {I J Ξ : Type*} [MeasurableSpace Ξ]

/-- Restricting an i.i.d. array along an injection preserves the i.i.d. law. -/
theorem measurePreserving_array_project (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun (x : I → Ξ) j => x (e j))
      (Measure.infinitePi fun _ : I => ν) (Measure.infinitePi fun _ : J => ν) := by
  let E := Equiv.ofInjective e he
  let r : (I → Ξ) → Set.range e → Ξ := (Set.range e).domRestrict
  let p : (Set.range e → Ξ) → J → Ξ := Equiv.piCongrLeft (fun _ : J => Ξ) E.symm
  have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hp_apply (y : Set.range e → Ξ) (j : J) : p y j = y (E j) := by
    calc
      p y j = p y (E.symm (E j)) := congrArg (p y) (E.symm_apply_apply j).symm
      _ = y (E j) := Equiv.piCongrLeft_apply_apply (fun _ : J => Ξ) E.symm y (E j)
  have hp : Measurable p := by
    apply measurable_pi_iff.mpr
    intro j
    simp_rw [hp_apply]
    exact measurable_pi_apply (E j)
  have heq : p ∘ r = fun (x : I → Ξ) j => x (e j) := by
    funext x j
    exact hp_apply (r x) j
  rw [← heq]
  refine ⟨hp.comp hr, ?_⟩
  rw [← Measure.map_map hp hr]
  change ((Measure.infinitePi (fun _ : I => ν)).map (Set.range e).domRestrict).map p = _
  rw [Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : J => ν) E.symm

/-- Exchange two coordinates of an array. -/
noncomputable def swapArray (a b : I) (x : I → Ξ) : I → Ξ :=
  fun i => x (@Equiv.swap I (Classical.decEq I) a b i)

omit [MeasurableSpace Ξ] in
theorem swapArray_apply_left (a b : I) (x : I → Ξ) : swapArray a b x a = x b :=
  congrArg x (@Equiv.swap_apply_left I (Classical.decEq I) a b)

omit [MeasurableSpace Ξ] in
theorem swapArray_apply_right (a b : I) (x : I → Ξ) : swapArray a b x b = x a :=
  congrArg x (@Equiv.swap_apply_right I (Classical.decEq I) a b)

omit [MeasurableSpace Ξ] in
theorem swapArray_apply_of_ne {a b i : I} (x : I → Ξ) (ha : i ≠ a) (hb : i ≠ b) :
    swapArray a b x i = x i :=
  congrArg x (@Equiv.swap_apply_of_ne_of_ne I (Classical.decEq I) a b i ha hb)

theorem measurePreserving_array_adaptive_swap [Countable I]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (c : (I → Ξ) → I × I)
    (hc : ∀ p, MeasurableSet {x | c x = p})
    (hfix : ∀ x, c (swapArray (c x).1 (c x).2 x) = c x) :
    MeasurePreserving (fun x => swapArray (c x).1 (c x).2 x)
      (Measure.infinitePi fun _ : I => ν) (Measure.infinitePi fun _ : I => ν) := by
  classical
  let μ := Measure.infinitePi fun _ : I => ν
  let T (p : I × I) := swapArray (Ξ := Ξ) p.1 p.2
  let E (p : I × I) := {x | c x = p}
  have hT (p : I × I) : MeasurePreserving (T p) μ μ :=
    measurePreserving_array_project ν (Equiv.swap p.1 p.2) (Equiv.swap p.1 p.2).injective
  have hinv (p : I × I) (x : I → Ξ) : T p (T p x) = x := by
    funext i
    exact congrArg x ((Equiv.swap p.1 p.2).left_inv i)
  have hE (p : I × I) (x : I → Ξ) : T p x ∈ E p ↔ x ∈ E p := by
    have forward : ∀ y, y ∈ E p → T p y ∈ E p := by
      intro y hy
      change c y = p at hy
      change c (T p y) = p
      simpa only [hy] using hfix y
    exact ⟨fun h => hinv p x ▸ forward (T p x) h, forward x⟩
  have hm : Measurable (fun x => T (c x) x) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_countable_choice c (fun p x => T p x i) hc
      (fun p => (measurable_pi_apply i).comp (hT p).measurable)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have patch : ∀ (f : (I × I) → Set (I → Ξ)), Pairwise (Disjoint on fun p => E p ∩ f p) := by
    intro _f p q hpq
    refine Set.disjoint_left.mpr fun x hx hy => hpq ?_
    exact hx.1.symm.trans hy.1
  have hpre : (fun x => T (c x) x) ⁻¹' s = ⋃ p, E p ∩ (T p) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨c x, rfl, h⟩, fun ⟨p, hp, h⟩ => (show c x = p from hp) ▸ h⟩
  have hcover : s = ⋃ p, E p ∩ s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨c x, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hpre, measure_iUnion (patch _) (fun p => (hc p).inter ((hT p).measurable hs))]
  conv_rhs => rw [hcover, measure_iUnion (patch _) (fun p => (hc p).inter hs)]
  congr 1
  funext p
  have hpre' : E p ∩ (T p) ⁻¹' s = (T p) ⁻¹' (E p ∩ s) := by
    ext x
    exact and_congr_left' (hE p x).symm
  rw [hpre', ← Measure.map_apply (hT p).measurable ((hc p).inter hs), (hT p).map_eq]

/-- Coordinatewise eventual stabilization of i.i.d. arrays preserves their law. -/
theorem measurePreserving_array_of_stabilizes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (f : ℕ → Ω → I → Ξ) (g : Ω → I → Ξ)
    (hf : ∀ n, MeasurePreserving (f n) μ (Measure.infinitePi fun _ : I => ν))
    (h : ∀ x i, ∀ᶠ n in atTop, f n x i = g x i) :
    MeasurePreserving g μ (Measure.infinitePi fun _ : I => ν) := by
  have hg : Measurable g := by
    apply measurable_pi_iff.mpr
    intro i s hs
    exact measurableSet_of_tendsto_indicator atTop
      (fun n => ((measurable_pi_apply i).comp (hf n).measurable) hs)
      (fun x => (h x i).mono fun n hn => by
        change f n x i ∈ s ↔ g x i ∈ s
        rw [hn])
  refine ⟨hg, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hst : MeasurableSet (Set.pi (s : Set I) t) := .pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply hg hst, ← Measure.infinitePi_pi (fun _ : I => ν) (fun i _ => ht i)]
  have he (x : Ω) : ∀ᶠ n in atTop, f n x ∈ Set.pi (s : Set I) t ↔
      g x ∈ Set.pi (s : Set I) t := by
    refine (s.eventually_all.mpr fun i _ => h x i).mono fun n hn => ?_
    exact forall_congr' fun i => forall_congr' fun hi => by rw [hn i hi]
  have htend := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ
    (A := g ⁻¹' Set.pi (s : Set I) t) (fun n => (hf n).measurable hst) he
  have hconst (n : ℕ) : μ (f n ⁻¹' Set.pi (s : Set I) t) =
      (Measure.infinitePi fun _ : I => ν) (Set.pi (s : Set I) t) := by
    rw [← Measure.map_apply (hf n).measurable hst, (hf n).map_eq]
  simp_rw [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

end FPPFluctuations.Explore
