/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.SupProfiles
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles
import LeanPool.KPZDirectedLandscape.Identification.Independence.TouchingSlices
import LeanPool.KPZDirectedLandscape.Identification.Transport.OrthantLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Two columns into the same endpoint have the same joint law (for DZ Lemma 3.10)

For `s < t < 1` and an endpoint `y`, the columns `C_s = K(·, s; y, 1)` and `C_t = K(·, t; y, 1)`
of a pre-landscape have the joint law of the directed landscape's
(`tailStep_map_columnPair_eq`). By metric composition `C_s = K_{s,t} ◇ C_t`, where the slab
`K_{s,t}` and the column `C_t` (a function of the touching slab `K_{t,1}`) are independent. Given
`C_t = g`, the law of `K_{s,t} ◇ g` is that of `L_{s,t} ◇ g` (DZ (25), `map_bwdSup_open_eq`), and
`C_t` has the law of `L`'s column; Fubini over the product law of `(C_t, K_{s,t})` gives the
joint distribution functions, which determine the law of the pair.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport

/-- A closed condition on a continuous function that holds on the rationals holds everywhere. -/
theorem tailStep_forall_of_rat {φ : ℝ → ℝ} (hφ : Continuous φ) {c : ℝ}
    (h : ∀ q : ℚ, φ q ≤ c) (w : ℝ) : φ w ≤ c := by
  have hcl : closure (range ((↑) : ℚ → ℝ)) ⊆ {w | φ w ≤ c} :=
    (isClosed_le hφ continuous_const).closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact h q)
  exact hcl (by rw [Rat.denseRange_cast.closure_range]; trivial)

/-- The points `(z, s; y, 1)` (`false`) and `(z, t; y, 1)` (`true`). -/
@[expose] def tailStepColPoint {s t : ℝ} (hs : s < 1) (ht : t < 1) (y : ℝ) :
    C(Bool × ℝ, R4up) where
  toFun p := ⟨(p.2, if p.1 then t else s, y, 1), by cases p.1 <;> simp [hs, ht]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_snd.prodMk (Continuous.prodMk ?_ continuous_const)
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b then t else s)).comp
      continuous_fst

/-- The condition defining the cdf event, read through the slab `S = K_{s,t}` and the column
`g = C_t`: at a `true` point `g(z) ≤ c`; at a `false` point `S(z, q) + g(q) ≤ c` for all rational
`q`. -/
@[expose] def tailStepColCond (pt : Bool × ℝ) (c : ℝ) (p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ)) : Prop :=
  if pt.1 then p.1 pt.2 ≤ c else ∀ q : ℚ, p.2 (pt.2, q) + p.1 q ≤ c

theorem measurableSet_tailStepColCond {m : ℕ} (pts : Fin m → Bool × ℝ) (b : Fin m → ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | ∀ i, tailStepColCond (pts i) (b i) p} := by
  have e : {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | ∀ i, tailStepColCond (pts i) (b i) p} =
      ⋂ i, {p | tailStepColCond (pts i) (b i) p} := by ext; simp
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  unfold tailStepColCond
  cases (pts i).1
  · simp only [Bool.false_eq_true, ↓reduceIte, ofPred_forall]
    refine MeasurableSet.iInter fun q => measurableSet_le ?_ measurable_const
    exact ((continuous_eval_const _).measurable.comp measurable_snd).add
      ((continuous_eval_const _).measurable.comp measurable_fst)
  · simp only [↓reduceIte]
    exact measurableSet_le ((continuous_eval_const _).measurable.comp measurable_fst)
      measurable_const

/-- The cdf event of the column pair, read through `(C_t, K_{s,t})`, almost surely. -/
theorem tailStep_colEvent_ae {ρ : FieldLaw} (hρ : metricComposition ρ) {s t : ℝ} (hst : s < t)
    (ht : t < 1) (y : ℝ) {m : ℕ} (pts : Fin m → Bool × ℝ) (b : Fin m → ℝ) :
    {K : Field | ∀ i, K.comp (tailStepColPoint (hst.trans ht) ht y) (pts i) ≤ b i} =ᵐ[(ρ : Measure
      Field)]
      (fun K => (fieldColumn t 1 ht y K, fieldSlab s t hst K)) ⁻¹'
        {p | ∀ i, tailStepColCond (pts i) (b i) p} := by
  filter_upwards [hρ] with K hK
  change (∀ i : Fin m, K.comp (tailStepColPoint (hst.trans ht) ht y) (pts i) ≤ b i) ↔
    ∀ i : Fin m, tailStepColCond (pts i) (b i) (fieldColumn t 1 ht y K, fieldSlab s t hst K)
  refine forall_congr' fun i => ?_
  obtain ⟨bo, z⟩ := pts i
  cases bo
  · simp only [tailStepColCond, Bool.false_eq_true, ↓reduceIte]
    have hlub := hK s t 1 z y hst ht
    change fieldAt K s 1 _ z y ≤ b i ↔ ∀ q : ℚ, fieldAt K s t hst z q + fieldAt K t 1 ht q y ≤ b i
    rw [isLUB_le_iff hlub, mem_upperBounds, forall_mem_range]
    have hc : Continuous fun w => fieldAt K s t hst z w + fieldAt K t 1 ht w y :=
      (fieldRow s t hst z K).continuous.add (fieldColumn t 1 ht y K).continuous
    exact ⟨fun h q => h q, fun h w => tailStep_forall_of_rat hc h w⟩
  · simp only [tailStepColCond, ↓reduceIte]
    rfl

/-- The slice of the cdf event at a fixed column `g` is an event of the backward profile
`K_{s,t} ◇ g`. -/
theorem tailStep_colSlice_eq {s t : ℝ} (hst : s < t) {m : ℕ} (pts : Fin m → Bool × ℝ)
    (b : Fin m → ℝ) (g : C(ℝ, ℝ)) :
    fieldSlab s t hst ⁻¹' (Prod.mk g ⁻¹' {p | ∀ i, tailStepColCond (pts i) (b i) p}) =
      (fun K i => bwdSup univ g s t hst K (pts i).2) ⁻¹'
        {v : Fin m → EReal | ∀ i, if (pts i).1 then g (pts i).2 ≤ b i else v i ≤ (b i : EReal)}
          := by
  ext K
  simp only [mem_preimage, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  obtain ⟨bo, z⟩ := pts i
  cases bo
  · simp only [tailStepColCond, Bool.false_eq_true, ↓reduceIte, bwdSup_le_coe_iff, mem_univ,
      true_implies, fieldSlab_apply]
    have hc : Continuous fun w => fieldAt K s t hst z w + g w :=
      (fieldRow s t hst z K).continuous.add g.continuous
    exact ⟨fun h w => tailStep_forall_of_rat hc h w, fun h q => h q⟩
  · simp only [tailStepColCond, ↓reduceIte]

theorem measurable_tailStep_bwdVec {s t : ℝ} (hst : s < t) (g : C(ℝ, ℝ)) {m : ℕ}
    (x : Fin m → ℝ) : Measurable fun K i => bwdSup univ g s t hst K (x i) := by
  refine Measurable.of_eval fun i => ?_
  have e : (fun K => bwdSup univ g s t hst K (x i)) =
      fun K => bwdSup (univ ∩ range ((↑) : ℚ → ℝ)) g s t hst K (x i) :=
    funext fun K => bwdSup_eq_rat isOpen_univ g.continuous.continuousOn s t hst K (x i)
  rw [e]
  exact measurable_bwdSup (countable_inter_range_ratCast _) g s t hst (x i)

/-- **The cdf of the column pair agrees.** -/
theorem tailStep_colCdf_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (ht : t < 1) (y : ℝ) {m : ℕ} (pts : Fin m → Bool × ℝ) (b : Fin m → ℝ) :
    (μ : Measure Field) {K : Field | ∀ i, K.comp (tailStepColPoint (hst.trans ht) ht y) (pts i)
      ≤ b i} =
      (ν : Measure Field) {K | ∀ i, K.comp (tailStepColPoint (hst.trans ht) ht y) (pts i) ≤ b i}
        := by
  set A := {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | ∀ i, tailStepColCond (pts i) (b i) p}
  have hA := measurableSet_tailStepColCond pts b
  set Φ : Field → C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) := fun K => (fieldColumn t 1 ht y K, fieldSlab s t hst K)
  have hΦ : Measurable Φ := (measurable_fieldColumn t 1 ht y).prodMk (measurable_fieldSlab s t hst)
  have hindep (ρ : FieldLaw) (hρ : IsDLLaw ρ) :
      IndepFun (fieldColumn t 1 ht y) (fieldSlab s t hst) (ρ : Measure Field) := by
    have hst' : ∀ i, ![s, t] i < ![t, 1] i := Fin.forall_fin_two.mpr ⟨hst, ht⟩
    have hdisj : Pairwise fun i j => Disjoint (Ioo (![s, t] i) (![t, 1] i))
        (Ioo (![s, t] j) (![t, 1] j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ioo_disjoint_Ioo]
    have h := (Independence.isDLLaw_iIndepFun_slice_of_disjoint_Ioo hρ 2 _ _ hst' hdisj).indepFun
      (show (1 : Fin 2) ≠ 0 by decide)
    have hcol : Measurable fun S : C(ℝ × ℝ, ℝ) => S.comp ⟨fun z : ℝ => (z, y), by fun_prop⟩ :=
      (ContinuousMap.continuous_precomp _).measurable
    exact h.comp hcol measurable_id
  have key (ρ : FieldLaw) (hρ : IsDLLaw ρ) :
      (ρ : Measure Field) {K | ∀ i, K.comp (tailStepColPoint (hst.trans ht) ht y) (pts i) ≤ b i} =
        ∫⁻ g, (ρ : Measure Field).map (fun K i => bwdSup univ g s t hst K (pts i).2)
          {v : Fin m → EReal | ∀ i, if (pts i).1 then g (pts i).2 ≤ b i else v i ≤ (b i : EReal)}
          ∂((ρ : Measure Field).map (fieldColumn t 1 ht y)) := by
    rw [measure_congr (tailStep_colEvent_ae hρ.2.1 hst ht y pts b), ← Measure.map_apply hΦ hA,
      (indepFun_iff_map_prod_eq_prod_map_map (measurable_fieldColumn t 1 ht y).aemeasurable
        (measurable_fieldSlab s t hst).aemeasurable).mp (hindep ρ hρ), Measure.prod_apply hA]
    refine lintegral_congr fun g => ?_
    have hT : MeasurableSet {v : Fin m → EReal |
        ∀ i, if (pts i).1 then g (pts i).2 ≤ b i else v i ≤ (b i : EReal)} := by
      have e : {v : Fin m → EReal |
          ∀ i, if (pts i).1 then g (pts i).2 ≤ b i else v i ≤ (b i : EReal)} =
          ⋂ i, {v | if (pts i).1 then g (pts i).2 ≤ b i else v i ≤ (b i : EReal)} := by
        ext; simp
      rw [e]
      refine MeasurableSet.iInter fun i => ?_
      cases (pts i).1
      · simpa using measurableSet_le (measurable_pi_apply i) measurable_const
      · by_cases hg : g (pts i).2 ≤ b i <;> simp [hg]
    rw [Measure.map_apply (measurable_fieldSlab s t hst) (measurable_prodMk_left hA),
      tailStep_colSlice_eq hst pts b g,
      Measure.map_apply (measurable_tailStep_bwdVec hst g fun i => (pts i).2) hT]
  rw [key μ hμ, key ν hν, map_fieldColumn_eq hμ hν ht y]
  refine lintegral_congr fun g => ?_
  rw [map_bwdSup_open_eq hμ hν hst isOpen_univ g.continuous.continuousOn fun i => (pts i).2]

/-- **The two columns `K(·, s; y, 1)` and `K(·, t; y, 1)` have the same joint law** under two
`IsDLLaw` laws. -/
theorem tailStep_map_columnPair_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (ht : t < 1) (y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldColumn s 1 (hst.trans ht) y K, fieldColumn t 1 ht y K))
      =
      (ν : Measure Field).map
        (fun K => (fieldColumn s 1 (hst.trans ht) y K, fieldColumn t 1 ht y K)) := by
  set ι := tailStepColPoint (hst.trans ht) ht y
  set F : Field → C(Bool × ℝ, ℝ) := fun K => K.comp ι
  have hF : Measurable F := (ContinuousMap.continuous_precomp ι).measurable
  set π : C(Bool × ℝ, ℝ) → C(ℝ, ℝ) × C(ℝ, ℝ) := fun f =>
    (f.comp ⟨fun z => (false, z), by fun_prop⟩, f.comp ⟨fun z => (true, z), by fun_prop⟩)
  have hπ : Measurable π :=
    ((ContinuousMap.continuous_precomp _).prodMk (ContinuousMap.continuous_precomp _)).measurable
  have hpair : (fun K => (fieldColumn s 1 (hst.trans ht) y K, fieldColumn t 1 ht y K)) = π ∘ F := by
    funext K
    rfl
  have hlaw : μ.map F = ν.map F := by
    refine fieldLaw_eq_of_cdf_eq_on_dense (D := univ) dense_univ fun m a b => ?_
    have hset : MeasurableSet {f : C(Bool × ℝ, ℝ) | ∀ i, f (a i) ≤ b i} := by
      have e : {f : C(Bool × ℝ, ℝ) | ∀ i, f (a i) ≤ b i} = ⋂ i, {f | f (a i) ≤ b i} := by
        ext; simp
      rw [e]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le (continuous_eval_const _).measurable measurable_const
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [map_measureReal_apply hF hset, map_measureReal_apply hF hset, measureReal_def,
      measureReal_def]
    exact congrArg ENNReal.toReal (tailStep_colCdf_eq hμ hν hst ht y (fun i => (a i : Bool × ℝ)) b)
  have hlaw' := congrArg ProbabilityMeasure.toMeasure hlaw
  simp only [ProbabilityMeasure.toMeasure_map] at hlaw'
  rw [hpair, ← Measure.map_map hπ hF, ← Measure.map_map hπ hF, hlaw']

end KPZIdentification.DZ

end
