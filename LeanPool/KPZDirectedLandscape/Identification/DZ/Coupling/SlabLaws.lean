/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.SheetGood

import LeanPool.KPZDirectedLandscape.Identification.Independence.TouchingSlices

/-!
# Joint laws of the outer data and the middle slab

In the independent triple `(R, L, M)` of Dauvergne–Zhang (arXiv:2412.13032, (23)) the outer data
`((R, L_{0,s}), M_{t,1})` is independent of `M_{s,t}` and of `L_{s,t}` (touching slabs of one
field are independent). Hence, for a function `F` of the outer data, the outer data together with
`F ◇ M_{s,t}` has the law of the outer data together with `F ◇ L_{s,t}` (DZ (25),
`map_supE_prod_eq`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZIdentification.Transport

/-- Two touching slabs of a pre-landscape are independent. -/
theorem map_slab_pair {μ : FieldLaw} (hμ : IsDLLaw μ) {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    (μ : Measure Field).map (fun K => (fieldSlab s r hsr K, fieldSlab r t hrt K)) =
      ((μ : Measure Field).map (fieldSlab s r hsr)).prod
        ((μ : Measure Field).map (fieldSlab r t hrt)) := by
  have hst : ∀ i, ![s, r] i < ![r, t] i := Fin.forall_fin_two.mpr ⟨hsr, hrt⟩
  have hdisj : Pairwise fun i j => Disjoint (Ioo (![s, r] i) (![r, t] i))
      (Ioo (![s, r] j) (![r, t] j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ioo_disjoint_Ioo]
  have h : IndepFun (fieldSlab s r hsr) (fieldSlab r t hrt) (μ : Measure Field) :=
    (Independence.isDLLaw_iIndepFun_slice_of_disjoint_Ioo hμ 2 _ _ hst hdisj).indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_fieldSlab s r hsr).aemeasurable
    (measurable_fieldSlab r t hrt).aemeasurable).mp h

section Rearrange

variable {A B C A' B₁ B₂ : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace A'] [MeasurableSpace B₁] [MeasurableSpace B₂]
  {ρ : Measure A} {β : Measure B} {μ : Measure C} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure β] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ρ] in
/-- Rearrangement when the last readout belongs to the third factor. -/
theorem map_rearrange_third {f : B → A'} {g : C → B₁} {h : C → B₂} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h)
    (hind : μ.map (fun c => (g c, h c)) = (μ.map g).prod (μ.map h)) :
    (ρ.prod (β.prod μ)).map (fun ω => (((ω.1, f ω.2.1), g ω.2.2), h ω.2.2)) =
      ((ρ.prod (β.map f)).prod (μ.map g)).prod (μ.map h) := by
  have hgh : Measurable fun c => (g c, h c) := hg.prodMk hh
  have m1 : MeasurePreserving (Prod.map id (Prod.map f fun c => (g c, h c)))
      (ρ.prod (β.prod μ)) (ρ.prod ((β.map f).prod ((μ.map g).prod (μ.map h)))) := by
    refine ⟨measurable_id.prodMap (hf.prodMap hgh), ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id (hf.prodMap hgh), Measure.map_id,
      ← Measure.map_prod_map _ _ hf hgh, hind]
  have m2 := (measurePreserving_prodAssoc ρ (β.map f) ((μ.map g).prod (μ.map h))).symm
  have m3 := (measurePreserving_prodAssoc (ρ.prod (β.map f)) (μ.map g) (μ.map h)).symm
  exact (m3.comp (m2.comp m1)).map_eq

/-- Rearrangement when the last readout belongs to the second factor. -/
theorem map_rearrange_second {f : B → A'} {g : C → B₁} {h : B → B₂} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h)
    (hind : β.map (fun b => (f b, h b)) = (β.map f).prod (β.map h)) :
    (ρ.prod (β.prod μ)).map (fun ω => (((ω.1, f ω.2.1), g ω.2.2), h ω.2.1)) =
      ((ρ.prod (β.map f)).prod (μ.map g)).prod (β.map h) := by
  have hfh : Measurable fun b => (f b, h b) := hf.prodMk hh
  have m1 : MeasurePreserving (Prod.map (fun b => (f b, h b)) g) (β.prod μ)
      (((β.map f).prod (β.map h)).prod (μ.map g)) := by
    refine ⟨hfh.prodMap hg, ?_⟩
    rw [← Measure.map_prod_map _ _ hfh hg, hind]
  have m2 := measurePreserving_prodAssoc (β.map f) (β.map h) (μ.map g)
  have m3 : MeasurePreserving (Prod.map id Prod.swap) ((β.map f).prod ((β.map h).prod (μ.map g)))
      ((β.map f).prod ((μ.map g).prod (β.map h))) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have m4 := (MeasurePreserving.id ρ).prod (m3.comp (m2.comp m1))
  have m5 := (measurePreserving_prodAssoc ρ (β.map f) ((μ.map g).prod (β.map h))).symm
  have m6 := (measurePreserving_prodAssoc (ρ.prod (β.map f)) (μ.map g) (β.map h)).symm
  exact (m6.comp (m5.comp m4)).map_eq

/-- A bound on the sections over `G` bounds the product measure up to the measure of `Gᶜ`; `G`
need not be measurable. -/
theorem prod_le_compl_add {E : Set (A × B)} (hE : MeasurableSet E) {G : Set A} {p : ℝ≥0∞}
    (h : ∀ x ∈ G, β (Prod.mk x ⁻¹' E) ≤ p) : ρ.prod β E ≤ ρ Gᶜ + p := by
  set N := toMeasurable ρ Gᶜ
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  rw [Measure.prod_apply hE]
  calc ∫⁻ x, β (Prod.mk x ⁻¹' E) ∂ρ ≤ ∫⁻ x, (N.indicator 1 x + p) ∂ρ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ N
        · rw [indicator_of_mem hx, Pi.one_apply]
          exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hx, zero_add]
          exact h x (by_contra fun hG => hx (subset_toMeasurable _ _ hG))
    _ = ρ Gᶜ + p := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hN,
          measure_toMeasurable, lintegral_const, measure_univ, mul_one]

end Rearrange

/-- **DZ (25), jointly with the outer data.** For a measurable `F` of the outer data `x`, the law of
`(x, F(x) ◇ K_{s,t})` does not depend on which `IsDLLaw` law the independent slab has. -/
theorem map_supE_prod_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ} (hst : s < t)
    {X : Type*} [MeasurableSpace X] {ξ : Measure X} [IsProbabilityMeasure ξ] {F : X → C(ℝ, ℝ)}
    (hF : Measurable F) :
    (ξ.prod ((μ : Measure Field).map (fieldSlab s t hst))).map
        (fun p => (p.1, fun q : ℚ => supE (F p.1) p.2 q)) =
      (ξ.prod ((ν : Measure Field).map (fieldSlab s t hst))).map
        (fun p => (p.1, fun q : ℚ => supE (F p.1) p.2 q)) := by
  have hG : Measurable fun p : X × C(ℝ × ℝ, ℝ) => (p.1, fun q : ℚ => supE (F p.1) p.2 q) :=
    measurable_fst.prodMk (Measurable.of_eval fun q => (measurable_supE (q : ℝ)).comp
      ((hF.comp measurable_fst).prodMk measurable_snd))
  ext T hT
  rw [Measure.map_apply hG hT, Measure.map_apply hG hT, Measure.prod_apply (hG hT),
    Measure.prod_apply (hG hT)]
  refine lintegral_congr fun x => ?_
  have hv : Measurable fun K : Field => fun q : ℚ => supE (F x) (fieldSlab s t hst K) q :=
    Measurable.of_eval fun q => (measurable_supE (q : ℝ)).comp
      (measurable_const.prodMk (measurable_fieldSlab s t hst))
  have key := congrArg (fun m : Measure (ℚ → EReal) => m (Prod.mk x ⁻¹' T))
    (map_supE_eq hμ hν hst (F x))
  simp only [Measure.map_apply hv (measurable_prodMk_left hT)] at key
  rw [Measure.map_apply (measurable_fieldSlab s t hst) (measurable_prodMk_left (hG hT)),
    Measure.map_apply (measurable_fieldSlab s t hst) (measurable_prodMk_left (hG hT))]
  exact key

end KPZIdentification.DZ.Coupling

end
