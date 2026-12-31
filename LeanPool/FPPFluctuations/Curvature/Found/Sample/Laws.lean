/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi

/-! Marginal and joint laws of the response fields, and symmetries of the sample law. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem found_measurePreserving_select {ι κ : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] {f : κ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun x i => x (f i)) (Measure.infinitePi ν)
      (Measure.infinitePi fun i => ν (f i)) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (f i)),
    Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- Selecting two disjoint families of coordinates gives a product law. -/
private theorem found_measurePreserving_select_pair {ι κ κ₂ : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] {f : κ → ι} {g : κ₂ → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    MeasurePreserving (fun x => (fun i => x (f i), fun j => x (g j))) (Measure.infinitePi ν)
      ((Measure.infinitePi fun i => ν (f i)).prod (Measure.infinitePi fun j => ν (g j))) := by
  classical
  let p := fun i => i ∈ Set.range f
  let f' (i : κ) : Subtype p := ⟨f i, ⟨i, rfl⟩⟩
  let g' (j : κ₂) : {i // ¬ p i} := ⟨g j, fun ⟨i, hi⟩ => hfg i j hi⟩
  exact ((found_measurePreserving_select (fun i : Subtype p => ν i)
      (f := f') (fun _ _ h => hf (congrArg Subtype.val h))).prod
    (found_measurePreserving_select (fun i : {i // ¬ p i} => ν i)
      (f := g') (fun _ _ h => hg (congrArg Subtype.val h)))).comp
      (measurePreserving_piEquivPiSubtypeProd_infinitePi ν p)

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

private theorem found_measurePreserving_field (k : WeightKind) :
    MeasurePreserving (fun (ω : RSample) (e : Edge 1) => ω (k, e)) (sampleLaw F)
      (Measure.infinitePi fun _ : Edge 1 => coordLaw F k) :=
  found_measurePreserving_select (fun c : RCoord => coordLaw F c.1)
    (fun _ _ h => congrArg Prod.snd h)

theorem measurePreserving_primaryField {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) : MeasurePreserving primaryField (sampleLaw F) P := by
  rw [Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  exact found_measurePreserving_field F .primary

theorem measurePreserving_auxField {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) : MeasurePreserving auxField (sampleLaw F) P := by
  rw [Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  exact found_measurePreserving_field F .auxiliary

theorem measurePreserving_secondaryField (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    MeasurePreserving secondaryField (sampleLaw F) secondaryFieldLaw :=
  found_measurePreserving_field F .secondary

theorem measurePreserving_fields {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) :
    MeasurePreserving (fun ω => (primaryField ω, secondaryField ω, auxField ω)) (sampleLaw F)
      (P.prod (secondaryFieldLaw.prod P)) := by
  rw [Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  let p (c : RCoord) := c.1 = WeightKind.primary
  let f (e : Edge 1) : Subtype p := ⟨(.primary, e), rfl⟩
  let g (e : Edge 1) : {c // ¬ p c} := ⟨(.secondary, e), by intro he; cases he⟩
  let h (e : Edge 1) : {c // ¬ p c} := ⟨(.auxiliary, e), by intro he; cases he⟩
  exact ((found_measurePreserving_select (fun c : Subtype p => coordLaw F c.val.1)
      (f := f) (fun _ _ he => congrArg (fun c : Subtype p => c.val.2) he)).prod
    (found_measurePreserving_select_pair (fun c : {c // ¬ p c} => coordLaw F c.val.1)
      (f := g) (g := h)
      (fun _ _ he => congrArg (fun c : {c // ¬ p c} => c.val.2) he)
      (fun _ _ he => congrArg (fun c : {c // ¬ p c} => c.val.2) he)
      (fun _ _ he => WeightKind.noConfusion (congrArg (fun c : {c // ¬ p c} => c.val.1) he)))).comp
    (measurePreserving_piEquivPiSubtypeProd_infinitePi (fun c : RCoord => coordLaw F c.1) p)

theorem isIIDWeights_map_primaryField :
    IsIIDWeights ((sampleLaw F).map primaryField) F := by
  have hp : MeasurePreserving primaryField (sampleLaw F)
      (Measure.infinitePi fun _ : Edge 1 => F) := found_measurePreserving_field F .primary
  rw [hp.map_eq]
  exact Infra.FPP.isIIDWeights_infinitePi F

theorem measurePreserving_sampleOf :
    MeasurePreserving (fun x : PairSample => (sampleOf false x, sampleOf true x)) (pairLaw F)
      ((sampleLaw F).prod (sampleLaw F)) :=
  found_measurePreserving_select_pair (fun c : Bool × RCoord => coordLaw F c.2.1)
    (f := fun c => (false, c)) (g := fun c => (true, c))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)
    (fun _ _ h => Bool.noConfusion (congrArg Prod.fst h))

theorem measurePreserving_sample_comp_perm (σ : Equiv.Perm RCoord) (hσ : ∀ c, (σ c).1 = c.1) :
    MeasurePreserving (fun ω : RSample => fun c => ω (σ c)) (sampleLaw F) (sampleLaw F) :=
  measurePreserving_comp_perm (fun c : RCoord => coordLaw F c.1) σ
    (fun c => congrArg (coordLaw F) (hσ c))

theorem measurePreserving_pair_comp_perm (σ : Equiv.Perm (Bool × RCoord))
    (hσ : ∀ c, (σ c).2.1 = c.2.1) :
    MeasurePreserving (fun x : PairSample => fun c => x (σ c)) (pairLaw F) (pairLaw F) :=
  measurePreserving_comp_perm (fun c : Bool × RCoord => coordLaw F c.2.1) σ
    (fun c => congrArg (coordLaw F) (hσ c))

theorem primaryField_comp_coordShift (a : Vertex 1) (ω : RSample) :
    primaryField (fun c => ω (coordShift a c)) =
      CurvatureVariance.Infra.FPP.translate a (primaryField ω) := by
  rfl

theorem measurePreserving_coordShift (F : Measure ℝ≥0) [IsProbabilityMeasure F] (a : Vertex 1) :
    MeasurePreserving (fun ω : RSample => fun c => ω (coordShift a c)) (sampleLaw F)
      (sampleLaw F) :=
  measurePreserving_sample_comp_perm F (coordShift a) (fun _ => rfl)

theorem secondaryLaw_singleton (x : ℝ≥0) : secondaryLaw {x} = 0 := by
  rw [secondaryLaw, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton x),
    Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton x))]
  apply measure_mono_null _ (Real.volume_singleton (a := (x : ℝ)))
  rintro y ⟨hy, hyI⟩
  have he : y.toNNReal = x := hy
  exact (Real.coe_toNNReal y (zero_le_one.trans hyI.1)).symm.trans (congrArg NNReal.toReal he)

theorem ae_secondaryLaw_mem_Icc : ∀ᵐ x ∂secondaryLaw, (1 : ℝ≥0) ≤ x ∧ x ≤ 2 := by
  rw [secondaryLaw, ae_map_iff measurable_real_toNNReal.aemeasurable
    (measurableSet_Icc : MeasurableSet (Icc (1 : ℝ≥0) 2))]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
  constructor
  · simpa only [Real.toNNReal_one] using Real.toNNReal_mono hy.1
  · simpa only [Real.toNNReal_ofNat] using Real.toNNReal_mono hy.2

private theorem found_inLayer_vertical_shift (L : ℕ) (i : ℤ) (d : ℕ) (e : Edge 1) :
    InLayer L i (edgeShift (vtx 0 d) e) ↔ InLayer L i e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change (¬ ((x + vtx 0 d).1 = (y + vtx 0 d).1 ∧
        (L : ℤ) ∣ min (x + vtx 0 d).1 (y + vtx 0 d).1) ∧
        min (x + vtx 0 d).1 (y + vtx 0 d).1 / (L : ℤ) = i) ↔
      (¬ (x.1 = y.1 ∧ (L : ℤ) ∣ min x.1 y.1) ∧ min x.1 y.1 / (L : ℤ) = i)
    simp only [Prod.fst_add, vtx, add_zero]

private noncomputable def foundLayerSource (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal)
    (e : Edge 1) : Bool × Edge 1 := by
  classical
  exact if InLayer L i e then
    if BelowCutoff L t i z (edgeShift (vtx 0 d) e) then (false, edgeShift (vtx 0 d) e)
    else if BelowCutoff L t i z e then (true, e) else (false, e)
  else (false, e)

private theorem foundLayerSource_injective (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal) :
    Function.Injective (foundLayerSource L t d i z) := by
  classical
  let S := edgeShift (vtx 0 d)
  let A (e : Edge 1) := InLayer L i e ∧ BelowCutoff L t i z (S e)
  let B (e : Edge 1) := InLayer L i e ∧ BelowCutoff L t i z e
  have hS (e : Edge 1) (he : A e) : B (S e) :=
    ⟨(found_inLayer_vertical_shift L i d e).mpr he.1, he.2⟩
  have hsrc (e : Edge 1) : foundLayerSource L t d i z e =
      if A e then (false, S e) else (decide (B e), e) := by
    by_cases hI : InLayer L i e
    · by_cases hT : BelowCutoff L t i z (S e)
      · simp [foundLayerSource, A, S, hI, hT]
      · by_cases hB : BelowCutoff L t i z e <;> simp [foundLayerSource, A, B, S, hI, hT, hB]
    · simp [foundLayerSource, A, B, hI]
  have noCollision {a b : Edge 1} (ha : A a) (hb : ¬ A b)
      (hab : foundLayerSource L t d i z a = foundLayerSource L t d i z b) : False := by
    rw [hsrc, hsrc, ite_eq_left ha, ite_eq_right hb] at hab
    have hEdge : S a = b := congrArg Prod.snd hab
    have hKind : false = decide (B b) := congrArg Prod.fst hab
    have hb' : B b := hEdge ▸ hS a ha
    simp [hb'] at hKind
  intro a b hab
  by_cases ha : A a <;> by_cases hb : A b
  · rw [hsrc, hsrc, ite_eq_left ha, ite_eq_left hb] at hab
    exact S.injective (congrArg Prod.snd hab)
  · exact (noCollision ha hb hab).elim
  · exact (noCollision hb ha hab.symm).elim
  · rw [hsrc, hsrc, ite_eq_right ha, ite_eq_right hb] at hab
    exact congrArg Prod.snd hab

private def foundBoolFieldsEquiv (ι : Type*) :
    (Bool × ι → ℝ≥0) ≃ᵐ ((ι → ℝ≥0) × (ι → ℝ≥0)) where
  toFun x := (fun e => x (false, e), fun e => x (true, e))
  invFun q c := if c.1 then q.2 c.2 else q.1 c.2
  left_inv x := by funext c; obtain ⟨b, e⟩ := c; cases b <;> rfl
  right_inv q := rfl
  measurable_toFun := (Measurable.of_eval fun e => measurable_pi_apply (false, e)).prodMk
    (Measurable.of_eval fun e => measurable_pi_apply (true, e))
  measurable_invFun := by
    apply Measurable.of_eval
    rintro ⟨b, e⟩
    cases b
    · exact (measurable_pi_apply e).comp measurable_fst
    · exact (measurable_pi_apply e).comp measurable_snd

theorem measurePreserving_modLayer (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal)
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) :
    MeasurePreserving (fun q : Config 1 × Config 1 => modLayer L t d i z q.1 q.2) (P.prod P) P := by
  classical
  rw [Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  let e := foundBoolFieldsEquiv (Edge 1)
  have he : MeasurePreserving e (Measure.infinitePi fun _ : Bool × Edge 1 => F)
      ((Measure.infinitePi fun _ : Edge 1 => F).prod (Measure.infinitePi fun _ : Edge 1 => F)) :=
    found_measurePreserving_select_pair (fun _ : Bool × Edge 1 => F)
      (f := fun c => (false, c)) (g := fun c => (true, c))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)
      (fun _ _ h => Bool.noConfusion (congrArg Prod.fst h))
  have hs := found_measurePreserving_select (fun _ : Bool × Edge 1 => F)
    (foundLayerSource_injective L t d i z)
  convert hs.comp (he.symm e) using 1
  funext q a
  change modLayer L t d i z q.1 q.2 a =
    (if (foundLayerSource L t d i z a).1 then q.2 (foundLayerSource L t d i z a).2
      else q.1 (foundLayerSource L t d i z a).2)
  by_cases hI : InLayer L i a
  · by_cases hT : BelowCutoff L t i z (edgeShift (vtx 0 d) a)
    · simp [modLayer, foundLayerSource, hI, hT]
    · by_cases hB : BelowCutoff L t i z a <;> simp [modLayer, foundLayerSource, hI, hT, hB]
  · simp [modLayer, foundLayerSource, hI]

theorem measurePreserving_modLayer_sample (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal)
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    MeasurePreserving (fun ω : RSample => modLayer L t d i z (primaryField ω) (auxField ω))
      (sampleLaw F) P := by
  have : IsProbabilityMeasure secondaryFieldLaw := by
    unfold secondaryFieldLaw
    infer_instance
  exact (measurePreserving_modLayer F L t d i z hP).comp
    (((MeasurePreserving.id P).prod (measurePreserving_snd (μ := secondaryFieldLaw)
      (ν := P))).comp (measurePreserving_fields F hP))

end FPPCurvature
