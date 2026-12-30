/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split
import LeanPool.FPPFluctuations.Curvature.Natural.Coupling.Finite
import Mathlib.Data.Fintype.EquivFin

/-! The downward coupling of the weights in a finite hole (pl:2203–2205, pl:3898). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem coupling_project_uniforms {ι : Type*} [Fintype ι] (j : ι ↪ ℕ) :
    MeasurePreserving (fun u : Fresh => fun i => u (j i)) freshLaw
      (Measure.pi (fun _ : ι => (volume : Measure unitInterval))) := by
  let e := Equiv.ofInjective j j.injective
  let r := (Set.range j).domRestrict (π := fun _ => unitInterval)
  have hr : Measurable r := by fun_prop
  have he := measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure unitInterval)) e.symm
  have hmap : freshLaw.map r = Measure.pi (fun _ : Set.range j => (volume : Measure unitInterval))
    := by
    rw [freshLaw, Measure.infinitePi_map_restrict', Measure.infinitePi_eq_pi]
  have h := he.comp (show MeasurePreserving r freshLaw _ from ⟨hr, hmap⟩)
  convert h using 1
  funext u i
  have hi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => unitInterval) e.symm (r u) (e i)
  change r u (e i) = _
  simpa only [e.symm_apply_apply, Function.comp_apply] using hi.symm

private theorem coupling_pair_products {ι : Type*} [Fintype ι] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (ι → α) × (ι → β) => fun i => (q.1 i, q.2 i))
      ((Measure.pi (fun _ : ι => μ)).prod (Measure.pi (fun _ : ι => ν)))
      (Measure.pi (fun _ : ι => μ.prod ν)) :=
  (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ) (fun _ => ν)).symm _

private theorem coupling_prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {g : α → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).prod ν = (μ.prod ν).withDensity (g ∘ Prod.fst) := by
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((hg.comp measurable_fst).indicator hs).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hg (measurable_measure_prodMk_left hs)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply, ← lintegral_indicator_one (measurable_prodMk_left hs)]
  calc
    _ = ∫⁻ y, g x * (Prod.mk x ⁻¹' s).indicator 1 y ∂ν :=
      (lintegral_const_mul _ (measurable_const.indicator (measurable_prodMk_left hs))).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      simp only [Function.comp_apply, indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]
      rfl

/-- Reassociate the product so that the hole and its uniforms are in the first factor. -/
private theorem coupling_move_uniforms {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  let a := (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ)
  let b := (MeasurableEquiv.prodAssoc : (α × γ) × β ≃ᵐ α × γ × β)
  have ha := measurePreserving_prodAssoc μ ν ρ
  have hb := measurePreserving_prodAssoc μ ρ ν
  exact (hb.symm b).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp ha)

private theorem exists_coupling_hole (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {ι : Type*} [Fintype ι] (j : ι ↪ ℕ) (g : (ι → ℝ≥0) → ℝ≥0∞)
    (hg : Measurable g) (ha : Antitone g)
    (hnorm : (∫⁻ v, g v ∂Measure.pi (fun _ : ι => F)) = 1) :
    ∃ B : (ι → ℝ≥0) × Fresh → (ι → ℝ≥0), Measurable B ∧
      (∀ q i, B q i ≤ q.1 i) ∧
      ((Measure.pi (fun _ : ι => F)).prod freshLaw).map B =
        (Measure.pi (fun _ : ι => F)).withDensity g := by
  let k := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ≥0) k
  let d := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ≥0 × unitInterval) k.symm
  have he := measurePreserving_piCongrLeft (fun _ : ι => F) k
  have hd := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) =>
    F.prod (volume : Measure unitInterval)) k.symm
  have hm : Monotone e := by
    intro x y h i
    obtain ⟨l, rfl⟩ := k.surjective i
    simpa only [e, MeasurableEquiv.piCongrLeft_apply_apply] using h l
  let f (q : (ι → ℝ≥0) × Fresh) (i : ι) := (q.1 i, q.2 (j i))
  have hf := (coupling_pair_products (ι := ι) F (volume : Measure unitInterval)).comp
    ((MeasurePreserving.id _).prod (coupling_project_uniforms j))
  change MeasurePreserving f _ _ at hf
  obtain ⟨T, hT, hle, hmap⟩ := exists_coupling_fin F _ (g ∘ e) (hg.comp e.measurable)
    (ha.comp_monotone hm) ((he.lintegral_comp hg).trans hnorm)
  refine ⟨e ∘ T ∘ d ∘ f, e.measurable.comp (hT.comp (d.measurable.comp hf.measurable)), ?_, ?_⟩
  · intro q i
    obtain ⟨l, rfl⟩ := k.surjective i
    change e (T (d (f q))) (k l) ≤ q.1 (k l)
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have hl := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ≥0 × unitInterval) k.symm (f
      q) (k l)
    rw [k.symm_apply_apply] at hl
    exact (hle (d (f q)) l).trans_eq (congrArg Prod.fst hl)
  · rw [← Measure.map_map e.measurable (hT.comp (d.measurable.comp hf.measurable)),
      ← Measure.map_map hT (d.measurable.comp hf.measurable),
      ← Measure.map_map d.measurable hf.measurable, hf.map_eq, hd.map_eq, hmap,
      coupling_map_withDensity _ e.measurable hg, he.map_eq]

/-- X9. Section q:test (pl:2203–2205): a law with an antitone density `g ≤ C` w.r.t. the i.i.d.
field,
`g` determined by the weights in the finite set `S`, is the output of a decreasing local change of
  `S`
that reads only `S` (and fresh randomness); given the outside `x`, the output law is the refilled
  law
with density `g` ("randomizing uniformly in quantile intervals at atoms", pl:3898). -/
theorem exists_decreasing_localChange_withDensity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S : Finset (Edge 1)) (g : Config 1 → ℝ≥0∞) (hg : Measurable g)
    (hgS : ∀ ω ω' : Config 1, (∀ e ∈ S, ω e = ω' e) → g ω = g ω')
    (hanti : Antitone g)
    (hnorm : ∫⁻ ω, g ω ∂(Measure.infinitePi fun _ : Edge 1 => F) = 1)
    (C : ℝ≥0∞) (hgC : ∀ ω, g ω ≤ C) :
    ∃ T : LocalChange (fun _ : Edge 1 => F) (↑S : Set (Edge 1)) C,
      T.IsDecreasing ∧ T.ReadsOutside (↑S : Set (Edge 1))ᶜ ∧
      (∀ x : Config 1,
        ((Measure.infinitePi fun _ : Edge 1 => F).prod freshLaw).map
            (fun q => T.toFun (refill (↑S : Set (Edge 1)) x q.1, q.2)) =
          ((Measure.infinitePi fun _ : Edge 1 => F).map
            (refill (↑S : Set (Edge 1)) x)).withDensity g) ∧
      ((Measure.infinitePi fun _ : Edge 1 => F).prod freshLaw).map T.toFun =
        (Measure.infinitePi fun _ : Edge 1 => F).withDensity g := by
  classical
  let s : Set (Edge 1) := ↑S
  let Ω := Config 1
  let H := S → ℝ≥0
  let O := {i : Edge 1 // i ∉ s} → ℝ≥0
  let μ := Measure.infinitePi fun _ : Edge 1 => F
  let μH := Measure.pi fun _ : S => F
  let μO := Measure.infinitePi fun _ : {i : Edge 1 // i ∉ s} => F
  let e : Ω ≃ᵐ H × O := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ≥0) (· ∈ s)
  let h (ω : Ω) : H := (e ω).1
  let o (ω : Ω) : O := (e ω).2
  have he : MeasurePreserving e μ (μH.prod μO) := by
    change MeasurePreserving e μ ((Measure.pi (fun _ : S => F)).prod μO)
    rw [← Measure.infinitePi_eq_pi]
    exact measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ => F) (· ∈ s)
  have hh : Measurable h := e.measurable.fst
  have hhmap : μ.map h = μH :=
    (measurePreserving_fst.comp he).map_eq
  have he_in (v : H × O) (i : S) : e.symm v i = v.1 i := by
    change (if hi : (i : Edge 1) ∈ s then v.1 ⟨i, hi⟩ else v.2 ⟨i, hi⟩) = _
    rw [dite_eq_left (show (i : Edge 1) ∈ s from i.property)]
  have he_out (v : H × O) (i : Edge 1) (hi : i ∉ s) : e.symm v i = v.2 ⟨i, hi⟩ := by
    change (if hi : i ∈ s then v.1 ⟨i, hi⟩ else v.2 ⟨i, hi⟩) = _
    rw [dite_eq_right hi]
  have hhval (ω : Ω) (i : S) : h ω i = ω i := rfl
  have hoval (ω : Ω) (i : Edge 1) (hi : i ∉ s) : o ω ⟨i, hi⟩ = ω i := rfl
  let f (y : H) := g (e.symm (y, 0))
  have hf : Measurable f := hg.comp (e.symm.measurable.comp
    (measurable_id.prodMk measurable_const))
  have hfg (y : H) (z : O) : g (e.symm (y, z)) = f y :=
    hgS _ _ fun i hi => (he_in (y, z) ⟨i, hi⟩).trans (he_in (y, 0) ⟨i, hi⟩).symm
  have hgh : g = f ∘ h := by
    funext ω
    simpa only [Function.comp_apply, h, o, e.symm_apply_apply, Prod.mk.eta] using hfg (h ω) (o ω)
  have hfa : Antitone f := by
    intro y y' hy
    apply hanti
    intro i
    by_cases hi : i ∈ s
    · rw [he_in (y, 0) ⟨i, hi⟩, he_in (y', 0) ⟨i, hi⟩]
      exact hy ⟨i, hi⟩
    · rw [he_out _ i hi, he_out _ i hi]
  have hfn : (∫⁻ y, f y ∂μH) = 1 := by
    rw [← hhmap, lintegral_map hf hh]
    exact (congrArg (fun z => ∫⁻ ω, z ω ∂μ) hgh).symm.trans hnorm
  let : Encodable (Edge 1) := Encodable.ofCountable _
  let j : S ↪ ℕ := ⟨fun i => Encodable.encode (i : Edge 1),
    fun _ _ hij => Subtype.ext (Encodable.encode_injective hij)⟩
  obtain ⟨B, hB, hBle, hBmap⟩ := exists_coupling_hole F j f hf hfa hfn
  let A (q : Ω × Fresh) := e.symm (B (h q.1, q.2), o q.1)
  have hA : Measurable A := e.symm.measurable.comp
    ((hB.comp ((hh.comp measurable_fst).prodMk measurable_snd)).prodMk
      (e.measurable.snd.comp measurable_fst))
  have hrefill (x ω : Ω) : refill s x ω = e.symm (h ω, o x) := by
    funext i
    by_cases hi : i ∈ s
    · rw [refill_apply_of_mem _ _ hi, he_in (h ω, o x) ⟨i, hi⟩]
      rfl
    · rw [refill_apply_of_notMem _ _ hi, he_out _ i hi]
      rfl
  have hcond (x : Ω) :
      (μ.prod freshLaw).map (fun q => A (refill s x q.1, q.2)) =
        (μ.map (refill s x)).withDensity g := by
    let r (y : H) := e.symm (y, o x)
    have hr : Measurable r := e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hrfg : g ∘ r = f := funext (fun y => hfg y (o x))
    have hrh : refill s x = r ∘ h := funext (hrefill x)
    have hcomp : (fun q => A (refill s x q.1, q.2)) = r ∘ B ∘ Prod.map h id := by
      funext q
      simp only [A, hrefill, h, o, e.apply_symm_apply, Function.comp_apply]
      rfl
    rw [hcomp, ← Measure.map_map hr (hB.comp (hh.prodMap measurable_id)),
      ← Measure.map_map hB (hh.prodMap measurable_id), ← Measure.map_prod_map _ _ hh measurable_id,
      hhmap, Measure.map_id, hBmap, ← hrfg, coupling_map_withDensity _ hr hg]
    change (μH.map r).withDensity g = _
    rw [← hhmap, Measure.map_map hr hh, ← hrh]
  let T : LocalChange (fun _ : Edge 1 => F) s C :=
    ⟨A, hA, fun q i hi => he_out _ i hi, fun x => by
      rw [hcond]
      exact (withDensity_mono (ae_of_all _ hgC)).trans_eq (withDensity_const C)⟩
  refine ⟨T, ?_, ?_, hcond, ?_⟩
  · intro q i
    change A q i ≤ q.1 i
    by_cases hi : i ∈ s
    · change e.symm (B (h q.1, q.2), o q.1) i ≤ q.1 i
      rw [he_in _ ⟨i, hi⟩, ← hhval q.1 ⟨i, hi⟩]
      exact hBle _ _
    · rw [show A q i = q.1 i from he_out _ i hi]
  · intro q q' hu hw i hi
    have hab : h q.1 = h q'.1 :=
      funext fun l => hw l (not_not_intro l.property)
    change e.symm (B (h q.1, q.2), o q.1) i = e.symm (B (h q'.1, q'.2), o q'.1) i
    rw [he_in _ ⟨i, hi⟩, he_in _ ⟨i, hi⟩, hab, hu]
  · have hre := (coupling_move_uniforms μH μO freshLaw).comp
      (he.prod (MeasurePreserving.id freshLaw))
    have hfinal : g ∘ e.symm = f ∘ Prod.fst := funext fun ⟨y, z⟩ => hfg y z
    change (μ.prod freshLaw).map A = μ.withDensity g
    change (μ.prod freshLaw).map (e.symm ∘ Prod.map B id ∘
      (fun p : (H × O) × Fresh => ((p.1.1, p.2), p.1.2)) ∘ Prod.map e id) = _
    rw [← Measure.map_map e.symm.measurable
      ((hB.prodMap measurable_id).comp hre.measurable),
      ← Measure.map_map (hB.prodMap measurable_id) hre.measurable, hre.map_eq,
      ← Measure.map_prod_map _ _ hB measurable_id, hBmap, Measure.map_id,
      coupling_prod_withDensity μH μO hf, ← hfinal,
      coupling_map_withDensity _ e.symm.measurable hg, (he.symm e).map_eq]

end FPPCurvature
