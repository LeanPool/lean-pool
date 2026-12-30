/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHExteriorCentralBridgeSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallConditioning
import LeanPool.KPZDirectedLandscape.PathLaws.Markov.KarlinMcGregorTest

/-! # CH exterior central strip factor -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped NNReal

namespace PathLaws.DL

/-- Lean supplies the implicit strip-conditioning step that gives the `B*`
factor of Corwin–Hammond Definition 5.14. Conditioning a product law on a
measurable exterior cylinder preserves its independent probability-valued
middle factor. Use `Measure.restrict_prod_eq_prod_univ` before normalizing. -/
theorem cond_exterior_cylinder_product
    {Ω E M : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace M]
    (μ : Measure Ω) [SFinite μ] (ν : Measure M) [IsProbabilityMeasure ν]
    (e : Ω → E) (m : Ω → M) (hjoint : Measurable (fun p => (e p, m p)))
    (hlaw : μ.map (fun p => (e p, m p)) = (μ.map e).prod ν)
    (D : Set E) (hD : MeasurableSet D) :
    (cond μ (e ⁻¹' D)).map (fun p => (e p, m p)) =
      ((cond μ (e ⁻¹' D)).map e).prod ν := by
  let F := fun p => (e p, m p)
  -- Push the restriction through the joint map and factor the exterior cylinder.
  have hrestrict : (μ.restrict (e ⁻¹' D)).map F = ((μ.map e).restrict D).prod ν := by
    have h := Measure.restrict_map (μ := μ) hjoint (hD.prod MeasurableSet.univ)
    rw [hlaw, ← Measure.restrict_prod_eq_prod_univ] at h
    have hp : (fun p => (e p, m p)) ⁻¹' (D ×ˢ univ) = e ⁻¹' D := by ext p; simp
    rw [hp] at h
    exact h.symm
  -- Normalize the restricted product using the same scalar on its exterior factor.
  have hfactor : (cond μ (e ⁻¹' D)).map F =
      ((μ (e ⁻¹' D))⁻¹ • (μ.map e).restrict D).prod ν := by
    rw [ProbabilityTheory.cond, Measure.map_smul _ hjoint.aemeasurable, hrestrict,
      Measure.prod_smul_left]
  -- Project the joint law; the center factor has mass one.
  have hproject := congrArg (fun q => q.map Prod.fst) hfactor
  rw [Measure.map_map measurable_fst hjoint,
    Measure.map_fst_prod, measure_univ, one_smul] at hproject
  change (cond μ (e ⁻¹' D)).map e = _ at hproject
  rw [hfactor, hproject]


/-- Lean measurability helper for the literal exterior event in Corwin–Hammond
Definition 5.14. The representative uses one common positive wall margin, as
in `ch_bridge_product_measurable_wall_conditioning`. Each closed strip uses
`PathLaws.measurableSet_ordered_paths`. -/
theorem measurableSet_ch_exterior_order_wall
    {n : ℕ} {a b c d : ℝ} (f : Icc a b → ℝ) (g : Icc c d → ℝ) :
    MeasurableSet {q : Fin (n + 1) → (C(Icc a b, ℝ) × C(Icc c d, ℝ)) |
      (∀ t, StrictMono (fun i => (q i).1 t)) ∧
      (∀ t, StrictMono (fun i => (q i).2 t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ t, f t + δ ≤ (q 0).1 t) ∧
        (∀ t, g t + δ ≤ (q 0).2 t)} := by
  classical
  let left := fun q : Fin (n + 1) → (C(Icc a b, ℝ) × C(Icc c d, ℝ)) => fun i => (q i).1
  let right := fun q : Fin (n + 1) → (C(Icc a b, ℝ) × C(Icc c d, ℝ)) => fun i => (q i).2
  have hl : Measurable left := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply
    i)
  have hr : Measurable right := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply
    i)
  have ho₁ := (PathLaws.measurableSet_ordered_paths (a := a) (b := b) (n := n + 1)).preimage hl
  have ho₂ := (PathLaws.measurableSet_ordered_paths (a := c) (b := d) (n := n + 1)).preimage hr
  have hw₁ := (measurableSet_continuousMap_uniform_wall_clearance univ f).preimage
    ((measurable_pi_apply 0).comp hl)
  have hw₂ := (measurableSet_continuousMap_uniform_wall_clearance univ g).preimage
    ((measurable_pi_apply 0).comp hr)
  -- Taking the minimum combines the two margins into the same positive margin.
  convert (ho₁.inter ho₂).inter (hw₁.inter hw₂) using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_univ, forall_const, left, right]
  constructor
  · rintro ⟨h₁, h₂, δ, hδ, hlδ, hrδ⟩
    exact ⟨⟨h₁, h₂⟩, ⟨⟨δ, hδ, hlδ⟩, ⟨δ, hδ, hrδ⟩⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨⟨δ, hδ, hlδ⟩, ε, hε, hrε⟩⟩
    refine ⟨h₁, h₂, min δ ε, lt_min hδ hε, ?_, ?_⟩
    · intro t
      exact (add_le_add_right (min_le_left δ ε) (f t)).trans (hlδ t)
    · intro t
      exact (add_le_add_right (min_le_right δ ε) (g t)).trans (hrε t)


/-- Under literal conditioning on the two exterior strips in Corwin–Hammond
Definition 5.14 and Lemma 5.15, the centered middle bridges retain their
independent product law, and the exterior factor is the actual conditional
marginal. The literal measurable wall is controlled by the continuous majorant
as in `ch_bridge_product_measurable_wall_conditioning`. -/
theorem ch_exterior_central_strip_factor
    (T : ℝ≥0) (hT : (2 : ℝ) < T) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : Icc (0 : ℝ) (T : ℝ) → ℝ)
    (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, (by linarith : (0 : ℝ) ≤ T)⟩ < x 0)
    (hyg : g ⟨T, (by linarith : (0 : ℝ) ≤ T), le_rfl⟩ < y 0) :
    let hs : (0 : ℝ) < 1 := by norm_num
    let hst : (1 : ℝ) < (T : ℝ) - 1 := by linarith
    let htT : (T : ℝ) - 1 < T := by linarith
    let cs : Icc (0 : ℝ) (T : ℝ) := ⟨1, hs.le, (hst.trans htT).le⟩
    let ct : Icc (0 : ℝ) (T : ℝ) := ⟨T - 1, (hs.trans hst).le, htT.le⟩
    let cut (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
        (p : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : C(Icc a b, ℝ) :=
      p.comp (ContinuousMap.inclusion (Icc_subset_Icc ha hb))
    let exterior := fun p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i =>
      (cut 0 1 le_rfl (hst.trans htT).le (p i),
       cut (T - 1) T (hs.trans hst).le le_rfl (p i))
    let middle := fun p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i =>
      cut 1 (T - 1) hs.le htT.le (p i) -
        brownianBridgePath hst (p i cs) (p i ct)
          (ContinuousMap.const NNReal 0)
    let μ : Measure (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
      Measure.pi (fun i => (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
    let S : Set (Icc (0 : ℝ) (T : ℝ)) := {t | (t : ℝ) ≤ 1 ∨ (T : ℝ) - 1 ≤ t}
    let A := {p : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t ∈ S, StrictMono (fun i => p i t)) ∧ ∀ t ∈ S, f t < p 0 t}
    (cond μ A).map (fun p => (exterior p, middle p)) =
      ((cond μ A).map exterior).prod
        (Measure.pi fun _ : Fin (n + 1) =>
          (brownianBridgeLaw hst 0 0 standardWienerPathLaw : Measure C(Icc (1 : ℝ) (T - 1),
            ℝ))) := by
  classical
  intro hs hst htT cs ct cut exterior middle μ S A
  -- The union of the two closed exterior strips is compact.
  have hcompact : IsCompact S := by
    apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
    exact (isClosed_le continuous_subtypeVal continuous_const).union
      (isClosed_le continuous_const continuous_subtypeVal)
  let B : Set (Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {p | (∀ t ∈ S, StrictMono (fun i => p i t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p 0 t}
  -- Replace the literal wall event by its almost-sure uniform-margin representative.
  obtain ⟨_, _, _, _, hcond⟩ := ch_bridge_product_measurable_wall_conditioning
    T (by linarith) n x y hx hy S hcompact f g hfg hxg hyg
  let linc : Icc (0 : ℝ) 1 → Icc (0 : ℝ) (T : ℝ) :=
    fun t => ⟨t, t.property.1, le_trans t.property.2 (hst.trans htT).le⟩
  let rinc : Icc ((T : ℝ) - 1) T → Icc (0 : ℝ) (T : ℝ) :=
    fun t => ⟨t, le_trans (hs.trans hst).le t.property.1, t.property.2⟩
  let D : Set (Fin (n + 1) → (C(Icc (0 : ℝ) 1, ℝ) × C(Icc ((T : ℝ) - 1) T, ℝ))) :=
    {q | (∀ t, StrictMono (fun i => (q i).1 t)) ∧
      (∀ t, StrictMono (fun i => (q i).2 t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ t, f (linc t) + δ ≤ (q 0).1 t) ∧
        (∀ t, f (rinc t) + δ ≤ (q 0).2 t)}
  have hD : MeasurableSet D := measurableSet_ch_exterior_order_wall (f ∘ linc) (f ∘ rinc)
  -- Pull the representative back from the pair of physical exterior paths.
  have hB : B = exterior ⁻¹' D := by
    ext p
    change ((∀ t ∈ S, StrictMono (fun i => p i t)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p 0 t) ↔ _
    constructor
    · rintro ⟨ho, δ, hδ, hw⟩
      refine ⟨?_, ?_, δ, hδ, ?_, ?_⟩
      · intro t
        exact ho (linc t) (Or.inl t.property.2)
      · intro t
        exact ho (rinc t) (Or.inr t.property.1)
      · intro t
        exact hw (linc t) (Or.inl t.property.2)
      · intro t
        exact hw (rinc t) (Or.inr t.property.1)
    · rintro ⟨hl, hr, δ, hδ, hwl, hwr⟩
      refine ⟨?_, δ, hδ, ?_⟩
      · intro t ht
        rcases ht with ht | ht
        · exact hl ⟨t, t.property.1, ht⟩
        · exact hr ⟨t, ht, t.property.2⟩
      · intro t ht
        rcases ht with ht | ht
        · exact hwl ⟨t, t.property.1, ht⟩
        · exact hwr ⟨t, ht, t.property.2⟩
  -- Apply the unconditioned vector split, then restrict and project its product law.
  obtain ⟨hm, hsplit⟩ := ch_brownian_bridge_vector_exterior_central_split_law hs hst htT x y
  change cond μ A = cond μ B at hcond
  rw [hcond, hB]
  exact cond_exterior_cylinder_product μ _ exterior middle hm hsplit D hD

end PathLaws.DL
