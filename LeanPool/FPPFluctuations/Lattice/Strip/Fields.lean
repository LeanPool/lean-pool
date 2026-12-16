/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Probability.Independence.InfinitePi

/-! Strip passage times are measurable functions of the strip edges. Translation and reflection
preserve their joint law, and strip fields with disjoint edge sets are independent. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem measurable_stripTime (a b : ℤ) (u v : Vertex 1) :
    Measurable fun ω : Config 1 => stripTime a b ω u v :=
  Measurable.iInf fun p => Measurable.iInf fun _ => (measurable_walkCost p).coe_nnreal_ennreal

/-- Extend weights by zero away from the strip. -/
private noncomputable def extendStripWeights (a b : ℤ) (f : stripEdgeSet a b → ℝ≥0) :
    Config 1 := by
  classical
  exact fun e => if he : e ∈ stripEdgeSet a b then f ⟨e, he⟩ else 0

private theorem measurable_extendStripWeights (a b : ℤ) : Measurable (extendStripWeights a b) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ stripEdgeSet a b
  · simpa only [extendStripWeights, dite_eq_left he] using
      (measurable_pi_apply (⟨e, he⟩ : stripEdgeSet a b))
  · simpa only [extendStripWeights, dite_eq_right he] using
      (measurable_const (a := (0 : ℝ≥0)))

theorem exists_measurable_stripTime_eq_comp (a b : ℤ) (u v : Vertex 1) :
    ∃ f : (stripEdgeSet a b → ℝ≥0) → ℝ≥0∞, Measurable f ∧
      ∀ ω, stripTime a b ω u v = f (stripRestrict a b ω) := by
  refine ⟨fun f => stripTime a b (extendStripWeights a b f) u v,
    (measurable_stripTime a b u v).comp (measurable_extendStripWeights a b), fun ω => ?_⟩
  refine stripTime_congr (fun e he => ?_) u v
  simp only [extendStripWeights, dite_eq_left he, stripRestrict]

private theorem stripEdgeSet_dart_iff (a b : ℤ) (d : (latticeGraph 1).Dart) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b ↔
      (a ≤ d.fst.1 ∧ d.fst.1 ≤ b) ∧ (a ≤ d.snd.1 ∧ d.snd.1 ≤ b) ∧
      ¬ (d.fst.1 = a ∧ d.snd.1 = a) ∧ ¬ (d.fst.1 = b ∧ d.snd.1 = b) := by
  constructor
  · intro h
    have hl := Sym2.mem_mk_left d.fst d.snd
    have hr := Sym2.mem_mk_right d.fst d.snd
    refine ⟨h.1 _ hl, h.1 _ hr, fun ha => h.2 ⟨a, Or.inl rfl, ?_⟩,
      fun hb => h.2 ⟨b, Or.inr rfl, ?_⟩⟩
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha.1
      · exact ha.2
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hb.1
      · exact hb.2
  · rintro ⟨hl, hr, ha, hb⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hl
      · exact hr
    · rintro ⟨c, hc, h⟩
      have hends := And.intro (h _ (Sym2.mem_mk_left _ _)) (h _ (Sym2.mem_mk_right _ _))
      rcases hc with hc | hc
      · change c = a at hc
        exact ha (hc ▸ hends)
      · change c = b at hc
        exact hb (hc ▸ hends)

private theorem stripTime_transport_of_darts (Φ : latticeGraph 1 ≃g latticeGraph 1)
    (a b a' b' : ℤ)
    (hΦ : ∀ (d : (latticeGraph 1).Dart),
      (⟨(Φ.toHom.mapDart d).edge, (Φ.toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ stripEdgeSet a' b' ↔
        (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b)
    (ω : Config 1) (u v : Vertex 1) :
    stripTime a b (transport Φ ω) u v = stripTime a' b' ω (Φ u) (Φ v) := by
  have hwalk (p : (latticeGraph 1).Walk u v) :
      IsStripWalk a' b' (p.map Φ.toHom) ↔ IsStripWalk a b p := by
    constructor
    · intro hp d hd
      apply (hΦ d).mp
      apply hp
      rw [Walk.darts_map]
      exact List.mem_map_of_mem hd
    · intro hp d hd
      rw [Walk.darts_map, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact (hΦ d').mpr (hp d' hd')
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨p, hp⟩ := (walkIsoEquiv Φ u v).surjective q
    change p.map Φ.toHom = q at hp
    subst q
    rw [walkCost_map_iso]
    exact stripTime_le_walkCost a b (transport Φ ω) p ((hwalk p).mp hq)
  · rw [← walkCost_map_iso]
    exact stripTime_le_walkCost a' b' ω _ ((hwalk p).mpr hp)

/-- Translation (`translate w ω e = ω (e + w)`, CurvatureVariance `Infra/FPP/Translation`). -/
theorem stripTime_translate (a b : ℤ) (ω : Config 1) (w u v : Vertex 1) :
    stripTime a b (CurvatureVariance.Infra.FPP.translate w ω) u v =
      stripTime (a + w.1) (b + w.1) ω (u + w) (v + w) := by
  refine stripTime_transport_of_darts (latticeShift w) a b (a + w.1) (b + w.1)
    (fun d => ?_) ω u v
  rw [stripEdgeSet_dart_iff, stripEdgeSet_dart_iff]
  change ((a + w.1 ≤ d.fst.1 + w.1 ∧ d.fst.1 + w.1 ≤ b + w.1) ∧
    (a + w.1 ≤ d.snd.1 + w.1 ∧ d.snd.1 + w.1 ≤ b + w.1) ∧
    ¬ (d.fst.1 + w.1 = a + w.1 ∧ d.snd.1 + w.1 = a + w.1) ∧
    ¬ (d.fst.1 + w.1 = b + w.1 ∧ d.snd.1 + w.1 = b + w.1)) ↔ _
  omega

private def stripNegIso : latticeGraph 1 ≃g latticeGraph 1 :=
  signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)

private theorem stripNegIso_apply (u : Vertex 1) : stripNegIso u = -u := by
  change signedPerm (Equiv.refl _) (fun _ => -1) u = -u
  ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]

private theorem stripTime_transport_neg (a b : ℤ) (ω : Config 1) (u v : Vertex 1) :
    stripTime a b (transport stripNegIso ω) u v = stripTime (-b) (-a) ω (-u) (-v) := by
  rw [← stripNegIso_apply u, ← stripNegIso_apply v]
  refine stripTime_transport_of_darts stripNegIso a b (-b) (-a) (fun d => ?_) ω u v
  rw [stripEdgeSet_dart_iff, stripEdgeSet_dart_iff]
  change ((-b ≤ (stripNegIso d.fst).1 ∧ (stripNegIso d.fst).1 ≤ -a) ∧
    (-b ≤ (stripNegIso d.snd).1 ∧ (stripNegIso d.snd).1 ≤ -a) ∧
    ¬ ((stripNegIso d.fst).1 = -b ∧ (stripNegIso d.snd).1 = -b) ∧
    ¬ ((stripNegIso d.fst).1 = -a ∧ (stripNegIso d.snd).1 = -a)) ↔ _
  rw [stripNegIso_apply, stripNegIso_apply]
  simp only [Prod.fst_neg]
  omega

private theorem measurable_stripTime_field (a b : ℤ) :
    Measurable fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b ω uv.1 uv.2 :=
  measurable_pi_iff.mpr fun uv => measurable_stripTime a b uv.1 uv.2

/-- Translation invariance of the law of the strip field (regularity.tex l.182). -/
theorem identDistrib_stripTime_add (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (a b : ℤ)
    (w : Vertex 1) :
    IdentDistrib (fun ω (uv : Vertex 1 × Vertex 1) =>
        stripTime (a + w.1) (b + w.1) ω (uv.1 + w) (uv.2 + w))
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b ω uv.1 uv.2) P P := by
  simpa only [stripTime_translate] using identDistrib_comp_translate
    (IsIIDWeights.measurePreserving_translate hP w) (measurable_stripTime_field a b)

/-- Reversing the strip and both coordinates (regularity.tex l.182). -/
theorem identDistrib_stripTime_neg (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (a b : ℤ) :
    IdentDistrib (fun ω (uv : Vertex 1 × Vertex 1) => stripTime (-b) (-a) ω (-uv.1) (-uv.2))
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b ω uv.1 uv.2) P P := by
  have htransport := IsIIDWeights.measurePreserving_transport hP stripNegIso
  have hfield := measurable_stripTime_field a b
  have hlaw : IdentDistrib
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b (transport stripNegIso ω) uv.1 uv.2)
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b ω uv.1 uv.2) P P :=
    ⟨(hfield.comp htransport.measurable).aemeasurable, hfield.aemeasurable,
      by
        change Measure.map
          ((fun ω (uv : Vertex 1 × Vertex 1) => stripTime a b ω uv.1 uv.2) ∘
            transport stripNegIso) P = _
        rw [← Measure.map_map hfield htransport.measurable, htransport.map_eq]⟩
  simpa only [stripTime_transport_neg] using hlaw

private theorem stripEdgeSet_disjoint_of_le {a b a' b' : ℤ} (h : b ≤ a') :
    Disjoint (stripEdgeSet a b) (stripEdgeSet a' b') := by
  refine Set.disjoint_left.mpr fun e he he' => he.2 ⟨b, Or.inr rfl, fun x hx => ?_⟩
  exact le_antisymm (he.1 x hx).2 (h.trans (he'.1 x hx).1)

/-- Independence of the fields of strips with disjoint interiors (adjacent strips sharing a face
are allowed: the vertical edges of the face belong to neither). -/
theorem iIndepFun_stripRestrict (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (a b : ι → ℤ) (hdisj : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i => stripRestrict (a i) (b i)) P := by
  let S : ι → Type := fun i => stripEdgeSet (a i) (b i)
  let edge : (i : ι) × S i → Edge 1 := fun k => k.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    have hval : e.val = f.val := heq
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hval)
    · have hset : Disjoint (stripEdgeSet (a i) (b i)) (stripEdgeSet (a j) (b j)) :=
        (hdisj hij).elim stripEdgeSet_disjoint_of_le fun h => (stripEdgeSet_disjoint_of_le h).symm
      exact False.elim (Set.disjoint_left.mp hset e.property (hval.symm ▸ f.property))
  have hflat : Measurable (fun ω : Config 1 => fun k => ω (edge k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [IsIIDWeights.eq_infinitePi hP]
  have hmeas (i : ι) : Measurable (stripRestrict (a i) (b i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  change (Measure.infinitePi fun _ : Edge 1 => F).map
    ((MeasurableEquiv.piCurry (fun (i : ι) (_ : S i) => ℝ≥0)) ∘ (fun ω k => ω (edge k))) =
    Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => F).map
      (stripRestrict (a i) (b i)))
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
    Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_map_piCurry (fun (i : ι) (_ : S i) => F)]
  congr 1
  funext i
  exact (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => F) (f := fun e : S i => e.val) Subtype.val_injective).symm

theorem iIndepFun_stripTime (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (a b : ι → ℤ) (hdisj : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i ω (uv : Vertex 1 × Vertex 1) => stripTime (a i) (b i) ω uv.1 uv.2) P := by
  classical
  choose f hf hEq using
    (fun i (uv : Vertex 1 × Vertex 1) =>
      exists_measurable_stripTime_eq_comp (a i) (b i) uv.1 uv.2)
  have hfield (i : ι) : Measurable (fun weights uv => f i uv weights) :=
    measurable_pi_iff.mpr (hf i)
  have hindep := (iIndepFun_stripRestrict F P hP a b hdisj).comp
    (fun i weights uv => f i uv weights) hfield
  have heq : (fun i ω (uv : Vertex 1 × Vertex 1) => stripTime (a i) (b i) ω uv.1 uv.2) =
      fun i ω uv => f i uv (stripRestrict (a i) (b i) ω) := by
    funext i ω uv
    exact hEq i uv ω
  rw [heq]
  exact hindep

end FPPLattice
