/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing an option's displacements by translating its future layers. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- Translating each future by the negative of its preceding displacement makes the option
walk continuous in this field. -/
@[expose] noncomputable def repairOptionField (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind)
    (ω aux : Config 1) : Config 1 :=
  telSuffixField L (i + 1) (-boolShift d κ.dispNext)
    (telSuffixField L i (-boolShift d κ.dispCut) (κ.field L t d i ω aux))

theorem repair_measurePreserving_optionField {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind) :
    MeasurePreserving (fun ω : RSample => repairOptionField L t d i κ (primaryField ω) (auxField ω))
      (sampleLaw F) P := by
  have hfield : MeasurePreserving
      (fun ω : RSample => κ.field L t d i (primaryField ω) (auxField ω)) (sampleLaw F) P := by
    cases hcut : κ.cut with
    | none => simpa only [OptionKind.field, hcut] using measurePreserving_primaryField F hP
    | some z =>
      simpa only [OptionKind.field, hcut] using measurePreserving_modLayer_sample F L t d i z hP
  exact (tel_measurePreserving_suffixField hP L (i + 1) _).comp
    ((tel_measurePreserving_suffixField hP L i _).comp hfield)

private theorem repair_layerOf_verticalShift (L : ℕ) (s : ℤ) (e : Edge 1) :
    layerOf L ((latticeShift (vtx 0 s)).mapEdgeSet e) = layerOf L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change min (x + vtx 0 s).1 (y + vtx 0 s).1 / (L : ℤ) = min x.1 y.1 / (L : ℤ)
    simp only [Prod.fst_add, vtx, add_zero]

private theorem repair_optionKind_field_other (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind)
    (ω aux : Config 1) (e : Edge 1) (he : layerOf L e ≠ i) :
    κ.field L t d i ω aux e = ω e := by
  cases hcut : κ.cut with
  | none => simp only [OptionKind.field, hcut]
  | some z =>
    rw [OptionKind.field, hcut]
    exact modLayer_apply_of_not_inLayer ω aux (fun h => he h.2)

theorem repair_optionField_pre (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind)
    (ω aux : Config 1) (e : Edge 1) (he : layerOf L e < i) :
    repairOptionField L t d i κ ω aux e = ω e := by
  rw [repairOptionField, telSuffixField, ite_eq_right (by omega), telSuffixField, ite_eq_right
  (not_le_of_gt he)]
  exact repair_optionKind_field_other L t d i κ ω aux e (ne_of_lt he)

theorem repair_optionField_mid (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind)
    (ω aux : Config 1) (e : Edge 1) (he : layerOf L e = i) :
    repairOptionField L t d i κ ω aux e =
      translate (vtx 0 (-boolShift d κ.dispCut)) (κ.field L t d i ω aux) e := by
  rw [repairOptionField, telSuffixField, ite_eq_right (by omega), telSuffixField, ite_eq_left (by
  omega)]

theorem repair_optionField_post (L : ℕ) (t : ℝ) (d i : ℕ) (κ : OptionKind)
    (ω aux : Config 1) (e : Edge 1) (he : (i : ℤ) < layerOf L e) :
    repairOptionField L t d i κ ω aux e =
      translate (vtx 0 (-(boolShift d κ.dispCut + boolShift d κ.dispNext))) ω e := by
  let a := vtx 0 (-boolShift d κ.dispCut)
  let b := vtx 0 (-boolShift d κ.dispNext)
  let e' := (latticeShift b).mapEdgeSet e
  have he' : (i : ℤ) < layerOf L e' := by
    dsimp only [e', b]
    rwa [repair_layerOf_verticalShift]
  rw [repairOptionField, telSuffixField, ite_eq_left (by omega)]
  change telSuffixField L i (-boolShift d κ.dispCut) (κ.field L t d i ω aux) e' = _
  rw [telSuffixField, ite_eq_left he'.le, translate_apply,
    repair_optionKind_field_other _ _ _ _ _ _ _ _
      (by rw [repair_layerOf_verticalShift]; exact ne_of_gt he')]
  change translate b (translate a ω) e = _
  rw [translate_translate]
  congr 3
  apply Prod.ext
  · rfl
  · funext j
    simp only [b, a, vtx, Prod.snd_add, Pi.add_apply]
    omega

theorem repair_verticalShift_cutSite (L : ℕ) (i y s : ℤ) :
    latticeShift (vtx 0 s) (cutSite L i y) = cutSite L i (y + s) := by
  apply Prod.ext
  · change i * (L : ℤ) + 0 = i * L
    exact add_zero _
  · rfl

/-- Shift a cut-to-cut walk vertically, keeping both cuts fixed. -/
@[expose] def repairShiftWalk {L : ℕ} {a b y w : ℤ} (s : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    (latticeGraph 1).Walk (cutSite L a (y + s)) (cutSite L b (w + s)) :=
  (p.map (latticeShift (vtx 0 s)).toHom).copy
    (repair_verticalShift_cutSite L a y s) (repair_verticalShift_cutSite L b w s)

theorem repair_shiftWalk_support {L : ℕ} {a b y w : ℤ} (s : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    (repairShiftWalk s p).support = p.support.map (· + vtx 0 s) := by
  rw [repairShiftWalk, Walk.support_copy, Walk.support_map]
  rfl

private theorem repair_joiningVertical_verticalShift (L : ℕ) (s : ℤ) (e : Edge 1) :
    IsJoiningVertical L ((latticeShift (vtx 0 s)).mapEdgeSet e) ↔ IsJoiningVertical L e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((x + vtx 0 s).1 = (y + vtx 0 s).1 ∧
        (L : ℤ) ∣ min (x + vtx 0 s).1 (y + vtx 0 s).1) ↔
      (x.1 = y.1 ∧ (L : ℤ) ∣ min x.1 y.1)
    simp only [Prod.fst_add, vtx, add_zero]

theorem repair_shiftWalk_layered {L : ℕ} {a b y w : ℤ} (s : ℤ)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p) : IsLayeredWalk L a b (repairShiftWalk s p) := by
  have hedge (d : (latticeGraph 1).Dart) :
      (⟨((latticeShift (vtx 0 s)).toHom.mapDart d).edge,
        ((latticeShift (vtx 0 s)).toHom.mapDart d).edge_mem⟩ : Edge 1) =
        (latticeShift (vtx 0 s)).mapEdgeSet ⟨d.edge, d.edge_mem⟩ := rfl
  simpa only [repairShiftWalk, IsLayeredWalk, Walk.darts_copy, Walk.darts_map, List.forall_mem_map,
    List.pairwise_map, hedge, repair_layerOf_verticalShift, repair_joiningVertical_verticalShift]
    using hp

theorem repair_kernelCost_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b : ℤ}
    {ω ω' : Config 1} {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (hp : IsLayeredWalk L a b p) (h : ∀ e : Edge 1, a ≤ layerOf L e → layerOf L e < b → ω e = ω' e)
    :
    kernelCost μ t ω p = kernelCost μ t ω' p := by
  unfold kernelCost
  congr 2
  apply walkCost_congr
  intro e he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  subst e
  exact h _ (hp.1 _ hd).2.1 (hp.1 _ hd).2.2

theorem repair_kernelCost_shiftWalk {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b y w : ℤ}
    (s : ℤ) (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    kernelCost μ t ω (repairShiftWalk s p) = kernelCost μ t (translate (vtx 0 s) ω) p := by
  have hdisp : cutSite L b (w + s) - cutSite L a (y + s) =
      cutSite L b w - cutSite L a y := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [cutSite, vtx, Prod.snd_sub, Pi.sub_apply]
      omega
  unfold kernelCost
  rw [hdisp]
  congr 2
  rw [← walkCost_map_latticeShift]
  simp only [repairShiftWalk, walkCost, Walk.darts_copy]

theorem repair_kernelCost_append {μ : PtNorm 1} {t : ℝ} {ω : Config 1} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v) :
    kernelCost μ t ω (p.append q) = kernelCost μ t ω p + kernelCost μ t ω q := by
  simp only [kernelCost, walkCost_append, NNReal.coe_add, kernelPrice, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Int.cast_sub]
  ring

private theorem repair_translate_cancel (w : ℤ) (ω : Config 1) :
    translate (vtx 0 w) (translate (vtx 0 (-w)) ω) = ω := by
  rw [translate_translate, show vtx 0 w + vtx 0 (-w) = 0 by
    apply Prod.ext
    · rfl
    · funext j
      exact add_neg_cancel w, translate_zero]

private theorem repair_kernelCost_shift_translate {μ : PtNorm 1} {t : ℝ} {L : ℕ} {a b y w : ℤ}
    (s : ℤ) (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    kernelCost μ t (translate (vtx 0 (-s)) ω) (repairShiftWalk s p) = kernelCost μ t ω p := by
  rw [repair_kernelCost_shiftWalk, repair_translate_cancel]

private theorem repair_kernelCost_copy {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {u v u' v' : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u = u') (hv : v = v') :
    kernelCost μ t ω (p.copy hu hv) = kernelCost μ t ω p := by
  subst u' v'
  rw [Walk.copy_rfl_rfl]

/-- In the translated field the three pieces form a full walk of the same kernel cost.
The support relations identify the original pieces and the cut height at which repair takes place.
-/
theorem repair_optionWalk_glue {μ : PtNorm 1} {t : ℝ} {L d : ℕ} {pr : LayerProblem}
    {i : ℕ} {κ : OptionKind} (hL : 1 ≤ L) (hi : i < pr.m) (ω aux : Config 1)
    (W : OptionWalk L d pr.m i κ) :
    let a := boolShift d κ.dispCut
    let s := a + boolShift d κ.dispNext
    let Ω := repairOptionField L t d i κ ω aux
    ∃ π : (latticeGraph 1).Walk (cutSite L 0 W.y₀) (cutSite L pr.m (W.y₃ + s)),
      IsLayeredWalk L 0 pr.m π ∧ walkCutHeight L i π = W.y₁ ∧
      (∀ z ∈ W.pre.support, z ∈ π.support) ∧
      (∀ z ∈ W.mid.support, z + vtx 0 a ∈ π.support) ∧
      (∀ z ∈ W.post.support, z + vtx 0 s ∈ π.support) ∧
      kernelCost μ t Ω π = kernelCost μ t ω W.pre +
        kernelCost μ t (κ.field L t d i ω aux) W.mid + kernelCost μ t ω W.post := by
  dsimp only
  let a := boolShift d κ.dispCut
  let s := a + boolShift d κ.dispNext
  let Ω := repairOptionField L t d i κ ω aux
  have hm : cutSite L i (W.y₁ - a + a) = cutSite L i W.y₁ := by rw [sub_add_cancel]
  have hs : cutSite L ((i : ℤ) + 1) (W.y₂ - boolShift d κ.dispNext + s) =
      cutSite L ((i : ℤ) + 1) (W.y₂ + a) := by
    congr 1
    dsimp only [s]
    omega
  let mid := (repairShiftWalk a W.mid).copy hm rfl
  let post := (repairShiftWalk s W.post).copy hs rfl
  have hmid := repair_shiftWalk_layered a W.mid W.mid_layered
  have hpost := repair_shiftWalk_layered s W.post W.post_layered
  have hm' : IsLayeredWalk L i ((i : ℤ) + 1) mid := by
    simpa only [mid, IsLayeredWalk, Walk.darts_copy, Nat.cast_add, Nat.cast_one] using hmid
  have hs' : IsLayeredWalk L ((i : ℤ) + 1) pr.m post := by
    simpa only [post, IsLayeredWalk, Walk.darts_copy, Nat.cast_add, Nat.cast_one] using hpost
  have htail := hm'.append (by omega) (by omega : (i : ℤ) + 1 ≤ pr.m) hs'
  refine ⟨W.pre.append (mid.append post), W.pre_layered.append (by omega) (by omega) htail,
    walkCutHeight_eq_of_append hL _ _ W.pre_layered htail, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl hz)
  · intro z hz
    apply (Walk.mem_support_append_iff _ _).mpr
    apply Or.inr
    apply (Walk.mem_support_append_iff _ _).mpr
    apply Or.inl
    simp only [mid, Walk.support_copy, repair_shiftWalk_support]
    exact List.mem_map_of_mem hz
  · intro z hz
    apply (Walk.mem_support_append_iff _ _).mpr
    apply Or.inr
    apply (Walk.mem_support_append_iff _ _).mpr
    apply Or.inr
    simp only [post, Walk.support_copy, repair_shiftWalk_support]
    exact List.mem_map_of_mem hz
  · change kernelCost μ t Ω _ = _
    have hpreCost := repair_kernelCost_congr (μ := μ) (t := t) W.pre W.pre_layered
      (fun e _ hhi => repair_optionField_pre L t d i κ ω aux e hhi)
    have hmidCost := repair_kernelCost_congr (μ := μ) (t := t) mid hm' (ω := Ω)
      (fun e hlo hhi => repair_optionField_mid L t d i κ ω aux e (by omega))
    have hpostCost := repair_kernelCost_congr (μ := μ) (t := t) post hs' (ω := Ω)
      (fun e hlo _ => repair_optionField_post L t d i κ ω aux e (by omega))
    rw [repair_kernelCost_append, repair_kernelCost_append, hpreCost, hmidCost, hpostCost,
    add_assoc]
    simp only [mid, post, repair_kernelCost_copy]
    rw [repair_kernelCost_shift_translate a (κ.field L t d i ω aux) W.mid,
      repair_kernelCost_shift_translate s ω W.post]

end FPPCurvature
