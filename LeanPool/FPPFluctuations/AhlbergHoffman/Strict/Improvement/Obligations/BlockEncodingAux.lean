/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockEncodingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockEncodingAuxMeasure

/-! The replicated road field and its shifts. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
open WorldLawIndep

/-- Combine labeled replicas of the weight field and the private sample field. -/
noncomputable def field (F : Measure ℝ≥0) [IsProbabilityMeasure F] (U : PrivateField)
    (b : ℤ) (phase : Plane → ℤ) : PrivateField :=
  RoadFieldPair.field (replica (weights F) b phase) (replica U b phase)

/-- Recover the label-indexed private inputs and weights from the combined field. -/
noncomputable def decode (F : Measure ℝ≥0) [IsProbabilityMeasure F] (U : PrivateField)
    (b : ℤ) (phase : Plane → ℤ)
    (q : Config × ((field F U b phase).Index → (field F U b phase).Sample)) : World U BlockLabel :=
  (q.1, fun l =>
    (fun i => RoadFieldPair.right (replica (weights F) b phase) (replica U b phase) (l, i)
      (q.2 (.inr (l, i))),
     fun e => RoadFieldPair.left (replica (weights F) b phase) (replica U b phase) (l, e)
      (q.2 (.inl (l, e)))))

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F] (U : PrivateField) (b : ℤ) (phase : Plane → ℤ)

/-- The private site indices are a permutation of the two summands of the encoding field. -/
def index : BlockLabel × (U.Index ⊕ Edge) → (field F U b phase).Index
  | (l, .inl i) => .inr (l, i)
  | (l, .inr e) => .inl (l, e)

theorem index_injective : Function.Injective (index F U b phase) := by
  rintro ⟨l, i | e⟩ ⟨l', i' | e'⟩ h <;> simp only [index] at h <;> cases h <;> rfl

/-- Decode and retag a sample using the summand specified by its coordinate. -/
noncomputable def clean : (field F U b phase).Index → Val U → Val U
  | .inl (l, e) => fun a => .inl (RoadFieldPair.left (replica (weights F) b phase) (replica U b
    phase) (l, e) a)
  | .inr (l, i) => fun a => .inr (RoadFieldPair.right (replica (weights F) b phase) (replica U b
    phase) (l, i) a)

theorem measurable_clean : letI := U.sampleMeasurable; ∀ j, Measurable (clean F U b phase j) := by
  let := U.sampleMeasurable
  rintro (⟨l, e⟩ | ⟨l, i⟩)
  · exact measurable_inl.comp (measurable_id.sumElim measurable_const)
  · exact measurable_inr.comp (measurable_const.sumElim measurable_id)

theorem measurable_decode :
    let := U.sampleMeasurable
    let := (field F U b phase).sampleMeasurable
    Measurable (decode F U b phase) := by
  let := U.sampleMeasurable
  let := (field F U b phase).sampleMeasurable
  let := (replica U b phase).sampleMeasurable
  let := (replica (weights F) b phase).sampleMeasurable
  exact measurable_fst.prodMk (measurable_pi_iff.mpr fun l =>
    (measurable_pi_iff.mpr fun i =>
      (measurable_const.sumElim measurable_id).comp ((measurable_pi_apply _).comp
        measurable_snd)).prodMk
    (measurable_pi_iff.mpr fun e =>
      (measurable_id.sumElim measurable_const).comp ((measurable_pi_apply _).comp measurable_snd)))

theorem independent_sites (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    let := U.sampleMeasurable
    let := (field F U b phase).sampleMeasurable
    iIndepFun (fun c q => siteVal U BlockLabel (decode F U b phase q) c)
      (P.prod (Measure.infinitePi (field F U b phase).law)) := by
  let := U.sampleMeasurable
  let V := field F U b phase
  let := V.sampleMeasurable
  let := V.probability
  have hp : iIndepFun (fun (e : Edge) (ω : Config) => (Sum.inl (ω e) : Val U)) P :=
    hP.1.comp (fun _ => Sum.inl) (fun _ => measurable_inl)
  have hi := iIndepFun_infinitePi (P := V.law) (measurable_clean F U b phase)
  have hr := hi.precomp (index_injective F U b phase)
  have hh := iIndepFun_sumElim_prod (fun e => measurable_inl.comp (measurable_pi_apply e))
    (fun j => (measurable_clean F U b phase _).comp (measurable_pi_apply _)) hp hr
  convert hh using 1
  funext c q
  rcases c with e | ⟨l, i | e⟩ <;> rfl

/-- The measure on tagged samples at a physical edge or a labeled coordinate. -/
noncomputable def siteLaw (c : Site U BlockLabel) :
    let := U.sampleMeasurable; Measure (Val U) :=
  let := U.sampleMeasurable
  match c with
  | .inl _ => F.map Sum.inl
  | .inr (_, .inl i) => (U.law i).map Sum.inr
  | .inr (_, .inr _) => F.map Sum.inl

omit [IsProbabilityMeasure F] in
theorem world_siteLaw (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (c : Site U BlockLabel) :
    let := U.sampleMeasurable
    (worldLaw P U BlockLabel).map (fun x => siteVal U BlockLabel x c) = siteLaw F U c := by
  let := U.sampleMeasurable
  let := U.probability
  let Q := (Measure.infinitePi U.law).prod P
  let M := Measure.infinitePi (fun _ : BlockLabel => Q)
  have hw (e : Edge) : MeasurePreserving (fun ω : Config => ω e) P F :=
    ⟨measurable_pi_apply e, (hP.2 e).map_eq⟩
  rcases c with e | ⟨l, i | e⟩
  · have hh := (hw e).comp (measurePreserving_fst (μ := P) (ν := M))
    change (P.prod M).map (Sum.inl ∘ (fun x => x.1 e)) = F.map Sum.inl
    exact (Measure.map_map measurable_inl hh.measurable).symm.trans
      (congrArg (fun m => m.map (Sum.inl : ℝ≥0 → Val U)) hh.map_eq)
  · have hh := (measurePreserving_eval_infinitePi U.law i).comp
      ((measurePreserving_fst (μ := Measure.infinitePi U.law) (ν := P)).comp
        ((measurePreserving_eval_infinitePi (fun _ : BlockLabel => Q) l).comp
          (measurePreserving_snd (μ := P) (ν := M))))
    change (P.prod M).map (Sum.inr ∘ (fun x => (x.2 l).1 i)) = (U.law i).map Sum.inr
    exact (Measure.map_map measurable_inr hh.measurable).symm.trans
      (congrArg (fun m => m.map (Sum.inr : U.Sample → Val U)) hh.map_eq)
  · have hh := (hw e).comp
      ((measurePreserving_snd (μ := Measure.infinitePi U.law) (ν := P)).comp
        ((measurePreserving_eval_infinitePi (fun _ : BlockLabel => Q) l).comp
          (measurePreserving_snd (μ := P) (ν := M))))
    change (P.prod M).map (Sum.inl ∘ (fun x => (x.2 l).2 e)) = F.map Sum.inl
    exact (Measure.map_map measurable_inl hh.measurable).symm.trans
      (congrArg (fun m => m.map (Sum.inl : ℝ≥0 → Val U)) hh.map_eq)

theorem input_siteLaw (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (c : Site U BlockLabel) :
    let := U.sampleMeasurable
    let := (field F U b phase).sampleMeasurable
    (P.prod (Measure.infinitePi (field F U b phase).law)).map
      (fun q => siteVal U BlockLabel (decode F U b phase q) c) = siteLaw F U c := by
  let := U.sampleMeasurable
  let V := field F U b phase
  let := V.sampleMeasurable
  let := V.probability
  rcases c with e | ⟨l, j⟩
  · have hh := (MeasurePreserving.mk (measurable_pi_apply e) (hP.2 e).map_eq).comp
      (measurePreserving_fst (μ := P) (ν := Measure.infinitePi V.law))
    change (P.prod (Measure.infinitePi V.law)).map (Sum.inl ∘ (fun q => q.1 e)) = F.map Sum.inl
    exact (Measure.map_map measurable_inl hh.measurable).symm.trans
      (congrArg (fun m => m.map (Sum.inl : ℝ≥0 → Val U)) hh.map_eq)
  · have hh := (measurePreserving_eval_infinitePi V.law (index F U b phase (l, j))).comp
      (measurePreserving_snd (μ := P) (ν := Measure.infinitePi V.law))
    have hc := measurable_clean F U b phase (index F U b phase (l, j))
    have he : (fun q => siteVal U BlockLabel (decode F U b phase q) (.inr (l, j))) =
        clean F U b phase (index F U b phase (l, j)) ∘
          (fun q => q.2 (index F U b phase (l, j))) := by
      cases j <;> rfl
    rw [he]
    calc
      _ = (V.law (index F U b phase (l, j))).map (clean F U b phase (index F U b phase (l, j))) :=
        (Measure.map_map hc hh.measurable).symm.trans
          (congrArg (fun m => m.map (clean F U b phase (index F U b phase (l, j)))) hh.map_eq)
      _ = _ := by
        cases j with
        | inl i =>
          change ((U.law i).map Sum.inr).map
            (fun a : Val U => Sum.inr (Sum.elim (fun _ => RoadFieldPair.fallback U i) id a)) =
              (U.law i).map Sum.inr
          exact Measure.map_map
            (g := fun a : Val U => Sum.inr (Sum.elim (fun _ : ℝ≥0 => RoadFieldPair.fallback U i) id
              a))
            (measurable_inr.comp (measurable_const.sumElim measurable_id)) measurable_inr
        | inr e =>
          change (F.map Sum.inl).map
            (fun a : Val U => Sum.inl (Sum.elim id (fun _ => (show ℝ≥0 from RoadFieldPair.fallback
              (weights F) e)) a)) =
              F.map Sum.inl
          exact Measure.map_map
            (g := fun a : Val U => Sum.inl (Sum.elim id
              (fun _ : U.Sample => (show ℝ≥0 from RoadFieldPair.fallback (weights F) e)) a))
            (measurable_inl.comp (measurable_id.sumElim measurable_const)) measurable_inl

theorem measurePreserving_decode (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    let := U.sampleMeasurable
    let := (field F U b phase).sampleMeasurable
    MeasurePreserving (decode F U b phase)
      (P.prod (Measure.infinitePi (field F U b phase).law)) (worldLaw P U BlockLabel) := by
  let := U.sampleMeasurable
  let := (field F U b phase).sampleMeasurable
  let := (field F U b phase).probability
  apply measurePreserving_of_sites U BlockLabel _ P hP.1 _
    (measurable_decode F U b phase) (independent_sites F U b phase P hP)
  intro c
  exact (input_siteLaw F U b phase P hP c).trans (world_siteLaw F U P hP c).symm

end AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
