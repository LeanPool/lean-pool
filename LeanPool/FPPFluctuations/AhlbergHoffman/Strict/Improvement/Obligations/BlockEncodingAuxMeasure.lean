/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPairAuxBasic

/-! Measurability of the block encoding. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
open WorldLawIndep

variable (U : PrivateField) (Λ : Type)

/-- Reassemble the physical weights and private inputs from tagged site samples. -/
noncomputable def readSites (a : Site U Λ → Val U) : World U Λ :=
  (fun e => Sum.elim id (fun _ => 0) (a (.inl e)),
    fun l => (fun i => Sum.elim (fun _ => RoadFieldPair.fallback U i) id (a (.inr (l, .inl i))),
      fun e => Sum.elim id (fun _ => 0) (a (.inr (l, .inr e)))))

theorem measurable_readSites :
    letI := U.sampleMeasurable
    Measurable (readSites U Λ) := by
  let := U.sampleMeasurable
  refine (measurable_pi_iff.mpr fun e => ?_).prodMk (measurable_pi_iff.mpr fun l => ?_)
  · exact (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
  · exact (measurable_pi_iff.mpr fun i =>
      (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.mpr fun e =>
        (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _))

theorem readSites_siteVal (x : World U Λ) : readSites U Λ (siteVal U Λ x) = x := rfl

/-- The independent one-coordinate laws determine the world law, even for nonstandard private sample
spaces.
-/
theorem measurePreserving_of_sites {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (P : Measure Config) [IsProbabilityMeasure P]
    (hP : iIndepFun (fun (e : Edge) (ω : Config) => ω e) P)
    (ψ : Ω → World U Λ)
    (hm : letI := U.sampleMeasurable; Measurable ψ)
    (hi : letI := U.sampleMeasurable
      iIndepFun (fun c q => siteVal U Λ (ψ q) c) ν)
    (hl : letI := U.sampleMeasurable
      ∀ c, ν.map (fun q => siteVal U Λ (ψ q) c) =
        (worldLaw P U Λ).map (fun x => siteVal U Λ x c)) :
    letI := U.sampleMeasurable
    MeasurePreserving ψ ν (worldLaw P U Λ) := by
  let := U.sampleMeasurable
  have hmE : Measurable (siteVal U Λ) := measurable_pi_iff.mpr fun c => measurable_siteVal c
  have hs := hi.map_fun_eq_infinitePi_map (fun c => (measurable_siteVal c).comp hm)
  have ht := (iIndepFun_siteVal P hP U Λ).map_fun_eq_infinitePi_map
    (fun c => measurable_siteVal c)
  have hls : (fun c => ν.map (fun q => siteVal U Λ (ψ q) c)) =
      (fun c => (worldLaw P U Λ).map (fun x => siteVal U Λ x c)) := funext hl
  simp only [Function.comp_def] at hs
  rw [hls] at hs
  have he : ν.map (siteVal U Λ ∘ ψ) = (worldLaw P U Λ).map (siteVal U Λ) := hs.trans ht.symm
  have hd := congrArg (fun m => m.map (readSites U Λ)) he
  rw [Measure.map_map (measurable_readSites U Λ) (hmE.comp hm),
    Measure.map_map (measurable_readSites U Λ) hmE] at hd
  refine ⟨hm, ?_⟩
  simp only [Function.comp_def, readSites_siteVal] at hd
  change ν.map ψ = (worldLaw P U Λ).map id at hd
  rwa [Measure.map_id] at hd

end AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
