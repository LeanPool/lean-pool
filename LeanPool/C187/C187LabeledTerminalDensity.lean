/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalForm
import all LeanPool.C187.C187DensePhysicalForm
import LeanPool.C187.C187CoordinateReindex
import LeanPool.C187.C187FreeHeatFourier
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Topology.Homeomorph.Lemmas

/-! Bounded continuous terminals with exact pointwise species signs are dense
in the physical antisymmetric L² sector. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M

private theorem continuous_katoEuclideanCoordinates (L : ℕ) :
    Continuous (katoEuclideanEquiv L : KatoConfiguration L → KatoEuclideanConfiguration L) := by
  let A := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin L)
  let B := (Homeomorph.sumPiEquivProdPi (Fin L) (Fin L) (fun _ => ℝ)).symm
  have hA : Continuous (A : KatoConfiguration L → (Fin L → ℝ) × (Fin L → ℝ)) := by
    change Continuous (fun a : KatoConfiguration L =>
      ((fun i => (a i).1), (fun i => (a i).2)))
    exact (continuous_pi fun i => (continuous_apply i).fst).prodMk
      (continuous_pi fun i => (continuous_apply i).snd)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin L ⊕ Fin L => ℝ)).comp
    (B.continuous.comp hA)

/-- Every physical sector state lies in the L² closure of the bounded,
continuous, integrable terminal data admitted by the uncut heat pairing. -/
theorem mem_closure_labeledTerminalStates {u : State}
    (hu : ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x) :
    u ∈ closure {v : State | ∃ F : Z → ℝ, Continuous F ∧
      (∃ a : ℝ, ∀ z, |F z| ≤ a) ∧ Integrable F ∧
      SeparatelyAntisymmetric (fun x : X => F (labeledPositions x)) ∧
      ((v : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))} := by
  let s : Set State :=
    {v | ∃ f : X → ℝ, ⇑v =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  let R := particleAxisReindex (N + M)
  let Q := katoEuclideanEquiv (N + M)
  let e : X ≃ᵐ Z := R.toHomeomorph.toMeasurableEquiv.trans Q.symm
  have he : MeasurePreserving e :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp R.measurePreserving
  have hcoord (x : X) : e x = labeledPositions x := by
    funext i
    apply Prod.ext
    · change particleAxisReindex (N + M) x (Sum.inl i) = x (i, 0)
      exact particleAxisReindex_inl x i
    · change particleAxisReindex (N + M) x (Sum.inr i) = x (i, 1)
      exact particleAxisReindex_inr x i
  have he' : Continuous (e.symm : Z → X) :=
    R.symm.continuous.comp (continuous_katoEuclideanCoordinates _)
  have hd : Dense s := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  have ha := mem_closure_image continuous_sectorAverage.continuousAt (hd u)
  rw [sectorAverage_fixes hu] at ha
  refine closure_mono ?_ ha
  rintro _ ⟨v, ⟨f, hf, hc, hs⟩, rfl⟩
  let P := sectorAverageRep f
  let F : Z → ℝ := P ∘ e.symm
  obtain ⟨hPs, hPc⟩ := sectorAverageRep_smooth_compact hs hc
  have hF : Continuous F := hPs.continuous.comp he'
  have hF₁ : Integrable F :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2
      (hPs.continuous.integrable_of_hasCompactSupport hPc)
  obtain ⟨a, hb⟩ := hPc.exists_bound_of_continuous hPs.continuous
  have hB (z : Z) : |F z| ≤ a := by
    simpa only [F, P, Function.comp_apply, Real.norm_eq_abs] using hb (e.symm z)
  have hFrep : (fun x : X => F (labeledPositions x)) = P := by
    funext x
    change P (e.symm (labeledPositions x)) = P x
    rw [← hcoord x, e.symm_apply_apply]
  refine ⟨F, hF, ⟨a, hB⟩, hF₁, ?_, ?_⟩
  · rw [hFrep]
    exact separatelyAntisymmetric_sectorAverageRep f
  · rw [hFrep]
    exact sectorAverage_ae hf

end C187.PassB
