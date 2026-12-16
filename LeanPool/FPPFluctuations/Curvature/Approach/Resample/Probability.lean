/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Ends
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Bounds
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Ends
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The probability of irregular radii at a fixed fine location (pl:4167–4170). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

section


variable
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (lam₁ lam₂ υ A₀ : ℝ) (T₀ : ℕ) (D₀ : ℝ)
    (δ Cp Bp c₁ uStar ε Cε a Z Cf Ce vc wc : ℝ)
    (hδ : 0 < δ) (hCf : 0 < Cf) (hCe : 0 < Ce) (k : ℕ) (t : ℝ)
    (T : ℕ) (hT_def : T = T₀ + 2) (Creg D : ℝ)

variable (hFreq :
      ∀ (i : ℤ) (h : ℝ) (H : ℕ → Set (Edge 1)),
        let P := Measure.infinitePi fun _ : Edge 1 => F
        let R := radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂
        P.prod P {q : Config 1 × Config 1 |
          (δ / 40) * (R.card : ℝ) < ((R.filter fun j =>
            ENNReal.ofReal Z < shellZ μ t h (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
              c₁ uStar ε Cε (a + a) i ((2 : ℝ) ^ j * (k ^ 19))
              (refill (H j) q.1 q.2)).card : ℝ)} ≤
          ENNReal.ofReal (Cf * ((k ^ 20 : ℕ) : ℝ) ^ (-35 : ℝ)))

variable (he :
      P (encounterLayerEnds μ k t Cp Bp)ᶜ ≤ ENNReal.ofReal (Ce * ((k ^ 20 : ℕ) : ℝ) ^ (-36 : ℝ)))

include hP hδ hCf hCe hT_def hFreq he in
/-- At one fine location, combine the old test and the conditional refill test. -/
theorem resample_site_probability (i h i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (hk₂ : 2 ≤ k) :
    let compBound (v : ℝ) := v * (1 + Z) ^ v
    let CD := max (compBound vc + 2) (max (compBound wc + 1) (D + 1))
    let Cs := (Ce + Cf) + (δ / 40)⁻¹ * (Cf + 2 * Ce)
    let L := k ^ 19
    let n := k ^ 20
    let R := radiiExps n L lam₁ lam₂
    let Rstar := 2 * (n : ℝ) ^ (1 - lam₁ + υ)
    let Pstar := Real.log (n : ℝ) ^ A₀
    let ρ (j : ℕ) := (2 : ℕ) ^ j
    let End := translate (vtx (i * L) 0) ⁻¹' encounterLayerEnds μ k t Cp Bp
    let Test (j : ℕ) (ω : Config 1) :=
      shellZ μ t ((h : ℝ) - t * (i * (L : ℝ))) (k ^ 19)
        (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε (a + a) i
        ((2 : ℝ) ^ j * (k : ℝ) ^ 19) ω ≤ ENNReal.ofReal Z
    let G (j : ℕ) : Set (Config 1) := {ω |
      CylinderConnections μ t L (ρ j) T D Creg CD (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h) ω ∧
      CylinderLowerBounds μ t L (ρ j) T D Creg CD (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h) ω}
    let _H (j : ℕ) := resampleCylinderEdges μ t L (ρ j) T D (gridCut (ρ j) i) (gridHeight μ t L (ρ
      j) i h)
    let Old (j : ℕ) (ω : Config 1) :=
      (∀ (J : Fin 2) y w (π : (latticeGraph 1).Walk (cutSite L i₀ y) (cutSite L i₁ w)),
        IsEncounterWalk μ t L i₀ i₁ (f J) (g J) Pstar Rstar i h ω π →
        WalkControlled μ t ω ((gridCut (ρ j) i - 30 * T * ρ j) * L)
          ((gridCut (ρ j) i + 30 * T * ρ j) * L) (cutSite L (gridCut (ρ j) i) (gridHeight μ t L (ρ
            j) i h))
          (Creg * scaleW μ (ρ j * L) t) (Creg * scaleR μ (ρ j * L) t) π) ∧
      ∀ (J : Fin 2) y w (π : (latticeGraph 1).Walk (cutSite L i₀ y) (cutSite L i₁ w)),
        IsPassTestWalk μ t L i₀ i₁ (f J) (g J) 1 D₀ T₀ (ρ j) (cutSite L i h) ω π →
        WalkControlled μ t ω ((gridCut (ρ j) i - T * ρ j) * L) ((gridCut (ρ j) i + T * ρ j) * L)
          (cutSite L (gridCut (ρ j) i) (gridHeight μ t L (ρ j) i h))
          ((D₀ + 2) * scaleW μ (ρ j * L) t) (Creg * scaleR μ (ρ j * L) t) π ∧
        ∀ v w : ℤ, gridCut (ρ j) i - T * ρ j ≤ v → v ≤ gridCut (ρ j) i + T * ρ j →
          gridCut (ρ j) i - T * ρ j ≤ w → w ≤ gridCut (ρ j) i + T * ρ j → |v - w| ≤ ρ j →
          |lineOffset t 0 (cutSite L v (walkCutHeight L v π) - cutSite L w (walkCutHeight L w π))| ≤
            Creg * ((|((v - w : ℤ) : ℝ)| + 1) / ρ j) ^ (1 / 20 : ℝ) * scaleW μ (ρ j * L) t
    (∀ (j : ℕ), j ∈ R → ∀ ω ∈ End, Test j ω → Old j ω ∧ ω ∈ G j) →
    open scoped Classical in
    P {ω | δ * (R.card : ℝ) <
      ((R.filter fun j => ¬ IsRegularRadius F μ t L i₀ i₁ f g (Real.log (n : ℝ) ^ A₀)
        (2 * (n : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ (1 / 20) Creg D CD (2 ^ j) i h ω).card : ℝ)} ≤
      ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ)) := by
  classical
  intro compBound CD Cs L n R Rstar Pstar ρ End Test G H Old hgood
  have hLaw := IsIIDWeights.eq_infinitePi hP
  let d := δ / 40
  let P₀ := Measure.infinitePi fun _ : Edge 1 => F
  have hP₀ : P = P₀ := hLaw
  have hn : 2 ≤ n := hk₂.trans (le_self_pow₀ (by omega) (by decide))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hEndM : MeasurableSet End := (measurable_translate _) (resample_measurableSet_layerEnds ..)
  have hEndB : P₀ Endᶜ ≤ ENNReal.ofReal (Ce * (n : ℝ) ^ (-36 : ℝ)) := by
    have hp := IsIIDWeights.measurePreserving_translate hP (vtx (i * L) 0)
    rw [← hP₀]
    change P ((translate (vtx (i * L) 0) ⁻¹' encounterLayerEnds μ k t Cp Bp)ᶜ) ≤ _
    rw [← preimage_compl, hp.measure_preimage (resample_measurableSet_layerEnds
      ..).compl.nullMeasurableSet]
    exact he
  have hFreq' (H' : ℕ → Set (Edge 1)) :
      P₀.prod P₀ {q | d * (R.card : ℝ) <
        ((R.filter fun j => ¬ Test j (refill (H' j) q.1 q.2)).card : ℝ)} ≤
        ENNReal.ofReal (Cf * (n : ℝ) ^ (-35 : ℝ)) := by
    simpa only [Test, not_le] using hFreq i (h - t * (i * (L : ℝ))) H'
  have hGM (j : ℕ) (_hj : j ∈ R) : MeasurableSet (G j) :=
    resample_measurableSet_cylinderGood μ t L (ρ j) T D Creg CD (gridCut (ρ j) i)
      (gridHeight μ t L (ρ j) i h)
  have hRcard : (R.card : ℝ) ≤ 2 * n := by
    have hRsub : R ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
    have hh := (Finset.card_le_card hRsub).trans_eq (Finset.card_range _)
    have h' : (R.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hh
    linarith only [h', hn₁]
  rw [hP₀]
  exact resample_local_bad_le F R H G Old Test
    (fun j => IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ (1 / 20) Creg D CD (ρ j) i h)
    End hGM hEndM hgood (fun j ω hO hG hcond => by
      have hTZ : (T : ℤ) = (T₀ : ℤ) + 2 := by exact_mod_cast hT_def
      exact ⟨by simpa only [hTZ] using hO.1, by simpa only [hTZ] using hO.2,
        by simpa only [hT_def] using hG.1, by simpa only [H, G, hT_def] using hcond⟩)
    n hn₁ hRcard δ Ce Cf hδ hCe hCf hEndB (by
      intro H'
      refine (measure_mono ?_).trans (hFreq' H')
      intro q hq
      simp only [Set.mem_ofPred_eq] at hq ⊢
      refine hq.trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))
      exact (@Finset.filter_congr_decidable ℕ R
        (fun j => ¬ Test j (refill (H' j) q.1 q.2)) _ _).subset)


end

end FPPCurvature
