/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Coupling
import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.MeasureTheory.Order.Lattice

/-! Stationarity and the affine change of units at the joining column (pl:3212–3215). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPCurvature

/-- The normalized cost at a join index, before taking its infimum. -/
noncomputable def matchProfileField (μ : PtNorm 1) (k m : ℕ) (t x : ℝ)
    (z : Config 1 × Config 1) (i : ℤ) : ℝ :=
  costField μ (k ^ 20) t z.1 i - x * ((i : ℝ) / scaleW μ ((k : ℝ)^20) t) +
    profileProcess μ k m t x z.2 i

private theorem match_translate_pair_preserving (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (h : ℤ) :
    MeasurePreserving (Prod.map id (translate (vtx 0 (-h)))) (P.prod P) (P.prod P) := by
  have ht := IsIIDWeights.measurePreserving_translate hP (vtx 0 (-h))
  exact ⟨measurable_id.prodMap ht.measurable,
    by rw [← Measure.map_prod_map P P measurable_id ht.measurable, Measure.map_id, ht.map_eq]⟩

private theorem match_field_affine (μ : PtNorm 1) (k m : ℕ) (t x : ℝ) (z : Config 1 × Config 1)
    (i : ℤ) (hQ : 0 < scaleR μ ((k : ℝ) ^ 20) t) :
    let n := k ^ 20
    let N := m * k ^ 19
    let p := deriv (slopeCost μ) t
    let q := respTilt μ k t x
    let Q := scaleR μ ((k : ℝ)^20) t
    let h := round (((k : ℝ)^20) * t)
    let d := ((k : ℝ)^20) * dualSlopeCost μ p - x * h / Q
    matchProfileField μ k m t x z i =
      (matchJoinedAt n N q (Prod.map id (translate (vtx 0 (-h))) z) (h + i) -
        (corLinearExit 0 N q 0 z.2).toReal - d) / Q := by
  dsimp only [matchProfileField]
  let n := k ^ 20
  let N := m * k ^ 19
  let p := deriv (slopeCost μ) t
  let q := respTilt μ k t x
  let Q := scaleR μ ((k : ℝ)^20) t
  let h := round (((k : ℝ)^20) * t)
  let d := ((k : ℝ)^20) * dualSlopeCost μ p - x * h / Q
  have he := corLinearExit_translate_height 0 N (-h) q (h + i) z.2
  simp only [corVtx, zero_mul, sub_zero, show h + i + -h = i by abel] at he
  have hnr : (n : ℝ) = (k : ℝ)^20 := Nat.cast_pow _ _
  have hW : scaleW μ ((k : ℝ)^20) t = Q ^ 2 := rfl
  change costField μ n t z.1 i - x * ((i : ℝ) / scaleW μ ((k : ℝ)^20) t) +
      profileProcess μ k m t x z.2 i =
    (matchJoinedAt n N q (Prod.map id (translate (vtx 0 (-h))) z) (h + i) -
      (corLinearExit 0 N q 0 z.2).toReal - d) / Q
  unfold costField profileProcess matchJoinedAt
  change _ = ((stripTime 0 n z.1 (vtx 0 0) (vtx n (h + i))).toReal -
    q * ((h + i : ℤ) : ℝ) + (corLinearExit 0 N q (h + i) (translate (vtx 0 (-h)) z.2)).toReal -
    (corLinearExit 0 N q 0 z.2).toReal - d) / Q
  rw [hnr, hW, he]
  change ((stripTime 0 n z.1 (vtx 0 0) (vtx n (h + i))).toReal -
      ((k : ℝ)^20) * dualSlopeCost μ p - p * ((h + i : ℤ) : ℝ)) / Q -
      x * ((i : ℝ) / Q ^ 2) +
      ((corLinearExit 0 N q i z.2).toReal - (corLinearExit 0 N q 0 z.2).toReal) / Q = _
  unfold d q respTilt
  change _ = ((stripTime 0 n z.1 (vtx 0 0) (vtx n (h + i))).toReal -
      (p + x / Q) * ((h + i : ℤ) : ℝ) +
      (corLinearExit 0 N (p + x / Q) i z.2).toReal -
      (corLinearExit 0 N (p + x / Q) 0 z.2).toReal -
      (((k : ℝ)^20) * dualSlopeCost μ p - x * h / Q)) / Q
  simp only [Int.cast_add]
  have hQ' : Q ≠ 0 := hQ.ne'
  field_simp [hQ']
  ring

/-- The full normalized infimum represents the joined strip mean after the profile's additive
constant is removed. The normalization is used only at the lengths of the response window. -/
theorem match_profile_mean_untruncated_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (k m : ℕ) (t x tq κ : ℝ) (hκ : 0 < κ)
    (hq : deriv (slopeCost μ) tq = respTilt μ k t x)
    (hgap : |deriv (slopeCost μ) tq| ≤ μ.val (pt2 0 1) - κ)
    (hn : 2 ≤ k ^ 20) (hN : 2 ≤ m * k ^ 19) (hQ : 0 < scaleR μ ((k : ℝ) ^ 20) t)
    (hV : Integrable (fun z => ⨅ y : ℤ, matchJoinedAt (k ^ 20) (m * k ^ 19) (respTilt μ k t x) z y)
    (P.prod P))
    (hE : Integrable (fun ω => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) 0
    ω).toReal) P) :
    let q := respTilt μ k t x
    let Q := scaleR μ ((k : ℝ)^20) t
    let d := ((k : ℝ)^20) * dualSlopeCost μ (deriv (slopeCost μ) t) -
      x * (round (((k : ℝ)^20) * t) : ℤ) / Q
    let V (z : Config 1 × Config 1) := ⨅ y : ℤ, matchJoinedAt (k ^ 20) (m * k ^ 19) q z y
    let E (ω : Config 1) := (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) q 0 ω).toReal
    let U (z : Config 1 × Config 1) := ⨅ i : ℤ, matchProfileField μ k m t x z i
    (∀ᵐ z ∂(P.prod P), BddBelow (range (matchProfileField μ k m t x z))) ∧
      Integrable U (P.prod P) ∧
      ∫ z, U z ∂(P.prod P) = ((∫ z, V z ∂(P.prod P)) - ∫ ω, E ω ∂P - d) / Q := by
  dsimp only
  let n := k ^ 20
  let N := m * k ^ 19
  let q := respTilt μ k t x
  let Q := scaleR μ ((k : ℝ)^20) t
  let h := round (((k : ℝ)^20) * t)
  let d := ((k : ℝ)^20) * dualSlopeCost μ (deriv (slopeCost μ) t) - x * h / Q
  let V (z : Config 1 × Config 1) := ⨅ y : ℤ, matchJoinedAt n N q z y
  let E (ω : Config 1) := (corLinearExit 0 N q 0 ω).toReal
  let U (z : Config 1 × Config 1) := ⨅ i : ℤ, matchProfileField μ k m t x z i
  let T := Prod.map (id : Config 1 → Config 1) (translate (vtx 0 (-h)))
  have hT : MeasurePreserving T (P.prod P) (P.prod P) := match_translate_pair_preserving F P hP h
  have hb : ∀ᵐ z ∂(P.prod P), BddBelow (range (matchJoinedAt n N q (T z))) :=
    hT.quasiMeasurePreserving.ae (match_joined_ae_bddBelow_of_useful F hU P hP μ hμ tq q κ hκ
      (by change |respTilt μ k t x| ≤ _; rwa [← hq]) n N hn hN)
  have he : ∀ᵐ z ∂(P.prod P), BddBelow (range (matchProfileField μ k m t x z)) ∧
      U z = (V (T z) - E z.2 - d) / Q := by
    filter_upwards [hb] with z hz
    let A : ℝ ≃o ℝ := (OrderIso.addRight (-E z.2 - d)).trans (OrderIso.divRight₀ Q hQ)
    have hA (b : ℝ) : A b = (b - E z.2 - d) / Q := by
      change ((b + (-E z.2 - d)) / Q) = _
      congr 1
      ring
    let f (i : ℤ) := matchJoinedAt n N q (T z) i
    have hfield (i : ℤ) : matchProfileField μ k m t x z i = A (f (i + h)) := by
      rw [hA, add_comm i h]
      exact match_field_affine μ k m t x z i hQ
    have hbr : BddBelow (range fun i : ℤ => f (i + h)) := hz.mono
      (by rintro _ ⟨i, rfl⟩; exact mem_range_self (i + h))
    constructor
    · obtain ⟨b, hb⟩ := hbr
      exact ⟨A b, by rintro _ ⟨i, rfl⟩; rw [hfield]; exact A.monotone (hb (mem_range_self i))⟩
    · change (⨅ i : ℤ, matchProfileField μ k m t x z i) = _
      simp_rw [hfield]
      have hshift : (⨅ i : ℤ, f (i + h)) = ⨅ i : ℤ, f i := (Equiv.addRight h).iInf_comp
      rw [← A.map_ciInf hbr, hshift]
      exact hA _
  have hVi : Integrable (V ∘ T) (P.prod P) := hT.integrable_comp_of_integrable hV
  have hEprod : MeasurePreserving (Prod.snd : Config 1 × Config 1 → Config 1) (P.prod P) P :=
    measurePreserving_snd
  have hEi : Integrable (E ∘ Prod.snd : Config 1 × Config 1 → ℝ) (P.prod P) :=
    hEprod.integrable_comp_of_integrable hE
  have hVmean : (∫ z, V (T z) ∂(P.prod P)) = ∫ z, V z ∂(P.prod P) := by
    rw [← integral_map hT.measurable.aemeasurable
      (show AEStronglyMeasurable V ((P.prod P).map T) by rw [hT.map_eq]; exact
      hV.aestronglyMeasurable),
      hT.map_eq]
  have hEmean : (∫ z : Config 1 × Config 1, E z.2 ∂(P.prod P)) = ∫ ω, E ω ∂P := by
    rw [← integral_map hEprod.measurable.aemeasurable
      (show AEStronglyMeasurable E ((P.prod P).map Prod.snd) by rw [hEprod.map_eq]; exact
      hE.aestronglyMeasurable),
      hEprod.map_eq]
  change (∀ᵐ z ∂(P.prod P), BddBelow (range (matchProfileField μ k m t x z))) ∧
    Integrable U (P.prod P) ∧
      ∫ z, U z ∂(P.prod P) = ((∫ z, V z ∂(P.prod P)) - ∫ ω, E ω ∂P - d) / Q
  refine ⟨he.mono fun _ hz => hz.1, ((hVi.sub hEi).sub (integrable_const d)).div_const Q |>.congr
    (he.mono fun _ hz => hz.2.symm), ?_⟩
  have h₁ : (∫ z, V (T z) - E z.2 ∂(P.prod P)) =
      (∫ z, V (T z) ∂(P.prod P)) - ∫ z : Config 1 × Config 1, E z.2 ∂(P.prod P) :=
    integral_sub hVi hEi
  have h₂ : (∫ z, V (T z) - E z.2 - d ∂(P.prod P)) =
      (∫ z, V (T z) - E z.2 ∂(P.prod P)) - ∫ _ : Config 1 × Config 1, d ∂(P.prod P) :=
    integral_sub (hVi.sub hEi) (integrable_const d)
  rw [integral_congr_ae (he.mono fun _ hz => hz.2), integral_div, h₂, h₁, hVmean, hEmean,
    integral_const, probReal_univ, one_smul]

end FPPCurvature
