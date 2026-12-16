/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Typical
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Shell
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API

/-! Counting failures of the match input among radii passing the shell test. -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- Each of the four original-sample radius tests can discard one quarter of the allowed
fraction, once the simultaneous estimates and the encounters hold. -/
theorem typA_match_failures_le
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D σ σ' b : ℝ) (o ō : Site) (z : PairSample)
    (hk : 0 < k) (hh₀ : 0 ≤ h₀) :
    let L := k ^ 19
    let d := respShift μ k t
    let n : ℝ := (k : ℝ) ^ 20
    let ρ := Cpl * Real.log n ^ Bpl
    let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
    let R := markRadii h₀ k
    let p (e : Bool) := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let s (e : Bool) := pairSite o ō e
    let ω (e : Bool) := sampleOf e z
    let A (e : Bool) (j : ℕ) := RadiusPasses μ t L 0 (p e).m
      (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e)) σ D₀ (1 / 16) 4 (2 ^ j)
      (siteVertex L d (s e)) (primaryField (ω e))
    let A' (e : Bool) (j : ℕ) := RadiusPasses μ t L 0 (p e).m
      (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p e)) σ' D₀ (b / 10) 4 (2 ^ j)
      (siteVertex L d (s e)) (primaryField (ω e))
    (∀ e : Bool, (1 - (1 / 200 : ℝ) / 4) * I.card ≤ ((I.filter (A e)).card : ℝ)) →
    (∀ e : Bool, (1 - (1 / 200 : ℝ) / 4) * I.card ≤ ((I.filter (A' e)).card : ℝ)) →
    (∀ e : Bool,
      (∀ J : Cls, (∃! W : FullWalk L (p e).m, IsLexOptimal μ t L (p e) J (ω e) W) ∧
        levelMin μ t L (p e) J (primaryField (ω e)) ≠ ⊥ ∧
        levelMin μ t L (p e) J (primaryField (ω e)) ≠ ⊤) ∧
      ArraysAttained μ t L (p e) (ω e)) →
    (∀ e : Bool,
      OptionFloor μ t L d (p e) (s e) (ρ * scaleR μ L t) (ω e) ∧
      LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t) (primaryField (ω e)) ∧
      (∀ κ : OptionKind, κ.IsAdmissible (siteCell d (s e).2) →
        LayerEndsAt μ t L (n ^ 4) (ρ * scaleR μ L t) (ρ * scaleW μ L t)
          (κ.field L t d (s e).1 (primaryField (ω e)) (auxField (ω e))))) →
    (∀ e : Bool, IsEncounter μ t L 0 (p e).m (problemInitPrice μ t (p e)) (problemFinalPrice μ t (p
    e))
      ρ 0 (s e).1 ((s e).2 * d) (primaryField (ω e))) →
    (∀ r ∈ R, z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r →
      ∀ e : Bool, CenterBound μ t L d (p e) (s e) r D₁ (ω e)) →
    ((R.filter fun r => z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r ∧
      ¬ MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D (min 1 σ) (min 1 σ') b r o ō
      z).card
      : ℝ) ≤ 1 / 200 * R.card := by
  dsimp only
  intro hA hB hAtt hEst hEnc hCenter
  let L := k ^ 19
  let R := markRadii h₀ k
  let I := radiiExps (k ^ 20) L (h₀ / 8) (h₀ / 4)
  let Bad (r : ℕ) := z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r ∧
    ¬ MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D (min 1 σ) (min 1 σ') b r o ō z
  have hI : I.image (fun j => 2 ^ j * L) = R := typA_markRadii_image h₀ hh₀ hk
  have hpos : 0 < L := pow_pos hk _
  have hinj : Function.Injective (fun j : ℕ => 2 ^ j * L) := fun _ _ he =>
    Nat.pow_right_injective (by decide : 1 < 2) (mul_right_cancel₀ hpos.ne' he)
  change ((R.filter Bad).card : ℝ) ≤ (1 / 200 : ℝ) * R.card
  rw [← hI, Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]
  refine typA_filter_four I (1 / 200) _ _ _ _ _ (hA false) (hB false) (hA true) (hB true) ?_
  intro j hj haf hbf hat hbt hbad
  have hr : 2 ^ j * L ∈ R := hI ▸ Finset.mem_image_of_mem _ hj
  apply hbad.2
  apply typA_matchInput_of_radius_tests μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    (min 1 σ) (min 1 σ') b o ō z j hr hbad.1
  intro e
  obtain ⟨hf, he, hem⟩ := hEst e
  refine ⟨(hAtt e).1, hf, he, hem, hCenter _ hr hbad.1 e, hEnc e, ?_, ?_, (hAtt e).2⟩
  · cases e
    · exact radiusSharesEdges_of_le _ _ _ _ _ _ _ (min_le_right 1 σ) le_rfl le_rfl _ _ _ _ haf.2
    · exact radiusSharesEdges_of_le _ _ _ _ _ _ _ (min_le_right 1 σ) le_rfl le_rfl _ _ _ _ hat.2
  · cases e
    · exact radiusDiameter_of_le _ _ _ _ _ _ _ (min_le_right 1 σ') le_rfl le_rfl _ _ _ _ hbf.1
    · exact radiusDiameter_of_le _ _ _ _ _ _ _ (min_le_right 1 σ') le_rfl le_rfl _ _ _ _ hbt.1

end FPPCurvature
