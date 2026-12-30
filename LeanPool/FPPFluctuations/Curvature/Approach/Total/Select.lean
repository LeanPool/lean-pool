/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Integration
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Aggregate
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Failure
import LeanPool.FPPFluctuations.Curvature.Approach.Total.UnionBound
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Budget

/-! Selection of a radius passing both tests, followed by the finite covering estimate. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace FPPCurvature

open CurvatureVariance

open Classical in
private theorem encounter_card_attach_filter {ι : Type*} (R : Finset ι)
    (Q : ι → Prop) :
    (R.attach.filter fun b => Q b.val).card = (R.filter Q).card := by
  have ee := Finset.filter_attach Q R
  rw [← Finset.card_attach (s := R.filter Q), ← Finset.card_map
    (((Function.Embedding.refl ι).subtypeMap Finset.mem_of_mem_filter))]
  congr 1

open Classical in
theorem encounter_moment_of_test_cover {α ζ : Type*}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n j : ℕ) (hj : 1 ≤ j) (hn : (1 : ℝ) ≤ n) (ε β a CE CF CM : ℝ)
    (hε : 0 < ε) (ha : 0 < a) (hCE : 0 < CE) (hCF : 0 < CF) (hCM : 0 < CM)
    (hpower : 4 * β + ε / (2 * j) ≤ ε / j)
    (hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / (2 * j)))
    (R : Finset ℕ) (hR₁ : a * Real.log (n : ℝ) ≤ R.card)
    (hR₂ : (R.card : ℝ) ≤ (3 / Real.log 2) * Real.log (n : ℝ))
    (A : Finset α) (hAcard : A.card ≤ 12 * n ^ 5)
    (E : Config 1 → Finset α) (hEA : ∀ ω, E ω ⊆ A)
    (z : ℕ → α → ζ)
    (M : ℕ → ℕ) (hMult : ∀ b ∈ R, ∀ w, (A.filter fun o => z b o = w).card ≤ M b)
    (hMle : ∀ b ∈ R, (M b : ℝ) ≤ 4 * (n : ℝ) ^ (4 * β))
    (End FailFreq : Set (Config 1))
    (hEnd : P Endᶜ ≤ ENNReal.ofReal (CE * (n : ℝ) ^ (-(6 * (j : ℝ)))))
    (hFreq : P FailFreq ≤ ENNReal.ofReal (CF * (n : ℝ) ^ (-(6 * (j : ℝ)))))
    (Q : ℕ → α → Config 1 → Prop)
    (hQ : ∀ ω ∉ FailFreq, ∀ o ∈ A, (1 / 4 : ℝ) * R.card ≥ ((R.filter fun b => ¬Q b o ω).card : ℝ))
    (S G : ℕ → ζ → Set (Config 1)) (hSmeas : ∀ b w, MeasurableSet (S b w))
    (hMove : ∀ ω ∈ End, ∀ o ∈ E ω, ∀ b ∈ R, Q b o ω → ω ∈ G b (z b o) → ω ∈ S b (z b o))
    (edges : ℕ → ζ → Set (Edge 1))
    (hdis : ∀ o, Pairwise fun b b' : R =>
      Disjoint (edges b.val (z b.val o)) (edges b'.val (z b'.val o)))
    (hGmeas : ∀ b w, MeasurableSet (G b w))
    (hGlocal : ∀ b w, IsDeterminedOutside (edges b w)ᶜ (G b w))
    (hGprob : ∀ b ∈ R, ∀ o, ENNReal.ofReal
      (1 - Real.exp (-2 * (Real.log 2 + (6 * (j : ℝ) + 6) / a))) ≤ P (G b (z b o)))
    (hMom : ∀ b ∈ R, (∫⁻ ω,
      (∑ w ∈ A.image (z b), (S b w).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ j ∂P) ≤
      ENNReal.ofReal CM) :
    let Cbad := CE + CF + 12
    let Csum := 12 * Cbad ^ (1 / (j : ℝ)) + (12 / Real.log 2) * CM ^ (1 / (j : ℝ))
    (∫⁻ ω, ((E ω).card : ℝ≥0∞) ^ j ∂P) ≤ ENNReal.ofReal (Csum ^ j * (n : ℝ) ^ ε) := by
  dsimp only
  let D := 6 * (j : ℝ)
  let FailTest (o : α) : Set (Config 1) :=
    {ω | (R.card + 1) / 2 ≤ (R.attach.filter fun b => ω ∈ (G b.val (z b.val o))ᶜ).card}
  let Bad := Endᶜ ∪ FailFreq ∪ (⋃ o ∈ A, FailTest o)
  have htP (o : α) : P (FailTest o) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(D + 6))) :=
    measure_encounter_majority_fail F P hP R (fun b => edges b.val (z b.val o)) (hdis o)
      (fun b => G b.val (z b.val o)) (fun b => hGmeas b.val (z b.val o)) (fun b => hGlocal b.val
          (z b.val o))
      ha (by dsimp only [D]; positivity) hn hR₁ (fun b => hGprob b.val b.property o)
  have htBad := measure_encounter_union_fail P A FailTest n D hn hAcard (fun o _ => htP o)
  have hBad : P Bad ≤ ENNReal.ofReal ((CE + CF + 12) * (n : ℝ) ^ (-D)) := by
    refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hEnd hFreq)) htBad) |>.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hCover (ω : Config 1) (hω : ω ∉ Bad) (o : α) (ho : o ∈ E ω) :
      ∃ b ∈ R, ω ∈ S b (z b o) := by
    have hoA := hEA ω ho
    have hfNot : ω ∉ FailFreq := fun h => hω (Or.inl (Or.inr h))
    have htNot : ω ∉ FailTest o := fun h => hω (Or.inr (mem_biUnion hoA h))
    have hEndω : ω ∈ End := by
      by_contra ht
      exact hω (Or.inl (Or.inl ht))
    have hQcard : 4 * (R.attach.filter fun b => ¬Q b.val o ω).card ≤ R.card := by
      have he : (R.attach.filter fun b => ¬Q b.val o ω).card =
          (R.filter fun b => ¬Q b o ω).card := by
        convert encounter_card_attach_filter R (fun b => ¬Q b o ω) using 2 <;>
          (ext b; simp only [Finset.mem_filter])
      rw [he]
      have hh := hQ ω hfNot o hoA
      exact_mod_cast (show 4 * ((R.filter fun b => ¬Q b o ω).card : ℝ) ≤ R.card by linarith only
        [hh])
    have hGcard : (R.attach.filter fun b => ¬ω ∈ G b.val (z b.val o)).card < (R.card + 1) / 2 := by
      change ¬ (R.card + 1) / 2 ≤
        (R.attach.filter fun b => ω ∈ (G b.val (z b.val o))ᶜ).card at htNot
      have h := not_le.mp htNot
      convert h using 2
    obtain ⟨b, hbq, hbg⟩ := encounter_has_common_good_radius R (fun j => Q j.val o ω)
      (fun j => ω ∈ G j.val (z j.val o)) hQcard hGcard
    exact ⟨b.val, b.property, hMove ω hEndω o ho b.val b.property hbq hbg⟩
  have hroot := encounter_cover_moment_root P R A E hEA z S hSmeas M hMult Bad hCover j hj
    (ENNReal.ofReal CM) hMom
  exact lintegral_encounter_pow_le_of_fine_bounds P (fun ω => ((E ω).card : ℝ≥0∞)) R M
    n A.card j hj hn ε β (CE + CF + 12) CM hε (by positivity) hCM hpower hlog
    hAcard hR₂ hMle (P Bad) hBad hroot

end FPPCurvature
