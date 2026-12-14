/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux

/-!
# A good reference world for the localized block walks

Source: Part V, Section 9.5 (the local rule of the output road). Piece of `blockRoadA`. The
localized block walks of the shared description use a reference world `y₀` outside the block tubes;
for the output rule to agree
with the concatenation of the (unlocalized) block walks almost surely, `y₀` must be such that
localizing does not change the selected ends and the block walk of any block, almost surely in `x`.
For `L ≥ L₀` and `Lb` at least the radius `L_b₀` of `blockWalk_local`, `n` large and divisible, a
phase `a σ`: for the tubes `tube m` of radius `Lb` about the block ranges, there is a world `y₀`
such that for every block `m`,
almost surely in `x`: `selectedEnd m`, `selectedEnd (m+1)` and `blockWalk m` of `mergeWorld (tube m)
x y₀` equal those of `x`.
Proof: `blockWalk_local` (with the window `[m b, (m+1) b + a₁]` equal to the block range) gives, for
each `m`, `∀ᵐ x, ∀ᵐ y` the same equalities; the set of `(x, y)` where they fail is measurable
(`blockWalk_measurable`; `mergeWorld`
is measurable) and null for the product measure, so by Fubini for `y` outside a null set it is null
in `x`; countably many `m` (`ℤ`) have a common good `y₀` (the world law is a probability measure, so
the complement of a null set is nonempty).
Uniform over the initial direction neighborhoods (Part V, Sections 9.2 and 9.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A world `y₀` exists such that localizing the block walks outside their tubes changes nothing
almost surely (Part V, Section 9.5).
-/
theorem blockWalk_reference
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ L_b₀ : ℝ, 0 ≤ L_b₀ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (Lb : ℝ) (tube : ℤ → Set Plane),
            (∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
                  ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
                  ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb}) → L_b₀ ≤ Lb →
            letI := worldMeasurableSpace π.U BlockLabel
            ∃ y₀ : World π.U BlockLabel, ∀ m : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
              selectedEnd π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = selectedEnd π
                L ((a : ℝ) * rowSpacing g) m x ∧
              selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (mergeWorld (tube m) x y₀) =
                selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x ∧
              blockWalk π L ((a : ℝ) * rowSpacing g) m (mergeWorld (tube m) x y₀) = blockWalk π L
                ((a : ℝ) * rowSpacing g) m x := by
  classical
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hloc⟩ := blockWalk_local P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hmeas⟩ := blockWalk_measurable P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂,
    hL₁.trans (le_max_left _ _), fun L hL => ?_⟩
  obtain ⟨r, hr, hloc⟩ := hloc L ((le_max_left _ _).trans hL)
  refine ⟨r, hr, ?_⟩
  intro q_s hq1 hq2 g hg hnear
  obtain ⟨N₁, q₁, hloc⟩ := hloc q_s hq1 hq2 g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, hmeas⟩ := hmeas L ((le_max_right _ _).trans hL)
    q_s hq1 hq2 g hg (hnear.mono (min_le_right _ _))
  refine ⟨max N₁ N₂, q₁ * q₂, ?_⟩
  intro n hn hqn π a ha Lb tube htube hrLb
  have hqn' : (q₁ : ℕ) * (q₂ : ℕ) ∣ (n : ℕ) := hqn
  have hlocal := hloc n ((le_max_left _ _).trans hn) (dvd_of_mul_right_dvd hqn') π a ha
  have hmeas := hmeas n ((le_max_right _ _).trans hn) (dvd_of_mul_left_dvd hqn') π a ha
  let := worldMeasurableSpace π.U BlockLabel
  let : MeasurableSpace (Option AnyWalk) := ⊤
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U BlockLabel
  let data : ℤ → World π.U BlockLabel → ℤ × ℤ × Option AnyWalk := fun m x =>
    (selectedEnd π L ((a : ℝ) * rowSpacing g) m x,
      selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x,
      blockWalk π L ((a : ℝ) * rowSpacing g) m x)
  have hd : ∀ m, Measurable (data m) := fun m =>
    (hmeas m).1.prodMk ((hmeas (m + 1)).1.prodMk (hmeas m).2)
  have hswap : ∀ m : ℤ, ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), data m (mergeWorld (tube m) x y) = data m x := by
    intro m
    let I : Set Plane := {z : Plane | ∃ τ ∈ Icc (((m * blockLength L : ℤ) : ℝ))
      ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
      ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ r}
    have hab : ((m * blockLength L : ℤ) : ℝ) ≤
        (((m + 1) * blockLength L + blockShift L : ℤ) : ℝ) := by
      exact_mod_cast (show m * blockLength L ≤ (m + 1) * blockLength L + blockShift L by
        unfold blockLength blockShift
        simp only [add_mul, one_mul]
        omega)
    have hi : I ⊆ tube m := by
      rw [htube m]
      rintro z ⟨τ, hτ, hz⟩
      exact ⟨τ, hτ, hz.trans hrLb⟩
    have hsmall := hlocal _ _ m hab hab hab I rfl
    have heq : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        data m (mergeWorld I x y) = data m x := by
      filter_upwards [hsmall] with x hx
      filter_upwards [hx] with y hy
      exact Prod.ext hy.1 (Prod.ext hy.2.1 hy.2.2)
    have hlarge := BlockWalkLocalAux.ae_ae_mergeWorld_mono P F hPF (data m) hi heq
    have hm : MeasurableSet {z : World π.U BlockLabel × World π.U BlockLabel |
        data m (mergeWorld (tube m) z.1 z.2) = data m z.1} :=
      measurableSet_eq_fun ((hd m).comp (WorldLawIndep.measurable_mergeWorld (tube m)))
        ((hd m).comp measurable_fst)
    exact (Measure.ae_ae_comm hm).1 hlarge
  obtain ⟨y₀, hy₀⟩ := (ae_all_iff.2 hswap).exists
  refine ⟨y₀, fun m => ?_⟩
  filter_upwards [hy₀ m] with x hx
  exact ⟨congrArg Prod.fst hx, congrArg (fun z => z.2.1) hx,
    congrArg (fun z => z.2.2) hx⟩

end AhlbergHoffman.Strict.Improvement
