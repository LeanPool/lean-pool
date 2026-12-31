/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Explore.Defs
public import LeanPool.FPPFluctuations.Lattice.Exploration.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.Exploration.Balls
import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
import LeanPool.FPPFluctuations.Lattice.Move.Trace.Rule
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! Predictable reads for two families of strip offers, used for the move coupling and the
likelihood argument (lattice.tex l.273–276 and l.325–336, aperture.tex l.269 and l.288). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Predictable exhaustive strip exploration. First reached labels are known from the
transcript before the current edge is read. -/
theorem exists_strip_predictable_readTrace (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {a b : ℤ} (hab : a + 2 ≤ b)
    (SA SB : Finset (Vertex 1)) (hA : SA.Nonempty) (hB : SB.Nonempty)
    (hSA : ∀ s ∈ SA, InStrip a b s) (hSB : ∀ s ∈ SB, InStrip a b s)
    (oA oB : Vertex 1 → ℝ) :
    ∃ (R : FPPFluctuations.Explore.ReadingRule (stripEdgeSet a b) ℝ≥0)
      (label : (j : ℕ) → (Fin j → ℝ≥0) → Bool),
      (∀ j, Measurable (label j)) ∧ ∀ᵐ ω ∂P,
        Function.Surjective (FPPFluctuations.Explore.readIndex R (stripRestrict a b ω)) ∧
        (OfferNoTies a b ω SA oA SB oB → ∀ j : ℕ,
          label j (FPPFluctuations.Explore.readPrefix R (stripRestrict a b ω) j) =
            edgeLabel a b ω SA oA SB oB (FPPFluctuations.Explore.readIndex R (stripRestrict a b ω)
            j).val) := by
  let S : Bool → Finset (Vertex 1) := fun l => if l then SA else SB
  let o : Bool → Vertex 1 → ℝ := fun l => if l then oA else oB
  have hNonempty (l : Bool) : (S l).Nonempty := by
    cases l
    · exact hB
    · exact hA
  have hS (l : Bool) (x : Vertex 1) : x ∈ S l → InStrip a b x := by
    cases l
    · exact hSB x
    · exact hSA x
  refine ⟨stripTraceRule hab S o, stripTraceLabel hab S o, measurable_stripTraceLabel hab S o, ?_⟩
  filter_upwards [ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F h0 P hP,
    ae_exploration_finite_offer_balls F h0 P hP hab] with ω hgeo hball
  exact stripTrace_realized hab ω (hgeo a b hab) S o hNonempty hS
    (fun l => hball (S l) (hS l) (o l))

/-- Specialization consumed verbatim by LAT-W. -/
theorem pow_source_readTrace_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∀ n : ℕ, 2 ≤ n → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ (R : FPPFluctuations.Explore.ReadingRule (stripEdgeSet 0 n) ℝ≥0)
          (label : (j : ℕ) → (Fin j → ℝ≥0) → Bool),
          (∀ j, Measurable (label j)) ∧
          (∀ᵐ ω ∂P,
            Function.Surjective (FPPFluctuations.Explore.readIndex R (stripRestrict 0 n ω)) ∧
            ∀ j : ℕ,
              label j (FPPFluctuations.Explore.readPrefix R (stripRestrict 0 n ω) j) =
                edgeLabel 0 n ω (I₁.image (vtx 0)) (fun x => g₁ (x.2 0))
                  (I₂.image (vtx 0)) (fun x => g₂ (x.2 0) + lag)
                  (FPPFluctuations.Explore.readIndex R (stripRestrict 0 n ω) j).val) := by
  intro n hn I₁ I₂ hI₁ hI₂ g₁ g₂
  classical
  have hab : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hface (I : Finset ℤ) (x : Vertex 1) (hx : x ∈ I.image (vtx 0)) : InStrip 0 n x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨le_rfl, Int.natCast_nonneg n⟩
  have hTie := ae_ae_offerNoTies P hab (I₁.image (vtx 0)) (I₂.image (vtx 0))
    (hI₁.image _) (hI₂.image _) (hface _) (hface _) (fun x => g₁ (x.2 0)) (fun x => g₂ (x.2 0))
  filter_upwards [hTie] with lag hLag
  obtain ⟨R, label, hm, hTrace⟩ := exists_strip_predictable_readTrace F
    hzero P hP hab
    (I₁.image (vtx 0)) (I₂.image (vtx 0)) (hI₁.image _) (hI₂.image _)
    (hface _) (hface _) (fun x => g₁ (x.2 0)) (fun x => g₂ (x.2 0) + lag)
  refine ⟨R, label, hm, ?_⟩
  filter_upwards [hTrace, hLag] with ω hω hNoTies
  exact ⟨hω.1, hω.2 hNoTies⟩

end FPPLattice
