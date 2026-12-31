/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.Lsa.Densities
public import LeanPool.SolaUnique.Frozen.Theorem.SelectsOfVagueDirichlet
public import LeanPool.SolaUnique.Paper.Intro.Thm1.HomogeneousDmop
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Thm3: Density Reduction -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem density_totalVariation_univ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 1 (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    SignedMeasure.totalVariation ((volume.comap (Subtype.val :
      ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))) Set.univ =
      eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))
  have hmap : Measure.map (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ)) m =
      volume.restrict (Ω : Set (Fin n → ℝ)) :=
    map_comap_subtypeVal Ω.isOpen.measurableSet _
  have he : MeasurableEmbedding
      (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ)) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have hf' : MemLp (fun x : ↥(Problem.dirichlet.carrier Ω) => f x) 1 m :=
    he.memLp_map_measure_iff.mp (hmap.symm ▸ hf)
  change SignedMeasure.totalVariation (m.withDensityᵥ (fun x => f (x : Fin n → ℝ))) Set.univ = _
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ
    (memLp_one_iff_integrable.mp hf'), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← eLpNorm_one_eq_lintegral_eNorm hf'.aestronglyMeasurable, ← hmap]
  exact he.eLpNorm_map_measure.symm

/-- `thm3#density-reduction`. The homogeneous Dirichlet energy
solutions for an approximation by `L^{(p*)'}` densities select the unique absolute renormalized
solution along the whole sequence. If `a(x, 0) = 0` a.e., the limit is the DMOP solution. -/
theorem thm3.density_reduction {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ) (hf : IsSolaApproximation Ω p hp hpn μ f)
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a
      ((volume.comap (Subtype.val :
        ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
          (fun x => f j (x : Fin n → ℝ))) 0 0 (U j)) :
    ∃ uμ : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 uμ ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uμ) ∧
      Selects Ω hΩb p hp hpn a U uμ ∧
      ((∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) →
        IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ uμ) := by
  let measures (j : ℕ) : SignedMeasure ↥(Problem.dirichlet.carrier Ω) :=
    (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => f j (x : Fin n → ℝ))
  have hdens := def_lsa.densities Ω hΩb hΩc hΩL p hp hpn
  have henergy : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (measures j) :=
    fun j => hdens.2.1 (f j) (hf.1 j)
  have hvague := hdens.2.2.2.2 μ f hf
  have hTV : ∃ M : NNReal, ∀ j, (measures j).totalVariation Set.univ ≤ (M : ENNReal) := by
    obtain ⟨M, hM⟩ := hf.2.1
    refine ⟨M, fun j => ?_⟩
    have hfj : MemLp (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ((hM j).trans_lt ENNReal.coe_lt_top)
    exact (density_totalVariation_univ Ω (f j) hfj).le.trans (hM j)
  obtain ⟨uμ, huμ, huniq, hselect⟩ := selects_of_vague_dirichlet Ω hΩb hΩc hΩL p hp hpn
    ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ 0 0 measures henergy
    (fun _ => 0) (fun _ => 0) hTV hvague tendsto_const_nhds tendsto_const_nhds U hU
  refine ⟨uμ, huμ, huniq, hselect, fun ha0 => ?_⟩
  have hdmop := (thm1.homogeneous_dmop Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    a A ha hgrowth hA hhom hrate ha0).2 μ
  exact (hdmop.2.1 uμ).mp huμ

end PLaplace.Paper

end
