/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Products.Defs
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels
public import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximatingSequence
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergyTermLimit
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LimitOfTruncations
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LipschitzTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Reduction to the two remaining limits

Convert product solutions to tail solutions via the level formulation.
For the limiting product identity it remains to show concentration and
strong convergence of the truncations.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- A product solution of `(μd, μp, μm)` is a tail solution: the implication to the level
formulation (product branch) gives the level
formulation, and the level-to-tail implication returns to the tail formulation. -/
theorem DE1_isTail_of_isProduct {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    IsTail hn Ω hΩ p hp a μd μp μm u G U :=
  isTail_of_isLevel hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
    (isLevel_of_isTail_or_isProduct hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
      (Or.inr hP))

/-- The existence of a tail solution of `(μd, μp, μm)` follows from the existence of a product
solution. -/
theorem DE1_exists_isTail_of_exists_isProduct {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    (hex : ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsTail hn Ω hΩ p hp a μd μp μm u G U := by
  obtain ⟨u, G, U, hP⟩ := hex
  exact ⟨u, G, U, DE1_isTail_of_isProduct hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield
    μ μd μp μm hd hP⟩

/-- The target reduced to the stability statement of the argument (a helper statement,
hypothesis `hstab`, not proved here): if energy solutions `w_j` with the data produced by
`DE1_exists_approxSeq` always have a product solution of `(μd, μp, μm)` as a limit, then a tail
solution of `(μd, μp, μm)` exists (`DE1_exists_approxSeq`, then the implication to the level
formulation and the level-to-tail implication through
`DE1_exists_isTail_of_exists_isProduct`). -/
theorem DE1_exists_isTail_of_stability {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    (hstab : ∀ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
      (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
      (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (w : ℕ → SobolevSpace Ω p),
      Measurable f → Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) →
      (∀ j, Measurable (ρP j) ∧ Measurable (ρM j)) →
      (∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C) →
      (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ)) →
      Tendsto (fun j => de1DensityMeasure (ρP j) (hiP j)) atTop (𝓝 μp) →
      Tendsto (fun j => de1DensityMeasure (ρM j) (hiM j)) atTop (𝓝 μm) →
      (∀ j, w j ∈ zeroTraceSubspace Ω p) →
      (∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)),
            (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
              z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) →
      (∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk ((w j).value x)) ∧
        ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
        ‖v.grad‖ ^ p ≤ C * k) →
      ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
        IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsTail hn Ω hΩ p hp a μd μp μm u G U := by
  obtain ⟨f, g, ρP, ρM, hiP, hiM, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    DE1_exists_approxSeq hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
  exact DE1_exists_isTail_of_exists_isProduct hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield
    μ μd μp μm hd (hstab f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

/-- The target reduced to the product identity for the limit (hypothesis `hlim`, not proved
here): the approximating sequence of `DE1_exists_approxSeq`, a subsequence with a.e. limits `u`, `G`
and representatives `U` (`DE1_exists_limit`) and the gradient moments (`DE1_moments`) are
constructed here. `hlim` only has to supply the product solution property, of which the first two
conjuncts (`TruncationRep`, moments) are among its hypotheses. -/
theorem DE1_exists_isTail_of_limitIdentity {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    (hlim : ∀ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
      (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
      (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (w : ℕ → SobolevSpace Ω p),
      Measurable f → Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) →
      (∀ j, Measurable (ρP j) ∧ Measurable (ρM j)) →
      (∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C) →
      (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ)) →
      Tendsto (fun j => de1DensityMeasure (ρP j) (hiP j)) atTop (𝓝 μp) →
      Tendsto (fun j => de1DensityMeasure (ρM j) (hiM j)) atTop (𝓝 μm) →
      (∀ j, w j ∈ zeroTraceSubspace Ω p) →
      (∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)),
            (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
              z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) →
      (∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk ((w j).value x)) ∧
        ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
        ‖v.grad‖ ^ p ≤ C * k) →
      ∀ (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
        (U : (Fin n → ℝ) → EReal), StrictMono σ →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (w (σ j)).value x) atTop (𝓝 (u x))) →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => WithLp.ofLp ((w (σ j)).grad x)) atTop (𝓝 (G x))) →
      TruncationRep hn Ω hΩ p hp u G U →
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) →
      (∀ (k : ℝ) (hk : 0 < k), ∃ V ∈ zeroTraceSubspace Ω p,
        V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) ∧
        (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < k}.indicator G) →
      IsProduct hn Ω hΩ p hp a μd μp μm u G U) :
    ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsTail hn Ω hΩ p hp a μd μp μm u G U := by
  obtain ⟨f, g, ρP, ρM, hiP, hiM, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    DE1_exists_approxSeq hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd
  obtain ⟨C, hC⟩ := h12
  -- the right-hand sides `F_j = T_{j+1} f + ρP_j - ρM_j` are bounded in `L¹`
  have hTi : ∀ j : ℕ, Integrable (fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    h2.abs.mono' ((continuous_trunc _ _).measurable.comp h1).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_trunc_le_both _ _ _).1)
  have hF : ∀ j : ℕ, Integrable (fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) +
      (ρP j x : ℝ) - (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((hTi j).add (hiP j)).sub (hiM j)
  have hFB : ∀ j : ℕ, ∫ x in (Ω : Set (Fin n → ℝ)),
      |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)| ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) + (μp.mass : ℝ) + (μm.mass : ℝ) := by
    intro j
    have hb : ∀ x, |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) -
        (ρM j x : ℝ)| ≤ |f x| + (ρP j x : ℝ) + (ρM j x : ℝ) := fun x => by
      have e1 := (abs_trunc_le_both ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)).1
      have e2 : (0 : ℝ) ≤ ρP j x := (ρP j x).val_nonneg
      have e3 : (0 : ℝ) ≤ ρM j x := (ρM j x).val_nonneg
      have e4 := abs_sub (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ))
        (ρM j x : ℝ)
      have e5 := abs_add_le (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)) (ρP j x : ℝ)
      rw [abs_of_nonneg e2] at e5
      rw [abs_of_nonneg e3] at e4
      linarith
    calc _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (|f x| + (ρP j x : ℝ) + (ρM j x : ℝ)) :=
          integral_mono (hF j).abs ((h2.abs.add (hiP j)).add (hiM j)) hb
      _ = (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) + (∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ)) +
            ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) := by
          rw [integral_add (f := fun x => |f x| + (ρP j x : ℝ)) (g := fun x => (ρM j x : ℝ))
            (h2.abs.add (hiP j)) (hiM j),
            integral_add (f := fun x => |f x|) (g := fun x => (ρP j x : ℝ)) h2.abs (hiP j)]
      _ ≤ _ := by linarith [(h7 j).1, (h7 j).2]
  have hmono : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' → 0 < dot (a x ξ - a x ξ') (ξ - ξ') :=
    hfield.mono fun x hx => hx.2.2
  obtain ⟨σ, u, G, U, hσ, hu, hG, hU, hT⟩ := DE1_exists_limit hn Ω hΩ p hp ha hmono
    (F := fun j x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) -
      (ρM j x : ℝ)) hF hFB h10 h11 hC
  have hmom := DE1_moments hn hΩ hp hpn (w := fun j => w (σ j)) (fun j => hC (σ j)) hG hU.2.1
  exact DE1_exists_isTail_of_exists_isProduct hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield
    μ μd μp μm hd ⟨u, G, U, hlim f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      ⟨C, hC⟩ σ u G U hσ hu hG hU hmom hT⟩

section TermLimits

variable {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    (hterm : ∀ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
      (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
      (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (w : ℕ → SobolevSpace Ω p),
      Measurable f → Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) →
      (∀ j, Measurable (ρP j) ∧ Measurable (ρM j)) →
      (∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C) →
      (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ)) →
      Tendsto (fun j => de1DensityMeasure (ρP j) (hiP j)) atTop (𝓝 μp) →
      Tendsto (fun j => de1DensityMeasure (ρM j) (hiM j)) atTop (𝓝 μm) →
      (∀ j, w j ∈ zeroTraceSubspace Ω p) →
      (∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)),
            (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
              z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) →
      (∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk ((w j).value x)) ∧
        ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
        ‖v.grad‖ ^ p ≤ C * k) →
      ∀ (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
        (U : (Fin n → ℝ) → EReal), StrictMono σ →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (w (σ j)).value x) atTop (𝓝 (u x))) →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => WithLp.ofLp ((w (σ j)).grad x)) atTop (𝓝 (G x))) →
      TruncationRep hn Ω hΩ p hp u G U →
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ M : ℝ, 0 < M →
        Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | (w (σ (τ j))).value x < M}.indicator (fun x => (ρP (σ (τ j)) x : ℝ)) x) atTop
          (𝓝 0) ∧
        Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | -M < (w (σ (τ j))).value x}.indicator (fun x => (ρM (σ (τ j)) x : ℝ)) x) atTop
          (𝓝 0)) ∧
      ∀ M : ℝ, 0 < M → ∃ (v : ℕ → SobolevSpace Ω p) (V : SobolevSpace Ω p),
        (∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w (σ (τ j))).value x| < M then (w (σ (τ j))).grad x else 0)) ∧
        (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < M}.indicator G ∧
        Tendsto (fun j => ‖(v j).grad - V.grad‖) atTop (𝓝 0))

include hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd hterm

/-- The target reduced to two convergence statements for the approximating sequence (hypothesis
`hterm`, not proved here): for the data of `DE1_exists_approxSeq` and the subsequence `w_{σ j}` with
its limits (`DE1_exists_limit`), `hterm` supplies a further subsequence `σ ∘ τ` along which, for
every `M > 0`, (a) the singular approximations concentrate: the masses of `ρP` on `{w < M}` and
of `ρM` on `{w > -M}` tend to `0`; and (b) the truncations converge strongly: there are elements
`v_j`, `V` of `W^{1,p}(Ω)` with gradients `1_{|w|<M} Dw` and `1_{|u|<M} G` and
`‖Dv_j - DV‖ₚ → 0`. Everything else is proved here: the product identity for tests with continuous
`h'` (`DE1_product_of_tendsto`, with the singular limit `DE1_tendsto_singular`, the energy limit
`DE1_tendsto_energy` from `DE1_energy_of_strong` and `DE1_trunc_grad_ae`, the flux term
`DE1_tendsto_flux`, the term `g·φ h'(w_j) Dw_j` `DE1_tendsto_dot_deriv`), its extension to all
Lipschitz tests (`DE1_product_of_smooth`), and the integrability conjuncts
(`DE1_integrable_energy`, `DE1_tendsto_flux`, `DE1_diffuse_product`,
`integrable_dirichletCarrier_of_memLp_top`). -/
theorem DE1_exists_isTail_of_termLimits :
    ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      IsTail hn Ω hΩ p hp a μd μp μm u G U := by
  refine DE1_exists_isTail_of_limitIdentity hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield
    μ μd μp μm hd ?_
  intro f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 σ u G U hσ hu hG hU hmom hT
  refine ⟨hU, hmom, ?_⟩
  obtain ⟨τ, hτ, hconc₀, hen₀⟩ := hterm f g ρP ρM hiP hiM w h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 h11 h12 σ u G U hσ hu hG hU hmom
  -- pass to the further subsequence `σ ∘ τ`
  obtain ⟨σ, hσ, hu, hG, hconc, hen⟩ : ∃ σ' : ℕ → ℕ, StrictMono σ' ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (w (σ' j)).value x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => WithLp.ofLp ((w (σ' j)).grad x)) atTop (𝓝 (G x))) ∧
      (∀ M : ℝ, 0 < M →
        Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | (w (σ' j)).value x < M}.indicator (fun x => (ρP (σ' j) x : ℝ)) x) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | -M < (w (σ' j)).value x}.indicator (fun x => (ρM (σ' j) x : ℝ)) x) atTop (𝓝 0)) ∧
      ∀ M : ℝ, 0 < M → ∃ (v : ℕ → SobolevSpace Ω p) (V : SobolevSpace Ω p),
        (∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w (σ' j)).value x| < M then (w (σ' j)).grad x else 0)) ∧
        (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          {x | |u x| < M}.indicator G ∧
        Tendsto (fun j => ‖(v j).grad - V.grad‖) atTop (𝓝 0) :=
    ⟨fun j => σ (τ j), hσ.comp hτ, hu.mono fun x hx => hx.comp hτ.tendsto_atTop,
      hG.mono fun x hx => hx.comp hτ.tendsto_atTop, hconc₀, hen₀⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)) :=
    hfield.mono fun x hx => ⟨hx.1, fun z => (hx.2.1 z).2⟩
  have hwm : ∀ j, Measurable fun x => (w (σ j)).value x := fun j =>
    (Lp.stronglyMeasurable _).measurable
  obtain ⟨C, hC⟩ := h12
  -- the product identity of the limit for tests `h` with continuous `h'`
  have key : ∀ (r : ℝ), (n : ℝ) < r → ∀ (hr1 : 1 ≤ r) (φ : (Fin n → ℝ) → ℝ)
      (Gφ : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ → ℝ) (M : ℝ) (L : NNReal), 0 < M →
      MemSobolev Ω r hr1 φ Gφ → MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ContinuousOn φ (Ω : Set (Fin n → ℝ)) → LipschitzWith L h → Continuous (deriv h) →
      (∀ t : ℝ, M ≤ t → h t = h M) → (∀ t : ℝ, t ≤ -M → h t = h (-M)) →
      (∃ z ∈ zeroTraceSubspace Ω p,
        z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) →
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
          ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
        (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
            φ x ∂<•μd) +
          h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
    intro r hr hr1 φ Gφ h M L hM hφ hφb hφc hL hhc hhM hhm hz
    have hpr : p ≤ r := by linarith
    -- the energy term from the strong convergence of the truncations
    obtain ⟨V, hV0, hVv, hVg⟩ := hT M hM
    obtain ⟨vs, Vs, hvs, hVs, hstr⟩ := hen M hM
    obtain ⟨V', -, hV'v, hV'g⟩ := hT (M + 1) (by linarith)
    have hae := DE1_trunc_grad_ae hu hG hM vs hvs Vs hVs V' hV'v hV'g
    have hE0 := DE1_energy_of_strong hΩ hp ha hΛ hk₀ hgrow vs Vs hstr hae
    have hE : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        |dot (a x ({x | |(w (σ j)).value x| < M}.indicator
            (fun x => WithLp.ofLp ((w (σ j)).grad x)) x))
            ({x | |(w (σ j)).value x| < M}.indicator
              (fun x => WithLp.ofLp ((w (σ j)).grad x)) x) -
          dot (a x ({x | |u x| < M}.indicator G x)) ({x | |u x| < M}.indicator G x)|) atTop
        (𝓝 0) := by
      refine hE0.congr fun j => integral_congr_ae ?_
      filter_upwards [hvs j, hVs] with x h1 h2
      have e1 : WithLp.ofLp ((vs j).grad x) = {x | |(w (σ j)).value x| < M}.indicator
          (fun x => WithLp.ofLp ((w (σ j)).grad x)) x := by
        rw [h1]
        by_cases hw : |(w (σ j)).value x| < M
        · simp only [hw, ↓reduceIte, Set.indicator_of_mem
            (show x ∈ {x | |(w (σ j)).value x| < M} from hw)]
        · simp only [hw, ↓reduceIte, Set.indicator_of_notMem
            (show x ∉ {x | |(w (σ j)).value x| < M} from hw)]
          rfl
      simp only [e1, h2]
    have hT1 := DE1_tendsto_energy hp ha hk₀ hgrow (w := fun j => w (σ j)) hu vs hvs Vs hVs hL hhc
      hhM hhm hφb hE
    -- the singular term from the concentration of `ρP_{σ j}` and `ρM_{σ j}`
    have hCh := abs_le_of_lipschitz_constOutside hL hM hhM hhm
    have hsP := DE1_tendsto_singular (ρ := fun j => ρP (σ j)) (fun j => (h5 (σ j)).1)
      (fun j => hiP (σ j)) (h8.comp hσ.tendsto_atTop) hwm (hconc M hM).1 hL.continuous hCh hhM
      hφc hφb
    have hconcM : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        {x | -(w (σ j)).value x < M}.indicator (fun x => (ρM (σ j) x : ℝ)) x) atTop (𝓝 0) := by
      refine (hconc M hM).2.congr fun j => ?_
      have e : {x | -M < (w (σ j)).value x} = {x | -(w (σ j)).value x < M} :=
        Set.ext fun x => by
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro hx <;> linarith
      rw [e]
    have hsM := DE1_tendsto_singular (ρ := fun j => ρM (σ j)) (fun j => (h5 (σ j)).2)
      (fun j => hiM (σ j)) (h9.comp hσ.tendsto_atTop) (w := fun j x => -(w (σ j)).value x)
      (fun j => (hwm j).neg) hconcM (h := fun t => h (-t)) (hL.continuous.comp continuous_neg)
      (fun t => hCh (-t)) (fun t ht => hhm (-t) (by linarith)) hφc hφb
    simp only [neg_neg] at hsM
    obtain ⟨Cφ, hCφ⟩ := abs_le_of_continuousOn_memLp_top hφc hφb
    have hφae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => hCφ x hx)
    have hXb : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖h ((w (σ j)).value x) * φ x‖ ≤ (|h 0| + L * M) * Cφ := fun j => by
      filter_upwards [hφae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCh _) hx (abs_nonneg _) ((abs_nonneg _).trans (hCh 0))
    have hXm : ∀ j, AEStronglyMeasurable (fun x => h ((w (σ j)).value x) * φ x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
      (hL.continuous.comp_aestronglyMeasurable (hwm j).aestronglyMeasurable).mul
        hφb.aestronglyMeasurable
    have hT3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        ((ρP (σ j) x : ℝ) - (ρM (σ j) x : ℝ)) * (h ((w (σ j)).value x) * φ x)) atTop
        (𝓝 (h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
      refine (hsP.sub hsM).congr fun j => ?_
      rw [← integral_sub ((hiP (σ j)).mul_bdd (hXm j) (hXb j))
        ((hiM (σ j)).mul_bdd (hXm j) (hXb j))]
      exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
    have hφp : MemSobolev Ω p Fact.out φ Gφ :=
      ⟨hφ.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr),
        hφ.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr), hφ.2.2⟩
    -- the energy integrand of the limit is integrable
    have hT1i := DE1_integrable_energy hp ha hk₀ hgrow hU.1 hU.2.1 V hVg hL hhM hhm hφb
    -- the flux term (Vitali with the uniform moments)
    obtain ⟨hT2i, hT2⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow (w := fun j => w (σ j))
      (fun j => hC (σ j)) hu hG hL.continuous (abs_le_of_lipschitz_constOutside hL hM hhM hhm)
          hr hφ.2.1
    -- the term `g·φ h'(w_j) Dw_j` (weak compactness)
    have hT6 := DE1_tendsto_dot_deriv hΩ hp h3 (w := fun j => w (σ j)) hM
      (fun j => hC (σ j) M hM) hu V hV0 hVv hVg hφp hφb hL hhM hhm
    -- the diffuse data `f_j = T_{σ j + 1} f` and the singular data `s_j = ρP_{σ j} - ρM_{σ j}`
    have hfjc : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Tendsto (fun j =>
        trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) atTop (𝓝 (f x)) := by
      refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⌈|f x|⌉₊)] with j hj
      refine (DE1_trunc_of_abs_le _ ?_).symm
      have h1 : |f x| ≤ (⌈|f x|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈|f x|⌉₊ : ℕ) : ℝ) ≤ (σ j : ℝ) := by exact_mod_cast hj.trans (hσ.id_le j)
      linarith
    exact (DE1_product_of_tendsto hn Ω hΩ p hp ha hd.2.1 h2 h3 h4 hU (fun j => w (σ j))
      (fun j => h10 (σ j))
      (fun j x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x))
      (fun j x => (ρP (σ j) x : ℝ) - (ρM (σ j) x : ℝ))
      (fun j => ((continuous_trunc _ _).measurable.comp h1).aestronglyMeasurable)
      (fun j => Eventually.of_forall fun x => (abs_trunc_le_both _ _ _).1) hfjc
      (fun j => (hiP (σ j)).sub (hiM (σ j)))
      (fun j => DE1_memLp_flux hp ha hk₀ hgrow _)
      (fun j z hz => by
        obtain ⟨hI, hE⟩ := h11 (σ j) z hz
        refine ⟨hI, ?_⟩
        rw [hE]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun x => by
          simp only
          ring))
      hu hφp hφb hφc hL hM hhM hhm hz hT1 hT1i hT2 hT2i hT3 hT6).2.2.2.2.2
  -- every Lipschitz test, by difference quotients (`DE1_product_of_smooth`)
  intro r hr φ Gφ h M hM hφ hφb hφc hLip hhM hhm hz
  obtain ⟨L, hL⟩ := hLip
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hpr : p ≤ r := by linarith
  have hφp : MemSobolev Ω p Fact.out φ Gφ :=
    ⟨hφ.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr),
      hφ.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hpr), hφ.2.2⟩
  obtain ⟨V, -, -, hVg⟩ := hT M hM
  have hT1i := DE1_integrable_energy hp ha hk₀ hgrow hU.1 hU.2.1 V hVg hL hhM hhm hφb
  obtain ⟨hT2i, -⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow (w := fun j => w (σ j))
    (fun j => hC (σ j)) hu hG hL.continuous (abs_le_of_lipschitz_constOutside hL hM hhM hhm) hr
        hφ.2.1
  obtain ⟨hfl, -⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow (w := fun j => w (σ j))
    (fun j => hC (σ j)) hu hG (h := fun _ => (1 : ℝ)) continuous_const (Ch := 1)
    (fun t => by simp) hr hφ.2.1
  have hflux : Integrable (fun x => dot (a x (G x)) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hfl.congr (Eventually.of_forall fun x => one_mul _)
  obtain ⟨hd1, -, -, -⟩ := DE1_diffuse_product hn Ω hΩ p hp hd.2.1 h2 h3 h4 hU hφp hφb hφc hL hM
    hhM hhm hz
  refine ⟨hT1i, hT2i, hd1, integrable_dirichletCarrier_of_memLp_top hφc hφb μp,
      integrable_dirichletCarrier_of_memLp_top hφc hφb μm,
    ?_⟩
  exact DE1_product_of_smooth hn Ω hΩ p hp ha hk₀ hgrow hd.2.1 h2 h3 h4 hU hT hφp hφb hφc hflux
    (fun k Lk Mk hMk hkL hkc hktop hkbot hkz =>
      key r hr hr1 φ Gφ k Mk Lk hMk hφ hφb hφc hkL hkc hktop hkbot hkz) hL hM hhM hhm hz

end TermLimits

end PLaplace.DMOP

end
