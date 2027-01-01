/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.Finite
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.TruncationLimits
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.GradientConvergence
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.FluxTails
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.FluxLimits
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.HeightEstimates
public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.LevelMeasures

/-!
# Truncation data of reaching sequences

Choose heights tending to infinity and assemble zero trace, finite-energy
flux data and narrow convergence as in DMM, Theorem 3.1.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- DMM, Theorem 3.1 with Remarks 3.2 and 3.5. Under the hypotheses
of that theorem there are heights `k j → ∞` such that the truncation `T_{k j} u` lies in
`W^{1,p}_0(Ω)` and solves `-div a(x, D T_{k j} u) = ℓ j` for a functional `ℓ j` given on smooth
tests by a finite signed measure `lam j`, with `lam j ⇀* μ` on `C₀(Ω)` and uniformly bounded total
variation. -/
theorem exists_truncation_data {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hn : 2 ≤ n)
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (haDMM : ∃ (c₀ c₁ : ℝ) (a₀ a₁ : (Fin n → ℝ) → ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμ : μ.toJordanDecomposition.posPart.Regular ∧ μ.toJordanDecomposition.negPart.Regular)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (hgt : ∀ j, Problem.dirichlet.IsSmoothTest Ω (g j))
    (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hFt : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
      tsupport (F j) ⊆ (Ω : Set (Fin n → ℝ)))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hg : (∀ j, Integrable (fun y : ↥(Problem.dirichlet.carrier Ω) => g j y)
        (Measure.comap Subtype.val volume)) ∧
      ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ y, g j y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
          (𝓝 (∫ᵛ y, ψ y ∂<•μ)))
    (hF : Tendsto (fun j => eLpNorm (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x))) :
    ∃ (k : ℕ → ℝ) (T : ℕ → zeroTraceSubspace Ω p)
      (lam : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (ℓ : ℕ → StrongDual ℝ (zeroTraceSubspace Ω p)),
      (∀ j, 0 < k j) ∧ Tendsto k atTop atTop ∧
      (∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        (((T j : SobolevSpace Ω p).value x : ℝ) : EReal) =
          max (-((k j : ℝ) : EReal)) (min ((k j : ℝ) : EReal) (u x))) ∧
      (∀ j, ∀ z : zeroTraceSubspace Ω p,
        Integrable (fun x => dot (a x (WithLp.ofLp ((T j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((T j : SobolevSpace Ω p).grad x)))
              (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ j z) ∧
      (∀ j (φ : (Fin n → ℝ) → ℝ) (z : zeroTraceSubspace Ω p),
        Problem.dirichlet.IsSmoothTest Ω φ →
        (z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp ((z : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        ℓ j z = ∫ᵛ x, φ x ∂<•(lam j)) ∧
      (∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
        Tendsto (fun j => ∫ᵛ y, ψ y ∂<•(lam j)) atTop (𝓝 (∫ᵛ y, ψ y ∂<•μ))) ∧
      ∃ M : ℝ, ∀ j, (lam j).totalVariation.real Set.univ ≤ M := by
  obtain ⟨c₀, c₁, a₀, a₁, hc₀, hc₁, ha₀, ha₁, hstr⟩ := haDMM
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ :=
    hstr.mono fun x hx => ⟨hx.1, fun ξ => (hx.2.2.2.2 ξ).1⟩
  obtain ⟨M, hM0, hM⟩ := uniformMass_of_densityWeakStar Ω g hgt μ hμ hg
  obtain ⟨j0, hFm, hFN⟩ := RR4_F_data hp F hFt hF
  -- the shifted sequences
  have hgi : ∀ j, Integrable (g (j + j0)) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((hgt (j + j0)).1.continuous.integrable_of_hasCompactSupport (hgt (j + j0)).2.1).integrableOn
  have hFc : ∀ j, Continuous (F (j + j0)) := fun j => (hFt (j + j0)).1.continuous
  have hlim' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v (j + j0) : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop
        (𝓝 (u x)) := by
    filter_upwards [hlim] with x hx
    exact (tendsto_add_atTop_iff_nat j0).2 hx
  have hg' : ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ y, g (j + j0) y * ψ y ∂(Measure.comap Subtype.val volume)) atTop
        (𝓝 (∫ᵛ y, ψ y ∂<•μ)) := fun ψ =>
    (tendsto_add_atTop_iff_nat j0).2 (hg.2 ψ)
  -- the heights
  choose kf hkI hkB using RR4_height_bound hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u
    (fun j => v (j + j0)) (fun j => g (j + j0)) (fun j => F (j + j0)) hgi (fun j => hM (j + j0))
    hFc hFm hFN (fun j => hv (j + j0)) hlim'
  have hkpos : ∀ j, 0 < kf j := fun j => by
    linarith [(hkI j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hkt : Tendsto kf atTop atTop :=
    tendsto_atTop_mono (fun j => (by linarith [(hkI j).1] : (j : ℝ) ≤ kf j))
      tendsto_natCast_atTop_atTop
  -- the truncations of `u` and their functionals
  choose T hT using fun j => RR4_trunc_limit hΩ hp a hc₀ ha₀ hcoer u (fun j => v (j + j0))
    (fun j => g (j + j0)) (fun j => F (j + j0)) hgi (fun j => hM (j + j0)) hFm
    (fun j => hv (j + j0)) hlim' (kf j) (hkpos j)
  choose ℓ hℓ using fun j => exists_dual_of_flux hp ha hc₁ ha₁ hgrow (T j : SobolevSpace Ω p)
  -- the measures
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * ((∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal + 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))))
    linarith
  have hmeas : ∀ j, ∃ s : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((T j : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1)) = ∫ᵛ x, φ x ∂<•s) ∧
      s.totalVariation.real Set.univ ≤ 3 * M + 4 * A := by
    intro j
    have hTm := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (T j : SobolevSpace Ω p).grad
    refine RR4_measure_of_bound hΩ (fun x => a x (WithLp.ofLp ((T j : SobolevSpace Ω p).grad x)))
      (fun φ hφ => ?_) (by positivity) (fun φ hφ L hL0 hL => ?_)
    · obtain ⟨L', hL', hΦm⟩ := RR4_test_grad hφ
      exact RR4_integrable_dot_bdd hΩ hp hTm.1 hTm.2 hΦm (Eventually.of_forall hL')
    · have h := hkB j φ hφ L hL0 hL (T j) (hT j).1
      rw [← hA] at h
      calc _ ≤ _ := h
        _ = (3 * M + 4 * A) * L := by ring
  choose lam hlam hlamC using hmeas
  refine ⟨kf, T, lam, ℓ, hkpos, hkt, fun j => (hT j).1, fun j z => hℓ j z, ?_, ?_,
    ⟨3 * M + 4 * A, hlamC⟩⟩
  · intro j φ z hφ _ hzg
    rw [← (hℓ j z).2, ← hlam j φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hzg] with x hx
    rw [hx]
  · refine RR4_weakstar hΩ lam μ hlamC fun φ hφ => ?_
    have hmu := RR4_limit_mu hΩ hn hp hpn ha hc₀ hc₁ ha₀ ha₁ hstr μ u (fun j => v (j + j0))
      (fun j => g (j + j0)) (fun j => F (j + j0)) hgi (fun j => hM (j + j0)) hFc hFm hFN
      (fun j => hv (j + j0)) hg' hlim' φ hφ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hmu (ε / 2) (half_pos hε)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hkt.eventually_ge_atTop K)
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq, ← hlam j φ hφ]
    exact (hK (kf j) (hkpos j) (hJ j hj) (T j) (hT j).1).trans_lt (half_lt_self hε)

end PLaplace.Testing
