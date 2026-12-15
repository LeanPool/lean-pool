/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertParticleTraceBasis
public import LeanPool.HalflineCapacityBounds.ScaledGaussianPhysicalFeasibility

/-! The actual one-orbital density on the physical half-line Hilbert space.
Particle trace, the Pauli bound, rank one and domain containment are conclusions.
The resource conclusions below are orbital moments; no equality with an
unbounded density form trace is assumed or asserted here. -/

@[expose] public section

noncomputable section
open InnerProductSpace MeasureTheory Set Filter
open scoped ComplexOrder ENNReal Topology

namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

omit [CompleteSpace H] in
theorem particleDiagonal_rankOne_self (b : HilbertBasis ι ℂ H) (v : H) (k : ι) :
    particleDiagonal b (rankOne ℂ v v) k = ‖inner ℂ (b k) v‖ ^ 2 := by
  unfold particleDiagonal
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v (b k), RCLike.conj_mul]
  norm_cast

omit [CompleteSpace H] in
/-- Every basis computes the actual extended particle trace of a rank-one
operator as its generating vector's squared norm. -/
theorem positiveParticleTrace_rankOne_self (b : HilbertBasis ι ℂ H) (v : H) :
    positiveParticleTrace b (rankOne ℂ v v) = ENNReal.ofReal (‖v‖ ^ 2) := by
  unfold positiveParticleTrace
  simp_rw [particleDiagonal_rankOne_self]
  exact tsum_ofReal_norm_sq_inner b v

/-- A normalized orbital gives a genuine positive orthogonal projector with
positive complement and particle trace one in every Hilbert basis. -/
theorem normalized_rankOne_pauli (b : HilbertBasis ι ℂ H) {v : H} (hv : ‖v‖ = 1) :
    (rankOne ℂ v v).IsPositive ∧ (1 - rankOne ℂ v v).IsPositive ∧
      IsStarProjection (rankOne ℂ v v) ∧
      rankOne ℂ v v * rankOne ℂ v v = rankOne ℂ v v ∧
      positiveParticleTrace b (rankOne ℂ v v) = 1 := by
  have hp := isStarProjection_rankOne_self (𝕜 := ℂ) hv
  refine ⟨isPositive_rankOne_self v, ContinuousLinearMap.IsPositive.of_isStarProjection hp.one_sub,
    hp, hp.isIdempotentElem.eq, ?_⟩
  rw [positiveParticleTrace_rankOne_self, hv]
  simp

/-- The positive square root of the actual normalized projector is itself;
this enables direct evaluation of positive density resource traces. -/
theorem normalized_rankOne_sqrt {v : H} (hv : ‖v‖ = 1) :
    CFC.sqrt (rankOne ℂ v v) = rankOne ℂ v v := by
  exact CFC.sqrt_unique (isIdempotentElem_rankOne_self (𝕜 := ℂ) hv).eq
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self v))

/-- The existing CFC square root elaborated over the complex Hilbert
interface. This avoids the unrelated concrete Lp real-scalar instance diamond;
it does not change the square-root construction or add an assumption. -/
def positiveOperatorSqrt (G : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt G

theorem positiveOperatorSqrt_factorization (G : H →L[ℂ] H) (hG : G.IsPositive) :
    (positiveOperatorSqrt G).IsPositive ∧ IsSelfAdjoint (positiveOperatorSqrt G) ∧
      positiveOperatorSqrt G * positiveOperatorSqrt G = G :=
  positive_sqrt_factorization G hG

theorem normalized_rankOne_positiveOperatorSqrt {v : H} (hv : ‖v‖ = 1) :
    positiveOperatorSqrt (rankOne ℂ v v) = rankOne ℂ v v :=
  normalized_rankOne_sqrt hv

omit [CompleteSpace H] in
/-- The image is exactly the complex line through the normalized orbital. -/
theorem normalized_rankOne_range {v : H} (hv : ‖v‖ = 1) :
    (rankOne ℂ v v).range = ℂ ∙ v := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    change rankOne ℂ v v x ∈ ℂ ∙ v
    rw [rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · apply Submodule.span_le.mpr
    intro y hy
    have hy' : y = v := Set.mem_singleton_iff.mp hy
    subst y
    refine ⟨v, ?_⟩
    simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hv]

omit [CompleteSpace H] in
theorem normalized_rankOne_finrank {v : H} (hv : ‖v‖ = 1) :
    Module.finrank ℂ (rankOne ℂ v v).range = 1 := by
  rw [normalized_rankOne_range hv]
  apply finrank_span_singleton
  intro hz
  simp [hz] at hv

end C112.Hilbert

namespace CXS6105f.DirichletCore

/-- The literal compact Dirichlet core is stable under complex multiplication. -/
theorem smoothCoreGraph_smul {g : GraphPoint} (hg : g ∈ smoothCoreGraph) (c : ℂ) :
    c • g ∈ smoothCoreGraph := by
  obtain ⟨a, b, ha, hab, f, hf, hdf, hz, h0, h1, h2⟩ := hg
  have hderiv : deriv (fun x => c • f x) = fun x => c • deriv f x :=
    funext (fun x => deriv_const_smul c (hf x))
  refine ⟨a, b, ha, hab, (fun x => c • f x), hf.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hderiv]
    exact hdf.const_smul c
  · intro x hx
    simp only [hz x hx, smul_zero]
  · filter_upwards [Lp.coeFn_smul c g.1, h0] with x hx hy
    change (c • g.1) x = c • f x
    rw [hx]
    change c • g.1 x = c • f x
    rw [hy]
  · filter_upwards [Lp.coeFn_smul c g.2.1, h1] with x hx hy
    change (c • g.2.1) x = x • (c • f x)
    rw [hx]
    change c • g.2.1 x = x • (c • f x)
    rw [hy, smul_comm]
  · filter_upwards [Lp.coeFn_smul c g.2.2, h2] with x hx hy
    change (c • g.2.2) x = deriv (fun x => c • f x) x
    rw [hderiv, hx]
    change c • g.2.2 x = c • deriv f x
    rw [hy]

/-- Domain containment is derived in the unchanged graph closure. -/
theorem dirichletGraph_smul {g : GraphPoint} (hg : g ∈ dirichletGraph) (c : ℂ) :
    c • g ∈ dirichletGraph := by
  unfold dirichletGraph at hg ⊢
  have hc : Continuous (fun x : GraphPoint => c • x) := continuous_id.const_smul c
  apply closure_mono (s := (fun x : GraphPoint => c • x) '' smoothCoreGraph)
    (by rintro y ⟨x, hx, rfl⟩; exact smoothCoreGraph_smul hx c)
  exact mem_closure_image hc.continuousAt hg

/-- The rank-one density built from the orbital component of a graph triple. -/
def graphPureDensity (g : GraphPoint) : HL2 →L[ℂ] HL2 := rankOne ℂ g.1 g.1

theorem graphPureDensity_range_in_graph {g : GraphPoint} (hg : g ∈ dirichletGraph) (x : HL2) :
    ∃ h : GraphPoint, h ∈ dirichletGraph ∧ h.1 = graphPureDensity g x := by
  refine ⟨inner ℂ g.1 x • g, dirichletGraph_smul hg _, ?_⟩
  rfl

theorem graph_normalized_norm {g : GraphPoint}
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) = 1) : ‖g.1‖ = 1 := by
  have hsq : ‖g.1‖ ^ 2 = 1 := (l2_norm_squared g.1).trans hn
  nlinarith [norm_nonneg g.1]

theorem graphPureDensity_sqrt {g : GraphPoint}
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    C112.Hilbert.positiveOperatorSqrt (graphPureDensity g) = graphPureDensity g :=
  C112.Hilbert.normalized_rankOne_positiveOperatorSqrt (graph_normalized_norm hn)

/-- Exact physical graph pure-state embedding into the particle/Pauli part
of the source density feasible set. The orbital physical moment bounds are
preserved as orbital statements, pending the actual resource trace bridge. -/
theorem normalized_graph_pauli_certificate {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂HalflineGround.halfline) = 1) :
    (graphPureDensity g).IsPositive ∧ (1 - graphPureDensity g).IsPositive ∧
    IsStarProjection (graphPureDensity g) ∧
    graphPureDensity g * graphPureDensity g = graphPureDensity g ∧
    C112.Hilbert.positiveParticleTrace b (graphPureDensity g) = 1 ∧
    Module.finrank ℂ (graphPureDensity g).range = 1 ∧
    (∀ x : HL2, ∃ h : GraphPoint, h ∈ dirichletGraph ∧ h.1 = graphPureDensity g x) := by
  obtain ⟨hp, hc, hs, hi, ht⟩ := C112.Hilbert.normalized_rankOne_pauli b (graph_normalized_norm hn)
  exact ⟨hp, hc, hs, hi, ht, C112.Hilbert.normalized_rankOne_finrank (graph_normalized_norm hn),
    graphPureDensity_range_in_graph hg⟩

theorem scaledGaussian_pauli_certificate {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {a : ℝ} (ha : 0 < a) :
    let g := gaussianGraphPointA a ha
    (graphPureDensity g).IsPositive ∧ (1 - graphPureDensity g).IsPositive ∧
    IsStarProjection (graphPureDensity g) ∧
    graphPureDensity g * graphPureDensity g = graphPureDensity g ∧
    C112.Hilbert.positiveParticleTrace b (graphPureDensity g) = 1 ∧
    Module.finrank ℂ (graphPureDensity g).range = 1 ∧
    (∀ x : HL2, ∃ h : GraphPoint, h ∈ dirichletGraph ∧ h.1 = graphPureDensity g x) ∧
    graphPhysicalE g = 3 / (2 * a) ∧ graphPhysicalQ g = 3 * a / 2 := by
  dsimp only
  obtain ⟨hp, hc, hs, hi, ht, hr, hd⟩ := normalized_graph_pauli_certificate b
    (gaussianA_mem_dirichletGraph ha) (gaussianGraphPointA_normalized ha)
  exact ⟨hp, hc, hs, hi, ht, hr, hd, gaussianGraphPointA_physicalE ha,
    gaussianGraphPointA_physicalQ ha⟩

end CXS6105f.DirichletCore
