/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertParticleTraceBasis
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Actual bounded resource sandwiches and positive cutoff resource traces.
The finite-rank trace computation uses arbitrary vectors, not an orthonormal
family after applying a resource square root. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace Filter
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- Actual bounded resource sandwich. Taking S = sqrt(E) gives sqrt(E) G sqrt(E). -/
def resourceSandwich (S G : H →L[ℂ] H) : H →L[ℂ] H := S * G * S.adjoint

/-- The positive particle trace of the density operator sandwiched by a bounded resource. -/
def boundedResourceTrace (b : HilbertBasis ι ℂ H) (S G : H →L[ℂ] H) : ℝ≥0∞ :=
  positiveParticleTrace b (resourceSandwich S G)

theorem resourceSandwich_positive (S : H →L[ℂ] H) {G : H →L[ℂ] H}
    (hG : G.IsPositive) : (resourceSandwich S G).IsPositive := by
  exact hG.conj_adjoint S

/-- The Gram matrix of actual transformed supported vectors. -/
def vectorGram (f : Fin 2 → H) : H2 := fun i j => inner ℂ (f i) (f j)

/-- The Gram matrix of the two vectors after applying the bounded resource operator. -/
def resourceGram (S : H →L[ℂ] H) (f : Fin 2 → H) : H2 :=
  vectorGram (fun i => S (f i))

/-- Parseval for arbitrary two vectors; no independence or normalization is needed. -/
theorem hasSum_lift_diagonal_gram (b : HilbertBasis ι ℂ H)
    (f : Fin 2 → H) (M : H2) :
    HasSum (fun k => inner ℂ (b k) (lift f M (b k)))
      (Matrix.trace (vectorGram f * M)) := by
  have h : HasSum
      (fun k => ∑ i : Fin 2, ∑ j : Fin 2,
        M i j * (inner ℂ (f j) (b k) * inner ℂ (b k) (f i)))
      (∑ i : Fin 2, ∑ j : Fin 2, M i j * inner ℂ (f j) (f i)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    exact (b.hasSum_inner_mul_inner (f j) (f i)).mul_left (M i j)
  convert h using 1
  · ext k
    simp [lift_apply, inner_add_right, inner_smul_right, add_mul, mul_assoc]
  · simp [Matrix.trace, Matrix.mul_apply, vectorGram, Fin.sum_univ_two]
    ring

theorem resourceSandwich_lift (S : H →L[ℂ] H) (f : Fin 2 → H) (M : H2) :
    resourceSandwich S (lift f M) = lift (fun i => S (f i)) M := by
  ext x
  simp only [resourceSandwich, mul_apply_eq_comp, lift_apply, map_sum, map_smul,
    ContinuousLinearMap.adjoint_inner_right]

theorem hasSum_resourceSandwich_lift_diagonal (b : HilbertBasis ι ℂ H)
    (S : H →L[ℂ] H) (f : Fin 2 → H) (M : H2) :
    HasSum (particleDiagonal b (resourceSandwich S (lift f M)))
      (Matrix.trace (resourceGram S f * M)).re := by
  rw [resourceSandwich_lift]
  exact Complex.hasSum_re (hasSum_lift_diagonal_gram b (fun i => S (f i)) M)

theorem resourceSandwich_add_smul (S G A : H →L[ℂ] H) (r : ℝ) :
    resourceSandwich S (G + r • A) = resourceSandwich S G + r • resourceSandwich S A := by
  simp [resourceSandwich, mul_add, add_mul]

/-- Full bounded-resource trace transport for a finite initial positive trace.
The increment is derived globally from Parseval. -/
theorem boundedResourceTrace_transport (b : HilbertBasis ι ℂ H)
    (S G : H →L[ℂ] H) (hG : G.IsPositive)
    (hfinite : boundedResourceTrace b S G ≠ ∞)
    (f : Fin 2 → H) (M : H2) (r : ℝ)
    (hpert : (G + r • lift f M).IsPositive) :
    boundedResourceTrace b S (G + r • lift f M) ≠ ∞ ∧
    (boundedResourceTrace b S (G + r • lift f M)).toReal =
      (boundedResourceTrace b S G).toReal + r * (Matrix.trace (resourceGram S f * M)).re := by
  have hg := summable_particleDiagonal_of_trace_ne_top b (resourceSandwich_positive S hG) hfinite
  have ha := hasSum_resourceSandwich_lift_diagonal b S f M
  have hp : HasSum (particleDiagonal b (resourceSandwich S (G + r • lift f M)))
      ((∑' k, particleDiagonal b (resourceSandwich S G) k) +
        r * (Matrix.trace (resourceGram S f * M)).re) := by
    convert hg.hasSum.add (ha.mul_left r) using 1
    ext k
    rw [resourceSandwich_add_smul, particleDiagonal_add, particleDiagonal_real_smul]
  have hpp := resourceSandwich_positive S hpert
  have hn : 0 ≤ ∑' k, particleDiagonal b (resourceSandwich S (G + r • lift f M)) k :=
    tsum_nonneg (particleDiagonal_nonneg b hpp)
  have hng : 0 ≤ ∑' k, particleDiagonal b (resourceSandwich S G) k :=
    tsum_nonneg (particleDiagonal_nonneg b (resourceSandwich_positive S hG))
  constructor
  · exact hp.summable.tsum_ofReal_ne_top
  · rw [boundedResourceTrace, positiveParticleTrace_eq_ofReal_tsum b hpp hp.summable,
      ENNReal.toReal_ofReal hn, hp.tsum_eq, boundedResourceTrace,
      positiveParticleTrace_eq_ofReal_tsum b (resourceSandwich_positive S hG) hg,
      ENNReal.toReal_ofReal hng]

/-- Actual bounded-resource trace preservation, including infinite traces. -/
theorem boundedResourceTrace_preserved_extended (b : HilbertBasis ι ℂ H)
    (S G : H →L[ℂ] H) (hG : G.IsPositive)
    (f : Fin 2 → H) (M : H2) (hzero : Matrix.trace (resourceGram S f * M) = 0)
    (r : ℝ) (hpert : (G + r • lift f M).IsPositive) :
    boundedResourceTrace b S (G + r • lift f M) = boundedResourceTrace b S G := by
  have ha := hasSum_resourceSandwich_lift_diagonal b S f M
  rw [hzero, Complex.zero_re] at ha
  by_cases hfinite : boundedResourceTrace b S G ≠ ∞
  · have h := boundedResourceTrace_transport b S G hG hfinite f M r hpert
    apply (ENNReal.toReal_eq_toReal_iff' h.1 hfinite).mp
    simpa [hzero] using h.2
  · have hg : boundedResourceTrace b S G = ∞ := not_ne_iff.mp hfinite
    rw [hg]
    by_contra hpfinite
    have hp := summable_particleDiagonal_of_trace_ne_top b
      (resourceSandwich_positive S hpert) hpfinite
    have hsum : Summable (particleDiagonal b (resourceSandwich S G)) := by
      convert hp.sub (ha.summable.mul_left r) using 1
      ext k
      rw [resourceSandwich_add_smul, particleDiagonal_add,
        particleDiagonal_real_smul, add_sub_cancel_right]
    exact hfinite hsum.tsum_ofReal_ne_top

end C112.Hilbert
