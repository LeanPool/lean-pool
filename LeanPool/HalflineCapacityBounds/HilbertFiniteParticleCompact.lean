/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertParticleTraceBasis
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Finite genuine positive particle trace gives an actual compact bounded
operator on an arbitrary complex Hilbert space. We derive an absolutely
operator-norm-summable series of rank-one operators from the CFC square root
and the actual positive trace, with no compactness or nuclearity premise. -/

@[expose] public section


noncomputable section
open InnerProductSpace Filter
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- The square-root basis images have summable squared norms, derived from
finiteness of the actual positive diagonal particle trace. -/
theorem summable_norm_sq_sqrt_of_trace_ne_top (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    Summable (fun k => ‖CFC.sqrt G (b k)‖ ^ 2) := by
  have h := summable_particleDiagonal_of_trace_ne_top b hG hfinite
  have heq : particleDiagonal b G = (fun k => ‖CFC.sqrt G (b k)‖ ^ 2) :=
    funext (particleDiagonal_eq_norm_sq_sqrt b hG)
  exact heq ▸ h

omit [CompleteSpace H] in
/-- A rank-one operator is compact because it factors continuously through
one complex scalar. -/
theorem isCompactOperator_rankOne (x y : H) :
    IsCompactOperator (rankOne ℂ x y) := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  simpa only [rankOne_def', ContinuousLinearMap.coe_comp, Function.comp_def] using h

/-- A selfadjoint operator with summable squared basis-image norms has a
norm-convergent rank-one expansion for its square. -/
theorem hasSum_rankOne_square (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : IsSelfAdjoint S) (hsum : Summable (fun k => ‖S (b k)‖ ^ 2)) :
    HasSum (fun k => rankOne ℂ (S (b k)) (S (b k))) (S * S) := by
  have hr : Summable (fun k => rankOne ℂ (S (b k)) (S (b k))) :=
    hsum.of_norm_bounded (fun k => by simp [pow_two])
  have heq : (∑' k, rankOne ℂ (S (b k)) (S (b k))) = S * S := by
    ext x
    have hpoint := hr.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)
    have hb := (b.hasSum_repr (S x)).mapL S
    have hsym (u v : H) : inner ℂ (S u) v = inner ℂ u (S v) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS u v
    have hb' : HasSum (fun k => rankOne ℂ (S (b k)) (S (b k)) x) ((S * S) x) := by
      convert hb using 1
      · ext k
        simp only [rankOne_apply, b.repr_apply_apply, map_smul, hsym]
      · rw [mul_apply_eq_comp]
    exact hpoint.unique hb'
  exact heq ▸ hr.hasSum

omit [CompleteSpace H] in
/-- Finite partial sums in the actual rank-one expansion are compact. -/
theorem isCompactOperator_sum_rankOne (s : Finset ι) (v : ι → H) :
    IsCompactOperator ((∑ k ∈ s, rankOne ℂ (v k) (v k)) : H →L[ℂ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (isCompactOperator_rankOne (v k) (v k)).add ih

/-- Actual compactness of the square is derived from an operator-norm limit
of finite sums, rather than stipulated in a Hilbert-Schmidt/nuclearity input. -/
theorem isCompactOperator_square_of_summable_norm_sq
    (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H) (hS : IsSelfAdjoint S)
    (hsum : Summable (fun k => ‖S (b k)‖ ^ 2)) :
    IsCompactOperator (S * S) := by
  apply isCompactOperator_of_tendsto (hasSum_rankOne_square b S hS hsum)
  exact Eventually.of_forall (fun s => isCompactOperator_sum_rankOne s (fun k => S (b k)))

/-- The norm of each rank-one square-root term is exactly the original
positive density's diagonal contribution, rather than an assumed estimate. -/
theorem norm_rankOne_sqrt_eq_particleDiagonal (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive) (k : ι) :
    ‖rankOne ℂ (CFC.sqrt G (b k)) (CFC.sqrt G (b k))‖ =
      particleDiagonal b G k := by
  rw [particleDiagonal_eq_norm_sq_sqrt b hG]
  simp [pow_two]

/-- The actual density is the operator-norm sum of the derived rank-one
square-root terms. In particular the finite approximants converge in the
bounded-operator topology, not just strongly on each vector. -/
theorem hasSum_rankOne_sqrt_of_trace_ne_top (b : HilbertBasis ι ℂ H)
    {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) :
    HasSum (fun k => rankOne ℂ (CFC.sqrt G (b k)) (CFC.sqrt G (b k))) G := by
  have hs := positive_sqrt_factorization G hG
  simpa only [hs.2.2] using
    hasSum_rankOne_square b (CFC.sqrt G) hs.2.1
      (summable_norm_sq_sqrt_of_trace_ne_top b hG hfinite)

/-- A genuinely positive bounded operator with finite genuine extended
particle trace is a compact operator. The Hilbert basis and ambient space
are unrestricted; countability and a spectral decomposition are not inputs. -/
theorem isCompactOperator_of_positiveParticleTrace_ne_top
    (b : HilbertBasis ι ℂ H) {G : H →L[ℂ] H} (hG : G.IsPositive)
    (hfinite : positiveParticleTrace b G ≠ ∞) : IsCompactOperator G := by
  have hs := positive_sqrt_factorization G hG
  rw [← hs.2.2]
  exact isCompactOperator_square_of_summable_norm_sq b (CFC.sqrt G) hs.2.1
    (summable_norm_sq_sqrt_of_trace_ne_top b hG hfinite)

end C112.Hilbert

end
