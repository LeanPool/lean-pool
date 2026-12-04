/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.HilbertResourceTrace
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Transport of the actual positive trace defined by bounded resource cutoffs.
Neither the trace increments nor their limiting equality are postulated. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace Filter
open scoped ComplexOrder ENNReal Topology
namespace C112.Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

theorem tsum_norm_sq_adjoint (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) =
      ∑' j, ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2) := by
  calc
    (∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)) =
        ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (b j) (A (b i))‖ ^ 2) := by
      apply tsum_congr
      intro i
      exact (tsum_ofReal_norm_sq_inner b (A (b i))).symm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b j) (A (b i))‖ ^ 2) :=
      tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (A.adjoint (b j))‖ ^ 2) := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro i
      rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    _ = ∑' j, ENNReal.ofReal (‖A.adjoint (b j)‖ ^ 2) := by
      apply tsum_congr
      intro j
      exact tsum_ofReal_norm_sq_inner b (A.adjoint (b j))

theorem resourceSandwich_diagonal_sqrt (b : HilbertBasis ι ℂ H)
    (S G : H →L[ℂ] H) (hG : G.IsPositive) (k : ι) :
    particleDiagonal b (resourceSandwich S G) k =
      ‖CFC.sqrt G (S.adjoint (b k))‖ ^ 2 := by
  have hf := positive_sqrt_factorization G hG
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hf.2.1
  have hh := hs (S.adjoint (b k)) (CFC.sqrt G (S.adjoint (b k)))
  change inner ℂ (CFC.sqrt G (S.adjoint (b k))) (CFC.sqrt G (S.adjoint (b k))) =
    inner ℂ (S.adjoint (b k)) (CFC.sqrt G (CFC.sqrt G (S.adjoint (b k)))) at hh
  simp only [particleDiagonal, resourceSandwich, mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left]
  nth_rw 1 [← hf.2.2]
  rw [mul_apply_eq_comp, ← hh]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (CFC.sqrt G (S.adjoint (b k)))

/-- The actual cutoff trace is a sum of the resource norms of sqrt(G) basis
vectors. This identity is proved by Parseval and adjoints, including infinity. -/
theorem boundedResourceTrace_eq_tsum_norm (b : HilbertBasis ι ℂ H)
    (S G : H →L[ℂ] H) (hG : G.IsPositive) :
    boundedResourceTrace b S G =
      ∑' k, ENNReal.ofReal (‖S (CFC.sqrt G (b k))‖ ^ 2) := by
  unfold boundedResourceTrace positiveParticleTrace
  simp_rw [resourceSandwich_diagonal_sqrt b S G hG]
  have h := tsum_norm_sq_adjoint b (CFC.sqrt G * S.adjoint)
  have hs : (CFC.sqrt G).adjoint = CFC.sqrt G :=
    (positive_sqrt_factorization G hG).2.1
  have hadj : (CFC.sqrt G * S.adjoint).adjoint = S * CFC.sqrt G := by
    change star (CFC.sqrt G * star S) = S * CFC.sqrt G
    rw [star_mul, star_star]
    exact congrArg (fun X => S * X) hs
  simpa only [hadj, mul_apply_eq_comp] using h

/-- A bounded increasing approximation to a resource square root. Monotonicity
is required only for the quadratic resource, not for the square-root operator. -/
structure ResourceCutoffs where
  /-- The bounded linear operators used to approximate the resource. -/
  cutoff : ℕ → H →L[ℂ] H
  monotone_norm : ∀ x : H, Monotone (fun n => ‖cutoff n x‖ ^ 2)

/-- The extended resource trace obtained as the supremum of bounded cutoff traces. -/
def positiveResourceTrace (b : HilbertBasis ι ℂ H) (R : ResourceCutoffs (H := H))
    (G : H →L[ℂ] H) : ℝ≥0∞ := ⨆ n, boundedResourceTrace b (R.cutoff n) G

theorem boundedResourceTrace_monotone (b : HilbertBasis ι ℂ H)
    (R : ResourceCutoffs (H := H)) {G : H →L[ℂ] H} (hG : G.IsPositive) :
    Monotone (fun n => boundedResourceTrace b (R.cutoff n) G) := by
  intro m n hmn
  change boundedResourceTrace b (R.cutoff m) G ≤ boundedResourceTrace b (R.cutoff n) G
  rw [boundedResourceTrace_eq_tsum_norm b _ G hG,
    boundedResourceTrace_eq_tsum_norm b _ G hG]
  apply tsum_le_tsum
  intro k
  exact ENNReal.ofReal_le_ofReal (R.monotone_norm _ hmn)

theorem positiveResourceTrace_basis_independent
    {κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (R : ResourceCutoffs (H := H)) {G : H →L[ℂ] H} (hG : G.IsPositive) :
    positiveResourceTrace b R G = positiveResourceTrace c R G := by
  unfold positiveResourceTrace boundedResourceTrace
  congr 1
  ext n
  exact positiveParticleTrace_basis_independent b c (resourceSandwich_positive _ hG)

/-- Full finite positive cutoff resource trace transport. The signed cutoff
increments converge to zero; individual cutoffs need not preserve the trace. -/
theorem positiveResourceTrace_preserved (b : HilbertBasis ι ℂ H)
    (R : ResourceCutoffs (H := H)) (G : H →L[ℂ] H) (hG : G.IsPositive)
    (hfinite : positiveResourceTrace b R G ≠ ∞)
    (f : Fin 2 → H) (M : H2) (r : ℝ)
    (hincrement : Tendsto (fun n => (Matrix.trace (resourceGram (R.cutoff n) f * M)).re)
      atTop (𝓝 0))
    (hpert : (G + r • lift f M).IsPositive) :
    positiveResourceTrace b R (G + r • lift f M) = positiveResourceTrace b R G := by
  have hcfinite (n : ℕ) : boundedResourceTrace b (R.cutoff n) G ≠ ∞ := by
    exact ne_top_of_le_ne_top hfinite (le_iSup (fun n => boundedResourceTrace b (R.cutoff n) G) n)
  have hbase : Tendsto (fun n => (boundedResourceTrace b (R.cutoff n) G).toReal)
      atTop (𝓝 (positiveResourceTrace b R G).toReal) :=
    (ENNReal.tendsto_toReal hfinite).comp
      (tendsto_atTop_iSup (boundedResourceTrace_monotone b R hG))
  have htr (n : ℕ) := boundedResourceTrace_transport b (R.cutoff n) G hG
    (hcfinite n) f M r hpert
  have hlim : Tendsto (fun n => (boundedResourceTrace b (R.cutoff n) (G + r • lift f M)).toReal)
      atTop (𝓝 (positiveResourceTrace b R G).toReal) := by
    have ht := hbase.add ((tendsto_const_nhds (x := r)).mul hincrement)
    simp only [mul_zero, add_zero] at ht
    convert ht using 1
    ext n
    exact (htr n).2
  have hlim' : Tendsto (fun n => boundedResourceTrace b (R.cutoff n) (G + r • lift f M))
      atTop (𝓝 (positiveResourceTrace b R G)) :=
    (ENNReal.tendsto_toReal_iff (fun n => (htr n).1) hfinite).mp hlim
  exact iSup_eq_of_tendsto (boundedResourceTrace_monotone b R hpert) hlim'

end C112.Hilbert
