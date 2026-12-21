/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.Fredholm.Binet.Formula
import LeanPool.KPZDirectedLandscape.Fredholm.Andreief.Integral

/-!
# Admissibility of finite-rank Fredholm kernels

Cauchy–Binet splits each sampled minor into products of two determinants.
Andréief shows that cross integrability suffices for each product and computes
its integral. Orders above the number of factors vanish pointwise.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace KPZDirectedLandscape.Fredholm

section FiniteRank

variable {X 𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

/-- A kernel given by a finite sum of separated products. -/
@[expose] noncomputable def finiteRankKernel (f g : Fin r → X → 𝕜) (x y : X) : 𝕜 :=
  ∑ j, f j x * g j y

private abbrev SelectedFactors (k r : ℕ) :=
  ↥((Finset.univ : Finset (Fin r)).powersetCard k)

private def factorEmbedding {k r : ℕ} (s : SelectedFactors k r) : Fin k ↪o Fin r :=
  s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2

private noncomputable def selectedMinorProduct {k : ℕ} (f g : Fin r → X → 𝕜)
    (s : SelectedFactors k r) : (Fin k → X) → 𝕜 := fun z =>
  (Matrix.of fun i j => f (factorEmbedding s j) (z i)).det *
    (Matrix.of fun i j => g (factorEmbedding s i) (z j)).det

private theorem finiteRank_minor_eq_sum {k : ℕ} (f g : Fin r → X → 𝕜)
    (z : Fin k → X) :
    minor (finiteRankKernel f g) z =
      ∑ s ∈ ((Finset.univ : Finset (Fin r)).powersetCard k).attach,
        selectedMinorProduct f g s z := by
  let A : Matrix (Fin k) (Fin r) 𝕜 := Matrix.of fun i a => f a (z i)
  let C : Matrix (Fin r) (Fin k) 𝕜 := Matrix.of fun a j => g a (z j)
  change (A * C).det = _
  exact det_mul_eq_sum_powersetCard A C

private theorem finiteRank_minor_eq_zero {k : ℕ} (hrk : r < k)
    (f g : Fin r → X → 𝕜) (z : Fin k → X) :
    minor (finiteRankKernel f g) z = 0 := by
  have hEmpty : (Finset.univ : Finset (Fin r)).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_univ, Fintype.card_fin] using hrk)
  rw [finiteRank_minor_eq_sum]
  exact Finset.sum_eq_zero fun s _ => False.elim
    (Finset.notMem_empty s.val (hEmpty ▸ s.property))

variable [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem selectedMinorProduct_integral {k : ℕ} (f g : Fin r → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun x => g i x * f j x) μ) (s : SelectedFactors k r) :
    Integrable (selectedMinorProduct f g s) (tupleMeasure μ k) ∧
      (∫ z, selectedMinorProduct f g s z ∂tupleMeasure μ k) =
        (k.factorial : 𝕜) *
          (Matrix.of fun i j => ∫ x, g (factorEmbedding s i) x * f (factorEmbedding s j) x ∂μ).det
            := by
  have h := integral_det_mul_eq_factorial_mul_det_integral μ
    (g ∘ factorEmbedding s) (f ∘ factorEmbedding s)
    (fun i j => hfg (factorEmbedding s i) (factorEmbedding s j))
  unfold selectedMinorProduct
  simpa only [tupleMeasure, Function.comp_apply, mul_comm] using h

theorem isAdmissible_finiteRankKernel (f g : Fin r → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun x => g i x * f j x) μ) :
    IsAdmissible μ (finiteRankKernel f g) := by
  constructor
  · intro k
    rw [show minor (k := k) (finiteRankKernel f g) = _ from funext (finiteRank_minor_eq_sum f g)]
    exact integrable_finsetSum _ (fun s _ => (selectedMinorProduct_integral f g hfg s).1)
  · refine summable_of_ne_finset_zero (s := Finset.range (r + 1)) (fun k hk => ?_)
    have hrk : r < k := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))
    simp only [finiteRank_minor_eq_zero hrk, norm_zero, integral_zero, zero_div]

/-- The order integral is the factorial times the sum of principal minors
of the matrix of cross integrals, including the empty principal minor. -/
theorem integral_finiteRankKernel_minor (f g : Fin r → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun x => g i x * f j x) μ) (k : ℕ) :
    (∫ z, minor (finiteRankKernel f g) z ∂tupleMeasure μ k) =
      (k.factorial : 𝕜) *
        ∑ s ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
          ((Matrix.of fun i j => ∫ x, g i x * f j x ∂μ).submatrix
            (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det := by
  simp_rw [finiteRank_minor_eq_sum]
  let B : Matrix (Fin r) (Fin r) 𝕜 := Matrix.of fun i j => ∫ x, g i x * f j x ∂μ
  let principal (s : Finset (Fin r)) : 𝕜 :=
    (B.submatrix (Subtype.val : s → Fin r) (Subtype.val : s → Fin r)).det
  let subsets := (Finset.univ : Finset (Fin r)).powersetCard k
  change (∫ z, ∑ s ∈ subsets.attach, selectedMinorProduct f g s z ∂tupleMeasure μ k) =
    (k.factorial : 𝕜) * ∑ s ∈ subsets, principal s
  rw [integral_finsetSum _ (f := selectedMinorProduct f g)
    (fun s _ => (selectedMinorProduct_integral f g hfg s).1),
    ← Finset.sum_attach subsets principal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(selectedMinorProduct_integral f g hfg s).2]
  let e := (s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).2).toEquiv
  exact congrArg ((k.factorial : 𝕜) * ·)
    (Matrix.det_submatrix_equiv_self e (B.submatrix Subtype.val Subtype.val))

end FiniteRank

end KPZDirectedLandscape.Fredholm
