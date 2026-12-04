/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteCancellation
public import LeanPool.HalflineCapacityBounds.C112RankOneProducts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Operator-norm rank-one expansion of the Hermite perturbation in Appendix A.8. -/

@[expose] public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace C112

/-- An explicit operator-norm rank-one expansion with summable total rank-one norm. -/
structure RankOneExpansion (ι : Type*) {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) where
  /-- The output vector in each rank-one term. -/
  left : ι → F
  /-- The vector defining the inner-product functional in each term. -/
  right : ι → E
  mass : Summable (fun i ↦ ‖left i‖ * ‖right i‖)
  hasSum_rankOne : HasSum (fun i ↦ rankOne ℂ (left i) (right i)) T

namespace RankOneExpansion

variable {ι κ : Type*}
    {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The one-term expansion of a rank-one operator. -/
def single (x : F) (y : E) : RankOneExpansion Unit (rankOne ℂ x y) where
  left := fun _ ↦ x
  right := fun _ ↦ y
  mass := (hasSum_fintype _).summable
  hasSum_rankOne := by simp

/-- Add two expansions by indexing their terms with a disjoint sum. -/
def add {S T : E →L[ℂ] F} (X : RankOneExpansion ι S) (Y : RankOneExpansion κ T) :
    RankOneExpansion (ι ⊕ κ) (S + T) where
  left := Sum.elim X.left Y.left
  right := Sum.elim X.right Y.right
  mass := by
    apply Summable.sum
    · exact X.mass
    · exact Y.mass
  hasSum_rankOne := X.hasSum_rankOne.sum Y.hasSum_rankOne

/-- Scale an expansion by multiplying each output vector by the scalar. -/
def smul {T : E →L[ℂ] F} (X : RankOneExpansion ι T) (c : ℂ) :
    RankOneExpansion ι (c • T) where
  left := fun i ↦ c • X.left i
  right := X.right
  mass := by
    simpa only [norm_smul, mul_assoc] using X.mass.mul_left ‖c‖
  hasSum_rankOne := by
    simpa only [map_smul, smul_apply] using X.hasSum_rankOne.const_smul c

/-- The same expansion after bounded left and right multiplication, including compression. -/
def sandwich [CompleteSpace E] [CompleteSpace H] {T : E →L[ℂ] F}
    (X : RankOneExpansion ι T) (L : F →L[ℂ] G) (R : H →L[ℂ] E) :
    RankOneExpansion ι ((L.comp T).comp R) where
  left := fun i ↦ L (X.left i)
  right := fun i ↦ R.adjoint (X.right i)
  mass := by
    apply (X.mass.mul_left (‖L‖ * ‖R.adjoint‖)).of_nonneg_of_le
    · exact fun i ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · intro i
      calc
        _ ≤ (‖L‖ * ‖X.left i‖) * (‖R.adjoint‖ * ‖X.right i‖) :=
          mul_le_mul (L.le_opNorm _) (R.adjoint.le_opNorm _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
  hasSum_rankOne := by
    let Q := ((compL ℂ H E G).flip R).comp (compL ℂ E F G L)
    simpa only [Q, comp_apply, flip_apply, compL_apply, comp_rankOne, rankOne_comp] using
      X.hasSum_rankOne.mapL Q

/-- The self-adjoint off-diagonal lift of an expansion is a sum of orthogonal pairs. -/
theorem hasSum_orthogonalPairs [CompleteSpace E] [CompleteSpace H] {T : E →L[ℂ] F}
    (X : RankOneExpansion ι T) (jF : F →L[ℂ] H) (jE : E →L[ℂ] H)
    (horth : ∀ x y, ⟪jF x, jE y⟫_ℂ = 0) :
    let a := fun i ↦ jF (X.left i)
    let b := fun i ↦ jE (X.right i)
    let W := (jF.comp T).comp jE.adjoint
    (∀ i, ⟪a i, b i⟫_ℂ = 0) ∧
      HasSum (fun i ↦ rankOne ℂ (a i) (b i) + rankOne ℂ (b i) (a i)) (W + W.adjoint) ∧
      Summable (fun i ↦ ‖a i‖ * ‖b i‖) := by
  intro a b W
  let Q := X.sandwich jF jE.adjoint
  have hsum : HasSum (fun i ↦ rankOne ℂ (a i) (b i)) W := by
    simpa [a, b, W, Q, sandwich, adjoint_adjoint] using Q.hasSum_rankOne
  let adj : (H →L[ℂ] H) →L⋆[ℂ] (H →L[ℂ] H) :=
    (adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).toLinearIsometry.toContinuousLinearMap
  have hsum' : HasSum (fun i ↦ rankOne ℂ (b i) (a i)) W.adjoint := by
    simpa only [adj, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, adjoint_rankOne] using hsum.mapL adj
  refine ⟨fun i ↦ horth _ _, hsum.add hsum', ?_⟩
  simpa [a, b, Q, sandwich, adjoint_adjoint] using Q.mass

end RankOneExpansion

private theorem hilbertBasis_hasSum_sq {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i ↦ ‖⟪e i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    e.repr_apply_apply] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e.repr x)

/-- Transposing the nonnegative matrix of squared entries transfers basis square
summability to the adjoint in the other Hilbert basis. -/
theorem summable_adjoint_norm_sq {ι κ E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F) (T : E →L[ℂ] F)
    (hT : Summable (fun i ↦ ‖T (e i)‖ ^ 2)) :
    Summable (fun j ↦ ‖T.adjoint (f j)‖ ^ 2) := by
  let a (p : ι × κ) := ‖⟪f p.2, T (e p.1)⟫_ℂ‖ ^ 2
  have hrow (i : ι) := hilbertBasis_hasSum_sq f (T (e i))
  have hc : Summable a := by
    apply (summable_prod_of_nonneg (show 0 ≤ a from fun _ ↦ sq_nonneg _)).2
    exact ⟨fun i ↦ (hrow i).summable, by simpa only [a, fun i ↦ (hrow i).tsum_eq] using hT⟩
  have hflip : Summable (fun p : κ × ι ↦ a (p.2, p.1)) :=
    (Equiv.prodComm κ ι).summable_iff.mpr hc
  obtain ⟨_, hs⟩ := (summable_prod_of_nonneg
    (show 0 ≤ fun p : κ × ι ↦ a (p.2, p.1) from fun _ ↦ sq_nonneg _)).1 hflip
  have hcol (j : κ) : HasSum (fun i ↦ a (i, j)) (‖T.adjoint (f j)‖ ^ 2) := by
    simpa only [a, adjoint_inner_right, norm_inner_symm] using
      hilbertBasis_hasSum_sq e (T.adjoint (f j))
  simpa only [fun j ↦ (hcol j).tsum_eq] using hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem summable_left_comp_norm_sq (e : HilbertBasis ℕ ℂ E) (L T : E →L[ℂ] E)
    (h : Summable (fun i ↦ ‖T (e i)‖ ^ 2)) :
    Summable (fun i ↦ ‖(L.comp T) (e i)‖ ^ 2) := by
  apply (h.mul_left (‖L‖ ^ 2)).of_nonneg_of_le
  · exact fun i ↦ sq_nonneg _
  · intro i
    rw [comp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _

/-- The exact A.8 perturbation has a norm-summable expansion, using the A.7
commutator identity and the diagonal remainder actions on the two Hermite bases. -/
def hermitePerturbationRankOneExpansion
    (e f : HilbertBasis ℕ ℂ E) (J U A D Ra Rb : E →L[ℂ] E)
    (κ : ℂ) (α β : E) (a b : ℕ → ℂ)
    (hA : A = 1 + κ • J + Ra) (hD : D = 1 - κ • J + Rb)
    (hComm : J * U - U * J = (1 / 2 : ℂ) • rankOne ℂ α β -
      (1 / 2 : ℂ) • (J * U * J))
    (ha : Summable (fun i ↦ ‖a i‖)) (hb : Summable (fun i ↦ ‖b i‖))
    (hRa : ∀ i, Ra (e i) = a i • e i) (hRb : ∀ i, Rb (f i) = b i • f i)
    (hJ : Summable (fun i ↦ ‖J (e i)‖ ^ 2))
    (hJadj : Summable (fun i ↦ ‖J.adjoint (f i)‖ ^ 2)) :
    RankOneExpansion (((Unit ⊕ ℕ) ⊕ ℕ) ⊕ ℕ) (A * U * D - U) := by
  have hJadj_e := summable_adjoint_norm_sq e e J hJ
  have hS : Summable (fun i ↦ ‖(J * U).adjoint (e i)‖ ^ 2) := by
    simpa only [mul_def, adjoint_comp] using
      summable_left_comp_norm_sq e U.adjoint J.adjoint hJadj_e
  have hS' : Summable (fun i ↦ ‖(J * U) (f i)‖ ^ 2) := by
    simpa only [adjoint_adjoint] using summable_adjoint_norm_sq e f (J * U).adjoint hS
  have hQ := hasSum_rankOne_hilbertSchmidt_product f (J * U) J.adjoint hS' hJadj
  let Q : RankOneExpansion ℕ (J * U * J) :=
    ⟨fun i ↦ (J * U) (f i), fun i ↦ J.adjoint (f i), hQ.1,
      by simpa only [adjoint_adjoint, mul_def] using hQ.2⟩
  have hRa' := hasSum_rankOne_diagonal e Ra a ha hRa
  have hRb' := hasSum_rankOne_diagonal f Rb b hb hRb
  let X : RankOneExpansion ℕ Ra :=
    ⟨fun i ↦ a i • e i, e, by simpa only [hRa'.1] using ha, hRa'.2⟩
  let Y : RankOneExpansion ℕ Rb :=
    ⟨fun i ↦ b i • f i, f, by simpa only [hRb'.1] using hb, hRb'.2⟩
  let Ya := X.sandwich (ContinuousLinearMap.id ℂ E) (U * D)
  let Yb := Y.sandwich ((1 + κ • J) * U) (ContinuousLinearMap.id ℂ E)
  have heq : A * U * D - U =
      ((κ / 2) • rankOne ℂ α β + (-(κ / 2) - κ ^ 2) • (J * U * J)) +
        Ra * U * D + (1 + κ • J) * U * Rb := by
    rw [weighted_hermite_perturbation _ _ _ _ _ _ _ hA hD, hComm]
    simp only [smul_sub, smul_smul, sub_smul, neg_smul, div_eq_mul_inv, one_mul]
    abel
  rw [heq]
  have h := (((RankOneExpansion.single α β).smul (κ / 2)).add
      (Q.smul (-(κ / 2) - κ ^ 2))).add Ya |>.add Yb
  simpa only [Ya, Yb, mul_def, id_comp, comp_id, comp_assoc] using h

end C112

end

end
