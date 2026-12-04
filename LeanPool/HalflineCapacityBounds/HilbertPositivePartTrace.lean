/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.HilbertFiniteParticleCompact
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! Positive trace bounds for an actual CFC positive part. -/

@[expose] public section


noncomputable section
open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ENNReal
namespace C112.Hilbert

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ η : Type*}

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Projection onto the nonnegative spectral subspace (the kernel of the
negative part). This includes the zero spectral subspace. -/
private def positiveSupport (D : H →L[ℂ] H) : H →L[ℂ] H := by
  exact D⁻.ker.starProjection

private theorem norm_positiveSupport_le (D : H →L[ℂ] H) :
    ‖positiveSupport D‖ ≤ 1 := by
  exact Submodule.starProjection_norm_le D⁻.ker

/-- The quadratic form of the positive part equals the signed form evaluated
on the projection that kills the strictly negative spectral subspace. -/
private theorem inner_posPart_eq_support (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (x : H) :
    ⟪x, D⁺ x⟫ = ⟪positiveSupport D x, D (positiveSupport D x)⟫ := by
  let P : H →L[ℂ] H := D⁻.ker.starProjection
  change ⟪x, D⁺ x⟫ = ⟪P x, D (P x)⟫
  have himage (z : H) : P (D⁺ z) = D⁺ z := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact DFunLike.congr_fun (CFC.negPart_mul_posPart D) z
  have hneg : D⁻ (P x) = 0 := D⁻.ker.starProjection_apply_mem x
  have hpos : D⁺ (P x) = D⁺ x := by
    apply ext_inner_left ℂ
    intro z
    have hsym (u v : H) : ⟪D⁺ u, v⟫ = ⟪u, D⁺ v⟫ :=
      isSelfAdjoint_iff_isSymmetric.mp (CFC.posPart_nonneg D).isSelfAdjoint u v
    have hP (u v : H) : ⟪P u, v⟫ = ⟪u, P v⟫ := D⁻.ker.inner_starProjection_left_eq_right u v
    rw [← hsym z (P x), ← hsym z x, ← hP, himage]
  have happly : D (P x) = D⁺ x := by
    have hx := DFunLike.congr_fun (CFC.posPart_sub_negPart D hD) (P x)
    change D⁺ (P x) - D⁻ (P x) = D (P x) at hx
    rw [hpos, hneg, sub_zero] at hx
    exact hx.symm
  rw [happly, D⁻.ker.inner_starProjection_left_eq_right, himage]

private theorem sum_sq_inner_contraction_le (b : HilbertBasis ι ℂ K)
    (L : K →L[ℂ] H) (hL : ‖L‖ ≤ 1) (x : H) (s : Finset ι) :
    (∑ i ∈ s, ‖⟪L (b i), x⟫‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have hadj : ‖L.adjoint x‖ ≤ ‖x‖ := by
    calc
      ‖L.adjoint x‖ ≤ ‖L.adjoint‖ * ‖x‖ := le_opNorm ..
      _ ≤ ‖x‖ := by
        rw [LinearIsometryEquiv.norm_map]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg x)
  simp_rw [← adjoint_inner_right]
  exact (b.orthonormal.sum_inner_products_le (L.adjoint x)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hadj 2)

/-- A signed rank-one term contributes at most the product of its two
vector norms to every finite diagonal sum evaluated through a contraction. -/
private theorem sum_re_rankOne_contraction_le (b : HilbertBasis ι ℂ K)
    (L : K →L[ℂ] H) (hL : ‖L‖ ≤ 1) (u v : H) (s : Finset ι) :
    (∑ i ∈ s, ⟪L (b i), rankOne ℂ u v (L (b i))⟫.re) ≤ ‖u‖ * ‖v‖ := by
  let a : ι → ℝ := fun i => ‖⟪L (b i), u⟫‖
  let c : ι → ℝ := fun i => ‖⟪L (b i), v⟫‖
  calc
    _ ≤ ∑ i ∈ s, a i * c i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖⟪L (b i), rankOne ℂ u v (L (b i))⟫‖ := Complex.re_le_norm _
        _ = _ := by
          simp only [rankOne_apply, inner_smul_right, norm_mul, a, c]
          rw [norm_inner_symm (𝕜 := ℂ) v (L (b i)), mul_comm]
    _ ≤ ‖u‖ * ‖v‖ := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq s a c
      have hu := sum_sq_inner_contraction_le b L hL u s
      have hv := sum_sq_inner_contraction_le b L hL v s
      have hbound := hsq.trans (mul_le_mul hu hv
        (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) (sq_nonneg ‖u‖))
      rw [← mul_pow] at hbound
      have hl : 0 ≤ ∑ i ∈ s, a i * c i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖u‖ * ‖v‖), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem positiveParticleTrace_positivePart_le_of_series
    (b : HilbertBasis ι ℂ H) {D N R : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (hN : N ≤ 0) (hdecomp : D = N + R)
    (A : η → H →L[ℂ] H) (mass : η → ℝ) (hR : HasSum A R) (hmass : Summable mass)
    (hbound : ∀ i s,
      ∑ k ∈ s, ⟪positiveSupport D (b k), A i (positiveSupport D (b k))⟫.re ≤ mass i) :
    positiveParticleTrace b D⁺ ≤ ENNReal.ofReal (∑' i, mass i) := by
  rw [positiveParticleTrace_eq_iSup b
    (nonneg_iff_isPositive.mp (CFC.posPart_nonneg D))]
  apply iSup_le
  intro s
  apply ENNReal.ofReal_le_ofReal
  let L := positiveSupport D
  have hn (x : H) : (⟪x, N x⟫ : ℂ).re ≤ 0 := by
    have hx := (le_def.mp hN).re_inner_nonneg_right x
    change 0 ≤ ⟪x, (0 - N) x⟫.re at hx
    simpa only [zero_sub, neg_apply, inner_neg_right, Complex.neg_re, neg_nonneg] using hx
  let eval : (H →L[ℂ] H) →L[ℂ] ℂ :=
    ∑ i ∈ s, (innerSL ℂ (L (b i))).comp (ContinuousLinearMap.apply ℂ H (L (b i)))
  have heval (T : H →L[ℂ] H) :
      (eval T).re = ∑ i ∈ s, ⟪L (b i), T (L (b i))⟫.re := by
    simp [eval, Complex.re_sum]
  have hr := Complex.hasSum_re (hR.mapL eval)
  simp_rw [heval] at hr
  calc
    _ ≤ ∑ i ∈ s, ⟪L (b i), R (L (b i))⟫.re := by
      apply Finset.sum_le_sum
      intro i _
      unfold particleDiagonal
      rw [inner_posPart_eq_support D hD, show positiveSupport D = L from rfl, hdecomp]
      simp only [add_apply, inner_add_right, Complex.add_re]
      exact add_le_of_nonpos_left (hn (L (b i)))
    _ ≤ _ := by
      rw [← hr.tsum_eq]
      exact hr.summable.tsum_le_tsum (fun i => hbound i s) hmass

/-- A nonpositive operator plus a norm-summable rank-one expansion has
positive trace at most the sum of the rank-one norms. -/
theorem positiveParticleTrace_positivePart_le_of_nonpos_add_nuclear
    (b : HilbertBasis ι ℂ H) {D N R : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (hN : N ≤ 0) (hdecomp : D = N + R) (u v : η → H)
    (hR : HasSum (fun i => rankOne ℂ (u i) (v i)) R)
    (hmass : Summable (fun i => ‖u i‖ * ‖v i‖)) :
    positiveParticleTrace b D⁺ ≤ ENNReal.ofReal (∑' i, ‖u i‖ * ‖v i‖) :=
  positiveParticleTrace_positivePart_le_of_series b hD hN hdecomp _ _ hR hmass
    (fun i s => sum_re_rankOne_contraction_le b (positiveSupport D)
      (norm_positiveSupport_le D) (u i) (v i) s)

/-- In the orthogonal pair, the positive eigenvalue of the self-adjoint
rank-two term is only one copy of the product of norms. -/
private theorem sum_re_orthogonal_rankOne_pair_contraction_le
    (b : HilbertBasis ι ℂ K) (L : K →L[ℂ] H) (hL : ‖L‖ ≤ 1)
    (u v : H) (huv : ⟪u, v⟫ = 0) (s : Finset ι) :
    (∑ i ∈ s, ⟪L (b i), (rankOne ℂ u v + rankOne ℂ v u) (L (b i))⟫.re) ≤
      ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have huu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hvv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hU : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast huu
  have hV : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hvv
  let p := (‖u‖ : ℂ)⁻¹ • u
  let q := (‖v‖ : ℂ)⁻¹ • v
  have hp : ‖p‖ = 1 := by
    rw [show p = (‖u‖ : ℂ)⁻¹ • u from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ huu]
  have hq : ‖q‖ = 1 := by
    rw [show q = (‖v‖ : ℂ)⁻¹ • v from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hvv]
  have hequ : (‖u‖ : ℂ) • p = u := by simp [p, smul_smul, hU]
  have heqv : (‖v‖ : ℂ) • q = v := by simp [q, smul_smul, hV]
  have hs : ‖p + q‖ ^ 2 = 2 := by
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _, hp, hq]
    · norm_num
    · simp [p, q, inner_smul_left, inner_smul_right, huv]
  have hscale (x : H) :
      ⟪x, (rankOne ℂ u v + rankOne ℂ v u) x⟫.re =
        (‖u‖ * ‖v‖) * ⟪x, (rankOne ℂ p q + rankOne ℂ q p) x⟫.re := by
    conv_lhs => rw [← hequ, ← heqv]
    simp only [add_apply, rankOne_apply, inner_add_right, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpol (x : H) :
      2 * ⟪x, (rankOne ℂ p q + rankOne ℂ q p) x⟫.re =
        ⟪x, rankOne ℂ (p + q) (p + q) x⟫.re -
          ⟪x, rankOne ℂ (p - q) (p - q) x⟫.re := by
    simp only [add_apply, rankOne_apply, inner_add_right, inner_sub_right,
      inner_smul_right, inner_add_left, inner_sub_left, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.add_im, Complex.sub_im]
    ring
  have hself (x w : H) : ⟪x, rankOne ℂ w w x⟫.re = ‖⟪x, w⟫‖ ^ 2 := by
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm w x, RCLike.conj_mul]
    norm_cast
  have hm : 0 ≤ ‖u‖ * ‖v‖ / 2 := by positivity
  calc
    _ ≤ ∑ i ∈ s, (‖u‖ * ‖v‖ / 2) * ‖⟪L (b i), p + q⟫‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hscale]
      have h := hpol (L (b i))
      rw [hself, hself] at h
      have hweak : 2 * ⟪L (b i), (rankOne ℂ p q + rankOne ℂ q p) (L (b i))⟫.re ≤
          ‖⟪L (b i), p + q⟫‖ ^ 2 := by
        rw [h]
        exact sub_le_self _ (sq_nonneg _)
      have hfinal := mul_le_mul_of_nonneg_left hweak hm
      convert hfinal using 1; ring
    _ = (‖u‖ * ‖v‖ / 2) * ∑ i ∈ s, ‖⟪L (b i), p + q⟫‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (‖u‖ * ‖v‖ / 2) * ‖p + q‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_sq_inner_contraction_le b L hL (p + q) s) hm
    _ = ‖u‖ * ‖v‖ := by rw [hs]; ring

/-- The sharp per-pair nuclear mass bound for a spectrum made positive by
orthogonal off-diagonal perturbations, as in Appendix A.2. The argument
counts the positive contribution of each self-adjoint pair once. -/
theorem positiveParticleTrace_positivePart_le_of_nonpos_add_orthogonal_pairs
    (b : HilbertBasis ι ℂ H) {D N R : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    (hN : N ≤ 0) (hdecomp : D = N + R) (u v : η → H)
    (huv : ∀ i, ⟪u i, v i⟫ = 0)
    (hR : HasSum (fun i => rankOne ℂ (u i) (v i) + rankOne ℂ (v i) (u i)) R)
    (hmass : Summable (fun i => ‖u i‖ * ‖v i‖)) :
    positiveParticleTrace b D⁺ ≤ ENNReal.ofReal (∑' i, ‖u i‖ * ‖v i‖) :=
  positiveParticleTrace_positivePart_le_of_series b hD hN hdecomp _ _ hR hmass
    (fun i s => sum_re_orthogonal_rankOne_pair_contraction_le b (positiveSupport D)
      (norm_positiveSupport_le D) (u i) (v i) (huv i) s)

/-- The diagonal sum of a positive bounded operator evaluated on a
basis sent through a contraction is bounded by its genuine trace. -/
theorem traceQuadratic_contraction_le (b : HilbertBasis ι ℂ K) (c : HilbertBasis κ ℂ H)
    (L : K →L[ℂ] H) (hL : ‖L‖ ≤ 1) {G : H →L[ℂ] H} (hG : G.IsPositive) :
    (∑' i, ENNReal.ofReal (⟪L (b i), G (L (b i))⟫.re)) ≤ positiveParticleTrace c G := by
  let S := CFC.sqrt G
  have hS := positive_sqrt_factorization G hG
  have hsym (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ :=
    isSelfAdjoint_iff_isSymmetric.mp hS.2.1 x y
  have hquad (x : H) : ⟪x, G x⟫.re = ‖S x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsym x (S x)]
    have h := DFunLike.congr_fun hS.2.2 x
    exact congrArg (fun y => ⟪x, y⟫.re) h.symm
  have hbessel (z : H) :
      (∑' i, ENNReal.ofReal (‖⟪L (b i), z⟫‖ ^ 2)) ≤ ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sum_sq_inner_contraction_le b L hL z s)
  calc
    _ = ∑' i, ENNReal.ofReal (‖S (L (b i))‖ ^ 2) := by simp_rw [hquad]
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖⟪L (b i), S (c j)⟫‖ ^ 2) := by
      apply tsum_congr
      intro i
      rw [← tsum_ofReal_norm_sq_inner c (S (L (b i)))]
      apply tsum_congr
      intro j
      rw [← hsym, norm_inner_symm]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪L (b i), S (c j)⟫‖ ^ 2) := tsum_comm
    _ ≤ ∑' j, ENNReal.ofReal (‖S (c j)‖ ^ 2) := tsum_le_tsum fun j => hbessel (S (c j))
    _ = positiveParticleTrace c G := by
      unfold positiveParticleTrace
      simp_rw [particleDiagonal_eq_norm_sq_sqrt c hG]
      rfl

/-- Compression by a contraction preserves the trace bound for the actual
positive part. The support projection belongs to the compressed operator. -/
theorem positiveParticleTrace_positivePart_compress_le
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis κ ℂ H) (e : K →L[ℂ] H)
    (he : ‖e‖ ≤ 1) {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) :
    positiveParticleTrace b (e.adjoint ∘L D ∘L e)⁺ ≤ positiveParticleTrace c D⁺ := by
  let T := e.adjoint ∘L D ∘L e
  let J := e ∘L positiveSupport T
  have hT : IsSelfAdjoint T := by
    rw [isSelfAdjoint_iff'] at hD ⊢
    simp [T, adjoint_comp, hD, adjoint_adjoint, comp_assoc]
  have hJ : ‖J‖ ≤ 1 := by
    calc
      ‖J‖ ≤ ‖e‖ * ‖positiveSupport T‖ := opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul he (norm_positiveSupport_le T) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have horder (x : H) : ⟪x, D x⟫.re ≤ ⟪x, D⁺ x⟫.re := by
    have hp := (le_def.mp (CFC.le_posPart hD)).re_inner_nonneg_right x
    change 0 ≤ ⟪x, (D⁺ - D) x⟫.re at hp
    simpa only [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] using hp
  apply le_trans _ (traceQuadratic_contraction_le b c J hJ
    (nonneg_iff_isPositive.mp (CFC.posPart_nonneg D)))
  apply tsum_le_tsum
  intro i
  apply ENNReal.ofReal_le_ofReal
  change particleDiagonal b T⁺ i ≤ _
  unfold particleDiagonal
  rw [inner_posPart_eq_support T hT]
  change (⟪positiveSupport T (b i), e.adjoint (D (e (positiveSupport T (b i))))⟫.re) ≤ _
  rw [adjoint_inner_right]
  exact horder (J (b i))

/-- Every nonzero eigenvalue of the positive part has the same eigenvectors
for the original self-adjoint operator. -/
theorem apply_eq_smul_of_posPart_apply_eq_smul (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) {x : H} {r : ℂ} (hr : r ≠ 0)
    (hx : D⁺ x = r • x) : D x = r • x := by
  have hneg : D⁻ x = 0 := by
    have h := DFunLike.congr_fun (CFC.negPart_mul_posPart D) x
    change D⁻ (D⁺ x) = 0 at h
    rw [hx, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hr
  have h := DFunLike.congr_fun (CFC.posPart_sub_negPart D hD) x
  change D⁺ x - D⁻ x = D x at h
  rw [hx, hneg, sub_zero] at h
  exact h.symm


end C112.Hilbert
