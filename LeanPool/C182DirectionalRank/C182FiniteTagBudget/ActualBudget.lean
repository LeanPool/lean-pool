/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
public import LeanPool.C182DirectionalRank.C182Infinite.HSEnergy
import LeanPool.C182DirectionalRank.C182Budget.Main
public import LeanPool.C182DirectionalRank.C182FiniteTagLaw.Coefficients
import LeanPool.C182DirectionalRank.C182FiniteTagStrict.Deficiency
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The genuine quantitative Hilbert–Schmidt bound on B−I of the original
arbitrary finite marked continuum model; no directional-hypothesis wrapper. -/

@[expose] public section
noncomputable section

open ContinuousLinearMap MeasureTheory Function Set
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace
namespace C182FiniteTag
open C182TriadOp C182Infinite
variable {d m k : ℕ} {J : Type*}

private theorem actual_hs_finite_sum {H L : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]
    (e : HilbertBasis L ℂ H) (T : ι → H →L[ℂ] H) :
    hsEnergy e (∑ i, T i) ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, hsEnergy e (T i) := by
  classical
  unfold hsEnergy
  have swap : (∑ i : ι, ∑' j : L, ENNReal.ofReal (‖T i (e j)‖^2)) =
      ∑' j : L, ∑ i : ι, ENNReal.ofReal (‖T i (e j)‖^2) := by
    simp only [← tsum_fintype (L:=.unconditional _)]
    exact tsum_comm
  rw [swap,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  have n : ‖(∑ i, T i) (e j)‖ ≤ ∑ i, ‖T i (e j)‖ := by
    simp only [sum_apply]
    exact norm_sum_le _ _
  have c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => ‖T i (e j)‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at c
  rw [mul_comm] at c
  apply (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) n 2).trans c)).trans_eq
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => sq_nonneg _

private theorem normalized_cross_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MarkedBlocks (H := H) (ι := ι)) (K : H →L[ℂ] H) (hK : 0 ≤ K) (hKn : ‖K‖ < 1)
    (i j : ι) (hij : i ≠ j) : ‖p.P i * (p.normalizedGram K-1) * p.P j‖ ≤ 1 := by
  let B := p.normalizedGram K
  let U := CFC.sqrt B
  have hD := p.blockDeficiency_strict K hK hKn
  have Bpos : 0 ≤ B := (p.normalizedGram_strict K hK hKn).nonneg
  have uSelf : U.adjoint = U := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)
  have uSq : U * U = B := CFC.sqrt_mul_sqrt_self B (ha:=Bpos)
  have mainDiag (i : ι) : p.P i * B * p.P i = p.P i := by
    have H := p.normalizedGram_block K hD i i
    change p.P i * (B-1) * p.P i = _ at H
    rw [ite_eq_left rfl,mul_sub,sub_mul,mul_one,C182Budget.p_idem p i] at H
    exact sub_eq_zero.mp H
  have gram (i j : ι) :
      (U.comp (p.P i)).adjoint.comp (U.comp (p.P j)) = p.P i * B * p.P j := by
    rw [adjoint_comp,show (p.P i).adjoint = p.P i from p.selfAdjoint i,uSelf]
    change (p.P i * U) * (U * p.P j) = _
    calc
      _ = p.P i * (U * U) * p.P j := by simp only [mul_assoc]
      _ = _ := by rw [uSq]
  have markU (i : ι) : ‖U.comp (p.P i)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have h₁ := (U.comp (p.P i)).apply_norm_sq_eq_inner_adjoint_right x
    rw [gram i i,mainDiag i] at h₁
    have sqp : (p.P i).adjoint.comp (p.P i) = p.P i := by
      rw [show (p.P i).adjoint = p.P i from p.selfAdjoint i]
      exact C182Budget.p_idem p i
    have h₂ := (p.P i).apply_norm_sq_eq_inner_adjoint_right x
    rw [sqp] at h₂
    have nrm := (sq_le_sq₀ (norm_nonneg (U.comp (p.P i) x)) (norm_nonneg (p.P i x))).mp
      (h₁.trans h₂.symm).le
    exact nrm.trans (C182Budget.mark_apply_le p i x)
  rw [mul_sub,sub_mul,mul_one,p.mul_eq,ite_eq_right hij,sub_zero,← gram]
  calc
    _ ≤ ‖(U.comp (p.P i)).adjoint‖ * ‖U.comp (p.P j)‖ := opNorm_comp_le _ _
    _ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      simpa only [one_mul] using mul_le_mul (markU i) (markU j) (norm_nonneg _) zero_le_one

/-- For the literal measured tag projections and actual normalized exterior
Gram B, the off-diagonal blocks contract and the squared HS energy of
B−I is bounded by a fixed tag-count factor times the exact O(R^d)
physical synthesis trace budget, uniformly over unit tags. -/
theorem actual_normalized_native_hs_budget
    (hd : 0 < d) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (abound : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) (e : HilbertBasis J ℂ (H2 (probeMeasure S Ω))) :
    let p := actualTagBlocks S Ω
    let B := actualNormalizedB u unit S Ω A bound hA R
    let C := 2*(Fintype.card (S × S):ℝ)^2 * physicalTraceBudget S Ω A R
    (∀ i j : S, i ≠ j → ‖p.P i * (B-1) * p.P j‖ ≤ 1) ∧
    hsEnergy e (B-1) ≠ ⊤ ∧ (hsEnergy e (B-1)).toReal ≤ C := by
  classical
  dsimp only
  let X := apertureX u unit S Ω A bound hA R
  let K := actualModeCovariance u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let B := actualNormalizedB u unit S Ω A bound hA R
  let N := Fintype.card (S × S)
  let Z := physicalTraceBudget S Ω A R
  let C := 2*(N:ℝ)^2*Z
  have hX : ‖X‖ < 1 :=
    actual_tagged_strict_contraction hd S Ω A meas bound sep hA ma abound hR u unit
  have hK : 0 ≤ K := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self X)
  have hKn : ‖K‖ < 1 := by
    change ‖X.adjoint.comp X‖ < 1
    rw [norm_adjoint_comp_self]
    simpa only [pow_two,one_mul] using pow_lt_pow_left₀ hX (norm_nonneg X) two_ne_zero
  have hD := p.blockDeficiency_strict K hK hKn
  have cross (i j : S) (hij : i ≠ j) : ‖p.P i * (B-1) * p.P j‖ ≤ 1 :=
    normalized_cross_contraction p K hK hKn i j hij
  let T (ij : S × S) := p.P ij.1 * (B-1) * p.P ij.2
  let H := hsEnergy e X
  obtain ⟨I,f,_⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=H2 (spinMeasure (k:=k) A))
  have right (V : H2 (probeMeasure S Ω) →L[ℂ] H2 (probeMeasure S Ω)) (hn : ‖V‖≤1) :
      hsEnergy e (X.comp V) ≤ H := by
    apply (hsEnergy_comp_right e e X V f).trans
    have hq : ENNReal.ofReal (‖V‖^2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg V) hn 2
    exact mul_le_of_le_one_left' hq
  have block (i j : S) : hsEnergy e (T (i,j)) ≤ 2 * H := by
    by_cases hij : i=j
    · have hz := p.normalizedGram_block K hD i j
      change T (i,j) = _ at hz
      rw [ite_eq_left hij] at hz
      simp only [hz,hsEnergy,zero_apply,norm_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,
        tsum_zero]
      positivity
    · have hpt := C182Budget.block_pointwise p X hX i j hij
      calc
        _ ≤ hsEnergy e (X.comp (p.P j)) + hsEnergy e (X.comp (T (i,j))) := by
          unfold hsEnergy
          rw [← tsum_add]
          apply tsum_le_tsum
          intro z
          exact (ENNReal.ofReal_le_ofReal (hpt (e z))).trans_eq
            (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _))
        _ ≤ H + H := add_le_add (right _ (C182Budget.p_norm p j)) (right _ (cross i j hij))
        _ = 2 * H := (two_mul _).symm
  have expand : (∑ ij, T ij) = B-1 := by
    unfold T
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,p.sum_eq_one,mul_one,← Finset.sum_mul]
    rw [p.sum_eq_one,one_mul]
  have hxZ : H ≤ ENNReal.ofReal Z := by
    have finite (F : Finset J) : (∑ j ∈ F, ‖X (e j)‖^2) ≤ Z :=
      actual_finite_HS_trace_bound u unit S Ω A bound hA R hR e e.orthonormal F
    have ss := summable_of_sum_le (fun _ => sq_nonneg _) finite
    change hsEnergy e X ≤ _
    rw [hsEnergy_summable_toReal e X ss]
    exact ENNReal.ofReal_le_ofReal (ss.tsum_le_of_sum_le finite)
  have boundSum : (∑ ij : S × S, hsEnergy e (T ij)) ≤ (N:ℝ≥0∞) * (2*H) := by
    calc
      _ ≤ ∑ _ : S × S, 2*H := Finset.sum_le_sum (fun ij _ => block ij.1 ij.2)
      _ = _ := by simp only [N,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have nnZ : 0 ≤ Z := by
    have r : 0 ≤ R/(2*Real.pi) := div_nonneg hR.le (by positivity)
    exact mul_nonneg (mul_nonneg (pow_nonneg r _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have nnC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) nnZ
  have topBd : hsEnergy e (B-1) ≤ ENNReal.ofReal C := by
    calc
      _ = hsEnergy e (∑ ij, T ij) := congrArg (hsEnergy e) expand.symm
      _ ≤ (N:ℝ≥0∞) * ∑ ij, hsEnergy e (T ij) := actual_hs_finite_sum e T
      _ ≤ (N:ℝ≥0∞) * ((N:ℝ≥0∞) * (2*H)) := mul_le_mul' le_rfl boundSum
      _ ≤ (N:ℝ≥0∞) * ((N:ℝ≥0∞) * (2*ENNReal.ofReal Z)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hxZ))
      _ = ENNReal.ofReal C := by
        change _ = ENNReal.ofReal (2 * (N:ℝ)^2 * Z)
        rw [show 2*(N:ℝ)^2*Z = (N:ℝ)*((N:ℝ)*(2*Z)) by ring]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N),ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
          ENNReal.ofReal_natCast]
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top topBd
  refine ⟨cross,fin,?_⟩
  have bd := (ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top).mpr topBd
  rwa [ENNReal.toReal_ofReal nnC] at bd

end C182FiniteTag
