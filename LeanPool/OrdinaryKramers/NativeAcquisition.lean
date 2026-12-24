/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# C110 v0.3, finite single-strength physical acquisition

The finite Hermitian ground energy is characterized by a positive shift
with a nonzero kernel. The native tensor query, compression in the literal
frames, and one-strength error budget below do not assume ideal slope data.
-/

@[expose] public section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
noncomputable section

namespace C110.SingleStrength

/-- The two coordinates of a Kramers doublet. -/
abbrev Spin := Fin 2

section GroundEnergy
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Actual lowest eigenvalue of a finite Hermitian matrix. -/
def IsGround (A : Matrix d d ℂ) (e : ℝ) : Prop :=
  (A - e • 1).PosSemidef ∧ ∃ v : d → ℂ, v ≠ 0 ∧ (A - e • 1) *ᵥ v = 0

theorem ground_of_shift [Nonempty d] (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    ∃ e, IsGround A e := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image (Set.univ : Set d) hA.eigenvalues
    Set.finite_univ Set.univ_nonempty
  let e := hA.eigenvalues i
  let W : Matrix d d ℂ := hA.eigenvectorUnitary
  let shifted : d → ℂ := fun j => (hA.eigenvalues j - e : ℝ)
  have hd : (Matrix.diagonal shifted).PosSemidef := Matrix.PosSemidef.diagonal (by
    intro j
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hi j (Set.mem_univ j))))
  have hdiag : Matrix.diagonal shifted =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - e • 1 := by
    ext j k
    by_cases hjk : j = k
    · subst k
      simp [shifted, Matrix.diagonal]
    · simp [shifted, Matrix.diagonal, hjk]
  have hunit : W * Wᴴ = (1 : Matrix d d ℂ) := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hshift : A - e • 1 = W * Matrix.diagonal shifted * Wᴴ := by
    rw [hdiag, mul_sub, sub_mul]
    have hspec : A = W * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Wᴴ := by
      simpa [W, Unitary.conjStarAlgAut_apply,
          Matrix.star_eq_conjTranspose] using hA.spectral_theorem
    rw [← hspec]
    simp only [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hunit]
  refine ⟨e, ?_, WithLp.ofLp (hA.eigenvectorBasis i), ?_, ?_⟩
  · rw [hshift]
    exact hd.mul_mul_conjTranspose_same W
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis]
    simp [e]

/-- The physical ground minimum, selected from its attained spectral characterization. -/
def minimum [Nonempty d] (A : Matrix d d ℂ) (hA : A.IsHermitian) : ℝ :=
  Classical.choose (ground_of_shift A hA)

theorem minimum_spec [Nonempty d] (A : Matrix d d ℂ) (hA : A.IsHermitian) :
    IsGround A (minimum A hA) := Classical.choose_spec (ground_of_shift A hA)

theorem minimum_has_eigenvector (A : Matrix d d ℂ) (e : ℝ) (h : IsGround A e) :
    ∃ v : d → ℂ, v ≠ 0 ∧ A *ᵥ v = e • v := by
  rcases h.2 with ⟨v, hv, he⟩
  refine ⟨v, hv, sub_eq_zero.mp ?_⟩
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using he

theorem psd_shift_lower_eigenvalue (A : Matrix d d ℂ) (a e : ℝ) (hA : (A - a • 1).PosSemidef)
    {v : d → ℂ} (hv : v ≠ 0) (he : A *ᵥ v = e • v) : a ≤ e := by
  have hp := hA.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, ← sub_smul,
    dotProduct_smul] at hp
  let x : EuclideanSpace ℂ d := toLp 2 v
  have hn : 0 < ‖x‖ ^ 2 := by
    have hx : x ≠ 0 := fun hx => hv (by simpa [x] using congrArg (WithLp.ofLp (p := 2)) hx)
    exact pow_pos (norm_pos_iff.mpr hx) _
  have heq : star v ⬝ᵥ v = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change star (v i) * v i = (((‖v i‖ ^ 2) : ℝ) : ℂ)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [heq] at hp
  change 0 ≤ ((e - a) • ((‖x‖ ^ 2 : ℝ) : ℂ)).re at hp
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp hn)

theorem psd_shift_lower_ground (A : Matrix d d ℂ) (a e : ℝ) (hA : (A - a • 1).PosSemidef)
    (he : IsGround A e) : a ≤ e := by
  obtain ⟨v,hv,hE⟩ := minimum_has_eigenvector A e he
  exact psd_shift_lower_eigenvalue A a e hA hv hE

theorem ground_unique (A : Matrix d d ℂ) (a b : ℝ) (ha : IsGround A a) (hb : IsGround A b) :
    a = b := le_antisymm (psd_shift_lower_ground A a b ha.1 hb)
        (psd_shift_lower_ground A b a hb.1 ha)

private theorem hermitian_psd_upper (A : Matrix d d ℂ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ‖A‖ ≤ c) : (c • 1 - A).PosSemidef := by
  have h := IsSelfAdjoint.le_algebraMap_norm_self A hA.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h
  have hd : ((c - ‖A‖) • (1 : Matrix d d ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc)
  convert h.add hd using 1
  module

private theorem hermitian_psd_lower (A : Matrix d d ℂ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ‖A‖ ≤ c) : (A + c • 1).PosSemidef := by
  have hp := hermitian_psd_upper (-A) hA.neg c (by simpa using hc)
  simpa [sub_neg_eq_add, add_comm] using hp

private theorem ground_le_opNorm (A : Matrix d d ℂ) (hA : A.IsHermitian) (e c : ℝ)
    (he : IsGround A e) (hc : ‖A‖ ≤ c) : e ≤ c := by
  obtain ⟨v,hv,hE⟩ := minimum_has_eigenvector A e he
  have hneg : (-A) *ᵥ v = (-e) • v := by rw [Matrix.neg_mulVec, hE, neg_smul]
  have hpsd : (-A - (-c) • 1).PosSemidef := by
    simpa [sub_eq_add_neg, add_comm] using hermitian_psd_upper A hA c hc
  have h := psd_shift_lower_eigenvalue (-A) (-c) (-e) hpsd hv hneg
  linarith

end GroundEnergy

section ProjectionEstimate

variable {d k : Type*} [Fintype d] [Fintype k] [DecidableEq d] [DecidableEq k]

omit [DecidableEq d] in
private theorem frame_isometry_norm (W : Matrix d k ℂ) (hW : Wᴴ * W = 1) :
    ‖W‖ ≤ 1 := by
  have hb := Matrix.l2_opNorm_conjTranspose_mul_self W
  rw [hW] at hb
  have hm : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simpa using (pi_norm_const_le (ι := k) (1 : ℂ))
  nlinarith [norm_nonneg W]

private theorem compression_opNorm_le (W : Matrix d k ℂ) (hW : Wᴴ * W = 1)
    (V : Matrix d d ℂ) :
    ‖Wᴴ * V * W‖ ≤ ‖V‖ := by
  have hw := frame_isometry_norm W hW
  have hb := (Matrix.l2_opNorm_mul (Wᴴ * V) W).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Wᴴ V) (norm_nonneg W))
  rw [Matrix.l2_opNorm_conjTranspose] at hb
  refine hb.trans ?_
  calc
    ‖W‖ * ‖V‖ * ‖W‖ ≤ 1 * ‖V‖ * 1 := by gcongr
    _ = _ := by simp

omit [Fintype k] [DecidableEq d] [DecidableEq k] in
theorem compress_hermitian (W : Matrix d k ℂ) (V : Matrix d d ℂ)
    (hV : V.IsHermitian) : (Wᴴ * V * W).IsHermitian := by
  change (Wᴴ * V * W)ᴴ = Wᴴ * V * W
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hV.eq,
    Matrix.mul_assoc]

/-- Equation (7) on the actual full Hamiltonian. W is the physical
ground frame. No compressed gap, common symmetry for excited states,
upper excitation-energy bound, slope input, or nondegeneracy is required. -/
theorem actual_variational_bias (H V : Matrix d d ℂ) (W : Matrix d k ℂ)
    (hW : Wᴴ * W = 1) (hHW : H * W = 0) (hV : V.IsHermitian) (hVN : ‖V‖ ≤ 1)
    (Δ h μ E : ℝ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : (H - Δ • (1 - W * Wᴴ)).PosSemidef)
    (hμ : IsGround (Wᴴ * V * W) μ) (hE : IsGround (H + h • V) E) :
    h * μ - 2 * h ^ 2 / Δ ≤ E ∧ E ≤ h * μ := by
  let P := W * Wᴴ
  let Q := 1 - P
  let a : ℝ := Δ / 2
  let b : ℝ := h / a
  let r : ℝ := 2*h^2/Δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hPh : Pᴴ = P := by simp [P]
  have hPp : P * P = P := by
    unfold P
    calc
      _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]; simp
  have hQh : Qᴴ = Q := by simp [Q, hPh]
  have hQq : Q * Q = Q := by
    dsimp [Q]
    rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, hPp, sub_self, sub_zero]
  have hQpos : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hQh, hQq] at h
  have hPQ : P + Q = 1 := by simp [Q]
  have hmuupper : μ ≤ 1 := ground_le_opNorm _ (compress_hermitian W V hV) _ _ hμ
    ((compression_opNorm_le W hW V).trans hVN)
  have hpp : (P * V * P - μ • P).PosSemidef := by
    have hp := hμ.1.mul_mul_conjTranspose_same W
    have hEq : W * (Wᴴ * V * W - μ • 1) * Wᴴ = P * V * P - μ • P := by
      simp [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    rwa [hEq] at hp
  have hqq : (Q * V * Q + Q).PosSemidef := by
    have hp := (hermitian_psd_lower V hV 1 hVN).mul_mul_conjTranspose_same Q
    rwa [hQh, one_smul, Matrix.mul_add, Matrix.add_mul, mul_one, hQq] at hp
  have hb : a * b = h := by dsimp [b]; field_simp
  have hb2 : a * (b * b) = r := by dsimp [a,b,r]; field_simp
  have hcontract : ((1 : Matrix d d ℂ) - Vᴴ * V).PosSemidef := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self V
    have H : ‖Vᴴ * V‖ ≤ 1 := by rw [h]; nlinarith [norm_nonneg V]
    simpa using hermitian_psd_upper (Vᴴ * V) (Matrix.isHermitian_conjTranspose_mul_self V) 1 H
  let C := Q + b • (V * P)
  have hL := (Matrix.posSemidef_conjTranspose_mul_self C).smul ha.le
  have hR := (hcontract.mul_mul_conjTranspose_same P).smul hr
  have hcross : (a • Q + h • (Q * V * P + P * V * Q) + r • P).PosSemidef := by
    have hEq : a • (Cᴴ * C) + r • (P * (1 - Vᴴ * V) * Pᴴ) =
        a • Q + h • (Q * V * P + P * V * Q) + r • P := by
      simp only [C, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_mul, hQh, hPh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, hb, hb2,
        Matrix.mul_one, hQq, hPp, hV.eq, Matrix.mul_assoc]
      abel
    rw [← hEq]
    exact hL.add hR
  have hdec : V = P * V * P + P * V * Q + Q * V * P + Q * V * Q := by
    conv_lhs => rw [← one_mul V, ← mul_one (1 * V), ← hPQ]
    noncomm_ring
  have hslack : 0 ≤ a - h - h*μ + r := by
    have h := mul_le_mul_of_nonneg_left hmuupper hh.le
    dsimp [a]
    linarith
  have hfull : (H + h • V - (h * μ - r) • 1).PosSemidef := by
    have hsum := (((hgap.add (hpp.smul hh.le)).add (hqq.smul hh.le)).add hcross).add
      (hQpos.smul hslack)
    have hjoin : H - Δ • Q + h • (P * V * P - μ • P) + h • (Q * V * Q + Q) +
        (a • Q + h • (Q * V * P + P * V * Q) + r • P) +
        (a - h - h*μ + r) • Q = H + h • V - (h * μ - r) • 1 := by
      conv_rhs => rw [hdec, ← hPQ]
      dsimp only [a]
      module
    rw [← hjoin]
    exact hsum
  refine ⟨psd_shift_lower_ground _ _ _ hfull hE, ?_⟩
  have hp := hE.1.conjTranspose_mul_mul_same W
  have he : Wᴴ * (H + h • V - E • 1) * W = h • (Wᴴ * V * W) - E • 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hW, Matrix.mul_assoc, hHW,
      Matrix.mul_zero, zero_add]
  rw [he] at hp
  have hinv : (Wᴴ * V * W - (E/h) • 1).PosSemidef := by
    have hx := hp.smul (inv_nonneg.mpr hh.le)
    convert hx using 1
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rw [div_eq_mul_inv, mul_comm]
  exact (div_le_iff₀ hh).mp (psd_shift_lower_ground _ _ _ hinv hμ) |>.trans_eq (mul_comm μ h)

end ProjectionEstimate


section RoutineAcquisition

/-- The exact error budget in Eq. (8), from one raw measurement at h > 0. -/
def errorBudget (h Δ η β : ℝ) : ℝ := 2*h/Δ + η/h + β

theorem normalized_one_strength_error (h Δ η β μ E y : ℝ) (hh : 0 < h)
    (hl : h * μ - 2 * h ^ 2 / Δ ≤ E) (hu : E ≤ h * μ) (hy : |y - E| ≤ η + h * β) :
    |y/h-μ| ≤ errorBudget h Δ η β := by
  have hobs : |y/h-E/h| ≤ η/h+β := by
    rw [← sub_div, abs_div, abs_of_pos hh]
    calc
      _ ≤ (η+h*β)/h := div_le_div_of_nonneg_right hy hh.le
      _ = _ := by field_simp
  have hbias : |E/h-μ| ≤ 2*h/Δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hh).mpr (by simpa [mul_comm] using hu)))]
    have heq : -(E/h-μ) = (h*μ-E)/h := by field_simp; ring
    rw [heq]
    have heq' : (2*h^2/Δ)/h = 2*h/Δ := by
      by_cases hz : Δ = 0
      · simp [hz]
      · field_simp
    rw [← heq']
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  calc
    |y/h-μ| = |(y/h-E/h)+(E/h-μ)| := by congr 1; ring
    _ ≤ |y/h-E/h| + |E/h-μ| := abs_add_le _ _
    _ ≤ errorBudget h Δ η β := by unfold errorBudget; linarith

end RoutineAcquisition

section ActualRouted

variable {κ p : Type*} [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p]

/-- Entrywise complex extension; the nominal controller remains real. -/
def complexController (K : Matrix κ κ ℝ) : Matrix κ κ ℂ := K.map Complex.ofReal

omit [DecidableEq κ] [Fintype p] [DecidableEq p] in
private theorem complexController_mulVec_re (K : Matrix κ κ ℝ) (z : κ → ℂ) (i : κ) :
    ((complexController K *ᵥ z) i).re = (K *ᵥ fun j => (z j).re) i := by
  simp [complexController, Matrix.mulVec, dotProduct, Complex.mul_re]

omit [DecidableEq κ] [Fintype p] [DecidableEq p] in
private theorem complexController_mulVec_im (K : Matrix κ κ ℝ) (z : κ → ℂ) (i : κ) :
    ((complexController K *ᵥ z) i).im = (K *ᵥ fun j => (z j).im) i := by
  simp [complexController, Matrix.mulVec, dotProduct, Complex.mul_im]

omit [DecidableEq κ] [Fintype p] [DecidableEq p] in
private theorem euclidean_norm_sq_complex (z : κ → ℂ) :
    ‖toLp 2 z‖ ^ 2 =
      ‖toLp 2 (fun i => (z i).re)‖ ^ 2 + ‖toLp 2 (fun i => (z i).im)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

omit [Fintype p] [DecidableEq p] in
theorem complexController_norm_le (K : Matrix κ κ ℝ) :
    ‖complexController K‖ ≤ ‖K‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K)
  intro z
  have hr := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ) K).le_opNorm
    (toLp 2 (fun i => (z i).re))
  have hi := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ) K).le_opNorm
    (toLp 2 (fun i => (z i).im))
  simp only [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hr hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg K) (norm_nonneg z))).mp
  rw [mul_pow]
  change ‖toLp 2 (complexController K *ᵥ ofLp z)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖z‖ ^ 2
  rw [euclidean_norm_sq_complex]
  have hre : (fun i => ((complexController K *ᵥ ofLp z) i).re) =
      K *ᵥ (fun i => (z i).re) := funext (complexController_mulVec_re K (ofLp z))
  have him : (fun i => ((complexController K *ᵥ ofLp z) i).im) =
      K *ᵥ (fun i => (z i).im) := funext (complexController_mulVec_im K (ofLp z))
  rw [hre, him]
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hi2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [mul_pow] at hr2 hi2
  have hz := euclidean_norm_sq_complex (ofLp z)
  change ‖z‖ ^ 2 = _ at hz
  rw [hz, mul_add]
  exact add_le_add hr2 hi2

/-- Exact identity routing, with the fixed ambient-first coordinate permutation. -/
def routedPerturbation (K : Matrix κ κ ℝ) : Matrix (p × κ) (p × κ) ℂ :=
  (1 : Matrix p p ℂ) ⊗ₖ complexController K

omit [DecidableEq κ] in
private theorem routedPerturbation_mulVec (K : Matrix κ κ ℝ) (z : p × κ → ℂ) (i : p) (a : κ) :
    (routedPerturbation (p := p) K *ᵥ z) (i,a) =
      (complexController K *ᵥ fun j => z (i,j)) a := by
  simp [Matrix.mulVec, dotProduct, routedPerturbation, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul]

omit [DecidableEq κ] [DecidableEq p] in
private theorem prod_norm_sq (z : p × κ → ℂ) :
    ‖toLp 2 z‖ ^ 2 = ∑ a : p, ‖toLp 2 (fun i => z (a,i))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

theorem routedPerturbation_norm_le (K : Matrix κ κ ℝ) :
    ‖routedPerturbation (p := p) K‖ ≤ ‖K‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg K) (norm_nonneg z))).mp
  rw [mul_pow]
  change ‖toLp 2 (routedPerturbation (p := p) K *ᵥ ofLp z)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖z‖ ^ 2
  rw [prod_norm_sq]
  have hz := prod_norm_sq (ofLp z)
  change ‖z‖ ^ 2 = _ at hz
  rw [hz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have he : (fun i => (routedPerturbation (p := p) K *ᵥ ofLp z) (a,i)) =
      complexController K *ᵥ (fun i => z (a,i)) :=
    funext (fun i => routedPerturbation_mulVec K (ofLp z) a i)
  rw [he]
  have hc := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (complexController K)).le_opNorm
    (toLp 2 (fun i => z (a,i)))
  simp only [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hc
  have hb := hc.trans (mul_le_mul_of_nonneg_right (complexController_norm_le K) (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Direct sum of the literal two-column native frames. -/
def physicalFrame (Q : κ → Matrix p Spin ℂ) : Matrix (p × κ) (Spin × κ) ℂ :=
  Matrix.blockDiagonal Q

omit [DecidableEq p] in
theorem physicalFrame_gram (Q : κ → Matrix p Spin ℂ) (hQ : ∀ i, (Q i)ᴴ * Q i = 1) :
    (physicalFrame Q)ᴴ * physicalFrame Q = 1 := by
  rw [physicalFrame, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  simp only [hQ]
  change Matrix.blockDiagonal (1 : κ → Matrix Spin Spin ℂ) = 1
  exact Matrix.blockDiagonal_one

/-- The full Eq. (3) physical Hamiltonian, not its ground compression. -/
def physicalOperator (H : κ → Matrix p p ℂ) (K : Matrix κ κ ℝ) (h : ℝ) :
    Matrix (p × κ) (p × κ) ℂ :=
  Matrix.blockDiagonal H + h • routedPerturbation K

/-- Actual ground frame compression, the matrix with entries from Eq. (6). -/
def physicalCompression (Q : κ → Matrix p Spin ℂ) (K : Matrix κ κ ℝ) :
    Matrix (Spin × κ) (Spin × κ) ℂ :=
  (physicalFrame Q)ᴴ * routedPerturbation K * physicalFrame Q

private theorem routed_block_times_frame (K : Matrix κ κ ℝ) (Q : κ → Matrix p Spin ℂ)
    (a : p) (s : Spin) (i j : κ) :
    ((routedPerturbation (p := p) K * physicalFrame Q) : Matrix (p × κ) (Spin × κ) ℂ) (a,i) (s,j)
        = (K i j : ℂ) * Q j a s := by
  simp [Matrix.mul_apply, routedPerturbation, physicalFrame, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.blockDiagonal_apply, complexController, ite_mul, mul_ite]

theorem actual_compression_entries (K : Matrix κ κ ℝ) (Q : κ → Matrix p Spin ℂ)
    (a b : Spin) (i j : κ) :
    physicalCompression Q K (a,i) (b,j) = (K i j : ℂ) * ((Q i)ᴴ * Q j) a b := by
  unfold physicalCompression
  have hw : (physicalFrame Q)ᴴ = Matrix.blockDiagonal (fun i => (Q i)ᴴ) :=
    Matrix.blockDiagonal_conjTranspose Q
  rw [Matrix.mul_assoc, hw, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [routed_block_times_frame, Matrix.blockDiagonal_apply, ite_mul, zero_mul]
  simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]

omit [Fintype p] [Fintype κ] [DecidableEq κ] in
theorem routed_hermitian (K : Matrix κ κ ℝ) (hK : ∀ i j, K i j = K j i) :
    (routedPerturbation (p := p) K).IsHermitian := by
  change _ᴴ = _
  rw [routedPerturbation, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1
  ext a b
  simp [complexController, Matrix.conjTranspose_apply, hK b a]

omit [Fintype p] [Fintype κ] in
theorem physicalOperator_hermitian (H : κ → Matrix p p ℂ) (K : Matrix κ κ ℝ) (h : ℝ)
    (hH : ∀ i, (H i).IsHermitian) (hK : ∀ i j, K i j = K j i) :
    (physicalOperator H K h).IsHermitian := by
  change _ᴴ = _
  rw [physicalOperator, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    (routed_hermitian (p := p) K hK).eq, Matrix.blockDiagonal_conjTranspose]
  congr 1
  congr 1
  exact funext (fun i => (hH i).eq)

omit [DecidableEq p] [Fintype κ] [Fintype p] in
private theorem blockDiagonal_psd [Finite κ] [Finite p] (H : κ → Matrix p p ℂ) (hH : ∀ i,
    (H i).PosSemidef) :
    (Matrix.blockDiagonal H).PosSemidef := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite p
  have hherm : (Matrix.blockDiagonal H).IsHermitian := by
    change _ᴴ = _
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg _ (funext (fun i => (hH i).isHermitian.eq))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
  have hh (i : p) (a : κ) : (Matrix.blockDiagonal H *ᵥ v) (i,a) =
      (H a *ᵥ fun j => v (j,a)) i := by
    simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hh]
  exact Finset.sum_nonneg (fun a _ => (hH a).dotProduct_mulVec_nonneg (fun i => v (i,a)))

omit [Fintype p] in
theorem routed_native_gap [Finite p] (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ) (Δ : ℝ)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef) :
    (Matrix.blockDiagonal H - Δ • (1 - physicalFrame Q * (physicalFrame Q)ᴴ)).PosSemidef := by
  let := Fintype.ofFinite p
  have hEq : Matrix.blockDiagonal H - Δ • (1 - physicalFrame Q * (physicalFrame Q)ᴴ) =
      Matrix.blockDiagonal (fun i => H i - Δ • (1 - Q i * (Q i)ᴴ)) := by
    unfold physicalFrame
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    conv_rhs =>
      change Matrix.blockDiagonal (H - Δ • ((1 : κ → Matrix p p ℂ) - (fun i => Q i * (Q i)ᴴ)))
      rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_sub,
        Matrix.blockDiagonal_one]
  rw [hEq]
  exact blockDiagonal_psd _ hgap

omit [DecidableEq p] in
private theorem routed_native_annihilates_frame (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0) :
    Matrix.blockDiagonal H * physicalFrame Q = 0 := by
  have he (i : κ) : H i * Q i = 0 := by
    have heq : (Q i * (Q i)ᴴ) * Q i = Q i := by rw [Matrix.mul_assoc, hQ]; simp
    calc
      _ = H i * ((Q i * (Q i)ᴴ) * Q i) := by rw [heq]
      _ = (H i * (Q i * (Q i)ᴴ)) * Q i := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hH]; simp
  rw [physicalFrame, ← Matrix.blockDiagonal_mul]
  simp only [he]
  change Matrix.blockDiagonal (0 : κ → Matrix p Spin ℂ) = 0
  exact Matrix.blockDiagonal_zero

/-- Exact Eq. (7) and Eq. (8) for any labelled static query at the nominal
    real controller, including repeated labels. Actual full energies are used;
    the sole raw measurement promise is Eq. (4) on y, not a slope-error premise. -/
theorem routed_single_strength_readout
    (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ) (K : Matrix κ κ ℝ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hKs : ∀ i j, K i j = K j i) (hKn : ‖K‖ ≤ 1)
    (Δ h η β μ E y : ℝ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hμ : IsGround (physicalCompression Q K) μ)
    (hE : IsGround (physicalOperator H K h) E) (hy : |y - E| ≤ η + h * β) :
    h*μ - 2*h^2/Δ ≤ E ∧ E ≤ h*μ ∧ |y/h-μ| ≤ errorBudget h Δ η β := by
  obtain ⟨hl,hu⟩ := actual_variational_bias (Matrix.blockDiagonal H)
    (routedPerturbation K) (physicalFrame Q) (physicalFrame_gram Q hQ)
    (routed_native_annihilates_frame H Q hQ hH) (routed_hermitian K hKs)
    ((routedPerturbation_norm_le K).trans hKn) Δ h μ E hΔ hh hsmall
      (routed_native_gap H Q Δ hgap) hμ hE
  exact ⟨hl,hu,normalized_one_strength_error h Δ η β μ E y hh hl hu hy⟩

/-- Canonical attained-energy form of the actual source bound, so neither E nor
    the compressed μ is assumed but both are genuine Hermitian minima. -/
theorem routed_single_strength_minimum
    [Nonempty κ] [Nonempty p]
    (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ) (K : Matrix κ κ ℝ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hKs : ∀ i j, K i j = K j i) (hKn : ‖K‖ ≤ 1)
    (Δ h η β y : ℝ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hy : |y - minimum (physicalOperator H K h) (physicalOperator_hermitian H K h hHherm hKs)| ≤
      η + h * β) :
    |y/h - minimum (physicalCompression Q K)
      (compress_hermitian (physicalFrame Q) (routedPerturbation K) (routed_hermitian K hKs))| ≤
    errorBudget h Δ η β := by
  exact (routed_single_strength_readout H Q K hQ hH hKs hKn Δ h η β _ _ y hΔ hh hsmall
    hgap (minimum_spec _ _) (minimum_spec _ _) hy).2.2

end ActualRouted


section PairMeasurement

/-- The two slots of a pair experiment. -/
abbrev Pair := Fin 2

/-- The source width-two controller has a single −1 edge and zero detunings. -/
def pairController : Matrix Pair Pair ℝ := !![(0:ℝ), -1; -1, 0]

theorem pairController_norm : ‖pairController‖ = 1 := by
  have he : pairControllerᴴ * pairController = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [pairController, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self pairController
  rw [he, norm_one] at h
  nlinarith [norm_nonneg pairController]

theorem pairController_symmetric (i j : Pair) : pairController i j = pairController j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Measured overlap uses only the single full-Hamiltonian scalar minimum and the
    promised interval, never the true overlap or a second measured strength. -/
def clipRadius (ρ x : ℝ) : ℝ := max ρ (min 1 x)

/-- Radius estimate obtained by clipping the measured slope to the promised overlap interval. -/
def decodedRadius (ρ h y : ℝ) : ℝ := clipRadius ρ (-y/h)

theorem clipRadius_mem (ρ x : ℝ) (hrho : ρ ≤ 1) : ρ ≤ clipRadius ρ x ∧ clipRadius ρ x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le hrho (min_le_left _ _)⟩

theorem clipRadius_relative (ρ x r : ℝ) (hr : ρ ≤ r ∧ r ≤ 1) :
    |clipRadius ρ x-r| ≤ |x-r| := by
  by_cases hlo : x ≤ ρ
  · have hmin : min 1 x = x := min_eq_right (hlo.trans (hr.1.trans hr.2))
    rw [clipRadius, hmin, max_eq_left hlo,
      abs_of_nonpos (sub_nonpos.mpr hr.1), abs_of_nonpos (sub_nonpos.mpr (hlo.trans hr.1))]
    linarith
  · by_cases hhi : 1 ≤ x
    · rw [clipRadius, min_eq_left hhi, max_eq_right (hr.1.trans hr.2),
        abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (sub_nonneg.mpr (hr.2.trans hhi))]
      linarith
    · have heq : clipRadius ρ x = x := by
        rw [clipRadius, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [heq]

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Pair rephasing at label 1 preserves each native projector. -/
def pairGauge (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ) (i : Pair) : Matrix p Spin ℂ :=
  if i = 0 then Q i else Q i * Uᴴ

omit [DecidableEq p] in
theorem pairGauge_frame (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hUU : U * Uᴴ = 1) (i : Pair) :
    (pairGauge Q U i)ᴴ * pairGauge Q U i = 1 := by
  by_cases h : i = 0
  · simp [pairGauge, h, hQ]
  · simp only [pairGauge, ite_eq_right h, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = U * ((Q i)ᴴ * Q i) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]; simpa using hUU

omit [Fintype p] [DecidableEq p] in
theorem pairGauge_projector (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hU : Uᴴ * U = 1) (i : Pair) :
    pairGauge Q U i * (pairGauge Q U i)ᴴ = Q i * (Q i)ᴴ := by
  by_cases h : i = 0
  · simp [pairGauge, h]
  · simp only [pairGauge, ite_eq_right h, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = Q i * (Uᴴ * U) * (Q i)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp

omit [DecidableEq p] in
theorem pairGauge_cross (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hUU : U * Uᴴ = 1) (r : ℝ)
    (hr : (Q 0)ᴴ * Q 1 = (r : ℂ) • U) (i j : Pair) :
    (pairGauge Q U i)ᴴ * pairGauge Q U j = if i = j then 1 else r • 1 := by
  have h01 : (pairGauge Q U 0)ᴴ * pairGauge Q U 1 = r • 1 := by
    have h0 : pairGauge Q U 0 = Q 0 := by simp [pairGauge]
    have h1 : pairGauge Q U 1 = Q 1 * Uᴴ := by simp [pairGauge]
    rw [h0,h1]
    rw [← Matrix.mul_assoc, hr, Matrix.smul_mul, hUU]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have h10 : (pairGauge Q U 1)ᴴ * pairGauge Q U 0 = r • 1 := by
    have h := congrArg Matrix.conjTranspose h01
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one] using h
  fin_cases i <;> fin_cases j <;>
    simp [h01, h10, pairGauge_frame Q U hQ hUU]

/-- Exact (gauged) pair block, not an observed surrogate. -/
def pairBlock (r : ℝ) : Matrix (Spin × Pair) (Spin × Pair) ℂ :=
  r • routedPerturbation pairController

theorem pair_compression_exact (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hUU : U * Uᴴ = 1) (r : ℝ)
    (hr : (Q 0)ᴴ * Q 1 = (r : ℂ) • U) :
    physicalCompression (pairGauge Q U) pairController = pairBlock r := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [actual_compression_entries, pairGauge_cross Q U hQ hUU r hr]
  fin_cases i <;> fin_cases j <;>
    simp [pairBlock, pairController, routedPerturbation, complexController, Matrix.smul_apply,
      Complex.real_smul, mul_comm]

theorem pair_compression_ground (r : ℝ) (hr : 0 ≤ r) : IsGround (pairBlock r) (-r) := by
  have hV := routed_hermitian (p := Spin) pairController pairController_symmetric
  have hnorm : ‖pairBlock r‖ ≤ r := by
    unfold pairBlock
    rw [norm_smul, Real.norm_of_nonneg hr]
    have h := (routedPerturbation_norm_le (p := Spin) pairController).trans_eq pairController_norm
    simpa using mul_le_mul_of_nonneg_left h hr
  refine ⟨?_, ?_⟩
  · have h := hermitian_psd_lower (pairBlock r) (hV.smul (by simp : star r = r)) r hnorm
    simpa [sub_neg_eq_add] using h
  · let v : Spin × Pair → ℂ := fun a => if a.1 = 0 then 1 else 0
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have h := congrFun hv ((0,0) : Spin × Pair)
      norm_num [v] at h
    · have he : routedPerturbation pairController *ᵥ v = -v := by
        ext ⟨a,b⟩
        rw [routedPerturbation_mulVec]
        fin_cases b <;>
          simp [v, complexController, pairController, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] <;> split <;> simp
      simp [pairBlock, Matrix.add_mulVec, Matrix.smul_mulVec, he]

/-- Eq. (9) for actual arbitrary-gap native Hamiltonians with a single
    nominal width-two controller reading at a common positive strength. -/
theorem one_raw_pair_radius (H : Pair → Matrix p p ℂ) (Q : Pair → Matrix p Spin ℂ)
    (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (ρ r Δ h η β E y : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r ∧ r ≤ 1)
    (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U)
    (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hE : IsGround (physicalOperator H pairController h) E) (hy : |y - E| ≤ η + h * β) :
    ρ ≤ decodedRadius ρ h y ∧ decodedRadius ρ h y ≤ 1 ∧
      |decodedRadius ρ h y-r| ≤ errorBudget h Δ η β := by
  let Q' := pairGauge Q U
  have hJ (i : Pair) : H i * (Q' i * (Q' i)ᴴ) = 0 := by
    change H i * (pairGauge Q U i * (pairGauge Q U i)ᴴ) = 0
    rw [pairGauge_projector Q U hU i]
    exact hH i
  have hg (i : Pair) : (H i - Δ • (1-Q' i * (Q' i)ᴴ)).PosSemidef := by
    change (H i - Δ • (1-pairGauge Q U i * (pairGauge Q U i)ᴴ)).PosSemidef
    rw [pairGauge_projector Q U hU i]
    exact hgap i
  have hm : IsGround (physicalCompression Q' pairController) (-r) := by
    change IsGround (physicalCompression (pairGauge Q U) pairController) (-r)
    rw [pair_compression_exact Q U hQ hUU r hov]
    exact pair_compression_ground r (hρ.le.trans hr.1)
  have hb := (routed_single_strength_readout H Q' pairController (pairGauge_frame Q U hQ hUU)
    hJ pairController_symmetric pairController_norm.le Δ h η β (-r) E y hΔ hh
        hsmall hg hm hE hy).2.2
  have hclip := clipRadius_mem ρ (-y/h) (hr.1.trans hr.2)
  refine ⟨hclip.1, hclip.2, (clipRadius_relative ρ (-y/h) r hr).trans ?_⟩
  rw [show -y/h-r = -(y/h-(-r)) by ring, abs_neg]
  exact hb

end PairMeasurement


section PairMetric

/-- Positive operator square-root estimate from Appendix B, including singular Grams. -/
private theorem sqrt_add_scalar_le {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt a + Real.sqrt t • 1 := by
  have hX : 0 ≤ CFC.sqrt a + Real.sqrt t • (1 : A) :=
    add_nonneg (CFC.sqrt_nonneg a) (smul_nonneg (Real.sqrt_nonneg _) zero_le_one)
  have hexp : (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 =
      a + t • 1 + (2 * Real.sqrt t) • CFC.sqrt a := by
    rw [pow_two, add_mul, mul_add, mul_add]
    simp only [CFC.sqrt_mul_sqrt_self a ha, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_smul, Real.mul_self_sqrt ht]
    module
  have hsquare : a + t • (1 : A) ≤ (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 := by
    rw [hexp]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) (CFC.sqrt_nonneg a))
  calc
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt ((CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2) :=
      CFC.monotone_sqrt hsquare
    _ = CFC.sqrt a + Real.sqrt t • (1 : A) := CFC.sqrt_sq _ hX

private theorem sqrt_sub_le_scalar {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt a - CFC.sqrt b ≤ Real.sqrt ‖a - b‖ • (1 : A) := by
  have hab : a ≤ b + ‖a - b‖ • (1 : A) := by
    have hd := IsSelfAdjoint.le_algebraMap_norm_self (a - b)
      (ha.isSelfAdjoint.sub hb.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one] at hd
    exact (sub_le_iff_le_add').mp hd
  have hm := (CFC.monotone_sqrt hab).trans (sqrt_add_scalar_le b hb _ (norm_nonneg _))
  exact (sub_le_iff_le_add').mpr hm

theorem sqrt_holder {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖ := by
  have hu := sqrt_sub_le_scalar a b ha hb
  have hl : -(Real.sqrt ‖a - b‖ • (1 : A)) ≤ CFC.sqrt a - CFC.sqrt b := by
    have hh := sqrt_sub_le_scalar b a hb ha
    rw [norm_sub_rev] at hh
    simpa only [neg_sub] using neg_le_neg hh
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((CFC.sqrt_nonneg a).isSelfAdjoint.sub (CFC.sqrt_nonneg b).isSelfAdjoint)
  simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    max_self, mul_one, norm_one] using hn

/-- Spin-by-slot coordinate index for the reconstructed pair. -/
abbrev PairAmbient := Spin × Pair

/-- The actual reconstructed block Gram after gauge-fixing the only pair. -/
def pairGram (r : ℝ) : Matrix PairAmbient PairAmbient ℂ := 1 - pairBlock r

theorem pairGram_psd (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : (pairGram r).PosSemidef := by
  have hh := (routed_hermitian (p := Spin) pairController pairController_symmetric).smul
    (show star r = r by simp)
  have h := (routedPerturbation_norm_le (p := Spin) pairController).trans_eq pairController_norm
  have hnorm : ‖pairBlock r‖ ≤ 1 := by
    unfold pairBlock
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left h hr.1).trans (by simpa using hr.2)
  simpa [pairGram] using hermitian_psd_upper (pairBlock r) hh 1 hnorm

theorem pairGram_norm_difference (r s : ℝ) : ‖pairGram r - pairGram s‖ ≤ |r-s| := by
  have he : pairGram r - pairGram s = (s-r) • routedPerturbation (p := Spin) pairController := by
    unfold pairGram pairBlock
    rw [sub_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have h := (routedPerturbation_norm_le (p := Spin) pairController).trans_eq pairController_norm
  simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (r-s))

theorem pairGram_entries (r : ℝ) (a b : Spin) (i j : Pair) :
    pairGram r (a,i) (b,j) = (if i = j then (1 : Matrix Spin Spin ℂ) else r • 1) a b := by
  fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;>
    simp [pairGram, pairBlock, routedPerturbation, pairController, complexController,
      Matrix.one_apply, hab, Complex.real_smul]

/-- The standard labelled two-column basis inclusion. -/
def pairSelector (i : Pair) : Matrix PairAmbient Spin ℂ :=
  fun a b => if a.2 = i then (1 : Matrix Spin Spin ℂ) a.1 b else 0

theorem pairSelector_iso (i : Pair) : (pairSelector i)ᴴ * pairSelector i = 1 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, pairSelector, Matrix.one_apply,
      apply_ite, star_one, star_zero, mul_one, mul_zero, Fintype.sum_prod_type,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_eq_left_iff, zero_ne_one,
      imp_false, Decidable.not_not, ite_eq_right_iff, one_ne_zero]
  split
  · exact Eq.symm ‹_›
  · exact Ne.symm ‹_›

private theorem pairSelectors_apply (M : Matrix PairAmbient PairAmbient ℂ) (i : Pair) :
    M * pairSelector i = M.submatrix id (fun b => (b,i)) := by
  ext a b
  simp [pairSelector, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

/-- The output actually uses the positive-square-root columns from Eq. (32).
    For the measured clipped pair Gram the printed repair and normalization are
    trivial: it is positive and its diagonal blocks are already the identity. -/
def canonicalPairFrame (r : ℝ) (i : Pair) : Matrix PairAmbient Spin ℂ :=
  CFC.sqrt (pairGram r) * pairSelector i

private theorem canonical_root_gram (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (CFC.sqrt (pairGram r))ᴴ * CFC.sqrt (pairGram r) = pairGram r := by
  have hp := (CFC.sqrt_nonneg (pairGram r)).posSemidef.isHermitian
  rw [hp.eq, CFC.sqrt_mul_sqrt_self (pairGram r) (pairGram_psd r hr).nonneg]

theorem canonicalPairFrame_iso (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i : Pair) :
    (canonicalPairFrame r i)ᴴ * canonicalPairFrame r i = 1 := by
  rw [canonicalPairFrame, pairSelectors_apply]
  ext a b
  exact (congrFun (congrFun (canonical_root_gram r hr) (a,i)) (b,i)).trans
    (by simp [pairGram_entries])

/-- Physical rank-two output projector on C^4. -/
def pairProjector (r : ℝ) (i : Pair) : Matrix PairAmbient PairAmbient ℂ :=
  canonicalPairFrame r i * (canonicalPairFrame r i)ᴴ

theorem pairProjector_rank_two (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i : Pair) :
    (pairProjector r i).rank = 2 := by
  rw [pairProjector, Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self,
    canonicalPairFrame_iso r hr i, Matrix.rank_one]
  decide

theorem pairProjector_hermitian (r : ℝ) (i : Pair) : (pairProjector r i).IsHermitian := by
  change _ᴴ = _
  simp [pairProjector]

theorem pairProjector_idempotent (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i : Pair) :
    IsIdempotentElem (pairProjector r i) := by
  change pairProjector r i * pairProjector r i = pairProjector r i
  unfold pairProjector
  calc
    _ = canonicalPairFrame r i * ((canonicalPairFrame r i)ᴴ * canonicalPairFrame r i) *
        (canonicalPairFrame r i)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [canonicalPairFrame_iso r hr i]; simp

private theorem pairProjector_nonneg (r : ℝ) (i : Pair) : 0 ≤ pairProjector r i :=
  (Matrix.posSemidef_self_mul_conjTranspose (canonicalPairFrame r i)).nonneg

private theorem pairProjector_le_one (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (i : Pair) :
    pairProjector r i ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (pairProjector_nonneg r i)).mp
  unfold pairProjector
  have h := frame_isometry_norm _ (canonicalPairFrame_iso r hr i)
  have hm := Matrix.l2_opNorm_mul (canonicalPairFrame r i) (canonicalPairFrame r i)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hm
  exact hm.trans (by nlinarith [norm_nonneg (canonicalPairFrame r i)])

theorem pairProjector_diff_error (r s : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (i : Pair) : ‖pairProjector s i - pairProjector r i‖ ≤ min 1 (2*Real.sqrt |s-r|) := by
  apply le_min
  · have hself := (pairProjector_hermitian s i).isSelfAdjoint.sub
      (pairProjector_hermitian r i).isSelfAdjoint
    have hup : pairProjector s i - pairProjector r i ≤ 1 :=
      (sub_le_self _ (pairProjector_nonneg r i)).trans (pairProjector_le_one s hs i)
    have hlow : -1 ≤ pairProjector s i - pairProjector r i := by
      have hu : pairProjector r i - pairProjector s i ≤ 1 :=
        (sub_le_self _ (pairProjector_nonneg s i)).trans (pairProjector_le_one r hr i)
      simpa using neg_le_neg hu
    have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hlow hup hself
    simpa using hn
  · let F := canonicalPairFrame s i
    let G := canonicalPairFrame r i
    have hF := frame_isometry_norm F (canonicalPairFrame_iso s hs i)
    have hG := frame_isometry_norm G (canonicalPairFrame_iso r hr i)
    have hsel := frame_isometry_norm _ (pairSelector_iso i)
    have hroot := (sqrt_holder _ _ (pairGram_psd s hs).nonneg (pairGram_psd r hr).nonneg).trans
      (Real.sqrt_le_sqrt (pairGram_norm_difference s r))
    have hfg : ‖F-G‖ ≤ Real.sqrt |s-r| := by
      change ‖_ * pairSelector i - _ * pairSelector i‖ ≤ _
      rw [← Matrix.sub_mul]
      apply (Matrix.l2_opNorm_mul _ _).trans
      calc
        _ ≤ Real.sqrt |s-r| * 1 :=
          mul_le_mul hroot hsel (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by simp
    change ‖F*Fᴴ-G*Gᴴ‖ ≤ _
    have hdecomp : F*Fᴴ-G*Gᴴ = (F-G)*Fᴴ + G*(Fᴴ-Gᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hdecomp]
    apply (norm_add_le _ _).trans
    have h1 := Matrix.l2_opNorm_mul (F-G) Fᴴ
    have h2 := Matrix.l2_opNorm_mul G (Fᴴ-Gᴴ)
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at h2
    have h1b : ‖F-G‖ * ‖F‖ ≤ Real.sqrt |s-r| * 1 :=
      mul_le_mul hfg hF (norm_nonneg F) (Real.sqrt_nonneg _)
    have h2b : ‖G‖ * ‖F-G‖ ≤ 1 * Real.sqrt |s-r| :=
      mul_le_mul hG hfg (norm_nonneg (F-G)) (by norm_num)
    have hb := add_le_add (h1.trans h1b) (h2.trans h2b)
    simpa [two_mul] using hb

end PairMetric


section CommonActiveSpan

variable {d e b : Type*} [Fintype d] [Fintype e] [Fintype b]
  [DecidableEq d] [DecidableEq e] [DecidableEq b]

omit [DecidableEq d] in
private theorem input_gram_norm_sq (A : Matrix d b ℂ) (x : EuclideanSpace ℂ b) :
    ‖A.toEuclideanLin x‖ ^ 2 =
      RCLike.re (inner ℂ x ((Aᴴ * A).toEuclideanLin x)) := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), Matrix.toLpLin_mul_same,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

omit [DecidableEq e] in
/-- The exact linear reference map sends A*x to B*x on the original active
    span, even if the joint Gram is singular. On its orthogonal complement,
    use the zero extension prescribed by orthogonal projection. -/
theorem one_common_active_span_map (A : Matrix d b ℂ) (B : Matrix e b ℂ)
    (hAB : Aᴴ * A = Bᴴ * B) :
    ∃ J : Matrix e d ℂ, J * A = B ∧
      ∀ x : EuclideanSpace ℂ d, x ∈ A.toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖ := by
  classical
  let f := A.toEuclideanLin
  let g := B.toEuclideanLin
  have hn (x) : ‖f x‖ = ‖g x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by dsimp [f, g]; rw [input_gram_norm_sq, input_gram_norm_sq, hAB])
  have hk : f.ker ≤ g.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp ((hn x).symm.trans (by simp [hx]))
  let l : f.range →ₗ[ℂ] EuclideanSpace ℂ e :=
    (f.ker.liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hl (x) (hx : f x ∈ f.range) : l ⟨f x, hx⟩ = g x := by
    simp [l, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply]
  have hi (x : f.range) : ‖l x‖ = ‖x‖ := by
    obtain ⟨y, hy⟩ := x.property
    have he : x = ⟨f y, LinearMap.mem_range_self f y⟩ := Subtype.ext hy.symm
    rw [he]
    change ‖l ⟨f y, _⟩‖ = ‖f y‖
    exact (congrArg norm (hl y (LinearMap.mem_range_self f y))).trans (hn y).symm
  let M : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ e :=
    l.comp f.range.orthogonalProjectionOnto.toLinearMap
  let J := LinearMap.toMatrix (EuclideanSpace.basisFun d ℂ).toBasis
    (EuclideanSpace.basisFun e ℂ).toBasis M
  have hJ : J.toEuclideanLin = M := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix _ _ _
  have hproj (x : EuclideanSpace ℂ d) (hx : x ∈ f.range) :
      M x = l ⟨x,hx⟩ := by
    change l (f.range.orthogonalProjectionOnto x) = l ⟨x,hx⟩
    exact congrArg l (f.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x,hx⟩)
  refine ⟨J, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, hJ]
    apply LinearMap.ext
    intro x
    change M (f x) = g x
    exact (hproj (f x) (LinearMap.mem_range_self f x)).trans (hl x _)
  · intro x hx
    rw [hJ, hproj x hx]
    exact hi ⟨x,hx⟩

end CommonActiveSpan

section ActualPairFlagship

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Synthesis map for linear combinations of the two genuine native frames. -/
def pairBundle (Q : Pair → Matrix p Spin ℂ) : Matrix p PairAmbient ℂ :=
  fun a b => Q b.2 a b.1

omit [DecidableEq p] in
private theorem pairBundle_gram (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hUU : U * Uᴴ = 1) (r : ℝ)
    (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U) :
    (pairBundle (pairGauge Q U))ᴴ * pairBundle (pairGauge Q U) = pairGram r := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change (((pairGauge Q U i)ᴴ * pairGauge Q U j) a b) = pairGram r (a,i) (b,j)
  rw [pairGauge_cross Q U hQ hUU r hov, pairGram_entries]

omit [Fintype p] [DecidableEq p] in
private theorem pairBundle_gauged (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ) :
    pairBundle (pairGauge Q U) = pairBundle Q *
      Matrix.blockDiagonal (fun i : Pair => if i=0 then (1 : Matrix Spin Spin ℂ) else Uᴴ) := by
  ext a ⟨b,i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi : i = 0
  · subst i
    simp [pairBundle, pairGauge, Matrix.blockDiagonal_apply, mul_ite, Matrix.one_apply]
  · simp [pairBundle, pairGauge, Matrix.blockDiagonal_apply, mul_ite, hi, Matrix.mul_apply]

omit [Fintype p] [DecidableEq p] in
theorem pairBundle_true_range (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hU : Uᴴ * U = 1) :
    (pairBundle (pairGauge Q U)).toEuclideanLin.range = (pairBundle Q).toEuclideanLin.range := by
  let D := Matrix.blockDiagonal (fun i : Pair => if i=0 then (1 : Matrix Spin Spin ℂ) else Uᴴ)
  have he : pairBundle (pairGauge Q U) = pairBundle Q * D := pairBundle_gauged Q U
  have hd : D * Dᴴ = 1 := by
    have ha (i : Pair) :
        (if i=0 then (1 : Matrix Spin Spin ℂ) else Uᴴ) *
        (if i=0 then (1 : Matrix Spin Spin ℂ) else Uᴴ)ᴴ = 1 := by
      by_cases hi : i = 0 <;> simp [hi, hU]
    unfold D
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [ha]
    change Matrix.blockDiagonal (1 : Pair → Matrix Spin Spin ℂ) = 1
    exact Matrix.blockDiagonal_one
  have hback : pairBundle (pairGauge Q U) * Dᴴ = pairBundle Q := by
    rw [he, Matrix.mul_assoc, hd]
    simp
  apply le_antisymm
  · rw [he, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← hback, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

/-- The canonical Gram-root reference reproduces both original physical projectors
    through the same isometry on their active span. No positivity at the bottom
    of the joint Gram spectrum is required; r=1 is allowed. -/
theorem actual_pair_common_reference (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U) :
    ∃ J : Matrix PairAmbient p ℂ,
      (∀ x : EuclideanSpace ℂ p, x ∈ (pairBundle Q).toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      (∀ i, J * pairGauge Q U i = canonicalPairFrame r i) ∧
      ∀ i, J * (Q i * (Q i)ᴴ) * Jᴴ = pairProjector r i := by
  obtain ⟨J,hJ,hIso⟩ := one_common_active_span_map (pairBundle (pairGauge Q U))
    (CFC.sqrt (pairGram r))
    ((pairBundle_gram Q U hQ hUU r hov).trans (canonical_root_gram r hr).symm)
  have hframes (i : Pair) : J * pairGauge Q U i = canonicalPairFrame r i := by
    rw [canonicalPairFrame, pairSelectors_apply]
    ext a b
    exact congrFun (congrFun hJ a) (b,i)
  refine ⟨J, ?_, hframes, ?_⟩
  · intro x hx
    exact hIso x ((pairBundle_true_range Q U hU).symm ▸ hx)
  · intro i
    rw [← pairGauge_projector Q U hU i, pairProjector]
    nth_rw 1 [← hframes i]
    rw [← hframes i, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Exact m=2 case of Theorem 2: one positive-strength raw pair measurement,
    canonical physical rank-two output, and the original common isometry.
    The proof gives 2*sqrt(u) (stronger than the printed 4*sqrt(u)). -/
theorem exact_two_label_finite_upper
    (H : Pair → Matrix p p ℂ) (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (ρ r Δ h η β E y : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r ∧ r ≤ 1)
    (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U)
    (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hE : IsGround (physicalOperator H pairController h) E) (hy : |y - E| ≤ η + h * β) :
    let rhat := decodedRadius ρ h y
    ‖pairController‖ = 1 ∧
    (∀ i, (pairProjector rhat i).IsHermitian ∧ IsIdempotentElem (pairProjector rhat i) ∧
      (pairProjector rhat i).rank = 2) ∧
    ∃ J : Matrix PairAmbient p ℂ,
      (∀ x : EuclideanSpace ℂ p, x ∈ (pairBundle Q).toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      ∀ i, ‖pairProjector rhat i - J * (Q i * (Q i)ᴴ) * Jᴴ‖ ≤
        min 1 (4*Real.sqrt (errorBudget h Δ η β)) := by
  dsimp only
  obtain ⟨hlo,hhi,herr⟩ := one_raw_pair_radius H Q U hQ hH hU hUU ρ r Δ h η β E y
    hρ hr hov hΔ hh hsmall hgap hE hy
  have hs : 0 ≤ decodedRadius ρ h y ∧ decodedRadius ρ h y ≤ 1 := ⟨hρ.le.trans hlo,hhi⟩
  have ht : 0 ≤ r ∧ r ≤ 1 := ⟨hρ.le.trans hr.1,hr.2⟩
  obtain ⟨J,hJ,_,hProj⟩ := actual_pair_common_reference Q U hQ hU hUU r ht hov
  refine ⟨pairController_norm, fun i => ⟨pairProjector_hermitian _ _,
      pairProjector_idempotent _ hs _,
    pairProjector_rank_two _ hs _⟩, J, hJ, ?_⟩
  intro i
  rw [hProj]
  have hbound := pairProjector_diff_error r (decodedRadius ρ h y) ht hs i
  exact hbound.trans (min_le_min le_rfl (by
    linarith [Real.sqrt_le_sqrt herr, Real.sqrt_nonneg (errorBudget h Δ η β)]))

end ActualPairFlagship


section ActualControllerError

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem minimum_perturbation_one_sided (A B : Matrix d d ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b : ℝ) (ha : IsGround A a) (hb : IsGround B b) :
    b - a ≤ ‖A-B‖ := by
  have h1 := hermitian_psd_lower (A-B) (hA.sub hB) ‖A-B‖ le_rfl
  have h2 : (A - (b - ‖A-B‖) • 1).PosSemidef := by
    convert hb.1.add h1 using 1
    module
  linarith [psd_shift_lower_ground A (b - ‖A-B‖) a h2 ha]

/-- Actual finite-dimensional ground energies are Lipschitz in the physical operator norm. -/
theorem actual_minimum_perturbation (A B : Matrix d d ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b : ℝ) (ha : IsGround A a) (hb : IsGround B b) :
    |a-b| ≤ ‖A-B‖ := by
  have h₁ := minimum_perturbation_one_sided A B hA hB a b ha hb
  have h₂ := minimum_perturbation_one_sided B A hB hA b a hb ha
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith, h₂⟩

variable {κ p : Type*} [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p]

/-- Complex implementation error is allowed, while the routing hardware remains identity. -/
def implementedTensor (C : Matrix κ κ ℂ) : Matrix (p × κ) (p × κ) ℂ :=
  (1 : Matrix p p ℂ) ⊗ₖ C

omit [DecidableEq κ] in
private theorem implementedTensor_mulVec (C : Matrix κ κ ℂ) (z : p × κ → ℂ) (i : p) (a : κ) :
    (implementedTensor (p := p) C *ᵥ z) (i,a) = (C *ᵥ fun j => z (i,j)) a := by
  simp [Matrix.mulVec, dotProduct, implementedTensor, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul]

theorem implementedTensor_norm_le (C : Matrix κ κ ℂ) :
    ‖implementedTensor (p := p) C‖ ≤ ‖C‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖toLp 2 (implementedTensor (p := p) C *ᵥ ofLp z)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖z‖ ^ 2
  rw [prod_norm_sq]
  have hz := prod_norm_sq (ofLp z)
  change ‖z‖ ^ 2 = _ at hz
  rw [hz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have he : (fun i => (implementedTensor (p := p) C *ᵥ ofLp z) (a,i)) =
      C *ᵥ (fun i => z (a,i)) := funext (fun i => implementedTensor_mulVec C (ofLp z) a i)
  rw [he]
  have hc := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) C).le_opNorm
    (toLp 2 (fun i => z (a,i)))
  simp only [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at hc
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hc 2

/-- Actual implemented Hermitian controller; no assumption that its coefficients stay real. -/
def implementedOperator (H : κ → Matrix p p ℂ) (C : Matrix κ κ ℂ) (h : ℝ) :
    Matrix (p × κ) (p × κ) ℂ :=
  Matrix.blockDiagonal H + h • implementedTensor C

omit [Fintype κ] [Fintype p] in
private theorem implementedOperator_hermitian (H : κ → Matrix p p ℂ) (C : Matrix κ κ ℂ)
    (h : ℝ) (hC : C.IsHermitian) (hH : ∀ i, (H i).IsHermitian) :
    (implementedOperator H C h).IsHermitian := by
  change _ᴴ = _
  rw [implementedOperator, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, implementedTensor, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    hC.eq, Matrix.blockDiagonal_conjTranspose]
  congr 1
  congr 1
  exact funext (fun i => (hH i).eq)

/-- Eq. (4): combine physical Hermitian controller implementation error with
    the scalar/readout-centering allowance, with no independence assumption. -/
theorem measured_error_from_implemented_controller
    (H : κ → Matrix p p ℂ) (K : Matrix κ κ ℝ) (C : Matrix κ κ ℂ)
    (hH : ∀ i, (H i).IsHermitian) (hKs : ∀ i j, K i j = K j i) (hC : C.IsHermitian)
    (h η β E E' y : ℝ) (hh : 0 ≤ h) (hβ : ‖C - complexController K‖ ≤ β)
    (hE : IsGround (physicalOperator H K h) E)
    (hE' : IsGround (implementedOperator H C h) E') (hy : |y - E'| ≤ η) :
    |y-E| ≤ η+h*β := by
  have hd : implementedOperator H C h - physicalOperator H K h =
      h • (implementedTensor (p := p) (C - complexController K)) := by
    have hsub : implementedTensor (p := p) (C - complexController K) =
        implementedTensor C - routedPerturbation K := by
      ext a b
      simp [implementedTensor, routedPerturbation, mul_sub]
    simp only [implementedOperator, physicalOperator, hsub, smul_sub]
    abel
  have hdiff := actual_minimum_perturbation _ _ (implementedOperator_hermitian H C h hC hH)
    (physicalOperator_hermitian H K h hH hKs) E' E hE' hE
  rw [hd, norm_smul, Real.norm_of_nonneg hh] at hdiff
  have hnorm := (implementedTensor_norm_le (p := p) (C-complexController K)).trans hβ
  calc
    |y-E| = |(y-E')+(E'-E)| := by congr 1; ring
    _ ≤ |y-E'| + |E'-E| := abs_add_le _ _
    _ ≤ η + h*β := add_le_add hy (hdiff.trans (mul_le_mul_of_nonneg_left hnorm hh))

end ActualControllerError

section PairFiniteBudget

/-- For two labels the target budget does not need the many-edge gates. -/
def pairTarget (δ : ℝ) : ℝ := min 1 (δ^2/16)

/-- The positive deterministic target-strength choice for the m=2 branch. -/
def pairStrength (Δ δ : ℝ) : ℝ := Δ * pairTarget δ / 6

theorem pair_strength_budget (Δ δ η β : ℝ) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hη : 0 ≤ η ∧ η ≤ Δ * (pairTarget δ) ^ 2 / 18)
    (hβ : 0 ≤ β ∧ β ≤ pairTarget δ / 3) :
    0 < pairStrength Δ δ ∧ pairStrength Δ δ ≤ Δ/4 ∧
      4*Real.sqrt (errorBudget (pairStrength Δ δ) Δ η β) ≤ δ := by
  let t := pairTarget δ
  have ht : 0 < t := by
    unfold t pairTarget
    exact lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ δ^2/16 := min_le_right _ _
  change 0 < Δ*t/6 ∧ Δ*t/6 ≤ Δ/4 ∧ 4*Real.sqrt (errorBudget (Δ*t/6) Δ η β) ≤ δ
  have hh : 0 < Δ*t/6 := by positivity
  have hsmall : Δ*t/6 ≤ Δ/4 := by nlinarith [mul_le_mul_of_nonneg_left ht1 hΔ.le]
  have he1 : 2*(Δ*t/6)/Δ = t/3 := by field_simp; norm_num
  have he2 : (Δ*t^2/18)/(Δ*t/6) = t/3 := by field_simp; norm_num
  have hb : errorBudget (Δ*t/6) Δ η β ≤ t := by
    unfold errorBudget
    rw [he1]
    have h := div_le_div_of_nonneg_right hη.2 hh.le
    change η/(Δ*t/6) ≤ (Δ*t^2/18)/(Δ*t/6) at h
    rw [he2] at h
    linarith [hβ.2]
  have hnon : 0 ≤ errorBudget (Δ*t/6) Δ η β :=
    add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hh.le) hΔ.le)
      (div_nonneg hη.1 hh.le)) hβ.1
  refine ⟨hh,hsmall,(sq_le_sq₀ (by positivity) hδ.le).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt hnon]
  linarith


/-- Arbitrary target accuracy for the literal m=2 physical apparatus with a
    positive common strength. Only one width-two energy measurement is used. -/
theorem two_label_achieves_requested_accuracy
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    (H : Pair → Matrix p p ℂ) (Q : Pair → Matrix p Spin ℂ) (U : Matrix Spin Spin ℂ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (ρ r Δ δ η β y : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r ∧ r ≤ 1)
    (hov : (Q 0)ᴴ * Q 1 = (r : ℂ) • U)
    (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hη : 0 ≤ η ∧ η ≤ Δ * (pairTarget δ) ^ 2 / 18)
    (hβ : 0 ≤ β ∧ β ≤ pairTarget δ / 3)
    (hy : |y - minimum (physicalOperator H pairController (pairStrength Δ δ))
      (physicalOperator_hermitian H pairController (pairStrength Δ δ)
        hHherm pairController_symmetric)| ≤ η + pairStrength Δ δ * β) :
    let rhat := decodedRadius ρ (pairStrength Δ δ) y
    (∀ i, (pairProjector rhat i).IsHermitian ∧ IsIdempotentElem (pairProjector rhat i) ∧
      (pairProjector rhat i).rank = 2) ∧
    ∃ J : Matrix PairAmbient p ℂ,
      (∀ x : EuclideanSpace ℂ p, x ∈ (pairBundle Q).toEuclideanLin.range →
        ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      ∀ i, ‖pairProjector rhat i - J * (Q i * (Q i)ᴴ) * Jᴴ‖ ≤ δ := by
  have hb := pair_strength_budget Δ δ η β hΔ hδ hη hβ
  obtain ⟨_,hOut,J,hJ,hErr⟩ := exact_two_label_finite_upper H Q U hQ hH hU hUU ρ r
    Δ (pairStrength Δ δ) η β _ y hρ hr hov hΔ hb.1 hb.2.1 hgap (minimum_spec _ _) hy
  exact ⟨hOut,J,hJ,fun i => (hErr i).trans ((min_le_right _ _).trans hb.2.2)⟩

end PairFiniteBudget

section ActualRingCalibration

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Forward scalar step, where σ is the oriented cycle order. For the printed
    words σ is i ↦ i+1 on all controller slots. -/
def scalarForward (σ : Equiv.Perm κ) (w : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal w * σ.permMatrix ℝ

private theorem scalarForward_apply (σ : Equiv.Perm κ) (w : κ → ℝ) (i j : κ) :
    scalarForward σ w i j = if j = σ i then w i else 0 := by
  simp [scalarForward, Matrix.diagonal_mul, Equiv.toPEquiv_apply, mul_ite, eq_comm]

theorem scalarForward_norm (σ : Equiv.Perm κ) (w : κ → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hw : ∀ i, |w i| ≤ b) : ‖scalarForward σ w‖ ≤ b := by
  have hs := Matrix.permMatrix_l2_opNorm_le (𝕜 := ℝ) σ
  have hd : ‖Matrix.diagonal w‖ ≤ b := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]
    simpa [Real.norm_eq_abs] using hw
  apply (Matrix.l2_opNorm_mul _ _).trans
  simpa using mul_le_mul hd hs (norm_nonneg _) hb

/-- The actual real ring controller formed using the previously acquired radii. -/
def ringWeight (ρ : ℝ) (rhat : κ → ℝ) (i : κ) : ℝ := -(ρ/2)/rhat i

/-- Real symmetric ring controller formed by adding a calibrated forward shift to its adjoint. -/
def ringController (σ : Equiv.Perm κ) (ρ : ℝ) (rhat : κ → ℝ) : Matrix κ κ ℝ :=
  scalarForward σ (ringWeight ρ rhat) + (scalarForward σ (ringWeight ρ rhat))ᴴ

theorem ringController_symmetric (σ : Equiv.Perm κ) (ρ : ℝ) (rhat : κ → ℝ) (i j : κ) :
    ringController σ ρ rhat i j = ringController σ ρ rhat j i := by
  simp [ringController, add_comm]

omit [Fintype κ] [DecidableEq κ] in
private theorem ringWeight_half (ρ : ℝ) (rhat : κ → ℝ) (hρ : 0 < ρ) (hhat : ∀ i, ρ ≤ rhat i)
    (i : κ) : |ringWeight ρ rhat i| ≤ 1/2 := by
  unfold ringWeight
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < ρ/2), abs_of_pos (hρ.trans_le (hhat i))]
  apply (div_le_iff₀ (hρ.trans_le (hhat i))).mpr
  linarith [hhat i]

theorem calibrated_ring_controller_norm (σ : Equiv.Perm κ) (ρ : ℝ) (rhat : κ → ℝ)
    (hρ : 0 < ρ) (hhat : ∀ i, ρ ≤ rhat i) : ‖ringController σ ρ rhat‖ ≤ 1 := by
  have h := scalarForward_norm σ (ringWeight ρ rhat) (1/2) (by norm_num)
    (ringWeight_half ρ rhat hρ hhat)
  unfold ringController
  apply (norm_add_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith

/-- Actual block forward on the full ground-coordinate space of all slots,
    where the permutation moves the receiving slot but never the spin index. -/
def forwardBlocks (σ : Equiv.Perm κ) (B : κ → Matrix Spin Spin ℂ) :
    Matrix (Spin × κ) (Spin × κ) ℂ :=
  Matrix.blockDiagonal B * Equiv.Perm.permMatrix ℂ (Equiv.prodCongr (Equiv.refl Spin) σ)

private theorem forwardBlocks_entries (σ : Equiv.Perm κ) (B : κ → Matrix Spin Spin ℂ)
    (a b : Spin) (i j : κ) :
    forwardBlocks σ B (a,i) (b,j) = if j = σ i then B i a b else 0 := by
  unfold forwardBlocks Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply,
    Equiv.prodCongr_symm]
  simp [Matrix.blockDiagonal_apply, Equiv.eq_symm_apply, eq_comm]

omit [DecidableEq κ] in
private theorem fiber_norm_sq (v : Spin × κ → ℂ) :
    ‖toLp 2 v‖ ^ 2 = ∑ i : κ, ‖toLp 2 (fun a => v (a,i))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_comm

local notation "diagB" => Matrix.blockDiagonal

private theorem blockDiagonal_two_norm (B : κ → Matrix Spin Spin ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hB : ∀ i, ‖B i‖ ≤ b) : ‖diagB B‖ ≤ b := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖toLp 2 (diagB B *ᵥ ofLp z)‖ ^ 2 ≤ b ^ 2 * ‖z‖ ^ 2
  rw [fiber_norm_sq]
  have hz := fiber_norm_sq (ofLp z)
  change ‖z‖ ^ 2 = _ at hz
  rw [hz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (fun a => (diagB B *ᵥ ofLp z) (a,i)) = B i *ᵥ fun a => z (a,i) := by
    ext a
    simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
      ite_mul]
  rw [he]
  have hc := (B i).l2_opNorm_mulVec (toLp 2 (fun a => z (a,i)))
  change ‖toLp 2 (B i *ᵥ (fun a => z (a,i)))‖ ≤ ‖B i‖ * ‖toLp 2 (fun a => z (a,i))‖ at hc
  have hb' := hc.trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb' 2

theorem forwardBlocks_norm (σ : Equiv.Perm κ) (B : κ → Matrix Spin Spin ℂ)
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ i, ‖B i‖ ≤ b) : ‖forwardBlocks σ B‖ ≤ b := by
  have hp := Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (Equiv.prodCongr (Equiv.refl Spin) σ)
  unfold forwardBlocks
  apply (Matrix.l2_opNorm_mul _ _).trans
  simpa using mul_le_mul (blockDiagonal_two_norm B b hb hB) hp (norm_nonneg _) hb

/-- Exactly normalized Hermitian ring for the ordered list of true overlap gains. -/
def exactRing (σ : Equiv.Perm κ) (ρ : ℝ) (U : κ → Matrix Spin Spin ℂ) :
    Matrix (Spin × κ) (Spin × κ) ℂ :=
  forwardBlocks σ (fun i => (-(ρ/2)) • U i) +
    (forwardBlocks σ (fun i => (-(ρ/2)) • U i))ᴴ

/-- Block ring built from the true overlaps and gains using the measured radius calibration. -/
def acquiredRing (σ : Equiv.Perm κ) (ρ : ℝ) (r rhat : κ → ℝ)
    (U : κ → Matrix Spin Spin ℂ) : Matrix (Spin × κ) (Spin × κ) ℂ :=
  forwardBlocks σ (fun i => (ringWeight ρ rhat i * r i) • U i) +
    (forwardBlocks σ (fun i => (ringWeight ρ rhat i * r i) • U i))ᴴ

theorem exactRing_hermitian (σ : Equiv.Perm κ) (ρ : ℝ) (U : κ → Matrix Spin Spin ℂ) :
    (exactRing σ ρ U).IsHermitian := by
  change _ᴴ = _
  unfold exactRing
  simp [add_comm]

theorem actual_calibrated_compression_is_ring
    {p : Type*} [Fintype p] [DecidableEq p] (σ : Equiv.Perm κ)
    (ρ : ℝ) (r rhat : κ → ℝ) (Q : κ → Matrix p Spin ℂ) (U : κ → Matrix Spin Spin ℂ)
    (hov : ∀ i, (Q i)ᴴ * Q (σ i) = r i • U i) :
    physicalCompression Q (ringController σ ρ rhat) = acquiredRing σ ρ r rhat U := by
  have hrev (j : κ) : (Q (σ j))ᴴ * Q j = r j • (U j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, star_trivial] using congrArg Matrix.conjTranspose (hov j)
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [actual_compression_entries]
  change ((scalarForward σ (ringWeight ρ rhat) i j +
    (scalarForward σ (ringWeight ρ rhat))ᴴ i j : ℝ) : ℂ) * ((Q i)ᴴ * Q j) a b =
    forwardBlocks σ (fun k => (ringWeight ρ rhat k * r k) • U k) (a,i) (b,j) +
    (forwardBlocks σ (fun k => (ringWeight ρ rhat k * r k) • U k))ᴴ (a,i) (b,j)
  rw [Matrix.conjTranspose_apply, star_trivial, scalarForward_apply, scalarForward_apply,
    Matrix.conjTranspose_apply, forwardBlocks_entries, forwardBlocks_entries, Complex.ofReal_add,
        add_mul]
  congr 1
  · by_cases h : j = σ i
    · subst j
      simp [hov, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    · simp [h]
  · by_cases h : i = σ j
    · subst i
      simp [hrev, Complex.real_smul, Complex.ofReal_mul, Matrix.conjTranspose_apply,
        mul_assoc]
    · simp [h]

private theorem forward_difference (σ : Equiv.Perm κ) (B C : κ → Matrix Spin Spin ℂ) :
    forwardBlocks σ B - forwardBlocks σ C = forwardBlocks σ (fun i => B i - C i) := by
  rw [forwardBlocks, forwardBlocks, forwardBlocks, ← Matrix.sub_mul, ← Matrix.blockDiagonal_sub]
  rfl

/-- Every estimated edge costs at most u/2 and the two directed ring parts
    together cost at most u in the genuine Euclidean operator norm. -/
theorem normalized_ring_calibration_error (σ : Equiv.Perm κ) (ρ u : ℝ)
    (r rhat : κ → ℝ) (U : κ → Matrix Spin Spin ℂ)
    (hρ : 0 < ρ) (hu : 0 ≤ u) (hrhat : ∀ i, ρ ≤ rhat i)
    (herr : ∀ i, |r i - rhat i| ≤ u) (hU : ∀ i, (U i)ᴴ * U i = 1) :
    ‖acquiredRing σ ρ r rhat U - exactRing σ ρ U‖ ≤ u := by
  let B (i : κ) := (ringWeight ρ rhat i * r i) • U i
  let A (i : κ) := (-(ρ/2)) • U i
  have hb (i : κ) : ‖B i - A i‖ ≤ u/2 := by
    change ‖(ringWeight ρ rhat i * r i) • U i - (-(ρ/2)) • U i‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hp : 0 < rhat i := hρ.trans_le (hrhat i)
    have he : ringWeight ρ rhat i * r i - (-(ρ/2)) =
        ((ρ/2)/rhat i)*(rhat i-r i) := by
      unfold ringWeight
      field_simp
      ring
    rw [he, abs_mul, abs_sub_comm (rhat i) (r i),
      abs_of_nonneg (by positivity : 0 ≤ (ρ/2)/rhat i)]
    have hc : (ρ/2)/rhat i ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [hrhat i])
    have hv := frame_isometry_norm (U i) (hU i)
    have ht : ((ρ/2)/rhat i)*|r i-rhat i| ≤ (1/2)*u :=
      mul_le_mul hc (herr i) (abs_nonneg _) (by norm_num)
    calc
      _ ≤ ((1/2)*u)*1 := mul_le_mul ht hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h := forwardBlocks_norm σ (fun i => B i-A i) (u/2) (by positivity) hb
  have hd : acquiredRing σ ρ r rhat U - exactRing σ ρ U =
      forwardBlocks σ (fun i => B i-A i) + (forwardBlocks σ (fun i => B i-A i))ᴴ := by
    rw [← forward_difference, Matrix.conjTranspose_sub]
    unfold acquiredRing exactRing
    dsimp only [A,B]
    abel
  rw [hd]
  apply (norm_add_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  linarith

/-- One actual noisy ring measurement is within 2u of the exactly normalized
    ground slope. This joins the measured-radius calibration to Eq. (7)-(8)
    and includes arbitrary repeated-nonadjacent labels when H,Q are routed
    occurrences. The trigonometric spectral map (11) is a separate dependency. -/
theorem actual_ring_single_strength_budget
    {p : Type*} [Fintype p] [DecidableEq p]
    (σ : Equiv.Perm κ) (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ)
    (U : κ → Matrix Spin Spin ℂ) (r rhat : κ → ℝ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hov : ∀ i, (Q i)ᴴ * Q (σ i) = r i • U i)
    (ρ Δ h η β E μ m y : ℝ) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hrhat : ∀ i, ρ ≤ rhat i) (herr : ∀ i, |r i - rhat i| ≤ errorBudget h Δ η β)
    (hE : IsGround (physicalOperator H (ringController σ ρ rhat) h) E)
    (hμ : IsGround (physicalCompression Q (ringController σ ρ rhat)) μ)
    (hm : IsGround (exactRing σ ρ U) m) (hy : |y - E| ≤ η + h * β) :
    |y/h-m| ≤ 2 * errorBudget h Δ η β := by
  let K := ringController σ ρ rhat
  have hKs := ringController_symmetric σ ρ rhat
  have hKn := calibrated_ring_controller_norm σ ρ rhat hρ hrhat
  have h0 := (routed_single_strength_readout H Q K hQ hH hKs hKn Δ h η β μ E y
    hΔ hh hsmall hgap hμ hE hy).2.2
  have hn : 0 ≤ errorBudget h Δ η β := by unfold errorBudget; positivity
  have hd := normalized_ring_calibration_error σ ρ (errorBudget h Δ η β)
      r rhat U hρ hn hrhat herr hU
  have hcomp := actual_calibrated_compression_is_ring σ ρ r rhat Q U hov
  have hR := compress_hermitian (physicalFrame Q) (routedPerturbation K) (routed_hermitian K hKs)
  have h1 := actual_minimum_perturbation (physicalCompression Q K) (exactRing σ ρ U)
    hR (exactRing_hermitian σ ρ U) μ m hμ hm
  change |μ-m| ≤ ‖physicalCompression Q (ringController σ ρ rhat)-exactRing σ ρ U‖ at h1
  rw [hcomp] at h1
  calc
    |y/h-m| = |(y/h-μ)+(μ-m)| := by congr 1; ring
    _ ≤ |y/h-μ| + |μ-m| := abs_add_le _ _
    _ ≤ 2 * errorBudget h Δ η β := by linarith [h1.trans hd]

end ActualRingCalibration

section MeasuredRingAssembly

variable {κ p : Type*} [Fintype κ] [DecidableEq κ] [Fintype p] [DecidableEq p]

/-- Two occurrences of one edge in the actual ordered word. -/
def edgeRoute (σ : Equiv.Perm κ) (i : κ) (a : Pair) : κ :=
  if a = 0 then i else σ i

omit [Fintype κ] [DecidableEq κ] in
/-- Acquire the radii that determine the ring controller from actual
    one-strength width-two measurements (one per preacquired edge). -/
theorem measured_edge_radius_budget
    (σ : Equiv.Perm κ) (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ)
    (U : κ → Matrix Spin Spin ℂ) (r : κ → ℝ) (ep yp : κ → ℝ)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hUU : ∀ i, U i * (U i)ᴴ = 1)
    (hov : ∀ i, (Q i)ᴴ * Q (σ i) = r i • U i)
    (ρ Δ h η β : ℝ) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hr : ∀ i, ρ ≤ r i ∧ r i ≤ 1)
    (hep : ∀ i, IsGround (physicalOperator (H ∘ edgeRoute σ i) pairController h) (ep i))
    (hyp : ∀ i, |yp i - ep i| ≤ η + h * β) :
    ∀ i, ρ ≤ decodedRadius ρ h (yp i) ∧ decodedRadius ρ h (yp i) ≤ 1 ∧
      |r i - decodedRadius ρ h (yp i)| ≤ errorBudget h Δ η β := by
  intro i
  have hpair : ((Q ∘ edgeRoute σ i) 0)ᴴ * (Q ∘ edgeRoute σ i) 1 =
      (r i : ℂ) • U i := by
    have hn : (1 : Pair) ≠ 0 := by decide
    simpa [Function.comp_apply, edgeRoute, hn, Complex.real_smul] using hov i
  obtain ⟨hl,hh',he⟩ := one_raw_pair_radius (H ∘ edgeRoute σ i) (Q ∘ edgeRoute σ i) (U i)
    (fun a => hQ (edgeRoute σ i a)) (fun a => hH (edgeRoute σ i a)) (hU i) (hUU i)
    ρ (r i) Δ h η β (ep i) (yp i) hρ (hr i) hpair hΔ hh hsmall
    (fun a => hgap (edgeRoute σ i a)) (hep i) (hyp i)
  exact ⟨hl,hh',by rwa [abs_sub_comm]⟩

/-- Actual pair → calibrated ring join, with each ground reference the
    actual attained spectral minimum. No exact radii are supplied to the controller.
    The intended word-length restriction is an independent finite resource bound. -/
theorem measured_pairs_to_single_strength_ring
    [Nonempty κ] [Nonempty p]
    (σ : Equiv.Perm κ) (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ)
    (U : κ → Matrix Spin Spin ℂ) (r : κ → ℝ) (yp : κ → ℝ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hUU : ∀ i, U i * (U i)ᴴ = 1)
    (hov : ∀ i, (Q i)ᴴ * Q (σ i) = r i • U i)
    (ρ Δ h η β y : ℝ) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hr : ∀ i, ρ ≤ r i ∧ r i ≤ 1)
    (hyp : ∀ i, |yp i - minimum (physicalOperator (H ∘ edgeRoute σ i) pairController h)
      (physicalOperator_hermitian _ _ _ (fun a => hHherm (edgeRoute σ i a))
        pairController_symmetric)| ≤ η + h * β)
    (hy : let rhat i := decodedRadius ρ h (yp i)
      |y - minimum (physicalOperator H (ringController σ ρ rhat) h)
        (physicalOperator_hermitian _ _ _ hHherm (ringController_symmetric σ ρ
            rhat))| ≤ η + h * β) :
    let rhat i := decodedRadius ρ h (yp i)
    ‖ringController σ ρ rhat‖ ≤ 1 ∧
      |y/h - minimum (exactRing σ ρ U) (exactRing_hermitian σ ρ U)| ≤
        2 * errorBudget h Δ η β := by
  let rhat i := decodedRadius ρ h (yp i)
  let K := ringController σ ρ rhat
  let ep (i : κ) := minimum (physicalOperator (H ∘ edgeRoute σ i) pairController h)
    (physicalOperator_hermitian _ _ _ (fun a => hHherm (edgeRoute σ i a)) pairController_symmetric)
  have hEdge := measured_edge_radius_budget σ H Q U r ep yp hQ hH hU hUU hov
    ρ Δ h η β hρ hΔ hh hsmall hgap hr (fun i => minimum_spec _ _) hyp
  have hKs : ∀ i j, K i j = K j i := ringController_symmetric σ ρ rhat
  have hE := minimum_spec (physicalOperator H K h)
    (physicalOperator_hermitian _ _ _ hHherm hKs)
  have hμ := minimum_spec (physicalCompression Q K)
    (compress_hermitian (physicalFrame Q) (routedPerturbation K) (routed_hermitian K hKs))
  have hm := minimum_spec (exactRing σ ρ U) (exactRing_hermitian σ ρ U)
  exact ⟨calibrated_ring_controller_norm σ ρ rhat hρ (fun i => (hEdge i).1),
    actual_ring_single_strength_budget σ H Q U r rhat hQ hH hU hov ρ Δ h η β _ _ _ y
      hρ hΔ hh hsmall hη hβ hgap (fun i => (hEdge i).1) (fun i => (hEdge i).2.2) hE hμ hm hy⟩

end MeasuredRingAssembly

end C110.SingleStrength

open scoped BigOperators ComplexConjugate
open Matrix Module AddChar

namespace AbphLean.GRR01.TwistedRing

variable (n : ℕ) [NeZero n]

/-- Complex unit phase corresponding to the real angle in radians. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_star_mul (x : ℝ) : star (phase x) * phase x = 1 := by
  rw [← phase_neg, ← phase_add, neg_add_cancel, phase_zero]

/-- Scalar cyclic matrix carrying the uniform twist and hopping magnitude. -/
noncomputable def cycle (rho theta : ℝ) : Matrix (ZMod n) (ZMod n) ℂ := fun i j =>
  (if j = i+1 then (-rho/2 : ℂ) * phase (theta/n) else 0) +
  (if j = i-1 then (-rho/2 : ℂ) * star (phase (theta/n)) else 0)

lemma cycle_mulVec (rho theta : ℝ) (v : ZMod n → ℂ) (i : ZMod n) :
    (cycle n rho theta *ᵥ v) i = (-rho/2 : ℂ) *
      (phase (theta/n) * v (i+1) + star (phase (theta/n)) * v (i-1)) := by
  classical
  simp only [cycle, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [NeZero n] in
lemma cycle_hermitian (rho theta : ℝ) : (cycle n rho theta).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  have h1 : i = j+1 ↔ j = i-1 := by constructor <;> intro h <;> rw [h] <;> ring
  have h2 : i = j-1 ↔ j = i+1 := by constructor <;> intro h <;> rw [h] <;> ring
  simp only [cycle, star_add, h1, h2]
  split_ifs <;> simp [star_mul, star_neg, add_comm] <;> ring

/-- Fourier basis used to diagonalize the scalar cycle. -/
noncomputable def fourierBasis : Basis (ZMod n) ℂ (ZMod n → ℂ) :=
  (Units.mk0 (n : ℂ) (by exact_mod_cast NeZero.ne n)) •
    ((Pi.basisFun ℂ (ZMod n)).map (ZMod.dft (E := ℂ)).symm)

lemma fourierBasis_apply (k i : ZMod n) : fourierBasis n k i = ZMod.stdAddChar (k*i) := by
  classical
  simp [fourierBasis, Basis.map_apply, ZMod.invDFT_apply,
    Pi.basisFun_apply, Pi.single_apply, mul_comm, Units.smul_def, ← mul_assoc,
        mul_inv_cancel₀ (show (n : ℂ) ≠ 0 by exact_mod_cast NeZero.ne n)]

/-- Complex eigenvalue associated with the specified Fourier mode. -/
noncomputable def spectralValue (rho theta : ℝ) (k : ZMod n) : ℂ :=
  (-rho/2 : ℂ) * (phase (theta/n) * ZMod.stdAddChar k +
    star (phase (theta/n)) * ZMod.stdAddChar (-k))

lemma cycle_fourier_eigenvector (rho theta : ℝ) (k : ZMod n) :
    cycle n rho theta *ᵥ fourierBasis n k = spectralValue n rho theta k • fourierBasis n k := by
  ext i
  rw [cycle_mulVec]
  simp only [fourierBasis_apply, spectralValue, Pi.smul_apply, smul_eq_mul,
    mul_add, mul_one, map_add_eq_mul, sub_eq_add_neg]
  ring_nf

lemma stdAddChar_phase (k : ZMod n) :
    ZMod.stdAddChar k = phase (2*Real.pi*k.val/n) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [phase, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  congr 1
  ring

lemma phase_add_star (x : ℝ) : phase x + star (phase x) = (2*Real.cos x : ℂ) := by
  have h : phase x = (Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I := by
    simpa [phase, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using Complex.exp_mul_I (x:ℂ)
  rw [h]
  change ((Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I) +
    (starRingEnd ℂ) ((Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I) = _
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ]
  ring

/-- Real energy associated with a Fourier mode of the twisted ring. -/
noncomputable def energy (rho theta : ℝ) (k : ZMod n) : ℝ :=
  -rho * Real.cos ((theta+2*Real.pi*k.val)/n)

lemma spectralValue_eq_energy (rho theta : ℝ) (k : ZMod n) :
    spectralValue n rho theta k = (energy n rho theta k : ℂ) := by
  unfold spectralValue energy
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  change (-rho/2 : ℂ) * (phase (theta/n) * ZMod.stdAddChar k +
    star (phase (theta/n)) * star (ZMod.stdAddChar k)) = _
  rw [stdAddChar_phase]
  have hm : star (phase (theta/n))*star (phase (2*Real.pi*k.val/n)) =
      star (phase (theta/n)*phase (2*Real.pi*k.val/n)) := by simp [star_mul, mul_comm]
  rw [hm, ← phase_add, phase_add_star]
  have h : theta/(n:ℝ)+(2*Real.pi*k.val)/(n:ℝ) =
      (theta+2*Real.pi*k.val)/(n:ℝ) := by ring
  rw [h]
  push_cast
  ring

/-- Site phase that distributes the total twist along the cycle. -/
noncomputable def gauge (theta : ℝ) (i : ZMod n) : ℂ := phase (theta/n*i.val)

/-- Linear change of basis given by pointwise multiplication by the site phases. -/
noncomputable def gaugeEquiv (theta : ℝ) : (ZMod n → ℂ) ≃ₗ[ℂ] (ZMod n → ℂ) where
  toFun v i := gauge n theta i * v i
  invFun v i := star (gauge n theta i) * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]
  left_inv v := by ext i; simp only [← mul_assoc, gauge, phase_star_mul, one_mul]
  right_inv v := by
    ext i
    simpa only [gauge, mul_assoc, mul_comm, mul_left_comm, one_mul, mul_one] using
      congrArg (· * v i) (phase_star_mul (theta/n*i.val))

/-- Scalar cycle after the twist is placed on the closing edge. -/
noncomputable def twistedCycle (rho theta : ℝ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j => gauge n theta i * cycle n rho theta i j * star (gauge n theta j)

omit [NeZero n] in
lemma twistedCycle_hermitian (rho theta : ℝ) : (twistedCycle n rho theta).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [twistedCycle, star_mul, star_star, (cycle_hermitian n rho theta).apply]
  ring

lemma twistedCycle_mulVec (rho theta : ℝ) (v : ZMod n → ℂ) (i : ZMod n) :
    (twistedCycle n rho theta *ᵥ v) i = gauge n theta i *
      (cycle n rho theta *ᵥ fun j => star (gauge n theta j)*v j) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, twistedCycle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Fourier basis transported by the site-dependent twist. -/
noncomputable def twistedBasis (theta : ℝ) : Basis (ZMod n) ℂ (ZMod n → ℂ) :=
  (fourierBasis n).map (gaugeEquiv n theta)

lemma twistedBasis_apply (theta : ℝ) (k i : ZMod n) :
    twistedBasis n theta k i = gauge n theta i * ZMod.stdAddChar (k*i) := by
  rw [twistedBasis, Basis.map_apply]
  exact congrArg (gauge n theta i * ·) (fourierBasis_apply n k i)

lemma twistedCycle_eigenbasis (rho theta : ℝ) (k : ZMod n) :
    twistedCycle n rho theta *ᵥ twistedBasis n theta k =
      (energy n rho theta k : ℂ) • twistedBasis n theta k := by
  have hcancel : (fun j => star (gauge n theta j)*twistedBasis n theta k j) =
      fourierBasis n k := by
    ext i
    rw [twistedBasis_apply, ← mul_assoc, gauge, phase_star_mul, one_mul, fourierBasis_apply]
  ext i
  rw [twistedCycle_mulVec, hcancel, cycle_fourier_eigenvector, spectralValue_eq_energy]
  simp only [Pi.smul_apply, smul_eq_mul, twistedBasis_apply, fourierBasis_apply]
  ring

lemma val_succ (hn : 3 ≤ n) (i : ZMod n) :
    (i+1).val = if i.val+1<n then i.val+1 else 0 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega : n ≠ 1)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hval := ZMod.val_lt i
    have heq : i.val+1=n := by omega
    simp [heq]

omit [NeZero n] in
lemma neighbors_distinct (hn : 3 ≤ n) (i : ZMod n) : i+1 ≠ i-1 := by
  have htwo : (2 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have hlt : 2<n := by omega
    simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hlt] at hv
  intro h
  apply htwo
  calc (2 : ZMod n) = (i+1)-(i-1) := by ring
       _ = 0 := sub_eq_zero.mpr h

lemma phase_three (x y z : ℝ) : phase x * phase y * star (phase z) = phase (x+y-z) := by
  rw [← phase_neg, ← phase_add, ← phase_add]
  rfl

/-- Actual real interior edge and exp(i theta) closing edge of the cycle. -/
lemma twistedCycle_forward_edge (hn : 3 ≤ n) (rho theta : ℝ) (i : ZMod n) :
    twistedCycle n rho theta i (i+1) =
      if i.val+1<n then (-rho/2 : ℂ) else (-rho/2 : ℂ)*phase theta := by
  classical
  simp only [twistedCycle, cycle, ite_true, ite_eq_right (neighbors_distinct n hn i), add_zero]
  unfold gauge
  calc
    _ = (-rho/2 : ℂ) * (phase (theta/n*i.val)*phase (theta/n)*
      star (phase (theta/n*(i+1).val))) := by ring
    _ = (-rho/2 : ℂ) * phase (theta/n*i.val+theta/n-theta/n*(i+1).val) := by rw [phase_three]
    _ = _ := by
      rw [val_succ n hn]
      split_ifs with h
      · push_cast
        have he : theta/(n:ℝ)*i.val+theta/n-theta/n*(i.val+1) = 0 := by ring
        rw [he, phase_zero, mul_one]
      · have hv := ZMod.val_lt i
        have heq : i.val+1=n := by omega
        have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
        have hcast : (i.val:ℝ)+1=n := by exact_mod_cast heq
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        congr 2
        field_simp
        linear_combination theta*hcast

omit [NeZero n] in
lemma twistedCycle_diagonal_zero (hn : 3 ≤ n) (rho theta : ℝ) (i : ZMod n) :
    twistedCycle n rho theta i i = 0 := by
  have hone : (1:ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp [ZMod.val_one'' (by omega : n ≠ 1)] at hv
  have hforward : i ≠ i+1 := by
    intro h
    apply hone
    calc (1:ZMod n) = (i+1)-i := by ring
         _ = 0 := sub_eq_zero.mpr h.symm
  have hbackward : i ≠ i-1 := by
    intro h
    apply hone
    calc (1:ZMod n) = i-(i-1) := by ring
         _ = 0 := sub_eq_zero.mpr h
  simp [twistedCycle, cycle, hforward, hbackward]

omit [NeZero n] in
lemma twistedCycle_nonedge (rho theta : ℝ) (i j : ZMod n)
    (hforward : j ≠ i + 1) (hbackward : j ≠ i - 1) : twistedCycle n rho theta i j = 0 := by
  simp [twistedCycle, cycle, hforward, hbackward]


/-- Complex-linear endomorphism associated with the scalar ring. -/
noncomputable def operator (rho theta : ℝ) : Module.End ℂ (ZMod n → ℂ) :=
  (twistedCycle n rho theta).mulVecLin

lemma operator_basis (rho theta : ℝ) (k : ZMod n) :
    operator n rho theta (twistedBasis n theta k) =
      (energy n rho theta k:ℂ) • twistedBasis n theta k := twistedCycle_eigenbasis n rho theta k

lemma operator_repr (rho theta : ℝ) (v : ZMod n → ℂ) (k : ZMod n) :
    (twistedBasis n theta).repr (operator n rho theta v) k =
      (energy n rho theta k:ℂ) * (twistedBasis n theta).repr v k := by
  classical
  conv_lhs => rw [← (twistedBasis n theta).sum_repr v]
  simp only [map_sum, map_smul, operator_basis, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, Basis.repr_self_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq', mul_comm]

/-- The list of energies is exactly the actual spectrum of the finite matrix operator. -/
lemma operator_spectrum (rho theta : ℝ) (lambda : ℂ) :
    lambda ∈ spectrum ℂ (operator n rho theta) ↔
      ∃ k : ZMod n, lambda = (energy n rho theta k:ℂ) := by
  classical
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨k, hk⟩ : ∃ k, (twistedBasis n theta).repr v k ≠ 0 := by
      by_contra h
      apply hv.2
      apply (twistedBasis n theta).repr.injective
      ext k
      simp only [map_zero, Finsupp.zero_apply]
      exact not_exists_not.mp h k
    have he := congrArg (fun w => (twistedBasis n theta).repr w k) hv.apply_eq_smul
    rw [operator_repr] at he
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    exact ⟨k, (mul_right_cancel₀ hk he).symm⟩
  · rintro ⟨k, rfl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact ⟨Module.End.mem_eigenspace_iff.mpr (operator_basis n rho theta k),
        (twistedBasis n theta).ne_zero k⟩

omit [NeZero n] in
lemma energy_zero (rho theta : ℝ) : energy n rho theta 0 = -rho*Real.cos (theta/n) := by
  simp [energy]


lemma cosine_le_on_arc {a x : ℝ} (ha : 0 ≤ a) (_hapi : a ≤ Real.pi)
    (hax : a ≤ x) (hxa : x ≤ 2 * Real.pi - a) : Real.cos x ≤ Real.cos a := by
  by_cases hx : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha hx hax
  · rw [← Real.cos_two_pi_sub x]
    apply Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

/-- Among all nonzero Fourier modes, the last mode realizes the least energy. -/
lemma negativeEnergy_permutation (rho theta : ℝ) (k : ZMod n) :
    energy n rho (-theta) k = energy n rho theta (-k) := by
  by_cases hk : k=0
  · subst k
    simp [energy, neg_div, Real.cos_neg]
  · unfold energy
    rw [ZMod.neg_val, ite_eq_right hk, Nat.cast_sub (ZMod.val_le k)]
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have he : (theta+2*Real.pi*((n:ℝ)-k.val))/(n:ℝ) =
        2*Real.pi-((-theta+2*Real.pi*k.val)/(n:ℝ)) := by field_simp; ring
    rw [he, Real.cos_two_pi_sub]

/-- Direct-product operator for the two conjugate twist sectors. -/
noncomputable def pairedOperator (rho theta : ℝ) :
    Module.End ℂ ((ZMod n → ℂ) × (ZMod n → ℂ)) :=
  (operator n rho theta).prodMap (operator n rho (-theta))

lemma paired_spectrum (rho theta : ℝ) (lambda : ℂ) :
    lambda ∈ spectrum ℂ (pairedOperator n rho theta) ↔
      lambda ∈ spectrum ℂ (operator n rho theta) := by
  classical
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have he := hv.apply_eq_smul
    change (operator n rho theta v.1,operator n rho (-theta) v.2) = (lambda • v.1,lambda
        • v.2) at he
    by_cases hfst : v.1 = 0
    · have hsnd : v.2 ≠ 0 := by intro h; apply hv.2; exact Prod.ext hfst h
      have hnegative : (operator n rho (-theta)).HasEigenvalue lambda :=
        Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Prod.snd he),hsnd⟩
      obtain ⟨k,hk⟩ := (operator_spectrum n rho (-theta) lambda).mp
        (Module.End.hasEigenvalue_iff_mem_spectrum.mp hnegative)
      apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      apply (operator_spectrum n rho theta lambda).mpr
      exact ⟨-k, by simpa only [negativeEnergy_permutation] using hk⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Prod.fst he),hfst⟩
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (v,0))
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      exact Prod.ext hv.apply_eq_smul (by simp [pairedOperator])
    · intro he
      exact hv.2 (congrArg Prod.fst he)

/-- Block matrix presenting the paired twist sectors on the sum index. -/
noncomputable def pairedMatrix (rho theta : ℝ) :
    Matrix (ZMod n ⊕ ZMod n) (ZMod n ⊕ ZMod n) ℂ :=
  Matrix.fromBlocks (twistedCycle n rho theta) 0 0 (twistedCycle n rho (-theta))

omit [NeZero n] in
lemma pairedMatrix_hermitian (rho theta : ℝ) : (pairedMatrix n rho theta).IsHermitian := by
  exact Matrix.IsHermitian.fromBlocks (twistedCycle_hermitian n rho theta)
    (by simp) (twistedCycle_hermitian n rho (-theta))

/-- Coordinate equivalence certifies that pairedOperator is this actual block matrix. -/
lemma pairedMatrix_operator (rho theta : ℝ) (v : ZMod n ⊕ ZMod n → ℂ) :
    LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ
      (pairedMatrix n rho theta *ᵥ v) =
    pairedOperator n rho theta
      (LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ v) := by
  apply Prod.ext <;> ext i <;>
    simp [pairedMatrix, Matrix.fromBlocks_mulVec, pairedOperator, operator,
        Function.comp_def] <;> rfl

lemma pairedMatrix_eigenspace_comap (rho theta : ℝ) (lambda : ℂ) :
    Module.End.eigenspace (pairedMatrix n rho theta).mulVecLin lambda =
      ((pairedOperator n rho theta).eigenspace lambda).comap
        (LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ).toLinearMap := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_comap, Module.End.mem_eigenspace_iff]
  change (pairedMatrix n rho theta *ᵥ v) = lambda • v ↔ _
  constructor
  · intro hv
    change pairedOperator n rho theta
      ((LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ) v) =
      lambda • ((LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ) v)
    rw [← pairedMatrix_operator, hv, map_smul]
  · intro hv
    apply (LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ).injective
    rw [pairedMatrix_operator, map_smul]
    exact hv

lemma pairedMatrix_spectrum (rho theta : ℝ) (lambda : ℂ) :
    lambda ∈ spectrum ℂ (pairedMatrix n rho theta).mulVecLin ↔
      lambda ∈ spectrum ℂ (pairedOperator n rho theta) := by
  classical
  let e := LinearEquiv.sumArrowLequivProdArrow (ZMod n) (ZMod n) ℂ ℂ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e v)
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      change pairedOperator n rho theta (e v) = lambda • e v
      rw [← pairedMatrix_operator]
      change e ((pairedMatrix n rho theta).mulVecLin v) = lambda • e v
      rw [hv.apply_eq_smul, map_smul]
    · intro he
      apply hv.2
      exact e.injective (by simpa using he)
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm v)
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      apply e.injective
      change e (pairedMatrix n rho theta *ᵥ e.symm v) = e (lambda • e.symm v)
      rw [pairedMatrix_operator, map_smul, e.apply_symm_apply]
      exact hv.apply_eq_smul
    · intro he
      apply hv.2
      exact e.symm.injective (by simpa using he)

end AbphLean.GRR01.TwistedRing

noncomputable section
open scoped ComplexConjugate Matrix
open Complex
namespace GRR01.Kramers
/-- Complex two-by-two representation of a quaternion in terms of two complex parameters. -/
def qMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -conj b, conj a]

theorem qMatrix_adjoint (a b : ℂ) :
    (qMatrix a b).conjTranspose = qMatrix (conj a) (-b) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [qMatrix, Matrix.conjTranspose]
end GRR01.Kramers


noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace AbphLean.GRR01.HolonomyReduction

/-- Complex two-by-two matrix used for edge transport. -/
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
open GRR01.Kramers (qMatrix)

/-- Compatibility is the explicit quaternionic 2-by-2 form of the source. -/
def Quaternionic (M : QMat) : Prop := ∃ a b : ℂ, M = qMatrix a b

lemma quaternionic_one : Quaternionic 1 := by
  refine ⟨1, 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMatrix]

lemma qMatrix_mul (a b c d : ℂ) :
    qMatrix a b * qMatrix c d = qMatrix (a*c-b*conj d) (a*d+b*conj c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma quaternionic_mul {M N : QMat} (hM : Quaternionic M) (hN : Quaternionic N) :
    Quaternionic (M*N) := by
  obtain ⟨a,b,rfl⟩ := hM
  obtain ⟨c,d,rfl⟩ := hN
  exact ⟨a*c-b*conj d, a*d+b*conj c, qMatrix_mul a b c d⟩

variable (n : ℕ) [NeZero n]

/-- Ordered native edge holonomy, with the row-i / column-(i+1) orientation. -/
def edgeProduct (U : ZMod n → QMat) : ℕ → QMat
  | 0 => 1
  | k+1 => edgeProduct U k * U (k : ZMod n)

omit [NeZero n] in
lemma edgeProduct_unitary (U : ZMod n → QMat)
    (hU : ∀ i, U i ∈ unitary QMat) (k : ℕ) : edgeProduct n U k ∈ unitary QMat := by
  induction k with
  | zero => exact (unitary QMat).one_mem
  | succ k ih => exact (unitary QMat).mul_mem ih (hU _)

omit [NeZero n] in
lemma edgeProduct_quaternionic (U : ZMod n → QMat)
    (hU : ∀ i, Quaternionic (U i)) (k : ℕ) : Quaternionic (edgeProduct n U k) := by
  induction k with
  | zero => exact quaternionic_one
  | succ k ih => exact quaternionic_mul ih (hU _)

/-- Ordered product of all forward edge matrices around one cycle. -/
def holonomy (U : ZMod n → QMat) : QMat := edgeProduct n U n

/-- Ordered edge transport from the initial vertex to the specified vertex. -/
def vertexGauge (U : ZMod n → QMat) (i : ZMod n) : QMat := edgeProduct n U i.val

/-- Full 2n-by-2n unitary, acting independently on the native doublets. -/
def gaugeMatrix (U : ZMod n → QMat) : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ :=
  Matrix.blockDiagonal (vertexGauge n U)

lemma blockDiagonal_unitary (P : ZMod n → QMat) (hP : ∀ i, P i ∈ unitary QMat) :
    blockDiagonal P ∈ unitary (Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ) := by
  constructor
  · rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have h : (fun i => (P i).conjTranspose * P i) = 1 := funext (fun i => (hP i).1)
    rw [h, blockDiagonal_one]
  · rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have h : (fun i => P i * (P i).conjTranspose) = 1 := funext (fun i => (hP i).2)
    rw [h, blockDiagonal_one]

lemma gaugeMatrix_unitary (U : ZMod n → QMat) (hU : ∀ i, U i ∈ unitary QMat) :
    gaugeMatrix n U ∈ unitary (Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ) :=
  blockDiagonal_unitary n _ (fun i => edgeProduct_unitary n U hU i.val)

/-- Forward native edge blocks. The adjoint supplies exactly the reverse blocks. -/
def forward (rho : ℝ) (U : ZMod n → QMat) :
    Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ := fun p q =>
  if q.2 = p.2+1 then (-rho/2 : ℂ) * U p.2 p.1 q.1 else 0

/-- Spin-resolved block hopping matrix for edge transports on a cycle. -/
def ringMatrix (rho : ℝ) (U : ZMod n → QMat) :
    Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ :=
  forward n rho U + star (forward n rho U)

omit [NeZero n] in
lemma ringMatrix_hermitian (rho : ℝ) (U : ZMod n → QMat) :
    (ringMatrix n rho U).IsHermitian := by
  change star (ringMatrix n rho U) = ringMatrix n rho U
  simp [ringMatrix, star_add, add_comm]

/-- Assembly of a matrix of two-by-two blocks into its full spin-by-site matrix. -/
def liftBlocks (B : ZMod n → ZMod n → QMat) :
    Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ := fun p q => B p.2 q.2 p.1 q.1

lemma blockDiagonal_mul_lift (P : ZMod n → QMat) (B : ZMod n → ZMod n → QMat) :
    blockDiagonal P * liftBlocks n B = liftBlocks n (fun i j => P i * B i j) := by
  classical
  ext ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply', liftBlocks,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma lift_mul_blockDiagonal (P : ZMod n → QMat) (B : ZMod n → ZMod n → QMat) :
    liftBlocks n B * blockDiagonal P = liftBlocks n (fun i j => B i j * P j) := by
  classical
  ext ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply', liftBlocks,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma gauge_forward (rho : ℝ) (U P : ZMod n → QMat) :
    blockDiagonal P * forward n rho U * star (blockDiagonal P) =
      forward n rho (fun i => P i * U i * star (P (i+1))) := by
  classical
  have hf : forward n rho U = liftBlocks n
      (fun i j => if j=i+1 then (-rho/2 : ℂ) • U i else 0) := by
    ext ⟨u,i⟩ ⟨v,j⟩
    change (if j=i+1 then (-rho/2 : ℂ)*U i u v else 0) =
      (if j=i+1 then (-rho/2 : ℂ) • U i else 0) u v
    split_ifs <;> rfl
  rw [hf, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose,
    blockDiagonal_mul_lift, lift_mul_blockDiagonal]
  ext ⟨u,i⟩ ⟨v,j⟩
  simp only [liftBlocks, forward]
  by_cases h : j=i+1
  · subst j
    simp only [ite_true, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
    rfl
  · simp [h]

lemma gauge_ring (rho : ℝ) (U P : ZMod n → QMat) :
    blockDiagonal P * ringMatrix n rho U * star (blockDiagonal P) =
      ringMatrix n rho (fun i => P i * U i * star (P (i+1))) := by
  rw [ringMatrix, mul_add, add_mul, gauge_forward]
  have hadj := congrArg star (gauge_forward n rho U P)
  simp only [star_mul, star_star] at hadj
  rw [← mul_assoc] at hadj
  rw [hadj]
  rfl

/-- Every interior edge becomes identity; the closing edge retains the ordered product. -/
lemma vertexGauge_edge (hn : 3 ≤ n) (U : ZMod n → QMat)
    (hU : ∀ i, U i ∈ unitary QMat) (i : ZMod n) :
    vertexGauge n U i * U i * star (vertexGauge n U (i+1)) =
      if i.val+1<n then 1 else holonomy n U := by
  unfold vertexGauge
  rw [TwistedRing.val_succ n hn]
  split_ifs with h
  · have hp : edgeProduct n U (i.val+1) = edgeProduct n U i.val * U i := by simp [edgeProduct]
    rw [← hp]
    exact (edgeProduct_unitary n U hU _).2
  · have hi := ZMod.val_lt i
    have hi' : i.val+1=n := by omega
    simp only [edgeProduct, star_one, mul_one]
    unfold holonomy
    calc
      _ = edgeProduct n U (i.val+1) := by simp [edgeProduct]
      _ = edgeProduct n U n := congrArg (edgeProduct n U) hi'

lemma actual_gauge_reduction (hn : 3 ≤ n) (rho : ℝ) (U : ZMod n → QMat)
    (hU : ∀ i, U i ∈ unitary QMat) :
    gaugeMatrix n U * ringMatrix n rho U * star (gaugeMatrix n U) =
      ringMatrix n rho (fun i => if i.val+1<n then 1 else holonomy n U) := by
  unfold gaugeMatrix
  rw [gauge_ring]
  congr 1
  funext i
  exact vertexGauge_edge n hn U hU i

/-- Multiplication by the explicit unitary preserves the standard complex inner product. -/
lemma unitary_preserves_ip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D ∈ unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) :
    star (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [show D.conjTranspose * D = 1 from hD.1, Matrix.vecMul_one]

lemma unitary_intertwines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D A : Matrix ι ι ℂ) (hD : D ∈ unitary (Matrix ι ι ℂ)) (x : ι → ℂ) :
    (D*A*star D) *ᵥ (D *ᵥ x) = D *ᵥ (A *ᵥ x) := by
  simp only [Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [hD.1, mul_one]

/-- Spectrum transfer is proved from the actual matrix action, without assuming a ring spectrum. -/
lemma unitary_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D A : Matrix ι ι ℂ) (hD : D ∈ unitary (Matrix ι ι ℂ)) (lambda : ℂ) :
    lambda ∈ spectrum ℂ (D*A*star D).mulVecLin ↔
      lambda ∈ spectrum ℂ A.mulVecLin := by
  let e := Matrix.UnitaryGroup.toLinearEquiv (⟨D,hD⟩ : Matrix.unitaryGroup ι ℂ)
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm v)
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      apply e.injective
      change D *ᵥ (A *ᵥ e.symm v) = e (lambda • e.symm v)
      rw [← unitary_intertwines D A hD, show D *ᵥ e.symm v = v from e.apply_symm_apply v,
        (show (D*A*star D) *ᵥ v = lambda • v from hv.apply_eq_smul), map_smul, e.apply_symm_apply]
    · intro he
      apply hv.2
      exact e.symm.injective (by simpa using he)
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e v)
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      change (D*A*star D) *ᵥ (D *ᵥ v) = lambda • e v
      rw [unitary_intertwines D A hD, (show A *ᵥ v = lambda • v from hv.apply_eq_smul)]
      exact e.map_smul lambda v
    · intro he
      apply hv.2
      exact e.injective (by simpa using he)

lemma actual_reduction_spectrum (hn : 3 ≤ n) (rho : ℝ) (U : ZMod n → QMat)
    (hU : ∀ i, U i ∈ unitary QMat) (lambda : ℂ) :
    lambda ∈ spectrum ℂ
      (ringMatrix n rho (fun i => if i.val+1<n then 1 else holonomy n U)).mulVecLin ↔
      lambda ∈ spectrum ℂ (ringMatrix n rho U).mulVecLin := by
  rw [← actual_gauge_reduction n hn rho U hU]
  exact unitary_spectrum _ _ (gaugeMatrix_unitary n U hU) lambda

end AbphLean.GRR01.HolonomyReduction


noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix Complex
namespace AbphLean.GRR01.HolonomyReduction
open GRR01.Kramers (qMatrix)

lemma qMatrix_unitary (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    qMatrix a b ∈ unitary QMat := by
  have hc : conj a*a+conj b*b = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_add, h]
    rfl
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (qMatrix a b).conjTranspose * qMatrix a b = 1
  rw [GRR01.Kramers.qMatrix_adjoint, qMatrix_mul]
  have h1 : conj a*a-(-b)*conj b = 1 := by
    calc _ = conj a*a+conj b*b := by ring
         _ = 1 := hc
  have h2 : conj a*b+(-b)*conj a = 0 := by ring
  rw [h1,h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMatrix]

lemma unitary_eigenvalue_norm {W : QMat} (hW : W ∈ unitary QMat)
    {lambda : ℂ} {x : Fin 2 → ℂ} (hx : x ≠ 0) (he : W *ᵥ x = lambda • x) :
    ‖lambda‖ = 1 := by
  have hip := unitary_preserves_ip W hW x x
  rw [he, star_smul, smul_dotProduct, dotProduct_smul] at hip
  have hn : star x ⬝ᵥ x ≠ 0 := dotProduct_star_self_eq_zero.not.mpr hx
  have hc : star lambda*lambda = 1 := by
    apply mul_right_cancel₀ hn
    simpa [smul_eq_mul, mul_assoc] using hip
  have hs : Complex.normSq lambda = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    exact hc
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg lambda]

lemma normalized_eigenvector {W : QMat} {lambda : ℂ}
    {y : Fin 2 → ℂ} (hy : y ≠ 0) (he : W *ᵥ y = lambda • y) :
    ∃ x : Fin 2 → ℂ, W *ᵥ x = lambda • x ∧
      Complex.normSq (x 0) + Complex.normSq (x 1) = 1 := by
  let t := Complex.normSq (y 0)+Complex.normSq (y 1)
  have ht : 0 < t := by
    have ht0 : 0 ≤ t := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have htn : t ≠ 0 := by
      intro h
      have h0 : y 0 = 0 := Complex.normSq_eq_zero.mp (by
        dsimp [t] at h
        nlinarith [Complex.normSq_nonneg (y 0), Complex.normSq_nonneg (y 1)])
      have h1 : y 1 = 0 := Complex.normSq_eq_zero.mp (by
        dsimp [t] at h
        nlinarith [Complex.normSq_nonneg (y 0), Complex.normSq_nonneg (y 1)])
      apply hy
      ext i
      fin_cases i <;> assumption
    exact lt_of_le_of_ne ht0 htn.symm
  let r := Real.sqrt t
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hr2 : r*r=t := Real.mul_self_sqrt ht.le
  let x : Fin 2 → ℂ := (r⁻¹ : ℂ) • y
  refine ⟨x, ?_, ?_⟩
  · simp only [x, Matrix.mulVec_smul, he]
    exact smul_comm _ _ _
  · simp only [x, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
      map_inv₀, Complex.normSq_ofReal, ← mul_add]
    dsimp [t] at hr2 ⊢
    rw [← hr2]
    exact inv_mul_cancel₀ (mul_ne_zero hr hr)

/-- A quaternionic eigenvector and its explicit antiunitary mate diagonalize the actual matrix. -/
lemma quaternion_eigenbasis {a b lambda : ℂ} {x : Fin 2 → ℂ}
    (he : qMatrix a b *ᵥ x = lambda • x) :
    qMatrix a b * qMatrix (x 0) (-conj (x 1)) =
      qMatrix (x 0) (-conj (x 1)) * Matrix.diagonal ![lambda,conj lambda] := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [mulVec, dotProduct, qMatrix, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, Pi.smul_apply,
      smul_eq_mul, neg_mul] at h0 h1
  have hc0 := congrArg conj h0
  have hc1 := congrArg conj h1
  simp only [map_add, map_mul, map_neg, conj_conj] at hc0 hc1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  · linear_combination h0
  · linear_combination -hc1
  · linear_combination h1
  · linear_combination hc0

lemma quaternionic_unitary_diagonalizes_signed (W : QMat) (hW : W ∈ unitary QMat)
    (hQ : Quaternionic W) :
    ∃ C : QMat, C ∈ unitary QMat ∧ ∃ theta : ℝ, -Real.pi < theta ∧ theta ≤ Real.pi ∧
      C*W*star C = Matrix.diagonal ![TwistedRing.phase theta,TwistedRing.phase (-theta)] := by
  obtain ⟨lambda,hlambda⟩ := Module.End.exists_eigenvalue W.mulVecLin
  obtain ⟨y,hy⟩ := hlambda.exists_hasEigenvector
  have he : W *ᵥ y = lambda • y := hy.apply_eq_smul
  have hn := unitary_eigenvalue_norm hW hy.2 he
  obtain ⟨theta,htbound,htheta⟩ := Complex.norm_eq_one_iff'.mp hn
  obtain ⟨x,hx,hxn⟩ := normalized_eigenvector hy.2 he
  obtain ⟨a,b,rfl⟩ := hQ
  let B := qMatrix (x 0) (-conj (x 1))
  have hB : B ∈ unitary QMat := qMatrix_unitary _ _ (by simpa [B] using hxn)
  refine ⟨star B, Unitary.star_mem hB, theta, htbound.1, htbound.2, ?_⟩
  simp only [star_star]
  calc
    star B * qMatrix a b * B = star B * (qMatrix a b * B) := Matrix.mul_assoc _ _ _
    _ = star B * (B * Matrix.diagonal ![lambda,conj lambda]) := by rw [quaternion_eigenbasis hx]
    _ = Matrix.diagonal ![lambda,conj lambda] := by rw [← Matrix.mul_assoc, hB.1, one_mul]
    _ = _ := by
      rw [← htheta]
      rw [TwistedRing.phase_neg]
      rfl

lemma quaternion_swap_diagonal (z w : ℂ) :
    qMatrix 0 1 * Matrix.diagonal ![z,w] * star (qMatrix 0 1) =
      Matrix.diagonal ![w,z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  all_goals rfl

/-- The effective holonomy phase lies in the source's closed interval [0,pi]. -/
lemma quaternionic_unitary_diagonalizes (W : QMat) (hW : W ∈ unitary QMat)
    (hQ : Quaternionic W) :
    ∃ C : QMat, C ∈ unitary QMat ∧ ∃ theta : ℝ, 0 ≤ theta ∧ theta ≤ Real.pi ∧
      C*W*star C = Matrix.diagonal ![TwistedRing.phase theta,TwistedRing.phase (-theta)] := by
  obtain ⟨C,hC,theta,htlo,hthi,hdiag⟩ := quaternionic_unitary_diagonalizes_signed W hW hQ
  by_cases ht : 0 ≤ theta
  · exact ⟨C,hC,theta,ht,hthi,hdiag⟩
  · let S := qMatrix 0 1
    have hS : S ∈ unitary QMat := qMatrix_unitary _ _ (by simp)
    refine ⟨S*C,(unitary QMat).mul_mem hS hC,-theta,by linarith,by linarith,?_⟩
    calc
      (S*C)*W*star (S*C) = S*(C*W*star C)*star S := by simp only [star_mul, Matrix.mul_assoc]
      _ = S*(Matrix.diagonal ![TwistedRing.phase theta,
          TwistedRing.phase (-theta)])*star S := by rw [hdiag]
      _ = Matrix.diagonal ![TwistedRing.phase (-theta),TwistedRing.phase theta] :=
          quaternion_swap_diagonal _ _
      _ = _ := by simp

end AbphLean.GRR01.HolonomyReduction


noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace AbphLean.GRR01.HolonomyReduction
open GRR01.Kramers (qMatrix)

variable (n : ℕ) [NeZero n]

/-- Edge data with identity transport everywhere except the closing edge. -/
def closingEdges (W : QMat) (i : ZMod n) : QMat := if i.val+1<n then 1 else W

/-- Forward scalar shift with its specified twist and amplitude. -/
def scalarForward (rho theta : ℝ) : Matrix (ZMod n) (ZMod n) ℂ := fun i j =>
  if j=i+1 then (-rho/2 : ℂ) * (if i.val+1<n then 1 else TwistedRing.phase theta) else 0

lemma scalar_twisted_edges (hn : 3 ≤ n) (rho theta : ℝ) :
    scalarForward n rho theta + star (scalarForward n rho theta) =
      TwistedRing.twistedCycle n rho theta := by
  classical
  ext i j
  by_cases hf : j=i+1
  · subst j
    have hb : i ≠ (i+1)+1 := by
      intro h
      apply TwistedRing.neighbors_distinct n hn i
      calc i+1 = (i+1)+1-1 := by ring
           _ = i-1 := by rw [← h]
    simp only [Matrix.add_apply, scalarForward, ite_true, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, ite_eq_right hb, star_zero, add_zero]
    rw [TwistedRing.twistedCycle_forward_edge n hn]
    split_ifs <;> simp
  · by_cases hb : i=j+1
    · have hij : i+1 ≠ j := by
        intro h
        apply TwistedRing.neighbors_distinct n hn j
        calc j+1 = i := hb.symm
             _ = j-1 := by rw [← h]; ring
      have hstar := (TwistedRing.twistedCycle_hermitian n rho theta).apply i j
      rw [← hstar]
      simp only [Matrix.add_apply, scalarForward, ite_eq_right hf, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, ite_eq_left hb, zero_add]
      rw [hb, TwistedRing.twistedCycle_forward_edge n hn]
      split_ifs <;> simp
    · have hback : j ≠ i-1 := by
        intro h
        apply hb
        rw [h]
        ring
      simp only [Matrix.add_apply, scalarForward, ite_eq_right hf, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, ite_eq_right hb, star_zero, add_zero]
      exact (TwistedRing.twistedCycle_nonedge n rho theta i j hf hback).symm

/-- The coordinate permutation groups the first and second native components
into scalar branches. -/
def sectorEquiv : (Fin 2 × ZMod n) ≃ (ZMod n ⊕ ZMod n) where
  toFun p := if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  invFun p := Sum.elim (fun i => (0,i)) (fun i => (1,i)) p
  left_inv p := by rcases p with ⟨u,i⟩; fin_cases u <;> simp
  right_inv p := by cases p <;> simp

omit [NeZero n] in
lemma closingEdges_diagonal (d : Fin 2 → ℂ) (i : ZMod n) (u v : Fin 2) :
    closingEdges n (Matrix.diagonal d) i u v =
      if u=v then if i.val+1<n then 1 else d u else 0 := by
  classical
  unfold closingEdges
  split_ifs <;> simp_all [Matrix.diagonal, Matrix.one_apply]

lemma paired_interleaved (hn : 3 ≤ n) (rho theta : ℝ) :
    ringMatrix n rho (closingEdges n (Matrix.diagonal ![TwistedRing.phase theta,
        TwistedRing.phase (-theta)])) =
      (TwistedRing.pairedMatrix n rho theta).submatrix (sectorEquiv n) (sectorEquiv n) := by
  classical
  have hp := scalar_twisted_edges n hn rho theta
  have hm := scalar_twisted_edges n hn rho (-theta)
  ext ⟨u,i⟩ ⟨v,j⟩
  fin_cases u <;> fin_cases v
  · have h := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M i j) hp
    simpa [ringMatrix, forward, closingEdges_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, sectorEquiv, TwistedRing.pairedMatrix,
      Matrix.fromBlocks, scalarForward] using h
  · simp [ringMatrix, forward, closingEdges_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, sectorEquiv, TwistedRing.pairedMatrix,
      Matrix.fromBlocks]
  · simp [ringMatrix, forward, closingEdges_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, sectorEquiv, TwistedRing.pairedMatrix,
      Matrix.fromBlocks]
  · have h := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℂ => M i j) hm
    simpa [ringMatrix, forward, closingEdges_diagonal, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, sectorEquiv, TwistedRing.pairedMatrix,
      Matrix.fromBlocks, scalarForward] using h

lemma constant_gauge_closing (rho : ℝ) (W C : QMat) (hC : C ∈ unitary QMat) :
    blockDiagonal (fun _ : ZMod n => C) * ringMatrix n rho (closingEdges n W) *
      star (blockDiagonal (fun _ : ZMod n => C)) =
        ringMatrix n rho (closingEdges n (C*W*star C)) := by
  rw [gauge_ring]
  congr 1
  funext i
  unfold closingEdges
  split_ifs <;> simp [hC.2]

lemma paired_reduction_of_diagonalizer (hn : 3 ≤ n) (rho theta : ℝ)
    (U : ZMod n → QMat) (hU : ∀ i, U i ∈ unitary QMat)
    (C : QMat) (hC : C ∈ unitary QMat)
    (hdiag : C * holonomy n U * star C =
      Matrix.diagonal ![TwistedRing.phase theta, TwistedRing.phase (-theta)]) :
    ∃ D : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ,
      D ∈ unitary (Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ) ∧
      D*ringMatrix n rho U*star D =
        (TwistedRing.pairedMatrix n rho theta).submatrix (sectorEquiv n) (sectorEquiv n) := by
  let V := blockDiagonal (fun _ : ZMod n => C)
  let G := gaugeMatrix n U
  have hV : V ∈ unitary (Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℂ) :=
    blockDiagonal_unitary n _ (fun _ => hC)
  have hG := gaugeMatrix_unitary n U hU
  refine ⟨V*G,(unitary _).mul_mem hV hG,?_⟩
  calc
    (V*G)*ringMatrix n rho U*star (V*G) = V*(G*ringMatrix n rho U*star G)*star V := by
      simp only [star_mul,Matrix.mul_assoc]
    _ = V*ringMatrix n rho (closingEdges n (holonomy n U))*star V := by
      rw [actual_gauge_reduction n hn rho U hU]
      rfl
    _ = ringMatrix n rho (closingEdges n (C*holonomy n U*star C)) :=
      constant_gauge_closing n rho (holonomy n U) C hC
    _ = _ := by rw [hdiag,paired_interleaved n hn]

end AbphLean.GRR01.HolonomyReduction

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate
namespace AbphLean.GRR01.HolonomyReduction
variable (n : ℕ)
lemma holonomy_trace_of_diagonalizer (U : ZMod n → QMat) (C : QMat) (phi : ℝ)
    (hC : C ∈ unitary QMat)
    (hdiag : C * holonomy n U * star C =
      Matrix.diagonal ![TwistedRing.phase phi, TwistedRing.phase (-phi)]) :
    Matrix.trace (holonomy n U) = (2*Real.cos phi : ℂ) := by
  have htrace := congrArg Matrix.trace hdiag
  rw [Matrix.trace_mul_cycle, hC.1, one_mul] at htrace
  simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    TwistedRing.phase_neg] at htrace
  rw [TwistedRing.phase_add_star] at htrace
  exact htrace


lemma matrixLin_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : spectrum ℂ A.mulVecLin = spectrum ℂ A := by
  exact AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' :
    Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)) A

lemma reindex_spectrum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    spectrum ℂ (A.submatrix e e).mulVecLin = spectrum ℂ A.mulVecLin := by
  classical
  rw [matrixLin_spectrum, matrixLin_spectrum]
  exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) A


end AbphLean.GRR01.HolonomyReduction

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace C110.SingleStrength

open AbphLean.GRR01
open AbphLean.GRR01.HolonomyReduction
open Polynomial.Chebyshev

/-- Forward controller occurrence i+1, with actual wraparound. -/
def cyclicNext (n : ℕ) : Equiv.Perm (ZMod n) where
  toFun i := i+1
  invFun i := i-1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

@[simp] theorem cyclicNext_apply (n : ℕ) (i : ZMod n) : cyclicNext n i = i+1 := rfl

/-- SU(2) in the source's actual spin basis is the compatible quaternionic form.
    Both conditions refer to the exact normalized physical edge block. -/
theorem quaternionic_of_special_unitary (A : QMat) (hA : Aᴴ * A = 1) (hdet : A.det = 1) :
    Quaternionic A := by
  have hj : A.adjugate = Aᴴ := by
    calc
      _ = Aᴴ * (A * A.adjugate) := by rw [← Matrix.mul_assoc, hA, one_mul]
      _ = _ := by rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
  rw [Matrix.adjugate_fin_two] at hj
  have h0 : A 1 1 = conj (A 0 0) := by
    exact congrFun (congrFun hj 0) 0
  have h1 : -A 0 1 = conj (A 1 0) := by
    exact congrFun (congrFun hj 0) 1
  have h2 : A 1 0 = -conj (A 0 1) := by
    simpa only [map_neg, conj_conj] using (congrArg conj h1).symm
  refine ⟨A 0 0, A 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GRR01.Kramers.qMatrix,h0,h2]

/-- The ring from the verified physical calibration, not an unbound model,
    has the exact ordered native edge matrix. -/
theorem exactRing_ordered_native (n : ℕ) [NeZero n] (ρ : ℝ) (U : ZMod n → QMat) :
    exactRing (cyclicNext n) ρ U = ringMatrix n ρ U := by
  have hF : forwardBlocks (cyclicNext n) (fun i => (-(ρ/2)) • U i) = forward n ρ U := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [forwardBlocks_entries]
    by_cases h : j = i+1
    · simp [h, forward, Complex.real_smul, neg_div, neg_mul]
    · simp [h, forward]
  rw [exactRing, hF, ringMatrix]
  rfl

/-- Zero mode is a global least real energy, also at phi = pi where the
    least scalar mode need not be unique. No isolated-doublet premise. -/
theorem phase_closed_arc_minimum (n : ℕ) [NeZero n] (hn : 3 ≤ n) (ρ phi : ℝ)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ phi) (hπ : phi ≤ Real.pi) (k : ZMod n) :
    -ρ*Real.cos (phi/n) ≤ TwistedRing.energy n ρ phi k := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk : (k.val : ℝ)+1 ≤ n := by exact_mod_cast (ZMod.val_lt k)
  have hpi := Real.pi_pos
  have hpa : 0 ≤ phi/(n : ℝ) := div_nonneg hp hnpos.le
  have hbound : phi/(n : ℝ) ≤ Real.pi :=
    (div_le_iff₀ hnpos).mpr (hπ.trans (by nlinarith [mul_le_mul_of_nonneg_right hn1 hpi.le]))
  have hleft : phi/(n : ℝ) ≤ (phi+2*Real.pi*k.val)/(n : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hpi.le (Nat.cast_nonneg k.val : (0:ℝ)
        ≤ k.val)]) hnpos.le
  have hright : (phi+2*Real.pi*k.val)/(n : ℝ) ≤ 2*Real.pi-phi/(n : ℝ) := by
    apply (div_le_iff₀ hnpos).mpr
    have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*Real.pi by positivity)
    have he : (2*Real.pi-phi/(n : ℝ))*(n : ℝ) = 2*Real.pi*n-phi := by
      field_simp
    rw [he]
    linarith
  exact mul_le_mul_of_nonpos_left
    (TwistedRing.cosine_le_on_arc hpa hbound hleft hright) (neg_nonpos.mpr hρ)

private theorem native_ordered_spectrum (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (ρ : ℝ) (U : ZMod n → QMat) (hU : ∀ i, U i ∈ unitary QMat)
    (hQ : ∀ i, Quaternionic (U i)) :
    ∃ phi : ℝ, 0 ≤ phi ∧ phi ≤ Real.pi ∧
      Matrix.trace (holonomy n U) = (2*Real.cos phi : ℂ) ∧
      ∀ lambda : ℂ, lambda ∈ spectrum ℂ (exactRing (cyclicNext n) ρ U).mulVecLin ↔
        ∃ k : ZMod n, lambda = (TwistedRing.energy n ρ phi k : ℂ) := by
  obtain ⟨C,hC,phi,hlo,hhi,hdiag⟩ := quaternionic_unitary_diagonalizes
    (holonomy n U) (edgeProduct_unitary n U hU n) (edgeProduct_quaternionic n U hQ n)
  obtain ⟨D,hD,hD_eq⟩ := paired_reduction_of_diagonalizer n hn ρ phi U hU C hC hdiag
  refine ⟨phi,hlo,hhi,holonomy_trace_of_diagonalizer n U C phi hC hdiag,?_⟩
  intro lambda
  rw [exactRing_ordered_native, ← unitary_spectrum D _ hD, hD_eq, reindex_spectrum,
    TwistedRing.pairedMatrix_spectrum, TwistedRing.paired_spectrum, TwistedRing.operator_spectrum]

/-- The manuscript's ordered finite holonomy is the actual product of all
    forward gains in occurrence order 0,1,…,n−1. -/
def wordHolonomy (n : ℕ) (U : ZMod n → QMat) : QMat := holonomy n U

/-- Real part of the holonomy trace divided by two. -/
def wordTrace (n : ℕ) (U : ZMod n → QMat) : ℝ := (Matrix.trace (wordHolonomy n U)).re/2

/-- Eq. (11) in the verified physical normalized ring, including both phase
    endpoints. Its attained least eigenvalue selects the exact holonomy trace.
    Unitarity and determinant one are the literal SU(2) premises. -/
theorem exact_ordered_ring_minimum_to_trace (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (ρ : ℝ) (hρ : 0 < ρ) (U : ZMod n → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hdet : ∀ i, (U i).det = 1) :
    let μ := minimum (exactRing (cyclicNext n) ρ U) (exactRing_hermitian _ _ _)
    ∃ phi : ℝ, 0 ≤ phi ∧ phi ≤ Real.pi ∧
      Matrix.trace (wordHolonomy n U) = (2*Real.cos phi : ℂ) ∧
      μ = -ρ*Real.cos (phi/n) ∧
      -μ/ρ ∈ Set.Icc (-1 : ℝ) 1 ∧
      (T ℝ (n : ℤ)).eval (-μ/ρ) = wordTrace n U := by
  let A := exactRing (cyclicNext n) ρ U
  let μ := minimum A (exactRing_hermitian _ _ _)
  change ∃ phi : ℝ, 0 ≤ phi ∧ phi ≤ Real.pi ∧
    Matrix.trace (wordHolonomy n U) = (2*Real.cos phi : ℂ) ∧
    μ = -ρ*Real.cos (phi/n) ∧ -μ/ρ ∈ Set.Icc (-1 : ℝ) 1 ∧
      (T ℝ (n : ℤ)).eval (-μ/ρ) = wordTrace n U
  have hUnit : ∀ i, U i ∈ unitary QMat :=
    fun i => Matrix.mem_unitaryGroup_iff'.mpr (hU i)
  obtain ⟨phi,hlo,hhi,hTrace,hSpec⟩ := native_ordered_spectrum n hn ρ U hUnit
    (fun i => quaternionic_of_special_unitary _ (hU i) (hdet i))
  have hG : IsGround A μ := minimum_spec _ _
  obtain ⟨v,hv,hvE⟩ := minimum_has_eigenvector A μ hG
  have hEV : Module.End.HasEigenvalue A.mulVecLin (μ : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    change A *ᵥ v = (μ : ℂ) • v
    exact hvE
  have hmem : (μ : ℂ) ∈ spectrum ℂ A.mulVecLin :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp hEV
  obtain ⟨k,hk⟩ := (hSpec (μ : ℂ)).mp hmem
  have hkreal : μ = TwistedRing.energy n ρ phi k := Complex.ofReal_injective hk
  have h0 : ((-ρ*Real.cos (phi/n) : ℝ) : ℂ) ∈ spectrum ℂ A.mulVecLin :=
    (hSpec _).mpr ⟨0, by rw [TwistedRing.energy_zero]⟩
  obtain ⟨w,hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h0).exists_hasEigenvector
  have hwE : A *ᵥ w = (-ρ*Real.cos (phi/n)) • w := by
    have he : A *ᵥ w = ((-ρ*Real.cos (phi/n) : ℝ) : ℂ) • w := hw.apply_eq_smul
    exact he
  have hμup : μ ≤ -ρ*Real.cos (phi/n) := psd_shift_lower_eigenvalue A μ _ hG.1 hw.2 hwE
  have hμlo : -ρ*Real.cos (phi/n) ≤ μ := by
    rw [hkreal]
    exact phase_closed_arc_minimum n hn ρ phi hρ.le hlo hhi k
  have hμ := le_antisymm hμup hμlo
  have hratio : -μ/ρ = Real.cos (phi/n) := by
    rw [hμ]
    field_simp
  refine ⟨phi,hlo,hhi,hTrace,hμ,?_,?_⟩
  · rw [hratio]
    exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  · rw [hratio, T_real_cos]
    have hf : (n : ℝ) * (phi/(n : ℝ)) = phi := by
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
    simp only [Int.cast_natCast]
    rw [hf]
    have ht : Matrix.trace (wordHolonomy n U) = ((2*Real.cos phi : ℝ) : ℂ) := by
      simpa only [wordHolonomy, Complex.ofReal_mul, Complex.ofReal_ofNat] using hTrace
    unfold wordTrace
    rw [ht, Complex.ofReal_re]
    ring

end C110.SingleStrength
noncomputable section
namespace AbphLean.GRR01
open Polynomial.Chebyshev

lemma abs_sin_nat_mul_le (n : ℕ) (theta : ℝ) :
    |Real.sin ((n : ℝ)*theta)| ≤ (n : ℝ)*|Real.sin theta| := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      |Real.sin (((n+1 : ℕ) : ℝ)*theta)|
          = |Real.sin ((n : ℝ)*theta+theta)| := by congr 2; push_cast; ring
      _ ≤ |Real.sin ((n : ℝ)*theta)|+|Real.sin theta| := Real.abs_sin_add_le _ _
      _ ≤ (n : ℝ)*|Real.sin theta|+|Real.sin theta| := add_le_add ih (le_refl _)
      _ = ((n+1 : ℕ) : ℝ)*|Real.sin theta| := by push_cast; ring

lemma chebyshev_U_abs_le (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(U ℝ (n : ℤ)).eval x| ≤ (n : ℝ)+1 := by
  by_cases hleft : x = -1
  · subst x
    rw [U_eval_neg_one, abs_mul]
    have hsign : |((n : ℤ).negOnePow : ℝ)| = 1 := by
      exact_mod_cast Int.abs_negOnePow (n : ℤ)
    rw [hsign, one_mul]
    norm_cast
  by_cases hright : x = 1
  · subst x
    rw [U_eval_one]
    norm_cast
  have hsin : 0 < Real.sin (Real.arccos x) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (lt_of_le_of_ne hx.2 hright))
      (Real.arccos_lt_pi.mpr (lt_of_le_of_ne hx.1 (Ne.symm hleft)))
  have htrig := U_real_cos (Real.arccos x) (n : ℤ)
  rw [Real.cos_arccos hx.1 hx.2] at htrig
  simp only [Int.cast_natCast] at htrig
  have hbound := abs_sin_nat_mul_le (n+1) (Real.arccos x)
  have htrig' : |(U ℝ (n : ℤ)).eval x| * Real.sin (Real.arccos x) =
      |Real.sin (((n+1 : ℕ) : ℝ)*Real.arccos x)| := by
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← htrig, abs_mul, abs_of_pos hsin]
  rw [← htrig', abs_of_pos hsin] at hbound
  exact (mul_le_mul_iff_left₀ hsin).mp (by simpa using hbound)

lemma chebyshev_T_derivative_abs_le (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ (n : ℤ)).derivative.eval x| ≤ (n : ℝ)^2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [T_derivative_eq_U]
    have hindex : (((n+1 : ℕ) : ℤ)-1) = (n : ℤ) := by omega
    rw [hindex, Polynomial.eval_mul]
    have hcoeff : Polynomial.eval x ((((n+1 : ℕ) : ℤ)) : Polynomial ℝ) = ((n+1 : ℕ) : ℝ) := by simp
    rw [hcoeff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ))]
    have hU := chebyshev_U_abs_le n x hx
    have hmul := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ))
    convert hmul using 1
    push_cast
    ring

lemma chebyshev_T_lipschitz (n : ℕ) (x y : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ (n : ℤ)).eval y-(T ℝ (n : ℤ)).eval x| ≤ (n : ℝ)^2*|y-x| := by
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (T ℝ (n : ℤ)).differentiableAt)
    (fun z hz => by rw [Polynomial.deriv,
        Real.norm_eq_abs]; exact chebyshev_T_derivative_abs_le n z hz)
    hx hy
  simpa only [Real.norm_eq_abs] using h


/-- Projection to the literal trusted Chebyshev interval. -/
def clipUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clipUnit_mem (x : ℝ) : clipUnit x ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clipUnit_nonexpansive_relative (x y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |clipUnit x-y| ≤ |x-y| := by
  obtain ⟨hylo,hyhi⟩ := hy
  by_cases hlo : x ≤ -1
  · have hmin : min 1 x = x := min_eq_right (by linarith)
    rw [clipUnit, hmin, max_eq_left hlo]
    rw [abs_of_nonpos (by linarith : -1-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  by_cases hhi : 1 ≤ x
  · rw [clipUnit, min_eq_left hhi, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · have heq : clipUnit x = x := by
      rw [clipUnit, min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [heq]


end AbphLean.GRR01

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace C110.SingleStrength

open AbphLean.GRR01
open AbphLean.GRR01.HolonomyReduction (QMat)
open Polynomial.Chebyshev

/-- Eq. (12), at one common positive strength and with 2κ=ρ.
    Only the actual noisy scalar, strength and trusted radius floor are used. -/
def oneRingTrace (n : ℕ) (ρ h y : ℝ) : ℝ :=
  (T ℝ (n : ℤ)).eval (clipUnit (-y/(ρ*h)))

/-- Eq. (13) before using the width-six cap. Applies to the actual ordered
    finite product, via exact Hermitian ground energies and Chebyshev clipping. -/
theorem one_ring_trace_error (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (ρ h y u : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (U : ZMod n → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1) (hdet : ∀ i, (U i).det = 1)
    (hy : |y / h - minimum (exactRing (cyclicNext n) ρ U)
      (exactRing_hermitian _ _ _)| ≤ 2 * u) :
    |oneRingTrace n ρ h y - wordTrace n U| ≤ (n : ℝ)^2 * u/(ρ/2) := by
  let μ := minimum (exactRing (cyclicNext n) ρ U) (exactRing_hermitian _ _ _)
  obtain ⟨phi,hphi,hπ,hTrace,hμ,hX,hT⟩ := exact_ordered_ring_minimum_to_trace n hn ρ hρ U hU hdet
  change -μ/ρ ∈ Set.Icc (-1 : ℝ) 1 at hX
  change (T ℝ (n : ℤ)).eval (-μ/ρ) = wordTrace n U at hT
  change |y/h-μ| ≤ 2*u at hy
  have he : -y/(ρ*h)-(-μ/ρ) = -(y/h-μ)/ρ := by
    field_simp; ring
  have hread : |-y/(ρ*h)-(-μ/ρ)| ≤ 2*u/ρ := by
    rw [he, abs_div, abs_neg, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right hy hρ.le
  have hclip := (clipUnit_nonexpansive_relative (-y/(ρ*h)) (-μ/ρ) hX).trans hread
  have hLip := chebyshev_T_lipschitz n (-μ/ρ) (clipUnit (-y/(ρ*h))) hX (clipUnit_mem _)
  unfold oneRingTrace
  rw [← hT]
  apply hLip.trans
  calc
    _ ≤ (n : ℝ)^2 * (2*u/ρ) := mul_le_mul_of_nonneg_left hclip (by positivity)
    _ = _ := by ring

/-- Literal (9), (12), (13) with one real norm-at-most-one ring controller
    and a single imperfect physical ring minimum; the controller's radii
    come from width-two physical readings. No exact holonomy supplied. -/
theorem measured_pairs_and_ring_to_actual_trace
    {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (hwidth : n ≤ 6)
    (H : ZMod n → Matrix p p ℂ) (Q : ZMod n → Matrix p Spin ℂ)
    (U : ZMod n → QMat) (r yp : ZMod n → ℝ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hH : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hdet : ∀ i, (U i).det = 1)
    (hov : ∀ i, (Q i)ᴴ * Q (i + 1) = r i • U i)
    (ρ Δ h η β y : ℝ) (hρ : 0 < ρ) (hΔ : 0 < Δ) (hh : 0 < h) (hsmall : h ≤ Δ / 4)
    (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef)
    (hr : ∀ i, ρ ≤ r i ∧ r i ≤ 1)
    (hyp : ∀ i, |yp i - minimum (physicalOperator (H ∘ edgeRoute (cyclicNext n) i) pairController h)
      (physicalOperator_hermitian _ _ _ (fun a => hHherm (edgeRoute (cyclicNext n) i a))
        pairController_symmetric)| ≤ η + h * β)
    (hy : let rhat i := decodedRadius ρ h (yp i)
      |y - minimum (physicalOperator H (ringController (cyclicNext n) ρ rhat) h)
        (physicalOperator_hermitian _ _ _ hHherm (ringController_symmetric _ ρ
            rhat))| ≤ η + h * β) :
    let rhat i := decodedRadius ρ h (yp i)
    ‖ringController (cyclicNext n) ρ rhat‖ ≤ 1 ∧
      |oneRingTrace n ρ h y - wordTrace n U| ≤ 72 * errorBudget h Δ η β / ρ := by
  have hUU i : U i*(U i)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff'.mpr (hU i)).2
  have hR := measured_pairs_to_single_strength_ring (cyclicNext n) H Q U r yp
    hHherm hQ hH hU hUU hov ρ Δ h η β y hρ hΔ hh hsmall hη hβ hgap hr hyp hy
  refine ⟨hR.1,(one_ring_trace_error n hn ρ h y (errorBudget h Δ η β) hρ hh U
      hU hdet hR.2).trans ?_⟩
  have h36 : (n : ℝ)^2 ≤ 36 := by
    have hnle : (n : ℝ) ≤ 6 := by exact_mod_cast hwidth
    nlinarith [sq_nonneg (6-(n : ℝ)), mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      (sub_nonneg.mpr hnle)]
  have hu : 0 ≤ errorBudget h Δ η β := by unfold errorBudget; positivity
  have hm := mul_le_mul_of_nonneg_right h36 hu
  have hdiv := div_le_div_of_nonneg_right hm (show 0 ≤ ρ/2 by positivity)
  calc
    _ ≤ 36 * errorBudget h Δ η β / (ρ/2) := hdiv
    _ = _ := by ring

end C110.SingleStrength

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace C110.SingleStrength

open AbphLean.GRR01.HolonomyReduction (QMat qMatrix_mul)
open GRR01.Kramers (qMatrix)

/-- Three noncommuting quaternionic choices distinguishing a cyclic reading
order from its reversal. -/
def noncommutingOrderMenu (i : ZMod 3) : QMat :=
  if i = 0 then qMatrix Complex.I 0 else
  if i = 1 then qMatrix 0 1 else qMatrix 0 Complex.I

/-- The length-three binding literally uses its printed multiplication order. -/
theorem wordHolonomy_three (U : ZMod 3 → QMat) :
    wordHolonomy 3 U = U 0 * U 1 * U 2 := by
  simp [wordHolonomy, AbphLean.GRR01.HolonomyReduction.holonomy,
    AbphLean.GRR01.HolonomyReduction.edgeProduct]

/-- A noncommuting normalized ring regression: reversing the literal
    forward product changes −I to I, not just a choice of phase notation.
    This is a ring convention check, not a new physical menu construction. -/
theorem ordered_holonomy_distinguishes_reversal :
    wordHolonomy 3 noncommutingOrderMenu = -1 ∧
      wordHolonomy 3 (fun i => noncommutingOrderMenu (2-i)) = 1 := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hg0 : noncommutingOrderMenu 0 = qMatrix Complex.I 0 := by simp [noncommutingOrderMenu]
  have hg1 : noncommutingOrderMenu 1 = qMatrix 0 1 := by simp [noncommutingOrderMenu, h10]
  have hg2 : noncommutingOrderMenu 2 = qMatrix 0 Complex.I := by simp [noncommutingOrderMenu,
      h20,h21]
  have hr0 : (2 : ZMod 3)-0=2 := by decide
  have hr1 : (2 : ZMod 3)-1=1 := by decide
  have hr2 : (2 : ZMod 3)-2=0 := by decide
  have hp : qMatrix 1 0 = (1 : QMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qMatrix]
  have hm : qMatrix (-1) 0 = (-1 : QMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qMatrix]
  constructor
  · rw [wordHolonomy_three,hg0,hg1,hg2,qMatrix_mul,qMatrix_mul]
    simpa [Complex.I_mul_I] using hm
  · rw [wordHolonomy_three]
    change noncommutingOrderMenu (2-0) * noncommutingOrderMenu (2-1) *
      noncommutingOrderMenu (2-2) = 1
    rw [hr0,hr1,hr2,hg0,hg1,hg2,qMatrix_mul,qMatrix_mul]
    simpa [Complex.I_mul_I] using hp

end C110.SingleStrength

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace C110.SingleStrength

section LabelIndex

/-- An ordered pair of distinct entries with the smaller entry first. -/
abbrev UpperPair (α : Type*) [LT α] := {x : α × α // x.1 < x.2}

/-- Canonical increasing ordering of two unequal labels. -/
def sortedPair {α : Type*} [LinearOrder α] (a b : α) (h : a ≠ b) : UpperPair α :=
  ⟨(min a b,max a b),min_lt_max.mpr h⟩

theorem sortedPair_reverse {α : Type*} [LinearOrder α] (a b : α) (h : a ≠ b) :
    sortedPair b a h.symm = sortedPair a b h := by
  apply Subtype.ext
  simp [sortedPair,min_comm,max_comm]

theorem upperPair_card (α : Type*) [Fintype α] [LinearOrder α] :
    Fintype.card (UpperPair α) = (Fintype.card α).choose 2 := by
  rw [Fintype.card_subtype]
  exact Fintype.card_product_filter_lt

/-- The paper has m=k+1 labels, anchor 0 and exactly choose(k,2) nonanchor edges. -/
abbrev NonanchorId (k : ℕ) := Fin (k.choose 2)

/-- Enumeration of the increasing pairs that do not contain the anchor. -/
def nonanchorEnum (k : ℕ) : NonanchorId k ≃ UpperPair (Fin k) :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_fin] using upperPair_card (Fin k))).symm

/-- Smaller physical endpoint of the enumerated nonanchor edge. -/
def edgeL {k : ℕ} (i : NonanchorId k) : Fin (k+1) := ((nonanchorEnum k i).1.1).succ
/-- Larger physical endpoint of the enumerated nonanchor edge. -/
def edgeR {k : ℕ} (i : NonanchorId k) : Fin (k+1) := ((nonanchorEnum k i).1.2).succ

theorem edgeL_ne_zero {k : ℕ} (i : NonanchorId k) : edgeL i ≠ 0 := Fin.succ_ne_zero _
theorem edgeR_ne_zero {k : ℕ} (i : NonanchorId k) : edgeR i ≠ 0 := Fin.succ_ne_zero _
theorem edgeL_lt_edgeR {k : ℕ} (i : NonanchorId k) : edgeL i < edgeR i :=
  Fin.succ_lt_succ_iff.mpr (nonanchorEnum k i).2
theorem edgeL_ne_edgeR {k : ℕ} (i : NonanchorId k) : edgeL i ≠ edgeR i := (edgeL_lt_edgeR i).ne

theorem edge_endpoints_injective {k : ℕ} :
    Function.Injective (fun i : NonanchorId k => (edgeL i,edgeR i)) := by
  intro a b h
  apply (nonanchorEnum k).injective
  apply Subtype.ext
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
      (Fin.succ_injective _ (congrArg Prod.snd h))

/-- The triangle catalogue is exhaustive for upper nonanchor pairs. -/
theorem nonanchor_endpoints_complete {k : ℕ} (i j : Fin (k + 1))
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i < j) :
    ∃! e : NonanchorId k, edgeL e = i ∧ edgeR e = j := by
  let a := Fin.pred i hi
  let b := Fin.pred j hj
  have ha : a.succ = i := Fin.succ_pred i hi
  have hb : b.succ = j := Fin.succ_pred j hj
  have hlt : a < b := Fin.succ_lt_succ_iff.mp (by rwa [ha,hb])
  let e := (nonanchorEnum k).symm ⟨(a,b),hlt⟩
  have heL : edgeL e = i := by
    simpa [e,edgeL] using ha
  have heR : edgeR e = j := by
    simpa [e,edgeR] using hb
  refine ⟨e,⟨heL,heR⟩,?_⟩
  intro e' h
  exact edge_endpoints_injective (Prod.ext (h.1.trans heL.symm) (h.2.trans heR.symm))

/-- One base key is one raw energy observation, not one word slot. -/
abbrev BaseQuery (k : ℕ) :=
  UpperPair (Fin (k+1)) ⊕ (NonanchorId k ⊕ UpperPair (NonanchorId k))

/-- Total size of the fixed base catalogue: pair, triangle, and two-edge trace queries. -/
def baseCount (k : ℕ) : ℕ := (k+1).choose 2 + k.choose 2 + (k.choose 2).choose 2

theorem base_query_count (k : ℕ) : Fintype.card (BaseQuery k) = baseCount k := by
  simp [BaseQuery,baseCount,upperPair_card,Nat.add_assoc]

/-- A later orientation choice may add one reading. It adds no edge-radius
    queries. This counts the optional slot, not correctness of its selector. -/
abbrev QueryWithOrientation (k : ℕ) (extra : Fin 2) := BaseQuery k ⊕ Fin extra.val

theorem count_with_optional_orientation (k : ℕ) (extra : Fin 2) :
    Fintype.card (QueryWithOrientation k extra) = baseCount k+extra.val ∧
    Fintype.card (QueryWithOrientation k extra) ≤
      (k+1).choose 2+k.choose 2+(k.choose 2).choose 2+1 := by
  have he : Fintype.card (QueryWithOrientation k extra) = baseCount k+extra.val := by
    rw [Fintype.card_sum,base_query_count,Fintype.card_fin]
  refine ⟨he,?_⟩
  rw [he,baseCount]
  exact Nat.add_le_add_left (by omega : extra.val ≤ 1) _

end LabelIndex

section Words

/-- The same physical label may occupy different cyclic controller slots. -/
def wordOfFin {α : Type*} {n : ℕ} [NeZero n] (w : Fin n → α) : ZMod n → α :=
  fun i => w ⟨i.val,ZMod.val_lt i⟩

/-- Three cyclic slots consisting of the anchor followed by two endpoints. -/
def triangleSlots {α : Type*} (o a b : α) : ZMod 3 → α := wordOfFin ![o,a,b]
/-- Six cyclic slots obtained by joining two anchored triangles at the anchor. -/
def dotSlots {α : Type*} (o a b c d : α) : ZMod 6 → α := wordOfFin ![o,a,b,o,c,d]

/-- Triangle word associated with a particular nonanchor edge. -/
def triWord {k : ℕ} (i : NonanchorId k) : ZMod 3 → Fin (k+1) :=
  triangleSlots 0 (edgeL i) (edgeR i)
/-- Six-slot word associated with two nonanchor edges. -/
def dotWord {k : ℕ} (i j : NonanchorId k) : ZMod 6 → Fin (k+1) :=
  dotSlots 0 (edgeL i) (edgeR i) (edgeL j) (edgeR j)

theorem triangle_slots_cyclic {α : Type*} (o a b : α) (hoa : o ≠ a) (hab : a ≠ b) (hbo : b ≠ o) :
    ∀ i, triangleSlots o a b i ≠ triangleSlots o a b (i+1) := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with (rfl|rfl|rfl)
  · exact hoa
  · exact hab
  · exact hbo

theorem dot_slots_cyclic {α : Type*} (o a b c d : α) (hoa : o ≠ a) (hab : a ≠ b) (hbo : b ≠ o)
    (hoc : o ≠ c) (hcd : c ≠ d) (hdo : d ≠ o) :
    ∀ i, dotSlots o a b c d i ≠ dotSlots o a b c d (i+1) := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact hoa
  · exact hab
  · exact hbo
  · exact hoc
  · exact hcd
  · exact hdo

theorem triWord_legal {k : ℕ} (i : NonanchorId k) : ∀ a, triWord i a ≠ triWord i (a+1) :=
  triangle_slots_cyclic _ _ _ (edgeL_ne_zero i).symm (edgeL_ne_edgeR i) (edgeR_ne_zero i)

theorem dotWord_legal {k : ℕ} (i j : NonanchorId k) : ∀ a, dotWord i j a ≠ dotWord i j (a+1) :=
  dot_slots_cyclic _ _ _ _ _ (edgeL_ne_zero i).symm (edgeL_ne_edgeR i) (edgeR_ne_zero i)
    (edgeL_ne_zero j).symm (edgeL_ne_edgeR j) (edgeR_ne_zero j)

/-- The two appearances of anchor are distinct slots; no claim that
    nonanchor labels of the two edges are disjoint. -/
theorem dotWord_repeats_anchor {k : ℕ} (i j : NonanchorId k) :
    dotWord i j 0 = 0 ∧ dotWord i j 3 = 0 ∧ (0 : ZMod 6) ≠ 3 := by
  exact ⟨rfl,rfl,by decide⟩

theorem triWord_injective {k : ℕ} : Function.Injective (@triWord k) := by
  intro i j h
  apply edge_endpoints_injective
  exact Prod.ext (congrFun h 1) (congrFun h 2)

theorem indexed_dotWord_injective {k : ℕ} :
    Function.Injective (fun z : UpperPair (NonanchorId k) => dotWord z.1.1 z.1.2) := by
  intro i j h
  apply Subtype.ext
  exact Prod.ext (edge_endpoints_injective (Prod.ext (congrFun h 1) (congrFun h 2)))
    (edge_endpoints_injective (Prod.ext (congrFun h 4) (congrFun h 5)))

end Words
end C110.SingleStrength

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder
namespace C110.SingleStrength
open AbphLean.GRR01.HolonomyReduction (QMat reindex_spectrum)

section SharedPhysicalPairs

variable {κ p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]

/-- Route that sends the first pair slot to one label and the other slot to the second label. -/
def sourcePairRoute (i j : κ) (b : Pair) : κ := if b=0 then i else j

/-- The permutation interchanging the two slots of the width-two physical measurement. -/
def swapPair : Pair ≃ Pair := Equiv.swap 0 1

omit [Fintype p] [Nonempty p] in
/-- Reversing a physical width-two pair only permutes the full native
    controller/system coordinates. This is not a comparison of slopes. -/
theorem source_pair_operator_reversal (H : κ → Matrix p p ℂ) (i j : κ) (h : ℝ) :
    physicalOperator (H ∘ sourcePairRoute j i) pairController h =
      (physicalOperator (H ∘ sourcePairRoute i j) pairController h).submatrix
        (Equiv.prodCongr (Equiv.refl p) swapPair) (Equiv.prodCongr (Equiv.refl p) swapPair) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have h01 : (0 : Pair) ≠ 1 := by decide
  have h10 : (1 : Pair) ≠ 0 := h01.symm
  fin_cases b <;> fin_cases d <;>
    simp [physicalOperator, Matrix.blockDiagonal_apply, routedPerturbation, complexController,
        pairController,
      sourcePairRoute, swapPair, h01, h10]

private theorem minimum_le_of_spectral_inclusion
    {d e : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype e] [DecidableEq e] [Nonempty e]
    (A : Matrix d d ℂ) (B : Matrix e e ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsub : spectrum ℂ B.mulVecLin ⊆ spectrum ℂ A.mulVecLin) :
    minimum A hA ≤ minimum B hB := by
  let m := minimum B hB
  obtain ⟨v,hv,hvE⟩ := minimum_has_eigenvector B m (minimum_spec B hB)
  have hBv : Module.End.HasEigenvalue B.mulVecLin (m : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr hvE,hv⟩
  have hm : (m : ℂ) ∈ spectrum ℂ A.mulVecLin :=
    hsub (Module.End.hasEigenvalue_iff_mem_spectrum.mp hBv)
  obtain ⟨w,hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hm).exists_hasEigenvector
  have hwE : A *ᵥ w = m • w := hw.apply_eq_smul
  exact psd_shift_lower_eigenvalue A (minimum A hA) m (minimum_spec A hA).1 hw.2 hwE

/-- Actual minimum of the pair experiment routed to the specified two source labels. -/
def sourcePairMinimum (H : κ → Matrix p p ℂ) (hH : ∀ i, (H i).IsHermitian)
    (i j : κ) (h : ℝ) : ℝ :=
  minimum (physicalOperator (H ∘ sourcePairRoute i j) pairController h)
    (physicalOperator_hermitian _ _ _ (fun b => hH (sourcePairRoute i j b))
        pairController_symmetric)

theorem source_pair_minimum_reversal (H : κ → Matrix p p ℂ)
    (hH : ∀ i, (H i).IsHermitian) (i j : κ) (h : ℝ) :
    sourcePairMinimum H hH j i h = sourcePairMinimum H hH i j h := by
  have he : spectrum ℂ (physicalOperator (H ∘ sourcePairRoute j i) pairController h).mulVecLin =
      spectrum ℂ (physicalOperator (H ∘ sourcePairRoute i j) pairController h).mulVecLin := by
    rw [source_pair_operator_reversal, reindex_spectrum]
  exact le_antisymm (minimum_le_of_spectral_inclusion _ _ _ _ (he.symm ▸ Set.Subset.rfl))
    (minimum_le_of_spectral_inclusion _ _ _ _ (he ▸ Set.Subset.rfl))

end SharedPhysicalPairs

/-- Literal finite-noise inputs for the v0.3 menu on k+1 labels. Diagonal
    gains are set to identity, as is natural for isometric ground frames. -/
structure NativeMenu (k : ℕ) (p : Type*) [Fintype p] [DecidableEq p] where
  /-- Physical Hamiltonian for each label. -/
  H : Fin (k+1) → Matrix p p ℂ
  /-- Two-column matrix of ground-space frame vectors for each label. -/
  Q : Fin (k+1) → Matrix p Spin ℂ
  /-- Unitary two-by-two gain attached to each directed overlap. -/
  U : Fin (k+1) → Fin (k+1) → QMat
  /-- Real overlap radius for a pair of labels. -/
  r : Fin (k+1) → Fin (k+1) → ℝ
  /-- Common promised lower bound on off-diagonal overlap radii. -/
  rho : ℝ
  /-- Lower bound on the spectral gap above each ground doublet. -/
  Δ : ℝ
  /-- Coupling strength used in the acquisition. -/
  h : ℝ
  /-- Absolute scalar measurement-error budget. -/
  η : ℝ
  /-- Strength-proportional component of the scalar error budget. -/
  β : ℝ
  hρ : 0 < rho
  hΔ : 0 < Δ
  hh : 0 < h
  hsmall : h ≤ Δ/4
  hη : 0 ≤ η
  hβ : 0 ≤ β
  hHerm : ∀ i, (H i).IsHermitian
  hQ : ∀ i, (Q i)ᴴ*Q i = 1
  hH : ∀ i, H i*(Q i*(Q i)ᴴ) = 0
  hGap : ∀ i, (H i - Δ • (1-Q i*(Q i)ᴴ)).PosSemidef
  hU : ∀ i j, (U i j)ᴴ*U i j = 1
  hdet : ∀ i j, (U i j).det = 1
  hRev : ∀ i j, U j i = (U i j)ᴴ
  hDiag : ∀ i, U i i = 1
  hr : ∀ i j, i ≠ j → rho ≤ r i j ∧ r i j ≤ 1
  hOverlap : ∀ i j, i ≠ j → (Q i)ᴴ*Q j = r i j • U i j

namespace NativeMenu

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]

/-- Trace-estimation noise budget obtained from the ordinary measurement error and overlap floor. -/
def noiseBudget (S : NativeMenu k p) : ℝ := 72 * errorBudget S.h S.Δ S.η S.β / S.rho

omit [Nonempty p] in
theorem noiseBudget_nonneg (S : NativeMenu k p) : 0 ≤ S.noiseBudget := by
  have hh := S.hh
  have hΔ := S.hΔ
  have hη := S.hη
  have hβ := S.hβ
  have hρ := S.hρ
  unfold noiseBudget errorBudget
  positivity

omit [Nonempty p] in
theorem edgeUnitary (S : NativeMenu k p) (i j : Fin (k + 1)) : S.U i j ∈ unitary QMat :=
  Matrix.mem_unitaryGroup_iff'.mpr (S.hU i j)

/-- One stored physical scalar reading per distinct unordered pair only. -/
structure SharedRadii (S : NativeMenu k p) where
  /-- Recorded raw pair reading for each increasing pair of distinct labels. -/
  y : UpperPair (Fin (k+1)) → ℝ
  valid : ∀ e, |y e-sourcePairMinimum S.H S.hHerm e.1.1 e.1.2 S.h| ≤ S.η+S.h*S.β

namespace SharedRadii

variable {S : NativeMenu k p}

/-- Read a pair in either direction using its single sorted catalogue entry. -/
def directed (A : S.SharedRadii) (i j : Fin (k + 1)) (hij : i ≠ j) : ℝ :=
  A.y (sortedPair i j hij)

theorem directed_reverse (A : S.SharedRadii) (i j : Fin (k + 1)) (hij : i ≠ j) :
    A.directed j i hij.symm = A.directed i j hij := by
  unfold directed
  rw [sortedPair_reverse]

theorem directed_valid (A : S.SharedRadii) (i j : Fin (k + 1)) (hij : i ≠ j) :
    |A.directed i j hij-sourcePairMinimum S.H S.hHerm i j S.h| ≤ S.η+S.h*S.β := by
  have he := A.valid (sortedPair i j hij)
  by_cases ht : i ≤ j
  · simpa only [directed,sortedPair,min_eq_left ht,max_eq_right ht] using he
  · have hji : j ≤ i := le_of_not_ge ht
    have hs : sourcePairMinimum S.H S.hHerm j i S.h = sourcePairMinimum S.H S.hHerm i j S.h :=
      source_pair_minimum_reversal S.H S.hHerm i j S.h
    simpa only [directed,sortedPair,min_eq_right hji,max_eq_left hji,hs] using he

/-- Shared radius reading for consecutive slots of a legal cyclic word. -/
def wordPairRead (A : S.SharedRadii) {n : ℕ} (w : ZMod n → Fin (k + 1))
    (hw : ∀ i, w i ≠ w (i + 1)) (i : ZMod n) : ℝ :=
  A.directed (w i) (w (i+1)) (hw i)

/-- Real ring controller calibrated by the shared pair data for this word. -/
def calibratedWord (A : S.SharedRadii) {n : ℕ} [NeZero n] (w : ZMod n → Fin (k + 1))
    (hw : ∀ i, w i ≠ w (i + 1)) : Matrix (ZMod n) (ZMod n) ℝ :=
  ringController (cyclicNext n) S.rho (fun i => decodedRadius S.rho S.h (A.wordPairRead w hw i))

/-- Ground energy of the physical experiment with the calibrated word controller. -/
def wordMinimum (A : S.SharedRadii) {n : ℕ} [NeZero n] (w : ZMod n → Fin (k + 1))
    (hw : ∀ i, w i ≠ w (i + 1)) : ℝ :=
  minimum (physicalOperator (S.H ∘ w) (A.calibratedWord w hw) S.h)
    (physicalOperator_hermitian _ _ _ (fun i => S.hHerm (w i)) (ringController_symmetric _ _ _))

/-- All base ring weights depend only on the preceding shared-pair readings.
    Neither a triangle nor a dot observation can change these controllers. -/
structure WordRead (A : S.SharedRadii) {n : ℕ} [NeZero n] (word : ZMod n → Fin (k + 1))
    (hword : ∀ i, word i ≠ word (i + 1)) where
  /-- Scalar reading of this calibrated word experiment. -/
  y : ℝ
  valid : |y-A.wordMinimum word hword| ≤ S.η+S.h*S.β

/-- Normalized word-trace estimate computed from the recorded scalar. -/
def WordRead.estimate {A : S.SharedRadii} {n : ℕ} [NeZero n] {w : ZMod n → Fin (k + 1)}
    {hw : ∀ i, w i ≠ w (i + 1)} (O : A.WordRead w hw) : ℝ :=
  oneRingTrace n S.rho S.h O.y

theorem WordRead.error {A : S.SharedRadii} {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hnmax : n ≤ 6)
    {w : ZMod n → Fin (k + 1)} {hw : ∀ i, w i ≠ w (i + 1)} (O : A.WordRead w hw) :
    ‖A.calibratedWord w hw‖ ≤ 1 ∧
    |O.estimate - wordTrace n (fun i => S.U (w i) (w (i+1)))| ≤ S.noiseBudget := by
  have hpair (i : ZMod n) : |A.wordPairRead w hw i -
      minimum (physicalOperator ((S.H ∘ w) ∘ edgeRoute (cyclicNext n) i) pairController S.h)
        (physicalOperator_hermitian _ _ _
          (fun b => S.hHerm (w (edgeRoute (cyclicNext n) i b))) pairController_symmetric)| ≤
        S.η+S.h*S.β := by
    have hr : (S.H ∘ w) ∘ edgeRoute (cyclicNext n) i =
        S.H ∘ sourcePairRoute (w i) (w (i+1)) := by
      funext b
      by_cases hb : b=0 <;> simp [edgeRoute,sourcePairRoute,hb]
    have hm :
        minimum (physicalOperator ((S.H ∘ w) ∘ edgeRoute (cyclicNext n) i) pairController S.h)
          (physicalOperator_hermitian _ _ _
            (fun b => S.hHerm (w (edgeRoute (cyclicNext n) i b))) pairController_symmetric) =
        sourcePairMinimum S.H S.hHerm (w i) (w (i+1)) S.h := by
      unfold sourcePairMinimum
      congr 1
      exact congrArg (fun G => physicalOperator G pairController S.h) hr
    rw [hm]
    exact A.directed_valid _ _ (hw i)
  exact measured_pairs_and_ring_to_actual_trace n hn hnmax (S.H ∘ w) (S.Q ∘ w)
    (fun i => S.U (w i) (w (i+1))) (fun i => S.r (w i) (w (i+1))) (A.wordPairRead w hw)
    (fun i => S.hHerm (w i)) (fun i => S.hQ (w i)) (fun i => S.hH (w i))
    (fun i => S.hU (w i) (w (i+1))) (fun i => S.hdet (w i) (w (i+1)))
    (fun i => S.hOverlap (w i) (w (i+1)) (hw i))
    S.rho S.Δ S.h S.η S.β O.y S.hρ S.hΔ S.hh S.hsmall S.hη S.hβ
    (fun i => S.hGap (w i)) (fun i => S.hr (w i) (w (i+1)) (hw i)) hpair O.valid

end SharedRadii
end NativeMenu
end C110.SingleStrength
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace AbphLean.GRR01.QuaternionMirror
open GRR01.Kramers (qMatrix)

/-- A real quaternion in scalar and Cartesian vector coordinates. -/
structure RQuat where
  /-- Real scalar part of the quaternion. -/
  s : ℝ
  /-- First Cartesian coordinate of the imaginary part. -/
  x : ℝ
  /-- Second Cartesian coordinate of the imaginary part. -/
  y : ℝ
  /-- Third Cartesian coordinate of the imaginary part. -/
  z : ℝ
  deriving DecidableEq

@[ext] theorem RQuat.ext' {p q : RQuat}
    (hs : p.s = q.s) (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

/-- Multiplicative identity quaternion. -/
def oneQ : RQuat := ⟨1, 0, 0, 0⟩
/-- Quaternion with the same scalar part and the opposite imaginary vector. -/
def mirror (p : RQuat) : RQuat := ⟨p.s, -p.x, -p.y, -p.z⟩
/-- Hamilton product in scalar and three-vector coordinates. -/
def mulQ (p q : RQuat) : RQuat :=
  ⟨p.s*q.s-p.x*q.x-p.y*q.y-p.z*q.z,
   p.s*q.x+q.s*p.x-p.y*q.z+p.z*q.y,
   p.s*q.y+q.s*p.y-p.z*q.x+p.x*q.z,
   p.s*q.z+q.s*p.z-p.x*q.y+p.y*q.x⟩
/-- Euclidean dot product of the two imaginary vectors. -/
def dot (p q : RQuat) : ℝ := p.x*q.x+p.y*q.y+p.z*q.z
/-- Oriented determinant of the three imaginary vectors. -/
def det3 (p q r : RQuat) : ℝ :=
  p.x*(q.y*r.z-q.z*r.y)-p.y*(q.x*r.z-q.z*r.x)+p.z*(q.x*r.y-q.y*r.x)
/-- Squared Euclidean norm of all four quaternion coordinates. -/
def normSq (p : RQuat) : ℝ := p.s^2+p.x^2+p.y^2+p.z^2

/-- Complex two-by-two matrix representation of the quaternion. -/
def toMatrix (p : RQuat) : Matrix (Fin 2) (Fin 2) ℂ :=
  qMatrix ((p.s : ℂ) + (p.z : ℂ)*Complex.I) ((p.y : ℂ)+(p.x : ℂ)*Complex.I)
/-- Real part of the two-by-two matrix trace divided by two. -/
def halfTrace (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (Matrix.trace M).re/2

@[simp] theorem mirror_mirror (p : RQuat) : mirror (mirror p) = p := by
  ext <;> simp [mirror]
@[simp] theorem mulQ_one (p : RQuat) : mulQ p oneQ = p := by
  ext <;> simp [mulQ, oneQ]
@[simp] theorem one_mulQ (p : RQuat) : mulQ oneQ p = p := by
  ext <;> simp [mulQ, oneQ]
theorem mulQ_assoc (p q r : RQuat) : mulQ (mulQ p q) r = mulQ p (mulQ q r) := by
  ext <;> simp only [mulQ] <;> ring

@[simp] theorem toMatrix_one : toMatrix oneQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, oneQ, qMatrix]

theorem toMatrix_mulQ (p q : RQuat) :
    toMatrix (mulQ p q) = toMatrix p * toMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext
    all_goals simp [toMatrix, qMatrix, mulQ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im]; ring

@[simp] theorem toMatrix_mirror (p : RQuat) :
    toMatrix (mirror p) = (toMatrix p).conjTranspose := by
  unfold toMatrix
  rw [GRR01.Kramers.qMatrix_adjoint]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext
    all_goals simp [qMatrix, mirror, Complex.mul_re, Complex.mul_im]

@[simp] theorem trace_toMatrix (p : RQuat) :
    Matrix.trace (toMatrix p) = (2*p.s : ℝ) := by
  simp [toMatrix, qMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

@[simp] theorem halfTrace_toMatrix (p : RQuat) : halfTrace (toMatrix p) = p.s := by
  simp [halfTrace]

theorem halfTrace_mul_two (p q : RQuat) :
    halfTrace (toMatrix p * toMatrix q) = p.s*q.s-dot p q := by
  rw [← toMatrix_mulQ, halfTrace_toMatrix]
  simp only [mulQ, dot]
  ring

/-- Source vectors use the usual Fin 3 coordinate and dot-product interface. -/
def imag (p : RQuat) : Fin 3 → ℝ := ![p.x, p.y, p.z]
/-- Quaternion assembled from its scalar part and its three Cartesian coordinates. -/
def ofScalarVector (a : ℝ) (v : Fin 3 → ℝ) : RQuat := ⟨a, v 0, v 1, v 2⟩

@[simp] theorem ofScalarVector_s (a : ℝ) (v : Fin 3 → ℝ) :
    (ofScalarVector a v).s = a := rfl
@[simp] theorem imag_ofScalarVector (a : ℝ) (v : Fin 3 → ℝ) :
    imag (ofScalarVector a v) = v := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem dot_eq_dotProduct (p q : RQuat) :
    dot p q = dotProduct (imag p) (imag q) := by
  simp [dot, imag, dotProduct, Fin.sum_univ_succ, add_assoc]

/-- Scalar trace for the source's scalar/vector input coordinates. -/
theorem halfTrace_scalar_vector_two (a b : ℝ) (v w : Fin 3 → ℝ) :
    halfTrace (toMatrix (ofScalarVector a v)*toMatrix (ofScalarVector b w)) =
      a*b-dotProduct v w := by
  rw [halfTrace_mul_two, dot_eq_dotProduct]
  simp

/-- The source unit-quaternion promise is exactly the coordinate sum of squares. -/
theorem normSq_scalar_vector (a : ℝ) (v : Fin 3 → ℝ) :
    normSq (ofScalarVector a v) = a^2+dotProduct v v := by
  simp [normSq, ofScalarVector, dotProduct, Fin.sum_univ_succ]
  ring

@[simp] theorem normSq_mirror (p : RQuat) : normSq (mirror p) = normSq p := by
  simp [normSq, mirror]

theorem mulQ_mirror_left (p : RQuat) :
    mulQ (mirror p) p = ⟨normSq p, 0, 0, 0⟩ := by
  ext <;> simp only [mulQ, mirror, normSq] <;> ring

theorem mulQ_mirror_right (p : RQuat) :
    mulQ p (mirror p) = ⟨normSq p, 0, 0, 0⟩ := by
  ext <;> simp only [mulQ, mirror, normSq] <;> ring

/-- The scalar/vector coordinates are genuine unitary quaternionic blocks. -/
theorem toMatrix_unitary (p : RQuat) (hp : normSq p = 1) :
    toMatrix p ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · change (toMatrix p).conjTranspose*toMatrix p = 1
    rw [← toMatrix_mirror, ← toMatrix_mulQ, mulQ_mirror_left, hp]
    exact toMatrix_one
  · change toMatrix p*(toMatrix p).conjTranspose = 1
    rw [← toMatrix_mirror, ← toMatrix_mulQ, mulQ_mirror_right, hp]
    exact toMatrix_one

/-- Reverse direction: genuine matrix unitarity forces the coordinate norm
promise, rather than supplying that promise separately. -/
theorem normSq_eq_one_of_adjoint_mul (p : RQuat)
    (hp : (toMatrix p).conjTranspose * toMatrix p = 1) : normSq p = 1 := by
  rw [← toMatrix_mirror, ← toMatrix_mulQ, mulQ_mirror_left] at hp
  have ht := congrArg halfTrace hp
  rw [halfTrace_toMatrix] at ht
  simpa [halfTrace, Matrix.trace, Fin.sum_univ_two] using ht

theorem toMatrix_unitary_iff (p : RQuat) :
    toMatrix p ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ↔ normSq p = 1 := by
  constructor
  · intro hp
    exact normSq_eq_one_of_adjoint_mul p hp.1
  · exact toMatrix_unitary p

theorem scalar_abs_le_one (p : RQuat) (hp : normSq p = 1) : |p.s| ≤ 1 := by
  have hsq : p.s^2 ≤ 1 := by
    simp only [normSq] at hp
    nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]
  nlinarith [sq_abs p.s, abs_nonneg p.s]

/-- The scalar range needed by clipped raw acquisition follows from actual
matrix unitarity. -/
theorem scalar_abs_le_one_of_unitary (p : RQuat)
    (hp : toMatrix p ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) : |p.s| ≤ 1 :=
  scalar_abs_le_one p ((toMatrix_unitary_iff p).mp hp)

end AbphLean.GRR01.QuaternionMirror

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GRR01.RawVectorGram

/-- Literal clipping of the measured triangle half-trace. -/
def scalarEstimate (y : ℝ) : ℝ := max (-1) (min 1 y)

lemma scalarEstimate_bounds (y : ℝ) : -1 ≤ scalarEstimate y ∧ scalarEstimate y ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma scalarEstimate_eq_self (y : ℝ) (hy : -1 ≤ y ∧ y ≤ 1) :
    scalarEstimate y = y := by
  rw [scalarEstimate, min_eq_right hy.2, max_eq_right hy.1]

lemma scalarEstimate_error (y a : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) :
    |scalarEstimate y-a| ≤ |y-a| := by
  by_cases hlo : y < -1
  · have hmin : min (1 : ℝ) y = y := min_eq_right (by linarith)
    rw [scalarEstimate, hmin, max_eq_left (le_of_lt hlo), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  by_cases hhi : 1 < y
  · rw [scalarEstimate, min_eq_left (le_of_lt hhi),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · have heq : scalarEstimate y = y := by
      rw [scalarEstimate, min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [heq]

lemma bounded_product_error (a b ah bh tau : ℝ)
    (ha : |a| ≤ 1) (hbh : |bh| ≤ 1)
    (hea : |ah - a| ≤ tau) (heb : |bh - b| ≤ tau) :
    |ah*bh-a*b| ≤ 2*tau := by
  have htau : 0 ≤ tau := (abs_nonneg _).trans hea
  calc
    |ah*bh-a*b| = |(ah-a)*bh+a*(bh-b)| := by congr 1; ring
    _ ≤ |(ah-a)*bh|+|a*(bh-b)| := abs_add_le _ _
    _ = |ah-a| *|bh|+|a| *|bh-b| := by rw [abs_mul, abs_mul]
    _ ≤ tau*1+1*tau := add_le_add
      (mul_le_mul hea hbh (abs_nonneg _) htau)
      (mul_le_mul ha heb (abs_nonneg _) (by norm_num))
    _ = 2*tau := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One stored symmetric pair-trace value is reused for both vector-Gram entries. -/
def rawGram (y : ι → ℝ) (z : ι → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if i=j then 1-(scalarEstimate (y i))^2
    else scalarEstimate (y i)*scalarEstimate (y j)-z i j

/-- Gram matrix of a family of real three-vectors. -/
def vectorGram (v : ι → Fin 3 → ℝ) : Matrix ι ι ℝ :=
  fun i j => dotProduct (v i) (v j)

omit [Fintype ι] in
lemma rawGram_symmetric (y : ι → ℝ) (z : ι → ι → ℝ)
    (hz : ∀ i j, z i j = z j i) : (rawGram y z).IsSymm := by
  ext i j
  dsimp [rawGram, transpose]
  by_cases h : i=j
  · subst j; simp
  · simp [h, Ne.symm h, hz i j, mul_comm]

omit [Fintype ι] in
/-- Raw readings, rather than a supplied entrywise Gram certificate, imply the
source's three-tau vector-Gram budget. -/
theorem rawGram_entry_error (a y : ι → ℝ) (v : ι → Fin 3 → ℝ)
    (z : ι → ι → ℝ) (tau : ℝ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (hunit : ∀ i, (a i) ^ 2 + dotProduct (v i) (v i) = 1)
    (hy : ∀ i, |y i - a i| ≤ tau)
    (hz : ∀ i j, i ≠ j → |z i j - (a i * a j - dotProduct (v i) (v j))| ≤ tau) :
    ∀ i j, |rawGram y z i j-vectorGram v i j| ≤ 3*tau := by
  intro i j
  have hi : |scalarEstimate (y i)-a i| ≤ tau :=
    (scalarEstimate_error _ _ (ha i)).trans (hy i)
  have hj : |scalarEstimate (y j)-a j| ≤ tau :=
    (scalarEstimate_error _ _ (ha j)).trans (hy j)
  have habsi : |a i| ≤ 1 := abs_le.mpr (ha i)
  have habsj : |scalarEstimate (y j)| ≤ 1 := abs_le.mpr (scalarEstimate_bounds _)
  have hp := bounded_product_error (a i) (a j) (scalarEstimate (y i))
    (scalarEstimate (y j)) tau habsi habsj hi hj
  have htau : 0 ≤ tau := (abs_nonneg _).trans hi
  by_cases h : i=j
  · subst j
    simp only [rawGram, ite_true, vectorGram]
    have heq : 1-scalarEstimate (y i)^2-dotProduct (v i) (v i) =
        -((scalarEstimate (y i))^2-(a i)^2) := by linarith [hunit i]
    rw [heq, abs_neg]
    have hp2 : |scalarEstimate (y i)^2-(a i)^2| ≤ 2*tau := by
      simpa only [pow_two] using hp
    linarith
  · simp only [rawGram, ite_eq_right h, vectorGram]
    calc
      |scalarEstimate (y i)*scalarEstimate (y j)-z i j-dotProduct (v i) (v j)| =
          |(scalarEstimate (y i)*scalarEstimate (y j)-a i*a j)-
            (z i j-(a i*a j-dotProduct (v i) (v j)))| := by congr 1; ring
      _ ≤ |scalarEstimate (y i)*scalarEstimate (y j)-a i*a j|+
          |z i j-(a i*a j-dotProduct (v i) (v j))| := abs_sub _ _
      _ ≤ 2*tau+tau := add_le_add hp (hz i j h)
      _ = 3*tau := by ring

lemma entrywise_operator_bound (M : Matrix ι ι ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hM : ∀ i j, |M i j| ≤ r) : ‖M‖ ≤ (Fintype.card ι : ℝ)*r := by
  rw [Matrix.cstar_norm_def]
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound (by positivity)
  intro x
  let n : ℝ := Fintype.card ι
  let S : ℝ := ∑ j : ι, ‖x j‖
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hrow (i : ι) : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M x) i‖ ≤ r*S := by
    change ‖∑ j, M i j*x j‖ ≤ r*S
    calc
      _ ≤ ∑ j, ‖M i j*x j‖ := norm_sum_le _ _
      _ = ∑ j, |M i j| *‖x j‖ := by simp only [norm_mul, Real.norm_eq_abs]
      _ ≤ ∑ j, r*‖x j‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _))
      _ = r*S := by simp [S, Finset.mul_sum]
  have hcs : S^2 ≤ n*‖x‖^2 := by
    simpa [S,n,EuclideanSpace.norm_sq_eq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun _ => (1 : ℝ)) (fun j => ‖x j‖)
  have hsquare : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖^2 ≤ (n*r*‖x‖)^2 := by
    calc
      _ = ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M x) i‖^2 :=
        EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ _i : ι, (r*S)^2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2)
      _ = n*r^2*S^2 := by simp [n]; ring
      _ ≤ n*r^2*(n*‖x‖^2) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n*r*‖x‖)^2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquare


/-- DRE14's constructed vector Gram has full operator error at most 3Eτ,
where E is the number of nonanchor gain vectors. No Gram-error premise. -/
theorem rawGram_operator_error (a y : ι → ℝ) (v : ι → Fin 3 → ℝ)
    (z : ι → ι → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (hunit : ∀ i, (a i) ^ 2 + dotProduct (v i) (v i) = 1)
    (hy : ∀ i, |y i - a i| ≤ tau)
    (hz : ∀ i j, i ≠ j → |z i j - (a i * a j - dotProduct (v i) (v j))| ≤ tau) :
    ‖rawGram y z-vectorGram v‖ ≤ 3*(Fintype.card ι : ℝ)*tau := by
  have he := rawGram_entry_error a y v z tau ha hunit hy hz
  have hop := entrywise_operator_bound (rawGram y z-vectorGram v) (3*tau)
    (by positivity) (by intro i j; exact he i j)
  convert hop using 1; ring

omit [Fintype ι] in
/-- The scientific decoder already returns bounded Chebyshev estimates. On
that input this clipping construction is exactly its literal matrix formula. -/
theorem rawGram_eq_source_formula (y : ι → ℝ) (z : ι → ι → ℝ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) :
    rawGram y z = fun i j => if i=j then 1-(y i)^2 else y i*y j-z i j := by
  ext i j
  simp only [rawGram, scalarEstimate_eq_self _ (hy i), scalarEstimate_eq_self _ (hy j)]
end GRR01.RawVectorGram

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace C110.SingleStrength
open AbphLean.GRR01
open AbphLean.GRR01.QuaternionMirror
open AbphLean.GRR01.HolonomyReduction (QMat Quaternionic holonomy edgeProduct)
open Polynomial.Chebyshev

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]

namespace NativeMenu

/-- The genuine anchored native frames (Q_i U_{0i}^*). -/
def anchoredFrame (S : NativeMenu k p) (i : Fin (k + 1)) : Matrix p Spin ℂ :=
  S.Q i * (S.U 0 i)ᴴ

/-- The anchored directed gains; these are not new measured inputs. -/
def anchorGain (S : NativeMenu k p) (i j : Fin (k + 1)) : QMat :=
  S.U 0 i * S.U i j * (S.U 0 j)ᴴ

theorem anchorGain_unitary (S : NativeMenu k p) (i j : Fin (k + 1)) : S.anchorGain i j
    ∈ unitary QMat := by
  exact (unitary QMat).mul_mem ((unitary QMat).mul_mem (S.edgeUnitary 0 i) (S.edgeUnitary i j))
    (by simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem (S.edgeUnitary 0 j))

theorem anchorGain_det (S : NativeMenu k p) (i j : Fin (k + 1)) : (S.anchorGain i j).det = 1 := by
  simp [anchorGain,Matrix.det_mul,Matrix.det_conjTranspose,S.hdet]

theorem anchoredFrame_isometry (S : NativeMenu k p) (i : Fin (k + 1)) :
    (S.anchoredFrame i)ᴴ*S.anchoredFrame i = 1 := by
  unfold anchoredFrame
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = S.U 0 i * ((S.Q i)ᴴ * S.Q i) * (S.U 0 i)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [S.hQ, mul_one]; exact (S.edgeUnitary 0 i).2

theorem anchoredFrame_projector (S : NativeMenu k p) (i : Fin (k + 1)) :
    S.anchoredFrame i*(S.anchoredFrame i)ᴴ = S.Q i*(S.Q i)ᴴ := by
  unfold anchoredFrame
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = S.Q i * ((S.U 0 i)ᴴ * S.U 0 i) * (S.Q i)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [S.hU,Matrix.mul_one]

theorem anchoredFrame_overlap (S : NativeMenu k p) (i j : Fin (k + 1)) (hij : i ≠ j) :
    (S.anchoredFrame i)ᴴ * S.anchoredFrame j = S.r i j • S.anchorGain i j := by
  unfold anchoredFrame anchorGain
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = S.U 0 i * ((S.Q i)ᴴ * S.Q j) * (S.U 0 j)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [S.hOverlap i j hij,mul_smul_comm,smul_mul_assoc]

theorem anchored_anchor_identity (S : NativeMenu k p) (i : Fin (k + 1)) :
    S.anchorGain 0 i = 1 ∧ S.anchorGain i 0 = 1 := by
  constructor
  · unfold anchorGain
    rw [S.hDiag 0,one_mul]
    exact (S.edgeUnitary 0 i).2
  · unfold anchorGain
    rw [S.hDiag 0,Matrix.conjTranspose_one,mul_one,S.hRev 0 i]
    exact (S.edgeUnitary 0 i).2

/-- Literal closed (0,i,j) holonomy equals the actual anchored gain. -/
theorem triangle_is_anchored_gain (S : NativeMenu k p) (i j : Fin (k + 1)) :
    let w := triangleSlots 0 i j
    wordHolonomy 3 (fun l => S.U (w l) (w (l+1))) = S.anchorGain i j := by
  dsimp only
  rw [wordHolonomy_three]
  change S.U 0 i * S.U i j * S.U j 0 = _
  rw [S.hRev 0 j]
  rfl

/-- Literal closed (0,i,j,0,k,l) holonomy is the ordered product of
    the two anchored gains, even when i,j,k,l are not all distinct. -/
theorem six_slot_product_is_two_anchored_gains (S : NativeMenu k p) (i j a b : Fin (k + 1)) :
    let w := dotSlots 0 i j a b
    wordHolonomy 6 (fun l => S.U (w l) (w (l+1))) = S.anchorGain i j * S.anchorGain a b := by
  dsimp only
  change 1 * S.U 0 i * S.U i j * S.U j 0 * S.U 0 a * S.U a b * S.U b 0 =
    S.anchorGain i j * S.anchorGain a b
  rw [one_mul,S.hRev 0 j,S.hRev 0 b]
  simp only [anchorGain,Matrix.mul_assoc]

end NativeMenu

/-- Read the source Pauli coordinates from the actual SU(2) entries. -/
def quaternionCoordinates (A : QMat) : RQuat := ⟨(A 0 0).re,(A 0 1).im,(A 0 1).re,(A 0 0).im⟩

theorem coordinate_matrix_readback (A : QMat) (hQ : Quaternionic A) :
    toMatrix (quaternionCoordinates A) = A := by
  obtain ⟨a,b,rfl⟩ := hQ
  unfold toMatrix quaternionCoordinates
  congr 1 <;> apply Complex.ext <;> simp [GRR01.Kramers.qMatrix]

namespace NativeMenu

/-- Quaternion coordinates of the true anchored gain on a nonanchor edge. -/
def anchorCoordinates (S : NativeMenu k p) (i : NonanchorId k) : RQuat :=
  quaternionCoordinates (S.anchorGain (edgeL i) (edgeR i))

theorem anchorCoordinates_readback (S : NativeMenu k p) (i : NonanchorId k) :
    toMatrix (S.anchorCoordinates i) = S.anchorGain (edgeL i) (edgeR i) :=
  coordinate_matrix_readback _ (quaternionic_of_special_unitary _
    (S.anchorGain_unitary _ _).1 (S.anchorGain_det _ _))

theorem anchorCoordinates_unit (S : NativeMenu k p) (i : NonanchorId k) :
    normSq (S.anchorCoordinates i) = 1 := by
  apply (toMatrix_unitary_iff _).mp
  rw [anchorCoordinates_readback]
  exact S.anchorGain_unitary _ _

theorem triangle_word_scalar (S : NativeMenu k p) (i : NonanchorId k) :
    wordTrace 3 (fun l => S.U (triWord i l) (triWord i (l+1))) = (S.anchorCoordinates i).s := by
  change halfTrace (wordHolonomy 3 (fun l => S.U (triWord i l) (triWord i (l+1)))) = _
  rw [triWord, S.triangle_is_anchored_gain]
  rw [← S.anchorCoordinates_readback i, halfTrace_toMatrix]

/-- Printed pair-dot identity: real scalar minus the true Euclidean vector dot. -/
theorem pair_word_scalar_dot (S : NativeMenu k p) (i j : NonanchorId k) :
    wordTrace 6 (fun l => S.U (dotWord i j l) (dotWord i j (l+1))) =
      (S.anchorCoordinates i).s*(S.anchorCoordinates j).s -
      dotProduct (imag (S.anchorCoordinates i)) (imag (S.anchorCoordinates j)) := by
  change halfTrace (wordHolonomy 6 (fun l => S.U (dotWord i j l) (dotWord i j (l+1)))) = _
  rw [dotWord,S.six_slot_product_is_two_anchored_gains]
  rw [← S.anchorCoordinates_readback i,← S.anchorCoordinates_readback j,
    halfTrace_mul_two,dot_eq_dotProduct]

end NativeMenu
end C110.SingleStrength

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace C110.SingleStrength

open AbphLean.GRR01 (clipUnit clipUnit_mem)
open AbphLean.GRR01.QuaternionMirror
open GRR01.RawVectorGram
open Polynomial.Chebyshev

/-- A clipped Chebyshev trace lies in its trusted scalar interval. This makes
    the recovery core's scalar clipping transparent, not a modified decoder. -/
theorem oneRingTrace_bounded (n : ℕ) (ρ h y : ℝ) : oneRingTrace n ρ h y ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold oneRingTrace
  let x := clipUnit (-y/(ρ*h))
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := clipUnit_mem (-y/(ρ*h))
  have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  change (T ℝ (n : ℤ)).eval x ∈ Set.Icc (-1 : ℝ) 1
  rw [← hc, T_real_cos]
  exact ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

namespace NativeMenu

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

namespace SharedRadii

/-- Clipped overlap-radius estimate for an increasing pair. -/
def radius (P : S.SharedRadii) (e : UpperPair (Fin (k + 1))) : ℝ :=
  decodedRadius S.rho S.h (P.y e)

/-- Each stored pair alone supplies its physical radius accuracy, regardless
    of whether or how often that edge occurs in the base words. -/
theorem radius_error (P : S.SharedRadii) (e : UpperPair (Fin (k + 1))) :
    S.rho ≤ P.radius e ∧ P.radius e ≤ 1 ∧
      |P.radius e-S.r e.1.1 e.1.2| ≤ errorBudget S.h S.Δ S.η S.β := by
  let a := e.1.1
  let b := e.1.2
  let v := sourcePairRoute a b
  have hab : a ≠ b := e.2.ne
  have hU := S.edgeUnitary a b
  have h01 : (1 : Pair) ≠ 0 := by decide
  have ho : ((S.Q ∘ v) 0)ᴴ * (S.Q ∘ v) 1 = (S.r a b : ℂ) • S.U a b := by
    have hc : (S.Q a)ᴴ * S.Q b = (S.r a b : ℂ) • S.U a b := S.hOverlap a b hab
    simpa [v,sourcePairRoute,h01] using hc
  exact one_raw_pair_radius (S.H ∘ v) (S.Q ∘ v) (S.U a b)
    (fun i => S.hQ (v i)) (fun i => S.hH (v i)) hU.1 hU.2
    S.rho (S.r a b) S.Δ S.h S.η S.β (sourcePairMinimum S.H S.hHerm a b S.h) (P.y e)
    S.hρ (S.hr a b hab) ho S.hΔ S.hh S.hsmall (fun i => S.hGap (v i))
    (minimum_spec _ _) (P.valid e)

end SharedRadii

/-- Base observations of the printed protocol. Every reading matches the
    actual routed Hamiltonian at the same strength. No exact scalar, dot
    target or Gram error is a field. The word schedule is fixed before
    reading triangles/dots; only its calibration uses the preceding pair batch. -/
structure BaseTranscript (S : NativeMenu k p) where
  /-- Raw pair readings shared by every subsequent word calibration. -/
  radii : S.SharedRadii
  /-- Measured calibrated triangle word for each nonanchor edge. -/
  triangle : ∀ i : NonanchorId k, radii.WordRead (triWord i) (triWord_legal i)
  /-- Measured calibrated six-slot word for each increasing pair of nonanchor edges. -/
  dot : ∀ e : UpperPair (NonanchorId k),
      radii.WordRead (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)

namespace BaseTranscript

/-- Scalar coordinate estimate supplied by the anchored triangle reading. -/
def scalar (R : S.BaseTranscript) (i : NonanchorId k) : ℝ := (R.triangle i).estimate

/-- Trace estimate for a pair of edges assembled from the base catalogue. -/
def pairTrace (R : S.BaseTranscript) (i j : NonanchorId k) : ℝ :=
  if h : i=j then 0 else (R.dot (sortedPair i j h)).estimate

theorem pairTrace_symmetric (R : S.BaseTranscript) (i j : NonanchorId k) :
    R.pairTrace i j = R.pairTrace j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [pairTrace,dite_eq_right h,dite_eq_right (Ne.symm h)]
    exact congrArg (fun e => (R.dot e).estimate) (sortedPair_reverse i j h).symm

/-- All three disjoint query-key families correspond to stored actual scalars,
    each consumed once for acquisition and freely reused by classical decoding. -/
def rawObservation (R : S.BaseTranscript) : BaseQuery k → ℝ
  | Sum.inl e => R.radii.y e
  | Sum.inr (Sum.inl i) => (R.triangle i).y
  | Sum.inr (Sum.inr e) => (R.dot e).y

theorem scalar_error (R : S.BaseTranscript) (i : NonanchorId k) :
    |R.scalar i-(S.anchorCoordinates i).s| ≤ S.noiseBudget := by
  have h := ((R.triangle i).error (by norm_num) (by norm_num)).2
  rw [S.triangle_word_scalar] at h
  exact h

theorem pairTrace_error (R : S.BaseTranscript) (i j : NonanchorId k) (hij : i ≠ j) :
    |R.pairTrace i j-((S.anchorCoordinates i).s*(S.anchorCoordinates j).s -
      dotProduct (imag (S.anchorCoordinates i)) (imag (S.anchorCoordinates j)))|
          ≤ S.noiseBudget := by
  have h := ((R.dot (sortedPair i j hij)).error (by norm_num) (by norm_num)).2
  rw [S.pair_word_scalar_dot] at h
  by_cases hle : i ≤ j
  · simpa only [pairTrace,dite_eq_right hij,sortedPair,min_eq_left hle,max_eq_right hle] using h
  · have hji := le_of_not_ge hle
    simp only [sortedPair,min_eq_right hji,max_eq_left hji] at h
    rw [mul_comm (S.anchorCoordinates j).s (S.anchorCoordinates i).s,
      dotProduct_comm (imag (S.anchorCoordinates j)) (imag (S.anchorCoordinates i))] at h
    simpa only [pairTrace,dite_eq_right hij,sortedPair] using h

/-- Raw vector Gram of the printed decoder, prior to rank truncation.
    Its isolated diagonal does not consume another measurement. -/
def decodedRawGram (R : S.BaseTranscript) : Matrix (NonanchorId k) (NonanchorId k) ℝ :=
  rawGram R.scalar R.pairTrace

theorem decodedRawGram_formula (R : S.BaseTranscript) :
    R.decodedRawGram = fun i j => if i=j then 1-(R.scalar i)^2
      else R.scalar i * R.scalar j - R.pairTrace i j := by
  apply rawGram_eq_source_formula
  intro i
  exact oneRingTrace_bounded 3 _ _ _

/-- Exact base native readout to the pinned recovery core's raw vector Gram:
    literal v0.3 input, true anchored coordinates, and full operator error.
    This does not assume a reconstructed gain or go through an old protected
    Richardson transcript. -/
theorem fixed_family_rawGram_budget (R : S.BaseTranscript) :
    R.decodedRawGram.IsSymm ∧
    (∀ i j, |R.decodedRawGram i j -
      vectorGram (fun a => imag (S.anchorCoordinates a)) i j| ≤ 3*S.noiseBudget) ∧
    ‖R.decodedRawGram-vectorGram (fun a => imag (S.anchorCoordinates a))‖ ≤
      3*(k.choose 2 : ℝ)*S.noiseBudget := by
  have hunit (i : NonanchorId k) :
      (S.anchorCoordinates i).s^2+dotProduct (imag (S.anchorCoordinates i))
        (imag (S.anchorCoordinates i))=1 := by
    rw [← dot_eq_dotProduct]
    have he := S.anchorCoordinates_unit i
    simp only [AbphLean.GRR01.QuaternionMirror.normSq,AbphLean.GRR01.QuaternionMirror.dot] at he ⊢
    nlinarith
  have hb (i : NonanchorId k) : -1 ≤ (S.anchorCoordinates i).s ∧ (S.anchorCoordinates i).s ≤ 1 :=
    abs_le.mp (scalar_abs_le_one _ (S.anchorCoordinates_unit i))
  refine ⟨rawGram_symmetric _ _ R.pairTrace_symmetric,
    rawGram_entry_error _ _ _ _ _ hb hunit R.scalar_error R.pairTrace_error,?_⟩
  simpa only [decodedRawGram,Fintype.card_fin] using rawGram_operator_error
    (fun a => (S.anchorCoordinates a).s) R.scalar (fun a => imag (S.anchorCoordinates a))
    R.pairTrace S.noiseBudget S.noiseBudget_nonneg hb hunit R.scalar_error R.pairTrace_error

end BaseTranscript
end NativeMenu
end C110.SingleStrength

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace C110.SingleStrength

/-- Any printed orientation word: the permitted cyclic slot inequalities,
    not all-label distinctness, and a width between three and six. -/
structure OrientationWord (k : ℕ) where
  /-- Number of slots in the legal orientation word. -/
  n : ℕ
  hmin : 3 ≤ n
  hmax : n ≤ 6
  /-- Cyclic assignment of physical labels to the slots of the orientation word. -/
  slots : ZMod n → Fin (k+1)
  cyclic : ∀ i, slots i ≠ slots (i+1)

instance {k : ℕ} (w : OrientationWord k) : NeZero w.n := ⟨by have := w.hmin; omega⟩

namespace NativeMenu

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Slot reuse is exact at the scalar transcript level whenever two readings
    refer to the same canonical pair key. -/
theorem SharedRadii.wordPairRead_reuses_key (A : S.SharedRadii)
    {n m : ℕ} (w : ZMod n → Fin (k + 1)) (v : ZMod m → Fin (k + 1))
    (hw : ∀ i, w i ≠ w (i + 1)) (hv : ∀ j, v j ≠ v (j + 1)) (i : ZMod n) (j : ZMod m)
    (h : sortedPair (w i) (w (i + 1)) (hw i) = sortedPair (v j) (v (j + 1)) (hv j)) :
    A.wordPairRead w hw i = A.wordPairRead v hv j := congrArg A.y h

namespace BaseTranscript
/-- The optional selector takes only the raw base transcript. This type does
    not assert that an arbitrary selector meets the orientation gate. -/
def TailObservation (R : S.BaseTranscript)
    (select : (BaseQuery k → ℝ) → Option (OrientationWord k)) : Type :=
  match select R.rawObservation with
  | none => Unit
  | some w => R.radii.WordRead w.slots w.cyclic

/-- Zero-or-one indicator of whether the selector asks for an extra word reading. -/
def tailFlag (R : S.BaseTranscript) (select : (BaseQuery k → ℝ)
    → Option (OrientationWord k)) : Fin 2 :=
  match select R.rawObservation with
  | none => 0
  | some _ => 1

/-- A valid optional adaptive tail occupies only one reading slot and reuses
    the same sorted-pair radius data. Its deterministic error is the same
    as for fixed words, even when selected from preceding noisy data. -/
theorem adaptive_word_error (R : S.BaseTranscript) (w : OrientationWord k)
    (O : R.radii.WordRead w.slots w.cyclic) :
    ‖R.radii.calibratedWord w.slots w.cyclic‖ ≤ 1 ∧
    |O.estimate-wordTrace w.n (fun i => S.U (w.slots i) (w.slots (i+1)))| ≤ S.noiseBudget :=
  O.error w.hmin w.hmax

theorem chosen_tail_count (R : S.BaseTranscript)
    (select : (BaseQuery k → ℝ) → Option (OrientationWord k)) :
    Fintype.card (QueryWithOrientation k (R.tailFlag select)) =
      baseCount k + (R.tailFlag select).val ∧
    Fintype.card (QueryWithOrientation k (R.tailFlag select)) ≤ baseCount k+1 :=
  count_with_optional_orientation k _

/-- All controllers counted in the width-2/3/6 base transcript meet
    the norm-one apparatus restriction, with widths fixed by their slots. -/
theorem controller_base_norms (R : S.BaseTranscript) :
    ‖pairController‖ = 1 ∧
    (∀ i, ‖R.radii.calibratedWord (triWord i) (triWord_legal i)‖ ≤ 1) ∧
    ∀ e : UpperPair (NonanchorId k),
      ‖R.radii.calibratedWord (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)‖ ≤ 1 :=
  ⟨pairController_norm,fun i => ((R.triangle i).error (by norm_num) (by norm_num)).1,
    fun e => ((R.dot e).error (by norm_num) (by norm_num)).1⟩

end BaseTranscript
end NativeMenu
end C110.SingleStrength

noncomputable section
open Matrix
namespace C110.SingleStrength.NativeMenu

open AbphLean.GRR01.QuaternionMirror (imag)
open GRR01.RawVectorGram (vectorGram)

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]

/-- The actual anchored vectors are columns of the true three-coordinate factor. -/
def trueVectorFactor (S : NativeMenu k p) : Matrix (Fin 3) (NonanchorId k) ℝ :=
  fun a i => imag (S.anchorCoordinates i) a

theorem trueVectorGram_factor (S : NativeMenu k p) :
    vectorGram (fun i => imag (S.anchorCoordinates i)) = S.trueVectorFactorᴴ
        * S.trueVectorFactor := by
  ext i j
  simp [vectorGram, trueVectorFactor, Matrix.mul_apply, dotProduct]

/-- These are the actual premises for the later top-three spectral truncation,
    not assumed positivity or rank of the measured raw Gram. -/
theorem trueVectorGram_psd_rank_three (S : NativeMenu k p) :
    (vectorGram (fun i => imag (S.anchorCoordinates i))).PosSemidef ∧
    (vectorGram (fun i => imag (S.anchorCoordinates i))).rank ≤ 3 := by
  rw [S.trueVectorGram_factor]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _,(Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 3))⟩

end C110.SingleStrength.NativeMenu

/-! DRE14 §4 Eq14.9: literal positive top-three spectral truncation of
an arbitrary symmetric real measured vector Gram, with an actual real three-row
factor and a rank-uniform 2× raw-error estimate. The true Fin3 factor appears
only in the error proof. The construction uses only the raw matrix. No singular,
rank or chirality floor; E=0 and E<3 are included. -/

noncomputable section
open Matrix Unitary
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace GRR01.RankThreeSpectralTruncation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of a matrix in the Hermitian matrix's spectral basis. -/
def spectralCoord (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary) B

lemma spectralCoord_rank_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (B : Matrix ι ι ℝ) :
    (spectralCoord A hA B).rank ≤ B.rank := by
  unfold spectralCoord
  simp only [conjStarAlgAut_star_apply]
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  exact (rank_mul_le_left (star U * B) U).trans (rank_mul_le_right (star U) B)


lemma real_norm_error_order (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (D : ℝ) (herr : ‖A - B‖ ≤ D) : B-D • 1 ≤ A ∧ A ≤ B+D • 1 := by
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · let := hempty
    constructor <;> exact le_of_eq (Subsingleton.elim _ _)
  · let := hnonempty
    have hab : A-B ≤ D • (1 : Matrix ι ι ℝ) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      apply le_algebraMap_of_spectrum_le (ha := (hA.sub hB).isSelfAdjoint)
      intro r hr
      exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans herr)
    have hba : B-A ≤ D • (1 : Matrix ι ι ℝ) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      apply le_algebraMap_of_spectrum_le (ha := (hB.sub hA).isSelfAdjoint)
      intro r hr
      exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans
          (by rwa [norm_sub_rev]))
    constructor
    · apply sub_le_iff_le_add.mpr
      simpa only [add_comm] using (sub_le_iff_le_add.mp hba)
    · exact sub_le_iff_le_add'.mp hab

lemma spectralCoord_shift_psd (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (D : ℝ) (herr : ‖A - B‖ ≤ D) :
    (spectralCoord A hA B - diagonal (fun i => hA.eigenvalues i - D)).PosSemidef := by
  have horder := real_norm_error_order B A hB hA D (by rwa [norm_sub_rev])
  have hp : (B - (A - D • (1 : Matrix ι ι ℝ))).PosSemidef := horder.1
  have hc : (conjStarAlgAut ℝ _ (star hA.eigenvectorUnitary)
      (B - (A - D • (1 : Matrix ι ι ℝ)))).PosSemidef := by
    simpa only [conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hp.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  convert hc using 1
  rw [map_sub, map_sub, map_smul, map_one, hA.conjStarAlgAut_star_eigenvectorUnitary]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j; simp
  · simp [hij]

/-- Rank-specific finite minmax step: there are no more than three eigenvalues
above the raw-to-true operator error. No eigenvalue floor is assumed. -/
theorem large_eigenvalue_card_le_three (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) (D : ℝ) (herr : ‖A - Vᵀ * V‖ ≤ D) :
    Fintype.card {i // D < hA.eigenvalues i} ≤ 3 := by
  let S := {i // D < hA.eigenvalues i}
  let M := spectralCoord A hA (Vᵀ*V)
  let Q : Matrix S S ℝ := diagonal (fun i => hA.eigenvalues i.val - D)
  have hQ : Q.PosDef := Matrix.PosDef.diagonal (by intro i; exact sub_pos.mpr i.property)
  have hV : (Vᵀ*V).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self V
  have hP := (spectralCoord_shift_psd A (Vᵀ*V) hA hV D herr).submatrix (fun i : S => i.val)
  have hPQ : (M.submatrix (fun i : S => i.val) (fun i : S => i.val) - Q).PosSemidef := by
    have heq : (diagonal (fun i => hA.eigenvalues i - D)).submatrix
        (fun i : S => i.val) (fun i : S => i.val) = Q :=
      Matrix.submatrix_diagonal _ _ Subtype.val_injective
    change ((M-diagonal (fun i => hA.eigenvalues i-D)).submatrix
      (fun i : S => i.val) (fun i : S => i.val)).PosSemidef at hP
    simp only [Matrix.submatrix_sub, Pi.sub_apply] at hP
    rwa [heq] at hP
  have hpos : (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).PosDef := by
    convert hQ.add_posSemidef hPQ using 1
    abel
  calc
    Fintype.card S = (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank :=
      (Matrix.rank_of_isUnit _ hpos.isUnit).symm
    _ ≤ M.rank := rank_submatrix_le _ _ _
    _ ≤ (Vᵀ*V).rank := spectralCoord_rank_le _ _ _
    _ ≤ 3 := (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width Vᵀ)


/-- Finite ordinal giving the position of an eigenvector in the chosen ordering. -/
def eigenIndex (i : ι) : Fin (Fintype.card ι) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i

theorem tail_eigenvalue_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) (D : ℝ) (herr : ‖A - Vᵀ * V‖ ≤ D) (i : ι)
    (hi : 3 ≤ (eigenIndex i).val) : hA.eigenvalues i ≤ D := by
  by_contra hnot
  have hDi : D < hA.eigenvalues i := lt_of_not_ge hnot
  have hfour : 4 ≤ Fintype.card ι := by have hh := (eigenIndex i).isLt; omega
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin 4 → {j // D < hA.eigenvalues j} := fun k =>
    ⟨e ⟨k.val, by omega⟩, by
      have hki : (⟨k.val, by omega⟩ : Fin (Fintype.card ι)) ≤ eigenIndex i := by
        change k.val ≤ (eigenIndex i).val
        have hk := k.isLt
        omega
      have hanti := hA.eigenvalues₀_antitone hki
      have heig : hA.eigenvalues (e ⟨k.val, by omega⟩) =
          hA.eigenvalues₀ ⟨k.val, by omega⟩ := by simp [Matrix.IsHermitian.eigenvalues, e]
      rw [heig]
      exact hDi.trans_le hanti⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hh := e.injective (congrArg Subtype.val hxy)
    apply Fin.ext
    exact congrArg (fun z : Fin (Fintype.card ι) => z.val) hh
  have hcard := Fintype.card_le_of_injective f hf
  have hthree := large_eigenvalue_card_le_three A hA V D herr
  simp only [Fintype.card_fin] at hcard
  omega

theorem eigenvalue_lower (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) (D : ℝ) (herr : ‖A - Vᵀ * V‖ ≤ D) (i : ι) :
    -D ≤ hA.eigenvalues i := by
  have hV : (Vᵀ*V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  have horder := real_norm_error_order A (Vᵀ*V) hA hV.isHermitian D herr
  have hh : -(D • (1 : Matrix ι ι ℝ)) ≤ Vᵀ*V - D • 1 := by
    simpa only [zero_sub] using sub_le_sub_right hV.nonneg (D • (1 : Matrix ι ι ℝ))
  have hfloor := hh.trans horder.1
  rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one] at hfloor
  exact (algebraMap_le_iff_le_spectrum hA).mp hfloor _ (hA.eigenvalues_mem_spectrum_real i)

/-- Literal source selection: ordered indices 0,1,2, clipped at zero.
For E<3 every existing positive eigenvalue is retained. -/
def truncatedEigenvalues (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (i : ι) : ℝ :=
  if (eigenIndex i).val < 3 then max 0 (hA.eigenvalues i) else 0

/-- Gram approximation formed by retaining at most three spectral modes. -/
def truncatedGram (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : Matrix ι ι ℝ :=
  conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal (truncatedEigenvalues A hA))

/-- The literal positive top-three truncation is as close to the raw matrix
as every true three-row Gram, proved from the rank-specific spectral lemmas. -/
theorem spectral_residual_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) (D : ℝ) (herr : ‖A - Vᵀ * V‖ ≤ D) :
    ‖A - truncatedGram A hA‖ ≤ D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans herr
  have heq : A - truncatedGram A hA = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => hA.eigenvalues i - truncatedEigenvalues A hA i)) := by
    conv_lhs => lhs; rw [hA.spectral_theorem]
    simp only [truncatedGram, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      ← map_sub, diagonal_sub]
  rw [heq]
  simp only [conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  change |hA.eigenvalues i - truncatedEigenvalues A hA i| ≤ D
  have hlo := eigenvalue_lower A hA V D herr i
  by_cases hi : (eigenIndex i).val < 3
  · rw [truncatedEigenvalues, ite_eq_left hi]
    by_cases hp : 0 ≤ hA.eigenvalues i
    · rw [max_eq_right hp, sub_self, abs_zero]; exact hD
    · rw [max_eq_left (le_of_not_ge hp), sub_zero, abs_of_nonpos (le_of_not_ge hp)]
      linarith
  · rw [truncatedEigenvalues, ite_eq_right hi, sub_zero]
    exact abs_le.mpr ⟨hlo, tail_eigenvalue_le A hA V D herr i (by omega)⟩

theorem spectral_error_le_twice (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) :
    ‖truncatedGram A hA - Vᵀ*V‖ ≤ 2 * ‖A - Vᵀ * V‖ := by
  have hbest := spectral_residual_le A hA V ‖A - Vᵀ * V‖ le_rfl
  calc
    _ = ‖(truncatedGram A hA - A) + (A-Vᵀ*V)‖ := by congr 1; abel
    _ ≤ ‖truncatedGram A hA - A‖ + ‖A - Vᵀ * V‖ := norm_add_le _ _
    _ ≤ ‖A - Vᵀ * V‖ + ‖A - Vᵀ * V‖ := by rw [norm_sub_rev]; exact add_le_add hbest le_rfl
    _ = _ := by ring


/-- Indices of retained spectral modes in the first three positions. -/
abbrev Retained (ι : Type*) [Fintype ι] := {i : ι // (eigenIndex i).val < 3}

/-- Row of a three-coordinate factor assigned to a retained mode. -/
def retainedRow (s : Retained ι) : Fin 3 := ⟨(eigenIndex s.val).val, s.property⟩

omit [DecidableEq ι] in
lemma retainedRow_injective : Function.Injective (retainedRow (ι := ι)) := by
  intro s t h
  apply Subtype.ext
  apply (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective
  apply Fin.ext
  change (eigenIndex s.val).val = (eigenIndex t.val).val
  exact congrArg (fun z : Fin 3 => z.val) h

/-- Embedding of the retained coordinates into three rows by padding. -/
def padding : Matrix (Fin 3) (Retained ι) ℝ :=
  fun k s => if k=retainedRow s then 1 else 0

lemma padding_gram : (padding (ι := ι))ᵀ * padding (ι := ι) =
    (1 : Matrix (Retained ι) (Retained ι) ℝ) := by
  ext s t
  change (∑ k : Fin 3, (if k=retainedRow s then (1 : ℝ) else 0) *
      (if k=retainedRow t then 1 else 0)) = (1 : Matrix (Retained ι) (Retained ι) ℝ) s t
  rw [Finset.sum_eq_single (retainedRow s)]
  · simp [retainedRow_injective.eq_iff, Matrix.one_apply]
  · intro k _ hne
    simp [hne]
  · simp

/-- Spectral Gram factor with one row for each retained mode. -/
def compressedFactor (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : Matrix (Retained ι) ι ℝ :=
  fun s j => Real.sqrt (max 0 (hA.eigenvalues s.val)) * hA.eigenvectorUnitary j s.val

/-- A literal real three-row factor, padded by zero rows when E<3. -/
def spectralFactor (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : Matrix (Fin 3) ι ℝ :=
  padding (ι := ι) * compressedFactor A hA

lemma compressedFactor_gram (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (compressedFactor A hA)ᵀ * compressedFactor A hA = truncatedGram A hA := by
  ext i j
  change (∑ s : Retained ι,
    (Real.sqrt (max 0 (hA.eigenvalues s.val)) * hA.eigenvectorUnitary i s.val) *
    (Real.sqrt (max 0 (hA.eigenvalues s.val)) * hA.eigenvectorUnitary j s.val)) = _
  calc
    _ = ∑ s : Retained ι, hA.eigenvectorUnitary i s.val *
        max 0 (hA.eigenvalues s.val) * hA.eigenvectorUnitary j s.val := by
      apply Finset.sum_congr rfl
      intro s _
      calc
        _ = (Real.sqrt (max 0 (hA.eigenvalues s.val)) *
          Real.sqrt (max 0 (hA.eigenvalues s.val))) *
          hA.eigenvectorUnitary i s.val * hA.eigenvectorUnitary j s.val := by ring
        _ = _ := by rw [Real.mul_self_sqrt (le_max_left _ _)]; ring
    _ = ∑ k ∈ Finset.univ.filter (fun k : ι => (eigenIndex k).val < 3),
        hA.eigenvectorUnitary i k * max 0 (hA.eigenvalues k) * hA.eigenvectorUnitary j k := by
      symm
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ k : ι, hA.eigenvectorUnitary i k * truncatedEigenvalues A hA k *
        hA.eigenvectorUnitary j k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (eigenIndex k).val < 3 <;> simp [truncatedEigenvalues, hk]
    _ = truncatedGram A hA i j := by
      simp [truncatedGram, conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem spectralFactor_gram (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (spectralFactor A hA)ᵀ * spectralFactor A hA = truncatedGram A hA := by
  change ((padding (ι := ι)) * compressedFactor A hA)ᵀ *
    ((padding (ι := ι)) * compressedFactor A hA) = _
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padding (ι := ι))ᵀ,
    padding_gram, Matrix.one_mul, compressedFactor_gram]

/-- DRE14 Eq14.9 for the source's actual positive top-three spectral factor. -/
theorem spectralFactor_error (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (V : Matrix (Fin 3) ι ℝ) :
    ‖(spectralFactor A hA)ᵀ * spectralFactor A hA - Vᵀ*V‖ ≤ 2 * ‖A - Vᵀ * V‖ := by
  rw [spectralFactor_gram]
  exact spectral_error_le_twice A hA V

theorem spectralGram_psd (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (truncatedGram A hA).PosSemidef := by
  rw [← spectralFactor_gram A hA]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (spectralFactor A hA)

theorem spectralGram_rank (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (truncatedGram A hA).rank ≤ 3 := by
  rw [← spectralFactor_gram A hA]
  exact (rank_mul_le_left _ _).trans (by
    simpa using rank_le_card_width (spectralFactor A hA)ᵀ)

omit [Fintype ι] in
theorem rawHermitian (y : ι → ℝ) (z : ι → ι → ℝ) (hzsym : ∀ i j, z i j = z j i) :
    (GRR01.RawVectorGram.rawGram y z).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (GRR01.RawVectorGram.rawGram_symmetric y z hzsym)

/-- Literal measured raw Gram → largest three positive eigenvalues → real
three-row factor, with the source's 6Eτ budget and no positive rank or chirality floor. -/
theorem raw_spectral_recovery_error (a y : ι → ℝ) (v : ι → Fin 3 → ℝ)
    (z : ι → ι → ℝ) (hzsym : ∀ i j, z i j = z j i) (tau : ℝ) (htau : 0 ≤ tau)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1)
    (hunit : ∀ i, (a i) ^ 2 + dotProduct (v i) (v i) = 1)
    (hy : ∀ i, |y i - a i| ≤ tau)
    (hz : ∀ i j, i ≠ j → |z i j - (a i * a j - dotProduct (v i) (v j))| ≤ tau) :
    ‖(spectralFactor (GRR01.RawVectorGram.rawGram y z) (rawHermitian y z hzsym))ᵀ *
      spectralFactor (GRR01.RawVectorGram.rawGram y z) (rawHermitian y z hzsym) -
      GRR01.RawVectorGram.vectorGram v‖ ≤ 6*(Fintype.card ι : ℝ)*tau := by
  have hbound := GRR01.RawVectorGram.rawGram_operator_error a y v z tau htau ha hunit hy hz
  let V : Matrix (Fin 3) ι ℝ := fun a i => v i a
  have htrue : Vᵀ * V = GRR01.RawVectorGram.vectorGram v := by
    ext i j
    rfl
  have hrecover := spectralFactor_error (GRR01.RawVectorGram.rawGram y z)
    (rawHermitian y z hzsym) V
  rw [htrue] at hrecover
  exact hrecover.trans (by nlinarith)

end GRR01.RankThreeSpectralTruncation


/-! DRE14 §4 Eq14.10: actual joint four-vector normalization.
The radius, normalized gains and scalar/dot error budgets are constructed;
no normalization-cost certificate is supplied. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GRR01.JointQuaternionNormalization
open AbphLean.GRR01.QuaternionMirror
open GRR01.RawVectorGram

/-- Joint length of the scalar part and three-vector before normalization. -/
def radius (a : ℝ) (v : Fin 3 → ℝ) : ℝ := Real.sqrt (a^2+dotProduct v v)
/-- Scalar coordinate divided by the joint length. -/
def normalizedScalar (a : ℝ) (v : Fin 3 → ℝ) : ℝ := a/radius a v
/-- Three-vector divided by the joint length. -/
def normalizedVector (a : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => v k/radius a v
/-- Quaternion constructed by normalizing the scalar and vector coordinates together. -/
def normalizedGain (a : ℝ) (v : Fin 3 → ℝ) : RQuat :=
  ofScalarVector (normalizedScalar a v) (normalizedVector a v)

lemma dot_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

/-- The source's relaxed radius interval and its sharper difference budget. -/
theorem radius_control (a : ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (htop : t ≤ 1 / 4)
    (herror : |a ^ 2 + dotProduct v v - 1| ≤ t) :
    3/4 ≤ radius a v ∧ radius a v ≤ 9/8 ∧ |radius a v-1| ≤ 4*t/7 := by
  have hs : 0 ≤ a^2+dotProduct v v := add_nonneg (sq_nonneg _) (dot_self_nonneg _)
  have hr0 : 0 ≤ radius a v := Real.sqrt_nonneg _
  have hr2 : (radius a v)^2 = a^2+dotProduct v v := Real.sq_sqrt hs
  have herr := abs_le.mp herror
  have hlo : 3/4 ≤ radius a v := by nlinarith
  have hhi : radius a v ≤ 9/8 := by nlinarith
  refine ⟨hlo, hhi, ?_⟩
  have hprod : |radius a v-1| *(radius a v+1) ≤ t := by
    calc
      _ = |(radius a v-1)*(radius a v+1)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ radius a v+1 by linarith)]
      _ = |a^2+dotProduct v v-1| := by congr 1; nlinarith
      _ ≤ t := herror
  nlinarith [abs_nonneg (radius a v-1)]

theorem normalized_unit (a : ℝ) (v : Fin 3 → ℝ) (hr : radius a v ≠ 0) :
    normSq (normalizedGain a v)=1 := by
  rw [normalizedGain, normSq_scalar_vector]
  have hs : (radius a v)^2 = a^2+dotProduct v v :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (dot_self_nonneg _))
  simp [normalizedScalar, normalizedVector, dotProduct, Fin.sum_univ_succ] at *
  field_simp
  nlinarith

lemma normalized_scalar_abs (a : ℝ) (v : Fin 3 → ℝ) (hr : radius a v ≠ 0) :
    |normalizedScalar a v| ≤ 1 :=
  scalar_abs_le_one (normalizedGain a v) (normalized_unit a v hr)

lemma normalized_dot_abs (a b : ℝ) (v w : Fin 3 → ℝ)
    (hr : radius a v ≠ 0) (hs : radius b w ≠ 0) :
    |dotProduct (normalizedVector a v) (normalizedVector b w)| ≤ 1 := by
  have hv := normalized_unit a v hr
  have hw := normalized_unit b w hs
  rw [normalizedGain, normSq_scalar_vector] at hv hw
  have hv0 := dot_self_nonneg (normalizedVector a v)
  have hw0 := dot_self_nonneg (normalizedVector b w)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (normalizedVector a v) (normalizedVector b w)
  change (dotProduct (normalizedVector a v) (normalizedVector b w))^2 ≤
    (∑ i : Fin 3, (normalizedVector a v i)^2)*
    (∑ i : Fin 3, (normalizedVector b w i)^2) at hcs
  have hvsum : (∑ i : Fin 3, (normalizedVector a v i)^2) =
      dotProduct (normalizedVector a v) (normalizedVector a v) := by
    simp only [dotProduct, pow_two]
  have hwsum : (∑ i : Fin 3, (normalizedVector b w i)^2) =
      dotProduct (normalizedVector b w) (normalizedVector b w) := by
    simp only [dotProduct, pow_two]
  rw [hvsum,hwsum] at hcs
  have hvle : dotProduct (normalizedVector a v) (normalizedVector a v) ≤ 1 := by
    nlinarith [sq_nonneg (normalizedScalar a v)]
  have hwle : dotProduct (normalizedVector b w) (normalizedVector b w) ≤ 1 := by
    nlinarith [sq_nonneg (normalizedScalar b w)]
  have hprod : dotProduct (normalizedVector a v) (normalizedVector a v)*
      dotProduct (normalizedVector b w) (normalizedVector b w) ≤ 1 := by
    exact (mul_le_mul hvle hwle hw0 (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
  have habs := sq_abs (dotProduct (normalizedVector a v) (normalizedVector b w))
  nlinarith [abs_nonneg (dotProduct (normalizedVector a v) (normalizedVector b w))]

lemma scalar_normalization_error (a : ℝ) (v : Fin 3 → ℝ)
    (hr : radius a v ≠ 0) :
    |normalizedScalar a v-a| ≤ |radius a v-1| := by
  have hid : normalizedScalar a v-a = normalizedScalar a v*(1-radius a v) := by
    unfold normalizedScalar
    field_simp
  rw [hid, abs_mul]
  calc
    _ ≤ 1*|1-radius a v| := mul_le_mul_of_nonneg_right
      (normalized_scalar_abs a v hr) (abs_nonneg _)
    _ = |radius a v-1| := by rw [one_mul, abs_sub_comm]

lemma dot_normalization_error (a b : ℝ) (v w : Fin 3 → ℝ)
    (hr : radius a v ≠ 0) (hs : radius b w ≠ 0) :
    |dotProduct (normalizedVector a v) (normalizedVector b w)-dotProduct v w| ≤
      |radius a v*radius b w-1| := by
  have hid : dotProduct (normalizedVector a v) (normalizedVector b w)-dotProduct v w =
      dotProduct (normalizedVector a v) (normalizedVector b w)*(1-radius a v*radius b w) := by
    simp only [dotProduct, normalizedVector, Fin.sum_univ_succ]
    field_simp; ring
  rw [hid, abs_mul]
  calc
    _ ≤ 1*|1-radius a v*radius b w| := mul_le_mul_of_nonneg_right
      (normalized_dot_abs a b v w hr hs) (abs_nonneg _)
    _ = |radius a v*radius b w-1| := by rw [one_mul, abs_sub_comm]

theorem radius_product_error (r s t : ℝ) (_ht : 0 ≤ t)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 9 / 8)
    (hr : |r - 1| ≤ 4 * t / 7) (hs : |s - 1| ≤ 4 * t / 7) :
    |r*s-1| ≤ 17*t/14 := by
  calc
    _ = |r*(s-1)+(r-1)| := by congr 1; ring
    _ ≤ |r*(s-1)|+|r-1| := abs_add_le _ _
    _ = r*|s-1|+|r-1| := by rw [abs_mul, abs_of_nonneg hr0]
    _ ≤ (9/8)*(4*t/7)+4*t/7 := add_le_add
      (mul_le_mul hr1 hs (abs_nonneg _) (by norm_num)) hr
    _ = 17*t/14 := by ring

end GRR01.JointQuaternionNormalization


/-! The source's small-noise joint normalization bound from scalar and
three-row factor errors. The main recovery join supplies these errors from
literal top-three-positive spectral truncation. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GRR01.JointQuaternionNormalization
open AbphLean.GRR01.QuaternionMirror
open GRR01.RawVectorGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma operator_entry_bound (M : Matrix ι ι ℝ) (i j : ι) : |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have he : ‖e‖=1 := by simp [e]
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e
  have hi := PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) M e) i
  have hval : (Matrix.toEuclideanCLM (𝕜 := ℝ) M e) i=M i j := by
    change (M *ᵥ e) i=M i j
    simp [e, Matrix.mulVec, dotProduct]
  rw [hval, Real.norm_eq_abs] at hi
  rw [he, mul_one, ← Matrix.cstar_norm_def] at h
  exact hi.trans h

omit [Fintype ι] [DecidableEq ι] in
/-- Source Eq14.10 with all radius and normalization costs derived. The input
factor error is supplied by the literal raw spectral recovery join. -/
theorem normalization_budget (a ar : ι → ℝ) (v w : ι → Fin 3 → ℝ)
    (E tau : ℝ) (hE : 1 ≤ E) (htau : 0 ≤ tau) (hgate : 8 * E * tau ≤ 1 / 4)
    (ha : ∀ i, |a i| ≤ 1) (har : ∀ i, |ar i| ≤ 1)
    (hunit : ∀ i, (a i) ^ 2 + dotProduct (v i) (v i) = 1)
    (hscalar : ∀ i, |ar i - a i| ≤ tau)
    (hdot : ∀ i j, |dotProduct (w i) (w j) - dotProduct (v i) (v j)| ≤ 6 * E * tau) :
    (∀ i, normSq (normalizedGain (ar i) (w i))=1) ∧
    (∀ i, |normalizedScalar (ar i) (w i)-a i| ≤ 16*E*tau) ∧
    (∀ i j, |dotProduct (normalizedVector (ar i) (w i))
      (normalizedVector (ar j) (w j))-dotProduct (v i) (v j)| ≤ 16*E*tau) := by
  have hEtau : 0 ≤ E*tau := mul_nonneg (by linarith) htau
  have hnorm (i : ι) : |(ar i)^2+dotProduct (w i) (w i)-1| ≤ 8*E*tau := by
    have hp := bounded_product_error (a i) (a i) (ar i) (ar i) tau
      (ha i) (har i) (hscalar i) (hscalar i)
    have hp2 : |(ar i)^2-(a i)^2| ≤ 2*tau := by simpa only [pow_two] using hp
    calc
      _ = |((ar i)^2-(a i)^2)+(dotProduct (w i) (w i)-dotProduct (v i) (v i))| := by
        congr 1; linarith [hunit i]
      _ ≤ |(ar i)^2-(a i)^2|+|dotProduct (w i) (w i)-dotProduct (v i) (v i)| :=
        abs_add_le _ _
      _ ≤ 2*tau+6*E*tau := add_le_add hp2 (hdot i i)
      _ ≤ 8*E*tau := by nlinarith
  have hr (i : ι) := radius_control (ar i) (w i) (8*E*tau)
    (by positivity) hgate (hnorm i)
  have hrne (i : ι) : radius (ar i) (w i) ≠ 0 := by
    have hi := (hr i).1
    linarith
  refine ⟨fun i => normalized_unit _ _ (hrne i), ?_, ?_⟩
  · intro i
    calc
      _ = |(normalizedScalar (ar i) (w i)-ar i)+(ar i-a i)| := by congr 1; ring
      _ ≤ |normalizedScalar (ar i) (w i)-ar i|+|ar i-a i| := abs_add_le _ _
      _ ≤ |radius (ar i) (w i)-1|+tau := add_le_add
        (scalar_normalization_error _ _ (hrne i)) (hscalar i)
      _ ≤ 4*(8*E*tau)/7+tau := add_le_add (hr i).2.2 le_rfl
      _ ≤ 16*E*tau := by nlinarith
  · intro i j
    have hp := radius_product_error (radius (ar i) (w i)) (radius (ar j) (w j))
      (8*E*tau) (by positivity) (Real.sqrt_nonneg _) (hr i).2.1 (hr i).2.2 (hr j).2.2
    calc
      _ = |(dotProduct (normalizedVector (ar i) (w i)) (normalizedVector (ar j) (w j))-
          dotProduct (w i) (w j))+(dotProduct (w i) (w j)-dotProduct (v i) (v j))| := by
        congr 1; ring
      _ ≤ |dotProduct (normalizedVector (ar i) (w i)) (normalizedVector (ar j) (w j))-
          dotProduct (w i) (w j)|+|dotProduct (w i) (w j)-dotProduct (v i) (v j)| :=
        abs_add_le _ _
      _ ≤ |radius (ar i) (w i)*radius (ar j) (w j)-1|+6*E*tau := add_le_add
        (dot_normalization_error _ _ _ _ (hrne i) (hrne j)) (hdot i j)
      _ ≤ 17*(8*E*tau)/14+6*E*tau := add_le_add hp le_rfl
      _ ≤ 16*E*tau := by nlinarith

end GRR01.JointQuaternionNormalization

noncomputable section
open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace C110.SingleStrength
open AbphLean.GRR01.QuaternionMirror (RQuat imag normSq dot dot_eq_dotProduct
  normSq_scalar_vector ofScalarVector_s imag_ofScalarVector scalar_abs_le_one
      toMatrix toMatrix_unitary)
open GRR01.RawVectorGram (vectorGram bounded_product_error)
open GRR01.RankThreeSpectralTruncation
open GRR01.JointQuaternionNormalization

/-- Number of unordered pairs among the nonanchor labels. -/
abbrev EdgeCount (k : ℕ) := k.choose 2

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

namespace NativeMenu.BaseTranscript

/-- The matrix input is the literal measured and symmetrized raw matrix from
    the actual one-strength physical transcript, with no PSD/rank promise. -/
theorem rawHermitian (R : S.BaseTranscript) : R.decodedRawGram.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr R.fixed_family_rawGram_budget.1

/-- Truncated rank-three Gram estimate from the base measurements. -/
def retainedGram (R : S.BaseTranscript) : Matrix (NonanchorId k) (NonanchorId k) ℝ :=
  truncatedGram R.decodedRawGram R.rawHermitian

/-- Three-row factor of the retained measured Gram. -/
def retainedFactor (R : S.BaseTranscript) : Matrix (Fin 3) (NonanchorId k) ℝ :=
  spectralFactor R.decodedRawGram R.rawHermitian

/-- Three-vector for one edge taken from the retained factor. -/
def retainedVector (R : S.BaseTranscript) (i : NonanchorId k) : Fin 3 → ℝ :=
  fun a => R.retainedFactor a i

/-- Retain exactly the positive head eigenvalues in descending spectral
    order; all other modes vanish. Small catalogues never require three
    nonzero modes. -/
theorem retained_eigenvalues_exact (R : S.BaseTranscript) (i : NonanchorId k) :
    truncatedEigenvalues R.decodedRawGram R.rawHermitian i =
      if (eigenIndex i).val < 3 then max 0 (R.rawHermitian.eigenvalues i) else 0 := rfl

theorem retained_factor_exact (R : S.BaseTranscript) :
    R.retainedFactorᵀ * R.retainedFactor = R.retainedGram :=
  spectralFactor_gram R.decodedRawGram R.rawHermitian

theorem retained_psd_rank (R : S.BaseTranscript) : R.retainedGram.PosSemidef ∧ R.retainedGram.rank
    ≤ 3 :=
  ⟨spectralGram_psd R.decodedRawGram R.rawHermitian,
      spectralGram_rank R.decodedRawGram R.rawHermitian⟩

omit [Nonempty p] in
private theorem true_factor_transpose (S : NativeMenu k p) :
    vectorGram (fun i => imag (S.anchorCoordinates i)) = S.trueVectorFactorᵀ
        * S.trueVectorFactor := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using S.trueVectorGram_factor

/-- The discarded raw part costs at most the original 3Ngτ. This uses
    the actually anchored true three-row factor in the proof only. -/
theorem retained_residual (R : S.BaseTranscript) :
    ‖R.decodedRawGram-R.retainedGram‖ ≤ 3*(EdgeCount k : ℝ)*S.noiseBudget := by
  apply spectral_residual_le R.decodedRawGram R.rawHermitian S.trueVectorFactor
  rw [← true_factor_transpose]
  exact R.fixed_family_rawGram_budget.2.2

/-- Appendix B.1's actual operator and entry budgets for the factor, with
    the factor computed from the measured data alone. -/
theorem retained_gram_error (R : S.BaseTranscript) :
    ‖R.retainedFactorᵀ * R.retainedFactor - vectorGram (fun i => imag (S.anchorCoordinates i))‖ ≤
      6*(EdgeCount k : ℝ)*S.noiseBudget := by
  have hh := spectralFactor_error R.decodedRawGram R.rawHermitian S.trueVectorFactor
  rw [← true_factor_transpose] at hh
  calc
    _ ≤ 2*‖R.decodedRawGram-vectorGram (fun i => imag (S.anchorCoordinates i))‖ := hh
    _ ≤ 2*(3*(EdgeCount k : ℝ)*S.noiseBudget) :=
      mul_le_mul_of_nonneg_left R.fixed_family_rawGram_budget.2.2 (by norm_num)
    _ = _ := by ring

theorem retained_vector_dot_error (R : S.BaseTranscript) (i j : NonanchorId k) :
    |dotProduct (R.retainedVector i) (R.retainedVector j) -
      dotProduct (imag (S.anchorCoordinates i)) (imag (S.anchorCoordinates j))| ≤
      6*(EdgeCount k : ℝ)*S.noiseBudget := by
  have he := (operator_entry_bound
    (R.retainedFactorᵀ*R.retainedFactor-vectorGram
        (fun a => imag (S.anchorCoordinates a))) i j).trans
      R.retained_gram_error
  exact he

/-- Exact v0.3 normalization budget and the intermediate size of the joint
    squared-radius perturbation. Both are expressed in the actual τ. -/
def gainBudget (S : NativeMenu k p) : ℝ := 16*(EdgeCount k : ℝ)*S.noiseBudget
/-- Initial joint-radius perturbation budget from edge count and measurement noise. -/
def radiusBudget0 (S : NativeMenu k p) : ℝ := 8*(EdgeCount k : ℝ)*S.noiseBudget

/-- The printed gate (nonempty nonanchor catalogue). -/
def normalizationGate (S : NativeMenu k p) : Prop :=
  0 < EdgeCount k ∧ S.noiseBudget ≤ 1/(32*(EdgeCount k : ℝ))

omit [Nonempty p] in
theorem gate_scale_exact (hNg : 0 < EdgeCount k) :
    S.noiseBudget ≤ 1/(32*(EdgeCount k : ℝ)) ↔ radiusBudget0 S ≤ 1/4 := by
  have he : 0 < (EdgeCount k : ℝ) := by exact_mod_cast hNg
  rw [le_div_iff₀ (show 0 < 32*(EdgeCount k : ℝ) by positivity)]
  unfold radiusBudget0
  constructor <;> intro h <;> nlinarith

/-- Joint length of the estimated scalar and retained vector for one edge. -/
def jointRadius (R : S.BaseTranscript) (i : NonanchorId k) : ℝ :=
  radius (R.scalar i) (R.retainedVector i)

/-- Normalized quaternion candidate for one edge of the base transcript. -/
def normalizedCandidate (R : S.BaseTranscript) (i : NonanchorId k) : RQuat :=
  normalizedGain (R.scalar i) (R.retainedVector i)

private theorem scalar_measured_range (R : S.BaseTranscript) (i : NonanchorId k) : |R.scalar i|
    ≤ 1 :=
  abs_le.mpr (oneRingTrace_bounded 3 _ _ _)

omit [Nonempty p] in
private theorem true_unit_tuple (S : NativeMenu k p) (i : NonanchorId k) :
    (S.anchorCoordinates i).s^2+dotProduct (imag (S.anchorCoordinates i))
      (imag (S.anchorCoordinates i))=1 := by
  rw [← dot_eq_dotProduct]
  have hu := S.anchorCoordinates_unit i
  simp only [AbphLean.GRR01.QuaternionMirror.normSq,AbphLean.GRR01.QuaternionMirror.dot] at hu ⊢
  nlinarith

/-- The scalar-square error is at most 2τ; the diagonal Gram error is at
    most 6Ngτ. Their sum supplies the exact 8Ngτ radius allowance. -/
theorem joint_squared_radius_error (R : S.BaseTranscript) (hNg : 0 < EdgeCount k)
    (i : NonanchorId k) :
    |(R.scalar i)^2+dotProduct (R.retainedVector i) (R.retainedVector i)-1| ≤ radiusBudget0 S := by
  have hE : (1 : ℝ) ≤ (EdgeCount k : ℝ) := by exact_mod_cast hNg
  have ht := S.noiseBudget_nonneg
  have hp : |(R.scalar i)^2-(S.anchorCoordinates i).s^2| ≤ 2*S.noiseBudget := by
    simpa only [pow_two] using bounded_product_error (S.anchorCoordinates i).s
      (S.anchorCoordinates i).s (R.scalar i) (R.scalar i) S.noiseBudget
      (scalar_abs_le_one _ (S.anchorCoordinates_unit i)) (scalar_measured_range R i)
      (R.scalar_error i) (R.scalar_error i)
  have hv := R.retained_vector_dot_error i i
  have hu := true_unit_tuple S i
  have hm := mul_le_mul_of_nonneg_right hE ht
  calc
    _ = |((R.scalar i)^2-(S.anchorCoordinates i).s^2) +
        (dotProduct (R.retainedVector i) (R.retainedVector i) -
          dotProduct (imag (S.anchorCoordinates i)) (imag (S.anchorCoordinates i)))| := by
      congr 1
      linarith
    _ ≤ _ := (abs_add_le _ _).trans (by
      have h := add_le_add hp hv
      exact h.trans (by unfold radiusBudget0; nlinarith))

/-- Appendix B.1's literal radius interval and scalar-radius difference. -/
theorem joint_radius_bounds (R : S.BaseTranscript) (hg : normalizationGate S) (i : NonanchorId k) :
    3/4 ≤ R.jointRadius i ∧ R.jointRadius i ≤ 9/8 ∧
      |R.jointRadius i-1| ≤ 4*radiusBudget0 S/7 := by
  apply radius_control
  · unfold radiusBudget0
    have ht := S.noiseBudget_nonneg
    positivity
  · exact (gate_scale_exact hg.1).mp hg.2
  · exact R.joint_squared_radius_error hg.1 i

theorem joint_radius_product_bound (R : S.BaseTranscript) (hg : normalizationGate S)
    (i j : NonanchorId k) :
    |R.jointRadius i*R.jointRadius j-1| ≤ 17*radiusBudget0 S/14 := by
  have hi := R.joint_radius_bounds hg i
  have hj := R.joint_radius_bounds hg j
  refine radius_product_error _ _ _ ?_ (by linarith [hi.1]) hi.2.1 hi.2.2 hj.2.2
  unfold radiusBudget0
  have ht := S.noiseBudget_nonneg
  positivity

/-- The exact printed joint four-coordinate normalization, at the actual
    transcript and printed gate. Both scalar and dot errors have the same
    explicit 16Ngτ budget, with no positive observed rank condition. -/
theorem normalized_family_error (R : S.BaseTranscript) (hg : normalizationGate S) :
    (∀ i, normSq (R.normalizedCandidate i)=1) ∧
    (∀ i, |(R.normalizedCandidate i).s-(S.anchorCoordinates i).s| ≤ gainBudget S) ∧
    (∀ i j, |dotProduct (imag (R.normalizedCandidate i)) (imag (R.normalizedCandidate j)) -
      dotProduct (imag (S.anchorCoordinates i)) (imag (S.anchorCoordinates j))|
          ≤ gainBudget S) := by
  have hE : (1 : ℝ) ≤ (EdgeCount k : ℝ) := by exact_mod_cast hg.1
  have hh := normalization_budget (fun i => (S.anchorCoordinates i).s) R.scalar
    (fun i => imag (S.anchorCoordinates i)) R.retainedVector (EdgeCount k : ℝ) S.noiseBudget
    hE S.noiseBudget_nonneg ((gate_scale_exact hg.1).mp hg.2)
    (fun i => scalar_abs_le_one _ (S.anchorCoordinates_unit i)) (scalar_measured_range R)
    (true_unit_tuple S) R.scalar_error R.retained_vector_dot_error
  refine ⟨hh.1,?_ ,?_⟩
  · intro i
    simpa only [normalizedCandidate,normalizedGain,ofScalarVector_s,gainBudget] using hh.2.1 i
  · intro i j
    simpa only [normalizedCandidate,normalizedGain,imag_ofScalarVector,gainBudget] using hh.2.2 i j

theorem normalized_candidate_unitary (R : S.BaseTranscript) (hg : normalizationGate S)
    (i : NonanchorId k) : toMatrix (R.normalizedCandidate i) ∈ unitary
      (Matrix Spin Spin ℂ) :=
  toMatrix_unitary _ ((R.normalized_family_error hg).1 i)

/-- The normalized Pauli coordinates are actual SU(2), not merely normalized
    Euclidean data. The determinant identity is derived by the literal two
    by two matrix formula. -/
theorem normalized_candidate_det (R : S.BaseTranscript) (hg : normalizationGate S)
    (i : NonanchorId k) : (toMatrix (R.normalizedCandidate i)).det = 1 := by
  let q := R.normalizedCandidate i
  have hq : normSq q = 1 := (R.normalized_family_error hg).1 i
  change (toMatrix q).det = 1
  apply Complex.ext
  · simp [toMatrix, Matrix.det_fin_two, GRR01.Kramers.qMatrix, Complex.mul_re, Complex.mul_im]
    unfold AbphLean.GRR01.QuaternionMirror.normSq at hq
    nlinarith
  · simp [toMatrix, Matrix.det_fin_two, GRR01.Kramers.qMatrix, Complex.mul_re, Complex.mul_im]
    ring

/-- The earlier source core used an explicit scalar clip. Here the literal
    Chebyshev scalar already lies in that interval, so the candidate is the
    same one, not an additional scalar model or estimator. -/
theorem normalizedCandidate_scalar_clip_exact (R : S.BaseTranscript) (i : NonanchorId k) :
    R.normalizedCandidate i =
      normalizedGain (GRR01.RawVectorGram.scalarEstimate (R.scalar i)) (R.retainedVector i) := by
  have hr : -1 ≤ R.scalar i ∧ R.scalar i ≤ 1 := oneRingTrace_bounded 3 _ _ _
  rw [GRR01.RawVectorGram.scalarEstimate_eq_self _ hr]
  rfl

/-- Exact normalized three-row interface retained for the later orthogonal
    alignment. Neither a proper alignment nor an observed rank is asserted. -/
def normalizedImagFactor (R : S.BaseTranscript) : Matrix (Fin 3) (NonanchorId k) ℝ :=
  fun a i => imag (R.normalizedCandidate i) a

theorem normalized_factor_entry_budget (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∀ i j, |(R.normalizedImagFactorᵀ*R.normalizedImagFactor -
      S.trueVectorFactorᵀ*S.trueVectorFactor) i j| ≤ gainBudget S :=
  (R.normalized_family_error hg).2.2

theorem normalized_factor_operator_budget (R : S.BaseTranscript) (hg : normalizationGate S) :
    ‖R.normalizedImagFactorᵀ*R.normalizedImagFactor -
      S.trueVectorFactorᵀ*S.trueVectorFactor‖ ≤ (EdgeCount k : ℝ)*gainBudget S := by
  have hb : 0 ≤ gainBudget S := by
    unfold gainBudget
    have ht := S.noiseBudget_nonneg
    positivity
  simpa only [NonanchorId, EdgeCount, Fintype.card_fin] using
    GRR01.RawVectorGram.entrywise_operator_bound _ _ hb (R.normalized_factor_entry_budget hg)

end NativeMenu.BaseTranscript
end C110.SingleStrength

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace GRR01.RealFactorPolar
variable {n d e : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

omit [DecidableEq d] [DecidableEq e] in
theorem equalGram_norm (A : Matrix d n ℝ) (B : Matrix e n ℝ)
    (h : Aᵀ * A = Bᵀ * B) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  classical
  have hi : inner ℝ (A.toEuclideanLin x) (A.toEuclideanLin x) =
      inner ℝ (B.toEuclideanLin x) (B.toEuclideanLin x) := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℝ x ((Aᵀ.toEuclideanLin ∘ₗ A.toEuclideanLin) x) =
      inner ℝ x ((Bᵀ.toEuclideanLin ∘ₗ B.toEuclideanLin) x)
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, h]
  have hr : ‖A.toEuclideanLin x‖ ^ 2 = ‖B.toEuclideanLin x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hi
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg (B.toEuclideanLin x)]

section Generic
variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (T : V →ₗ[ℝ] E) (S : V →ₗ[ℝ] F) (hn : ∀ x, ‖T x‖ = ‖S x‖)

include hn
theorem ker_le_of_norm : T.ker ≤ S.ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  apply norm_eq_zero.mp
  rw [← hn, hx, norm_zero]

/-- Linear map on the range of the first factor induced by equal norms of the two factors. -/
def rangeLift : T.range →ₗ[ℝ] F :=
  ((T.ker).liftQ S (ker_le_of_norm T S hn)).comp T.quotKerEquivRange.symm.toLinearMap

theorem rangeLift_image (x : V) (hx : T x ∈ T.range) :
    rangeLift T S hn ⟨T x, hx⟩ = S x := by
  simp [rangeLift]

theorem rangeLift_norm (x : T.range) : ‖rangeLift T S hn x‖ = ‖x‖ := by
  obtain ⟨v, hv⟩ := x.property
  have hx : x = ⟨T v, LinearMap.mem_range_self T v⟩ := Subtype.ext hv.symm
  rw [hx, rangeLift_image]
  exact (hn v).symm

/-- Norm-preserving version of the induced map between factor ranges. -/
def rangeIsometry : T.range →ₗᵢ[ℝ] F :=
  { rangeLift T S hn with norm_map' := rangeLift_norm T S hn }

end Generic

/-- Rank-free isometry extension. The output is orthogonal on the complete ambient space. -/
def equalGramIsometry (A B : Matrix d n ℝ) (h : Aᵀ * A = Bᵀ * B) :
    EuclideanSpace ℝ d →ₗᵢ[ℝ] EuclideanSpace ℝ d :=
  (rangeIsometry A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h)).extend

omit [DecidableEq d] in
theorem equalGramIsometry_image (A B : Matrix d n ℝ) (h : Aᵀ * A = Bᵀ * B)
    (x : EuclideanSpace ℝ n) : equalGramIsometry A B h (A.toEuclideanLin x)
        = B.toEuclideanLin x := by
  classical
  have he := LinearIsometry.extend_apply
    (rangeIsometry A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h))
    ⟨A.toEuclideanLin x, LinearMap.mem_range_self _ _⟩
  exact he.trans (rangeLift_image A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h) x _)

/-- Orthogonal change of coordinates between factors with identical real Gram matrices. -/
def equalGramOrthogonal (A B : Matrix d n ℝ) (h : Aᵀ * A = Bᵀ * B) : Matrix d d ℝ :=
  Matrix.toEuclideanLin.symm (equalGramIsometry A B h).toLinearMap

theorem equalGramOrthogonal_image (A B : Matrix d n ℝ) (h : Aᵀ * A = Bᵀ * B) :
    equalGramOrthogonal A B h * A = B := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, equalGramOrthogonal, Matrix.toEuclideanLin.apply_symm_apply]
  apply LinearMap.ext
  intro x
  exact equalGramIsometry_image A B h x

theorem equalGramOrthogonal_orthogonal (A B : Matrix d n ℝ) (h : Aᵀ * A = Bᵀ * B) :
    (equalGramOrthogonal A B h)ᵀ * equalGramOrthogonal A B h = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  have ht : (equalGramOrthogonal A B h)ᵀ.toEuclideanLin =
      LinearMap.adjoint (equalGramIsometry A B h).toLinearMap := by
    change (equalGramOrthogonal A B h)ᴴ.toEuclideanLin = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [equalGramOrthogonal,
      Matrix.toEuclideanLin.apply_symm_apply]
  rw [ht, equalGramOrthogonal, Matrix.toEuclideanLin.apply_symm_apply]
  simp

/-- Positive square root of the actual real cross-covariance Gram. -/
def polarMagnitude (X : Matrix d d ℝ) : Matrix d d ℝ := CFC.sqrt (Xᵀ * X)

theorem polarMagnitude_gram (X : Matrix d d ℝ) :
    (polarMagnitude X)ᵀ * polarMagnitude X = Xᵀ * X := by
  change star (CFC.sqrt (Xᵀ * X)) * CFC.sqrt (Xᵀ * X) = Xᵀ * X
  have hX : 0 ≤ Xᵀ * X := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hX]

/-- An orthogonal polar factor of the real square matrix. -/
def polarOrthogonal (X : Matrix d d ℝ) : Matrix d d ℝ :=
  equalGramOrthogonal (polarMagnitude X) X (polarMagnitude_gram X)

theorem polarOrthogonal_orthogonal (X : Matrix d d ℝ) :
    (polarOrthogonal X)ᵀ * polarOrthogonal X = 1 :=
  equalGramOrthogonal_orthogonal _ _ _

theorem polarOrthogonal_factor (X : Matrix d d ℝ) :
    polarOrthogonal X * polarMagnitude X = X := equalGramOrthogonal_image _ _ _

end GRR01.RealFactorPolar


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace GRR01.RealFactorPolar
variable {n d e : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

/-- Squared Frobenius distance, without changing the matrix operator norm instance. -/
def frobeniusSq (A : Matrix d n ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

theorem trace_mul_vecMulVec_inner (K : Matrix d d ℝ) (v : d → ℝ) :
    (K * vecMulVec v v).trace =
      inner ℝ (K.toEuclideanLin (WithLp.toLp 2 v)) (WithLp.toLp 2 v) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp [PiLp.inner_apply, dotProduct,
    RCLike.inner_apply, conj_trivial, mul_comm]

/-- A contraction cannot increase the trace pairing with a positive matrix. -/
theorem trace_mul_posSemidef_le (K H : Matrix d d ℝ) (hH : H.PosSemidef)
    (hK : ∀ x : EuclideanSpace ℝ d, ‖K.toEuclideanLin x‖ ≤ ‖x‖) :
    (K * H).trace ≤ H.trace := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hH
  subst H
  simp only [star_trivial, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [trace_mul_vecMulVec_inner, Matrix.trace_vecMulVec]
  let x : EuclideanSpace ℝ d := WithLp.toLp 2 (v i)
  have heq : (v i) ⬝ᵥ (v i) = ‖x‖ * ‖x‖ := by
    calc
      (v i) ⬝ᵥ (v i) = inner ℝ x x := by
        rw [PiLp.inner_apply]
        simp [x, dotProduct, pow_two]
      _ = ‖x‖ * ‖x‖ := by rw [real_inner_self_eq_norm_sq, pow_two]
  rw [heq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg x))

/-- Rank-free polar orthogonal maximizes the real trace pairing among contractions. -/
theorem polarOrthogonal_trace_max [Nonempty d] (X K : Matrix d d ℝ)
    (hK : ‖K‖ ≤ 1) :
    (Kᵀ * X).trace ≤ ((polarOrthogonal X)ᵀ * X).trace := by
  let O := polarOrthogonal X
  let H := polarMagnitude X
  have hOH : O * H = X := polarOrthogonal_factor X
  have hOO : Oᵀ * O = 1 := polarOrthogonal_orthogonal X
  have hO : ‖O‖ ≤ 1 := by
    have hs : ‖O‖ ^ 2 ≤ 1 := by
      calc
        ‖O‖ ^ 2 = ‖star O * O‖ := by rw [CStarRing.norm_star_mul_self, pow_two]
        _ = ‖(1 : Matrix d d ℝ)‖ := by rw [show star O * O = 1 from hOO]
        _ = 1 := norm_one
        _ ≤ 1 := le_rfl
    nlinarith [norm_nonneg O]
  have hKt : ‖Kᵀ‖ ≤ 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose K).le.trans hK
  have hKO : ‖Kᵀ * O‖ ≤ 1 := calc
    ‖Kᵀ * O‖ ≤ ‖Kᵀ‖ * ‖O‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul hKt hO (norm_nonneg _) (by norm_num)
    _ = 1 := by ring
  have hh := trace_mul_posSemidef_le (Kᵀ * O) H
    (CFC.sqrt_nonneg (Xᵀ * X)).posSemidef (fun x => ?_)
  · change (Kᵀ * X).trace ≤ (Oᵀ * X).trace
    rw [← hOH]
    simp only [← Matrix.mul_assoc, hOO, Matrix.one_mul]
    exact hh
  · calc
      ‖(Kᵀ * O).toEuclideanLin x‖ ≤ ‖Kᵀ * O‖ * ‖x‖ :=
        Matrix.l2_opNorm_mulVec _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hKO (norm_nonneg x)
      _ = ‖x‖ := one_mul _

end GRR01.RealFactorPolar

namespace GRR01.RealFactorPolar
variable {n d e : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

omit [DecidableEq n] [DecidableEq d] in
theorem frobeniusSq_eq_trace (A : Matrix d n ℝ) : frobeniusSq A = (Aᵀ * A).trace := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two]
  exact Finset.sum_comm

omit [DecidableEq n] [DecidableEq d] in
 theorem frobeniusSq_sub (A B : Matrix d n ℝ) :
    frobeniusSq (A-B) = frobeniusSq A + frobeniusSq B - 2*(Aᵀ*B).trace := by
  rw [frobeniusSq_eq_trace, frobeniusSq_eq_trace, frobeniusSq_eq_trace,
    Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
  have hc : (Bᵀ * A).trace = (Aᵀ * B).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hc]
  ring

section Span
variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (T : V →ₗ[ℝ] E) (S : V →ₗ[ℝ] F) (hn : ∀ x, ‖T x‖ = ‖S x‖)

/-- Continuous map that acts isometrically on the factor range by first projecting to it. -/
def spanMap : E →L[ℝ] F :=
  (rangeIsometry T S hn).toContinuousLinearMap.comp T.range.orthogonalProjectionOnto

theorem spanMap_image (x : V) : spanMap T S hn (T x) = S x := by
  change rangeLift T S hn (T.range.orthogonalProjectionOnto (T x)) = S x
  have hp : T.range.orthogonalProjectionOnto (T x) =
      ⟨T x, LinearMap.mem_range_self T x⟩ :=
    T.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, LinearMap.mem_range_self T x⟩
  rw [hp, rangeLift_image]

theorem spanMap_norm_le : ‖spanMap T S hn‖ ≤ 1 := by
  apply (spanMap T S hn).opNorm_le_bound (by norm_num)
  intro x
  change ‖rangeIsometry T S hn (T.range.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
  rw [LinearIsometry.norm_map, one_mul]
  exact T.range.norm_orthogonalProjectionOnto_apply_le x
end Span

/-- Rectangular matrix implementing the common-span map for two real factors. -/
def factorSpanMatrix (A : Matrix d n ℝ) (B : Matrix e n ℝ)
    (h : Aᵀ * A = Bᵀ * B) : Matrix e d ℝ :=
  Matrix.toEuclideanLin.symm (spanMap A.toEuclideanLin B.toEuclideanLin
    (equalGram_norm A B h)).toLinearMap

omit [DecidableEq e] in
theorem factorSpanMatrix_toEuclideanLin (A : Matrix d n ℝ) (B : Matrix e n ℝ)
    (h : Aᵀ * A = Bᵀ * B) :
    (factorSpanMatrix A B h).toEuclideanLin =
      (spanMap A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h)).toLinearMap := by
  classical
  exact Matrix.toEuclideanLin.apply_symm_apply _

omit [DecidableEq e] in
theorem factorSpanMatrix_image (A : Matrix d n ℝ) (B : Matrix e n ℝ)
    (h : Aᵀ * A = Bᵀ * B) : factorSpanMatrix A B h * A = B := by
  classical
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, factorSpanMatrix_toEuclideanLin]
  apply LinearMap.ext
  intro x
  exact spanMap_image A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h) x

omit [DecidableEq e] in
theorem factorSpanMatrix_norm_le (A : Matrix d n ℝ) (B : Matrix e n ℝ)
    (h : Aᵀ * A = Bᵀ * B) : ‖factorSpanMatrix A B h‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  simp only [LinearEquiv.trans_apply, factorSpanMatrix_toEuclideanLin]
  rw [show LinearMap.toContinuousLinearMap
    (spanMap A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h)).toLinearMap =
    spanMap A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h) from by
      ext x
      rfl]
  exact spanMap_norm_le A.toEuclideanLin B.toEuclideanLin (equalGram_norm A B h)

/-- Compression of a common enlarged factor space to the two physical factor spaces. -/
def factorComparison (V W : Matrix d n ℝ) (S T : Matrix e n ℝ)
    (hV : Vᵀ * V = Sᵀ * S) (hW : Wᵀ * W = Tᵀ * T) : Matrix d d ℝ :=
  (factorSpanMatrix W T hW)ᵀ * factorSpanMatrix V S hV

omit [DecidableEq e] in
theorem factorComparison_norm_le (V W : Matrix d n ℝ) (S T : Matrix e n ℝ)
    (hV : Vᵀ * V = Sᵀ * S) (hW : Wᵀ * W = Tᵀ * T) :
    ‖factorComparison V W S T hV hW‖ ≤ 1 := by
  classical
  unfold factorComparison
  calc
    _ ≤ ‖(factorSpanMatrix W T hW)ᵀ‖ * ‖factorSpanMatrix V S hV‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖factorSpanMatrix W T hW‖ * ‖factorSpanMatrix V S hV‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose (factorSpanMatrix W T hW)]
      simp only [conjTranspose_eq_transpose_of_trivial]
    _ ≤ 1 * 1 := mul_le_mul (factorSpanMatrix_norm_le _ _ _) (factorSpanMatrix_norm_le _ _ _)
      (norm_nonneg _) (by norm_num)
    _ = 1 := by ring

omit [DecidableEq e] in
theorem factorComparison_trace (V W : Matrix d n ℝ) (S T : Matrix e n ℝ)
    (hV : Vᵀ * V = Sᵀ * S) (hW : Wᵀ * W = Tᵀ * T) :
    ((factorComparison V W S T hV hW)ᵀ * (W * Vᵀ)).trace = (Sᵀ * T).trace := by
  classical
  let J := factorSpanMatrix V S hV
  let L := factorSpanMatrix W T hW
  change ((Lᵀ * J)ᵀ * (W * Vᵀ)).trace = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Jᵀ * L * W) Vᵀ]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul J V]
  rw [factorSpanMatrix_image, Matrix.mul_assoc, factorSpanMatrix_image]

omit [DecidableEq n] [DecidableEq e] in
/-- Orthogonal factors in the physical ambient space are at least as close as
any equal-Gram factors in a common enlarged ambient space. All ranks are included. -/
theorem orthogonal_factor_comparison [Nonempty d] (V W : Matrix d n ℝ) (S T : Matrix e n ℝ)
    (hV : Vᵀ * V = Sᵀ * S) (hW : Wᵀ * W = Tᵀ * T) :
    ∃ O : Matrix d d ℝ, Oᵀ * O = 1 ∧ frobeniusSq (O * V-W) ≤ frobeniusSq (S-T) := by
  classical
  let O := polarOrthogonal (W * Vᵀ)
  have hO : Oᵀ * O = 1 := polarOrthogonal_orthogonal _
  refine ⟨O, hO, ?_⟩
  have hnV : frobeniusSq (O*V) = frobeniusSq S := by
    rw [frobeniusSq_eq_trace, frobeniusSq_eq_trace, Matrix.transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, hV]
  have hnW : frobeniusSq W = frobeniusSq T := by
    rw [frobeniusSq_eq_trace, frobeniusSq_eq_trace, hW]
  have hc := polarOrthogonal_trace_max (W * Vᵀ) (factorComparison V W S T hV hW)
    (factorComparison_norm_le V W S T hV hW)
  rw [factorComparison_trace] at hc
  have ht : ((O*V)ᵀ*W).trace = (Oᵀ*(W*Vᵀ)).trace := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Vᵀ (Oᵀ*W), Matrix.mul_assoc]
  rw [frobeniusSq_sub, frobeniusSq_sub, hnV, hnW, ht]
  change _ ≤ _
  linarith

end GRR01.RealFactorPolar


open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace GRR01.RealFactorPolar
variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

/-- Positive matrices have at most rank-many nonzero eigenvalues. -/
theorem posSemidef_trace_le_rank_norm (H : Matrix n n ℝ) (hH : H.PosSemidef) :
    H.trace ≤ (H.rank : ℝ) * ‖H‖ := by
  classical
  rw [hH.isHermitian.trace_eq_sum_eigenvalues]
  rw [← Finset.sum_filter_ne_zero]
  have he : ∀ i : n, hH.isHermitian.eigenvalues i ≤ ‖H‖ := by
    intro i
    let : Nonempty n := ⟨i⟩
    exact (Real.le_norm_self _).trans
      (spectrum.norm_le_norm_of_mem (hH.isHermitian.eigenvalues_mem_spectrum_real i))
  calc
    ∑ i ∈ Finset.univ.filter (fun i => hH.isHermitian.eigenvalues i ≠ 0),
        hH.isHermitian.eigenvalues i ≤
      ∑ _i ∈ Finset.univ.filter (fun i => hH.isHermitian.eigenvalues i ≠ 0), ‖H‖ :=
        Finset.sum_le_sum (fun i _ => he i)
    _ = (H.rank : ℝ) * ‖H‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, hH.isHermitian.rank_eq_card_non_zero_eigs]
      congr 1
      rw [Fintype.card_subtype]

omit [DecidableEq d] in
theorem frobeniusSq_le_rank_opNorm_sq (A : Matrix d n ℝ) :
    frobeniusSq A ≤ (A.rank : ℝ) * ‖A‖ ^ 2 := by
  have hp : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
  rw [frobeniusSq_eq_trace]
  calc
    (Aᵀ * A).trace ≤ ((Aᵀ * A).rank : ℝ) * ‖Aᵀ * A‖ := posSemidef_trace_le_rank_norm _ hp
    _ = (A.rank : ℝ) * ‖A‖ ^ 2 := by
      rw [Matrix.rank_transpose_mul_self]
      have hn := Matrix.l2_opNorm_conjTranspose_mul_self A
      simpa only [conjTranspose_eq_transpose_of_trivial,
          pow_two] using congrArg (fun t : ℝ => (A.rank : ℝ)*t) hn

omit [DecidableEq n] [Fintype d] [DecidableEq d] in
theorem matrix_rank_sub_le (A B : Matrix d n ℝ) : (A-B).rank ≤ A.rank+B.rank := by
  have hr : (A-B).mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range := by
    rintro x ⟨y, rfl⟩
    have hA : A.mulVecLin y ∈ A.mulVecLin.range ⊔ B.mulVecLin.range :=
      (show A.mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range from le_sup_left)
        (LinearMap.mem_range_self _ y)
    have hB : B.mulVecLin y ∈ A.mulVecLin.range ⊔ B.mulVecLin.range :=
      (show B.mulVecLin.range ≤ A.mulVecLin.range ⊔ B.mulVecLin.range from le_sup_right)
        (LinearMap.mem_range_self _ y)
    change (A-B) *ᵥ y ∈ _
    rw [Matrix.sub_mulVec]
    exact Submodule.sub_mem _ hA hB
  exact (Submodule.finrank_mono hr).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Exact real Gram square-root factor, including all deficient ranks. -/
def gramSqrt (V : Matrix d n ℝ) : Matrix n n ℝ := CFC.sqrt (Vᵀ * V)

omit [DecidableEq d] in
theorem gramSqrt_gram (V : Matrix d n ℝ) : (gramSqrt V)ᵀ * gramSqrt V = Vᵀ * V := by
  have hp : 0 ≤ Vᵀ * V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self V).nonneg
  change star (CFC.sqrt (Vᵀ * V)) * CFC.sqrt (Vᵀ * V) = Vᵀ * V
  rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hp]

omit [DecidableEq d] in
theorem gramSqrt_rank (V : Matrix d n ℝ) : (gramSqrt V).rank = V.rank := by
  rw [← Matrix.rank_transpose_mul_self (gramSqrt V), gramSqrt_gram, Matrix.rank_transpose_mul_self]

theorem threeRow_gramSqrt_difference_rank (V W : Matrix (Fin 3) n ℝ) :
    (gramSqrt V-gramSqrt W).rank ≤ 6 := by
  have hh := matrix_rank_sub_le (gramSqrt V) (gramSqrt W)
  rw [gramSqrt_rank, gramSqrt_rank] at hh
  have hV : V.rank ≤ 3 := by simpa using Matrix.rank_le_card_height V
  have hW : W.rank ≤ 3 := by simpa using Matrix.rank_le_card_height W
  omega

/-- The source's rank-six Frobenius-to-operator bridge, proved from the actual factors. -/
theorem threeRow_gramSqrt_frobenius_bound (V W : Matrix (Fin 3) n ℝ) :
    frobeniusSq (gramSqrt V-gramSqrt W) ≤ 6 * ‖gramSqrt V-gramSqrt W‖ ^ 2 := by
  calc
    _ ≤ ((gramSqrt V-gramSqrt W).rank : ℝ) * ‖gramSqrt V-gramSqrt W‖ ^ 2 :=
      frobeniusSq_le_rank_opNorm_sq _
    _ ≤ 6 * ‖gramSqrt V-gramSqrt W‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast threeRow_gramSqrt_difference_rank V W

/-- Actual three-row factors have one orthogonal map bounded by the Gram square-root distance. -/
theorem threeRow_orthogonal_gramSqrt_comparison (V W : Matrix (Fin 3) n ℝ) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧
      frobeniusSq (O*V-W) ≤ frobeniusSq (gramSqrt V-gramSqrt W) :=
  orthogonal_factor_comparison V W (gramSqrt V) (gramSqrt W)
    (gramSqrt_gram V).symm (gramSqrt_gram W).symm


omit [DecidableEq n] [DecidableEq d] in
theorem column_normSq_le_frobeniusSq (A : Matrix d n ℝ) (j : n) :
    ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2 ≤ frobeniusSq A := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [frobeniusSq]
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)

/-- Per-column O(3) error bounded by the actual square-root Gram factor distance. -/
theorem threeRow_orthogonal_column_gramSqrt_bound (V W : Matrix (Fin 3) n ℝ) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 ∧ ∀ j : n,
      ‖WithLp.toLp 2 (fun i => (O*V-W) i j)‖ ≤
        Real.sqrt (6 * ‖gramSqrt V-gramSqrt W‖ ^ 2) := by
  obtain ⟨O, hO, hF⟩ := threeRow_orthogonal_gramSqrt_comparison V W
  refine ⟨O, hO, fun j => Real.le_sqrt_of_sq_le ?_⟩
  exact (column_normSq_le_frobeniusSq (O*V-W) j).trans
    (hF.trans (threeRow_gramSqrt_frobenius_bound V W))

end GRR01.RealFactorPolar



/-! Case-specific transfer of the verified complex positive-square-root
Holder estimate to real vector Gram matrices. -/
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace GRR01.RealGramSqrtHolder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise embedding of a real matrix into complex matrices. -/
def complexify (M : Matrix n n ℝ) : Matrix n n ℂ := M.map Complex.ofReal
/-- Vector of the real parts of the complex Euclidean coordinates. -/
def reVec (z : EuclideanSpace ℂ n) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i => (z i).re)
/-- Vector of the imaginary parts of the complex Euclidean coordinates. -/
def imVec (z : EuclideanSpace ℂ n) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i => (z i).im)
/-- Isometric coordinate inclusion of a real vector into complex space. -/
def embedVec (x : EuclideanSpace ℝ n) : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i => (x i : ℂ))

omit [DecidableEq n] in
lemma complex_norm_split (z : EuclideanSpace ℂ n) :
    ‖z‖^2=‖reVec z‖^2+‖imVec z‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, reVec, imVec,
    Complex.sq_norm, Real.norm_eq_abs, sq_abs]
  simp only [Complex.normSq_apply, ← sq]
  rw [Finset.sum_add_distrib]

omit [DecidableEq n] in
lemma embed_norm (x : EuclideanSpace ℝ n) : ‖embedVec x‖=‖x‖ := by
  have hs : ‖embedVec x‖^2=‖x‖^2 := by
    simp [EuclideanSpace.norm_sq_eq, embedVec]
  nlinarith [norm_nonneg (embedVec x), norm_nonneg x]

lemma re_action (M : Matrix n n ℝ) (z : EuclideanSpace ℂ n) :
    reVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) z)=
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (reVec z) := by
  ext i
  change (∑ j, (M i j : ℂ)*z j).re=∑ j, M i j*(z j).re
  simp

lemma im_action (M : Matrix n n ℝ) (z : EuclideanSpace ℂ n) :
    imVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) z)=
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (imVec z) := by
  ext i
  change (∑ j, (M i j : ℂ)*z j).im=∑ j, M i j*(z j).im
  simp

lemma embed_action (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    embedVec (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) (embedVec x) := by
  ext i
  change (∑ j, M i j*x j : ℝ)=∑ j, (M i j : ℂ)*(x j : ℂ)
  simp

/-- Real matrices have exactly the same operator norm on real and complex
Euclidean spaces. This is proved by splitting the action into real/imaginary
parts, so no spectral-transfer assertion is assumed. -/
theorem complexify_norm (M : Matrix n n ℝ) : ‖complexify M‖=‖M‖ := by
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M)).opNorm_le_bound (norm_nonneg M)
    intro z
    have hr := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (reVec z)
    have hi := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (imVec z)
    rw [← Matrix.cstar_norm_def] at hr hi
    have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    have hi2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
    have hout := complex_norm_split (Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) z)
    rw [re_action,im_action] at hout
    have hin := complex_norm_split z
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) z‖^2 ≤ (‖M‖*‖z‖)^2 := by
      calc
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (reVec z)‖^2+
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (imVec z)‖^2 := hout
        _ ≤ (‖M‖*‖reVec z‖)^2+(‖M‖*‖imVec z‖)^2 := add_le_add hr2 hi2
        _ = ‖M‖^2*(‖reVec z‖^2+‖imVec z‖^2) := by ring
        _ = (‖M‖*‖z‖)^2 := by rw [← hin]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · rw [Matrix.cstar_norm_def]
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound (norm_nonneg (complexify M))
    intro x
    calc
      _ = ‖embedVec (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)‖ := (embed_norm _).symm
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M) (embedVec x)‖ := by rw [embed_action]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M)‖*‖embedVec x‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (complexify M)).le_opNorm _
      _ = ‖complexify M‖*‖x‖ := by rw [← Matrix.cstar_norm_def,embed_norm]

omit [DecidableEq n] in
lemma complexify_mul (A B : Matrix n n ℝ) : complexify (A*B)=complexify A*complexify B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype n] [DecidableEq n] in
lemma complexify_sub (A B : Matrix n n ℝ) : complexify (A-B)=complexify A-complexify B := by
  ext i j
  simp [complexify]

omit [Fintype n] [DecidableEq n] in
lemma complexify_star (A : Matrix n n ℝ) : complexify Aᴴ=(complexify A)ᴴ := by
  ext i j
  simp [complexify, conjTranspose]

omit [Fintype n] [DecidableEq n] in
theorem complexify_nonneg [Finite n] (A : Matrix n n ℝ) (hA : 0 ≤ A) : 0 ≤ complexify A := by
  classical
  let := Fintype.ofFinite n
  let S := CFC.sqrt A
  have hS : 0 ≤ S := CFC.sqrt_nonneg A
  have hs : Sᴴ=S := hS.isSelfAdjoint.star_eq
  have hfac : (complexify S)ᴴ*complexify S=complexify A := by
    rw [← complexify_star,← complexify_mul,hs]
    congr 1
    exact CFC.sqrt_mul_sqrt_self A hA
  rw [← hfac]
  exact (Matrix.posSemidef_conjTranspose_mul_self (complexify S)).nonneg

theorem complexify_sqrt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : 0 ≤ A) :
    open scoped Classical in complexify (CFC.sqrt A)=CFC.sqrt (complexify A) := by
  classical
  symm
  apply CFC.sqrt_unique
  · rw [← complexify_mul,CFC.sqrt_mul_sqrt_self A hA]
  · exact complexify_nonneg _ (CFC.sqrt_nonneg A)

/-- The actual rank-free real positive-square-root estimate used by DRE14
Eq14.11. Nonempty is only for the complex matrix algebra's norm-one instance;
the empty Gram has zero error. -/
theorem real_sqrt_holder [Nonempty n] (A B : Matrix n n ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖CFC.sqrt A-CFC.sqrt B‖ ≤ Real.sqrt ‖A-B‖ := by
  have h := C110.SingleStrength.sqrt_holder (complexify A) (complexify B)
    (complexify_nonneg A hA) (complexify_nonneg B hB)
  rw [← complexify_sqrt A hA,← complexify_sqrt B hB,← complexify_sub,
    complexify_norm,← complexify_sub,complexify_norm] at h
  exact h

end GRR01.RealGramSqrtHolder


/-! DRE14 Eq14.11: actual rank-uniform O(3) factor alignment from Gram error.
This is the orthogonal branch; determinant +1 and the physical SU(2) lift
remain separate obligations and are not inferred here. -/
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace GRR01.OrthogonalGramRecovery
open GRR01.RealFactorPolar GRR01.RealGramSqrtHolder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_factor_gram_error [Nonempty ι]
    (V W : Matrix (Fin 3) ι ℝ) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O=1 ∧ ∀ j : ι,
      ‖WithLp.toLp 2 (fun i => (O*V-W) i j)‖ ≤ Real.sqrt (6*‖Vᵀ*V-Wᵀ*W‖) := by
  have hV : 0 ≤ Vᵀ*V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self V).nonneg
  have hW : 0 ≤ Wᵀ*W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self W).nonneg
  have hh := real_sqrt_holder (Vᵀ*V) (Wᵀ*W) hV hW
  change ‖gramSqrt V-gramSqrt W‖ ≤ Real.sqrt ‖Vᵀ*V-Wᵀ*W‖ at hh
  have hsq : ‖gramSqrt V-gramSqrt W‖^2 ≤ ‖Vᵀ*V-Wᵀ*W‖ := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at h
  obtain ⟨O,hO,hcol⟩ := threeRow_orthogonal_column_gramSqrt_bound V W
  refine ⟨O,hO,fun j => (hcol j).trans ?_⟩
  apply Real.sqrt_le_sqrt
  linarith

omit [DecidableEq ι] in
/-- The exact source sqrt(6Eb) column estimate. No desired alignment premise. -/
theorem orthogonal_factor_entry_budget [Nonempty ι]
    (V W : Matrix (Fin 3) ι ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hentry : ∀ i j, |(Vᵀ * V - Wᵀ * W) i j| ≤ b) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O=1 ∧ ∀ j : ι,
      ‖WithLp.toLp 2 (fun i => (O*V-W) i j)‖ ≤ Real.sqrt (6*(Fintype.card ι : ℝ)*b) := by
  classical
  have hnorm := GRR01.RawVectorGram.entrywise_operator_bound (Vᵀ*V-Wᵀ*W) b hb hentry
  obtain ⟨O,hO,hcol⟩ := orthogonal_factor_gram_error V W
  refine ⟨O,hO,fun j => (hcol j).trans ?_⟩
  apply Real.sqrt_le_sqrt
  nlinarith

end GRR01.OrthogonalGramRecovery


/-! Exact operator metric for the source's real quaternion coordinates. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GRR01.QuaternionGainDistance
open AbphLean.GRR01.QuaternionMirror

/-- Coordinatewise quaternion difference used by the gain-distance estimate. -/
def difference (p q : RQuat) : RQuat :=
  ⟨p.s-q.s,p.x-q.x,p.y-q.y,p.z-q.z⟩

theorem toMatrix_difference (p q : RQuat) :
    toMatrix (difference p q)=toMatrix p-toMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext
    all_goals simp [toMatrix,difference,GRR01.Kramers.qMatrix,
      Complex.mul_re,Complex.mul_im,sub_eq_add_neg,add_comm]

lemma toMatrix_realScalar (r : ℝ) :
    toMatrix (⟨r,0,0,0⟩ : RQuat)=(r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix,GRR01.Kramers.qMatrix]

theorem normSq_nonneg (p : RQuat) : 0 ≤ normSq p := by
  unfold AbphLean.GRR01.QuaternionMirror.normSq
  positivity

/-- The operator metric is exactly the Euclidean quaternion-coordinate metric,
not an entrywise or supplied-norm surrogate. -/
theorem toMatrix_norm_sq (p : RQuat) : ‖toMatrix p‖^2=normSq p := by
  calc
    _ = ‖(toMatrix p)ᴴ*toMatrix p‖ := by
      simpa only [pow_two] using (Matrix.l2_opNorm_conjTranspose_mul_self (toMatrix p)).symm
    _ = ‖toMatrix (⟨normSq p,0,0,0⟩ : RQuat)‖ := by
      rw [← toMatrix_mirror,← toMatrix_mulQ,mulQ_mirror_left]
    _ = normSq p := by
      rw [toMatrix_realScalar,norm_smul,norm_one,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg p)]

lemma vector_dot_eq_norm_sq (v : Fin 3 → ℝ) :
    dotProduct v v=‖WithLp.toLp 2 v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct,pow_two]

/-- The source scalar-plus-vector gain error is an actual complex2×2 block
operator bound, ready for the assembled physical Gram endpoint. -/
theorem gain_error_from_coordinates (p q : RQuat) :
    ‖toMatrix p-toMatrix q‖ ≤ |p.s-q.s|+
      ‖WithLp.toLp 2 (fun k => imag p k-imag q k)‖ := by
  have hsq := toMatrix_norm_sq (difference p q)
  rw [toMatrix_difference] at hsq
  have hcoord : normSq (difference p q)=(p.s-q.s)^2+
      ‖WithLp.toLp 2 (fun k => imag p k-imag q k)‖^2 := by
    rw [← vector_dot_eq_norm_sq]
    simp [AbphLean.GRR01.QuaternionMirror.normSq,difference,imag,dotProduct,Fin.sum_univ_succ]
    ring
  rw [hcoord] at hsq
  apply (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  nlinarith [sq_abs (p.s-q.s),abs_nonneg (p.s-q.s),
    norm_nonneg (WithLp.toLp 2 (fun k => imag p k-imag q k))]

end GRR01.QuaternionGainDistance

noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu.BaseTranscript
open AbphLean.GRR01.QuaternionMirror (RQuat imag ofScalarVector
    imag_ofScalarVector ofScalarVector_s toMatrix)
open GRR01.OrthogonalGramRecovery
open GRR01.QuaternionGainDistance
open AbphLean.GRR01.HolonomyReduction (QMat)

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Printed q0, in the actual normalized transcript budget b = 16Ngτ. -/
def orthogonalBudget (S : NativeMenu k p) : ℝ :=
  gainBudget S + Real.sqrt (6*(EdgeCount k : ℝ)*gainBudget S)

/-- Allowed error in aligning the reconstructed imaginary vectors. -/
def vectorAlignmentBudget (S : NativeMenu k p) : ℝ :=
  Real.sqrt (6*(EdgeCount k : ℝ)*gainBudget S)

/-- Quaternion candidate whose imaginary vector is rotated by the given matrix. -/
def rotatedCandidate (R : S.BaseTranscript) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (i : NonanchorId k) : RQuat :=
  ofScalarVector (R.normalizedCandidate i).s (O *ᵥ imag (R.normalizedCandidate i))

/-- The actual rank-uniform Procrustes comparison: common real O(3) factor
    from the pinned polar/Gram theorem and the actual normalized operator
    budget. No measured or true singular-value floor, rank, or properness. -/
theorem normalized_factor_orthogonal_alignment (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O = 1 ∧ ∀ j : NonanchorId k,
      ‖WithLp.toLp 2 (fun i => (O * R.normalizedImagFactor - S.trueVectorFactor) i j)‖ ≤
        vectorAlignmentBudget S := by
  let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
  obtain ⟨O,hO,hcol⟩ := orthogonal_factor_gram_error R.normalizedImagFactor S.trueVectorFactor
  refine ⟨O,hO,?_⟩
  intro j
  unfold vectorAlignmentBudget
  refine (hcol j).trans (Real.sqrt_le_sqrt ?_)
  calc
    _ ≤ 6*((EdgeCount k : ℝ)*gainBudget S) :=
      mul_le_mul_of_nonneg_left (R.normalized_factor_operator_budget hg) (by norm_num)
    _ = _ := by ring

/-- The coordinate metric is the complex 2×2 operator metric of the actual
    gain, through the verified quaternion norm identity. -/
theorem rotated_gain_error_bound (R : S.BaseTranscript) (hg : normalizationGate S)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (i : NonanchorId k) (γ : ℝ)
    (hvec : ‖WithLp.toLp 2 (fun a => (O * R.normalizedImagFactor - S.trueVectorFactor) a i)‖ ≤ γ) :
    ‖toMatrix (R.rotatedCandidate O i) - S.anchorGain (edgeL i) (edgeR i)‖ ≤
      gainBudget S + γ := by
  rw [← S.anchorCoordinates_readback i]
  apply (gain_error_from_coordinates _ _).trans
  refine add_le_add ((R.normalized_family_error hg).2.1 i) ?_
  have hc : (fun a => imag (R.rotatedCandidate O i) a-imag (S.anchorCoordinates i) a) =
      fun a => (O * R.normalizedImagFactor - S.trueVectorFactor) a i := by
    funext a
    simp [rotatedCandidate,Matrix.mulVec,dotProduct,Matrix.mul_apply,
      normalizedImagFactor,NativeMenu.trueVectorFactor]
  rw [hc]
  exact hvec

/-- Printed q0 from the actual one-strength decoded gains, before the
    mirror decision. A common O(3) action may be improper. -/
theorem normalized_gain_orthogonal_budget (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O = 1 ∧
    ∀ i, ‖toMatrix (R.rotatedCandidate O i) - S.anchorGain (edgeL i) (edgeR i)‖ ≤
      orthogonalBudget S := by
  obtain ⟨O,hO,he⟩ := R.normalized_factor_orthogonal_alignment hg
  exact ⟨O,hO,fun i => R.rotated_gain_error_bound hg O i _ (he i)⟩

end C110.SingleStrength.NativeMenu.BaseTranscript

/-! DRE14 §4: a maximum-volume pivot selected from the actual finite
three-row matrix. Repeated-index tuples are included, so E<3 is handled
without an artificial full-rank assumption. -/
noncomputable section
open Matrix
namespace GRR01.MaximumVolumePivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual matrix of three selected columns, in tuple order. -/
def pivot (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι) : Matrix (Fin 3) (Fin 3) ℝ :=
  V.submatrix id t

/-- Absolute determinant of the three selected pivot columns. -/
def volume (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι) : ℝ := |(pivot V t).det|

/-- Condition that a selected triple maximizes absolute determinant over all triples. -/
def IsMaximumVolume (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι) : Prop :=
  ∀ u : Fin 3 → ι, volume V u ≤ volume V t

omit [DecidableEq ι] [Fintype ι] in
lemma exists_maxTuple [Finite ι] (V : Matrix (Fin 3) ι ℝ) [Nonempty ι] :
    ∃ t : Fin 3 → ι, IsMaximumVolume V t := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3 → ι))
    (volume V) Finset.univ_nonempty
  exact ⟨t, fun u => ht u (Finset.mem_univ u)⟩

/-- A finite exhaustive maximum, using only V and no supplied seed. -/
def maxTuple (V : Matrix (Fin 3) ι ℝ) [Nonempty ι] : Fin 3 → ι :=
  Classical.choose (exists_maxTuple V)

omit [DecidableEq ι] in
lemma maxTuple_isMaximum (V : Matrix (Fin 3) ι ℝ) [Nonempty ι] :
    IsMaximumVolume V (maxTuple V) := Classical.choose_spec (exists_maxTuple V)

/-- The empty data branch has zero maximum volume. -/
def maximumVolume (V : Matrix (Fin 3) ι ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι then volume V (@maxTuple ι _ V h) else 0

omit [DecidableEq ι] in
lemma maxTuple_volume (V : Matrix (Fin 3) ι ℝ) [Nonempty ι] :
    volume V (maxTuple V) = maximumVolume V := by
  classical
  simp [maximumVolume]

omit [DecidableEq ι] in
lemma maximumVolume_nonneg (V : Matrix (Fin 3) ι ℝ) : 0 ≤ maximumVolume V := by
  classical
  unfold maximumVolume
  split_ifs <;> simp [volume]

omit [DecidableEq ι] in
lemma maximumVolume_empty (V : Matrix (Fin 3) ι ℝ) (hE : Fintype.card ι = 0) :
    maximumVolume V = 0 := by
  classical
  have hno : ¬ Nonempty ι := by
    simpa [Fintype.card_eq_zero_iff] using hE
  simp [maximumVolume, hno]

omit [Fintype ι] [DecidableEq ι] in
lemma pivot_updateCol (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι) (k : Fin 3) (j : ι) :
    (pivot V t).updateCol k (V.col j) = pivot V (Function.update t k j) := by
  ext r s
  by_cases hs : s = k
  · subst s; simp [pivot]
  · simp [pivot, hs]

/-- Literal inverse-pivot coordinates. -/
def coefficients (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι) (j : ι) : Fin 3 → ℝ :=
  (pivot V t)⁻¹ *ᵥ V.col j

omit [Fintype ι] [DecidableEq ι] in
lemma reconstruction (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι)
    (hdet : (pivot V t).det ≠ 0) (j : ι) :
    pivot V t *ᵥ coefficients V t j = V.col j := by
  unfold coefficients
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

omit [Fintype ι] [DecidableEq ι] in
/-- Cramer's rule and finite maximum volume derive the entry bound. -/
theorem coefficients_entry_le_one (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι)
    (hmax : IsMaximumVolume V t) (hdet : (pivot V t).det ≠ 0)
    (j : ι) (k : Fin 3) : |coefficients V t j k| ≤ 1 := by
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer
    (pivot V t) (V.col j) (isUnit_iff_ne_zero.mpr hdet)) k
  have hcr' : (pivot V t).det * coefficients V t j k =
      (pivot V (Function.update t k j)).det := by
    simpa only [coefficients, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, pivot_updateCol] using hcr
  have hbound := hmax (Function.update t k j)
  change |(pivot V (Function.update t k j)).det| ≤ |(pivot V t).det| at hbound
  rw [← hcr', abs_mul] at hbound
  have hpos : 0 < |(pivot V t).det| := abs_pos.mpr hdet
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- The norm here is the Euclidean norm, not the Pi sup norm. -/
theorem coefficients_euclidean_norm_le_sqrt_three
    (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι)
    (hmax : IsMaximumVolume V t) (hdet : (pivot V t).det ≠ 0) (j : ι) :
    ‖(WithLp.toLp 2 (coefficients V t j) : EuclideanSpace ℝ (Fin 3))‖ ≤ Real.sqrt 3 := by
  have hsq : ‖(WithLp.toLp 2 (coefficients V t j) : EuclideanSpace ℝ (Fin 3))‖^2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _k : Fin 3, (1 : ℝ) := Finset.sum_le_sum (by
        intro k _
        have hk := coefficients_entry_le_one V t hmax hdet j k
        change ‖coefficients V t j k‖^2 ≤ 1
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (coefficients V t j k)])
      _ = 3 := by simp
  exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr hsq

omit [DecidableEq ι] in
/-- The source's coefficient bounds and reconstruction for the actually
selected maximum tuple. No seed or coefficient certificate is a premise. -/
theorem actual_maximum_pivot_control (V : Matrix (Fin 3) ι ℝ) [Nonempty ι]
    (hvol : maximumVolume V ≠ 0) :
    (∀ j, pivot V (maxTuple V) *ᵥ coefficients V (maxTuple V) j = V.col j) ∧
    (∀ j k, |coefficients V (maxTuple V) j k| ≤ 1) ∧
    (∀ j, ‖(WithLp.toLp 2 (coefficients V (maxTuple V) j) :
      EuclideanSpace ℝ (Fin 3))‖ ≤ Real.sqrt 3) := by
  have hdet : (pivot V (maxTuple V)).det ≠ 0 := by
    intro h
    apply hvol
    rw [← maxTuple_volume, volume, h, abs_zero]
  exact ⟨reconstruction V _ hdet,
    coefficients_entry_le_one V _ (maxTuple_isMaximum V) hdet,
    coefficients_euclidean_norm_le_sqrt_three V _ (maxTuple_isMaximum V) hdet⟩

omit [DecidableEq ι] in
/-- The Euclidean coefficient interface used by the reflection fallback. -/
theorem actual_maximum_pivot_euclidean (V : Matrix (Fin 3) ι ℝ) [Nonempty ι]
    (hvol : maximumVolume V ≠ 0) :
    ∀ j, ∃ c : EuclideanSpace ℝ (Fin 3),
      (pivot V (maxTuple V)).toEuclideanLin c = WithLp.toLp 2 (V.col j) ∧
      ‖c‖ ≤ Real.sqrt 3 := by
  intro j
  have h := actual_maximum_pivot_control V hvol
  refine ⟨WithLp.toLp 2 (coefficients V (maxTuple V) j), ?_, h.2.2 j⟩
  ext k
  exact congrFun (h.1 j) k

omit [DecidableEq ι] in
/-- All columns are selected from V, including zero-volume and E<3 branches. -/
lemma maximumVolume_zero_iff (V : Matrix (Fin 3) ι ℝ) :
    maximumVolume V = 0 ↔ ∀ t : Fin 3 → ι, (pivot V t).det = 0 := by
  classical
  constructor
  · intro hz t
    let : Nonempty ι := ⟨t 0⟩
    have h := maxTuple_isMaximum V t
    rw [maxTuple_volume, hz] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · intro hall
    unfold maximumVolume
    split_ifs with h
    · simp [volume, hall]
    · rfl

omit [DecidableEq ι] in
/-- Zero actual maximum volume forces vector rank at most two; no rank
certificate is assumed. The proof extracts an independent triple if rank=3. -/
theorem rank_le_two_of_maximumVolume_zero (V : Matrix (Fin 3) ι ℝ)
    (hvol : maximumVolume V = 0) : V.rank ≤ 2 := by
  have hall := (maximumVolume_zero_iff V).mp hvol
  have hle : V.rank ≤ 3 := by simpa using Matrix.rank_le_card_height V
  by_contra! hgt
  have hrank : V.rank = 3 := by omega
  have hspanrank : Module.finrank ℝ (Submodule.span ℝ (Set.range V.col)) = 3 := by
    rwa [← Matrix.rank_eq_finrank_span_cols]
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range V.col)
  rw [hspanrank] at hex
  obtain ⟨f, hf, _, hli⟩ := hex
  choose t ht using hf
  have hliP : LinearIndependent ℝ (pivot V t).col := by
    have heq : (pivot V t).col = f := by
      funext k
      exact ht k
    rwa [heq]
  have hunit : IsUnit (pivot V t) := Matrix.linearIndependent_col_iff_isUnit.mp hliP
  have hdet : (pivot V t).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (pivot V t)).mp hunit)
  exact hdet (hall t)

omit [DecidableEq ι] in
/-- Rank at most two also makes every three-column determinant vanish. -/
theorem maximumVolume_zero_of_rank_le_two (V : Matrix (Fin 3) ι ℝ)
    (hrank : V.rank ≤ 2) : maximumVolume V = 0 := by
  apply (maximumVolume_zero_iff V).mpr
  intro t
  by_contra hdet
  have hfull : (pivot V t).rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hsub : (pivot V t).rank ≤ V.rank := Matrix.rank_submatrix_le V id t
  omega

omit [DecidableEq ι] in
lemma maximumVolume_zero_iff_rank_le_two (V : Matrix (Fin 3) ι ℝ) :
    maximumVolume V = 0 ↔ V.rank ≤ 2 :=
  ⟨rank_le_two_of_maximumVolume_zero V, maximumVolume_zero_of_rank_le_two V⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero pivot uses three distinct actual columns. -/
lemma pivot_tuple_injective (V : Matrix (Fin 3) ι ℝ) (t : Fin 3 → ι)
    (hdet : (pivot V t).det ≠ 0) : Function.Injective t := by
  have hinj := (Matrix.linearIndependent_cols_of_det_ne_zero hdet).injective
  intro a b hab
  apply hinj
  simp only [pivot, Matrix.col_apply', Matrix.submatrix_apply, id_eq, hab]

omit [DecidableEq ι] in
/-- In particular fewer than three input columns have zero maximum volume. -/
theorem maximumVolume_zero_of_card_lt_three (V : Matrix (Fin 3) ι ℝ)
    (hE : Fintype.card ι < 3) : maximumVolume V = 0 := by
  apply (maximumVolume_zero_iff V).mpr
  intro t
  have hnot : ¬ Function.Injective t := by
    intro ht
    have hc := Fintype.card_le_of_injective t ht
    simp only [Fintype.card_fin] at hc
    omega
  have hnotli : ¬ LinearIndependent ℝ (pivot V t).col := by
    intro hli
    have hliinj := hli.injective
    apply hnot
    intro a b hab
    apply hliinj
    simp only [pivot, Matrix.col_apply', Matrix.submatrix_apply, id_eq, hab]
  exact Matrix.det_eq_zero_of_not_linearIndependent_cols hnotli

omit [DecidableEq ι] in
/-- A nonzero direction perpendicular to every actual column exists at
zero maximum volume, including E=0 and all E<3. -/
theorem exists_perpendicular_of_maximumVolume_zero (V : Matrix (Fin 3) ι ℝ)
    (hvol : maximumVolume V = 0) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ j : ι, dotProduct (V.col j) n = 0 := by
  classical
  have hrank := rank_le_two_of_maximumVolume_zero V hvol
  have hnotinj : ¬ Function.Injective Vᵀ.mulVecLin := by
    intro hi
    have hdim := LinearMap.finrank_range_of_inj hi
    have heq : Vᵀ.rank = 3 := by
      simpa only [Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hdim
    rw [Matrix.rank_transpose] at heq
    omega
  have hk : Vᵀ.mulVecLin.ker ≠ ⊥ := by
    intro heq
    exact hnotinj (LinearMap.ker_eq_bot.mp heq)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨n, hn0, fun j => ?_⟩
  have hz : Vᵀ *ᵥ n = 0 := hn
  exact congrFun hz j

end GRR01.MaximumVolumePivot


open Matrix
noncomputable section
namespace GRR01.ProperReflectionFallback
/-- Real three-dimensional Euclidean space of imaginary quaternion vectors. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Householder matrix associated with the chosen real normal vector. -/
def householder (u : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (2 : ℝ) • vecMulVec (fun i => u i) (fun i => u i)

lemma unit_sum_sq (u : R3) (hu : ‖u‖ = 1) :
    ∑ i, u i * u i = 1 := by
  calc
    (∑ i, u i * u i) = inner ℝ u u := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    _ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num

lemma householder_transpose (u : R3) : (householder u)ᵀ = householder u := by
  ext i j
  simp [householder, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm,
    Matrix.one_apply, eq_comm]

lemma householder_orthogonal (u : R3) (hu : ‖u‖ = 1) :
    (householder u)ᵀ * householder u = 1 := by
  rw [householder_transpose]
  have hs := unit_sum_sq u hu
  ext i j
  simp only [Matrix.mul_apply, householder, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  simp_rw [mul_sub, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one]
  have hf : ∑ x : Fin 3, 2 * (u i * u x) * (2 * (u x * u j)) =
      4 * u i * u j * ∑ x : Fin 3, u x * u x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hf, hs]
  split_ifs <;> ring

lemma householder_det (u : R3) (hu : ‖u‖ = 1) : (householder u).det = -1 := by
  have hs := unit_sum_sq u hu
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.succ_one_eq_two] at hs
  have hd : (householder u).det = 1 - 2 * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) := by
    simp [Matrix.det_fin_three, householder, Matrix.vecMulVec_apply]
    ring
  rw [hd]
  nlinarith [hs]

lemma householder_apply (u v : R3) :
    (householder u).toEuclideanLin v = v - (2 * inner ℝ u v) • u := by
  ext i
  simp only [householder, map_sub, toLpLin_one, map_smul, LinearMap.sub_apply,
      LinearMap.id_coe, id_eq, LinearMap.smul_apply, toLpLin_apply, PiLp.sub_apply,
      PiLp.smul_apply, mulVec, dotProduct, vecMulVec_apply, smul_eq_mul, Finset.mul_sum,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, sub_right_inj];
    apply Finset.sum_congr rfl
  intro j hj
  ring

lemma householder_move (u v : R3) (hu : ‖u‖ = 1) :
    ‖(householder u).toEuclideanLin v - v‖ = 2 * |inner ℝ u v| := by
  rw [householder_apply]
  have hv : v - (2 * inner ℝ u v) • u - v = -(2 * inner ℝ u v) • u := by module
  rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
  norm_num

/-- Actual least left singular direction: the transpose norm is minimized
on the unit sphere. This is the variational definition; no SVD witness is assumed. -/
lemma exists_least_left_normal (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ u : R3, ‖u‖ = 1 ∧ ∀ x : R3, ‖x‖ = 1 →
      ‖Pᵀ.toEuclideanLin u‖ ≤ ‖Pᵀ.toEuclideanLin x‖ := by
  have hn : (Metric.sphere (0 : R3) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : R3) 1).exists_isMinOn hn
    (Pᵀ.toEuclideanLin.toContinuousLinearMap.continuous.norm.continuousOn)
  refine ⟨u, by simpa using hu, ?_⟩
  intro x hx
  exact hmin (by simpa using hx)

/-- Chosen left normal realizing the least-stretch direction of the pivot. -/
def leastLeftNormal (P : Matrix (Fin 3) (Fin 3) ℝ) : R3 :=
  (exists_least_left_normal P).choose

/-- Least left singular value measuring the pivot's weakest direction. -/
def leastLeftSingularValue (P : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ‖Pᵀ.toEuclideanLin (leastLeftNormal P)‖

lemma leastLeftNormal_unit (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖leastLeftNormal P‖ = 1 := (exists_least_left_normal P).choose_spec.1

lemma leastLeftSingularValue_min (P : Matrix (Fin 3) (Fin 3) ℝ)
    (x : R3) (hx : ‖x‖ = 1) :
    leastLeftSingularValue P ≤ ‖Pᵀ.toEuclideanLin x‖ :=
  (exists_least_left_normal P).choose_spec.2 x hx

lemma inner_matrix_apply (P : Matrix (Fin 3) (Fin 3) ℝ) (u c : R3) :
    inner ℝ u (P.toEuclideanLin c) = inner ℝ (Pᵀ.toEuclideanLin u) c := by
  change inner ℝ u (P.toEuclideanLin c) = inner ℝ (Pᴴ.toEuclideanLin u) c
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

/-- The exact DRE14 column movement bound follows from genuine pivot coordinates.
The coefficient norm is the maximum-volume worker's intermediary result. -/
lemma selected_pivot_reflection_move (P : Matrix (Fin 3) (Fin 3) ℝ) (c : R3)
    (hc : ‖c‖ ≤ Real.sqrt 3) :
    ‖(householder (leastLeftNormal P)).toEuclideanLin (P.toEuclideanLin c) -
      P.toEuclideanLin c‖ ≤ 2 * Real.sqrt 3 * leastLeftSingularValue P := by
  rw [householder_move _ _ (leastLeftNormal_unit P), inner_matrix_apply]
  have hi := norm_inner_le_norm (𝕜 := ℝ) (Pᵀ.toEuclideanLin (leastLeftNormal P)) c
  rw [Real.norm_eq_abs] at hi
  have hs : 0 ≤ leastLeftSingularValue P := norm_nonneg _
  change |inner ℝ (Pᵀ.toEuclideanLin (leastLeftNormal P)) c| ≤
    leastLeftSingularValue P * ‖c‖ at hi
  nlinarith

lemma orthogonal_norm (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) (x : R3) :
    ‖O.toEuclideanLin x‖ = ‖x‖ := by
  have hi : inner ℝ (O.toEuclideanLin x) (O.toEuclideanLin x) = inner ℝ x x := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℝ x ((Oᵀ.toEuclideanLin ∘ₗ O.toEuclideanLin) x) = _
    rw [← Matrix.toLpLin_mul_same, hO]
    simp
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (O.toEuclideanLin x), norm_nonneg x]

lemma orthogonal_det_cases (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) :
    O.det = 1 ∨ O.det = -1 := by
  have hd := congrArg Matrix.det hO
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hp : (O.det - 1) * (O.det + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h | h
  · left; linarith
  · right; linarith

/-- Correct any improper alignment with a concrete improper orthogonal reflection. -/
lemma proper_alignment_of_reflection {n : Type*} (v w : n → R3)
    (O F : Matrix (Fin 3) (Fin 3) ℝ) (q cost : ℝ)
    (hO : Oᵀ * O = 1) (hF : Fᵀ * F = 1) (hFd : F.det = -1)
    (hcost : 0 ≤ cost)
    (halign : ∀ e, ‖O.toEuclideanLin (v e) - w e‖ ≤ q)
    (hmove : ∀ e, ‖F.toEuclideanLin (v e) - v e‖ ≤ cost) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ e, ‖R.toEuclideanLin (v e) - w e‖ ≤ q + cost := by
  rcases orthogonal_det_cases O hO with hd | hd
  · exact ⟨O, hO, hd, fun e => (halign e).trans (le_add_of_nonneg_right hcost)⟩
  · refine ⟨O * F, ?_, by rw [Matrix.det_mul, hd, hFd]; norm_num, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO,
        Matrix.one_mul, hF]
    · intro e
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      calc
        ‖O.toEuclideanLin (F.toEuclideanLin (v e)) - w e‖ ≤
            ‖O.toEuclideanLin (F.toEuclideanLin (v e)) - O.toEuclideanLin (v e)‖ +
              ‖O.toEuclideanLin (v e) - w e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖F.toEuclideanLin (v e) - v e‖ +
              ‖O.toEuclideanLin (v e) - w e‖ := by
          rw [← map_sub, orthogonal_norm O hO]
        _ ≤ cost + q := add_le_add (hmove e) (halign e)
        _ = q + cost := add_comm _ _

/-- A true rank≤2 candidate admits a unit perpendicular normal even when
there are zero columns or fewer than three columns. -/
lemma exists_unit_normal_of_rank_le_two {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix (Fin 3) n ℝ) (hV : V.rank ≤ 2) :
    ∃ u : R3, ‖u‖ = 1 ∧ ∀ x : EuclideanSpace ℝ n,
      inner ℝ u (V.toEuclideanLin x) = 0 := by
  let K := V.toEuclideanLin.range
  have hK : Module.finrank ℝ K ≤ 2 := by
    rwa [Matrix.rank_eq_finrank_range_toLin V
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun n ℝ).toBasis] at hV
  have hdim := K.finrank_add_finrank_orthogonal
  have hdim3 : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = 3 := by
    simpa using hdim
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h] at hdim3
    simp at hdim3
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : R3 := ‖z‖⁻¹ • z
  have hzNorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hzNorm]
  refine ⟨u, hu, ?_⟩
  intro x
  have hi : inner ℝ z (V.toEuclideanLin x) = 0 :=
    K.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ x) hz
  simp [u, inner_smul_left, hi]

lemma rank_le_two_reflection {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix (Fin 3) n ℝ) (hV : V.rank ≤ 2) :
    ∃ F : Matrix (Fin 3) (Fin 3) ℝ, Fᵀ * F = 1 ∧ F.det = -1 ∧
      ∀ x : EuclideanSpace ℝ n, F.toEuclideanLin (V.toEuclideanLin x) =
        V.toEuclideanLin x := by
  obtain ⟨u, hu, hi⟩ := exists_unit_normal_of_rank_le_two V hV
  refine ⟨householder u, householder_orthogonal u hu, householder_det u hu, ?_⟩
  intro x
  rw [householder_apply, hi]
  simp

/-- A column of the real factor viewed as a Euclidean three-vector. -/
def column {n : Type*} (V : Matrix (Fin 3) n ℝ) (e : n) : R3 :=
  WithLp.toLp 2 (V.col e)

lemma column_eq_single {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix (Fin 3) n ℝ) (e : n) :
    column V e = V.toEuclideanLin (EuclideanSpace.single e 1) := by
  ext i
  simp [column, Matrix.toLpLin_apply]

/-- Literal fallback cost of DRE14 Eq14.12 after a selected maximum-volume
pivot supplies its derived coefficient bound. Both F and the proper R are constructed. -/
lemma proper_alignment_of_pivot_coordinates {n : Type*}
    (V W : Matrix (Fin 3) n ℝ) (O P : Matrix (Fin 3) (Fin 3) ℝ) (q0 : ℝ)
    (hO : Oᵀ * O = 1)
    (halign : ∀ e, ‖O.toEuclideanLin (column V e) - column W e‖ ≤ q0)
    (hcoeff : ∀ e, ∃ c : R3, P.toEuclideanLin c = column V e ∧ ‖c‖ ≤ Real.sqrt 3) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ e, ‖R.toEuclideanLin (column V e) - column W e‖ ≤
        q0 + 2 * Real.sqrt 3 * leastLeftSingularValue P := by
  let u := leastLeftNormal P
  refine proper_alignment_of_reflection (column V) (column W) O (householder u)
    q0 (2 * Real.sqrt 3 * leastLeftSingularValue P) hO
    (householder_orthogonal u (leastLeftNormal_unit P))
    (householder_det u (leastLeftNormal_unit P))
    (by unfold leastLeftSingularValue; positivity) halign ?_
  intro e
  obtain ⟨c, hc, hn⟩ := hcoeff e
  rw [← hc]
  exact selected_pivot_reflection_move P c hn

/-- Lower rank needs no pivot and pays zero. Empty column sets are included. -/
lemma proper_alignment_of_rank_le_two {n : Type*} [Fintype n]
    (V W : Matrix (Fin 3) n ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) (q0 : ℝ)
    (hV : V.rank ≤ 2) (hO : Oᵀ * O = 1)
    (halign : ∀ e, ‖O.toEuclideanLin (column V e) - column W e‖ ≤ q0) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ e, ‖R.toEuclideanLin (column V e) - column W e‖ ≤ q0 := by
  classical
  obtain ⟨F, hF, hd, hfix⟩ := rank_le_two_reflection V hV
  have hf : ∀ e, ‖F.toEuclideanLin (column V e) - column V e‖ ≤ 0 := by
    intro e
    rw [column_eq_single, hfix]
    simp
  simpa using proper_alignment_of_reflection (column V) (column W) O F q0 0
    hO hF hd (le_refl 0) halign hf

/-- Fewer than three columns, including E=0, necessarily use the zero-cost branch. -/
lemma proper_alignment_of_fewer_than_three_columns {n : Type*} [Fintype n]
    (V W : Matrix (Fin 3) n ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) (q0 : ℝ)
    (hn : Fintype.card n < 3) (hO : Oᵀ * O = 1)
    (halign : ∀ e, ‖O.toEuclideanLin (column V e) - column W e‖ ≤ q0) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ e, ‖R.toEuclideanLin (column V e) - column W e‖ ≤ q0 := by
  classical
  apply proper_alignment_of_rank_le_two V W O q0 (V.rank_le_card_width.trans ?_) hO halign
  omega

end GRR01.ProperReflectionFallback


open Matrix
noncomputable section
namespace GRR01.ProperReflectionFallback

lemma leftGram_quadratic (P : Matrix (Fin 3) (Fin 3) ℝ) (x : R3) :
    inner ℝ ((P * Pᵀ).toEuclideanLin x) x = ‖Pᵀ.toEuclideanLin x‖ ^ 2 := by
  rw [real_inner_comm, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    inner_matrix_apply, real_inner_self_eq_norm_sq]

/-- The selected normal is an actual least-eigenvalue direction of PPᵀ;
its eigenvalue is s² for the variationally defined left singular value. -/
lemma leastLeftNormal_eigen (P : Matrix (Fin 3) (Fin 3) ℝ) :
    (P * Pᵀ).toEuclideanLin (leastLeftNormal P) =
      (leastLeftSingularValue P)^2 • leastLeftNormal P := by
  let T := (P * Pᵀ).toEuclideanLin.toContinuousLinearMap
  have hsym : (P * Pᵀ).toEuclideanLin.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    change (P * Pᴴ).IsHermitian
    exact Matrix.isHermitian_mul_conjTranspose_self P
  have hT : IsSelfAdjoint T :=
    (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff _).mpr
      ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hsym)
  have hq (x : R3) : T.reApplyInnerSelf x = ‖Pᵀ.toEuclideanLin x‖^2 := by
    simpa [T, ContinuousLinearMap.reApplyInnerSelf_apply] using leftGram_quadratic P x
  have hm : IsMinOn T.reApplyInnerSelf (Metric.sphere (0 : R3) ‖leastLeftNormal P‖)
      (leastLeftNormal P) := by
    intro x hx
    rw [leastLeftNormal_unit] at hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    change T.reApplyInnerSelf (leastLeftNormal P) ≤ T.reApplyInnerSelf x
    rw [hq, hq]
    have hmin := leastLeftSingularValue_min P x hx1
    unfold leastLeftSingularValue at hmin
    nlinarith [norm_nonneg (Pᵀ.toEuclideanLin x),
      norm_nonneg (Pᵀ.toEuclideanLin (leastLeftNormal P))]
  have he := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hm.isLocalMinOn)
  have hr : T.rayleighQuotient (leastLeftNormal P) = (leastLeftSingularValue P)^2 := by
    rw [ContinuousLinearMap.rayleighQuotient, hq, leastLeftNormal_unit]
    simp [leastLeftSingularValue]
  rw [hr] at he
  exact he

lemma leastLeftSingularValue_nonneg (P : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ leastLeftSingularValue P := norm_nonneg _

lemma leastLeftSingularValue_zero_iff_det (P : Matrix (Fin 3) (Fin 3) ℝ) :
    leastLeftSingularValue P = 0 ↔ P.det = 0 := by
  constructor
  · intro hs
    have hu0 : leastLeftNormal P ≠ 0 := by
      intro h
      have hn := leastLeftNormal_unit P
      rw [h, norm_zero] at hn
      norm_num at hn
    have hz : Pᵀ.toEuclideanLin (leastLeftNormal P) = 0 := norm_eq_zero.mp hs
    have huof : (leastLeftNormal P).ofLp ≠ 0 := by
      intro h
      apply hu0
      exact WithLp.ofLp_injective 2 h
    have hdet : Pᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨(leastLeftNormal P).ofLp, huof, ?_⟩
    · simpa using hdet
    · exact congrArg WithLp.ofLp hz
  · intro hdet
    have ht : Pᵀ.det = 0 := by simpa using hdet
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
    let x : R3 := WithLp.toLp 2 z
    have hx0 : x ≠ 0 := by
      intro h
      exact hz0 (congrArg WithLp.ofLp h)
    have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    let u : R3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
    have hp : Pᵀ.toEuclideanLin u = 0 := by
      rw [map_smul]
      have hh : Pᵀ.toEuclideanLin x = 0 := by
        exact WithLp.ofLp_injective 2 hz
      rw [hh, smul_zero]
    have hm := leastLeftSingularValue_min P u hu
    rw [hp, norm_zero] at hm
    exact le_antisymm hm (leastLeftSingularValue_nonneg P)

lemma leastLeftSingularValue_transpose_le (P : Matrix (Fin 3) (Fin 3) ℝ) :
    leastLeftSingularValue Pᵀ ≤ leastLeftSingularValue P := by
  by_cases hs : leastLeftSingularValue P = 0
  · have hd := (leastLeftSingularValue_zero_iff_det P).mp hs
    have hdt : Pᵀ.det = 0 := by simpa using hd
    rw [(leastLeftSingularValue_zero_iff_det Pᵀ).mpr hdt, hs]
  · have hspos : 0 < leastLeftSingularValue P :=
      lt_of_le_of_ne (leastLeftSingularValue_nonneg P) (Ne.symm hs)
    let u := leastLeftNormal P
    let w : R3 := (leastLeftSingularValue P)⁻¹ • Pᵀ.toEuclideanLin u
    have hsNorm : ‖Pᵀ.toEuclideanLin (leastLeftNormal P)‖ ≠ 0 := hs
    have hw : ‖w‖ = 1 := by
      simp [w, u, norm_smul, leastLeftSingularValue, hsNorm]
    have hp : P.toEuclideanLin w = leastLeftSingularValue P • u := by
      rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      rw [leastLeftNormal_eigen, smul_smul]
      congr 1
      field_simp
    have hm := leastLeftSingularValue_min Pᵀ w hw
    rw [Matrix.transpose_transpose, hp, norm_smul, leastLeftNormal_unit] at hm
    simpa [abs_of_pos hspos] using hm

/-- Left and right variational definitions of σ_min agree, including singular P. -/
lemma leastLeftSingularValue_transpose (P : Matrix (Fin 3) (Fin 3) ℝ) :
    leastLeftSingularValue Pᵀ = leastLeftSingularValue P := by
  apply le_antisymm (leastLeftSingularValue_transpose_le P)
  simpa using leastLeftSingularValue_transpose_le Pᵀ

/-- Exact usual variational σ_min statement: this same s is an attained
minimum of ‖P x‖ on unit vectors. No external spectral assumption is used. -/
lemma exists_least_right_normal (P : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ x : R3, ‖x‖ = 1 ∧ ‖P.toEuclideanLin x‖ = leastLeftSingularValue P ∧
      ∀ y : R3, ‖y‖ = 1 → leastLeftSingularValue P ≤ ‖P.toEuclideanLin y‖ := by
  refine ⟨leastLeftNormal Pᵀ, leastLeftNormal_unit _, ?_, ?_⟩
  · simpa [leastLeftSingularValue] using leastLeftSingularValue_transpose P
  · intro y hy
    simpa [leastLeftSingularValue_transpose] using leastLeftSingularValue_min Pᵀ y hy

end GRR01.ProperReflectionFallback


open Matrix
noncomputable section
namespace GRR01.ProperReflectionFallback
open GRR01.MaximumVolumePivot

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Source-selected fallback s. The zero-volume branch and empty branch pay
zero; the full-rank branch uses the actual maximum-volume pivot's σ_min. -/
def fallbackScale (V : Matrix (Fin 3) n ℝ) : ℝ := by
  classical
  exact if h : Nonempty n then
    if maximumVolume V = 0 then 0
    else leastLeftSingularValue (pivot V (@maxTuple n _ V h))
  else 0

omit [DecidableEq n] in
lemma fallbackScale_nonneg (V : Matrix (Fin 3) n ℝ) : 0 ≤ fallbackScale V := by
  classical
  unfold fallbackScale
  split_ifs <;> try exact le_refl 0
  exact leastLeftSingularValue_nonneg _

omit [DecidableEq n] in
lemma fallbackScale_zero_of_rank_le_two (V : Matrix (Fin 3) n ℝ)
    (hV : V.rank ≤ 2) : fallbackScale V = 0 := by
  classical
  have hz := maximumVolume_zero_of_rank_le_two V hV
  unfold fallbackScale
  split_ifs <;> simp_all

omit [DecidableEq n] in
lemma fallbackScale_zero_of_card_lt_three (V : Matrix (Fin 3) n ℝ)
    (hE : Fintype.card n < 3) : fallbackScale V = 0 := by
  apply fallbackScale_zero_of_rank_le_two V (V.rank_le_card_width.trans ?_)
  omega

omit [DecidableEq n] in
/-- Actual DRE14 Eq14.12 for every rank and E, with no supplied pivot,
coefficient certificate, positive rank floor, or assumed proper alignment.
The only geometric input is the upstream O(3) column alignment. -/
theorem actual_maximum_volume_proper_fallback (V W : Matrix (Fin 3) n ℝ)
    (O : Matrix (Fin 3) (Fin 3) ℝ) (q0 : ℝ) (hO : Oᵀ * O = 1)
    (halign : ∀ e, ‖O.toEuclideanLin (column V e) - column W e‖ ≤ q0) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ e, ‖R.toEuclideanLin (column V e) - column W e‖ ≤
        q0 + 2 * Real.sqrt 3 * fallbackScale V := by
  classical
  by_cases hn : Nonempty n
  · let := hn
    by_cases hz : maximumVolume V = 0
    · have hrank := rank_le_two_of_maximumVolume_zero V hz
      simpa [fallbackScale, hz] using proper_alignment_of_rank_le_two V W O q0 hrank hO halign
    · have hc := actual_maximum_pivot_euclidean V hz
      simpa [fallbackScale, hn, hz] using proper_alignment_of_pivot_coordinates
        V W O (pivot V (maxTuple V)) q0 hO halign hc
  · have hcard : Fintype.card n = 0 := by
      simpa [Fintype.card_eq_zero_iff] using hn
    have hrank : V.rank ≤ 2 := by
      have h := V.rank_le_card_width
      omega
    simpa [fallbackScale, hn] using proper_alignment_of_rank_le_two V W O q0 hrank hO halign

end GRR01.ProperReflectionFallback


noncomputable section
open Matrix
open scoped BigOperators
namespace AbphLean.GRR01.QuaternionMirror

/-- The conjugation rotation in the source's minus-cross convention. -/
def rotation (h : RQuat) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![h.s^2+h.x^2-h.y^2-h.z^2, 2*(h.x*h.y+h.s*h.z), 2*(h.x*h.z-h.s*h.y);
     2*(h.x*h.y-h.s*h.z), h.s^2-h.x^2+h.y^2-h.z^2, 2*(h.y*h.z+h.s*h.x);
     2*(h.x*h.z+h.s*h.y), 2*(h.y*h.z-h.s*h.x), h.s^2-h.x^2-h.y^2+h.z^2]

@[simp] theorem rotation_one : rotation oneQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation, oneQ]

theorem normSq_mul (p q : RQuat) : normSq (mulQ p q) = normSq p * normSq q := by
  simp only [normSq, mulQ]; ring

theorem rotation_mul (p q : RQuat) : rotation (mulQ p q) = rotation p * rotation q := by
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp [rotation, mulQ, Matrix.mul_apply, Fin.sum_univ_succ]; ring

theorem det_rotation (h : RQuat) : Matrix.det (rotation h) = normSq h ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [rotation, normSq]
  ring

theorem conjugation_coordinates (h p : RQuat) (hh : normSq h = 1) :
    mulQ (mulQ h p) (mirror h) = ofScalarVector p.s (rotation h *ᵥ imag p) := by
  ext
  · simp only [mulQ, mirror, ofScalarVector]
    calc _ = normSq h * p.s := by simp only [normSq]; ring
         _ = p.s := by rw [hh, one_mul]
  all_goals simp [mulQ, mirror, ofScalarVector, rotation, imag, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]; ring

/-- An actual conjugation by a quaternionic SU(2) matrix, for every quaternion. -/
theorem matrix_conjugation_rotation (h p : RQuat) (hh : normSq h = 1) :
    toMatrix h * toMatrix p * (toMatrix h).conjTranspose =
      toMatrix (ofScalarVector p.s (rotation h *ᵥ imag p)) := by
  rw [← toMatrix_mirror, ← toMatrix_mulQ, ← toMatrix_mulQ,
    conjugation_coordinates h p hh]


end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
open scoped BigOperators
namespace AbphLean.GRR01.QuaternionMirror
/-- Real three-coordinate Euclidean space used for rotations of quaternion imaginary parts. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma norm_sq_coords (v : E3) : ‖v‖^2 = v 0^2+v 1^2+v 2^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Fin.sum_univ_succ, pow_two]
  ring

lemma rotation_pure_normalized (v : E3) (hv : v ≠ 0) (x : E3) :
    (rotation (ofScalarVector 0 (‖v‖⁻¹ • v.ofLp))).toEuclideanLin x =
      2 • (inner ℝ v x / ‖v‖^2) • v - x := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hn2 := norm_sq_coords v
  ext i; fin_cases i
  all_goals
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, rotation, ofScalarVector,
      dotProduct, Fin.sum_univ_succ, PiLp.inner_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    rw [hn2]
    ring

lemma normalized_pure_unit (v : E3) (hv : v ≠ 0) :
    normSq (ofScalarVector 0 (‖v‖⁻¹ • v.ofLp)) = 1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hn2 := norm_sq_coords v
  simp [normSq, ofScalarVector, Pi.smul_apply, smul_eq_mul]
  field_simp
  nlinarith [hn2]

lemma signed_reflection_lift (v : E3) :
    ∃ s : ℝ, ∃ h : RQuat, s^2 = 1 ∧ normSq h = 1 ∧
      ∀ x : E3, (ℝ ∙ v)ᗮ.reflection x = s • (rotation h).toEuclideanLin x := by
  by_cases hv : v = 0
  · subst v
    refine ⟨1, oneQ, by norm_num, by simp [normSq, oneQ], ?_⟩
    intro x
    simp only [Submodule.span_zero_singleton, Submodule.bot_orthogonal_eq_top,
        rotation_one, toLpLin_one, LinearMap.id_coe, id_eq, one_smul]
    exact Submodule.reflection_mem_subspace_eq_self (by trivial)
  · refine ⟨-1, ofScalarVector 0 (‖v‖⁻¹ • v.ofLp), by norm_num,
      normalized_pure_unit v hv, ?_⟩
    intro x
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      rotation_pure_normalized v hv x]
    simp


/-- Every real three-dimensional isometry is a signed unit-quaternion rotation.
The sign retains the genuine O(3) obstruction until determinant +1 is used. -/
theorem signed_isometry_lift (φ : E3 ≃ₗᵢ[ℝ] E3) :
    ∃ s : ℝ, ∃ h : RQuat, s^2 = 1 ∧ normSq h = 1 ∧
      ∀ x : E3, φ x = s • (rotation h).toEuclideanLin x := by
  obtain ⟨l, hl, rfl⟩ := φ.reflections_generate_dim
  clear hl
  induction l with
  | nil =>
      refine ⟨1, oneQ, by norm_num, by simp [normSq, oneQ], ?_⟩
      intro x
      simp
  | cons v l ih =>
      obtain ⟨s,h,hs,hh,hr⟩ := signed_reflection_lift v
      obtain ⟨t,k,ht,hk,hl⟩ := ih
      refine ⟨s*t,mulQ h k, ?_, ?_, ?_⟩
      · rw [mul_pow, hs, ht, mul_one]
      · rw [normSq_mul, hh, hk, mul_one]
      · intro x
        simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply]
        rw [hl, hr, map_smul, smul_smul, rotation_mul, Matrix.toLpLin_mul_same]
        rfl

lemma orthogonal_norm (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) (x : E3) :
    ‖O.toEuclideanLin x‖ = ‖x‖ := by
  have hi : inner ℝ (O.toEuclideanLin x) (O.toEuclideanLin x) = inner ℝ x x := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℝ x ((Oᵀ.toEuclideanLin ∘ₗ O.toEuclideanLin) x) = inner ℝ x x
    rw [← Matrix.toLpLin_mul_same, hO]
    simp
  have hsq : ‖O.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hi
  nlinarith [norm_nonneg (O.toEuclideanLin x), norm_nonneg x]

/-- Surjectivity onto SO(3), with no trace or rank exclusions. The proof uses
installed Cartan–Dieudonné reflection generation and an explicit lift of each
reflection; determinant +1 removes its accumulated central sign. -/
theorem exists_unit_quaternion_rotation (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) (hd : Matrix.det O = 1) :
    ∃ h : RQuat, normSq h = 1 ∧ rotation h = O := by
  let f : E3 →ₗᵢ[ℝ] E3 := { O.toEuclideanLin with norm_map' := orthogonal_norm O hO }
  let φ : E3 ≃ₗᵢ[ℝ] E3 := f.toLinearIsometryEquiv rfl
  obtain ⟨s,h,hs,hh,hφ⟩ := signed_isometry_lift φ
  have hm : O = s • rotation h := by
    apply Matrix.toEuclideanLin.injective
    rw [map_smul]
    apply LinearMap.ext
    intro x
    exact hφ x
  have hs3 : s^3 = 1 := by
    rw [hm, Matrix.det_smul, det_rotation, hh] at hd
    simpa using hd
  have hs1 : s = 1 := by nlinarith [hs,hs3]
  refine ⟨h,hh,?_⟩
  simpa [hs1] using hm.symm

/-- A single actual quaternionic unitary gauge realizes every proper
orthogonal alignment, simultaneously for all scalar/vector gain coordinates. -/
theorem proper_alignment_has_common_quaternion_gauge
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) (hd : Matrix.det O = 1) :
    ∃ h : RQuat, normSq h = 1 ∧
      toMatrix h ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ p : RQuat, toMatrix h * toMatrix p * (toMatrix h).conjTranspose =
        toMatrix (ofScalarVector p.s (O *ᵥ imag p)) := by
  obtain ⟨h,hh,hr⟩ := exists_unit_quaternion_rotation O hO hd
  refine ⟨h,hh,toMatrix_unitary h hh,?_⟩
  intro p
  rw [← hr]
  exact matrix_conjugation_rotation h p hh


/-- The quaternionic matrix representation has its genuine SU(2) determinant. -/
theorem det_toMatrix (h : RQuat) : Matrix.det (toMatrix h) = (normSq h : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext
  all_goals simp [toMatrix, GRR01.Kramers.qMatrix, normSq, pow_two, Complex.mul_re,
      Complex.mul_im]; ring

/-- Literal common SU(2) matrix gauge, supplied by SO(3) alone. -/
theorem proper_alignment_has_common_SU2_gauge
    (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) (hd : Matrix.det O = 1) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧ Matrix.det H = 1 ∧
      (∃ h : RQuat, normSq h = 1 ∧ H = toMatrix h) ∧
      ∀ p : RQuat, H * toMatrix p * H.conjTranspose =
        toMatrix (ofScalarVector p.s (O *ᵥ imag p)) := by
  obtain ⟨h,hh,hunit,hconj⟩ := proper_alignment_has_common_quaternion_gauge O hO hd
  refine ⟨toMatrix h,hunit,?_,⟨h,hh,rfl⟩,hconj⟩
  rw [det_toMatrix, hh]
  rfl

end AbphLean.GRR01.QuaternionMirror

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu.BaseTranscript
open GRR01.ProperReflectionFallback GRR01.MaximumVolumePivot
open AbphLean.GRR01.QuaternionMirror (imag proper_alignment_has_common_SU2_gauge toMatrix)
open AbphLean.GRR01.HolonomyReduction (QMat)

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The empirical s chosen from this actual measured candidate: exhaustive
    maximum-volume pivot, or zero for the rank-deficient branch. -/
def empiricalFallbackScale (R : S.BaseTranscript) : ℝ :=
  fallbackScale R.normalizedImagFactor

/-- Permitted additional error for replacing a reflection by a proper rotation. -/
def properFallbackBudget (R : S.BaseTranscript) : ℝ :=
  orthogonalBudget S + 2*Real.sqrt 3*R.empiricalFallbackScale

theorem empiricalFallbackScale_nonneg (R : S.BaseTranscript) : 0 ≤ R.empiricalFallbackScale :=
  fallbackScale_nonneg _

theorem empiricalFallbackScale_zero_of_rank_le_two (R : S.BaseTranscript)
    (hr : R.normalizedImagFactor.rank ≤ 2) : R.empiricalFallbackScale = 0 :=
  fallbackScale_zero_of_rank_le_two _ hr

theorem empiricalFallbackScale_zero_of_small_catalogue (R : S.BaseTranscript)
    (hN : EdgeCount k < 3) :
    R.empiricalFallbackScale = 0 := by
  apply fallbackScale_zero_of_card_lt_three
  simpa only [NonanchorId, EdgeCount, Fintype.card_fin] using hN

/-- The fallback scale really is the selected maximum pivot's usual least
    singular value when its determinant is nonzero. -/
theorem empiricalFallbackScale_positive_volume_pivot (R : S.BaseTranscript)
    (hg : normalizationGate S) (hd : maximumVolume R.normalizedImagFactor ≠ 0) :
    let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
    let P := pivot R.normalizedImagFactor (maxTuple R.normalizedImagFactor)
    R.empiricalFallbackScale = leastLeftSingularValue P ∧
      ∃ x : R3, ‖x‖ = 1 ∧ ‖P.toEuclideanLin x‖ = R.empiricalFallbackScale ∧
        ∀ y : R3, ‖y‖ = 1 → R.empiricalFallbackScale ≤ ‖P.toEuclideanLin y‖ := by
  let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
  let P := pivot R.normalizedImagFactor (maxTuple R.normalizedImagFactor)
  change R.empiricalFallbackScale = leastLeftSingularValue P ∧
    ∃ x : R3, ‖x‖=1 ∧ ‖P.toEuclideanLin x‖=R.empiricalFallbackScale ∧
      ∀ y : R3, ‖y‖=1 → R.empiricalFallbackScale ≤ ‖P.toEuclideanLin y‖
  have he : R.empiricalFallbackScale = leastLeftSingularValue P := by
    classical
    unfold empiricalFallbackScale fallbackScale
    rw [dite_eq_left (show Nonempty (NonanchorId k) from ⟨⟨0,hg.1⟩⟩), ite_eq_right hd]
  exact ⟨he,by rw [he]; exact exists_least_right_normal P⟩

theorem physical_aligned_column_eq (O : Matrix (Fin 3) (Fin 3) ℝ)
    (V W : Matrix (Fin 3) (NonanchorId k) ℝ) (j : NonanchorId k) :
    O.toEuclideanLin (column V j)-column W j =
      WithLp.toLp 2 (fun a => (O*V-W) a j) := by
  ext a
  simp [column,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply]

/-- The measured maximum-volume fallback makes the actual common alignment
    proper. It pays no mirror adjustment when the candidate rank is at most
    two and never requires a physical orientation reading. -/
theorem normalized_factor_proper_fallback (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ*O = 1 ∧ O.det = 1 ∧
    ∀ j : NonanchorId k,
      ‖WithLp.toLp 2 (fun a => (O * R.normalizedImagFactor - S.trueVectorFactor) a j)‖ ≤
        vectorAlignmentBudget S + 2*Real.sqrt 3*R.empiricalFallbackScale := by
  obtain ⟨O,hO,hcol⟩ := R.normalized_factor_orthogonal_alignment hg
  have hcol' (j : NonanchorId k) : ‖O.toEuclideanLin (column R.normalizedImagFactor j) -
      column S.trueVectorFactor j‖ ≤ vectorAlignmentBudget S := by
    rw [physical_aligned_column_eq]
    exact hcol j
  obtain ⟨T,hT,hd,he⟩ := actual_maximum_volume_proper_fallback
    R.normalizedImagFactor S.trueVectorFactor O (vectorAlignmentBudget S) hO hcol'
  refine ⟨T,hT,hd,fun i => ?_⟩
  rw [← physical_aligned_column_eq]
  exact he i

/-- Exact empirical proper fallback in one actual common SU(2) gain gauge.
    This concerns the fallback, not the certified orientation selection. -/
theorem actual_gain_proper_fallback (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∃ C : QMat, C ∈ unitary QMat ∧ C.det=1 ∧ ∀ i,
      ‖C*toMatrix (R.normalizedCandidate i)*Cᴴ-S.anchorGain (edgeL i) (edgeR i)‖ ≤
        R.properFallbackBudget := by
  obtain ⟨O,hO,hd,hcol⟩ := R.normalized_factor_proper_fallback hg
  obtain ⟨C,hC,hdC,_,hconj⟩ := proper_alignment_has_common_SU2_gauge O hO hd
  refine ⟨C,hC,hdC,fun i => ?_⟩
  rw [hconj]
  change ‖toMatrix (R.rotatedCandidate O i)-S.anchorGain (edgeL i) (edgeR i)‖ ≤ _
  simpa only [properFallbackBudget,orthogonalBudget,vectorAlignmentBudget,add_assoc] using
    R.rotated_gain_error_bound hg O i _ (hcol i)

theorem actual_gain_proper_fallback_low_rank (R : S.BaseTranscript) (hg : normalizationGate S)
    (hr : R.normalizedImagFactor.rank ≤ 2) :
    ∃ C : QMat, C ∈ unitary QMat ∧ C.det=1 ∧ ∀ i,
      ‖C*toMatrix (R.normalizedCandidate i)*Cᴴ-S.anchorGain (edgeL i) (edgeR i)‖ ≤
        orthogonalBudget S := by
  simpa only [properFallbackBudget,R.empiricalFallbackScale_zero_of_rank_le_two
      hr,mul_zero,add_zero]
    using R.actual_gain_proper_fallback hg

end C110.SingleStrength.NativeMenu.BaseTranscript

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu.BaseTranscript
open GRR01.ProperReflectionFallback GRR01.MaximumVolumePivot
open GRR01.QuaternionGainDistance (gain_error_from_coordinates)
open AbphLean.GRR01.QuaternionMirror (RQuat mirror imag ofScalarVector imag_ofScalarVector
    ofScalarVector_s
  toMatrix proper_alignment_has_common_SU2_gauge)
open AbphLean.GRR01.HolonomyReduction (QMat)

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Candidate gains with the indicated common mirror choice. -/
def fallbackRepresentative (R : S.BaseTranscript) (flip : Bool) (i : NonanchorId k) : RQuat :=
  if flip then mirror (R.normalizedCandidate i) else R.normalizedCandidate i

/-- Matrix of the imaginary vectors of the chosen common representative. -/
def representativeFactor (R : S.BaseTranscript) (flip : Bool) : Matrix (Fin 3) (NonanchorId k) ℝ :=
  if flip then -R.normalizedImagFactor else R.normalizedImagFactor

theorem representativeFactor_exact (R : S.BaseTranscript) (flip : Bool) (a : Fin 3)
    (i : NonanchorId k) :
    R.representativeFactor flip a i = imag (R.fallbackRepresentative flip i) a := by
  cases flip
  · rfl
  · fin_cases a <;> rfl

theorem representative_scalar_exact (R : S.BaseTranscript) (flip : Bool) (i : NonanchorId k) :
    (R.fallbackRepresentative flip i).s = (R.normalizedCandidate i).s := by
  cases flip <;> rfl

/-- Use the same measured tie-broken pivot for either representative, so
    changing the candidate's sign cannot silently change the pivot scale. -/
def pivotRepresentativeFlip (R : S.BaseTranscript) : Bool := by
  classical
  exact if h : Nonempty (NonanchorId k) then
    decide ((pivot R.normalizedImagFactor
        (@maxTuple (NonanchorId k) _ R.normalizedImagFactor h)).det < 0)
    else false

private theorem negative_pivot {n : Type*} (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) :
    pivot (-V) t = -pivot V t := rfl

private theorem negative_pivot_det {n : Type*} (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) :
    (pivot (-V) t).det = -(pivot V t).det := by
  rw [negative_pivot,Matrix.det_neg]
  norm_num

private theorem neg_pivot_least_sigma (P : Matrix (Fin 3) (Fin 3) ℝ) :
    leastLeftSingularValue (-P) = leastLeftSingularValue P := by
  have ha (Q : Matrix (Fin 3) (Fin 3) ℝ) :
      leastLeftSingularValue (-Q) ≤ leastLeftSingularValue Q := by
    obtain ⟨u,hu,he,_⟩ := exists_least_right_normal Q
    obtain ⟨v,hv,_,hmin⟩ := exists_least_right_normal (-Q)
    have hx := hmin u hu
    have hm : (-Q).toEuclideanLin u = -(Q.toEuclideanLin u) := by
      rw [map_neg,LinearMap.neg_apply]
    rwa [hm,norm_neg,he] at hx
  exact le_antisymm (ha P) (by simpa only [neg_neg] using ha (-P))

/-- Literal positive-pivot representative when there is a nonzero maximum.
    The selected tuple remains a maximum for its chosen representative. -/
theorem pivot_representative_exact (R : S.BaseTranscript) (hg : normalizationGate S) :
    let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
    let V := R.normalizedImagFactor
    let t := maxTuple V
    let F := R.representativeFactor R.pivotRepresentativeFlip
    IsMaximumVolume F t ∧
      (pivot F t).det = maximumVolume V ∧
      leastLeftSingularValue (pivot F t) = leastLeftSingularValue (pivot V t) := by
  classical
  let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
  let V := R.normalizedImagFactor
  let t := maxTuple V
  let F := R.representativeFactor R.pivotRepresentativeFlip
  change IsMaximumVolume F t ∧ (pivot F t).det = maximumVolume V ∧
    leastLeftSingularValue (pivot F t) = leastLeftSingularValue (pivot V t)
  have ht : volume V t = maximumVolume V := maxTuple_volume V
  have hs : R.pivotRepresentativeFlip = decide ((pivot V t).det<0) := by
    unfold pivotRepresentativeFlip
    rw [dite_eq_left (show Nonempty (NonanchorId k) from ⟨⟨0,hg.1⟩⟩)]
  by_cases h : (pivot V t).det < 0
  · have hf : F = -V := by simp [F,representativeFactor,hs,h,V]
    have hvol (u : Fin 3 → NonanchorId k) : volume (-V) u = volume V u := by
      rw [volume,negative_pivot_det,abs_neg]
      rfl
    refine ⟨fun u => ?_,?_ ,?_⟩
    · rw [hf,hvol,hvol]
      exact maxTuple_isMaximum V u
    · rw [hf,negative_pivot_det,← ht,volume,abs_of_neg h]
    · rw [hf,negative_pivot,neg_pivot_least_sigma]
  · have hf : F = V := by simp [F,representativeFactor,hs,h,V]
    rw [hf]
    refine ⟨maxTuple_isMaximum V,?_,rfl⟩
    rw [← ht,volume,abs_of_nonneg (le_of_not_gt h)]

/-- The improper-cost correction for the globally mirrored candidate at
    the same actually selected maximum pivot. Use the negated coefficients
    with the original pivot, rather than re-choosing among tied pivots. -/
private theorem mirrored_factor_proper_fallback (R : S.BaseTranscript) (hg : normalizationGate S) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, Tᵀ*T=1 ∧ T.det=1 ∧ ∀ i,
      ‖WithLp.toLp 2 (fun a => (T*(-R.normalizedImagFactor)-S.trueVectorFactor) a i)‖ ≤
        vectorAlignmentBudget S+2*Real.sqrt 3*R.empiricalFallbackScale := by
  classical
  let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
  let V := R.normalizedImagFactor
  let W := S.trueVectorFactor
  let P := pivot V (maxTuple V)
  obtain ⟨O,hO,hcol⟩ := R.normalized_factor_orthogonal_alignment hg
  have hO' : (-O)ᵀ*(-O)=1 := by simp [hO]
  have hb : (-O)*(-V)=O*V := by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hc (i : NonanchorId k) :
      ‖(-O).toEuclideanLin (column (-V) i)-column W i‖ ≤ vectorAlignmentBudget S := by
    rw [physical_aligned_column_eq,hb]
    exact hcol i
  by_cases hzero : maximumVolume V = 0
  · have hRank : V.rank ≤ 2 := rank_le_two_of_maximumVolume_zero V hzero
    have hNeg : (-V).rank ≤ 2 := by
      have hv : -V = (-1 : Matrix (Fin 3) (Fin 3) ℝ) * V := by rw [Matrix.neg_mul,Matrix.one_mul]
      rw [hv]
      exact (rank_mul_le_right _ _).trans hRank
    obtain ⟨T,hT,hd,hTF⟩ := proper_alignment_of_rank_le_two (-V) W (-O)
        (vectorAlignmentBudget S) hNeg hO' hc
    refine ⟨T,hT,hd,fun i => ?_⟩
    rw [← physical_aligned_column_eq,R.empiricalFallbackScale_zero_of_rank_le_two
        hRank,mul_zero,add_zero]
    exact hTF i
  · have hcoeff (i : NonanchorId k) :
        ∃ c : R3, P.toEuclideanLin c = column (-V) i ∧ ‖c‖ ≤ Real.sqrt 3 := by
      obtain ⟨c,hc,hn⟩ := actual_maximum_pivot_euclidean V hzero i
      refine ⟨-c,?_,by simpa only [norm_neg] using hn⟩
      rw [map_neg,hc]
      ext a
      rfl
    obtain ⟨T,hT,hd,he⟩ := proper_alignment_of_pivot_coordinates (-V) W (-O) P
      (vectorAlignmentBudget S) hO' hc hcoeff
    have hs : R.empiricalFallbackScale=leastLeftSingularValue P :=
      (R.empiricalFallbackScale_positive_volume_pivot hg hzero).1
    refine ⟨T,hT,hd,fun i => ?_⟩
    rw [← physical_aligned_column_eq,hs]
    exact he i

/-- The same fallback budget holds for each actual candidate representative,
    in one physical common SU(2) gain gauge. In particular it is valid for
    the positive-pivot representative selected above. -/
theorem actual_gain_fallback_for_representative (R : S.BaseTranscript) (hg : normalizationGate S)
    (flip : Bool) :
    ∃ C : QMat, C ∈ unitary QMat ∧ C.det=1 ∧ ∀ i,
      ‖C*toMatrix (R.fallbackRepresentative flip i)*Cᴴ-S.anchorGain (edgeL i) (edgeR i)‖
          ≤ R.properFallbackBudget := by
  cases flip
  · exact R.actual_gain_proper_fallback hg
  · obtain ⟨O,hO,hd,hcol⟩ := R.mirrored_factor_proper_fallback hg
    obtain ⟨C,hC,hdC,_,hconj⟩ := proper_alignment_has_common_SU2_gauge O hO hd
    refine ⟨C,hC,hdC,fun i => ?_⟩
    rw [hconj,← S.anchorCoordinates_readback i]
    apply (gain_error_from_coordinates _ _).trans
    have hs : |(ofScalarVector (R.fallbackRepresentative true i).s
      (O*ᵥimag (R.fallbackRepresentative true i))).s-(S.anchorCoordinates i).s| ≤ gainBudget S := by
      rw [ofScalarVector_s,R.representative_scalar_exact]
      exact (R.normalized_family_error hg).2.1 i
    have hv :
        ‖WithLp.toLp 2 (fun a =>
          imag (ofScalarVector (R.fallbackRepresentative true i).s
            (O*ᵥimag (R.fallbackRepresentative true i))) a - imag (S.anchorCoordinates i) a)‖ ≤
        vectorAlignmentBudget S+2*Real.sqrt 3*R.empiricalFallbackScale := by
      have he : (fun a => imag (ofScalarVector (R.fallbackRepresentative true i).s
          (O*ᵥimag (R.fallbackRepresentative true i))) a-imag (S.anchorCoordinates i) a) =
          fun a => (O*(-R.normalizedImagFactor)-S.trueVectorFactor) a i := by
        funext a
        have hj (a : Fin 3) : imag (R.fallbackRepresentative true i) a
            = (-R.normalizedImagFactor) a i :=
          (R.representativeFactor_exact true a i).symm
        simp only [imag_ofScalarVector,Matrix.mulVec,Matrix.mul_apply,Matrix.sub_apply,
          dotProduct,hj,NativeMenu.trueVectorFactor]
      rw [he]
      exact hcol i
    simpa only [properFallbackBudget,orthogonalBudget,vectorAlignmentBudget,add_assoc] using
        add_le_add hs hv

end C110.SingleStrength.NativeMenu.BaseTranscript
