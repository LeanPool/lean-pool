/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.PureBinaryEntropy

/-!
# Contraction for the pure binary channel

The scalar curvature bound gives a relative-entropy contraction for the
pure-output family and transfers to faithful tracial helpers.
-/

@[expose] public section


noncomputable section
open scoped MatrixOrder ComplexOrder
open Matrix Unitary
namespace C003B.PureBinaryCQ
open QuantumEntropy PositiveTrace UmegakiHessian

lemma curvature_algebra (a z v r u A : ℝ) (ha : a ≠ 0) (hr : r ≠ 0)
    (hr1 : 1 - r ^ 2 ≠ 0) (hz : a * z ^ 2 = r ^ 2 - v ^ 2) (hu : 4 * a * u = 1 - r ^ 2) :
    2*a*(2*A/r) + a*z*((2*r/(1-r^2)-2*A)/r^2*(2*a*z/r)) =
      (1-v^2/r^2*(1-(1-r^2)*A/r))/u := by
  have he : u = (1-r^2)/(4*a) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) ha)).mpr
    nlinarith [hu]
  have hv : v^2 = r^2-a*z^2 := by linarith
  rw [he,hv]
  field_simp
  ring

lemma hasDerivAt_outputFirst (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (outputFirst v) (metricRatio v (radius v p)/(p*(1-p))) p := by
  have hr := radius_pos v p hv hv1 hp hp1
  have hr1 := radius_lt_one v p hv hv1 hp hp1
  have hs := (hasDerivAt_logSlope (radius v p) hr hr1).comp p
    (hasDerivAt_radius v p hv hv1 hp hp1)
  have hz := (((hasDerivAt_id p).const_mul 2).sub_const 1).const_mul (1-v^2)
  have h := hz.mul hs
  simp only [id_eq] at h
  have hL : Real.log ((1+radius v p)/2)-Real.log ((1-radius v p)/2) =
      2*Real.artanh (radius v p) := by
    have hh := logSlope_eq_artanh (radius v p) hr hr1
    unfold logSlope at hh
    exact (div_left_inj₀ hr.ne').mp hh
  convert h using 1
  · rfl
  · simp only [Function.comp_apply,mul_one]
    rw [logSlope_eq_artanh (radius v p) hr hr1,hL]
    have halg := curvature_algebra (1-v^2) (2*p-1) v (radius v p) (p*(1-p))
      (Real.artanh (radius v p)) (by nlinarith) hr.ne' (by nlinarith)
      (by have hh := radius_sq v p hv hv1 hp hp1; nlinarith)
      (by have hh := radius_sq v p hv hv1 hp hp1; nlinarith)
    unfold metricRatio
    convert halg.symm using 1
    ring

lemma output_curvature_le (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    metricRatio v (radius v p)/(p*(1-p)) ≤ Real.sqrt (1-v^2)/(p*(1-p)) := by
  apply div_le_div_of_nonneg_right _ (mul_pos hp (sub_pos.mpr hp1)).le
  apply metricRatio_le_sqrt v (radius v p) hv _ (radius_lt_one v p hv hv1 hp hp1)
  have hh := radius_sq v p hv hv1 hp hp1
  have hr := radius_pos v p hv hv1 hp hp1
  have ha : 0 ≤ 1-v^2 := by nlinarith
  have hz := mul_nonneg ha (sq_nonneg (2*p-1))
  nlinarith

lemma tangent_log_trace (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    rTr (delta v * matrixLog (omega v p)) = outputFirst v p := by
  rw [matrixLog_omega v p hv hv1 hp hp1,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,rTr_add,rTr_real_smul,rTr_real_smul,
    show rTr (delta v)=0 from by simpa [rTr] using congrArg Complex.re (delta_trace v),
    delta_omega_trace v p (by nlinarith)]
  unfold outputFirst
  ring

lemma omega_eq_add (v p q : ℝ) : omega v p = omega v q + (p-q) • delta v := by
  simp only [omega,TracialBinaryCQ.omega,delta,smul_sub,sub_smul,one_smul]
  module

lemma output_bregman (v p q : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    quantumRelEntropy (omega v p) (omega v q) =
      outputPotential v p-outputPotential v q-(p-q)*outputFirst v q := by
  have hx := congrArg (fun X : M => rTr (X * matrixLog (omega v q))) (omega_eq_add v p q)
  simp only [add_mul,smul_mul_assoc,rTr_add,rTr_real_smul,
    tangent_log_trace v q hv hv1 hq hq1] at hx
  unfold quantumRelEntropy outputPotential traceEntropy
  rw [mul_sub,rTr_sub,hx]
  ring

lemma input_bregman (p q : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    TracialBinaryCQ.binaryDivergence p q =
      inputPotential p-inputPotential q-(p-q)*inputFirst q := by
  unfold TracialBinaryCQ.binaryDivergence inputPotential inputFirst
  rw [Real.log_div hp.ne' hq.ne',
    Real.log_div (by linarith : 1-p ≠ 0) (by linarith : 1-q ≠ 0)]
  ring

/-- The scaled input entropy potential minus the output entropy potential. -/
def lossPotential (v p : ℝ) : ℝ := Real.sqrt (1-v^2)*inputPotential p-outputPotential v p
/-- The first derivative of the loss potential on the open probability interval. -/
def lossFirst (v p : ℝ) : ℝ := Real.sqrt (1-v^2)*inputFirst p-outputFirst v p

lemma hasDerivAt_lossPotential (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (lossPotential v) (lossFirst v p) p :=
  ((hasDerivAt_inputPotential p hp hp1).const_mul _).sub
    (hasDerivAt_outputPotential v p hv hv1 hp hp1)

lemma hasDerivAt_lossFirst (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (lossFirst v)
      ((Real.sqrt (1-v^2)-metricRatio v (radius v p))/(p*(1-p))) p := by
  convert ((hasDerivAt_inputFirst p hp hp1).const_mul (Real.sqrt (1-v^2))).sub
    (hasDerivAt_outputFirst v p hv hv1 hp hp1) using 1
  · rfl
  · ring

lemma lossPotential_convex (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    ConvexOn ℝ (Set.Ioo 0 1) (lossPotential v) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo (0:ℝ) 1)
    (f' := lossFirst v)
    (f'' := fun p => (Real.sqrt (1-v^2)-metricRatio v (radius v p))/(p*(1-p)))
  · intro p hp
    exact (hasDerivAt_lossPotential v p hv hv1 hp.1 hp.2).continuousAt.continuousWithinAt
  · intro p hp
    have hp' : p ∈ Set.Ioo (0:ℝ) 1 := interior_subset hp
    exact (hasDerivAt_lossPotential v p hv hv1 hp'.1 hp'.2).hasDerivWithinAt
  · intro p hp
    have hp' : p ∈ Set.Ioo (0:ℝ) 1 := interior_subset hp
    exact (hasDerivAt_lossFirst v p hv hv1 hp'.1 hp'.2).hasDerivWithinAt
  · intro p hp
    have hp' : p ∈ Set.Ioo (0:ℝ) 1 := interior_subset hp
    have hh := output_curvature_le v p hv hv1 hp'.1 hp'.2
    have hn : 0 ≤ Real.sqrt (1-v^2)/(p*(1-p)) -
        metricRatio v (radius v p)/(p*(1-p)) := sub_nonneg.mpr hh
    simpa only [sub_div] using hn

lemma convex_bregman_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioo 0 1) f)
    (p q f'q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt f f'q q) : 0 ≤ f p-f q-(p-q)*f'q := by
  rcases lt_trichotomy q p with h | rfl | h
  · have hh := hf.le_slope_of_hasDerivAt hq hp h hd
    rw [slope_def_field] at hh
    have hmul := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    nlinarith
  · simp
  · have hh := hf.slope_le_of_hasDerivAt hp hq h hd
    rw [slope_def_field] at hh
    have hmul := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    nlinarith

/-- Actual CFC-log Umegaki contraction for the literal pure-output binary family.
The explicit coarse factor tends to zero as the overlap tends to one. -/
theorem scalar_contraction_sqrt (v : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    quantumRelEntropy (omega v p) (omega v q) ≤
      Real.sqrt (1-v^2)*TracialBinaryCQ.binaryDivergence p q := by
  have hh := convex_bregman_nonneg (lossPotential_convex v hv hv1) p q (lossFirst v q)
    ⟨hp,hp1⟩ ⟨hq,hq1⟩ (hasDerivAt_lossPotential v q hv hv1 hq hq1)
  rw [output_bregman v p q hv hv1 hq hq1,input_bregman p q hp hp1 hq hq1]
  unfold lossPotential lossFirst at hh
  nlinarith

lemma pureZero_posSemidef : pureZero.PosSemidef := by
  have he : pureZero = Matrix.vecMulVec (![1,0] : Fin 2 → ℂ) (star ![1,0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureZero,Matrix.vecMulVec]
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma pureOne_posSemidef (v : ℝ) (hv2 : v ^ 2 ≤ 1) : (pureOne v).PosSemidef := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hv2)
  let w : Fin 2 → ℂ := ![(v:ℂ),(Real.sqrt (1-v^2):ℂ)]
  have he : pureOne v = Matrix.vecMulVec w (star w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pureOne, Matrix.vecMulVec, w, ← Complex.ofReal_mul, ← pow_two]
    · ring
    · norm_cast
      nlinarith only [hs]
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma pure_onCommonSupport (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    TracialBinaryCQ.OnCommonSupport pureZero (pureOne v) := by
  refine ⟨pureZero_posSemidef,pureOne_posSemidef v (by nlinarith),?_,?_,?_⟩
  · simp [pureZero,Matrix.trace,Fin.sum_univ_two]
  · simp [pureOne,Matrix.trace,Fin.sum_univ_two]
  · have he : pureZero+pureOne v = (2:ℝ) • omega v (1/2) := by
      simp only [omega,TracialBinaryCQ.omega,smul_add,smul_smul]
      norm_num
    rw [he]
    exact (omega_posDef v (1/2) hv hv1 (by norm_num) (by norm_num)).smul (by norm_num)

/-- The concrete pure-output contraction at every finite faithful tracial helper,
with arbitrary noncommuting helper effects. -/
theorem tracial_contraction_sqrt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (v : ℝ) (hv : 0 < v) (hv1 : v < 1) {A B : Matrix n n ℂ}
    (hA : TracialBinaryCQ.FaithfulEffect A) (hB : TracialBinaryCQ.FaithfulEffect B) :
    quantumRelEntropy (TracialBinaryCQ.cqOutput pureZero (pureOne v) A)
      (TracialBinaryCQ.cqOutput pureZero (pureOne v) B) ≤
      Real.sqrt (1-v^2)*quantumRelEntropy (TracialBinaryCQ.pinchedState A)
        (TracialBinaryCQ.pinchedState B) :=
  TracialBinaryCQ.scalar_bound_transfer pureZero (pureOne v) (pure_onCommonSupport v hv hv1)
    (Real.sqrt (1-v^2)) (scalar_contraction_sqrt v hv hv1) hA hB

theorem scalar_ratio_contraction_sqrt (v : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (hD : 0 < TracialBinaryCQ.binaryDivergence p q) :
    quantumRelEntropy (omega v p) (omega v q) / TracialBinaryCQ.binaryDivergence p q ≤
      Real.sqrt (1-v^2) := by
  apply (div_le_iff₀ hD).mpr
  exact scalar_contraction_sqrt v hv hv1 p q hp hp1 hq hq1

theorem tracial_ratio_contraction_sqrt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (v : ℝ) (hv : 0 < v) (hv1 : v < 1) {A B : Matrix n n ℂ}
    (hA : TracialBinaryCQ.FaithfulEffect A) (hB : TracialBinaryCQ.FaithfulEffect B)
    (hD : 0 < quantumRelEntropy (TracialBinaryCQ.pinchedState A) (TracialBinaryCQ.pinchedState B)) :
    quantumRelEntropy (TracialBinaryCQ.cqOutput pureZero (pureOne v) A)
      (TracialBinaryCQ.cqOutput pureZero (pureOne v) B) /
      quantumRelEntropy (TracialBinaryCQ.pinchedState A) (TracialBinaryCQ.pinchedState B) ≤
      Real.sqrt (1-v^2) := by
  apply (div_le_iff₀ hD).mpr
  exact tracial_contraction_sqrt v hv hv1 hA hB

lemma omega_mul_trace (v p q : ℝ) (hv2 : v ^ 2 ≤ 1) :
    rTr (omega v p * omega v q) = 1-(1-v^2)*(p+q-2*p*q) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hv2)
  rw [omega_entries,omega_entries]
  simp [rTr,Matrix.trace,Fin.sum_univ_two,Complex.mul_re,
    -Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination 2*v^2*(1-p)*(1-q)*hs

/-- Explicit scalar trace expression for the actual noncommuting CFC-log divergence. -/
theorem quantumRelEntropy_trace_formula (v p q : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    quantumRelEntropy (omega v p) (omega v q) =
      logIntercept (radius v p)+logSlope (radius v p)*(1-2*(1-v^2)*p*(1-p)) -
      logIntercept (radius v q)-logSlope (radius v q)*(1-(1-v^2)*(p+q-2*p*q)) := by
  have ht : rTr (omega v p) = 1 := by
    simpa [rTr] using congrArg Complex.re (omega_trace v p)
  unfold quantumRelEntropy
  rw [matrixLog_omega v p hv hv1 hp hp1,matrixLog_omega v q hv hv1 hq hq1,
    mul_sub,rTr_sub,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,rTr_add,rTr_add,
    rTr_real_smul,rTr_real_smul,rTr_real_smul,rTr_real_smul,ht,
    omega_mul_trace v p p (by nlinarith),omega_mul_trace v p q (by nlinarith)]
  ring

end C003B.PureBinaryCQ
