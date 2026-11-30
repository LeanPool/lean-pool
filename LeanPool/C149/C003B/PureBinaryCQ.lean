/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.TracialBinaryCQ
public import LeanPool.C149.C003B.UmegakiHessian
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Pure binary classical–quantum states

This file computes the spectrum and logarithm of the two-state mixture and bounds
the resulting scalar BKM metric ratio.
-/

@[expose] public section


noncomputable section
open scoped MatrixOrder ComplexOrder
open Matrix Unitary
namespace C003B.PureBinaryCQ
open QuantumEntropy PositiveTrace

/-- Complex matrices on the two-dimensional output space. -/
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The projection onto the first basis vector. -/
def pureZero : M := !![1,0;0,0]
/-- The second pure-state matrix with real overlap parameter `v`. -/
def pureOne (v : ℝ) : M :=
  !![((v^2 : ℝ) : ℂ), ((v*Real.sqrt (1-v^2) : ℝ) : ℂ);
     ((v*Real.sqrt (1-v^2) : ℝ) : ℂ), ((1-v^2 : ℝ) : ℂ)]
/-- The binary mixture with probability `p` on the first state. -/
def omega (v p : ℝ) : M := TracialBinaryCQ.omega pureZero (pureOne v) p

/-- The difference between the first and second pure-state matrices. -/
def delta (v : ℝ) : M := pureZero - pureOne v

/-- The Bloch radius of the mixture at overlap `v` and probability `p`. -/
def radius (v p : ℝ) : ℝ := Real.sqrt (1-4*(1-v^2)*p*(1-p))
/-- The slope of the affine function interpolating logarithm at the two eigenvalues. -/
def logSlope (r : ℝ) : ℝ := (Real.log ((1+r)/2)-Real.log ((1-r)/2))/r
/-- The intercept of the affine function interpolating logarithm at the two eigenvalues. -/
def logIntercept (r : ℝ) : ℝ := Real.log ((1-r)/2)-logSlope r*((1-r)/2)

lemma omega_entries (v p : ℝ) :
    omega v p = !![((p+(1-p)*v^2 : ℝ) : ℂ), (((1-p)*v*Real.sqrt (1-v^2) : ℝ) : ℂ);
      (((1-p)*v*Real.sqrt (1-v^2) : ℝ) : ℂ), (((1-p)*(1-v^2) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega, TracialBinaryCQ.omega, pureZero, pureOne, Complex.real_smul] <;> ring

lemma omega_isHermitian (v p : ℝ) : (omega v p).IsHermitian := by
  rw [omega_entries]
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

lemma omega_trace (v p : ℝ) : Matrix.trace (omega v p) = 1 := by
  rw [omega_entries]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

lemma delta_trace (v : ℝ) : Matrix.trace (delta v) = 0 := by
  simp [delta,pureZero,pureOne,Matrix.trace,Fin.sum_univ_two]

lemma artanh_le_div_sqrt {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Real.artanh r ≤ r / Real.sqrt (1-r^2) := by
  rw [← Real.sinh_artanh (show r ∈ Set.Ioo (-1:ℝ) 1 by constructor <;> linarith)]
  exact Real.self_le_sinh_iff.mpr (Real.artanh_nonneg hr)

lemma omega_det (v p : ℝ) (hv2 : v ^ 2 ≤ 1) :
    Matrix.det (omega v p) = (((1-v^2)*p*(1-p) : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hv2)
  rw [omega_entries,Matrix.det_fin_two]
  change ((p+(1-p)*v^2:ℝ):ℂ)*(((1-p)*(1-v^2):ℝ):ℂ) -
    (((1-p)*v*Real.sqrt (1-v^2):ℝ):ℂ)*(((1-p)*v*Real.sqrt (1-v^2):ℝ):ℂ) = _
  push_cast
  have hsc : (Real.sqrt (1-v^2) : ℂ)^2 = ((1-v^2 : ℝ) : ℂ) := by exact_mod_cast hs
  push_cast at hsc
  linear_combination -((1-p)^2*v^2 : ℂ)*hsc

lemma radius_sq (v p : ℝ) (hv : 0 < v) (hv1 : v < 1) (_hp : 0 < p) (_hp1 : p < 1) :
    (radius v p)^2 = 1-4*(1-v^2)*p*(1-p) := by
  apply Real.sq_sqrt
  have he : 1-4*(1-v^2)*p*(1-p) = v^2+(1-v^2)*(2*p-1)^2 := by ring
  rw [he]
  have ha : 0 < 1-v^2 := by nlinarith
  positivity

lemma radius_pos (v p : ℝ) (hv : 0 < v) (hv1 : v < 1) (hp : 0 < p) (hp1 : p < 1) :
    0 < radius v p := by
  have hr := radius_sq v p hv hv1 hp hp1
  have hv2 : 0 < 1-v^2 := by nlinarith
  have hz := mul_nonneg hv2.le (sq_nonneg (2*p-1))
  have hr0 : 0 ≤ radius v p := Real.sqrt_nonneg _
  nlinarith [sq_pos_of_pos hv]

lemma radius_lt_one (v p : ℝ) (hv : 0 < v) (hv1 : v < 1) (hp : 0 < p) (hp1 : p < 1) :
    radius v p < 1 := by
  have hr := radius_sq v p hv hv1 hp hp1
  have ha : 0 < 1-v^2 := by nlinarith
  have hh := mul_pos (mul_pos ha hp) (sub_pos.mpr hp1)
  have hr0 : 0 ≤ radius v p := Real.sqrt_nonneg _
  nlinarith

lemma omega_eigenvalues (v p : ℝ) (hv : 0 < v) (hv1 : v < 1)
    (hp : 0 < p) (hp1 : p < 1) (i : Fin 2) :
    (omega_isHermitian v p).eigenvalues i = (1-radius v p)/2 ∨
    (omega_isHermitian v p).eigenvalues i = (1+radius v p)/2 := by
  let hA := omega_isHermitian v p
  let e := hA.eigenvalues
  have hspec : omega v p = spectralState hA.eigenvectorUnitary e := hA.spectral_theorem
  have ht := congrArg Complex.re (omega_trace v p)
  rw [hspec,trace_spectralState] at ht
  simp only [Complex.ofReal_re,Complex.one_re,Fin.sum_univ_two] at ht
  have hd := congrArg Complex.re hA.det_eq_prod_eigenvalues
  rw [omega_det v p (by nlinarith)] at hd
  simp only [Fin.prod_univ_two] at hd
  change (1-v^2)*p*(1-p) = ((e 0:ℂ)*(e 1:ℂ)).re at hd
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hd
  have hr := radius_sq v p hv hv1 hp hp1
  change e 0 + e 1 = 1 at ht
  have hte : e 1 = 1-e 0 := by linarith
  rw [hte] at hd
  have he : (e i-(1-radius v p)/2)*(e i-(1+radius v p)/2) = 0 := by
    fin_cases i
    · change (e 0-(1-radius v p)/2)*(e 0-(1+radius v p)/2) = 0
      nlinarith
    · change (e 1-(1-radius v p)/2)*(e 1-(1+radius v p)/2) = 0
      rw [hte]
      nlinarith
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

lemma omega_posDef (v p : ℝ) (hv : 0 < v) (hv1 : v < 1) (hp : 0 < p) (hp1 : p < 1) :
    (omega v p).PosDef := by
  apply (omega_isHermitian v p).posDef_iff_eigenvalues_pos.mpr
  intro i
  rcases omega_eigenvalues v p hv hv1 hp hp1 i with h | h
  · rw [h]; linarith [radius_lt_one v p hv hv1 hp hp1]
  · rw [h]; linarith [radius_pos v p hv hv1 hp hp1]

lemma matrixLog_omega (v p : ℝ) (hv : 0 < v) (hv1 : v < 1) (hp : 0 < p) (hp1 : p < 1) :
    matrixLog (omega v p) = logIntercept (radius v p) • (1:M) +
      logSlope (radius v p) • omega v p := by
  let hA := omega_isHermitian v p
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  let φ := conjStarAlgAut ℂ M U
  have he : omega v p = spectralState U e := hA.spectral_theorem
  have hr : radius v p ≠ 0 := (radius_pos v p hv hv1 hp hp1).ne'
  have hf (i : Fin 2) : Real.log (e i) =
      logIntercept (radius v p) + logSlope (radius v p)*e i := by
    rcases omega_eigenvalues v p hv hv1 hp hp1 i with h | h
    · change e i = _ at h
      rw [h]
      unfold logIntercept
      ring
    · change e i = _ at h
      rw [h]
      unfold logIntercept logSlope
      field_simp
      ring
  have hm (t : ℝ) (X : M) : φ (t • X) = t • φ X :=
    ((φ.toAlgEquiv.toLinearMap).restrictScalars ℝ).map_smul t X
  rw [he,matrixLog_spectralState]
  change φ (realDiagonal (Real.log ∘ e)) =
    logIntercept (radius v p) • (1:M) + logSlope (radius v p) • φ (realDiagonal e)
  rw [← map_one φ,← hm,← hm,← map_add]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp [realDiagonal,Complex.real_smul,hf]
  · simp [realDiagonal, hij]

/-- The exact pure-output scalar BKM ratio in Bloch-radius coordinates. -/
def metricRatio (v r : ℝ) : ℝ :=
  1-v^2/r^2*(1-(1-r^2)*Real.artanh r/r)

lemma metricRatio_le_sqrt (v r : ℝ) (hv : 0 < v) (hvr : v ≤ r) (hr1 : r < 1) :
    metricRatio v r ≤ Real.sqrt (1-v^2) := by
  have hr : 0 < r := lt_of_lt_of_le hv hvr
  have hv1 : v < 1 := lt_of_le_of_lt hvr hr1
  have ha : 0 < 1-v^2 := by nlinarith
  have hb : 0 < 1-r^2 := by nlinarith
  let s := Real.sqrt (1-r^2)
  let t := Real.sqrt (1-v^2)
  have hs : 0 < s := Real.sqrt_pos_of_pos hb
  have ht : 0 < t := Real.sqrt_pos_of_pos ha
  have hsq : s^2 = 1-r^2 := Real.sq_sqrt hb.le
  have htq : t^2 = 1-v^2 := Real.sq_sqrt ha.le
  have hst : s ≤ t := Real.sqrt_le_sqrt (by nlinarith)
  have hl := artanh_le_div_sqrt hr.le hr1
  change Real.artanh r ≤ r/s at hl
  have hl' : (1-r^2)*Real.artanh r/r ≤ s := by
    apply (div_le_iff₀ hr).mpr
    have hh := mul_le_mul_of_nonneg_left hl hb.le
    have he : (1-r^2)*(r/s) = s*r := by
      field_simp
      nlinarith
    rw [he] at hh
    exact hh
  have hc : 0 ≤ v^2/r^2 := div_nonneg (sq_nonneg v) (sq_nonneg r)
  have hfirst : metricRatio v r ≤ 1-v^2/r^2*(1-s) := by
    unfold metricRatio
    nlinarith
  have he : 1-v^2/r^2*(1-s) = 1-v^2/(1+s) := by
    have hrs : r^2 ≠ 0 := pow_ne_zero _ hr.ne'
    have hs1 : 1+s ≠ 0 := by positivity
    field_simp
    nlinarith
  have hd : v^2/(1+t) ≤ v^2/(1+s) :=
    div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  have het : 1-v^2/(1+t) = t := by
    field_simp
    nlinarith
  calc
    metricRatio v r ≤ 1-v^2/r^2*(1-s) := hfirst
    _ = 1-v^2/(1+s) := he
    _ ≤ 1-v^2/(1+t) := by linarith
    _ = t := het

end C003B.PureBinaryCQ
