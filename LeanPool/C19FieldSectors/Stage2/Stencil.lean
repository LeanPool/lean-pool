/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.Extended
public import Mathlib.Analysis.Calculus.Taylor

/-! # Stencil

The integer weights and the first and second moment identities originate in
G. D. Partin's earlier [C19 Fourier formalization][dirac-fourier].

[dirac-fourier]: https://github.com/gpartin/LeanDiracDerivation/blob/e2161e0936f181d4a5a9d49963a666f7cea42502/LeanDirac/C19Fourier.lean#L83-L104
-/

@[expose] public section

namespace LeanEinstein.Stage2.Stencil

noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction

/-- Three real spatial coordinates used to differentiate the continuum test field. -/
abbrev SpatialPoint := Fin 3 → ℝ
/-- Unit vector of a continuum coordinate axis. -/
def continuumAxis (i : Fin 3) : SpatialPoint := Pi.single i 1

/-- Integer coordinate offset of a C19 bond viewed as a real vector. -/
def continuumOffset (n : C19Neighbor) : SpatialPoint := fun a => (c19Coord a n : ℝ)

private theorem offset_expansion (n : C19Neighbor) :
    (∑ i : Fin 3, continuumOffset n i • continuumAxis i) = continuumOffset n := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, continuumAxis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h.symm, mul_zero]
  · simp

/-- Integer bond weight, two on faces and one on edges. -/
def c19IntegerWeight (direction : C19Neighbor) : ℤ :=
  if direction.val < 6 then 2 else 1

theorem c19_weight_is_integer_weight (direction : C19Neighbor) :
    c19Weight direction = (c19IntegerWeight direction : ℝ) := by
  unfold c19Weight LeanDirac.c19Weight c19IntegerWeight
  split <;> norm_num

/-- Weighted sum of the offsets along one coordinate axis. -/
def c19FirstMoment (axis : Fin 3) : ℤ :=
  ∑ direction, c19IntegerWeight direction * c19Coord axis direction

/-- Weighted sum of products of two offset coordinates. -/
def c19SecondMoment (axis other : Fin 3) : ℤ :=
  ∑ direction, c19IntegerWeight direction *
    c19Coord axis direction * c19Coord other direction

theorem c19_first_moment_zero (axis : Fin 3) :
    c19FirstMoment axis = 0 := by
  fin_cases axis <;> decide

theorem c19_second_moment_isotropic (axis other : Fin 3) :
    c19SecondMoment axis other = if axis = other then 12 else 0 := by
  fin_cases axis <;> fin_cases other <;> decide

private def spatialDelta (a b : Fin 3) : ℝ := if a=b then 1 else 0

private theorem continuum_second_moment (a b : Fin 3) :
    (∑ n : C19Neighbor, c19Weight n * continuumOffset n a * continuumOffset n b) =
      12*spatialDelta a b := by
  have h := congrArg (fun q : ℤ => (q:ℝ)) (c19_second_moment_isotropic a b)
  simpa [c19SecondMoment, continuumOffset, spatialDelta, c19_weight_is_integer_weight] using h

private theorem continuum_first_moment (a : Fin 3) :
    (∑ n : C19Neighbor, c19Weight n * continuumOffset n a) = 0 := by
  have h := congrArg (fun q : ℤ => (q:ℝ)) (c19_first_moment_zero a)
  simpa [c19FirstMoment, continuumOffset, c19_weight_is_integer_weight] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuum_linear_moment (A : SpatialPoint →L[ℝ] E) :
    ∑ n : C19Neighbor, c19Weight n • A (continuumOffset n) = 0 := by
  have hA (n : C19Neighbor) :
      A (continuumOffset n) = ∑ a : Fin 3, continuumOffset n a • A (continuumAxis a) := by
    conv_lhs => rw [← offset_expansion n]
    simp
  -- Rewrite only the application of A, keeping the coefficients fixed.
  calc
    _ = ∑ n : C19Neighbor, ∑ a : Fin 3,
        (c19Weight n*continuumOffset n a) • A (continuumAxis a) := by
      simp only [hA,Finset.smul_sum,smul_smul]
    _ = ∑ a : Fin 3, (∑ n : C19Neighbor, c19Weight n*continuumOffset n a) •
        A (continuumAxis a) := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]
    _ = _ := by simp [continuum_first_moment]

private theorem continuum_bilinear_moment (H : SpatialPoint →L[ℝ] (SpatialPoint →L[ℝ] E)) :
    (∑ n : C19Neighbor, c19Weight n • H (continuumOffset n) (continuumOffset n)) =
      (12:ℝ) • ∑ a : Fin 3, H (continuumAxis a) (continuumAxis a) := by
  have hH (n : C19Neighbor) :
      H (continuumOffset n) (continuumOffset n) =
        ∑ a : Fin 3, ∑ b : Fin 3, (continuumOffset n a*continuumOffset n b) •
          H (continuumAxis a) (continuumAxis b) := by
    conv_lhs => rw [← offset_expansion n]
    simp only [map_sum,sum_apply,smul_apply,
      map_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  calc
    _ = ∑ n : C19Neighbor, ∑ a : Fin 3, ∑ b : Fin 3,
        (c19Weight n*continuumOffset n a*continuumOffset n b) •
          H (continuumAxis a) (continuumAxis b) := by
      simp only [hH,Finset.smul_sum,smul_smul,mul_assoc]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
        (∑ n : C19Neighbor, c19Weight n*continuumOffset n a*continuumOffset n b) •
          H (continuumAxis a) (continuumAxis b) := by
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by
      rw [Finset.smul_sum]
      simp [continuum_second_moment,spatialDelta,ite_smul]

private theorem second_taylor_quotient (g : ℝ → E) (hg : ContDiff ℝ 2 g) :
    Tendsto (fun a : ℝ => (a^2)⁻¹ •
      (g a - (g 0+a • deriv g 0+(a^2/2) • deriv (deriv g) 0))) (𝓝 0) (𝓝 0) := by
  have h := taylor_tendsto (f := g) (x₀ := 0) (n := 2)
    convex_univ (Set.mem_univ _) hg.contDiffOn
  simpa [taylorWithinEval_succ,taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ,div_eq_mul_inv,one_div,show (1:ℝ)+1=2 by norm_num,mul_comm] using h

private theorem ray_derivatives (f : SpatialPoint → E) (hf : ContDiff ℝ 2 f)
    (x v : SpatialPoint) :
    deriv (fun a : ℝ => f (x+a • v)) 0 = fderiv ℝ f x v ∧
    deriv (deriv (fun a : ℝ => f (x+a • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  have hLine (a : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v a := by
    simpa using (((hasDerivAt_id a).smul_const v).const_add x)
  have hDeriv (a : ℝ) : deriv (fun s : ℝ => f (x+s • v)) a = fderiv ℝ f (x+a • v) v :=
    (((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt a (hLine a)).deriv
  constructor
  · simpa using hDeriv 0
  · rw [show deriv (fun a : ℝ => f (x+a • v)) = _ from funext hDeriv]
    have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
    have h := (hf'.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (hLine 0) (by simp))
    simpa [Function.comp_def] using (((ContinuousLinearMap.apply ℝ E
      v).hasFDerivAt).comp_hasDerivAt 0 h).deriv

/-- The spatial Laplacian at a smooth profile's observation point, defined
by the trace of its Hessian in the native cubic coordinates. -/
def continuumLaplacian (f : SpatialPoint → E) (x : SpatialPoint) : E :=
  ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x (continuumAxis i) (continuumAxis i)

/-- Weighted differences of a continuum field sampled at scaled C19 offsets. -/
def continuumC19Difference (f : SpatialPoint → E) (x : SpatialPoint) (a : ℝ) : E :=
  ∑ n : C19Neighbor, c19Weight n • (f (x+a • continuumOffset n)-f x)

/-- The weighted difference has the native factor six in front of the
Hessian trace. The first moment cancels and the error is o(a²). -/
theorem c19_continuum_difference_tendsto (f : SpatialPoint → E)
    (hf : ContDiff ℝ 2 f) (x : SpatialPoint) :
    Tendsto (fun a : ℝ => (a^2)⁻¹ • continuumC19Difference f x a) (𝓝[≠] 0)
      (𝓝 ((6:ℝ) • continuumLaplacian f x)) := by
  let A := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  let err (a : ℝ) (n : C19Neighbor) :=
    (a^2)⁻¹ • (f (x+a • continuumOffset n)-
      (f x+a • A (continuumOffset n)+(a^2/2) • H (continuumOffset n) (continuumOffset n)))
  have he (n : C19Neighbor) : Tendsto (fun a => err a n) (𝓝[≠] 0) (𝓝 0) := by
    let v := continuumOffset n
    have hC : ContDiff ℝ 2 (fun a : ℝ => f (x+a • v)) := hf.comp (by fun_prop)
    have hs := second_taylor_quotient _ hC
    obtain ⟨h1,h2⟩ := ray_derivatives f hf x v
    rw [h2,h1] at hs
    have h : Tendsto (fun a => err a n) (𝓝 0) (𝓝 0) := by
      simpa [err,A,H,v] using hs
    exact h.mono_left nhdsWithin_le_nhds
  have ht := tendsto_finsetSum Finset.univ (fun n _ => (he n).const_smul (c19Weight n))
  simp only [smul_zero,Finset.sum_const_zero] at ht
  have hlim := ht.add (tendsto_const_nhds (x := (6:ℝ) • continuumLaplacian f x))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : a ≠ 0 := ha
  have hterm (n : C19Neighbor) :
      (a^2)⁻¹ • (f (x+a • continuumOffset n)-f x) =
        err a n + ((a^2)⁻¹*a) • A (continuumOffset n) +
          (1/2:ℝ) • H (continuumOffset n) (continuumOffset n) := by
    unfold err
    rw [show (1/2:ℝ) = (a^2)⁻¹*(a^2/2) by field_simp [ha0]]
    simp only [← smul_smul, ← smul_add]
    congr 1
    abel
  unfold continuumC19Difference
  simp only [Finset.smul_sum]
  have hcomm (n : C19Neighbor) : (a^2)⁻¹ • (c19Weight n • (f (x+a • continuumOffset n)-f x)) =
      c19Weight n • ((a^2)⁻¹ • (f (x+a • continuumOffset n)-f x)) := by
    simp only [smul_smul,mul_comm]
  simp only [hcomm,hterm,smul_add,Finset.sum_add_distrib]
  have hswap (b t : ℝ) (v : E) : b • (t • v) = t • (b • v) := by
    simp only [smul_smul,mul_comm]
  simp_rw [hswap (c19Weight _) ((a^2)⁻¹*a), hswap (c19Weight _) (1/2:ℝ), ← Finset.smul_sum]
  rw [continuum_linear_moment,continuum_bilinear_moment,smul_zero,add_zero,smul_smul]
  norm_num [continuumLaplacian,A,H]

/-- Applied to a smooth function in cubic coordinates, the positive operator in
the native energy identity converges to minus the ordinary Laplacian. -/
theorem native_test_laplacian (f : SpatialPoint → ℝ) (hf : ContDiff ℝ 2 f)
    (x : SpatialPoint) :
    Tendsto (fun a : ℝ => FlatClock.L
      (fun i => f (x+a • (fun k => (i k : ℝ)))) 0 / a^2) (𝓝[≠] 0)
      (𝓝 (-continuumLaplacian f x)) := by
  have h := (c19_continuum_difference_tendsto f hf x).div_const (-6:ℝ)
  have target : (6:ℝ) • continuumLaplacian f x / (-6) = -continuumLaplacian f x := by
    simp only [smul_eq_mul]; ring
  rw [target] at h
  apply h.congr' (Eventually.of_forall fun a => ?_)
  change (a^2)⁻¹ * _ / (-6) = _
  unfold continuumC19Difference FlatClock.L radialLaplacian
  rw [Finset.mul_sum,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : (fun k => ((infiniteGeometry.neighbor 0 j k : ℤ) : ℝ)) = continuumOffset j := by
    funext k; simp [infiniteGeometry,continuumOffset]
  simp [hn, normalizedWeight, smul_eq_mul, show (fun _ : Fin 3 => (0:ℝ)) = (0 : SpatialPoint)
    from rfl]
  ring

end
end LeanEinstein.Stage2.Stencil
