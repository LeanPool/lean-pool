/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.LongWaveSector
public import LeanPool.C19Core.C19Fourier
public import Mathlib.Analysis.Calculus.Taylor

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac Set
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: Hessian. -/
abbrev Hessian := Fin 3 → Fin 3 → ℝ

/-- Exported C19Core declaration: trace. -/
def trace (H : Hessian) : ℝ := ∑ a, H a a

/-- Exported C19Core declaration: directionalCurvature. -/
def directionalCurvature (H : Hessian) (n : C19Neighbor) : ℝ :=
  ∑ a, ∑ b, (c19Coord a n : ℝ) * (c19Coord b n : ℝ) * H a b

/-- Exported C19Core declaration: weights_sum. -/
theorem weights_sum : ∑ n : C19Neighbor, c19Weight n = 24 := by
  simp_rw [c19_weight_is_integer_weight]
  exact_mod_cast (show ∑ n : C19Neighbor, c19IntegerWeight n = 24 by decide)

/-- Exported C19Core declaration: curvature_sum. -/
theorem curvature_sum (H : Hessian) :
    ∑ n, c19Weight n * directionalCurvature H n = 12 * trace H := by
  have hm (a b : Fin 3) :
      ∑ n : C19Neighbor, c19Weight n * (c19Coord a n : ℝ) * (c19Coord b n : ℝ) =
        if a = b then 12 else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (c19_second_moment_isotropic a b)
    simp only [c19SecondMoment, Int.cast_sum, Int.cast_mul, ← c19_weight_is_integer_weight] at h
    by_cases hab : a = b <;> simpa [hab] using h
  unfold directionalCurvature trace
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := C19Neighbor), ← Finset.sum_mul, hm]
  simp [ite_mul, ← Finset.mul_sum]

/-- Exported C19Core declaration: symmetricDifference. -/
def symmetricDifference (g : C19Lattice Site) (c : Site → ℝ) (i : Site) (n : C19Neighbor) : ℝ :=
  c (g.neighbor i n) + c (g.neighbor i (c19Reverse n)) - 2 * c i

/-- Exported C19Core declaration: spring_eq_symmetric. -/
theorem spring_eq_symmetric (g : C19Lattice Site) (c : Site → ℝ) (i : Site) :
    spring g c i = ∑ n, c19Weight n * symmetricDifference g c i n := by
  let rev : C19Neighbor ≃ C19Neighbor :=
    ⟨c19Reverse, c19Reverse, c19_reverse_involutive, c19_reverse_involutive⟩
  have h := rev.sum_comp (fun n => c19Weight n * (c (g.neighbor i n) - c i))
  change (∑ n, c19Weight (c19Reverse n) * (c (g.neighbor i (c19Reverse n)) - c i)) = _ at h
  simp_rw [c19_reverse_weight] at h
  unfold spring symmetricDifference
  simp_rw [show ∀ n : C19Neighbor,
      c (g.neighbor i n) + c (g.neighbor i (c19Reverse n)) - 2 * c i =
        (c (g.neighbor i n) - c i) + (c (g.neighbor i (c19Reverse n)) - c i) by
    intro n; ring, mul_add, Finset.sum_add_distrib, h]
  ring

/-- The paired spatial Taylor remainder is specified per offset, independently of the force. -/
def SpatialTaylor (g : C19Lattice Site) (ε M : ℝ) (c : Site → ℝ)
    (H : Site → Hessian) : Prop :=
  ∀ i n, |symmetricDifference g c i n - ε^2 * directionalCurvature (H i) n| ≤ M * ε^4

/-- Exported C19Core declaration: spring_consistency. -/
theorem spring_consistency (g : C19Lattice Site) (ε M : ℝ)
    (c : Site → ℝ) (H : Site → Hessian) (hTaylor : SpatialTaylor g ε M c H) (i : Site) :
    |spring g c i - 12 * ε^2 * trace (H i)| ≤ 24 * M * ε^4 := by
  rw [spring_eq_symmetric, show 12 * ε^2 * trace (H i) =
    ∑ n, c19Weight n * (ε^2 * directionalCurvature (H i) n) by
      simp_rw [mul_left_comm (c19Weight _) (ε^2), ← Finset.mul_sum]
      rw [curvature_sum]; ring]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ n, |c19Weight n * (symmetricDifference g c i n -
        ε^2 * directionalCurvature (H i) n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : C19Neighbor, c19Weight n * (M * ε^4) := by
      apply Finset.sum_le_sum
      intro n _
      rw [abs_mul, abs_of_pos (c19_weight_positive n)]
      exact mul_le_mul_of_nonneg_left (hTaylor i n) (c19_weight_positive n).le
    _ = _ := by rw [← Finset.sum_mul, weights_sum]; ring

/-- Acceleration of the reference equations in the coordinate X = ε i and native time. -/
def effectiveForce (ε : ℝ) (q : Amplitudes Site) (H : Site → Hessian) : Amplitudes Site :=
  fun i => (matterForce (q i).1 (q i).2,
    substrateForce (q i).1 (q i).2 + 12 * ε^2 * trace (H i))

/-- Exported C19Core declaration: Within. -/
def Within (q r : Amplitudes Site) (E : ℝ) : Prop :=
  ∀ i, |(q i).1 - (r i).1| ≤ E ∧ |(q i).2 - (r i).2| ≤ E

/-- A separate time-difference certificate for both sampled reference accelerations. -/
def TemporalTaylor (h M : ℝ) (old now next acceleration : Amplitudes Site) : Prop :=
  Within (fun i => (h^2)⁻¹ • (next i - 2 • now i + old i)) acceleration (M * h^2)

-- Scalar Taylor estimate generalized from the C19 Klein–Gordon smooth consistency proof.
/-- Exported C19Core declaration: taylor_eval_three. -/
private theorem taylor_eval_three (f : ℝ → ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hf : ContDiff ℝ 4 f) :
    taylorWithinEval f 3 (uIcc x y) x y =
      f x + (y - x) * iteratedDeriv 1 f x +
        (y - x)^2 / 2 * iteratedDeriv 2 f x +
        (y - x)^3 / 6 * iteratedDeriv 3 f x := by
  have hu : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hxy
  have hxmem : x ∈ uIcc x y := left_mem_uIcc
  have hderiv0 :
      iteratedDerivWithin 0 f (uIcc x y) x = iteratedDeriv 0 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv1 :
      iteratedDerivWithin 1 f (uIcc x y) x = iteratedDeriv 1 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv2 :
      iteratedDerivWithin 2 f (uIcc x y) x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have hderiv3 :
      iteratedDerivWithin 3 f (uIcc x y) x = iteratedDeriv 3 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, hderiv0, hderiv1, hderiv2, hderiv3,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Exported C19Core declaration: thirdOrderTaylorRemainder. -/
private def thirdOrderTaylorRemainder (f : ℝ → ℝ) (x step : ℝ) : ℝ :=
  f (x + step) -
    (f x + step * iteratedDeriv 1 f x + step^2 / 2 * iteratedDeriv 2 f x +
      step^3 / 6 * iteratedDeriv 3 f x)

/-- Exported C19Core declaration: abs_thirdOrderTaylorRemainder_le. -/
private theorem abs_thirdOrderTaylorRemainder_le (f : ℝ → ℝ) (x step M : ℝ)
    (hf : ContDiff ℝ 4 f) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) :
    |thirdOrderTaylorRemainder f x step| ≤ M * step^4 / 24 := by
  rcases eq_or_ne step 0 with rfl | hstep
  · simp [thirdOrderTaylorRemainder]
  have hdistinct : x ≠ x + step := fun h => hstep (by linarith)
  obtain ⟨y, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    hdistinct hf.contDiffOn
  rw [taylor_eval_three f x (x + step) hdistinct hf] at hrem
  norm_num at hrem
  have heq : thirdOrderTaylorRemainder f x step = iteratedDeriv 4 f y * step^4 / 24 := by
    simpa [thirdOrderTaylorRemainder, iteratedDeriv_one] using hrem
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ step^4)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM y) (by positivity)) (by norm_num)

/-- Fourth-order centered-difference consistency for an arbitrary smooth
function. The error constant is explicit and follows from Taylor's theorem. -/
theorem centered_second_error (f : ℝ → ℝ) (x h M : ℝ)
    (hf : ContDiff ℝ 4 f) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) :
    |f (x + h) - 2 * f x + f (x - h) - h^2 * iteratedDeriv 2 f x| ≤
      M * h^4 / 12 := by
  have hsum : f (x + h) - 2 * f x + f (x - h) - h^2 * iteratedDeriv 2 f x =
      thirdOrderTaylorRemainder f x h + thirdOrderTaylorRemainder f x (-h) := by
    simp only [thirdOrderTaylorRemainder, sub_eq_add_neg]
    ring
  rw [hsum]
  calc
    _ ≤ |thirdOrderTaylorRemainder f x h| + |thirdOrderTaylorRemainder f x (-h)| :=
      abs_add_le _ _
    _ ≤ M * h^4 / 24 + M * (-h)^4 / 24 :=
      add_le_add (abs_thirdOrderTaylorRemainder_le f x h M hf hM)
        (abs_thirdOrderTaylorRemainder_le f x (-h) M hf hM)
    _ = M * h^4 / 12 := by ring


/-- Compatible smooth one-dimensional restrictions of a periodic spatial profile
give the spatial Taylor data. The curvature hypothesis identifies their second
derivative with the quadratic form of the same spatial Hessian. -/
theorem spatialTaylor_of_smooth (g : C19Lattice Site) (ε M : ℝ)
    (c : Site → ℝ) (H : Site → Hessian) (line : Site → C19Neighbor → ℝ → ℝ)
    (hzero : ∀ i n, line i n 0 = c i)
    (hplus : ∀ i n, line i n ε = c (g.neighbor i n))
    (hminus : ∀ i n, line i n (-ε) = c (g.neighbor i (c19Reverse n)))
    (h₂ : ∀ i n, iteratedDeriv 2 (line i n) 0 = directionalCurvature (H i) n)
    (hs : ∀ i n, ContDiff ℝ 4 (line i n))
    (h₄ : ∀ i n t, |iteratedDeriv 4 (line i n) t| ≤ 12 * M) :
    SpatialTaylor g ε M c H := by
  intro i n
  have ht := centered_second_error (line i n) 0 ε (12 * M) (hs i n) (h₄ i n)
  rw [zero_add, zero_sub, hzero, hplus, hminus, h₂] at ht
  convert ht using 2
  · unfold symmetricDifference
    ring
  · ring

/-- Exported C19Core declaration: MacroPoint. -/
abbrev MacroPoint := Fin 3 → ℝ

/-- Exported C19Core declaration: macroHessian. -/
def macroHessian (f : MacroPoint → ℝ) (x : MacroPoint) : Hessian :=
  fun a b => fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1)

/-- Exported C19Core declaration: spatialLine. -/
def spatialLine (f : MacroPoint → ℝ) (x : MacroPoint) (n : C19Neighbor) (s : ℝ) : ℝ :=
  f (x + s • fun a => (c19Coord a n : ℝ))

/-- Exported C19Core declaration: affine_second_derivative. -/
private theorem affine_second_derivative (f : MacroPoint → ℝ) (x u : MacroPoint)
    (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • u)) 0 = fderiv ℝ (fderiv ℝ f) x u u := by
  have hline (s : ℝ) : HasDerivAt (fun a : ℝ => x + a • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add x
  have hfirst : deriv (fun s : ℝ => f (x + s • u)) =
      fun s => fderiv ℝ f (x + s • u) u := by
    funext s
    exact (((hf.differentiable two_ne_zero (x+s • u)).hasFDerivAt).comp_hasDerivAt s
      (hline s)).deriv
  rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst]
  have hgrad : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hcomp := (hgrad (x+(0:ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt 0 hcomp).deriv
  change deriv (fun s : ℝ => fderiv ℝ f (x+s • u) u) 0 =
    fderiv ℝ (fderiv ℝ f) (x+(0:ℝ) • u) u u at h
  simpa only [zero_smul, add_zero] using h

/-- Exported C19Core declaration: spatialLine_curvature. -/
theorem spatialLine_curvature (f : MacroPoint → ℝ) (x : MacroPoint) (n : C19Neighbor)
    (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (spatialLine f x n) 0 = directionalCurvature (macroHessian f x) n := by
  let u : MacroPoint := fun a => (c19Coord a n : ℝ)
  change iteratedDeriv 2 (fun s : ℝ => f (x + s • u)) 0 = _
  rw [affine_second_derivative f x u hf]
  have hu : u = ∑ a : Fin 3, u a • (Pi.single a 1 : MacroPoint) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, directionalCurvature, macroHessian, Finset.mul_sum, mul_assoc, u]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Smooth spatial profiles certify their own Hessian. The two sampling equalities
express alignment with the wrapped lattice and are independent of the dynamics. -/
theorem spatialTaylor_of_profile (g : C19Lattice Site) (ε M : ℝ)
    (f : MacroPoint → ℝ) (point : Site → MacroPoint) (hf : ContDiff ℝ 4 f)
    (hplus : ∀ i n, spatialLine f (point i) n ε = f (point (g.neighbor i n)))
    (hminus : ∀ i n, spatialLine f (point i) n (-ε) =
      f (point (g.neighbor i (c19Reverse n))))
    (h₄ : ∀ i n s, |iteratedDeriv 4 (spatialLine f (point i) n) s| ≤ 12 * M) :
    SpatialTaylor g ε M (fun i => f (point i)) (fun i => macroHessian f (point i)) := by
  refine spatialTaylor_of_smooth g ε M _ _ (fun i => spatialLine f (point i))
    (fun i n => by simp [spatialLine]) hplus hminus
    (fun i n => spatialLine_curvature f (point i) n (hf.of_le (by norm_num))) ?_ h₄
  intro i n
  exact hf.comp (by fun_prop)

/-- A smooth time profile gives the centered time certificate in both rows. -/
theorem temporalTaylor_of_smooth (h M t : ℝ) (hh : h ≠ 0)
    (p c : Site → ℝ → ℝ)
    (hp : ∀ i, ContDiff ℝ 4 (p i)) (hc : ∀ i, ContDiff ℝ 4 (c i))
    (hp₄ : ∀ i s, |iteratedDeriv 4 (p i) s| ≤ 12 * M)
    (hc₄ : ∀ i s, |iteratedDeriv 4 (c i) s| ≤ 12 * M) :
    TemporalTaylor h M (fun i => (p i (t-h), c i (t-h))) (fun i => (p i t, c i t))
      (fun i => (p i (t+h), c i (t+h)))
      (fun i => (iteratedDeriv 2 (p i) t, iteratedDeriv 2 (c i) t)) := by
    have cert (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (hf₄ : ∀ s, |iteratedDeriv 4 f s| ≤ 12 * M) :
      |(h^2)⁻¹ * (f (t+h)-2*f t+f (t-h)) - iteratedDeriv 2 f t| ≤ M*h^2 := by
      have ht := centered_second_error f t h (12 * M) hf hf₄
      have hs : 0 < h^2 := sq_pos_of_ne_zero hh
      rw [show (h^2)⁻¹ * (f (t+h)-2*f t+f (t-h)) - iteratedDeriv 2 f t =
        (f (t+h)-2*f t+f (t-h)-h^2*iteratedDeriv 2 f t)/h^2 by field_simp]
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      convert ht using 1
      ring
    intro i
    constructor
    · simpa [smul_eq_mul, two_nsmul, two_mul] using cert (p i) (hp i) (hp₄ i)
    · simpa [smul_eq_mul, two_nsmul, two_mul] using cert (c i) (hc i) (hc₄ i)

/-- Exported C19Core declaration: coupled_consistency. -/
theorem coupled_consistency (g : C19Lattice Site) (ε h Mx Mt : ℝ)
    (old now next : Amplitudes Site) (H : Site → Hessian)
    (hx : SpatialTaylor g ε Mx (fun i => (now i).2) H)
    (ht : TemporalTaylor h Mt old now next (effectiveForce ε now H)) :
    Within (fun i => (h^2)⁻¹ • (next i - 2 • now i + old i)) (collinearForce g now)
      (Mt * h^2 + 24 * Mx * ε^4) := by
  intro i
  have hspace := spring_consistency g ε Mx (fun i => (now i).2) H hx i
  have hr : 0 ≤ 24 * Mx * ε^4 := (abs_nonneg _).trans hspace
  have h1 := (ht i).1
  have h2 := (ht i).2
  change |((h^2)⁻¹ • (next i - 2 • now i + old i)).1 - (collinearForce g now i).1| ≤ _
    at h1
  refine ⟨h1.trans (le_add_of_nonneg_right hr), ?_⟩
  let a : ℝ := ((h^2)⁻¹ • (next i - 2 • now i + old i)).2
  change |a - (collinearForce g now i).2| ≤ _
  have he : |(effectiveForce ε now H i).2 - (collinearForce g now i).2| ≤
      24 * Mx * ε^4 := by
    rw [show (effectiveForce ε now H i).2 - (collinearForce g now i).2 =
      -(spring g (fun j => (now j).2) i - 12 * ε^2 * trace (H i)) by
        unfold effectiveForce collinearForce; ring, abs_neg]
    exact hspace
  calc
    _ = |(a - (effectiveForce ε now H i).2) +
        ((effectiveForce ε now H i).2 - (collinearForce g now i).2)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 he)

/-- At fixed native time the strict long-wave limit keeps the same local forces.
The omitted spatial term has a second-order rather than a fourth-order bound. -/
theorem local_consistency (g : C19Lattice Site) (ε h Mx Mt D : ℝ)
    (old now next : Amplitudes Site) (H : Site → Hessian) (hD : 0 ≤ D)
    (hMx : 0 ≤ Mx) (htrace : ∀ i, |trace (H i)| ≤ D)
    (hx : SpatialTaylor g ε Mx (fun i => (now i).2) H)
    (ht : TemporalTaylor h Mt old now next (effectiveForce 0 now H)) :
    Within (fun i => (h^2)⁻¹ • (next i - 2 • now i + old i)) (collinearForce g now)
      (Mt*h^2 + 24*Mx*ε^4 + 12*D*ε^2) := by
  have hn (i : Site) : |spring g (fun j => (now j).2) i| ≤ 24*Mx*ε^4 + 12*D*ε^2 := by
    let a := 12*ε^2*trace (H i)
    have ha : |a| ≤ 12*D*ε^2 := by
      dsimp [a]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12*ε^2)]
      calc
        _ ≤ 12*ε^2*D := mul_le_mul_of_nonneg_left (htrace i) (by positivity)
        _ = _ := by ring
    calc
      _ = |(spring g (fun j => (now j).2) i-a)+a| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add
        (spring_consistency g ε Mx (fun j => (now j).2) H hx i) ha)
  intro i
  have hp := (ht i).1
  have hc := (ht i).2
  change |((h^2)⁻¹ • (next i - 2 • now i + old i)).1-(collinearForce g now i).1| ≤ _
    at hp
  have hs : 0 ≤ 24*Mx*ε^4 + 12*D*ε^2 := by positivity
  refine ⟨hp.trans (by linarith), ?_⟩
  let a := ((h^2)⁻¹ • (next i - 2 • now i + old i)).2
  let l := (effectiveForce 0 now H i).2
  have hforce : (collinearForce g now i).2 = l + spring g (fun j => (now j).2) i := by
    simp [collinearForce, l, effectiveForce]
  change |a - (collinearForce g now i).2| ≤ _
  rw [hforce, show a-(l+spring g (fun j => (now j).2) i) =
    (a-l) + (-spring g (fun j => (now j).2) i) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_neg]
    simpa only [add_assoc] using add_le_add hc (hn i))

end
end C19Core.CoarseGraining
