/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Projection
public import LeanPool.C19Bell.Settings

/-! # The normalized spin table and its exact CHSH maximum -/

@[expose] public section

noncomputable section

namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born C19Born.Angles C19Pauli
open OneWord (Coeff unit)
open SpinTest (partner other_axis)
open scoped ComplexConjugate

/-- Two bra indices contracted against all four entries of one table. -/
def amplitude (T : Coeff) (u v : UniformCell2) : ℂ :=
  ∑ i, ∑ j, conj (u i) * conj (v j) * T i j

/-- Divide out only the sizes of the two basis vectors. -/
def weight (T : Coeff) (u v : UniformCell2) : ℝ :=
  Complex.normSq (amplitude T u v) / (size u * size v)

/-- Signed sum of the four joint spin weights. -/
def corr (T : Coeff) (u v : UniformCell2) : ℝ :=
  weight T u v - weight T u (partner v) -
    weight T (partner u) v + weight T (partner u) (partner v)

/-- Spin correlation for each pair of settings. -/
def table (T : Coeff) (u v : Bool → UniformCell2) (a b : Bool) : ℝ :=
  corr T (u a) (v b)

theorem contraction {T : Coeff} (hs : Origin.singlet T) (u v : UniformCell2) :
    amplitude T u v = conj (Exchange.det u v) * T 0 1 := by
  obtain ⟨a,b,_,c⟩ := hs
  simp [amplitude,Fin.sum_univ_two,a,b,c,Exchange.det]
  ring

theorem weight_law {T : Coeff} (hs : Origin.singlet T)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    weight T u v = Complex.normSq (T 0 1) * ((1 - (axis u).dot (axis v))/2) := by
  have pos := mul_pos (size_pos hu) (size_pos hv)
  have e := (div_eq_iff pos.ne').mp (Optics.overlap_angle hu hv)
  unfold weight
  rw [contraction hs,Complex.normSq_mul,Complex.normSq_conj,
    eq_sub_of_add_eq (SingletLaw.complement u v),e]
  apply (div_eq_iff pos.ne').mpr
  unfold Direction.dot
  ring

/-- A normalized single-word output has a fixed scale before settings
are specified. There is no renormalization by the sum of the outcomes. -/
theorem normalized {W : CubicalCell8} (nz : W 6 ≠ 0) :
    Origin.singlet (unit W) ∧ Complex.normSq (unit W 0 1) = 1/2 := by
  obtain ⟨p,a,b,c,d⟩ := OneWord.normalized W nz
  have q : Complex.normSq (unit W 0 1) = 1/2 := by
    rw [b,Complex.normSq_eq_norm_sq,norm_div,p,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine ⟨⟨a,d,?_,c.trans (congrArg Neg.neg b.symm)⟩,q⟩
  intro z
  rw [z,map_zero] at q
  norm_num at q

theorem weights {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    let T := unit W
    let d := (axis u).dot (axis v)
    weight T u v = (1-d)/4 ∧ weight T u (partner v) = (1+d)/4 ∧
    weight T (partner u) v = (1+d)/4 ∧ weight T (partner u) (partner v) = (1-d)/4 := by
  obtain ⟨s,p⟩ := normalized nz
  have a := SingletLaw.partner_ne hu
  have b := SingletLaw.partner_ne hv
  dsimp only
  rw [weight_law s hu hv,weight_law s hu b,weight_law s a hv,weight_law s a b,
    p,(other_axis u).2,(other_axis v).2]
  simp only [Direction.dot]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The two marginals are balanced on both sides, for every pair
of input directions. All four weights are squared norms. -/
theorem law {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    let T := unit W
    let a := weight T u v
    let b := weight T u (partner v)
    let c := weight T (partner u) v
    let d := weight T (partner u) (partner v)
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b+c+d = 1 ∧ a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = 1/2 ∧ b+d = 1/2 ∧
    corr T u v = -((axis u).dot (axis v)) := by
  have pos (x y : UniformCell2) : 0 ≤ weight (unit W) x y :=
    by
      unfold weight size LeanDirac.uniformCell2Density
      exact div_nonneg (Complex.normSq_nonneg _) (mul_nonneg
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  obtain ⟨a,b,c,d⟩ := weights nz hu hv
  dsimp only
  refine ⟨pos _ _,pos _ _,pos _ _,pos _ _,?_⟩
  unfold corr
  rw [a,b,c,d]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem correlation {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    corr (unit W) u v = -((axis u).dot (axis v)) :=
  (law nz hu hv).2.2.2.2.2.2.2.2.2

end C19Bell.FixedPair

namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born.Angles C19Pauli
open OneWord (unit)

private theorem squares (r : ℝ) (hr : r ^ 2 = 2) (a b c d : ℝ) :
    r * (a*c + a*d + b*c - b*d) ≤ a^2 + b^2 + c^2 + d^2 := by
  have eq : (r*a-c-d)^2 + (r*b-c+d)^2 =
      2*(a^2+b^2+c^2+d^2 - r*(a*c+a*d+b*c-b*d)) := by
    linear_combination (a^2+b^2)*hr
  linarith only [eq,sq_nonneg (r*a-c-d),sq_nonneg (r*b-c+d)]

theorem axes (a b c d : Direction)
    (ha : a.dot a = 1) (hb : b.dot b = 1) (hc : c.dot c = 1) (hd : d.dot d = 1) :
    |a.dot c + a.dot d + b.dot c - b.dot d| ≤ 2 * Real.sqrt 2 := by
  have lim (r : ℝ) (hr : r ^ 2 = 2) :
      r * (a.dot c + a.dot d + b.dot c - b.dot d) ≤ 4 := by
    unfold Direction.dot at *
    linarith only [ha,hb,hc,hd,squares r hr a.x b.x c.x d.x,
      squares r hr a.y b.y c.y d.y,squares r hr a.z b.z c.z d.z]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp
  rw [show ∀ x : ℝ, Real.sqrt 2 * |x| = |Real.sqrt 2 * x| from
    fun x => by rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]]
  apply abs_le.mpr
  constructor
  · linarith only [h,lim (-Real.sqrt 2) (by rw [neg_sq,h])]
  · linarith only [h,lim (Real.sqrt 2) h]

theorem ceiling {W : CubicalCell8} (nz : W 6 ≠ 0)
    {u v : Bool → UniformCell2} (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    |score (table (unit W) u v)| ≤ 2 * Real.sqrt 2 := by
  have e : (fun a b => -table (unit W) u v a b) =
      fun a b => (axis (u a)).dot (axis (v b)) := by
    funext a b
    rw [table,correlation nz (hu a) (hv b),neg_neg]
  have z := axes _ _ _ _ (axis_unit_of_input (hu false)) (axis_unit_of_input (hu true))
    (axis_unit_of_input (hv false)) (axis_unit_of_input (hv true))
  rw [← abs_neg,← SingletLaw.score_neg,e]
  exact z

/-- Fixed directions, independent of the word, preparation and time step. -/
theorem optimal :
    ∃ u v : Bool → UniformCell2,
      (∀ i, u i ≠ 0 ∧ axis (u i) = inputAxis i) ∧
      (∀ j, v j ≠ 0 ∧ axis (v j) = analyzerAxis j) ∧
      ∀ W : CubicalCell8, W 6 ≠ 0 →
        score (table (unit W) u v) = -(2 * Real.sqrt 2) := by
  choose u hu au using fun i => SingletLaw.realize_axis (inputAxis i) (input_unit i)
  choose v hv av using fun i => SingletLaw.realize_axis (analyzerAxis i) (analyzer_unit i)
  refine ⟨u,v,fun i => ⟨hu i,au i⟩,fun i => ⟨hv i,av i⟩,?_⟩
  intro W nz
  have h : score (fun i j => -table (unit W) u v i j) = 2 * Real.sqrt 2 := by
    apply contrast_score
    intro i j
    rw [table,correlation nz (hu i) (hv j),au,av,neg_neg]
  rw [SingletLaw.score_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end C19Bell.FixedPair
