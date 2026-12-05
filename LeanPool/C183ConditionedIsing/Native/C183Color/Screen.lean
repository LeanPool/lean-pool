/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Activity

/-! Exact anisotropic screening at one original physical occurrence.
This is the actual pair of even/odd activities used in the finite
mixed partition. It is not an estimate on the whole logarithm. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
omit [NeZero L] in
theorem based_sign_abs (B : Mark L) (e : Bond L) : |basedSign B e|=1 := by
  unfold basedSign flipSign paritySign
  rw [abs_neg]
  exact spin_mag _

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem occurrence_theta_invert (β t : ℝ) (a s : Mark L) {R : ℕ} (r : R ≤ L)
    (c : Short s R) : shortTheta β t (invert a) s r c= -shortTheta β t a s r c := by
  have each (e : Bond L) :
      bondRead (invert a) (pocketSpin s r c) e= -bondRead a (pocketSpin s r c) e := by
    cases z : e.1 <;> simp [bondRead,z,invert_spin,neg_mul]
  unfold shortTheta
  simp_rw [each,sum_neg_distrib]
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The bond cost with an additional charge for each vertical bond. -/
def anisotropicCost (J t : ℝ) (E : Finset (Bond L)) : ℝ :=
  2*(J-t)*(E.card:ℝ)+2*t*(verticalSize E:ℝ)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem native_occurrence_color_bounds {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (a s B : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) :
    |evenActivity β J t a s r c|≤Real.exp (-β*anisotropicCost J t (wallBonds s c.val)) ∧
    |oddActivity β J t a s B r c|≤Real.exp (-β*anisotropicCost J t (wallBonds s c.val)) := by
  let K := Real.exp (-β*anisotropicCost J t (wallBonds s c.val))
  let θ := shortTheta β t a s r c
  let u := -2*β*J*((wallBonds s c.val).card:ℝ)
  have p : Real.exp (u+θ)≤K :=
    Real.exp_le_exp.mpr (piece_anisotropic β0 t0 a (pocketSpin s r c) (wallBonds s c.val))
  have n : Real.exp (u-θ)≤K := by
    have hn := Real.exp_le_exp.mpr (piece_anisotropic (J:=J) β0 t0 (invert a) (pocketSpin s r c)
      (wallBonds s c.val))
    change Real.exp (u+shortTheta β t (invert a) s r c)≤K at hn
    rw [occurrence_theta_invert β t a s r c,←sub_eq_add_neg] at hn
    exact hn
  have E : evenActivity β J t a s r c=(Real.exp (u+θ)+Real.exp (u-θ))/2 := by
    change Real.exp u*Real.cosh θ=_
    rw [Real.cosh_eq,Real.exp_add,sub_eq_add_neg,Real.exp_add]
    ring
  have O : |oddActivity β J t a s B r c|=|(Real.exp (u+θ)-Real.exp (u-θ))/2| := by
    unfold oddActivity
    rw [abs_mul,based_sign_abs,one_mul]
    change |Real.exp u*Real.sinh θ|=_
    simp only [Real.sinh_eq,sub_eq_add_neg,Real.exp_add]
    congr 1
    ring
  constructor
  · rw [E,abs_of_nonneg (by positivity)]
    change _≤K
    linarith
  · rw [O,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    change |Real.exp (u+θ)-Real.exp (u-θ)|/2≤K
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith [Real.exp_pos (u+θ),Real.exp_pos (u-θ)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem activation_cost_lower {J t : ℝ} (t0 : 0 ≤ t) (gap : t < J)
    (L4 : 4 ≤ L) (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) :
    8*J-4*t≤anisotropicCost J t (wallBonds s c.val) := by
  have p4 : (4:ℝ)≤(wallBonds s c.val).card :=
    by exact_mod_cast wall_at_least_four L4 s c.val
  have v2 : (2:ℝ)≤verticalSize (wallBonds s c.val) :=
    by exact_mod_cast compact_wall_vertical_two s c.val (c.property.trans_le r)
  unfold anisotropicCost
  nlinarith only [mul_nonneg (sub_nonneg.mpr gap.le) (sub_nonneg.mpr p4),
    mul_nonneg t0 (sub_nonneg.mpr v2)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem native_screened_short_oscillation {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (gap : t < J)
    (L4 : 4 ≤ L) (a b s B : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) (i : Point L)
    (oneMark : ∀ x : Point L,x≠i→a x.1 x.2=b x.1 x.2) :
    let D := if i∈shortLocalMarkSites s c then 2*Real.exp (-β*(8*J-4*t)) else 0
    |evenActivity β J t a s r c-evenActivity β J t b s r c|≤D ∧
      |oddActivity β J t a s B r c-oddActivity β J t b s B r c|≤D := by
  dsimp only
  by_cases h : i∈shortLocalMarkSites s c
  · rw [ite_eq_left h]
    have a' := native_occurrence_color_bounds (J:=J) β0 t0 a s B r c
    have b' := native_occurrence_color_bounds (J:=J) β0 t0 b s B r c
    have e : Real.exp (-β*anisotropicCost J t (wallBonds s c.val))≤
        Real.exp (-β*(8*J-4*t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (activation_cost_lower t0 gap L4 s r c)
        (neg_nonpos.mpr β0))
    constructor
    · exact (abs_sub _ _).trans ((add_le_add (a'.1.trans e) (b'.1.trans e)).trans_eq (by ring))
    · exact (abs_sub _ _).trans ((add_le_add (a'.2.trans e) (b'.2.trans e)).trans_eq (by ring))
  · have e := literal_color_locality β J t a b s B r c (fun x hx=>oneMark x (by
      intro q
      exact h (q ▸ hx)))
    rw [ite_eq_right h,e.1,e.2]
    simp

end
end C183Color
