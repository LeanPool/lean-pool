/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Origin

/-! # The unique invariant line for simultaneous cubical turns -/

@[expose] public section

noncomputable section

namespace C19Bell.CommonTurn
open LeanDirac
open OneWord (Coeff)
open Complex (I)

/-- First two components of a four-spinor. -/
def upper (z : CubicalCell4) : UniformCell2 := ![z 0,z 1]

/-- Spin action induced by a cubical turn. -/
def spin (t : ℝ) (a : Fin 3) (v : UniformCell2) : UniformCell2 :=
  upper (standardCubicalContinuousTurn t a ![v 0,v 1,0,0])

/-- Lower components are unrestricted. Both embeddings induce the
same action on the two spin coordinates. -/
theorem both (t : ℝ) (a : Fin 3) (z : CubicalCell4) :
    let r := standardCubicalContinuousTurn t a z
    cubicalContinuousTurn t a (cubicalDiracEmbedMinus z) = cubicalDiracEmbedMinus r ∧
    cubicalContinuousTurn t a (cubicalDiracEmbedPlus z) = cubicalDiracEmbedPlus r ∧
    upper r = spin t a (upper z) := by
  refine ⟨cubical_continuous_turn_intertwines_minus t a z,
    cubical_continuous_turn_intertwines_plus t a z,?_⟩
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [upper,spin,standardCubicalContinuousTurn,standardCubicalRotorCoefficients,
      standardCubicalSpin,standardCubicalPlaneBivector,standardCubicalGamma,
      cubicalStandardAlphaX,cubicalStandardAlphaY,cubicalStandardAlphaZ]

/-- Turn the first and second spin indices by the same rotor. -/
def turn (t : ℝ) (a : Fin 3) (T : Coeff) : Coeff :=
  fun i j => spin t a (fun x => spin t a (fun y => T x y) j) i

theorem components (t : ℝ) (v : UniformCell2) :
    let c := (Real.cos (t/2) : ℂ)
    let s := (Real.sin (t/2) : ℂ)
    spin t 0 v = ![(c+I*s)*v 0,(c-I*s)*v 1] ∧
    spin t 1 v = ![c*v 0-s*v 1,s*v 0+c*v 1] ∧
    spin t 2 v = ![c*v 0-I*s*v 1,c*v 1-I*s*v 0] := by
  intro c s
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [spin,upper,standardCubicalContinuousTurn,standardCubicalRotorCoefficients,
      standardCubicalSpin,standardCubicalPlaneBivector,standardCubicalGamma,
      cubicalStandardAlphaX,cubicalStandardAlphaY,cubicalStandardAlphaZ,
      c,s,div_eq_mul_inv,mul_comm] <;>
    ring_nf <;> norm_num [pow_succ,Complex.I_sq] <;> ring

/-- All four amplitudes after the half-turns of the cube. -/
theorem half (T : Coeff) :
    turn Real.pi 0 T = ![![-T 0 0,T 0 1],![T 1 0,-T 1 1]] ∧
    turn Real.pi 1 T = ![![T 1 1,-T 1 0],![-T 0 1,T 0 0]] ∧
    turn Real.pi 2 T = ![![-T 1 1,-T 1 0],![-T 0 1,-T 0 0]] := by
  refine ⟨?_,?_,?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [turn,(components _ _).1,(components _ _).2.1,(components _ _).2.2,
      ← mul_assoc]

/-- A basis for the line found by the turn test. -/
def J : Coeff := ![![0,1],![-1,0]]

/-- Invariance under each of the three half turns. -/
def fixed (T : Coeff) : Prop := ∀ a, turn Real.pi a T = T

theorem stays (z : ℂ) (t : ℝ) (a : Fin 3) : turn t a (z • J) = z • J := by
  have trig (w : ℂ) : Complex.sin w ^ 2 = 1 - Complex.cos w ^ 2 :=
    eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq w)
  funext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [turn,components,J] <;> ring_nf <;>
    norm_num [trig,Complex.I_sq] <;> ring

theorem fixed_iff (T : Coeff) : fixed T ↔ T = T 0 1 • J := by
  constructor
  · intro h
    have z := (h 0).symm.trans (half T).1
    have y := (h 1).symm.trans (half T).2.1
    have a : T 0 0 = 0 := Exchange.self_neg_zero (congrFun (congrFun z 0) 0)
    have b : T 1 1 = 0 := Exchange.self_neg_zero (congrFun (congrFun z 1) 1)
    have c : T 1 0 = -T 0 1 := congrFun (congrFun y 1) 0
    funext i j
    fin_cases i <;> fin_cases j <;> simp [J,a,b,c]
  · intro h a
    rw [h,stays]

theorem sum_turns (T : Coeff) :
    T + turn Real.pi 0 T + turn Real.pi 1 T + turn Real.pi 2 T =
      ((T 0 1 - T 1 0) • J) + ((T 0 1 - T 1 0) • J) := by
  rw [(half T).1,(half T).2.1,(half T).2.2]
  funext i j
  fin_cases i <;> fin_cases j <;> simp only [Pi.add_apply] <;> simp [J] <;> ring
/-- Only three entries of two quarter turns are needed. -/
theorem quarters (T : Coeff) :
    2 * turn (Real.pi / 2) 1 T 0 0 = T 0 0 - T 0 1 - T 1 0 + T 1 1 ∧
    2 * turn (Real.pi / 2) 1 T 0 1 = T 0 0 + T 0 1 - T 1 0 - T 1 1 ∧
    2 * turn (Real.pi / 2) 2 T 0 1 = T 0 1 - T 1 0 - I * (T 0 0 + T 1 1) := by
  have ang : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have sq : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨?_,?_,?_⟩ <;>
    simp [turn,components,ang,Real.sin_pi_div_four,Real.cos_pi_div_four] <;>
    ring_nf <;> norm_num [sq,Complex.I_sq] <;> ring

/-- A common scalar is allowed separately for each rotation. No
exchange rule, exact equality of phases or normalization is assumed. -/
def invariantLine (T : Coeff) : Prop :=
  ∀ t a, ∃ c : ℂ, turn t a T = c • T

theorem line_fixed {T : Coeff} (h : invariantLine T) : fixed T := by
  obtain ⟨z,e⟩ := h Real.pi 0
  obtain ⟨y,f⟩ := h (Real.pi / 2) 1
  obtain ⟨x,g⟩ := h (Real.pi / 2) 2
  have m := e.symm.trans (half T).1
  have a : z * T 0 0 = -T 0 0 := congrFun (congrFun m 0) 0
  have b : z * T 0 1 = T 0 1 := congrFun (congrFun m 0) 1
  have c : z * T 1 0 = T 1 0 := congrFun (congrFun m 1) 0
  have d : z * T 1 1 = -T 1 1 := congrFun (congrFun m 1) 1
  obtain ⟨p,q,r⟩ := quarters T
  rw [f] at p q
  rw [g] at r
  simp only [Pi.smul_apply,smul_eq_mul] at p q r
  apply (fixed_iff T).mpr
  by_cases hz : z = 1
  · rw [hz,one_mul] at a d
    have u := Exchange.self_neg_zero a
    have v := Exchange.self_neg_zero d
    have t : T 1 0 = -T 0 1 := by rw [u,v] at p; linear_combination p
    funext i j
    fin_cases i <;> fin_cases j <;> simp [J,u,v,t]
  · have kill (w : ℂ) (eq : z * w = w) : w = 0 :=
      (mul_eq_zero.mp (show (z-1)*w = 0 by rw [sub_mul,one_mul,eq,sub_self])).resolve_left
        (sub_ne_zero.mpr hz)
    have u := kill _ b
    have v := kill _ c
    rw [u,v] at q r
    have diff : T 0 0 = T 1 1 := by linear_combination -q
    have sum : T 0 0 + T 1 1 = 0 := by
      apply (mul_eq_zero.mp (show I * (T 0 0 + T 1 1) = 0 by linear_combination r)).resolve_left
      exact Complex.I_ne_zero
    have w : T 0 0 = 0 := by linear_combination (sum + diff) / 2
    have t : T 1 1 = 0 := diff.symm.trans w
    funext i j
    fin_cases i <;> fin_cases j <;> simp [J,u,v,w,t]

theorem invariant_iff (T : Coeff) :
    invariantLine T ↔ T = 0 ∨ Origin.singlet T := by
  constructor
  · intro h
    have p := (fixed_iff T).mp (line_fixed h)
    by_cases e : T 0 1 = 0
    · left
      rw [p,e,zero_smul]
    right
    rw [p]
    simp [Origin.singlet,J,e]
  · rintro (rfl|⟨a,b,_,d⟩) t i
    · exact ⟨1,by simpa using stays 0 t i⟩
    have p : T = T 0 1 • J := by
      funext x y
      fin_cases x <;> fin_cases y <;> simp [J,a,b,d]
    exact ⟨1,by rw [one_smul,p,stays]⟩

end C19Bell.CommonTurn
