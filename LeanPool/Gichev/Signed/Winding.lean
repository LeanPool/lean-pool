/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Local degree on a circle

We take the winding number of the argument of a complex-valued loop in
the punctured plane. The parameter interval is half open when counting
zeros, so its endpoints are never counted twice.
-/

@[expose] public section

open Finset unitInterval Real
noncomputable section
namespace ForgetDB.Harmonics.Signed

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- A boundary map t ↦ f(t) + i g(t), with no common zero. -/
structure Boundary where
  /-- The continuous complex trace of the boundary on the unit interval. -/
  path : C(I, ℂ)
  closes : path 1 = path 0
  avoids : ∀ t, path t ≠ 0

/-- The closed path of arguments of the nonvanishing boundary trace modulo `2π`. -/
def Boundary.angle (γ : Boundary) :
    Path ((γ.path 0).arg : Real.Angle) ((γ.path 0).arg : Real.Angle) where
  toFun t := ((γ.path t).arg : Real.Angle)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg_coe_angle (γ.avoids t)).comp γ.path.continuous.continuousAt
  source' := rfl
  target' := by rw [γ.closes]

/-- The integer winding number of the boundary trace about the origin. -/
def Boundary.degree (γ : Boundary) : ℤ :=
  AddCircle.windingNumber (p := 2 * π) (.of (.mk γ.angle))

theorem Boundary.lift (γ : Boundary) :
    ∃ θ : C(I, ℝ), θ 1 - θ 0 = (γ.degree : ℝ) * (2 * π) ∧
      ∀ t, (θ t : Real.Angle) = ((γ.path t).arg : Real.Angle) := by
  obtain ⟨θ, he, _⟩ := (AddCircle.isCoveringMap_coe (2 * π)).exists_path_lifts
    γ.angle.toContinuousMap (γ.path 0).arg rfl
  have hh : (γ.degree : ℝ) = (θ 1 - θ 0) / (2 * π) :=
    AddCircle.windingNumber_eq_div (p := 2 * π) γ.angle θ he
  exact ⟨θ, ((eq_div_iff two_pi_pos.ne').mp hh).symm, fun t => congrFun he t⟩

/-- Every integer between the endpoints requires a different parameter.
The curve can backtrack. -/
theorem crossing_count {m : ℕ} (f : C(I, ℝ)) (h : f 1 - f 0 = (m : ℝ))
    (Z : Finset I) (hz : ∀ t : I, t < 1 → ∀ j : ℤ, f t = j → t ∈ Z) :
    m ≤ #Z := by
  have hit (i : Fin m) : ∃ t : Z, f t = (⌈f 0⌉ : ℝ) + (i.val : ℝ) := by
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have hl := Int.le_ceil (f 0)
    have hu := Int.ceil_lt_add_one (f 0)
    have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have ht : (⌈f 0⌉ : ℝ) + i.val ∈ Set.Ico (f 0) (f 1) := ⟨by linarith, by linarith⟩
    have h01 : (0 : I) ≤ 1 := by exact show (0 : ℝ) ≤ 1 by norm_num
    obtain ⟨t, hmem, he⟩ := intermediate_value_Ico h01 f.continuous.continuousOn ht
    exact ⟨⟨t, hz t hmem.2 (⌈f 0⌉ + i.val) (by push_cast; exact he)⟩, he⟩
  choose t ht using hit
  have hi : Function.Injective t := by
    intro i j he
    have h' := (ht i).symm.trans ((congrArg (fun x : Z => f x) he).trans (ht j))
    exact Fin.ext (by exact_mod_cast add_left_cancel h')
  simpa using Fintype.card_le_of_injective t hi

/-- Each family of parallel rays separated by π is crossed at least
twice the absolute degree in one turn. -/
theorem angle_count (d : ℤ) (θ : C(I, ℝ)) (h : θ 1 - θ 0 = (d : ℝ) * (2 * π))
    (a : ℝ) (Z : Finset I)
    (hz : ∀ t : I, t < 1 → ∀ j : ℤ, θ t = j * π + a → t ∈ Z) :
    2 * d.natAbs ≤ #Z := by
  let f : C(I, ℝ) := ⟨fun t => (θ t - a) / π, by fun_prop⟩
  have he : f 1 - f 0 = 2 * (d : ℝ) := by
    change (θ 1 - a) / π - (θ 0 - a) / π = _
    rw [← sub_div, div_eq_iff pi_pos.ne']
    linarith
  have hi (t : I) (ht : t < 1) (j : ℤ) (hj : f t = j) : t ∈ Z := by
    apply hz t ht j
    exact sub_eq_iff_eq_add.mp ((div_eq_iff pi_pos.ne').mp hj)
  rcases le_total 0 d with hd | hd
  · have hh : (d.natAbs : ℝ) = d := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, abs_of_nonneg hd]
    exact crossing_count f (by push_cast; rw [he, hh]) Z hi
  · have hh : (d.natAbs : ℝ) = -d := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, abs_of_nonpos hd, Int.cast_neg]
    apply crossing_count ⟨fun t => -f t, f.continuous.neg⟩ _ Z
    · intro t ht j hj
      change -(f t) = j at hj
      exact hi t ht (-j) (by push_cast; linarith)
    · change -(f 1) - -(f 0) = _
      push_cast
      rw [hh]
      linarith

theorem Boundary.real_zeros (γ : Boundary) (Z : Finset I)
    (hz : ∀ t : I, t < 1 → (γ.path t).re = 0 → t ∈ Z) :
    2 * γ.degree.natAbs ≤ #Z := by
  obtain ⟨θ, he, ht⟩ := γ.lift
  apply angle_count γ.degree θ he (π / 2) Z
  intro t h j hj
  apply hz t h
  have hcos := congrArg Real.Angle.cos (ht t)
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe, hj, Real.cos_add_pi_div_two,
    Real.sin_int_mul_pi, neg_zero, Complex.cos_arg (γ.avoids t)] at hcos
  exact (div_eq_zero_iff.mp hcos.symm).resolve_right (norm_ne_zero_iff.mpr (γ.avoids t))

theorem Boundary.imag_zeros (γ : Boundary) (Z : Finset I)
    (hz : ∀ t : I, t < 1 → (γ.path t).im = 0 → t ∈ Z) :
    2 * γ.degree.natAbs ≤ #Z := by
  obtain ⟨θ, he, ht⟩ := γ.lift
  apply angle_count γ.degree θ he 0 Z
  intro t h j hj
  apply hz t h
  have hsin := congrArg Real.Angle.sin (ht t)
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, hj, add_zero, Real.sin_int_mul_pi,
    Complex.sin_arg] at hsin
  exact (div_eq_zero_iff.mp hsin.symm).resolve_right (norm_ne_zero_iff.mpr (γ.avoids t))

/-- The order bounds follow once one has the angular zero counts.
The finite sets may even overcount crossings. -/
theorem Boundary.degree_le_orders (γ : Boundary) (k l : ℕ) (Zf Zg : Finset I)
    (hf : ∀ t : I, t < 1 → (γ.path t).re = 0 → t ∈ Zf)
    (hg : ∀ t : I, t < 1 → (γ.path t).im = 0 → t ∈ Zg)
    (hk : #Zf ≤ 2 * k) (hl : #Zg ≤ 2 * l) :
    |γ.degree| ≤ (k : ℤ) ∧ |γ.degree| ≤ (l : ℤ) := by
  have := γ.real_zeros Zf hf
  have := γ.imag_zeros Zg hg
  rw [← Int.natCast_natAbs]
  omega

end ForgetDB.Harmonics.Signed
