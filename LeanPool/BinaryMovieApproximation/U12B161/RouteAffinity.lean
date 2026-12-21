/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B158.GeoKernel
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzbFlipLaw

/-! Pointwise affinity on the actual microscopic holding-time/state
trace, against the stationary reversed generator. The waiting
factors agree before integrating or projecting any silent jumps. -/

@[expose] public section
namespace U12B161
open A62U12.Ideal A62U12.Path A62U12.Flow Set Matrix
noncomputable section


variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)

/-- Square root of the stationary state weight. -/
def rho (i : X) := Real.sqrt (C.π i)

/-- Symmetric edge weight given by the geometric mean of opposite jump rates. -/
def symRate (i j : X) := Real.sqrt (C.rate i j)*Real.sqrt (C.rate j i)

omit [DecidableEq X] in
theorem rho_pos (i : X) : 0<rho C i := Real.sqrt_pos.mpr (C.positive i)

omit [DecidableEq X] in
theorem symRate_nonneg (i j : X) : 0≤symRate C i j := mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

omit [DecidableEq X] in
theorem reversed_escape_eq (i : X) : exits (reversedRival C) i=exits C i := reverse_exits C i

omit [DecidableEq X] in
theorem rate_geometric_gauge (i j : X) :
    Real.sqrt (C.rate i j)*Real.sqrt ((reversedRival C).rate i j)=
      (rho C j/rho C i)*symRate C i j := by
  change Real.sqrt (C.rate i j)*Real.sqrt (C.π j*C.rate j i/C.π i)=_
  rw [Real.sqrt_div (mul_nonneg (C.positive j).le (C.nonneg j i)),Real.sqrt_mul (C.positive j).le]
  unfold rho symRate
  ring

/-- Last state visited by a timed route, defaulting to the starting state. -/
def lastState (x : X) : List (ℝ×X)→X
  | []=>x
  | a::ls=>lastState a.2 ls

/-- Trace density with ordinary holding factors and geometrically symmetrized jumps. -/
def rootTrace (r : ℝ) (x : X) : List (ℝ×X)→ℝ
  | []=>Real.exp (-exits C x*r)
  | (s,y)::ls=>Real.exp (-exits C x*s)*symRate C x y*rootTrace r y ls

omit [DecidableEq X] in
theorem rootTrace_nonneg (r : ℝ) (x : X) (ls : List (ℝ × X)) : 0≤rootTrace C r x ls := by
  induction ls generalizing x with
  | nil => exact (Real.exp_pos _).le
  | cons a ls ih =>
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (symRate_nonneg C x a.2)) (ih a.2)

omit [DecidableEq X] in
theorem native_horizon_nonneg (r : ℝ) (x : X) (ls : List (ℝ × X)) : 0≤horizonD C 0 r x ls := by
  induction ls generalizing x with
  | nil => exact (Real.exp_pos _).le
  | cons a ls ih =>
    rcases a with ⟨s,j⟩
    simp only [horizonD,perturbed,zero_mul,add_zero,mul_one]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonneg x j)) (ih j)

omit [DecidableEq X] in
theorem native_route_affinity (r : ℝ) (x : X) (ls : List (ℝ × X)) :
    Real.sqrt (horizonD C 0 r x ls)*Real.sqrt (horizonD (reversedRival C) 0 r x ls)=
      (rho C (lastState x ls)/rho C x)*rootTrace C r x ls := by
  classical
  induction ls generalizing x with
  | nil =>
    simp only [horizonD,zero_mul,add_zero,reversed_escape_eq,lastState,rootTrace,
      div_self (rho_pos C x).ne',one_mul,←pow_two]
    exact Real.sq_sqrt (Real.exp_pos _).le
  | cons a ls ih =>
    rcases a with ⟨s,j⟩
    let h := Real.exp (-exits C x*s)
    let U := horizonD C 0 r j ls
    let V := horizonD (reversedRival C) 0 r j ls
    change _=(rho C (lastState j ls)/rho C x)*(h*symRate C x j*rootTrace C r j ls)
    simp only [horizonD,perturbed,zero_mul,add_zero,mul_one,reversed_escape_eq]
    change Real.sqrt (h*C.rate x j*U)*Real.sqrt (h*(reversedRival C).rate x j*V)=_
    have h0 : 0≤h := (Real.exp_pos _).le
    rw [Real.sqrt_mul (mul_nonneg h0 (C.nonneg x j)),
      Real.sqrt_mul (mul_nonneg h0 ((reversedRival C).nonneg x j)),
      Real.sqrt_mul h0,Real.sqrt_mul h0]
    rw [show (Real.sqrt h*Real.sqrt (C.rate x j)*Real.sqrt U)*
        (Real.sqrt h*Real.sqrt ((reversedRival C).rate x j)*Real.sqrt V)=
        (Real.sqrt h)^2*(Real.sqrt (C.rate x j)*Real.sqrt ((reversedRival C).rate x j))*
          (Real.sqrt U*Real.sqrt V) by ring]
    rw [Real.sq_sqrt h0,rate_geometric_gauge C x j,show Real.sqrt U*Real.sqrt V=_ from ih j]
    field_simp [(rho_pos C x).ne',(rho_pos C j).ne']

end
end U12B161
