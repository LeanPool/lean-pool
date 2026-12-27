/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Lattice transport: the specified source model

Candidate model only. Claims only what Lean proves.

This project formalizes one specified dynamical model, not a formula read
off a target: the discrete wave equation on the half-line of `Nat` sites,
over exact rationals, with coupling `c : Rat` and the explicit two-step
update

`u (t+2) x = 2 * u (t+1) x - u t x + c * (u (t+1) (x+1) + leftNb (u (t+1)) x
- 2 * u (t+1) x)`,

where `leftNb u 0 = u 1` is the mirror (even reflection) boundary at the
origin and `leftNb u (x+1) = u x` in the interior. The mirror choice is part
of the specified model: it makes the constant field and the checkerboard
field exact modes, and it is stated here rather than hidden.

Background: Joseph Bolle, main paper, Zenodo DOI 10.5281/zenodo.24525538 (CC
BY 4.0 background record, distinct from this Apache-2.0 Lean source by Joe
Bolle with Kai). The lattice foundation context is Greg D. Partin's C19
construction, published upstream as MIT-licensed C19Core. The Lean Pool
port is recorded separately in the manifest.
Whether a physical lattice realizes this equation, and with what coupling,
is not proved here; `c` is a declared parameter.

Overlap fence. StringModes treats the spectrum of modes of a string;
BounceInterface treats a sharp-interface reflection law. This project proves
neither: its subject is propagation and causality (finite speed, domain of
dependence, sharp front), energy flux across a finite segment, and the
algebraic discriminant criterion and growth of the checkerboard solution. No reflection
coefficient, impedance ratio, or mode spectrum appears here.

All arithmetic is exact over `Rat`; no floating point and no Mathlib. Signed
quantities are signed throughout and labelled where the sign matters. -/

namespace LeanPool.LatticeTransport

public section

/-! ## The model -/
/-- Left neighbour on the half-line, with mirror boundary: the ghost site
left of `0` carries the value at `1`, so the boundary is an even reflection. -/
@[expose] def leftNb (u : Nat → Rat) : Nat → Rat
  | 0 => u 1
  | x + 1 => u x

/-- Discrete Laplacian `u (x+1) + leftNb u x - 2 u x`. In the interior this is
`u (x+1) + u (x-1) - 2 u x`; at the origin it is `2 * u 1 - 2 * u 0`. -/
@[expose] def lap (u : Nat → Rat) (x : Nat) : Rat :=
  u (x + 1) + leftNb u x - 2 * u x

/-- One explicit update step: from the pair (`prev`, `curr`) to the next field,
pointwise. -/
@[expose] def stepField (c : Rat)
    (prev curr : Nat → Rat) (x : Nat) : Rat :=
  2 * curr x - prev x + c * lap curr x

/-- A solution of the discrete wave equation with coupling `c`: every later
field is the explicit update of the two before it. -/
@[expose] def Sol (c : Rat) (u : Nat → Nat → Rat) :
    Prop :=
  ∀ t x, u (t + 2) x = stepField c (u t) (u (t + 1)) x

/-- The solution built from initial fields `u0`, `u1` by iterating the explicit
update. Existence is by construction; uniqueness is proved below. -/
@[expose] def evolve (c : Rat) (u0 u1 : Nat → Rat) :
    Nat → Nat → Rat
  | 0, x => u0 x
  | 1, x => u1 x
  | t + 2, x =>
      stepField c (evolve c u0 u1 t)
        (evolve c u0 u1 (t + 1)) x

/-- Checkerboard sign field: `alt x = (-1)^x`, defined by recursion so no power
lemmas are needed. -/
@[expose] def alt : Nat → Rat
  | 0 => 1
  | x + 1 => -alt x

/-- Unit spike at site `a`. -/ @[expose] def deltaAt (a x : Nat) : Rat := if x =
a then 1 else 0

/-- A one-site sequence with constant recurrence coefficient: `genSeq k a0
a1 (t+2) = k * genSeq k a0 a1 (t+1) - genSeq k a0 a1 t`. The checkerboard
amplitude obeys this with `k = 2 - 4 * c`. -/
@[expose] def genSeq (k a0 a1 : Rat) : Nat → Rat
  | 0 => a0
  | 1 => a1
  | t + 2 => k * genSeq k a0 a1 (t + 1)
      - genSeq k a0 a1 t

/-- Signed velocity between consecutive times. -/ @[expose] def vel (u : Nat →
Nat → Rat) (t x : Nat) : Rat := u (t + 1) x - u t x

/-! ## Rational helpers
Core `Rat` plus `grind` handles linear arithmetic; squares and products of
signed quantities need the sign facts supplied explicitly, once, here. -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_pos {a : Rat} (h : a ≠ 0) :
    0 < a * a := by
  have h1 := sq_nonneg a
  by_cases h2 : a * a = 0
  · cases Rat.mul_eq_zero.mp h2 with
    | inl h3 => exact absurd h3 h
    | inr h3 => exact absurd h3 h
  · grind

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0:Rat) ≤ -b by grind)
  grind

theorem mul_le_mul_of_nonneg_both
    {a b d e : Rat} (ha : 0 ≤ a) (hb : a ≤ b)
    (hd : 0 ≤ d) (he : d ≤ e) : a * d ≤ b * e := by
  have m1 := Rat.mul_le_mul_of_nonneg_right hb hd
  have m2 := Rat.mul_le_mul_of_nonneg_left he
    (show (0:Rat) ≤ b by grind)
  grind

theorem pow_succ_eq (c : Rat) (t : Nat) :
    c ^ (t + 1) = c * c ^ t := by grind

theorem pow_ne_zero {c : Rat} (hc : c ≠ 0) :
    ∀ t : Nat, c ^ t ≠ 0 := by
  intro t
  induction t with
  | zero => grind
  | succ t ih =>
    rw [pow_succ_eq]
    intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact hc h1
    | inr h1 => exact ih h1

/-- Two-step induction, the induction principle of a second-order-in-time
equation. -/
theorem two_step_induction {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1)
    (hs : ∀ t, P t → P (t + 1) → P (t + 2)) :
    ∀ t, P t := by
  intro t
  have h : ∀ t, P t ∧ P (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih => exact ⟨ih.2, hs t ih.1 ih.2⟩
  exact (h t).1

/-! ## Laplacian facts -/
theorem leftNb_zero (u : Nat → Rat) : leftNb u 0 = u 1 := rfl

theorem leftNb_succ (u : Nat → Rat) (x : Nat) :
    leftNb u (x + 1) = u x := rfl

theorem lap_zero_site (u : Nat → Rat) :
    lap u 0 = 2 * u 1 - 2 * u 0 := by
  unfold lap leftNb; grind

theorem lap_succ_site (u : Nat → Rat) (x : Nat) :
    lap u (x + 1) = u (x + 2) + u x - 2 * u (x + 1) := by
  unfold lap leftNb; grind

theorem lap_const (a : Rat) (x : Nat) :
    lap (fun _ => a) x = 0 := by
  cases x with
  | zero => rw [lap_zero_site]; grind
  | succ x => rw [lap_succ_site]; grind

theorem alt_succ (x : Nat) : alt (x + 1) = -alt x := rfl
theorem alt_zero : alt 0 = 1 := rfl

theorem alt_sq (x : Nat) : alt x * alt x = 1 := by
  induction x with
  | zero => grind [alt]
  | succ x ih => rw [alt_succ]; grind

theorem alt_ne_zero (x : Nat) : alt x ≠ 0 := by
  intro h
  have h2 := alt_sq x
  rw [h] at h2
  grind

/-- The checkerboard is an exact eigenfield of the mirror Laplacian with
eigenvalue `-4`, including at the boundary site. This is what the mirror
boundary buys, and it drives the stability threshold. -/
theorem lap_alt (x : Nat) : lap alt x = -4 * alt x := by
  cases x with
  | zero =>
    rw [lap_zero_site]
    show 2 * alt 1 - 2 * alt 0 = -4 * alt 0
    grind [alt]
  | succ x =>
    rw [lap_succ_site]
    have h1 : alt (x + 2) = alt x := by
      show -alt (x + 1) = alt x
      rw [alt_succ]; grind
    rw [h1, alt_succ]; grind

theorem lap_add (u v : Nat → Rat) (x : Nat) :
    lap (fun y => u y + v y) x
      = lap u x + lap v x := by
  cases x with
  | zero => rw [lap_zero_site, lap_zero_site,
      lap_zero_site]; grind
  | succ x => rw [lap_succ_site, lap_succ_site,
      lap_succ_site]; grind

theorem lap_sub (u v : Nat → Rat) (x : Nat) :
    lap (fun y => u y - v y) x
      = lap u x - lap v x := by
  cases x with
  | zero => rw [lap_zero_site, lap_zero_site,
      lap_zero_site]; grind
  | succ x => rw [lap_succ_site, lap_succ_site,
      lap_succ_site]; grind

theorem lap_smul (k : Rat) (u : Nat → Rat)
    (x : Nat) :
    lap (fun y => k * u y) x = k * lap u x := by
  cases x with
  | zero => rw [lap_zero_site, lap_zero_site]; grind
  | succ x => rw [lap_succ_site, lap_succ_site]; grind

theorem lap_zero_field (x : Nat) :
    lap (fun _ => (0 : Rat)) x = 0 :=
  lap_const 0 x

theorem deltaAt_self (a : Nat) : deltaAt a a = 1 := by unfold deltaAt; grind

theorem deltaAt_of_ne {a x : Nat} (h : x ≠ a) :
    deltaAt a x = 0 := by
  unfold deltaAt; grind

/-! ## Existence and uniqueness -/
theorem evolve_zero (c : Rat) (u0 u1 : Nat → Rat) (x : Nat) :
    evolve c u0 u1 0 x = u0 x := rfl

theorem evolve_one (c : Rat) (u0 u1 : Nat → Rat) (x : Nat) :
    evolve c u0 u1 1 x = u1 x := rfl

theorem evolve_succ_succ (c : Rat) (u0 u1 : Nat → Rat)
    (t x : Nat) :
    evolve c u0 u1 (t + 2) x
      = stepField c (evolve c u0 u1 t)
          (evolve c u0 u1 (t + 1)) x := rfl

/-- Main: the explicit update really builds a solution from any initial
pair. Existence is constructive, with the stated initial fields. -/
theorem evolve_is_solution (c : Rat)
    (u0 u1 : Nat → Rat) :
    (∀ x, evolve c u0 u1 0 x = u0 x)
      ∧ (∀ x, evolve c u0 u1 1 x = u1 x)
      ∧ Sol c (evolve c u0 u1) := by
  refine ⟨fun x => rfl, fun x => rfl, ?_⟩
  intro t x
  rfl

theorem sol_step {c : Rat} {u : Nat → Nat → Rat}
    (hu : Sol c u) (t x : Nat) :
    u (t + 2) x
      = 2 * u (t + 1) x - u t x
        + c * lap (u (t + 1)) x := hu t x

/-- Velocity form of the update: the signed velocity changes by exactly `c`
times the Laplacian of the current field. -/
theorem vel_succ {c : Rat} {u : Nat → Nat → Rat}
    (hu : Sol c u) (t x : Nat) :
    vel u (t + 1) x
      = vel u t x + c * lap (u (t + 1)) x := by
  unfold vel
  have h := hu t x
  unfold stepField at h
  grind

theorem solution_eq_evolve {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) :
    ∀ t x, u t x = evolve c (u 0) (u 1) t x := by
  intro t
  induction t using two_step_induction with
  | h0 => intro x; rfl
  | h1 => intro x; rfl
  | hs t ih1 ih2 =>
    intro x
    rw [hu t x]
    show stepField c (u t) (u (t + 1)) x
      = evolve c (u 0) (u 1) (t + 2) x
    rw [evolve_succ_succ]
    unfold stepField lap leftNb
    cases x with
    | zero =>
      have a1 := ih1 0
      have a2 := ih2 0
      have a3 := ih2 1
      grind
    | succ x =>
      have a1 := ih1 (x + 1)
      have a2 := ih2 (x + 1)
      have a3 := ih2 (x + 2)
      have a4 := ih2 x
      grind

/-- Main: initial fields determine the solution uniquely, for every coupling.
There is no hidden branch in the update. -/
theorem solution_unique {c : Rat}
    {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v)
    (h0 : ∀ x, u 0 x = v 0 x)
    (h1 : ∀ x, u 1 x = v 1 x) :
    ∀ t x, u t x = v t x := by
  intro t
  induction t using two_step_induction with
  | h0 => exact h0
  | h1 => exact h1
  | hs t ih1 ih2 =>
    intro x
    rw [hu t x, hv t x]
    unfold stepField lap leftNb
    cases x with
    | zero =>
      have a1 := ih1 0
      have a2 := ih2 0
      have a3 := ih2 1
      grind
    | succ x =>
      have a1 := ih1 (x + 1)
      have a2 := ih2 (x + 1)
      have a3 := ih2 (x + 2)
      have a4 := ih2 x
      grind

/-! ## Linearity, reversal, special solutions -/
theorem sol_zero (c : Rat) : Sol c (fun _ _ => 0) := by
  intro t x
  unfold stepField
  rw [lap_zero_field]; grind

theorem sol_add {c : Rat} {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) :
    Sol c (fun t x => u t x + v t x) := by
  intro t x
  have h1 := hu t x
  have h2 := hv t x
  unfold stepField at h1 h2 ⊢
  rw [lap_add]; grind

theorem sol_sub {c : Rat} {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) :
    Sol c (fun t x => u t x - v t x) := by
  intro t x
  have h1 := hu t x
  have h2 := hv t x
  unfold stepField at h1 h2 ⊢
  rw [lap_sub]; grind

theorem sol_smul {c k : Rat} {u : Nat → Nat → Rat}
    (hu : Sol c u) : Sol c (fun t x => k * u t x) := by
  intro t x
  have h1 := hu t x
  unfold stepField at h1 ⊢
  rw [lap_smul]; grind

/-- Backward recovery: the previous field is determined by the next two. The
update is reversible step by step, with no division. -/
theorem backward_recovery {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u) (t x : Nat) :
    u t x = 2 * u (t + 1) x
      + c * lap (u (t + 1)) x - u (t + 2) x := by
  have h := hu t x
  unfold stepField at h
  grind

/-- Main: superposition and reversibility. Sums and scalings of solutions are
solutions, and each step can be run backward exactly. -/
theorem superposition_reversal {c : Rat}
    {u v : Nat → Nat → Rat}
    (hu : Sol c u) (hv : Sol c v) (k : Rat) :
    Sol c (fun t x => u t x + v t x)
      ∧ Sol c (fun t x => k * u t x)
      ∧ Sol c (fun t x => u t x - v t x)
      ∧ ∀ t x, u t x = 2 * u (t + 1) x
          + c * lap (u (t + 1)) x - u (t + 2) x := by
  exact ⟨sol_add hu hv, sol_smul hu, sol_sub hu hv,
    fun t x => backward_recovery hu t x⟩

/-- Spatially constant, affine in time: an exact solution for every coupling.
The zero mode does not disperse. -/
theorem sol_const_affine (c a b : Rat) :
    Sol c (fun t _ => a + (t : Rat) * b) := by
  intro t x
  unfold stepField
  have hlap : lap (fun _ => a + ((t + 1 : Nat) : Rat) * b) x
      = 0 := lap_const _ x
  rw [hlap]
  push_cast
  grind

theorem genSeq_zero (k a0 a1 : Rat) :
    genSeq k a0 a1 0 = a0 := rfl

theorem genSeq_one (k a0 a1 : Rat) :
    genSeq k a0 a1 1 = a1 := rfl

theorem genSeq_succ_succ (k a0 a1 : Rat) (t : Nat) :
    genSeq k a0 a1 (t + 2)
      = k * genSeq k a0 a1 (t + 1)
        - genSeq k a0 a1 t := rfl

/-- Checkerboard mode: amplitude `genSeq (2-4c) 1 s` times `alt x` is an exact
solution, with spatial symbol at the endpoint of the abstract band. -/
theorem sol_checkerboard (c s : Rat) :
    Sol c (fun t x => genSeq (2 - 4 * c) 1 s t * alt x) := by
  intro t x
  unfold stepField
  have hlap : lap (fun y =>
        genSeq (2 - 4 * c) 1 s (t + 1) * alt y) x
      = genSeq (2 - 4 * c) 1 s (t + 1) * (-4 * alt x) := by
    rw [lap_smul, lap_alt]
  rw [hlap]
  show genSeq (2 - 4 * c) 1 s (t + 2) * alt x = _
  rw [genSeq_succ_succ]
  grind

theorem checkerboard_initial (c s : Rat) (x : Nat) :
    genSeq (2 - 4 * c) 1 s 0 * alt x = alt x
      ∧ genSeq (2 - 4 * c) 1 s 1 * alt x
        = s * alt x := by
  constructor <;> grind [genSeq]

/-- Zero coupling: no spatial transport at all, each site drifts affinely with
its initial signed velocity. The `c = 0` fence of the model. -/
theorem evolve_zero_coupling (u0 u1 : Nat → Rat) :
    ∀ t x, evolve 0 u0 u1 t x
      = u0 x + (t : Rat) * (u1 x - u0 x) := by
  intro t
  induction t using two_step_induction with
  | h0 => intro x; show u0 x = _; grind
  | h1 => intro x; show u1 x = _; grind
  | hs t ih1 ih2 =>
    intro x
    rw [evolve_succ_succ]
    unfold stepField
    rw [ih1 x, ih2 x]
    push_cast
    grind
end

end LeanPool.LatticeTransport
