/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundParity
public import Mathlib.Algebra.Ring.Periodic

/-! # Cubic Torus Ground -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- The original cubic periodic box, not a quotient of the observed labels. -/
abbrev TorusSite (N : ℕ) :=
  ZMod N × ZMod N × ZMod N

/-- Coordinate reduction from the cubic lattice to the finite periodic box. -/
def torusProject (N : ℕ) : Site →+ TorusSite N
    where
  toFun p := (p.1, p.2.1, p.2.2)
  map_zero' := by simp
  map_add' p q := by simp

/-- A fixed lift for each torus site. -/
def torusRepresentative (N : ℕ) (p : TorusSite N) : Site :=
  (ZMod.cast p.1, ZMod.cast p.2.1, ZMod.cast p.2.2)

theorem torusRepresentative_rightInv (N : ℕ) (p : TorusSite N) :
    torusProject N (torusRepresentative N p) = p :=
  by
  rcases p with ⟨a, b, c⟩
  change
    (((ZMod.cast a : ℤ) : ZMod N), ((ZMod.cast b : ℤ) : ZMod N),
        ((ZMod.cast c : ℤ) : ZMod N)) =
      (a, b, c)
  simp only [ZMod.intCast_zmod_cast]

/-- Two integer representatives of the same torus site have the same bit in any
independently N-periodic cubic word. -/
theorem torusProject_periodic_eq (N : ℕ) (g : Site → ZMod 2) (hg : cubicPeriod N g)
    (p q : Site) (hEq : torusProject N p = torusProject N q) : g p = g q :=
  by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨x', y', z'⟩
  have hx : (x : ZMod N) = x' := congrArg (fun p : TorusSite N => p.1) hEq
  have hy : (y : ZMod N) = y' := congrArg (fun p : TorusSite N => p.2.1) hEq
  have hz : (z : ZMod N) = z' := congrArg (fun p : TorusSite N => p.2.2) hEq
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x x' N).mp hx
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y y' N).mp hy
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z z' N).mp hz
  have px : Function.Periodic (fun t : ℤ => g (t, y, z)) (N : ℤ) := fun t => by
    simpa [Prod.fst_add, Prod.snd_add] using (hg (t, y, z)).1
  have py : Function.Periodic (fun t : ℤ => g (x', t, z)) (N : ℤ) := fun t => by
    simpa [Prod.fst_add, Prod.snd_add] using (hg (x', t, z)).2.1
  have pz : Function.Periodic (fun t : ℤ => g (x', y', t)) (N : ℤ) := fun t => by
    simpa [Prod.fst_add, Prod.snd_add] using (hg (x', y', t)).2.2
  have hx' : x + a * (N : ℤ) = x' := by linarith only [ha, mul_comm a (N : ℤ)]
  have hy' : y + b * (N : ℤ) = y' := by linarith only [hb, mul_comm b (N : ℤ)]
  have hz' : z + c * (N : ℤ) = z' := by linarith only [hc, mul_comm c (N : ℤ)]
  have ex := px.int_mul a x
  have ey := py.int_mul b y
  have ez := pz.int_mul c z
  change g (x + a * (N : ℤ), y, z) = g (x, y, z) at ex
  change g (x', y + b * (N : ℤ), z) = g (x', y, z) at ey
  change g (x', y', z + c * (N : ℤ)) = g (x', y', z) at ez
  rw [hx'] at ex
  rw [hy'] at ey
  rw [hz'] at ez
  exact ex.symm.trans (ey.symm.trans ez.symm)

/-- The same two local Hamiltonian checks on the genuine modular coordinates. -/
def torusGroundChecks (N : ℕ) (g : TorusSite N → ZMod 2) : Prop :=
  ∀ t,
    g t + g (t + torusProject N (1, 0, 0)) + g (t + torusProject N (0, 1, 0)) = 0 ∧
      g t + g (t + torusProject N (1, 1, 0)) + g (t + torusProject N (0, 0, 1)) = 0

theorem cubicGround_descends (N : ℕ) (g : Site → ZMod 2) (hg : cubicGroundChecks g)
    (hp : cubicPeriod N g) :
    ∃ q : TorusSite N → ZMod 2, torusGroundChecks N q ∧ ∀ p, q (torusProject N p) = g p :=
  by
  let q := g ∘ torusRepresentative N
  have he (p : Site) : q (torusProject N p) = g p :=
    torusProject_periodic_eq N g hp _ _ (torusRepresentative_rightInv N _)
  refine ⟨q, ?_, he⟩
  intro t
  obtain ⟨p, hProj⟩ : ∃ p, torusProject N p = t :=
    ⟨torusRepresentative N t, torusRepresentative_rightInv N t⟩
  subst t
  simp only [← map_add, he]
  exact hg p

theorem torusGround_lifts (N : ℕ) (q : TorusSite N → ZMod 2) (hq : torusGroundChecks N q) :
    cubicGroundChecks (q ∘ torusProject N) ∧ cubicPeriod N (q ∘ torusProject N) :=
  by
  refine ⟨fun p => ?_, fun p => ?_⟩
  · simpa only [Function.comp_apply, map_add] using hq (torusProject N p)
  · have h0 : torusProject N ((N : ℤ), 0, 0) = 0 := by simp [torusProject]
    have h1 : torusProject N (0, (N : ℤ), 0) = 0 := by simp [torusProject]
    have h2 : torusProject N (0, 0, (N : ℤ)) = 0 := by simp [torusProject]
    simp only [Function.comp_apply, map_add, h0, h1, h2, add_zero, and_self]

/-- Parity agreement of the actual finite torus kernel with the Laurent labels,
uniform over all parities of a fixed finite observed set. -/
theorem torus_ground_fixed_observation (O : Finset Site) (j : ℕ) (hj : j ≠ 0)
    (hLarge : (∑ S ∈ O.powerset, (groundWitnessPoly S).natDegree) < 2 ^ j) :
    ∀ S ⊆ O,
      (∀ q, torusGroundChecks (2 ^ j - 1) q → (∑ p ∈ S, q (torusProject (2 ^ j - 1) p)) = 0) ↔
        (∑ p ∈ S, siteM p) = 0 :=
  by
  intro S hS
  rw [← periodic_ground_fixed_observation_parity O j hj hLarge S hS]
  constructor
  · intro hp g hg hper
    obtain ⟨q, hq, he⟩ := cubicGround_descends _ g hg hper
    simpa only [he] using hp q hq
  · intro hp q hq
    obtain ⟨h1, h2⟩ := torusGround_lifts _ q hq
    exact hp (q ∘ torusProject _) h1 h2

end
end U1.Chi
