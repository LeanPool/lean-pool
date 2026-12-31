/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Color

/-! # Liftings, packets and their local conditions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

open scoped Matrix

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  {χ : G →* ℤ_[p]ˣ}

/-- A characteristic-zero lift with prescribed determinant character. -/
structure Lifting (r : Resid χ) where
  /-- The underlying homomorphism from `G` to 2-by-2 matrices over `QL p`. -/
  rho : G →* Mat (QL p)
  continuous : Continuous rho
  det (g : G) : (rho g).det = ink p (χ g : ℤ_[p])
  reduction (g : G) : MatRed (rho g) (r.rho g)

namespace Lifting

variable {r : Resid χ}

theorem ext {V W : Lifting r} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := DFunLike.ext _ _ h
  cases V; cases W; cases he; rfl

variable (V : Lifting r)

/-- The trace of the lifting at `g`. -/
def tr (g : G) : QL p := (V.rho g).trace

lemma continuous_tr : Continuous V.tr := V.continuous.matrix_trace

lemma tr_mul_comm (g h : G) : V.tr (g*h) = V.tr (h*g) := by
  rw [tr, tr, map_mul, map_mul, Matrix.trace_mul_comm]

lemma tr_conj (g h : G) : V.tr (g * h * g⁻¹) = V.tr h := by
  rw [tr_mul_comm, inv_mul_cancel_left]

lemma reduces_tr (g : G) : Reduces (V.tr g) (r.tr g) := (V.reduction g).trace

/-- Lift with coefficients in ℤp. -/
def Solid : Prop := ∀ g i j, IsInk (V.rho g i j)

lemma Solid.tr {V : Lifting r} (h : V.Solid) (g : G) : IsInk (V.tr g) := by
  rw [Lifting.tr, Matrix.trace_fin_two]
  exact (h ..).add (h ..)

end Lifting

namespace Lifting

variable {r : LRes p q} (V : Lifting r)

/-- The lifting is unramified: it is trivial on inertia. -/
def Ur : Prop := ∀ g ∈ inertia q, V.rho g = 1

/-- The lifting is tamely ramified: it is trivial on wild inertia. -/
def Tame : Prop := ∀ g ∈ wild q, V.rho g = 1

/-- The image of inertia under the lifting is finite. -/
def FinIn : Prop := (Set.range fun g : inertia q => V.rho g).Finite

/-- There is a nonzero vector fixed by every element of inertia. -/
def HasInv : Prop :=
  ∃ v : Fin 2 → QL p, v ≠ 0 ∧ ∀ g ∈ inertia q, V.rho g *ᵥ v = v

/-- The trace function of the lifting restricted to inertia. -/
def profile (g : inertia q) : QL p := V.tr g

/-- Special chamber with sign s. -/
def StSign (s : ℤˣ) : Prop :=
  V.profile = (fun _ => 2) ∧ V.tr (frob q) = ((s : ℤ) : QL p) * ((q : ℕ) + 1)

/-- The lifting satisfies `StSign s` for some sign `s`. -/
def St : Prop := ∃ s, V.StSign s

/-- The lifting satisfies `St` and is ramified. -/
def Strict : Prop := V.St ∧ ¬ V.Ur

variable {V}

lemma Ur.res (h : V.Ur) : r.Ur := by
  intro g hg
  exact (V.reduction g).unique (by rw [h g hg]; exact .one)

lemma Tame.res (h : V.Tame) : r.Tame := by
  intro g hg
  exact (V.reduction g).unique (by rw [h g hg]; exact .one)

lemma Ur.tame (h : V.Ur) : V.Tame := fun g hg => h g (wild_le_inertia q hg)

lemma Ur.finIn (h : V.Ur) : V.FinIn :=
  (Set.finite_singleton 1).subset (Set.range_subset_iff.mpr fun g =>
    Set.mem_singleton_iff.mpr (h _ g.property))

end Lifting

namespace Lifting

variable {r : GRes p} (V : Lifting r)

/-- Local restriction. -/
def here (q : Nat.Primes) : Lifting (r.here q) where
  rho := V.rho.comp (loc q)
  continuous := V.continuous.comp (continuous_loc q)
  det _ := V.det _
  reduction _ := V.reduction _

lemma here_rho (g : GLoc q) : (V.here q).rho g = V.rho (loc q g) := rfl
lemma here_tr (g : GLoc q) : (V.here q).tr g = V.tr (loc q g) := rfl

lemma Solid.here {V : Lifting r} (h : V.Solid) (q : Nat.Primes) : (V.here q).Solid :=
  fun g => h (loc q g)

end Lifting

/-- Normalized residual basis; irreducible (not necessarily adequate). -/
structure Anchor (p : Nat.Primes) where
  /-- The underlying residual representation. -/
  bar : GRes p
  three_le : 3 ≤ (p : ℕ)
  irred : bar.Irred
  /-- The distinguished element of `GQ` whose residual matrix has upper-right entry `1` and nonzero
  lower-left entry. -/
  h : GQ
  sigma : bar.rho conjInf = !![1, 0; 0, -1]
  upper : bar.rho h 0 1 = 1
  lower : bar.rho h 1 0 ≠ 0

/-- Eligibility condition on auxiliary prime sets. -/
def Anchor.Aux (a : Anchor p) (S : Finset Nat.Primes) (n : ℕ) (Q : Finset Nat.Primes) : Prop :=
  Disjoint Q S ∧ ∀ q ∈ Q, ((q : ℕ) ≡ 1 [MOD (p : ℕ)^n]) ∧ (a.bar.trFr q)^2 ≠ 4

/-- A lift with normalized basis. -/
structure Packet (a : Anchor p) extends Lifting a.bar where
  sigma : rho conjInf = !![1, 0; 0, -1]
  upper : rho a.h 0 1 = 1

namespace Packet

variable {a : Anchor p}

theorem ext {V W : Packet a} (h : ∀ g, V.rho g = W.rho g) : V = W := by
  have he := Lifting.ext h
  cases V; cases W; cases he; rfl

variable (V : Packet a)

lemma lower : V.rho a.h 1 0 ≠ 0 := (V.reduction _ _ _).ne a.lower

/-- The trace of `V` at the chosen Frobenius at `q`. -/
def trFr (q : Nat.Primes) : QL p := V.tr (loc q (frob q))

/-- The restriction of `V` at `q` is unramified. -/
abbrev Ur (q : Nat.Primes) : Prop := (V.here q).Ur
/-- The restriction of `V` at `q` is tamely ramified. -/
abbrev Tame (q : Nat.Primes) : Prop := (V.here q).Tame
/-- The image of inertia at `q` under `V` is finite. -/
abbrev FiniteAt (q : Nat.Primes) : Prop := (V.here q).FinIn
/-- The restriction of `V` at `q` has a nonzero inertia-fixed vector. -/
abbrev HasInv (q : Nat.Primes) : Prop := (V.here q).HasInv
/-- The trace function of `V` on inertia at `q`. -/
abbrev profile (q : Nat.Primes) := (V.here q).profile
/-- The restriction of `V` at `q` satisfies `StSign` with sign `s`. -/
abbrev StSign (q : Nat.Primes) (s : ℤˣ) : Prop := (V.here q).StSign s
/-- The restriction of `V` at `q` satisfies `St`. -/
abbrev St (q : Nat.Primes) : Prop := (V.here q).St
/-- The restriction of `V` at `q` satisfies `St` and is ramified. -/
abbrev Strict (q : Nat.Primes) : Prop := (V.here q).Strict

end Packet

end OAI.NumberTheory.RankCircuits.XL.Gal
