/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Arc.Defs
public import LeanPool.OddZetaValues.Curves.Integrals.Comparison
public import LeanPool.OddZetaValues.Curves.Paths.GalMatrix
public import LeanPool.BealConjecture.Transcendence.Curves.Cover.Defs

/-!
# Multi-embedding route

Common setup for arcs physically realized by paths on the curve.
We specify frames at a number of complex embeddings, and a compatibility
of this setup with transition data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Curves Matrix KaehlerDifferential

variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}

/-- The `Arc` value assembled from `n - w.val.length`. -/
def revLen (w : Word α n) : ℕ := n - w.val.length

/-- Frames at a family of embeddings, obeying weak approximation. -/
structure Family (A : Cover L) (α V : Type) where
  /-- Ambient field for weak approximation. -/
  H : Type
  [field : Field H]
  /-- The embedding of the ground field into the common field for the family. -/
  f : k →+* H
  /-- The complex embedding of the common field at each family index. -/
  σ : V → (H →+* ℂ)
  /-- The complex embedding of the ground field at each family index. -/
  ι : V → (k →+* ℂ)
  restrict (v) (e : k) : σ v (f e) = ι v e
  dense : DenseRange (fun e v => σ v e)
  /-- The alphabet of regular differential forms on the cover. -/
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω
  /-- The path basis for each complex realization of the cover. -/
  b : ∀ v, PathBasis (A.Pt (ι v)) α
  /-- The common algebraic basepoint of the family. -/
  a : Sol (RingHom.id k) A

attribute [instance] Family.field

namespace Family

variable (F : Family A α V) [Finite α] [DecidableEq α]

/-- The `Family` value assembled from `(F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)`. -/
def p (n : ℕ) (v : V) (z : Sol (RingHom.id k) A) :=
  (F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)

/-- Transport along a path in Betti coordinates. -/
def transport (n : ℕ) (v : V) {x y : A.Pt (F.ι v)} (q : πpath x y) :=
  (F.b v).transportGL ℤ n (F.b v) (F.a.extend (F.ι v)) q

/-- Modular orientation. -/
def o (n : ℕ) (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A) (m : ℕ) [NeZero m] :=
  GeneralLinearGroup.map (ZHat.mod m)
    ((F.b v).galMatrix n (F.b v') (F.a.extend (F.ι v)) (z.extend _)
      (F.a.extend (F.ι v')) (z.extend _) (liftGQ τ))

/-- The compatibility conditions on the `Family` data given by `period`, `orient`. -/
structure Reads (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A)
    (e : Endpoint (Word α n)) : Prop where
  period : e.period τ = F.p n v' z
  orient (m : ℕ) [NeZero m] : e.orient τ m = F.o n v v' τ z m

/-- A family of paths realizing a transition. -/
structure Route (t : Transition (Word α n)) where
  /-- The algebraic starting point of the route. -/
  x : Sol (RingHom.id k) A
  /-- The algebraic ending point of the route. -/
  y : Sol (RingHom.id k) A
  /-- The route path in each complex realization. -/
  γ : ∀ v, πpath (x.extend (F.ι v)) (y.extend _)
  /-- High embedding of the ambient field. -/
  r : F.H →+* qbar
  mem (e) : (r e : ℂ) ∈ t.K
  delta : t.delta = r (F.f (A.z x)) - r (F.f (A.z y))
  grade : t.grade = revLen
  /-- The family index of the realization seen at a specialization. -/
  low : GQ → V
  commute {τ} : t.valid τ → ∀ e, emb τ (r e) = F.σ (low τ) e
  /-- The index of the distinguished realization. -/
  high : V
  valid (g : GK t.K) : t.valid g
  low_gk (g : GK t.K) : low g = high
  src {τ} : t.valid τ → F.Reads high (low τ) τ x t.src
  dst {τ} : t.valid τ → F.Reads high (low τ) τ y t.dst
  target : t.target = F.transport n high (γ high)
  moves {τ} : t.valid τ →
    ∀ q : πpath (x.extend (F.ι (low τ))) (y.extend _),
      F.transport n (low τ) q ∈ t.moves τ

variable {F} {t : Transition (Word α n)} (R : F.Route t)

namespace Route

/-- The `Route` value assembled from `R.r.comp F.f`. -/
def ρ : k →+* qbar := R.r.comp F.f

theorem ρ_mem (e) : (R.ρ e : ℂ) ∈ t.K := R.mem _

@[simp] theorem low_one : R.low 1 = R.high := R.low_gk 1

theorem commute_low {τ} (h : t.valid τ) (e : k) :
    emb τ (R.ρ e) = F.ι (R.low τ) e :=
  (R.commute h _).trans (F.restrict ..)

theorem commute_high (e : k) : (R.ρ e : ℂ) = F.ι R.high e := by
  rw [← R.low_one]
  exact R.commute_low (R.valid 1) e

include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ, t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite := by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ, h, rfl | rfl⟩
  · exact .inl ⟨_, (R.src h).period.symm⟩
  · exact .inr ⟨_, (R.dst h).period.symm⟩

end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
