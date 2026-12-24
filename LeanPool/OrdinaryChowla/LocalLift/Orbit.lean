/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Induction
public import LeanPool.OrdinaryChowla.LocalLift.Families
public import LeanPool.OrdinaryChowla.Transport.Controlled

/-! # Polynomial lift problems

We distinguish the group of trajectories from the compact space in
which their values are read. The target is an ambient group of
trajectories. In particular the target of a subgroup child can still
be represented in the same group as its parent.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length Exceptions fraction)

universe u v w w'
variable {G : Type v} {J : Type w} {J' : Type w'} {X Y : Type u}
  [Group G] [Group J] [Group J']

/-- Group of lifts with projection, pointwise evaluation and a nonnegative distance function. -/
structure Orbit (G J X : Type*) [Group G] [Group J] where
  /-- Homomorphism sending a lift to its base orbit. -/
  π : J →* G
  /-- Evaluation of a lift at a natural number. -/
  read : J → ℕ → X
  /-- Distance used to control the variation of observables. -/
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y

namespace Orbit

/-- Local lifting problem for a base orbit, length and complexity budget. -/
def problem (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ) : Problem where
  X := X
  allowed := Allowed N Q D.d
  globalLifts := {u | ∃ h, D.π h = g ∧ D.read h = u}
  localLifts p b := {u | ∃ h, D.π h = L p b g ∧ D.read h = u}

variable {D : Orbit G J X} {D' : Orbit G J' Y}
  {N Q K p : ℕ} {g : G} {L : Action G} {b : Fin p} {ε δ : ℝ}

/-- The base case needs only injectivity on the original source and one
known lift of `g`. Existence of an inverse homomorphism is unnecessary. -/
theorem terminal {S : Finset ℕ} (h : J) (hh : D.π h = g)
    (inj : Function.Injective D.π) (l : Action J)
    (nat : ∀ (p : S) (b : Fin p.val), D.π (l p b h) = L p b g)
    (res : ∀ (p : S) (b : Fin p.val) (i : ℕ), D.read (l p b h) i = D.read h (b.val + p.val * i))
    (sieve : ∃ E : Exceptions S, fraction S.card E ≤ δ ∧
      ∀ (p : S) b, b ∉ E p → ∀ F, Allowed N Q D.d F →
        (𝔼 i ∈ range (length N b), (F (b.val + p.val * i) (D.read h (b.val + p.val * i))).re)
          ≤ overall N F (D.read h) + ε) :
    (D.problem L g N Q).Holds S N ε δ := by
  obtain ⟨E, hE, he⟩ := sieve
  refine ⟨E, hE, ?_⟩
  rintro p b hb F hF - ⟨h', hh', rfl⟩ a ha
  have hq := inj (hh'.trans (nat p b).symm)
  subst h'
  specialize he p b hb F hF
  simp_rw [res p b]
  exact he.trans (add_le_add (ha (D.read h) ⟨h, hh, rfl⟩) le_rfl)

/-- A time-dependent change of variables. It implements a local
equality of values and sends every child trajectory to a global lift.
The changed family gets a period multiplied by `r`. -/
theorem change {M r : ℕ} (F : ℕ → X → ℂ) (hF : Allowed N Q D.d F)
    (φ : ℕ → Y → X) (hr : 0 < r) (hd : Distortion N r M D.d D'.d φ)
    (hsize : Q * r ≤ K) (hLip : Q * (M + 1) ≤ K)
    (g' : G) (h : J) (h' : J') (hh' : D'.π h' = L p b g')
    (hl : ∀ i < length N b, φ (b.val + p * i) (D'.read h' i) = D.read h i)
    (hg : ∀ u, D'.π u = g' → ∃ v, D.π v = g ∧ ∀ n < N, φ n (D'.read u n) = D.read v n)
    (hε : 0 ≤ ε) :
    (D.problem L g N Q).Transfer (D'.problem L g' N K) N b F (D.read h) ε := by
  refine ⟨_, pullback hF φ hr D'.nonneg hd hsize hLip, _, ⟨h', hh', rfl⟩, ?_, ?_⟩
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) hε
    exact expect_congr rfl (fun i hi => by rw [← hl i (mem_range.mp hi)])
  · rintro a ha - ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h⟩ := hg u hu
    refine (le_of_eq ?_).trans (ha (D.read v) ⟨v, hv, rfl⟩)
    exact expect_congr rfl (fun n hn => by rw [← h n (mem_range.mp hn)])

end Orbit
end Chowla.LocalLift
