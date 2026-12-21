/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Affine
public import LeanPool.OrdinaryChowla.LocalLift.Factor
import Mathlib.Tactic.Group

/-! # From adjusted factorizations to a finite list of lattice children

A lattice index is the only discrete datum still needed after fixing
the subgroup and global pair. The pullback, the smooth extension and
the cosets of the periodic extension may all vary from row to row.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit

open Transport (Action Bound rem)
open Law (primes)
open Minimax (length)

universe u
variable {G J K : Type*} {X Y : Type u} [Group G] [Group J] [Group K]
  {N Q Q' P W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {C : Problem.{u} → Prop}
  {new : Bound J} {p : ℕ} {b : Fin p} {z : G × G}

namespace Affine

/-- Compatibility of the subgroup's progression substitution. Forming
the row map on its trajectories must be surjective, which is where
the freedom to choose real polynomial coefficients is used. -/
def Row (s : Affine D L) (ι : K →* J) (B : Orbit G K Y) {p : ℕ} (b : Fin p) : Prop :=
  ∀ k : K, ∃ u : K, s.line b (ι u) = ι k ∧ ∀ i, B.read u (b.val + p * i) = B.read k i

/-- The pullback is required only on the global interval. The same
map works for all trajectories of the subgroup. -/
def Pulls (D : Orbit G J X) (ι : K →* J) (B : Orbit G K Y) (N Q Q' : ℕ)
    (a' r' : J) : Prop :=
  ∃ t M : ℕ, 0 < t ∧ Q * t ≤ Q' ∧ Q * (M + 1) ≤ Q' ∧
    ∃ φ : ℕ → Y → X, Distortion N t M D.d B.d φ ∧
      ∀ u : K, ∀ n < N, φ n (B.read u n) = D.read (a' * ι u * r') n

theorem transfer {B : Orbit G K Y} {s : Affine D L}
    (proj : ∀ k : K, B.π k = D.π (ι k)) (row : s.Row ι B b)
    (hε : 0 ≤ ε) (a r a' r' : J) (k : K)
    (ha : D.π a' = z.1) (hr : D.π r' = z.2)
    (hk : D.π (ι k) = L p b (rem g z))
    (hl : s.line b a' = a) (hc : ∀ i, D.read (s.line b r') i = D.read r i)
    (pull : Pulls D ι B N Q Q' a' r') (F : ℕ → X → ℂ)
    (hF : LocalSieve.Allowed N Q D.d F) :
    (D.problem L g N Q).Transfer (B.problem L (rem g z) N Q') N b F
      (D.read (a * ι k * r)) ε := by
  obtain ⟨t, M, ht, hqt, hqM, φ, hφ, hg⟩ := pull
  refine change F hF φ ht hφ hqt hqM _ _ k ((proj k).trans hk) ?_ ?_ hε
  · intro i hi
    obtain ⟨u, hu, hu'⟩ := row k
    rw [← hu' i, hg u _ (Minimax.lt_length.mp hi), ← s.read_line, map_mul, map_mul, hl, hu]
    exact s.left _ _ _ _ (hc i)
  · intro u hu
    refine ⟨a' * ι u * r', ?_, hg u⟩
    rw [map_mul, map_mul, ha, hr, ← proj, hu, rem]
    group

/-- A family of lattices of cardinal at most W, specified before
seeing a row. The realization clause only refers to the right-hand
cosets on the row. -/
theorem children {I : Type*} [Fintype I] {Y : I → Type u}
    (s : Affine D L) (hε : 0 ≤ ε) (hW : Fintype.card I ≤ W)
    (B : ∀ i : I, Orbit G K (Y i))
    (proj : ∀ i k, (B i).π k = D.π (ι k))
    (row : ∀ p ∈ primes P, ∀ b : Fin p, ∀ i, s.Row ι (B i) b)
    (ha : ∀ i, C ((B i).problem L (rem g z) N Q'))
    (realize : ∀ p ∈ primes P, ∀ (b : Fin p) (a r : J), new a r →
      D.π a = L p b z.1 → D.π r = L p b z.2 →
      ∃ a' r', D.π a' = z.1 ∧ D.π r' = z.2 ∧ s.line b a' = a ∧
        (∀ j, D.read (s.line b r') j = D.read r j) ∧
        ∃ i, Pulls D ι (B i) N Q Q' a' r') :
    D.Children L g N Q P ι new ε W C z := by
  classical
  let child i := (B i).problem L (rem g z) N Q'
  refine ⟨univ.image child, card_image_le.trans ((card_univ).trans_le hW), ?_, ?_⟩
  · intro D' hD'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hD'
    exact ha i
  · intro p hp b a k r hn h₁ h₂ h₃ F hF
    obtain ⟨a', r', h₁', h₃', hl, hc, i, hpull⟩ := realize p hp b a r hn h₁ h₃
    exact ⟨child i, mem_image_of_mem child (mem_univ _),
      transfer (proj i) (row p hp b i) hε a r a' r' k h₁' h₃' h₂ hl hc hpull F hF⟩

end Affine
end Chowla.LocalLift.Orbit
