/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Adjustment
public import LeanPool.OrdinaryChowla.LocalLift.Branches

/-! # From finite transport in the base to finite children upstairs

The branch here is associated to one possible subgroup. The control
of its projected factorization builds a fixed list of global pairs.
Each global pair can then use an independent list of lattice children.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit
open Transport (Action Bound Controlled rem)
open Law (primes)

universe u
variable {G J K : Type*} {X Y : Type u}
  [Group G] [Group J] [Group K]
  {N Q P T c m W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {A : Problem.{u} → Prop}
  {loc new : Bound J} {base out res : Bound G}

/-- The subgroup `ι` and the local size bound are specified before
the local test is chosen. Any witness of factorization can be used. -/
def factors (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (ι : K →* J) (loc : Bound J) : (D.problem L g N Q).Case :=
  fun p b _F u => ∃ a k r, loc a r ∧ D.π (a * ι k * r) = L p b g ∧
    D.read (a * ι k * r) = u

/-- Each fixed pair `z` has at most `W` children. The index of the
chosen child can depend on every part of the corrected factorization. -/
def Children (D : Orbit G J X) (L : Action G) (g : G) (N Q P : ℕ)
    (ι : K →* J) (new : Bound J) (ε : ℝ) (W : ℕ) (A : Problem.{u} → Prop)
    (z : G × G) : Prop :=
  ∃ S : Finset Problem.{u}, S.card ≤ W ∧ (∀ D' ∈ S, A D') ∧
    ∀ p ∈ primes P, ∀ (b : Fin p) (a : J) (k : K) (r : J), new a r →
      D.π a = L p b z.1 → D.π (ι k) = L p b (rem g z) → D.π r = L p b z.2 →
      ∀ F, LocalSieve.Allowed N Q D.d F →
        ∃ D' ∈ S, (D.problem L g N Q).Transfer D' N b F (D.read (a * ι k * r)) ε

theorem factor_branch
    (co : Controlled L (D.π.comp ι).range base out res P T c m)
    (proj : ∀ a r, loc a r → base (D.π a) (D.π r))
    (adjust : Adjusts D.π ι loc res new)
    (children : ∀ z : G × G, out z.1 z.2 → rem g z ∈ (D.π.comp ι).range →
      D.Children L g N Q P ι new ε W A z) :
    (D.problem L g N Q).Branch P N ε T c (m * W) A (D.factors L g N Q ι loc) := by
  classical
  obtain ⟨E, hE, he, S, hS, hout, h⟩ := co g
  have hkids (z : S) := children z (hout z z.property).1 (hout z z.property).2
  unfold Children at hkids
  choose R hR hA hkids using hkids
  refine ⟨E, hE, he, univ.biUnion R, ?_, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : S, W := sum_le_sum fun z _ => hR z
      _ = S.card * W := by simp
      _ ≤ m * W := Nat.mul_le_mul_right _ hS
  · intro D' hD'
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hD'
    exact hA z _ hz
  · rintro p hp hpe b F hF u hu ⟨a, k, r, har, he, rfl⟩
    obtain ⟨z, hz, hx, hy, hr⟩ := h p hp hpe b _ _ (proj a r har) (remainder_mem D.π ι he)
    obtain ⟨a', k', r', har', ha', hk', hr', he'⟩ := adjust.matching he har hx hy hr
    obtain ⟨D', hD', ht⟩ := hkids ⟨z, hz⟩ p hp b a' k' r' har' ha' hk' hr' F hF
    exact ⟨D', mem_biUnion.mpr ⟨⟨z, hz⟩, mem_univ _, hD'⟩, by rw [← he']; exact ht⟩

end Chowla.LocalLift.Orbit
