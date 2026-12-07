/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Target

/-!
# Kamae Weiss Target
-/

@[expose] public section

namespace Agafonov

/-- Two prefixes have exactly the same acceptable continuations. -/
def RightEquivalent {α : Type u} (S : List α → Prop) (u v : List α) : Prop :=
  ∀ w : List α, S (u ++ w) ↔ S (v ++ w)

namespace RightEquivalent
variable {α : Type u} {S : List α → Prop} {u v w : List α}

theorem refl (S : List α → Prop) (u : List α) : RightEquivalent S u u :=
  fun _ => Iff.rfl

theorem symm (h : RightEquivalent S u v) : RightEquivalent S v u :=
  fun z => (h z).symm

theorem trans (h : RightEquivalent S u v) (h' : RightEquivalent S v w) :
    RightEquivalent S u w := fun z => (h z).trans (h' z)

theorem append_right (h : RightEquivalent S u v) (z : List α) :
    RightEquivalent S (u ++ z) (v ++ z) := by
  intro w
  simpa only [List.append_assoc] using h (z ++ w)

/-- Taking the empty continuation shows that each residual class lies wholly inside or outside S. -/
theorem mem_iff (h : RightEquivalent S u v) : S u ↔ S v := by
  simpa only [List.append_nil] using h []

end RightEquivalent

/-- Only residual classes represented by words in `S` must be finite.
This does NOT assume that the quotient of all finite words is finite. -/
def FiniteSelectedResiduals {α : Type u} (S : List α → Prop) : Prop :=
  ∃ representatives : List (List α),
    (∀ r ∈ representatives, S r) ∧
    ∀ u, S u → ∃ r ∈ representatives, RightEquivalent S u r

/-- The canonical prefix-memory machine for an arbitrary selection language.
Its state space is generally infinite. Keep decisions still precede the next letter. -/
noncomputable def languageSelector {α : Type u} (S : List α → Prop) :
    Selector α (List α) := by
  classical
  exact { step := fun u a => u ++ [a], keep := fun u => decide (S u), start := [] }

theorem languageSelector_run {α : Type u} (S : List α → Prop) (u v : List α) :
    (languageSelector S).run u v = u ++ v := by
  induction v generalizing u with
  | nil => simp [Selector.run]
  | cons a v ih => simpa [Selector.run, languageSelector, List.append_assoc] using ih (u ++ [a])

/-- An integer formulation of positive lower selected density.
The equivalence to the paper's limsup bound on selected indices is proved in `ProperTimes`. -/
def ProperOutput {α : Type u} {Q : Type v} (M : Selector α Q) (x : Nat → α) : Prop :=
  ∃ c : Nat, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n →
    n ≤ c * (M.select M.start (prefixList x n)).length

/-- Kamae and Weiss (1975), main theorem, binary case. This proposition is proved
as `kamae_weiss`. The proper-output hypothesis is essential to the stated scope. -/
def KamaeWeissTheorem : Prop :=
  ∀ S : List (Fin 2) → Prop, FiniteSelectedResiduals S →
    ∀ x y : Nat → Fin 2,
      IsNormal x → ProperOutput (languageSelector S) x →
      (languageSelector S).Produces x y → IsNormal y

end Agafonov
