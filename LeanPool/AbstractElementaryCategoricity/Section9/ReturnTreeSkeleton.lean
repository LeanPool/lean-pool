/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The order-theoretic skeleton of the return tree (text.md:119-149)

A binary tree of height a well-order `E` is built from a root, a two-way successor operation
and a limit operation on chains. A node is a function of the path leading to it. The limit at a
node is taken over the root and the successors of the nodes strictly below it on its path, so
no separate case distinction between successor and limit heights is needed.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- A binary tree of nodes along a well-order `E`, with a leaf above every branch. Every node
and leaf is valid, and the child chosen by a branch at each height lies below its leaf. -/
theorem returnTree_skeleton {N : Type u} (le : N → N → Prop)
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (Valid : N → Prop) (root : N) (hroot : Valid root) (child : N → Bool → N)
    (hchild : ∀ nd b, Valid nd → Valid (child nd b) ∧ le nd (child nd b))
    (κ : Cardinal.{u})
    (hunion : ∀ (I : Type u) [LinearOrder I] [Nonempty I], #I ≤ κ → ∀ nd : I → N,
      (∀ i, Valid (nd i)) → (∀ i j, i ≤ j → le (nd i) (nd j)) →
      ∃ U, Valid U ∧ ∀ i, le (nd i) U)
    (E : Type u) [LinearOrder E] [WellFoundedLT E] (hE : #(WithBot E) ≤ κ) :
    ∃ (node : ∀ i : E, (Set.Iio i → Bool) → N) (leaf : (E → Bool) → N),
      (∀ i p, Valid (node i p)) ∧ (∀ η, Valid (leaf η)) ∧
      ∀ η i, le (child (node i (fun j => η j.val)) (η i)) (leaf η) := by
  classical
  have ex : ∀ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (nd : I → N), ∃ U,
      #I ≤ κ → (∀ i, Valid (nd i)) → (∀ i j, i ≤ j → le (nd i) (nd j)) →
        Valid U ∧ ∀ i, le (nd i) U := by
    intro I _ _ nd
    by_cases h : #I ≤ κ ∧ (∀ i, Valid (nd i)) ∧ (∀ i j, i ≤ j → le (nd i) (nd j))
    · obtain ⟨U, hU⟩ := hunion I h.1 nd h.2.1 h.2.2
      exact ⟨U, fun _ _ _ => hU⟩
    · exact ⟨root, fun a b c => (h ⟨a, b, c⟩).elim⟩
  choose lim hlim using ex
  let fam (i : E) (rec : ∀ j, j < i → (Set.Iio j → Bool) → N) (p : Set.Iio i → Bool) :
      WithBot (Set.Iio i) → N :=
    fun k => WithBot.recBotCoe root
      (fun j => child (rec j.val j.property
        (fun m => p ⟨m.val, lt_trans m.property j.property⟩)) (p j)) k
  let step (i : E) (rec : ∀ j, j < i → (Set.Iio j → Bool) → N) (p : Set.Iio i → Bool) : N :=
    lim (WithBot (Set.Iio i)) inferInstance inferInstance (fam i rec p)
  let node : ∀ i : E, (Set.Iio i → Bool) → N := (wellFounded_lt (α := E)).fix step
  have node_eq (i : E) (p : Set.Iio i → Bool) :
      node i p = step i (fun j _ => node j) p :=
    congrFun ((wellFounded_lt (α := E)).fix_eq step i) p
  have hcard (i : E) : #(WithBot (Set.Iio i)) ≤ κ :=
    (Cardinal.mk_le_of_injective
      (WithBot.map_injective (Subtype.val_injective (p := (· ∈ Set.Iio i))))).trans hE
  have key : ∀ i : E, ∀ p : Set.Iio i → Bool,
      Valid (node i p) ∧ le root (node i p) ∧
        ∀ (j : E) (hj : j < i),
          le (child (node j (fun m => p ⟨m.val, lt_trans m.property hj⟩))
            (p ⟨j, hj⟩)) (node i p) := by
    intro i
    induction i using (wellFounded_lt (α := E)).induction with
    | _ i ih =>
      intro p
      rw [node_eq]
      have hv : ∀ k, Valid (fam i (fun j _ => node j) p k) := by
        intro k
        induction k using WithBot.recBotCoe with
        | bot => exact hroot
        | coe j => exact (hchild _ _ (ih j.val j.property _).1).1
      have hmono : ∀ k k', k ≤ k' →
          le (fam i (fun j _ => node j) p k) (fam i (fun j _ => node j) p k') := by
        intro k k' hkk
        induction k using WithBot.recBotCoe with
        | bot =>
          induction k' using WithBot.recBotCoe with
          | bot => exact hrefl _
          | coe j =>
            exact htrans _ _ _ (ih j.val j.property _).2.1
              (hchild _ _ (ih j.val j.property _).1).2
        | coe j =>
          induction k' using WithBot.recBotCoe with
          | bot => exact absurd hkk (WithBot.not_coe_le_bot j)
          | coe j' =>
            have hjj : j ≤ j' := WithBot.coe_le_coe.mp hkk
            rcases eq_or_lt_of_le hjj with rfl | hlt
            · exact hrefl _
            · exact htrans _ _ _
                ((ih j'.val j'.property
                    (fun m => p ⟨m.val, lt_trans m.property j'.property⟩)).2.2 j.val hlt)
                (hchild _ _ (ih j'.val j'.property _).1).2
      obtain ⟨hU, hle⟩ := hlim _ inferInstance inferInstance _ (hcard i) hv hmono
      exact ⟨hU, hle ⊥, fun j hj => hle ((⟨j, hj⟩ : Set.Iio i) : WithBot (Set.Iio i))⟩
  let lfam (η : E → Bool) : WithBot E → N :=
    fun k => WithBot.recBotCoe root (fun j => child (node j (fun m => η m.val)) (η j)) k
  let leaf (η : E → Bool) : N := lim (WithBot E) inferInstance inferInstance (lfam η)
  have hleaf (η : E → Bool) : Valid (leaf η) ∧ ∀ k, le (lfam η k) (leaf η) := by
    apply hlim _ inferInstance inferInstance _ hE
    · intro k
      induction k using WithBot.recBotCoe with
      | bot => exact hroot
      | coe j => exact (hchild _ _ (key j _).1).1
    · intro k k' hkk
      induction k using WithBot.recBotCoe with
      | bot =>
        induction k' using WithBot.recBotCoe with
        | bot => exact hrefl _
        | coe j => exact htrans _ _ _ (key j _).2.1 (hchild _ _ (key j _).1).2
      | coe j =>
        induction k' using WithBot.recBotCoe with
        | bot => exact absurd hkk (WithBot.not_coe_le_bot j)
        | coe j' =>
          have hjj : j ≤ j' := WithBot.coe_le_coe.mp hkk
          rcases eq_or_lt_of_le hjj with rfl | hlt
          · exact hrefl _
          · exact htrans _ _ _ ((key j' (fun m => η m.val)).2.2 j hlt)
              (hchild _ _ (key j' _).1).2
  exact ⟨node, leaf, fun i p => (key i p).1, fun η => (hleaf η).1,
    fun η i => (hleaf η).2 (i : WithBot E)⟩

end
end AEC
