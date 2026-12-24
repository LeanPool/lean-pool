/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ContourSupportTour

/-! # Contour Support Census -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section
variable {T : Type*} [DecidableEq T]

/-- Enumerate all rooted tours of a fixed number of directed moves from an explicit
finite neighbor palette. No assumption of finite ambient lattice is made. -/
def toursFrom (nbr : T → Finset T) (a : T) : ℕ → Finset (List T)
  | 0 => {[]}
  | n + 1 =>
    (nbr a).biUnion
      (fun b => (toursFrom nbr b n).map ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩)

theorem supportWalk_mem_tours {R : T → T → Prop} (nbr : T → Finset T)
    (hNbr : ∀ x y, R x y → y ∈ nbr x) {a b : T} {xs : List T} (p : SupportWalk R a b xs) :
    xs ∈ toursFrom nbr a xs.length := by
  induction p with
  | nil => simp [toursFrom]
  | @cons a b c xs hEdge path
    ih =>
    change b :: xs ∈ toursFrom nbr a (xs.length + 1)
    apply mem_biUnion.mpr
    exact ⟨b, hNbr a b hEdge, mem_map.mpr ⟨xs, ih, rfl⟩⟩

/-- A fixed finite neighbor bound pays exactly one such choice per step. -/
theorem toursFrom_card_le (nbr : T → Finset T) (D : ℕ) (hD : ∀ x, (nbr x).card ≤ D)
    (a : T) (n : ℕ) : (toursFrom nbr a n).card≤D^n := by
  induction n generalizing a with
  | zero => simp [toursFrom]
  | succ n ih =>
    rw [toursFrom]
    calc
      _ ≤ ∑ b ∈ nbr a, ((toursFrom nbr b n).map ⟨List.cons b,
              fun _ _ h => (List.cons.inj h).2⟩).card := card_biUnion_le
      _ = ∑ b ∈ nbr a, (toursFrom nbr b n).card := by simp
      _ ≤ ∑ _b ∈ nbr a, D^n := sum_le_sum fun b _ => ih b
      _ = (nbr a).card*D^n := by simp
      _ ≤ D ^ (n + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (hD a) |>.trans_eq (Nat.mul_comm _ _)

omit [DecidableEq T] in
/-- Rooted connected supports can be counted by their deterministic finite tours:
for mass s≥1 their number is at most D^(2(s−1)) for degree bound D. -/
theorem rooted_support_census {R : T → T → Prop} (hSym : ∀ ⦃a b⦄, R a b → R b a)
    (nbr : T → Finset T) (D : ℕ) (hNbr : ∀ x y, R x y → y ∈ nbr x)
    (hD : ∀ x, (nbr x).card ≤ D) (a : T) (s : ℕ) (X : Finset (Finset T))
    (hX :
      ∀ S ∈ X,
        S.card = s ∧
          a ∈ S ∧ ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    X.card ≤ D ^ (2 * (s - 1)) := by
  classical
  let Y := (toursFrom nbr a (2 * (s - 1))).image (walkSupport a)
  have hSub : X ⊆ Y := by
    intro S hS
    obtain ⟨hs, ha, hconn⟩ := hX S hS
    obtain ⟨xs, p, hxs, he⟩ := connected_rooted_support_tour R hSym S a ha hconn
    rw [hs] at hxs
    have hh := supportWalk_mem_tours nbr hNbr p
    rw [hxs] at hh
    exact mem_image.mpr ⟨xs, hh, he⟩
  exact
    (card_le_card hSub).trans
      ((card_image_le : Y.card ≤ (toursFrom nbr a (2 * (s - 1))).card).trans
        (toursFrom_card_le nbr D hD a (2 * (s - 1))))

end
end U1.OpenFace
