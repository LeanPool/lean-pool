/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.AtStart

/-!
# Which equalities between residues follow from the tested positions

A comparison relates two residues modulo a gap between hits. The equivalence closure must
connect each residue to its own translate. Several components are allowed.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {n D f : Nat} {S : Int → Prop}

/-- A tested position gives an edge from its residue to the shifted residue. -/
def arc (n : Nat) (S : Int → Prop) (p h a b : Int) : Prop :=
  ∃ t : Int, 0 ≤ t ∧ t < n ∧ S t ∧ a = t % p ∧ b = (t + h) % p

/-- Each residue is equivalent to its shift under the tested edges. -/
def connected (n : Nat) (S : Int → Prop) (p h : Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < p → Relation.EqvGen (arc n S p h) i ((i + h) % p)

/-- Mandatory boundary tests and residue conditions for all straddling pairs of hits. -/
def pairRule (n D f : Nat) (S : Int → Prop) : Prop :=
  (∀ t : Int, 0 ≤ t → t < n → mustRead n D 1 f t → S t) ∧
    (D ≤ n → ∀ d e : Nat, d < f → f < e → e ≤ D →
      connected n S ((e : Int) - d) ((f : Int) - d))

theorem graph_agreement {p h : Int} (pos : 0 < p) (ok : connected n S p h)
    {g : Int → α} (hp : repeats g p)
    (test : ∀ i : Int, 0 ≤ i → i < n → S i → g i = g (i + h)) :
    ∀ i : Int, g i = g (i + h) := by
  have mod (i : Int) : g (i % p) = g i := by
    have x := period_mul hp (i % p) (i / p)
    rw [Int.emod_add_mul_ediv] at x
    exact x.symm
  have cl (a b : Int) (link : Relation.EqvGen (arc n S p h) a b) : g a = g b := by
    induction link with
    | rel a b z =>
      obtain ⟨t, tl, tu, m, rfl, rfl⟩ := z
      rw [mod, mod, test t tl tu m]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  intro i
  have eq := cl _ _ (ok (i % p) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos))
  rw [Int.emod_add_emod, mod, mod] at eq
  exact eq

/-- Failure of connectivity has a witness with only two letters. -/
theorem force_graph (x y : α) (ne : x ≠ y) (correct : reliableAt α n D 2 f S)
    (long : D ≤ n) (d e : Nat) (l : d < f) (r : f < e) (up : e ≤ D) :
    connected n S ((e : Int) - d) ((f : Int) - d) := by
  classical
  let p : Int := (e : Int) - d
  let h : Int := (f : Int) - d
  intro i il iu
  let R := Relation.EqvGen (arc n S p h)
  let g : Int → α := fun a => if R i (a % p) then x else y
  let Y : Int → α := fun j => g (j - d)
  have copies : manyCopies g Y n D 2 := by
    refine ⟨{d, e}, ?_, ?_⟩
    · simp [show d≠e by omega]
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with s | s <;> subst j
    · refine ⟨by omega, ?_⟩
      intro t _ _
      unfold Y
      rw [show (d : Int) + t - d = t by omega]
    · refine ⟨up, ?_⟩
      intro t _ _
      unfold Y
      rw [show (e : Int) + t - d = t + p by unfold p; omega]
      unfold g
      rw [Int.add_emod_right]
  have checked : reads g Y n f S := by
    intro t tl tu yes
    have z : R (t % p) ((t + h) % p) :=
      .rel _ _ ⟨t, tl, tu, yes, rfl, rfl⟩
    have eq : R i (t % p) ↔ R i ((t + h) % p) :=
      ⟨fun a => .trans _ _ _ a z, fun a => .trans _ _ _ a (.symm _ _ z)⟩
    unfold Y
    rw [show (f : Int) + t - d = t + h by unfold h; omega]
    unfold g
    simp only [eq]
  have a := correct g Y copies checked i il (by omega)
  unfold Y at a
  rw [show (f : Int) + i - d = i + h by unfold h; omega] at a
  have yes : R i (i % p) := by
    rw [Int.emod_eq_of_lt il iu]
    exact .refl _
  unfold g at a
  change R i ((i + h) % p)
  by_contra no
  rw [ite_eq_left yes, ite_eq_right no] at a
  exact ne a

end DiscreteTheory.Rows
