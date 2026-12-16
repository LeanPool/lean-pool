/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! A local Kemperman inequality. Small neighbourhoods may sit inside
groups with very small torsion. We only exclude cyclic cosets
contained in the sumset under consideration. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {Q : Type} [CommGroup Q] [DecidableEq Q] {A B D W : Finset Q}

/-- The condition that every full geometric progression inside the finite set is constant. -/
def Clear (W : Finset Q) : Prop :=
  ∀ x g : Q, (∀ n : ℕ, x * g ^ n ∈ W) → g = 1

omit [DecidableEq Q] in
theorem Clear.mono {U : Finset Q} (h : Clear W) (sub : U ⊆ W) : Clear U :=
  fun x g a => h x g (fun n => sub (a n))

theorem Clear.shift (h : Clear W) (t : Q) : Clear (t • W) := by
  intro x g a
  apply h (t⁻¹ * x)
  intro n
  obtain ⟨y, hy, e⟩ := mem_smul_finset.mp (a n)
  rw [mul_assoc, ← e, smul_eq_mul, inv_mul_cancel_left]
  exact hy

theorem Clear.expand (h : Clear (A * B)) (na : A.Nonempty) (x y : Q)
    (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) : A.card < (A * B).card := by
  by_contra! contra
  have eq : A * B = x • A := by
    refine eq_of_superset_of_card_ge ?_ (contra.trans (card_smul_finset x A).ge)
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_smul_finset.mp hz
    rw [smul_eq_mul, mul_comm x w]
    exact mul_mem_mul hw hx
  obtain ⟨a, ha⟩ := na
  have e : y * x⁻¹ = 1 := by
    apply h (a * x)
    intro n
    induction n with
    | zero => simpa using mul_mem_mul ha hx
    | succ n ih =>
      rw [eq] at ih
      obtain ⟨v, hv, ev⟩ := mem_smul_finset.mp ih
      rw [pow_succ, ← mul_assoc, ← ev, smul_eq_mul,
        show x * v * (y * x⁻¹) = v * y by simp [mul_assoc, mul_comm, mul_left_comm]]
      exact mul_mem_mul hv hy
  exact ne (mul_inv_eq_one.mp e).symm

theorem Clear.partial_inter (h : Clear (A * B)) (na : A.Nonempty)
    (x y : Q) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) :
    ∃ t : Q, (A ∩ (t • B)).Nonempty ∧ (A ∩ (t • B)).card < B.card := by
  by_contra! bad
  have stays (a) (ha : a ∈ A) : a * (y * x⁻¹) ∈ A := by
    let t := a * x⁻¹
    have q : (A ∩ (t • B)).Nonempty :=
      ⟨a, mem_inter.mpr ⟨ha, mem_smul_finset.mpr ⟨x, hx, inv_mul_cancel_right _ _⟩⟩⟩
    have eq := eq_of_superset_of_card_ge (inter_subset_right (s₁ := A) (s₂ := t • B))
      ((card_smul_finset t B).le.trans (bad t q))
    have z : t * y ∈ t • B := mem_smul_finset.mpr ⟨y, hy, rfl⟩
    rw [eq] at z
    simpa only [t, mul_assoc, mul_comm x⁻¹ y] using (mem_inter.mp z).1
  obtain ⟨a, ha⟩ := na
  have e : y * x⁻¹ = 1 := by
    apply h (x * a)
    intro n
    have m : a * (y * x⁻¹) ^ n ∈ A := by
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [pow_succ, ← mul_assoc]; exact stays _ ih
    rw [mul_assoc, mul_comm x]
    exact mul_mem_mul m hx
  exact ne (mul_inv_eq_one.mp e).symm

theorem transform (t : Q) (A B : Finset Q) :
    (A ∪ (t • B)) * (A ∩ (t • B)) ⊆ t • (A * B) := by
  have s (a b) (ha : a ∈ A) (hb : b ∈ t • B) : a * b ∈ t • (A * B) := by
    obtain ⟨v, hv, rfl⟩ := mem_smul_finset.mp hb
    exact mem_smul_finset.mpr ⟨_, mul_mem_mul ha hv, by simp [mul_left_comm]⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
  rcases mem_union.mp hx with a|b
  · exact s _ _ a (mem_inter.mp hy).2
  rw [mul_comm x y]
  exact s _ _ (mem_inter.mp hy).1 b

theorem kemperman (A B : Finset Q) (h : Clear (A * B)) (na : A.Nonempty) (nb : B.Nonempty) :
    A.card + B.card ≤ (A * B).card + 1 := by
  obtain ⟨a, rfl⟩ | ⟨x, hx, y, hy, ne⟩ := nb.exists_eq_singleton_or_nontrivial
  · simp
  obtain ⟨t, nt, lt⟩ := h.partial_inter na x y hx hy ne
  have p := transform t A B
  have m := kemperman _ _ ((h.shift t).mono p) (na.mono subset_union_left) nt
  rw [card_union_add_card_inter, card_smul_finset] at m
  have c := card_le_card p
  rw [card_smul_finset] at c
  omega
termination_by B.card

theorem layer_bound (na : A.Nonempty) (nb : B.Nonempty) (nd : D.Nonempty)
    (h : Clear (A * D * B)) {d : ℕ} (size : d ≤ 2)
    (step : 2 ≤ d → D.Nontrivial) :
    d * (A.card + B.card) ≤ 2 * (A * D * B).card := by
  by_cases small : d ≤ 1
  · have a := (card_le_card_mul_right (s := A) nd).trans
      (card_le_card_mul_right (t := B) nb)
    have b := card_le_card_mul_left (s := A * D) (t := B) (na.mul nd)
    have p := Nat.mul_le_mul_right (A.card + B.card) small
    omega
  obtain ⟨b, hb⟩ := nb
  have u : Clear (A * D) := by
    intro x g p
    apply h (b * x)
    intro n
    rw [mul_assoc b x, mul_comm b]
    exact mul_mem_mul (p n) hb
  obtain ⟨x, hx, y, hy, ne⟩ := step (by omega)
  have a := u.expand na x y hx hy ne
  have v := kemperman _ _ h (na.mul nd) ⟨_, hb⟩
  exact (Nat.mul_le_mul_right _ size).trans (Nat.mul_le_mul_left 2 (by omega))

end BGT.Layers
