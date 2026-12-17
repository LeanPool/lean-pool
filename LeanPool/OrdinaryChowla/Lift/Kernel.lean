/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Last
public import LeanPool.OrdinaryChowla.Lift.Packing
public import LeanPool.OrdinaryChowla.Paths.Stable

/-! # From labelled edges to normalized kernels -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Paths
noncomputable section

variable {α : Type*} {E F : Edges α} {P : Finset ℕ}
  {X φ : α → ℝ} {Y Q ε t d σ β : ℝ} {k : ℕ}
  {W U : Finset α} {V : ℕ → Finset α}

/-- Symmetry including the order of the prime labels. -/
def Balanced (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p, q) ∈ E x y → (q, p) ∈ E y x

theorem Balanced.card (h : Balanced E) (x y : α) : (E x y).card = (E y x).card := by
  have hle (a b : α) : (E a b).card ≤ (E b a).card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨p, q⟩ hp
    exact h hp
  exact le_antisymm (hle _ _) (hle _ _)

theorem Positions.sub (h : Positions E X P Y Q) (hle : F ≤ E) :
    Positions F X P Y Q :=
  { h with
    labels := fun {x y _ _} hp => h.labels (hle x y hp)
    loc := fun {x y _ _} hp => h.loc (hle x y hp) }

theorem Phase.sub (h : Phase E φ k ε) (hle : F ≤ E) : Phase F φ k ε :=
  fun {x y _ _} hp => h (hle x y hp)

/-- Keep all labels on the indicated induced subgraph. -/
def induced [DecidableEq α] (E : Edges α) (S : Finset α) : Edges α :=
  fun x y => if x ∈ S ∧ y ∈ S then E x y else ∅

@[simp] theorem mem_induced [DecidableEq α] {x y : α} {p q : ℕ} {S : Finset α} :
    (p, q) ∈ induced E S x y ↔ x ∈ S ∧ y ∈ S ∧ (p, q) ∈ E x y := by
  rw [induced, ← and_assoc]
  split <;> simp_all

theorem induced_le [DecidableEq α] (E : Edges α) (S : Finset α) : induced E S ≤ E := by
  rintro x y ⟨p, q⟩ h
  exact (mem_induced.mp h).2.2

theorem Balanced.induced [DecidableEq α] (h : Balanced E) (S : Finset α) :
    Balanced (induced E S) := by
  intro x y p q he
  obtain ⟨hx, hy, hp⟩ := mem_induced.mp he
  exact mem_induced.mpr ⟨hy, hx, h hp⟩

/-- Edge multiplicity scaled by `Y` and normalized by the number of prime pairs. -/
def kernel (Y : ℝ) (P : Finset ℕ) (E : Edges α) (x y : α) : ℝ :=
  (E x y).card * Y / (P.card : ℝ) ^ 2

theorem kernel_mono (hY : 0 ≤ Y) (hle : F ≤ E) (P : Finset ℕ) (x y : α) :
    kernel Y P F x y ≤ kernel Y P E x y := by
  unfold kernel
  gcongr
  exact hle x y

theorem kernel_induced [DecidableEq α] (Y : ℝ) (P : Finset ℕ) (E : Edges α) (S : Finset α) :
    kernel Y P (induced E S) = cut (kernel Y P E) S := by
  funext x y
  by_cases h : x ∈ S ∧ y ∈ S <;> simp [cut, kernel, induced, h]

theorem kernel_degree [DecidableEq α] (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (x : α) (S : Finset α) :
    deg (1 / Y) (kernel Y P E) x S = (row E S x).card / (P.card : ℝ) ^ 2 := by
  simp only [deg, avg, kernel, div_eq_mul_inv, ← sum_mul, row_card, Nat.cast_sum]
  field_simp

theorem kernel_edges (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (S T : Finset α) :
    edges (1 / Y) (kernel Y P E) S T = countEdges E S T / (Y * (P.card : ℝ) ^ 2) := by
  classical
  simp only [edges, avg, kernel_degree hY, count_rows]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

theorem kernel_pos {x y : α} (hY : 0 < Y) (hP : 0 < P.card) :
    0 < kernel Y P E x y ↔ (E x y).Nonempty := by
  rw [kernel, lt_div_iff₀ (by positivity), zero_mul, mul_pos_iff_of_pos_right hY, Nat.cast_pos,
    card_pos]

theorem mass_ge (hY : 0 < Y) {S : Finset α} : t ≤ mass (1 / Y) S ↔ t * Y ≤ S.card := by
  rw [mass, one_div, inv_mul_eq_div, le_div_iff₀ hY]

theorem mass_le (hY : 0 < Y) {S : Finset α} : mass (1 / Y) S ≤ t ↔ (S.card : ℝ) ≤ t * Y := by
  rw [mass, one_div, inv_mul_eq_div, div_le_iff₀ hY]

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem Positions.mass_bound (h : Positions E X P Y Q) :
    mass (1 / Y) (univ : Finset α) ≤ 2 :=
  (mass_le h.ypos).mpr (h.card_bound _)

omit [DecidableEq α] in
theorem Positions.bounds (h : Positions E X P Y Q) (hs : Balanced E) (hP : 0 < P.card) :
    Bounds (1 / Y) (kernel Y P E) := by
  classical
  have hY := h.ypos
  refine ⟨by positivity, fun _ _ => by unfold kernel; positivity, ?_, ?_⟩
  · intro x y
    rw [kernel, kernel, hs.card x y]
  intro x
  rw [kernel_degree hY, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast h.labelling.row_le univ x

theorem support_link (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1 / Y) (kernel Y P E) U W V t d σ β)
    (hle : F ≤ E) (x y : α) (hp : 0 < kernel Y P F x y) :
    Link F (V 4) x y := by
  have hs := h.support x y (hp.trans_le (kernel_mono hY.le hle P x y))
  exact ⟨hs.1, hs.2, (kernel_pos hY hP).mp hp⟩

theorem design_reaches (hY : 0 < Y) (hP : 0 < P.card) (hβ : 0 < β)
    (h : Design (1 / Y) (kernel Y P E) U W V t d σ β) :
    Lift.Reaches E (V 4) U (σ * Y) := by
  intro S hS T hT hs ht
  obtain ⟨a, ha, b, c, r, e, he, h1, h2, h3, h4⟩ := exists_path h.bounds
    (hβ.trans_le (h.paths S hS T hT ((mass_ge hY).mpr hs) ((mass_ge hY).mpr ht)))
  have hl := support_link hY hP h (F := E) le_rfl
  exact ⟨a, ha, b, c, r, e, he, hl _ _ h1, hl _ _ h2, hl _ _ h3, hl _ _ h4⟩

theorem design_minimum (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1 / Y) (kernel Y P E) U W V t d σ β) (x : α) (hx : x ∈ V 4) :
    d * (P.card : ℝ) ^ 2 ≤ (row E (V 4) x).card := by
  have hm := h.minimum hx
  rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at hm

end
end Chowla.Lift
