/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Action
public import Mathlib.Tactic.Positivity.Finset

/-! # Path in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- Left paths in A²⁴. A common denominator clears finite-cap prices. -/
inductive Walk (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ)
    (start : G) : G → ℕ → Prop
  | nil (hs : start ∈ L.power A 24) : Walk L A V w start start 0
  | step {x y v n} : Walk L A V w start x n → v ∈ V →
      L.mul v x y → y ∈ L.power A 24 → Walk L A V w start y (n + w v)

namespace Paths
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

open Classical in
/-- A walk from the identity that exits the fourth local power within the given budget. -/
def Exit (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (n : ℕ) :=
  ∃ x, L.Walk A V w L.e x n ∧ x ∉ L.power A 4

open Classical in
/-- The least index satisfying the predicate, with the cap as an admissible fallback. -/
def least (cap : ℕ) (P : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ n, n = cap ∨ P n from ⟨cap, Or.inl rfl⟩)

open Classical in
theorem least_spec (cap : ℕ) (P : ℕ → Prop) :
    least cap P = cap ∨ P (least cap P) := Nat.find_spec (show ∃ n, n = cap ∨ P n from ⟨cap,
        Or.inl rfl⟩)

open Classical in
theorem least_le {P : ℕ → Prop} {n : ℕ} (h : n = cap ∨ P n) :
    least cap P ≤ n := Nat.find_min' _ h

open Classical in
/-- The least walk budget needed to exit the fourth local power, capped at the given value. -/
abbrev radius (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) :=
  least cap (Exit L A V w)

open Classical in
/-- The capped distance from the third local power to the given element. -/
abbrev dist (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) :=
  least cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)

open Classical in
theorem safe {x : G} {n : ℕ} (p : L.Walk A V w L.e x n)
    (l : n < radius L A V w cap) : x ∈ L.power A 4 := by
  by_contra bad
  exact Nat.not_le_of_lt l (least_le (.inr ⟨x, p, bad⟩))

variable (h : L.Covered K A)
include h

open Classical in
theorem identity_mem (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 200) : L.e ∈ L.power A n :=
  pad h (letter h.1.1 h) lo hi

open Classical in
theorem radius_pos (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) :
    0 < radius L A V w cap := by
  by_contra! hz
  have z : radius L A V w cap = 0 := by omega
  have sp := least_spec cap (Exit L A V w)
  change radius L A V w cap = cap ∨ Exit L A V w (radius L A V w cap) at sp
  rw [z] at sp
  rcases sp with e|⟨x, p, bad⟩
  · omega
  · generalize eq : 0 = n at p
    cases p with
    | nil => exact bad (identity_mem h 4 (by decide) (by decide))
    | @step x y v k _ hv _ _ =>
      have := hw v hv
      omega

open Classical in
/-- A cheap path from a ∈ A³ lifts one edge at a time. No product
with a number of letters proportional to the path length is formed. -/
theorem copy {a x : G} {n : ℕ} (small : V ⊆ L.power A 4)
    (ha : a ∈ L.power A 3) (p : L.Walk A V w a x n)
    (l : n < radius L A V w cap) :
    ∃ z ∈ L.power A 4, L.Walk A V w L.e z n ∧ L.mul z a x := by
  induction p with
  | nil =>
    exact ⟨_, identity_mem h 4 (by decide) (by decide),
      .nil (identity_mem h 24 (by decide) (by decide)), L.left a⟩
  | @step x y v n _ hv m _ ih =>
    obtain ⟨z, hz, pz, q⟩ := ih (by omega)
    obtain ⟨t, ht, u⟩ := join h (small hv) hz (by decide)
    have pt := Walk.step pz hv u (pad h ht (by decide) (by decide))
    obtain ⟨b, _, r⟩ := join h ht ha (by decide)
    exact ⟨t, safe pt l, pt, L.assoc u q r m ▸ r⟩

open Classical in
theorem support {x : G} (small : V ⊆ L.power A 4)
    (l : dist L A V w cap x < radius L A V w cap) : x ∈ L.power A 7 := by
  have rc : radius L A V w cap ≤ cap := least_le (.inl rfl)
  have p := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases p with e|⟨a, ha, path⟩
  · exact False.elim ((Nat.ne_of_lt (lt_of_lt_of_le l rc)) e)
  obtain ⟨z, hz, _, q⟩ := copy h small ha path l
  exact joined h hz ha (by decide) q

open Classical in
omit h in
/-- The nonnegative linear cutoff in the distance divided by the exit radius. -/
def weight (L : Local G) (A : Finset G) (V : Set G) (w : G → ℕ) (cap : ℕ) (x : G) : ℝ :=
  max 0 (1 - (dist L A V w cap x : ℝ) / radius L A V w cap)

open Classical in
theorem weight_mem (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v) (x : G) :
    weight L A V w cap x ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := radius_pos h pos hw
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

open Classical in
theorem weight_one {x : G} (hx : x ∈ L.power A 3) : weight L A V w cap x = 1 := by
  have z : dist L A V w cap x ≤ 0 :=
    least_le (.inr ⟨x, hx,.nil (pad h hx (by decide) (by decide))⟩)
  simp [weight, Nat.eq_zero_of_le_zero z]

open Classical in
theorem weight_support (pos : 0 < cap) (hw : ∀ v ∈ V, 0 < w v)
    (small : V ⊆ L.power A 4) (x : G) (nonzero : weight L A V w cap x ≠ 0) :
    x ∈ L.power A 7 := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  apply support h small (cap := cap) (w := w)
  by_contra! le
  have b : (1 : ℝ) ≤ (dist L A V w cap x : ℝ) / radius L A V w cap :=
    (one_le_div hr).mpr (Nat.cast_le.mpr le)
  exact nonzero (max_eq_left (sub_nonpos.mpr b))

end Paths
end BGT.Local

namespace BGT.Local.Paths
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable {V : Set G} {w : G → ℕ} {cap : ℕ}

open Classical in
theorem edge_cost {x y v : G} (hv : v ∈ V) (m : L.mul v x y)
    (hy : y ∈ L.power A 24) :
    dist L A V w cap y ≤ dist L A V w cap x + w v := by
  have hd := least_spec cap (fun n => ∃ a ∈ L.power A 3, L.Walk A V w a x n)
  rcases hd with hc | ⟨a, ha, p⟩
  · unfold dist
    rw [hc]
    exact Nat.le_trans (least_le (.inl rfl)) (Nat.le_add_right _ _)
  · exact least_le (.inr ⟨a, ha, p.step hv m hy⟩)

open Classical in
theorem weight_edge (h : L.Covered K A) (pos : 0 < cap)
    (hw : ∀ v ∈ V, 0 < w v) (small : V ⊆ L.power A 4)
    {x y v : G} (hv : v ∈ V) (m : L.mul v x y) :
    weight L A V w cap x - weight L A V w cap y ≤
      (w v : ℝ) / radius L A V w cap := by
  have hr : 0 < (radius L A V w cap : ℝ) := Nat.cast_pos.mpr (radius_pos h pos hw)
  by_cases z : weight L A V w cap x = 0
  · rw [z]
    exact (sub_nonpos.mpr (weight_mem h pos hw y).1).trans (by positivity)
  have hy := joined h (small hv) (weight_support h pos hw small x z) (by decide) m
  have d := edge_cost (w := w) (cap := cap) hv m (pad h hy (by decide) (by decide))
  have e : (dist L A V w cap y : ℝ) ≤ (dist L A V w cap x : ℝ) + w v := by
    exact_mod_cast d
  have q := div_le_div_of_nonneg_right e hr.le
  rw [add_div] at q
  apply sub_le_iff_le_add.mpr
  have y0 := (weight_mem h pos hw y).1
  unfold weight at *
  apply max_le
  · exact add_nonneg (by positivity) y0
  · linarith [le_max_right (0 : ℝ) (1 - (dist L A V w cap y : ℝ) / radius L A V w cap)]

open Classical in
theorem radius_dichotomy :
    radius L A V w cap = cap ∨
    ∃ x, L.Walk A V w L.e x (radius L A V w cap) ∧ x ∉ L.power A 4 :=
  least_spec cap (Exit L A V w)
end BGT.Local.Paths
