/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyBox

/-! Window arithmetic and center selection from LAWords and LAColours
in the constant-power project. -/

@[expose] public noncomputable section
namespace BGT.Layers.Window
open Finset
open scoped Pointwise

open Local Local.Paths

variable {G : Type} {L : Local G} {K : Local.Budget} {A : Finset G}
  {i j l : ℕ} {a b c x y z : G} (h : L.Covered K A)
include h

open Classical in
theorem pair_mem (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (le : i + j ≤ 200) :
    L.total a b ∈ L.power A (i + j) := joined h ha hb le (total_mul h ha hb le)

open Classical in
theorem assoc (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (hc : c ∈ L.power A l)
    (le : i + j + l ≤ 200) : L.total (L.total a b) c = L.total a (L.total b c) :=
  L.assoc (total_mul h ha hb (by omega)) (total_mul h hb hc (by omega))
    (total_mul h (pair_mem h ha hb (by omega)) hc le)
    (total_mul h ha (pair_mem h hb hc (by omega)) (by omega))

open Classical in
theorem undo (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (le : 2 * i + j ≤ 200) :
    L.total (L.inv a) (L.total a b) = b := by
  rw [← Window.assoc h (inverse_power h ha (by omega)) ha hb (by omega),
    L.total_eq (L.leftInv _), L.total_eq (L.left _)]

open Classical in
theorem cancelL (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (hc : c ∈ L.power A l)
    (le : 2 * i + j + l ≤ 200) (e : L.total a b = L.total a c) : b = c := by
  rw [← undo h ha hb (by omega), e, undo h ha hc (by omega)]

open Classical in
theorem undoR (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (le : i + 2 * j ≤ 200) :
    L.total (L.total a b) (L.inv b) = a := by
  rw [Window.assoc h ha hb (inverse_power h hb (by omega)) (by omega),
    L.total_eq (L.rightInv _), L.total_eq (L.right _)]

open Classical in
theorem cancelR (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (hc : c ∈ L.power A l)
    (le : i + j + 2 * l ≤ 200) (e : L.total a c = L.total b c) : a = b := by
  rw [← undoR h ha hc (by omega), e, undoR h hb hc (by omega)]

open Classical in
theorem flip (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (le : i + j ≤ 100) :
    L.inv (L.total a b) = L.total (L.inv b) (L.inv a) := by
  have iv := inverse_power h ha (by omega)
  have w := inverse_power h hb (by omega)
  have m := total_mul h (pair_mem h w iv (by omega)) (pair_mem h ha hb (by omega)) (by omega)
  rw [Window.assoc h w iv (pair_mem h ha hb (by omega)) (by omega), undo h ha hb (by omega),
    L.total_eq (L.leftInv _)] at m
  exact inverse_of_left m

open Classical in
theorem swap (ha : a ∈ L.power A i) (hb : b ∈ L.power A j) (hx : x ∈ L.power A 4)
    (hy : y ∈ L.power A 4) (hz : z ∈ L.power A 4) (le : i + j + 4 ≤ 200)
    (l : L.total a y = L.total z a) (r : L.total b x = L.total y b) :
    L.total (L.total a b) x = L.total z (L.total a b) := by
  rw [Window.assoc h ha hb hx le, r, ← Window.assoc h ha hy hb (by omega), l,
    Window.assoc h hz ha hb (by omega)]

open Classical in
theorem diff (hx : x ∈ L.power A 1)
    (hy : y ∈ L.power A 1) (hz : z ∈ L.power A l) (le : 2 * l ≤ 198)
    (e : L.total z x = a) (f : L.total z y = b) :
    L.total (L.inv a) b = L.total (L.inv x) y := by
  rw [← e, ← f, Window.flip h hz hx (by omega), Window.assoc h (inverse_power h hx (by decide))
    (inverse_power h hz (by omega)) (pair_mem h hz hy (by omega)) (by omega),
    undo h hz hy (by omega)]

open Classical in
theorem centres {n k : ℕ} {X : Finset G} (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k) (le : n ≤ 19) :
    ∃ B : Finset G, B.card ≤ k ^ n ∧ (B : Set G) ⊆ L.power A (3 * n + 1) ∧
      ∀ x ∈ L.power A (n + 1), ∃ b ∈ B, ∃ a ∈ A, L.total b a = x := by
  induction n with
  | zero =>
    refine ⟨{L.e}, by simp, fun _ u => ?_,?_⟩
    · exact (mem_singleton.mp u).symm ▸ letter h.1.1 h
    rintro x ⟨w, ⟨l, m⟩, p⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l
    exact ⟨_, mem_singleton_self _, a, m _ (by simp), (L.total_eq (L.left a)).trans (p.single
        L).symm⟩
  | succ n ih =>
    obtain ⟨B, sz, sub, cover⟩ := ih (by omega)
    let C := (X ×ˢ B).image (fun t => L.total t.1 t.2)
    refine ⟨C, card_image_le.trans ?_,?_,?_⟩
    · rw [card_product, pow_succ']
      exact Nat.mul_le_mul card sz
    · intro x hx
      obtain ⟨⟨u, v⟩, m, rfl⟩ := mem_image.mp hx
      obtain ⟨a, b⟩ := mem_product.mp m
      rw [show 3 * (n + 1) + 1=3 + (3 * n + 1) by omega]
      exact pair_mem h (cube a) (sub b) (by omega)
    intro x hx
    obtain ⟨u, hu, v, hv, q⟩ := Local.cover_step h cube cov (n := n) (by omega) hx
    obtain ⟨b, hb, a, ha, e⟩ := cover _ hv
    refine ⟨_, mem_image.mpr ⟨(u, b), mem_product.mpr ⟨hu, hb⟩, rfl⟩, a, ha,?_⟩
    change L.total (L.total u b) a = x
    rw [Window.assoc h (cube hu) (sub hb) (letter ha h) (by omega), e, L.total_eq q]

end BGT.Layers.Window
