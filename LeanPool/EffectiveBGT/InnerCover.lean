/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Halving

/-! # Inner cover in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular
open Finset
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ} {a : ℝ}
  (h : L.Covered K A) (R : Regular L A K)

open Classical in
theorem ball_product (pos : 0 < a) (sm : a ≤ 1 / 1000) {n : ℕ} (le : n ≤ 200) :
    L.Domain (R.ballFin h a) n ∧
    L.power (R.ballFin h a) n ⊆ R.inner (2 * (n * (a / 10))) := by
  have b : (n : ℝ) ≤ 200 := by exact_mod_cast le
  have f (w) (m : Words (R.ballFin h a) n w) :=
    R.product h (by positivity : 0 ≤ a / 10) w
      (fun x hx => (R.mem_ballFin h).mp (m.2 x hx)) (by rw [m.1]; nlinarith)
  refine ⟨fun w hw => ⟨_, (f w hw).1⟩,?_⟩
  rintro z ⟨w, hw, p⟩
  have m := (f w hw).2
  rwa [hw.1, product_val p] at m

open Classical in
/-- Pack the actual square, so the cover centres and their inverses
automatically belong to the cube. -/
theorem cover_ball (pos : 0 < a) (sm : a ≤ 1 / 1000) {p E : ℕ}
    (pack : (R.chart h).Packing E p) {M : ℝ}
    (bound : ((p * (2 ^ 2) ^ E + p * (2 ^ 2) ^ E + 1 : ℕ) : ℝ) ≤ M) :
    L.Approximate M (R.ballFin h a) := by
  let V := R.ballFin h a
  let W := L.pair V V
  have unit : L.e ∈ V := (R.mem_ballFin h).mpr (R.unit h (by positivity))
  have inv : ∀ x ∈ V, L.inv x ∈ V := fun x hx => (R.mem_ballFin h).mpr
    (R.inverse h ((R.mem_ballFin h).mp hx))
  have sub : ∀ x ∈ V, x ∈ L.power A 4 := fun _ hx => ((R.mem_ballFin h).mp hx).1.1
  have flip : ∀ x ∈ W, L.inv x ∈ W := by
    rintro z ⟨x, hx, y, hy, m⟩
    exact ⟨_, inv _ hy, _, inv _ hx, inv_mul_four h (sub _ hx) (sub _ hy) m⟩
  have incl : ∀ z ∈ W, z ∈ R.ballFin h (4 * a) := by
    rintro z ⟨x, hx, y, hy, m⟩
    apply (R.mem_ballFin h).mpr
    exact R.combine h ((R.mem_ballFin h).mp hx) ((R.mem_ballFin h).mp hy)
      m (by nlinarith) (by linarith)
  have cut : 4 * a ≤ 1 / 10 := by linarith
  have : Fintype W := ((Finset.finite_toSet _).subset
    (show W ⊆ (↑(R.ballFin h (4 * a)) : Set G) from fun _ hx => incl _ hx)).fintype
  let f : W → R.Class := fun x => R.pi h x.val
  obtain ⟨C, pC, cov⟩ := (R.chart h).cover_at (a := 4 * a) (s := 4 * a / 2 ^ 2) (by positivity)
      cut f
    (fun x => R.ball_size_le h (by linarith) (incl _ x.property))
  have sz : C.card ≤ p * (2 ^ 2) ^ E := by simpa using pack 2 _ (by positivity) cut _ pC
  let X := C.image (fun x => x.val)
  have mx : ∀ x ∈ X, x ∈ W := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  let Y := insert L.e (X ∪ X.image L.inv)
  have my : ∀ x ∈ Y, x ∈ W := by
    intro x hx
    rcases mem_insert.mp hx with rfl|a
    · exact ⟨_, unit, _, unit, L.left _⟩
    rcases mem_union.mp a with l|r
    · exact mx _ l
    obtain ⟨y, hy, rfl⟩ := mem_image.mp r
    exact flip _ (mx _ hy)
  refine ⟨⟨unit, inv⟩, (R.ball_product h pos sm (le_refl 200)).1, Y,
    ⟨mem_insert_self ..,?_⟩,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|u
    · rw [inverse_of_left (L.left L.e)]
      exact mem_insert_self ..
    apply mem_insert_of_mem
    rcases mem_union.mp u with l|r
    · exact mem_union_right _ (mem_image_of_mem _ l)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp r
    rw [inverse_of_left (L.rightInv _)]
    exact mem_union_left _ hy
  · intro x hx
    obtain ⟨u, hu, v, hv, m⟩ := my _ hx
    change u ∈ V at hu
    change v ∈ V at hv
    have mem : ∀ t ∈ [u, v, L.e], t ∈ V := by simp [hu, hv, unit]
    have p := (R.product h (by positivity : 0 ≤ a / 10) [u, v, L.e]
      (fun t ht => (R.mem_ballFin h).mp (mem t ht)) (by simp; linarith)).1
    change L.Product _ (L.total u (L.total v (L.total L.e L.e))) at p
    rw [L.total_eq (L.left L.e), L.total_eq (L.right v), L.total_eq m] at p
    exact ⟨_, ⟨rfl, mem⟩, p⟩
  · apply le_trans _ bound
    apply Nat.cast_le.mpr
    have szx : X.card ≤ p * (2 ^ 2) ^ E := card_image_le.trans sz
    exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add szx (card_image_le.trans szx))) _)
  intro x hx
  obtain ⟨z, hz, d⟩ := cov ⟨x, hx⟩
  have y := R.difference_mem_at h cut (incl _ z.property) (incl _ hx) d
  rw [show 4 * a / 2 ^ 2 = a by ring] at y
  have m (w) (hw : w ∈ W) := (R.ball_window h (by linarith : 4 * a ≤ 1) (incl _ hw)).1.1
  exact ⟨_, mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hz)), _, y,
    cancel_left h (m _ hx) (m _ z.property)⟩

end BGT.Local.Paths.Regular
