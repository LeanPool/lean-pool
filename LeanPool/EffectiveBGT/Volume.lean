/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Linear
public import LeanPool.EffectiveBGT.Nilpotence

/-! # Volume in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
open Finset
variable {G : Type} {L : Local G} {C : Chart L} {r D P : ℕ} {δ : ℝ}

open Classical in
/-- Integer vectors in a Cartesian product of closed symmetric intervals. -/
abbrev Points (f : Fin r → ℕ) :=
  (i : Fin r) → ↥(Icc (-(f i : ℤ)) (f i : ℤ))

open Classical in
/-- The integer coordinate vector of a box point. -/
def raw {f : Fin r → ℕ} (p : Points f) : Fin r → ℤ := fun i => (p i).val

open Classical in
theorem raw_injective (f : Fin r → ℕ) : Function.Injective (raw (f := f)) := by
  intro p q eq
  funext i
  exact Subtype.ext (congrFun eq i)

open Classical in
theorem raw_le {f : Fin r → ℕ} (p : Points f) (i : Fin r) :
    |(raw p i : ℝ)| ≤ (f i : ℝ) := by
  apply abs_le.mpr
  unfold raw
  exact_mod_cast mem_Icc.mp (p i).property

open Classical in
theorem raw_exists {f : Fin r → ℕ} {n : Fin r → ℤ} (h : ∀ i, |(n i : ℝ)| ≤ (f i : ℝ)) :
    ∃ p : Points f, raw p = n := by
  exact ⟨fun i => ⟨n i, mem_Icc.mpr (by exact_mod_cast abs_le.mp (h i))⟩, rfl⟩

open Classical in
theorem points_card (f : Fin r → ℕ) : Fintype.card (Points f) = ∏ i, (2 * f i + 1) := by
  unfold Points
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_coe, Int.card_Icc]
  omega

open Classical in
theorem volume_eq (N : Fin r → ℝ) : volume N = ∏ i, (2 * ⌊N i⌋₊ + 1) := by
  rw [volume, ← List.prod_toFinset _ (List.nodup_finRange r), List.toFinset_finRange]

open Classical in
theorem points_upper (N : Fin r → ℝ) (hr : r ≤ D) :
    Fintype.card (Points (fun i => factor D * ⌊N i⌋₊)) ≤ factor D ^ D * volume N := by
  rw [points_card, volume_eq]
  calc
    _ ≤ ∏ i, (factor D * (2 * ⌊N i⌋₊ + 1)) := by
      apply prod_le_prod
      intro i _
      have h := factor_one D
      rw [mul_add, mul_one, mul_left_comm (factor D)]
      exact Nat.add_le_add_left h _
    _ = factor D ^ r * ∏ i, (2 * ⌊N i⌋₊ + 1) := by simp [prod_mul_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (factor_one D) hr)

open Classical in
theorem rounded_side {a : ℝ} (le : 1 ≤ a) : a ≤ 2 * (⌊a⌋₊ : ℝ) := by
  have b : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa)
  have w : 1 ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast b
  linarith [Nat.lt_floor_add_one a]

open Classical in
theorem scale_bound {a : ℝ} (le : 1 ≤ a) (D : ℕ) :
    2 * a ≤ ((factor D * ⌊a⌋₊ : ℕ) : ℝ) := by
  unfold factor
  push_cast
  linarith [rounded_side le]

namespace Tower
variable {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}
variable (T : Tower δ C g m S)
include T

open Classical in
theorem volume_lower (b : Budget r D δ) :
    volume (sides δ m) ≤ (C.progression g (sides δ m)).card := by
  let f := fun i => ⌊sides δ m i⌋₊
  let B := C.progression g (sides δ m)
  have le (p : Points f) (i) := (raw_le p i).trans (Nat.floor_le (T.side_pos i).le)
  have small (p : Points f) := T.exponent_bound b (n := raw p) (le p)
  let eval : Points f → ↥B := fun p => ⟨L.val (L.sequence g (raw p)),
    mem_progression.mpr ⟨_, ordered_fits.mpr (le p), T.realization (small p)⟩⟩
  have inj : Function.Injective eval := by
    intro x y e
    exact raw_injective f (T.proper _ _ (small x) (small y) (congrArg Subtype.val e))
  simpa only [points_card, Fintype.card_coe, volume_eq] using Fintype.card_le_of_injective eval inj

open Classical in
/-- Even an unordered word admits coordinates in a uniformly enlarged box. -/
theorem coordinates (b : Budget r D δ) {z : G} (hz : z ∈ C.progression g (sides δ m)) :
    ∃ p : Points (fun i => factor D * ⌊sides δ m i⌋₊), L.val (L.sequence g (raw p)) = z := by
  obtain ⟨w, fit, prod⟩ := mem_progression.mp hz
  let v := w.map (L.readLetter g)
  have sw : weightSum C.d v ≤ r * δ := C.fits_cost fit T.side_cost
  have up := (mul_le_mul_of_nonneg_left sw (growth_pos r).le).trans b.boxes
  have mem : S 0 (L.val v) := by
    refine T.word v ?_ (up.trans (by norm_num))
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact T.signed a
  have d := C.short v (sw.trans (b.cost.trans (by norm_num)))
  have l := mul_le_mul_of_nonneg_left d (growth_pos r).le
  obtain ⟨n, cost, _, eq⟩ := T.expand 0 _ mem (by linarith only [l, up])
  have bound (i : Fin r) : |(n i : ℝ)| ≤ ((factor D * ⌊sides δ m i⌋₊ : ℕ) : ℝ) := by
    apply le_trans _ (scale_bound (T.side_one i) D)
    apply T.ordered_bound b fit (n := n) _ eq i
    exact cost.trans (mul_le_mul_of_nonneg_left
      (d.trans (mul_le_mul_of_nonneg_left sw (by norm_num))) (growth_pos r).le)
  obtain ⟨p, hp⟩ := raw_exists (f := fun i => factor D * ⌊sides δ m i⌋₊) bound
  exact ⟨p, by rw [hp, eq]; exact Paths.product_val prod⟩

open Classical in
theorem volume_upper (b : Budget r D δ) :
    (C.progression g (sides δ m)).card ≤ factor D ^ D * volume (sides δ m) := by
  let f := fun i => factor D * ⌊sides δ m i⌋₊
  let eval : Points f → G := fun p => L.val (L.sequence g (raw p))
  have sub : C.progression g (sides δ m) ⊆ univ.image eval := by
    intro x hx
    obtain ⟨p, e⟩ := T.coordinates b hx
    exact mem_image.mpr ⟨p, mem_univ _, e⟩
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_univ]
  exact points_upper _ b.rank

open Classical in
theorem normal (b : Budget r D δ) :
    L.Normal (C.progression g (sides δ m)) r r (normalC D) := by
  refine ⟨normalC_one D, g, sides δ m, T.side_pos, T.main_box b,
    T.nilpotent b.pos.le b.small b.tree, T.triangular b, T.proper_box b,?_,?_⟩
  · exact (Nat.cast_le.mpr (T.volume_lower b)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (normalC_one D))
  unfold normalC
  exact_mod_cast T.volume_upper b

end Tower

open Classical in
theorem normal_exists (hp : 0 < P) (pack : C.Packing D P) :
    ∃ r ≤ D, ∃ B : Finset G, L.Normal B r r (normalC D) ∧
      ∀ x, C.d x ≤ cutoff D P / growth D → x ∈ B := by
  obtain ⟨r, h, g, m, S, T⟩ := Tower.construct hp pack (show cutoff D P ≤ limit D P from
      min_le_left _ _)
  have b := cutoff_budget P h
  exact ⟨r, h, _, T.normal b, fun _ => T.contains_ball b⟩

open Classical in
theorem normal_linear {E : ℕ} (p : P ≤ 2 ^ E) (pack : C.Packing E P) :
    ∃ r ≤ 2 * E, ∃ B : Finset G, L.Normal B r r (normalC (2 * E)) ∧
      ∀ x, C.d x ≤ linearRadius (2 * E) / growth (2 * E) → x ∈ B := by
  obtain ⟨r, h, g, m, S, T⟩ := Tower.construct_linear p pack
  have b := radius_budget h (linearRadius_pos _) le_rfl
  exact ⟨r, h, _, T.normal b, fun _ => T.contains_ball b⟩

end BGT.Local.Chart
