/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# A continuum by continuum independent linked matrix

Finite Boolean initial segments index a countable set of finite-function nodes.
The resulting matrix has finite excess intersections in each column and
realizes every admissible finite pattern above every sufficiently large level.
This is the combinatorial input to the OK-set construction.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set
namespace TopologyByExample.LinkedMatrix

/-- A continuum-sized index type. -/
abbrev Index := ℕ → Bool

/-- A finite Boolean initial segment. -/
def initialSegment (x : Index) (k : ℕ) : Fin k → Bool := fun i ↦ x i

/-- A finite-function node at level `k`. -/
abbrev Node := Σ k : ℕ, (Fin k → Bool) → Finset (Fin k → Bool)

instance : Countable Node := inferInstance

/-- There are nodes at every natural level. -/
instance : Infinite Node := Infinite.of_injective (fun k : ℕ ↦
  (⟨k, fun _ ↦ ∅⟩ : Node)) (fun _ _ h ↦ congrArg Sigma.fst h)

/-- Each bounded collection of levels contains only finitely many nodes. -/
theorem finite_below (K : ℕ) : {z : Node | z.1 < K}.Finite := by
  let f : (Σ k : Fin K, (Fin k.val → Bool) → Finset (Fin k.val → Bool)) → Node :=
    fun z ↦ ⟨z.1.val, z.2⟩
  apply (finite_range f).subset
  intro z hz
  exact ⟨⟨⟨z.1, hz⟩, z.2⟩, rfl⟩

/-- Sufficiently long initial segments distinguish every member of a finite collection. -/
theorem exists_initialSegment_injOn (E : Finset Index) :
    ∃ K : ℕ, ∀ k ≥ K, InjOn (fun x ↦ initialSegment x k) (E : Set Index) := by
  classical
  let K := (E ×ˢ E).sup (fun p ↦ PiNat.firstDiff p.1 p.2 + 1)
  refine ⟨K, fun k hk x hx y hy he ↦ ?_⟩
  by_contra hxy
  have hb : PiNat.firstDiff x y + 1 ≤ K :=
    Finset.le_sup (s := E ×ˢ E) (b := (x, y))
      (f := fun p : Index × Index ↦ PiNat.firstDiff p.1 p.2 + 1)
      (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hi : PiNat.firstDiff x y < k := lt_of_lt_of_le (Nat.lt_succ_self _)
    (hb.trans hk)
  exact PiNat.apply_firstDiff_ne hxy (congrFun he ⟨_, hi⟩)

/-- The matrix entry with row `x`, column `y`, and linking degree `n`. -/
def entry (x y : Index) (n : ℕ) : Set Node :=
  {z | (z.2 (initialSegment y z.1)).card ≤ n ∧ initialSegment x z.1 ∈ z.2 (initialSegment y z.1)}

/-- Matrix entries increase with their linking degree. -/
theorem entry_mono (x y : Index) {n m : ℕ} (h : n ≤ m) : entry x y n ⊆ entry x y m :=
  fun _ hz ↦ ⟨hz.1.trans h, hz.2⟩

/-- The intersection of `n+1` distinct degree-`n` entries in one column is finite. -/
theorem finite_excess_intersection (y : Index) (n : ℕ) (E : Finset Index)
    (hE : E.card = n + 1) : (⋂ x ∈ E, entry x y n).Finite := by
  classical
  obtain ⟨K, hK⟩ := exists_initialSegment_injOn E
  apply (finite_below K).subset
  intro z hz
  by_contra hzK
  have hinj := hK z.1 (le_of_not_gt hzK)
  have hsub : E.image (fun x ↦ initialSegment x z.1) ⊆ z.2 (initialSegment y z.1) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_iInter₂.mp hz x hx).2
  have hcard : (E.image (fun x ↦ initialSegment x z.1)).card = E.card :=
    Finset.card_image_iff.mpr hinj
  have hne : E.Nonempty := Finset.card_pos.mp (hE ▸ Nat.succ_pos n)
  obtain ⟨x, hx⟩ := hne
  have hbound := (Finset.card_le_card hsub).trans (mem_iInter₂.mp hz x hx).1
  rw [hcard, hE] at hbound
  omega

/-- Every finite admissible pattern is realized at every sufficiently high level.
Rows within a column are supplied by a finite set of size at most its linking degree. -/
theorem realizes_finite_pattern (C : Finset Index) (R : Index → Finset Index)
    (n : Index → ℕ) (hRn : ∀ y ∈ C, (R y).card ≤ n y) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ z : Node, z.1 = k ∧
      ∀ y ∈ C, ∀ x ∈ R y, z ∈ entry x y (n y) := by
  classical
  obtain ⟨K, hK⟩ := exists_initialSegment_injOn C
  refine ⟨K, fun k hk ↦ ?_⟩
  let g (v : Fin k → Bool) : Finset (Fin k → Bool) :=
    if h : ∃ y ∈ C, initialSegment y k = v
    then (R h.choose).image (fun x ↦ initialSegment x k) else ∅
  have hg (y : Index) (hy : y ∈ C) :
      g (initialSegment y k) = (R y).image (fun x ↦ initialSegment x k) := by
    have hex : ∃ a ∈ C, initialSegment a k = initialSegment y k := ⟨y, hy, rfl⟩
    have he : hex.choose = y := hK k hk hex.choose_spec.1 hy hex.choose_spec.2
    simp only [g, dite_eq_left hex, he]
  refine ⟨⟨k, g⟩, rfl, fun y hy x hx ↦ ?_⟩
  change (g (initialSegment y k)).card ≤ n y ∧ initialSegment x k ∈ g (initialSegment y k)
  rw [hg y hy]
  exact ⟨(Finset.card_image_le).trans (hRn y hy), Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

end TopologyByExample.LinkedMatrix
