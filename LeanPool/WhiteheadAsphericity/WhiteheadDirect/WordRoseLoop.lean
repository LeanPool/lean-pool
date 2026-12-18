/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordRoseData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ReadIntervals
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GlueIntervals
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimSlide

/-!
# Attaching maps of signed words

Glue each directed edge into the interval determined by its suffix in
the word. The same parametrization computes the fundamental-group
class and gives a continuous map on the full boundary square.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

namespace WordRose
open Rose

variable {J L : Type} {G : Type*} [TopologicalSpace G] {x : G}
  (b : Bouquet L x) (w : J → List (L × Bool))

/-- Follow the bouquet loop in its given orientation or in reverse. -/
def directed (a : L × Bool) : Path x x :=
  if a.2 then b.edge a.1 else (b.edge a.1).symm

theorem directed_apply (a : L × Bool) (t : I) :
    directed b a t = b.edge a.1 (if a.2 then t else unitInterval.symm t) := by
  unfold directed
  split <;> rfl

/-- Each loop visits the letter paths in the prescribed cyclic order. -/
def spells (p : J → Path x x) : Prop :=
  ∀ j a u v, w j = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    p j s = b.edge a.1 (if a.2 then t else unitInterval.symm t)

theorem paths (ne : ∀ j, w j ≠ []) : ∃ p, spells b w p := by
  let f (a : L × Bool) : C(I × I, G) :=
    ⟨fun z => directed b a z.2, (directed b a).continuous.comp continuous_snd⟩
  have join (j : J) (u : List (L × Bool)) (a c : L × Bool) (v : List (L × Bool))
      (_ : w j = u ++ c :: a :: v) (t : I) : f a (t, 1) = f c (t, 0) :=
    (directed b a).target.trans (directed b c).source.symm
  choose h val using fun j => glueIntervals (w j) (ne j) f (join j)
  have first (j : J) : h j (0, 0) = x := by
    let a := (w j).getLast (ne j)
    have hw : w j = (w j).dropLast ++ a :: [] :=
      (List.dropLast_append_getLast (ne j)).symm
    rw [val j _ _ _ hw 0 0 0 (by simp)]
    exact (directed b a).source
  have last (j : J) : h j (0, 1) = x := by
    obtain ⟨a, v, hw⟩ := List.exists_cons_of_ne_nil (ne j)
    rw [val j [] a v hw 0 1 1 (by simp [hw])]
    exact (directed b a).target
  let p (j : J) : Path x x := ⟨⟨fun s => h j (0, s), (h j).continuous.comp
    (continuous_const.prodMk continuous_id)⟩, first j, last j⟩
  exact ⟨p, fun j a u v hw t s ht => (val j u a v hw 0 s t ht).trans (directed_apply b a t)⟩

/-- Multiply the signed letters of the word in the free group. -/
def relator (j : J) : FreeGroup L := ((w j).map Plan.letter).prod

private theorem factor_class (a : L × Bool) :
    FreeGroup.lift (fun l => cls (b.edge l)) (Plan.letter a) = cls (directed b a) := by
  unfold Plan.letter directed
  split
  · exact FreeGroup.lift_apply_of
  · rw [map_inv, FreeGroup.lift_apply_of]
    rfl

theorem reads (ne : ∀ j, w j ≠ []) (p : J → Path x x) (spell : spells b w p) (j : J) :
    FreeGroup.lift (fun l => cls (b.edge l)) (relator w j) = cls (p j) := by
  rw [← read_intervals (w j) (ne j) (directed b) (p j) (fun a u v hw t s ht =>
    (spell j a u v hw t s ht).trans (directed_apply b a t).symm)]
  simp only [relator, map_list_prod, List.map_map, Function.comp_def, factor_class]

variable (p : J → Path x x)

/-- Regard a based loop as a map on the strip that depends only on the second parameter. -/
def strip (j : J) : C(I × I, G) :=
  ⟨fun z => p j z.2, (p j).continuous.comp continuous_snd⟩

theorem closed (j : J) (t : I) : strip p j (t, 1) = strip p j (t, 0) :=
  (p j).target.trans (p j).source.symm

/-- Glue the strip path along the boundary circle to obtain an attaching map. -/
def rim (j : J) : C(Period.S, G) := newRim (strip p) (closed p) j

end WordRose
end WhiteheadDirect
