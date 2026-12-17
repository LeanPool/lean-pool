/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeContourCensus

/-! # Cubic Periodic Component Partition -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- The native typed component partition, with each component counted once. -/
def torusAllComponents (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    Finset (Finset (TypedTorusCheck N)) :=
  (torusActiveSet N s).image (torusSyndromeComponent N s)

theorem torusSyndromeTouch_symm (N : ℕ) (s : TorusCheckPair N) :
    ∀ ⦃a b⦄, torusSyndromeTouch N s a b → torusSyndromeTouch N s b a :=
  by
  intro a b h
  obtain ⟨ha, hb, p, hap, hbp⟩ := h
  exact ⟨hb, ha, p, hbp, hap⟩

theorem reverse_reflTransGen {T : Type*} {R : T → T → Prop} (hR : ∀ ⦃a b⦄, R a b → R b a)
    {a b : T} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih => exact (Relation.ReflTransGen.single (hR hlast)).trans ih

theorem torusComponent_same_of_reach (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    {a b : TypedTorusCheck N} (hab : Relation.ReflTransGen (torusSyndromeTouch N s) a b) :
    torusSyndromeComponent N s a = torusSyndromeComponent N s b := by
  classical
  ext v
  simp only [torusSyndromeComponent, mem_filter]
  constructor
  · exact fun h => ⟨h.1, (reverse_reflTransGen (torusSyndromeTouch_symm N s) hab).trans h.2⟩
  · exact fun h => ⟨h.1, hab.trans h.2⟩

theorem torusAllComponents_disjoint (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    ((torusAllComponents N s) : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint := by
  classical
  intro A hA B hB hAB
  apply disjoint_left.mpr
  intro v hvA hvB
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
  have ha' := (mem_filter.mp hvA).2
  have hb' := (mem_filter.mp hvB).2
  exact
    hAB
      (torusComponent_same_of_reach N s
        (ha'.trans (reverse_reflTransGen (torusSyndromeTouch_symm N s) hb')))

theorem torusAllComponents_union (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    (torusAllComponents N s).biUnion id = torusActiveSet N s := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨U, hU, hv⟩ := mem_biUnion.mp h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
    exact (mem_filter.mp hv).1
  · intro hv
    exact
      mem_biUnion.mpr
        ⟨torusSyndromeComponent N s v, mem_image.mpr ⟨v, hv, rfl⟩,
          mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩⟩

theorem torusComponent_root_of_active (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (a : TypedTorusCheck N) (ha : a ∈ torusActiveSet N s) :
    a ∈ torusSyndromeComponent N s a := by
  classical exact mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩

/-- The physical syndrome whose reflected active support is the listed bitmap. -/
def torusTypedBitmap (N : ℕ) (U : Finset (TypedTorusCheck N)) : TorusCheckPair N :=
  ((fun p => if (false, -p) ∈ U then 1 else 0), (fun p => if (true, -p) ∈ U then 1 else 0))

theorem torusTypedBitmap_value (N : ℕ) (U : Finset (TypedTorusCheck N))
    (p : TypedTorusCheck N) :
    torusTypedBit N (torusTypedBitmap N U) p = if p ∈ U then 1 else 0 :=
  by
  rcases p with ⟨c, t⟩
  cases c <;> simp [torusTypedBit, torusTypedBitmap]

theorem torusActiveSet_bitmap (N : ℕ) [NeZero N] (U : Finset (TypedTorusCheck N)) :
    torusActiveSet N (torusTypedBitmap N U) = U :=
  by
  ext p
  by_cases h : p ∈ U <;> simp [torusActiveSet, torusTypedBitmap_value, h]

theorem torusTypedBitmap_eq_of_active (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    torusTypedBitmap N (torusActiveSet N s) = s := by
  classical
  have hf : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  have hm (c : Bool) (p : TorusSite N) :
    (c, -p) ∈ torusActiveSet N s ↔ torusTypedBit N s (c, -p) ≠ 0 := by
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  apply Prod.ext <;> funext p
  · have hc : (false, -p) ∈ torusActiveSet N s ↔ s.1 p ≠ 0 := by
      simpa [torusTypedBit] using hm false p
    change (if (false, -p) ∈ torusActiveSet N s then 1 else 0) = s.1 p
    rcases hf (s.1 p) with h | h
    · rw [ite_eq_right (fun hh => hc.mp hh h), h]
    · rw [ite_eq_left (hc.mpr (by rw [h]; exact one_ne_zero)), h]
  · have hc : (true, -p) ∈ torusActiveSet N s ↔ s.2 p ≠ 0 := by
      simpa [torusTypedBit] using hm true p
    change (if (true, -p) ∈ torusActiveSet N s then 1 else 0) = s.2 p
    rcases hf (s.2 p) with h | h
    · rw [ite_eq_right (fun hh => hc.mp hh h), h]
    · rw [ite_eq_left (hc.mpr (by rw [h]; exact one_ne_zero)), h]

theorem torusBitmap_sum_disjoint (N : ℕ) (F : Finset (Finset (TypedTorusCheck N)))
    (hF : (F : Set (Finset (TypedTorusCheck N))).Pairwise Disjoint) :
    (∑ U ∈ F, torusTypedBitmap N U) = torusTypedBitmap N (F.biUnion id) := by
  classical
  have hm (p : TypedTorusCheck N) :
    (∑ U ∈ F, if p ∈ U then (1 : F₂) else 0) = if p ∈ F.biUnion id then 1 else 0 :=
    by
    by_cases hp : p ∈ F.biUnion id
    · obtain ⟨U, hU, hm⟩ := mem_biUnion.mp hp
      change p ∈ U at hm
      rw [ite_eq_left hp, sum_eq_single U, ite_eq_left hm]
      · intro V hV hVU
        have hv : p ∉ V := fun h => (disjoint_left.mp (hF hV hU hVU)) h hm
        rw [ite_eq_right hv]
      · exact fun h => False.elim (h hU)
    · rw [ite_eq_right hp]
      exact
        sum_eq_zero fun U hU => ite_eq_right (fun hpU => hp (mem_biUnion.mpr ⟨U, hU, hpU⟩))
  apply Prod.ext <;> funext p
  · simpa only [torusTypedBitmap, Prod.fst_sum, Finset.sum_apply] using hm (false, -p)
  · simpa only [torusTypedBitmap, Prod.snd_sum, Finset.sum_apply] using hm (true, -p)

theorem sum_torusComponent_bitmap (N : ℕ) [NeZero N] (s : TorusCheckPair N) :
    (∑ U ∈ torusAllComponents N s, torusTypedBitmap N U) = s := by
  rw [torusBitmap_sum_disjoint N _ (torusAllComponents_disjoint N s),
    torusAllComponents_union, torusTypedBitmap_eq_of_active]

/-- Exactly the large components' union is realizable after subtracting all small
components; no separate realization is imposed on a wrapping component. -/
theorem torusLargeComponents_realizable (N : ℕ) [NeZero N] (q : TorusSpin N) (ell : ℕ)
    (hell : 2 * ell + 1 ≤ N) :
    let s := torusSyndrome N q
    (∑ U ∈ (torusAllComponents N s).filter (fun U => ell ≤ U.card), torusTypedBitmap N U) ∈
      LinearMap.range (torusSyndrome N) :=
  by
  classical
  let s := torusSyndrome N q
  let C := torusAllComponents N s
  let large := C.filter (fun U => ell ≤ U.card)
  let small := C.filter (fun U => ¬ell ≤ U.card)
  have hsum : (∑ U ∈ large, torusTypedBitmap N U) + (∑ U ∈ small, torusTypedBitmap N U) = s :=
    by
    rw [sum_filter_add_sum_filter_not]
    exact sum_torusComponent_bitmap N s
  have hsmall (U : Finset (TypedTorusCheck N)) (hU : U ∈ small) :
    torusTypedBitmap N U ∈ LinearMap.range (torusSyndrome N) :=
    by
    obtain ⟨hUC, hsize⟩ := mem_filter.mp hU
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hUC
    dsimp [s] at hsize
    exact small_periodic_component_realizable N q a (mem_filter.mp ha).2 (by omega)
  have heq : (∑ U ∈ large, torusTypedBitmap N U) = s - (∑ U ∈ small, torusTypedBitmap N U) :=
    by rw [← hsum, add_sub_cancel_right]
  change (∑ U ∈ large, torusTypedBitmap N U) ∈ _
  rw [heq]
  exact torusRealizable_remove_family N small s (LinearMap.mem_range_self _ q) _ hsmall

end
end U1.Chi
