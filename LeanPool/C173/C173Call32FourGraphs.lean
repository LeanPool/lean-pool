/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call25SmallGraphs

/-! Compressed exact classification of the 64 native four-site graph masks. -/

@[expose] public section
namespace C173.Call32

open C173.Call05 (verts rookAdj shrikhandeAdj pairNbrs rowDeg goodAdj spectral_inputs spectral_entries)

/-- Flags for pairs 01, 02, 12, followed by 03, 13, 23. -/
abbrev Mask := Bool × Bool × Bool × Bool × Bool × Bool

/-- All labeled images of the first three slots satisfying the selected edges. -/
def acceptedTriples (adj : Nat → Nat → Bool) (a b c : Bool) : List (Nat × Nat × Nat) :=
  verts.flatMap fun x =>
    (verts.filter fun y ↦ !a || adj x y).flatMap fun y =>
      (verts.filter fun z ↦ (!b || adj x z) && (!c || adj y z)).map fun z ↦ (x,y,z)

private theorem triple_bounds (adj : Nat → Nat → Bool) {a b c : Bool}
    {x y z : Nat} (h : (x,y,z) ∈ acceptedTriples adj a b c) :
    x < 16 ∧ y < 16 ∧ z < 16 := by
  simp only [acceptedTriples, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨i,hi,j,⟨hj,_⟩,k,⟨hk,_⟩,he⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using he
  exact ⟨List.mem_range.1 hi, List.mem_range.1 hj, List.mem_range.1 hk⟩

/-- Literal fourth-site fiber; repeated site images are allowed. -/
def fourthFiber (adj : Nat → Nat → Bool) (x y z : Nat) (d e f : Bool) : Nat :=
  (verts.filter fun w ↦ (!d || adj x w) && (!e || adj y w) && (!f || adj z w)).length

private theorem common_vertices (adj : Nat → Nat → Bool) (good : goodAdj adj = true)
    {x y : Nat} (hx : x < 16) (hy : y < 16) :
    (verts.filter fun w ↦ adj x w && adj y w).length = if x == y then 6 else 2 := by
  have he : (verts.filter fun w ↦ adj x w && adj y w) =
      (verts.filter fun w ↦ adj x w && adj w y) := by
    apply List.filter_congr
    intro w hw
    have hs := (spectral_entries good hy (show w < 16 from List.mem_range.1 hw)).2.2.1
    rw [hs]
  rw [he]
  exact (spectral_entries good hx hy).2.2.2

/-- Compressed fiber using the checked degree and pair-neighbor table,
scanning only one neighbor row in the all-three-incidence case. -/
def fourthFast (adj : Nat → Nat → Bool) (x y z : Nat) (d e f : Bool) : Nat :=
  match d,e,f with
  | false,false,false => 16
  | true,false,false | false,true,false | false,false,true => 6
  | true,true,false => if x == y then 6 else 2
  | true,false,true => if x == z then 6 else 2
  | false,true,true => if y == z then 6 else 2
  | true,true,true => ((verts.filter (adj x)).filter fun w ↦ adj y w && adj z w).length

/-- Every compressed row equals its literal fiber, including equal images. -/
theorem fourthFast_exact (adj : Nat → Nat → Bool) (good : goodAdj adj = true)
    {x y z : Nat} (hx : x < 16) (hy : y < 16) (hz : z < 16) (d e f : Bool) :
    fourthFast adj x y z d e f = fourthFiber adj x y z d e f := by
  cases d <;> cases e <;> cases f
  · change 16 = (List.filter (fun _ : Nat ↦ true) (List.range 16)).length
    decide +kernel
  · simpa [fourthFast, fourthFiber, rowDeg] using (spectral_entries good hz hz).2.1.symm
  · simpa [fourthFast, fourthFiber, rowDeg] using (spectral_entries good hy hy).2.1.symm
  · simpa [fourthFast, fourthFiber] using (common_vertices adj good hy hz).symm
  · simpa [fourthFast, fourthFiber, rowDeg] using (spectral_entries good hx hx).2.1.symm
  · simpa [fourthFast, fourthFiber] using (common_vertices adj good hx hz).symm
  · simpa [fourthFast, fourthFiber] using (common_vertices adj good hx hy).symm
  · simp [fourthFast, fourthFiber, Bool.and_left_comm, Bool.and_comm]

/-- Literal four-label homomorphism count, with an unrestricted fourth-image fiber. -/
def homFour (adj : Nat → Nat → Bool) (mask : Mask) : Nat :=
  let (a,b,c,d,e,f) := mask
  ((acceptedTriples adj a b c).map fun (x,y,z) ↦ fourthFiber adj x y z d e f).foldl (·+·) 0

/-- Compressed certificate value of the same labeled homomorphism count. -/
def homFourFast (adj : Nat → Nat → Bool) (mask : Mask) : Nat :=
  let (a,b,c,d,e,f) := mask
  ((acceptedTriples adj a b c).map fun (x,y,z) ↦ fourthFast adj x y z d e f).foldl (·+·) 0

/-- The optimization used for native mask enumeration is semantics preserving. -/
theorem homFourFast_exact (adj : Nat → Nat → Bool) (good : goodAdj adj = true) (mask : Mask) :
    homFourFast adj mask = homFour adj mask := by
  obtain ⟨a,b,c,d,e,f⟩ := mask
  dsimp only [homFourFast, homFour]
  apply congrArg (fun xs : List Nat ↦ xs.foldl (·+·) 0)
  apply List.map_congr_left
  intro q hq
  obtain ⟨x,y,z⟩ := q
  obtain ⟨hx,hy,hz⟩ := triple_bounds adj hq
  exact fourthFast_exact adj good hx hy hz d e f

/-- The unique complete mask. -/
def fullMask : Mask := (true,true,true,true,true,true)

end C173.Call32
