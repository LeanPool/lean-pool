/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NerveData
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan

/-!
# A triangle plan for a coloured nerve

For each image triangle, enumerate all source triangles with those
three colours. The boundary runs from the first to the second vertex,
then to the third, then back to the first. The list records the three
factors in reverse order of traversal.
-/

@[expose] public section

noncomputable section
namespace WhiteheadDirect.Nerve.Coloring

variable {X Y : Type*} {I B : Type} [LinearOrder B]
    {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)

/-- The realized color edge between the first and second vertices of a color face. -/
def ab (j : C.J) : C.L :=
  ⟨j.val.ab, by obtain ⟨a, ha⟩ := j.property; exact ⟨a.ab, by rw [C.edge_ab, ha]⟩⟩

/-- The realized color edge between the second and third vertices of a color face. -/
def bc (j : C.J) : C.L :=
  ⟨j.val.bc, by obtain ⟨a, ha⟩ := j.property; exact ⟨a.bc, by rw [C.edge_bc, ha]⟩⟩

/-- The realized color edge between the first and third vertices of a color face. -/
def ac (j : C.J) : C.L :=
  ⟨j.val.ac, by obtain ⟨a, ha⟩ := j.property; exact ⟨a.ac, by rw [C.edge_ac, ha]⟩⟩

/-- The oriented edge used at each position in a triangular relator. -/
def start : C.J × Fin 3 → C.L × Bool
  | (j, 0) => (C.ab j, true)
  | (j, 1) => (C.bc j, true)
  | (j, 2) => (C.ac j, false)

/-- The three cyclic positions of the boundary word of a color face. -/
def word (j : C.J) : List (C.J × Fin 3) := [(j, 2), (j, 1), (j, 0)]

theorem word_nodup (j : C.J) : (C.word j).Nodup := by simp [word]

/-- The successor structure on the triangular boundary words. -/
def cycle : WordCycle C.word Prod.fst := by
  refine WordCycle.build C.word Prod.fst ?_ C.word_nodup (by simp [word])
  rintro j ⟨k, p⟩
  fin_cases p <;> simp [word]

theorem next_ab (j : C.J) : C.cycle.next (j, 0) = (j, 1) :=
  C.cycle.order j (j, 0) [(j, 2), (j, 1)] [] rfl

theorem next_bc (j : C.J) : C.cycle.next (j, 1) = (j, 2) :=
  C.cycle.order j (j, 1) [(j, 2)] [(j, 0)] rfl

theorem next_ca (j : C.J) : C.cycle.next (j, 2) = (j, 0) :=
  C.cycle.order j (j, 2) [] [(j, 1), (j, 0)] rfl

variable [Finite I]

/-- The number of source faces realizing the color face. -/
def k (j : C.J) := Nat.card {a : Face V φ // C.image a = j}

theorem pos (j : C.J) : 0 < C.k j := by
  obtain ⟨a, ha⟩ := C.image_onto j
  let : Nonempty {a : Face V φ // C.image a = j} := ⟨⟨a, ha⟩⟩
  exact Nat.card_pos

/-- Enumerate the source faces realizing the indicated color face. -/
def copies (j : C.J) : Fin (C.k j) ≃ {a : Face V φ // C.image a = j} :=
  (Finite.equivFin _).symm

/-- Identify the disjoint union of the copies over all colors with the source faces. -/
def faces : (Σ j : C.J, Fin (C.k j)) ≃ Face V φ :=
  (Equiv.sigmaCongrRight C.copies).trans (Equiv.sigmaFiberEquiv C.image)

theorem faces_image (j : C.J) (k : Fin (C.k j)) : C.image (C.faces ⟨j, k⟩) = j :=
  (C.copies j k).property

/-- Look up a copy of a face, using the first copy when the supplied index is outside its range. -/
def atCopy (j : C.J) (t : ℕ) : Face V φ :=
  C.faces ⟨j, if h : t < C.k j then ⟨t, h⟩ else ⟨0, C.pos j⟩⟩

theorem atCopy_image (j : C.J) (t : ℕ) : C.image (C.atCopy j t) = j :=
  C.faces_image j _

theorem atCopy_eq (j : C.J) (k : Fin (C.k j)) :
    C.atCopy j k.val = C.faces ⟨j, k⟩ := by
  rw [atCopy, dite_eq_left k.isLt]

/-- Read the source edge flag for a boundary position in a copy of a color face. -/
def ends : C.J × Fin 3 → ℕ → Edge V φ × Bool
  | (j, 0), t => ((C.atCopy j t).ab, true)
  | (j, 1), t => ((C.atCopy j t).bc, true)
  | (j, 2), t => ((C.atCopy j t).ac, false)

/-- The presentation plan determined by the edges and triangular overlaps of the colored cover. -/
def plan : Plan I (Edge V φ) C.L C.J (C.J × Fin 3) (Face V φ) where
  vertex a := if a.2 then a.1.val.1 else a.1.val.2
  label a := (C.name a.1, a.2)
  start := C.start
  ends := C.ends
  owner := Prod.fst
  k := C.k
  face := C.faces
  w := C.word
  cycle := C.cycle
  nodup := C.word_nodup
  pos := C.pos
  consistent _ _ := rfl
  reads := by
    rintro ⟨j, p⟩ t _
    have eq := C.atCopy_image j t
    fin_cases p
    · exact Prod.ext (congrArg C.ab eq) rfl
    · exact Prod.ext (congrArg C.bc eq) rfl
    · exact Prod.ext (congrArg C.ac eq) rfl
  joins := by
    rintro ⟨j, p⟩ t _
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl|rfl|rfl
    · rw [C.next_ab]; rfl
    · rw [C.next_bc]; rfl
    · rw [C.next_ca]; rfl
  onto := C.name_onto

@[simp] theorem plan_ab (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j, 0) k.val = ((C.plan.face ⟨j, k⟩).ab, true) := by
  exact congrArg (fun a : Face V φ => (a.ab, true)) (C.atCopy_eq j k)

@[simp] theorem plan_bc (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j, 1) k.val = ((C.plan.face ⟨j, k⟩).bc, true) := by
  exact congrArg (fun a : Face V φ => (a.bc, true)) (C.atCopy_eq j k)

@[simp] theorem plan_ca (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j, 2) k.val = ((C.plan.face ⟨j, k⟩).ac, false) := by
  exact congrArg (fun a : Face V φ => (a.ac, false)) (C.atCopy_eq j k)

@[simp] theorem plan_face_image (j : C.J) (k : Fin (C.plan.k j)) :
    C.image (C.plan.face ⟨j, k⟩) = j := C.faces_image j k

end WhiteheadDirect.Nerve.Coloring
