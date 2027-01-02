/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Half
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Weave.Interchange
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Wall.Domain

/-!
# Combining two kinds: data
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet Sheet.Arr Kinds Half

/-- A one-kind half system for kind `false` together with a padded system marked on the axes of kind
`true`. -/
structure Mix (T : Tower) (C : Sheet) [C.Tensor] [C.Length] [C.Linear KB]
    (k : Kinds) (pool : Set ℕ) where
  /-- The half system of standard tensor walls on the axes of kind `false`. -/
  L : Half C k pool false
  /-- The padded system, marked on the axes of kind `true`. -/
  P : Padded T C
  marked : P.IsMarked (side k true pool)

namespace Mix

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
  {k : Kinds} {pool : Set ℕ} (M : Mix T C k pool)
  {s t u : Finset ℕ} {A B H : HMat ℕ} {p q : Wall ℤ} {x y : T.A}

/-- The half system of kind `true` underlying the marked padded system. -/
def R : Half C k pool true := ⟨M.P.toTensorWalls, M.marked.std⟩

/-- The marking of the padded system restricted to the kind-`true` parts of the axes and widths. -/
def m (s : Finset ℕ) : MarkMap T C :=
  fun H A x ↦ M.P.mark (M.R.pt s) H (M.R.pr A) x

/-- The tensor product of the objects of the two halves. -/
def X (s A) := M.L.X s A * M.R.X s A

/-- The tensor product of the wall arrows of the two halves. -/
def d (s p A) := M.L.d s p A * M.R.d s p A

/-- The marking acting by identity on the first half and by `M.m` on the second. -/
def mark (s : Finset ℕ) : MarkMap T C :=
  fun H A x ↦ (M.L.X s A).id * M.m s H A x

/-- The multiplications of the two halves combined through the interchange of the middle tensor
factors. -/
def mul (s t A B) :=
  M.L.mul s t A B * M.R.mul s t A B ⊚
    (M.L.X s A).interchange (M.R.X s A) (M.L.X t B) (M.R.X t B)

/-- The two-kind padded system assembled from the combined objects, walls, markings and
multiplication. -/
def W : Padded T C where
  wall s := ⟨M.X s, M.d s⟩
  mark := M.mark
  mul := M.mul

theorem prL (h : k.Allows s H) : M.L.pr (A+H) = M.L.pr A := by
  have z : M.L.pr H = 0 := h.onSet_false
  rw [M.L.add, z, add_zero]

theorem XL (h : k.Allows s H) : M.L.X s (A+H) = M.L.X s A := by
  unfold Half.X; rw [M.prL h]

theorem dL (h : k.Allows s H) : M.L.d s p (A+H) = M.L.d s p A := by
  unfold Half.d Half.X; rw [M.prL h]

theorem mulL (h : k.Allows s H) : M.L.mul s t (A+H) B = M.L.mul s t A B := by
  unfold Half.mul; rw [M.prL h]

theorem prR (h : k.Allows s H) : M.R.pr (A+H) = M.R.pr A + H := by
  rw [M.R.add]; exact congrArg _ h.onSet_true

theorem m_on (hs : ↑s ⊆ pool) (a : (D k s).Valid A) (h : k.Allows s H) (hx : x ∈ T.H H) :
    M.m s H A x :ₒ M.R.X s A ⟶ M.R.X s (A+H) := by
  unfold Half.X; rw [M.prR h]
  exact (M.marked.markLaws (M.R.sub hs)).on (M.R.valid a) h.part.axes hx

theorem m_laws (hs : ↑s ⊆ pool) :
    (M.R.W.wall s).MarkLaws (D k s) (k.Allows s) (M.m s) where
  on a h x := M.m_on hs a h x
  one a := (M.marked.markLaws (M.R.sub hs)).one (M.R.valid a)
  add a h x y := (M.marked.markLaws (M.R.sub hs)).add (M.R.valid a) h.part.axes x y
  mul a h j x y := by
    unfold m; rw [M.prR h]
    exact (M.marked.markLaws (M.R.sub hs)).mul (M.R.valid a) h.part.axes j.part.axes x y
  comm a h x hp := by
    dsimp only [Half.W]
    unfold m Half.d Half.X
    rw [M.prR h]
    split
    · rw [M.R.pos hp ‹_›]
      exact (M.marked.markLaws (M.R.sub hs)).comm (M.R.valid a) h.part.axes x (M.R.step hp ‹_›)
    · have z := (M.marked.markLaws (M.R.sub hs)).on (M.R.valid a) h.part.axes x
      rw [M.R.neg hp ‹_›, comp_id, id_comp]
      · exact z.tgt
      · exact z.src

theorem m_linear (hs : ↑s ⊆ pool) :
    (M.R.W.wall s).MarkLinear (D k s) (M.m s) :=
  fun _ a x ↦ M.marked.linear (M.R.sub hs) (M.R.valid a) x

theorem m_cover (hs : ↑s ⊆ pool) :
    (M.R.W.wall s).MarkCover (D k s) (k.Allows s) (M.m s) := by
  intro A H x y a h st p ne
  dsimp only [Half.W, m, Half.X]
  simp only [M.prR h]
  exact M.marked.markCover (M.R.sub hs) (M.R.valid a) h.part.axes st p ne

theorem m_compat (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t)
    (a : (D k s).Valid A) (b : (D k t).Valid B) (h : k.Allows s H) (hx : x ∈ T.H H) :
    M.R.mul s t (A+H) B ⊚ M.m s H A x * (M.R.X t B).id =
      M.m (s∪t) H (A+B) x ⊚ M.R.mul s t A B := by
  unfold Half.mul m; rw [M.prR h, M.R.un, M.R.add]
  exact M.marked.compat (M.R.sub hs) (M.R.sub ht) (M.R.dj st) (M.R.valid a) (M.R.valid b)
    h.part.axes hx

end Mix
end OAI.NumberTheory.BSD.RADCOM.C05
