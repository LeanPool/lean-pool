/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkMetric
public import Mathlib.Data.ZMod.Basic

/-! A parity calculation on a subdivided cube. Faces are indexed by
their free coordinates and lower corners. -/

@[expose] public noncomputable section
namespace BGT.Cube
open Finset

/-- The natural-number lattice indexed by the cube's coordinate set. -/
abbrev Grid (ι : Type) := ι → ℕ
/-- A cochain taking coefficients in `ZMod 2), indexed by a face direction and its base point. -/
abbrev Form (ι : Type) := Finset ι → Grid ι → ZMod 2

variable {ι : Type} [DecidableEq ι] {i j : ι} {J : Finset ι}
    {x y : Grid ι} {n : ℕ}

/-- The lattice displacement by `n` in coordinate `i`. -/
def shift (i : ι) (n : ℕ) : Grid ι := Pi.single i n

@[simp] theorem shift_same (i : ι) (n : ℕ) : shift i n i = n := by simp [shift]

theorem shift_diff (h : j ≠ i) (n : ℕ) : shift i n j = 0 := by simp [shift, h]

@[simp] theorem shift_zero (i : ι) : shift i 0 = 0 := by simp [shift]

theorem shift_succ (i : ι) (n : ℕ) : shift i (n + 1) = shift i n + shift i 1 :=
  by unfold shift; rw [Pi.single_add]

/-- The cubical coboundary formed by summing the two faces in each active coordinate. -/
def d (A : Form ι) : Form ι :=
  fun J x => ∑ i ∈ J, (A (J.erase i) x + A (J.erase i) (x + shift i 1))

theorem cancel : ∀ a : ZMod 2, a + a = 0 := by decide

theorem closed (A : Form ι) : d (d A) = 0 := by
  funext J x
  let f (i j : ι) :=
    let I := (J.erase i).erase j
    A I x + A I (x + shift j 1) + (A I (x + shift i 1) + A I (x + shift i 1 + shift j 1))
  have sym (i j : ι) : f i j = f j i := by
    dsimp only [f]
    rw [erase_right_comm, add_right_comm x (shift i 1)]
    abel
  change d (d A) J x = 0
  have e : d (d A) J x = ∑ i ∈ J, ∑ j ∈ J.erase i, f i j := by
    unfold d
    simp only [← sum_add_distrib]
    rfl
  rw [e, sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    change f p.1 p.2 + f p.2 p.1 = 0
    rw [sym, cancel]
  · intro p hp _ eq
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst eq)
  · intro p hp
    obtain ⟨h, g⟩ := mem_sigma.mp hp
    obtain ⟨a, b⟩ := mem_erase.mp g
    exact mem_sigma.mpr ⟨b, mem_erase.mpr ⟨a.symm, h⟩⟩
  · intro p _
    rfl

theorem telescope (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ i ∈ range n, (f i + f (i + 1)) = f 0 + f n := by
  induction n with
  | zero => simp [cancel]
  | succ n ih =>
    rw [sum_range_succ, ih, add_assoc, ← add_assoc (f n), cancel, zero_add]

variable [Fintype ι]

/-- The displacements of an `n`-subdivided face, with zero displacement in inactive coordinates. -/
def offsets (J : Finset ι) (n : ℕ) : Finset (Grid ι) :=
  Fintype.piFinset (fun i => if i ∈ J then range n else {0})

theorem offset_mem : x ∈ offsets J n ↔ ∀ i, if i ∈ J then x i < n else x i = 0 := by
  rw [offsets, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  split_ifs <;> simp

@[simp] theorem offsets_empty (n : ℕ) : offsets (∅ : Finset ι) n = {0} := by
  ext x
  simp [offset_mem, funext_iff]

theorem face_zero (h : x ∈ offsets (J.erase i) n) : x i = 0 := by
  simpa using offset_mem.mp h i

theorem offset_split (hi : i ∈ J) (f : Grid ι → ZMod 2) :
    ∑ x ∈ offsets J n, f x =
      ∑ y ∈ offsets (J.erase i) n, ∑ r ∈ range n, f (y + shift i r) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => p.1 + shift i p.2)
  · rintro ⟨y, r⟩ hp
    obtain ⟨hy, hr⟩ := mem_product.mp hp
    apply offset_mem.mpr
    intro j
    by_cases h : j = i
    · subst j
      rw [ite_eq_left hi, Pi.add_apply, shift_same, face_zero hy, zero_add]
      exact mem_range.mp hr
    simpa [shift_diff h, mem_erase, h] using offset_mem.mp hy j
  · rintro ⟨y, r⟩ hp ⟨z, s⟩ hq eq
    have e := congrFun eq i
    change y i + shift i r i = z i + shift i s i at e
    rw [shift_same, shift_same, show y i = 0 from face_zero (mem_product.mp hp).1,
      show z i = 0 from face_zero (mem_product.mp hq).1, zero_add, zero_add] at e
    dsimp only at eq
    subst s
    exact Prod.ext (add_right_cancel eq) rfl
  · intro y hy
    let x := fun j => if j = i then 0 else y j
    have hx : x ∈ offsets (J.erase i) n := by
      apply offset_mem.mpr
      intro j
      by_cases h : j = i
      · simp [x, h]
      simpa [mem_erase, h, x] using offset_mem.mp hy j
    have a : y i ∈ range n := by simpa [hi] using offset_mem.mp hy i
    refine ⟨⟨x, y i⟩, mem_product.mpr ⟨hx, a⟩,?_⟩
    funext j
    by_cases h : j = i
    · simp [h, x]
    simp [x, h, shift_diff h]
  · intros; rfl

/-- The sum of the cochain over the translated unit faces of a subdivided face. -/
def total (n : ℕ) (A : Form ι) : Form ι := fun J x => ∑ y ∈ offsets J n, A J (x + y)

theorem stokes (n : ℕ) (A : Form ι) (J : Finset ι) (x : Grid ι) :
    total n (d A) J x =
    ∑ i ∈ J, (total n A (J.erase i) x + total n A (J.erase i) (x + shift i n)) := by
  unfold total d
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [offset_split hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have e := telescope (fun r => A (J.erase i) (x + y + shift i r)) n
  rw [shift_zero, add_zero, add_right_comm x y (shift i n)] at e
  apply Eq.trans _ e
  apply sum_congr rfl
  intro r _
  rw [shift_succ i r]
  simp only [add_assoc]

end BGT.Cube
