/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185Collar.Translates

/-! Exact ternary words: negative observations are zero, not wildcards.
Every slice is backed by its true adjacent vertices. -/

@[expose] public section

noncomputable section
open C185Square MeasureTheory Set
namespace C185Scan

/-- A word of fixed edge length over the three observed codes. -/
abbrev Cell := C185Fine.Cell

/-- Embed the vertices of a length-`L` segment starting at `d` into the path. -/
def vSlice {n L : ℕ} (d : ℕ) (h : d + L ≤ n) : Fin (L+1) ↪ Fin (n+1) :=
  ⟨fun j => ⟨d+j.val,by have := j.isLt; omega⟩,
   fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩

/-- Translate an edge index in a length-`L` segment by the start offset `d`. -/
def eSlice {n L : ℕ} (d : ℕ) (h : d + L ≤ n) (j : Fin L) : Fin n :=
  ⟨d+j.val,by have := j.isLt; omega⟩

/-- Read a consecutive subword of length `L` from start `d`. -/
def slice {n L : ℕ} (d : ℕ) (h : d + L ≤ n) (w : Cell n) : Cell L :=
  fun j => w (eSlice d h j)

/-- Place a word at offset `d` in a length-`n` cell, blank elsewhere. -/
def padAt {n L : ℕ} (d : ℕ) (u : Cell L) : Cell n :=
  fun j =>
    if hc : d ≤ j.val ∧ j.val < d+L then
      u ⟨j.val-d, C185Ternary.padBound d L j hc⟩
    else
      C185Ternary.blank

/-- Add `a` blank letters to the left and `b` to the right of the word. -/
def pad {L : ℕ} (a b : ℕ) (u : Cell L) : Cell (a+L+b) := padAt a u

theorem code_slice {n L : ℕ} (d : ℕ) (h : d + L ≤ n) (s : ℝ) (x : Fin (n + 1) → ℝ) :
    slice d h (cell n s x) = cell L s (x ∘ vSlice d h) := by
  funext j
  rfl

theorem padAt_outside {n L : ℕ} {d : ℕ} (u : Cell L) (j : Fin n)
    (hj : j.val < d ∨ d + L ≤ j.val) : padAt d u j = 0 := by
  unfold padAt
  split
  · rename_i g
    omega
  · rfl

theorem padAt_inside {n L : ℕ} {d : ℕ} (u : Cell L) (j : Fin n)
    (h₁ : d ≤ j.val) (h₂ : j.val < d + L) :
    padAt d u j = u ⟨j.val-d,by omega⟩ := by
  unfold padAt
  rw [dite_eq_left ⟨h₁,h₂⟩]

theorem slice_padAt {n L K : ℕ} (a d : ℕ) (h : a + K ≤ n) (ha : a ≤ d) (u : Cell L) :
    slice a h (padAt d u) = padAt (d-a) u := by
  funext j
  have hh : (d ≤ a+j.val ∧ a+j.val < d+L) ↔ (d-a ≤ j.val ∧ j.val < d-a+L) := by omega
  by_cases hj : d-a ≤ j.val ∧ j.val < d-a+L
  · have hi := hh.mpr hj
    unfold slice
    rw [padAt_inside _ _ hi.1 hi.2, padAt_inside _ _ hj.1 hj.2]
    congr 1
    apply Fin.ext
    change a+j.val-d = j.val-(d-a)
    omega
  · unfold slice
    rw [padAt_outside, padAt_outside]
    · omega
    · change a+j.val<d ∨ d+L≤a+j.val
      omega

theorem slice_mass {n L : ℕ} (a : ℕ) (h : a + L ≤ n) (u : Cell L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    (oneBlock n μ).real {x | slice a h (cell n s x) = u} = cellMass L μ s u := by
  have e : {x | slice a h (cell n s x) = u} =
      (fun (x : Fin (n+1) → ℝ) => x ∘ vSlice a h) ⁻¹' ((cell L s) ⁻¹' {u}) := by
    ext x; simp [code_slice]
  rw [e]
  change (oneBlock n μ).real ((fun x j => x (vSlice a h j)) ⁻¹' ((cell L s) ⁻¹' {u})) = _
  rw [(sampled_pi μ (vSlice a h) (vSlice a h).injective).measureReal_preimage
    ((measurable_cell _ _ (measurableSet_singleton _)).nullMeasurableSet)]
  rfl

/-- The probability of the word with specified blank collars on both sides. -/
def collaredMass {L : ℕ} (u : Cell L) (a b : ℕ) (μ : Measure ℝ) (s : ℝ) : ℝ :=
  cellMass (a+L+b) μ s (pad a b u)

/-- In the original comparison, adding any fixed observed zero padding can
only reduce cylinder probability. -/
theorem collared_antitone {L : ℕ} (u : Cell L) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    collaredMass u A B μ s ≤ collaredMass u a b μ s := by
  let n := A+L+B
  let k := a+L+b
  let h : A-a+k ≤ n := by dsimp [n,k]; omega
  have hh := slice_mass (A-a) h (pad a b u) μ s
  change (oneBlock n μ).real ((cell n s) ⁻¹' {pad A B u}) ≤ collaredMass u a b μ s
  rw [collaredMass, ← hh]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro x hx
  have hx' : cell n s x = pad A B u := hx
  change slice (A-a) h (cell n s x) = pad a b u
  rw [hx', show pad A B u = padAt A u from rfl, slice_padAt _ _ _ (Nat.sub_le ..)]
  congr 1
  omega

end C185Scan
