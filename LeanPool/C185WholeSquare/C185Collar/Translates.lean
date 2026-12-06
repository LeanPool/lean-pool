/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185Collar.Stencil
public import LeanPool.C185WholeSquare.C185Square.Sampling

/-!
# Antidiagonal translates

Embed antidiagonal segments in the square and identify their sampled laws.
-/

@[expose] public section

noncomputable section
open C185Square MeasureTheory
namespace C185Collar

/-- Every bottom/right-indexed antidiagonal segment wholly in the observed square. -/
abbrev Start (N m : ℕ) := Fin (N+1-m) × Fin (N+1-m)

/-- Embed the sites of the antidiagonal segment starting at the given offset. -/
def walk (N m : ℕ) (a : Start N m) : Fin (m+1) ↪ Site N :=
  ⟨fun j => (⟨a.1.val+j.val,by have := j.isLt; have := a.1.isLt; omega⟩,
            ⟨a.2.val+(m-j.val),by have := a.2.isLt; omega⟩),
   by
    intro i j h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun p : Site N => p.1.val) h)⟩

/-- The square edge at a specified step along the antidiagonal segment. -/
def edge (N m : ℕ) (a : Start N m) (j : Fin m) : Edge N :=
  (⟨a.1.val+j.val, C185Ternary.readXBound N m a j⟩,
   ⟨a.2.val+(m-(j.val+1)), C185Ternary.readYBound N m a j⟩)

/-- Read the edge letters of the specified antidiagonal segment from a square field. -/
def read (N m : ℕ) (w : Edge N → Fin 3) (a : Start N m) : C185Fine.Cell m :=
  fun j => w (edge N m a j)

theorem read_eq_cell (N m : ℕ) (a : Start N m) (s : ℝ) (x : Site N → ℝ) :
    read N m (squareField N s x) a = cell m s (x ∘ walk N m a) := by
  funext j; unfold read squareField cell; congr 2
  apply Prod.ext <;> apply Fin.ext
  · rfl
  · change a.2.val + (m-(j.val+1))+1 = a.2.val + (m-j.val)
    have := j.isLt; omega

theorem translate_preserves (N m : ℕ) (a : Start N m) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : Site N → ℝ) => x ∘ walk N m a) (grid N μ) (oneBlock m μ) :=
  sampled_pi μ _ (walk N m a).injective

theorem starts_card (N m : ℕ) : Fintype.card (Start N m) = (N+1-m)^2 := by
  simp [Start,pow_two]

end C185Collar
