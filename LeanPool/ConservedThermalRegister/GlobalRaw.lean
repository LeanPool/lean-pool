/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalLabels

/-! # Disjoint signed generator rows on the raw unbounded rotor register -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset
open scoped ENNReal
private theorem app_add {a b : ℕ} (x y : Fin a → ℤ) (v w : Fin b → ℤ) :
    Fin.append (x + y) (v + w) = Fin.append x v + Fin.append y w := by
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i
private theorem app_sub {a b : ℕ} (x y : Fin a → ℤ) (v w : Fin b → ℤ) :
    Fin.append (x - y) (v - w) = Fin.append x v - Fin.append y w := by
  funext i
  exact Fin.addCases (fun j => by simp) (fun j => by simp) i
/-- A positive nested update is precisely spatial addition of the chosen original column;
a negative update is its actual inverse in the integer array. -/
theorem flatten_move (ns : List ℕ) (i : Label ns) (x : PatchState ns) :
    flatten ns (move ns i true x) = flatten ns x + col ns i ∧
      flatten ns (move ns i false x) = flatten ns x - col ns i :=
  by
  induction ns with
  | nil => exact Fin.elim0 i
  | cons n ns ih =>
    obtain ⟨v, t⟩ := x
    rcases i with j | j
    · constructor
      · change
          Fin.append (v + matrix n j) (flatten ns t) =
            Fin.append v (flatten ns t) + Fin.append (matrix n j) (0 : Fin (lengthSum ns) → ℤ)
        simpa using app_add v (matrix n j) (flatten ns t) 0
      · change
          Fin.append (v - matrix n j) (flatten ns t) =
            Fin.append v (flatten ns t) - Fin.append (matrix n j) (0 : Fin (lengthSum ns) → ℤ)
        simpa using app_sub v (matrix n j) (flatten ns t) 0
    · constructor
      · change
          Fin.append v (flatten ns (move ns j true t)) =
            Fin.append v (flatten ns t) + Fin.append (0 : Fin (n + 3) → ℤ) (col ns j)
        rw [(ih j t).1]; simpa using app_add v 0 (flatten ns t) (col ns j)
      · change
          Fin.append v (flatten ns (move ns j false t)) =
            Fin.append v (flatten ns t) - Fin.append (0 : Fin (n + 3) → ℤ) (col ns j)
        rw [(ih j t).2]; simpa using app_sub v 0 (flatten ns t) (col ns j)

/-- The two native orientations at a global raw input x. The lower Gibbs mass appears, rather
than an assumed quadratic surrogate or a supplied contraction hypothesis. -/
def signed {X : Type*} [AddCommGroup X] (w : X → ℝ≥0∞) (f : X → ℝ) (x v : X) :=
  edge w f x (x + v) + edge w f x (x - v)

/-- The true integrated raw form over all within-patch signed columns equals the previously
certified array form on the same original, untruncated coordinates. -/
theorem actual_form (ns : List ℕ) (u T : ℝ) (f : (Fin (lengthSum ns) → ℤ) → ℝ) :
    (∑' x, ∑ i : Label ns, signed (gibbsProduct u T) f x (col ns i)) =
      arrayForms u T ns (fun x => f (flatten ns x)) :=
  by
  rw [← integrated_density, ← (flatten ns).tsum_eq]
  apply tsum_congr; intro x
  apply sum_congr rfl; intro i _
  unfold signed
  rw [← (flatten_move ns i x).1, ← (flatten_move ns i x).2]
  simp [edge, edgeMass, grad, flatten_mass]
end C200.Physical.Patch.Array
