/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KernelPatch

/-! # Actual array move labels and their full Gibbs-weighted edge energy -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset
open scoped ENNReal
/-- Disjoint label of an actual generator on one contiguous patch. -/
def Label : List ℕ → Type
  | [] => Fin 0
  | n :: ns => Column n ⊕ Label ns
/-- Finite proposal alphabet with no coordinate cutoffs. -/
instance labelFin : (ns : List ℕ) → Fintype (Label ns)
  | [] => inferInstanceAs (Fintype (Fin 0))
  | n :: ns =>
    letI := labelFin ns;
    inferInstanceAs (Fintype (Column n ⊕ Label ns))
/-- A physical increment, embedded with zeros off its native contiguous patch. -/
def col : (ns : List ℕ) → Label ns → Fin (lengthSum ns) → ℤ
  | [], i => Fin.elim0 i
  | n :: _ns, Sum.inl c => Fin.append (matrix n c) 0
  | _n :: ns, Sum.inr i => Fin.append 0 (col ns i)
/-- Move the indicated patch by its native vector in the chosen orientation. -/
def move : (ns : List ℕ) → Label ns → Bool → PatchState ns → PatchState ns
  | [], i, _, _ => Fin.elim0 i
  | n :: _, Sum.inl c, true, (x, a) => (x + matrix n c, a)
  | n :: _, Sum.inl c, false, (x, a) => (x - matrix n c, a)
  | _ :: ns, Sum.inr i, b, (x, a) => (x, move ns i b a)
/-- Sum of two genuine directed energies at every labeled update. -/
def density (ns : List ℕ) (w : PatchState ns → ℝ≥0∞) (f : PatchState ns → ℝ)
    (x : PatchState ns) :=
  ∑ i : Label ns, (edge w f x (move ns i true x) + edge w f x (move ns i false x))
private theorem cons_density (n : ℕ) (ns : List ℕ) (u T : ℝ) (f : PatchState (n :: ns) → ℝ)
    (x : Fin (n + 3) → ℤ) (a : PatchState ns) :
    density (n :: ns) (arrayMass u T _) f (x, a) =
      arrayMass u T ns a * sparseDensity n (gibbsProduct u T) (fun z => f (z, a)) x +
        gibbsProduct u T x * density ns (arrayMass u T ns) (fun v => f (x, v)) a :=
  by
  unfold density
  rw [show (∑ i : Label (n :: ns), _) = _ from
      Fintype.sum_sum_type
        (fun i : Column n ⊕ Label ns =>
          edge (arrayMass u T (n :: ns)) f (x, a) (move (n :: ns) i true (x, a)) +
            edge (arrayMass u T (n :: ns)) f (x, a) (move (n :: ns) i false (x, a)))]
  congr 1
  · unfold sparseDensity; rw [mul_sum]
    apply sum_congr rfl; intro c _
    simp only [move, arrayMass, edge, edgeMass, grad, min_mul_mul_right, mul_add]
    ac_rfl
  · rw [mul_sum]; apply sum_congr rfl; intro i _
    simp only [move, arrayMass, edge, edgeMass, grad, min_mul_mul_left, mul_add, mul_assoc]
/-- Globally integrated native label energy is exactly, not just bounded by, the
recursive sum of within-patch physical Metropolis forms. -/
theorem integrated_density (ns : List ℕ) (u T : ℝ) (f : PatchState ns → ℝ) :
    (∑' x, density ns (arrayMass u T ns) f x) = arrayForms u T ns f := by
  induction ns with
  | nil => simp [density, Label, arrayForms]
  | cons n ns
    ih =>
    change (∑' z : (Fin (n + 3) → ℤ) × PatchState ns, density (n :: ns) _ f z) = _
    rw [show (∑' z : (Fin (n + 3) → ℤ) × PatchState ns, _) = _ from
        tsum_prod' (f := fun z : (Fin (n + 3) → ℤ) × PatchState ns =>
          density (n :: ns) (arrayMass u T _) f z)]
    simp only [cons_density, tsum_add, ENNReal.tsum_mul_left]
    simp_rw [ih]
    rw [arrayForms, add_comm]
    congr 1
    rw [tsum_comm]; unfold eavg; apply tsum_congr; intro a; rw [ENNReal.tsum_mul_left]
end C200.Physical.Patch.Array
