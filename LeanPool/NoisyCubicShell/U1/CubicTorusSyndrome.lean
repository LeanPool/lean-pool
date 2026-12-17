/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundHaarLaw

/-! # Cubic Torus Syndrome -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- An assignment of binary spins to the sites of the period-`N` torus. -/
abbrev TorusSpin (N : ℕ) :=
  TorusSite N → F₂
/-- A pair of binary fields on the torus, one for each violation type. -/
abbrev TorusCheckPair (N : ℕ) :=
  TorusSpin N × TorusSpin N

/-- The exact two violation fields of the original Hamiltonian, on the real finite torus. -/
def torusSyndrome (N : ℕ) : TorusSpin N →ₗ[F₂] TorusCheckPair N
    where
  toFun
    q :=
    ((fun t => q t + q (t + torusProject N (1, 0, 0)) + q (t + torusProject N (0, 1, 0))),
      (fun t => q t + q (t + torusProject N (1, 1, 0)) + q (t + torusProject N (0, 0, 1))))
  map_add' a
    b := by
    apply Prod.ext <;> funext t <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      ring
  map_smul' c
    a := by
    apply Prod.ext <;> funext t
    · change
        c * a t + c * a (t + torusProject N (1, 0, 0)) +
            c * a (t + torusProject N (0, 1, 0)) =
          c * (a t + a (t + torusProject N (1, 0, 0)) + a (t + torusProject N (0, 1, 0)))
      ring
    · change
        c * a t + c * a (t + torusProject N (1, 1, 0)) +
            c * a (t + torusProject N (0, 0, 1)) =
          c * (a t + a (t + torusProject N (1, 1, 0)) + a (t + torusProject N (0, 0, 1)))
      ring

theorem torusSyndrome_zero_iff (N : ℕ) (q : TorusSpin N) :
    torusSyndrome N q = 0 ↔ torusGroundChecks N q :=
  by
  constructor
  · intro h p
    exact
      ⟨congrArg (fun c : TorusCheckPair N => c.1 p) h,
        congrArg (fun c : TorusCheckPair N => c.2 p) h⟩
  · intro h
    apply Prod.ext <;> funext p
    · exact (h p).1
    · exact (h p).2

theorem torusGroundSpace_eq_ker (N : ℕ) :
    torusGroundSpace N = LinearMap.ker (torusSyndrome N) :=
  by
  ext x
  exact (torusSyndrome_zero_iff N x).symm

/-- The number of violated checks, counting the two original check types separately. -/
def torusSyndromeMass (N : ℕ) [NeZero N] (s : TorusCheckPair N) : ℕ :=
  (univ.filter (fun t => s.1 t = 1)).card + (univ.filter (fun t => s.2 t = 1)).card

/-- The Boltzmann weight with its common no-violation factor already removed. -/
def torusSpinWeight (N : ℕ) [NeZero N] (u : ℝ) (q : TorusSpin N) : ℝ :=
  u ^ torusSyndromeMass N (torusSyndrome N q)

/-- A section of the actually realizable syndrome range. It is not assumed local. -/
def chosenSyndromeFilling {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F₂ A]
    [Module F₂ B] (f : A →ₗ[F₂] B) (s : ↥(LinearMap.range f)) : A :=
  (LinearMap.mem_range.mp s.property).choose

theorem chosenSyndromeFilling_exact {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module F₂ A] [Module F₂ B] (f : A →ₗ[F₂] B) (s : ↥(LinearMap.range f)) :
    f (chosenSyndromeFilling f s) = s.val :=
  (LinearMap.mem_range.mp s.property).choose_spec

/-- Exact disintegration of all spins by realizable syndrome and independent
ground offset. Choosing a section does not assert any geometry of the filling. -/
def syndromeKernelEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F₂ A]
    [Module F₂ B] (f : A →ₗ[F₂] B) : A ≃ ↥(LinearMap.range f) × ↥(LinearMap.ker f)
    where
  toFun
    a :=
    let s : ↥(LinearMap.range f) := f.rangeRestrict a
    (s,
      ⟨a - chosenSyndromeFilling f s,
        by
        rw [LinearMap.mem_ker, map_sub, chosenSyndromeFilling_exact]
        exact sub_self (f a)⟩)
  invFun sg := sg.2.val + chosenSyndromeFilling f sg.1
  left_inv a := sub_add_cancel _ _
  right_inv
    sg := by
    rcases sg with ⟨s, z⟩
    have hs : f.rangeRestrict (z.val + chosenSyndromeFilling f s) = s :=
      by
      apply Subtype.ext
      change f (z.val + chosenSyndromeFilling f s) = s.val
      rw [map_add, LinearMap.mem_ker.mp z.property, chosenSyndromeFilling_exact, zero_add]
    apply Prod.ext
    · exact hs
    · apply Subtype.ext
      change
        (z.val + chosenSyndromeFilling f s) -
            chosenSyndromeFilling f (f.rangeRestrict (z.val + chosenSyndromeFilling f s)) =
          z.val
      rw [hs, add_sub_cancel_right]

/-- This finite factorization holds for any weight depending only on the syndrome.
It includes restrictions excluding large contour components, since those are
events in the syndrome alone. -/
theorem syndrome_weight_factor {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F₂ A]
    [Module F₂ B] [Fintype A] (f : A →ₗ[F₂] B) (w : B → ℝ) :
    (∑ a : A, w (f a)) =
      (∑ s : ↥(LinearMap.range f), w s.val) * (Fintype.card ↥(LinearMap.ker f) : ℝ) :=
  by
  classical
    calc
    _ = ∑ sz : ↥(LinearMap.range f) × ↥(LinearMap.ker f), w sz.1.val :=
      Fintype.sum_equiv (syndromeKernelEquiv f) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [sum_const, nsmul_eq_mul, ← sum_mul, mul_comm]

/-- The normalized Boltzmann law in syndrome/ground coordinates has the uniform
ground factor exactly, not just after taking the thermodynamic limit. -/
theorem syndrome_weight_normalized {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module F₂ A] [Module F₂ B] [Fintype A] (f : A →ₗ[F₂] B) (w : B → ℝ) (a : A) :
    w (f a) / (∑ a' : A, w (f a')) =
      (w ((syndromeKernelEquiv f a).1.val) / (∑ s : ↥(LinearMap.range f), w s.val)) *
        (1 / (Fintype.card ↥(LinearMap.ker f) : ℝ)) :=
  by
  rw [syndrome_weight_factor]
  change
    _ =
      w (f a) / (∑ s : ↥(LinearMap.range f), w s.val) *
        (1 / (Fintype.card ↥(LinearMap.ker f) : ℝ))
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv, one_mul]

end
end U1.Chi
