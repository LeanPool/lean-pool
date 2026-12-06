/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113EvenWindow
public import LeanPool.FiniteStrictKMSLocality.C113SpinSupport
public import LeanPool.FiniteStrictKMSLocality.C113JacobiConsequences
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Forbidden exterior minors for even local spin operators. -/

@[expose] public section

open Matrix Module Set
open scoped BigOperators Matrix

namespace C113

/-- Integer labels of a tuple of Majorana coordinates. -/
def majoranaTupleSet {d N : ℕ} (r : Fin d → Fin N) : Finset ℕ :=
  Finset.univ.image fun i => (r i).val

@[simp] theorem mem_majoranaTupleSet {d N : ℕ} (r : Fin d → Fin N) (x : ℕ) :
    x ∈ majoranaTupleSet r ↔ ∃ i, (r i).val = x := by
  simp [majoranaTupleSet]

/-- Consecutive Majorana coordinates starting at physical spin site `a`. -/
def majoranaBlock {N : ℕ} (a length : ℕ) (h : 2 * a + length ≤ N) : Fin length ↪o Fin N :=
  .ofStrictMono (fun i => ⟨2 * a + i.val, by omega⟩) (by
    intro i j hij
    have hlt : i.val < j.val := hij
    change 2 * a + i.val < 2 * a + j.val
    omega)

@[simp] theorem majoranaBlock_val {N a length : ℕ} (h : 2 * a + length ≤ N) (i : Fin length) :
    (majoranaBlock a length h i).val = 2 * a + i.val := rfl

/-- The increasing column tuple of an exterior basis label. -/
abbrev minorColumns {q d : ℕ} (J : powersetCard (Fin q) d) : Fin d ↪o Fin q :=
  powersetCard.ofFinEmbEquiv.symm J

private noncomputable def coefficientForm {F : Type*} [Field F] {q d : ℕ}
    (x : powersetCard (Fin q) d → F) : (Fin q → F) [⋀^Fin d]→ₗ[F] F :=
  (∑ J, x J • exteriorPower.ιMultiDual F d (Pi.basisFun F (Fin q)) J).compAlternatingMap
    (exteriorPower.ιMulti F d)

private theorem coefficientForm_eval {F : Type*} [Field F] {q d : ℕ}
    (x : powersetCard (Fin q) d → F) (v : Fin d → Fin q → F) :
    coefficientForm x v = ∑ J, x J * (Matrix.of fun i j => v i (minorColumns J j)).det := by
  simp only [coefficientForm, LinearMap.compAlternatingMap_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, exteriorPower.ιMultiDual_apply_ιMulti, Basis.coord_apply,
    Pi.basisFun_repr]

private theorem coefficientForm_injective {F : Type*} [Field F] {q d : ℕ}
    (x : powersetCard (Fin q) d → F) (hx : coefficientForm x = 0) : x = 0 := by
  funext J
  let b := Pi.basisFun F (Fin q)
  have heval := congrArg (fun T : (Fin q → F) [⋀^Fin d]→ₗ[F] F => T (b ∘ minorColumns J)) hx
  change (∑ H, x H • exteriorPower.ιMultiDual F d b H) (exteriorPower.ιMulti_family F d b J) = 0
    at heval
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single J] at heval
  · simpa [exteriorPower.ιMultiDual_apply_diag] using heval
  · intro H _ hHJ
    rw [exteriorPower.ιMultiDual_apply_nondiag F d b H J hHJ, mul_zero]
  · simp

/-- The ordered tail pattern used by the even two-sided contraction has physical spin width
strictly greater than `k`, even after translating the whole window along the chain. -/
private theorem evenTail_is_forbidden {N b k p : ℕ} (hW : 2 * b + 4 * k ≤ N)
    (he : Even (p + 1)) (j : Fin k) (s : Fin (4 * k))
    (hs₀ : 2 * j.val ≤ s.val) (hs₁ : s.val < 2 * j.val + 2)
    (r : Fin p → Fin (4 * k)) (hr : StrictMono r)
    (ht : ∀ i, 2 * (k + j.val) ≤ (r i).val) :
    let R : Fin (p + 1) → Fin N := majoranaBlock b (4 * k) hW ∘ Fin.cons s r
    StrictMono R ∧ ¬ JWFitsWidth (majoranaTupleSet R) k := by
  intro R
  have hsr (i : Fin p) : s < r i := by
    have hk := j.isLt
    change s.val < (r i).val
    have hi := ht i
    omega
  have hm : StrictMono R := (majoranaBlock b (4 * k) hW).strictMono.comp
    (Fin.strictMono_cons.mpr ⟨hsr, hr⟩)
  refine ⟨hm, ?_⟩
  let Q := majoranaTupleSet R
  have heQ : Even Q.card := by
    have hcard : Q.card = p + 1 := by
      exact (Finset.card_image_of_injective _ (Fin.val_injective.comp hm.injective)).trans (by simp)
    rwa [hcard]
  have hR₀ : (R 0).val = 2 * b + s.val := by simp [R]
  have hleft : 2 * (b + j.val) ∈ Q ∨ 2 * (b + j.val) + 1 ∈ Q := by
    have hs : s.val = 2 * j.val ∨ s.val = 2 * j.val + 1 := by omega
    rcases hs with hd | hd
    · left
      exact (mem_majoranaTupleSet R _).mpr ⟨0, by omega⟩
    · right
      exact (mem_majoranaTupleSet R _).mpr ⟨0, by omega⟩
  have hmin : ∀ u ∈ Q, 2 * (b + j.val) ≤ u := by
    intro u hu
    obtain ⟨i, rfl⟩ := (mem_majoranaTupleSet R u).mp hu
    have hle : (R 0).val ≤ (R i).val := hm.monotone (Fin.zero_le _)
    omega
  have hp : 0 < p := by
    by_contra! hp
    have hzero : p = 0 := by omega
    simp [hzero] at he
  let i : Fin p := ⟨0, hp⟩
  apply jw_even_window_forbidden heQ hleft hmin (r := (R i.succ).val)
    ((mem_majoranaTupleSet R _).mpr ⟨i.succ, rfl⟩)
  have hRi : (R i.succ).val = 2 * b + (r i).val := by simp [R]
  have hi := ht i
  omega

/-- All forbidden physical spin output coefficients determine the complete even-sector vector
on the `k`-site input interval. The chosen `2k`-site window may start at any permitted `b`. -/
theorem even_forbidden_minors_detect {F : Type*} [Field F] {N a b k p : ℕ}
    (hX : 2 * a + 2 * k ≤ N) (hW : 2 * b + 4 * k ≤ N) (he : Even (p + 1))
    (E : Matrix (Fin N) (Fin N) F)
    (hrows : ∀ {I J : Fin (2 * k) → Fin N}, StrictMono I → StrictMono J → (E.submatrix I J).det ≠ 0)
    (x : powersetCard (Fin (2 * k)) (p + 1) → F)
    (hx : ∀ R : Fin (p + 1) → Fin N, StrictMono R →
      ¬ JWFitsWidth (majoranaTupleSet R) k →
      ∑ J, x J * (E.submatrix R (majoranaBlock a (2 * k) hX ∘ minorColumns J)).det = 0) :
    x = 0 := by
  let C := majoranaBlock a (2 * k) hX
  let W := majoranaBlock b (4 * k) hW
  let w (i : Fin (4 * k)) (j : Fin (2 * k)) := E (W i) (C j)
  have hw (r : Fin (2 * k) ↪ Fin (4 * k)) : LinearIndependent F (w ∘ r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero
      (C113Jacobi.submatrix_det_ne_zero_of_ordered E hrows
        (W.injective.comp r.injective) C.injective)
  apply coefficientForm_injective
  apply even_window_eq_zero w (by simp) hw
  intro j s hs₀ hs₁ r hr ht
  let R : Fin (p + 1) → Fin N := W ∘ Fin.cons s r
  obtain ⟨hmono, hforbid⟩ := evenTail_is_forbidden hW he j s hs₀ hs₁ r hr ht
  rw [AlternatingMap.curryLeft_apply_apply, coefficientForm_eval]
  have hv : Matrix.vecCons (w s) (w ∘ r) = fun i j => E (R i) (C j) := by
    funext i j
    refine Fin.cases ?_ (fun u => ?_) i <;> simp [R, w]
  rw [hv]
  exact hx R hmono hforbid

end C113
