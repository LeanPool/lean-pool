/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.ArtinQuintic.WreathGroup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The 11-Variable $G = C_3 \wr C_3$-Invariant Mod-4 Anisotropic Quintic Form `H`

We construct the 11-variable degree-5 homogeneous polynomial `formH : MvPolynomial (Fin 11) ℤ`
as the $G$-symmetrization of a 69-term base polynomial `basePoly` (one weighted representative
per $G$-orbit of the 1,427-term certificate, weighted by $c_{\mathrm{orb}} \cdot
|\mathrm{Stab}|^{-1} \bmod 4 \in \{1, 2, 3\}$ since $|G| = 81$ is odd).

Modulo `4`, anisotropy of `formH` is proved purely inside Lean 4's kernel (no `native_decide`,
no `sorry`) via:
1. $G$-invariance `eval (x ∘ actFn g) formH = eval x formH`;
2. Orbit normalization of the mod-2 part of `x = u + 2v` into the 95 canonical descriptors
   `canonicalDescs95` from `ArtinQuintic.WreathGroup`;
3. The mod-4 Taylor expansion
   `eval (u + 2v) P ≡ eval u P + 2 * ∑ i, v i * eval u (pderiv i P) [ZMOD 4]`;
4. Factored pure-kernel `decide` verification on all 95 canonical descriptors showing that
   either `H(u) ≡ 1, 3 (mod 4)` (78 orbits) or `H(u) ≡ 2 (mod 4)` and `∇H(u) ≡ 0 (mod 2)`
   (17 orbits).
-/

@[expose] public section

namespace ArtinQuintic

open MvPolynomial

/-- One of the 69 $G$-orbit representatives of `formH`, given by weight `w ∈ {1, 2, 3}` and
5 variable indices `(i0, i1, i2, i3, i4)` (sorted descending for fast short-circuit evaluation). -/
structure OrbitTerm where
  /-- Coefficient of the monomial in the orbit sum. -/
  w : ℕ
  /-- Index of the first variable factor. -/
  i0 : Fin 11
  /-- Index of the second variable factor. -/
  i1 : Fin 11
  /-- Index of the third variable factor. -/
  i2 : Fin 11
  /-- Index of the fourth variable factor. -/
  i3 : Fin 11
  /-- Index of the fifth variable factor. -/
  i4 : Fin 11
  deriving DecidableEq

/-- The 69 weighted $G$-orbit representatives whose $G$-sum reproduces the exact 1,427-term
quintic form modulo `4`. -/
def orbits69 : List OrbitTerm := [
  ⟨1, 10, 10, 10, 10, 10⟩,
  ⟨1, 10, 10, 10, 10,  9⟩,
  ⟨1, 10, 10, 10,  9,  9⟩,
  ⟨1, 10,  9,  9,  9,  9⟩,
  ⟨1,  9,  9,  9,  9,  9⟩,
  ⟨1,  9,  9,  9,  9,  8⟩,
  ⟨1, 10,  9,  9,  8,  8⟩,
  ⟨1, 10,  9,  8,  8,  8⟩,
  ⟨1,  9,  9,  8,  8,  8⟩,
  ⟨2,  8,  8,  8,  8,  8⟩,
  ⟨1, 10, 10,  9,  8,  7⟩,
  ⟨1, 10,  9,  9,  8,  7⟩,
  ⟨1,  9,  9,  9,  8,  7⟩,
  ⟨1,  9,  9,  8,  8,  7⟩,
  ⟨1, 10,  9,  8,  7,  7⟩,
  ⟨1,  9,  8,  8,  7,  7⟩,
  ⟨1,  8,  8,  8,  7,  7⟩,
  ⟨1, 10,  8,  7,  7,  7⟩,
  ⟨3, 10, 10,  8,  7,  6⟩,
  ⟨2, 10,  9,  8,  7,  6⟩,
  ⟨3,  9,  9,  8,  7,  6⟩,
  ⟨2, 10,  8,  8,  7,  6⟩,
  ⟨1,  9,  8,  8,  7,  6⟩,
  ⟨1,  8,  8,  8,  7,  6⟩,
  ⟨1,  8,  8,  7,  7,  6⟩,
  ⟨3, 10, 10, 10,  8,  5⟩,
  ⟨3, 10, 10,  9,  8,  5⟩,
  ⟨3,  9,  9,  8,  8,  5⟩,
  ⟨3, 10,  8,  8,  8,  5⟩,
  ⟨3, 10, 10,  8,  7,  5⟩,
  ⟨3, 10,  9,  8,  7,  5⟩,
  ⟨3, 10,  8,  7,  7,  5⟩,
  ⟨3,  8,  7,  7,  7,  5⟩,
  ⟨3,  8,  8,  7,  6,  5⟩,
  ⟨3,  9,  9,  8,  5,  5⟩,
  ⟨3,  9,  8,  8,  5,  5⟩,
  ⟨3,  8,  8,  8,  5,  5⟩,
  ⟨3,  9,  8,  7,  5,  5⟩,
  ⟨3,  8,  8,  7,  5,  5⟩,
  ⟨3,  8,  7,  7,  5,  5⟩,
  ⟨3, 10,  8,  5,  5,  5⟩,
  ⟨3,  8,  7,  5,  5,  5⟩,
  ⟨3, 10, 10,  8,  5,  4⟩,
  ⟨2, 10,  9,  8,  5,  4⟩,
  ⟨3,  9,  9,  8,  5,  4⟩,
  ⟨3, 10,  8,  8,  5,  4⟩,
  ⟨3,  9,  8,  8,  5,  4⟩,
  ⟨2,  9,  8,  7,  5,  4⟩,
  ⟨3,  8,  8,  7,  5,  4⟩,
  ⟨2,  8,  7,  6,  5,  4⟩,
  ⟨3, 10,  8,  5,  5,  4⟩,
  ⟨3,  9,  8,  5,  5,  4⟩,
  ⟨3,  8,  8,  5,  5,  4⟩,
  ⟨3,  8,  7,  5,  5,  4⟩,
  ⟨3,  8,  5,  5,  5,  4⟩,
  ⟨2, 10,  8,  5,  4,  4⟩,
  ⟨3,  9,  8,  5,  4,  4⟩,
  ⟨3,  8,  8,  5,  4,  4⟩,
  ⟨2,  8,  7,  5,  4,  4⟩,
  ⟨3,  8,  5,  4,  4,  4⟩,
  ⟨1, 10,  8,  5,  4,  3⟩,
  ⟨2,  9,  8,  5,  4,  3⟩,
  ⟨1,  8,  8,  5,  4,  3⟩,
  ⟨1,  8,  7,  5,  4,  3⟩,
  ⟨1,  8,  5,  5,  4,  3⟩,
  ⟨2,  9,  8,  7,  5,  2⟩,
  ⟨1,  8,  8,  7,  5,  2⟩,
  ⟨3,  8,  7,  6,  5,  2⟩,
  ⟨3,  8,  7,  5,  4,  2⟩
]

/-- The degree-5 monomial associated with an `OrbitTerm`. -/
noncomputable def orbitTermPoly (t : OrbitTerm) : MvPolynomial (Fin 11) ℤ :=
  C (t.w : ℤ) * X t.i0 * X t.i1 * X t.i2 * X t.i3 * X t.i4

/-- The 69-term base polynomial before $G$-symmetrization. -/
noncomputable def basePoly : MvPolynomial (Fin 11) ℤ :=
  (orbits69.map orbitTermPoly).sum

/-- The 11-variable $G = C_3 \wr C_3$-invariant degree-5 homogeneous form `H`. -/
noncomputable def formH : MvPolynomial (Fin 11) ℤ :=
  ∑ g : GElement, rename (actFn g) basePoly

private theorem orbitTermPoly_isHomogeneous (t : OrbitTerm) :
    (orbitTermPoly t).IsHomogeneous 5 := by
  unfold orbitTermPoly
  have h0 : (C (t.w : ℤ) : MvPolynomial (Fin 11) ℤ).IsHomogeneous 0 := isHomogeneous_C _ _
  have h1 := h0.mul (isHomogeneous_X ℤ t.i0)
  have h2 := h1.mul (isHomogeneous_X ℤ t.i1)
  have h3 := h2.mul (isHomogeneous_X ℤ t.i2)
  have h4 := h3.mul (isHomogeneous_X ℤ t.i3)
  have h5 := h4.mul (isHomogeneous_X ℤ t.i4)
  simpa using h5

private theorem list_sum_isHomogeneous {n : ℕ} (L : List (MvPolynomial (Fin 11) ℤ))
    (hL : ∀ p ∈ L, p.IsHomogeneous n) : L.sum.IsHomogeneous n := by
  induction L with
  | nil => exact isHomogeneous_zero _ _ _
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (hL p (List.mem_cons_self ..)).add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

private theorem basePoly_isHomogeneous : basePoly.IsHomogeneous 5 := by
  unfold basePoly
  refine list_sum_isHomogeneous _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
  exact orbitTermPoly_isHomogeneous t

/-- `formH` is homogeneous of exact degree `5`. -/
theorem formH_isHomogeneous : formH.IsHomogeneous 5 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => basePoly_isHomogeneous.rename_isHomogeneous

/-- Evaluation of `formH` as the $G$-sum of evaluations of `basePoly`. -/
theorem eval_formH (x : Fin 11 → ℤ) :
    eval x formH = ∑ g : GElement, eval (x ∘ actFn g) basePoly := by
  simp only [formH, map_sum, eval_rename]

/-- **$G$-Invariance of `formH`**: permuting coordinates by `actFn g` preserves `eval x formH`. -/
theorem eval_formH_actFn (g : GElement) (x : Fin 11 → ℤ) :
    eval (x ∘ actFn g) formH = eval x formH := by
  rw [eval_formH, eval_formH]
  refine Fintype.sum_equiv (gmulLeftEquiv g) _ _ fun h => ?_
  congr 2
  funext i
  simp only [Function.comp_apply, gmulLeftEquiv, Equiv.coe_fn_mk, actFn_gmul]

/-- Partial derivatives of `formH` expressed via `pderiv` on `basePoly`. -/
theorem eval_pderiv_formH (k : Fin 11) (x : Fin 11 → ℤ) :
    eval x (pderiv k formH) =
      ∑ g : GElement, eval (x ∘ actFn g) (pderiv (actFn (ginv g) k) basePoly) := by
  unfold formH
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hk : actFn g (actFn (ginv g) k) = k := by
    rw [actFn_gmul, gmul_ginv_right, actFn_one]
  conv_lhs => rw [← hk]
  rw [pderiv_rename (show Function.Injective (actFn g) from (actPerm g).injective), eval_rename]

/-- **Taylor Mod-4 Lemma**: For any polynomial `P : MvPolynomial (Fin 11) ℤ` and `u v : Fin 11 → ℤ`,
`eval (u + 2v) P ≡ eval u P + 2 * ∑ i, v i * eval u (pderiv i P)` in `ZMod 4`. -/
theorem eval_add_two_mul_zmod4 (P : MvPolynomial (Fin 11) ℤ) (u v : Fin 11 → ℤ) :
    ((eval (fun i => u i + 2 * v i) P : ℤ) : ZMod 4) =
      ((eval u P : ℤ) : ZMod 4) +
        2 * ∑ i : Fin 11, (v i : ZMod 4) * ((eval u (pderiv i P) : ℤ) : ZMod 4) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    simp only [map_mul, eval_X, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
      pderiv_mul, map_add, pderiv_X, mul_add, Finset.sum_add_distrib]
    rw [hp]
    have hsingle :
        ∑ i : Fin 11, (v i : ZMod 4) *
          (((eval u p : ℤ) : ZMod 4) *
            ((eval u (Pi.single (M := fun _ => MvPolynomial (Fin 11) ℤ) i 1 j) : ℤ) : ZMod 4)) =
          (v j : ZMod 4) * ((eval u p : ℤ) : ZMod 4) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.single_eq_of_ne (Ne.symm hij)]
        simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hfactor :
        ∑ i : Fin 11, (v i : ZMod 4) *
          (((eval u (pderiv i p) : ℤ) : ZMod 4) * (u j : ZMod 4)) =
          (∑ i : Fin 11, (v i : ZMod 4) * ((eval u (pderiv i p) : ℤ) : ZMod 4)) *
            (u j : ZMod 4) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsingle, hfactor]
    have h4 : (4 : ZMod 4) = 0 := rfl
    set A : ZMod 4 := ((eval u p : ℤ) : ZMod 4)
    set B : ZMod 4 := ∑ i : Fin 11, (v i : ZMod 4) * ((eval u (pderiv i p) : ℤ) : ZMod 4)
    calc (A + 2 * B) * (u j : ZMod 4) + (A + 2 * B) * (2 * (v j : ZMod 4))
        = A * (u j : ZMod 4) + (2 * (B * (u j : ZMod 4)) + 2 * ((v j : ZMod 4) * A)) +
            (4 : ZMod 4) * B * (v j : ZMod 4) := by ring
      _ = A * (u j : ZMod 4) + (2 * (B * (u j : ZMod 4)) + 2 * ((v j : ZMod 4) * A)) := by
          rw [h4, zero_mul, zero_mul, add_zero]

/-! ### Boolean Evaluators and Bridge to `MvPolynomial.eval` -/

/-- Lift a boolean to `0` or `1` in `ℤ`. -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

/-- Lift a boolean to `0` or `1` in `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToInt_mul (a b : Bool) :
    boolToInt a * boolToInt b = boolToInt (a && b) := by
  cases a <;> cases b <;> rfl

private theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem intCast_boolToInt_zmod2 (b : Bool) :
    ((boolToInt b : ℤ) : ZMod 2) = boolToZMod2 b := by
  cases b <;> rfl

/-- Construct a `Fin 11 → Bool` vector from 11 explicit booleans. -/
def mkBool11 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) (i : Fin 11) : Bool :=
  match i with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  | 5 => v5 | 6 => v6 | 7 => v7 | 8 => v8 | 9 => v9 | 10 => v10

/-- Direct specification evaluator of a list of `OrbitTerm`s on a boolean vector. -/
def evalBaseList (L : List OrbitTerm) (v : Fin 11 → Bool) : ℕ :=
  (L.map fun t => if v t.i0 && v t.i1 && v t.i2 && v t.i3 && v t.i4 then t.w else 0).sum

private theorem eval_orbitTermPoly_bool (t : OrbitTerm) (v : Fin 11 → Bool) :
    eval (boolToInt ∘ v) (orbitTermPoly t) =
      ((if v t.i0 && v t.i1 && v t.i2 && v t.i3 && v t.i4 then t.w else 0 : ℕ) : ℤ) := by
  simp only [orbitTermPoly, map_mul, eval_C, eval_X, Function.comp_apply,
    mul_assoc, boolToInt_mul]
  have hassoc : (v t.i0 && (v t.i1 && (v t.i2 && (v t.i3 && v t.i4)))) =
      (v t.i0 && v t.i1 && v t.i2 && v t.i3 && v t.i4) := by
    simp [Bool.and_assoc]
  rw [hassoc]
  cases (v t.i0 && v t.i1 && v t.i2 && v t.i3 && v t.i4) <;> simp [boolToInt]

private theorem eval_list_orbitTermPoly_bool (L : List OrbitTerm) (v : Fin 11 → Bool) :
    eval (boolToInt ∘ v) (L.map orbitTermPoly).sum = (evalBaseList L v : ℤ) := by
  induction L with
  | nil => simp [evalBaseList]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, evalBaseList, Nat.cast_add]
    rw [eval_orbitTermPoly_bool, ih]
    rfl

private theorem eval_basePoly_bool (v : Fin 11 → Bool) :
    eval (boolToInt ∘ v) basePoly = (evalBaseList orbits69 v : ℤ) :=
  eval_list_orbitTermPoly_bool orbits69 v

/-- Single-term mod-2 partial derivative specification on boolean vectors. -/
def derivTermBool (j : Fin 11) (t : OrbitTerm) (v : Fin 11 → Bool) : Bool :=
  if t.w % 2 == 0 then false
  else
    xor ((j == t.i0) && v t.i1 && v t.i2 && v t.i3 && v t.i4)
    (xor ((j == t.i1) && v t.i0 && v t.i2 && v t.i3 && v t.i4)
    (xor ((j == t.i2) && v t.i0 && v t.i1 && v t.i3 && v t.i4)
    (xor ((j == t.i3) && v t.i0 && v t.i1 && v t.i2 && v t.i4)
         ((j == t.i4) && v t.i0 && v t.i1 && v t.i2 && v t.i3))))

/-- List-level mod-2 partial derivative specification on boolean vectors. -/
def evalDerivBaseList (L : List OrbitTerm) (j : Fin 11) (v : Fin 11 → Bool) : Bool :=
  L.foldr (fun t acc => xor (derivTermBool j t v) acc) false

private theorem eval_pderiv_X_zmod2 (j i : Fin 11) (v : Fin 11 → Bool) :
    ((eval (boolToInt ∘ v) (pderiv j (X i : MvPolynomial (Fin 11) ℤ)) : ℤ) : ZMod 2) =
      boolToZMod2 (j == i) := by
  rw [pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp [boolToZMod2]
  · have hne : (j == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [h, hne, boolToZMod2]

private theorem eval_pderiv_orbitTermPoly_zmod2 (j : Fin 11) (t : OrbitTerm) (v : Fin 11 → Bool) :
    ((eval (boolToInt ∘ v) (pderiv j (orbitTermPoly t)) : ℤ) : ZMod 2) =
      boolToZMod2 (derivTermBool j t v) := by
  have hpd : pderiv j (orbitTermPoly t) =
      C (t.w : ℤ) * (
        pderiv j (X t.i0) * X t.i1 * X t.i2 * X t.i3 * X t.i4 +
        X t.i0 * pderiv j (X t.i1) * X t.i2 * X t.i3 * X t.i4 +
        X t.i0 * X t.i1 * pderiv j (X t.i2) * X t.i3 * X t.i4 +
        X t.i0 * X t.i1 * X t.i2 * pderiv j (X t.i3) * X t.i4 +
        X t.i0 * X t.i1 * X t.i2 * X t.i3 * pderiv j (X t.i4)) := by
    simp only [orbitTermPoly, pderiv_mul, pderiv_C, zero_mul, zero_add]
    ring
  rw [hpd]
  simp only [map_mul, map_add, eval_C, eval_X, Function.comp_apply,
    Int.cast_mul, Int.cast_add, Int.cast_natCast,
    eval_pderiv_X_zmod2, intCast_boolToInt_zmod2]
  unfold derivTermBool
  have hw : (t.w : ZMod 2) = ((t.w % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod t.w 2).symm
  rw [hw]
  rcases Nat.mod_two_eq_zero_or_one t.w with h0 | h1
  · simp [h0, boolToZMod2]
  · simp only [h1, Nat.cast_one, one_mul, show (1 == 0) = false by rfl,
      Bool.false_eq_true, ↓reduceIte,
      boolToZMod2_xor, boolToZMod2_and]
    ring

private theorem eval_pderiv_list_zmod2 (L : List OrbitTerm) (j : Fin 11) (v : Fin 11 → Bool) :
    ((eval (boolToInt ∘ v) (pderiv j (L.map orbitTermPoly).sum) : ℤ) : ZMod 2) =
      boolToZMod2 (evalDerivBaseList L j v) := by
  induction L with
  | nil => simp [evalDerivBaseList, boolToZMod2]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, Int.cast_add,
      evalDerivBaseList, List.foldr_cons, boolToZMod2_xor]
    rw [eval_pderiv_orbitTermPoly_zmod2, ih]
    rfl

private theorem eval_pderiv_basePoly_zmod2 (j : Fin 11) (v : Fin 11 → Bool) :
    ((eval (boolToInt ∘ v) (pderiv j basePoly) : ℤ) : ZMod 2) =
      boolToZMod2 (evalDerivBaseList orbits69 j v) :=
  eval_pderiv_list_zmod2 orbits69 j v

/-! ### Factored Fast Evaluators for `basePoly` (mod 4) and `pderiv j basePoly` (mod 2) -/

/-- Terms of `basePoly` modulo `4` not involving variable `2` (33 unique supports combined). -/
def evalBaseNo2 (v3 v4 v5 v6 v7 v8 v9 v10 : Bool) : ℕ :=
  (if v9 || v10 then 1 else 0) +
  if v8 then
    (2 + (if v9 then 2 else 0) + (if v9 && v10 then 2 else 0)) +
    (if v7 then
      1 + (if v9 then 3 else 0) + (if v9 && v10 then 3 else 0) + (if v10 then 1 else 0) +
      (if v6 then 2 + (if v9 && v10 then 2 else 0) + (if v10 then 1 else 0) else 0)
    else 0) +
    (if v5 then
      3 + (if v9 then 1 else 0) + (if v9 && v10 then 3 else 0) + (if v10 then 1 else 0) +
      (if v7 then
        (if v6 then 3 else 0) + (if v9 then 3 else 0) + (if v9 && v10 then 3 else 0) +
          (if v10 then 2 else 0)
      else 0) +
      (if v4 then
        (if v6 && v7 then 2 else 0) + (if v7 && v9 then 2 else 0) +
          (if v9 && v10 then 2 else 0) + (if v10 then 3 else 0) +
        (if v3 then
          2 + (if v7 then 1 else 0) + (if v9 then 2 else 0) + (if v10 then 1 else 0)
        else 0)
      else 0)
    else 0)
  else 0

/-- Terms of `basePoly` modulo `4` involving variable `2`. -/
def evalBaseWith2 (v4 v5 v6 v7 v8 v9 : Bool) : ℕ :=
  if v5 && v7 && v8 then
    1 + (if v4 then 3 else 0) + (if v6 then 3 else 0) + (if v9 then 2 else 0)
  else 0

/-- Factored fast evaluator of `basePoly` modulo `4` on `v2..v10`. -/
def evalBaseFast (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) : ℕ :=
  evalBaseNo2 v3 v4 v5 v6 v7 v8 v9 v10 +
    if v2 then evalBaseWith2 v4 v5 v6 v7 v8 v9 else 0

/-- Factored fast evaluator of `pderiv j basePoly` modulo `2` on `v2..v10`. -/
def evalDerivFast (j : Fin 11) (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) : Bool :=
  match j with
  | 0 => false
  | 1 => false
  | 2 => v5 && v7 && v8 && xor (xor v4 v6) true
  | 3 => v4 && v5 && v8 && xor v7 v10
  | 4 => v5 && v8 && xor (v7 && xor v2 v3) (xor (v3 && v10) (xor v4 (xor v9 v10)))
  | 5 =>
    if !v8 then false
    else
      let t7 := v7 &&
        xor (v2 && xor (xor v4 v6) true)
          (xor (v3 && v4) (xor v4 (xor v5 (xor v6 (xor true (v9 && v10))))))
      let tno7 :=
        xor (v3 && v4 && xor true v10)
          (xor (v4 && xor v5 v9) (xor (v5 && v10) (v9 && xor true v10)))
      xor t7 tno7
  | 6 => v7 && v8 && xor (v5 && xor v2 true) v10
  | 7 =>
    if !v8 then false
    else
      let t5 := v5 &&
        xor (v2 && xor (xor v4 v6) true)
          (xor (v3 && v4) (xor v6 (xor v7 (xor (v9 && xor true v10) v10))))
      let tno5 := xor (v6 && xor true v10) (v7 && v10)
      xor t5 tno5
  | 8 =>
    let t5 := v5 &&
      xor (v7 && xor (v2 && xor v4 v6)
            (xor (v3 && v4) (xor v4 (xor true (v9 && xor true v10)))))
        (xor (v3 && v4 && xor true v10)
          (xor (v4 && v9) (xor (v8 && xor true v10) (v9 && xor true v10))))
    let t7 := v7 &&
      xor (v6 && xor v8 (xor v9 v10))
        (xor v8 (xor (v9 && xor true v10) v10))
    let trest := xor (v8 && v9 && xor true v10) v9
    xor t5 (xor t7 trest)
  | 9 =>
    let t8 := v8 &&
      xor (v5 && xor v4 (xor (v7 && xor true v10) (xor true v10)))
        (xor (v7 && xor v6 (xor true v9)) v10)
    xor t8 (xor v9 v10)
  | 10 =>
    let t8 := v8 &&
      xor (v5 && xor (v3 && v4) (xor (v7 && xor true v9) v10)) v7
    xor t8 (xor v9 (xor (v9 && v10) v10))

private theorem evalBaseList_congr_ge2 (L : List OrbitTerm)
    (hL : L.all (fun t =>
      t.i0.val ≥ 2 && t.i1.val ≥ 2 && t.i2.val ≥ 2 && t.i3.val ≥ 2 && t.i4.val ≥ 2) = true)
    (u v : Fin 11 → Bool) (huv : ∀ i : Fin 11, 2 ≤ i.val → u i = v i) :
    evalBaseList L u = evalBaseList L v := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    rcases hL with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hts⟩
    simp only [evalBaseList, List.map_cons, List.sum_cons]
    exact congrArg₂ (· + ·)
      (by rw [huv _ h0, huv _ h1, huv _ h2, huv _ h3, huv _ h4]) (ih hts)

private theorem orbits69_ge2 :
    orbits69.all (fun t =>
      t.i0.val ≥ 2 && t.i1.val ≥ 2 && t.i2.val ≥ 2 && t.i3.val ≥ 2 && t.i4.val ≥ 2) = true := by
  decide

-- The closed truth tables are reduced by the kernel once, avoiding a second elaborator reduction.
private theorem evalBaseList_mod4_eq_fast_aux (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalBaseList orbits69 (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) % 4 =
      evalBaseFast v2 v3 v4 v5 v6 v7 v8 v9 v10 % 4 := by
  cases v8 <;> cases v5 <;> revert v2 v3 v4 v6 v7 v9 v10 <;> decide +kernel

private theorem evalBaseList_mod4_eq_fast (v : Fin 11 → Bool) :
    evalBaseList orbits69 v % 4 =
      evalBaseFast (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) % 4 := by
  have hcongr : evalBaseList orbits69 v =
      evalBaseList orbits69
        (mkBool11 false false (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) := by
    refine evalBaseList_congr_ge2 orbits69 orbits69_ge2 v _ fun i hi => ?_
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | rfl
  rw [hcongr]
  exact evalBaseList_mod4_eq_fast_aux _ _ _ _ _ _ _ _ _

/-- Filter an `OrbitTerm` list to odd-weight terms actually mentioning variable `j`. -/
def derivOrbits (L : List OrbitTerm) (j : Fin 11) : List OrbitTerm :=
  L.filter fun t =>
    t.w % 2 == 1 && (t.i0 == j || t.i1 == j || t.i2 == j || t.i3 == j || t.i4 == j)

private theorem derivTermBool_eq_false_of_not_pred (j : Fin 11) (t : OrbitTerm) (v : Fin 11 → Bool)
    (hp : (t.w % 2 == 1 &&
      (t.i0 == j || t.i1 == j || t.i2 == j || t.i3 == j || t.i4 == j)) = false) :
    derivTermBool j t v = false := by
  unfold derivTermBool
  rcases Nat.mod_two_eq_zero_or_one t.w with h0 | h1
  · simp [h0]
  · simp only [h1, show (1 == 1) = true by rfl, Bool.true_and,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
    rcases hp with ⟨⟨⟨⟨h0', h1'⟩, h2'⟩, h3'⟩, h4'⟩
    have b0 : (j == t.i0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h0')
    have b1 : (j == t.i1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h1')
    have b2 : (j == t.i2) = false := beq_eq_false_iff_ne.mpr (Ne.symm h2')
    have b3 : (j == t.i3) = false := beq_eq_false_iff_ne.mpr (Ne.symm h3')
    have b4 : (j == t.i4) = false := beq_eq_false_iff_ne.mpr (Ne.symm h4')
    simp [h1, b0, b1, b2, b3, b4]

private theorem evalDerivBaseList_eq_filter (L : List OrbitTerm) (j : Fin 11) (v : Fin 11 → Bool) :
    evalDerivBaseList L j v = evalDerivBaseList (derivOrbits L j) j v := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalDerivBaseList, derivOrbits, List.filter_cons, List.foldr_cons]
    cases hp : (t.w % 2 == 1 && (t.i0 == j || t.i1 == j || t.i2 == j || t.i3 == j || t.i4 == j))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [derivTermBool_eq_false_of_not_pred j t v hp, Bool.false_xor]
      exact ih
    · simp only [↓reduceIte, List.foldr_cons]
      exact congrArg (xor (derivTermBool j t v)) ih

private theorem evalDerivBaseList_congr_ge2 (L : List OrbitTerm)
    (hL : L.all (fun t =>
      t.i0.val ≥ 2 && t.i1.val ≥ 2 && t.i2.val ≥ 2 && t.i3.val ≥ 2 && t.i4.val ≥ 2) = true)
    (j : Fin 11) (u v : Fin 11 → Bool) (huv : ∀ i : Fin 11, 2 ≤ i.val → u i = v i) :
    evalDerivBaseList L j u = evalDerivBaseList L j v := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    rcases hL with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hts⟩
    simp only [evalDerivBaseList, List.foldr_cons]
    refine congrArg₂ xor ?_ (ih hts)
    simp only [derivTermBool, huv _ h0, huv _ h1, huv _ h2, huv _ h3, huv _ h4]

private theorem deriv_fast_0 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 0) 0
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 0 v2 v3 v4 v5 v6 v7 v8 v9 v10 := rfl

private theorem deriv_fast_1 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 1) 1
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 1 v2 v3 v4 v5 v6 v7 v8 v9 v10 := rfl

private theorem deriv_fast_2 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 2) 2
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 2 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  revert v2 v3 v4 v5 v6 v7 v8 v9 v10; decide +kernel

private theorem deriv_fast_3 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 3) 3
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 3 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  revert v2 v3 v4 v5 v6 v7 v8 v9 v10; decide +kernel

private theorem deriv_fast_4 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 4) 4
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 4 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  revert v2 v3 v4 v5 v6 v7 v8 v9 v10; decide +kernel

private theorem deriv_fast_5 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 5) 5
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 5 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  cases v8 <;> cases v7 <;> revert v2 v3 v4 v5 v6 v9 v10 <;> decide +kernel

private theorem deriv_fast_6 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 6) 6
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 6 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  revert v2 v3 v4 v5 v6 v7 v8 v9 v10; decide +kernel

private theorem deriv_fast_7 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 7) 7
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 7 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  cases v8 <;> cases v5 <;> revert v2 v3 v4 v6 v7 v9 v10 <;> decide +kernel

private theorem evalDerivBaseList_append (L1 L2 : List OrbitTerm) (j : Fin 11) (v : Fin 11 → Bool) :
    evalDerivBaseList (L1 ++ L2) j v =
      xor (evalDerivBaseList L1 j v) (evalDerivBaseList L2 j v) := by
  induction L1 with
  | nil => simp [evalDerivBaseList]
  | cons t ts ih =>
    simp only [List.cons_append, evalDerivBaseList, List.foldr_cons]
    rw [Bool.xor_assoc]
    exact congrArg (xor (derivTermBool j t v)) ih

private theorem deriv_fast_8_ff (v2 v3 v4 v6 v8 v9 v10 : Bool) :
    xor (evalDerivBaseList ((derivOrbits orbits69 8).take 27) 8
          (mkBool11 false false v2 v3 v4 false v6 false v8 v9 v10))
        (evalDerivBaseList ((derivOrbits orbits69 8).drop 27) 8
          (mkBool11 false false v2 v3 v4 false v6 false v8 v9 v10)) =
      evalDerivFast 8 v2 v3 v4 false v6 false v8 v9 v10 := by
  revert v2 v3 v4 v6 v8 v9 v10; decide +kernel

private theorem deriv_fast_8_ft (v2 v3 v4 v6 v8 v9 v10 : Bool) :
    xor (evalDerivBaseList ((derivOrbits orbits69 8).take 27) 8
          (mkBool11 false false v2 v3 v4 false v6 true v8 v9 v10))
        (evalDerivBaseList ((derivOrbits orbits69 8).drop 27) 8
          (mkBool11 false false v2 v3 v4 false v6 true v8 v9 v10)) =
      evalDerivFast 8 v2 v3 v4 false v6 true v8 v9 v10 := by
  revert v2 v3 v4 v6 v8 v9 v10; decide +kernel

private theorem deriv_fast_8_tf (v2 v3 v4 v6 v8 v9 v10 : Bool) :
    xor (evalDerivBaseList ((derivOrbits orbits69 8).take 27) 8
          (mkBool11 false false v2 v3 v4 true v6 false v8 v9 v10))
        (evalDerivBaseList ((derivOrbits orbits69 8).drop 27) 8
          (mkBool11 false false v2 v3 v4 true v6 false v8 v9 v10)) =
      evalDerivFast 8 v2 v3 v4 true v6 false v8 v9 v10 := by
  revert v2 v3 v4 v6 v8 v9 v10; decide +kernel

private theorem deriv_fast_8_tt (v2 v3 v4 v6 v8 v9 v10 : Bool) :
    xor (evalDerivBaseList ((derivOrbits orbits69 8).take 27) 8
          (mkBool11 false false v2 v3 v4 true v6 true v8 v9 v10))
        (evalDerivBaseList ((derivOrbits orbits69 8).drop 27) 8
          (mkBool11 false false v2 v3 v4 true v6 true v8 v9 v10)) =
      evalDerivFast 8 v2 v3 v4 true v6 true v8 v9 v10 := by
  revert v2 v3 v4 v6 v8 v9 v10; decide +kernel

private theorem deriv_fast_8 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 8) 8
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 8 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  rw [← List.take_append_drop 27 (derivOrbits orbits69 8), evalDerivBaseList_append]
  cases v5 <;> cases v7
  · exact deriv_fast_8_ff ..
  · exact deriv_fast_8_ft ..
  · exact deriv_fast_8_tf ..
  · exact deriv_fast_8_tt ..

private theorem deriv_fast_9 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 9) 9
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 9 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  cases v8 <;> revert v2 v3 v4 v5 v6 v7 v9 v10 <;> decide +kernel

private theorem deriv_fast_10 (v2 v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    evalDerivBaseList (derivOrbits orbits69 10) 10
      (mkBool11 false false v2 v3 v4 v5 v6 v7 v8 v9 v10) =
      evalDerivFast 10 v2 v3 v4 v5 v6 v7 v8 v9 v10 := by
  cases v8 <;> revert v2 v3 v4 v5 v6 v7 v9 v10 <;> decide +kernel

private theorem evalDerivBaseList_eq_fast (j : Fin 11) (v : Fin 11 → Bool) :
    evalDerivBaseList orbits69 j v =
      evalDerivFast j (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) := by
  have hcongr : evalDerivBaseList orbits69 j v =
      evalDerivBaseList orbits69 j
        (mkBool11 false false (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) := by
    refine evalDerivBaseList_congr_ge2 orbits69 orbits69_ge2 j v _ fun i hi => ?_
    fin_cases i <;> dsimp only at hi ⊢ <;> first | omega | rfl
  rw [hcongr, evalDerivBaseList_eq_filter]
  fin_cases j
  · exact deriv_fast_0 ..
  · exact deriv_fast_1 ..
  · exact deriv_fast_2 ..
  · exact deriv_fast_3 ..
  · exact deriv_fast_4 ..
  · exact deriv_fast_5 ..
  · exact deriv_fast_6 ..
  · exact deriv_fast_7 ..
  · exact deriv_fast_8 ..
  · exact deriv_fast_9 ..
  · exact deriv_fast_10 ..

/-! ### Fast $G$-Sum Evaluators on Canonical Descriptors `CanonDesc` -/

/-- Cyclic rotation of block weights `(w0, w1, w2)` by `d : Fin 3`. -/
def rotDesc (w0 w1 w2 : Fin 4) (d : Fin 3) : Fin 4 × Fin 4 × Fin 4 :=
  match d with
  | 0 => (w0, w1, w2)
  | 1 => (w1, w2, w0)
  | 2 => (w2, w0, w1)

private theorem descToBool_actFn (w0 w1 w2 : Fin 4) (b9 b10 : Bool) (a b r d : Fin 3) :
    (fun i => descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) i)) =
      let (wa, wb, wc) := rotDesc w0 w1 w2 d
      mkBool11
        (canonBit wa (0 + a)) (canonBit wa (1 + a)) (canonBit wa (2 + a))
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
        b9 b10 := by
  funext i
  fin_cases d <;> fin_cases i <;>
    first
    | rfl
    | (fin_cases a <;> rfl)
    | (fin_cases b <;> rfl)
    | (fin_cases r <;> rfl)

/-- Sum of `f` over the 3 cyclic rotations of a canonical weight-`w` block
with the identical rotations of weights 0 and 3 grouped together. -/
def sumRot (w : Fin 4) (f : Bool → Bool → Bool → ℕ) : ℕ :=
  match w with
  | 0 => 3 * f false false false
  | 1 => f false false true + f false true false + f true false false
  | 2 => f false true true + f true true false + f true false true
  | 3 => 3 * f true true true

private theorem sum_rotBlock (w : Fin 4) (f : Bool → Bool → Bool → ℕ) :
    (∑ s : Fin 3, f (canonBit w (0 + s)) (canonBit w (1 + s)) (canonBit w (2 + s))) =
      sumRot w f := by
  fin_cases w <;> simp [sumRot, Fin.sum_univ_three, canonBit]

private theorem sum_a_evalBaseFast (wa : Fin 4) (v3 v4 v5 v6 v7 v8 v9 v10 : Bool) :
    (∑ a : Fin 3, evalBaseFast (canonBit wa (2 + a)) v3 v4 v5 v6 v7 v8 v9 v10) =
      3 * evalBaseNo2 v3 v4 v5 v6 v7 v8 v9 v10 +
        wa.val * evalBaseWith2 v4 v5 v6 v7 v8 v9 := by
  fin_cases wa
  · simp [evalBaseFast, canonBit]
  · simp [evalBaseFast, Fin.sum_univ_three, canonBit]; ring
  · simp [evalBaseFast, Fin.sum_univ_three, canonBit]; ring
  · simp [evalBaseFast, canonBit]; ring

private theorem sum_fin3_three_rot {M : Type*} [AddCommMonoid M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, f a b r) =
      ∑ b : Fin 3, ∑ r : Fin 3, ∑ a : Fin 3, f a b r := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]

private theorem sum_fin3_four_rot {M : Type*} [AddCommMonoid M]
    (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ d : Fin 3, f a b r d) =
      ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, f a b r d := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Contribution of one block-shift `d` to `evalHFast`. -/
def evalHBlock (wa wb wc : Fin 4) (b9 b10 : Bool) : ℕ :=
  sumRot wb fun v3 v4 v5 =>
    sumRot wc fun v6 v7 v8 =>
      3 * evalBaseNo2 v3 v4 v5 v6 v7 v8 b9 b10 +
        wa.val * evalBaseWith2 v4 v5 v6 v7 v8 b9

/-- Fast exact mod-4 evaluator of `formH` at `descToBool c`. -/
def evalHFast (c : CanonDesc) : ℕ :=
  let (w0, w1, w2, b9, b10) := c
  evalHBlock w0 w1 w2 b9 b10 + evalHBlock w1 w2 w0 b9 b10 + evalHBlock w2 w0 w1 b9 b10

private theorem eval_formH_descToBool_zmod4 (c : CanonDesc) :
    ((eval (boolToInt ∘ descToBool c) formH : ℤ) : ZMod 4) = (evalHFast c : ZMod 4) := by
  rcases c with ⟨w0, w1, w2, b9, b10⟩
  rw [eval_formH]
  have hbase : ∀ g : GElement,
      ((eval ((boolToInt ∘ descToBool (w0, w1, w2, b9, b10)) ∘ actFn g) basePoly : ℤ) : ZMod 4) =
        (evalBaseFast
          (descToBool (w0, w1, w2, b9, b10) (actFn g 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 10)) : ZMod 4) := by
    intro g
    change ((eval (boolToInt ∘ fun i => descToBool (w0, w1, w2, b9, b10) (actFn g i))
      basePoly : ℤ) : ZMod 4) = _
    rw [eval_basePoly_bool, Int.cast_natCast, ← ZMod.natCast_mod _ 4,
      evalBaseList_mod4_eq_fast, ZMod.natCast_mod]
  rw [Int.cast_sum]
  simp_rw [hbase]
  -- Unpack GElement = Fin 3 × Fin 3 × Fin 3 × Fin 3
  have hsum :
      (∑ g : GElement,
        evalBaseFast
          (descToBool (w0, w1, w2, b9, b10) (actFn g 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 10))) =
      evalHFast (w0, w1, w2, b9, b10) := by
    simp_rw [Fintype.sum_prod_type]
    -- Reorder to sum over d outermost, then b, r, a
    have hblock : ∀ d : Fin 3,
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3,
          evalBaseFast
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10))) =
        let (wa, wb, wc) := rotDesc w0 w1 w2 d
        evalHBlock wa wb wc b9 b10 := by
      intro d
      rcases hrd : rotDesc w0 w1 w2 d with ⟨wa, wb, wc⟩
      have harg : ∀ a b r : Fin 3,
          evalBaseFast
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10)) =
          evalBaseFast
            (canonBit wa (2 + a))
            (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
            (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
            b9 b10 := by
        intro a b r
        have h := descToBool_actFn w0 w1 w2 b9 b10 a b r d
        rw [hrd] at h
        have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
        have h5 := congrFun h 5; have h6 := congrFun h 6; have h7 := congrFun h 7
        have h8 := congrFun h 8; have h9 := congrFun h 9; have h10 := congrFun h 10
        dsimp only [mkBool11] at h2 h3 h4 h5 h6 h7 h8 h9 h10
        rw [h2, h3, h4, h5, h6, h7, h8, h9, h10]
      simp_rw [harg]
      rw [sum_fin3_three_rot]
      simp_rw [sum_a_evalBaseFast]
      have hr : ∀ b : Fin 3,
          (∑ r : Fin 3,
            (3 * evalBaseNo2 (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
                (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10 +
              wa.val * evalBaseWith2 (canonBit wb (1 + b)) (canonBit wb (2 + b))
                (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9)) =
          sumRot wc (fun v6 v7 v8 =>
            3 * evalBaseNo2 (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
                v6 v7 v8 b9 b10 +
              wa.val * evalBaseWith2 (canonBit wb (1 + b)) (canonBit wb (2 + b)) v6 v7 v8 b9) :=
        fun b => sum_rotBlock wc (fun v6 v7 v8 =>
          3 * evalBaseNo2 (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
              v6 v7 v8 b9 b10 +
            wa.val * evalBaseWith2 (canonBit wb (1 + b)) (canonBit wb (2 + b)) v6 v7 v8 b9)
      simp_rw [hr]
      exact sum_rotBlock wb (fun v3 v4 v5 => sumRot wc fun v6 v7 v8 =>
        3 * evalBaseNo2 v3 v4 v5 v6 v7 v8 b9 b10 + wa.val * evalBaseWith2 v4 v5 v6 v7 v8 b9)
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ d : Fin 3,
          evalBaseFast
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10))
        = ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3,
          evalBaseFast
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
            (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10)) :=
          sum_fin3_four_rot _
      _ = ∑ d : Fin 3, (let (wa, wb, wc) := rotDesc w0 w1 w2 d; evalHBlock wa wb wc b9 b10) := by
          refine Finset.sum_congr rfl fun d _ => hblock d
      _ = evalHFast (w0, w1, w2, b9, b10) := by
          simp [Fin.sum_univ_three, rotDesc, evalHFast]
  rw [← Nat.cast_sum, hsum]

/-! ### Fast Mod-2 Gradient Evaluator on Canonical Descriptors -/

/-- XOR over `Fin 3`. -/
def xorFin3 (f : Fin 3 → Bool) : Bool :=
  xor (f 0) (xor (f 1) (f 2))

private theorem sum_fin3_boolToZMod2 (f : Fin 3 → Bool) :
    (∑ i : Fin 3, boolToZMod2 (f i)) = boolToZMod2 (xorFin3 f) := by
  simp only [Fin.sum_univ_three, xorFin3, boolToZMod2_xor, add_assoc]

/-- XOR over the 3 cyclic rotations of a weight-`w` block
with the identical rotations of weights 0 and 3 grouped together. -/
def xorRot (w : Fin 4) (f : Bool → Bool → Bool → Bool) : Bool :=
  match w with
  | 0 => f false false false
  | 1 => xor (f false false true) (xor (f false true false) (f true false false))
  | 2 => xor (f false true true) (xor (f true true false) (f true false true))
  | 3 => f true true true

private theorem xorFin3_rotBlock (w : Fin 4) (f : Bool → Bool → Bool → Bool) :
    xorFin3 (fun s => f (canonBit w (0 + s)) (canonBit w (1 + s)) (canonBit w (2 + s))) =
      xorRot w f := by
  fin_cases w
  · simp only [xorFin3, xorRot, canonBit]
    cases f false false false <;> rfl
  · rfl
  · rfl
  · simp only [xorFin3, xorRot, canonBit]
    cases f true true true <;> rfl

private theorem xorFin3_canonBit (w : Fin 4) (f : Bool → Bool) :
    xorFin3 (fun a => f (canonBit w (2 + a))) = f (w == 1 || w == 3) := by
  have h : ∀ (b0 b1 : Bool),
      xorFin3 (fun a => if canonBit w (2 + a) then b1 else b0) =
        if (w == 1 || w == 3) then b1 else b0 := by
    revert w; decide
  have hf : ∀ b : Bool, (if b then f true else f false) = f b := by
    intro b; cases b <;> rfl
  have h' := h (f false) (f true)
  simp_rw [hf] at h'
  exact h'

private theorem xorFin3_comm (f : Fin 3 → Fin 3 → Bool) :
    xorFin3 (fun a => xorFin3 (fun b => f a b)) =
      xorFin3 (fun b => xorFin3 (fun a => f a b)) := by
  unfold xorFin3
  have hinj : Function.Injective boolToZMod2 := by
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)
  apply hinj
  simp only [boolToZMod2_xor]
  ring

private theorem xorFin3_three_rot (f : Fin 3 → Fin 3 → Fin 3 → Bool) :
    xorFin3 (fun a => xorFin3 (fun b => xorFin3 (fun r => f a b r))) =
      xorFin3 (fun b => xorFin3 (fun r => xorFin3 (fun a => f a b r))) := by
  rw [xorFin3_comm]
  conv_lhs => arg 1; ext b; rw [xorFin3_comm]

/-- Direct inverse action formula matching `actFn (ginv (a, b, r, d)) k`. -/
def invActFast (a b r d : Fin 3) (k : Fin 11) : Fin 11 :=
  if h : k.val < 9 then
    let kblk : Fin 3 := ⟨k.val / 3, by omega⟩
    let kpos : Fin 3 := ⟨k.val % 3, by omega⟩
    let origBlk : Fin 3 := kblk - d
    let rot : Fin 3 := match origBlk with | 0 => a | 1 => b | 2 => r
    let origPos : Fin 3 := kpos - rot
    ⟨3 * origBlk.val + origPos.val, by omega⟩
  else k

private theorem actFn_ginv_eq_invActFast (a b r d : Fin 3) (k : Fin 11) :
    actFn (ginv (a, b, r, d)) k = invActFast a b r d k := by
  revert a b r d k
  decide

private theorem xorFin3_origBlk0_aux (f : Fin 11 → Bool → Bool)
    (h0 : ∀ b, f 0 b = false) (h1 : ∀ b, f 1 b = false) (h2 : ∀ b, f 2 b = f 2 false)
    (wa : Fin 4) (kpos : Fin 3) :
    xorFin3 (fun a => f ⟨(kpos - a).val, by omega⟩ (canonBit wa (2 + a))) = f 2 false := by
  fin_cases kpos
  · change xor (f 0 _) (xor (f 2 _) (f 1 _)) = f 2 false
    rw [h0, h1, h2]; simp
  · change xor (f 1 _) (xor (f 0 _) (f 2 _)) = f 2 false
    rw [h0, h1, h2]; simp
  · change xor (f 2 _) (xor (f 1 _) (f 0 _)) = f 2 false
    rw [h0, h1, h2]; simp

private theorem xorFin3_origBlk0 (wa : Fin 4) (kpos : Fin 3)
    (v3 v4 v5 v6 v7 v8 b9 b10 : Bool) :
    xorFin3 (fun a => evalDerivFast ⟨(kpos - a).val, by omega⟩
      (canonBit wa (2 + a)) v3 v4 v5 v6 v7 v8 b9 b10) =
      evalDerivFast 2 false v3 v4 v5 v6 v7 v8 b9 b10 :=
  xorFin3_origBlk0_aux
    (fun j v2 => evalDerivFast j v2 v3 v4 v5 v6 v7 v8 b9 b10)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) wa kpos

/-- Contribution of one block-shift `d` to `evalGradHFast c k`. -/
def evalGradHBlock (wa wb wc : Fin 4) (b9 b10 : Bool) (d : Fin 3) (k : Fin 11) : Bool :=
  let v2odd : Bool := (wa == 1 || wa == 3)
  if h : k.val < 9 then
    let kblk : Fin 3 := ⟨k.val / 3, by omega⟩
    let kpos : Fin 3 := ⟨k.val % 3, by omega⟩
    match kblk - d with
    | 0 =>
      xorRot wb fun v3 v4 v5 =>
        xorRot wc fun v6 v7 v8 =>
          evalDerivFast 2 false v3 v4 v5 v6 v7 v8 b9 b10
    | 1 =>
      xorFin3 fun b =>
        xorRot wc fun v6 v7 v8 =>
          evalDerivFast ⟨3 + (kpos - b).val, by omega⟩
            v2odd (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
            v6 v7 v8 b9 b10
    | 2 =>
      xorRot wb fun v3 v4 v5 =>
        xorFin3 fun r =>
          evalDerivFast ⟨6 + (kpos - r).val, by omega⟩
            v2odd v3 v4 v5
            (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
            b9 b10
  else
    xorRot wb fun v3 v4 v5 =>
      xorRot wc fun v6 v7 v8 =>
        evalDerivFast k v2odd v3 v4 v5 v6 v7 v8 b9 b10

/-- Fast exact mod-2 evaluator of `pderiv k formH` at `descToBool c`. -/
def evalGradHFast (c : CanonDesc) (k : Fin 11) : Bool :=
  let (w0, w1, w2, b9, b10) := c
  xor (evalGradHBlock w0 w1 w2 b9 b10 0 k)
    (xor (evalGradHBlock w1 w2 w0 b9 b10 1 k)
         (evalGradHBlock w2 w0 w1 b9 b10 2 k))

private theorem evalGradHBlock_pos_aux (wa wb wc : Fin 4) (b9 b10 : Bool) (origBlk kpos : Fin 3) :
    xorFin3 (fun a => xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast
        ⟨3 * origBlk.val + (kpos - match origBlk with | 0 => a | 1 => b | 2 => r).val, by omega⟩
        (canonBit wa (2 + a))
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
        b9 b10))) =
      match origBlk with
      | 0 =>
        xorRot wb fun v3 v4 v5 =>
          xorRot wc fun v6 v7 v8 =>
            evalDerivFast 2 false v3 v4 v5 v6 v7 v8 b9 b10
      | 1 =>
        xorFin3 fun b =>
          xorRot wc fun v6 v7 v8 =>
            evalDerivFast ⟨3 + (kpos - b).val, by omega⟩
              (wa == 1 || wa == 3) (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
              v6 v7 v8 b9 b10
      | 2 =>
        xorRot wb fun v3 v4 v5 =>
          xorFin3 fun r =>
            evalDerivFast ⟨6 + (kpos - r).val, by omega⟩
              (wa == 1 || wa == 3) v3 v4 v5
              (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
              b9 b10 := by
  fin_cases origBlk
  · dsimp only
    rw [xorFin3_three_rot]
    trans xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast 2 false
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10))
    · congr 1; funext b; congr 1; funext r
      have hsub : ∀ a : Fin 3,
          (⟨3 * 0 + (kpos - a).val, by omega⟩ : Fin 11) = ⟨(kpos - a).val, by omega⟩ := by
        intro a; ext; simp
      simp_rw [hsub]
      exact xorFin3_origBlk0 wa kpos _ _ _ _ _ _ b9 b10
    · trans xorFin3 (fun b => xorRot wc fun v6 v7 v8 =>
        evalDerivFast 2 false
          (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
          v6 v7 v8 b9 b10)
      · congr 1; funext b
        exact xorFin3_rotBlock wc (fun v6 v7 v8 =>
          evalDerivFast 2 false
            (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
            v6 v7 v8 b9 b10)
      · exact xorFin3_rotBlock wb (fun v3 v4 v5 => xorRot wc fun v6 v7 v8 =>
          evalDerivFast 2 false v3 v4 v5 v6 v7 v8 b9 b10)
  · dsimp only
    rw [xorFin3_three_rot]
    trans xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast ⟨3 + (kpos - b).val, by omega⟩ (wa == 1 || wa == 3)
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10))
    · congr 1; funext b; congr 1; funext r
      have hsub :
          (⟨3 * 1 + (kpos - b).val, by omega⟩ : Fin 11) = ⟨3 + (kpos - b).val, by omega⟩ := by
        ext; simp
      rw [hsub]
      exact xorFin3_canonBit wa (fun v2 => evalDerivFast ⟨3 + (kpos - b).val, by omega⟩ v2
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10)
    · congr 1; funext b
      exact xorFin3_rotBlock wc (fun v6 v7 v8 =>
        evalDerivFast ⟨3 + (kpos - b).val, by omega⟩ (wa == 1 || wa == 3)
          (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
          v6 v7 v8 b9 b10)
  · dsimp only
    rw [xorFin3_three_rot]
    trans xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast ⟨6 + (kpos - r).val, by omega⟩ (wa == 1 || wa == 3)
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10))
    · congr 1; funext b; congr 1; funext r
      have hsub :
          (⟨3 * 2 + (kpos - r).val, by omega⟩ : Fin 11) = ⟨6 + (kpos - r).val, by omega⟩ := by
        ext; simp
      rw [hsub]
      exact xorFin3_canonBit wa (fun v2 => evalDerivFast ⟨6 + (kpos - r).val, by omega⟩ v2
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10)
    · exact xorFin3_rotBlock wb (fun v3 v4 v5 => xorFin3 fun r =>
        evalDerivFast ⟨6 + (kpos - r).val, by omega⟩ (wa == 1 || wa == 3) v3 v4 v5
          (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10)

private theorem evalGradHBlock_eq (wa wb wc : Fin 4) (b9 b10 : Bool) (d : Fin 3) (k : Fin 11) :
    xorFin3 (fun a => xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast (invActFast a b r d k)
        (canonBit wa (2 + a))
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
        b9 b10))) =
      evalGradHBlock wa wb wc b9 b10 d k := by
  unfold evalGradHBlock
  split_ifs with hk
  · have hinv : ∀ a b r : Fin 3,
        invActFast a b r d k =
          let kblk : Fin 3 := ⟨k.val / 3, by omega⟩
          let kpos : Fin 3 := ⟨k.val % 3, by omega⟩
          let origBlk : Fin 3 := kblk - d
          let rot : Fin 3 := match origBlk with | 0 => a | 1 => b | 2 => r
          ⟨3 * origBlk.val + (kpos - rot).val, by omega⟩ := by
      intro a b r; simp only [invActFast, hk, ↓reduceDIte]
    simp_rw [hinv]
    exact evalGradHBlock_pos_aux wa wb wc b9 b10 (⟨k.val / 3, by omega⟩ - d) ⟨k.val % 3, by omega⟩
  · have hinv : ∀ a b r : Fin 3, invActFast a b r d k = k := by
      intro a b r; simp only [invActFast, hk, ↓reduceDIte]
    simp_rw [hinv]
    rw [xorFin3_three_rot]
    trans xorFin3 (fun b => xorFin3 (fun r =>
      evalDerivFast k (wa == 1 || wa == 3)
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10))
    · congr 1; funext b; congr 1; funext r
      exact xorFin3_canonBit wa (fun v2 => evalDerivFast k v2
        (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
        (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r)) b9 b10)
    · trans xorFin3 (fun b => xorRot wc fun v6 v7 v8 =>
        evalDerivFast k (wa == 1 || wa == 3)
          (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
          v6 v7 v8 b9 b10)
      · congr 1; funext b
        exact xorFin3_rotBlock wc (fun v6 v7 v8 =>
          evalDerivFast k (wa == 1 || wa == 3)
            (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
            v6 v7 v8 b9 b10)
      · exact xorFin3_rotBlock wb (fun v3 v4 v5 => xorRot wc fun v6 v7 v8 =>
          evalDerivFast k (wa == 1 || wa == 3) v3 v4 v5 v6 v7 v8 b9 b10)

private theorem eval_pderiv_formH_descToBool_zmod2 (c : CanonDesc) (k : Fin 11) :
    ((eval (boolToInt ∘ descToBool c) (pderiv k formH) : ℤ) : ZMod 2) =
      boolToZMod2 (evalGradHFast c k) := by
  rcases c with ⟨w0, w1, w2, b9, b10⟩
  rw [eval_pderiv_formH, Int.cast_sum]
  have hterm : ∀ g : GElement,
      ((eval ((boolToInt ∘ descToBool (w0, w1, w2, b9, b10)) ∘ actFn g)
          (pderiv (actFn (ginv g) k) basePoly) : ℤ) : ZMod 2) =
        boolToZMod2 (evalDerivFast (actFn (ginv g) k)
          (descToBool (w0, w1, w2, b9, b10) (actFn g 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn g 10))) := by
    intro g
    change ((eval (boolToInt ∘ fun i => descToBool (w0, w1, w2, b9, b10) (actFn g i))
      (pderiv (actFn (ginv g) k) basePoly) : ℤ) : ZMod 2) = _
    rw [eval_pderiv_basePoly_zmod2, evalDerivBaseList_eq_fast]
  simp_rw [hterm]
  simp_rw [Fintype.sum_prod_type]
  -- Move d outermost
  have hswap :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3, ∑ d : Fin 3,
        boolToZMod2 (evalDerivFast (actFn (ginv (a, b, r, d)) k)
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10)))) =
      ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3,
        boolToZMod2 (evalDerivFast (invActFast a b r d k)
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10))) := by
    simp_rw [actFn_ginv_eq_invActFast]
    exact sum_fin3_four_rot _
  rw [hswap]
  have hblk : ∀ d : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 3,
        boolToZMod2 (evalDerivFast (invActFast a b r d k)
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10)))) =
      let (wa, wb, wc) := rotDesc w0 w1 w2 d
      boolToZMod2 (evalGradHBlock wa wb wc b9 b10 d k) := by
    intro d
    rcases hrd : rotDesc w0 w1 w2 d with ⟨wa, wb, wc⟩
    have harg : ∀ a b r : Fin 3,
        evalDerivFast (invActFast a b r d k)
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 2))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 3))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 4))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 5))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 6))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 7))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 8))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 9))
          (descToBool (w0, w1, w2, b9, b10) (actFn (a, b, r, d) 10)) =
        evalDerivFast (invActFast a b r d k)
          (canonBit wa (2 + a))
          (canonBit wb (0 + b)) (canonBit wb (1 + b)) (canonBit wb (2 + b))
          (canonBit wc (0 + r)) (canonBit wc (1 + r)) (canonBit wc (2 + r))
          b9 b10 := by
      intro a b r
      have h := descToBool_actFn w0 w1 w2 b9 b10 a b r d
      rw [hrd] at h
      have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
      have h5 := congrFun h 5; have h6 := congrFun h 6; have h7 := congrFun h 7
      have h8 := congrFun h 8; have h9 := congrFun h 9; have h10 := congrFun h 10
      dsimp only [mkBool11] at h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [h2, h3, h4, h5, h6, h7, h8, h9, h10]
    simp_rw [harg, sum_fin3_boolToZMod2]
    rw [evalGradHBlock_eq]
  simp_rw [hblk, Fin.sum_univ_three, rotDesc, evalGradHFast, boolToZMod2_xor, add_assoc]

/-! ### Pure-Kernel Exhaustive Verification on All 95 Canonical Orbits -/

/-- Decidable mod-4 anisotropy certificate predicate for one canonical orbit descriptor `c`:
either `H(u)` is odd, or `H(u) ≡ 2 (mod 4)` and every partial derivative vanishes mod `2`. -/
def checkCanonDesc (c : CanonDesc) : Bool :=
  let v := evalHFast c % 4
  v == 1 || v == 3 ||
    (v == 2 && (List.finRange 11).all fun k => !evalGradHFast c k)

/-- **Kernel Verification Theorem**: Every one of the 95 canonical nonzero $G$-orbit descriptors
satisfies `checkCanonDesc` (78 odd, 17 singular with `H ≡ 2 (mod 4)` and `∇H ≡ 0 (mod 2)`). -/
theorem all_canonicalDescs95_ok : canonicalDescs95.all checkCanonDesc = true := by
  decide +kernel

/-! ### Mod-4 Anisotropy of `formH` -/

private theorem two_mul_zmod4_eq_zero_of_zmod2 (n : ℤ) (h : (n : ZMod 2) = 0) :
    (2 : ZMod 4) * (n : ZMod 4) = 0 := by
  have hdvd : ((2 : ℕ) : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h
  rcases hdvd with ⟨k, rfl⟩
  push_cast
  have h4 : (2 : ZMod 4) * 2 = 0 := rfl
  rw [← mul_assoc, h4, zero_mul]

private theorem add_two_mul_ne_zero_of_odd_mod4 (n : ℕ) (S : ZMod 4)
    (hodd : n % 4 = 1 ∨ n % 4 = 3) : (n : ZMod 4) + 2 * S ≠ 0 := by
  rw [← ZMod.natCast_mod n 4]
  rcases hodd with h1 | h3
  · rw [h1]; fin_cases S <;> decide
  · rw [h3]; fin_cases S <;> decide

/-- **Lemma 2 (Mod-4 Anisotropy of `H`)**: If `4 ∣ eval x formH`, then `2 ∣ x i` for all `i`. -/
theorem formH_anisotropic_mod4 (x : Fin 11 → ℤ) (h : (4 : ℤ) ∣ eval x formH) :
    ∀ i : Fin 11, (2 : ℤ) ∣ x i := by
  by_contra hnot
  push Not at hnot
  let uBool : Fin 11 → Bool := fun i => decide (x i % 2 ≠ 0)
  have hu : ∃ i : Fin 11, uBool i = true := by
    rcases hnot with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp only [uBool, decide_eq_true_eq]
    intro hmod
    exact hi (Int.dvd_of_emod_eq_zero hmod)
  rcases exists_mem_canonicalDescs95 uBool hu with ⟨g, c, hc, hg⟩
  have hdecomp : ∀ i : Fin 11,
      x (actFn g i) = boolToInt (descToBool c i) + 2 * (x (actFn g i) / 2) := by
    intro i
    have hgi : uBool (actFn g i) = descToBool c i := congrFun hg i
    rw [← hgi]
    simp only [uBool, boolToInt]
    have hrem : x (actFn g i) % 2 = 0 ∨ x (actFn g i) % 2 = 1 :=
      Int.emod_two_eq_zero_or_one (x (actFn g i))
    rcases hrem with h0 | h1
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      omega
    · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte]
      omega
  have hx0 : ((eval (x ∘ actFn g) formH : ℤ) : ZMod 4) = 0 := by
    rw [eval_formH_actFn]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (eval x formH) 4).mpr h
  have hfun : (x ∘ actFn g) =
      fun i => (boolToInt ∘ descToBool c) i + 2 * (x (actFn g i) / 2) := by
    funext i
    exact hdecomp i
  rw [hfun, eval_add_two_mul_zmod4, eval_formH_descToBool_zmod4] at hx0
  have hcheck : checkCanonDesc c = true := List.all_eq_true.mp all_canonicalDescs95_ok c hc
  simp only [checkCanonDesc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true'] at hcheck
  rcases hcheck with (h1 | h3) | ⟨h2, hgrad⟩
  · exact add_two_mul_ne_zero_of_odd_mod4 (evalHFast c) _ (Or.inl h1) hx0
  · exact add_two_mul_ne_zero_of_odd_mod4 (evalHFast c) _ (Or.inr h3) hx0
  · have hsum0 :
        2 * ∑ i : Fin 11, ((x (actFn g i) / 2 : ℤ) : ZMod 4) *
          ((eval (boolToInt ∘ descToBool c) (pderiv i formH) : ℤ) : ZMod 4) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hgi : evalGradHFast c i = false := hgrad i (List.mem_finRange i)
      have hz2 : ((eval (boolToInt ∘ descToBool c) (pderiv i formH) : ℤ) : ZMod 2) = 0 := by
        rw [eval_pderiv_formH_descToBool_zmod2, hgi]; rfl
      have h2z := two_mul_zmod4_eq_zero_of_zmod2 _ hz2
      calc (2 : ZMod 4) * (((x (actFn g i) / 2 : ℤ) : ZMod 4) *
            ((eval (boolToInt ∘ descToBool c) (pderiv i formH) : ℤ) : ZMod 4))
          = ((x (actFn g i) / 2 : ℤ) : ZMod 4) *
            ((2 : ZMod 4) * ((eval (boolToInt ∘ descToBool c) (pderiv i formH) : ℤ) : ZMod 4)) := by
            ring
        _ = 0 := by rw [h2z, mul_zero]
    rw [hsum0, add_zero, ← ZMod.natCast_mod (evalHFast c) 4, h2] at hx0
    exact absurd hx0 (by decide)

end ArtinQuintic
