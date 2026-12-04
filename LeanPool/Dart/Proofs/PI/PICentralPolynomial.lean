/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PICentralPolynomialMatrix
public import LeanPool.Dart.Proofs.PI.PIMultilinearization

/-! # Central polynomials for matrix rings (Formanek–Razmyslov)

**Theorem** (`P51.exists_centralPoly_matrix`).  For every `n` there is a **multilinear**
`g ∈ ℤ⟨x₁,…,x_N⟩` (`N = 2n²+1`) which is **central-valued** on `Mₙ(A)` for *every* commutative
ring `A` — every evaluation is a scalar matrix `a • 1` — and **not an identity**: some evaluation
of `g` (at matrix units) is `1`.

The polynomial is Razmyslov's `g = ∇c_{2t}`, `t = n²` (McConnell–Robson, *Noncommutative
Noetherian Rings*, 13.5.5–13.5.10): the Capelli polynomial
`c_{2t} = ∑_σ sgn σ · x_{σ0} y₀ x_{σ1} y₁ ⋯ x_{σ(t-1)} y_{t-1}` with each monomial `u · x_{σk} · u'`
replaced by `u' · u · z · x_{σk}` and summed over `k`.  In the variables of `FreeIntAlgebra`,
`x_i = xL i`, `y_i = yL i`, `z = zL` (the last variable).  On `Mₘ(A)`, `t = |m|²`:

  `g(v, w, z) = (tr z · tr c_{2t}(v, w)) • 1`        (`evalPI_razPoly_matrix`).

The linear algebra (the trace identity for alternating maps, M–R 13.5.8) is in
`PICentralPolynomialTrace.lean`, the value computations in `PICentralPolynomialMatrix.lean`.
-/

@[expose] public section



namespace DartLean

namespace P51

open Equiv CentralPoly

variable {t : ℕ}

/-! ### Variables and words -/

/-- The alternating variable `x_i` of `ℤ⟨x, y, z⟩`, `i < t`. -/
def xL (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).castSucc

/-- The variable `y_i`, `i < t`. -/
def yL (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).castSucc

/-- The variable `z`. -/
def zL : Fin (t + t + 1) := Fin.last (t + t)

@[simp] theorem val_xL (i : Fin t) : (xL i).val = i.val := rfl
@[simp] theorem val_yL (i : Fin t) : (yL i).val = t + i.val := rfl
@[simp] theorem val_zL : (zL : Fin (t + t + 1)).val = t + t := rfl

/-- The `j`-th pair `x_{σj} y_j` of the `σ`-monomial of the Capelli polynomial. -/
def pairW (σ : Perm (Fin t)) (j : Fin t) : List (Fin (t + t + 1)) := [xL (σ j), yL j]

/-- The `σ`-monomial `x_{σ0} y₀ ⋯ x_{σ(t-1)} y_{t-1}` of the Capelli polynomial. -/
def capWord (σ : Perm (Fin t)) : List (Fin (t + t + 1)) := (List.ofFn (pairW σ)).flatten

/-- The rotated monomial `y_k (∏_{j>k} x_{σj} y_j) (∏_{j<k} x_{σj} y_j) z x_{σk}`. -/
def rotWord (σ : Perm (Fin t)) (k : Fin t) : List (Fin (t + t + 1)) :=
  [yL k] ++ ((List.ofFn (pairW σ)).drop (k + 1)).flatten ++
    ((List.ofFn (pairW σ)).take k).flatten ++ [zL, xL (σ k)]

/-- **Razmyslov's central polynomial** `∇c_{2t}` (McConnell–Robson 13.5.9/13.5.10). -/
noncomputable def razPoly (t : ℕ) : FreeIntAlgebra (t + t + 1) :=
  ∑ σ : Perm (Fin t), ∑ k : Fin t,
    MonoidAlgebra.single (FreeMonoid.ofList (rotWord σ k)) ((Perm.sign σ : ℤ))

/-! ### Evaluation -/

theorem evalPI_razPoly {R : Type*} [Ring R] (r : Fin (t + t + 1) → R) :
    evalPI r (razPoly t) = razVal (fun i => r (xL i)) (fun i => r (yL i)) (r zL) := by
  have hpair : ∀ σ : Perm (Fin t),
      List.map List.prod (List.map (List.map r) (List.ofFn (pairW σ))) =
        List.ofFn (capFac (fun i => r (xL i)) (fun i => r (yL i)) σ) := by
    intro σ
    rw [List.map_map, List.map_ofFn]
    congr 1
    funext j
    simp [pairW, capFac]
  have hword : ∀ σ k, FreeMonoid.lift r (FreeMonoid.ofList (rotWord σ k)) =
      rotVal (fun i => r (xL i)) (fun i => r (yL i)) (r zL) σ k := by
    intro σ k
    rw [FreeMonoid.lift_apply, FreeMonoid.toList_ofList, rotWord]
    simp only [List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
      List.map_drop, List.map_take, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, rotVal]
    rw [hpair]
    simp only [mul_assoc]
  rw [razPoly, razVal, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum, Units.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalPI, MonoidAlgebra.lift_single, hword]

/-- **Razmyslov's polynomial is central on `Mₘ(A)`** (`t = |m|²`, `A` commutative):
`g(v, w, z) = (tr z · tr c_{2t}(v, w)) • 1`. -/
theorem evalPI_razPoly_matrix {A : Type*} [CommRing A] {m : Type*} [Fintype m] [DecidableEq m]
    (ht : Fintype.card m * Fintype.card m = t) (r : Fin (t + t + 1) → Matrix m m A) :
    evalPI r (razPoly t) =
      ((r zL).trace * (capelli (fun i => r (xL i)) (fun i => r (yL i))).trace) •
        (1 : Matrix m m A) := by
  rw [evalPI_razPoly, razVal_matrix ht]

/-- Some evaluation of Razmyslov's polynomial on `Mₘ(A)`, `m` nonempty, is `1`. -/
theorem exists_evalPI_razPoly_eq_one {A : Type*} [CommRing A] {m : Type*} [Fintype m]
    [DecidableEq m] (ht : Fintype.card m * Fintype.card m = t) (a : m) :
    ∃ r : Fin (t + t + 1) → Matrix m m A, evalPI r (razPoly t) = 1 := by
  obtain ⟨v, w, z, h⟩ := exists_razVal_eq_one (A := A) ht a
  refine ⟨Fin.lastCases z (Fin.addCases v w), ?_⟩
  rw [evalPI_razPoly, ← h]
  congr 1
  · funext i; simp [xL]
  · funext i; simp only [yL, Fin.lastCases_castSucc, Fin.addCases_right]
  · simp [zL]

/-! ### Multilinearity -/

theorem capWord_split (σ : Perm (Fin t)) (k : Fin t) :
    capWord σ = ((List.ofFn (pairW σ)).take k).flatten ++ [xL (σ k), yL k] ++
      ((List.ofFn (pairW σ)).drop (k + 1)).flatten := by
  have hk : (k : ℕ) < (List.ofFn (pairW σ)).length := by simp
  conv_lhs => rw [capWord, ← List.take_append_drop k (List.ofFn (pairW σ)), List.flatten_append,
    List.drop_eq_getElem_cons hk, List.flatten_cons]
  simp [pairW, List.append_assoc]

theorem rotWord_perm (σ : Perm (Fin t)) (k : Fin t) : List.Perm (rotWord σ k) (zL :: capWord σ) :=
    by
  rw [capWord_split σ k, rotWord]
  set T := ((List.ofFn (pairW σ)).take k).flatten
  set D := ((List.ofFn (pairW σ)).drop (k + 1)).flatten
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

theorem mem_capWord (σ : Perm (Fin t)) (a : Fin (t + t + 1)) :
    a ∈ capWord σ ↔ ∃ j, a = xL (σ j) ∨ a = yL j := by
  simp [capWord, pairW, List.mem_flatten, List.mem_ofFn]

theorem nodup_zL_capWord (σ : Perm (Fin t)) : (zL :: capWord σ).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
  · obtain ⟨j, h | h⟩ := (mem_capWord σ _).1 h
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; simp at this; omega
  · rw [capWord, List.nodup_flatten]
    refine ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      simp only [pairW, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · have hne : σ i ≠ σ j := σ.injective.ne hij.ne
      have hne' : (σ i).val ≠ (σ j).val := fun h => hne (Fin.ext h)
      have hij' : i.val ≠ j.val := Nat.ne_of_lt hij
      simp only [pairW, List.disjoint_cons_left, List.disjoint_cons_right, List.mem_cons,
        List.not_mem_nil, List.disjoint_nil_left, or_false, not_or]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, by simp⟩ <;>
        · have := congrArg Fin.val h; simp at this; omega

theorem mem_zL_capWord (σ : Perm (Fin t)) (a : Fin (t + t + 1)) : a ∈ zL :: capWord σ := by
  rw [List.mem_cons, mem_capWord]
  by_cases h1 : a.val < t
  · right
    refine ⟨σ.symm ⟨a.val, h1⟩, Or.inl (Fin.ext ?_)⟩
    simp
  · by_cases h2 : a.val < t + t
    · right
      exact ⟨⟨a.val - t, by omega⟩, Or.inr (Fin.ext (by simp; omega))⟩
    · left
      exact Fin.ext (by simp; omega)

theorem isMultilinear_razPoly (t : ℕ) : IsMultilinear (razPoly t) := by
  classical
  intro w hw
  obtain ⟨σ, k, rfl⟩ : ∃ σ k, w = FreeMonoid.ofList (rotWord σ k) := by
    by_contra hne
    push Not at hne
    apply (Finsupp.mem_support_iff.1 hw)
    rw [razPoly, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff.2 fun h => absurd
      h.symm (hne σ k)]
  rw [FreeMonoid.toList_ofList]
  exact ⟨(rotWord_perm σ k).nodup_iff.2 (nodup_zL_capWord σ),
    fun i => (rotWord_perm σ k).mem_iff.2 (mem_zL_capWord σ i)⟩

/-! ### Vanishing on smaller matrix rings (McConnell–Robson 13.5.12(ii)) -/

/-- A non-unital ring hom commutes with the evaluation of a word with at least one letter. -/
theorem nonUnitalRingHom_lift_of_ne_nil {R S : Type*} [Ring R] [Ring S] (ψ : R →ₙ+* S)
    {N : ℕ} (r : Fin N → R) : ∀ (a : Fin N) (l : List (Fin N)),
      ψ (((a :: l).map r).prod) = ((a :: l).map fun i => ψ (r i)).prod := by
  intro a l
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    simp

theorem nonUnitalRingHom_evalPI_razPoly {R S : Type*} [Ring R] [Ring S] (ψ : R →ₙ+* S)
    (r : Fin (t + t + 1) → R) :
    ψ (evalPI r (razPoly t)) = evalPI (fun i => ψ (r i)) (razPoly t) := by
  simp only [razPoly, map_sum, evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply,
    map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [rotWord, List.singleton_append, List.cons_append, List.cons_append,
    nonUnitalRingHom_lift_of_ne_nil]

/-- The corner embedding `X ↦ [[X, 0], [0, 0]]`, a non-unital ring hom. -/
def cornerHom (A : Type*) [CommRing A] (m m' : Type*) [Fintype m] [Fintype m']
    [DecidableEq m'] : Matrix m m A →ₙ+* Matrix (m ⊕ m') (m ⊕ m') A where
  toFun X := Matrix.fromBlocks X 0 0 0
  map_mul' X Y := by simp [Matrix.fromBlocks_multiply]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.fromBlocks_add]

@[simp] theorem cornerHom_apply {A : Type*} [CommRing A] {m m' : Type*} [Fintype m] [Fintype m']
    [DecidableEq m'] (X : Matrix m m A) :
    cornerHom A m m' X = Matrix.fromBlocks X 0 0 0 := rfl

/-- **McConnell–Robson 13.5.12(ii).** Razmyslov's polynomial for `Mₘ₊ₘ'(A)` (`m'` nonempty) is a
polynomial identity of the smaller ring `Mₘ(A)`: its values there are scalar matrices of
`M_{m ⊕ m'}(A)` supported in the `m`-corner, hence `0`. -/
theorem evalPI_razPoly_eq_zero_of_lt {A : Type*} [CommRing A] {m m' : Type*} [Fintype m]
    [Fintype m'] [DecidableEq m] (b : m')
    (ht : Fintype.card (m ⊕ m') * Fintype.card (m ⊕ m') = t)
    (r : Fin (t + t + 1) → Matrix m m A) : evalPI r (razPoly t) = 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : A, cornerHom A m m' (evalPI r (razPoly t)) = c • 1 :=
    ⟨_, (nonUnitalRingHom_evalPI_razPoly _ r).trans (evalPI_razPoly_matrix ht _)⟩
  have h0 := congrFun (congrFun hc (Sum.inr b)) (Sum.inr b)
  simp only [cornerHom_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  rw [← h0, zero_smul] at hc
  have h1 := congrArg Matrix.toBlocks₁₁ hc
  simp only [cornerHom_apply, Matrix.toBlocks_fromBlocks₁₁] at h1
  rw [h1]
  ext i j
  simp [Matrix.toBlocks₁₁]

/-! ### The headline statement -/

/-- **Central polynomials for matrix rings** (Formanek 1972, Razmyslov 1973; McConnell–Robson
13.5.10).  For every `n` there is a multilinear `g ∈ ℤ⟨x₁,…,x_N⟩` such that, for every commutative
ring `A`, every evaluation of `g` on `Mₙ(A)` is a scalar matrix, some evaluation is `1`, and `g`
is a polynomial identity of `Mₖ(A)` for every `k < n`. -/
theorem exists_centralPoly_matrix (n : ℕ) :
    ∃ (N : ℕ) (g : FreeIntAlgebra N), IsMultilinear g ∧
      (∀ (A : Type*) [CommRing A] (r : Fin N → Matrix (Fin n) (Fin n) A),
        ∃ a : A, evalPI r g = a • (1 : Matrix (Fin n) (Fin n) A)) ∧
      (∀ (A : Type*) [CommRing A], ∃ r : Fin N → Matrix (Fin n) (Fin n) A, evalPI r g = 1) ∧
      ∀ k < n, ∀ (A : Type*) [CommRing A] (r : Fin N → Matrix (Fin k) (Fin k) A),
        evalPI r g = 0 := by
  have ht : Fintype.card (Fin n) * Fintype.card (Fin n) = n * n := by simp
  refine ⟨n * n + n * n + 1, razPoly (n * n), isMultilinear_razPoly _,
    fun A _ r => ⟨_, evalPI_razPoly_matrix ht r⟩, fun A _ => ?_, fun k hk A _ r => ?_⟩
  swap
  · refine evalPI_razPoly_eq_zero_of_lt (m' := Fin (n - k)) ⟨0, by omega⟩ ?_ r
    simp only [Fintype.card_sum, Fintype.card_fin]
    rw [Nat.add_sub_cancel' hk.le]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact exists_evalPI_razPoly_eq_one ht ⟨0, hn⟩

end P51

end DartLean
