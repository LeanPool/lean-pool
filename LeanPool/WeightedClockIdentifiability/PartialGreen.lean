/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Weak-column maximum principle with actual directed paths to a strict
column. It proves principal killed and principal Green invertibility without
requiring direct killing at every hidden vertex. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PartialGreen
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Off-diagonal transitions are `i → j` when `M j i < 0`. Every hidden
vertex can reach a column with positive escape rate. -/
def ReachesStrict (M : Matrix H H ℝ) : Prop :=
  ∀ i, ∃ j, Relation.ReflTransGen (fun i j => M j i < 0) i j ∧ 0 < ∑ k, M k j

lemma vecMul_minimum_identity (M : Matrix H H ℝ) (x : H → ℝ) (j : H) :
    (x ᵥ* M) j = x j * (∑ i, M i j) +
      ∑ i ∈ Finset.univ.erase j, M i j * (x i - x j) := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  simp only [sub_self, mul_zero, sub_zero, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have hm : (∑ i, M i j * x i) = ∑ i, x i * M i j := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hm]
  ring

omit [DecidableEq H] in
lemma minimum_propagates (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (x : H → ℝ) (j : H) (hj : ∀ i, x j ≤ x i) (hn : x j < 0)
    (ha : 0 ≤ (x ᵥ* M) j) :
    (∑ i, M i j = 0) ∧ (∀ k, M k j < 0 → x k = x j) := by
  classical
  have hterms : ∀ k ∈ Finset.univ.erase j, M k j * (x k - x j) ≤ 0 := by
    intro k hk
    exact mul_nonpos_of_nonpos_of_nonneg
      (hoff k j (Finset.mem_erase.mp hk).1) (sub_nonneg.mpr (hj k))
  have hsum := Finset.sum_nonpos hterms
  have hprod : x j * (∑ i, M i j) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hn) (hcol j)
  rw [vecMul_minimum_identity] at ha
  have hz : (∑ k ∈ Finset.univ.erase j, M k j * (x k - x j)) = 0 := by linarith
  have hp : x j * (∑ i, M i j) = 0 := by linarith
  refine ⟨(mul_eq_zero.mp hp).resolve_left (ne_of_lt hn), ?_⟩
  intro k hk
  by_cases hkj : k = j
  · simp [hkj]
  have he := (Finset.sum_eq_zero_iff_of_nonpos hterms).mp hz k
    (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
  have hs := (mul_eq_zero.mp he).resolve_left (ne_of_lt hk)
  linarith

omit [DecidableEq H] in
/-- The equations need only be nonnegative on the negative support of `x`.
This boundary form also applies to a principal system extended by zero. -/
theorem supported_maximum_principle (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (x : H → ℝ)
    (ha : ∀ j, x j < 0 → 0 ≤ (x ᵥ* M) j) : ∀ i, 0 ≤ x i := by
  intro i
  by_contra hi
  have hxi : x i < 0 := lt_of_not_ge hi
  let : Nonempty H := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min x
  have hn : x j < 0 := lt_of_le_of_lt (hj i) hxi
  obtain ⟨k, hpath, hk⟩ := hreach j
  have he : x k = x j := by
    clear hk
    induction hpath with
    | refl => rfl
    | @tail k l hpath hkl ih =>
      have hmin : ∀ a, x k ≤ x a := by simpa [ih] using hj
      have hneg : x k < 0 := by simpa [ih] using hn
      exact (minimum_propagates M hoff hcol x k hmin hneg (ha k hneg)).2 l hkl |>.trans ih
  have hmin : ∀ a, x k ≤ x a := by simpa [he] using hj
  have hneg : x k < 0 := by simpa [he] using hn
  have hz := (minimum_propagates M hoff hcol x k hmin hneg (ha k hneg)).1
  linarith

/-- Invertibility is derived from the actual weak dominance and reachability
conditions, rather than assumed as a physical prerequisite. -/
theorem isUnit_of_reachesStrict (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) : IsUnit M := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y hxy
  change x ᵥ* M = y ᵥ* M at hxy
  have hz : (x - y) ᵥ* M = 0 := by rw [Matrix.sub_vecMul, hxy, sub_self]
  have hnz : (-(x - y)) ᵥ* M = 0 := by rw [Matrix.neg_vecMul, hz, neg_zero]
  have hp := supported_maximum_principle M hoff hcol hreach (x-y)
    (fun j _ => by rw [hz]; exact le_rfl)
  have hm := supported_maximum_principle M hoff hcol hreach (-(x-y))
    (fun j _ => by rw [hnz]; exact le_rfl)
  ext j
  have h1 := hp j
  have h2 := hm j
  simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2
  linarith

/-- Zero extension keeps the ambient exterior coordinates explicit. -/
def zeroExtend (p : H → Prop) [DecidablePred p] (x : {i // p i} → ℝ) : H → ℝ :=
  fun i => if hi : p i then x ⟨i, hi⟩ else 0

omit [DecidableEq H] in
lemma zeroExtend_vecMul (M : Matrix H H ℝ) (p : H → Prop) [DecidablePred p]
    (x : {i // p i} → ℝ) (j : {i // p i}) :
    (zeroExtend p x ᵥ* M) j.val =
      (x ᵥ* M.submatrix Subtype.val Subtype.val) j := by
  have hs := Fintype.sum_subtype_add_sum_subtype p
    (fun i => zeroExtend p x i * M i j.val)
  have hl : (∑ i : {i // p i}, zeroExtend p x i.val * M i.val j.val) =
      ∑ i : {i // p i}, x i * M i.val j.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp [zeroExtend, i.property]
  have hr : (∑ i : {i // ¬p i}, zeroExtend p x i.val * M i.val j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [zeroExtend, i.property]
  rw [hl, hr, add_zero] at hs
  exact hs.symm

omit [DecidableEq H] in
/-- Every principal system inherits the maximum principle, even if its induced
transition graph has disconnected components. Paths may exit the principal
set; the zero boundary then prevents a negative minimum. -/
theorem principal_maximum_principle (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (p : H → Prop) [DecidablePred p]
    (x : {i // p i} → ℝ)
    (ha : ∀ j : {i // p i}, 0 ≤ (x ᵥ* M.submatrix Subtype.val Subtype.val) j) :
    ∀ i, 0 ≤ x i := by
  have hact : ∀ j, zeroExtend p x j < 0 → 0 ≤ (zeroExtend p x ᵥ* M) j := by
    intro j hj
    by_cases hpj : p j
    · rw [zeroExtend_vecMul M p x ⟨j, hpj⟩]
      exact ha ⟨j, hpj⟩
    · simp [zeroExtend, hpj] at hj
  have hp := supported_maximum_principle M hoff hcol hreach (zeroExtend p x) hact
  intro i
  simpa only [zeroExtend, dite_eq_left i.property] using hp i.val

theorem principal_isUnit (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (p : H → Prop) [DecidablePred p] :
    IsUnit (M.submatrix (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y hxy
  change x ᵥ* M.submatrix (Subtype.val : {i // p i} → H) Subtype.val =
    y ᵥ* M.submatrix (Subtype.val : {i // p i} → H) Subtype.val at hxy
  have hz : (x - y) ᵥ* M.submatrix (Subtype.val : {i // p i} → H)
      (Subtype.val : {i // p i} → H) = 0 := by
    rw [Matrix.sub_vecMul, hxy, sub_self]
  have hnz : (-(x - y)) ᵥ* M.submatrix (Subtype.val : {i // p i} → H)
      (Subtype.val : {i // p i} → H) = 0 := by
    rw [Matrix.neg_vecMul, hz, neg_zero]
  have hp := principal_maximum_principle M hoff hcol hreach p (x-y)
    (fun j => by rw [hz]; exact le_rfl)
  have hm := principal_maximum_principle M hoff hcol hreach p (-(x-y))
    (fun j => by rw [hnz]; exact le_rfl)
  ext j
  have h1 := hp j
  have h2 := hm j
  simp only [Pi.sub_apply, Pi.neg_apply] at h1 h2
  linarith

/-- Green entries are nonnegative; this is derived from the finite principle,
not supplied as an M-matrix hypothesis. -/
theorem inverse_nonneg (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) : ∀ i j, 0 ≤ M⁻¹ i j := by
  have hu := isUnit_of_reachesStrict M hoff hcol hreach
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  intro i
  apply supported_maximum_principle M hoff hcol hreach (M⁻¹ i)
  intro j _
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul M hd) i) j
  change (M⁻¹ i ᵥ* M) j = (1 : Matrix H H ℝ) i j at hm
  rw [hm]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Complementary-block cancellation: no symmetry or positive definiteness is
assumed. Full and complementary killed-block units imply a Green block unit. -/
lemma inverse_block11_isUnit {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (U : Matrix a b ℝ) (V : Matrix b a ℝ) (D : Matrix b b ℝ)
    (hD : IsUnit D) (hG : IsUnit (fromBlocks A U V D)) :
    IsUnit (fromBlocks A U V D)⁻¹.toBlocks₁₁ := by
  cases hD.nonempty_invertible
  cases hG.nonempty_invertible
  let : Invertible (A - U * ⅟D * V) := invertibleOfFromBlocks₂₂Invertible A U V D
  have hi := invOf_fromBlocks₂₂_eq A U V D
  have hb : (fromBlocks A U V D)⁻¹.toBlocks₁₁ = (A - U * ⅟D * V)⁻¹ := by
    simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
      congrArg Matrix.toBlocks₁₁ hi
  rw [hb]
  exact isUnit_of_invertible _

/-- Every selected principal Green block is invertible for an arbitrary
exterior satisfying the actual escape-path condition. -/
theorem inverse_principal_isUnit (M : Matrix H H ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (p : H → Prop) [DecidablePred p] :
    IsUnit ((M⁻¹).submatrix (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)) := by
  let e := Equiv.sumCompl p
  let G := M.submatrix e e
  have huM := isUnit_of_reachesStrict M hoff hcol hreach
  have huG : IsUnit G := (Matrix.isUnit_submatrix_equiv e e).mpr huM
  have huD : IsUnit G.toBlocks₂₂ := by
    change IsUnit (M.submatrix (Subtype.val : {i // ¬p i} → H) (Subtype.val : {i // ¬p i} → H))
    exact principal_isUnit M hoff hcol hreach (fun i => ¬p i)
  have hG : IsUnit (fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂) := by
    rw [fromBlocks_toBlocks]
    exact huG
  have hi := inverse_block11_isUnit G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ huD hG
  rw [fromBlocks_toBlocks] at hi
  have he : G⁻¹.toBlocks₁₁ = (M⁻¹).submatrix
      (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H) := by
    dsimp [G]
    rw [inv_submatrix_equiv]
    rfl
  rw [he] at hi
  exact hi

/-- Selected labels need only be distinct; they need not enumerate all hidden
vertices or form a connected induced subgraph. -/
theorem inverse_selected_isUnit {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix H H ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, 0 ≤ ∑ i, M i j) (hreach : ReachesStrict M)
    (f : J → H) (hf : Function.Injective f) :
    IsUnit ((M⁻¹).submatrix f f) := by
  classical
  let p : H → Prop := fun i => i ∈ Set.range f
  let _ : Fintype {i // p i} := Subtype.fintype p
  let e : J ≃ {i // p i} := Equiv.ofInjective f hf
  have hu := inverse_principal_isUnit M hoff hcol hreach p
  have he := (Matrix.isUnit_submatrix_equiv (A := (M⁻¹).submatrix
    (Subtype.val : {i // p i} → H) (Subtype.val : {i // p i} → H)) e e).mpr hu
  exact he

/-- Only the selected local spokes need nonzero returns. Remote vertices can
have zero direct return to the sensor. -/
theorem scaled_inverse_selected_isUnit {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix H H ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, 0 ≤ ∑ i, M i j) (hreach : ReachesStrict M)
    (f : J → H) (hf : Function.Injective f) (d : H → ℝ)
    (hd : ∀ i, d (f i) ≠ 0) :
    IsUnit ((diagonal d * M⁻¹).submatrix f f) := by
  have hD : IsUnit (diagonal (fun i : J => d (f i))) := by
    apply isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hd i))
  have he : (diagonal d * M⁻¹).submatrix f f =
      diagonal (fun i : J => d (f i)) * (M⁻¹).submatrix f f := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
  rw [he]
  exact hD.mul (inverse_selected_isUnit M hoff hcol hreach f hf)

/-- Full positive-transition paths to the sensor suffice; a direct sensor
return at every hidden vertex is not required. This converts actual full
network reachability into the exact killed-block hypothesis. -/
theorem killed_reachesStrict {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcols : ∀ j, ∑ i, L i j = 0)
    (hroot : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0) :
    ReachesStrict (L.submatrix Fin.succ Fin.succ) := by
  have helper : ∀ a, Relation.ReflTransGen (fun i j => L j i < 0) a 0 →
      ∀ i : Fin n, a = i.succ → ∃ j : Fin n,
      Relation.ReflTransGen (fun i j : Fin n => L j.succ i.succ < 0) i j ∧
      L 0 j.succ < 0 := by
    intro a hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro i hi
      exact (Fin.succ_ne_zero i hi.symm).elim
    | @head a c hac hcb ih =>
      intro i hi
      rcases Fin.eq_zero_or_eq_succ c with hc | ⟨k, hc⟩
      · refine ⟨i, .refl, ?_⟩
        simpa [hi, hc] using hac
      · obtain ⟨j, hkj, hj⟩ := ih k hc
        refine ⟨j, hkj.head ?_, hj⟩
        simpa [hi, hc] using hac
  intro i
  obtain ⟨j, hp, hj⟩ := helper i.succ (hroot i) i rfl
  refine ⟨j, hp, ?_⟩
  have hc := hcols j.succ
  rw [Fin.sum_univ_succ] at hc
  change 0 < ∑ k : Fin n, L k.succ j.succ
  linarith

/-- Actual killed operator prerequisites in the source's coordinates, under
only signs, conservation and paths to the sensor. For a connected positive
bidirectional graph, these paths are the ordinary graph-connectivity paths. -/
theorem physical_killed_prerequisites {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcols : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hroot : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0) :
    let S := L.submatrix Fin.succ Fin.succ
    IsUnit S ∧ (∀ i j, 0 ≤ S⁻¹ i j) ∧
      (∀ (p : Fin n → Prop) (_ : DecidablePred p),
        IsUnit (S.submatrix (Subtype.val : {i // p i} → Fin n) (Subtype.val : {i // p i} → Fin n)) ∧
        IsUnit ((S⁻¹).submatrix (Subtype.val : {i // p i} → Fin n)
          (Subtype.val : {i // p i} → Fin n))) := by
  dsimp only
  have hs : ∀ i j : Fin n, i ≠ j → L.submatrix Fin.succ Fin.succ i j ≤ 0 := by
    intro i j hij
    exact hoff i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))
  have hc : ∀ j : Fin n, 0 ≤ ∑ i : Fin n, L.submatrix Fin.succ Fin.succ i j := by
    intro j
    have hh := hcols j.succ
    rw [Fin.sum_univ_succ] at hh
    have hn := hoff 0 j.succ (Fin.succ_ne_zero j).symm
    change 0 ≤ ∑ i : Fin n, L i.succ j.succ
    linarith
  have hr := killed_reachesStrict L hcols hroot
  exact ⟨isUnit_of_reachesStrict _ hs hc hr, inverse_nonneg _ hs hc hr,
    fun p _ => ⟨principal_isUnit _ hs hc hr p, inverse_principal_isUnit _ hs hc hr p⟩⟩

end CXS61.PartialGreen
