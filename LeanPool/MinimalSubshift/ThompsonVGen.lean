/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MinimalSubshift.Defs
public import LeanPool.MinimalSubshift.ThompsonVBase
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Fintype.Card

-- Modified by Lean Pool contributors for this port.

/-! # Finite and normal generation of Thompson's group V -/

@[expose] public section

namespace MinimalSubshift

/-!
### Part 1: Binary Trees, Prefix Codes, and Six Generators (Upstream `ThompsonVGen.lean`)
-/

lemma getElem_congr_coll {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) {k : ℕ}
    (hk₁ : k < L₁.length) (hk₂ : k < L₂.length) :
    L₁[k]'hk₁ = L₂[k]'hk₂ := by
  subst h; rfl

lemma getElem_congr_idx {α : Type*} (L : List α) {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) :
    L[i]'hi = L[j]'hj := by
  subst h; rfl

/-- A finite full binary tree encoding a prefix partition. -/
inductive BinTree : Type
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree

/-- The left-to-right list of leaf words of a full binary tree. -/
def BinTree.leaves : BinTree → List (List Bool)
  | .leaf => [[]]
  | .node l r => l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·)

/-- The number of leaves in a full binary tree. -/
def BinTree.numLeaves (t : BinTree) : ℕ :=
  t.leaves.length

@[simp] lemma BinTree.numLeaves_leaf : BinTree.leaf.numLeaves = 1 := rfl

@[simp] lemma BinTree.numLeaves_node (l r : BinTree) :
    (BinTree.node l r).numLeaves = l.numLeaves + r.numLeaves := by
  simp [BinTree.numLeaves, BinTree.leaves]

lemma BinTree.numLeaves_pos (t : BinTree) : 1 ≤ t.numLeaves := by
  induction t with
  | leaf => decide
  | node l r ihl ihr => simp; omega

lemma BinTree.getElem_leaves_node_left (l r : BinTree) {k : ℕ} (hk : k < l.leaves.length)
    (hk_tot : k < (BinTree.node l r).leaves.length) :
    (BinTree.node l r).leaves[k]'hk_tot = false :: (l.leaves[k]'hk) := by
  simp only [BinTree.leaves]
  rw [List.getElem_append_left (by simp [hk]), List.getElem_map]

lemma BinTree.getElem_leaves_node_right (l r : BinTree) {k : ℕ} (hk : l.leaves.length ≤ k)
    (hk_tot : k < (BinTree.node l r).leaves.length) :
    (BinTree.node l r).leaves[k]'hk_tot =
      true :: (r.leaves[k - l.leaves.length]'(by simp [BinTree.leaves] at hk_tot; omega)) := by
  simp only [BinTree.leaves]
  rw [List.getElem_append_right (by simp [hk]), List.getElem_map]
  simp

/-- The full binary trie in which every leaf has the same depth. -/
def fullTree : ℕ → BinTree
  | 0 => .leaf
  | n + 1 => .node (fullTree n) (fullTree n)

lemma fullTree_leaf_length (n : ℕ) {u : List Bool} (hu : u ∈ (fullTree n).leaves) :
    u.length = n := by
  induction n generalizing u with
  | zero =>
    simp only [fullTree, BinTree.leaves, List.mem_singleton] at hu
    simp [hu]
  | succ n ih =>
    simp only [fullTree, BinTree.leaves, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih hw]

/-- The canonical right-branching tree with a prescribed number of leaves. -/
def rightCombTree : ℕ → BinTree
  | 0 => .leaf
  | 1 => .leaf
  | n + 2 => .node .leaf (rightCombTree (n + 1))

lemma rightCombTree_succ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    rightCombTree (n + 1) = .node .leaf (rightCombTree n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

lemma rightCombTree_numLeaves {n : ℕ} (hn : 1 ≤ n) : (rightCombTree n).numLeaves = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      rw [rightCombTree_succ_of_pos (by omega), BinTree.numLeaves_node, BinTree.numLeaves_leaf,
        ih (by omega)]
      omega

lemma rightCombTree_leaves_length {n : ℕ} (hn : 1 ≤ n) :
    (rightCombTree n).leaves.length = n :=
  rightCombTree_numLeaves hn

/-- Each Cantor point matches exactly one of the listed prefixes. -/
def IsCompleteCode (A : List (List Bool)) : Prop :=
  ∀ ξ : Cantor, ∃! i : Fin A.length, matchPrefix (A[i.val]'i.isLt) ξ ≠ none

lemma isCompleteCode_leaves (t : BinTree) : IsCompleteCode t.leaves := by
  induction t with
  | leaf =>
    intro ξ
    refine ⟨⟨0, by simp [BinTree.leaves]⟩, ?_, ?_⟩
    · change matchPrefix [] ξ ≠ none
      simp [matchPrefix]
    · intro j _
      apply Fin.ext
      have hlt := j.isLt
      simp [BinTree.leaves] at hlt
      omega
  | node l r ihl ihr =>
    intro ξ
    cases h0 : ξ 0
    · obtain ⟨i₀, hi₀, huniq⟩ := ihl (btail ξ)
      let idx : Fin (BinTree.node l r).leaves.length :=
        ⟨i₀.val, by simp [BinTree.leaves]; omega⟩
      have hget : (BinTree.node l r).leaves[idx.val]'idx.isLt =
          false :: (l.leaves[i₀.val]'i₀.isLt) :=
        BinTree.getElem_leaves_node_left l r i₀.isLt idx.isLt
      refine ⟨idx, ?_, ?_⟩
      · change matchPrefix ((BinTree.node l r).leaves[idx.val]'idx.isLt) ξ ≠ none
        rw [hget]
        simp [matchPrefix, h0, hi₀]
      · intro j hj
        change matchPrefix ((BinTree.node l r).leaves[j.val]'j.isLt) ξ ≠ none at hj
        by_cases hj_lt : j.val < l.leaves.length
        · rw [BinTree.getElem_leaves_node_left l r hj_lt j.isLt] at hj
          simp only [matchPrefix, h0, BEq.rfl, ↓reduceIte] at hj
          have heq := huniq ⟨j.val, hj_lt⟩ hj
          exact Fin.ext (by dsimp only [idx]; rw [← heq])
        · rw [BinTree.getElem_leaves_node_right l r (Nat.le_of_not_lt hj_lt) j.isLt] at hj
          simp [matchPrefix, h0] at hj
    · obtain ⟨i₁, hi₁, huniq⟩ := ihr (btail ξ)
      let idx : Fin (BinTree.node l r).leaves.length :=
        ⟨l.leaves.length + i₁.val, by simp [BinTree.leaves]⟩
      have hget : (BinTree.node l r).leaves[idx.val]'idx.isLt =
          true :: (r.leaves[i₁.val]'i₁.isLt) := by
        rw [BinTree.getElem_leaves_node_right l r (Nat.le_add_right _ _) idx.isLt]
        congr 1
        exact getElem_congr_idx r.leaves (Nat.add_sub_cancel_left _ _) _ i₁.isLt
      refine ⟨idx, ?_, ?_⟩
      · change matchPrefix ((BinTree.node l r).leaves[idx.val]'idx.isLt) ξ ≠ none
        rw [hget]
        simp [matchPrefix, h0, hi₁]
      · intro j hj
        change matchPrefix ((BinTree.node l r).leaves[j.val]'j.isLt) ξ ≠ none at hj
        by_cases hj_lt : j.val < l.leaves.length
        · rw [BinTree.getElem_leaves_node_left l r hj_lt j.isLt] at hj
          simp [matchPrefix, h0] at hj
        · have hj_ge : l.leaves.length ≤ j.val := Nat.le_of_not_lt hj_lt
          have hj_lt_r : j.val - l.leaves.length < r.leaves.length := by
            have htot := j.isLt; simp [BinTree.leaves] at htot; omega
          rw [BinTree.getElem_leaves_node_right l r hj_ge j.isLt] at hj
          simp only [matchPrefix, h0, BEq.rfl, ↓reduceIte] at hj
          have heq := huniq ⟨j.val - l.leaves.length, hj_lt_r⟩ hj
          have hval : j.val - l.leaves.length = i₁.val := congrArg Fin.val heq
          apply Fin.ext
          change j.val = l.leaves.length + i₁.val
          omega

/-- Apply the bijection of leaves of two prefix codes, preserving the associated tails. -/
noncomputable def mkVFun (A B : List (List Bool)) (hA : IsCompleteCode A)
    (hLen : A.length = B.length) (ξ : Cantor) : Cantor :=
  let i : Fin A.length := Classical.choose (hA ξ).exists
  prepend (B[i.val]'(hLen ▸ i.isLt)) (dropPrefixN (A[i.val]'i.isLt).length ξ)

lemma mkVFun_prepend (A B : List (List Bool)) (hA : IsCompleteCode A)
    (hLen : A.length = B.length) (k : ℕ) (hk : k < A.length) (η : Cantor) :
    mkVFun A B hA hLen (prepend (A[k]'hk) η) = prepend (B[k]'(hLen ▸ hk)) η := by
  dsimp only [mkVFun]
  let ξ := prepend (A[k]'hk) η
  have hmatch : matchPrefix (A[k]'hk) ξ ≠ none := by simp [ξ]
  have hi_eq : Classical.choose (hA ξ).exists = ⟨k, hk⟩ :=
    (hA ξ).unique (Classical.choose_spec (hA ξ).exists) hmatch
  have hval : (Classical.choose (hA ξ).exists).val = k := congrArg Fin.val hi_eq
  simp only [ξ, hval, dropPrefixN_prepend]

/-- The Thompson permutation corresponding to a bijection of two tree leaf lists. -/
noncomputable def mkV (A B : List (List Bool)) (hA : IsCompleteCode A) (hB : IsCompleteCode B)
    (hLen : A.length = B.length) : ↥V := by
  refine ⟨{
    toFun := mkVFun A B hA hLen
    invFun := mkVFun B A hB hLen.symm
    left_inv := fun ξ => by
      let i : Fin A.length := Classical.choose (hA ξ).exists
      have hi : matchPrefix (A[i.val]'i.isLt) ξ ≠ none := Classical.choose_spec (hA ξ).exists
      have hξ : prepend (A[i.val]'i.isLt) (dropPrefixN (A[i.val]'i.isLt).length ξ) = ξ :=
        matchPrefix_eq_some_dropPrefixN hi
      conv_lhs => rw [← hξ]
      rw [mkVFun_prepend A B hA hLen i.val i.isLt,
          mkVFun_prepend B A hB hLen.symm i.val (hLen ▸ i.isLt)]
      exact hξ
    right_inv := fun ξ => by
      let j : Fin B.length := Classical.choose (hB ξ).exists
      have hj : matchPrefix (B[j.val]'j.isLt) ξ ≠ none := Classical.choose_spec (hB ξ).exists
      have hξ : prepend (B[j.val]'j.isLt) (dropPrefixN (B[j.val]'j.isLt).length ξ) = ξ :=
        matchPrefix_eq_some_dropPrefixN hj
      conv_lhs => rw [← hξ]
      rw [mkVFun_prepend B A hB hLen.symm j.val j.isLt,
          mkVFun_prepend A B hA hLen j.val (hLen.symm ▸ j.isLt)]
      exact hξ
  }, ?_⟩
  let N : ℕ := (A.map List.length).foldr max 0
  refine ⟨N, fun w hw => ?_⟩
  let ξ₀ : Cantor := prepend w (fun _ => false)
  let i : Fin A.length := Classical.choose (hA ξ₀).exists
  have hi : matchPrefix (A[i.val]'i.isLt) ξ₀ ≠ none := Classical.choose_spec (hA ξ₀).exists
  have hi_len : (A[i.val]'i.isLt).length ≤ N := by
    apply le_foldr_max
    exact List.mem_map.mpr ⟨A[i.val]'i.isLt, List.getElem_mem i.isLt, rfl⟩
  obtain ⟨η₀, hη₀⟩ := matchPrefix_ne_none_iff.mp hi
  obtain ⟨hw_eq, _⟩ := prepend_eq_prepend_of_le (hw ▸ hi_len) hη₀
  refine ⟨(B[i.val]'(hLen ▸ i.isLt)) ++ w.drop (A[i.val]'i.isLt).length, fun η => ?_⟩
  change mkVFun A B hA hLen (prepend w η) = _
  conv_lhs => rw [hw_eq, prepend_append]
  rw [mkVFun_prepend A B hA hLen i.val i.isLt, prepend_append]

lemma mkV_prepend (A B : List (List Bool)) (hA : IsCompleteCode A) (hB : IsCompleteCode B)
    (hLen : A.length = B.length) (k : ℕ) (hk : k < A.length) (η : Cantor) :
    (mkV A B hA hB hLen).val (prepend (A[k]'hk) η) = prepend (B[k]'(hLen ▸ hk)) η :=
  mkVFun_prepend A B hA hLen k hk η

lemma v_eq_of_prepend_complete {A : List (List Bool)} (hA : IsCompleteCode A) {g₁ g₂ : ↥V}
    (h : ∀ (k : ℕ) (hk : k < A.length) (η : Cantor),
      g₁.val (prepend (A[k]'hk) η) = g₂.val (prepend (A[k]'hk) η)) :
    g₁ = g₂ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  let i : Fin A.length := Classical.choose (hA ξ).exists
  have hi : matchPrefix (A[i.val]'i.isLt) ξ ≠ none := Classical.choose_spec (hA ξ).exists
  rw [← matchPrefix_eq_some_dropPrefixN hi]
  exact h i.val i.isLt _

/-- The canonical leaf-order-preserving map from the right comb to a given tree. -/
noncomputable def fTree (t : BinTree) : ↥V :=
  mkV (rightCombTree t.numLeaves).leaves t.leaves
    (isCompleteCode_leaves _) (isCompleteCode_leaves _)
    (rightCombTree_leaves_length t.numLeaves_pos)

lemma fTree_prepend (t : BinTree) (k : ℕ) (hk : k < t.leaves.length) (η : Cantor) :
    (fTree t).val (prepend ((rightCombTree t.numLeaves).leaves[k]'(by
      rw [rightCombTree_leaves_length t.numLeaves_pos]; exact hk)) η) =
      prepend (t.leaves[k]'hk) η :=
  mkV_prepend _ _ _ _ _ k _ η

lemma fTree_leaf : fTree .leaf = 1 := by
  apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree 1))
  intro k hk η
  have hk0 : k = 0 := by simp [rightCombTree, BinTree.leaves] at hk; omega
  subst hk0
  exact fTree_prepend .leaf 0 (by simp [BinTree.leaves]) η

lemma fTree_node_leaf (r : BinTree) : fTree (.node .leaf r) = ι₁ (fTree r) := by
  have hn : 1 ≤ r.numLeaves := r.numLeaves_pos
  have hnum : (BinTree.node .leaf r).numLeaves = r.numLeaves + 1 := by
    simp [Nat.add_comm]
  have hrc_eq : rightCombTree (BinTree.node .leaf r).numLeaves =
      BinTree.node .leaf (rightCombTree r.numLeaves) := by
    rw [hnum, rightCombTree_succ_of_pos hn]
  apply v_eq_of_prepend_complete
    (isCompleteCode_leaves (rightCombTree (BinTree.node .leaf r).numLeaves))
  intro k hk η
  have hk_nr : k < (BinTree.node .leaf r).leaves.length := by
    rwa [rightCombTree_leaves_length (BinTree.numLeaves_pos _)] at hk
  rw [fTree_prepend (.node .leaf r) k hk_nr η]
  by_cases hk0 : k = 0
  · subst hk0
    have hdom : (rightCombTree (BinTree.node .leaf r).numLeaves).leaves[0]'hk = [false] := by
      rw [getElem_congr_coll (congrArg BinTree.leaves hrc_eq) hk (by simp [BinTree.leaves]),
        BinTree.getElem_leaves_node_left .leaf _ (by simp [BinTree.leaves])]
      rfl
    have hran : (BinTree.node .leaf r).leaves[0]'hk_nr = [false] := by
      rw [BinTree.getElem_leaves_node_left .leaf r (by simp [BinTree.leaves]) hk_nr]
      rfl
    rw [hdom, hran, iota1_apply]
    rfl
  · have hk_pos : 1 ≤ k := by omega
    have hk_sub : k - 1 < r.leaves.length := by
      simp [BinTree.leaves] at hk_nr; omega
    have hk_sub_rc : k - 1 < (rightCombTree r.numLeaves).leaves.length := by
      rw [rightCombTree_leaves_length hn]; exact hk_sub
    have hdom : (rightCombTree (BinTree.node .leaf r).numLeaves).leaves[k]'hk =
        true :: ((rightCombTree r.numLeaves).leaves[k - 1]'hk_sub_rc) := by
      have hk' : k < (BinTree.node .leaf (rightCombTree r.numLeaves)).leaves.length := by
        simp [BinTree.leaves]; omega
      rw [getElem_congr_coll (congrArg BinTree.leaves hrc_eq) hk hk',
        BinTree.getElem_leaves_node_right .leaf _ (by simpa [BinTree.leaves] using hk_pos) hk']
      congr 1
    have hran : (BinTree.node .leaf r).leaves[k]'hk_nr =
        true :: (r.leaves[k - 1]'hk_sub) := by
      rw [BinTree.getElem_leaves_node_right .leaf r (by simpa [BinTree.leaves] using hk_pos) hk_nr]
      congr 1
    rw [hdom, hran, prepend_cons, prepend_cons, iota1_apply]
    simp only [bcons_zero, BEq.rfl, ↓reduceIte, btail_bcons]
    rw [fTree_prepend r (k - 1) hk_sub η]

lemma x0_leaves_assoc (a b r : BinTree) (k : ℕ)
    (hk : k < (BinTree.node (.node a b) r).leaves.length) (η : Cantor) :
    x₀.val (prepend ((BinTree.node (.node a b) r).leaves[k]'hk) η) =
      prepend ((BinTree.node a (.node b r)).leaves[k]'(by
        simp [BinTree.leaves] at hk ⊢; omega)) η := by
  have hk2 : k < (BinTree.node a (.node b r)).leaves.length := by
    simp [BinTree.leaves] at hk ⊢; omega
  by_cases hka : k < a.leaves.length
  · have hkab : k < (BinTree.node a b).leaves.length := by simp [BinTree.leaves]; omega
    have h1 : (BinTree.node (.node a b) r).leaves[k]'hk = false :: false :: (a.leaves[k]'hka) := by
      rw [BinTree.getElem_leaves_node_left (.node a b) r hkab hk,
        BinTree.getElem_leaves_node_left a b hka hkab]
    have h2 : (BinTree.node a (.node b r)).leaves[k]'hk2 = false :: (a.leaves[k]'hka) :=
      BinTree.getElem_leaves_node_left a (.node b r) hka hk2
    rw [h1, h2, x0_apply]
    rfl
  · by_cases hkab : k < a.leaves.length + b.leaves.length
    · have hgea : a.leaves.length ≤ k := Nat.le_of_not_lt hka
      have hkab' : k < (BinTree.node a b).leaves.length := by simpa [BinTree.leaves] using hkab
      have hltb : k - a.leaves.length < b.leaves.length := by omega
      have hlt_br : k - a.leaves.length < (BinTree.node b r).leaves.length := by
        simp [BinTree.leaves]; omega
      have h1 : (BinTree.node (.node a b) r).leaves[k]'hk =
          false :: true :: (b.leaves[k - a.leaves.length]'hltb) := by
        rw [BinTree.getElem_leaves_node_left (.node a b) r hkab' hk,
          BinTree.getElem_leaves_node_right a b hgea hkab']
      have h2 : (BinTree.node a (.node b r)).leaves[k]'hk2 =
          true :: false :: (b.leaves[k - a.leaves.length]'hltb) := by
        rw [BinTree.getElem_leaves_node_right a (.node b r) hgea hk2,
          BinTree.getElem_leaves_node_left b r hltb hlt_br]
      rw [h1, h2, x0_apply]
      rfl
    · have hgeab : (BinTree.node a b).leaves.length ≤ k := by
        simp [BinTree.leaves]; omega
      have hgea : a.leaves.length ≤ k := by omega
      have hgeb : b.leaves.length ≤ k - a.leaves.length := by omega
      have hltr : k - (a.leaves.length + b.leaves.length) < r.leaves.length := by
        simp [BinTree.leaves] at hk; omega
      have hlt_br : k - a.leaves.length < (BinTree.node b r).leaves.length := by
        simp [BinTree.leaves]; omega
      have h1 : (BinTree.node (.node a b) r).leaves[k]'hk =
          true :: (r.leaves[k - (a.leaves.length + b.leaves.length)]'hltr) := by
        rw [BinTree.getElem_leaves_node_right (.node a b) r hgeab hk]
        congr 1
        exact getElem_congr_idx r.leaves (by simp [BinTree.leaves]) _ hltr
      have h2 : (BinTree.node a (.node b r)).leaves[k]'hk2 =
          true :: true :: (r.leaves[k - (a.leaves.length + b.leaves.length)]'hltr) := by
        rw [BinTree.getElem_leaves_node_right a (.node b r) hgea hk2,
          BinTree.getElem_leaves_node_right b r hgeb hlt_br]
        congr 2
        exact getElem_congr_idx r.leaves (Nat.sub_sub _ _ _) _ hltr
      rw [h1, h2, x0_apply]
      rfl

lemma fTree_node_node (a b r : BinTree) :
    fTree (.node (.node a b) r) = x₀⁻¹ * fTree (.node a (.node b r)) := by
  have heq : x₀ * fTree (.node (.node a b) r) = fTree (.node a (.node b r)) := by
    have hn_eq :
        (BinTree.node (.node a b) r).numLeaves = (BinTree.node a (.node b r)).numLeaves := by
      simp [Nat.add_assoc]
    apply v_eq_of_prepend_complete
      (isCompleteCode_leaves (rightCombTree (BinTree.node (.node a b) r).numLeaves))
    intro k hk η
    have hk1 : k < (BinTree.node (.node a b) r).leaves.length := by
      rwa [rightCombTree_leaves_length (BinTree.numLeaves_pos _)] at hk
    have hk2 : k < (BinTree.node a (.node b r)).leaves.length := by
      simp [BinTree.leaves] at hk1 ⊢; omega
    rw [V_mul_apply, fTree_prepend (.node (.node a b) r) k hk1 η, x0_leaves_assoc a b r k hk1 η]
    have hdom_eq :
        (rightCombTree (BinTree.node (.node a b) r).numLeaves).leaves[k]'hk =
        (rightCombTree (BinTree.node a (.node b r)).numLeaves).leaves[k]'(by
          rw [← hn_eq]; exact hk) :=
      getElem_congr_coll (by rw [hn_eq]) hk (by rw [← hn_eq]; exact hk)
    rw [hdom_eq, fTree_prepend (.node a (.node b r)) k hk2 η]
  rw [← heq, inv_mul_cancel_left]

lemma fTree_mem_closure_SV (t : BinTree) : fTree t ∈ Subgroup.closure thompsonGeneratorSet := by
  suffices h : ∀ (n m : ℕ) (t : BinTree), t.numLeaves = n →
      (match t with | .leaf => 0 | .node l _ => l.numLeaves) = m →
      fTree t ∈ Subgroup.closure thompsonGeneratorSet by
    exact h t.numLeaves _ t rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro t hn hm
      cases t with
      | leaf =>
        rw [fTree_leaf]
        exact one_mem _
      | node l r =>
        cases l with
        | leaf =>
          rw [fTree_node_leaf]
          apply iota1_mem_closure_SV
          have hr_lt : r.numLeaves < n := by rw [← hn]; simp
          exact ihn r.numLeaves hr_lt _ r rfl rfl
        | node a b =>
          rw [fTree_node_node]
          apply mul_mem (inv_mem x0_mem_SV)
          have hb_pos : 1 ≤ b.numLeaves := b.numLeaves_pos
          have ha_lt : a.numLeaves < m := by rw [← hm]; simp; omega
          have hn' : (BinTree.node a (.node b r)).numLeaves = n := by
            rw [← hn]; simp [Nat.add_assoc]
          exact ihm a.numLeaves ha_lt (.node a (.node b r)) hn' rfl

/-- The prefix table permuting the leaves of the right comb. -/
def permCombList (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : List (List Bool) :=
  List.ofFn fun i : Fin n =>
    (rightCombTree n).leaves[(σ i).val]'((rightCombTree_leaves_length hn).symm ▸ (σ i).isLt)

lemma isCompleteCode_permCombList (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    IsCompleteCode (permCombList n hn σ) := by
  let R := (rightCombTree n).leaves
  have hR_len : R.length = n := rightCombTree_leaves_length hn
  intro ξ
  obtain ⟨j, hj, huniq⟩ := isCompleteCode_leaves (rightCombTree n) ξ
  have hj_n : j.val < n := by
    have h1 := j.isLt
    have h2 := rightCombTree_leaves_length hn
    omega
  let j_fin : Fin n := ⟨j.val, hj_n⟩
  let i₀ : Fin (permCombList n hn σ).length := ⟨(σ⁻¹ j_fin).val, by simp [permCombList]⟩
  have hB_i₀ : (permCombList n hn σ)[i₀.val]'i₀.isLt = R[j.val]'j.isLt := by
    have h1 : (permCombList n hn σ)[i₀.val]'i₀.isLt =
        R[(σ (σ⁻¹ j_fin)).val]'(hR_len.symm ▸ (σ (σ⁻¹ j_fin)).isLt) := by
      simp [permCombList, R, i₀]
    rw [h1]
    have h2 := perm_apply_inv_self σ j_fin
    exact getElem_congr_idx R (by rw [h2]) _ j.isLt
  refine ⟨i₀, ?_, ?_⟩
  · change matchPrefix ((permCombList n hn σ)[i₀.val]'i₀.isLt) ξ ≠ none
    rwa [hB_i₀]
  · intro k hk
    change matchPrefix ((permCombList n hn σ)[k.val]'k.isLt) ξ ≠ none at hk
    have hk_n : k.val < n := by simpa [permCombList] using k.isLt
    have hB_k : (permCombList n hn σ)[k.val]'k.isLt =
        R[(σ ⟨k.val, hk_n⟩).val]'(hR_len.symm ▸ (σ ⟨k.val, hk_n⟩).isLt) := by
      simp [permCombList, R]
    rw [hB_k] at hk
    have heq_j := huniq ⟨(σ ⟨k.val, hk_n⟩).val, hR_len.symm ▸ (σ ⟨k.val, hk_n⟩).isLt⟩ hk
    have hσ : σ ⟨k.val, hk_n⟩ = j_fin := Fin.ext (by dsimp only [j_fin]; rw [← heq_j])
    have hk_eq : (⟨k.val, hk_n⟩ : Fin n) = σ⁻¹ j_fin := by
      rw [← hσ, perm_inv_apply_self]
    exact Fin.ext (by dsimp only [i₀]; rw [← hk_eq])

/-- The Thompson element obtained by permuting leaves of the right comb. -/
noncomputable def permComb (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : ↥V :=
  mkV (rightCombTree n).leaves (permCombList n hn σ)
    (isCompleteCode_leaves _) (isCompleteCode_permCombList n hn σ)
    (by simp [permCombList, rightCombTree_leaves_length hn])

lemma permComb_prepend (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k < n) (η : Cantor) :
    (permComb n hn σ).val (prepend ((rightCombTree n).leaves[k]'(by
      rw [rightCombTree_leaves_length hn]; exact hk)) η) =
      prepend ((rightCombTree n).leaves[(σ ⟨k, hk⟩).val]'(by
        rw [rightCombTree_leaves_length hn]; exact (σ ⟨k, hk⟩).isLt)) η := by
  unfold permComb
  rw [mkV_prepend]
  simp [permCombList]

lemma permComb_mul (n : ℕ) (hn : 1 ≤ n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    permComb n hn (σ₁ * σ₂) = permComb n hn σ₁ * permComb n hn σ₂ := by
  apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree n))
  intro k hk η
  have hkn : k < n := by rwa [rightCombTree_leaves_length hn] at hk
  rw [V_mul_apply, permComb_prepend n hn (σ₁ * σ₂) k hkn η,
    permComb_prepend n hn σ₂ k hkn η,
    permComb_prepend n hn σ₁ (σ₂ ⟨k, hkn⟩).val (σ₂ ⟨k, hkn⟩).isLt η]
  rfl

lemma permComb_one (n : ℕ) (hn : 1 ≤ n) : permComb n hn 1 = 1 := by
  apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree n))
  intro k hk η
  have hkn : k < n := by rwa [rightCombTree_leaves_length hn] at hk
  rw [permComb_prepend n hn 1 k hkn η]
  rfl

lemma permComb_inv (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permComb n hn σ⁻¹ = (permComb n hn σ)⁻¹ := by
  apply mul_left_cancel (a := permComb n hn σ)
  rw [← permComb_mul, mul_inv_cancel, permComb_one, mul_inv_cancel]

lemma permComb_succ_fix_zero {n : ℕ} (hn : 1 ≤ n) (τ' : Equiv.Perm (Fin n)) :
    let σ : Equiv.Perm (Fin (n + 1)) := {
      toFun := Fin.cases 0 (fun k => (τ' k).succ)
      invFun := Fin.cases 0 (fun k => (τ'⁻¹ k).succ)
      left_inv := fun i => by refine Fin.cases rfl (fun k => ?_) i; simp
      right_inv := fun i => by refine Fin.cases rfl (fun k => ?_) i; simp
    }
    permComb (n + 1) (by omega) σ = ι₁ (permComb n hn τ') := by
  intro σ
  have hrc : rightCombTree (n + 1) = BinTree.node .leaf (rightCombTree n) :=
    rightCombTree_succ_of_pos hn
  apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree (n + 1)))
  intro k hk η
  have hkn1 : k < n + 1 := by rwa [rightCombTree_leaves_length (by omega)] at hk
  rw [permComb_prepend (n + 1) (by omega) σ k hkn1 η]
  by_cases hk0 : k = 0
  · subst hk0
    have hσ0 : (σ ⟨0, hkn1⟩).val = 0 := rfl
    have hk' : 0 < (BinTree.node .leaf (rightCombTree n)).leaves.length := by
      simp [BinTree.leaves]
    have hdom : (rightCombTree (n + 1)).leaves[0]'hk = [false] := by
      rw [getElem_congr_coll (congrArg BinTree.leaves hrc) hk hk',
        BinTree.getElem_leaves_node_left .leaf _ (by simp [BinTree.leaves]) hk']
      rfl
    have hran : (rightCombTree (n + 1)).leaves[(σ ⟨0, hkn1⟩).val]'(by
        rw [rightCombTree_leaves_length (by omega)]; exact (σ ⟨0, hkn1⟩).isLt) = [false] := by
      rw [getElem_congr_idx _ hσ0 _ hk, hdom]
    rw [hdom, hran, iota1_apply]
    rfl
  · have hk_pos : 1 ≤ k := by omega
    have hk_sub : k - 1 < n := by omega
    let j : Fin n := ⟨k - 1, hk_sub⟩
    have hkj : (⟨k, hkn1⟩ : Fin (n + 1)) = j.succ := by
      apply Fin.ext; simp [j]; omega
    have hσk : σ ⟨k, hkn1⟩ = (τ' j).succ := by rw [hkj]; rfl
    have hk' : k < (BinTree.node .leaf (rightCombTree n)).leaves.length := by
      rw [← hrc]; exact hk
    have hdom : (rightCombTree (n + 1)).leaves[k]'hk =
        true :: ((rightCombTree n).leaves[k - 1]'(by
          rw [rightCombTree_leaves_length hn]; exact hk_sub)) := by
      rw [getElem_congr_coll (congrArg BinTree.leaves hrc) hk hk',
        BinTree.getElem_leaves_node_right .leaf _ (by simpa [BinTree.leaves] using hk_pos) hk']
      congr 1
    have hpos2 : (BinTree.leaf.leaves).length ≤ (σ ⟨k, hkn1⟩).val := by
      rw [hσk]; simp [BinTree.leaves]
    have hk_σ' : (σ ⟨k, hkn1⟩).val < (BinTree.node .leaf (rightCombTree n)).leaves.length := by
      rw [← hrc, rightCombTree_leaves_length (by omega)]; exact (σ ⟨k, hkn1⟩).isLt
    have hran : (rightCombTree (n + 1)).leaves[(σ ⟨k, hkn1⟩).val]'(by
        rw [rightCombTree_leaves_length (by omega)]; exact (σ ⟨k, hkn1⟩).isLt) =
        true :: ((rightCombTree n).leaves[(τ' j).val]'(by
          rw [rightCombTree_leaves_length hn]; exact (τ' j).isLt)) := by
      rw [getElem_congr_coll (congrArg BinTree.leaves hrc) _ hk_σ',
        BinTree.getElem_leaves_node_right .leaf _ hpos2 hk_σ']
      congr 1
      exact getElem_congr_idx (rightCombTree n).leaves (by rw [hσk]; simp [BinTree.leaves]) _ _
    rw [hdom, hran, prepend_cons, prepend_cons, iota1_apply]
    simp only [bcons_zero, BEq.rfl, ↓reduceIte, btail_bcons]
    rw [permComb_prepend n hn τ' (k - 1) hk_sub η]

lemma permComb_swap_0_1_eq_t1 {n : ℕ} (hn : 2 ≤ n) :
    permComb (n + 1) (by omega) (Equiv.swap (0 : Fin (n + 1)) (1 : Fin (n + 1))) = t₁ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hrc : rightCombTree (m + 3) = BinTree.node .leaf (.node .leaf (rightCombTree (m + 1))) := rfl
  apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree (m + 3)))
  intro k hk η
  have hkm : k < m + 3 := by rwa [rightCombTree_leaves_length (by omega)] at hk
  rw [permComb_prepend (m + 3) (by omega) _ k hkm η]
  have hk_0 : 0 < (rightCombTree (m + 3)).leaves.length := by
    rw [rightCombTree_leaves_length (by omega)]; omega
  have hk_1 : 1 < (rightCombTree (m + 3)).leaves.length := by
    rw [rightCombTree_leaves_length (by omega)]; omega
  have hleaf0 : (rightCombTree (m + 3)).leaves[0]'hk_0 = [false] := by
    have hk_0' : 0 < (BinTree.node .leaf (.node .leaf (rightCombTree (m + 1)))).leaves.length := by
      simp [BinTree.leaves]
    rw [getElem_congr_coll (congrArg BinTree.leaves hrc) hk_0 hk_0',
      BinTree.getElem_leaves_node_left .leaf _ (by simp [BinTree.leaves]) hk_0']
    rfl
  have hleaf1 : (rightCombTree (m + 3)).leaves[1]'hk_1 = [true, false] := by
    have hk_1' : 1 < (BinTree.node .leaf (.node .leaf (rightCombTree (m + 1)))).leaves.length := by
      simp [BinTree.leaves]
    rw [getElem_congr_coll (congrArg BinTree.leaves hrc) hk_1 hk_1',
      BinTree.getElem_leaves_node_right .leaf _ (by simp [BinTree.leaves]) hk_1']
    congr 1
  by_cases hk0 : k = 0
  · subst hk0
    have hsw_v : (Equiv.swap (0 : Fin (m + 3)) 1 ⟨0, hkm⟩).val = 1 :=
      congrArg Fin.val (Equiv.swap_apply_left (0 : Fin (m + 3)) 1)
    rw [hleaf0, getElem_congr_idx _ hsw_v _ hk_1, hleaf1, t1_apply]
    rfl
  · by_cases hk1 : k = 1
    · subst hk1
      have hsw_v : (Equiv.swap (0 : Fin (m + 3)) 1 ⟨1, hkm⟩).val = 0 :=
        congrArg Fin.val (Equiv.swap_apply_right (0 : Fin (m + 3)) 1)
      rw [hleaf1, getElem_congr_idx _ hsw_v _ hk_0, hleaf0, t1_apply]
      rfl
    · have hk2 : 2 ≤ k := by omega
      have hne0 : (⟨k, hkm⟩ : Fin (m + 3)) ≠ 0 := fun h => hk0 (congrArg Fin.val h)
      have hne1 : (⟨k, hkm⟩ : Fin (m + 3)) ≠ 1 := fun h => hk1 (congrArg Fin.val h)
      have hsw_v : (Equiv.swap (0 : Fin (m + 3)) 1 ⟨k, hkm⟩).val = k :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne0 hne1)
      rw [getElem_congr_idx _ hsw_v _ hk]
      have hdom : (rightCombTree (m + 3)).leaves[k]'hk =
          true :: true :: ((rightCombTree (m + 1)).leaves[k - 2]'(by
            rw [rightCombTree_leaves_length (by omega)]; omega)) := by
        have hk' :
            k < (BinTree.node .leaf (.node .leaf (rightCombTree (m + 1)))).leaves.length := by
          rw [← hrc]; exact hk
        rw [getElem_congr_coll (congrArg BinTree.leaves hrc) hk hk',
          BinTree.getElem_leaves_node_right .leaf _ (by simp [BinTree.leaves]; omega) hk']
        congr 1
        rw [BinTree.getElem_leaves_node_right .leaf _ (by simp [BinTree.leaves]; omega)]
        congr 1
      rw [hdom, t1_apply]
      rfl

lemma permComb_mem_closure_SV (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permComb n hn σ ∈ Subgroup.closure thompsonGeneratorSet := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hσ : σ = 1 := by
        ext x
        have hx := x.isLt
        have hσx := (σ x).isLt
        omega
      rw [hσ, permComb_one]
      exact one_mem _
    | succ k =>
      cases k with
      | zero =>
        -- n = 2
        by_cases h0 : σ 0 = 0
        · have hσ : σ = 1 := by
            ext ⟨vx, hvx⟩
            have hv2 : vx = 0 ∨ vx = 1 := by omega
            rcases hv2 with rfl | rfl
            · exact congrArg Fin.val h0
            · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
              rw [h0] at hne
              have hne_v : (σ 1).val ≠ 0 := fun h => hne (Fin.ext h)
              have hlt := (σ 1).isLt
              change (σ 1).val = 1
              omega
          rw [hσ, permComb_one]; exact one_mem _
        · have h01 : σ 0 = 1 := by
            apply Fin.ext
            have hne_v : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
            have hlt := (σ 0).isLt
            change (σ 0).val = 1
            omega
          have hσ : σ = Equiv.swap 0 1 := by
            ext ⟨vx, hvx⟩
            have hv2 : vx = 0 ∨ vx = 1 := by omega
            rcases hv2 with rfl | rfl
            · exact congrArg Fin.val h01
            · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
              rw [h01] at hne
              have hne_v : (σ 1).val ≠ 1 := fun h => hne (Fin.ext h)
              have hlt := (σ 1).isLt
              change (σ 1).val = 0
              omega
          rw [hσ]
          have htau : permComb 2 (by omega) (Equiv.swap 0 1) = τ := by
            apply v_eq_of_prepend_complete (isCompleteCode_leaves (rightCombTree 2))
            intro idx hidx η
            have h2 : idx = 0 ∨ idx = 1 := by
              simp [rightCombTree, BinTree.leaves] at hidx; omega
            rcases h2 with rfl | rfl
            · rw [permComb_prepend 2 (by omega) _ 0 (by omega) η, tau_apply]; rfl
            · rw [permComb_prepend 2 (by omega) _ 1 (by omega) η, tau_apply]; rfl
          rw [htau]; exact tau_mem_SV
      | succ r =>
        -- n = r + 3 ≥ 3
        have hfix : ∀ ρ : Equiv.Perm (Fin (r + 3)), ρ 0 = 0 →
            permComb (r + 3) (by omega) ρ ∈ Subgroup.closure thompsonGeneratorSet := by
          intro ρ hρ0
          let τ' : Equiv.Perm (Fin (r + 2)) := {
            toFun := fun j => (ρ j.succ).pred (by
              intro h
              exact Fin.succ_ne_zero j (ρ.injective (h.trans hρ0.symm)))
            invFun := fun j => (ρ⁻¹ j.succ).pred (by
              intro h
              have h0' : ρ 0 = j.succ := by
                have := congrArg ρ h
                simpa [perm_apply_inv_self] using this.symm
              exact Fin.succ_ne_zero j (h0'.symm.trans hρ0))
            left_inv := fun j => by simp [perm_inv_apply_self]
            right_inv := fun j => by simp
          }
          have hρ_eq : ρ = {
            toFun := Fin.cases 0 (fun j => (τ' j).succ)
            invFun := Fin.cases 0 (fun j => (τ'⁻¹ j).succ)
            left_inv := fun i => by refine Fin.cases rfl (fun j => ?_) i; simp
            right_inv := fun i => by
              refine Fin.cases rfl (fun j => ?_) i
              simp
          } := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · exact congrArg Fin.val hρ0
            · simp [τ']
          rw [hρ_eq, permComb_succ_fix_zero (by omega) τ']
          exact iota1_mem_closure_SV (ih (by omega) τ')
        by_cases hσ0 : σ 0 = 0
        · exact hfix σ hσ0
        · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hσ0
          let s_a : Equiv.Perm (Fin (r + 3)) := Equiv.swap 0 1
          let s_b : Equiv.Perm (Fin (r + 3)) := Equiv.swap 1 j.succ
          have hsa_mem :
              permComb (r + 3) (by omega) s_a ∈ Subgroup.closure thompsonGeneratorSet := by
            rw [permComb_swap_0_1_eq_t1 (n := r + 2) (by omega)]
            exact t1_mem_SV
          have h0_ne_1 : (0 : Fin (r + 3)) ≠ 1 := by
            intro h
            have hv : (0 : ℕ) = 1 := congrArg Fin.val h
            omega
          have hsb0 : s_b 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0_ne_1 (Fin.succ_ne_zero j).symm
          have hsb_mem : permComb (r + 3) (by omega) s_b ∈ Subgroup.closure thompsonGeneratorSet :=
            hfix s_b hsb0
          let ρ := s_a * (s_b * σ)
          have hρ0 : ρ 0 = 0 := by simp [ρ, s_a, s_b, hj]
          have hρ_mem : permComb (r + 3) (by omega) ρ ∈ Subgroup.closure thompsonGeneratorSet :=
            hfix ρ hρ0
          have hσ_eq : σ = s_b⁻¹ * (s_a⁻¹ * ρ) := by simp [ρ]
          rw [hσ_eq, permComb_mul, permComb_mul, permComb_inv, permComb_inv]
          exact mul_mem (inv_mem hsb_mem) (mul_mem (inv_mem hsa_mem) hρ_mem)

lemma equiv_of_completeCode_inj {A B : List (List Bool)}
    (hA : IsCompleteCode A) (hB : IsCompleteCode B)
    (f : Fin A.length → Fin B.length) (hf_inj : Function.Injective f)
    (hf_eq : ∀ i : Fin A.length, A[i.val]'i.isLt = B[(f i).val]'(f i).isLt) :
    ∃ e : Fin A.length ≃ Fin B.length, ∀ i : Fin A.length, A[i.val]'i.isLt =
        B[(e i).val]'(e i).isLt := by
  have hf_surj : Function.Surjective f := by
    intro j
    let ξ := prepend (B[j.val]'j.isLt) (fun _ => false)
    obtain ⟨i, hi, _⟩ := hA ξ
    have hmatch_fi : matchPrefix (B[(f i).val]'(f i).isLt) ξ ≠ none := by
      rwa [← hf_eq i]
    have hmatch_j : matchPrefix (B[j.val]'j.isLt) ξ ≠ none := by simp [ξ]
    exact ⟨i, (hB ξ).unique hmatch_fi hmatch_j⟩
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_eq⟩

private lemma exists_binTree_of_nil_mem {B : List (List Bool)} (hB : IsCompleteCode B)
    (i₀ : Fin B.length) (hi₀ : B[i₀.val]'i₀.isLt = []) :
    ∃ (t : BinTree) (e : Fin B.length ≃ Fin t.leaves.length),
      ∀ i : Fin B.length, B[i.val]'i.isLt = t.leaves[(e i).val]'(e i).isLt := by
  have hall_eq : ∀ j : Fin B.length, j = i₀ := by
    intro j
    let ξ := prepend (B[j.val]'j.isLt) (fun _ => false)
    have hm_j : matchPrefix (B[j.val]'j.isLt) ξ ≠ none := by simp [ξ]
    have hm_i : matchPrefix (B[i₀.val]'i₀.isLt) ξ ≠ none := by rw [hi₀]; simp [matchPrefix]
    exact (hB ξ).unique hm_j hm_i
  let f : Fin B.length → Fin BinTree.leaf.leaves.length :=
    fun _ => ⟨0, by simp [BinTree.leaves]⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ _ => (hall_eq j₁).trans (hall_eq j₂).symm
  obtain ⟨e, he⟩ := equiv_of_completeCode_inj hB (isCompleteCode_leaves .leaf) f hf_inj
    (fun i => by rw [hall_eq i, hi₀]; rfl)
  exact ⟨.leaf, e, he⟩

lemma exists_binTree_of_isCompleteCode :
    ∀ (M : ℕ) (B : List (List Bool)),
      (∀ u ∈ B, u.length ≤ M) → IsCompleteCode B →
      ∃ (t : BinTree) (e : Fin B.length ≃ Fin t.leaves.length),
        ∀ i : Fin B.length, B[i.val]'i.isLt = t.leaves[(e i).val]'(e i).isLt := by
  intro M
  induction M with
  | zero =>
    intro B hM hB
    obtain ⟨i, _, _⟩ := hB (fun _ => false)
    exact exists_binTree_of_nil_mem hB i
      (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hM _ (List.getElem_mem i.isLt))))
  | succ m ih =>
    intro B hM hB
    by_cases h_has_nil : ∃ i₀ : Fin B.length, B[i₀.val]'i₀.isLt = []
    · obtain ⟨i, hi⟩ := h_has_nil
      exact exists_binTree_of_nil_mem hB i hi
    · push Not at h_has_nil
      let P₀ : Fin B.length → Bool := fun i => (B[i.val]'i.isLt).head? == some false
      let P₁ : Fin B.length → Bool := fun i => (B[i.val]'i.isLt).head? == some true
      have hP_part : ∀ i : Fin B.length, P₁ i = !P₀ i := by
        intro i
        rcases hBi : B[i.val]'i.isLt with _ | ⟨b, tl⟩
        · exact False.elim (h_has_nil i hBi)
        · cases b <;> simp [P₀, P₁, hBi]
      let L₀ : List (Fin B.length) := (List.finRange B.length).filter P₀
      let L₁ : List (Fin B.length) := (List.finRange B.length).filter P₁
      let B₀ : List (List Bool) := L₀.map fun i => (B[i.val]'i.isLt).tail
      let B₁ : List (List Bool) := L₁.map fun i => (B[i.val]'i.isLt).tail
      have hB_cons : ∀ i : Fin B.length,
          B[i.val]'i.isLt = (if P₀ i then false else true) :: (B[i.val]'i.isLt).tail := by
        intro i
        rcases hBi : B[i.val]'i.isLt with _ | ⟨b, tl⟩
        · exact False.elim (h_has_nil i hBi)
        · cases b <;> simp [P₀, hBi]
      have hM₀ : ∀ u ∈ B₀, u.length ≤ m := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        have hlen := hM (B[i.val]'i.isLt) (List.getElem_mem i.isLt)
        rcases hBi : B[i.val]'i.isLt with _ | ⟨b, tl⟩
        · exact False.elim (h_has_nil i hBi)
        · simp [hBi] at hlen ⊢; omega
      have hM₁ : ∀ u ∈ B₁, u.length ≤ m := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        have hlen := hM (B[i.val]'i.isLt) (List.getElem_mem i.isLt)
        rcases hBi : B[i.val]'i.isLt with _ | ⟨b, tl⟩
        · exact False.elim (h_has_nil i hBi)
        · simp [hBi] at hlen ⊢; omega
      have hL₀_nodup : L₀.Nodup := (List.nodup_finRange _).filter _
      have hL₁_nodup : L₁.Nodup := (List.nodup_finRange _).filter _
      have hB₀_code : IsCompleteCode B₀ := by
        intro η
        obtain ⟨i, hi, huniq⟩ := hB (bcons false η)
        have hP₀i : P₀ i = true := by
          cases hp : P₀ i
          · rw [hB_cons i, hp] at hi; simp [matchPrefix] at hi
          · rfl
        have hi_mem : i ∈ L₀ := List.mem_filter.mpr ⟨List.mem_finRange i, hP₀i⟩
        obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.getElem_of_mem hi_mem
        let idx₀ : Fin B₀.length := ⟨k₀, by simp [B₀, hk₀_lt]⟩
        have hget₀ : B₀[idx₀.val]'idx₀.isLt = (B[i.val]'i.isLt).tail := by simp [B₀, idx₀, hk₀_eq]
        have hi_tail : matchPrefix (B[i.val]'i.isLt).tail η ≠ none := by
          rw [hB_cons i, hP₀i] at hi; simpa [matchPrefix] using hi
        refine ⟨idx₀, ?_, ?_⟩
        · change matchPrefix (B₀[idx₀.val]'idx₀.isLt) η ≠ none
          rwa [hget₀]
        · intro k hk
          change matchPrefix (B₀[k.val]'k.isLt) η ≠ none at hk
          have hk_lt : k.val < L₀.length := by simpa [B₀] using k.isLt
          let j := L₀[k.val]'hk_lt
          have hP₀j : P₀ j = true := (List.mem_filter.mp (List.getElem_mem hk_lt)).2
          have hget_k : B₀[k.val]'k.isLt = (B[j.val]'j.isLt).tail := by simp [B₀, j]
          rw [hget_k] at hk
          have hj_match : matchPrefix (B[j.val]'j.isLt) (bcons false η) ≠ none := by
            rw [hB_cons j, hP₀j]; simpa [matchPrefix] using hk
          have hji : j = i := huniq j hj_match
          have hk_eq : k.val = k₀ :=
            (List.Nodup.getElem_inj_iff hL₀_nodup).mp (hji.trans hk₀_eq.symm)
          exact Fin.ext hk_eq
      have hB₁_code : IsCompleteCode B₁ := by
        intro η
        obtain ⟨i, hi, huniq⟩ := hB (bcons true η)
        have hP₀i : P₀ i = false := by
          cases hp : P₀ i
          · rfl
          · rw [hB_cons i, hp] at hi; simp [matchPrefix] at hi
        have hP₁i : P₁ i = true := by rw [hP_part, hP₀i]; rfl
        have hi_mem : i ∈ L₁ := List.mem_filter.mpr ⟨List.mem_finRange i, hP₁i⟩
        obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := List.getElem_of_mem hi_mem
        let idx₁ : Fin B₁.length := ⟨k₁, by simp [B₁, hk₁_lt]⟩
        have hget₁ : B₁[idx₁.val]'idx₁.isLt = (B[i.val]'i.isLt).tail := by simp [B₁, idx₁, hk₁_eq]
        have hi_tail : matchPrefix (B[i.val]'i.isLt).tail η ≠ none := by
          rw [hB_cons i, hP₀i] at hi; simpa [matchPrefix] using hi
        refine ⟨idx₁, ?_, ?_⟩
        · change matchPrefix (B₁[idx₁.val]'idx₁.isLt) η ≠ none
          rwa [hget₁]
        · intro k hk
          change matchPrefix (B₁[k.val]'k.isLt) η ≠ none at hk
          have hk_lt : k.val < L₁.length := by simpa [B₁] using k.isLt
          let j := L₁[k.val]'hk_lt
          have hP₁j : P₁ j = true := (List.mem_filter.mp (List.getElem_mem hk_lt)).2
          have hP₀j : P₀ j = false := by
            cases hb : P₀ j
            · rfl
            · have hpj := hP_part j
              rw [hP₁j, hb] at hpj
              cases hpj
          have hget_k : B₁[k.val]'k.isLt = (B[j.val]'j.isLt).tail := by simp [B₁, j]
          rw [hget_k] at hk
          have hj_match : matchPrefix (B[j.val]'j.isLt) (bcons true η) ≠ none := by
            rw [hB_cons j, hP₀j]; simpa [matchPrefix] using hk
          have hji : j = i := huniq j hj_match
          have hk_eq : k.val = k₁ :=
            (List.Nodup.getElem_inj_iff hL₁_nodup).mp (hji.trans hk₁_eq.symm)
          exact Fin.ext hk_eq
      obtain ⟨t₀, e₀, ht₀⟩ := ih B₀ hM₀ hB₀_code
      obtain ⟨t₁, e₁, ht₁⟩ := ih B₁ hM₁ hB₁_code
      classical
      let f₀ : ∀ (i : Fin B.length), P₀ i = true → Fin B₀.length := fun i h =>
        let hmem : i ∈ L₀ := List.mem_filter.mpr ⟨List.mem_finRange i, h⟩
        ⟨Classical.choose (List.getElem_of_mem hmem),
          by simp [B₀, (Classical.choose_spec (List.getElem_of_mem hmem)).1]⟩
      let f₁ : ∀ (i : Fin B.length), P₁ i = true → Fin B₁.length := fun i h =>
        let hmem : i ∈ L₁ := List.mem_filter.mpr ⟨List.mem_finRange i, h⟩
        ⟨Classical.choose (List.getElem_of_mem hmem),
          by simp [B₁, (Classical.choose_spec (List.getElem_of_mem hmem)).1]⟩
      let f : Fin B.length → Fin (BinTree.node t₀ t₁).leaves.length := fun i =>
        if h : P₀ i = true then
          ⟨(e₀ (f₀ i h)).val, by simp [BinTree.leaves]; omega⟩
        else
          have hP₀_f : P₀ i = false := Bool.eq_false_iff.mpr h
          have h1 : P₁ i = true := by rw [hP_part, hP₀_f]; rfl
          ⟨t₀.leaves.length + (e₁ (f₁ i h1)).val, by simp [BinTree.leaves]⟩
      have hf_eq : ∀ i : Fin B.length,
          B[i.val]'i.isLt = (BinTree.node t₀ t₁).leaves[(f i).val]'(f i).isLt := by
        intro i
        by_cases h : P₀ i = true
        · have hfi : (f i).val = (e₀ (f₀ i h)).val := by
            change (if h' : P₀ i = true then (⟨(e₀ (f₀ i h')).val, _⟩ : Fin _) else _).val = _
            rw [dite_eq_left h]
          have hrhs : (BinTree.node t₀ t₁).leaves[(f i).val]'(f i).isLt =
              false :: (t₀.leaves[(e₀ (f₀ i h)).val]'(e₀ (f₀ i h)).isLt) := by
            have hlt : (e₀ (f₀ i h)).val < (BinTree.node t₀ t₁).leaves.length := by
              simp [BinTree.leaves]; omega
            rw [getElem_congr_idx _ hfi (f i).isLt hlt,
              BinTree.getElem_leaves_node_left t₀ t₁ (e₀ (f₀ i h)).isLt hlt]
          have hmem₀ : i ∈ L₀ := List.mem_filter.mpr ⟨List.mem_finRange i, h⟩
          have hk := Classical.choose_spec (List.getElem_of_mem hmem₀)
          have hB₀_val : B₀[(f₀ i h).val]'(f₀ i h).isLt = (B[i.val]'i.isLt).tail := by
            dsimp only [B₀, f₀]
            rw [List.getElem_map, hk.2]
          rw [hrhs, ← ht₀ (f₀ i h), hB₀_val, hB_cons i, h]
          rfl
        · have hP₀_f : P₀ i = false := Bool.eq_false_iff.mpr h
          have h1 : P₁ i = true := by rw [hP_part, hP₀_f]; rfl
          have hfi : (f i).val = t₀.leaves.length + (e₁ (f₁ i h1)).val := by
            dsimp only [f]
            rw [dite_eq_right h]
          have hrhs : (BinTree.node t₀ t₁).leaves[(f i).val]'(f i).isLt =
              true :: (t₁.leaves[(e₁ (f₁ i h1)).val]'(e₁ (f₁ i h1)).isLt) := by
            have hlt :
                t₀.leaves.length + (e₁ (f₁ i h1)).val < (BinTree.node t₀ t₁).leaves.length := by
              simp [BinTree.leaves]
            rw [getElem_congr_idx _ hfi (f i).isLt hlt,
              BinTree.getElem_leaves_node_right t₀ t₁ (Nat.le_add_right _ _) hlt]
            congr 1
            exact getElem_congr_idx t₁.leaves (Nat.add_sub_cancel_left _ _) _ _
          have hmem₁ : i ∈ L₁ := List.mem_filter.mpr ⟨List.mem_finRange i, h1⟩
          have hk := Classical.choose_spec (List.getElem_of_mem hmem₁)
          have hB₁_val : B₁[(f₁ i h1).val]'(f₁ i h1).isLt = (B[i.val]'i.isLt).tail := by
            dsimp only [B₁, f₁]
            rw [List.getElem_map, hk.2]
          rw [hrhs, ← ht₁ (f₁ i h1), hB₁_val, hB_cons i, hP₀_f]
          rfl
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ hfeq
        have hBi_eq : B[i₁.val]'i₁.isLt = B[i₂.val]'i₂.isLt := by
          rw [hf_eq i₁, hf_eq i₂]
          exact getElem_congr_idx _ (congrArg Fin.val hfeq) _ _
        let ξ := prepend (B[i₁.val]'i₁.isLt) (fun _ => false)
        have hm₁ : matchPrefix (B[i₁.val]'i₁.isLt) ξ ≠ none := by simp [ξ]
        have hm₂ : matchPrefix (B[i₂.val]'i₂.isLt) ξ ≠ none := by rw [← hBi_eq]; exact hm₁
        exact (hB ξ).unique hm₁ hm₂
      obtain ⟨e, he⟩ := equiv_of_completeCode_inj hB (isCompleteCode_leaves (.node t₀ t₁))
        f hf_inj hf_eq
      exact ⟨.node t₀ t₁, e, he⟩

/-- Thompson's group `V` is generated by the six-element set `thompsonGeneratorSet`
(Le's upstream Lean file `ThompsonVGen.lean`, `closure_SV_eq_top`). -/
theorem closure_SV_eq_top : Subgroup.closure thompsonGeneratorSet = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨N, hN⟩ := g.property
  classical
  let tA := fullTree N
  have htA_len : ∀ i : Fin tA.leaves.length, (tA.leaves[i.val]'i.isLt).length = N :=
    fun i => fullTree_leaf_length N (List.getElem_mem i.isLt)
  let B : List (List Bool) :=
    List.ofFn fun i : Fin tA.leaves.length =>
      Classical.choose (hN (tA.leaves[i.val]'i.isLt) (htA_len i))
  have hB_spec : ∀ (k : ℕ) (hk : k < tA.leaves.length) (η : Cantor),
      g.val (prepend (tA.leaves[k]'hk) η) =
        prepend (B[k]'(by simpa only [B, List.length_ofFn] using hk)) η := by
    intro k hk η
    simpa [B] using Classical.choose_spec (hN (tA.leaves[k]'hk) (htA_len ⟨k, hk⟩)) η
  have hB_code : IsCompleteCode B := by
    intro ξ
    obtain ⟨i₀, hi₀, huniq⟩ := isCompleteCode_leaves tA (g⁻¹.val ξ)
    let j₀ : Fin B.length := ⟨i₀.val, by simp [B]⟩
    have hj₀_match : matchPrefix (B[j₀.val]'j₀.isLt) ξ ≠ none := by
      rw [matchPrefix_ne_none_iff]
      obtain ⟨η, hη⟩ := matchPrefix_ne_none_iff.mp hi₀
      refine ⟨η, ?_⟩
      have h1 := hB_spec i₀.val i₀.isLt η
      change g.val (prepend (tA.leaves[i₀.val]'i₀.isLt) η) = prepend (B[j₀.val]'j₀.isLt) η at h1
      rw [← h1, hη, V_apply_inv_self]
    refine ⟨j₀, hj₀_match, ?_⟩
    intro j hj
    change matchPrefix (B[j.val]'j.isLt) ξ ≠ none at hj
    obtain ⟨η, hη⟩ := matchPrefix_ne_none_iff.mp hj
    have hj_tA : j.val < tA.leaves.length := by simpa [B] using j.isLt
    have h1 := hB_spec j.val hj_tA η
    have hpre : prepend (tA.leaves[j.val]'hj_tA) η = g⁻¹.val ξ := by
      apply g.val.injective
      rw [h1, hη, V_apply_inv_self]
    have hj'_match : matchPrefix (tA.leaves[j.val]'hj_tA) (g⁻¹.val ξ) ≠ none :=
      matchPrefix_ne_none_iff.mpr ⟨η, hpre⟩
    have heq := huniq ⟨j.val, hj_tA⟩ hj'_match
    exact Fin.ext (by dsimp only [j₀]; rw [← heq])
  let M : ℕ := (B.map List.length).foldr max 0
  have hB_le : ∀ u ∈ B, u.length ≤ M :=
    fun u hu => le_foldr_max (List.mem_map.mpr ⟨u, hu, rfl⟩)
  obtain ⟨tB, eB, heB⟩ := exists_binTree_of_isCompleteCode M B hB_le hB_code
  have hn : tA.numLeaves = tB.numLeaves := by
    have h1 : tA.leaves.length = B.length := by simp [B]
    have h2 : B.length = tB.leaves.length := by simpa using Fintype.card_congr eB
    exact h1.trans h2
  have hn_pos : 1 ≤ tA.numLeaves := tA.numLeaves_pos
  let σ : Equiv.Perm (Fin tA.numLeaves) :=
    ((finCongr (by simp [B, BinTree.numLeaves] : tA.numLeaves = B.length)).trans eB).trans
      (finCongr hn.symm)
  have hg_eq : g = fTree tB * permComb tA.numLeaves hn_pos σ * (fTree tA)⁻¹ := by
    apply v_eq_of_prepend_complete (isCompleteCode_leaves tA)
    intro k hk η
    rw [hB_spec k hk η]
    have hinv : (fTree tA)⁻¹.val (prepend (tA.leaves[k]'hk) η) =
        prepend ((rightCombTree tA.numLeaves).leaves[k]'(by
          rw [rightCombTree_leaves_length hn_pos]; exact hk)) η := by
      apply (fTree tA).val.injective
      rw [V_apply_inv_self, fTree_prepend tA k hk η]
    rw [V_mul_apply, V_mul_apply, hinv, permComb_prepend tA.numLeaves hn_pos σ k hk η]
    have hσ_lt : (σ ⟨k, hk⟩).val < tB.leaves.length := by
      have hlt_A : (σ ⟨k, hk⟩).val < tA.numLeaves := (σ ⟨k, hk⟩).isLt
      have hn' : tA.numLeaves = tB.leaves.length := hn
      omega
    have hrc_eq :
        (rightCombTree tA.numLeaves).leaves[(σ ⟨k, hk⟩).val]'(by
          rw [rightCombTree_leaves_length hn_pos]; exact (σ ⟨k, hk⟩).isLt) =
        (rightCombTree tB.numLeaves).leaves[(σ ⟨k, hk⟩).val]'(by
          rw [rightCombTree_leaves_length tB.numLeaves_pos]; exact hσ_lt) :=
      getElem_congr_coll (by rw [hn]) _ _
    rw [hrc_eq, fTree_prepend tB (σ ⟨k, hk⟩).val hσ_lt η]
    have hkB : k < B.length := by simpa only [B, List.length_ofFn] using hk
    have hσ_val : (σ ⟨k, hk⟩).val = (eB ⟨k, hkB⟩).val := rfl
    rw [getElem_congr_idx tB.leaves hσ_val hσ_lt (eB ⟨k, hkB⟩).isLt, ← heB ⟨k, hkB⟩]
  rw [hg_eq]
  exact mul_mem (mul_mem (fTree_mem_closure_SV tB) (permComb_mem_closure_SV _ hn_pos σ))
    (inv_mem (fTree_mem_closure_SV tA))

lemma fg_V : Group.FG ↥V := by
  rw [Group.fg_iff]
  exact ⟨thompsonGeneratorSet, closure_SV_eq_top, List.finite_toSet thompsonGenerators⟩

instance countable_V : Countable ↥V := by
  obtain ⟨S, hcl, hfin⟩ := Group.fg_iff.mp fg_V
  classical
  let F : Finset ↥V := hfin.toFinset
  let f : Fin F.card → ↥V := fun i => (F.equivFin.symm i).val
  let φ : FreeGroup (Fin F.card) →* ↥V := FreeGroup.lift f
  have hsurj : Function.Surjective φ := by
    intro g
    have hg : g ∈ (⊤ : Subgroup ↥V) := trivial
    rw [← hcl] at hg
    refine Subgroup.closure_induction (fun s hs => ?_) ⟨1, map_one φ⟩
      (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨w₁ * w₂, by rw [map_mul, hw₁, hw₂]⟩)
      (fun _ _ ⟨w, hw⟩ => ⟨w⁻¹, by rw [map_inv, hw]⟩) hg
    have hsF : s ∈ F := hfin.mem_toFinset.mpr hs
    let idx : Fin F.card := F.equivFin ⟨s, hsF⟩
    refine ⟨FreeGroup.of idx, ?_⟩
    simp [φ, f, idx]
  have hsurj_mk :
      Function.Surjective (FreeGroup.mk : List (Fin F.card × Bool) → FreeGroup (Fin F.card)) :=
    Quot.exists_rep
  have : Countable (FreeGroup (Fin F.card)) := hsurj_mk.countable
  exact hsurj.countable

/-!
### Part 2: Stabilizer (Le, Lemma 2(3)) and Normal Closure (Upstream `ThompsonVGen.lean`)
-/

/-- The subgroup preserving the two first-level cylinders. -/
def H₀ : Subgroup ↥V where
  carrier := {h | ∀ η : Cantor, (h.val η) 0 = η 0}
  one_mem' _ := rfl
  mul_mem' {h₁ h₂} hh₁ hh₂ η := (hh₁ (h₂.val η)).trans (hh₂ η)
  inv_mem' {h} hh η := by
    have h1 : (h.val (h⁻¹.val η)) 0 = (h⁻¹.val η) 0 := hh (h⁻¹.val η)
    rw [V_apply_inv_self] at h1
    exact h1.symm

@[simp] lemma mem_H0_iff {h : ↥V} : h ∈ H₀ ↔ ∀ η : Cantor, (h.val η) 0 = η 0 := Iff.rfl

/-- The two embedded lists of Thompson generators for the first-level stabilizer. -/
def stabilizerGenerators : List ↥V := thompsonGenerators.map ι₀ ++ thompsonGenerators.map ι₁
/-- The set of generators of the first-level stabilizer. -/
def stabilizerGeneratorSet : Set ↥V := {h | h ∈ stabilizerGenerators}

lemma iota0_mem_H0 (g : ↥V) : ι₀ g ∈ H₀ := by
  intro η
  rw [iota0_apply]
  cases h0 : η 0 <;> simp [h0]

lemma iota1_mem_H0 (g : ↥V) : ι₁ g ∈ H₀ := by
  intro η
  rw [iota1_apply]
  cases h0 : η 0 <;> simp [h0]

/-- The cylinder stabilizer is generated by the two copies of the generators of `V`
acting on the first-level cylinders (Le, Lemma 2(3)). -/
theorem mem_H0_iff_mem_closure_S_H0 (h : ↥V) :
    h ∈ H₀ ↔ h ∈ Subgroup.closure stabilizerGeneratorSet := by
  constructor
  · intro hh
    have hh_fn : ∀ η : Cantor, (h.val η) 0 = η 0 := mem_H0_iff.mp hh
    have hh_inv : ∀ η : Cantor, (h⁻¹.val η) 0 = η 0 := mem_H0_iff.mp (H₀.inv_mem hh)
    let g₀_perm : Equiv.Perm Cantor := {
      toFun := fun η => btail (h.val (bcons false η))
      invFun := fun η => btail (h⁻¹.val (bcons false η))
      left_inv := fun η => by
        have h0 : (h.val (bcons false η)) 0 = false := hh_fn (bcons false η)
        have hcons : bcons false (btail (h.val (bcons false η))) = h.val (bcons false η) := by
          have := bcons_head_tail (h.val (bcons false η))
          rwa [h0] at this
        dsimp only
        rw [hcons, V_inv_apply_self, btail_bcons]
      right_inv := fun η => by
        have h0 : (h⁻¹.val (bcons false η)) 0 = false := hh_inv (bcons false η)
        have hcons : bcons false (btail (h⁻¹.val (bcons false η))) = h⁻¹.val (bcons false η) := by
          have := bcons_head_tail (h⁻¹.val (bcons false η))
          rwa [h0] at this
        dsimp only
        rw [hcons, V_apply_inv_self, btail_bcons]
    }
    have hg₀_V : IsV g₀_perm := by
      obtain ⟨N, hN⟩ := h.property
      refine ⟨N, fun w hw => ?_⟩
      obtain ⟨v, hv⟩ := isV_at_mono (Nat.le_succ N) hN (false :: w) (by simp [hw])
      cases v with
      | nil =>
        exfalso
        have h1 := congrFun (hv (fun _ => true)) 0
        have hlhs : (h.val (prepend (false :: w) (fun _ => true))) 0 = false :=
          hh_fn (prepend (false :: w) (fun _ => true))
        rw [hlhs] at h1
        exact Bool.false_ne_true h1
      | cons b v' =>
        refine ⟨v', fun η => ?_⟩
        change btail (h.val (prepend (false :: w) η)) = prepend v' η
        rw [hv η]
        rfl
    let g₁_perm : Equiv.Perm Cantor := {
      toFun := fun η => btail (h.val (bcons true η))
      invFun := fun η => btail (h⁻¹.val (bcons true η))
      left_inv := fun η => by
        have h0 : (h.val (bcons true η)) 0 = true := hh_fn (bcons true η)
        have hcons : bcons true (btail (h.val (bcons true η))) = h.val (bcons true η) := by
          have := bcons_head_tail (h.val (bcons true η))
          rwa [h0] at this
        dsimp only
        rw [hcons, V_inv_apply_self, btail_bcons]
      right_inv := fun η => by
        have h0 : (h⁻¹.val (bcons true η)) 0 = true := hh_inv (bcons true η)
        have hcons : bcons true (btail (h⁻¹.val (bcons true η))) = h⁻¹.val (bcons true η) := by
          have := bcons_head_tail (h⁻¹.val (bcons true η))
          rwa [h0] at this
        dsimp only
        rw [hcons, V_apply_inv_self, btail_bcons]
    }
    have hg₁_V : IsV g₁_perm := by
      obtain ⟨N, hN⟩ := h.property
      refine ⟨N, fun w hw => ?_⟩
      obtain ⟨v, hv⟩ := isV_at_mono (Nat.le_succ N) hN (true :: w) (by simp [hw])
      cases v with
      | nil =>
        exfalso
        have h1 := congrFun (hv (fun _ => false)) 0
        have hlhs : (h.val (prepend (true :: w) (fun _ => false))) 0 = true :=
          hh_fn (prepend (true :: w) (fun _ => false))
        rw [hlhs] at h1
        exact Bool.false_ne_true h1.symm
      | cons b v' =>
        refine ⟨v', fun η => ?_⟩
        change btail (h.val (prepend (true :: w) η)) = prepend v' η
        rw [hv η]
        rfl
    let g₀ : ↥V := ⟨g₀_perm, hg₀_V⟩
    let g₁ : ↥V := ⟨g₁_perm, hg₁_V⟩
    have hh_eq : h = ι₀ g₀ * ι₁ g₁ := by
      apply Subtype.ext; apply Equiv.ext; intro ξ
      rw [V_mul_apply, iota0_apply, iota1_apply]
      cases h0 : ξ 0
      · have hξ : bcons false (btail ξ) = ξ := by
          have := bcons_head_tail ξ; rwa [h0] at this
        have hbit : (h.val ξ) 0 = false := (hh_fn ξ).trans h0
        have heval : (if (if false == true then bcons true (g₁.val (btail ξ)) else ξ) 0 == false
            then bcons false (g₀.val (btail
              (if false == true then bcons true (g₁.val (btail ξ)) else ξ)))
            else if false == true then bcons true (g₁.val (btail ξ)) else ξ) =
            bcons false (btail (h.val (bcons false (btail ξ)))) := by
          simp [h0, g₀, g₀_perm]
        rw [heval, hξ]
        have := bcons_head_tail (h.val ξ)
        rw [hbit] at this
        exact this.symm
      · have hξ : bcons true (btail ξ) = ξ := by
          have := bcons_head_tail ξ; rwa [h0] at this
        have hbit : (h.val ξ) 0 = true := (hh_fn ξ).trans h0
        have heval : (if (if true == true then bcons true (g₁.val (btail ξ)) else ξ) 0 == false
            then bcons false (g₀.val (btail
              (if true == true then bcons true (g₁.val (btail ξ)) else ξ)))
            else if true == true then bcons true (g₁.val (btail ξ)) else ξ) =
            bcons true (btail (h.val (bcons true (btail ξ)))) := by
          simp [g₁, g₁_perm]
        rw [heval, hξ]
        have := bcons_head_tail (h.val ξ)
        rw [hbit] at this
        exact this.symm
    have hiota0_mem : ∀ g : ↥V, ι₀ g ∈ Subgroup.closure stabilizerGeneratorSet := by
      intro g
      have hg_top : g ∈ Subgroup.closure thompsonGeneratorSet := by rw [closure_SV_eq_top]; trivial
      have hle : Subgroup.closure thompsonGeneratorSet ≤
          (Subgroup.closure stabilizerGeneratorSet).comap ι₀ := by
        rw [Subgroup.closure_le]
        intro s hs
        apply Subgroup.subset_closure
        exact List.mem_append_left _ (List.mem_map_of_mem hs)
      exact hle hg_top
    have hiota1_mem : ∀ g : ↥V, ι₁ g ∈ Subgroup.closure stabilizerGeneratorSet := by
      intro g
      have hg_top : g ∈ Subgroup.closure thompsonGeneratorSet := by rw [closure_SV_eq_top]; trivial
      have hle : Subgroup.closure thompsonGeneratorSet ≤
          (Subgroup.closure stabilizerGeneratorSet).comap ι₁ := by
        rw [Subgroup.closure_le]
        intro s hs
        apply Subgroup.subset_closure
        exact List.mem_append_right _ (List.mem_map_of_mem hs)
      exact hle hg_top
    rw [hh_eq]
    exact mul_mem (hiota0_mem g₀) (hiota1_mem g₁)
  · have hle : Subgroup.closure stabilizerGeneratorSet ≤ H₀ := by
      rw [Subgroup.closure_le]
      intro h hh
      simp only [stabilizerGeneratorSet, stabilizerGenerators, Set.mem_ofPred_eq,
        List.mem_append, List.mem_map] at hh
      rcases hh with ⟨g, _, rfl⟩ | ⟨g, _, rfl⟩
      · exact iota0_mem_H0 g
      · exact iota1_mem_H0 g
    exact fun hh => hle hh

/-- The cycle on `00000`, `00010`, and `00001` normally generates `V`
(Le's upstream Lean file `ThompsonVGen.lean`, `normalClosure_c3_eq_top`).
Le's Proposition 4(3) uses simplicity of `V` for the analogous step with the cycle on
`000`, `010`, and `001`. -/
theorem normalClosure_c3_eq_top : Subgroup.normalClosure ({c₃} : Set ↥V) = ⊤ := by
  rw [eq_top_iff, ← closure_SV_eq_top, Subgroup.closure_le]
  have hx1_mem : x₁ ∈ Subgroup.normalClosure ({c₃} : Set ↥V) := by
    rw [← x1_eq_conj_c3, ← c3_eq_tbl]
    exact mul_mem (mul_mem (mul_mem (conj_c3_mem xOneConjugatorZero)
      (conj_c3_mem xOneConjugatorOne))
      (conj_c3_mem xOneConjugatorTwo)) (conj_c3_mem xOneConjugatorThree)
  intro s hs
  simp only [thompsonGeneratorSet, thompsonGenerators, Set.mem_ofPred_eq, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  change s ∈ Subgroup.normalClosure ({c₃} : Set ↥V)
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← x0_eq_conj_x1]
    exact mul_mem (Subgroup.normalClosure_normal.conj_mem _ hx1_mem rootSwapConjugator)
      (Subgroup.normalClosure_normal.conj_mem _ hx1_mem α₀)
  · exact hx1_mem
  · rw [← tau_eq_conj_c3, ← c3_eq_tbl]
    exact mul_mem (conj_c3_mem tauConjugatorZero) (conj_c3_mem tauConjugatorOne)
  · rw [← pi1_eq_conj_c3, ← c3_eq_tbl]
    exact mul_mem (conj_c3_mem piOneConjugatorZero) (conj_c3_mem piOneConjugatorOne)
  · rw [← t1_eq_conj_c3, ← c3_eq_tbl]
    exact mul_mem (conj_c3_mem tOneConjugatorZero) (conj_c3_mem tOneConjugatorOne)
  · rw [← s1_eq_conj_c3, ← c3_eq_tbl]
    exact mul_mem (conj_c3_mem sOneConjugatorZero) (conj_c3_mem sOneConjugatorOne)

end MinimalSubshift
