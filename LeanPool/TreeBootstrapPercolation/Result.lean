/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified for Lean Pool's toolchain and module layout.
module

public import LeanPool.TreeBootstrapPercolation.Definitions
public import LeanPool.TreeBootstrapPercolation.Basic
public import LeanPool.TreeBootstrapPercolation.Lifting
public import LeanPool.TreeBootstrapPercolation.Ladder
import Mathlib.Tactic.NormNum

/-! # Quadratic lower bounds for tree bootstrap percolation -/

@[expose] public section

namespace FMS2311C83

/-- Main constructive theorem (Links 1 + 2 + 3): for every pair of coprime integers `m, k ≥ 3`,
there exists a tree `T` on `t = 60 m + 336 k` vertices such that for every `n ≥ t`, there is an
`n`-vertex starting graph `G` with exact `T`-bootstrap running time `⌊m k / 2⌋` (and hence
`⌊m k / 2⌋ ≤ maxRuntime T n`). -/
theorem quadratic_tree_bootstrap {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (hcop : Nat.Coprime m k) :
    ∃ T : SimpleGraph (Fin (60 * m + 336 * k)),
      T.IsTree ∧
      ∀ n : ℕ, 60 * m + 336 * k ≤ n →
        (∃ G : SimpleGraph (Fin n), runningTime T G = (m * k) / 2) ∧
        (m * k) / 2 ≤ maxRuntime T n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  let F₀ : SimpleGraph (CoreVert m k) := ladderTree m k
  let G₀ : SimpleGraph (CoreVert m k) := ladderState m k 0
  have hF₀_tree : F₀.IsTree := isTree_ladderTree hm hk
  let U := LiftVert (CoreVert m k) coreColor
  let F : SimpleGraph U := liftGraph coreColor F₀
  let H₀ : SimpleGraph U := liftGraph coreColor G₀
  have hF_tree : F.IsTree := isTree_attachLeaves _ hF₀_tree
  have hf_card : Fintype.card U = 15 * m + 84 * k := card_liftCoreVert m k
  have hF_iter : ∀ i : ℕ, bootstrapIter F H₀ i = liftGraph coreColor (ladderState m k i) := by
    intro i
    rw [bootstrapIter_liftGraph coreColor F₀ G₀ ladderTree_has_neighbor i,
      coloredBootstrapIter_ladder hm hk i]
  let L : ℕ := (m * k) / 2
  have hmk_ge : 9 ≤ m * k := Nat.mul_le_mul hm hk
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hF_ne : bootstrapIter F H₀ (L - 1) ≠ bootstrapIter F H₀ L := by
    rw [hF_iter (L - 1), hF_iter L, ne_eq, liftGraph_inj]
    exact ladderState_ne_before_half hm hk hcop
  have hF_eq : bootstrapIter F H₀ L = bootstrapIter F H₀ (L + 1) := by
    rw [hF_iter L, hF_iter (L + 1)]
    exact congrArg (liftGraph coreColor) (ladderState_eq_at_half hm hk hcop)
  have hτ_F : runningTime F H₀ = L :=
    runningTime_eq_of_ne_of_eq hL_pos hF_ne hF_eq
  let t : ℕ := 60 * m + 336 * k
  let V_T := CoronaVert U
  let T_raw : SimpleGraph V_T := coronaTree F
  have hT_raw_tree : T_raw.IsTree := isTree_attachLeaves _ hF_tree
  have hT_card : Fintype.card V_T = t := by
    dsimp [V_T, t]
    rw [card_coronaVert, hf_card]
    omega
  let eT : V_T ≃ Fin t := Fintype.equivFinOfCardEq hT_card
  let T : SimpleGraph (Fin t) := T_raw.comap eT.symm
  have hT_tree : T.IsTree := isTree_comap_symm eT T_raw hT_raw_tree
  refine ⟨T, hT_tree, ?_⟩
  intro n hn
  let f : ℕ := 15 * m + 84 * k
  let W := Fin (n - f)
  have hW : 3 * Fintype.card U ≤ Fintype.card W := by
    dsimp [W, f]
    rw [hf_card, Fintype.card_fin]
    omega
  let G_raw : SimpleGraph (U ⊕ W) := coronaHost W H₀
  have hτ_raw : runningTime T_raw G_raw = L := by
    dsimp [T_raw, G_raw]
    rw [runningTime_corona F H₀ hW, hτ_F]
  have hG_card : Fintype.card (U ⊕ W) = n := by
    dsimp [W, f]
    rw [Fintype.card_sum, hf_card, Fintype.card_fin]
    omega
  let eG : U ⊕ W ≃ Fin n := Fintype.equivFinOfCardEq hG_card
  let G : SimpleGraph (Fin n) := G_raw.comap eG.symm
  have hτ_G : runningTime T G = L := by
    dsimp [T, G]
    rw [runningTime_comap_symm eT eG T_raw G_raw, hτ_raw]
  refine ⟨⟨G, hτ_G⟩, ?_⟩
  change L ≤ maxRuntime T n
  rw [← hτ_G]
  exact le_maxRuntime T G

theorem not_treeBootstrapConjecture : ¬ TreeBootstrapConjecture := by
  intro hconj
  have hcop : Nat.Coprime 1399 233 := by
    have hsplit : 1399 = 1 + 6 * 233 := by norm_num
    rw [hsplit]
    exact (Nat.coprime_add_mul_right_left 1 233 6).mpr (Nat.coprime_one_left 233)
  obtain ⟨T, hT_tree, hT_slow⟩ :=
    quadratic_tree_bootstrap (m := 1399) (k := 233) (by norm_num) (by norm_num) hcop
  let t : ℕ := 60 * 1399 + 336 * 233
  obtain ⟨N₀, hN₀⟩ := hconj t
  let n : ℕ := max N₀ t
  have hub : maxRuntime T n ≤ t - 1 :=
    hN₀ n (Nat.le_max_left N₀ t) T hT_tree
  have hlb : (1399 * 233) / 2 ≤ maxRuntime T n :=
    (hT_slow n (Nat.le_max_right N₀ t)).2
  have hbad : (1399 * 233) / 2 ≤ t - 1 := le_trans hlb hub
  dsimp [t] at hbad
  omega

/-- The Boolean answer from the original challenge for the eventual linear-bound conjecture. -/
def answer : Bool := false

theorem main_target :
    if answer then TreeBootstrapConjecture else ¬ TreeBootstrapConjecture := by
  change if false then TreeBootstrapConjecture else ¬ TreeBootstrapConjecture
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact not_treeBootstrapConjecture

end FMS2311C83
