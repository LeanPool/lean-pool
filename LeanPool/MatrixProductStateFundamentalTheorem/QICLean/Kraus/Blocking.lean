/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Transfer

/-!
# Physical blocking of finite Kraus families

Blocking $L$ sites of a family $A = (A_i)_{i \in \iota}$ replaces the index set $\iota$ by the
words $w : \{0, \ldots, L - 1\} \to \iota$ of length $L$; the member at $w$ is the ordered
product $A_{w_0} \cdots A_{w_{L-1}}$. The definitions in this file evaluate words of blocks,
compare word spans before and after blocking, and identify the transfer map of the blocked
family with the $L$-th power of the transfer map.

## Main definitions

* `Kraus.block` groups products of $L$ matrices into one family indexed by words.

## Main results

* `Kraus.evalWord_block` evaluates a word of blocks as the concatenated word.
* `Kraus.block_block` blocks twice as blocking once.
* `Kraus.isNBlkInjective_iff_isInjective_block` identifies fixed-length spanning with
  injectivity of the blocked family.
* `Kraus.transferMap_block` the transfer map of the blocked family is the $L$-th power.
* `Kraus.wordSpan_block` identifies blocked word spans with the original word spans at the
  multiplied length.
* `Kraus.IsNormal.block` preserves normality under positive-length
  blocking.
* `Kraus.evalWord_replicate` evaluates a constant word as a matrix power.
-/

@[expose] public section

open scoped Matrix

namespace Kraus

section Block

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Blocking `L` sites: the family indexed by the words `w : Fin L → ι` of length `L`, whose
member at `w` is the ordered product of the letters of `w`. -/
def block (A : ι → Matrix n n ℂ) (L : ℕ) : (Fin L → ι) → Matrix n n ℂ :=
  fun w => evalWord A (List.ofFn w)

@[simp] theorem block_apply (A : ι → Matrix n n ℂ) (L : ℕ) (w : Fin L → ι) :
    block A L w = evalWord A (List.ofFn w) := rfl

/-- A word of blocks evaluates to the concatenated word. -/
theorem evalWord_block (A : ι → Matrix n n ℂ) (L : ℕ) (ws : List (Fin L → ι)) :
    evalWord (block A L) ws = evalWord A (ws.flatMap List.ofFn) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih, evalWord_append]

/-- A configuration of `N` blocks of length `L` evaluates to the configuration of `N * L`
sites in which site `k` carries letter `k mod L` of block `k / L`. -/
theorem evalWord_block_ofFn (A : ι → Matrix n n ℂ) (L N : ℕ) (σ : Fin N → Fin L → ι) :
    evalWord (block A L) (List.ofFn σ) =
      evalWord A (List.ofFn fun k : Fin (N * L) => σ k.divNat k.modNat) := by
  rw [evalWord_block, List.ofFn_mul, List.flatMap_def, List.map_ofFn]
  congr 2
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  have hlt : (i : ℕ) * L + j < N * L := by
    calc (i : ℕ) * L + j < (i + 1) * L := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ N * L := Nat.mul_le_mul_right _ i.isLt
  have hdiv : (Fin.divNat (⟨i * L + j, hlt⟩ : Fin (N * L))) = i := by
    ext
    rw [Fin.coe_divNat, Fin.val_mk, Nat.add_comm, Nat.add_mul_div_right _ _ (Fin.pos j),
      Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (Fin.modNat (⟨i * L + j, hlt⟩ : Fin (N * L))) = j := by
    ext; simp [Fin.modNat, Nat.mod_eq_of_lt j.isLt]
  simp [hdiv, hmod]

/-- Blocking `M` blocks of length `L` is blocking `M * L` sites. -/
theorem block_block (A : ι → Matrix n n ℂ) (L M : ℕ) (σ : Fin M → Fin L → ι) :
    block (block A L) M σ = block A (M * L) (fun k => σ k.divNat k.modNat) := by
  rw [block_apply, evalWord_block_ofFn, block_apply]

/-- Block injectivity at length `N` is injectivity of the family blocked at length `N`. -/
theorem isNBlkInjective_iff_isInjective_block (A : ι → Matrix n n ℂ) (N : ℕ) :
    IsNBlkInjective A N ↔ IsInjective (block A N) := Iff.rfl

/-- The one-letter span of a blocked family is the length-`L` word span of the
original family. -/
theorem wordSpan_block_one (A : ι → Matrix n n ℂ) (L : ℕ) :
    wordSpan (block A L) 1 = wordSpan A L := by
  rw [wordSpan_one]
  rfl

/-- Blocking identifies words of length `k` in the blocked family with words
of length `k * L` in the original family. -/
theorem wordSpan_block (A : ι → Matrix n n ℂ) (L k : ℕ) :
    wordSpan (block A L) k = wordSpan A (k * L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordSpan_succ, ih, wordSpan_block_one, ← wordSpan_add, Nat.succ_mul]

/-- Normality is preserved by blocking at a positive length. -/
theorem IsNormal.block {A : ι → Matrix n n ℂ}
    (hA : IsNormal A) {L : ℕ} (hL : 0 < L) :
    IsNormal (Kraus.block A L) := by
  obtain ⟨N, hNpos, hN⟩ := hA
  refine ⟨N, hNpos, ?_⟩
  change wordSpan (Kraus.block A L) N = ⊤
  rw [wordSpan_block]
  exact isNBlkInjective_of_le hNpos hN (Nat.le_mul_of_pos_right N hL)

/-- The transfer map of the family blocked at length `L` is the `L`-th power of the
transfer map. -/
theorem transferMap_block [Fintype ι] (A : ι → Matrix n n ℂ) (L : ℕ) :
    transferMap (block A L) = transferMap A ^ L := by
  classical
  induction L with
  | zero =>
      ext X : 1
      simp
  | succ L ih =>
      ext X : 1
      rw [pow_succ', mul_apply_eq_comp, ← ih]
      simp only [transferMap_apply, block_apply, List.ofFn_succ, evalWord_cons,
        Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul]
      rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => ι)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
      simp [Fin.consEquiv, Matrix.mul_assoc]

/-- Evaluating a repeated single-letter word gives a matrix power. -/
lemma evalWord_replicate (A : ι → Matrix n n ℂ) (i : ι) (L : ℕ) :
    evalWord A (List.replicate L i) = (A i) ^ L := by
  induction L with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, evalWord, ih, pow_succ']

end Block

end Kraus
