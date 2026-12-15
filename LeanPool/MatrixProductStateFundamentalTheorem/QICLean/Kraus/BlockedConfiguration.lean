/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Configurations of a blocked chain

Blocking $L$ consecutive sites of a chain of $N L$ sites over an alphabet $\iota$ gives a chain of
$N$ sites whose local labels are words of length $L$ over $\iota$. A configuration of the blocked
chain is the same as a configuration of the original chain: the blocked site $i$ carries the word
read on the original sites $i L, \ldots, i L + L - 1$.

## Main definitions

* `Kraus.blockConfigEquiv` identifies the configurations of $N$ blocks of length $L$ over an
  alphabet $\iota$ with the configurations of $N L$ sites.

## Main results

* `Kraus.blockConfigEquiv_apply`, `Kraus.ofFn_blockConfigEquiv`: an original site is read
  through the block containing it, and a configuration of blocks reads as their concatenation.

## References

* Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled
  pair states: concepts, symmetries, and theorems*, arXiv:1606.00608, lines 318–344 (physical
  blocking).
-/

@[expose] public section

namespace Kraus

/-- Configurations of `N` blocks of length `L` are configurations of `N * L` sites: the block
`i` carries the letters on the original sites `i * L + r`, `r < L`. This is the
configuration-level identification implicit in physical blocking; see arXiv:1606.00608,
lines 318–344. -/
noncomputable def blockConfigEquiv (ι : Type*) (N L : ℕ) :
    (Fin N → Fin L → ι) ≃ (Fin (N * L) → ι) :=
  (Equiv.curry (Fin N) (Fin L) ι).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))

/-- The original site `k` is read from block `k / L`, at position `k % L`
(through `finProdFinEquiv`). -/
theorem blockConfigEquiv_apply {ι : Type*} (N L : ℕ) (σ : Fin N → Fin L → ι)
    (k : Fin (N * L)) :
    blockConfigEquiv ι N L σ k = σ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp [blockConfigEquiv, Equiv.arrowCongr, Equiv.curry, Function.comp]

/-- Reading a configuration of blocks through `blockConfigEquiv` gives the concatenation of
the blocks. This is the word-level identification used in the blocking step of
arXiv:1606.00608, lines 318–344. -/
theorem ofFn_blockConfigEquiv {ι : Type*} (N L : ℕ) (σ : Fin N → Fin L → ι) :
    List.ofFn (blockConfigEquiv ι N L σ) = (List.ofFn σ).flatMap List.ofFn := by
  have hfun : blockConfigEquiv ι N L σ =
      fun k : Fin (N * L) => σ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
    funext (blockConfigEquiv_apply N L σ)
  rw [hfun, List.ofFn_mul, List.flatMap_def, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have hsymm : ∀ j : Fin L,
      finProdFinEquiv.symm
          (⟨(i : ℕ) * L + (j : ℕ),
            by
              calc
                (i : ℕ) * L + (j : ℕ) < ((i : ℕ) + 1) * L := by
                  have := j.isLt
                  rw [Nat.add_mul, Nat.one_mul]
                  omega
                _ ≤ N * L := Nat.mul_le_mul_right _ (by have := i.isLt; omega)⟩ :
            Fin (N * L)) = (i, j) := by
    intro j
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    change (i : ℕ) * L + (j : ℕ) = (j : ℕ) + L * (i : ℕ)
    rw [Nat.mul_comm L (i : ℕ), Nat.add_comm]
  simp only [hsymm]
  rfl

end Kraus
