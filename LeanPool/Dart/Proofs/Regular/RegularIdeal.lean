/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Regular ideals, and regularity by extension

`DartLean/Slop/Regular/VonNeumannRegular.lean` defines `IsVonNeumannRegular` for *rings* (unital).
    This
file adds the notion for a two-sided ideal `B`, viewed as a possibly non-unital ring, and the one
fact about it that the PCI development needs:

* `IsVonNeumannRegularIdeal B` — `∀ y ∈ B, ∃ x ∈ B, y * x * y = y`;
* `isVonNeumannRegular_of_quotient` — **if `B` is a regular ideal and `R ⧸ B` is a von Neumann
  regular ring, then `R` is a von Neumann regular ring.**  (Goodearl, *Von Neumann Regular Rings*,
  2nd ed., Lemma 1.3.)  The proof is the explicit "correction" formula: if `a - a * x * a ∈ B` and
  `b * y * b = b` for `b = a - a * x * a`, then
  `c = x + (1 - x * a) * y * (1 - a * x)` satisfies `a * c * a = a`.

This is exactly the piece of the Brown–McCoy theory that Faith, *When are proper cyclics
injective?*, Pacific J. Math. **45** (1973), Proposition 2 uses.  Faith invokes Brown–McCoy's
*maximal* regular ideal `M` and argues "if `A` is not regular then `M = 0`"; with
`isVonNeumannRegular_of_quotient` in hand no maximal regular ideal is needed — see
`DartLean/Slop/Injectivity/PCI.lean`.

## References

* K. R. Goodearl, *Von Neumann Regular Rings*, 2nd ed., Krieger, 1991, Lemma 1.3.
* B. Brown and N. H. McCoy, *The maximal regular ideal of a ring*, Proc. Amer. Math. Soc. **1**
  (1950), 165–171.
-/

@[expose] public section

namespace DartLean

universe u



section

variable {R : Type u} [Ring R]

/-- A two-sided ideal `B` of `R` is a **regular ideal** if it is von Neumann regular as a
(possibly non-unital) ring: every `y ∈ B` has a weak inverse *inside `B`*.

Note that `x ∈ B` is not a real restriction: if `y * x * y = y` for some `x : R` and `y ∈ B`, then
`x' = x * y * x` lies in `B` whenever `B` is a two-sided ideal, and `y * x' * y = y` as well
(`IsVonNeumannRegularIdeal.of_forall`). -/
def IsVonNeumannRegularIdeal (B : Ideal R) : Prop := ∀ y ∈ B, ∃ x ∈ B, y * x * y = y

/-- The membership requirement in `IsVonNeumannRegularIdeal` is automatic for a two-sided ideal:
replace a weak inverse `x` of `y ∈ B` by `x * y * x ∈ B`. -/
theorem IsVonNeumannRegularIdeal.of_forall {B : Ideal R} [B.IsTwoSided]
    (h : ∀ y ∈ B, ∃ x : R, y * x * y = y) : IsVonNeumannRegularIdeal B := by
  intro y hy
  obtain ⟨x, hx⟩ := h y hy
  refine ⟨x * y * x, ?_, ?_⟩
  · exact B.mul_mem_right x (B.mul_mem_left x hy)
  · calc y * (x * y * x) * y = (y * x * y) * (x * y) := by noncomm_ring
      _ = y * (x * y) := by rw [hx]
      _ = y * x * y := by rw [mul_assoc]
      _ = y := hx

/-- The whole ring is a regular ideal exactly when the ring is von Neumann regular. -/
theorem isVonNeumannRegularIdeal_top_iff :
    IsVonNeumannRegularIdeal (⊤ : Ideal R) ↔ IsVonNeumannRegular R := by
  constructor
  · intro h x
    obtain ⟨y, _, hy⟩ := h x Submodule.mem_top
    exact ⟨y, hy.symm⟩
  · intro h y _
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, Submodule.mem_top, hx.symm⟩

/-- **Regularity is closed under extensions** (Goodearl, *Von Neumann Regular Rings*, Lemma 1.3):
if the two-sided ideal `B` is a regular ideal and the quotient ring `R ⧸ B` is von Neumann
regular, then so is `R`.

Given `a : R`, pick `x` with `b := a - a * x * a ∈ B` (from regularity of `R ⧸ B`) and `y` with
`b * y * b = b` (from regularity of `B`).  Then `c = x + (1 - x * a) * y * (1 - a * x)` satisfies
```
a * c * a = a * x * a + (a - a * x * a) * y * (a - a * x * a) = a * x * a + b * y * b
          = a * x * a + b = a.
``` -/
theorem isVonNeumannRegular_of_quotient {B : Ideal R} [B.IsTwoSided]
    (hB : ∀ y ∈ B, ∃ x : R, y * x * y = y) (hQ : IsVonNeumannRegular (R ⧸ B)) :
    IsVonNeumannRegular R := by
  intro a
  obtain ⟨x', hx'⟩ := hQ (Ideal.Quotient.mk B a)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
  have hb : a - a * x * a ∈ B := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : (Ideal.Quotient.mk B) (a * x * a) = (Ideal.Quotient.mk B) a := by
      simp only [map_mul]
      exact hx'.symm
    simp [map_sub, this]
  obtain ⟨y, hy⟩ := hB _ hb
  refine ⟨x + (1 - x * a) * y * (1 - a * x), ?_⟩
  have expand : a * (x + (1 - x * a) * y * (1 - a * x)) * a
      = a * x * a + (a - a * x * a) * y * (a - a * x * a) := by noncomm_ring
  rw [expand, hy]
  noncomm_ring

end

end DartLean
