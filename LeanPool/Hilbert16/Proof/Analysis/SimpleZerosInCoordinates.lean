/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Simple zeros after a change of coordinates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 355.
Node: `C07_SimpleZerosInCoordinates`.

The tolerance depends only on the original function and its selected zeros. Both the
increasing coordinate and the approximating function may be chosen after that tolerance.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- A common C¹ tolerance preserves finitely many simple zeros under any increasing
smooth change of coordinates.

Source: §3.3, line 355 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
Proof: apply finite simple-zero stability to `f`. For a given coordinate `χ` and function
`Q`, their composite is C¹ at every point of the interval. The set of points where the
composite is C¹ is open, giving the neighborhood required by stability. A uniform error
bound `e < ε` bounds both error suprema by `e`. Stability gives an injective family of
simple interior zeros of `Q ∘ χ`. Strict monotonicity transports these to distinct points
between the endpoint images. The chain rule expresses the composite derivative as
`Q'(χ(x)) * χ'(x)`; its nonvanishing forces `Q'(χ(x)) ≠ 0`.
The empty root family uses the same argument and requires no selected index.
-/
theorem simpleZerosInCoordinates
    (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧ ContDiffOn ℝ 1 f V)
    (K : ℕ) (p : Fin K → ℝ) (hp : Function.Injective p)
    (hpi : ∀ i, p i ∈ Ioo a b) (hpz : ∀ i, f (p i) = 0)
    (hpd : ∀ i, deriv f (p i) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (χ Q : ℝ → ℝ),
      StrictMonoOn χ (Icc a b) →
      (∀ x ∈ Icc a b, ContDiffAt ℝ 1 χ x) →
      (∀ x ∈ Icc a b, ContDiffAt ℝ 1 Q (χ x)) →
      (∃ e : ℝ, e < ε ∧ ∀ x ∈ Icc a b,
        |Q (χ x) - f x| ≤ e ∧
        |deriv (fun y ↦ Q (χ y)) x - deriv f x| ≤ e) →
      ∃ z : Fin K → ℝ, Function.Injective z ∧
        ∀ i, z i ∈ Ioo (χ a) (χ b) ∧ Q (z i) = 0 ∧ deriv Q (z i) ≠ 0 := by
  obtain ⟨l, u, ε, hε, hedges, _, hstable⟩ :=
    finiteSimpleZeroStability a b hab f hf K p hp hpi hpz hpd
  refine ⟨ε, hε, ?_⟩
  intro χ Q hmono hχ hQ herr
  let F : ℝ → ℝ := fun x ↦ Q (χ x)
  have hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x := fun x hx ↦
    (hQ x hx).comp x (hχ x hx)
  have hFnhd : ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧ ContDiffOn ℝ 1 F V := by
    refine ⟨{x | ContDiffAt ℝ 1 F x}, ?_, hF, ?_⟩
    · apply isOpen_iff_mem_nhds.mpr
      intro x (hx : ContDiffAt ℝ 1 F x)
      exact hx.eventually (by simp)
    · intro x (hx : ContDiffAt ℝ 1 F x)
      exact hx.contDiffWithinAt
  obtain ⟨e, he, hbound⟩ := herr
  have hnonempty : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  have hv : sSup ((fun x ↦ |F x - f x|) '' Icc a b) < ε :=
    lt_of_le_of_lt (csSup_le (hnonempty.image _) (by
      rintro y ⟨x, hx, rfl⟩
      exact (hbound x hx).1)) he
  have hd : sSup ((fun x ↦ |deriv F x - deriv f x|) '' Icc a b) < ε :=
    lt_of_le_of_lt (csSup_le (hnonempty.image _) (by
      rintro y ⟨x, hx, rfl⟩
      exact (hbound x hx).2)) he
  obtain ⟨q, hqinj, hq⟩ := hstable F hFnhd hv hd
  have hqi (i : Fin K) : q i ∈ Ioo a b :=
    ⟨(hedges i).1.trans (hq i).1.1, (hq i).1.2.trans (hedges i).2.2.2⟩
  have hqI (i : Fin K) : q i ∈ Icc a b := ⟨(hqi i).1.le, (hqi i).2.le⟩
  refine ⟨fun i ↦ χ (q i), ?_, ?_⟩
  · intro i j hij
    exact hqinj (hmono.injOn (hqI i) (hqI j) hij)
  · intro i
    refine ⟨⟨hmono ⟨le_rfl, hab.le⟩ (hqI i) (hqi i).1,
      hmono (hqI i) ⟨hab.le, le_rfl⟩ (hqi i).2⟩, (hq i).2.1, ?_⟩
    intro hzero
    have hchain : deriv F (q i) = deriv Q (χ (q i)) * deriv χ (q i) :=
      (HasDerivAt.comp (q i) (hQ _ (hqI i)).differentiableAt_one.hasDerivAt
        (hχ _ (hqI i)).differentiableAt_one.hasDerivAt).deriv
    exact (hq i).2.2.1 (by rw [hchain, hzero, zero_mul])

end Hilbert16
