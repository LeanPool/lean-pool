/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Graph arcs over affine intervals -/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set
open scoped ContDiff

/-- A graph traversed from right to left has a smooth injective affine parametrization.
Source: the graph-edge construction in §2.1, lines 186–193, expanded by the agent.
The affine first coordinate maps the unit interval onto `[a,b]`; its derivative is
`a-b`. Pair it with the smooth graph function. Solving the affine equation gives
exactly the asserted open image, including when the graph has horizontal extrema. -/
theorem affineGraphArc (a b : ℝ) (hab : a < b) (g : ℝ → ℝ)
    (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ g x) :
    let e : ℝ → ℝ × ℝ := fun t ↦ (b + (a - b) * t, g (b + (a - b) * t))
    e 0 = (b, g b) ∧ e 1 = (a, g a) ∧
    InjOn e (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ e t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (e t).1 ∈ Icc a b) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (deriv e t).1 = a - b) ∧
    e '' Ioo 0 1 = {p | p.1 ∈ Ioo a b ∧ p.2 = g p.1} := by
  dsimp only
  have hmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b + (a - b) * t ∈ Icc a b := by
    constructor <;> nlinarith [ht.1, ht.2]
  have hsm (t : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ ↦ b + (a - b) * t) t := by
    fun_prop
  refine ⟨by simp, by simp, ?_, ?_, hmap, ?_, ?_⟩
  · intro t ht u hu h
    have hh := congrArg Prod.fst h
    dsimp only at hh
    nlinarith
  · intro t ht
    exact (hsm t).prodMk ((hg _ (hmap t ht)).comp t (hsm t))
  · intro t ht
    have hd : HasDerivAt (fun t : ℝ ↦ b + (a - b) * t) (a - b) t :=
      (hasDerivAt_const_mul (a - b)).const_add b
    have hdg := ((hg _ (hmap t ht)).differentiableAt (by simp)).hasDerivAt.comp t hd
    exact congrArg Prod.fst (hd.prodMk hdg).deriv
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
    · rintro ⟨hp, heq⟩
      have hba : 0 < b - a := sub_pos.mpr hab
      refine ⟨(b - p.1) / (b - a), ⟨div_pos (sub_pos.mpr hp.2) hba,
        (div_lt_one hba).mpr (by linarith [hp.1])⟩, ?_⟩
      have hx : b + (a - b) * ((b - p.1) / (b - a)) = p.1 := by
        field_simp
        ring
      exact Prod.ext hx (by simpa only [hx] using heq.symm)

end Hilbert16
