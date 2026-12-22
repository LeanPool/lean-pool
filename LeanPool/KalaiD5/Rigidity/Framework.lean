/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Tactic.Ring

/-!
# Bar frameworks, stresses and equilibrium loads

A *load* is a finitely supported function `E →₀ E`. A *bar* is an element `s(x, y)` of `Sym2 E`
(with `x ≠ y` in every use); its row `barRow s(x, y)` is the load `x ↦ x - y`, `y ↦ y - x`.
A framework is a set `B : Set (Sym2 E)` of bars; it is a `Set` so that frameworks can be defined
from faces before finiteness is proved. The equilibrium map `δ_B` sends `ω : B →₀ ℝ` to
`∑ ω_e ρ_e`; the stress space is its kernel and the rowspace is its range (`range_equilibriumMap`).
`eqLoads X` is the space of equilibrium loads on `X`: zero force and zero moment, the moment being
taken against every pair of linear functionals, so that no inner product is needed.

Everything here is general linear algebra: no reference to the dimension-five ambient space, and no
topology.
-/

@[expose] public section

open Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The row `ρ_e` of the bar `e = s(x, y)`: the load with `x ↦ x - y`,
`y ↦ y - x` and `0` elsewhere. For `x = y` it is the zero load. -/
noncomputable def barRow : Sym2 E → (E →₀ E) :=
  Sym2.lift ⟨fun x y => Finsupp.single x (x - y) + Finsupp.single y (y - x),
    fun _ _ => add_comm _ _⟩

omit [Module ℝ E] in
/-- The row of `s(x, y)`. -/
theorem barRow_mk (x y : E) :
    barRow s(x, y) = Finsupp.single x (x - y) + Finsupp.single y (y - x) :=
  rfl

/-- The equilibrium map `δ_B : ℝ^(B) → L(E)`, `ω ↦ ∑_{e ∈ B} ω_e ρ_e`, of a framework `B`. -/
noncomputable def equilibriumMap (B : Set (Sym2 E)) : (B →₀ ℝ) →ₗ[ℝ] (E →₀ E) :=
  Finsupp.linearCombination ℝ (fun e : B => barRow (e : Sym2 E))

/-- The stress space `S(B) = ker δ_B` of a framework `B`. -/
noncomputable def stressSpace (B : Set (Sym2 E)) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (equilibriumMap B)

/-- The rowspace `Row(B)`, the span of the rows of the bars of `B`. -/
noncomputable def rowspace (B : Set (Sym2 E)) : Submodule ℝ (E →₀ E) :=
  Submodule.span ℝ (barRow '' B)

/-- The complete framework `binom(Y, 2)` on `Y`: all bars with two distinct endpoints in `Y`. -/
def completeBars (Y : Set E) : Set (Sym2 E) :=
  {e | ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ e = s(x, y)}

/-- The range of the equilibrium map is the rowspace. -/
theorem range_equilibriumMap (B : Set (Sym2 E)) :
    LinearMap.range (equilibriumMap B) = rowspace B := by
  rw [equilibriumMap, Finsupp.range_linearCombination, rowspace, Set.image_eq_range]

/-- The moment density `(x, v) ↦ φ x ψ v - ψ x φ v` is additive in `v`. -/
private theorem moment_add (φ ψ : Dual ℝ E) (x v w : E) :
    φ x * ψ (v + w) - ψ x * φ (v + w) = (φ x * ψ v - ψ x * φ v) + (φ x * ψ w - ψ x * φ w) := by
  simp only [map_add]
  ring

/-- The equilibrium loads `Eq(X)` on `X`: the loads `f` that are
(i) supported on `X`, (ii) valued in the vector span of `X`, (iii) of zero total force
`∑ f(x) = 0`, and (iv) of zero moment `∑ (φ(x) ψ(f x) - ψ(x) φ(f x)) = 0` for all linear
functionals `φ, ψ` on `E`. -/
def eqLoads (X : Set E) : Submodule ℝ (E →₀ E) where
  carrier := {f | (↑f.support ⊆ X) ∧ (∀ x, f x ∈ vectorSpan ℝ X) ∧
    f.sum (fun _ v => v) = 0 ∧
    ∀ φ ψ : Dual ℝ E, f.sum (fun x v => φ x * ψ v - ψ x * φ v) = 0}
  add_mem' := by
    classical
    rintro f g ⟨hfs, hfv, hff, hfm⟩ ⟨hgs, hgv, hgf, hgm⟩
    refine ⟨?_, fun x => ?_, ?_, fun φ ψ => ?_⟩
    · exact (Finset.coe_subset.2 Finsupp.support_add).trans
        (by rw [Finset.coe_union]; exact Set.union_subset hfs hgs)
    · rw [Finsupp.add_apply]
      exact add_mem (hfv x) (hgv x)
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hff, hgf, add_zero]
    · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun x v w => moment_add φ ψ x v w),
        hfm, hgm, add_zero]
  zero_mem' := by
    refine ⟨by simp, fun x => ?_, Finsupp.sum_zero_index, fun _ _ => Finsupp.sum_zero_index⟩
    rw [Finsupp.zero_apply]
    exact zero_mem _
  smul_mem' := by
    rintro c f ⟨hfs, hfv, hff, hfm⟩
    refine ⟨(Finset.coe_subset.2 Finsupp.support_smul).trans hfs, fun x => ?_, ?_, fun φ ψ => ?_⟩
    · rw [Finsupp.smul_apply]
      exact Submodule.smul_mem _ c (hfv x)
    · rw [Finsupp.sum_smul_index' (fun _ => rfl), ← Finsupp.smul_sum, hff, smul_zero]
    · rw [Finsupp.sum_smul_index' (fun _ => by simp)]
      have h : (f.sum fun x v => φ x * ψ (c • v) - ψ x * φ (c • v)) =
          c * f.sum (fun x v => φ x * ψ v - ψ x * φ v) := by
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun x _ => ?_
        simp only [map_smul, smul_eq_mul]
        ring
      rw [h, hfm, mul_zero]

/-- Membership in `eqLoads X`: the four conditions of the definition of equilibrium loads. -/
theorem mem_eqLoads_iff {X : Set E} {f : E →₀ E} :
    f ∈ eqLoads X ↔ (↑f.support ⊆ X) ∧ (∀ x, f x ∈ vectorSpan ℝ X) ∧
      f.sum (fun _ v => v) = 0 ∧
      ∀ φ ψ : Dual ℝ E, f.sum (fun x v => φ x * ψ v - ψ x * φ v) = 0 :=
  Iff.rfl

end KalaiD5
