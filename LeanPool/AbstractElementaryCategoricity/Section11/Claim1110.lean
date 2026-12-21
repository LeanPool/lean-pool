/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem
public import LeanPool.AbstractElementaryCategoricity.Section4.BoundedDiagramLift

/-!
# Claim 11.10 — shared language

The uniqueness statement `FreshUniqueness` and the cardinal scale of the tree in the proof of the
positive-axis case. The positive-axis counting is done in the scheme `G_L`
(`AEC/Section11/Claim1110Pos.lean`): orbits are diagrams of the working scheme (aec.tex 4502
"The parameter-orbit bound of Lemma 6.1, applied to the working scheme, is χ at these arities").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- Cardinals for the binary tree in the proof of Claim 11.10 (aec.tex 4490 "Choose a cardinal
χ < µ large enough for the orbit bound at arity |f|, for the finite tuple lengths, and for the
template labels, with χ^{|f|+ℵ₀} = χ. Let ε be the least cardinal for which 2^ε > χ. Then ε ≤ χ,
there are at most χ nodes at all proper levels of the binary tree of height ε, and
2^ε ≤ 2^χ < µ"). `σ` is the infinite cardinal `|f| + ℵ₀`. -/
structure TreeScale (μ : Cardinal.{u}) where
  /-- The tuple-size bound used for the branching construction. -/
  σ : Cardinal.{u}
  /-- The cardinal controlling the number of comparison data at each stage. -/
  χ : Cardinal.{u}
  /-- The cardinal governing the size of the family of branches. -/
  ε : Cardinal.{u}
  sigma_inf : ℵ₀ ≤ σ
  chi_inf : ℵ₀ ≤ χ
  chi_pow : χ ^ σ = χ
  chi_lt : χ < μ
  eps_le : ε ≤ χ
  tall : χ < (2 : Cardinal.{u}) ^ ε
  fit : (2 : Cardinal.{u}) ^ ε < μ
  short : ∀ δ : Cardinal.{u}, δ < ε → (2 : Cardinal.{u}) ^ δ ≤ χ

/-- Below a strong limit there is a scale for any bounded arity `σ`, with `χ` above any given
bound `lo < μ` (aec.tex 4490 "large enough for the orbit bound at arity |f|, for the finite tuple
lengths, and for the template labels"). `χ = 2^α` for `α < μ` large enough that `χ ^ σ = χ`, and
`ε` is the least cardinal with `2^ε > χ`.

**Interpretation, not a repair (Dec 8).** The lower bound `lo` is new: the former statement gave
some `χ` with `χ ^ ℵ₀ = χ`, not one "large enough", and the arity was a natural number, while the
tuple `f` of bounded testing is only bounded (4488 "Bounded testing gives a bounded tuple f"). -/
theorem exists_treeScale_of_strongLimit {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit)
    (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (lo : Cardinal.{u}) (hlo : lo < μ) :
    ∃ sc : TreeScale μ, sc.σ = σ ∧ lo < sc.χ := by
  have hμω : ℵ₀ < μ := hσ.trans_lt hσμ
  obtain ⟨χ, hχbig, hχμ, hpow⟩ :=
    exists_power_fixed_below (κ := max lo ℵ₀) hμ hσ hσμ (max_lt hlo hμω)
  let s : Set Cardinal.{u} := {ε | χ < (2 : Cardinal.{u}) ^ ε ∧ ε ≤ χ}
  have hs : s.Nonempty := ⟨χ, cantor χ, le_rfl⟩
  let ε : Cardinal.{u} := WellFounded.min wellFounded_lt s hs
  have hmem : ε ∈ s := WellFounded.min_mem wellFounded_lt s hs
  have hshort : ∀ δ : Cardinal.{u}, δ < ε → (2 : Cardinal.{u}) ^ δ ≤ χ := by
    intro δ hδ
    by_contra hgt
    have hlt : χ < (2 : Cardinal.{u}) ^ δ := not_le.mp hgt
    have hδle : δ ≤ χ := le_of_lt (hδ.trans_le hmem.2)
    exact WellFounded.notMem_of_lt_min (wf := wellFounded_lt) (hs := hs) hδ ⟨hlt, hδle⟩
  have hfit : (2 : Cardinal.{u}) ^ ε < μ :=
    (power_le_power_left two_ne_zero hmem.2).trans_lt (hμ.isStrongPrelimit hχμ)
  refine ⟨{
    σ := σ
    χ := χ
    ε := ε
    sigma_inf := hσ
    chi_inf := (le_max_right _ _).trans hχbig.le
    chi_pow := hpow
    chi_lt := hχμ
    eps_le := hmem.2
    tall := hmem.1
    fit := hfit
    short := hshort
  }, rfl, (le_max_left _ _).trans_lt hχbig⟩

/-- Uniqueness of finite jointly fresh types over a pointed base, at one level. -/
abbrev FreshUniqueness (K : AbstractElementaryClass.{u})
    (D : MinimalData K) {n : ℕ} {L : Set (Finset (Fin n))} (μ : Cardinal.{u}) : Prop :=
  ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
    (P1 : Y1.IsPointed D),
    X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
    ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
      f0.IsPointed PX P0 → f1.IsPointed PX P1 →
      ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
        (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
        (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
        JointlyFreshIndexed f0 labs hlabs b0 →
        JointlyFreshIndexed f1 labs hlabs b1 →
        SamePointedGeometricType D μ P0 P1 f0 f1 labs b0 b1

end
end AEC
