/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridRowIndependence
public import Mathlib.Probability.Independence.InfinitePi

/-! # Brownian temporal grid finite independence -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Restrictions of independent rows to pairwise disjoint finite blocks are independent,
by `iIndepFun.precomp` and `infinitePi_map_piCurry`. -/
theorem iIndepFun_finset_blocks {I R Ω E : Type*} [Finite I] [DecidableEq R]
    [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : R → Ω → E) (S : I → Finset R) (hB : ∀ r, AEMeasurable (B r) μ)
    (hind : iIndepFun B μ) (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepFun (fun i ω (r : S i) => B r ω) μ := by
  classical
  let sel : (Σ i, S i) → R := fun p => p.2.1
  have hinj : Function.Injective sel := by
    intro ⟨i, r⟩ ⟨j, s⟩ h
    have hv : (r : R) = (s : R) := h
    have hij : i = j := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hdis hn) r.2) (hv ▸ s.2)
    subst j
    have hrs : r = s := Subtype.ext hv
    subst s
    rfl
  -- The sigma-indexed coordinates are independent; each block is a subfamily.
  have hsigma : iIndepFun (fun p : Σ i, S i => B (sel p)) μ := hind.precomp hinj
  have hblock : ∀ i, iIndepFun (fun r : S i => B r) μ :=
    fun i => hind.precomp Subtype.val_injective
  have hmeas : ∀ i, AEMeasurable (fun ω (r : S i) => B r ω) μ :=
    fun i => AEMeasurable.of_eval fun r => hB r
  have hsmeas : AEMeasurable (fun ω (p : Σ i, S i) => B (sel p) ω) μ :=
    AEMeasurable.of_eval fun p => hB (sel p)
  -- Curry the sigma product law and identify every block marginal.
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hmeas).2
  have heq : (MeasurableEquiv.piCurry (fun (_ : I) (_ : S _) => E)) ∘
      (fun ω (p : Σ i, S i) => B (sel p) ω) =
      (fun ω i (r : S i) => B r ω) := by
    rfl
  rw [← heq, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.piCurry (fun (_ : I) (_ : S _) => E)).measurable.aemeasurable hsmeas,
    hsigma.map_fun_eq_infinitePi_map₀ hsmeas]
  change (Measure.infinitePi (fun p : Σ i, S i => μ.map (B p.2))).map
    (MeasurableEquiv.piCurry (fun (_ : I) (_ : S _) => E)) = _
  rw [Measure.infinitePi_map_piCurry (fun i (r : S i) => μ.map (B r))]
  congr 1
  funext i
  exact ((hblock i).map_fun_eq_infinitePi_map₀ (hmeas i)).symm


variable {I Ω : Type*} [Finite I] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
variable (b n t₀ s₀ : I → ℝ) (ℓ₀ k₀ : I → ℤ) (N M : I → ℕ)
variable (hb : ∀ i, 0 < b i) (hn : ∀ i, 1 ≤ n i)
variable (hscale : ∀ i, 2 * n i ^ (-(1 : ℝ) / 3) * (2 * b i + 1) ≤ 1 / (2 * b i))
variable (hgap : ∀ i (a : Fin (N i + 2)) (c : Fin (M i + 2)),
  1 / b i ≤ (s₀ i + (c.val : ℝ) / n i) - (t₀ i + (a.val : ℝ) / n i))
variable (hupper : ∀ i (a : Fin (N i + 2)) (c : Fin (M i + 2)),
  (s₀ i + (c.val : ℝ) / n i) - (t₀ i + (a.val : ℝ) / n i) ≤ 2 * b i)
variable (hℓ : ∀ i (a : Fin (N i + 2)), ((ℓ₀ i - (a.val : ℤ) : ℤ) : ℝ) =
  -n i * (t₀ i + (a.val : ℝ) / n i))
variable (hk : ∀ i (c : Fin (M i + 2)), ((k₀ i - (c.val : ℤ) : ℤ) : ℝ) =
  -n i * (s₀ i + (c.val : ℝ) / n i))
variable (hB : ∀ r, AEMeasurable (B r) μ) (hind : iIndepFun B μ)
variable (hdis : Pairwise (fun i j => Disjoint (brownianTemporalGridRows (ℓ₀ i) (k₀ i) (M i))
  (brownianTemporalGridRows (ℓ₀ j) (k₀ j) (M j))))

include hB hind hdis in
/-- Continuous fields on disjoint full vertex blocks are jointly independent, by
`iIndepFun_finset_blocks` and `brownianTemporalGridRowMap_restrict`. -/
theorem brownianTemporalGrid_finite_independence :
    iIndepFun (fun i => brownianTemporalGridContinuousMap B (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i)) μ := by
  -- Restrict the same original rows to each full block.
  have hrows := iIndepFun_finset_blocks μ B
    (fun i => brownianTemporalGridRows (ℓ₀ i) (k₀ i) (M i)) hB hind hdis
  -- Apply the measurable field maps and restore the original interpolants.
  have hfields := hrows.comp
    (fun i => brownianTemporalGridRowMap (b i) (n i) (t₀ i) (s₀ i) (ℓ₀ i) (k₀ i)
      (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i))
    (fun i => measurable_brownianTemporalGridRowMap (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i))
  convert hfields using 1
  funext i ω
  exact (brownianTemporalGridRowMap_restrict (b i) (n i) (t₀ i) (s₀ i)
    (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i) B ω).symm

include hB hind hdis in
/-- The joint law of the continuous physical fields is the product of their laws, by
`brownianTemporalGrid_finite_independence` and `iIndepFun.map_fun_eq_infinitePi_map₀'`. -/
theorem brownianTemporalGrid_finite_joint_law :
    μ.map (fun ω i => brownianTemporalGridContinuousMap B (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i) ω) =
    Measure.infinitePi (fun i => μ.map (brownianTemporalGridContinuousMap B (b i) (n i) (t₀ i) (s₀
      i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i))) := by
  -- Each field is a measurable image of the almost-everywhere measurable row restriction.
  have hm : ∀ i, AEMeasurable (brownianTemporalGridContinuousMap B (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i)) μ := by
    intro i
    have hr : AEMeasurable (fun ω (r : brownianTemporalGridRows (ℓ₀ i) (k₀ i) (M i)) => B r ω) μ :=
      AEMeasurable.of_eval fun r => hB r
    have hf := (measurable_brownianTemporalGridRowMap (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk
        i)).comp_aemeasurable hr
    convert hf using 1
    funext ω
    exact (brownianTemporalGridRowMap_restrict (b i) (n i) (t₀ i) (s₀ i)
      (ℓ₀ i) (k₀ i) (N i) (M i) (hb i) (hn i) (hscale i) (hgap i) (hupper i) (hℓ i) (hk i) B ω).symm
  -- Apply the product-law characterization to the independent fields.
  exact (brownianTemporalGrid_finite_independence μ B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
    hℓ hk hB hind hdis).map_fun_eq_infinitePi_map₀' hm

end PathLaws.DL
