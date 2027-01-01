/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Dirichlet.Regular
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.Regular

/-!
# Radon measures and continuous representatives

The classical state space is locally compact, second countable and Hausdorff,
with its Borel sigma algebra and a full-support regular measure. The results
below use only the hypotheses needed for each assertion. In particular, the
measure need not have finite total mass.

The existing definitions of regularity and of the Markov property are unchanged.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory
open scoped CompactlySupported ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

section FiniteOnCompacts

variable (μ : Measure X) [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

/-- A continuous compactly supported function belongs to real L². -/
theorem cc_memLp (f : C_c(X, ℝ)) : MemLp (f : X → ℝ) 2 μ :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- The canonical L² class of a compactly supported continuous function. -/
noncomputable def ccToL2 (f : C_c(X, ℝ)) : Lp ℝ 2 μ :=
  (cc_memLp μ f).toLp (f : X → ℝ)

/-- The canonical L² class has the original function as a representative. -/
theorem ccToL2_ae_eq (f : C_c(X, ℝ)) :
    (ccToL2 μ f : X → ℝ) =ᵐ[μ] (f : X → ℝ) :=
  (cc_memLp μ f).coeFn_toLp

/-- The canonical map is linear; no uniform-norm continuity is asserted. -/
noncomputable def ccToL2Linear : C_c(X, ℝ) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := ccToL2 μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ccToL2_ae_eq μ (f + g), ccToL2_ae_eq μ f,
      ccToL2_ae_eq μ g, Lp.coeFn_add (ccToL2 μ f) (ccToL2 μ g)] with x hfg hf hg hsum
    change ccToL2 μ (f + g) x = (ccToL2 μ f + ccToL2 μ g) x
    calc
      ccToL2 μ (f + g) x = (f + g) x := hfg
      _ = f x + g x := rfl
      _ = ccToL2 μ f x + ccToL2 μ g x := by rw [hf, hg]
      _ = (ccToL2 μ f + ccToL2 μ g) x := hsum.symm
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [ccToL2_ae_eq μ (c • f), ccToL2_ae_eq μ f,
      Lp.coeFn_smul c (ccToL2 μ f)] with x hcf hf hsmul
    change ccToL2 μ (c • f) x = (c • ccToL2 μ f) x
    calc
      ccToL2 μ (c • f) x = (c • f) x := hcf
      _ = c • f x := rfl
      _ = c • ccToL2 μ f x := by rw [hf]
      _ = (c • ccToL2 μ f) x := hsmul.symm

@[simp] theorem ccToL2Linear_apply (f : C_c(X, ℝ)) :
    ccToL2Linear μ f = ccToL2 μ f := rfl

/-- The existing representative relation is equality with the canonical L² class. -/
theorem SymmetricForm.representsCc_iff_eq_ccToL2
    (E : SymmetricForm (Lp ℝ 2 μ)) (u : E.EnergySpace) (f : C_c(X, ℝ)) :
    E.RepresentsCc μ u f ↔ (E.toDomain u : Lp ℝ 2 μ) = ccToL2 μ f := by
  constructor
  · intro h
    change (fun x => (E.toDomain u : Lp ℝ 2 μ) x) =ᵐ[μ] (f : X → ℝ) at h
    apply Lp.ext
    exact h.trans (ccToL2_ae_eq μ f).symm
  · intro h
    change (fun x => (E.toDomain u : Lp ℝ 2 μ) x) =ᵐ[μ] (f : X → ℝ)
    rw [h]
    exact ccToL2_ae_eq μ f

end FiniteOnCompacts

section FullSupport

variable (μ : Measure X) [μ.IsOpenPosMeasure]

/-- Under full support, an energy-space element has at most one continuous
compactly supported representative. -/
theorem SymmetricForm.representsCc_unique
    (E : SymmetricForm (Lp ℝ 2 μ)) (u : E.EnergySpace)
    {f g : C_c(X, ℝ)} (hf : E.RepresentsCc μ u f) (hg : E.RepresentsCc μ u g) :
    f = g := by
  change (fun x => (E.toDomain u : Lp ℝ 2 μ) x) =ᵐ[μ] (f : X → ℝ) at hf
  change (fun x => (E.toDomain u : Lp ℝ 2 μ) x) =ᵐ[μ] (g : X → ℝ) at hg
  have hfg : (f : X → ℝ) =ᵐ[μ] (g : X → ℝ) := hf.symm.trans hg
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hfg f.continuous g.continuous)

/-- The canonical L² map is injective for a full-support measure. -/
theorem ccToL2_injective [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] :
    Function.Injective (ccToL2 μ) := by
  intro f g h
  have hf := ccToL2_ae_eq μ f
  rw [h] at hf
  have hfg : (f : X → ℝ) =ᵐ[μ] (g : X → ℝ) :=
    hf.symm.trans (ccToL2_ae_eq μ g)
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hfg f.continuous g.continuous)

/-- The canonical linear map is injective under full support. -/
theorem ccToL2Linear_injective [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] :
    Function.Injective (ccToL2Linear μ) := by
  change Function.Injective (ccToL2 μ)
  exact ccToL2_injective μ

end FullSupport

section LCCB

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable (μ : Measure X)

/-- On an LCCB space, compact-finiteness implies sigma-finiteness. -/
theorem sigmaFinite_of_lccb [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ :=
  inferInstance

variable [T2Space X] [BorelSpace X] [μ.Regular]

omit [SecondCountableTopology X] in
/-- Compactly supported continuous functions are dense in real L² for a
regular Borel measure on a locally compact Hausdorff space.
Full support is not needed for density. -/
theorem denseRange_ccToL2 : DenseRange (ccToL2 μ) := by
  intro u
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hgSupp, hgDist, hgCont, hgLp⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ne_of_gt hδ)
  let f : C_c(X, ℝ) := ⟨⟨g, hgCont⟩, hgSupp⟩
  refine ⟨ccToL2 μ f, ⟨f, rfl⟩, ?_⟩
  have hu : (Lp.memLp u).toLp (u : X → ℝ) = u := Lp.toLp_coeFn u _
  have hgEq : ccToL2 μ f = hgLp.toLp g := rfl
  calc
    edist u (ccToL2 μ f) =
        edist ((Lp.memLp u).toLp (u : X → ℝ)) (hgLp.toLp g) := by
      rw [hu, hgEq]
    _ = eLpNorm ((u : X → ℝ) - g) 2 μ := Lp.edist_toLp_toLp _ _ _ _
    _ ≤ δ := hgDist
    _ < ε := hδε

omit [SecondCountableTopology X] in
/-- The canonical linear map has dense range. -/
theorem denseRange_ccToL2Linear : DenseRange (ccToL2Linear μ) := by
  change DenseRange (ccToL2 μ)
  exact denseRange_ccToL2 μ

end LCCB

end DirichletForms
