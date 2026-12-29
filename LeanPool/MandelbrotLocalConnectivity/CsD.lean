/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsC

/-!
# The area on the Galois closure for the frame of a tower

GENERATED from section 12 of `MLC/Surface.lean` by `notes-review/tests/count/gen_cs.py`: the same
statements and proofs for `Ct.FrameS`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
  (R : FrameS F x₀ K n) (o : R.Sheet)


/-- The surface `Σ`, without the fibers over the critical values. -/
abbrev Sg : Type := {f : R.Fam // f ∈ R.Fr o}

lemma isOpen_Fr : IsOpen (R.Fr o) :=
  by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f) (R.Fr_sub o hf)
  have h3 : ε f ∈ ε.target ∩ R.Pᶜ := ⟨ε.map_source h1, h2 ▸ R.Fr_sub o hf⟩
  obtain ⟨r, hr, h4⟩ :=
    Metric.isOpen_iff.1 (ε.open_target.inter R.slit.fin.isClosed.isOpen_compl) _ h3
  have h6 : IsPreconnected (ε.symm '' ball (ε f) r) :=
    (convex_ball _ _).isPreconnected.image _
      (ε.continuousOn_symm.mono fun u hu => (h4 hu).1)
  have h7 :=
    R.Fr_conn o h6
      (by rintro _ ⟨u, hu, rfl⟩; rw [h2, ε.right_inv (h4 hu).1]; exact (h4 hu).2)
      ⟨_, mem_ball_self hr, ε.left_inv h1⟩ hf
  exact
    mem_of_superset
      ((ε.symm.isOpen_image_of_subset_source isOpen_ball fun u hu => (h4 hu).1).mem_nhds
        ⟨_, mem_ball_self hr, ε.left_inv h1⟩)
      h7

noncomputable instance : MeasurableSpace R.Fam := borel _
instance : PolishSpace R.Fam := (Pw.isClosedEmb R.cont_G).polishSpace
instance : BorelSpace R.Fam := ⟨rfl⟩
instance : PolishSpace (R.Sg o) := (R.isOpen_Fr o).polishSpace

/-- `ϖ : Σ → U_n` -/
def vp (f : R.Sg o) : ℂ := f.val.val o

/-- the Galois cover `G = g ∘ ϖ : Σ → U` -/
def GS (f : R.Sg o) : ℂ := ft F 0 n (R.vp o f)

lemma gp_eq_GS (f : R.Sg o) : Pw.gp o f.val = R.Ψ (R.GS o f) := rfl

lemma cont_vp : Continuous (R.vp o) := (Pw.cont_apply o).comp continuous_subtypeVal
lemma cont_GS : Continuous (R.GS o) := (ft_cont' R.dbl 0 n).comp (R.cont_vp o)

lemma GS_loc (f : R.Sg o) : ∃ V ∈ 𝓝 f, InjOn (R.GS o) V :=
  by
  obtain ⟨ε, h1, h2⟩ := Pw.locHomeo_gp R.cont_G R.locHomeo_G o (f := f.val) (R.Fr_sub o f.property)
  refine
    ⟨Subtype.val ⁻¹' ε.source,
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (ε.open_source.mem_nhds h1),
      fun u hu v hv h => ?_⟩
  refine Subtype.ext (ε.injOn hu hv ?_)
  rw [← h2, R.gp_eq_GS, R.gp_eq_GS, h]

noncomputable instance instMulActionSg : MulAction R.Mon (R.Sg o) where
  smul σ f := ⟨(σ : Equiv.Perm R.Sheet) • f.val, R.smul_mem o σ f.property⟩
  one_smul f := Subtype.ext (one_smul _ f.val)
  mul_smul σ τ f := Subtype.ext (mul_smul (σ : Equiv.Perm R.Sheet) (τ : Equiv.Perm R.Sheet) f.val)

lemma cont_smul (σ : R.Mon) : Continuous fun f : R.Sg o => σ • f :=
  ((Pw.cont_act (σ : Equiv.Perm R.Sheet)).comp continuous_subtypeVal).subtype_mk _

lemma GS_smul (σ : R.Mon) (f : R.Sg o) : R.GS o (σ • f) = R.GS o f :=
  R.Ψ.injective (Pw.gp_act o (σ : Equiv.Perm R.Sheet) f.val)

lemma GS_trans (f f' : R.Sg o) (h : R.GS o f = R.GS o f') : ∃ σ : R.Mon, σ • f = f' := by
  obtain ⟨σ, h⟩ := R.G_trans o f.property f'.property (congrArg R.Ψ h)
  exact ⟨σ, Subtype.ext h⟩

/-- the area on `Σ` pulled back by `G` from the area on `U` -/
noncomputable def AS (ν : Measure ℂ) : Measure (R.Sg o) :=
  (exists_area (R.cont_GS o) (R.GS_loc o) ν).choose

lemma AS_eq (ν : Measure ℂ) (S : Set (R.Sg o)) (hS : MeasurableSet S) :
    R.AS o ν S = ∫⁻ y, ((S ∩ R.GS o ⁻¹' { y }).encard : ℝ≥0∞) ∂ν :=
  (exists_area (R.cont_GS o) (R.GS_loc o) ν).choose_spec S hS

end FrameS
end MLC.Ct
