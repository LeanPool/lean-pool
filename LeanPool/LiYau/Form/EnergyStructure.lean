/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaProduct

/-! # Constructing the energy interface from a strongly local regular form

The only remaining geometric inputs here are the two directions relating
the specified metric to the canonical local energy density.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


theorem localGamma_product {f g : X → ℝ} (hf : D.LocalDomain univ f)
    (hg : D.LocalDomain univ g) (bf : ∃ M, ∀ x, |f x| ≤ M) (bg : ∃ N, ∀ x, |g x| ≤ N) :
    D.LocalDomain univ (fun y => f y * g y) ∧
      ∀ᵐ x ∂μ, Real.sqrt (h.localGamma d (fun y => f y * g y) x) ≤
        |f x| * Real.sqrt (h.localGamma d g x) + |g x| * Real.sqrt (h.localGamma d f x) := by
  refine ⟨h.local_product hf hg bf bg,?_⟩
  obtain ⟨M,b⟩ := bf
  obtain ⟨N,c⟩ := bg
  suffices q : ∀ᵐ x ∂μ.restrict univ, Real.sqrt (h.localGamma d (fun y => f y * g y) x) ≤
      |f x| * Real.sqrt (h.localGamma d g x) + |g x| * Real.sqrt (h.localGamma d f x) by
    simpa using q
  apply patch_ae
  intro x hx
  obtain ⟨V,o,m,u,bu,e⟩ := h.local_clip hf ((abs_nonneg _).trans (b x)) b hx
  obtain ⟨W,p,n,v,bv,r⟩ := h.local_clip hg ((abs_nonneg _).trans (c x)) c hx
  obtain ⟨w,z⟩ := h.bounded_product u v bu bv
  have t : ∀ᵐ y ∂μ, y ∈ V ∩ W → D.j w y = f y * g y := by
    filter_upwards [e,r,z] with y he hr hz hi
    rw [hz,he hi.1,hr hi.2]
  refine ⟨V ∩ W,o.inter p,⟨m,n⟩,?_⟩
  filter_upwards [h.localGamma_rep d (o.inter p) t,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left (h.localGamma_rep d o e),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right (h.localGamma_rep d p r),
    ae_restrict_of_ae (h.formGamma_product d bu bv z),ae_restrict_of_ae e,ae_restrict_of_ae r,
    ae_restrict_mem (o.inter p).measurableSet] with y h1 h2 h3 h4 h5 h6 hy
  rw [h1,h2,h3,← h5 hy.1,← h6 hy.2]
  exact h4

/-- Intrinsic Rademacher property for this form and the ambient metric. -/
def Rademacher : Prop := ∀ {U : Set X} {f : X → ℝ} {k : NNReal},
  IsOpen U → LipschitzOnWith k f U → D.LocalDomain U f ∧
    ∀ᵐ x ∂μ.restrict U, h.localGamma d f x ≤ (k:ℝ)^2

/-- Local slope bound for continuous local functions. -/
def SlopeBound : Prop := ∀ {U : Set X} {f q : X → ℝ} {x : X} {k : NNReal},
  IsOpen U → ContinuousOn f U → D.LocalDomain U f → ContinuousOn q U →
    (∀ᵐ y ∂μ.restrict U, h.localGamma d f y ≤ q y) → x ∈ U → Real.sqrt (q x) < k →
    ∃ V ∈ 𝓝 x, LipschitzOnWith k f V

variable [μ.IsOpenPosMeasure] (r : h.Rademacher d) (s : h.SlopeBound d)

/-- Recover the abstract energy interface from the regular form. -/
def toEnergyStructure (r : h.Rademacher d) (s : h.SlopeBound d) : EnergyStructure X where
  μ := μ
  isOpenPosMeasure := inferInstance
  Floc := D.LocalDomain
  Γ := h.localGamma d
  Γ_nonneg := h.localGamma_nonneg d
  Floc_sUnion := fun _ p => LocalDomain.sUnion p
  lipschitz := r
  slope := s
  Floc_mono := fun i p => p.mono i
  tk_lin := fun a b p q => p.linear q a b
  tk_add_le := fun _ p q => h.localGamma_add d p q
  tk_smul := fun _ a p => by simpa using h.localGamma_smul d p a
  Γ_add_const := h.localGamma_add_const d
  Γ_local := fun _ _ _ o e => h.localGamma_local d o (c := 0)
    (Eventually.of_forall fun x hx => by rw [e x hx,add_zero])
  Γ_congr := fun _ _ e => EventuallyEq.of_eq (h.localGamma_congr d e)
  wc_abs := fun _ a p => h.localGamma_abs d p a
  wc_mul := fun _ _ p q b c => h.localGamma_product d p q b c
  wc_chain := fun _ _ _ _ o i a b c p => h.localGamma_chain d o i a b c p

theorem toEnergyStructure_compatible : Compatible (h.toEnergyStructure d r s) D := by
  have : (h.toEnergyStructure d r s).μ.Regular := (inferInstance : μ.Regular)
  exact compatible_of_local h (fun _ => Iff.rfl) (fun _ _ e => h.localGamma_energy d e)

end
end LiYau.FormData.IsDirichlet
