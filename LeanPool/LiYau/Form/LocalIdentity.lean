/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalGamma

/-! # Locality, invariance and global energy recovery of the chosen version -/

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

variable {f g : X → ℝ} {O : Set X} {c : ℝ}

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [SigmaFinite μ] in
theorem patch_transfer (o : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → f x = g x + c)
    (i : patches D f) : (i.val.1 ∩ O,i.val.2) ∈ patches D g := by
  obtain ⟨a,ha⟩ := i.property.2
  refine ⟨i.property.1.inter o,c+a,?_⟩
  filter_upwards [ha,e] with x hx he hi
  exact (hx hi.1).trans (by rw [he hi.2,add_assoc])

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [SigmaFinite μ] in
theorem region_transfer (o : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → f x = g x + c)
    {x : X} (hx : x ∈ O) (h' : x ∈ region D f) : x ∈ region D g := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h'
  exact mem_iUnion.mpr ⟨⟨_,patch_transfer o e i⟩,hi,hx⟩

theorem localGamma_local (o : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → f x = g x + c) :
    h.localGamma d f =ᵐ[μ.restrict O] h.localGamma d g := by
  have r : ∀ᵐ x ∂μ, x ∈ O → g x = f x + -c := by
    filter_upwards [e] with x he hi
    rw [he hi,add_neg_cancel_right]
  have z : h.localGamma d f =ᵐ[μ.restrict (region D f ∩ O)] h.localGamma d g := by
    apply patch_ae
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
    let j : patches D g := ⟨_,patch_transfer o e i⟩
    refine ⟨i.val.1 ∩ O,i.property.1.inter o,⟨hi,hx.2⟩,?_⟩
    exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left
      ((h.exists_localGamma d f).choose_spec.2.2.2 i))
        ((h.exists_localGamma d g).choose_spec.2.2.2 j).symm
  have op : IsOpen (region D f) := isOpen_iUnion fun i => i.property.1
  have t := (ae_restrict_iff' (op.inter o).measurableSet).mp z
  filter_upwards [ae_restrict_mem o.measurableSet,ae_restrict_of_ae t] with x hx he
  by_cases hn : x ∈ region D f
  · exact he ⟨hn,hx⟩
  exact ((h.exists_localGamma d f).choose_spec.2.2.1 x hn).trans
    ((h.exists_localGamma d g).choose_spec.2.2.1 x (fun p => hn (region_transfer o r hx p))).symm

theorem localGamma_invariant (e : ∀ᵐ x ∂μ, f x = g x + c) :
    h.localGamma d f = h.localGamma d g := by
  have t : patches D f = patches D g := by
    ext p
    constructor
    · intro hp
      have k := patch_transfer isOpen_univ (e.mono fun _ he _ => he) (⟨p,hp⟩ : patches D f)
      simpa using k
    intro hp
    have r : ∀ᵐ x ∂μ, x ∈ univ → g x = f x + -c := by
      filter_upwards [e] with x he _
      rw [he,add_neg_cancel_right]
    simpa using patch_transfer isOpen_univ r (⟨p,hp⟩ : patches D g)
  have k (S T : Set (Set X × F)) (a : ∃ γ, h.IsLocalGamma d S γ)
      (b : ∃ γ, h.IsLocalGamma d T γ) (p : S = T) : a.choose = b.choose := by
    subst T
    rfl
  exact k _ _ _ _ t

theorem localGamma_add_const (f : X → ℝ) (a : ℝ) :
    h.localGamma d (fun x => f x + a) = h.localGamma d f :=
  h.localGamma_invariant d (c := a) (Eventually.of_forall fun _ => rfl)

theorem localGamma_congr (e : f =ᵐ[μ] g) : h.localGamma d f = h.localGamma d g :=
  h.localGamma_invariant d (c := 0) (by simpa)

theorem localGamma_global {u : F} (e : ⇑(D.j u) =ᵐ[μ] f) :
    h.localGamma d f =ᵐ[μ] h.formGamma d u := by
  simpa using h.localGamma_rep d isOpen_univ (e.mono fun _ hx _ => hx)

theorem localGamma_energy {u : F} (e : ⇑(D.j u) =ᵐ[μ] f) :
    Integrable (h.localGamma d f) μ ∧ D.energy u u = ∫ x, h.localGamma d f x ∂μ := by
  have t := h.localGamma_global d e
  exact ⟨(h.formGamma_integrable d _).congr t.symm,
    (h.formGamma_mass d u).symm.trans (integral_congr_ae t.symm)⟩

end
end LiYau.FormData.IsDirichlet
