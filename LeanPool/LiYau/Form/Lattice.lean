/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LevelZero

/-! # Local lattice stability of the intrinsic energy constraint -/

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


variable {U V : Set X} {f g : X → ℝ}

/-- Continuous local form functions with energy density at most one on U. -/
def AdmissibleOn (U : Set X) (f : X → ℝ) : Prop :=
  ContinuousOn f U ∧ D.LocalDomain U f ∧ ∀ᵐ x ∂μ.restrict U, h.localGamma d f x ≤ 1

theorem admissible_univ : h.AdmissibleOn d univ f ↔ h.Admissible d f := by
  simp [AdmissibleOn,Admissible,continuousOn_univ]

theorem admissible_mono (hf : h.AdmissibleOn d U f) (i : V ⊆ U) : h.AdmissibleOn d V f :=
  ⟨hf.1.mono i,hf.2.1.mono i,ae_restrict_of_ae_restrict_of_subset i hf.2.2⟩

theorem admissible_eq (o : IsOpen U) (cf : ContinuousOn f U)
    (hf : D.LocalDomain U f) (hg : h.AdmissibleOn d U g) :
    ∀ᵐ x ∂μ.restrict U, f x = g x → h.localGamma d f x ≤ 1 := by
  have t : D.LocalDomain U (fun x => f x - g x) := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using hf.linear hg.2.1 1 (-1)
  have q := h.localGamma_add d t hg.2.1
  simp only [sub_add_cancel] at q
  filter_upwards [h.localGamma_level_zero d o (cf.sub hg.1) t,q,hg.2.2] with x hx he hi hz
  erw [hx (sub_eq_zero.mpr hz),Real.sqrt_zero,zero_add] at he
  simpa only [Real.sqrt_one,Real.sqrt_le_one] using he.trans (Real.sqrt_le_sqrt hi)

omit [SigmaFinite μ] in
include h in
theorem local_max (hf : D.LocalDomain U f) (hg : D.LocalDomain U g) :
    D.LocalDomain U (fun y => max (f y) (g y)) := by
  have t : D.LocalDomain U (fun x => f x - g x) := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using hf.linear hg 1 (-1)
  have u : D.LocalDomain U (fun x => |f x - g x|) := by
    intro x hx
    obtain ⟨V,o,m,v,e⟩ := t x hx
    obtain ⟨a,p,_⟩ := h.normal_contraction _ abs_zero abs_lip v
    refine ⟨V,o,m,a,?_⟩
    filter_upwards [e,p] with y he hp hi
    rw [hp,Function.comp_apply,he hi]
  have z : (fun y => max (f y) (g y)) = fun y =>
      (1/2:ℝ) * (1*f y + 1*g y) + 1/2 * |f y - g y| := by
    ext y
    rcases le_total (f y) (g y) with l|l
    · rw [max_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [max_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  rw [z]
  exact (hf.linear hg 1 1).linear u _ _

theorem admissible_max (o : IsOpen U) (hf : h.AdmissibleOn d U f)
    (hg : h.AdmissibleOn d U g) : h.AdmissibleOn d U (fun x => max (f x) (g x)) := by
  have c : ContinuousOn (fun x => max (f x) (g x)) U := by
    have := hf.1
    have := hg.1
    fun_prop
  have k := h.local_max hf.2.1 hg.2.1
  refine ⟨c,k,?_⟩
  filter_upwards [h.admissible_eq d o c k hf,h.admissible_eq d o c k hg] with x hx hy
  rcases le_total (f x) (g x) with l|l
  · exact hy (max_eq_right l)
  exact hx (max_eq_left l)

theorem admissible_neg (hf : h.AdmissibleOn d U f) :
    h.AdmissibleOn d U (fun x => -f x) := by
  obtain ⟨p,q⟩ := h.localGamma_smul d hf.2.1 (-1)
  simp only [neg_one_mul,neg_sq,one_pow,one_mul] at p q
  refine ⟨hf.1.neg,p,?_⟩
  filter_upwards [q,hf.2.2] with x hx he
  rwa [hx]

theorem admissible_min (o : IsOpen U) (hf : h.AdmissibleOn d U f)
    (hg : h.AdmissibleOn d U g) : h.AdmissibleOn d U (fun x => min (f x) (g x)) := by
  have e : (fun x => min (f x) (g x)) = fun x => -max (-f x) (-g x) := by
    ext x
    grind
  rw [e]
  exact h.admissible_neg d (h.admissible_max d o (h.admissible_neg d hf) (h.admissible_neg d hg))

end
end LiYau.FormData.IsDirichlet
