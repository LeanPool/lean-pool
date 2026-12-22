/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Structure

/-! # Local scalar multiplication and logarithmic calculus -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {U : Set X} {f : X → ℝ}

private lemma patch_ae {p : X → Prop}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᵐ y ∂volume.restrict V, p y) :
    ∀ᵐ y ∂volume.restrict U, p y := by
  choose V ho hx hp using (fun x : U => h x x.property)
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hsub : U ⊆ ⋃ x ∈ s, V x := by
    rw [he]
    exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff V hs p).mpr fun x _ => hp x)

lemma local_gamma_smul (c : ℝ) (hf : localForm U f) :
    ∀ᵐ x ∂volume.restrict U, gamma (fun z => c * f z) x = c^2 * gamma f x := by
  apply patch_ae
  intro x hx
  obtain ⟨V,ho,hx,u,hu⟩ := hf hx
  have h := (gamma_smul c (localForm_iff.mpr ⟨u,EventuallyEq.rfl⟩)).2
  have e : (fun z => c * form.j u z) =ᵐ[volume.restrict V] (fun z => c * f z) :=
    hu.mono fun _ hz => congrArg (c * ·) hz
  refine ⟨V,ho,hx,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae h] with z hz he
  unfold gamma at *
  rw [← slopeD_eq ho hz e,← slopeD_eq ho hz hu,he]

theorem local_gamma_log (ho : IsOpen U) (hf : localForm U f)
    (hc : ContinuousOn f U) (hp : ∀ x ∈ U, 0 < f x) :
    ∀ᵐ x ∂volume.restrict U, gamma (fun z => Real.log (f z)) x = gamma f x / f x ^ 2 := by
  apply patch_ae
  intro x hx
  obtain ⟨V,hv,hxv,hv'⟩ := hf hx
  obtain ⟨u,hu⟩ := hv'
  obtain ⟨q,hq,hq',_⟩ := representative u
  let a := f x / 2
  have ha : 0 < a := half_pos (hp x hx)
  let g := fun z : X => max (q z) a
  have hg : localForm univ g :=
    (gamma_contraction ((LipschitzWith.id (α := ℝ)).max_const a)
      (localForm_iff.mpr ⟨u,hq'⟩)).1
  have hg' : Continuous g := (acContinuous hq).max continuous_const
  have hl := (gamma_chain (Φ := Real.log) (Φ' := fun r => r⁻¹) (I := Ioi 0)
    (fun z => show 0 < g z from ha.trans_le (le_max_right _ _))
    (fun _ hr => Real.hasDerivAt_log (ne_of_gt hr))
    (continuousOn_id.inv₀ (fun _ hr => ne_of_gt hr)) hg' hg).2
  obtain ⟨W,hs,hw,hxw⟩ := mem_nhds_iff.mp
    ((hc.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (hp x hx))))
  have H := hv.inter hw
  have e : g =ᵐ[volume.restrict (V ∩ W)] f := by
    filter_upwards [ae_restrict_of_ae hq',ae_restrict_of_ae_restrict_of_subset
      inter_subset_left hu,ae_restrict_mem H.measurableSet] with z h1 h2 hz
    unfold g
    rw [← h1,h2,max_eq_left (le_of_lt (show a < f z from hs hz.2))]
  have el : Real.log ∘ g =ᵐ[volume.restrict (V ∩ W)] (fun z => Real.log (f z)) :=
    e.mono fun _ hz => congrArg Real.log hz
  refine ⟨_,H,⟨hxv,hxw⟩,?_⟩
  filter_upwards [ae_restrict_mem H.measurableSet,ae_restrict_of_ae hl,e] with z hz h eq
  change gamma (Real.log ∘ g) z = (g z)⁻¹ ^ 2 * gamma g z at h
  unfold gamma at h ⊢
  rw [← slopeD_eq H hz el,← slopeD_eq H hz e,h,eq,inv_pow,div_eq_mul_inv,mul_comm]

end LiYau.Interval
