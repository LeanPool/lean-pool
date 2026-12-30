/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Density

/-! # Agreement of the local density with the closed Neumann form -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace LiYau.Interval
noncomputable section

variable {U : Set X} {f g : X → ℝ} {u v : F}

lemma interior_ae : ∀ᵐ (x : X) ∂volume, (x:ℝ) ∈ Ioo (0:ℝ) 1 := by
  apply unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae
    (p := fun x => x ∈ Ioo (0:ℝ) 1)
  rw [show unitInterval = Icc (0:ℝ) 1 from rfl, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma slopeD_patch {p : ℝ → ℝ} (ho : IsOpen U) (hf : OnPatch U f)
    (hc : Continuous (fun x : X => p x)) (he : ∀ᵐ (x : X) ∂volume.restrict U, p x = f x) :
    ∀ᵐ (x : X) ∂volume.restrict U, slopeD f x = deriv p x := by
  filter_upwards [ae_restrict_of_ae interior_ae,ae_restrict_mem ho.measurableSet] with x hi hx
  rw [slopeD,indicator_of_mem (show x ∈ good f from ⟨_,ho,hx,hf⟩)]
  apply Filter.EventuallyEq.deriv_eq
  have H := (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt (x := (x:ℝ))
  filter_upwards [isOpen_Ioo.mem_nhds hi,
    H.preimage_mem_nhds (ho.mem_nhds (by rw [projIcc_of_mem _ x.property]; exact hx))]
    with z hz hz'
  unfold ext
  rw [precise_eq ho hc he hz', projIcc_of_mem _ (Ioo_subset_Icc_self hz)]

theorem slopeD_lift (ho : IsOpen U) (hu : ⇑(form.j u) =ᵐ[volume.restrict U] f) :
    slopeD f =ᵐ[volume.restrict U] ⇑(grad u) := by
  obtain ⟨p,hp,he,hd⟩ := representative u
  have h := slopeD_patch (p := p) ho ⟨u,hu⟩ (acContinuous hp)
    (EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae he)) hu)
  exact EventuallyEq.trans h (ae_restrict_of_ae hd)

theorem slopeD_form (hu : ⇑(form.j u) =ᵐ[volume] f) : slopeD f =ᵐ[volume] ⇑(grad u) := by
  simpa using slopeD_lift (u := u) (f := f) isOpen_univ (by simpa)

theorem cross_energy (hu : ⇑(form.j u) =ᵐ[volume] f) (hv : ⇑(form.j v) =ᵐ[volume] g) :
    Integrable (cross f g) volume ∧ form.energy u v = ∫ x, cross f g x := by
  have he : (fun x => grad u x * grad v x) =ᵐ[volume] cross f g :=
    (slopeD_form hu).symm.mul (slopeD_form hv).symm
  exact ⟨((Lp.memLp (grad u)).integrable_mul (Lp.memLp (grad v))).congr he,
    (energy_integral u v).trans (integral_congr_ae he)⟩

theorem gamma_energy (hu : ⇑(form.j u) =ᵐ[volume] f) :
    Integrable (gamma f) volume ∧ form.energy u u = ∫ x, gamma f x := by
  simpa only [show gamma f = cross f f from funext fun _ => sq _] using cross_energy hu hu

theorem lipschitz_lift {k : ℝ≥0} (hl : LipschitzWith k f) :
    ∃ u : F, ⇑(form.j u) =ᵐ[volume] f := by
  let p : ℝ → ℝ := fun t => f (projIcc 0 1 zero_le_one t)
  have hl' : LipschitzWith k p := by
    simpa only [mul_one,Function.comp_def,p] using hl.comp (LipschitzWith.projIcc (zero_le_one
      (α:=ℝ)))
  have hp := hl'.lipschitzOnWith.absolutelyContinuousOnInterval (a:=0) (b:=1)
  have hb : ∀ᵐ (x : X) ∂volume, ‖deriv p x‖ ≤ (k:ℝ) :=
    (ac_deriv_ae hp).mono fun _ hx => hx.hasDerivAt.le_of_lipschitz hl'
  have hm : MemLp (fun x : X => deriv p x) 2 volume :=
    MemLp.of_bound ((measurable_deriv p).comp measurable_subtypeVal).aestronglyMeasurable k hb
  obtain ⟨u,hu,_⟩ := of_ac hp (w := hm.toLp _) hm.coeFn_toLp.symm
  refine ⟨u,hu.mono ?_⟩
  intro x hx
  rw [hx,show p x = f x by unfold p; rw [projIcc_of_mem _ x.property]]

/-- The interval case of Lemma Lipschitz-calculus (a), on an arbitrary open set. -/
theorem local_lipschitz {k : ℝ≥0} (ho : IsOpen U) (hl : LipschitzOnWith k f U) :
    localForm U f ∧ ∀ᵐ x ∂volume.restrict U, gamma f x ≤ (k:ℝ)^2 := by
  obtain ⟨g,hg,he⟩ := hl.extend_real
  obtain ⟨u,hu⟩ := lipschitz_lift hg
  have ha : g =ᵐ[volume.restrict U] f :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hz => (he hz).symm
  have hf : OnPatch U f := ⟨u,EventuallyEq.trans (ae_restrict_of_ae hu) ha⟩
  refine ⟨fun _ hx => ⟨_,ho,hx,hf⟩,?_⟩
  let p : ℝ → ℝ := fun t => g (projIcc 0 1 zero_le_one t)
  have hp : LipschitzWith k p := by
    simpa only [mul_one,Function.comp_def,p] using hg.comp (LipschitzWith.projIcc (zero_le_one
      (α:=ℝ)))
  have eq : (fun x : X => p x) = g := by
    funext x
    unfold p
    rw [projIcc_of_mem _ x.property]
  have hs := slopeD_patch (p := p) ho hf (by rw [eq]; exact hg.continuous)
    (show (fun x : X => p x) =ᵐ[volume.restrict U] f by rw [eq]; exact ha)
  have hd := ac_deriv_ae (hp.lipschitzOnWith.absolutelyContinuousOnInterval (a:=0) (b:=1))
  filter_upwards [hs,ae_restrict_of_ae hd] with x hx h
  rw [gamma,hx,← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.hasDerivAt.le_of_lipschitz hp) _

end
end LiYau.Interval
