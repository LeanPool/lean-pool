/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Analysis.PlaneFinitePassageExtension

/-! # Finite flight extensions with smooth supplied centers
Source: manuscript §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- Smooth stable centers suffice for the finite flight extension on the unchanged
centered sections. Source: manuscript §2.4, lines 265–280.
Proof: translate the input and output patches by the fixed reference coordinates.
Continuity of the supplied centers gives one parameter neighborhood and one signed
radius on which both translated patches remain in their original intervals. Their
joint smoothness follows by composition; embedding and transversality are unchanged
by these translations. Apply planeFinitePassageExtension along the supplied closed
flight. Pull the result back by the inverse input translation, intersect with the
original open domain, and translate the output back. This retains the reference time
and path and puts every selected closed flight in the same open time extension. -/
theorem flightExtensionOfSmoothCenters {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
    (hcenters : ∀ k, ContDiffOn ℝ ∞ (fun p ↦ movingCenter D p k) D.parameters)
    (hsections :
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0)) :
    ∀ k, ∀ z ∈ R.domain k,
      ∃ (U : Set (Parameters s × ℝ)) (f g : Parameters s × ℝ → ℝ)
        (c : (Parameters s × ℝ) → ℝ → Plane) (J : Set ℝ),
        IsOpen U ∧ z ∈ U ∧ U ⊆ R.domain k ∧
        ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧ IsOpen J ∧
        ContDiffOn ℝ ∞ (fun q : (Parameters s × ℝ) × ℝ ↦ c q.1 q.2) (U ×ˢ J) ∧
        g z = R.flight k z.1 z.2 ∧
        (∀ t ∈ Icc 0 (R.flight k z.1 z.2), c z t = R.path k z.1 z.2 t) ∧
        ∀ w ∈ U,
          Icc 0 (g w) ⊆ J ∧ w.1 ∈ D.parameters ∧
          0 < w.2 ∧ w.2 ∈ HostSectionGaps.centeredInterval D w.1 (previous k) ∧
          f w ∈ HostSectionGaps.centeredInterval D w.1 k ∧
          0 < g w ∧
          IsIntegralCurveOn (c w) (fun _ ↦ parameterField d T w.1) (Icc 0 (g w)) ∧
          c w 0 = HostSectionGaps.centeredParametrization D w.1 (previous k) w.2 ∧
          c w (g w) = HostSectionGaps.centeredParametrization D w.1 k (f w) := by
  intro k z hz
  obtain ⟨hp, hxpos, hx, hy, hL, hode, hstart, hend, _⟩ := R.realizes k z hz
  let y₀ := R.passage k z.1 z.2
  have hD : IsOpen D.parameters := (D.localData k).parameters_open
  have hnear (e : Edge s) (b : ℝ) (hb : b ∈ centeredInterval D z.1 e) :
      ∀ᶠ w : Parameters s × ℝ in nhds (z.1, 0),
        b + w.2 ∈ centeredInterval D w.1 e := by
    have hc : ContinuousAt (fun w : Parameters s × ℝ ↦ movingCenter D w.1 e + (b + w.2))
        (z.1, 0) :=
      have hf : ContinuousAt (fun w : Parameters s × ℝ ↦ w.1) (z.1, 0) := continuousAt_fst
      (((hcenters e).continuousOn.continuousAt (hD.mem_nhds hp)).comp (x := (z.1, (0 : ℝ))) hf).add
        (show ContinuousAt (fun w : Parameters s × ℝ ↦ b + w.2) (z.1, 0) from
          continuousAt_const.add continuousAt_snd)
    have hb' : movingCenter D z.1 e + (b + 0) ∈
        Ioo (-(D.localData e).crossSection.radius) (D.localData e).crossSection.radius := by
      change -(D.localData e).crossSection.radius - movingCenter D z.1 e < b ∧
        b < (D.localData e).crossSection.radius - movingCenter D z.1 e at hb
      constructor <;> linarith [hb.1, hb.2]
    filter_upwards [hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hb')] with w hw
    change -(D.localData e).crossSection.radius - movingCenter D w.1 e < b + w.2 ∧
      b + w.2 < (D.localData e).crossSection.radius - movingCenter D w.1 e
    constructor <;> linarith [hw.1, hw.2]
  obtain ⟨V, K, hV, hpV, hK, h0K, hpatch⟩ := mem_nhds_prod_iff'.mp
    ((hnear (previous k) z.2 hx).and (hnear k y₀ hy))
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (hK.mem_nhds h0K)
  have hinterval : Ioo (-r) r ⊆ K := by
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hrK
  let V₀ := V ∩ D.parameters
  have hV₀ : IsOpen V₀ := hV.inter hD
  have hpV₀ : z.1 ∈ V₀ := ⟨hpV, hp⟩
  have hpatches (p : Parameters s) (hp' : p ∈ V₀) (x : ℝ) (hx' : x ∈ Ioo (-r) r) :
      z.2 + x ∈ centeredInterval D p (previous k) ∧
      y₀ + x ∈ centeredInterval D p k := hpatch (show (p, x) ∈ V ×ˢ K from ⟨hp'.1, hinterval hx'⟩)
  have hsection (e : Edge s) (b : ℝ)
      (hm : ∀ p ∈ V₀, ∀ x ∈ Ioo (-r) r, b + x ∈ centeredInterval D p e) :
      ContDiffOn ℝ ∞ (fun w : Parameters s × ℝ ↦ centeredParametrization D w.1 e (b + w.2))
        (V₀ ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ V₀, InjOn (fun x ↦ centeredParametrization D p e (b + x)) (Ioo (-r) r)) ∧
      (deriv (fun x ↦ centeredParametrization D z.1 e (b + x)) 0) 0 *
        parameterField d T z.1 (centeredParametrization D z.1 e (b + 0)) 1 -
      (deriv (fun x ↦ centeredParametrization D z.1 e (b + x)) 0) 1 *
        parameterField d T z.1 (centeredParametrization D z.1 e (b + 0)) 0 ≠ 0 := by
    have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
    have hb := hm z.1 hpV₀ 0 hzero
    simp only [add_zero] at hb
    refine ⟨?_, ?_, ?_⟩
    · apply (D.localData e).crossSection.parametrization_smooth.comp
        (((hcenters e).comp (s := V₀ ×ˢ Ioo (-r) r) contDiffOn_fst (fun _ hw ↦ hw.1.2)).add
          (contDiffOn_const.add contDiffOn_snd))
      intro w hw
      have h := hm w.1 hw.1 w.2 hw.2
      change -(D.localData e).crossSection.radius - movingCenter D w.1 e < b + w.2 ∧
        b + w.2 < (D.localData e).crossSection.radius - movingCenter D w.1 e at h
      change -(D.localData e).crossSection.radius < movingCenter D w.1 e + (b + w.2) ∧
        movingCenter D w.1 e + (b + w.2) < (D.localData e).crossSection.radius
      constructor <;> linarith [h.1, h.2]
    · intro p hp' x hx' y hy' heq
      have hinj := (hsections p hp'.2 e).2.1.injective
      have heq' : (⟨b + x, hm p hp' x hx'⟩ : centeredInterval D p e) =
          ⟨b + y, hm p hp' y hy'⟩ := hinj heq
      exact add_left_cancel (congrArg Subtype.val heq')
    · have hderiv : deriv (fun x ↦ centeredParametrization D z.1 e (b + x)) 0 =
          deriv (centeredParametrization D z.1 e) b := by
        simpa only [add_zero] using deriv_comp_const_add
          (centeredParametrization D z.1 e) b 0
      simpa only [hderiv, add_zero] using (hsections z.1 hp e).2.2 b hb
  obtain ⟨hi, hii, hit⟩ := hsection (previous k) z.2 (fun p hp x hx ↦ (hpatches p hp x hx).1)
  obtain ⟨ho, hoi, hot⟩ := hsection k y₀ (fun p hp x hx ↦ (hpatches p hp x hx).2)
  obtain ⟨W, f, g, c, J, hW, hbase, hWV, hf, hg, hJ, hc, hgbase, hcref, hflight⟩ :=
    planeFinitePassageExtension V₀ z.1 (parameterField d T) hV₀ hpV₀
      (parameterField_contDiff d T) r hr
      (fun p x ↦ centeredParametrization D p (previous k) (z.2 + x))
      (fun p x ↦ centeredParametrization D p k (y₀ + x)) hi ho hii hoi hit hot
      (R.flight k z.1 z.2) (R.path k z.1 z.2) hL hode
      (by simpa only [add_zero] using hstart) (by simpa only [add_zero] using hend)
  let back : Parameters s × ℝ → Parameters s × ℝ := fun w ↦ (w.1, w.2 - z.2)
  have hback : ContDiff ℝ ∞ back := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  let A := R.domain k ∩ back ⁻¹' W
  have hA : IsOpen A := (R.domain_open k).inter (hW.preimage hback.continuous)
  have hbackz : back z = (z.1, 0) := by simp [back]
  have hAz : z ∈ A := ⟨hz, by change back z ∈ W; rw [hbackz]; exact hbase⟩
  have hm : MapsTo back A W := fun _ hw ↦ hw.2
  refine ⟨A, (fun w ↦ y₀ + f (back w)), g ∘ back, (fun w t ↦ c (back w) t), J,
    hA, hAz, inter_subset_left, contDiffOn_const.add (hf.comp hback.contDiffOn hm),
    hg.comp hback.contDiffOn hm, hJ, ?_, ?_, ?_, ?_⟩
  · exact hc.comp ((hback.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun w hw ↦ ⟨hm hw.1, hw.2⟩)
  · change g (back z) = _
    rw [hbackz, hgbase]
  · intro t ht
    change c (back z) t = _
    rw [hbackz]
    exact hcref t ht
  · intro w hw
    obtain ⟨htime, hfmem, hgpos, hcode, hcstart, hcend⟩ := hflight (back w) hw.2
    obtain ⟨hp', hxpos', hx', _⟩ := R.realizes k w hw.1
    refine ⟨htime, hp', hxpos', hx', ?_, hgpos, hcode, ?_, hcend⟩
    · exact (hpatches w.1 (hWV hw.2).1 (f (back w)) hfmem).2
    · simpa only [back, add_sub_cancel] using hcstart

end Hilbert16.HostCyclicPassage
