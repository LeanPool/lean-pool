/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseTensorBasis

/-! The exponential transverse leakage is uniform over every coefficient tensor,
including nonseparable superpositions, in a cube of any positive dimension. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory
open scoped ENNReal

private theorem tensor_slice {a : ℝ} (ha : 0 < a) (M J d : ℕ) (i : Fin (d + 1))
    (c : (Fin (d + 1) → Fin J) → ℂ) (z : Fin d → ℝ) :
    ∃ D : Fin J → ℂ, ∀ r,
      tensorSpatial (d+1) J (basisWave ha M J) c (WithLp.toLp 2 (i.insertNth r z)) =
        transversePacket a M D r := by
  classical
  let A (j : Fin (d+1) → Fin J) : ℂ := c j * ∏ l, basisWave ha M J (j (i.succAbove l)) (z l)
  let s (j : Fin J) : ℂ := ∑ k : {k : Fin (d+1) → Fin J // k i = j}, A k.val
  refine ⟨∑ j, s j • basisCoeff ha M J j,?_⟩
  intro r
  calc
    _ = ∑ j, A j * basisWave ha M J (j i) r := by
      unfold tensorSpatial
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      unfold A
      ring
    _ = ∑ j : Fin J, ∑ k : {k : Fin (d+1) → Fin J // k i = j}, A k.val * basisWave ha M J (k.val
        i) r := by
      rw [← Fintype.sum_fiberwise (fun j : Fin (d+1) → Fin J => j i)]
    _ = ∑ j, s j * basisWave ha M J j r := by
      apply Finset.sum_congr rfl
      intro j _
      unfold s
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [k.property]
    _ = _ := by
      let L := transversePacketLinear a M J
      change _ = L (∑ j, s j • basisCoeff ha M J j) r
      rw [map_sum]
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rfl

private theorem coordinate_split_integral (d : ℕ) (i : Fin (d + 1))
    (f : TensorSpace (d + 1) → ℝ) (hf : Integrable f)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ x in {x : TensorSpace (d+1) | x i ∈ s}, f x) =
      ∫ z : Fin d → ℝ, ∫ r in s, f (WithLp.toLp 2 (i.insertNth r z)) := by
  let E := TensorSpace (d+1)
  let e := ((MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i)
  have hm : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (d+1)))
  let S : Set E := {x | x i ∈ s}
  have hS : MeasurableSet S := hs.preimage ((PiLp.continuous_apply 2 _ i).measurable)
  let F := S.indicator f
  have HF : Integrable F := hf.integrableOn.integrable_indicator hS
  have Hf : Integrable (fun p => F (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    (hm.symm e).integrable_comp_of_integrable HF
  rw [← integral_indicator hS]
  calc
    _ = ∫ p, F (e.symm p) ∂(volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)) :=
      ((hm.symm e).integral_comp' F).symm
    _ = ∫ z : Fin d → ℝ, ∫ r, F (e.symm (r,z)) := integral_prod_symm _ Hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards with r
      have hrep : e.symm (r,z) = WithLp.toLp 2 (i.insertNth r z) := rfl
      rw [hrep]
      have he : WithLp.toLp 2 (i.insertNth r z) ∈ S ↔ r ∈ s := by
        change (i.insertNth r z : Fin (d+1) → ℝ) i ∈ s ↔ r ∈ s
        rw [Fin.insertNth_apply_same]
      by_cases hr : r ∈ s
      · exact indicator_of_mem (he.mpr hr) f |>.trans (indicator_of_mem hr (fun t : ℝ => f
          (WithLp.toLp 2 (i.insertNth t z)))).symm
      · exact indicator_of_notMem (fun h => hr (he.mp h)) f |>.trans (indicator_of_notMem hr (fun
          t : ℝ => f (WithLp.toLp 2 (i.insertNth t z)))).symm

theorem tensor_coordinate_leakage {a B : ℝ} (ha : 0 < a) (M d : ℕ) (hb : 5 * a * ((M : ℝ) + 1) ≤ B)
    (c : (Fin (d + 1) → Fin (M + 1)) → ℂ) (i : Fin (d + 1)) :
    let f := tensorSpatial (d+1) (M+1) (basisWave ha M (M+1)) c
    (∫ x in {x : TensorSpace (d+1) | x i ∈ transverseTail a}, ‖f x‖^2) ≤
      (16*a*transverseMass a) * (1/2:ℝ)^M * ∫ x, ‖f x‖^2 := by
  intro f
  have hcert := actual_tensor_frequency ha M (d+1) hb c
  have hI : Integrable (fun x => ‖f x‖^2) := by
    have hm := inverse_memLp_of_L1_L2 hcert.1 hcert.2.1
    have hfn := funext hcert.2.2.2
    rw [hfn] at hm
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hT : MeasurableSet (transverseTail a) := measurableSet_le measurable_const
      continuous_abs.measurable
  let F (x : TensorSpace (d+1)) := ‖f x‖^2
  let k : ℝ := (16*a*transverseMass a) * (1/2:ℝ)^M
  have hn : 0 ≤ transverseMass a := integral_nonneg fun _ => sq_nonneg _
  have hk : 0 ≤ k := by positivity
  change (∫ x in {x : TensorSpace (d+1) | x i ∈ transverseTail a}, F x) ≤ k * ∫ x, F x
  have hwhole := coordinate_split_integral d i F hI univ MeasurableSet.univ
  simp only [mem_univ,Set.ofPred_true,setIntegral_univ] at hwhole
  rw [coordinate_split_integral d i F hI _ hT,hwhole]
  rw [← integral_const_mul]
  have hfull : Integrable (fun p : ℝ × (Fin d → ℝ) => F (WithLp.toLp 2 (i.insertNth p.1 p.2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) := by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ))
    have hm : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_toLp (Fin (d+1))).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).symm _)
    exact hm.integrable_comp_of_integrable hI
  have hrestr : Integrable (fun p : ℝ × (Fin d → ℝ) => F (WithLp.toLp 2 (i.insertNth p.1 p.2)))
      (((volume : Measure ℝ).restrict (transverseTail a)).prod (volume : Measure (Fin d → ℝ))) :=
    hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  apply integral_mono hrestr.integral_prod_right (hfull.integral_prod_right.const_mul k)
  intro z
  obtain ⟨D,hD⟩ := tensor_slice ha M (M+1) d i c z
  change (∫ r in transverseTail a, ‖f (WithLp.toLp 2 (i.insertNth r z))‖^2) ≤
    k * ∫ r, ‖f (WithLp.toLp 2 (i.insertNth r z))‖^2
  simp_rw [show ∀ r, f (WithLp.toLp 2 (i.insertNth r z)) = transversePacket a M D r from hD]
  apply (transverse_leakage_relative ha M D).trans
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (transverse_packet_energy_integrable ha M D) (ae_of_all _ fun _ =>
        sq_nonneg _)) hk

end C182Rank
