/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalForm
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! Block permutation symmetry of the actual oscillator and pair weights. -/

@[expose] public section

open MeasureTheory Set

namespace C187.PassB

variable {N M : ℕ}

theorem oscillatorWeight_relabel (ωx ωy : ℝ) (p : SpeciesPermutations N M)
    (x : Configuration N M) :
    oscillatorWeight ωx ωy (relabel p x) = oscillatorWeight ωx ωy x := by
  unfold oscillatorWeight
  exact Fintype.sum_equiv (particleRelabel p).symm _ _ fun a ↦ by simp only [relabel_apply]

private noncomputable def relativePositionLinear (i j : Fin (N + M)) :
    Configuration N M →ₗ[ℝ] KatoPlane :=
  let proj := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (N + M) × Fin 2 ↦ ℝ)
  LinearMap.prod (proj (i, 0) - proj (j, 0)) (proj (i, 1) - proj (j, 1))

private theorem relativePositionLinear_apply (i j : Fin (N + M)) (x : Configuration N M) :
    relativePositionLinear i j x = labeledPositions x i - labeledPositions x j := by
  rfl

private theorem relativePositionLinear_surjective {i j : Fin (N + M)} (hij : i ≠ j) :
    Function.Surjective (relativePositionLinear (N := N) (M := M) i j) := by
  intro z
  refine ⟨WithLp.toLp 2 (fun k ↦ if k = (i, 0) then z.1 else if k = (i, 1) then z.2 else 0), ?_⟩
  rw [relativePositionLinear_apply]
  ext <;> simp [labeledPositions, Ne.symm hij]

/-- An a.e. inversion symmetry on the plane holds a.e. for every labeled pair difference. -/
theorem ae_swap_relativePotential {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (i j : Fin (N + M)) :
    ∀ᵐ x : Configuration N M ∂volume,
      w (labeledPositions x i - labeledPositions x j) =
        w (labeledPositions x j - labeledPositions x i) := by
  by_cases hij : i = j
  · simp [hij]
  have hsurj := relativePositionLinear_surjective (N := N) (M := M) hij
  have hmeas : MeasurableSet {z : KatoPlane | w (-z) = w z} :=
    measurableSet_eq_fun (hw.comp measurable_neg) hw
  have : (volume : Measure KatoPlane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod volume).IsAddHaarMeasure
    infer_instance
  have hrel := (ae_comp_linearMap_mem_iff (relativePositionLinear i j) volume volume hsurj
      hmeas).2 heven
  filter_upwards [hrel] with x hx
  change w (-(labeledPositions x i - labeledPositions x j)) =
    w (labeledPositions x i - labeledPositions x j) at hx
  rwa [neg_sub, eq_comm] at hx

private theorem sum_labeled_pairs_eq_half_offDiag {L : ℕ} (K : Fin L × Fin L → ℝ)
    (hK : ∀ p, K p.swap = K p) :
    (∑ p ∈ labeledPairs L, K p) = (∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, K p) / 2 := by
  classical
  let off := (Finset.univ : Finset (Fin L)).offDiag
  have hlt : off.filter (fun p ↦ p.1 < p.2) = labeledPairs L := by
    ext p
    simp only [off, labeledPairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩
  have hsum : (∑ p ∈ labeledPairs L, K p) = ∑ p ∈ off.filter (fun p ↦ ¬p.1 < p.2), K p := by
    apply Finset.sum_equiv (Equiv.prodComm (Fin L) (Fin L))
    · intro p
      simp only [off, labeledPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      exact ⟨fun h ↦ ⟨h.ne', not_lt.mpr h.le⟩,
        fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1)⟩
    · intro p _
      exact (hK p).symm
  have hadd := Finset.sum_filter_add_sum_filter_not off (fun p ↦ p.1 < p.2) K
  rw [hlt, ← hsum] at hadd
  change (∑ p ∈ labeledPairs L, K p) = (∑ p ∈ off, K p) / 2
  linarith

/-- The actual all-pair Hamiltonian weight is invariant a.e. under independent relabelings.
The argument retains the manuscript's a.e., rather than pointwise, inversion hypothesis. -/
theorem configurationPairWeight_relabel {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (p : SpeciesPermutations N M) :
    (fun x ↦ configurationPairWeight w (relabel p x)) =ᵐ[volume] configurationPairWeight w := by
  have hall : ∀ᵐ x : Configuration N M ∂volume, ∀ i j,
      w (labeledPositions x i - labeledPositions x j) =
        w (labeledPositions x j - labeledPositions x i) :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_swap_relativePotential hw heven i j
  filter_upwards [hall] with x hx
  let K : Fin (N + M) × Fin (N + M) → ℝ :=
    fun a ↦ w (labeledPositions x a.1 - labeledPositions x a.2)
  let e := (particleRelabel p).symm
  have hK (a : Fin (N + M) × Fin (N + M)) : K a.swap = K a := hx a.2 a.1
  have hK' (a : Fin (N + M) × Fin (N + M)) : K (e a.swap.1, e a.swap.2) = K (e a.1, e a.2) :=
    hx (e a.2) (e a.1)
  change (∑ a ∈ labeledPairs (N + M), K (e a.1, e a.2)) = ∑ a ∈ labeledPairs (N + M), K a
  rw [sum_labeled_pairs_eq_half_offDiag _ hK', sum_labeled_pairs_eq_half_offDiag _ hK]
  congr 1
  apply Finset.sum_equiv (e.prodCongr e)
  · intro a
    simp [Finset.mem_offDiag]
  · intro a _
    rfl


/-- The same a.e. pair representative defines the same physical many-body interaction. -/
theorem configurationPairWeight_congr_ae {w v : KatoPlane → ℝ}
    (h : w =ᵐ[volume] v) :
    configurationPairWeight (N := N) (M := M) w =ᵐ[volume] configurationPairWeight v := by
  classical
  let D : Set KatoPlane := {z | w z ≠ v z}
  let G := (toMeasurable volume D)ᶜ
  have hD : volume D = 0 := ae_iff.mp h
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hg : ∀ᵐ z ∂volume, z ∈ G := by
    rw [ae_iff]
    simpa only [G, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable] using hD
  have : (volume : Measure KatoPlane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod volume).IsAddHaarMeasure
    infer_instance
  have H : ∀ᵐ x : Configuration N M ∂volume, ∀ p ∈ labeledPairs (N + M),
      w (labeledPositions x p.1 - labeledPositions x p.2) =
        v (labeledPositions x p.1 - labeledPositions x p.2) := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : p ∈ labeledPairs (N + M)
    · have hp' := ne_of_lt (Finset.mem_filter.mp hp).2
      have hrel := (ae_comp_linearMap_mem_iff (relativePositionLinear p.1 p.2) volume volume
        (relativePositionLinear_surjective (N := N) (M := M) hp') hG).2 hg
      filter_upwards [hrel] with x hx _
      by_contra hn
      apply hx
      apply subset_toMeasurable (volume : Measure KatoPlane) D
      simpa only [D, mem_ofPred_eq, relativePositionLinear_apply] using hn
    · exact Filter.Eventually.of_forall (fun _ hbad => (hp hbad).elim)
  filter_upwards [H] with x hx
  change (∑ p ∈ labeledPairs (N + M), w (labeledPositions x p.1 - labeledPositions x p.2)) =
    ∑ p ∈ labeledPairs (N + M), v (labeledPositions x p.1 - labeledPositions x p.2)
  exact Finset.sum_congr rfl hx

theorem physicalFormDomain_congr_ae {w v : KatoPlane → ℝ}
    (h : w =ᵐ[volume] v) (ωx ωy : ℝ) :
    physicalFormDomain (N := N) (M := M) ωx ωy w = physicalFormDomain ωx ωy v := by
  have hw := configurationPairWeight_congr_ae (N := N) (M := M) h
  ext u
  have hW : WeightFinite (configurationPairWeight w) u ↔ WeightFinite (configurationPairWeight
      v) u :=
    integrable_congr (hw.mono fun x hx => by simp only [hx])
  simp only [physicalFormDomain, antisymmetricFormDomain, Set.mem_ofPred_eq, hW]

theorem physicalForm_congr_ae {w v : KatoPlane → ℝ}
    (h : w =ᵐ[volume] v) (ωx ωy g : ℝ) (u u' : ConfigurationL2 N M) :
    physicalForm ωx ωy g w u u' = physicalForm ωx ωy g v u u' := by
  have hw := configurationPairWeight_congr_ae (N := N) (M := M) h
  have hI : (∫ x : Configuration N M, configurationPairWeight w x * u x * u' x) =
      ∫ x : Configuration N M, configurationPairWeight v x * u x * u' x :=
    integral_congr_ae (hw.mono fun x hx => congrArg (fun c : ℝ => c * u x * u' x) hx)
  unfold physicalForm weightedSchrodingerForm
  rw [hI]

end C187.PassB

end
