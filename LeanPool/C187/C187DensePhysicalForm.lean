/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedPhysicalForm
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! The form domain is dense in the separate antisymmetric sector. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace C187.PassB

variable {N M : ℕ}

private theorem permutationSign_mul (p q : SpeciesPermutations N M) :
    permutationSign (p * q) = permutationSign p * permutationSign q := by
  unfold permutationSign
  change (((Equiv.Perm.sign (p.1 * q.1) * Equiv.Perm.sign (p.2 * q.2) : ℤˣ) : ℤ) : ℝ) = _
  rw [map_mul, map_mul]
  push_cast
  ring

private theorem permutationSign_sq (p : SpeciesPermutations N M) : permutationSign p ^ 2 = 1 := by
  unfold permutationSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2) with h | h <;> rw
      [h] <;> norm_num

private noncomputable def averageScale (N M : ℕ) : ℝ :=
  (Fintype.card (SpeciesPermutations N M) : ℝ)⁻¹

private noncomputable def sectorAverage (u : ConfigurationL2 N M) : ConfigurationL2 N M :=
  averageScale N M • ∑ p : SpeciesPermutations N M,
    permutationSign p • Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u

private noncomputable def sectorAverageRep (f : Configuration N M → ℝ) (x : Configuration N M)
    : ℝ :=
  averageScale N M * ∑ p : SpeciesPermutations N M, permutationSign p * f (relabel p x)

private theorem continuous_sectorAverage : Continuous (sectorAverage (N := N) (M := M)) := by
  unfold sectorAverage
  have hp (p : SpeciesPermutations N M) :
      Continuous (fun u : ConfigurationL2 N M ↦
        permutationSign p • Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u) :=
    by
      have hsm : Continuous (fun u : ConfigurationL2 N M ↦ permutationSign p • u) := by fun_prop
      exact hsm.comp (Lp.isometry_compMeasurePreserving (relabel p).measurePreserving).continuous
  have hsm : Continuous (fun u : ConfigurationL2 N M ↦ averageScale N M • u) := by fun_prop
  exact hsm.comp (continuous_finsetSum _ fun p _ ↦ hp p)

private theorem sectorAverage_ae {f : Configuration N M → ℝ} {u : ConfigurationL2 N M}
    (hu : ⇑u =ᵐ[volume] f) : ⇑(sectorAverage u) =ᵐ[volume] sectorAverageRep f := by
  let A := fun p : SpeciesPermutations N M ↦
    Lp.compMeasurePreserving (relabel p) (relabel p).measurePreserving u
  let B := fun p : SpeciesPermutations N M ↦ permutationSign p • A p
  have hA (p : SpeciesPermutations N M) : ⇑(A p) =ᵐ[volume] fun x ↦ f (relabel p x) :=
    (Lp.coeFn_compMeasurePreserving u (relabel p).measurePreserving).trans
      ((relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu)
  have hB (p : SpeciesPermutations N M) :
      ⇑(B p) =ᵐ[volume] fun x ↦ permutationSign p * f (relabel p x) := by
    filter_upwards [Lp.coeFn_smul (permutationSign p) (A p), hA p] with x hx ha
    change B p x = permutationSign p * A p x at hx
    rw [hx, ha]
  have hall := ae_all_iff.2 hB
  filter_upwards [Lp.coeFn_smul (averageScale N M) (∑ p, B p), Lp.coeFn_finsetSum Finset.univ
      B, hall]
    with x hx hs hb
  change sectorAverage u x = averageScale N M * (∑ p, B p) x at hx
  rw [Finset.sum_apply] at hs
  rw [hx, hs, sectorAverageRep]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ hb p

private theorem separatelyAntisymmetric_sectorAverageRep (f : Configuration N M → ℝ) :
    SeparatelyAntisymmetric (sectorAverageRep f) := by
  intro q x
  have hsign (p : SpeciesPermutations N M) : permutationSign p = permutationSign q *
      permutationSign (p * q) := by
    rw [permutationSign_mul, ← mul_assoc, mul_comm (permutationSign q) (permutationSign p),
      mul_assoc, ← pow_two, permutationSign_sq, mul_one]
  have hsum : (∑ p : SpeciesPermutations N M, permutationSign p * f (relabel p (relabel q x))) =
      permutationSign q * ∑ p : SpeciesPermutations N M, permutationSign p * f (relabel p x) := by
    calc
      _ = ∑ p : SpeciesPermutations N M,
          permutationSign q * (permutationSign (p * q) * f (relabel (p * q) x)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← relabel_mul, ← mul_assoc, ← hsign]
      _ = ∑ p : SpeciesPermutations N M, permutationSign q * (permutationSign p * f (relabel p
          x)) :=
        Fintype.sum_equiv (Equiv.mulRight q) _ _ fun _ ↦ rfl
      _ = _ := (Finset.mul_sum ..).symm
  simp only [sectorAverageRep, hsum]
  ring

private theorem sectorAverage_fixes {u : ConfigurationL2 N M}
    (hu : ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x) :
    sectorAverage u = u := by
  apply Lp.ext
  filter_upwards [sectorAverage_ae (ae_eq_refl (⇑u)), ae_all_iff.2 hu] with x havg hsign
  rw [havg, sectorAverageRep]
  have hsum : (∑ p : SpeciesPermutations N M, permutationSign p * u (relabel p x)) =
      ∑ _p : SpeciesPermutations N M, u x := by
    apply Finset.sum_congr rfl
    intro p _
    rw [hsign p, ← mul_assoc, ← pow_two, permutationSign_sq, one_mul]
  rw [hsum]
  have hcard : (Fintype.card (SpeciesPermutations N M) : ℝ) ≠ 0 := by positivity
  rw [averageScale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

private theorem sectorAverageRep_smooth_compact {f : Configuration N M → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (sectorAverageRep f) ∧ HasCompactSupport (sectorAverageRep f) := by
  let F := fun (p : SpeciesPermutations N M) (x : Configuration N M) ↦ permutationSign p * f
      (relabel p x)
  have hF : ∀ p, ContDiff ℝ ∞ (F p) := fun p ↦ contDiff_const.mul (hf.comp (relabel p).contDiff)
  have hFc : ∀ p, HasCompactSupport (F p) := fun p ↦ (hc.comp_homeomorph
      (relabel p).toHomeomorph).mul_left
  have hs : ContDiff ℝ ∞ (fun x ↦ ∑ p, F p x) := ContDiff.sum fun p _ ↦ hF p
  have hsc : HasCompactSupport (fun x ↦ ∑ p, F p x) := by
    have hsum : (∑ p, F p) = (fun x ↦ ∑ p, F p x) := by
      funext x
      rw [Finset.sum_apply]
    rw [← hsum]
    exact HasCompactSupport.finset_sum fun p (_ : p ∈ Finset.univ) ↦ hFc p
  exact ⟨contDiff_const.mul hs, hsc.mul_left⟩

private theorem mem_oscillatorFormDomain_of_smooth
    {ωx ωy : ℝ} {f : Configuration N M → ℝ} {u : ConfigurationL2 N M}
    (heq : ⇑u =ᵐ[volume] f) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ha : SeparatelyAntisymmetric f) : u ∈ oscillatorFormDomain ωx ωy := by
  let D := fun i x ↦ fderiv ℝ f x (EuclideanSpace.basisFun _ ℝ i)
  have d_mem (i : Fin (N + M) × Fin 2) : MemLp (D i) 2 volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have hf₂ : MemLp f 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have hD : HasWeakPartials f D := by
    intro i φ hφ hφc
    have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
    have hdφ : MemLp (fun x ↦ fderiv ℝ φ x (EuclideanSpace.basisFun _ ℝ i)) 2 volume :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply ℝ _)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ((d_mem i).integrable_mul hφ₂)
      (hf₂.integrable_mul hdφ) (hf₂.integrable_mul hφ₂)
      (fun x _ ↦ hs.differentiable (by simp) x) (fun x _ ↦ hφ.differentiable (by simp) x)
  have hw : WeightFinite (oscillatorWeight ωx ωy) f := by
    have hc' : HasCompactSupport ((fun y : ℝ ↦ y ^ 2) ∘ f) :=
      hc.comp_left (by norm_num : (0 : ℝ) ^ 2 = 0)
    exact (((continuous_oscillatorWeight ωx ωy).abs.mul (hs.continuous.pow
        2)).integrable_of_hasCompactSupport hc'.mul_left)
  exact ⟨⟨D, hD.congr heq, d_mem⟩, hw.congr heq, by simp [WeightFinite],
      separatelyAntisymmetric_congr ha heq⟩

/-- Antisymmetrized smooth compactly supported vectors prove density of the
actual oscillator form domain in the manuscript's block sector. -/
theorem closure_oscillatorFormDomain (ωx ωy : ℝ) :
    closure (oscillatorFormDomain (N := N) (M := M) ωx ωy) =
      {u : ConfigurationL2 N M | ∀ p : SpeciesPermutations N M,
        (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x} := by
  ext u
  constructor
  · have hsub : oscillatorFormDomain (N := N) (M := M) ωx ωy ⊆
        {u : ConfigurationL2 N M | ∀ p : SpeciesPermutations N M,
          (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x} := fun _ hu
              ↦ hu.2.2.2
    exact fun h ↦ closure_minimal hsub isClosed_antisymmetricSector h
  · intro hu
    let s : Set (ConfigurationL2 N M) :=
      {u | ∃ f : Configuration N M → ℝ, ⇑u =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
    have hd : Dense s := Lp.dense_hasCompactSupport_contDiff (by norm_num)
    have ha := mem_closure_image continuous_sectorAverage.continuousAt (hd u)
    have hmaps : sectorAverage '' s ⊆ oscillatorFormDomain ωx ωy := by
      rintro _ ⟨v, ⟨f, hf, hc, hs⟩, rfl⟩
      obtain ⟨hs', hc'⟩ := sectorAverageRep_smooth_compact hs hc
      exact mem_oscillatorFormDomain_of_smooth (sectorAverage_ae hf) hs' hc'
        (separatelyAntisymmetric_sectorAverageRep f)
    rw [sectorAverage_fixes hu] at ha
    -- The closure is monotone under enlargement from averaged smooth vectors.
    exact closure_mono hmaps ha

/-- Density is unchanged for every interaction satisfying the physical
relative pair bound. -/
theorem closure_physicalFormDomain_of_relativePairBound {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy : ℝ) :
    closure (physicalFormDomain (N := N) (M := M) ωx ωy w) =
      {u : ConfigurationL2 N M | ∀ p : SpeciesPermutations N M,
        (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x} := by
  rw [physicalFormDomain_eq_oscillatorFormDomain hrel, closure_oscillatorFormDomain]

end C187.PassB

end
