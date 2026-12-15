/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalOccupationSpectrum
public import LeanPool.C187.C187HermiteSectorEigenform
public import LeanPool.C187.C187FillingAttainment

/-! The exact unperturbed oscillator gap for the normalized Hermite occupation sums. -/

@[expose] public section

open MeasureTheory C187.Occupation
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}


/-- The normalized native lowest longitudinal filling is the unique ground ray.
The first allowed promotion attains the exact gap on its orthogonal complement. -/
theorem physicalHermiteGap
    (S : Submodule ℝ (ConfigurationL2 N M))
    (hS : ∀ u, u ∈ S ↔ ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * u x))
    {w : KatoPlane → ℝ} (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy shift : ℝ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) (hshift : 0 < shift)
    (R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (hR : IsShiftedOscillatorInverse ωx ωy w shift R) :
    let f := fun j n ↦ normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
    ∀ (hc : ∀ j n, Continuous (f j n)) (hf : ∀ j n, MemLp (f j n) 2 volume),
      PhysicalOscillatorGap S ωx ωy w shift
        (sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M))
        (fillingGap ωx ωy (max N M)) R
        ((Real.sqrt (Fintype.card (SpeciesPermutations N M) : ℝ))⁻¹ •
          signedOccupationSum hc hf (groundOccupation N M)) := by
  intro f hc hf
  classical
  let I := Fin (N + M) → Orbital
  let H := ConfigurationL2 N M
  let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
  let gap := fillingGap ωx ωy (max N M)
  let d := (Fintype.card (SpeciesPermutations N M) : ℝ)
  let gs := signedOccupationSum hc hf (groundOccupation N M)
  let ground := (Real.sqrt d)⁻¹ • gs
  let raw : I → H := occupationTensorL2 hc hf
  let mode (a : I) : H := d⁻¹ • signedOccupationSum hc hf a
  have hd : 0 < d := by dsimp only [d]; positivity
  have hGap : 0 < gap := fillingGap_pos hx hy
  have hωy : 0 < ωy := (mul_nonneg (by positivity) hx.le).trans_lt hy
  have hEshift : 0 < E + shift := by
    dsimp only [E]
    rw [sector_ground_filling_energy]
    positivity
  have hfreq (j : Fin 2) : 0 < hermiteAxisFrequency ωx ωy j := by
    unfold hermiteAxisFrequency
    split_ifs <;> assumption
  have hscalar (j : Fin 2) (n : ℕ) :
      (hf j n).toLp (f j n) = normalizedHermiteLp (hermiteAxisFrequency ωx ωy j) (hfreq j) n := by
    apply Lp.ext
    exact (hf j n).coeFn_toLp.trans (normalizedHermiteLp_ae _ (hfreq j) n).symm
  have ho (j : Fin 2) : Orthonormal ℝ (fun n ↦ (hf j n).toLp (f j n)) := by
    simp only [hscalar]
    exact normalizedHermiteLp_orthonormal _ (hfreq j)
  have ht (j : Fin 2) (u : Lp ℝ 2 (volume : Measure ℝ))
      (hu : ∀ n, ⟪u, (hf j n).toLp (f j n)⟫_ℝ = 0) : u = 0 := by
    apply normalizedHermiteLp_orthogonal_eq_zero _ (hfreq j) u
    intro n
    simpa only [hscalar, real_inner_comm u] using hu n
  have hbot : (Submodule.span ℝ (Set.range raw))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    apply occupationTensor_total_of_total hc hf ht u
    intro a
    exact (Submodule.mem_orthogonal' _ _).mp hu (raw a)
      (Submodule.subset_span (Set.mem_range_self a))
  let B : HilbertBasis I ℝ H :=
    HilbertBasis.mkOfOrthogonalEqBot (orthonormal_occupationTensorL2 hc hf ho) hbot
  have hB (a : I) : B a = raw a :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ hbot) a
  have hproject (a : I) (u : H) (hu : u ∈ S) : ⟪B a, u⟫_ℝ = ⟪mode a, u⟫_ℝ := by
    calc
      _ = ⟪u, raw a⟫_ℝ := (congrArg (fun x : H ↦ ⟪x, u⟫_ℝ) (hB a)).trans (real_inner_comm _ _)
      _ = d⁻¹ * (d * ⟪u, raw a⟫_ℝ) := (inv_mul_cancel_left₀ hd.ne' _).symm
      _ = d⁻¹ * ⟪u, signedOccupationSum hc hf a⟫_ℝ :=
        congrArg (d⁻¹ * ·) (inner_signedOccupationSum_of_sector hc hf u ((hS u).mp hu) a).symm
      _ = ⟪mode a, u⟫_ℝ := by
        change _ = ⟪d⁻¹ • signedOccupationSum hc hf a, u⟫_ℝ
        rw [real_inner_smul_left, real_inner_comm u]
  have hSigned (a : I) : IsPhysicalOscillatorMode ωx ωy w
      (labeledOccupationEnergy ωx ωy a) (signedOccupationSum hc hf a) := by
    unfold IsPhysicalOscillatorMode
    rw [physicalFormDomain_eq_oscillatorFormDomain hrel]
    exact signedHermiteOccupationSum_eigenform hx hωy w a hc hf
  have hm (a : I) : IsPhysicalOscillatorMode ωx ωy w (labeledOccupationEnergy ωx ωy a) (mode a) :=
    (hSigned a).smul hw hrel d⁻¹
  have hgi₁ : Function.Injective (firstOccupation (groundOccupation N M)) := by
    intro i j hij
    apply Fin.ext
    simpa only [firstOccupation_ground] using congrArg Prod.fst hij
  have hgi₂ : Function.Injective (secondOccupation (groundOccupation N M)) := by
    intro i j hij
    apply Fin.ext
    simpa only [secondOccupation_ground] using congrArg Prod.fst hij
  have heground : labeledOccupationEnergy ωx ωy (groundOccupation N M) = E := by
    rw [labeledOccupationEnergy_eq_fillingEnergy ωx ωy hgi₁ hgi₂,
      firstFilling_ground, secondFilling_ground]
  have hground : IsPhysicalOscillatorMode ωx ωy w E ground :=
    (heground ▸ hSigned (groundOccupation N M)).smul hw hrel (Real.sqrt d)⁻¹
  have hsqrt : ‖gs‖ = Real.sqrt d :=
    (Real.sqrt_sq (norm_nonneg gs)).symm.trans
      (congrArg Real.sqrt (norm_sq_signedOccupationSum hc hf ho hgi₁ hgi₂))
  have hgn : ‖ground‖ = 1 := by
    change ‖(Real.sqrt d)⁻¹ • gs‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hsqrt, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne']
  have hmin (a : I) (hn : mode a ≠ 0) : E ≤ labeledOccupationEnergy ωx ωy a := by
    have hsect := (hm a).1.2.2.2
    have hms := (hS _).2 hsect
    have hraw : ⟪mode a, raw a⟫_ℝ ≠ 0 := by
      intro hz
      apply hn
      have hpair := (hproject a (mode a) hms).symm
      rw [hB, real_inner_comm (mode a) (raw a), hz, real_inner_self_eq_norm_sq] at hpair
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpair)
    have hi₁ : Function.Injective (firstOccupation a) := by
      by_contra hi
      exact hraw (occupationTensorL2_coefficient_zero_of_repeated hc hf (mode a) hsect a
          (Or.inl hi))
    have hi₂ : Function.Injective (secondOccupation a) := by
      by_contra hi
      exact hraw (occupationTensorL2_coefficient_zero_of_repeated hc hf (mode a) hsect a
          (Or.inr hi))
    rw [labeledOccupationEnergy_eq_fillingEnergy ωx ωy hi₁ hi₂]
    by_cases h : firstFilling a = groundFilling N ∧ secondFilling a = groundFilling M
    · rw [h.1, h.2]
    · exact (le_add_of_nonneg_right hGap.le).trans
        (sector_filling_energy_add_gap_le hN hM hx hy (card_firstFilling hi₁)
          (card_secondFilling hi₂) (not_and_or.mp h))
  obtain ⟨a, ha₁, ha₂, _, haE⟩ := exists_labeledOccupation_gap ωx ωy hN hM
  have hfirst : IsPhysicalOscillatorMode ωx ωy w (E + gap) (mode a) := haE ▸ hm a
  have hfirstNZ : mode a ≠ 0 := by
    have hn : signedOccupationSum hc hf a ≠ 0 := by
      intro h
      have hzero : (0 : ℝ) = d := by
        simpa [h] using norm_sq_signedOccupationSum hc hf ho ha₁ ha₂
      exact hd.ne' hzero.symm
    exact smul_ne_zero (inv_ne_zero hd.ne') hn
  refine physicalOscillatorGap_of_projectedBasis S hS hw hrel hEshift hGap hshift R hR B mode
    (labeledOccupationEnergy ωx ωy) hproject hm hground hgn hfirst hfirstNZ hmin ?_
  intro a u hu hort hcoeff
  have hgs : ⟪u, gs⟫_ℝ = 0 := by
    have h := hort
    change ⟪(Real.sqrt d)⁻¹ • gs, u⟫_ℝ = 0 at h
    rw [real_inner_smul_left, real_inner_comm u gs] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hd).ne')
  have hraw : ⟪u, raw a⟫_ℝ ≠ 0 := by
    simpa only [real_inner_comm u, hB] using hcoeff
  exact labeledOccupationEnergy_add_gap_le_of_coefficient_ne_zero hc hf hN hM hx hy u ((hS u).mp hu)
    hgs (firstFilling_ground N M) (secondFilling_ground N M) hraw

end C187.PassB
