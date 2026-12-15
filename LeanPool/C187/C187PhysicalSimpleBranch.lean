/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AmbientSpectralGap
public import LeanPool.C187.C187EigenEnergyExpansion
public import LeanPool.C187.C187GroundVandermonde
public import LeanPool.C187.C187PhysicalHermiteGap
public import LeanPool.C187.C187RelativeGroundBranch

/-! Matching the simple resolvent branch to the exact zero-coupling physical wavefunction. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open C187.Occupation C187.PassB

namespace C187.PassB


variable {N M : ℕ}

/-- The exact physical zero-coupling gap initializes the simple two-sided
branch, with the printed ground vector and energy as its constant terms. -/
theorem physicalSimpleBranch_of_weakResolvent {w : KatoPlane → ℝ}
    (hw : Measurable w) (hRel : PhysicalRelativePairBound N M w)
    {ωx ωy s : ℝ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) (hs : 0 < s)
    (R : ℝ → ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (D : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M)
    (hInit : IsShiftedOscillatorInverse ωx ωy w s (R 0))
    (hSym : (R 0).IsSymmetric)
    (hTaylor : C187.HasQuadraticExpansion R (R 0) D)
    (hPos : ∀ᶠ g : ℝ in 𝓝 0, IsCompactOperator (R g) ∧ (R g).IsSymmetric ∧
      ∀ v : ConfigurationL2 N M, 0 ≤ ⟪R g v, v⟫_ℝ) :
    let H := ConfigurationL2 N M
    let E₀ := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    ∃ (u φ₁ : H) (φ : ℝ → H) (E₁ : ℝ),
      0 < ‖R 0‖ ∧ (⇑u) =ᵐ[volume] zeroCouplingWavefunction ωx ωy ∧
      C187.HasQuadraticExpansion φ u φ₁ ∧
      C187.HasQuadraticExpansion (fun g ↦ ‖R g‖⁻¹ - s) E₀ E₁ ∧
      ∀ᶠ g : ℝ in 𝓝 0, ‖φ g‖ = 1 ∧ 0 < ⟪u, φ g⟫_ℝ ∧
        R g (φ g) = ‖R g‖ • φ g ∧
        (∀ v : H, R g v = ‖R g‖ • v → ∃ a : ℝ, v = a • φ g) := by
  let H : Type := ConfigurationL2 N M
  let S := antisymmetricConfigurationSubmodule N M
  let E₀ := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
  let gap := fillingGap ωx ωy (max N M)
  have hS (u : H) : u ∈ S ↔ ∀ p : SpeciesPermutations N M,
      (fun x ↦ u (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * u x) :=
    mem_antisymmetricConfigurationSubmodule u
  have hClosed : IsClosed (S : Set H) := by
    convert (isClosed_antisymmetricSector (N := N) (M := M)) using 1
    ext v
    exact hS v
  let : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr hClosed.isComplete
  have hy' : 0 < ωy := (mul_nonneg (by positivity) hx.le).trans_lt hy
  have hFreq (j : Fin 2) : 0 < hermiteAxisFrequency ωx ωy j := by
    unfold hermiteAxisFrequency
    split_ifs <;> assumption
  let f := fun j n ↦ normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
  have hc (j : Fin 2) (n : ℕ) : Continuous (f j n) :=
    (normalizedHermiteOrbital_contDiff _ n).continuous
  have hf (j : Fin 2) (n : ℕ) : MemLp (f j n) 2 volume := by
    let v := normalizedHermiteLp (hermiteAxisFrequency ωx ωy j) (hFreq j) n
    have hv : MemLp (⇑v) 2 volume := Lp.memLp v
    exact MemLp.ae_eq (normalizedHermiteLp_ae _ _ _) hv
  let u : H := (Real.sqrt (Fintype.card (SpeciesPermutations N M) : ℝ))⁻¹ •
    signedOccupationSum hc hf (groundOccupation N M)
  have hp : PhysicalOscillatorGap S ωx ωy w s E₀ gap (R 0) u :=
    physicalHermiteGap S hS hw hRel hN hM hx hy hs (R 0) hInit hc hf
  have hu : ‖u‖ = 1 := hp.ground_norm
  have huS : u ∈ S := (hS _).2 hp.ground_mode.1.2.2.2
  have hRange (v : H) : R 0 v ∈ S := (hS _).2 (hInit v).1.2.2.2
  have he : 0 < E₀ + s := by
    dsimp [E₀]
    rw [sector_ground_filling_energy]
    positivity
  let b := (E₀ + gap + s)⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr (by linarith [hp.positive_gap])
  obtain ⟨hNorm, hComp⟩ := C187.ambient_norm_and_gap S huS hu
    (inv_nonneg.mpr he.le) hb hSym hRange hp.ground_inverse hp.inverse_bound hp.inverse_gap
  have hGap : b < ‖R 0‖ := by
    rw [hNorm]
    dsimp [b]
    simpa only [one_div] using one_div_lt_one_div_of_lt he (by linarith [hp.positive_gap])
  have heig : R 0 u = ‖R 0‖ • u := hNorm.symm ▸ hp.ground_inverse
  let : Nontrivial H := ⟨⟨u, 0, fun heq ↦ by rw [heq, norm_zero] at hu; norm_num at hu⟩⟩
  obtain ⟨φ, φ₁, hφ, hEig⟩ :=
    C187.exists_quadraticSimpleTopBranch R D hTaylor hPos hSym hu heig hb hGap hComp
  have hEig' : ∀ᶠ g in 𝓝 0, ‖φ g‖ = 1 ∧ R g (φ g) = ‖R g‖ • φ g :=
    hEig.mono fun g hg ↦ ⟨hg.1, hg.2.2.1⟩
  obtain ⟨E₁, hEnergy⟩ :=
    C187.exists_groundEnergy_quadraticExpansion hTaylor hφ hu heig (hb.trans_lt hGap) hEig' s
  have hE₀ : ‖R 0‖⁻¹ - s = E₀ := by rw [hNorm, inv_inv]; ring
  rw [hE₀] at hEnergy
  refine ⟨u, φ₁, φ, E₁, hb.trans_lt hGap, ?_, hφ, hEnergy, hEig⟩
  exact normalizedGroundOccupationSum_ae (by omega) (by omega) hx hy' hc hf

end C187.PassB
