/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualSeedMeanInvariantSpace
public import LeanPool.CyclicCompressionKMS.C126RestrictedTraceNormInverse
public import LeanPool.CyclicCompressionKMS.C126SharpDensityPerturbationDraft

/-!
DRE2's finite-sample exact physical preparation for the literal accepted
Haar/IC estimator family. The real restricted inverse and the corrected
state's physicalness are derived. The finite-N near-identity and residual
smallness estimates remain explicit hypotheses; no eventual or universal
exactification statement is asserted here.
-/

@[expose] public section

noncomputable section
namespace C126ActualFiniteSampleExactSeed

open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualSeedMeanInvariantSpace C126RestrictedTraceNormInverse
open C126SharpDensityPerturbation C126TraceNormCore C126QuantumJordanMixture
open scoped ComplexOrder MatrixOrder

attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Conjugation is additive at arbitrary complex matrices, including differences. -/
theorem orbit_sub (X Y : Mat T) (g : G) :
    orbit V (X - Y) g = orbit V X g - orbit V Y g := by
  apply Matrix.of.injective
  change V.matrix g * (Matrix.of X - Matrix.of Y) * (V.matrix g)ᴴ =
    V.matrix g * Matrix.of X * (V.matrix g)ᴴ - V.matrix g * Matrix.of Y * (V.matrix g)ᴴ
  simp only [Matrix.mul_sub, Matrix.sub_mul]

omit [T2Space G] in
/-- The actual residual lies in the actual V_H. No invariant-output,
trace-preservation or Hermitian-preservation premise is supplied separately. -/
theorem residual_mem_fixedTracelessHermitian (N : ℕ) (σ : Mat T)
    (hσ : (Matrix.of σ).IsHermitian)
    (hfixed : ∀ g : G, orbit U ρ g = ρ → orbit V σ g = σ) :
    familyMean U V ρ hd hρ N σ - σ ∈ fixedTracelessHermitian U V ρ := by
  refine ⟨(familyMean_hermitian U V ρ hd hρ N σ hσ).sub hσ, ?_, ?_⟩
  · change Matrix.trace (Matrix.of (familyMean U V ρ hd hρ N σ) - Matrix.of σ) = 0
    rw [Matrix.trace_sub]
    change tr (familyMean U V ρ hd hρ N σ) - tr σ = 0
    rw [familyMean_trace, sub_self]
  · intro g hg
    rw [orbit_sub, familyMean_source_stabilizer_fixed U V ρ hd hρ N σ g hg,
      hfixed g hg]

omit [T2Space G] in
/-- Finite-N full-rank correction for the literal source-only family mean.
The residual is measured in the accepted trace norm; the output is an actual
density, positive definite/invertible, fixed by every source stabilizer element,
and sent exactly to sigma by the same estimator mean. -/
theorem exists_fullRank_exact_seed (N : ℕ) (σ : Mat T)
    (hσ : Density (Matrix.of σ))
    (hfixed : ∀ g : G, orbit U ρ g = ρ → orbit V σ g = σ)
    (κ lam : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hnear : NearIdentity (fixedTracelessHermitian U V ρ)
      (familyMeanOnFixed U V ρ hd hρ N) κ)
    (hmargin : (Matrix.of σ - lam • (1 : Matrix T T ℂ)).PosSemidef)
    (hsmall : (traceNorm (familyMean U V ρ hd hρ N σ - σ) / 2) / (1 - κ) < lam) :
    ∃ ν : Mat T,
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      (∀ g : G, orbit U ρ g = ρ → orbit V ν g = ν) ∧
      familyMean U V ρ hd hρ N ν = σ ∧
      traceNorm (ν - σ) / 2 ≤
        (traceNorm (familyMean U V ρ hd hρ N σ - σ) / 2) / (1 - κ) := by
  let W : Submodule ℝ (Matrix T T ℂ) := fixedTracelessHermitian U V ρ
  let R : W := ⟨familyMean U V ρ hd hρ N σ - σ,
    residual_mem_fixedTracelessHermitian U V ρ hd hρ N σ hσ.1.isHermitian hfixed⟩
  obtain ⟨Y, hYeq, hYbound, _⟩ := correction_with_half_traceNorm_bound W
    (fun X => X.property.1) (familyMeanOnFixed U V ρ hd hρ N) κ hκ0 hκ1 hnear R
  let y : Mat T := Matrix.of.symm Y.val
  have hYsmall : traceNorm y / 2 < lam :=
    lt_of_le_of_lt hYbound hsmall
  have hphys := fullRank_density_add_of_half_traceNorm_lt (Matrix.of σ)
    (Matrix.of y) lam hσ Y.property.1 Y.property.2.1 hmargin hYsmall
  refine ⟨σ + y, hphys.1, hphys.2.1, hphys.2.2, ?_, ?_, ?_⟩
  · intro g hg
    have hyfixed : orbit V y g = y := Y.property.2.2 g hg
    rw [orbit_add, hfixed g hg, hyfixed]
  · have hmatrix : familyMean U V ρ hd hρ N y =
        -(familyMean U V ρ hd hρ N σ - σ) :=
      congrArg (fun Z : W => Z.val) hYeq
    rw [familyMean_add, hmatrix]
    abel
  · have hdiff : σ + y - σ = y := by abel
    rw [hdiff]
    exact hYbound

/-- Every positive-definite density has an actual strictly positive spectral
margin. Trace normalization explicitly rules out the empty matrix index type. -/
theorem positiveDefinite_density_has_spectral_margin (σ : Matrix T T ℂ)
    (hσ : Density σ) (hp : σ.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ (σ - lam • (1 : Matrix T T ℂ)).PosSemidef := by
  classical
  cases isEmpty_or_nonempty T with
  | inl hempty =>
    let := hempty
    have htr0 : Matrix.trace σ = 0 := by simp [Matrix.trace]
    exact False.elim (one_ne_zero (hσ.2.symm.trans htr0))
  | inr hnon =>
    let := hnon
    let E : Finset ℝ := Finset.univ.image hp.isHermitian.eigenvalues
    have hE : E.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let lam := E.min' hE
    have hlam : 0 < lam := by
      have hm := Finset.min'_mem E hE
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      change 0 < E.min' hE
      rw [← hi]
      exact hp.eigenvalues_pos i
    have hle (i : T) : lam ≤ hp.isHermitian.eigenvalues i :=
      Finset.min'_le E _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    refine ⟨lam, hlam, ?_⟩
    have hs := spectralMap_posSemidef_of_eigenvalues hp.isHermitian
      (fun x => x - lam) (fun i => sub_nonneg.mpr (hle i))
    have heq : spectralMap hp.isHermitian (fun x => x - lam) =
        σ - lam • (1 : Matrix T T ℂ) := by
      calc
        _ = spectralMap hp.isHermitian id -
            spectralMap hp.isHermitian (fun _ => lam) :=
          spectralMap_sub hp.isHermitian id (fun _ => lam)
        _ = _ := by rw [spectralMap_id, spectralMap_const]
    rwa [heq] at hs

end C126ActualFiniteSampleExactSeed
