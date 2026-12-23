/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step1
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step2
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step3
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# Energy measures are diffuse and act through `w̃` (`energylem-measure`)

The standing assumptions
are explicit hypotheses.

Global part: `λ` is an energy measure on `𝓜 = P.carrier Ω` (`IsEnergyMeasure`). "`|λ|` does not
charge polar sets" is stated for Borel subsets of `𝓜` with polar image, and "`λ = λ_d`" as
`(λ, 0, 0)` being the capacitary decomposition of `λ`. The pairing `⟨λ, ·⟩` is every `L ∈ V'` with
`IsEnergyPairing`, and `w̃` is every quasi continuous representative of `w` on `𝓜`.

Local part: a signed Radon measure `m` on the open set `Q` is a `Radon.LocalSigned Q` (its Jordan
pair, as in `IsRecordRadius`), and `∫ φ dm = ∫ φ dm⁺ - ∫ φ dm⁻`. A ball `B ⋐ Q` is a Euclidean ball
`euclidBall x r` whose closed ball lies in `Q`; "`m|_B ∈ (W^{1,p}_0(B))'`" is the energy-measure
bound of `IsEnergyMeasure` for the Dirichlet problem on `B`, written for `m⁺ - m⁻`. The pairing
`⟨m, w⟩` of a bounded `w ∈ W^{1,p}(Q)` with compact support in `Q` is defined in the proof
through a partition of unity; it is stated here by what determines it: it is the limit
of `∫ φ_i dm` along every sequence of smooth `φ_i` supported in one compact subset of `Q` with
`φ_i → w` in `W^{1,p}(Q)`, and the conclusion is that this limit is `∫_Q w̃ dm`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- `energylem-measure`: an energy measure `λ` on `𝓜` does not charge
polar sets, so `λ = λ_d`, and `⟨λ, w⟩ = ∫_𝓜 w̃ dλ` for `w ∈ V ∩ L^∞(Ω)`; a signed Radon measure
`m` on an open `Q` whose restrictions to balls `B ⋐ Q` lie in `(W^{1,p}_0(B))'` does not charge
polar sets, and `⟨m, w⟩ = ∫_Q w̃ dm` for bounded `w ∈ W^{1,p}(Q)` with compact support in `Q`. -/
theorem energylem_measure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- the energy measure `λ` on `𝓜`
    (∀ (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)), IsEnergyMeasure P Ω hΩb p μ →
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
        μ.totalVariation E = 0) ∧
      IsCapacitaryDecomposition p P Ω hΩb μ μ 0 0 ∧
      ∀ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L →
      ∀ w : ↥(P.testSubmodule Ω p),
        MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL (w : SobolevSpace Ω p) f →
        μ.Integrable (fun x => f (x : Fin n → ℝ)) ∧
        L w = ∫ᵛ x, f (x : Fin n → ℝ) ∂<•μ) ∧
    -- the local measure `m` on `Q`
    (∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q),
      (∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) →
        ∃ c : ℝ, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) →
          ∃ w : SobolevSpace (euclidBall x r) p,
            w.value =ᵐ[volume.restrict (euclidBall x r : Set (Fin n → ℝ))] φ ∧
            Integrable (fun y : Q => φ (y : Fin n → ℝ)) m.pos ∧
            Integrable (fun y : Q => φ (y : Fin n → ℝ)) m.neg ∧
            |(∫ y, φ (y : Fin n → ℝ) ∂m.pos) - ∫ y, φ (y : Fin n → ℝ) ∂m.neg| ≤ c * ‖w‖) →
      (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
        m.pos E = 0 ∧ m.neg E = 0) ∧
      ∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev Q p (le_of_lt (one_lt_two.trans hp)) w G →
        MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
        (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
          ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → w x = 0) →
      ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
        f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
        Integrable (fun y : Q => f (y : Fin n → ℝ)) m.pos ∧
        Integrable (fun y : Q => f (y : Fin n → ℝ)) m.neg ∧
        ∀ φs : ℕ → (Fin n → ℝ) → ℝ,
          (∀ i, ContDiff ℝ ∞ (φs i) ∧ HasCompactSupport (φs i)) →
          (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
            ∀ i, tsupport (φs i) ⊆ K) →
          Tendsto (fun i => eLpNorm (fun x => φs i x - w x) (ENNReal.ofReal p)
            (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) →
          Tendsto (fun i => eLpNorm
            (fun x => (fun j => fderiv ℝ (φs i) x (Pi.single j 1)) - G x) (ENNReal.ofReal p)
            (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) →
          Tendsto (fun i => (∫ y, φs i (y : Fin n → ℝ) ∂m.pos) - ∫ y, φs i (y : Fin n → ℝ) ∂m.neg)
            atTop (𝓝 ((∫ y, f (y : Fin n → ℝ) ∂m.pos) - ∫ y, f (y : Fin n → ℝ) ∂m.neg))) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  refine ⟨?_, fun Q m => energylem_measure.step3 p hp hpn Q m⟩
  intro P μ hμ
  have hd (E : Set ↥(P.carrier Ω)) (hE : MeasurableSet E)
      (hpE : IsPolar p (Subtype.val '' E)) : μ.totalVariation E = 0 :=
    (energylem_measure.step1 P Ω hΩb hΩc hΩL p hp hpn μ hμ E hE hpE).2.2
  refine ⟨hd, ?_, energylem_measure.step2 P Ω hΩb hΩc hΩL p hp hpn μ hμ⟩
  have hEmpty : IsPolar p (Subtype.val '' (∅ : Set ↥(P.carrier Ω))) := by
    rw [Set.image_empty]
    exact isPolar_empty (one_lt_two.trans hp)
  exact ⟨by simp, hd, by simp, ⟨∅, MeasurableSet.empty, hEmpty, by simp⟩,
    ⟨∅, MeasurableSet.empty, hEmpty, by simp⟩⟩

end PLaplace.Paper

end
