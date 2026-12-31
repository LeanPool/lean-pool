/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.InitializationAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxMain

/-!
# Mean period excess of the concatenation

Source: Part V, Section 9.5 ("Let `P_m` be the raw `Q_n`-excess from the point of this walk at
nominal `m b` to `c_{t_m}`, with `P_m = 0` when `t_m = m b`. ... If `Γ` denotes the
concatenated walk, then `Q_n(Γ[m b, (m+1) b]) = P_m + β V_m + ψ_{m+1} - ψ_m - P_{m+1}`. The pairs
`(P_m, ψ_m)` and `(P_{m+1}, ψ_{m+1})` have the same law by the stated translation ... Thus
the mean excess of this deterministic interval is `β E_φ V_m`") and Part V, Section 9.5 (the
rescaled period of `D/b` blocks, `E Q_{Dn} ≤ (D/b) β E_φ V_0`, `λ_{Dn} ≥ λ_n`).
Value bound of the output `A`-road: for `L ≥ L₀`, every `D ≥ 2` with `b ∣ D`, `n` large and
divisible, every pair `π`, phase `a σ`, every encoding `(U', Ψ)` as in `blockEncoding`
(measure preserving and shift compatible; the locality property is not needed here) and EVERY
admissible road `R` at scale `D n` for the direction `A` on `U'` that realizes the concatenation of
the
block walks of `Ψ q` (the relation of `blockRoadA`'s conclusion), the actual mean period excess
satisfies
`periodMean f.h R ≤ (D/b) β ∫ V_0`.
Proof: the period of `R` between its marked cuts at nominal levels `D i, D (i + 1)` is the union of
`D/b` blocks; with `P_m` the excess from the point at nominal `m b` to `c_{t_m}`, the excess of
the portion of the concatenated walk between the nominal levels `m b` and `(m+1) b` is `P_m + β V_m
+ ψ_{m+1} - ψ_m - P_{m+1}` (`blockWalk_excess`, `blockWalk_covariance`, `blockWalk_integrable`,
additivity); the pairs have the
same law (`blockWalk_covariance`, with the measure preserving shift of `Ψ`) and are integrable
(`blockPrice_integrable`, `costBounds`/`periodSlope_mean` for `ψ`,
the raw bound of Part V, Section 9.5), so the means telescope; `E V_m = E V_0`; the change of scale
`D n` against `n`: `forwardExcess_rescale`, `blockTranslation`, `blockPrice_integrable`,
`markedGauge_mean`, `periodSlope_mean`, `completionWorld_law` and `E h(Δ) = h(D n d₀) ≥ 0` (the
offsets of the
two cuts are translates in law). Uniform over the initial direction neighborhoods (Part V, Sections
9.2 and 9.5).
Uses: `blockWalk_excess`, `blockWalk_covariance`, `blockWalk_integrable` (raw prefix integrability),
`forwardExcess_rescale`, `blockTranslation`, `blockPrice_integrable`, `markedGauge_mean`,
`periodSlope_mean`, `completionWorld_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean period excess of the concatenated `A`-road is at most `(D/b) β E V_0` (Part V, Section
9.5).
-/
theorem periodMean_concatenation
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ D : ℕ+, 2 ≤ D → (blockLength L).toNat ∣ (D : ℕ) →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (U' : PrivateField) (Ψ : Config × (U'.Index → U'.Sample) → World π.U BlockLabel),
            letI := worldMeasurableSpace π.U BlockLabel
            letI := U'.sampleMeasurable
            MeasurePreserving Ψ (P.prod (Measure.infinitePi U'.law)) (worldLaw P π.U BlockLabel) →
            (∀ q : Config × (U'.Index → U'.Sample), (Ψ q).1 = q.1) →
            (∀ (k : ℤ) (z : ℤ × ℤ), toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) •
              directionA g) →
              ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)),
                Ψ (q.1 ∘ Bridge.edgeShift z, q.2 ∘ U'.shift z) = translateBlockWorld π z (k *
                  blockLength L) k (Ψ q)) →
            ∀ R : AdmissibleRoad P (D * n) g.frame (directionA g) ((g.s : ℝ) / 1000) U',
              (∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)), ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧
                ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (Ψ q) = some w ∧
                  idx (m + 1) = idx m + (w.length : ℤ) ∧
                  (∀ i : ℕ, i ≤ w.length → (R.rule q).val.1 (idx m + (i : ℤ) + k) =
                      w.2.2.getVert i) ∧
                  ∀ y : ℝ, 0 ≤ y → y ≤ (w.length : ℝ) →
                    (R.rule q).val.2 (((idx m + k : ℤ) : ℝ) + y) =
                      walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m (Ψ q) : ℝ)
                        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (Ψ q) : ℝ) w y / (D : ℝ))
                          →
              periodMean f.h R ≤
                ((D : ℝ) / (blockLength L : ℝ)) * π.value *
                  ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) 0 x ∂(worldLaw P π.U BlockLabel) :=
                    by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hexcAll⟩ := blockWalk_excess P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, hL₃, hprice⟩ := blockPrice_integrable P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, max L₁ L₃, le_trans hL₁ (le_max_left _ _), ?_⟩
  intro L hL q_s hq hs D hD2 hdvd g hg hnear
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : L₃ ≤ L := le_trans (le_max_right _ _) hL
  have hs' : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hs
  obtain ⟨N₁, q₁, h1⟩ := hexcAll L hL1 q_s hq hs g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₃, q₃, h3⟩ := hprice L hL3 q_s hq g hg hs' (hnear.mono (min_le_right _ _))
  refine ⟨max N₁ N₃, q₁ * q₃, ?_⟩
  intro n hn hqn π a ha U' Ψ hΨ hΨ1 hΨcov R hR
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hd1 : (q₁ : ℕ) ∣ (n : ℕ) :=
    dvd_trans (show (q₁ : ℕ) ∣ ((q₁ * q₃ : ℕ+) : ℕ) from ⟨(q₃ : ℕ), by simp only [PNat.mul_coe]⟩)
      hqn
  have hd3 : (q₃ : ℕ) ∣ (n : ℕ) := by
    refine dvd_trans ⟨(q₁ : ℕ), ?_⟩ hqn
    rw [PNat.mul_coe, mul_comm]
  have hexc := h1 n hn1 hd1 π a ha
  have hV := fun m : ℤ => h3 n hn3 hd3 π a ha m
  have hL10 : 10 ≤ L := le_trans hL₁ hL1
  -- the number of blocks of a period
  obtain ⟨M, hM⟩ := hdvd
  have lengthNonneg : 0 ≤ blockLength L := by
    simp only [blockLength]
    omega
  have hb : (blockLength L).toNat = blockLength L := Int.toNat_of_nonneg lengthNonneg
  have hDM : (D : ℤ) = (M : ℤ) * blockLength L := by
    have : ((D : ℕ) : ℤ) = (((blockLength L).toNat * M : ℕ) : ℤ) := by rw [hM]
    push_cast at this
    rw [hb] at this
    rw [mul_comm]
    exact this
  have hdA : 0 ≤ f.h (directionA g) := by
    rw [InitializationAux.h_directionA g]
    exact apply_nonneg μ.val _
  refine (PeriodMeanBlocksAux.periodMean_le_forward hPF f.h n D hdA R).trans (le_of_eq ?_)
  rw [PeriodMeanBlocksAux.forward_mean_eq hPF p hp hMoment hAtom hμ π L (by omega) _ D M hDM U' Ψ
    hΨ hΨ1
    hΨcov R hR hexc hV (fun c i => (markedGauge_mean P F hPF p hp hMoment hAtom μ hμ f g n π c i).1)
    (fun c i => MarkedGaugeMeanAux.integrable_copyForward F hPF p hp hMoment hAtom hμ π c i 1)
    (completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary)
    (fun c => copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c)]
  have hbR : (blockLength L : ℝ) ≠ 0 := by
    simp only [blockLength]
    push_cast
    positivity
  have hDR : (D : ℝ) = (M : ℝ) * (blockLength L : ℝ) := by exact_mod_cast hDM
  rw [hDR, mul_div_assoc, div_self hbR, mul_one]

end AhlbergHoffman.Strict.Improvement
