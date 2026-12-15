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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockEncoding
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoadA
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPair

/-!
# The output road of Section 9.5 and the rescaling of Proposition 9.1

Source: Part V, Section 9.5 (period cost and locality and the rescaling in the proof of Proposition
9.1).
For the structural block `L ≥ L₀` (`b = 24 L`) there are constants `C_tr`, `L_b` (the tracking and
locality constants of the
output road, "uniform before fixing `s, T, J` and the final directions", Part V, Section 9.5: chosen
before `q_s`, `g`, `δ`) such that for every integer
`D ≥ 2` divisible by `b` with `C_tr/D ≤ 1/1000` and `L_b/D ≤ 10`, for `n` large (and divisible
enough), every admissible pair `π` at scale `n`
and every pair of phases `φ_A = a_A σ`, `φ_B = a_B σ` of the cycle, there is an admissible pair `π'`
at scale `D n` (the output roads: the
`A`-road is the concatenation of the selected block walks of the construction for `π` at the phase
`φ_A`, the `B`-road is the
construction for `π.swap` on `geometrySwap g` at the phase `φ_B`, transported back by
`admissibleRoadOfFrameNorm`/`admissibleRoadOfDirectionEq`;
both read the same private inputs: the private arrays of `π.U` and the replacement weights as
private coordinates, which is why
`π'` is existentially quantified with its own private field) with
`β' ≤ 1 + max ((D/b) β E_{φ_A} V_0(π), (D/b) β E_{φ_B} V_0(π.swap))`.
The bound uses `forwardExcess_rescale` (`λ_{Dn} ≥ λ_n`, the expected old displacement of a new
period is `D n d₀` with
`h(d₀) = μ(d₀) > 0`) and the mean excess of a block, `β E_φ V_m`, Part V, Section 9.5; the integrals
are the Bochner integrals of the integrable `V_0`
(`blockPrice_integrable`), so no junk value occurs. No hypothesis on `β` (`β ≥ 1` always,
`periodMean_nonneg`; the construction does not use an
upper bound).
Uniform over the initial direction neighborhoods (Part V, Section 9.5).

Proof. The statement is the assembly of the following lemmas (in this directory):
`concatenatedWalk_exists`, `crossingMinimizer_spec`, `blockWalk_chain`, `columnWalk_excess`,
`offerBlockWalk_excess`, `blockWalk_excess`,
`primaryBlockWalk_geometry`, `offerBlockWalk_geometry`, `walkClock_tracking`,
`primaryBlockWalk_local`, `offerBlockWalk_local`, `blockWalk_local`, `blockWalk_covariance`,
`blockEncoding`,
`blockWalk_measurable`, `blockWalk_tracking`, `blockWalk_integrable`, `blockRoadA` (assembly of the
road from the pieces `blockWalk_reference`, `blockRule_exists`, `blockRule_measurable`,
`blockRule_tracking`, `blockRule_locality`, `blockRule_covariance`, `blockRule_periodCost`),
`periodMean_concatenation`, `admissibleRoad_pair`, `forwardExcess_rescale`, with `blockTranslation`,
`blockPrice_integrable`. Assembly: take the maxima of the `L₀`, the
minima of the `δ₀`, `s₁` of the pieces; for `π` take `(U₁, Ψ₁)` from `blockEncoding` at the block
size `L` (`L > 0`, the same `L` as the other pieces; the shift compatibility is only for this `L`)
and `R₁` from `blockRoadA` (the `A`-road), and `periodMean_concatenation` gives
`periodMean f.h R₁ ≤ (D/b) β ∫ V_0(π)`; for `π.swap` on `geometrySwap g` (`nearFaceEndpoints_swap`,
`RoadPair.value_swap`, `directionA_swap`) the same gives `R₂` on `U₂`, an admissible road for the
direction `directionA (geometrySwap g) = directionB g`
for the frame `(geometrySwap g).frame`, transported back to `g.frame` and `directionB g` by
`admissibleRoadOfFrameNorm` and `admissibleRoadOfDirectionEq`
(`periodMean_admissibleRoadOfFrameNorm`,
`periodMean_admissibleRoadOfDirectionEq`: the actual mean excess is unchanged);
`admissibleRoad_pair` puts both roads on one private field `U`; `π' = ⟨U, R₁', R₂'⟩` and
`π'.value = 1 + max (periodMean R₁') (periodMean R₂') ≤ 1 + max(...)`. Constants: `C_tr`, `L_b`,
`s₁` are those of `blockRoadA` for `g` and for `geometrySwap g` (same `s`), maxed.
These are consumed together with `blockPrice_mean` by `improvement` (the phases `φ_A, φ_B` are
chosen with `E_φ V_0 ≤ Ē V_0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The output road at scale `D n` has value at most `1 + max` of the two rescaled block means (Part
V, Section 9.5). Uniform over
the initial direction neighborhoods (Part V, Section 9.5). -/
theorem blockRoad
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ C_tr L_b s₁ : ℝ, 0 ≤ C_tr ∧ 0 ≤ L_b ∧ 0 < s₁ ∧ s₁ ≤ 1 / 10 ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₁ →
      ∀ D : ℕ+, 2 ≤ D → (blockLength L).toNat ∣ (D : ℕ) → C_tr / (D : ℝ) ≤ 1 / 1000 → L_b / (D : ℝ)
      ≤ 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ aA aB : ℕ, aA <
        q_s → aB < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          letI := worldMeasurableSpace π.swap.U BlockLabel
          ∃ π' : RoadPair P g (D * n),
            π'.value ≤ 1 + max
              (((D : ℝ) / (blockLength L : ℝ)) * π.value *
                ∫ x, blockPrice π L ((aA : ℝ) * rowSpacing g) 0 x ∂(worldLaw P π.U BlockLabel))
              (((D : ℝ) / (blockLength L : ℝ)) * π.swap.value *
                ∫ x, blockPrice π.swap L ((aB : ℝ) * rowSpacing (geometrySwap g)) 0 x
                  ∂(worldLaw P π.swap.U BlockLabel)) := by
  classical
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hRoadA⟩ := blockRoadA P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hMean⟩ := periodMean_concatenation P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂, le_trans hL₁ (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by omega
  obtain ⟨C_tr, L_b, s₁, hC, hLb, hs₁, hs₁', hRoadA'⟩ := hRoadA L hL1
  refine ⟨C_tr, L_b, s₁, hC, hLb, hs₁, hs₁', ?_⟩
  intro q_s hq hqs D hD2 hDb hCD hLD g hg hnear
  have hqs' : 8000 / (q_s : ℝ) < 1 / 10 := lt_of_lt_of_le hqs hs₁'
  -- one road of the pair: the concatenation of the block walks, for any geometry `g'` of the
  -- hypotheses
  have side : ∀ g' : RoadGeometry f, (g'.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints (min δ₁ δ₂) g' →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g' n, ∀ a : ℕ, a < q_s →
        letI := worldMeasurableSpace π.U BlockLabel
        ∃ (U' : PrivateField) (R : AdmissibleRoad P (D * n) g'.frame (directionA g') ((g'.s : ℝ) /
        1000) U'),
          periodMean f.h R ≤ ((D : ℝ) / (blockLength L : ℝ)) * π.value *
            ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g') 0 x ∂(worldLaw P π.U BlockLabel) := by
    intro g' hg' hnear'
    obtain ⟨N₁, r₁, h1⟩ := hRoadA' q_s hq hqs D hD2 hDb hCD hLD g' hg' (hnear'.mono (min_le_left _
    _))
    obtain ⟨N₂, r₂, h2⟩ := hMean L hL2 q_s hq hqs' D hD2 hDb g' hg' (hnear'.mono (min_le_right _ _))
    refine ⟨max N₁ N₂, r₁ * r₂, fun n hn hqn π a ha => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hd1 : (r₁ : ℕ) ∣ (n : ℕ) :=
      dvd_trans (show (r₁ : ℕ) ∣ ((r₁ * r₂ : ℕ+) : ℕ) from ⟨(r₂ : ℕ), by simp only [PNat.mul_coe]⟩)
      hqn
    have hd2 : (r₂ : ℕ) ∣ (n : ℕ) := by
      refine dvd_trans ⟨(r₁ : ℕ), ?_⟩ hqn
      rw [PNat.mul_coe, mul_comm]
    obtain ⟨U', Ψ, hΨ, hΨ1, hΨcov, hΨmerge⟩ :=
      blockEncoding P F hPF p hp hMoment hAtom μ hμ f g' n π L hLpos
    obtain ⟨R, hR⟩ := h1 n hn1 hd1 π a ha U' Ψ hΨ hΨ1 hΨcov hΨmerge
    exact ⟨U', R, h2 n hn2 hd2 π a ha U' Ψ hΨ hΨ1 hΨcov R hR⟩
  obtain ⟨N₁, r₁, s1⟩ := side g hg hnear
  obtain ⟨N₂, r₂, s2⟩ := side (geometrySwap g) hg ((nearFaceEndpoints_swap _ g).2 hnear)
  refine ⟨max N₁ N₂, r₁ * r₂, fun n hn hqn π aA aB haA haB => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hd1 : (r₁ : ℕ) ∣ (n : ℕ) :=
    dvd_trans (show (r₁ : ℕ) ∣ ((r₁ * r₂ : ℕ+) : ℕ) from ⟨(r₂ : ℕ), by simp only [PNat.mul_coe]⟩)
    hqn
  have hd2 : (r₂ : ℕ) ∣ (n : ℕ) := by
    refine dvd_trans ⟨(r₁ : ℕ), ?_⟩ hqn
    rw [PNat.mul_coe, mul_comm]
  obtain ⟨U₁, R₁, hb₁⟩ := s1 n hn1 hd1 π aA haA
  obtain ⟨U₂, R₂, hb₂⟩ := s2 n hn2 hd2 π.swap aB haB
  -- the `B`-road: the `A`-road of the swapped geometry, transported back to `g.frame` and
  -- `directionB g`
  let R₂c : AdmissibleRoad P (D * n) (geometrySwap g).frame (directionA (geometrySwap g))
      ((g.s : ℝ) / 1000) U₂ := R₂
  let R₂' : AdmissibleRoad P (D * n) g.frame (directionB g) ((g.s : ℝ) / 1000) U₂ :=
    admissibleRoadOfDirectionEq
      (admissibleRoadOfFrameNorm R₂c (frame' := g.frame) (fun x => (norm_swap_frame g x).symm))
      (directionA_swap g)
  obtain ⟨U, R₁', R₂'', h₁, h₂⟩ := admissibleRoad_pair (D * n) f.h R₁ R₂'
  have hR₂' : periodMean f.h R₂' = periodMean f.h R₂ := by
    change periodMean f.h (admissibleRoadOfDirectionEq _ _) = periodMean f.h R₂c
    rw [periodMean_admissibleRoadOfDirectionEq, periodMean_admissibleRoadOfFrameNorm]
  refine ⟨⟨U, R₁', R₂''⟩, ?_⟩
  change 1 + max (periodMean f.h R₁') (periodMean f.h R₂'') ≤ _
  rw [h₁, h₂, hR₂']
  exact add_le_add le_rfl (max_le_max hb₁ hb₂)

end AhlbergHoffman.Strict.Improvement
