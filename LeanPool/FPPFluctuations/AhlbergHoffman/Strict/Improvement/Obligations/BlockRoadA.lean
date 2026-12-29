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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkReference
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleExists
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRuleCovariance
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRulePeriodCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoadAAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoadAAuxRecord
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockRoadAAux

/-!
# The concatenation of the block walks is an admissible `A`-road at scale `D n`

Source: Part V, Section 9.5 and the first paragraph of the proof of Proposition 9.1 (Part V, Section
9.5: "Choose `D ≥ 2` divisible by `b` so that `C_tr/D ≤ 1/1000` and `L_b/D ≤ 10`. Divide
spatial and nominal coordinates by `D` to obtain the required tracking radius `s/1000` and locality
ten at `D n`. Translation through `D d₀` in the old coordinates shifts the outcome by one
new period in direction `d₀`"). The `A`-road of the output pair. For `L ≥ L₀` there are `C_tr, L_b`
(tracking and locality constants of the block walks, indexed by `b`, uniform before
`s`; `s₁ ≤ 1/10` the smallness of `s` for which the net advance is positive, `C_b s₁ ≤ 1`) such that
for every `D ≥ 2` with `b ∣ D`, `C_tr/D ≤ 1/1000`, `L_b/D ≤ 10`, `n` large and divisible, every pair
`π` and phase `a σ`, and EVERY encoding `(U', Ψ)` of the master world with the three properties of
`blockEncoding` (measure preserving, shift compatible, location compatible), there is an
admissible road `R` at scale `D n` for the direction `A` on the field `U'` whose rule is the
concatenation of the block walks of `Ψ q`: almost surely there are an integer normalization `k` and
the cumulative lengths `idx` (`idx 0 = 0`, `idx (m + 1) = idx m + len w_m`) such that the `i`-th
vertex of the walk of block `m` is the vertex number `idx m + i + k` of `R.rule q` and its
nominal clock at `idx m + k + y` is the old clock `walkClock … w_m y` divided by `D`.
The hypotheses on `(U', Ψ)` are properties of the encoding only (consumer: `blockEncoding`, applied
at the outer block size `L`: the shift compatibility is required only at that `L`), not conclusions
about the walks.
Proof. The proof follows the technique of the `patchRoad_mean` pieces `ConcatRule*`: every field is
a lemma quantified over ANY rule satisfying one shared description, plus existence lemmas. The
encoding hypotheses are
now `(1)` measure preserving, `(4)` physical weights passed through, `(2)` shift compatible, `(3)`
location compatible (`blockEncoding`). Take the radius `L_b` of the statement to be `Lb + 3 b` with
`Lb ≥ L_b₀` of `blockWalk_reference`, `C_tr`, `s₁` those of `blockRule_tracking`, and the
minima/maxima of the `δ₀`, `L₀`. For `π`, take a reference world `y₀` (`blockWalk_reference`),
arbitrary connectors and default blocks (the grid is connected) and a rule `Rw` of the
shared description (`blockRule_exists`, which uses `concatenatedWalk_exists`). Put `rule q := Rw (Ψ
q)` and `period_lattice` (`D n A` is a lattice vector: `n A` is, by `AdmissibleRoad.period_lattice`
of `π.roadA`). The fields:
`measurable_rule`: `blockRule_measurable` composed with the measurable `Ψ` (measure preserving);
`tracking`: `blockRule_tracking`, transferred along the measure preserving `Ψ` (almost sure);
`locality`: `blockRule_locality` gives `Rw x = Rw (mergeWorld I x q₀)`-type exact invariance on the
record, which with the location compatibility `(3)` of `Ψ` makes `q ↦ roadRecord (rule q) a b hab` a
measurable function of the
merge `q ↦ (inputs in the tube, fixed values elsewhere)`, hence measurable with respect to the
`σ`-algebra of the tube inputs (the edges meeting the tube contain those with midpoint in the tube;
the standard factorization argument);
`covariance`: `blockRule_covariance` with the shift compatibility `(2)` (`Ψ (shifted q) = T (Ψ q)`);
`finite_period_mean`: `blockRule_periodCost` with `(4)`. The realization relation: almost surely the
localized walks are the unlocalized ones (`blockWalk_reference`), all block walks exist with a good
clock (`blockWalk_tracking`) and consecutive walks join
(`blockWalk_chain`), so the connectors are empty and `Rw (Ψ q)` is the concatenation of the block
walks of `Ψ q` with the clocks `walkClock/D`, which is the displayed relation.
Constants: `C_tr = 6 C_b + 2` (`blockWalk_tracking`), `L_b = Lb + 3b`, `s₁` (`blockRule_tracking`).
Uniform over the initial direction neighborhoods (Part V, Section 9.5).
Uses `blockWalk_reference` to `blockRule_periodCost`, `concatenatedWalk_exists` (through
`blockRule_exists`), `blockWalk_chain` and `blockWalk_tracking`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The concatenation of the block walks is an admissible `A`-road at scale `D n` (Part V, Section
9.5).
-/
theorem blockRoadA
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
            (∀ (I : Set Plane) (q q' q'' : Config × (U'.Index → U'.Sample)),
              (∀ e, edgeMidpoint e ∈ I → q''.1 e = q.1 e) → (∀ e, edgeMidpoint e ∉ I → q''.1 e =
                q'.1 e) →
              (∀ i, U'.location i ∈ I → q''.2 i = q.2 i) → (∀ i, U'.location i ∉ I → q''.2 i =
                q'.2 i) →
              Ψ q'' = mergeWorld I (Ψ q) (Ψ q')) →
            ∃ R : AdmissibleRoad P (D * n) g.frame (directionA g) ((g.s : ℝ) / 1000) U',
              ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)), ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧
                ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m (Ψ q) = some w ∧
                  idx (m + 1) = idx m + (w.length : ℤ) ∧
                  (∀ i : ℕ, i ≤ w.length → (R.rule q).val.1 (idx m + (i : ℤ) + k) =
                      w.2.2.getVert i) ∧
                  ∀ y : ℝ, 0 ≤ y → y ≤ (w.length : ℝ) →
                    (R.rule q).val.2 (((idx m + k : ℤ) : ℝ) + y) =
                      walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m (Ψ q) : ℝ)
                        (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) (Ψ q) : ℝ) w y / (D : ℝ)
                          := by
  classical
  obtain ⟨δ₁, hδ₁, L₁, hL₁, href⟩ := blockWalk_reference P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hmeas⟩ := blockRule_measurable P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, hL₃, htrack⟩ := blockRule_tracking P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₄, hδ₄, L₄, hL₄, hcov⟩ := blockRule_covariance P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₅, hδ₅, L₅, hL₅, hper⟩ := blockRule_periodCost P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₆, hδ₆, L₆, hL₆, hchain⟩ := blockWalk_chain P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₇, hδ₇, L₇, hL₇, hwt⟩ := blockWalk_tracking P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ δ₇))))), ?_,
    max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max L₆ L₇))))), ?_, fun L hL => ?_⟩
  · simp only [lt_min_iff]
    exact ⟨hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆, hδ₇⟩
  · exact hL₁.trans (le_max_left _ _)
  simp only [max_le_iff] at hL
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ := hL
  obtain ⟨Lb, hLb0, href⟩ := href L hl1
  obtain ⟨C_tr, s₁, hC0, hs₁, htrack⟩ := htrack L hl3
  obtain ⟨s₂, hs₂, hcov⟩ := hcov L hl4
  have hper := hper L hl5
  have hchain := hchain L hl6
  obtain ⟨_, s₃, _, hs₃, hwt⟩ := hwt L hl7
  have hmeas := hmeas L hl2
  have hLpos : 0 < L := by omega
  have hbL0 : (0 : ℝ) ≤ (blockLength L : ℝ) := by
    have : (0 : ℤ) ≤ blockLength L := by unfold blockLength; positivity
    exact_mod_cast this
  refine ⟨C_tr, Lb + 3 * (blockLength L : ℝ), min s₁ (min s₂ (min s₃ (1 / 10))), hC0,
    add_nonneg hLb0 (mul_nonneg (by norm_num) hbL0), ?_, ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨hs₁, hs₂, hs₃, by norm_num⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  intro q_s hq1 hq2 D hD2 hDb hCD hLD g hg hnear
  simp only [lt_min_iff] at hq2
  obtain ⟨hq2a, hq2b, hq2c, hq2d⟩ := hq2
  obtain ⟨N₁, r₁, href⟩ := href q_s hq1 hq2d g hg (hnear.mono (by simp))
  obtain ⟨N₂, r₂, hmeas⟩ := hmeas q_s hq1 hq2d D g hg (hnear.mono (by simp))
  obtain ⟨N₃, r₃, htrack⟩ := htrack q_s hq1 hq2a D hCD g hg (hnear.mono (by simp))
  obtain ⟨N₄, r₄, hcov⟩ := hcov q_s hq1 hq2b D hDb g hg (hnear.mono (by simp))
  obtain ⟨N₅, r₅, hper⟩ := hper q_s hq1 hq2d D g hg (hnear.mono (by simp))
  obtain ⟨N₆, r₆, hchain⟩ := hchain q_s hq1 hq2d g hg (hnear.mono (by simp))
  obtain ⟨N₇, r₇, hwt⟩ := hwt q_s hq1 hq2c g hg (hnear.mono (by simp))
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ N₇))))), r₁ * r₂ * r₃ * r₄ * r₅ * r₆ * r₇,
    ?_⟩
  intro n hn hqn π a ha U' Ψ
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := hn
  simp only [PNat.mul_coe] at hqn
  have hqn1 : (r₁ : ℕ) ∣ n := dvd_trans ⟨r₂ * r₃ * r₄ * r₅ * r₆ * r₇, by ring⟩ hqn
  have hqn2 : (r₂ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₃ * r₄ * r₅ * r₆ * r₇, by ring⟩ hqn
  have hqn3 : (r₃ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₂ * r₄ * r₅ * r₆ * r₇, by ring⟩ hqn
  have hqn4 : (r₄ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₂ * r₃ * r₅ * r₆ * r₇, by ring⟩ hqn
  have hqn5 : (r₅ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₂ * r₃ * r₄ * r₆ * r₇, by ring⟩ hqn
  have hqn6 : (r₆ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₂ * r₃ * r₄ * r₅ * r₇, by ring⟩ hqn
  have hqn7 : (r₇ : ℕ) ∣ n := dvd_trans ⟨r₁ * r₂ * r₃ * r₄ * r₅ * r₆, by ring⟩ hqn
  intro hΨ hΨ1 hshift hmerge
  obtain ⟨tube, htube⟩ : ∃ tube : ℤ → Set Plane, ∀ m : ℤ, tube m = {z : Plane | ∃ τ ∈ Icc (((m *
    blockLength L : ℤ) : ℝ))
      ((((m + 1) * blockLength L + blockShift L : ℤ) : ℝ)),
      ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ Lb} := ⟨_, fun _ => rfl⟩
  obtain ⟨y₀, hy₀⟩ := href n hn1 hqn1 π a ha Lb tube htube le_rfl
  obtain ⟨Rw, hRw⟩ := blockRule_exists P F hPF p hp hMoment hAtom μ hμ f g n π L hLpos a D Lb tube
    htube y₀
    BlockRoadAAux.connWalk BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length)
  let := worldMeasurableSpace π.U BlockLabel
  let := U'.sampleMeasurable
  have hmeasR := hmeas n hn2 hqn2 π a ha Lb tube htube y₀ BlockRoadAAux.connWalk
    BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length) Rw hRw
  have htrackR := htrack n hn3 hqn3 π a ha Lb tube htube y₀ BlockRoadAAux.connWalk
    BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length) Rw hRw hy₀
  have hcovR := hcov n hn4 hqn4 π a ha Lb tube htube y₀ BlockRoadAAux.connWalk
    BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length) Rw hRw hy₀
  have hperR := hper n hn5 hqn5 π a ha Lb tube htube y₀ BlockRoadAAux.connWalk
    BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length) Rw hRw hy₀
  have hchainR := hchain n hn6 hqn6 π a ha
  have hwtR := hwt n hn7 hqn7 π a ha
  have hlocR := blockRule_locality P F hPF p hp hMoment hAtom μ hμ f g n π L hLpos a D Lb tube
    htube y₀
    BlockRoadAAux.connWalk BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock)
    (fun _ => BlockRoadAAux.defaultBlock_length) Rw hRw hLD
  have hreal : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧
      ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L ((a : ℝ) * rowSpacing g) m x = some w ∧
        idx (m + 1) = idx m + (w.length : ℤ) ∧
        (∀ i : ℕ, i ≤ w.length → (Rw x).val.1 (idx m + (i : ℤ) + k) = w.2.2.getVert i) ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ (w.length : ℝ) →
          (Rw x).val.2 (((idx m + k : ℤ) : ℝ) + y) =
            walkClock g n (selectedEnd π L ((a : ℝ) * rowSpacing g) m x : ℝ)
              (selectedEnd π L ((a : ℝ) * rowSpacing g) (m + 1) x : ℝ) w y / (D : ℝ) := by
    filter_upwards [ae_all_iff.2 hy₀, hchainR, hwtR] with x hx1 hx2 hx3
    exact BlockRoadAAux.realization π L a D tube y₀ BlockRoadAAux.connWalk
      BlockRoadAAux.connWalk_self_length (fun _ => BlockRoadAAux.defaultBlock) (Rw x) x (hRw x) hx1
        hx2.1
      (fun m w hw => let ⟨h1, h2, h3, h4, _⟩ := hx3 m w hw; ⟨h1, h2, h3, h4⟩)
  refine ⟨{ period_lattice := ?_
            rule := fun q => Rw (Ψ q)
            measurable_rule := ?_
            tracking := ?_
            locality := ?_
            covariance := ?_
            finite_period_mean := ?_ }, ?_⟩
  · obtain ⟨z, hz⟩ := π.roadA.period_lattice
    refine ⟨(D : ℕ) • z, ?_⟩
    rw [BlockRoadAAux.toPlane_nsmul, hz, smul_smul]
    congr 1
    push_cast
    ring
  · exact hmeasR.comp hΨ.measurable
  · exact hΨ.quasiMeasurePreserving.ae htrackR
  · intro a' b' hab tube' E J
    refine BlockRoadAAux.measurable_comap_of_agree (mβ := borel _) E J
      (fun q => roadRecord (Rw (Ψ q)) a' b' hab)
      (BlockRoadAAux.measurable_roadRecord_comp (R := fun q => Rw (Ψ q)) (hmeasR.comp
        hΨ.measurable) a' b' hab)
      ?_
    intro q q' hq hq'
    let I : Set Plane := {z : Plane | ∃ t ∈ Icc a' b',
      ‖g.frame ((1 / (((D * n : ℕ+)) : ℝ)) • z - t • directionA g)‖ ≤ 10}
    have h1 : Ψ q' = mergeWorld I (Ψ q) (Ψ q') :=
      hmerge I q q' q'
        (fun e he => (hq ⟨e, BlockRoadAAux.mem_edgeSet_of_midpoint _ tube' e he⟩).symm)
        (fun _ _ => rfl) (fun i hi => (hq' ⟨i, hi⟩).symm) (fun _ _ => rfl)
    change roadRecord (Rw (Ψ q)) a' b' hab = roadRecord (Rw (Ψ q')) a' b' hab
    conv_rhs => rw [h1]
    exact (hlocR a' b' hab (Ψ q) (Ψ q') _ rfl).symm
  · rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro z
    by_cases hz : toPlane z = ((D * n : ℕ+) : ℝ) • ((i : ℝ) • directionA g)
    · obtain ⟨k, hk1, hk2, hz'⟩ := BlockRoadAAux.cov_shift (A := directionA g) (D := D) (n := n)
        (bL := blockLength L) (by unfold blockLength; positivity) hDb i z hz
      have h2 := hshift k z hz'
      have h3 := hΨ.quasiMeasurePreserving.ae (hcovR i z hz)
      filter_upwards [h2, h3] with q hq2 hq3
      intro _
      dsimp only
      have hq2' : Ψ (q.1 ∘ Bridge.edgeShift z, q.2 ∘ U'.shift z) =
          translateBlockWorld π z (i * (D : ℤ)) (i * (D : ℤ) / blockLength L) (Ψ q) := by
        rw [hq2, hk1, hk2]
      obtain ⟨k', hk'1, hk'2⟩ := hq3
      refine ⟨k', fun j => ?_, fun t => ?_⟩
      · rw [hq2']
        exact hk'1 j
      · rw [hq2']
        exact hk'2 t
    · exact Filter.Eventually.of_forall fun q h => absurd h hz
  · intro i
    have h := hΨ.integrable_comp_of_integrable (hperR i)
    have e : (fun q : Config × (U'.Index → U'.Sample) => roadPeriodCost q.1 (Rw (Ψ q)) i) =
        (fun x : World π.U BlockLabel => roadPeriodCost x.1 (Rw x) i) ∘ Ψ := by
      funext q
      simp only [Function.comp_apply, hΨ1 q]
    rw [e]
    exact h
  · exact hΨ.quasiMeasurePreserving.ae hreal

end AhlbergHoffman.Strict.Improvement
