/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Costs
public import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Fields
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Assembly
import LeanPool.FPPFluctuations.Lattice.IntChainDiscrete.Probability
import LeanPool.FPPFluctuations.Lattice.IntCuts.Walks
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.IntCuts.Localization
import LeanPool.FPPFluctuations.Lattice.IntCuts.Deficits
import LeanPool.FPPFluctuations.Lattice.IntCells.Localization
import LeanPool.FPPFluctuations.Lattice.IntCells.Scales
import LeanPool.FPPFluctuations.Lattice.IntSparse
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Discrete signed-cost chains between the rounded central endpoints of successive strips. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

private theorem chain_window_exception {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (E : ι → Set Ω)
    (hTail : ∀ j ∈ J, P (E j) ≤ ENNReal.ofReal (1 / (32 * ((J.card : ℝ) + 1)))) :
    P (⋃ j ∈ J, E j) ≤ ENNReal.ofReal (1 / 32) := by
  refine (int_chain_measure_biUnion_le P J E _ hTail).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- The statement assumed as `h_int_pair_tail` in `int_discrete_low_cost_chains_of_inputs`. -/
private abbrev IntPairTailInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v))

/-- The statement assumed as `h_int_cell_deficit` in `int_discrete_low_cost_chains_of_inputs`. -/
private abbrev IntCellDeficitInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))

/-- The statement assumed as `h_int_strip_compare_on_window` in
`int_discrete_low_cost_chains_of_inputs`. -/
private abbrev IntStripCompareOnWindowInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0)

/-- The conclusion of `int_discrete_low_cost_chains_of_inputs`. -/
private abbrev IntDiscreteLowCostChainsOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (γ : ℝ) : Prop :=
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
        let q := scaleR μ (n l) (t l)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq l)
        let b := symmSecant μ (t l) (w / n l)
        ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
          ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
            let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
            u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
            a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
            (∀ i, |z i| ≤ B ∧ intEpiReach
              (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                (((i : ℕ) + 1) * n l) ω)
              (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
            ∑ i : Fin k, z i ≤ A * Real.sqrt k}

private theorem int_discrete_low_cost_chains_of_inputs_core_hx (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ)
    (t : ℕ → ℝ) (hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (Cpair : ℝ) :
    let H : ℝ := (2 : ℝ) * Cpair * (32 : ℝ) ^ (2 : ℕ) + ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 :
        ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    ∀ (k : ℕ) (d : ℝ) (V : ℝ),
    let R : ℝ := (H * √(↑k : ℝ) + (2 : ℝ) * V) / ((2 : ℝ) * d) + (2 : ℝ)
    ∀ (l : ℕ),
    let N : ℕ := n l
    let s : ℝ := t l
    let q : ℝ := scaleR μ (↑N : ℝ) s
    let w : ℝ := q ^ (2 : ℕ)
    let hq₀ : (0 : ℝ) < q := hq l
    let hw : (0 : ℝ) < w := sq_pos_of_pos hq₀
    let b : ℝ := symmSecant μ s (w / (↑N : ℝ))
    let m : ℕ := k * N
    let y : Vertex (1 : ℕ) := vtx (↑m : ℤ) (round ((↑m : ℝ) * s))
    let E₁ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | H * √(↑k : ℝ) < ((↑(passageTime ω (0 :
        Vertex (1 : ℕ)) y) : ℝ) - scLinear μ s b y) / q}
    let E₂ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ (p : (latticeGraph (1 : ℕ)).Walk (0 :
        Vertex (1 : ℕ)) y), ((↑(walkCost ω p) : ℝ) - scLinear μ s b y) / q ≤ H * √(↑k : ℝ) ∧ ∃ z ∈
        p.support, (0 : ℤ) ≤ z.1 ∧ z.1 ≤ (↑m : ℤ) ∧ R < |scCoordY s w z|}
    ∀ (p : Config (1 : ℕ) → (latticeGraph (1 : ℕ)).Walk (0 : Vertex (1 : ℕ)) y)
      (ω : Config (1 : ℕ))
      (_hpmin : (p ω).IsPath ∧ walkCost ω (p ω) = passageTime ω (0 : Vertex (1 : ℕ)) y)
      (_hbad₁ : ω ∉ E₁) (_hbad₂ : ω ∉ E₂)
      (_htotal : ((↑(passageTime ω (0 : Vertex (1 : ℕ)) y) : ℝ) - scLinear μ s b y) / q ≤ H * √(↑k
          : ℝ)) (W : IntCutWalks N k)
      (_hsupport : ∀ (j : Fin (k + (1 : ℕ))), vtx ((↑(↑j : ℕ) : ℤ) * (↑N : ℤ)) (W.height j) ∈ (p
          ω).support),
    let x : Fin (k + (1 : ℕ)) → ℝ := fun (i : Fin (k + (1 : ℕ))) ↦ intSpace s w hw (intChainColumn
        N (↑i : ℕ)) (W.height i)
    ∀ (i : Fin (k + (1 : ℕ))),
    |x i| ≤ R := by
  intro H k d V R l N s q w hq₀ hw b m y E₁ E₂ p ω hpmin hbad₁ hbad₂ htotal W hsupport x i
  let z := vtx (intChainColumn N i.val) (W.height i)
  change |scCoordY s w z| ≤ R
  apply le_of_not_gt
  intro hlarge
  apply hbad₂
  refine ⟨p ω, ?_, z, hsupport i, ?_, ?_, hlarge⟩
  · rwa [hpmin.2]
  · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · simpa only [z, vtx, intChainColumn, m, Nat.cast_mul] using
      mul_le_mul_of_nonneg_right (show (i.val : ℤ) ≤ k by exact_mod_cast Nat.le_of_lt_succ i.isLt)
        (Int.natCast_nonneg N)

private theorem int_discrete_low_cost_chains_of_inputs_core_part2 (P : Measure (Config (1 : ℕ)))
    (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ (j : ℕ), |t j| ≤ (1 : ℝ))
    (hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (K : ℝ) (_hK : (1 : ℝ) ≤ K)
    (n₁ _k₁ k : ℕ) (d A₂ β₂ θ₂ : ℝ) (n₂ : ℕ)
    (hcellLong : ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (n : ℕ), n₂ ≤ n → ∀ (q w : ℝ) (hq : (0 : ℝ) < q) (hw
        : (0 : ℝ) < w), scaleR μ (↑n : ℝ) t ≤ q → q ≤ K * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑n :
        ℝ) t → envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑n : ℝ) t ≤ K * q → (↑n : ℝ) * secondDiff μ t (w
        / (↑n : ℝ)) = q → ∀ (a i : ℤ) (v : ℝ), (1 : ℝ) ≤ v →
        have p := symmSecant μ t (w / (↑n : ℝ));
        (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y : Vertex
        (1 : ℕ)), x.1 = a ∧ (0 : ℤ) ≤ y.1 - a ∧ (↑y.1 : ℝ) - (↑a : ℝ) ≤ (↑k : ℝ) * (↑n : ℝ) ∧
        intSpace t w hw a (x.2 (0 : Fin (1 : ℕ))) ∈ Icc (↑i : ℝ) ((↑i : ℝ) + (1 : ℝ)) ∧
        intFreeCost μ t p q hq ω x y < d * |intSpace t w hw y.1 (y.2 (0 : Fin (1 : ℕ))) - intSpace
        t w hw a (x.2 (0 : Fin (1 : ℕ)))| - v} ≤ ENNReal.ofReal (A₂ * Real.exp (-(β₂ * v ^ θ₂))))
    (V : ℝ) (hV : (1 : ℝ) ≤ V) (hVtail : A₂ * Real.exp (-(β₂ * V ^ θ₂)) ≤ (1 / 64 : ℝ)) (l : ℕ)
    (_hn' : max (2 : ℕ) (max n₁ n₂) ≤ n l)
    (hcmp' : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n l) : ℝ) (t l) ≤ K * scaleR μ (↑(n l) : ℝ) (t
        l)) :
    let N : ℕ := n l
    let s : ℝ := t l
    let q : ℝ := scaleR μ (↑N : ℝ) s
    let w : ℝ := q ^ (2 : ℕ)
    let hq₀ : (0 : ℝ) < q := hq l
    let _hw : (0 : ℝ) < w := sq_pos_of_pos hq₀
    let b : ℝ := symmSecant μ s (w / (↑N : ℝ))
    ∀ (_hN₂ : (2 : ℕ) ≤ N) (_hN₁ : (1 : ℕ) ≤ N) (_hN₀ : (0 : ℝ) < (↑N : ℝ))
      (_hN₁R : (1 : ℝ) ≤ (↑N : ℝ)) (_hNn₂ : n₂ ≤ N)
      (_hspec : (↑N : ℝ) * secondDiff μ s (w / (↑N : ℝ)) = q)
      (_hqenv : q ≤ K * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) s),
    let m : ℕ := k * N
    ∀ (a i : ℤ), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y
        : Vertex (1 : ℕ)), x.1 = a ∧ (0 : ℤ) ≤ y.1 - a ∧ (↑y.1 : ℝ) - (↑a : ℝ) ≤ (↑m : ℝ) ∧
        scCoordY s w x ∈ Icc (↑i : ℝ) ((↑i : ℝ) + (1 : ℝ)) ∧ intFreeCost μ s b q hq₀ ω x y < d *
        |scCoordY s w y - scCoordY s w x| - V} ≤ ENNReal.ofReal (1 / 64 : ℝ) := by
  intro N s q w hq₀ hw b hN₂ hN₁ hN₀ hN₁R hNn₂ hspec hqenv m a i
  have hh := hcellLong s (ht l) N hNn₂ q w hq₀ hw le_rfl hqenv hcmp' hspec a i V hV
  refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal hVtail))
  rintro ω ⟨x, z, hx, hz₀, hzH, hcell', hcost⟩
  have he (z' : Vertex 1) : intSpace s w hw z'.1 (z'.2 0) = scCoordY s w z' := by
    rw [intSpace, scCell_vtx_self]
  refine ⟨x, z, hx, hz₀, hzH.trans_eq (by simp only [m, Nat.cast_mul]), ?_, ?_⟩
  · rwa [← hx, he]
  · rwa [he, ← hx, he]

private theorem int_discrete_low_cost_chains_of_inputs_core_h (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config (1 : ℕ))) (hP : IsIIDWeights P F)
    (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ (j : ℕ), |t j| ≤ (1 : ℝ))
    (hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (K : ℝ) (hK : (1 : ℝ) ≤ K) (Cpair : ℝ)
    (n₁ k₁ : ℕ) :
    let H : ℝ := (2 : ℝ) * Cpair * (32 : ℝ) ^ (2 : ℕ) + ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 :
        ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    ∀ (k : ℕ) (d : ℝ) (A₂ : ℝ) (β₂ : ℝ) (θ₂ : ℝ) (_hd : (0 : ℝ) < d) (n₂ : ℕ)
      (_hcellLong : ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (n : ℕ), n₂ ≤ n → ∀ (q w : ℝ) (hq : (0 : ℝ) < q)
          (hw : (0 : ℝ) < w), scaleR μ (↑n : ℝ) t ≤ q → q ≤ K * envelopeB μ (1 / 10 : ℝ) (1 : ℝ)
          (↑n : ℝ) t → envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑n : ℝ) t ≤ K * q → (↑n : ℝ) * secondDiff
          μ t (w / (↑n : ℝ)) = q → ∀ (a i : ℤ) (v : ℝ), (1 : ℝ) ≤ v →
          have p := symmSecant μ t (w / (↑n : ℝ));
          (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y :
          Vertex (1 : ℕ)), x.1 = a ∧ (0 : ℤ) ≤ y.1 - a ∧ (↑y.1 : ℝ) - (↑a : ℝ) ≤ (↑k : ℝ) * (↑n :
          ℝ) ∧ intSpace t w hw a (x.2 (0 : Fin (1 : ℕ))) ∈ Icc (↑i : ℝ) ((↑i : ℝ) + (1 : ℝ)) ∧
          intFreeCost μ t p q hq ω x y < d * |intSpace t w hw y.1 (y.2 (0 : Fin (1 : ℕ))) -
          intSpace t w hw a (x.2 (0 : Fin (1 : ℕ)))| - v} ≤ ENNReal.ofReal (A₂ * Real.exp (-(β₂ *
          v ^ θ₂)))) (V : ℝ) (_hV : (1 : ℝ) ≤ V)
      (_hVtail : A₂ * Real.exp (-(β₂ * V ^ θ₂)) ≤ (1 / 64 : ℝ)),
    let R : ℝ := (H * √(↑k : ℝ) + (2 : ℝ) * V) / ((2 : ℝ) * d) + (2 : ℝ)
    ∀ (g : ℝ)
      (_hgrowth : ∀ {n t q w : ℝ}, (1 : ℝ) ≤ n → |t| ≤ (1 : ℝ) → (0 : ℝ) < w → envelopeB μ (1 / 10
          : ℝ) (1 : ℝ) n t ≤ K * q → n * secondDiff μ t (w / n) = q → g * n ^ (1 / 10 : ℝ) ≤ q ∧ g
          * q ≤ w) (l : ℕ) (_hn' : max (2 : ℕ) (max n₁ n₂) ≤ n l)
      (_hcmp' : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n l) : ℝ) (t l) ≤ K * scaleR μ (↑(n l) : ℝ) (t
          l)) (_hgrow' : (1 : ℝ) ≤ g * (↑(n l) : ℝ) ^ (1 / 10 : ℝ)),
    let N : ℕ := n l
    let s : ℝ := t l
    let q : ℝ := scaleR μ (↑N : ℝ) s
    let w : ℝ := q ^ (2 : ℕ)
    let hq₀ : (0 : ℝ) < q := hq l
    let _hw : (0 : ℝ) < w := sq_pos_of_pos hq₀
    let b : ℝ := symmSecant μ s (w / (↑N : ℝ))
    ∀ (_hN₂ : (2 : ℕ) ≤ N) (_hN₁ : (1 : ℕ) ≤ N) (_hN₀ : (0 : ℝ) < (↑N : ℝ))
      (_hN₁R : (1 : ℝ) ≤ (↑N : ℝ)) (_hNn₂ : n₂ ≤ N)
      (_hspec : (↑N : ℝ) * secondDiff μ s (w / (↑N : ℝ)) = q)
      (_hqenv : q ≤ K * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) s) (_hq₁ : (1 : ℝ) ≤ q)
      (_hw₁ : (1 : ℝ) ≤ w),
    let m : ℕ := k * N
    let y : Vertex (1 : ℕ) := vtx (↑m : ℤ) (round ((↑m : ℝ) * s))
    let E₂ : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | ∃ (p : (latticeGraph (1 : ℕ)).Walk (0 :
        Vertex (1 : ℕ)) y), ((↑(walkCost ω p) : ℝ) - scLinear μ s b y) / q ≤ H * √(↑k : ℝ) ∧ ∃ z ∈
        p.support, (0 : ℤ) ≤ z.1 ∧ z.1 ≤ (↑m : ℤ) ∧ R < |scCoordY s w z|}
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) E₂ ≤ ENNReal.ofReal (1 / 32 : ℝ) := by
  intro H k d A₂ β₂ θ₂ hd n₂ hcellLong V hV hVtail R g hgrowth l hn' hcmp' hgrow' N s q w hq₀ hw b
    hN₂ hN₁ hN₀ hN₁R hNn₂ hspec hqenv hq₁ hw₁ m y E₂
  have hδ : ENNReal.ofReal (1 / 64 : ℝ) + ENNReal.ofReal (1 / 64 : ℝ) ≤
      ENNReal.ofReal (1 / 32) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (intCut_measure_excursion F P hP μ s b q w d V (H * Real.sqrt k)
    hq₀ hd hw₁ m _ ?_).trans hδ
  exact int_discrete_low_cost_chains_of_inputs_core_part2 P μ n t ht hq K hK n₁ k₁ k d A₂ β₂ θ₂
    n₂ hcellLong V hV hVtail l hn' hcmp' hN₂ hN₁ hN₀ hN₁R hNn₂ hspec hqenv

private theorem int_discrete_low_cost_chains_of_inputs_core_part4
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [_inst : IsProbabilityMeasure F], (∃ (b : ℝ), (0 : ℝ) < b
        ∧ Integrable (fun (x : ℝ≥0) ↦ Real.exp (b * (↑x : ℝ))) F) → Adm F → AssumptionW (1 : ℕ) F)
    (h_int_pair_tail : IntPairTailInput Adm) (h_int_cell_deficit : IntCellDeficitInput Adm)
    (h_int_strip_compare_on_window : IntStripCompareOnWindowInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ (b : ℝ), (0 : ℝ) < b ∧ Integrable (fun (x : ℝ≥0) ↦ Real.exp (b * (↑x : ℝ))) F)
    (hatom : Adm F) (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (ht : ∀ (j : ℕ), |t j| ≤ (1 : ℝ))
    (hq : ∀ (j : ℕ), (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j)) (K : ℝ) (hK : (1 : ℝ) ≤ K)
    (hcmp : ∀ᶠ (j : ℕ) in atTop, envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t j) ≤ K * scaleR
        μ (↑(n j) : ℝ) (t j)) (γ : ℝ) (hγ : |γ| ≤ (1 : ℝ)) :
    IntDiscreteLowCostChainsOfInputsConclusion P μ n t hq γ := by
  unfold IntDiscreteLowCostChainsOfInputsConclusion
  classical
  obtain ⟨Cpair, hCpair, hpair⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  obtain ⟨c, A₁, β₁, θ₁, hc, hA₁, hβ₁, hθ₁, n₁, hn₁, hcell⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ K 1 hK one_pos
  obtain ⟨C, hC, hsparse⟩ := int_sparse_layers P hA₁ hβ₁ hθ₁ (show 0 < c / 3 by positivity)
  obtain ⟨k₁, hsparse⟩ := hsparse (1 / 32) (by norm_num)
  let H := 2 * Cpair * (32 : ℝ) ^ 2 + μ.val (pt2 0 1)
  have hH : 0 < H := add_pos_of_pos_of_nonneg (by positivity) (apply_nonneg _ _)
  let D := (H + 1 + C + c) / (c / 2)
  refine ⟨H + 2, D, by positivity, by dsimp [D]; positivity, max 2 k₁, le_max_left _ _, ?_⟩
  intro k hk _heven
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hk₁ : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨d, A₂, β₂, θ₂, hd, _, hβ₂, hθ₂, n₂, hn₂, hcellLong⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ K k hK hkR
  obtain ⟨V, hV, hVtail⟩ := int_chain_tail_eventually_small (A := A₂) hβ₂ hθ₂
    (show 0 < (1 / 64 : ℝ) by norm_num)
  let R := (H * Real.sqrt k + 2 * V) / (2 * d) + 2
  have hR : 0 < R := by dsimp [R]; positivity
  let I := Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉
  let J := (Finset.univ : Finset (Fin k)) ×ˢ I
  let ε := 1 / (k : ℝ)
  let ηcmp := 1 / (32 * (k : ℝ))
  let ηlocal := 1 / (32 * ((J.card : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hηcmp : 0 < ηcmp := by dsimp [ηcmp]; positivity
  have hηlocal : 0 < ηlocal := by dsimp [ηlocal]; positivity
  obtain ⟨v, hv, hvtail⟩ := int_chain_tail_eventually_small (A := A₁) hβ₁ hθ₁ hηlocal
  let M := v + 2 * R
  let B := (H + 2) * Real.sqrt k + M * k + M
  refine ⟨B, by dsimp [B, M]; positivity, ?_⟩
  have hcmpLayers (i : Fin k) : ∀ᶠ l in atTop,
      P {ω | ∃ u v' : ℤ,
        |intSpace (t l) (scaleR μ (n l) (t l) ^ 2) (sq_pos_of_pos (hq l))
          (intChainColumn (n l) i.val) u| ≤ R ∧
        |intSpace (t l) (scaleR μ (n l) (t l) ^ 2) (sq_pos_of_pos (hq l))
          (intChainColumn (n l) (i.val + 1)) v'| ≤ R ∧
        (passageTime ω (vtx (intChainColumn (n l) i.val) u)
          (vtx (intChainColumn (n l) (i.val + 1)) v') : ℝ≥0∞) +
            ENNReal.ofReal (ε * scaleR μ (n l) (t l)) <
        stripTime (intChainColumn (n l) i.val) (intChainColumn (n l) (i.val + 1)) ω
          (vtx (intChainColumn (n l) i.val) u) (vtx (intChainColumn (n l) (i.val + 1)) v')} ≤
        ENNReal.ofReal ηcmp := by
    have hh := h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq
      (fun l => intChainColumn (n l) i.val) n 1 1 one_pos
      (Eventually.of_forall fun _ => by simp) R ε hR hε
    simpa only [int_chain_column_succ] using
      (hh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηcmp))).mono fun _ h => h.le
  obtain ⟨g, hg, hgrowth⟩ := intCell_scale_lower μ K hK
  have hnR : Tendsto (fun l => (n l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hgrow : Tendsto (fun l => g * (n l : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop hg
  filter_upwards [hn.eventually_ge_atTop (max 2 (max n₁ n₂)), hcmp,
    hgrow.eventually_ge_atTop 1, eventually_all.2 hcmpLayers] with l hn' hcmp' hgrow' hcompare
  let N := n l
  let s := t l
  let q := scaleR μ N s
  let w := q ^ 2
  let hq₀ : 0 < q := hq l
  let hw : 0 < w := sq_pos_of_pos hq₀
  let b := symmSecant μ s (w / N)
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hn'
  have hN₁ : 1 ≤ N := by omega
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁R : 1 ≤ (N : ℝ) := by exact_mod_cast hN₁
  have hNn₁ : n₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hn')
  have hNn₂ : n₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hn')
  have hspec : (N : ℝ) * secondDiff μ s (w / N) = q := (scaleR_spec μ hN₀ s).2
  have hqenv : q ≤ K * envelopeB μ (1 / 10) 1 N s := by
    have h : q ≤ envelopeB μ (1 / 10) 1 N s := by
      simpa only [q, scaleRA_one] using
        scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) one_pos hN₁R s
    exact h.trans (le_mul_of_one_le_left (hq₀.le.trans h) hK)
  have hq₁ : 1 ≤ q := hgrow'.trans (hgrowth hN₁R (ht l) hw hcmp' hspec).1
  have hw₁ : 1 ≤ w := one_le_pow₀ hq₁
  let m := k * N
  let y := vtx m (round ((m : ℝ) * s))
  have hm₁ : 1 ≤ m := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < N)
  let L (i : Fin k) := intChainColumn N i.val
  let U (i : Fin k) := intChainColumn N (i.val + 1)
  let Z₀ (i : Fin k) (ω : Config 1) (a : ℤ) :=
    intStripDeficit μ s b q w c hq₀ hw (L i) (U i) a (int_chain_gap hN₂ i.val) ω
  let Z (i : Fin k) (ω : Config 1) (a : ℤ) := (Z₀ i ω a).toReal
  let E₁ : Set (Config 1) := {ω | H * Real.sqrt k < ((passageTime ω 0 y : ℝ) - scLinear μ s b y) /
    q}
  have h₁ : P E₁ ≤ ENNReal.ofReal (1 / 32) := by
    apply int_chain_measure_total_le P μ N k hN₁ hk₁ s b q w Cpair hq₁ hw₁ hCpair
      (intCut_abs_secant_le μ s (div_pos hw hN₀))
    have hzero : vtx 0 0 = (0 : Vertex 1) := rfl
    simpa only [zero_add, hzero, m, s] using
      hpair s (ht l) N hN₁ q w hq₀ hw hcmp' le_rfl 0 0 m hm₁ _
        (int_chain_round_slope_le hm₁ (ht l)) 32 (by norm_num)
  let E₂ : Set (Config 1) := {ω | ∃ p : (latticeGraph 1).Walk 0 y,
    ((walkCost ω p : ℝ) - scLinear μ s b y) / q ≤ H * Real.sqrt k ∧
      ∃ z ∈ p.support, 0 ≤ z.1 ∧ z.1 ≤ (m : ℤ) ∧ R < |scCoordY s w z|}
  have h₂ : P E₂ ≤ ENNReal.ofReal (1 / 32) := by
    exact int_discrete_low_cost_chains_of_inputs_core_h F P hP μ n t ht hq K hK Cpair n₁ k₁ k d A₂
      β₂ θ₂ hd n₂ hcellLong V hV hVtail g hgrowth l hn' hcmp' hgrow' hN₂ hN₁ hN₀ hN₁R hNn₂ hspec
      hqenv hq₁ hw₁
  let E (i : Fin k) : Set (Config 1) := {ω | ∃ u v' : ℤ,
    |intSpace s w hw (L i) u| ≤ R ∧ |intSpace s w hw (U i) v'| ≤ R ∧
      (passageTime ω (vtx (L i) u) (vtx (U i) v') : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
        stripTime (L i) (U i) ω (vtx (L i) u) (vtx (U i) v')}
  let E₃ := ⋃ i ∈ (Finset.univ : Finset (Fin k)), E i
  have h₃ : P E₃ ≤ ENNReal.ofReal (1 / 32) := by
    refine (int_chain_measure_biUnion_le P Finset.univ E (ENNReal.ofReal ηcmp)
      (fun i _ => hcompare i)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [ηcmp]
    field_simp
    norm_num
  have hZtail (i : Fin k) (a : ℤ) (V' : ℝ) (hV' : 1 ≤ V') :
      P {ω | ENNReal.ofReal V' < Z₀ i ω a} ≤ ENNReal.ofReal (A₁ * Real.exp (-(β₁ * V' ^ θ₁))) := by
    apply intCell_measure_stripDeficit_le P μ s b q w c N hq₀ hw _ _ a (int_chain_gap hN₂ i.val)
      (by simp [int_chain_column_succ]) V' hV'
    simpa only [one_mul] using hcell s (ht l) N hNn₁ q w hq₀ hw le_rfl hqenv hcmp' hspec (L i) a V'
      hV'
  have hfinite : ∀ᵐ ω ∂P, ∀ i a, Z₀ i ω a < ⊤ := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ?_
    exact int_stripDeficit_ae_lt_top_of_tail μ s b q w c hq₀ hw
      (L i) (U i) a (int_chain_gap hN₂ i.val) P A₁ β₁ θ₁ hβ₁ hθ₁ (hZtail i a)
  have hrealTail (i : Fin k) (a : ℤ) (V' : ℝ) (hV' : 1 ≤ V') :
      P {ω | V' < Z i ω a} ≤ ENNReal.ofReal (A₁ * Real.exp (-(β₁ * V' ^ θ₁))) :=
    (intCut_real_deficit_tail P μ s b q w c hq₀ hw _ _ _ _
      (zero_le_one.trans hV')).trans (hZtail i a V' hV')
  have hIndep : iIndepFun Z P := by
    exact (int_iIndepFun_strip_deficit_fields F P hP μ s b q w c hq₀ hw k L U
      (fun i => int_chain_gap hN₂ i.val) (int_chain_disjoint N k)).comp
      (fun _ f a => (f a).toReal) (fun _ =>
        measurable_pi_iff.mpr fun a => (measurable_pi_apply a).ennreal_toReal)
  let E₄ : Set (Config 1) := {ω | ∃ a : Fin (k + 1) → ℤ, a 0 = 0 ∧
    C * k + (c / 3) * intVariation a < ∑ i : Fin k, Z i ω (a i.castSucc)}
  have h₄ : P E₄ ≤ ENNReal.ofReal (1 / 32) :=
    hsparse k ((le_max_right _ _).trans hk) Z
      (fun i => measurable_pi_iff.mpr fun a =>
        (measurable_intStripDeficit μ s b q w c hq₀ hw (L i) (U i) a _).ennreal_toReal)
      hIndep (fun _ _ _ => ENNReal.toReal_nonneg) hrealTail
  let E₅ := ⋃ j ∈ J, {ω | v < Z j.1 ω j.2}
  have h₅ : P E₅ ≤ ENNReal.ofReal (1 / 32) :=
    chain_window_exception P J (fun j => {ω | v < Z j.1 ω j.2}) (fun j _ =>
      (hrealTail j.1 j.2 v hv).trans (ENNReal.ofReal_le_ofReal hvtail))
  obtain ⟨p, _, hp⟩ := exists_reg_measurable_geodesic_of_atom_lt_half F hexp ((h_assumptionW F hexp
    hatom).2) P hP 0 y
  refine int_chain_measure_of_cover P h₁ h₂ h₃ h₄ h₅ ?_
  filter_upwards [hfinite, hp] with ω hfin hpmin
  rw [Set.mem_union, or_iff_not_imp_right]
  intro hbad
  simp only [Set.mem_union, not_or] at hbad
  obtain ⟨⟨⟨⟨hbad₁, hbad₂⟩, hbad₃⟩, hbad₄⟩, hbad₅⟩ := hbad
  have htotal : ((passageTime ω 0 y : ℝ) - scLinear μ s b y) / q ≤ H * Real.sqrt k :=
    le_of_not_gt hbad₁
  obtain ⟨W, hu₀, huₖ, hsum, hsupport⟩ :=
    intCut_exists_walks ω (show 0 < N by omega) (show 0 < k by omega)
      (round ((m : ℝ) * s)) (p ω)
  let x (i : Fin (k + 1)) := intSpace s w hw (intChainColumn N i.val) (W.height i)
  have hx (i : Fin (k + 1)) : |x i| ≤ R := by
    exact int_discrete_low_cost_chains_of_inputs_core_hx μ n t hq Cpair k d V l p ω hpmin hbad₁
      hbad₂ htotal W hsupport i
  obtain ⟨z, a, ha₀, hacell, havar, hreach, hcost⟩ :=
    int_chain_bounds_of_cuts μ s b q w γ c C H R v hq₀ hw hw₁ hc hH.le hR.le
      (zero_le_one.trans hv) hγ hN₂ hk₁ W ω hu₀ huₖ (hsum.trans hpmin.2) htotal hx hfin
      (fun a ha =>
        (le_of_not_gt fun h => hbad₄ ⟨a, ha, h⟩).trans
          (add_le_add_right
            (mul_le_mul_of_nonneg_right (by linarith only [hc] : c / 3 ≤ c / 2)
              (Nat.cast_nonneg (intVariation a))) _))
      (fun i a ha => le_of_not_gt fun h => hbad₅ (mem_iUnion₂.mpr
        ⟨(i, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, h⟩))
      (fun i => le_of_not_gt fun h => hbad₃ (mem_iUnion₂.mpr
        ⟨i, Finset.mem_univ _, W.height i.castSucc, W.height i.succ,
          hx i.castSucc, hx i.succ, h⟩))
  refine ⟨W.height, z, a, hu₀, ?_, ha₀, ?_, havar, ?_, hcost⟩
  · simpa only [m, N, s, Nat.cast_mul] using huₖ
  · simpa only [x, intChainColumn, Nat.cast_mul] using hacell
  · simpa only [intChainColumn, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hreach

/-- The proof of `int_discrete_low_cost_chains_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem int_discrete_low_cost_chains_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F) (h_int_pair_tail : IntPairTailInput Adm)
    (h_int_cell_deficit : IntCellDeficitInput Adm)
    (h_int_strip_compare_on_window : IntStripCompareOnWindowInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) (γ : ℝ) (hγ : |γ| ≤ 1) :
    IntDiscreteLowCostChainsOfInputsConclusion P μ n t hq γ := by
  exact int_discrete_low_cost_chains_of_inputs_core_part4 h_assumptionW h_int_pair_tail
    h_int_cell_deficit h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
    γ hγ

/-- First-hit cuts give a bounded-variation chain whose signed cost is of order `√k`. -/
theorem int_discrete_low_cost_chains_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_pair_tail :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤
            q ^ 2 →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (h_int_cell_deficit :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_int_strip_compare_on_window :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (a : ℕ → ℤ) (m : ℕ → ℕ) (α β : ℝ) (_hα : 0 < α)
        (_hm : ∀ᶠ j in atTop, α * n j ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ β * n j)
        (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε),
        Tendsto (fun j =>
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          let hw := sq_pos_of_pos (hq j)
          let b := a j + (m j : ℤ)
          P {ω | ∃ u v : ℤ, |intSpace (t j) w hw (a j) u| ≤ B ∧
            |intSpace (t j) w hw b v| ≤ B ∧
            (passageTime ω (vtx (a j) u) (vtx b v) : ℝ≥0∞) + ENNReal.ofReal (ε * q) <
              stripTime (a j) b ω (vtx (a j) u) (vtx b v)}) atTop (𝓝 0))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (γ : ℝ) (hγ : |γ| ≤ 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
        let q := scaleR μ (n l) (t l)
        let w := q ^ 2
        let hw := sq_pos_of_pos (hq l)
        let b := symmSecant μ (t l) (w / n l)
        ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
          ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
            let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
            u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
            a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
            (∀ i, |z i| ≤ B ∧ intEpiReach
              (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                (((i : ℕ) + 1) * n l) ω)
              (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
            ∑ i : Fin k, z i ≤ A * Real.sqrt k} :=
  int_discrete_low_cost_chains_of_inputs_core h_assumptionW h_int_pair_tail h_int_cell_deficit
    h_int_strip_compare_on_window F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp γ hγ

end FPPLattice
