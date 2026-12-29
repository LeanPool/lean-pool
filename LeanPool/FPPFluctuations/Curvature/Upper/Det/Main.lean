/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Confinement
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Diagonal
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Monge
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Penalty
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Rotation
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Shift
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Local.ShortfallMoments
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Minimum
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Minimum
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Regular
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.ScLim
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The planar penalized strip limit is a deterministic convex profile (pl:1105–1178). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

private theorem upper_det_representative (P : Measure (Config 1)) (b : UpperZeroFrame)
    (μ : PtNorm 1) (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length) (hW : 0 < b.gridWidth)
    (J : Config 1 → ℝ≥0∞) (hJ : Measurable J)
    (hker : ∀ ω, J ω < ⊤ → ∀ i k, ((-(J ω).toReal -
      (|b.startHeight i| + |b.endHeight k|) / 4 : ℝ) : EReal) ≤ b.kernel μ ω i k)
    (φ : Fin 2 → ℝ → ℝ) (K : ℝ≥0) (hlo : ∀ i s, |s| / 2 ≤ φ i s)
    (hlip : ∀ i s t, |φ i s - φ i t| ≤ (K : ℝ) * |s - t|)
    (U : Config 1 → Field) (hU : ∀ᵐ ω ∂P, ∀ z, b.penalized μ φ ω z = (U ω z : EReal))
    (hfin : ∫⁻ ω, J ω ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, LipschitzWith (2 * K) (U ω : Plane → ℝ) ∧ ∀ z,
      b.penalized μ φ ω z = (U ω z : EReal) ∧
      ∃ i k, b.penaltyPair μ φ ω z i k = (U ω z : EReal) := by
  let G := {ω | J ω < ⊤}
  let f (ω : Config 1) (i k : ℤ) := (b.kernel μ ω i k).toReal
  have hf (i k : ℤ) : Measurable (fun ω => f ω i k) := by
    simp only [f, b.kernel_eq μ hk hN, EReal.toReal_coe]
    exact (((measurable_corTimeIn _ _ _).ennreal_toReal.sub_const _).div_const _)
  have he (ω : Config 1) (i k : ℤ) : (f ω i k : EReal) = b.kernel μ ω i k := by
    simp only [f, b.kernel_eq μ hk hN, EReal.toReal_coe]
  have hfree ω (hω : ω ∈ G) (i k : ℤ) :
      -(J ω).toReal - (|b.startHeight i| + |b.endHeight k|) / 4 ≤ f ω i k := by
    simpa only [← he, EReal.coe_le_coe_iff] using hker ω hω i k
  obtain ⟨V, _, hVlip, hV⟩ := upper_tight_grid_representative G
    (measurableSet_lt hJ measurable_const) f hf b.gridWidth hW b.offset
    (fun ω => (J ω).toReal) hfree φ K hlo hlip
  filter_upwards [hU, ae_lt_top hJ hfin] with ω hω hωfin
  have heq : ∀ z, b.penaltyPair μ φ ω z = fun i k =>
      ((f ω i k + (φ 0 (b.startHeight i - z 0) + φ 1 (b.endHeight k - z 1)) : ℝ) : EReal) := by
    intro z
    funext i k
    simp only [UpperZeroFrame.penaltyPair, EReal.coe_add, he]
  have eqVU : V ω = U ω := by
    ext z
    have hh := (hV ω hωfin z).1
    have hp : b.penalized μ φ ω z = (V ω z : EReal) := by
      unfold UpperZeroFrame.penalized
      rw [heq]
      exact hh
    exact EReal.coe_eq_coe_iff.mp (hp.symm.trans (hω z))
  refine ⟨eqVU ▸ hVlip ω, fun z => ⟨hω z, ?_⟩⟩
  obtain ⟨i, k, hk⟩ := (hV ω hωfin z).2
  refine ⟨i, k, ?_⟩
  rw [heq]
  exact EReal.coe_eq_coe_iff.mpr (hk.symm.trans (congrArg (fun f : Field => f z) eqVU))

private theorem upper_penalized_limit_convex_part1 (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (ρ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ)
    (σ : ℤ) (hn : ∀ (j : ℕ), (1 : ℕ) ≤ n j) (N : ℕ → ℕ) (h : ℝ) (_hh : (0 : ℝ) < h)
    (mode : ScPenaltyChoice) (lam : ℝ)
    (U : ℕ → Config (1 : ℕ) → C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) :
    let t : ℕ → ℝ := fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)
    let Z : ℕ → ℝ := fun (j : ℕ) ↦ A j * x j
    let Q : ℕ → ℝ := fun (j : ℕ) ↦ envelopeB μ ρ (Z j) (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ upperWidth μ ρ (Z j) (n j) (t j)
    let p : ℕ → ℝ := fun (j : ℕ) ↦ upperSecant μ ρ (Z j) (n j) (t j)
    let b : ℕ → UpperZeroFrame := fun (j : ℕ) ↦ UpperZeroFrame.mk σ (N j) (t j) (p j) (Q j) (w j)
    let φ : ℕ → Fin (2 : ℕ) → ℝ → ℝ := fun (j : ℕ) ↦ upperPenalty μ mode lam (p j) (w j / Q j)
    let H : ℝ := h + (1 : ℝ)
    ∀ (_hH : (0 : ℝ) < H) (_hk : |σ| ≤ (1 : ℤ)) (M : ℝ) (hM : (1 : ℝ) ≤ M),
    let K : ℝ≥0 := Nonneg.mk M (LE.le.trans zero_le_one hM)
    ∀ (V : ℕ → Config (1 : ℕ) → C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) (c' : ℝ)
      (_hc' : (0 : ℝ) < c') (B' : ℝ),
    let J : ℕ → Config (1 : ℕ) → ℝ≥0∞ := fun (j : ℕ) ↦ upperLocalShortfall μ σ (↑(n j) : ℝ) (t j)
        (Q j) (w j) (p j) c' (c' / (2 : ℝ)) H (0 : Vertex (1 : ℕ))
    ∀
      (_hgeo : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, (∀ (u : Vertex (1 : ℕ)) (s : ℝ), {v : Vertex (1 : ℕ) |
          (↑(passageTime ω u v) : ℝ) ≤ s}.Finite) ∧ ∀ (A : Set (Edge (1 : ℕ))) (u v : Vertex (1 :
          ℕ)), corTimeIn A ω u v < ∞ → ∃ (γ : (latticeGraph (1 : ℕ)).Walk u v), γ.IsPath ∧
          corWalkIn A γ ∧ (↑(walkCost ω γ) : ℝ≥0∞) = corTimeIn A ω u v)
      (z : EuclideanSpace ℝ (Fin (2 : ℕ))) (ε : ℝ) (_hε : (0 : ℝ) < ε),
    let e : ℝ := ε / (3 : ℝ)
    ∀ (_he : (0 : ℝ) < e),
    let R : (fun (_x : Fin (2 : ℕ)) ↦ ℝ) (0 : Fin (2 : ℕ)) := max |z.ofLp (0 : Fin (2 : ℕ))|
        |z.ofLp (1 : Fin (2 : ℕ))| + (1 : (fun (_x : Fin (2 : ℕ)) ↦ ℝ) (0 : Fin (2 : ℕ)))
    ∀ (S : Set C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) (L₀ : ℝ),
    let A₀ : ℝ := max (0 : ℝ) L₀
    ∀ (D : ℝ)
      (_hD : D ∈ upperBounds ((fun (f : C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) ↦ (f :
          EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z) '' S)),
    let B₀ : ℝ := max (0 : ℝ) B' + (1 : ℝ)
    let J₀ : ℝ := B₀ / e
    ∀ (_hB₀ : (0 : ℝ) < B₀) (_hJ₀ : (0 : ℝ) < J₀),
    let L : ℝ := max (1 : ℝ) ((D + (2 : ℝ) * (c' + c' / (2 : ℝ)) * A₀ + (2 : ℝ) * J₀) / ((2 : ℝ) *
        (c' - c' / (2 : ℝ))))
    ∀ (j : ℕ) (_hp : ∀ (i : Fin (2 : ℕ)) (s : ℝ), |s| / (2 : ℝ) ≤ φ j i s)
      (_hu : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, LipschitzWith ((2 : ℝ≥0) * K) (⇑(U j ω) : EuclideanSpace
          ℝ (Fin (2 : ℕ)) → ℝ) ∧ ∀ (z : EuclideanSpace ℝ (Fin (2 : ℕ))), (b j).penalized μ (φ j) ω
          z = (↑((U j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z) : EReal) ∧ ∃ (i : ℤ) (k : ℤ), (b
          j).penaltyPair μ (φ j) ω z i k = (↑((U j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z) :
          EReal))
      (_hSVj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | V j ω ∉ S} ≤ ENNReal.ofReal
          e)
      (_hLj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (a : ℝ) (b : ℝ) (i : ℤ) (k
          : ℤ), |a| ≤ R ∧ |b| ≤ R ∧ upperStripKernel μ σ ((↑(y j) : ℝ) / (↑(n j) : ℝ))
          (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (envelopeB μ ρ (A j *
          x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0 : Vertex (1 : ℕ)) (N j) ω i k +
          (↑(upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) :
          ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A
          j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0 : Fin (2 : ℕ)) ((↑i : ℝ) /
          (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / ((1 : ℝ) + (↑σ : ℝ) *
          ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) - a) + upperPenalty μ mode lam (upperSecant μ ρ (A j * x
          j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ)
          / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
          (1 : Fin (2 : ℕ)) (((↑k : ℝ) - (↑(y j) : ℝ) / (↑(n j) : ℝ) * (↑(N j) : ℝ) / ((1 : ℝ) +
          (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j)
          : ℝ) / (↑(n j) : ℝ)) / ((1 : ℝ) + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) - b)) :
          EReal) = upperPenalized μ σ ((↑(y j) : ℝ) / (↑(n j) : ℝ)) (upperSecant μ ρ (A j * x j)
          (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) :
          ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0
          : Vertex (1 : ℕ)) (N j) (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j)
          ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j)
          : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0 : Fin
          (2 : ℕ))) (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) /
          (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) /
          envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (1 : Fin (2 : ℕ)))
          ω a b ∧ L₀ < |(↑i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))
          / ((1 : ℝ) + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ))))| + |((↑k : ℝ) - (↑(y j) : ℝ) /
          (↑(n j) : ℝ) * (↑(N j) : ℝ) / ((1 : ℝ) + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) /
          (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / ((1 : ℝ) + (↑σ : ℝ) *
          ((↑(y j) : ℝ) / (↑(n j) : ℝ))))|} ≤ ENNReal.ofReal e)
      (_hUVj : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, U j ω = V j ω)
      (_hJj : ∫⁻ (ω : Config (1 : ℕ)), J j ω ∂P ≤ ENNReal.ofReal B')
      (_hΛ : (1 : ℝ) ≤ (1 : ℝ) + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
      (_hQ : (0 : ℝ) < envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
      (_hNj : (2 : ℕ) ≤ N j)
      (_hNH : (↑(N j) : ℝ) / (((1 : ℝ) + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ))) * (↑(n j) : ℝ))
          ≤ h + (1 : ℝ)),
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | (b j).windowCost μ (φ j) z L ω ≠ (↑((U
        j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z) : EReal)} ≤ ENNReal.ofReal ε := by
  intro t Z Q w p b φ H hH hk M hM K V c' hc' B' J hgeo z ε hε e he R S L₀ A₀ D hD B₀ J₀ hB₀ hJ₀ L
    j hp hu hSVj hLj hUVj hJj hΛ hQ hNj hNH
  let E := {ω | ∃ i k, (b j).penaltyPair μ (φ j) ω z i k =
    (b j).penalized μ (φ j) ω z ∧ L₀ < |(b j).startHeight i| + |(b j).endHeight k|}
  have hE : P E ≤ ENNReal.ofReal e := by
    refine (measure_mono ?_).trans hLj
    rintro ω ⟨i, k, heq, hlt⟩
    exact ⟨z 0, z 1, i, k, (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one),
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one), heq, hlt⟩
  let G := {ω | ENNReal.ofReal J₀ ≤ J j ω}
  have hG : P G ≤ ENNReal.ofReal e := by
    refine (meas_ge_le_lintegral_div (μ := P) (measurable_upperLocalShortfall ..).aemeasurable
      (ENNReal.ofReal_pos.mpr hJ₀).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (hJj.trans (ENNReal.ofReal_le_ofReal (q :=
      B₀) ?_)) _).trans_eq ?_
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    · rw [← ENNReal.ofReal_div_of_pos hJ₀]
      congr 1
      dsimp only [J₀]
      field_simp [he.ne', hB₀.ne']
  refine (measure_mono_ae (t := ({ω | V j ω ∉ S} ∪ E) ∪ G) ?_).trans ?_
  · filter_upwards [hu, hgeo, hUVj] with ω hω hg heq
    intro hne
    by_contra hb
    obtain ⟨hb, hG'⟩ := not_or.mp hb
    obtain ⟨hS', hE'⟩ := not_or.mp hb
    obtain ⟨hre, i, k, hatt⟩ := hω.2 z
    have hm := hatt.trans hre.symm
    have hend := le_of_not_gt (fun hl => hE' ⟨i, k, hm, hl⟩)
    have hi := ((le_add_of_nonneg_right (abs_nonneg ((b j).endHeight k))).trans hend).trans
      (le_max_right 0 L₀)
    have hk' := ((le_add_of_nonneg_left (abs_nonneg ((b j).startHeight i))).trans hend).trans
      (le_max_right 0 L₀)
    have hf : J j ω < ENNReal.ofReal J₀ := lt_of_not_ge hG'
    have hf' : J j ω < ⊤ := hf.trans ENNReal.ofReal_lt_top
    have hj₀ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.le).trans_eq
      (ENNReal.toReal_ofReal hJ₀.le)
    have hNj' : (0 : ℤ) + 2 ≤ (N j : ℤ) := by exact_mod_cast hNj
    have hfin := corTime_lt_top hk hNj' ω (u := corVtx σ 0 i) (v := corVtx σ (N j) k)
      (by simp [corInStrip]) (by simp [corInStrip])
    obtain ⟨γ, _, hγ, hcγ⟩ := hg.2 (corStripEdges σ 0 (N j)) _ _ hfin
    change (walkCost ω γ : ℝ≥0∞) = corTime (b j).chart 0 (b j).length ω
      (corVtx (b j).chart 0 i) (corVtx (b j).chart (b j).length k) at hcγ
    have hcost : ((walkCost ω γ : ℝ) - upperForm μ (t j) (p j)
        (point (corVtx σ (N j) k - corVtx σ 0 i))) / Q j ≤ D := by
      have hh' : U j ω z ≤ D := heq ▸ hD ⟨V j ω, not_not.mp hS', rfl⟩
      have ha := hatt
      simp only [UpperZeroFrame.penaltyPair, (b j).kernel_eq μ hk hNj, ← hcγ,
        ENNReal.coe_toReal,
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at ha
      have h₀ := (div_nonneg (abs_nonneg ((b j).startHeight i - z 0)) (by norm_num : (0 : ℝ) ≤
        2)).trans (hp 0 _)
      have h₁ := (div_nonneg (abs_nonneg ((b j).endHeight k - z 1)) (by norm_num : (0 : ℝ) ≤
        2)).trans (hp 1 _)
      change ((walkCost ω γ : ℝ) - upperForm μ (t j) (p j)
        (point (corVtx σ (N j) k - corVtx σ 0 i))) / Q j +
          (φ j 0 ((b j).startHeight i - z 0) + φ j 1 ((b j).endHeight k - z 1)) = U j ω z at ha
      linarith only [ha, hh', h₀, h₁]
    have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
    exact hne ((upper_det_window_eq_of_shortfall (b j) μ (n j) c' (c' / 2) H J₀ A₀ D
      hn' (zero_lt_one.trans_le hΛ) hQ hH.le (half_pos hc').le (half_lt_self hc') hNH
      (φ j) z ω hf' hj₀ i k hi hk' hm γ hγ hcγ hcost L (le_max_right _ _)).trans hre)
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    hSVj hE)) hG) |>.trans_eq ?_
    rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le]
    congr 1
    dsimp only [e]
    ring

/-- Proposition u:det (pl:1105–1178). -/
theorem upper_penalized_limit_convex (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
        ω (z 0) (z 1) = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1))
      (U j)) atTop (𝓝 Λ)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  let t (j : ℕ) := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let b (j : ℕ) : UpperZeroFrame := ⟨σ, N j, t j, p j, Q j, w j⟩
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  let H := h + 1
  have hH : 0 < H := by dsimp only [H]; positivity
  have hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z, (b j).penalized μ (φ j) ω z = (U j ω z : EReal) :=
    hrepr
  obtain ⟨c, B, _, _, hc, _, _, hk, hnt, _, hW, hsc⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  change Tendsto (fun j => (b j).gridWidth) atTop atTop at hW
  obtain ⟨_, _, hpen⟩ :=
    upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
      mode lam hlam hlam₁ hmode
  have hlo : ∀ᶠ j in atTop, ∀ i s, |s| / 2 ≤ φ j i s := by
    filter_upwards [hpen] with j hj i s
    fin_cases i
    · exact (hj s).1
    · exact (hj s).2.1
  obtain ⟨M, hM, hder⟩ := upper_det_penalty_deriv_uniform μ mode lam hlam p (fun j => w j / Q j) (by
    cases mode with
    | symm _ => trivial
    | asymm δ =>
        have hd₀ : 0 < d := (mul_pos (by norm_num : (0 : ℝ) < 4) hmode.2.1).trans hmode.2.2
        refine ⟨max (μ.val (pt2 0 1)) (2 / d), ?_⟩
        filter_upwards [hsc, hd.eventually_const_lt (half_lt_self hd₀)] with j hj hdj
        obtain ⟨_, _, hΛ, _, hQ, hW, _, _, _, _, _, hj, _⟩ := hj
        have hw : 0 < w j := (div_pos_iff_of_pos_right (zero_lt_one.trans_le hΛ)).mp hW
        constructor
        · exact ((le_add_of_nonneg_right (div_nonneg hQ.le hw.le)).trans hj).trans (le_max_left _ _)
        · rw [abs_of_pos (div_pos hw hQ), ← one_div_div]
          apply le_trans _ (le_max_right _ _)
          rw [show 2 / d = 1 / (d / 2) by ring]
          exact one_div_le_one_div_of_le (half_pos hd₀) hdj.le)
  let K : ℝ≥0 := ⟨M, zero_le_one.trans hM⟩
  have hregular : ∀ᶠ j in atTop, ∀ i : Fin 2,
      ConvexOn ℝ univ (φ j i) ∧ (∀ s, DifferentiableAt ℝ (φ j i) s) := by
    filter_upwards [hlo] with j hj i
    have hr := upper_zero_penalty_regular μ mode lam (p j) (w j / Q j) M hlam i (hj i) (hder j i)
    exact ⟨hr.1.convexOn, fun s => (hr.2.1 s).differentiableAt⟩
  have hgood : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, LipschitzWith (2 * K) (U j ω : Plane → ℝ) ∧ ∀ z,
      (b j).penalized μ (φ j) ω z = (U j ω z : EReal) ∧
      ∃ i k, (b j).penaltyPair μ (φ j) ω z i k = (U j ω z : EReal) := by
    filter_upwards [hsc, hlo, hregular, hrep] with j hj hp hr hu
    obtain ⟨_, _, hΛ, _, hQ, hW, hNj, hNH, _, _, _, _, _, hlow⟩ := hj
    have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
    let J := upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (1 / 4) H 0
    exact upper_det_representative P (b j) μ hk hNj hW J (measurable_upperLocalShortfall ..)
      (fun ω hω i k => upper_tight_kernel_lower μ σ hk (n j) (t j) (Q j) (w j) (p j) c H
        hn' hQ hc.le hH.le (zero_lt_one.trans_le hΛ) (N j) hNj hNH ω hω i k)
      (φ j) K hp (fun i s u => sc_tight_penalty_lipschitz (hr i).2 (hder j i) s u) (U j) hu
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlow)
  let m (j : ℕ) : ℤ := ⌊(b j).offset⌋
  let s (j : ℕ) : ℝ := ((m j : ℝ) - (b j).offset) / (b j).gridWidth
  have hs : Tendsto s atTop (𝓝 0) := by
    have hi : Tendsto (fun j => 1 / (b j).gridWidth) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hW
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hi
    filter_upwards [hW.eventually_gt_atTop 0] with j hj
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hj]
    exact div_le_div_of_nonneg_right (sc_tight_round_dist _) hj.le
  have hreflect := upper_det_reflected_law F P hP b μ φ
    (fun j => upper_det_penalty_reflect μ mode lam (p j) (w j / Q j))
    m s (fun _ => rfl) hs U hU hrep Λ hlim
  have hΛeq : Λ.map (scBalLimitReflectField 0) = Λ := tendsto_nhds_unique hreflect hlim
  have hLip := hgood.mono fun _ hj => hj.mono fun _ hω => hω.1
  let law (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1)) (U
    j)
  have hLipClosed : IsClosed {f : Field | LipschitzWith (2 * K) (f : Plane → ℝ)} :=
    (isClosed_setOfPred_lipschitzWith (2 * K)).preimage continuous_coeFun
  have hΛLip := sc_ae_closed_of_law_limit law Λ hlim _ hLipClosed
    (hLip.mono fun j hj => (ae_map_iff (hU j).aemeasurable hLipClosed.measurableSet).mpr hj)
  have hbal := upper_zero_identity F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail
    hd hσ N h hh hN mode lam hlam hlam₁ hmode U hU hrepr Λ hlim M hM hder
  have hinv := upper_det_ae_diag_invariant Λ (2 * K) hΛLip M hΛeq hbal
  have hΛMonge : ∀ᵐ f ∂(Λ : Measure Field), IsMonge fun a d => f (scBalCenter a d) := by
    apply sc_ae_closed_of_law_limit law Λ hlim _ upper_det_isClosed_monge
    filter_upwards [hsc, hregular, hgood] with j hj hr hu
    obtain ⟨_, _, _, _, hQ, hW, hN, _⟩ := hj
    apply (ae_map_iff (hU j).aemeasurable upper_det_isClosed_monge.measurableSet).mpr
    exact hu.mono fun ω hω => upper_det_penalized_monge (b j) μ hk hN hQ hW ω (φ j)
      (fun i => (hr i).1) (U j ω) hω.2
  obtain ⟨V, _, hV, hcompact, hends⟩ :=
    upper_penalized_tight F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail
      hd hσ N h hh hN mode lam hlam hlam₁ hmode
  have hUV : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, U j ω = V j ω := by
    filter_upwards [hrep, hV] with j hu hv
    filter_upwards [hu, hv] with ω h₁ h₂
    ext z
    exact EReal.coe_eq_coe_iff.mp ((h₁ z).symm.trans (h₂ z))
  obtain ⟨κ₀, cq, Cw, hκ₀, hcq, hCw, hchart, hscale⟩ :=
    upper_strict_eventually F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
  obtain ⟨c', hc', hmoment⟩ := upper_local_moments_uniform F hF P hP μ hμ ρ hρ hρ'
    1 X₀ Cw cq κ₀ zero_lt_one ((hx 0).1.trans (hx 0).2) hCw hcq hκ₀
  obtain ⟨B', n₁, hB'⟩ := hmoment H (c' / 2) hH (half_pos hc') 1
  let J (j : ℕ) := upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c' (c' / 2) H 0
  have hJ : ∀ᶠ j in atTop, ∫⁻ ω, J j ω ∂P ≤ ENNReal.ofReal B' := by
    filter_upwards [hsc, hscale, hnt.eventually_ge_atTop n₁] with j hj hs hnj
    obtain ⟨hZ, ht, _, _, _, _, _, _, _, _, _, _, hprof, _⟩ := hj
    obtain ⟨hsign, hgap, hsq, hlow, hunn⟩ := hs
    simpa only [pow_one] using hB' (n j) (Z j) (x j) (t j) σ hnj hZ (hx j).1 (hx j).2 ht hchart
      hsign hprof hsq hlow hunn hgap 0
  have hgeo := ae_cor_cost_ball_finite_and_timeIn_attained F hF.assumptionW.2 P hP
  obtain ⟨f₀, hf₀⟩ := upper_det_deterministic_of_windows F P hP b μ φ hW U hU hrep
    (2 * K) hLip Λ hlim hinv (by
      intro z ε hε
      let e := ε / 3
      have he : 0 < e := by dsimp only [e]; positivity
      let R := max |z 0| |z 1| + 1
      have hR : 0 < R := by dsimp only [R]; positivity
      obtain ⟨S, hS, hSV⟩ := hcompact e he
      obtain ⟨L₀, hL₀⟩ := hends R e hR he
      let A₀ := max 0 L₀
      have hEval : Continuous (fun f : Field => f z) :=
        continuous_eval.comp (continuous_id.prodMk continuous_const)
      obtain ⟨D, hD⟩ := (hS.image hEval).bddAbove
      let B₀ := max 0 B' + 1
      let J₀ := B₀ / e
      have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
      have hJ₀ : 0 < J₀ := div_pos hB₀ he
      let L := max 1 ((D + 2 * (c' + c' / 2) * A₀ + 2 * J₀) / (2 * (c' - c' / 2)))
      refine ⟨L, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
      filter_upwards [hsc, hlo, hgood, hSV, hL₀, hUV, hJ] with j hj hp hu hSVj hLj hUVj hJj
      obtain ⟨_, _, hΛ, _, hQ, _, hNj, hNH, _⟩ := hj
      exact upper_penalized_limit_convex_part1 F hF P hP μ ρ n A x y σ hn N h hh mode lam U hH hk
        M hM V c' hc' B' hgeo z ε hε he S L₀ D hD hB₀ hJ₀ j hp hu hSVj hLj hUVj hJj hΛ hQ hNj hNH)
  obtain ⟨f, hf, hi, hm⟩ := (hf₀.and (hinv.and hΛMonge)).exists
  obtain ⟨H₀, hH₀, hconv, hp⟩ := upper_det_convex_profile f hi hm
  exact ⟨H₀, hH₀, hconv, hf₀.mono fun g hg => (hg.trans hf.symm) ▸ hp⟩

end FPPCurvature
