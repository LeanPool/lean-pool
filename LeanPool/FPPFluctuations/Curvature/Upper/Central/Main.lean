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
import LeanPool.FPPFluctuations.Curvature.Upper.Central.Chord
import LeanPool.FPPFluctuations.Curvature.Upper.Central.Geometry
import LeanPool.FPPFluctuations.Curvature.Upper.Central.Walk
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Main
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Local.ShortfallMoments
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Visits
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Trim.Main
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ScCentral.Laws
import LeanPool.FPPFluctuations.Lattice.ScCentral.Scale
import LeanPool.FPPFluctuations.Lattice.ScCentral.Strip
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The central-value bound for the deterministic limit profile (pl:1180–1189). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal Topology

private theorem upper_central_bad_measure_lt {P : Measure (Config 1)} {A B C D : Set (Config 1)}
    (hA : P A ≤ ENNReal.ofReal (1 / 4)) (hB : P B ≤ ENNReal.ofReal (1 / 4))
    (hC : P C ≤ ENNReal.ofReal (1 / 8)) (hD : P D ≤ ENNReal.ofReal (1 / 8)) :
    P ((A ∪ B) ∪ (C ∪ D)) < 1 := by
  refine ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hA hB))
    ((measure_union_le _ _).trans (add_le_add hC hD)))).trans_lt ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4) (by norm_num),
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  norm_num

private noncomputable def upperCentralTrimSet (μ : PtNorm 1) (σ : ℤ) (n N : ℕ)
    (t p Q w η : ℝ) (φ : Fin 2 → ℝ → ℝ) : Set (Config 1) :=
  let dilation := 1 + (σ : ℝ) * t
  let W := w / dilation
  {ω | ∃ (i m : ℤ) (γ : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ N m)) (a b : ℝ),
    (∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n : ℝ) ^ (3 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n : ℝ) ^ (3 : ℝ)) ∧
    ((((walkCost ω γ : ℝ) - upperForm μ t p (point (corVtx σ N m - corVtx σ 0 i))) / Q +
      φ 0 ((i : ℝ) / W - a) + φ 1 (((m : ℝ) - t * N / dilation) / W - b) : ℝ) : EReal) <
      upperPenalized μ σ t p Q w 0 N (φ 0) (φ 1) ω a b - (η : EReal)}

private theorem upper_central_piece (μ : PtNorm 1) (σ : ℤ) (n N k : ℕ)
    (t p Q w η L r : ℝ) (φ : Fin 2 → ℝ → ℝ) (H : ℝ → ℝ)
    (U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (ω : Config 1)
    {v : Vertex 1} (γ : (latticeGraph 1).Walk 0 v)
    (htj : |t| ≤ 1) (hσ : |σ| ≤ 1) (hn : 1 ≤ n) (hn₂ : (2 : ℝ) ≤ n)
    (hnReady : 2 * r + 1 ≤ n) :
    let dilation := 1 + (σ : ℝ) * t
    let W := w / dilation
    let Y := upperAdaptedY σ n t w
    let origin (l : ℕ) := corVtx σ (l * N : ℕ) ⌊t * (l * N : ℕ) / dilation⌋
    (0 < dilation) → (0 < dilation * n) → (0 < W) → (1 ≤ W) →
    (((k * N : ℕ) : ℝ) / (dilation * n) ≤ 2 * r) →
    (∀ a : Vertex 1, Y a = ((a.2 0 : ℝ) - t * (corColumn σ a : ℝ) / dilation) / W) →
    (∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n : ℝ) ^ (2 : ℝ)) →
    (∀ q ∈ γ.support, 0 ≤ corColumn σ q → corColumn σ q ≤ (k * N : ℕ) → |Y q| ≤ L) →
    (∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      upperPenalized μ σ t p Q w 0 N (φ 0) (φ 1)
        (translate (origin l) ω) (z 0) (z 1) = (U (translate (origin l) ω) z : EReal)) →
    (∀ l < k, translate (origin l) ω ∉ upperCentralTrimSet μ σ n N t p Q w η φ) →
    (∀ l < k, ¬ ∃ z ∈ scCentralWindow (L + 1), η < |U (translate (origin l) ω) z - H (z 1 - z 0)|) →
    ∀ l < k, ∀ {u u' : Vertex 1} (γ' : (latticeGraph 1).Walk u u'),
      corColumn σ u = (l * N : ℕ) → corColumn σ u' = ((l + 1) * N : ℕ) →
      (∀ q ∈ γ'.support, q ∈ γ.support) →
      H (Y u' - Y u) - (2 * η + (φ 0 0 + φ 1 0)) ≤
        ((walkCost ω γ' : ℝ) - upperForm μ t p (point (u' - u))) / Q := by
  intro dilation W Y origin hLampos hden hWpos hWj hS hYface hbox hwin hrepω htrim hfield
    l hl u u' γ' hu hu' hsub
  let s : ℕ := l * N
  let m : ℤ := ⌊t * (s : ℝ) / dilation⌋
  let i := u.2 0 - m
  let i' := u'.2 0 - m
  have hu'' : corColumn σ u' = (s : ℤ) + N := by
    simpa only [s, Nat.succ_mul, Nat.cast_add] using hu'
  obtain ⟨δ, hδ, hδsupport, hδdiff⟩ := upper_central_translate_walk σ s N m ω γ' hu hu''
  change walkCost (translate (origin l) ω) δ = walkCost ω γ' at hδ
  change corVtx σ N i' - corVtx σ 0 i = u' - u at hδdiff
  have hsS : s ≤ k * N := Nat.mul_le_mul_right _ hl.le
  have hsS' : (l + 1) * N ≤ k * N := Nat.mul_le_mul_right _ hl
  have hsn : (s : ℝ) / (dilation * n) ≤ 2 * r :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hsS) hden.le).trans hS
  have ho := upper_central_rounded_origin_box σ htj hσ hLampos hn hsn hnReady
  have hδbox (q : Vertex 1) (hq : q ∈ δ.support) :
      |(q.1 : ℝ)| ≤ (n : ℝ) ^ (3 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n : ℝ) ^ (3 : ℝ) := by
    obtain ⟨z, hz, rfl⟩ := hδsupport q hq
    have hz' := hbox z (hsub z hz)
    have hpowers : (n : ℝ) ^ (2 : ℝ) + (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_right hn₂ (sq_nonneg (n : ℝ))]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    exact ⟨((abs_sub _ _).trans (add_le_add hz'.1 ho.1)).trans hpowers,
      ((abs_sub _ _).trans (add_le_add hz'.2 ho.2)).trans hpowers⟩
  let a := (i : ℝ) / W
  let b := ((i' : ℝ) - t * N / dilation) / W
  let e := (t * (s : ℝ) / dilation - (m : ℝ)) / W
  have ha : a = Y u + e := by
    rw [hYface, hu, Int.cast_natCast]
    simp only [a, i, Int.cast_sub, e, s, ← add_div]
    ring
  have hb : b = Y u' + e := by
    rw [hYface, hu'', Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    simp only [b, i', Int.cast_sub, e, ← add_div]
    ring
  have he : |e| ≤ 1 := by
    dsimp only [e]
    rw [abs_div, abs_of_pos hWpos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right (sc_tight_round_dist _) hWpos.le).trans
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hWj)
  have hA := hwin u (hsub _ γ'.start_mem_support) (by rw [hu]; positivity)
    (by rw [hu]; exact_mod_cast hsS)
  have hB := hwin u' (hsub _ γ'.end_mem_support) (by rw [hu']; positivity)
    (by rw [hu']; exact_mod_cast hsS')
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)
  have hz : z ∈ scCentralWindow (L + 1) := sc_central_window_mem _ _ _
    (by rw [ha]; exact (abs_add_le ..).trans (add_le_add hA he))
    (by rw [hb]; exact (abs_add_le ..).trans (add_le_add hB he))
  have hfieldω := le_of_not_gt (fun h' => hfield l hl ⟨z, hz, h'⟩)
  have heval : z 0 = a ∧ z 1 = b := ⟨rfl, rfl⟩
  have hdiff : z 1 - z 0 = Y u' - Y u := by rw [heval.1, heval.2, ha, hb]; ring
  have htrimω := le_of_not_gt (fun h' => htrim l hl ⟨i, i', δ, a, b, hδbox, h'⟩)
  have hrepab := hrepω l z
  rw [heval.1, heval.2] at hrepab
  rw [hrepab, ← EReal.coe_sub, EReal.coe_le_coe_iff, hδ, hδdiff, ← show a = (i : ℝ) / W from rfl,
    ← show b = ((i' : ℝ) - t * N / dilation) / W from rfl, sub_self, sub_self] at htrimω
  have hlow := neg_abs_le (U (translate (origin l) ω) z - H (z 1 - z 0))
  rw [hdiff] at hlow hfieldω
  linarith only [htrimω, hfieldω, hlow]

private theorem upper_penalized_limit_central_part1 (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm (1 : ℕ)) (ρ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hn : ∀ (j : ℕ), (1 : ℕ) ≤ n j) (N : ℕ → ℕ) (h : ℝ) (mode : ScPenaltyChoice) (lam : ℝ)
    (U : ℕ → Config (1 : ℕ) → C(EuclideanSpace ℝ (Fin (2 : ℕ)), ℝ)) (H : ℝ → ℝ)
    (hconv : ConvexOn ℝ univ H) :
    let ξ : ℝ := match mode with
        | ScPenaltyChoice.symm M => M * lam
        | ScPenaltyChoice.asymm δ => (((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 :
            ℝ) (1 : ℝ)) - δ) * lam / d
    let η : ℝ := (H (0 : ℝ) - (2 : ℝ) * ξ) / (5 : ℝ)
    let t : ℕ → ℝ := fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)
    let Z : ℕ → ℝ := fun (j : ℕ) ↦ A j * x j
    let Q : ℕ → ℝ := fun (j : ℕ) ↦ envelopeB μ ρ (Z j) (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ upperWidth μ ρ (Z j) (n j) (t j)
    let p : ℕ → ℝ := fun (j : ℕ) ↦ upperSecant μ ρ (Z j) (n j) (t j)
    let dilation : ℕ → ℝ := fun (j : ℕ) ↦ (1 : ℝ) + (↑σ : ℝ) * t j
    let W : ℕ → ℝ := fun (j : ℕ) ↦ w j / dilation j
    let φ : ℕ → Fin (2 : ℕ) → ℝ → ℝ := fun (j : ℕ) ↦ upperPenalty μ mode lam (p j) (w j / Q j)
    let R : ℕ → Vertex (1 : ℕ) → ℝ := fun (j : ℕ) ↦ upperAdaptedR σ (↑(n j) : ℝ) (t j)
    let Y : ℕ → Vertex (1 : ℕ) → ℝ := fun (j : ℕ) ↦ upperAdaptedY σ (↑(n j) : ℝ) (t j) (w j)
    ∀ (_hσ₁ : |σ| ≤ (1 : ℤ)) (C : ℝ) (k : ℕ) (_hk : (0 : ℕ) < k) (_hr : (1 : ℝ) < (↑k : ℝ) * h)
      (_hDsmall : C * ((↑k : ℝ) * h) ^ ((1 : ℝ) - ρ / (2 : ℝ)) < (↑k : ℝ) * η),
    let r : ℝ := (↑k : ℝ) * h
    let D : ℝ := C * r ^ ((1 : ℝ) - ρ / (2 : ℝ))
    let S : ℕ → ℕ := fun (j : ℕ) ↦ k * N j
    let origin : ℕ → ℕ → Vertex (1 : ℕ) := fun (j l : ℕ) ↦ corVtx σ (↑(l * N j) : ℤ) ⌊t j * (↑(l *
        N j) : ℝ) / dilation j⌋
    let v : ℕ → Vertex (1 : ℕ) := fun (j : ℕ) ↦ corVtx σ (↑(S j) : ℤ) ⌊t j * (↑(S j) : ℝ) /
        dilation j⌋
    ∀ (_hvCol : ∀ (j : ℕ), corColumn σ (v j) = (↑(S j) : ℤ))
      (_hRface : ∀ {j : ℕ} (a : Vertex (1 : ℕ)), R j a = (↑(corColumn σ a) : ℝ) / (dilation j *
          (↑(n j) : ℝ))) (_hRzero : ∀ (j : ℕ), R j (0 : Vertex (1 : ℕ)) = (0 : ℝ))
      (_hYzero : ∀ (j : ℕ), Y j (0 : Vertex (1 : ℕ)) = (0 : ℝ))
      (_hYface : ∀ {j : ℕ}, (0 : ℝ) < dilation j → ∀ (a : Vertex (1 : ℕ)), Y j a = ((↑(a.2 (0 :
          Fin (1 : ℕ))) : ℝ) - t j * (↑(corColumn σ a) : ℝ) / dilation j) / W j),
    let G : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ¬∃ (γ : (latticeGraph
        (1 : ℕ)).Walk (0 : Vertex (1 : ℕ)) (v j)), ((↑(walkCost ω γ) : ℝ) - upperForm μ (t j) (p
        j) (point (v j))) / Q j ≤ D ∧ ∀ q ∈ γ.support, |(↑q.1 : ℝ)| ≤ (↑(n j) : ℝ) ^ (2 : ℝ) ∧
        |(↑(q.2 (0 : Fin (1 : ℕ))) : ℝ)| ≤ (↑(n j) : ℝ) ^ (2 : ℝ)}
    ∀ (c : ℝ) (_hc : (0 : ℝ) < c) (B : ℝ),
    let J : ℕ → Config (1 : ℕ) → ℝ≥0∞ := fun (j : ℕ) ↦ upperLocalShortfall μ σ (↑(n j) : ℝ) (t j)
        (Q j) (w j) (p j) c (c / (2 : ℝ)) ((2 : ℝ) * r) (0 : Vertex (1 : ℕ))
    let J₀ : ℝ := (4 : ℝ) * (max (0 : ℝ) B + (1 : ℝ))
    ∀ (_hJ₀ : (0 : ℝ) < J₀),
    let L : ℝ := (D + (c + c / (2 : ℝ)) + (2 : ℝ) * J₀) / c
    let M : ℝ := L + (1 : ℝ)
    let E : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ENNReal.ofReal J₀ ≤ J
        j ω}
    let FieldBad : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ {ω : Config (1 : ℕ) | ∃ z ∈
        scCentralWindow M, η < |(U j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z - H (z.ofLp (1 :
        Fin (2 : ℕ)) - z.ofLp (0 : Fin (2 : ℕ)))|}
    let Trim : ℕ → Set (Config (1 : ℕ)) := fun (j : ℕ) ↦ upperCentralTrimSet μ σ (n j) (N j) (t j)
        (p j) (Q j) (w j) η (φ j)
    let BadOn : (ℕ → Set (Config (1 : ℕ))) → ℕ → Set (Config (1 : ℕ)) := fun (V : ℕ → Set (Config
        (1 : ℕ))) (j : ℕ) ↦ ⋃ l ∈ Finset.range k, translate (origin j l) ⁻¹' V j
    ∀ (j : ℕ) (_hSj : (↑(S j) : ℝ) / (dilation j * (↑(n j) : ℝ)) < (2 : ℝ) * r)
      (_hWj : (1 : ℝ) ≤ (fun (j : ℕ) ↦ upperWidth μ ρ ((fun (j : ℕ) ↦ A j * x j) j) (n j) ((fun (j
          : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j)) j / (fun (j : ℕ) ↦ (1 : ℝ) + (↑σ : ℝ) * (fun (j
          : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j) j) (_hvYj : |Y j (v j)| ≤ (W j)⁻¹)
      (_hHj : H (0 : ℝ) - η < H (Y j (v j) / (↑k : ℝ)))
      (_hpenj : φ j (0 : Fin (2 : ℕ)) (0 : ℝ) + φ j (1 : Fin (2 : ℕ)) (0 : ℝ) < (2 : ℝ) * ξ + η)
      (_hnReady : (2 : ℝ) * r + (1 : ℝ) ≤ (↑(n j) : ℝ))
      (_hGj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (G j) ≤ ENNReal.ofReal (1 / 4 : ℝ))
      (_hEj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (E j) ≤ ENNReal.ofReal (1 / 4 : ℝ))
      (_hrepj : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (z : EuclideanSpace ℝ (Fin (2 : ℕ))), upperPenalized
          μ σ ((↑(y j) : ℝ) / (↑(n j) : ℝ)) (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) /
          (↑(n j) : ℝ))) (envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
          (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0 : Vertex (1 : ℕ)) (N
          j) (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) :
          ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A
          j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (0 : Fin (2 : ℕ))) (upperPenalty μ
          mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ
          ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) :
          ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (1 : Fin (2 : ℕ))) ω (z.ofLp (0 : Fin (2 : ℕ)))
          (z.ofLp (1 : Fin (2 : ℕ))) = (↑((U j ω : EuclideanSpace ℝ (Fin (2 : ℕ)) → ℝ) z) :
          EReal))
      (_htrj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (BadOn Trim j) ≤ ENNReal.ofReal (1 / 8 : ℝ))
      (_hflj : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (BadOn FieldBad j) ≤ ENNReal.ofReal (1 / 8 : ℝ))
      (_htj : |(fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j| ≤ (1 : ℝ))
      (_hdilation : (1 : ℝ) ≤ (fun (j : ℕ) ↦ (1 : ℝ) + (↑σ : ℝ) * (fun (j : ℕ) ↦ (↑(y j) : ℝ) /
          (↑(n j) : ℝ)) j) j)
      (_hQj : (0 : ℝ) < (fun (j : ℕ) ↦ envelopeB μ ρ ((fun (j : ℕ) ↦ A j * x j) j) (↑(n j) : ℝ)
          ((fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j)) j)
      (_hWpos : (0 : ℝ) < (fun (j : ℕ) ↦ (fun (j : ℕ) ↦ upperWidth μ ρ ((fun (j : ℕ) ↦ A j * x j)
          j) (n j) ((fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j)) j / (fun (j : ℕ) ↦ (1 : ℝ) +
          (↑σ : ℝ) * (fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j) j) j)
      (_hLampos : (0 : ℝ) < (fun (j : ℕ) ↦ (1 : ℝ) + (↑σ : ℝ) * (fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n
          j) : ℝ)) j) j),
    False := by
  intro ξ η t Z Q w p dilation W φ R Y hσ₁ C k hk hr hDsmall r D S origin v hvCol hRface hRzero
    hYzero hYface G c hc B J J₀ hJ₀ L M E FieldBad Trim BadOn j hSj hWj hvYj hHj hpenj hnReady hGj
      hEj hrepj htrj hflj htj hdilation hQj hWpos hLampos
  have hnj : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
  have hden := mul_pos hLampos hnj
  let Bad := (G j ∪ E j) ∪ (BadOn Trim j ∪ BadOn FieldBad j)
  have hbad : P Bad < 1 := upper_central_bad_measure_lt hGj hEj htrj hflj
  have hae : ∀ᵐ ω ∂P, ∀ (l : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) (φ j 0) (φ j 1)
        (translate (origin j l) ω) (z 0) (z 1) = (U j (translate (origin j l) ω) z : EReal) :=
    ae_all_iff.mpr fun l =>
      (IsIIDWeights.measurePreserving_translate hP (origin j l)).quasiMeasurePreserving.ae hrepj
  obtain ⟨ω, hrepω, hgood⟩ := sc_central_exists_good P hae Bad hbad
  obtain ⟨⟨hGω, hEω⟩, htrω, hflω⟩ : (ω ∉ G j ∧ ω ∉ E j) ∧
      (ω ∉ BadOn Trim j ∧ ω ∉ BadOn FieldBad j) := by
    simpa only [Bad, mem_union, not_or] using hgood
  obtain ⟨γ, hcost, hbox⟩ := not_not.mp hGω
  have hJupper : J j ω < ENNReal.ofReal J₀ := lt_of_not_ge hEω
  have hJfin := hJupper.trans ENNReal.ofReal_lt_top
  have hJreal : (J j ω).toReal ≤ J₀ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hJupper.le).trans_eq (ENNReal.toReal_ofReal hJ₀.le)
  have hvY₁ : |Y j (v j)| ≤ 1 := hvYj.trans (inv_le_one_of_one_le₀ hWj)
  have hwin (q : Vertex 1) (hq : q ∈ γ.support) (h₀ : 0 ≤ corColumn σ q)
      (h₁ : corColumn σ q ≤ (S j : ℤ)) : |Y j q| ≤ L := by
    have huq : R j 0 ≤ R j q := by
      rw [hRzero, hRface]
      exact div_nonneg (by exact_mod_cast h₀) hden.le
    have hqv : R j q ≤ R j (v j) := by
      rw [hRface, hRface, hvCol]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) hden.le
    have hv : R j (v j) ≤ 2 * r := by
      rw [hRface, hvCol, Int.cast_natCast]
      exact hSj.le
    have hu : -(2 * r) ≤ R j 0 := by rw [hRzero]; linarith only [hr]
    have hvst := upper_local_visit_bound μ σ (n j) (t j) (Q j) (w j) (p j) c (c / 2) (2 * r) 0 ω
      γ hq hQj hc.le (by simpa only [sub_zero] using hu) (by simpa only [sub_zero] using huq)
      (by simpa only [sub_zero] using hqv) (by simpa only [sub_zero] using hv) hJfin
    have hvst' : 2 * (c - c / 2) * |Y j q| ≤
        ((walkCost ω γ : ℝ) - upperForm μ (t j) (p j) (point (v j))) / Q j +
        (c + c / 2) * (|Y j 0| + |Y j (v j)|) + 2 * (J j ω).toReal := by
      simpa only [sub_zero] using hvst
    rw [hYzero, abs_zero, zero_add] at hvst'
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hvst', hcost, hJreal, mul_le_mul_of_nonneg_left hvY₁ (show 0 ≤ c + c / 2 by
    positivity)]
  let Ecost := 2 * η + (φ j 0 0 + φ j 1 0)
  have hnot (V : ℕ → Set (Config 1)) (hV : ω ∉ BadOn V j) (l : ℕ) (hl : l < k) :
      translate (origin j l) ω ∉ V j :=
    fun h' => hV (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨Finset.mem_range.mpr hl, h'⟩⟩)
  have hn₂ : (2 : ℝ) ≤ n j := by linarith only [hr, hnReady]
  have hpiece := upper_central_piece μ σ (n j) (N j) k (t j) (p j) (Q j) (w j) η L r (φ j)
    H (U j) ω γ htj hσ₁ (hn j) hn₂ hnReady hLampos hden hWpos hWj hSj.le
    (hYface hLampos) hbox hwin hrepω (hnot Trim htrω) (hnot FieldBad hflω)
  have hav := upper_central_walk_average μ σ hσ₁ (t j) (p j) (Q j) ω (N j) H hconv (Y j)
    Ecost (· ∈ γ.support) k hk hpiece γ (by simp [corColumn])
    (by simp only [v, corColumn_corVtx, S]) (fun _ hq => hq)
  rw [hYzero, sub_zero, sub_zero] at hav
  have hbot : η ≤ H (Y j (v j) / k) - Ecost := by
    dsimp only [Ecost, η] at *
    linarith only [hpenj, hHj]
  exact hDsmall.not_ge ((mul_le_mul_of_nonneg_left hbot (Nat.cast_nonneg k)).trans (hav.trans
  hcost))

/-- Proposition u:det with (u:value): every subsequential law limit of `U_N` is `H(b − a)` with `H`
continuous, convex and `H(0) ≤ 2λ_∞`. -/
theorem upper_penalized_limit_central (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧ H 0 ≤ 2 * (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d) ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  classical
  obtain ⟨H, hH, hconv, hprofile⟩ := upper_penalized_limit_convex F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN mode lam hlam hlam₁ hmode U hU hrepr Λ
    hlim
  refine ⟨H, hH, hconv, ?_, hprofile⟩
  let ξ := match mode with
    | .symm M => M * lam
    | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d
  change H 0 ≤ 2 * ξ
  by_contra! hgap
  let η := (H 0 - 2 * ξ) / 5
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by norm_num)
  let t (j : ℕ) := (y j : ℝ) / n j
  let Z (j : ℕ) := A j * x j
  let Q (j : ℕ) := envelopeB μ ρ (Z j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (Z j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (Z j) (n j) (t j)
  let dilation (j : ℕ) := 1 + (σ : ℝ) * t j
  let W (j : ℕ) := w j / dilation j
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  let R (j : ℕ) := upperAdaptedR σ (n j) (t j)
  let Y (j : ℕ) := upperAdaptedY σ (n j) (t j) (w j)
  obtain ⟨hpen, hpenEq⟩ := upper_penalty_zero_tendsto F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ mode lam hlam hlam₁ hmode
  have hpen₀ : Tendsto (fun j => φ j 0 0) atTop (𝓝 ξ) := by
    cases mode <;> exact hpen
  have hpen' : Tendsto (fun j => φ j 0 0 + φ j 1 0) atTop (𝓝 (ξ + ξ)) :=
    hpen₀.add (hpen₀.congr hpenEq)
  have hpenSmall := hpen'.eventually_lt_const (show ξ + ξ < 2 * ξ + η by linarith only [hη])
  obtain ⟨_, _, _, Cw, _, _, hCw, hσ₁, hnt, hQt, hWt, hsc⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  obtain ⟨C, hC, hchord⟩ := upper_central_chord F hF P hP μ hμ ρ hρ hρ' Cw (1 / 4) (by norm_num)
  obtain ⟨k, hk, hr, hDsmall⟩ := sc_central_exists_long_chord hρ hh (C := C) hη
  let r := (k : ℝ) * h
  let D := C * r ^ (1 - ρ / 2)
  have hD : 0 < D := mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _)
  let S (j : ℕ) := k * N j
  have hS : Tendsto (fun j => (S j : ℝ) / (dilation j * n j)) atTop (𝓝 r) := by
    simpa only [S, r, Nat.cast_mul, mul_div_assoc] using hN.const_mul (k : ℝ)
  have hr₂ : r < 2 * r := by linarith only [hr]
  have hSbound := hS.eventually_lt_const hr₂
  let origin (j l : ℕ) := corVtx σ (l * N j : ℕ) ⌊t j * (l * N j : ℕ) / dilation j⌋
  let v (j : ℕ) := corVtx σ (S j) ⌊t j * (S j : ℝ) / dilation j⌋
  have hvCol (j : ℕ) : corColumn σ (v j) = (S j : ℤ) := corColumn_corVtx ..
  have hvHeight (j : ℕ) : (v j).2 0 = ⌊t j * (S j : ℝ) / dilation j⌋ := corVtx_height ..
  have hRface {j : ℕ} (a : Vertex 1) :
      R j a = (corColumn σ a : ℝ) / (dilation j * n j) := upper_central_adaptedR σ _ _ a
  have hRzero (j : ℕ) : R j 0 = 0 := by
    rw [hRface]
    simp [corColumn]
  have hYzero (j : ℕ) : Y j 0 = 0 := by
    simp [Y, upperAdaptedY, upperAdaptedR]
  have hYface {j : ℕ} (hj : 0 < dilation j) (a : Vertex 1) :
      Y j a = ((a.2 0 : ℝ) - t j * (corColumn σ a : ℝ) / dilation j) / W j :=
    upper_central_adaptedY σ (by exact_mod_cast (zero_lt_one.trans_le (hn j)).ne') hj.ne' _ a
  have hvY : ∀ᶠ j in atTop, |Y j (v j)| ≤ (W j)⁻¹ := by
    filter_upwards [hsc] with j hj
    obtain ⟨_, _, hLam, _, _, hW, _⟩ := hj
    rw [hYface (zero_lt_one.trans_le hLam), hvHeight, hvCol, Int.cast_natCast,
      abs_div, abs_of_pos hW, ← one_div]
    exact div_le_div_of_nonneg_right (sc_tight_round_dist _) hW.le
  have hYlim : Tendsto (fun j => Y j (v j)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) hvY (tendsto_inv_atTop_zero.comp hWt)
  have hHend : ∀ᶠ j in atTop, H 0 - η < H (Y j (v j) / k) := by
    have hlimend : Tendsto (fun j => H (Y j (v j) / k)) atTop (𝓝 (H 0)) :=
      (hH.continuousAt (x := 0)).tendsto.comp
        (by simpa only [zero_div] using hYlim.div_const (k : ℝ))
    exact hlimend.eventually_const_lt (sub_lt_self _ hη)
  let G (j : ℕ) : Set (Config 1) := {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (v j),
    ((walkCost ω γ : ℝ) - upperForm μ (t j) (p j) (point (v j))) / Q j ≤ D ∧
    ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ) ∧ |(q.2 0 : ℝ)| ≤ (n j : ℝ) ^ (2 : ℝ)}
  have hG : ∀ᶠ j in atTop, P (G j) ≤ ENNReal.ofReal (1 / 4) := by
    obtain ⟨n₀, hch⟩ := hchord r hr.le
    filter_upwards [hsc, hSbound, hnt.eventually_ge_atTop n₀, hQt.eventually_ge_atTop 1,
      hWt.eventually_ge_atTop 1] with j hj hSj hn₀ hQj hWj
    obtain ⟨hZ, ht, hLam₁, hLam₂, _, _, hNj, _, hsq, _, hwC, hp, hprof, _⟩ := hj
    have hwj : 1 ≤ w j := hLam₁.trans (by
      simpa only [one_mul] using (le_div_iff₀ (zero_lt_one.trans_le hLam₁)).mp hWj)
    have hS₂ : 2 ≤ S j := hNj.trans (Nat.le_mul_of_pos_left _ hk)
    exact hch (n j) (Z j) (x j) (t j) σ (S j) hn₀ (hn j) hZ (hx j).1 ht hσ₁ hLam₁ hLam₂ hS₂
      hSj.le hQj hwj hwC hp hsq hprof
  obtain ⟨κ₀, cq, Cw', hκ₀, hcq, hCw', hchart, hsc'⟩ :=
    upper_strict_eventually F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ
  obtain ⟨c, hc, hmoment⟩ := upper_local_moments_uniform F hF P hP μ hμ ρ hρ hρ'
    1 X₀ Cw' cq κ₀ zero_lt_one ((hx 0).1.trans (hx 0).2) hCw' hcq hκ₀
  obtain ⟨B, n₁, hB⟩ := hmoment (2 * r) (c / 2) (by linarith only [hr]) (half_pos hc) 1
  let J (j : ℕ) := upperLocalShortfall μ σ (n j) (t j) (Q j) (w j) (p j) c (c / 2) (2 * r) 0
  let J₀ := 4 * (max 0 B + 1)
  have hJ₀ : 0 < J₀ := by dsimp [J₀]; positivity
  let L := (D + (c + c / 2) + 2 * J₀) / c
  let M := L + 1
  let E (j : ℕ) : Set (Config 1) := {ω | ENNReal.ofReal J₀ ≤ J j ω}
  have hE : ∀ᶠ j in atTop, P (E j) ≤ ENNReal.ofReal (1 / 4) := by
    filter_upwards [hsc, hsc', hnt.eventually_ge_atTop n₁] with j hj hs hnj
    obtain ⟨hZ, ht, _, _, _, _, _, _, _, _, _, _, hprof, _⟩ := hj
    obtain ⟨hsign, hgap, hsq, hlow, hhigh⟩ := hs
    have hJ : ∫⁻ ω, J j ω ∂P ≤ ENNReal.ofReal B := by
      simpa only [pow_one] using hB (n j) (Z j) (x j) (t j) σ hnj hZ (hx j).1 (hx j).2 ht hchart
        hsign hprof hsq hlow hhigh hgap 0
    refine (meas_ge_le_lintegral_div (μ := P) (measurable_upperLocalShortfall ..).aemeasurable
      (ENNReal.ofReal_pos.mpr hJ₀).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hJ _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hJ₀]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hJ₀).mpr (by
      dsimp only [J₀]; linarith only [le_max_right 0 B]))
  let ε := 1 / (8 * (k : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hkε : (k : ℝ) * ε = 1 / 8 := by dsimp only [ε]; field_simp
  let FieldBad (j : ℕ) : Set (Config 1) :=
    {ω | ∃ z ∈ scCentralWindow M, η < |U j ω z - H (z 1 - z 0)|}
  have hfield : ∀ᶠ j in atTop, P (FieldBad j) ≤ ENNReal.ofReal ε :=
    ENNReal.tendsto_nhds_zero.mp
      (sc_central_profile_window ⟨P, inferInstance⟩ U hU Λ hlim H hH hprofile
        _ (sc_central_window_isCompact _) η hη) _ (ENNReal.ofReal_pos.mpr hε)
  let Trim (j : ℕ) := upperCentralTrimSet μ σ (n j) (N j) (t j) (p j) (Q j) (w j) η (φ j)
  have htrim : ∀ᶠ j in atTop, P (Trim j) ≤ ENNReal.ofReal ε :=
    ENNReal.tendsto_nhds_zero.mp
      (upper_trim F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
        mode lam hlam hlam₁ hmode 3 η (by norm_num) hη) _ (ENNReal.ofReal_pos.mpr hε)
  let BadOn (V : ℕ → Set (Config 1)) (j : ℕ) :=
    ⋃ l ∈ Finset.range k, (translate (origin j l)) ⁻¹' V j
  have hbadOn (V : ℕ → Set (Config 1)) (hV : ∀ᶠ j in atTop, P (V j) ≤ ENNReal.ofReal ε) :
      ∀ᶠ j in atTop, P (BadOn V j) ≤ ENNReal.ofReal (1 / 8) := by
    filter_upwards [hV] with j hj
    simpa only [BadOn, Finset.card_range, hkε] using
      sc_central_measure_finset P (Finset.range k) (fun l => (translate (origin j l)) ⁻¹' V j) ε
        (fun l _ => ((IsIIDWeights.measurePreserving_translate hP (origin j l)).measure_preimage_le
        _).trans hj)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hnt
  have hboxReady := hnR.eventually_ge_atTop (2 * r + 1)
  obtain ⟨j, hj⟩ := (hsc.and (hSbound.and (hWt.eventually_ge_atTop 1))).and
    ((hvY.and (hHend.and (hpenSmall.and hboxReady))).and
      ((hG.and hE).and (((hbadOn Trim htrim).and (hbadOn FieldBad hfield)).and hrepr))) |>.exists
  obtain ⟨⟨hscale, hSj, hWj⟩, ⟨hvYj, hHj, hpenj, hnReady⟩, ⟨hGj, hEj⟩, ⟨htrj, hflj⟩, hrepj⟩ := hj
  obtain ⟨_, htj, hdilation, _, hQj, hWpos, _, _⟩ := hscale
  have hLampos := zero_lt_one.trans_le hdilation
  exact upper_penalized_limit_central_part1 F P hP μ ρ n A x y σ d hn N h mode lam U H hconv hσ₁ C
    k hk hr hDsmall hvCol hRface hRzero hYzero hYface c hc B hJ₀ j hSj hWj hvYj hHj hpenj hnReady
    hGj hEj hrepj htrj hflj htj hdilation hQj hWpos hLampos

end FPPCurvature
