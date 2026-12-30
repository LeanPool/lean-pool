/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Witness
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Budget
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Moments
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The crossing variation bound, conditional on d:allwalk, k:prod and w:growth. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem variation_prod_weight (μ : PtNorm 1) (t l c lam : ℝ)
    (ω : Config 1) {m : ℕ} (p : Fin m → VariationWalk) :
    (∏ i, variationWeight μ t l c lam (p i) (walkCost ω (p i).2.2 : ℝ)) =
      ENNReal.ofReal (Real.exp (lam * ∑ i, variationScore μ t l c (p i)
        (walkCost ω (p i).2.2 : ℝ))) := by
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => (Real.exp_pos _).le)]
  rfl

/-- k:variation and k:var (pl:2714–2735), with the three theorem inputs explicit. -/
theorem crossing_variation_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_lintegral_iSup_disjoint_prod_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (q : ℕ)
    (A : Fin q → Set (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y))
    (φ : Fin q → (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y) → ℝ → ℝ≥0∞)
    (_hφ : ∀ i π, Antitone (φ i π)),
    Measurable (fun ω => ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ)) ∧
    ∫⁻ ω, ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ) ∂P ≤
      ∏ i, ∫⁻ ω, ⨆ (π : Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : π ∈ A i), φ i π (walkCost ω π.2.2 : ℝ) ∂P)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B₀ c C : ℝ, 0 < B₀ ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
      (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
        ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
      ∀ (h : ℝ) (G : Set (Edge 1)),
      let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
          IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
          x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
          B₀ * m < ∑ j ∈ Finset.range m,
            (|((⌊lineOffset t h (π.getVert (firstHitIndex π (cut (j + 1)))) /
                  scaleW μ (s / m : ℕ) t⌋ -
                ⌊lineOffset t h (π.getVert (firstHitIndex π (cut j))) /
                  scaleW μ (s / m : ℕ) t⌋ : ℤ) : ℝ)| +
             max 0 (-(segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                tangentLine μ t (deriv (slopeCost μ) t)
                  (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j))))) / scaleR μ (s / m : ℕ) t)}
      (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
      P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))) := by
  classical
  obtain ⟨c, C, hc, hC, hwalk⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨lam, K, hlam, hK, hmoment⟩ := variation_cell_moment P hc hC
  obtain ⟨_, _, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let d := lam * (min 1 c / 3)
  let D := lam * (2 * (c + 2) / 3)
  have hd : 0 < d := mul_pos hlam (div_pos (lt_min one_pos hc) (by norm_num))
  obtain ⟨L, hL, hcount⟩ := variation_measure_height_union P hd
  let k := Real.log K
  have hk : 0 ≤ k := Real.log_nonneg hK
  have hkexp : Real.exp k = K := Real.exp_log (zero_lt_one.trans_le hK)
  let B := (k + D + L + 1) / d
  have hB : 0 < B := by
    have hD : 0 < D := by dsimp [D]; positivity
    exact div_pos (by linarith only [hk, hD, hL]) hd
  have hBd : d * B = k + D + L + 1 := by dsimp [B]; field_simp
  refine ⟨B, 1, 7 * K, hB, one_pos, by positivity, 1, ?_⟩
  intro t ht s m hm hl a cut hcut₀ hcutm hcut h G E
  constructor
  · intro ω ω' he
    have hlocal (ω₁ ω₂ : Config 1) (he' : ∀ e ∈ G, ω₁ e = ω₂ e) (hw : ω₁ ∈ E) :
        ω₂ ∈ E := by
      obtain ⟨x, y, π, hp, hs, hG, hx, hy, hx₀, hπ, hb⟩ := hw
      refine ⟨x, y, π, hp, hs, hG, hx, hy, hx₀, ?_, ?_⟩
      · rwa [← variation_reducedCost_congr μ t _ π hG he']
      · simpa only [variation_segmentCost_congr π hG he'] using hb
    exact ⟨hlocal ω ω' he, hlocal ω' ω (fun e he' => (he e he').symm)⟩
  let l : ℝ := (s / m : ℕ)
  obtain ⟨hl₁, hls, hratio, hstep⟩ := variation_scale_arithmetic hm hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hs₀ : 0 < (s : ℝ) := hl₀.trans_le hls
  have hq := (FPPLattice.Provider.scaleR_spec μ hl₀ t).1
  have hw := scaleW_pos μ hl₀ t
  have hQ := (FPPLattice.Provider.scaleR_spec μ hs₀ t).1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hcost, hwidth⟩ := variation_scale_budgets hm' (div_nonneg hs₀.le hl₀.le) hratio
    hq hQ.le (hgrowth t ht l s hl₁ hls).2.1
  have hpos (j : ℕ) (hj : j < m) : cut j < cut (j + 1) := by
    have h := (hcut j hj).1
    have h' : (0 : ℝ) < ((cut (j + 1) - cut j : ℤ) : ℝ) :=
      (div_pos hs₀ (by positivity)).trans_le h
    exact sub_pos.mp (by exact_mod_cast h')
  have hsteps (i : Fin (m + 1)) :
      0 ≤ variationColumnStep cut i ∧ variationColumnStep cut i ≤ 3 * l := by
    induction i using Fin.lastCases with
    | last =>
      simp only [variationColumnStep, Fin.lastCases_last]
      exact ⟨le_rfl, by positivity⟩
    | cast j =>
      simp only [variationColumnStep, Fin.lastCases_castSucc]
      rw [← Int.cast_sub]
      exact ⟨by exact_mod_cast (sub_nonneg.mpr (hpos j j.isLt).le),
        ((hcut j j.isLt).2).trans hstep⟩
  let A (u : VariationHeightIndex m) := variationCells μ t l h cut u
  let phi (_ : Fin (m + 1)) := variationWeight μ t l c lam
  let f (u : VariationHeightIndex m) (ω : Config 1) :=
    ⨆ (p : Fin (m + 1) → VariationWalk)
      (_ : (∀ i, p i ∈ A u i) ∧ Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p
        j).2.2.edges)),
      ∏ i, phi i (p i) (walkCost ω (p i).2.2 : ℝ)
  let H (u : VariationHeightIndex m) : ℝ :=
    d * (B * m + ∑ j : Fin m, |((u.2 j : ℤ) : ℝ)|) - D * m
  let E' (u : VariationHeightIndex m) := {ω | ENNReal.ofReal (Real.exp (H u)) ≤ f u ω}
  have havg (u : VariationHeightIndex m) :
      Measurable (f u) ∧ (∫⁻ ω, f u ω ∂P) ≤ ENNReal.ofReal (K ^ (m + 1)) := by
    obtain ⟨hf, hi⟩ := h_lintegral_iSup_disjoint_prod_le F hU P hP μ hμ (m + 1) (A u) phi
      (fun _ p => variation_weight_antitone μ t l c lam p hq hlam)
    refine ⟨hf, hi.trans ?_⟩
    have hj (i : Fin (m + 1)) :
        (∫⁻ ω, ⨆ (p : VariationWalk) (_ : p ∈ A u i), phi i p (walkCost ω p.2.2 : ℝ) ∂P) ≤
          ENNReal.ofReal K :=
      hmoment μ t l hl₁ hq (fun a b v hv => (hwalk t ht l hl₁ a b v hv).1)
        _ _ _ (hsteps i).1 (hsteps i).2
    calc
      _ ≤ ∏ _i : Fin (m + 1), ENNReal.ofReal K := Finset.prod_le_prod fun i _ => hj i
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (zero_le_one.trans hK)]
  have hprob (u : VariationHeightIndex m) :
      P (E' u) ≤ ENNReal.ofReal (Real.exp
        (k + (k + D - d * B) * m - d * ∑ j : Fin m, |((u.2 j : ℤ) : ℝ)|)) := by
    have hmark := variation_measure_le_exp_of_lintegral P (havg u).1 (havg u).2
      (E := E' u) (fun _ he => he)
    rw [← hkexp, ← Real.exp_natCast_mul, ← Real.exp_add] at hmark
    convert hmark using 4
    dsimp only [H]
    push_cast
    ring
  have hsub : E ⊆ ⋃ u, E' u := by
    intro ω hω
    obtain ⟨x, y, π, hp, _, _, hx, hy, hstart, hred, hbad⟩ := hω
    obtain ⟨u, p, hcell, hdis, hsum⟩ := variation_crossing_witness μ t l h c B ω hm cut hc hq hw
      π hp (hx.trans hcut₀.symm) (hy.trans hcutm.symm) hpos
      (hstart.trans hwidth) (hred.trans hcost) hbad
    refine mem_iUnion.mpr ⟨u, ?_⟩
    change ENNReal.ofReal (Real.exp (H u)) ≤ f u ω
    let g (p : Fin (m + 1) → VariationWalk) :=
      ⨆ (_ : (∀ i, p i ∈ A u i) ∧
        Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges)),
        ∏ i, phi i (p i) (walkCost ω (p i).2.2 : ℝ)
    have hsup : g p ≤ f u ω := le_iSup g p
    have hterm : (∏ i, phi i (p i) (walkCost ω (p i).2.2 : ℝ)) ≤ g p :=
      le_iSup (fun _ : (∀ i, p i ∈ A u i) ∧
        Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) =>
        ∏ i, phi i (p i) (walkCost ω (p i).2.2 : ℝ)) ⟨hcell, hdis⟩
    refine le_trans ?_ (hterm.trans hsup)
    change _ ≤ ∏ i, variationWeight μ t l c lam (p i) (walkCost ω (p i).2.2 : ℝ)
    rw [variation_prod_weight]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_left hsum hlam.le
    simpa only [H, d, D, mul_sub, mul_assoc] using hh
  have htotal := (measure_mono hsub).trans (hcount m hm (k + (k + D - d * B) * m) E' hprob)
  rw [hBd, show k + (k + D - (k + D + L + 1)) * (m : ℝ) + L * m =
    k + -(1 * (m : ℝ)) by ring, Real.exp_add, hkexp, ← mul_assoc] at htotal
  exact htotal

end FPPCurvature
