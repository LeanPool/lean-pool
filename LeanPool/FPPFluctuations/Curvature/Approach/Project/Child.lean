/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Project.ChildScales
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Failure
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Transfer
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Clip
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Finw09
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Probability
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Child projection at a failed regular radius (pl:4205–4217). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The collar of `T₀ + 1` cells lies inside the collar of `T₀ + 2` cells. -/
private theorem child_grid_collars (T₀ ρ : ℕ) (κ : ℤ) :
    κ - ((T₀ + 2 : ℕ) : ℤ) * ρ ≤ κ - (T₀ + 1 : ℕ) * ρ ∧
      κ + (T₀ + 1 : ℕ) * ρ ≤ κ + ((T₀ + 2 : ℕ) : ℤ) * ρ := by
  have hh := Nat.cast_nonneg (α := ℤ) ρ
  push_cast
  constructor <;> linarith only [hh]

/-- The conclusion of `child_of_regularRadius`. -/
private abbrev ChildOfRegularRadiusConclusion (F : Measure ℝ≥0) (P : Measure (Config 1))
    (μ : PtNorm 1) (lam₁ lam₂ υ A₀ : ℝ) (T₀ : ℕ) (D₀ τ α Creg D CD : ℝ) : Prop :=
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j j' : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j' * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      Bstar * 2 ^ j' ≤ 2 ^ j →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j') i h ω →
      ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j) (cutSite (k ^ 19) i h) ω →
      resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h) ⊆
        resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∧
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j') C₀ (gridCut (2 ^ j') i)
            (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          G k t ((T₀ + 2) * 2 ^ j') (gridCut (2 ^ j') i) (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω

/-- The proof of `child_of_regularRadius`, stated with names for its long hypotheses and its
conclusion. -/
private theorem child_of_regularRadius_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ τ α Creg D CD : ℝ) (hD₀ : 1 ≤ D₀) (hτ : 0 < τ)
    (_hτ' : τ < 1 / 4) (hα : 0 < α) (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D)
    (hDC : 10 * Creg < D) (hDD₀ : 10 * (D₀ + 2) < D) (hCD : 0 < CD) :
    ChildOfRegularRadiusConclusion F P μ lam₁ lam₂ υ A₀ T₀ D₀ τ α Creg D CD := by
  unfold ChildOfRegularRadiusConclusion
  obtain ⟨C₁, _, C₀s, hC₁, _, hC₀s, kR, hR⟩ :=
    renew_of_regularRadius F hU P hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀
      T₀ hT₀ D₀ α Creg D CD hD₀ hα hCreg hD hDC hCD
  obtain ⟨cGrowth, hcGrowth, hgrowth⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  refine ⟨C₀s, hC₀s, ?_⟩
  intro C₀ hC₀ G hG hprob
  obtain ⟨kG, ρG, hprob⟩ := hprob
  obtain ⟨kS, hS⟩ := renew_eventually_scale_separation μ cGrowth A₀ lam₁ lam₂ υ hcGrowth
    hlam₂ hυ T₀ ρG hgrowth
  let M₀ := 2 * Creg + CD
  let B := Creg + 1
  let Csl := C₁ + (B + 2 * CD)
  have hD₃ : 3 ≤ D := by
    have hh := Nat.cast_nonneg (α := ℝ) T₀
    linarith only [hD, hh]
  refine ⟨M₀, by dsimp [M₀]; positivity, ?_⟩
  intro σ hσ hσ₁
  obtain ⟨Bstar, hBstar, hsep⟩ := project_choose_scale_gap T₀ cGrowth τ α Creg CD D σ Csl
    hcGrowth hτ hα hCreg hCD hD₃ hσ (by dsimp [Csl, B]; positivity)
  refine ⟨Bstar, hBstar, max 2 (max kG (max kS kR)), ?_⟩
  intro k hk t ht i₀ i₁ hi₀₁ hspan f g j j' hrlo hrhi hj i h ω hd₀ hd₁ hfin hEnc hReg hReg' hfail
  simp only [max_le_iff] at hk
  obtain ⟨hk, hkG, hkS, hkR⟩ := hk
  let L : ℕ := k ^ 19
  let ρ : ℕ := 2 ^ j
  let ρ' : ℕ := 2 ^ j'
  let T : ℕ := T₀ + 2
  let κ := gridCut ρ i
  let κ' := gridCut ρ' i
  let y := gridHeight μ t L ρ i h
  let y' := gridHeight μ t L ρ' i h
  let z := cutSite L κ y
  let z' := cutSite L κ' y'
  let aM : ℤ := κ - (T₀ + 1 : ℕ) * ρ
  let bM : ℤ := κ + (T₀ + 1 : ℕ) * ρ
  let c : ℤ := κ - (T : ℤ) * ρ
  let d : ℤ := κ + (T : ℤ) * ρ
  let lo : ℤ := κ' - (T : ℤ) * ρ'
  let hi : ℤ := κ' + (T : ℤ) * ρ'
  let xl : ℤ := κ' - 2 * (T : ℤ) * ρ'
  let xr : ℤ := κ' + 2 * (T : ℤ) * ρ'
  let r : ℝ := (ρ * L : ℕ)
  let r' : ℝ := (ρ' * L : ℕ)
  let W := scaleW μ r t
  let W' := scaleW μ r' t
  let Q := scaleR μ r t
  let Q' := scaleR μ r' t
  let N := ((k ^ 20 : ℕ) : ℝ)
  let M := N ^ (1 - lam₁ + υ)
  let S' := resampleCylinderEdges μ t L ρ' T D κ' y'
  let A : Set (Config 1) := {η | CylinderConnections μ t L ρ' T D Creg CD κ' y' η ∧
    CylinderLowerBounds μ t L ρ' T D Creg CD κ' y' η}
  let Test := G k t (T * ρ') κ' y'
  let ν := fun _ : Edge 1 => F
  have hL : 2 ≤ L := hk.trans (Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : 0 < L := by omega
  have hρ' : 1 ≤ ρ' := Nat.one_le_pow j' 2 (by decide)
  have hρ : 1 ≤ ρ := Nat.one_le_pow j 2 (by decide)
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hj' : Bstar * (ρ' : ℝ) ≤ ρ := by simpa only [ρ, ρ', Nat.cast_pow, Nat.cast_ofNat] using hj
  have hrmon : ρ' ≤ ρ := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) ρ') hBstar).trans hj'
  have hrle : r' ≤ r := by
    change ((ρ' * L : ℕ) : ℝ) ≤ ((ρ * L : ℕ) : ℝ)
    exact_mod_cast Nat.mul_le_mul_right L hrmon
  have hrlo' : N ^ (1 - lam₂) ≤ r := hrlo.trans hrle
  have hrhi' : r' ≤ N ^ (1 - lam₁) := hrle.trans hrhi
  obtain ⟨_, _, hρG, hW', hSl', _, hWs', hM'⟩ := hS k hkS t ht ρ' hrlo hrhi'
  obtain ⟨_, _, _, hW, _, _, _, hM⟩ := hS k hkS t ht ρ hrlo' hrhi
  have hQ' : 0 ≤ Q' := Real.sSup_nonneg fun _ hw => hw.1.le
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ hw => hw.1.le
  have hrone : 1 ≤ r' := by
    change (1 : ℝ) ≤ ((ρ' * L : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega : ρ' ≠ 0) (by omega : L ≠
    0)))
  have hrRatio : r / r' = (ρ : ℝ) / ρ' := by
    simp only [r, r', Nat.cast_mul, mul_div_mul_right _ _ (by positivity : (L : ℝ) ≠ 0)]
  have hGrow : cGrowth * ((ρ : ℝ) / ρ') ^ (1 / 10 : ℝ) * Q' ≤ Q := by
    rw [← hrRatio]
    exact (hgrowth t ht r' r hrone hrle).1
  obtain ⟨hspanₛ, hgap, hmot, hsmall, hcomp⟩ := hsep ρ ρ' hρ' hj'
  obtain ⟨hSlack, hQle, hWnest, hWbridge⟩ := hcomp Q Q' hQ' hGrow
  obtain ⟨hml, hmr⟩ := project_grid_collars_inside T₀ ρ ρ' hρ hρ' i hspanₛ
  have hTρ' : 0 < (T : ℤ) * ρ' := by positivity
  have hTρ : 0 < (T : ℤ) * ρ := by positivity
  obtain ⟨hcl, hcr⟩ : c ≤ aM ∧ bM ≤ d := child_grid_collars T₀ ρ κ
  have hxl : xl ≤ lo := by dsimp only [xl, lo]; linarith only [hTρ']
  have hxr : hi ≤ xr := by dsimp only [xr, hi]; linarith only [hTρ']
  have hcx : c ≤ xl := hcl.trans hml
  have hxd : xr ≤ d := hmr.trans hcr
  have hlo : c ≤ lo := hcx.trans hxl
  have hhi : hi ≤ d := hxr.trans hxd
  have hcenter : |lineOffset t 0 (z' - z)| ≤ W + W' := by
    simpa only [W, W', r, r', Nat.cast_mul] using project_grid_offset_bound μ t L ρ ρ' hρ hρ' i h
      (by simpa only [W, r, Nat.cast_mul] using hW) (by simpa only [W', r', Nat.cast_mul] using hW')
  refine ⟨project_resampleCylinderEdges_subset μ t L ρ ρ' T D κ κ' y y' hlo hhi
    (by simpa only [W, W', r, r', Nat.cast_mul] using hcenter)
    (by simpa only [W, W', scaleW, Q, Q', r, r', Nat.cast_mul] using hWnest), ?_⟩
  obtain ⟨hc₀, hci, hid, hd₁'⟩ :=
    renew_cut_order (T₀ := T₀) hL₁ hρ i₀ i₁ i M hM hd₀ hd₁
  obtain ⟨hxl₀, _, _, hxr₁⟩ :=
    renew_cut_order (T₀ := T₀) hL₁ hρ' i₀ i₁ i M hM' hd₀ hd₁
  have hic : i₀ < c := hc₀.trans_le (by dsimp only [c, T]; linarith only [hTρ])
  have hdj : d < i₁ := (show d ≤ κ + 2 * ((T : ℤ) * ρ) by
    dsimp only [d]; linarith only [hTρ]).trans_lt hd₁'
  have heGap : ((hi - lo : ℤ) : ℝ) = 2 * ((T₀ : ℝ) + 2) * ρ' := by
    dsimp only [hi, lo, T]
    push_cast
    ring
  obtain ⟨J, a, b, a', b', p, q, left, hp, hq, hside⟩ :=
    project_failed_radius_side hL₀ hρ hσ₁ hτ hα hCreg.le (hml.trans hxl)
      (hxr.trans hmr) hTρ'.le (by rwa [heGap]) (by rwa [heGap]) (by rwa [heGap]) hReg hfail
  obtain ⟨aw, bw, w, hw⟩ :=
    project_encounter_walk_exists hL₁ (hc₀.le.trans hci) (hid.trans hd₁'.le) hEnc J
  have hCtl' := hReg'.1 J aw bw w hw
  obtain ⟨x, x', p₁, p₂, p₃, hwEq, hp₁, hp₃, hx, hx', hfa, hgb, hExt⟩ :=
    project_encounter_collar (κ := κ') (ρ := ρ') (T := T) (y := y') hL₁
      (by simpa only [xl, mul_assoc] using hxl₀.le)
      (by simpa only [xr, mul_assoc] using hxr₁.le) hTρ'.le (hfin J) hSl' w hw
      (by simpa only [Nat.cast_mul, T, Nat.cast_add, Nat.cast_ofNat] using hCtl')
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hwidthW : Creg * W ≤ (D - 1) * W :=
    mul_le_mul_of_nonneg_right (by linarith only [hDC, hCreg, hD₃]) hW₀
  have hwidthP : (D₀ + 2) * W ≤ (D - 1) * W :=
    mul_le_mul_of_nonneg_right (by linarith only [hDD₀, hD₀]) hW₀
  have hCL : (κ - 30 * (T : ℤ) * ρ) * L ≤ c * L :=
    mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith only [hTρ]) (Int.natCast_nonneg L)
  have hCR : d * L ≤ (κ + 30 * (T : ℤ) * ρ) * L :=
    mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith only [hTρ]) (Int.natCast_nonneg L)
  have hwCtl₀ : WalkControlled μ t ω ((κ - 30 * (T : ℤ) * ρ) * L)
      ((κ + 30 * (T : ℤ) * ρ) * L) z (Creg * W) (Creg * Q) w := by
    simpa only [T, Nat.cast_add, Nat.cast_ofNat, W, Q, r, Nat.cast_mul] using hReg.1 J aw bw w hw
  rw [hwEq] at hwCtl₀
  have hwCtl := project_walkControlled_mono hwCtl₀ hCL hCR hwidthW
  have hpCtl {ab bb : ℤ} (p' : (latticeGraph 1).Walk (cutSite L i₀ ab) (cutSite L i₁ bb))
      (h' : IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ (cutSite L i h) ω p') :
      WalkControlled μ t ω (c * L) (d * L) z ((D - 1) * W) (Creg * Q) p' := by
    have hh := (hReg.2.1 J ab bb p' (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ₁
      le_rfl T₀ ρ _ ω p' h')).1
    have hh' : WalkControlled μ t ω (c * L) (d * L) z ((D₀ + 2) * W) (Creg * Q) p' := by
      simpa only [c, d, T, W, Q, r, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hh
    exact project_walkControlled_mono hh' le_rfl le_rfl hwidthP
  have hbox : approachBoxEdges μ t L (T * ρ') κ' y' ⊆ S' :=
    approachBoxEdges_subset_resampleCylinderEdges μ t L ρ' T₀ hρ' D hD
      (by simpa only [Nat.cast_mul] using hW')
      (by simpa only [T, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hWs') κ' y'
  have hTest : ENNReal.ofReal (9 / 10) ≤ condOutside ν S' Test ω := by
    rw [renew_condOutside_eq_measure ν hbox (hG k t (T * ρ') κ' y').2 ω, ←
    Infra.FPP.IsIIDWeights.eq_infinitePi hP]
    exact hprob k hkG t ht (T * ρ') (hρG.trans (Nat.le_mul_of_pos_left ρ' (by omega))) κ' y'
  apply renew_half_le_condOutside_of_two_tests ν S' (hG k t (T * ρ') κ' y').1 ω hReg'.2.2.2 hTest
  intro ξ hξ
  change refill S' ω ξ ∈ A ∩ Test at hξ
  obtain ⟨⟨hcon, hlow⟩, htest⟩ := hξ
  have hr := hR k hkR t ht i₀ i₁ hi₀₁ hspan f g j' hrlo hrhi' i h ω ξ hd₀ hd₁
    hfin hEnc hReg' hcon hlow
  refine ⟨⟨hr.2.1 C₀ hC₀, htest⟩, ?_⟩
  have hVal := (hr.1 J).2
  have hdiff := neg_le_neg (abs_le.mp (hr.1 J).1).1
  rw [neg_neg, neg_sub] at hdiff
  have hcost : Creg * Q + CD * Q' + Creg * Q ≤ M₀ * Q := by
    dsimp only [M₀]
    nlinarith only [mul_le_mul_of_nonneg_left hQle hCD.le]
  have hcost₀ : Creg * Q ≤ M₀ * Q := by
    exact mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith only [hCD, hCreg]) hQ
  have htrans {ap bp : ℤ} (p' : (latticeGraph 1).Walk (cutSite L i₀ ap) (cutSite L i₁ bp))
      (h' : IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ (cutSite L i h) ω p') :=
    project_restored_middle left hL hTρ' hic hcx hxd hdj hQ' hCD.le B C₁
      (by dsimp [B]; positivity) (hfin J) hVal hdiff hReg'.2.2.1 hcon
      p₁ p₂ p₃ hp₁ hp₃ hx hx' hfa hgb hExt hwCtl p' h'.1 h'.2.1
      (by simpa only [Q, r, Nat.cast_mul] using h'.2.2.2.1) (hpCtl p' h')
      hSlack hcost hcost₀ (by simpa only [W, W', scaleW, Q, Q'] using hWbridge) hcenter
  obtain ⟨u, v, pM, hpM, hph, hpe⟩ := htrans p hp
  obtain ⟨u', v', qM, hqM, hqh, hqe⟩ := htrans q hq
  refine ⟨J, u, v, u', v', pM, qM, hpM, hqM, ?_⟩
  rcases hside with ⟨l, hl₀, hl₁, hcSide, hdist⟩ | ⟨a, b, hab₀, hab₁, hcSide, hsize, hdisj⟩
  · exact Or.inl ⟨l, hl₀, hl₁, by rwa [hph l (hcl.trans hl₀) (hl₁.trans hcr) hcSide,
      hqh l (hcl.trans hl₀) (hl₁.trans hcr) hcSide]⟩
  · refine Or.inr ⟨a, b, hab₀, hab₁, hsize, ?_⟩
    intro e hep heq hh
    have hside' : if left then layerOf L e < lo else hi ≤ layerOf L e := by
      cases left
      · exact hcSide.trans hh.1
      · exact hh.2.trans_le hcSide
    exact hdisj e (hpe e hep hside') (hqe e heq hside') hh

/-- At a failed regular radius, the sufficiently smaller regular cylinder nests inside and
resampling it witnesses the old failure together with the small approach test. -/
theorem child_of_regularRadius (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ τ α Creg D CD : ℝ) (hD₀ : 1 ≤ D₀) (hτ : 0 < τ)
    (_hτ' : τ < 1 / 4) (hα : 0 < α) (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D)
    (hDC : 10 * Creg < D) (hDD₀ : 10 * (D₀ + 2) < D) (hCD : 0 < CD) :
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j j' : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j' * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      Bstar * 2 ^ j' ≤ 2 ^ j →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j') i h ω →
      ¬ RadiusPasses μ t (k ^ 19) i₀ i₁ f g σ D₀ τ T₀ (2 ^ j) (cutSite (k ^ 19) i h) ω →
      resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h) ⊆
        resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∧
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j') (T₀ + 2) D (gridCut (2 ^ j') i)
          (gridHeight μ t (k ^ 19) (2 ^ j') i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j') C₀ (gridCut (2 ^ j') i)
            (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          G k t ((T₀ + 2) * 2 ^ j') (gridCut (2 ^ j') i) (gridHeight μ t (k ^ 19) (2 ^ j') i h) ∩
          crossingFailSet μ t (k ^ 19) i₀ i₁ f g (2 ^ j) (T₀ + 2) T₀ D σ M₀ τ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω :=
  child_of_regularRadius_core F hU P hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀
    D₀ τ α Creg D CD hD₀ hτ _hτ' hα hCreg hD hDC hDD₀ hCD

end FPPCurvature
