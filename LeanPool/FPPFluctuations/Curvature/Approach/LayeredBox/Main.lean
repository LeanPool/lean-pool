/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Cuts
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Ends
import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.ShellTail
import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Subdivision
import LeanPool.FPPFluctuations.Curvature.Stability.Box.Pieces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! The layered box crossing lower bound used in the proof of o:cylinder (pl:4117). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem layeredBox_scaleR_le {Q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ s, 1 ≤ s → 0 ≤ Q s)
    (hg : ∀ r s : ℝ, 1 ≤ r → r ≤ s → c * (s / r) ^ (1 / 10 : ℝ) * Q r ≤ Q s)
    {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) : Q r ≤ c⁻¹ * Q s := by
  have hr0 : 0 < r := by linarith
  have hp := Real.one_le_rpow ((one_le_div hr0).mpr hrs) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  calc
    c * Q r ≤ c * (s / r) ^ (1 / 10 : ℝ) * Q r :=
      mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hp hc.le) (hQ r hr)
    _ ≤ Q s := hg r s hr hrs

private theorem layeredBox_mid_walk {μ : PtNorm 1} {t h : ℝ} {L : ℕ} {ω : Config 1}
    (cut : ℕ → ℤ) (anchor : ℕ → Vertex 1) (width budget : ℝ) (K : ℕ)
    (hanchor : ∀ j, |lineOffset t h (anchor j)| ≤ width)
    (hcuts : ∀ j < K, cut j ≤ cut (j + 1))
    (hpieces : ∀ j < K, LayeredBoxPiece μ t h L (cut j) (cut (j + 1)) width budget ω
      (anchor j) (anchor (j + 1))) :
    LayeredBoxPiece μ t h L (cut 0) (cut K) width (K * budget) ω (anchor 0) (anchor K) := by
  have hprefix (j : ℕ) (hj : j ≤ K) : cut 0 ≤ cut j ∧
      LayeredBoxPiece μ t h L (cut 0) (cut j) width (j * budget) ω (anchor 0) (anchor j) := by
    induction j with
    | zero =>
      refine ⟨le_rfl, .nil, by simp [IsLayeredWalk], ?_, ?_⟩
      · simp [reducedCost, tangentLine, walkCost]
      · simpa using hanchor 0
    | succ j ih =>
      have hj' : j < K := hj
      obtain ⟨h0, hp⟩ := ih (Nat.le_of_succ_le hj)
      have hs := layeredBoxPiece_append h0 (hcuts j hj') hp (hpieces j hj')
      refine ⟨h0.trans (hcuts j hj'), ?_⟩
      simpa only [Nat.cast_succ, add_mul, one_mul] using hs
  exact (hprefix K le_rfl).2

private theorem layeredBox_radius_constant {B η C : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 8 ≤ D ∧ 2 * ((B + 3) * C) ≤ (2 * D) ^ η := by
  obtain ⟨d, hd⟩ := (tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη)) (2 * ((B + 3) * C))
  refine ⟨max 8 d, le_max_left _ _, hd _ ?_⟩
  have hD : 8 ≤ max 8 d := le_max_left _ _
  have hd' : d ≤ max 8 d := le_max_right _ _
  linarith

private theorem layeredBox_window_compare {B D η Cw Wr Wl : ℝ}
    (hB : 0 ≤ B) (hD : 0 < D) (hWN : 1 ≤ Wl) (hWr : 0 ≤ Wr)
    (hDlarge : 2 * ((B + 3) * Cw) ≤ (2 * D) ^ η)
    (hratio : Wl ≤ Cw * (2 * D) ^ (1 - η) * Wr) :
    (B + 2) * Wl + 1 / 2 ≤ D * Wr := by
  have he : (2 * D) ^ η * (2 * D) ^ (1 - η) = 2 * D := by
    rw [mul_comm, ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
  have hh : ((B + 3) * Cw) * (2 * D) ^ (1 - η) ≤ D := by
    have hh := mul_le_mul_of_nonneg_right hDlarge
      (Real.rpow_nonneg (by positivity : 0 ≤ 2 * D) (1 - η))
    rw [he] at hh
    linarith only [hh]
  have hwide : (B + 3) * Wl ≤ D * Wr := calc
    _ ≤ (B + 3) * (Cw * (2 * D) ^ (1 - η) * Wr) :=
      mul_le_mul_of_nonneg_left hratio (by linarith)
    _ = ((B + 3) * Cw * (2 * D) ^ (1 - η)) * Wr := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hWr
  linarith only [hwide, hWN]

private theorem layeredBox_probability_of_end_and_middle_pieces
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (t h : ℝ) (κ : ℤ)
    (B L₀ Cend cTrial Ctrial A N : ℝ) (M L l q : ℕ)
    (hB : 0 ≤ B) (hM0 : (0 : ℝ) < M) (hcTrial : 0 < cTrial) (hCtrial : 0 < Ctrial)
    (hL : 2 ≤ L) (hlR : (1 : ℝ) ≤ l) (hN : (l : ℝ) ≤ N)
    (hlo : l ≤ 2 * (q * L)) (hhi : q * L ≤ 3 * l)
    (hL₀ : B + 2 ≤ L₀) (hL₀trial : Ctrial * A ^ 2 ≤ L₀)
    (hWN : 1 ≤ scaleW μ l t)
    (hQpos : ∀ s : ℝ, 1 ≤ s → 0 < scaleR μ s t)
    (hQL : ∀ a b : ℝ, 1 ≤ a → a ≤ b → scaleR μ a t ≤ A * scaleR μ b t)
    (hQratio : ∀ a b : ℝ, 1 ≤ a → a ≤ b → scaleR μ b t ≤ Real.sqrt (b / a) * scaleR μ a t)
    (hEnd : ∀ (i j : ℤ), (l : ℝ) / 64 ≤ ((j - i : ℤ) : ℝ) * L →
      ((j - i : ℤ) : ℝ) * L ≤ (l : ℝ) / 2 → ∀ (pairs : Vertex 1 → Vertex 1 → Prop),
      (∀ x y, pairs x y →
        x.1 = i * L ∧ y.1 = j * L ∧ |lineOffset t h x| ≤ (B + 2) * scaleW μ l t ∧
        |lineOffset t h y| ≤ (B + 2) * scaleW μ l t) →
      ENNReal.ofReal (1 / 2) ≤ P (layeredBoxPieceEvent μ t h L i j (L₀ * scaleW μ l t)
        (Cend * scaleR μ l t) pairs))
    (hTrial : ∀ m : ℕ, 1 ≤ m → ((m * L : ℕ) : ℝ) ≤ N →
      ∀ (i y₀ y₁ : ℤ), |lineOffset t h (cutSite L i y₀)| ≤ 1 →
      |lineOffset t h (cutSite L (i + m) y₁)| ≤ 1 →
      ENNReal.ofReal cTrial ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite L i y₀)
          (cutSite L (i + m) y₁), IsLayeredWalk L i (i + m) π ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(cTrial * scaleR μ (m * L : ℕ) t) ∧
        ∀ v ∈ π.support, |lineOffset t h v| ≤ Ctrial * scaleW μ (m * L : ℕ) t}) :
    let K := 8 * M ^ 2
    let g := cTrial / (8 * M)
    let p := min cTrial (1 / 2)
    6 ≤ K → (64 + 4 * K) * L ≤ l → 2 * Cend + B + 1 ≤ (K : ℝ) * g →
    ENNReal.ofReal ((1 / 2) * (1 / 2) * p ^ K) ≤
      P (boxEvent μ t h (IsCutCrossing L) B L₀ l (κ * (L : ℤ)) (q * L)) := by
  intro K g p hK hlK hgain
  let Q : ℝ → ℝ := fun s => scaleR μ s t
  let W : ℝ → ℝ := fun s => scaleW μ s t
  have hp : 0 < p := lt_min hcTrial (by norm_num)
  let e := q / 16
  let m := q - 2 * e
  have hsub := layeredBox_subdivision_bounds (L := L) (by omega) hK
    hlK hlo hhi
  obtain ⟨hm, hqm, hEndLo, hEndHalf, hMid⟩ := hsub
  change K ≤ m at hm
  change 2 * e + m = q at hqm
  change (l : ℝ) / 64 ≤ (e * L : ℕ) at hEndLo
  change e * L ≤ l / 2 at hEndHalf
  let a := κ + (e : ℤ)
  let b := κ + (q : ℤ) - e
  let z := κ + (q : ℤ)
  let cut (j : ℕ) := a + ((j * m / K : ℕ) : ℤ)
  let anchor (j : ℕ) := layeredBoxAnchor t h L (cut j)
  let block (j : ℕ) := (j + 1) * m / K - j * m / K
  let E (j : ℕ) := layeredBoxPieceEvent μ t h L (cut j) (cut (j + 1)) (L₀ * W l)
    (-(g * Q l)) (fun x y => x = anchor j ∧ y = anchor (j + 1))
  have hcut₀ : cut 0 = a := by simp [cut]
  have hcutK : cut K = b := by
    change a + ((K * m / K : ℕ) : ℤ) = b
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < K)]
    dsimp [a, b]
    omega
  have hcutStep (j : ℕ) : cut (j + 1) = cut j + block j := by
    have hmono : j * m / K ≤ (j + 1) * m / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_succ j))
    simp only [cut, block, Nat.cast_sub hmono]
    ring
  have hCutMono (j : ℕ) (_hj : j < K) : cut j ≤ cut (j + 1) := by rw [hcutStep]; omega
  have hAnchor (j : ℕ) : |lineOffset t h (anchor j)| ≤ (B + 2) * W l :=
    (layeredBoxAnchor_offset t h L (cut j)).trans (by
      have hW : 0 ≤ W l := zero_le_one.trans hWN
      nlinarith only [hB, hWN, mul_nonneg hB hW])
  have hAnchorWide (j : ℕ) : |lineOffset t h (anchor j)| ≤ L₀ * W l :=
    (hAnchor j).trans (mul_le_mul_of_nonneg_right hL₀ (zero_le_one.trans hWN))
  have hTrialMass (j : ℕ) (hj : j < K) : ENNReal.ofReal p ≤ P (E j) := by
    let s := block j * L
    obtain ⟨hslo, hshi⟩ := hMid j hj
    change (l : ℝ) / (8 * K) ≤ (s : ℝ) at hslo
    change s ≤ l at hshi
    have hsposR : 0 < (s : ℝ) := (div_pos (by linarith) (by positivity)).trans_le hslo
    have hmj : 1 ≤ block j := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hh
      simp [s, hh] at hsposR
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from Nat.mul_pos hmj (by omega))
    have hsl : (s : ℝ) ≤ l := by exact_mod_cast hshi
    have hWcomp : W s ≤ A ^ 2 * W l := by
      have hh := hQL s l hsR hsl
      change Q s ^ 2 ≤ A ^ 2 * Q l ^ 2
      rw [← mul_pow]
      gcongr
      exact (hQpos s hsR).le
    have hgcomp : g * Q l ≤ cTrial * Q s := by
      have hsq : (l : ℝ) / s ≤ (8 * (M : ℝ)) ^ 2 := by
        apply (div_le_iff₀ hsposR).mpr
        have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * K)).mp hslo
        have hh' : (8 : ℝ) * K = (8 * (M : ℝ)) ^ 2 := by dsimp [K]; push_cast; ring
        rw [hh'] at hh
        simpa only [mul_comm] using hh
      have hsq' := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hsq'
      have hq := (hQratio s l hsR hsl).trans
        (mul_le_mul_of_nonneg_right hsq' (hQpos s hsR).le)
      have hg0 : g * (8 * (M : ℝ)) = cTrial := by dsimp [g]; field_simp
      calc
        _ ≤ g * (8 * M * Q s) := mul_le_mul_of_nonneg_left hq (by dsimp [g]; positivity)
        _ = _ := by rw [← mul_assoc, hg0]
    let y₀ := round (t * ((cut j * (L : ℤ) : ℤ) : ℝ) + h)
    let y₁ := round (t * ((cut (j + 1) * (L : ℤ) : ℤ) : ℝ) + h)
    have hy₀ : |lineOffset t h (cutSite L (cut j) y₀)| ≤ 1 :=
      (layeredBoxAnchor_offset t h L (cut j)).trans (by norm_num)
    have hy₁ : |lineOffset t h (cutSite L (cut j + block j) y₁)| ≤ 1 := by
      rw [← hcutStep]
      exact (layeredBoxAnchor_offset t h L (cut (j + 1))).trans (by norm_num)
    have hT := hTrial (block j) hmj (hsl.trans hN) (cut j) y₀ y₁ hy₀ hy₁
    rw [← hcutStep j] at hT
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hT.trans (measure_mono ?_))
    intro ω hω x y hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact layeredBoxPiece_weaken hω
      (calc
        Ctrial * W s ≤ Ctrial * (A ^ 2 * W l) := mul_le_mul_of_nonneg_left hWcomp hCtrial.le
        _ = (Ctrial * A ^ 2) * W l := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          hL₀trial (zero_le_one.trans hWN))
      (neg_le_neg hgcomp)
  let pairsLeft (x y : Vertex 1) := x.1 = κ * L ∧ |lineOffset t h x| ≤ (B + 2) * W l ∧ y = anchor 0
  let pairsRight (x y : Vertex 1) := x = anchor K ∧ y.1 = z * L ∧ |lineOffset t h y| ≤ (B + 2) * W l
  let EL := layeredBoxPieceEvent μ t h L κ a (L₀ * W l) (Cend * Q l) pairsLeft
  let ER := layeredBoxPieceEvent μ t h L b z (L₀ * W l) (Cend * Q l) pairsRight
  have hEndLen (i j : ℤ) (hj : j - i = (e : ℤ)) :
      (l : ℝ) / 64 ≤ ((j - i : ℤ) : ℝ) * L ∧ ((j - i : ℤ) : ℝ) * L ≤ (l : ℝ) / 2 := by
    rw [hj, Int.cast_natCast, ← Nat.cast_mul]
    refine ⟨hEndLo, ?_⟩
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show e * L * 2 ≤ l by omega)
  have hLL := hEndLen κ a (by dsimp [a]; omega)
  have hRR := hEndLen b z (by dsimp [b, z]; omega)
  have hEL : ENNReal.ofReal (1 / 2) ≤ P EL := hEnd κ a hLL.1 hLL.2 pairsLeft (by
    rintro x y ⟨hx, hxw, rfl⟩
    refine ⟨hx, ?_, hxw, hAnchor 0⟩
    change cut 0 * (L : ℤ) = a * L
    rw [hcut₀])
  have hER : ENNReal.ofReal (1 / 2) ≤ P ER := hEnd b z hRR.1 hRR.2 pairsRight (by
    rintro x y ⟨rfl, hy, hyw⟩
    refine ⟨?_, hy, hAnchor K, hyw⟩
    change cut K * (L : ℤ) = b * L
    rw [hcutK])
  obtain ⟨hMm, hMl, hMP⟩ := box_measure_prefix hP E (ENNReal.ofReal p) K
    (fun j _ => layeredBoxPieceEvent_measurable ..) (fun j _ => layeredBoxPieceEvent_isLowerSet ..)
    hTrialMass
  have hELm : MeasurableSet EL := layeredBoxPieceEvent_measurable ..
  have hERm : MeasurableSet ER := layeredBoxPieceEvent_measurable ..
  have hELl : IsLowerSet EL := layeredBoxPieceEvent_isLowerSet ..
  have hERl : IsLowerSet ER := layeredBoxPieceEvent_isLowerSet ..
  have hmass := (mul_le_mul' (mul_le_mul' hEL hER) hMP).trans
    ((mul_le_mul' (measure_mul_measure_le_measure_inter_of_isLowerSet hP hELl hERl hELm hERm)
      le_rfl).trans
      (measure_mul_measure_le_measure_inter_of_isLowerSet hP (hELl.inter hERl) hMl
        (hELm.inter hERm) hMm))
  rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)] at hmass
  refine hmass.trans (measure_mono ?_)
  intro ω hω x y hx hy hxw hyw
  have hzl : z * (L : ℤ) = κ * L + ((q * L : ℕ) : ℤ) := by
    dsimp [z]
    ring
  have hLeft := hω.1.1 x (anchor 0) ⟨hx, hxw, rfl⟩
  have hRight := hω.1.2 (anchor K) y ⟨rfl, hy.trans hzl.symm, hyw⟩
  have hMidWalk := layeredBox_mid_walk (μ := μ) (t := t) (h := h) (L := L) (ω := ω)
    cut anchor (L₀ * W l) (-(g * Q l)) K hAnchorWide hCutMono
    (fun j hj => (mem_iInter.mp (mem_iInter.mp hω.2 j) hj) _ _ ⟨rfl, rfl⟩)
  rw [hcut₀, hcutK] at hMidWalk
  have hκa : κ ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hbz : b ≤ z := by dsimp [b, z]; omega
  obtain ⟨π, hπ, hcπ, hwπ⟩ :=
    layeredBoxPiece_append (hκa.trans hab) hbz (layeredBoxPiece_append hκa hab hLeft hMidWalk)
    hRight
  refine ⟨π, ⟨κ, z, hx, hy.trans hzl.symm, hπ⟩, hzl ▸ layeredBox_strip_of_layered (by omega) hπ,
    hwπ, ?_⟩
  apply hcπ.trans
  have hh := mul_le_mul_of_nonneg_right hgain (hQpos l hlR).le
  nlinarith only [hh]

/-- The statement assumed as `h_scaleR_growth` in `layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_scaleW_ratio_of_useful` in
`layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev ScaleWRatioOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
          scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t

/-- The statement assumed as `h_visitControl_of_useful` in
`layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev VisitControlOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (a : ℤ) (h : ℝ) (n M : ℕ), 2 ≤ M → M ≤ n
        →
          ∀ H : ℝ, 1 ≤ H →
          P (visitControlEvent μ t h a n M H C)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * H)))

/-- The statement assumed as `h_intervalZ_tail_and_freq` in
`layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev IntervalZTailAndFreqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
          (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
            → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                  ω e = ω' e) →
                intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
              Cε ω} ≤
                ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
          ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
            ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
              ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
                P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
                3 ∧
                  δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                    (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                      ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k
                      : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                        c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
                  ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D))

/-- The statement assumed as `h_compact_and_short_of_shellZ_le` in
`layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev CompactAndShortOfShellZLeInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
          r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z :
          ℝ), 0 ≤ Z →
          shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
          c₁ uStar ε Cε lam i₀ r ω ≤
            ENNReal.ofReal Z →
          let o := cutSite ((k ^ 19)) i₀ y₀
          let Cst := CB * (1 + Z) ^ CB
          let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
          -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
          (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
            1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
              (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
                |S| ≤ Cst * scaleR μ r t) ∧
              (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
                ∀ v : ℝ, v ≤ 1 →
                  |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                  y)| ≤ v →
                  |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                  w)| ≤ v →
                  ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                    cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                    |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
          -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
          b π →
            InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
              (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
              (∀ i j : ℕ, i ≤ j → j ≤ π.length →
                |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
              (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
                  |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                    Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
          -- (l:short) lower bounds on walks between sites of the square
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
          b π →
            InSq x → InSq y →
              -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
              ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
                -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
                  reducedCost μ t (deriv (slopeCost μ) t) ω π)

/-- The statement assumed as `h_layered_trial_of_useful` in
`layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev LayeredTrialOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
          ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
            |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
            ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
                (cutSite (k ^ 19) (κ + m) y₁),
              IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
              ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t}

/-- The conclusion of `layeredBoxEvent_prob_of_useful_of_inputs`. -/
private abbrev LayeredBoxEventProbOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∀ B : ℝ, 0 ≤ B → ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ q₀ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℕ, q₀ * k ^ 19 ≤ l →
      (l : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ q' : ℕ, l ≤ 2 * (q' * k ^ 19) → q' * k ^ 19 ≤ 3 * l → ∀ (κ : ℤ) (h' : ℝ),
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' (IsCutCrossing (k ^ 19)) B L₀ l (κ * ((k ^ 19 : ℕ) : ℤ))
          (q' * k ^ 19))

private theorem layeredBoxEvent_prob_of_useful_of_inputs_core_part1 (μ : PtNorm (1 : ℕ))
    (B c D : ℝ) (hD : (8 : ℝ) ≤ D) (c₁ uStar : ℝ) (huStar : (0 : ℝ) < uStar)
    (huStarhi : uStar ≤ (1 / 4 : ℝ)) (ε₀ : ℝ) :
    let ε : ℝ := min ε₀ (1 : ℝ) / (2 : ℝ)
    ∀ (Cε : ℝ) (kTail : ℕ) (lam₀ : ℝ) (CB : ℝ) (kCompact : ℕ)
      (_hCompact : ∀ (k : ℕ), kCompact ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r : ℝ), (↑k : ℝ) ^
          (19 : ℕ) ≤ r → r ≤ (4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ) / ((2 : ℝ) * D) → ∀
          (i₀ y₀ : ℤ) (ω : Config (1 : ℕ)) (Z : ℝ), (0 : ℝ) ≤ Z → shellZ μ t ((↑y₀ : ℝ) - t *
          ((↑i₀ : ℝ) * (↑k : ℝ) ^ (19 : ℕ))) (k ^ (19 : ℕ)) ((4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^
          (101 / 100 : ℝ)) c₁ uStar ε Cε lam₀ i₀ r ω ≤ ENNReal.ofReal Z →
          have o := cutSite (k ^ (19 : ℕ)) i₀ y₀;
          have Cst := CB * ((1 : ℝ) + Z) ^ CB;
          have InSq := fun (x : Vertex (1 : ℕ)) ↦ |scaledU o r x| ≤ D ∧ |scaledY μ t o r x| ≤ D;
          (∀ (i j y w : ℤ), InSq (cutSite (k ^ (19 : ℕ)) i y) → InSq (cutSite (k ^ (19 : ℕ)) j w)
          → (1 : ℝ) / D ≤ ((↑j : ℝ) - (↑i : ℝ)) * (↑k : ℝ) ^ (19 : ℕ) / r → (∃ (S : ℝ), cutReduced
          μ t (k ^ (19 : ℕ)) ω i j y w = (↑S : EReal) ∧ |S| ≤ Cst * scaleR μ r t) ∧ ∀ (y' w' : ℤ),
          InSq (cutSite (k ^ (19 : ℕ)) i y') → InSq (cutSite (k ^ (19 : ℕ)) j w') → ∀ v ≤ (1 : ℝ),
          |scaledY μ t o r (cutSite (k ^ (19 : ℕ)) i y') - scaledY μ t o r (cutSite (k ^ (19 : ℕ))
          i y)| ≤ v → |scaledY μ t o r (cutSite (k ^ (19 : ℕ)) j w') - scaledY μ t o r (cutSite (k
          ^ (19 : ℕ)) j w)| ≤ v → ∀ (S S' : ℝ), cutReduced μ t (k ^ (19 : ℕ)) ω i j y w = (↑S :
          EReal) → cutReduced μ t (k ^ (19 : ℕ)) ω i j y' w' = (↑S' : EReal) → |S' - S| ≤ Cst * (v
          + (↑k : ℝ) ^ (19 : ℕ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ∧ (∀ (a b : ℤ) (x y : Vertex
          (1 : ℕ)) (π : (latticeGraph (1 : ℕ)).Walk x y), IsLayeredWalk (k ^ (19 : ℕ)) a b π →
          InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D * scaleR μ r t → (∀ v
          ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧ (∀ (i j : ℕ), i ≤ j → j ≤ π.length →
          |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧ ∀ (i j : ℕ), i ≤ π.length → j ≤
          π.length → ∀ v ≤ (1 : ℝ), |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
          |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤ Cst * (v + (↑k : ℝ) ^
          (19 : ℕ) / r) ^ (1 / 20 : ℝ)) ∧ ∀ (a b : ℤ) (x y : Vertex (1 : ℕ)) (π : (latticeGraph (1
          : ℕ)).Walk x y), IsLayeredWalk (k ^ (19 : ℕ)) a b π → InSq x → InSq y → -(Cst * scaleR μ
          r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧ ∀ v ≤ (1 : ℝ), |scaledU o r y -
          scaledU o r x| ≤ v → -(Cst * (v + (↑k : ℝ) ^ (19 : ℕ) / r) ^ (1 / 20 : ℝ) * scaleR μ r
          t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π) (Z : ℝ) (_hZ : (1 : ℝ) ≤ Z),
    let J : ℝ := CB * ((1 : ℝ) + Z) ^ CB
    let A : ℝ := max (1 : ℝ) c⁻¹
    let Cend : ℝ := (J + (1 : ℝ)) * A
    ∀ (cTrial : ℝ) (kTrial : ℕ) (M : ℕ)
      (_hM : max (1 : ℝ) (((2 : ℝ) * Cend + B + (1 : ℝ)) / cTrial) < (↑M : ℝ))
      (_hM1 : (1 : ℝ) ≤ (↑M : ℝ)),
    let K : ℕ := (8 : ℕ) * M ^ (2 : ℕ)
    ∀ (_hK : (6 : ℕ) ≤ K) (q₀ : ℕ)
      (_hq₀ : max ((2 : ℝ) * D) (↑((64 : ℕ) + (4 : ℕ) * K) : ℝ) < (↑q₀ : ℝ))
      (_hq₀D : (2 : ℝ) * D ≤ (↑q₀ : ℝ)) (_hq₀K : (64 : ℕ) + (4 : ℕ) * K ≤ q₀) (S : ℝ) (kMin : ℕ)
      (_hkMin : max (2 : ℝ) S < (↑kMin : ℝ)),
    let k₀ : ℕ := max (max kTail kCompact) (max kTrial kMin)
    ∀ (k : ℕ) (_hk : k₀ ≤ k) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (l : ℕ) (_hl : q₀ * k ^ (19 : ℕ) ≤ l)
      (_hN : (↑l : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)) (_q : ℕ) (h : ℝ),
    let L : ℕ := k ^ (19 : ℕ)
    let N : ℝ := (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)
    let r : ℝ := (↑l : ℝ) / ((2 : ℝ) * D)
    ∀ (_hkMin' : kMin ≤ k) (_hLk : k ≤ L) (_hL : (2 : ℕ) ≤ L) (_hLR : (1 : ℝ) ≤ (↑L : ℝ))
      (_hll : (↑L : ℝ) ≤ (↑l : ℝ)) (_hlR : (1 : ℝ) ≤ (↑l : ℝ)) (_hrL : (↑L : ℝ) ≤ r)
      (_hr0 : (0 : ℝ) < r) (_hrN : r ≤ N / ((2 : ℝ) * D)) (i : ℤ) (j : ℤ)
      (_hlen₁ : (↑l : ℝ) / (64 : ℝ) ≤ (↑(j - i) : ℝ) * (↑L : ℝ)),
    let y₀ : ℤ := round (t * (↑(i * (↑L : ℤ)) : ℝ) + h)
    let h₀ : ℝ := (↑y₀ : ℝ) - t * ((↑i : ℝ) * (↑L : ℝ))
    let Sω : Config (1 : ℕ) → ℝ≥0∞ := shellZ μ t h₀ L N c₁ uStar ε Cε lam₀ i r
    let E : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) | Sω ω ≤ ENNReal.ofReal Z}
    ∀ (_hEN : (4 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (101 / 100 : ℝ) = N),
    ∀ ω ∈ E, ∀ (y w : ℤ), |scaledU (layeredBoxAnchor t h L i) r (cutSite L i y)| ≤ D → |scaledY μ
        t (layeredBoxAnchor t h L i) r (cutSite L i y)| ≤ D → |scaledU (layeredBoxAnchor t h L i)
        r (cutSite L j w)| ≤ D → |scaledY μ t (layeredBoxAnchor t h L i) r (cutSite L j w)| ≤ D →
        ∃ (S : ℝ), cutReduced μ t L ω i j y w = (↑S : EReal) ∧ |S| ≤ J * scaleR μ r t := by
  intro ε Cε kTail lam₀ CB kCompact hCompact Z hZ J A Cend cTrial kTrial M hM hM1 K hK q₀ hq₀ hq₀D
    hq₀K S kMin hkMin k₀ k hk t ht l hl hN q h L N r hkMin' hLk hL hLR hll hlR hrL hr0 hrN i j
      hlen₁ y₀ h₀ Sω E hEN
  intro ω hω y w hUy hYy hUw hYw
  have hsep : 1 / D ≤ ((j - i : ℤ) : ℝ) * L / r := by
    apply (le_div_iff₀ hr0).mpr
    have hdd : (64 : ℝ) ≤ 2 * D * D := by nlinarith only [hD, sq_nonneg (D - 8)]
    have hh := mul_le_mul_of_nonneg_right hdd (Nat.cast_nonneg (α := ℝ) l)
    have hdl : 0 < 2 * D * D := by positivity
    have he : 1 / D * r = (l : ℝ) / (2 * D * D) := by dsimp [r]; field_simp
    rw [he]
    apply le_trans _ hlen₁
    rw [div_le_div_iff₀ hdl (by norm_num)]
    linarith only [hh]
  have hcomp := hCompact k (((le_max_right _ _).trans (le_max_left _ _)).trans hk)
    t ht r (by exact_mod_cast hrL) (by rw [hEN]; exact hrN) i y₀ ω Z (by linarith)
    (by
      change Sω ω ≤ ENNReal.ofReal Z at hω
      simpa only [Sω, h₀, L, Nat.cast_pow, hEN] using hω)
  exact (hcomp.1 i j y w ⟨hUy, hYy⟩ ⟨hUw, hYw⟩ (by
    push_cast at hsep
    simpa only [L, Nat.cast_pow] using hsep)).1

/-- The proof of `layeredBoxEvent_prob_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem layeredBoxEvent_prob_of_useful_of_inputs_core
    (h_scaleR_growth : ScaleRGrowthInput) (h_scaleW_ratio_of_useful : ScaleWRatioOfUsefulInput)
    (h_visitControl_of_useful : VisitControlOfUsefulInput)
    (h_intervalZ_tail_and_freq : IntervalZTailAndFreqInput)
    (h_compact_and_short_of_shellZ_le : CompactAndShortOfShellZLeInput)
    (h_layered_trial_of_useful : LayeredTrialOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    LayeredBoxEventProbOfUsefulOfInputsConclusion P μ := by
  unfold LayeredBoxEventProbOfUsefulOfInputsConclusion
  intro B hB
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨η, Cw, hη, _hηhi, hCw, hwratio⟩ := h_scaleW_ratio_of_useful F hU P hP μ hμ
  obtain ⟨D, hD, hDlarge⟩ := layeredBox_radius_constant (B := B) (C := Cw) hη
  have hD0 : 0 < D := by linarith
  obtain ⟨c₁, uStar, hc₁, huStar, huStarhi, hFreq⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨ε₀, hε₀, hCompact⟩ :=
    h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar huStarhi
  let ε := min ε₀ 1 / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε < 1 := by dsimp [ε]; linarith [min_le_right ε₀ (1 : ℝ)]
  have hε₂ : ε < ε₀ := by dsimp [ε]; linarith [min_le_left ε₀ (1 : ℝ)]
  obtain ⟨Cε, hCε, hTail⟩ := hFreq ε hε hε₁
  obtain ⟨Ct, ct, pt, _hCt, hct, hpt, kTail, hTail⟩ := (hTail Cε le_rfl).1
  obtain ⟨lam₀, hlam₀, hCompact⟩ := hCompact ε hε hε₂ Cε hCε
  obtain ⟨CB, hCB, kCompact, hCompact⟩ := hCompact lam₀ hlam₀ le_rfl D (by linarith)
  obtain ⟨Z, hZ, hShell⟩ := layeredBox_shell_tail P (C := Ct) hct hpt hlam₀
  let J := CB * (1 + Z) ^ CB
  let A := max 1 c⁻¹
  let Cend := (J + 1) * A
  have hA : 1 ≤ A := le_max_left _ _
  have hJ : 0 < J := by dsimp [J]; positivity
  have hCend : 0 < Cend := by dsimp [Cend]; positivity
  obtain ⟨cTrial, Ctrial, hcTrial, hCtrial, kTrial, hTrial⟩ := h_layered_trial_of_useful F hU P hP μ
    hμ
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 ((2 * Cend + B + 1) / cTrial))
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM.le
  have hM0 : (0 : ℝ) < M := by linarith
  let K := 8 * M ^ 2
  have hK : 6 ≤ K := by
    have hm : 1 ≤ M := by exact_mod_cast hM1
    have hm' : 1 ≤ M ^ 2 := one_le_pow₀ hm
    dsimp [K]
    omega
  let g := cTrial / (8 * M)
  have hgain : 2 * Cend + B + 1 ≤ (K : ℝ) * g := by
    have hh : (2 * Cend + B + 1) / cTrial ≤ (M : ℝ) := (le_max_right _ _).trans hM.le
    have hh := (div_le_iff₀ hcTrial).mp hh
    have he : (K : ℝ) * g = M * cTrial := by
      dsimp [K, g]
      push_cast
      field_simp
    linarith only [hh, he]
  obtain ⟨Cv, cv, hCv, hcv, hVisit⟩ := h_visitControl_of_useful F hU P hP μ hμ
  have htend : Tendsto (fun H : ℝ => Cv * Real.exp (-(cv * H))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hcv))
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using hh.const_mul Cv
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1
  / 4)))
  let H := max H₁ (max 1 (max (B + 2) Cend))
  have hH : 1 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hHB : B + 2 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hHC : Cend ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let L₀ := max (B + 4) (max (Cv * H) (Ctrial * A ^ 2))
  let p := min cTrial (1 / 2)
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (max (2 * D) ((64 + 4 * K : ℕ) : ℝ))
  have hq₀D : 2 * D ≤ q₀ := (le_max_left _ _).trans hq₀.le
  have hq₀K : 64 + 4 * K ≤ q₀ := by
    exact_mod_cast (le_max_right (2 * D) ((64 + 4 * K : ℕ) : ℝ)).trans hq₀.le
  obtain ⟨S, hS⟩ :=
    tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)) c⁻¹
  obtain ⟨kMin, hkMin⟩ := exists_nat_gt (max 2 S)
  let k₀ := max (max kTail kCompact) (max kTrial kMin)
  refine ⟨L₀, (1 / 2) * (1 / 2) * p ^ K, ?_, by positivity, q₀, k₀, ?_⟩
  · have := le_max_left (B + 4) (max (Cv * H) (Ctrial * A ^ 2))
    linarith
  intro k hk t ht l hl hN q hlo hhi κ h
  let L := k ^ 19
  let N := 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ)
  let r := (l : ℝ) / (2 * D)
  let Q : ℝ → ℝ := fun s => scaleR μ s t
  let W : ℝ → ℝ := fun s => scaleW μ s t
  have hQpos (s : ℝ) (hs : 1 ≤ s) : 0 < Q s :=
    (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)).trans_le (hg t ht s s hs le_rfl).2.2
  have hQL (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : Q a ≤ A * Q b :=
    (layeredBox_scaleR_le hc (fun s hs => (hQpos s hs).le) (fun r s hr hrs =>
      (hg t ht r s hr hrs).1) ha hab).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hQpos b (ha.trans hab)).le)
  have hkMin' : kMin ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hLk : k ≤ L := Nat.le_self_pow (by decide) k
  have hL : 2 ≤ L := (by exact_mod_cast (le_max_left 2 S).trans hkMin.le : 2 ≤ kMin).trans
    (hkMin'.trans hLk)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hll : (L : ℝ) ≤ l := by
    have hqpos : 1 ≤ q₀ := by omega
    exact_mod_cast (by simpa only [one_mul] using (Nat.mul_le_mul_right L hqpos).trans hl : L ≤ l)
  have hlR : (1 : ℝ) ≤ l := hLR.trans hll
  have hrL : (L : ℝ) ≤ r := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : (q₀ : ℝ) * L ≤ l := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right hq₀D (Nat.cast_nonneg (α := ℝ) L), hh]
  have hr1 : 1 ≤ r := hLR.trans hrL
  have hr0 : 0 < r := by linarith
  have hrl : r ≤ l := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 2 * D - 1 by linarith) (Nat.cast_nonneg (α := ℝ) l)]
  have hDr : D * r = (l : ℝ) / 2 := by dsimp [r]; field_simp
  have hrN : r ≤ N / (2 * D) := div_le_div_of_nonneg_right hN (by positivity)
  have hWN : 1 ≤ W l := by
    have hs : S ≤ (l : ℝ) := (le_max_right 2 S).trans (hkMin.le.trans ((by
      exact_mod_cast hkMin'.trans hLk : (kMin : ℝ) ≤ L).trans hll))
    have hh := mul_le_mul_of_nonneg_left (hS _ hs) hc.le
    rw [mul_inv_cancel₀ hc.ne'] at hh
    have hq : 1 ≤ Q l := hh.trans (hg t ht l l hlR le_rfl).2.2
    exact one_le_pow₀ hq
  have hWindow : (B + 2) * W l + 1 / 2 ≤ D * W r := by
    have hratio := hwratio t ht r l hr1 hrl
    have he : (l : ℝ) / r = 2 * D := by dsimp [r]; field_simp
    rw [he] at hratio
    exact layeredBox_window_compare hB hD0 hWN (sq_nonneg (Q r)) hDlarge hratio
  have hEbudget : (J + 1) * Q r ≤ Cend * Q l := by
    simpa only [Cend, mul_assoc] using mul_le_mul_of_nonneg_left (hQL r l hr1 hrl) (by positivity :
    0 ≤ J + 1)
  have hEnd (i j : ℤ) (hlen₁ : (l : ℝ) / 64 ≤ ((j - i : ℤ) : ℝ) * L)
      (hlen₂ : ((j - i : ℤ) : ℝ) * L ≤ (l : ℝ) / 2)
      (pairs : Vertex 1 → Vertex 1 → Prop)
      (hpair : ∀ x y, pairs x y →
        x.1 = i * L ∧ y.1 = j * L ∧ |lineOffset t h x| ≤ (B + 2) * W l ∧
          |lineOffset t h y| ≤ (B + 2) * W l) :
      ENNReal.ofReal (1 / 2) ≤ P (layeredBoxPieceEvent μ t h L i j (L₀ * W l)
        (Cend * Q l) pairs) := by
    let y₀ := round (t * ((i * (L : ℤ) : ℤ) : ℝ) + h)
    let h₀ := (y₀ : ℝ) - t * (i * (L : ℝ))
    let Sω := shellZ μ t h₀ L N c₁ uStar ε Cε lam₀ i r
    let E := {ω | Sω ω ≤ ENNReal.ofReal Z}
    have hEN : (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) = N := by
      simp only [N, Nat.cast_pow]
      norm_num
    have hTail' (a b : ℤ) (hab : a < b) (hlen : ((b : ℝ) - a) * L ≤ N)
        (s : ℝ) (hs : 0 ≤ s) :
        P {ω | ENNReal.ofReal s < intervalZ μ t h₀ L a b c₁ uStar ε Cε ω} ≤
          ENNReal.ofReal (Ct * Real.exp (-ct * s ^ pt)) := by
      have hlen' : ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
        rw [hEN]
        have hN0 : 0 ≤ N := by dsimp [N]; positivity
        have hNN : N ≤ 2 * N := by linarith only [hN0]
        simpa only [L, Nat.cast_pow] using hlen.trans hNN
      exact (hTail k (((le_max_left _ _).trans (le_max_left _ _)).trans hk) t ht a b hab hlen'
      h₀).2.2 s hs
    have hE : P Eᶜ ≤ ENNReal.ofReal (1 / 4) := by
      simpa only [E, Set.compl_ofPred, not_le] using
        hShell μ t h₀ L N c₁ uStar ε Cε i r (by omega) (hll.trans hN) hr0 hTail'
    have hControl := hVisit t ht (i * L) h l 2 (by decide) (by
      exact_mod_cast (show 2 ≤ l by exact hL.trans (by exact_mod_cast hll))) H hH
    have hsmall : Cv * Real.exp (-(cv * H)) ≤ 1 / 4 := (hH₁ H (le_max_left _ _)).le
    have hij : i ≤ j := by
      by_contra! hh
      have hj : ((j - i : ℤ) : ℝ) < 0 := by exact_mod_cast (sub_neg.mpr hh)
      have := mul_neg_of_neg_of_pos hj (lt_of_lt_of_le zero_lt_one hLR)
      linarith only [this, hlen₁, hlR]
    have hBudget : (J + 1) * Q r ≤ H * Q l :=
      hEbudget.trans (mul_le_mul_of_nonneg_right hHC (hQpos l hlR).le)
    have hConf : Cv * H * W l ≤ L₀ * W l :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by
        dsimp [W]
        positivity)
    apply le_trans (layeredBox_end_mass (P := P) (h := h) (μ := μ) (t := t) (l := l)
      (C := Cv) (H := H) (CB := J) (W := (B + 2) * W l)
      (by omega) hr0 (hQpos r hr1) hD0 hij (by linarith only [hlen₂, hlR])
      (by rwa [hDr]) hWindow hBudget
      (mul_le_mul_of_nonneg_right hHB (by dsimp [W]; positivity))
      hConf E hE (hControl.trans (ENNReal.ofReal_le_ofReal hsmall)) ?_ pairs hpair)
    · apply measure_mono
      intro ω hw x y hxy
      exact layeredBoxPiece_weaken (hw x y hxy) le_rfl hEbudget
    · exact layeredBoxEvent_prob_of_useful_of_inputs_core_part1 μ B c D hD c₁ uStar huStar
        huStarhi ε₀ Cε kTail lam₀ CB kCompact hCompact Z hZ cTrial kTrial M hM hM1 hK q₀ hq₀ hq₀D
        hq₀K S kMin hkMin k hk t ht l hl hN q h hkMin' hLk hL hLR hll hlR hrL hr0 hrN i j hlen₁
        hEN
  have hL₀left : B + 2 ≤ L₀ := by
    have hh := le_max_left (B + 4) (max (Cv * H) (Ctrial * A ^ 2))
    linarith only [hh]
  have hL₀trial : Ctrial * A ^ 2 ≤ L₀ := (le_max_right ..).trans (le_max_right ..)
  exact layeredBox_probability_of_end_and_middle_pieces F P hP μ t h κ
    B L₀ Cend cTrial Ctrial A N M L l q hB hM0 hcTrial hCtrial hL hlR hN hlo hhi
    hL₀left hL₀trial hWN hQpos hQL (fun a b ha hab => (hg t ht a b ha hab).2.1)
    hEnd (fun m hm hmN i y₀ y₁ hy₀ hy₁ =>
      hTrial k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
        t ht m hm hmN i h y₀ y₁ hy₀ hy₁)
    hK ((Nat.mul_le_mul_right L hq₀K).trans hl) hgain

/-- Layered a:box between cuts, conditional on the published inputs for the end
connections, middle trials, and comparisons of scales. -/
theorem layeredBoxEvent_prob_of_useful_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_scaleW_ratio_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η C : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l s : ℝ, 1 ≤ l → l ≤ s →
          scaleW μ s t ≤ C * (s / l) ^ (1 - η) * scaleW μ l t)
    (h_visitControl_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (a : ℤ) (h : ℝ) (n M : ℕ), 2 ≤ M → M ≤ n
        →
          ∀ H : ℝ, 1 ≤ H →
          P (visitControlEvent μ t h a n M H C)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * H))))
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
          (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
            → ∀ h : ℝ,
              Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
              (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
                  ω e = ω' e) →
                intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
                  intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
              ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε
              Cε ω} ≤
                ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
          ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
            ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
              ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
                P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^
                3 ∧
                  δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                    (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                      ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k
                      : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                        c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
                  ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
          r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z :
          ℝ), 0 ≤ Z →
          shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))
          c₁ uStar ε Cε lam i₀ r ω ≤
            ENNReal.ofReal Z →
          let o := cutSite ((k ^ 19)) i₀ y₀
          let Cst := CB * (1 + Z) ^ CB
          let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
          -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
          (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
            1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
              (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
                |S| ≤ Cst * scaleR μ r t) ∧
              (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
                ∀ v : ℝ, v ≤ 1 →
                  |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                  y)| ≤ v →
                  |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                  w)| ≤ v →
                  ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                    cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                    |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
          -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
          b π →
            InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
              (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
              (∀ i j : ℕ, i ≤ j → j ≤ π.length →
                |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
              (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
                |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
                  |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                    Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
          -- (l:short) lower bounds on walks between sites of the square
          (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a
          b π →
            InSq x → InSq y →
              -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
              ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
                -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
                  reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_layered_trial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
          ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
          ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
            |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
            ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
                (cutSite (k ^ 19) (κ + m) y₁),
              IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
              ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ B : ℝ, 0 ≤ B → ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ q₀ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℕ, q₀ * k ^ 19 ≤ l →
      (l : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ q' : ℕ, l ≤ 2 * (q' * k ^ 19) → q' * k ^ 19 ≤ 3 * l → ∀ (κ : ℤ) (h' : ℝ),
      ENNReal.ofReal pstar ≤
        P (boxEvent μ t h' (IsCutCrossing (k ^ 19)) B L₀ l (κ * ((k ^ 19 : ℕ) : ℤ))
          (q' * k ^ 19)) :=
  layeredBoxEvent_prob_of_useful_of_inputs_core h_scaleR_growth h_scaleW_ratio_of_useful
    h_visitControl_of_useful h_intervalZ_tail_and_freq h_compact_and_short_of_shellZ_le
    h_layered_trial_of_useful F hU P hP μ hμ

end FPPCurvature
