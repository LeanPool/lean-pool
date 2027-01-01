/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApLarge.Cuts
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import LeanPool.FPPFluctuations.Lattice.Tails.Connect
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.Lattice.SumTail
import LeanPool.FPPFluctuations.Lattice.ScCell.Chain
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-!
# Disjoint-witness estimates for aperture stopping pieces

For a fixed list of cells, the rounded lower shortfalls have joint
exponential tails by the disjoint path inequality.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

/-- A witness shortfall divided by its physical normalization. -/
@[expose] noncomputable def apertureBlockWitnessLoss (U ε : ℝ) (ω : Config 1)
    (w : Finset (Edge 1) × ℝ) : ℝ :=
  max 0 ((w.2 - ∑ e ∈ w.1, (ω e : ℝ)) / U - ε)

/-- Edge-disjoint paths between the successive pairs of cells. -/
@[expose] def ApertureBlockCertificate {m : ℕ} (X Y : Fin m → Set (Vertex 1))
    (B : Fin m → Vertex 1 → Vertex 1 → ℝ) (w : Fin m → Finset (Edge 1) × ℝ) : Prop :=
  Pairwise (fun i j => Disjoint (w i).1 (w j).1) ∧
    ∀ i, w i ∈ apertureCheapWitness (X i) (Y i) (B i)
/-- Extract simultaneous strict threshold tests from a family of disjoint witnesses. -/
theorem apertureBlock_joint_thresholds {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {m : ℕ}
    (X Y : Fin m → Set (Vertex 1)) (B : Fin m → Vertex 1 → Vertex 1 → ℝ)
    (U ε D : ℝ) (hU : 0 < U) (G : ℝ → ℝ) (hG₀ : ∀ u, 0 ≤ G u)
    (hG : ∀ i u, 0 < u →
      P {ω | ∃ x ∈ X i, ∃ y ∈ Y i,
        (passageTime ω x y : ℝ) < B i x y - U * (u + ε)} ≤ ENNReal.ofReal (G u)) :
    ∃ Z : Fin m → Config 1 → ℝ, (∀ i ω, 0 ≤ Z i ω) ∧
      {ω | ∃ w, ApertureBlockCertificate X Y B w ∧ D < ∑ i, apertureBlockWitnessLoss U ε ω (w i)} ⊆
        {ω | D < ∑ i, Z i ω} ∧
      ∀ u : Fin m → ℝ,
        P {ω | ∀ i, 0 < u i → u i < Z i ω} ≤
          ENNReal.ofReal (∏ i, if 0 < u i then G (u i) else 1) := by
  classical
  let A (ω : Config 1) := ∃ w, ApertureBlockCertificate X Y B w ∧ D < ∑ i, apertureBlockWitnessLoss
    U ε ω (w i)
  let Z (i : Fin m) (ω : Config 1) := if h : A ω then apertureBlockWitnessLoss U ε ω (h.choose
    i) else 0
  refine ⟨Z, fun i ω => ?_, ?_, fun u => ?_⟩
  · unfold Z
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro ω hω
    change A ω at hω
    change D < ∑ i, Z i ω
    simpa only [Z, dite_eq_left hω] using hω.choose_spec.2
  · by_cases hu : ∃ i, 0 < u i
    · let B' (i : Fin m) (x y : Vertex 1) := B i x y - U * (u i + ε)
      refine (measure_mono (t := {ω | ∃ w : Fin m → Finset (Edge 1) × ℝ,
        Pairwise (fun i j => Disjoint (w i).1 (w j).1) ∧ ∀ i, 0 < u i →
          w i ∈ apertureCheapWitness (X i) (Y i) (B' i) ∧
          ∑ e ∈ (w i).1, (ω e : ℝ) < (w i).2}) ?_).trans ?_
      · intro ω hω
        have hω' : A ω := by
          obtain ⟨i, hi⟩ := hu
          by_contra hn
          simpa only [Z, dite_eq_right hn, not_lt.mpr hi.le] using hω i hi
        let w := hω'.choose
        use fun i => ((w i).1, (w i).2 - U * (u i + ε))
        refine ⟨hω'.choose_spec.1.1, fun i hi => ⟨?_, ?_⟩⟩
        · obtain ⟨x, hx, y, hy, p, hp, he, hb⟩ := hω'.choose_spec.1.2 i
          exact ⟨x, hx, y, hy, p, hp, he, congrArg (· - U * (u i + ε)) hb⟩
        · have hz := hω i hi
          simp only [Z, dite_eq_left hω', apertureBlockWitnessLoss, lt_max_iff, not_lt.mpr hi.le,
            false_or] at hz
          have hp := (lt_div_iff₀ hU).mp (lt_sub_iff_add_lt.mp hz)
          change ∑ e ∈ (w i).1, (ω e : ℝ) < (w i).2 - U * (u i + ε)
          change (u i + ε) * U < (w i).2 - ∑ e ∈ (w i).1, (ω e : ℝ) at hp
          linarith only [hp]
      · refine (measure_aperture_disjoint_pieces_le hP (fun i => 0 < u i) X Y B').trans ?_
        rw [ENNReal.ofReal_prod_of_nonneg]
        · apply Finset.prod_le_prod
          intro i _
          by_cases hi : 0 < u i
          · simpa only [hi, ite_true] using hG i (u i) hi
          · simp only [hi, ite_false, ENNReal.ofReal_one, le_refl]
        · intro i _
          split
          · exact hG₀ _
          · exact zero_le_one
    · have hnone (i) : ¬ 0 < u i := fun hi => hu ⟨i, hi⟩
      simp only [hnone, false_implies, implies_true, Set.ofPred_true, ite_false,
        Finset.prod_const_one,
        ENNReal.ofReal_one, measure_univ, le_refl]


/-- For any fixed list, a sum of shortfalls of disjoint witnesses has an exponential tail. -/
theorem exists_measure_apertureBlockWitnessLoss_sum_gt_le :
    ∃ C₁ C₂ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (m : ℕ) (X Y : Fin m → Set (Vertex 1)) (B : Fin m → Vertex 1 → Vertex 1 → ℝ)
        (a K : ℝ), 0 < a → 1 ≤ K →
        (∀ i v, 1 ≤ v →
          P {ω | ∃ x ∈ X i, ∃ y ∈ Y i, (passageTime ω x y : ℝ) < B i x y - a * v} ≤
            ENNReal.ofReal (K * Real.exp (-v))) →
        ∀ b : ℝ,
          P {ω | ∃ w, ApertureBlockCertificate X Y B w ∧
            b < ∑ i, apertureBlockWitnessLoss 1 0 ω (w i)} ≤
            ENNReal.ofReal (C₁ * (C₂ * K) ^ m * Real.exp (-(c * b / a))) := by
  obtain ⟨C₁, C₂, c, hC₁, hC₂, hc, hsum⟩ := exists_measure_sum_gt_le
  refine ⟨C₁, C₂, c, hC₁, hC₂, hc, ?_⟩
  intro F _ P _ hP m X Y B a K ha hK htail b
  let G (u : ℝ) : ℝ := if 1 ≤ u / a then K * Real.exp (-(u / a)) else 1
  have hsmall (i : Fin m) (u : ℝ) (_hu : 0 < u) :
      P {ω | ∃ x ∈ X i, ∃ y ∈ Y i, (passageTime ω x y : ℝ) < B i x y - 1 * (u + 0)} ≤
        ENNReal.ofReal (G u) := by
    by_cases h : 1 ≤ u / a
    · rw [show G u = K * Real.exp (-(u / a)) by simp only [G, ite_eq_left h]]
      simpa only [add_zero, one_mul, mul_div_cancel₀ _ ha.ne'] using htail i (u / a) h
    · rw [show G u = 1 by simp only [G, ite_eq_right h], ENNReal.ofReal_one]
      exact prob_le_one
  obtain ⟨Z, hZ, hcover, hjoint⟩ :=
    apertureBlock_joint_thresholds hP X Y B 1 0 b zero_lt_one G
      (fun u => by dsimp [G]; split <;> positivity) hsmall
  refine (measure_mono hcover).trans (hsum P m Z a K ha hK hZ ?_ b)
  intro k
  refine (measure_mono (t := {ω | ∀ i, 0 < a * (k i : ℝ) → a * (k i : ℝ) < Z i ω}) ?_).trans
    ((hjoint (fun i => a * k i)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω i hi
    have hh := pos_of_mul_pos_right hi ha.le
    exact hω i (by exact_mod_cast hh)
  · have he (i : Fin m) : a * (k i : ℝ) / a = k i := mul_div_cancel_left₀ _ ha.ne'
    calc
      _ ≤ ∏ i, K * Real.exp (-(k i : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          split
          · dsimp [G]
            split <;> positivity
          · exact zero_le_one
        · intro i _
          by_cases hi : k i = 0
          · simpa only [hi, Nat.cast_zero, mul_zero, lt_self_iff_false, ite_false, neg_zero,
              Real.exp_zero, mul_one] using hK
          · have hi₀ : (0 : ℝ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hi
            have hi₁ : (1 : ℝ) ≤ k i := by exact_mod_cast Nat.pos_of_ne_zero hi
            simp only [ite_eq_left (mul_pos ha hi₀), G, he i, ite_eq_left hi₁, le_refl]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_neg_distrib]

/-- With the walk length as the cap, the first-hit construction reaches the last vertex. -/
theorem exists_aperture_cuts_to_end (μ : PtNorm 1) (c : ApertureChart) (S R : ℝ)
    (hS : 0 < S) (hR : 0 < R) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) :
    ∃ m : ℕ, ∃ cut : Fin (m + 1) → ℕ, StrictMono cut ∧ cut 0 = 0 ∧
      cut (Fin.last m) = γ.length ∧
      ∀ i : Fin m,
        let a := cut i.castSucc
        let b := cut i.succ
        let dz := fun k => c.coords μ (γ.getVert k) - c.coords μ (γ.getVert a)
        (b = γ.length ∨ S ≤ |(dz b).1| ∨ R ≤ |(dz b).2|) ∧
        |(dz b).1| ≤ S + 1 / c.length ∧
        |(dz b).2| ≤ R + max 1 |c.slope| / c.width μ := by
  obtain ⟨m, _, cut, hc, hzero, hle, hstop, hstep⟩ :=
    exists_aperture_cuts μ c S R hS hR γ.length γ
  have hlast : cut (Fin.last m) = γ.length := by
    rcases hstop with hm | hlast
    · have hindex (i : ℕ) (hi : i < m + 1) : i ≤ cut ⟨i, hi⟩ := by
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have hi' : i < m + 1 := by omega
          have hx := hc (show (⟨i, hi'⟩ : Fin (m + 1)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self _)
          exact Nat.succ_le_of_lt ((ih hi').trans_lt hx)
      exact le_antisymm hle (hm ▸ hindex m (Nat.lt_succ_self _))
    · exact hlast
  exact ⟨m, cut, hc, hzero, hlast, fun i => (hstep i).2⟩

/-- The block chart with longitudinal scale s and cost scale s to the power 1/3. -/
@[expose] noncomputable def apertureBlockChart (s t : ℝ) (hs : 0 < s) : ApertureChart :=
  ⟨s, hs, s ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hs _, t⟩

/-- Uniform width bounds for the real-scale chart near the center slope. -/
theorem exists_apertureBlockChart_width_bounds (μ : PtNorm 1) (t₀ d r : ℝ)
    (hd : 0 < d) (hr : 0 < r)
    (hcurv : ∀ t u : ℝ, 5 * |t - t₀| ≤ u → u ≤ r → d * u ^ 2 ≤ secondDiff μ t u) :
    ∃ B s₀ : ℝ, 0 < B ∧ 1 ≤ s₀ ∧ ∀ (s t : ℝ) (hs : 0 < s), s₀ ≤ s →
      |t - t₀| ≤ s ^ (-(1 : ℝ) / 3) →
        let c := apertureBlockChart s t hs
        c.Q ≤ μ.val (pt2 0 1) * c.width μ ∧ c.width μ ≤ B * s ^ ((2 : ℝ) / 3) := by
  let B := max 5 (1 + 1 / Real.sqrt d)
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 5).trans_le (le_max_left _ _)
  have hdB : 1 < d * B ^ 2 := by
    have hD := Real.sqrt_pos.2 hd
    have h₁ : 1 / Real.sqrt d < B := by
      have hh := le_max_right (5 : ℝ) (1 + 1 / Real.sqrt d)
      change 1 + 1 / Real.sqrt d ≤ B at hh
      linarith only [hh]
    have h₂ : (1 / Real.sqrt d) ^ 2 < B ^ 2 := pow_lt_pow_left₀ h₁ (by positivity) (by decide)
    have h₃ := mul_lt_mul_of_pos_left h₂ hd
    rw [div_pow, one_pow, Real.sq_sqrt hd.le, mul_one_div, div_self hd.ne'] at h₃
    exact h₃
  have he : ∀ᶠ s in atTop, B * s ^ (-(1 : ℝ) / 3) < r := by
    have ht := tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 3 by norm_num)
    have hh := (tendsto_const_nhds (x := B)).mul ht
    rw [mul_zero] at hh
    simpa only [neg_div] using hh.eventually (gt_mem_nhds hr)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 he
  refine ⟨B, max 1 s₁, hB, le_max_left _ _, ?_⟩
  intro s t hs hs₀ ht
  dsimp only
  let c := apertureBlockChart s t hs
  let u := B * s ^ (-(1 : ℝ) / 3)
  have hu : 0 < u := by dsimp [u]; positivity
  have hQ : c.Q / c.length = s ^ (-(2 : ℝ) / 3) := by
    change s ^ ((1 : ℝ) / 3) / s = _
    nth_rw 2 [← Real.rpow_one s]
    rw [← Real.rpow_sub hs]
    norm_num
  have hroot := (symWidth_spec μ t (div_pos c.Q_pos c.length_pos)).2
  have hL := secondDiff_le_mul_abs μ t (c.widthSlope μ)
  have hpos : 0 < c.widthSlope μ := (symWidth_spec μ t (div_pos c.Q_pos c.length_pos)).1
  change secondDiff μ t (c.widthSlope μ) = c.Q / c.length at hroot
  rw [hroot, abs_of_pos hpos] at hL
  have hwidth : c.widthSlope μ ≤ u := by
    have ht' : 5 * |t - t₀| ≤ u :=
      (mul_le_mul_of_nonneg_left ht (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hu' := (hs₁ s ((le_max_right 1 s₁).trans hs₀)).le
    have h := hcurv t u ht' hu'
    have hsq : d * u ^ 2 = (d * B ^ 2) * s ^ (-(2 : ℝ) / 3) := by
      dsimp [u]
      rw [mul_pow, show (s ^ (-(1 : ℝ) / 3)) ^ (2 : ℕ) =
          s ^ (-(2 : ℝ) / 3) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
        norm_num, mul_assoc]
    rw [hsq] at h
    by_contra! hlt
    have hh := secondDiff_monotoneOn μ t hu.le hpos.le hlt.le
    rw [hroot, hQ] at hh
    have hlarge := mul_lt_mul_of_pos_right hdB (Real.rpow_pos_of_pos hs (-(2 : ℝ) / 3))
    exact (not_lt_of_ge (h.trans hh)) (by simpa only [one_mul] using hlarge)
  change c.Q ≤ μ.val (pt2 0 1) * c.width μ ∧ c.width μ ≤ B * s ^ ((2 : ℝ) / 3)
  constructor
  · have hh := (div_le_iff₀ c.length_pos).1 hL
    simpa only [ApertureChart.width, mul_assoc, mul_comm (c.widthSlope μ) c.length] using hh
  · unfold ApertureChart.width
    refine (mul_le_mul_of_nonneg_left hwidth c.length_pos.le).trans_eq ?_
    change s * (B * s ^ (-(1 : ℝ) / 3)) = _
    rw [mul_left_comm s]
    congr 1
    calc
      _ = s ^ (1 : ℝ) * s ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]; norm_num

private def apBlockEdgeFits (n t w θ δ : ℝ) (d : Vertex 1) (y : ℝ) : Prop :=
  n * δ / 4 ≤ (d.1 : ℝ) ∧ (d.1 : ℝ) ≤ 2 * n * δ ∧
    |y| ≤ θ * δ ∧ |(d.2 0 : ℝ) - t * d.1 - w * y| ≤ 3 ∧ |(d.2 0 : ℝ)| ≤ 3 * d.1

-- The finite dyadic cover uses the grid and terminal offsets of the scale-cell proof.
private theorem apBlock_connector_cover {P : Measure (Config 1)}
    {n w v t a θ U : ℝ} (cost : Config 1 → Vertex 1 → Vertex 1 → ℝ)
    (hself : ∀ ω, cost ω 0 0 ≤ 0)
    (htriangle : ∀ ω p q r, cost ω p r ≤ cost ω p q + cost ω q r)
    (budget : ℕ → ℝ)
    (hn : 0 < n) (hw : 0 < w) (hwn : w ≤ n) (ht : |t| ≤ 2)
    (ha : 0 < a) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 8) (haN : 32 ≤ n * a)
    (hbudget : ∀ J : ℕ, (∑ j ∈ Finset.range (J + 1), budget j) ≤ U)
    (htrial : ∀ (j : ℕ) (p q : Vertex 1) (y : ℝ), 32 ≤ n * scCellScale a j →
      apBlockEdgeFits n t w θ (scCellScale a j) (q - p) y →
      P {ω | budget j < cost ω p q} ≤
        ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1))))) :
    P {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
        U < cost ω 0 q} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  classical
  obtain ⟨J, hJ, hJ', hdepth⟩ := scCell_stop haN
  let Z (j : ℕ) (p : Fin j → ScCellBranch) := scCellRound n t w (scCellNode a θ j p)
  let src (j : ℕ) (i : ScCellTrial j) := Z j (Fin.init i.1)
  let dst (j : ℕ) (i : ScCellTrial j) :=
    if j < J then Z (j + 1) i.1 else src j i + scCellOffset i.2
  let Y (j : ℕ) (i : ScCellTrial j) :=
    if j < J then (scCellNode a θ (j + 1) i.1).2 - (scCellNode a θ j (Fin.init i.1)).2
    else scCoordY t w (dst j i) - (scCellNode a θ j (Fin.init i.1)).2
  let B (j : ℕ) (i : ScCellTrial j) : Set (Config 1) :=
    if j ≤ J ∧ apBlockEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)
    then {ω | budget j < cost ω (src j i) (dst j i)}
    else ∅
  have hB (j : ℕ) (i : ScCellTrial j) :
      P (B j i) ≤ ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1)))) := by
    unfold B
    split
    · rename_i h
      exact htrial j (src j i) (dst j i) (Y j i) (hdepth j h.1) h.2
    · rw [measure_empty]
      exact bot_le
  have hsub : {ω | ∃ q : Vertex 1, |scCoordR n q - a| ≤ θ * a ∧ |scCoordY t w q| ≤ θ * a ∧
      U < cost ω 0 q} ⊆
        ⋃ j, ⋃ i, B j i := by
    rintro ω ⟨q, hq₁, hq₂, hbad⟩
    by_contra hout
    have hgood (j : ℕ) (i : ScCellTrial j) (hj : j ≤ J)
        (hi : apBlockEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i)) :
        cost ω (src j i) (dst j i) ≤ budget j := by
      apply le_of_not_gt
      intro h
      apply hout
      have htest : j ≤ J ∧ apBlockEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) :=
        ⟨hj, hi⟩
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, by
        simpa only [B, ite_eq_left htest, mem_ofPred_eq] using h⟩⟩
    have hchain (j : ℕ) (hj : j ≤ J) (p : Fin j → ScCellBranch) :
        cost ω 0 (Z j p) ≤ ∑ l ∈ Finset.range j, budget l := by
      induction j with
      | zero =>
        rw [show Z 0 p = 0 from scCell_round_node_zero n t w a θ p]
        simpa only [Finset.range_zero, Finset.sum_empty] using hself ω
      | succ j ih =>
        let e : ScCellOffset := (0, 0)
        let i : ScCellTrial j := (p, e)
        have hj' : j < J := by omega
        have hfit : apBlockEdgeFits n t w θ (scCellScale a j) (dst j i - src j i) (Y j i) := by
          simpa only [dst, Y, ite_eq_left hj', src, i, Z, apBlockEdgeFits] using
            scCell_rounded_edge hn ht hw hwn ha hθ hθ₁ j (hdepth j hj'.le) p
        have he := hgood j i hj'.le hfit
        simp only [dst, ite_eq_left hj', src, i] at he
        rw [Finset.sum_range_succ]
        exact (htriangle ω 0 (Z j (Fin.init p)) (Z (j + 1) p)).trans
          (add_le_add (ih hj'.le (Fin.init p)) he)
    have hq₁' : |(scCoordR n q, scCoordY t w q).1 - (a, (0 : ℝ)).1| ≤ 2 * θ * a / 2 := by
      dsimp only
      linarith only [hq₁]
    have hq₂' : |(scCoordR n q, scCoordY t w q).2 - (a, (0 : ℝ)).2| ≤ 2 * θ * a / 2 := by
      dsimp only
      rw [sub_zero]
      linarith only [hq₂]
    obtain ⟨p, hp₁, hp₂⟩ := scCellCenter_cover ha (show 0 ≤ 2 * θ by positivity)
      (a, 0) (scCoordR n q, scCoordY t w q) hq₁' hq₂' J
    have hp₁' : |scCoordR n q - (scCellCenter a (2 * θ) (a, 0) J p).1| ≤ θ * scCellScale a J := by
      linarith only [hp₁]
    have hp₂' : |scCoordY t w q - (scCellCenter a (2 * θ) (a, 0) J p).2| ≤ θ * scCellScale a J := by
      linarith only [hp₂]
    obtain ⟨hs, hs', hy, hr, hk, hl₁, hl₂⟩ :=
      scCell_terminal_edge hn ht hw hwn ha hθ₁ J hJ hJ' p q hp₁' hp₂'
    obtain ⟨e, he⟩ := scCell_offset_exists (q - Z J p) hl₁ hl₂
    let i : ScCellTrial J := (Fin.snoc p (false, false), e)
    have hsrc : src J i = Z J p := by simp only [src, i, Fin.init_snoc]
    have hdst : dst J i = q := by
      simp only [dst, lt_irrefl, ite_false, hsrc, i, he]
      abel
    have hfit : apBlockEdgeFits n t w θ (scCellScale a J) (dst J i - src J i) (Y J i) := by
      simpa only [Y, lt_irrefl, ite_false, hdst, hsrc, i, Fin.init_snoc, apBlockEdgeFits] using
        And.intro hs (And.intro hs' (And.intro hy (And.intro hr hk)))
    have hh := hgood J i le_rfl hfit
    rw [hsrc, hdst] at hh
    have hl := (htriangle ω 0 (Z J p) q).trans
      (add_le_add (hchain J le_rfl p) hh)
    rw [← Finset.sum_range_succ] at hl
    exact hbad.not_ge (hl.trans (hbudget J))
  exact (measure_mono hsub).trans (scCell_measure_trials P B v hB)

private theorem apBlock_shape_small (c : ApertureChart) (μ : PtNorm 1) {b R Y : ℝ}
    (hb : |b - c.secant μ| * c.width μ ≤ c.Q) (hR : 0 < R) (hY : |Y| ≤ R) :
    c.shape μ b (R, Y) ≤ 2 * |Y| := by
  have hsmall := (apertureChart_shape_bounds μ c).2.2.2.1 (Y / R)
    (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hY)
  have he : c.shape μ (c.secant μ) (R, Y) =
      R * c.shape μ (c.secant μ) (1, Y / R) := by
    unfold ApertureChart.shape
    simp only [mul_one]
    rw [show pt2 (c.length * R) (c.slope * c.length * R + c.width μ * Y) =
        R • pt2 c.length (c.slope * c.length + c.width μ * (Y / R)) by
      rw [apGeom_pt2_smul]
      congr 1 <;> field_simp]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hR]
    field_simp
  have hsec : c.shape μ (c.secant μ) (R, Y) ≤ |Y| := by
    rw [he]
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall) hR.le
    rwa [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne'] at h
  have hb' : (c.secant μ - b) * c.width μ * Y ≤ c.Q * |Y| := calc
    _ ≤ |(c.secant μ - b) * c.width μ * Y| := le_abs_self _
    _ = |b - c.secant μ| * c.width μ * |Y| := by
      rw [abs_mul, abs_mul, abs_sub_comm, abs_of_pos (c.width_pos μ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have he' : c.shape μ b (R, Y) = c.shape μ (c.secant μ) (R, Y) +
      ((c.secant μ - b) * c.width μ * Y) / c.Q := by
    unfold ApertureChart.shape
    rw [← add_div]
    congr 1
    ring
  rw [he']
  linarith only [hsec, (div_le_iff₀ c.Q_pos).2 (by simpa only [mul_comm c.Q] using hb')]

private theorem apBlock_b_bound (c : ApertureChart) (μ : PtNorm 1) {b : ℝ}
    (hb : |b - c.secant μ| * c.width μ ≤ c.Q) :
    |b| ≤ 2 * μ.val (pt2 0 1) := by
  let u := c.widthSlope μ
  have hu : 0 < u := (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).1
  have he : secondDiff μ c.slope u = c.Q / c.length :=
    (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).2
  have hq : c.Q ≤ μ.val (pt2 0 1) * c.width μ := by
    have hh := secondDiff_le_mul_abs μ c.slope u
    rw [he, abs_of_pos hu, div_le_iff₀ c.length_pos] at hh
    change c.Q ≤ μ.val (pt2 0 1) * (c.length * u)
    linarith only [hh]
  have hp : |c.secant μ| ≤ μ.val (pt2 0 1) := by
    have hh := abs_slopeCost_sub_le μ (c.slope + u) (c.slope - u)
    change |(slopeCost μ (c.slope + u) - slopeCost μ (c.slope - u)) / (2 * u)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * u), div_le_iff₀ (by positivity : 0 < 2 * u)]
    rwa [show c.slope + u - (c.slope - u) = 2 * u by ring,
      abs_of_pos (by positivity : 0 < 2 * u)] at hh
  have hb' := le_of_mul_le_mul_right (hb.trans hq) (c.width_pos μ)
  have ht := abs_sub_le b (c.secant μ) 0
  simp only [sub_zero] at ht
  linarith only [ht, hp, hb']

private theorem apBlock_edge_residual (μ : PtNorm 1) (c : ApertureChart)
    (b θ l Y : ℝ) (d : Vertex 1)
    (hb : |b - c.secant μ| * c.width μ ≤ c.Q) (hθ : θ ≤ 1 / 8)
    (hl : 32 ≤ c.length * l)
    (hfit : apBlockEdgeFits c.length c.slope (c.width μ) θ l d Y) :
    let N := (d.1 : ℝ)
    let j := (d.2 0 : ℝ)
    N * slopeCost μ (j / N) - scLinear μ c.slope b d ≤
      2 * θ * l * c.Q + 9 * μ.val (pt2 0 1) := by
  dsimp only
  let N := (d.1 : ℝ)
  let j := (d.2 0 : ℝ)
  let R := N / c.length
  let E := j - c.slope * N - c.width μ * Y
  let t := c.slope + c.width μ * Y / N
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  obtain ⟨hlo, _, hY, hE, _⟩ := hfit
  have hN : 0 < N := by linarith only [hlo, hl]
  have hl₀ : 0 ≤ l := (nonneg_of_mul_nonneg_right (by linarith only [hl]) c.length_pos)
  have hR : 0 < R := div_pos hN c.length_pos
  have hY' : |Y| ≤ R := by
    refine hY.trans ((le_div_iff₀ c.length_pos).mpr ?_)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hl₀) c.length_pos.le
    nlinarith only [hm, hlo, hl]
  have he : c.length * R = N := by dsimp [R]; rw [mul_comm, div_mul_cancel₀ _ c.length_pos.ne']
  have hshape := apBlock_shape_small c μ hb hR hY'
  have hphys : N * slopeCost μ t - (N * slopeCost μ c.slope + b * c.width μ * Y) ≤
      2 * |Y| * c.Q := by
    have hh := (div_le_iff₀ c.Q_pos).mp hshape
    dsimp only at hh
    rw [he, show c.slope * c.length * R = c.slope * N by rw [mul_assoc, he]] at hh
    have he' : pt2 N (c.slope * N + c.width μ * Y) = N • pt2 1 t := by
      rw [apGeom_pt2_smul]
      congr 1
      · ring
      · dsimp [t]; field_simp
    rw [he', map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hN] at hh
    exact hh
  have hnorm := abs_slopeCost_sub_le μ (j / N) t
  have hdis : j / N - t = E / N := by dsimp [t, E]; field_simp; ring
  rw [hdis, abs_div, abs_of_pos hN] at hnorm
  have hnorm' : N * (slopeCost μ (j / N) - slopeCost μ t) ≤ L * |E| := by
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnorm) hN.le
    change _ ≤ N * (L * (|E| / N)) at hh
    rwa [mul_left_comm N, mul_div_cancel₀ _ hN.ne'] at hh
  have hb' : |b| ≤ 2 * L := apBlock_b_bound c μ hb
  have hp := le_abs_self (-b * E)
  rw [abs_mul, abs_neg] at hp
  have hp' := mul_le_mul hb' hE (abs_nonneg _) (by positivity : 0 ≤ 2 * L)
  have hL' := mul_le_mul_of_nonneg_left hE hL
  have hY'' := mul_le_mul_of_nonneg_right hY c.Q_pos.le
  unfold scLinear
  change N * slopeCost μ (j / N) - (N * slopeCost μ c.slope + b * (j - c.slope * N)) ≤ _
  dsimp only [E] at hp
  nlinarith only [hphys, hnorm', hp, hp', hL', hY'']

private def apBlockPlace (o : Vertex 1) (back : Bool) (p : Vertex 1) : Vertex 1 :=
  if back then o - p else o + p

private noncomputable def apBlockCost (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q : Vertex 1) : ℝ :=
  (passageTime ω (apBlockPlace o back p) (apBlockPlace o back q) : ℝ) -
    scLinear μ t b (q - p)

private theorem apBlock_place_zero (o : Vertex 1) (back : Bool) :
    apBlockPlace o back 0 = o := by cases back <;> simp [apBlockPlace]

private theorem apBlock_cost_triangle (μ : PtNorm 1) (t b : ℝ) (o : Vertex 1)
    (back : Bool) (ω : Config 1) (p q r : Vertex 1) :
    apBlockCost μ t b o back ω p r ≤
      apBlockCost μ t b o back ω p q + apBlockCost μ t b o back ω q r := by
  have h : (passageTime ω (apBlockPlace o back p) (apBlockPlace o back r) : ℝ) ≤
      (passageTime ω (apBlockPlace o back p) (apBlockPlace o back q) : ℝ) +
        (passageTime ω (apBlockPlace o back q) (apBlockPlace o back r) : ℝ) := by
    exact_mod_cast passageTime_triangle ω (apBlockPlace o back p) (apBlockPlace o back q)
      (apBlockPlace o back r)
  simp only [apBlockCost, scCell_linear_sub]
  linarith only [h]

private theorem apBlock_passage_eq (o : Vertex 1) (back : Bool) (ω : Config 1) (p q : Vertex 1) :
    let l := if back then apBlockPlace o back q else apBlockPlace o back p
    passageTime ω (apBlockPlace o back p) (apBlockPlace o back q) =
      passageTime ω l (l + (q - p)) := by
  cases back
  · have h : o + p + (q - p) = o + q := by abel
    simp only [apBlockPlace, Bool.false_eq_true, ite_false, h]
  · have h : o - q + (q - p) = o - p := by abel
    simpa only [apBlockPlace, ite_true, h] using passageTime_symm ω (o - p) (o - q)

private theorem apBlock_edge_deviation (c : ApertureChart) (μ : PtNorm 1) (t₀ B θ l Y : ℝ)
    (d : Vertex 1) (ht : |c.slope| ≤ 3 / 2) (hnear : |c.slope - t₀| ≤ c.length ^ (-(1 : ℝ) / 3))
    (hB : 0 ≤ B) (hw : c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3))
    (hw' : c.width μ / c.length ≤ 1 / 4) (hθ : θ ≤ 1 / 8) (hl : l ≤ 1)
    (hphys : 32 ≤ c.length * l)
    (hfit : apBlockEdgeFits c.length c.slope (c.width μ) θ l d Y) :
    let N := (d.1 : ℝ)
    let j := (d.2 0 : ℝ)
    |j| ≤ 2 * N ∧ |j / N - t₀| ≤ (13 + B / 2) * (c.length * l) ^ (-(1 : ℝ) / 3) := by
  dsimp only
  let N := (d.1 : ℝ)
  let j := (d.2 0 : ℝ)
  let S := c.length * l
  let W := c.width μ
  obtain ⟨hlo, _, hy, he, _⟩ := hfit
  have hS : 0 < S := by linarith only [hphys]
  have hN : 0 < N := by linarith only [hlo, hphys]
  have hl₀ : 0 ≤ l := nonneg_of_mul_nonneg_right hS.le c.length_pos
  have hW := c.width_pos μ
  have hh : |j - c.slope * N| ≤ W * |Y| + 3 := by
    have hh := abs_sub_le (j - c.slope * N) (W * Y) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos hW] at hh
    linarith only [hh, he]
  have hy' : W * |Y| ≤ (W / c.length / 2) * N := by
    have h₁ := mul_le_mul_of_nonneg_right hθ hl₀
    have h₂ : c.length * |Y| ≤ N / 2 := by
      have hm := mul_le_mul_of_nonneg_left (hy.trans h₁) c.length_pos.le
      linarith only [hm, hlo]
    have hU : W / c.length * (c.length * |Y|) ≤ W / c.length * (N / 2) :=
      mul_le_mul_of_nonneg_left h₂ (div_nonneg hW.le c.length_pos.le)
    have hEq : W / c.length * (c.length * |Y|) = W * |Y| := by field_simp [c.length_pos.ne']
    rw [hEq] at hU
    exact hU.trans_eq (by ring)
  have he' : |j / N - c.slope| ≤ W / c.length / 2 + 12 / S := by
    have hh' : |j / N - c.slope| ≤ W / c.length / 2 + 3 / N := by
      rw [show j / N - c.slope = (j - c.slope * N) / N by field_simp,
        abs_div, abs_of_pos hN, div_le_iff₀ hN]
      rw [add_mul, div_mul_cancel₀ _ hN.ne']
      linarith only [hh, hy']
    have hv : 3 / N ≤ 12 / S := by
      rw [div_le_div_iff₀ hN hS]
      linarith only [hlo]
    exact hh'.trans (add_le_add_right hv _)
  have he₁ : |j / N - c.slope| ≤ 1 / 2 := by
    have hfrac : 12 / S ≤ 3 / 8 := (div_le_iff₀ hS).2 (by linarith only [hphys])
    linarith only [he', hfrac, hw']
  have ht' : |j / N| ≤ 2 := by
    have hh := abs_sub_le (j / N) c.slope 0
    simp only [sub_zero] at hh
    linarith only [hh, ht, he₁]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN] at ht'
    exact ht'
  · have hSm := mul_le_of_le_one_right c.length_pos.le hl
    have hs' := Real.rpow_le_rpow_of_nonpos hS hSm (by norm_num : -(1 : ℝ) / 3 ≤ 0)
    have hfrac : 1 / S ≤ S ^ (-(1 : ℝ) / 3) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hphys]) (by norm_num)
    have hb' := mul_le_mul_of_nonneg_left hs' hB
    have hd := abs_sub_le (j / N) c.slope t₀
    rw [show (12 : ℝ) / S = 12 * (1 / S) by ring] at he'
    linarith only [hd, he', hw, hb', hnear, hs',
      mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 12)]

/-- Uniform short connectors in either orientation, obtained by chaining the uniform aperture
estimate at progressively smaller real scales. -/
theorem exists_measure_apertureBlock_connector_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t₀ A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ApertureChart), c.Q = c.length ^ ((1 : ℝ) / 3) →
      |c.slope| ≤ 3 / 2 → |c.slope - t₀| ≤ c.length ^ (-(1 : ℝ) / 3) →
      c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3) →
      c.width μ / c.length ≤ 1 / 4 →
      ∀ a θ b : ℝ, 0 < a → a ≤ 1 → 0 ≤ θ → θ ≤ 1 / 8 → 32 ≤ c.length * a →
        |b - c.secant μ| * c.width μ ≤ c.Q →
        ∀ (o : Vertex 1) (back : Bool) (v : ℝ), 1 ≤ v →
          P {ω | ∃ q : Vertex 1, |scCoordR c.length q - a| ≤ θ * a ∧
              |scCoordY c.slope (c.width μ) q| ≤ θ * a ∧
              C * c.Q * v < (passageTime ω o (if back then o - q else o + q) : ℝ) -
                scLinear μ c.slope b q} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  let D := A * (2 ^ ((1 : ℝ) / 3) + 2 ^ ((8 : ℝ) / 15) * (13 + B / 2) ^ ((3 : ℝ) / 5))
  let K := D + 9 * μ.val (pt2 0 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, hC, hsum⟩ := scCell_sum_thresholds (ρ := (1 : ℝ) / 3) (by norm_num) hK
  refine ⟨2 * C, by positivity, ?_⟩
  intro c hQ ht hnear hw hw₁ a θ b ha ha₁ hθ hθ₁ hl hb o back v hv
  have hv₀ := zero_lt_one.trans_le hv
  let budget (j : ℕ) := 2 * θ * scCellScale a j * (v * c.Q) +
    K * (scCellScale a j) ^ ((1 : ℝ) / 3) * (v * c.Q) *
      scCellTail v (v + scCellTrialRate * (j + 1))
  have hle : (C * θ * a + C * a ^ ((1 : ℝ) / 3) * scCellTail v v) * (v * c.Q) ≤
      (2 * C) * c.Q * v := by
    have hθa : θ * a ≤ 1 := (mul_le_of_le_one_right hθ ha₁).trans (hθ₁.trans (by norm_num))
    have ha' := Real.rpow_le_one ha.le ha₁ (by norm_num : 0 ≤ (1 : ℝ) / 3)
    rw [show scCellTail v v = 1 by simp [scCellTail, hv₀.ne']]
    have hC₀ := zero_le_one.trans hC
    nlinarith only [mul_le_mul_of_nonneg_left hθa hC₀, mul_le_mul_of_nonneg_left ha' hC₀,
      mul_nonneg (mul_nonneg hv₀.le c.Q_pos.le) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hθa
      hC₀)),
      mul_nonneg (mul_nonneg hv₀.le c.Q_pos.le) (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ha'
      hC₀))]
  have hbudget (J : ℕ) : ∑ j ∈ Finset.range (J + 1), budget j ≤ (2 * C) * c.Q * v :=
    (hsum ha hθ (mul_pos hv₀ c.Q_pos) hv hv J).trans hle
  have hwidth : c.width μ ≤ c.length :=
    (div_le_one c.length_pos).mp (hw₁.trans (by norm_num))
  have hself (ω : Config 1) : apBlockCost μ c.slope b o back ω 0 0 ≤ 0 := by
    simp [apBlockCost, passageTime_self, scCell_linear_zero]
  have hconn := apBlock_connector_cover (P := P) (v := v)
    (apBlockCost μ c.slope b o back) hself (apBlock_cost_triangle μ c.slope b o back)
    budget c.length_pos (c.width_pos μ) hwidth (ht.trans (by norm_num)) ha hθ hθ₁ hl hbudget
  refine (measure_mono ?_).trans (hconn ?_)
  · rintro ω ⟨q, hq₁, hq₂, hq⟩
    exact ⟨q, hq₁, hq₂, by simpa only [apBlockCost, apBlock_place_zero, apBlockPlace, sub_zero,
    add_zero, ite_self] using hq⟩
  · intro j p q Y hj hfit
    let l := scCellScale a j
    let d := q - p
    let N := d.1.toNat
    let y := d.2 0
    let S := c.length * l
    let v' := v + scCellTrialRate * (j + 1)
    have hv' : 1 ≤ v' := scCell_trial_parameter_ge hv j
    have hS : 0 < S := by linarith only [hj]
    have hdp : 0 < (d.1 : ℝ) := by linarith only [hfit.1, hj]
    have hdpos : 0 < d.1 := by exact_mod_cast hdp
    have hN : (N : ℤ) = d.1 := Int.toNat_of_nonneg hdpos.le
    have hN₁ : 1 ≤ N := by omega
    have hNr : (N : ℝ) = (d.1 : ℝ) := by exact_mod_cast hN
    have hdy : d = vtx N y := by rw [hN]; exact (scCell_vtx_self d).symm
    obtain ⟨hy, hnear'⟩ := apBlock_edge_deviation c μ t₀ B θ l Y d ht hnear hB hw hw₁ hθ₁
      ((scCellScale_le ha.le j).trans ha₁) hj hfit
    rw [← hNr] at hy hnear'
    let u := if back then apBlockPlace o back q else apBlockPlace o back p
    have hxy : (u + d) - u = vtx N y := by rw [add_sub_cancel_left, hdy]
    have hprob := measure_apertureQ_lt_abs_residual_translate F P hP μ t₀ A htail u (u + d)
      hxy hN₁ hy hv'
    have hN₂ : (N : ℝ) ≤ 2 * S := by
      rw [hNr]
      dsimp only [d, S, l]
      simpa only [mul_assoc] using hfit.2.1
    have hthreshold := apertureQ_le_block_scale (Nat.cast_nonneg N) hS
      (by norm_num : 0 ≤ (2 : ℝ)) (by positivity : 0 ≤ 13 + B / 2) hv' hN₂ hnear'
    have hshape := apBlock_edge_residual μ c b θ l Y d hb hθ₁ hj hfit
    change (d.1 : ℝ) * slopeCost μ ((y : ℝ) / (d.1 : ℝ)) - scLinear μ c.slope b d ≤ _ at hshape
    rw [← hNr] at hshape
    have hS' : 1 ≤ S ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith only [hj]) (by norm_num)
    have hSQ : S ^ ((1 : ℝ) / 3) = l ^ ((1 : ℝ) / 3) * c.Q := by
      dsimp only [S]
      rw [Real.mul_rpow c.length_pos.le (scCellScale_pos ha j).le, hQ, mul_comm]
    have hv'' : v' ≤ v * scCellTail v v' := by
      have hh := mul_le_mul_of_nonneg_left
        (le_max_left (v' / v) ((v' / v) ^ 2)) hv₀.le
      rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hv₀.ne'] at hh
    refine (measure_mono ?_).trans hprob
    intro ω hω
    have hpt : μ.val (point (u + d) - point u) = (N : ℝ) * slopeCost μ ((y : ℝ) / N) := by
      rw [← point_sub, hxy, norm_point_vtx_eq_mul_slopeCost μ N hN₁ y]
    rw [hpt]
    change budget j < apBlockCost μ c.slope b o back ω p q at hω
    have hp : apBlockCost μ c.slope b o back ω p q =
        (passageTime ω u (u + d) : ℝ) - scLinear μ c.slope b d := by
      unfold apBlockCost
      rw [apBlock_passage_eq]
    rw [hp] at hω
    have hbudget' : A * apertureQ t₀ N ((y : ℝ) / N) v' +
        (2 * θ * l * c.Q + 9 * μ.val (pt2 0 1)) ≤ budget j := by
      have hterm : A * apertureQ t₀ N ((y : ℝ) / N) v' ≤ D * S ^ ((1 : ℝ) / 3) * v' := by
        convert mul_le_mul_of_nonneg_left hthreshold hA.le using 1
        dsimp only [D]
        ring
      have hround : 9 * μ.val (pt2 0 1) ≤ 9 * μ.val (pt2 0 1) * (S ^ ((1 : ℝ) / 3) * v') :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hS' hv')
      have hbase : 2 * θ * l * c.Q ≤ 2 * θ * l * (v * c.Q) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left c.Q_pos.le hv)
          (mul_nonneg (by positivity) (scCellScale_pos ha j).le)
      have hmain := mul_le_mul_of_nonneg_left hv'' (show 0 ≤ K * S ^ ((1 : ℝ) / 3) by positivity)
      calc
        _ ≤ D * S ^ ((1 : ℝ) / 3) * v' + (2 * θ * l * (v * c.Q) +
            9 * μ.val (pt2 0 1) * (S ^ ((1 : ℝ) / 3) * v')) :=
          add_le_add hterm (add_le_add hbase hround)
        _ = 2 * θ * l * (v * c.Q) + K * S ^ ((1 : ℝ) / 3) * v' := by dsimp only [K]; ring
        _ ≤ 2 * θ * l * (v * c.Q) + K * S ^ ((1 : ℝ) / 3) * (v * scCellTail v v') :=
          add_le_add_right hmain _
        _ = budget j := by rw [hSQ]; dsimp only [budget, l, v']; ring
    have hh := le_abs_self ((passageTime ω u (u + d) : ℝ) - (N : ℝ) * slopeCost μ ((y : ℝ) / N))
    exact (show A * apertureQ t₀ N ((y : ℝ) / N) v' < _ by
      linarith only [hshape, hω, hbudget', hh])

/-- A list of cell labels starting at the origin with coordinatewise bounded increments. -/
@[expose] def ApertureBlockList (U V : ℤ) (m : ℕ) :=
  {z : Fin (m + 1) → ℤ × ℤ // z 0 = 0 ∧
    ∀ i : Fin m,
      ((z i.succ).1 - (z i.castSucc).1) ∈ Finset.Icc (-U) U ∧
      ((z i.succ).2 - (z i.castSucc).2) ∈ Finset.Icc (-V) V}

/-- Encode a list by its successive coordinate increments. -/
@[expose] def apBlockListCode {U V : ℤ} {m : ℕ} (z : ApertureBlockList U V m) (i : Fin m) :
    (Finset.Icc (-U) U : Finset ℤ) × (Finset.Icc (-V) V : Finset ℤ) :=
  (⟨(z.val i.succ).1 - (z.val i.castSucc).1, (z.property.2 i).1⟩,
    ⟨(z.val i.succ).2 - (z.val i.castSucc).2, (z.property.2 i).2⟩)

theorem apBlock_listCode_injective {U V : ℤ} {m : ℕ} :
    Function.Injective (apBlockListCode (U := U) (V := V) (m := m)) := by
  intro z w hzw
  apply Subtype.ext
  funext i
  have he (n : ℕ) (hn : n < m + 1) : z.val ⟨n, hn⟩ = w.val ⟨n, hn⟩ := by
    induction n with
    | zero => rw [show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl, z.property.1, w.property.1]
    | succ n ih =>
      let j : Fin m := ⟨n, by omega⟩
      have h := congrFun hzw j
      have h₁ := congrArg (fun p => (p.1 : ℤ)) h
      have h₂ := congrArg (fun p => (p.2 : ℤ)) h
      have hp : z.val j.castSucc = w.val j.castSucc := ih _
      change (z.val j.succ).1 - (z.val j.castSucc).1 =
        (w.val j.succ).1 - (w.val j.castSucc).1 at h₁
      change (z.val j.succ).2 - (z.val j.castSucc).2 =
        (w.val j.succ).2 - (w.val j.castSucc).2 at h₂
      rw [hp] at h₁ h₂
      exact Prod.ext (sub_left_inj.mp h₁) (sub_left_inj.mp h₂)
  exact he i.val i.isLt

noncomputable instance apertureBlockListFintype (U V : ℤ) (m : ℕ) :
    Fintype (ApertureBlockList U V m) :=
  Fintype.ofInjective apBlockListCode apBlock_listCode_injective

/-- Bounded increments give an exponential list count with no dependence on the absolute
locations of the cells. -/
theorem card_apertureBlockList_le (U V : ℤ) (m : ℕ) :
    Fintype.card (ApertureBlockList U V m) ≤ ((2 * U + 1).toNat * (2 * V + 1).toNat) ^ m := by
  have h := Fintype.card_le_of_injective _ (apBlock_listCode_injective (U := U) (V := V) (m := m))
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
    Int.card_Icc, sub_neg_eq_add, two_mul, add_right_comm] using h

/-- A transverse stopping threshold whose entropy factor is beaten by the shortfall rate. -/
theorem exists_apertureBlock_transverse_threshold {M d D : ℝ} (hM : 0 < M) (hd : 0 < d) (hD : 0 < D)
:
    ∃ R : ℕ, 10 ≤ R ∧
      4001 * 6001 * (R : ℝ) * (D * 3) *
        Real.exp (-(d * ((R : ℝ) / 2) / (M * ((R : ℝ) + 3) ^ ((3 : ℝ) / 5)))) ≤ 1 / 2 := by
  let a := d / (4 * M)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim := (tendsto_const_nhds (x := (4001 * 6001 * (D * 3)))).mul
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2) a ha)
  rw [mul_zero] at hlim
  have hlim' := hlim.comp (tendsto_rpow_atTop (show 0 < (2 : ℝ) / 5 by norm_num))
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hlim'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
  2)))
  obtain ⟨R, hR⟩ := exists_nat_ge (max 10 r)
  have hRr : 10 ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hR₀ : (0 : ℝ) < R := by linarith only [hRr]
  have htail := hr (R : ℝ) ((le_max_right _ _).trans hR)
  change 4001 * 6001 * (D * 3) *
    ((((R : ℝ) ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 2)) * _) < _ at htail
  rw [← Real.rpow_mul hR₀.le, show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, Real.rpow_one] at htail
  have hG : ((R : ℝ) + 3) ^ ((3 : ℝ) / 5) ≤ 2 * (R : ℝ) ^ ((3 : ℝ) / 5) := calc
    _ ≤ (2 * (R : ℝ)) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hRr]) (by norm_num)
    _ = (2 : ℝ) ^ ((3 : ℝ) / 5) * (R : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.mul_rpow (by norm_num) hR₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 : ℝ) / 5 ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)
  have he : a * (R : ℝ) ^ ((2 : ℝ) / 5) ≤
      d * ((R : ℝ) / 2) / (M * ((R : ℝ) + 3) ^ ((3 : ℝ) / 5)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ a * (R : ℝ) ^ ((2 : ℝ) / 5) * (M * (2 * (R : ℝ) ^ ((3 : ℝ) / 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hM.le) (by positivity)
      _ = _ := by
        have hp : (R : ℝ) ^ ((2 : ℝ) / 5) * (R : ℝ) ^ ((3 : ℝ) / 5) = R := by
          rw [← Real.rpow_add hR₀]
          norm_num
        calc
          _ = (2 * a * M) * ((R : ℝ) ^ ((2 : ℝ) / 5) * (R : ℝ) ^ ((3 : ℝ) / 5)) := by ring
          _ = _ := by rw [hp]; dsimp [a]; field_simp [hM.ne']; norm_num
  refine ⟨R, by exact_mod_cast hRr, ?_⟩
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he))
    (show 0 ≤ 4001 * 6001 * (R : ℝ) * (D * 3) by positivity)
  exact hh.trans (by convert htail.le using 1; ring_nf)

/-- Large real charts satisfy the geometric estimates used by cell extension and first exits. -/
theorem exists_apertureBlock_chart_conditions (μ : PtNorm 1) (t₀ R B : ℝ)
    (ht₀ : |t₀| ≤ 1) (hR : 10 ≤ R) (hB : 0 < B) :
    ∃ s₀ : ℝ, 1000 ≤ s₀ ∧ ∀ (c : ApertureChart), s₀ ≤ c.length →
      c.Q = c.length ^ ((1 : ℝ) / 3) →
      |c.slope - t₀| ≤ c.length ^ (-(1 : ℝ) / 3) →
      c.Q ≤ μ.val (pt2 0 1) * c.width μ →
      c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3) →
      |c.slope| ≤ 3 / 2 ∧ 1 / c.length ≤ 1 / 1000 ∧
      (1 + |c.slope|) / c.width μ ≤ 1 / 1000 ∧
      c.width μ / c.length ≤ 1 / 4 ∧
      40 * (R + 3) * (c.width μ / c.length) ≤ 1 / 2 ∧
      1000 * (R + 3) * (|c.secant μ| * c.width μ / c.Q + 1) ≤
        c.length * slopeCost μ c.slope / c.Q := by
  let L := μ.val (pt2 0 1)
  let g := slopeCost μ t₀
  have hL : 0 ≤ L := apply_nonneg _ _
  have hg : 0 < g := by
    refine lt_of_le_of_ne (apply_nonneg _ _) fun h => ?_
    have he := congrArg (fun p : Pt 1 => p.fst) (μ.property _ h.symm)
    exact one_ne_zero he
  let K := 1 + 80 * (R + 3) * B + 3000 * L + 2 * L / g +
    2000 * (R + 3) * (L * B + 1) / g
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim : Tendsto (fun s : ℝ => K * s ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using (tendsto_const_nhds (x := K)).mul
      (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 3 by norm_num))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1000 s₁, le_max_left _ _, ?_⟩
  intro c hc hQ hn hwidth hw
  let q := c.length ^ (-(1 : ℝ) / 3)
  change |c.slope - t₀| ≤ q at hn
  change c.width μ / c.length ≤ B * q at hw
  change c.Q ≤ L * c.width μ at hwidth
  have hnK₁ : 0 ≤ 80 * (R + 3) * B := by positivity
  have hnK₂ : 0 ≤ 3000 * L := by positivity
  have hnK₃ : 0 ≤ 2 * L / g := by positivity
  have hnK₄ : 0 ≤ 2000 * (R + 3) * (L * B + 1) / g := by positivity
  have hq : 0 < q := Real.rpow_pos_of_pos c.length_pos _
  have hKq := (hs₁ c.length ((le_max_right _ _).trans hc)).le
  have hsmall : 1000 ≤ c.length := (le_max_left _ _).trans hc
  have hq₁ : q ≤ 1 / 2 := by
    have hh : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    rw [← hh]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith only [hsmall]) (by norm_num)
  have ht : |c.slope| ≤ 3 / 2 := by
    have hh := abs_sub_le c.slope t₀ 0
    simp only [sub_zero] at hh
    linarith only [hh, hn, ht₀, hq₁]
  have ha : 1 / c.length ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hsmall
  have hbudget (x : ℝ) (hx : x ≤ K) : x * q ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hq.le).trans hKq
  have hsmallw : 40 * (R + 3) * (c.width μ / c.length) ≤ 1 / 2 := by
    have hh := hbudget (80 * (R + 3) * B) (by dsimp only [K]; linarith only [hnK₁, hnK₂, hnK₃,
    hnK₄])
    have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 40 * (R + 3) by positivity)
    nlinarith only [h, hh]
  have hb : (1 + |c.slope|) / c.width μ ≤ 1 / 1000 := by
    have invQ : 1 / c.Q = q := by
      rw [one_div, hQ, ← Real.rpow_neg c.length_pos.le]
      exact congrArg (fun e : ℝ => c.length ^ e) (by norm_num)
    have hh := hbudget (3000 * L) (by dsimp only [K]; linarith only [hnK₁, hnK₂, hnK₃, hnK₄])
    rw [← invQ, mul_one_div, div_le_iff₀ c.Q_pos] at hh
    apply (div_le_iff₀ (c.width_pos μ)).2
    have hL' := pos_of_mul_pos_left (c.Q_pos.trans_le hwidth) (c.width_pos μ).le
    have hw' : 3000 ≤ c.width μ := by
      apply le_of_mul_le_mul_left _ hL'
      calc
        _ = 3000 * L := mul_comm _ _
        _ ≤ c.Q := by simpa only [one_mul] using hh
        _ ≤ _ := hwidth
    linarith only [hw', ht]
  have hw₁ : c.width μ / c.length ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ 40 * (R + 3) by linarith only [hR])
      (div_nonneg (c.width_pos μ).le c.length_pos.le)
    linarith only [hh, hsmallw]
  refine ⟨ht, ha, hb, hw₁, hsmallw, ?_⟩
  have hg' : g / 2 ≤ slopeCost μ c.slope := by
    have hh := hbudget (2 * L / g) (by dsimp only [K]; linarith only [hnK₁, hnK₂, hnK₃, hnK₄])
    rw [div_mul_eq_mul_div, div_le_iff₀ hg, one_mul] at hh
    have h : g - slopeCost μ c.slope ≤ L * |c.slope - t₀| := by
      rw [abs_sub_comm c.slope t₀]
      exact (le_abs_self (g - slopeCost μ c.slope)).trans (abs_slopeCost_sub_le μ t₀ c.slope)
    linarith only [h, hh, mul_le_mul_of_nonneg_left hn hL]
  have hsec : |c.secant μ| ≤ L := by
    let u := c.widthSlope μ
    have hu : 0 < u := (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).1
    have hh := abs_slopeCost_sub_le μ (c.slope + u) (c.slope - u)
    change |(slopeCost μ (c.slope + u) - slopeCost μ (c.slope - u)) / (2 * u)| ≤ L
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * u), div_le_iff₀ (by positivity : 0 < 2 * u)]
    rwa [show c.slope + u - (c.slope - u) = 2 * u by ring,
      abs_of_pos (by positivity : 0 < 2 * u)] at hh
  have hQ' : c.Q / c.length ≤ q := by
    rw [hQ]
    have he : c.length ^ ((1 : ℝ) / 3) / c.length = c.length ^ (-(2 : ℝ) / 3) := by
      nth_rw 2 [← Real.rpow_one c.length]
      rw [← Real.rpow_sub c.length_pos]
      norm_num
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hsmall]) (by norm_num)
  have hh := hbudget (2000 * (R + 3) * (L * B + 1) / g) (by dsimp only [K]; linarith only [hnK₁,
  hnK₂, hnK₃, hnK₄])
  rw [div_mul_eq_mul_div, div_le_iff₀ hg, one_mul] at hh
  have h := add_le_add (mul_le_mul hsec hw (div_nonneg (c.width_pos μ).le c.length_pos.le) hL) hQ'
  have he : (|c.secant μ| * c.width μ / c.Q + 1) * (c.Q / c.length) =
      |c.secant μ| * (c.width μ / c.length) + c.Q / c.length := by field_simp [c.Q_pos.ne',
      c.length_pos.ne']
  rw [← he] at h
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 1000 * (R + 3) by positivity)
  have hs' : (1000 * (R + 3) * (|c.secant μ| * c.width μ / c.Q + 1)) * (c.Q / c.length) ≤
      slopeCost μ c.slope := by
    rw [mul_assoc]
    nlinarith only [hs, hh, hg']
  calc
    _ ≤ slopeCost μ c.slope / (c.Q / c.length) :=
      (le_div_iff₀ (div_pos c.Q_pos c.length_pos)).mpr hs'
    _ = _ := by field_simp [c.Q_pos.ne', c.length_pos.ne']

end FPPLattice
