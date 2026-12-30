/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.ApLarge.Restricted
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.SumTail
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-!
# Chord estimates at the real block scale

Translate the point-to-point aperture estimate and express it in units of the
block fluctuation scale.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

/-- The uniform origin-based estimate also applies to chords with translated endpoints. -/
theorem measure_apertureQ_lt_abs_residual_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (μ : PtNorm 1) (t₀ A : ℝ)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v)))
    (x y : Vertex 1) {n : ℕ} {j : ℤ} (hxy : y - x = vtx n j) (hn : 1 ≤ n)
    (hj : |(j : ℝ)| ≤ 2 * n) {v : ℝ} (hv : 1 ≤ v) :
    P {ω | A * apertureQ t₀ n ((j : ℝ) / n) v <
        |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤ ENNReal.ofReal (Real.exp
            (-v)) := by
  have hd := identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP x) 0 (vtx n
    j)
  have he : vtx n j + x = y := by rw [← hxy, sub_add_cancel]
  rw [zero_add, he] at hd
  rw [← point_sub, hxy, norm_point_vtx_eq_mul_slopeCost μ n hn j]
  have hm : MeasurableSet {u : ℝ≥0 | A * apertureQ t₀ n ((j : ℝ) / n) v <
      |(u : ℝ) - n * slopeCost μ ((j : ℝ) / n)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_coe_nnreal_real.sub_const _))
  exact (hd.measure_mem_eq hm).trans_le (htail n hn j hj v hv)

/-- On a chord of length at most L times s and slope deviation at most D times
s to the power −1/3, the aperture error is linear in the tail parameter in
units of the block fluctuation scale. -/
theorem apertureQ_le_block_scale {t₀ t n s L D v : ℝ}
    (hn : 0 ≤ n) (hs : 0 < s) (hL : 0 ≤ L) (hD : 0 ≤ D) (hv : 1 ≤ v)
    (hns : n ≤ L * s) (ht : |t - t₀| ≤ D * s ^ (-(1 : ℝ) / 3)) :
    apertureQ t₀ n t v ≤
      (L ^ ((1 : ℝ) / 3) + L ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5)) *
        s ^ ((1 : ℝ) / 3) * v := by
  have hv₀ := zero_le_one.trans hv
  have hfirst : n ^ ((1 : ℝ) / 3) ≤ L ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow hL hs.le]
    exact Real.rpow_le_rpow hn hns (by norm_num)
  have hsecond :
      n ^ ((8 : ℝ) / 15) * |t - t₀| ^ ((3 : ℝ) / 5) ≤
        L ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5) * s ^ ((1 : ℝ) / 3) := by
    calc
      _ ≤ (L * s) ^ ((8 : ℝ) / 15) * (D * s ^ (-(1 : ℝ) / 3)) ^ ((3 : ℝ) / 5) :=
        mul_le_mul (Real.rpow_le_rpow hn hns (by norm_num))
          (Real.rpow_le_rpow (abs_nonneg _) ht (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hL hs.le, Real.mul_rpow hD (Real.rpow_nonneg hs.le _),
          ← Real.rpow_mul hs.le]
        calc
          _ = L ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5) *
              (s ^ ((8 : ℝ) / 15) * s ^ (-(1 : ℝ) / 3 * (3 / 5))) := by ring
          _ = _ := by rw [← Real.rpow_add hs]; norm_num
  have hvpow : v ^ ((7 : ℝ) / 10) ≤ v := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (7 : ℝ) / 10 ≤ 1)
  unfold apertureQ
  rw [add_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hfirst hv₀)
    (mul_le_mul hsecond hvpow (by positivity) (by positivity))

private noncomputable def apBlockVertex (n : ℕ) (y : ℤ) (k : ℕ) (i : Fin (k + 1)) : Vertex 1 :=
  vtx ⌊(i : ℝ) * ((n : ℝ) / k)⌋ ⌊(i : ℝ) * ((y : ℝ) / k)⌋

private theorem apBlock_floor_step (s : ℝ) (i : ℕ) :
    |(⌊((i : ℝ) + 1) * s⌋ : ℝ) - (⌊(i : ℝ) * s⌋ : ℝ) - s| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · linarith only [Int.lt_floor_add_one (((i : ℝ) + 1) * s), Int.floor_le ((i : ℝ) * s)]
  · linarith only [Int.floor_le (((i : ℝ) + 1) * s), Int.lt_floor_add_one ((i : ℝ) * s)]

private theorem apBlock_vertex_zero {n k : ℕ} (y : ℤ) :
    apBlockVertex n y k 0 = 0 := by
  simp [apBlockVertex, vtx]
  rfl

private theorem apBlock_vertex_last {n k : ℕ} (y : ℤ) (hk : k ≠ 0) :
    apBlockVertex n y k (Fin.last k) = vtx n y := by
  change vtx ⌊(k : ℝ) * ((n : ℝ) / k)⌋ ⌊(k : ℝ) * ((y : ℝ) / k)⌋ = _
  rw [mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0),
    ← Int.cast_natCast n, Int.floor_intCast, Int.floor_intCast]

private theorem apBlock_pt2_add (a b c d : ℝ) :
    pt2 a b + pt2 c d = pt2 (a + c) (b + d) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

private theorem apBlock_norm_le (μ : PtNorm 1) {L t a b : ℝ} (hL : 0 ≤ L)
    (ha : |a - L| ≤ 1) (hb : |b - L * t| ≤ 1) :
    μ.val (pt2 a b) ≤ L * slopeCost μ t + (μ.val (pt2 1 0) + μ.val (pt2 0 1)) := by
  have he : pt2 a b = L • pt2 1 t + (a - L) • pt2 1 0 + (b - L * t) • pt2 0 1 := by
    simp only [apGeom_pt2_smul, apBlock_pt2_add, mul_one, mul_zero, add_zero, add_sub_cancel]
  rw [he]
  refine (map_add_le_add _ _ _).trans ?_
  have h := add_le_add_left (map_add_le_add μ.val (L • pt2 1 t) ((a - L) • pt2 1 0))
    (μ.val ((b - L * t) • pt2 0 1))
  refine h.trans ?_
  simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hL, slopeCost]
  linarith only [mul_le_of_le_one_left (apply_nonneg μ.val (pt2 1 0)) ha,
    mul_le_of_le_one_left (apply_nonneg μ.val (pt2 0 1)) hb]

private theorem apBlock_passage_sum (ω : Config 1) {k : ℕ} (z : Fin (k + 1) → Vertex 1) :
    (passageTime ω (z 0) (z (Fin.last k)) : ℝ) ≤
      ∑ i : Fin k, (passageTime ω (z i.castSucc) (z i.succ) : ℝ) := by
  induction k with
  | zero => simp [passageTime_self]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have ht : (passageTime ω (z 0) (z (Fin.last (k + 1))) : ℝ) ≤
        (passageTime ω (z 0) (z 1) : ℝ) + (passageTime ω (z 1) (z (Fin.last (k + 1))) : ℝ) := by
      exact_mod_cast (passageTime_triangle (ω := ω) (z 0) (z 1) (z (Fin.last (k + 1))))
    exact ht.trans (add_le_add_right (ih (z ∘ Fin.succ)) _)

private theorem apBlock_color_gap {k J : ℕ} (i j : Fin k)
    (hij : i.val < j.val) (h : i.val % J = j.val % J) : i.val + J ≤ j.val := by
  have hi := Nat.mod_add_div i.val J
  have hj := Nat.mod_add_div j.val J
  have hq : i.val / J < j.val / J := by
    by_contra! hle
    have hh := Nat.mul_le_mul_left J hle
    omega
  have hh := Nat.mul_le_mul_left J (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at hh
  omega

private theorem apBlock_strips {n k J : ℕ} (y : ℤ) {B : ℝ}
    (hJB : 2 * B + 5 ≤ (J : ℝ)) (hL : 10 ≤ (n : ℝ) / k) :
    let L : ℝ := (n : ℝ) / k
    let x (i : Fin k) := apBlockVertex n y k i.castSucc
    let a (i : Fin k) := ⌊((x i).1 : ℝ) - B * L⌋ - 1
    let b (i : Fin k) := ⌈((x i).1 : ℝ) + B * L⌉ + 1
    (∀ i, (a i : ℝ) < ((x i).1 : ℝ) - B * L) ∧
      (∀ i, ((x i).1 : ℝ) + B * L < (b i : ℝ)) ∧
      ∀ c : Fin J, Pairwise fun i j : {i : Fin k // i.val % J = c.val} =>
        b i ≤ a j ∨ b j ≤ a i := by
  dsimp only
  let L : ℝ := (n : ℝ) / k
  let x (i : Fin k) := apBlockVertex n y k i.castSucc
  let a (i : Fin k) := ⌊((x i).1 : ℝ) - B * L⌋ - 1
  let b (i : Fin k) := ⌈((x i).1 : ℝ) + B * L⌉ + 1
  change (∀ i, (a i : ℝ) < _) ∧ (∀ i, _ < (b i : ℝ)) ∧ _
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only [a]
    rw [Int.cast_sub, Int.cast_one]
    linarith only [Int.floor_le (((x i).1 : ℝ) - B * L)]
  · dsimp only [b]
    rw [Int.cast_add, Int.cast_one]
    linarith only [Int.le_ceil (((x i).1 : ℝ) + B * L)]
  have horder (i j : Fin k) (hij : i.val < j.val) (hc : i.val % J = j.val % J) :
      b i ≤ a j := by
    have hgap := apBlock_color_gap i j hij hc
    have hgap' : (i : ℝ) + J ≤ (j : ℝ) := by exact_mod_cast hgap
    have hcoord (i : Fin k) : ((x i).1 : ℝ) = (⌊(i : ℝ) * L⌋ : ℝ) := rfl
    have hdist : 2 * (B * L) + 4 ≤ ((x j).1 : ℝ) - (x i).1 := by
      rw [hcoord i, hcoord j]
      have hgapL := mul_le_mul_of_nonneg_right hgap' (by linarith only [hL] : 0 ≤ L)
      have hBL := mul_le_mul_of_nonneg_right hJB (by linarith only [hL] : 0 ≤ L)
      linarith only [hgapL, hBL, hL, Int.floor_le ((i : ℝ) * L), Int.lt_floor_add_one ((j : ℝ) * L)]
    have hreal : (b i : ℝ) ≤ (a j : ℝ) := by
      dsimp only [a, b]
      rw [Int.cast_sub, Int.cast_add, Int.cast_one]
      linarith only [hdist, Int.ceil_lt_add_one (((x i).1 : ℝ) + B * L),
        Int.lt_floor_add_one (((x j).1 : ℝ) - B * L)]
    exact_mod_cast hreal
  intro c i j hij
  have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (horder i j hlt (i.property.trans j.property.symm))
  · exact Or.inr (horder j i hlt (j.property.trans i.property.symm))

-- One color class has at least the average sum of the signed log bounds.
private theorem apBlock_joint_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k J : ℕ} (hJ : 0 < J) (color : Fin k → Fin J) (X : Fin k → Ω → ℝ)
    (hind : ∀ c, iIndepFun (fun i : {i // color i = c} => X i) P)
    (u v : Fin k → ℝ)
    (hmarg : ∀ i, 0 < u i → P {ω | u i < X i ω} ≤ ENNReal.ofReal (Real.exp (-(v i)))) :
    P {ω | ∀ i, 0 < u i → u i < X i ω} ≤
      ENNReal.ofReal (Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => 0 < u i), v i) / J)) := by
  classical
  let I := Finset.univ.filter fun i => 0 < u i
  let f (c : Fin J) := ∑ i ∈ I with color i = c, v i
  have hsum : ∑ c, f c = ∑ i ∈ I, v i := by
    exact (Finset.sum_fiberwise_eq_sum_filter I Finset.univ color v).trans (by simp)
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hmax : ∃ c, (∑ i ∈ I, v i) / (J : ℝ) ≤ f c := by
    by_contra! hlt
    have hu : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    have ht := Finset.sum_lt_sum_of_nonempty hu (fun c _ => hlt c)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_div_cancel₀ _ hJr.ne'] at ht
    exact (lt_irrefl _ ht)
  obtain ⟨c, hc⟩ := hmax
  let I' : Finset {i // color i = c} := I.subtype (fun i => color i = c)
  let E (i : {i // color i = c}) : Set ℝ := Ioi (u i)
  have hmem {i : {i // color i = c}} (hi : i ∈ I') : 0 < u i :=
    (Finset.mem_filter.mp (Finset.mem_subtype.mp hi)).2
  have hsum' : ∑ i ∈ I', -v i = -f c := by
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_subtype_eq_sum_filter (p := fun i => color i = c) v
  calc
    _ ≤ P (⋂ i ∈ I', X i ⁻¹' E i) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_preimage] at hω ⊢
      exact fun i hi => hω i (hmem hi)
    _ = ∏ i ∈ I', P (X i ⁻¹' E i) :=
      (hind c).measure_inter_preimage_eq_mul I' (fun _ _ => measurableSet_Ioi)
    _ ≤ ∏ i ∈ I', ENNReal.ofReal (Real.exp (-v i)) :=
      Finset.prod_le_prod fun i hi => hmarg i (hmem hi)
    _ = ENNReal.ofReal (Real.exp (-f c)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum, hsum']
    _ ≤ _ := by
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hc))

private theorem apBlock_edge_in_ball {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    {R : ℝ} (hR : (γ.length : ℝ) ≤ R) : corWalkIn (apertureBallEdges x R) γ := by
  intro d hd z hz
  change z ∈ s(d.fst, d.snd) at hz
  change ‖point z - point x‖ ≤ R
  apply (norm_point_sub_le_length_of_mem γ ?_).trans hR
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact γ.dart_fst_mem_support_of_mem_darts hd
  · exact γ.dart_snd_mem_support_of_mem_darts hd

private theorem apBlock_restriction_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (A : ℝ) (hA : 0 < A) :
    ∃ B H K c : ℝ, 6 ≤ B ∧ 0 < H ∧ 1 ≤ K ∧ 0 < c ∧
      ∀ (x y : Vertex 1) (L N Q : ℝ), 0 ≤ L → 0 ≤ N → 1 ≤ Q → (l1Dist x y : ℝ) ≤ 6 * L →
        (∀ v : ℝ, 1 ≤ v →
          P {ω | A * Q * v < (passageTime ω x y : ℝ) - N} ≤ ENNReal.ofReal (Real.exp (-v))) →
        ∀ v : ℝ, 1 ≤ v →
          P {ω | H * Q * v < (apertureBallTime x (B * L) ω y).toReal - N} ≤
            ENNReal.ofReal (K * Real.exp (-(c * v))) := by
  obtain ⟨B, C, β, hB, hC, hβ, hball⟩ := exists_measure_apertureBallTime_ne_le F hW
  obtain ⟨D, b, hD, hb, hwalk⟩ := measure_walkCost_gt_le F hW.1
  let H := max A (6 * D / β + 1)
  let K := max (1 + C) D
  let c := min 1 b
  have hH : 0 < H := hA.trans_le (le_max_left _ _)
  have hK : 1 ≤ K := (by linarith only [hC] : 1 ≤ 1 + C).trans (le_max_left _ _)
  have hc : 0 < c := lt_min zero_lt_one hb
  refine ⟨B, H, K, c, hB, hH, hK, hc, ?_⟩
  intro x y L N Q hL hN hQ hdist hfree v hv
  have hv₀ := zero_le_one.trans hv
  by_cases hvβ : v ≤ β * L
  · have hsub : {ω | H * Q * v < (apertureBallTime x (B * L) ω y).toReal - N} ⊆
        {ω | A * Q * v < (passageTime ω x y : ℝ) - N} ∪
          {ω | apertureBallTime x (B * L) ω y ≠ (passageTime ω x y : ℝ≥0∞)} := by
      intro ω hω
      by_cases he : apertureBallTime x (B * L) ω y = (passageTime ω x y : ℝ≥0∞)
      · left
        change H * Q * v < (apertureBallTime x (B * L) ω y).toReal - N at hω
        rw [he, ENNReal.coe_toReal] at hω
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hQ)) hv₀).trans_lt hω
      · exact Or.inr he
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hfree v hv) (hball P hP x y L hL hdist)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc' : c * v ≤ v := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left 1 b) hv₀
    calc
      _ ≤ Real.exp (-(c * v)) + C * Real.exp (-(c * v)) :=
        add_le_add (Real.exp_le_exp.mpr (neg_le_neg hc'))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hc'.trans hvβ))) hC.le)
      _ = (1 + C) * Real.exp (-(c * v)) := by ring
      _ ≤ K * Real.exp (-(c * v)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨η, hη, hlen⟩ := exists_isPath_length_eq_l1Dist x y
    have hd : (η.length : ℝ) ≤ 6 * L := hlen ▸ hdist
    have hηB := apBlock_edge_in_ball η (hd.trans (mul_le_mul_of_nonneg_right hB hL))
    have hcomp (ω) : (apertureBallTime x (B * L) ω y).toReal ≤ (walkCost ω η : ℝ) := by
      have hh := ENNReal.toReal_mono ENNReal.coe_ne_top (corTimeIn_le_walkCost ω hηB)
      simpa only [apertureBallTime, ENNReal.coe_toReal] using hh
    have hbudget : D * η.length + v ≤ H * Q * v := by
      have he : 6 * D * L ≤ (6 * D / β) * v := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (show L ≤ v / β by rw [le_div_iff₀ hβ, mul_comm L β]; exact le_of_not_ge hvβ)
          (show 0 ≤ 6 * D by positivity)
      calc
        _ ≤ (6 * D / β + 1) * v := by
          have hh := mul_le_mul_of_nonneg_left hd hD.le
          rw [add_mul, one_mul]
          linarith only [he, hh]
        _ ≤ H * v := mul_le_mul_of_nonneg_right (le_max_right _ _) hv₀
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH.le hQ) hv₀
    refine (measure_mono (t := {ω | D * η.length + v < (walkCost ω η : ℝ)}) ?_).trans
      ((hwalk P hP η hη.isTrail v hv₀).trans ?_)
    · intro ω hω
      have h := hcomp ω
      change H * Q * v < (apertureBallTime x (B * L) ω y).toReal - N at hω
      change D * η.length + v < (walkCost ω η : ℝ)
      linarith only [hbudget, h, hω, hN]
    · apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul (le_max_right _ _) _ (by positivity) (zero_le_one.trans hK)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact (mul_le_mul_of_nonneg_right (min_le_right 1 b) hv₀).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hb.le)

private theorem apBlock_piece_data (μ : PtNorm 1) {n k : ℕ} (y : ℤ)
    (hL : 10 ≤ (n : ℝ) / k) (ht : |(y : ℝ) / n| ≤ 3 / 2)
    (i : Fin k) :
    let L := (n : ℝ) / k
    let x := apBlockVertex n y k i.castSucc
    let z := apBlockVertex n y k i.succ
    let N := (z.1 - x.1).toNat
    let j := vtxY z - vtxY x
    1 ≤ N ∧ z - x = vtx N j ∧ |(j : ℝ)| ≤ 2 * N ∧
      (N : ℝ) ≤ 2 * L ∧ |(j : ℝ) / N - (y : ℝ) / n| ≤ 6 / L ∧
      (l1Dist x z : ℝ) ≤ 6 * L ∧
      μ.val (point z - point x) ≤ L * slopeCost μ ((y : ℝ) / n) +
        (μ.val (pt2 1 0) + μ.val (pt2 0 1)) := by
  dsimp only
  let L : ℝ := (n : ℝ) / k
  let t : ℝ := (y : ℝ) / n
  let x := apBlockVertex n y k i.castSucc
  let z := apBlockVertex n y k i.succ
  let a := (z.1 : ℝ) - x.1
  let b := (vtxY z : ℝ) - vtxY x
  let N := (z.1 - x.1).toNat
  let j := vtxY z - vtxY x
  change 10 ≤ L at hL
  have hn : (n : ℝ) ≠ 0 := by
    intro he
    simp only [L, he, zero_div] at hL
    norm_num at hL
  have hLy : L * t = (y : ℝ) / k := by
    dsimp only [L, t]
    field_simp
  have ha : |a - L| ≤ 1 := by
    simpa only [a, z, x, apBlockVertex, vtx, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, L]
      using apBlock_floor_step L i.val
  have hb : |b - L * t| ≤ 1 := by
    rw [hLy]
    simpa only [b, z, x, apBlockVertex, vtx, vtxY, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      using apBlock_floor_step ((y : ℝ) / k) i.val
  have ha₀ : 0 < a := by linarith only [(abs_le.mp ha).1, hL]
  have hax : x.1 < z.1 := by exact_mod_cast sub_pos.mp ha₀
  have hNx : (N : ℤ) = z.1 - x.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hax.le)
  have hN : 1 ≤ N := by omega
  have hNr : (N : ℝ) = a := by
    change (N : ℝ) = (z.1 : ℝ) - x.1
    exact_mod_cast hNx
  have hj : (j : ℝ) = b := Int.cast_sub _ _
  have hab : |b| ≤ 2 * a := by
    have hh := abs_sub_abs_le_abs_sub b (L * t)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L)] at hh
    have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ L)
    linarith only [hh, hb, hm, (abs_le.mp ha).1, hL]
  have hdist : (l1Dist x z : ℝ) = a + |b| := by
    have h := congrArg (fun q : ℤ => (q : ℝ)) (l1Dist_eq z x)
    rw [l1Dist_comm z x, Fin.sum_univ_one, Int.cast_add, Int.cast_abs, Int.cast_abs,
      Int.cast_sub, Int.cast_sub, abs_of_nonneg ha₀.le] at h
    exact h
  change 1 ≤ N ∧ z - x = vtx N j ∧ |(j : ℝ)| ≤ 2 * N ∧
      (N : ℝ) ≤ 2 * L ∧ |(j : ℝ) / N - t| ≤ 6 / L ∧ _ ∧ _
  refine ⟨hN, ?_, by rwa [hj, hNr], ?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · exact hNx.symm
    · funext q
      fin_cases q
      rfl
  · rw [hNr]
    linarith only [(abs_le.mp ha).2, hL]
  · have hba : |b - a * t| ≤ 3 := by
      have hh := abs_add_le (b - L * t) (-(t * (a - L)))
      rw [show b - L * t + -(t * (a - L)) = b - a * t by ring, abs_neg, abs_mul] at hh
      have hm := mul_le_mul ht ha (abs_nonneg _) (by norm_num : 0 ≤ (3 : ℝ) / 2)
      linarith only [hh, hm, hb]
    have haL : L / 2 ≤ a := by linarith only [(abs_le.mp ha).1, hL]
    rw [hj, hNr, show b / a - t = (b - a * t) / a by field_simp, abs_div, abs_of_pos ha₀]
    refine (div_le_div_of_nonneg_right hba ha₀.le).trans ?_
    have he : (3 : ℝ) / (L / 2) = 6 / L := by ring
    exact (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hL]) haL).trans_eq he
  · rw [hdist]
    linarith only [hab, (abs_le.mp ha).2, hL]
  · rw [aperture_point_sub]
    exact apBlock_norm_le μ (by positivity) ha hb

private theorem apBlock_piece_free_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (t₀ A : ℝ) (hA : 0 < A)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v)))
    {n k : ℕ} (y : ℤ) (hL : 10 ≤ (n : ℝ) / k)
    (ht : |(y : ℝ) / n| ≤ 3 / 2)
    (hnear : |(y : ℝ) / n - t₀| ≤ 2 * ((n : ℝ) / k) ^ (-(1 : ℝ) / 3))
    (i : Fin k) {v : ℝ} (hv : 1 ≤ v) :
    let L := (n : ℝ) / k
    let x := apBlockVertex n y k i.castSucc
    let z := apBlockVertex n y k i.succ
    P {ω | (A * (2 ^ ((1 : ℝ) / 3) + 2 ^ ((8 : ℝ) / 15) * 8 ^ ((3 : ℝ) / 5))) *
        L ^ ((1 : ℝ) / 3) * v < (passageTime ω x z : ℝ) - μ.val (point z - point x)} ≤
      ENNReal.ofReal (Real.exp (-v)) := by
  dsimp only
  let L : ℝ := (n : ℝ) / k
  let x := apBlockVertex n y k i.castSucc
  let z := apBlockVertex n y k i.succ
  let N := (z.1 - x.1).toNat
  let j := vtxY z - vtxY x
  obtain ⟨hN, he, hj, hNL, hnear', _, _⟩ := apBlock_piece_data μ y hL ht i
  have hL₀ : 0 < L := by linarith only [hL]
  have hr : 1 / L ≤ L ^ (-(1 : ℝ) / 3) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL] : 1 ≤ L) (by norm_num)
  have hd : |(j : ℝ) / N - t₀| ≤ 8 * L ^ (-(1 : ℝ) / 3) := by
    have hh := abs_sub_le ((j : ℝ) / N) ((y : ℝ) / n) t₀
    rw [show (6 : ℝ) / L = 6 * (1 / L) by ring] at hnear'
    linarith only [hh, hnear, hnear', mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 6)]
  have hQ := apertureQ_le_block_scale (Nat.cast_nonneg N) hL₀ (by norm_num) (by norm_num) hv hNL hd
  refine (measure_mono ?_).trans
    (measure_apertureQ_lt_abs_residual_translate F P hP μ t₀ A htail x z he hN hj hv)
  intro ω hω
  have h := mul_le_mul_of_nonneg_left hQ hA.le
  rw [← mul_assoc, ← mul_assoc] at h
  exact h.trans_lt (hω.trans_le (le_abs_self _))

private theorem apBlock_discrete_joint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k J : ℕ} (hJ : 0 < J) (color : Fin k → Fin J) (X : Fin k → Ω → ℝ)
    (hind : ∀ c, iIndepFun (fun i : {i // color i = c} => X i) P)
    (K : ℝ) (hK : 1 ≤ K)
    (htail : ∀ i (q : ℕ), 0 < q →
      P {ω | (q : ℝ) < X i ω} ≤ ENNReal.ofReal (K * Real.exp (-((J : ℝ) * q)))) :
    ∀ q : Fin k → ℕ, P {ω | ∀ i, 0 < q i → (q i : ℝ) < X i ω} ≤
      ENNReal.ofReal (K ^ k * Real.exp (-(∑ i, (q i : ℝ)))) := by
  classical
  intro q
  let I := Finset.univ.filter fun i => 0 < q i
  let v (i : Fin k) := (J : ℝ) * q i - Real.log K
  have hK₀ := zero_lt_one.trans_le hK
  have hlog := Real.log_nonneg hK
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hme (i : Fin k) (hi : (0 : ℝ) < q i) :
      P {ω | (q i : ℝ) < X i ω} ≤ ENNReal.ofReal (Real.exp (-(v i))) := by
    refine (htail i (q i) (by exact_mod_cast hi)).trans_eq ?_
    have he : -(v i) = Real.log K + -((J : ℝ) * q i) := by dsimp [v]; ring
    rw [he, Real.exp_add, Real.exp_log hK₀]
  have h := apBlock_joint_tail P hJ color X hind (fun i => (q i : ℝ)) v hme
  have hh : P {ω | ∀ i, 0 < q i → (q i : ℝ) < X i ω} ≤
      ENNReal.ofReal (Real.exp (-(∑ i ∈ I, v i) / J)) := by
    simpa only [Nat.cast_pos] using h
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hq : ∑ i ∈ I, (q i : ℝ) = ∑ i, (q i : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro i _ hi
    exact Nat.pos_of_ne_zero (fun he => hi (by simp only [he, Nat.cast_zero]))
  have hcNat : I.card ≤ k := by
    calc
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp
  have hc : (I.card : ℝ) ≤ k := Nat.cast_le.mpr hcNat
  have hs : ∑ i ∈ I, v i = (J : ℝ) * (∑ i, (q i : ℝ)) - I.card * Real.log K := by
    simp only [v, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hq]
  change Real.exp (-(∑ i ∈ I, v i) / J) ≤ _
  rw [← Real.exp_log hK₀, ← Real.exp_natCast_mul, ← Real.exp_add, hs]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ hJ']
  have hJ₁ : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hl := mul_le_mul_of_nonneg_right hc hlog
  have hk : 0 ≤ (k : ℝ) * Real.log K := by positivity
  have hm := le_mul_of_one_le_right hk hJ₁
  linarith only [hl, hm]

/-- Upper block deviation for equal pieces of real length L = n/k before rounding. -/
theorem exists_measure_aperture_upper_equal_pieces_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t₀ A : ℝ) (hA : 0 < A)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v))) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧
      ∀ (n k : ℕ) (y : ℤ), 0 < k → 10 ≤ (n : ℝ) / k → |(y : ℝ) / n| ≤ 3 / 2 →
        |(y : ℝ) / n - t₀| ≤ 2 * ((n : ℝ) / k) ^ (-(1 : ℝ) / 3) →
        P {ω | C * (k : ℝ) * ((n : ℝ) / k) ^ ((1 : ℝ) / 3) <
          (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)} ≤
            ENNReal.ofReal (K * Real.exp (-(c * k))) := by
  let A' := A * (2 ^ ((1 : ℝ) / 3) + 2 ^ ((8 : ℝ) / 15) * 8 ^ ((3 : ℝ) / 5))
  have hA' : 0 < A' := by dsimp [A']; positivity
  obtain ⟨B, H, K, c, hB, hH, hK, hc, hrestr⟩ :=
    apBlock_restriction_tail F hW P hP A' hA'
  obtain ⟨D₁, D₂, d, hD₁, hD₂, hd, hsum⟩ := exists_measure_sum_gt_le
  let J := ⌈2 * B + 5⌉₊
  have hJB : 2 * B + 5 ≤ (J : ℝ) := Nat.le_ceil _
  have hJ' : 0 < (J : ℝ) := by linarith only [hJB, hB]
  have hJ : 0 < J := by exact_mod_cast hJ'
  let a := (J : ℝ) / c + 1
  let G := H * a
  let M := (|Real.log (D₂ * K)| + 1) / d
  let E := μ.val (pt2 1 0) + μ.val (pt2 0 1)
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith only [div_nonneg hJ'.le hc.le]
  have hG : 0 < G := mul_pos hH (zero_lt_one.trans_le ha)
  have hM : 0 < M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨G * M + E, D₁, 1, by positivity, hD₁, zero_lt_one, ?_⟩
  intro n k y hk hL ht hnear
  classical
  let L : ℝ := (n : ℝ) / k
  let Q : ℝ := L ^ ((1 : ℝ) / 3)
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hQ : 1 ≤ Q := Real.one_le_rpow hL₁ (by norm_num)
  let z := apBlockVertex n y k
  let T (i : Fin k) (ω : Config 1) := apertureBallTime (z i.castSucc) (B * L) ω (z i.succ)
  let N (i : Fin k) := μ.val (point (z i.succ) - point (z i.castSucc))
  let X (i : Fin k) (ω : Config 1) := max 0 (((T i ω).toReal - N i) / (G * Q))
  let color (i : Fin k) : Fin J := ⟨i.val % J, Nat.mod_lt _ hJ⟩
  have hb (i : Fin k) := apBlock_piece_data μ y hL ht i
  have hind : ∀ j, iIndepFun (fun i : {i // color i = j} => X i) P := by
    intro j
    let l (i : Fin k) := ⌊((z i.castSucc).1 : ℝ) - B * L⌋ - 1
    let r (i : Fin k) := ⌈((z i.castSucc).1 : ℝ) + B * L⌉ + 1
    obtain ⟨hl, hr, hsep⟩ := apBlock_strips (n := n) (k := k) (J := J) y hJB hL
    have hdis : Pairwise fun i j : {i // color i = j} => r i ≤ l j ∨ r j ≤ l i := by
      intro i i' hii'
      have hi : i.val.val % J = j.val := congrArg Fin.val i.property
      have hi' : i'.val.val % J = j.val := congrArg Fin.val i'.property
      exact hsep j (i := ⟨i.val, hi⟩) (j := ⟨i'.val, hi'⟩)
        (fun h => hii' (Subtype.ext (congrArg (fun w : {i : Fin k // i.val % J = j.val} => w.val)
        h)))
    have hI := iIndepFun_apertureBallTime F P hP
      (fun i : {i // color i = j} => z i.val.castSucc) (fun i => z i.val.succ) (B * L)
      (fun i => l i) (fun i => r i) (fun i => hl i) (fun i => hr i) hdis
    let f (i : {i // color i = j}) (t : ℝ≥0∞) : ℝ :=
      max 0 ((t.toReal - N i) / (G * Q))
    have hf (i : {i // color i = j}) : Measurable (f i) := by unfold f; fun_prop
    exact hI.comp f hf
  have hX (i : Fin k) (q : ℕ) (hq : 0 < q) :
      P {ω | (q : ℝ) < X i ω} ≤ ENNReal.ofReal (K * Real.exp (-((J : ℝ) * q))) := by
    have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hav := one_le_mul_of_one_le_of_one_le ha hq₁
    have hm := hrestr (z i.castSucc) (z i.succ) L (N i) Q (by linarith only [hL]) (by positivity)
      hQ (hb i).2.2.2.2.2.1 (fun _ hv => apBlock_piece_free_tail F P hP μ t₀ A hA htail y hL ht
      hnear i hv)
      (a * q) hav
    refine (measure_mono ?_).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      change (q : ℝ) < max 0 (((T i ω).toReal - N i) / (G * Q)) at hω
      rw [lt_max_iff, or_iff_right (not_lt.mpr (zero_le_one.trans hq₁)),
        lt_div_iff₀ (mul_pos hG (zero_lt_one.trans_le hQ))] at hω
      change H * Q * (a * q) < (T i ω).toReal - N i
      rwa [show H * Q * (a * q) = (q : ℝ) * (G * Q) by dsimp [G]; ring]
    · have he : c * (a * q) = (J : ℝ) * q + c * q := by dsimp [a]; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (le_add_of_nonneg_right (by positivity)))) (zero_le_one.trans hK)
  have hs := hsum P k X 1 K zero_lt_one hK (fun _ _ => le_max_left _ _)
    (fun q => by simpa only [one_mul] using apBlock_discrete_joint P hJ color X hind K hK hX q)
    (M * k)
  refine (measure_mono ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    have hT (i : Fin k) : (passageTime ω (z i.castSucc) (z i.succ) : ℝ) ≤ (T i ω).toReal := by
      have hfin : T i ω < ⊤ := apertureBallTime_lt_top
        ((hb i).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hB (by linarith only [hL]))) ω
      simpa only [ENNReal.coe_toReal] using
        ENNReal.toReal_mono hfin.ne (passageTime_le_apertureBallTime (z i.castSucc) (z i.succ) (B *
        L) ω)
    have hpass := (apBlock_passage_sum ω z).trans (Finset.sum_le_sum (fun i _ => hT i))
    rw [show z 0 = 0 from apBlock_vertex_zero y,
      show z (Fin.last k) = vtx n y from apBlock_vertex_last y hk.ne'] at hpass
    have hnorm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2.2.2.2.2.2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hscale : (k : ℝ) * L = n := by
      dsimp [L]
      rw [mul_comm, div_mul_cancel₀ _ hk']
    rw [mul_add, ← mul_assoc, hscale] at hnorm
    have hx (i : Fin k) : (T i ω).toReal ≤ N i + G * Q * X i ω := by
      have hh := le_max_right 0 (((T i ω).toReal - N i) / (G * Q))
      have hh' := (div_le_iff₀ (mul_pos hG (zero_lt_one.trans_le hQ))).mp hh
      linarith only [hh']
    have hsum' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum'
    have hround := le_mul_of_one_le_right (mul_nonneg hE (Nat.cast_nonneg k)) hQ
    change (G * M + E) * (k : ℝ) * Q < _ at hω
    change M * (k : ℝ) < ∑ i, X i ω
    apply (lt_of_mul_lt_mul_left ?_ (mul_nonneg hG.le (zero_le_one.trans hQ)))
    nlinarith only [hpass, hnorm, hsum', hround, hω]
  · have hDK : 0 < D₂ * K := by positivity
    rw [← Real.exp_log hDK, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, div_one, one_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD₁.le
    have hm : d * M = |Real.log (D₂ * K)| + 1 := by dsimp [M]; field_simp
    rw [← mul_assoc, hm]
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (Real.log (D₂ * K))) (Nat.cast_nonneg k)]

/-- The upper block deviation at a real scale, using the uniform aperture estimate. -/
theorem exists_measure_aperture_upper_real_blocks_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t₀ A : ℝ) (ht₀ : |t₀| ≤ 1) (hA : 0 < A)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v))) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ) (y : ℤ) (s : ℝ), 10 ≤ s → s ≤ n →
        |(y : ℝ) / n - t₀| ≤ s ^ (-(1 : ℝ) / 3) →
        P {ω | C * ((n : ℝ) / s) * s ^ ((1 : ℝ) / 3) <
          (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)} ≤
            ENNReal.ofReal (K * Real.exp (-(c * ((n : ℝ) / s)))) := by
  obtain ⟨C, K, c, hC, hK, hc, hbound⟩ :=
    exists_measure_aperture_upper_equal_pieces_le F hW P hP μ t₀ A hA htail
  refine ⟨2 * C, K, c / 2, by positivity, hK, by positivity, ?_⟩
  intro n y s hs hsn hnear
  have hs₀ : 0 < s := by linarith only [hs]
  let r := (n : ℝ) / s
  let k := ⌊r⌋₊
  let L : ℝ := (n : ℝ) / k
  have hr : 1 ≤ r := (one_le_div hs₀).mpr hsn
  have hr₀ := zero_le_one.trans hr
  have hk : 0 < k := Nat.floor_pos.mpr hr
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkr : (k : ℝ) ≤ r := Nat.floor_le hr₀
  have hrk : r ≤ 2 * (k : ℝ) := by
    linarith only [Nat.lt_floor_add_one r, hk₁]
  have hL₁ : s ≤ L := by
    apply (le_div_iff₀ hk₀).mpr
    rw [mul_comm s (k : ℝ)]
    exact (le_div_iff₀ hs₀).mp hkr
  have hL₂ : L ≤ 2 * s := by
    apply (div_le_iff₀ hk₀).mpr
    have hh := (div_le_iff₀ hs₀).mp hrk
    convert hh using 1; ring
  have hpow : s ^ (-(1 : ℝ) / 3) ≤ (1 / 2 * L) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos
      (mul_pos (by norm_num) (hs₀.trans_le hL₁)) (by linarith only [hL₂]) (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by
    norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : -(-(1 : ℝ) / 3) ≤ 1)).trans_eq (Real.rpow_one _)
  have hnear' : |(y : ℝ) / n - t₀| ≤ 2 * L ^ (-(1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    exact (hnear.trans hpow).trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
  have hsSmall : s ^ (-(1 : ℝ) / 3) ≤ 1 / 2 := by
    have hh : (8 : ℝ) ^ (-(1 : ℝ) / 3) = 1 / 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    rw [← hh]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith only [hs]) (by norm_num)
  have ht : |(y : ℝ) / n| ≤ 3 / 2 := by
    have hh := abs_sub_le ((y : ℝ) / n) t₀ 0
    simp only [sub_zero] at hh
    linarith only [hh, ht₀, hnear, hsSmall]
  refine (measure_mono ?_).trans ((hbound n k y hk (hs.trans hL₁) ht hnear').trans ?_)
  · intro ω hω
    have hQ : L ^ ((1 : ℝ) / 3) ≤ 2 * s ^ ((1 : ℝ) / 3) := by
      calc
        _ ≤ (2 * s) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hL₂ (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) hs₀.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one _)
    have hthreshold : C * (k : ℝ) * L ^ ((1 : ℝ) / 3) ≤ 2 * C * r * s ^ ((1 : ℝ) / 3) := by
      calc
        _ ≤ (C * r) * (2 * s ^ ((1 : ℝ) / 3)) := by gcongr
        _ = _ := by ring
    exact hthreshold.trans_lt hω
  · apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
    exact neg_le_neg (by
      have hh := mul_le_mul_of_nonneg_left hrk hc.le
      linarith only [hh])

end FPPLattice
