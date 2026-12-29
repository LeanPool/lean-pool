/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
import LeanPool.FPPFluctuations.Lattice.ApLarge.Restricted
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.SumTail
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The large-tail-parameter upper deviation (aperture.tex, lines 429–449). -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private noncomputable def apLargeVertex (n : ℕ) (y : ℤ) (k : ℕ) (i : Fin (k + 1)) : Vertex 1 :=
  vtx ⌊(i : ℝ) * ((n : ℝ) / k)⌋ ⌊(i : ℝ) * ((y : ℝ) / k)⌋

private theorem apLarge_floor_step (s : ℝ) (i : ℕ) :
    |(⌊((i : ℝ) + 1) * s⌋ : ℝ) - (⌊(i : ℝ) * s⌋ : ℝ) - s| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · linarith only [Int.lt_floor_add_one (((i : ℝ) + 1) * s), Int.floor_le ((i : ℝ) * s)]
  · linarith only [Int.floor_le (((i : ℝ) + 1) * s), Int.lt_floor_add_one ((i : ℝ) * s)]

private theorem apLarge_vertex_zero {n k : ℕ} (y : ℤ) :
    apLargeVertex n y k 0 = 0 := by
  simp [apLargeVertex, vtx]
  rfl

private theorem apLarge_vertex_last {n k : ℕ} (y : ℤ) (hk : k ≠ 0) :
    apLargeVertex n y k (Fin.last k) = vtx n y := by
  change vtx ⌊(k : ℝ) * ((n : ℝ) / k)⌋ ⌊(k : ℝ) * ((y : ℝ) / k)⌋ = _
  rw [mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0),
    mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0),
    ← Int.cast_natCast n, Int.floor_intCast, Int.floor_intCast]

private theorem apLarge_pt2_add (a b c d : ℝ) :
    pt2 a b + pt2 c d = pt2 (a + c) (b + d) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

private theorem apLarge_norm_le (μ : PtNorm 1) {L t a b : ℝ} (hL : 0 ≤ L)
    (ha : |a - L| ≤ 1) (hb : |b - L * t| ≤ 1) :
    μ.val (pt2 a b) ≤ L * slopeCost μ t + (μ.val (pt2 1 0) + μ.val (pt2 0 1)) := by
  have he : pt2 a b = L • pt2 1 t + (a - L) • pt2 1 0 + (b - L * t) • pt2 0 1 := by
    simp only [apGeom_pt2_smul, apLarge_pt2_add, mul_one, mul_zero, add_zero, add_sub_cancel]
  rw [he]
  refine (map_add_le_add _ _ _).trans ?_
  have h := add_le_add_left (map_add_le_add μ.val (L • pt2 1 t) ((a - L) • pt2 1 0))
    (μ.val ((b - L * t) • pt2 0 1))
  refine h.trans ?_
  simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hL, slopeCost]
  linarith only [mul_le_of_le_one_left (apply_nonneg μ.val (pt2 1 0)) ha,
    mul_le_of_le_one_left (apply_nonneg μ.val (pt2 0 1)) hb]

private theorem apLarge_pair_factor {k : ℕ} (hk : 2 ≤ k) {r w : ℝ}
    (hr : 0 < r) (hrk : r ≤ 2 / (k : ℝ)) (hw : |w| ≤ r) :
    aperturePairFactor r w ≤ 6 / (k : ℝ) ^ ((1 : ℝ) / 3) := by
  have hk₂ : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by positivity
  have hr₁ : r ≤ 1 := hrk.trans ((div_le_iff₀ hk₀).2 (by simpa using hk₂))
  have hpow (a : ℝ) (ha : 0 ≤ a) : r ^ a ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hr.le hr₁ ha
  have hprod : r ^ (-(1 : ℝ) / 15) * |w| ^ ((3 : ℝ) / 5) ≤ r ^ ((8 : ℝ) / 15) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [← Real.rpow_add hr]
    norm_num
  have ha : r ^ ((8 : ℝ) / 15) ≤ r ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
  have hc : r ^ ((1 : ℝ) / 3) ≤ 2 / (k : ℝ) ^ ((1 : ℝ) / 3) := calc
    _ ≤ (2 / (k : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hr.le hrk (by norm_num)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 3) / (k : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.div_rpow (by norm_num) hk₀.le _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hk₀.le _)
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 : ℝ) / 3 ≤ 1))
  unfold aperturePairFactor
  rw [max_eq_left (hpow _ (by norm_num)), max_eq_left (hpow _ (by norm_num)), mul_one, mul_one]
  rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_div_assoc]
  linarith only [ha, hc, hprod]

private theorem apLarge_chord_bounds (μ : PtNorm 1) {n k : ℕ} (y : ℤ)
    (c : ApertureChart) (hn : c.length = n) (ht : c.slope = (y : ℝ) / n)
    (hk : 2 ≤ k) (hL : 10 ≤ (n : ℝ) / k) (hs : |c.slope| ≤ 3 / 2)
    (hw : 6 * (k : ℝ) ≤ c.width μ) (i : Fin k) :
    let x := apLargeVertex n y k i.castSucc
    let z := apLargeVertex n y k i.succ
    x.1 < z.1 ∧ |(vtxY z : ℝ) - vtxY x| ≤ 2 * ((z.1 : ℝ) - x.1) ∧
      (l1Dist x z : ℝ) ≤ 6 * ((n : ℝ) / k) ∧
      μ.val (point z - point x) ≤ ((n : ℝ) / k) * slopeCost μ c.slope +
        (μ.val (pt2 1 0) + μ.val (pt2 0 1)) ∧
      aperturePairFactor (c.coords μ z - c.coords μ x).1
        (c.coords μ z - c.coords μ x).2 ≤ 6 / (k : ℝ) ^ ((1 : ℝ) / 3) := by
  dsimp only
  let L : ℝ := (n : ℝ) / k
  let x := apLargeVertex n y k i.castSucc
  let z := apLargeVertex n y k i.succ
  let a := (z.1 : ℝ) - x.1
  let b := (vtxY z : ℝ) - vtxY x
  have hn₀ : 0 < (n : ℝ) := hn ▸ c.length_pos
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hLy : L * c.slope = (y : ℝ) / k := by
    dsimp only [L]
    rw [ht]
    field_simp
  have ha : |a - L| ≤ 1 := by
    simpa only [a, z, x, apLargeVertex, vtx, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, L]
      using apLarge_floor_step L i.val
  have hb : |b - L * c.slope| ≤ 1 := by
    rw [hLy]
    simpa only [b, z, x, apLargeVertex, vtx, vtxY, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      using apLarge_floor_step ((y : ℝ) / k) i.val
  have ha₀ : 0 < a := by
    linarith only [(abs_le.mp ha).1, hL]
  have hax : x.1 < z.1 := by
    exact_mod_cast (sub_pos.mp ha₀)
  have hab : |b| ≤ 2 * a := by
    have hh := abs_sub_abs_le_abs_sub b (L * c.slope)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L)] at hh
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ L)
    linarith only [hh, hb, hmul, (abs_le.mp ha).1, hL]
  have hdist : (l1Dist x z : ℝ) = a + |b| := by
    have h := congrArg (fun q : ℤ => (q : ℝ)) (l1Dist_eq z x)
    rw [l1Dist_comm z x, Fin.sum_univ_one, Int.cast_add, Int.cast_abs, Int.cast_abs,
      Int.cast_sub, Int.cast_sub, abs_of_nonneg ha₀.le] at h
    exact h
  refine ⟨hax, hab, ?_, ?_, ?_⟩
  · rw [hdist]
    linarith only [hab, (abs_le.mp ha).2, hL]
  · rw [aperture_point_sub]
    exact apLarge_norm_le μ (by positivity) ha hb
  · rw [aperture_coords_sub_fst, aperture_coords_sub_snd]
    change aperturePairFactor (a / c.length) ((b - c.slope * a) / c.width μ) ≤ _
    have hl : c.length = (k : ℝ) * L := by
      rw [hn, show (k : ℝ) * L = n by dsimp [L]; field_simp]
    have hupper : a / c.length ≤ 2 / (k : ℝ) := by
      rw [hl, mul_comm (k : ℝ) L, ← div_div]
      apply div_le_div_of_nonneg_right _ hk₀.le
      exact (div_le_iff₀ (by positivity : 0 < L)).2 (by linarith only [(abs_le.mp ha).2, hL])
    have hlow : 1 / (2 * (k : ℝ)) ≤ a / c.length := by
      rw [hl, mul_comm (k : ℝ) L, show a / (L * (k : ℝ)) = a / L / k by rw [div_div],
        show 1 / (2 * (k : ℝ)) = 1 / 2 / k by rw [div_div]]
      apply div_le_div_of_nonneg_right _ hk₀.le
      exact (le_div_iff₀ (by positivity : 0 < L)).2
        (by linarith only [(abs_le.mp ha).1, hL])
    apply apLarge_pair_factor hk (div_pos ha₀ c.length_pos) hupper
    rw [abs_div, abs_of_pos (c.width_pos μ)]
    refine (div_le_div_of_nonneg_right (b := 3) ?_ (c.width_pos μ).le).trans
      ((div_le_iff₀ (c.width_pos μ)).2 ?_ |>.trans hlow)
    · have h := abs_add_le (b - L * c.slope) (L * c.slope - c.slope * a)
      rw [sub_add_sub_cancel] at h
      rw [show L * c.slope - c.slope * a = c.slope * -(a - L) by ring, abs_mul, abs_neg] at h
      have hh := mul_le_mul hs ha (abs_nonneg _) (by norm_num : 0 ≤ (3 : ℝ) / 2)
      linarith only [h, hb, hh]
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
      linarith only [hw]

private theorem apLarge_passage_sum (ω : Config 1) {k : ℕ} (z : Fin (k + 1) → Vertex 1) :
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

private theorem apLarge_color_gap {k J : ℕ} (i j : Fin k)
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

private theorem apLarge_strips {n k J : ℕ} (y : ℤ) {B : ℝ}
    (hJB : 2 * B + 5 ≤ (J : ℝ)) (hL : 10 ≤ (n : ℝ) / k) :
    let L : ℝ := (n : ℝ) / k
    let x (i : Fin k) := apLargeVertex n y k i.castSucc
    let a (i : Fin k) := ⌊((x i).1 : ℝ) - B * L⌋ - 1
    let b (i : Fin k) := ⌈((x i).1 : ℝ) + B * L⌉ + 1
    (∀ i, (a i : ℝ) < ((x i).1 : ℝ) - B * L) ∧
      (∀ i, ((x i).1 : ℝ) + B * L < (b i : ℝ)) ∧
      ∀ c : Fin J, Pairwise fun i j : {i : Fin k // i.val % J = c.val} =>
        b i ≤ a j ∨ b j ≤ a i := by
  dsimp only
  let L : ℝ := (n : ℝ) / k
  let x (i : Fin k) := apLargeVertex n y k i.castSucc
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
    have hgap := apLarge_color_gap i j hij hc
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
private theorem apLarge_joint_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k J : ℕ} (hJ : 0 < J) (color : Fin k → Fin J) (X : Fin k → Ω → ℝ)
    (hind : ∀ c, iIndepFun (fun i : {i // color i = c} => X i) P)
    (u v : Fin k → ℝ)
    (hmarg : ∀ i, 0 < u i → P {ω | u i < X i ω} ≤ ENNReal.ofReal (Real.exp (-(v i)))) :
    P {ω | ∀ i, 0 < u i → u i < X i ω} ≤
      ENNReal.ofReal (∏ i, if 0 < u i then (Real.exp (-(v i))) ^ (1 / (J : ℝ)) else 1) := by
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
      rw [← Finset.prod_filter]
      simp only [← Real.exp_mul, ← Real.exp_sum]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul, mul_one_div, neg_le_neg_iff]
      exact hc

private noncomputable def apLargeRate (k : ℕ) (u : ℝ) : ℝ :=
  min (((k : ℝ) ^ ((1 : ℝ) / 3) * u) ^ ((10 : ℝ) / 7)) ((k : ℝ) ^ ((1 : ℝ) / 3) * u)

private theorem apLargeRate_pos {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    0 < apLargeRate k u := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold apLargeRate
  exact lt_min (by positivity) (by positivity)

private theorem apLargeRate_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    apLargeRate k u ≤ apLargeRate k v := by
  have h := mul_le_mul_of_nonneg_left huv
    (Real.rpow_nonneg (Nat.cast_nonneg k) ((1 : ℝ) / 3))
  exact min_le_min (Real.rpow_le_rpow (by positivity) h (by norm_num)) h

private theorem apLarge_invert_rate (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    apertureCellTail (apLargeRate k u) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) * u := by
  let w := (k : ℝ) ^ ((1 : ℝ) / 3) * u
  have hw : 0 ≤ w := by dsimp [w]; positivity
  change max (min (w ^ ((10 : ℝ) / 7)) w ^ ((7 : ℝ) / 10)) (min (w ^ ((10 : ℝ) / 7)) w) ≤ w
  apply max_le _ (min_le_right _ _)
  refine (Real.rpow_le_rpow (le_min (by positivity) hw) (min_le_left _ _)
    (by norm_num : 0 ≤ (7 : ℝ) / 10)).trans_eq ?_
  rw [← Real.rpow_mul hw, show (10 : ℝ) / 7 * (7 / 10) = 1 by norm_num, Real.rpow_one]

-- Shifting before taking the positive part keeps the inverse exponent above the trial cutoff.
private noncomputable def apLargeClip (D a z : ℝ) : ℝ := min D (max 0 (z - a))

private theorem apLarge_clip_sum {k : ℕ} {D a : ℝ} (hD : 0 < D)
    (hka : (k : ℝ) * a ≤ D / 4) (z : Fin k → ℝ)
    (hz : 3 * D / 4 < ∑ i, z i) : D / 2 ≤ ∑ i, apLargeClip D a (z i) := by
  classical
  have hnon (i : Fin k) : 0 ≤ apLargeClip D a (z i) := le_min hD.le (le_max_left _ _)
  by_cases hh : ∃ i, D ≤ max 0 (z i - a)
  · obtain ⟨i, hi⟩ := hh
    refine (show D / 2 ≤ D by linarith only [hD]).trans ?_
    have he : apLargeClip D a (z i) = D := min_eq_left hi
    exact he.ge.trans (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i))
  · have hle (i : Fin k) : z i ≤ apLargeClip D a (z i) + a := by
      unfold apLargeClip
      rw [min_eq_right (not_le.mp (fun h => hh ⟨i, h⟩)).le]
      linarith only [le_max_right 0 (z i - a)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    linarith only [hka, hz, hsum]

private theorem apLarge_marginal {k : ℕ} (hk : 0 < k) {x A Q D a : ℝ}
    (P : Measure (Config 1)) (hA : 0 < A) (hx : 0 < x)
    (ha : 0 < a) (a₀ a₁ : Vertex 1) (R M N : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbad : P {ω | apertureBallTime a₀ R ω a₁ ≠ (passageTime ω a₀ a₁ : ℝ≥0∞)} ≤
      ENNReal.ofReal (C * Real.exp (-M)))
    (hpair : ∀ v : ℝ, 1 ≤ v →
      P {ω | A / (k : ℝ) ^ ((1 : ℝ) / 3) * apertureCellTail (v / x) <
        |((passageTime ω a₀ a₁ : ℝ) - N) / Q|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hv₀ : 1 ≤ x * apLargeRate k a) (hv₁ : x * apLargeRate k (D + a) ≤ M)
    {u : ℝ} (hu : 0 < u) :
    P {ω | u < apLargeClip D a (((apertureBallTime a₀ R ω a₁).toReal - N) / (Q * A))} ≤
      ENNReal.ofReal ((1 + C) * Real.exp (-(x * apLargeRate k u))) := by
  by_cases huD : u < D
  · let v := x * apLargeRate k (u + a)
    have hv : 1 ≤ v := hv₀.trans
      (mul_le_mul_of_nonneg_left (apLargeRate_mono k ha.le (by linarith only [hu])) hx.le)
    have hvM : v ≤ M := (mul_le_mul_of_nonneg_left
      (apLargeRate_mono k (by positivity) (add_le_add_left huD.le a)) hx.le).trans hv₁
    have huv : x * apLargeRate k u ≤ v :=
      mul_le_mul_of_nonneg_left (apLargeRate_mono k hu.le (by linarith only [ha])) hx.le
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hkpow := Real.rpow_pos_of_pos hk' ((1 : ℝ) / 3)
    have hprofile : A / (k : ℝ) ^ ((1 : ℝ) / 3) * apertureCellTail (v / x) ≤ A * (u + a) := by
      rw [show v / x = apLargeRate k (u + a) by dsimp [v]; field_simp]
      refine (mul_le_mul_of_nonneg_left (apLarge_invert_rate k (by positivity))
        (div_nonneg hA.le hkpow.le)).trans_eq ?_
      rw [← mul_assoc, div_mul_cancel₀ _ hkpow.ne']
    let E := {ω | apertureBallTime a₀ R ω a₁ ≠ (passageTime ω a₀ a₁ : ℝ≥0∞)}
    let G := {ω | A / (k : ℝ) ^ ((1 : ℝ) / 3) * apertureCellTail (v / x) <
      |((passageTime ω a₀ a₁ : ℝ) - N) / Q|}
    have hsub : {ω | u < apLargeClip D a (((apertureBallTime a₀ R ω a₁).toReal - N) / (Q * A))}
        ⊆ G ∪ E := by
      intro ω hω
      by_cases hE : ω ∈ E
      · exact Or.inr hE
      left
      have he : apertureBallTime a₀ R ω a₁ = (passageTime ω a₀ a₁ : ℝ≥0∞) := by
        exact not_not.mp hE
      have hr := hω.trans_le (min_le_right D _)
      rw [lt_max_iff, or_iff_right (not_lt.mpr hu.le), he, ENNReal.coe_toReal] at hr
      have hlt : A * (u + a) < ((passageTime ω a₀ a₁ : ℝ) - N) / Q := by
        rw [← div_div, lt_sub_iff_add_lt, lt_div_iff₀ hA] at hr
        simpa only [mul_comm A] using hr
      exact hprofile.trans_lt (hlt.trans_le (le_abs_self _))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hpair v hv) hbad).trans ?_))
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg hC (Real.exp_nonneg _)), add_mul,
      one_mul]
    exact ENNReal.ofReal_le_ofReal (add_le_add (Real.exp_le_exp.mpr (neg_le_neg huv))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (huv.trans hvM))) hC))
  · have he : {ω | u < apLargeClip D a (((apertureBallTime a₀ R ω a₁).toReal - N) / (Q * A))}
          = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun ω h => huD (h.trans_le (min_le_left _ _))
    rw [he, measure_empty]
    exact zero_le

private theorem apLarge_fixed_chords {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (μ : PtNorm 1) (n k J : ℕ) (y : ℤ) (c : ApertureChart)
    (hn : c.length = n) (ht : c.slope = (y : ℝ) / n)
    (hk : 2 ≤ k) (hJ : 0 < J) (B C β A d x : ℝ)
    (hB : 6 ≤ B) (hJB : 2 * B + 5 ≤ (J : ℝ)) (hC : 0 ≤ C)
    (hA : 0 < A) (hd : 0 < d) (hx : 0 < x)
    (hL : 10 ≤ (n : ℝ) / k) (hs : |c.slope| ≤ 3 / 2) (hw : 6 * (k : ℝ) ≤ c.width μ)
    (hround : (k : ℝ) * (μ.val (pt2 1 0) + μ.val (pt2 0 1)) ≤ d * c.Q / 4)
    (hbad : ∀ u v : Vertex 1, (l1Dist u v : ℝ) ≤ 6 * ((n : ℝ) / k) →
      P {ω | apertureBallTime u (B * ((n : ℝ) / k)) ω v ≠ (passageTime ω u v : ℝ≥0∞)} ≤
        ENNReal.ofReal (C * Real.exp (-(β * ((n : ℝ) / k)))))
    (hpair : ∀ u v : Vertex 1, u.1 < v.1 →
      |(vtxY v : ℝ) - vtxY u| ≤ 2 * ((v.1 : ℝ) - u.1) →
      ∀ p : ℝ, 1 ≤ p →
        P {ω | (A / 6) * apertureCellTail (p / x) *
          aperturePairFactor (c.coords μ v - c.coords μ u).1 (c.coords μ v - c.coords μ u).2 <
          |((passageTime ω u v : ℝ) - μ.val (point v - point u)) / c.Q|} ≤
            ENNReal.ofReal (Real.exp (-p)))
    (hv₀ : 1 ≤ x * apLargeRate k (d / A / (4 * (k : ℝ))))
    (hv₁ : x * apLargeRate k (d / A + d / A / (4 * (k : ℝ))) ≤ β * ((n : ℝ) / k)) :
    ∃ X : Fin k → Config 1 → ℝ, (∀ i ω, 0 ≤ X i ω) ∧
        (∀ u : Fin k → ℝ,
          P {ω | ∀ i, 0 < u i → u i < X i ω} ≤
            ENNReal.ofReal (∏ i, if 0 < u i then
              ((1 + C) * Real.exp (-(x * apLargeRate k (u i)))) ^ (1 / (J : ℝ)) else 1)) ∧
        {ω | d * c.Q < (passageTime ω 0 (vtx n y) : ℝ) - (n : ℝ) * slopeCost μ ((y : ℝ) / n)} ≤ᵐ[P]
          {ω | d / A / 2 ≤ ∑ i, X i ω} := by
  classical
  let L : ℝ := (n : ℝ) / k
  let R := B * L
  let D := d / A
  let a := D / (4 * (k : ℝ))
  have hk₀ : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hD : 0 < D := div_pos hd hA
  have ha : 0 < a := by dsimp [a]; positivity
  let z := apLargeVertex n y k
  let T (i : Fin k) (ω : Config 1) := apertureBallTime (z i.castSucc) R ω (z i.succ)
  let N (i : Fin k) := μ.val (point (z i.succ) - point (z i.castSucc))
  let Z (i : Fin k) (ω : Config 1) := ((T i ω).toReal - N i) / (c.Q * A)
  let X (i : Fin k) (ω : Config 1) := apLargeClip D a (Z i ω)
  let color (i : Fin k) : Fin J := ⟨i.val % J, Nat.mod_lt _ hJ⟩
  have hb (i : Fin k) := apLarge_chord_bounds μ y c hn ht hk hL hs hw i
  have hind : ∀ j, iIndepFun (fun i : {i // color i = j} => X i) P := by
    intro j
    let l (i : Fin k) := ⌊((z i.castSucc).1 : ℝ) - R⌋ - 1
    let r (i : Fin k) := ⌈((z i.castSucc).1 : ℝ) + R⌉ + 1
    obtain ⟨hl, hr, hsep⟩ := apLarge_strips (n := n) (k := k) (J := J) y hJB hL
    have hdis : Pairwise fun i j : {i // color i = j} => r i ≤ l j ∨ r j ≤ l i := by
      intro i i' hii'
      have hi : i.val.val % J = j.val := congrArg Fin.val i.property
      have hi' : i'.val.val % J = j.val := congrArg Fin.val i'.property
      exact hsep j (i := ⟨i.val, hi⟩) (j := ⟨i'.val, hi'⟩)
        (fun h => hii' (Subtype.ext (congrArg (fun w : {i : Fin k // i.val % J = j.val} =>
          w.val) h)))
    have hI := iIndepFun_apertureBallTime F P hP
      (fun i : {i // color i = j} => z i.val.castSucc) (fun i => z i.val.succ) R
      (fun i => l i) (fun i => r i) (fun i => hl i) (fun i => hr i) hdis
    let f (i : {i // color i = j}) (t : ℝ≥0∞) : ℝ :=
      apLargeClip D a ((t.toReal - N i) / (c.Q * A))
    have hf (i : {i // color i = j}) : Measurable (f i) := by
      unfold f apLargeClip
      fun_prop
    exact hI.comp f hf
  have hmarg (i : Fin k) (u : ℝ) (hu : 0 < u) :
      P {ω | u < X i ω} ≤ ENNReal.ofReal ((1 + C) * Real.exp (-(x * apLargeRate k u))) := by
    apply apLarge_marginal hk₀ P hA hx ha (z i.castSucc) (z i.succ)
      R (β * L) (N i) C hC (hbad _ _ (hb i).2.2.1) _ hv₀ hv₁ hu
    intro p hp
    refine (measure_mono ?_).trans (hpair _ _ (hb i).1 (hb i).2.1 p hp)
    intro ω hω
    change _ < |((passageTime ω (z i.castSucc) (z i.succ) : ℝ) - N i) / c.Q| at hω ⊢
    refine LE.le.trans_lt ?_ hω
    have hp₀ := apertureCellTail_nonneg (div_nonneg (zero_le_one.trans hp) hx.le)
    refine (mul_le_mul_of_nonneg_left (hb i).2.2.2.2 (mul_nonneg (div_nonneg hA.le (by norm_num))
      hp₀)).trans_eq ?_
    ring
  refine ⟨X, fun _ _ => le_min hD.le (le_max_left _ _), ?_, ?_⟩
  · intro u
    let v (i : Fin k) := x * apLargeRate k (u i) - Real.log (1 + C)
    have he (i : Fin k) : Real.exp (-(v i)) = (1 + C) * Real.exp (-(x * apLargeRate k (u i))) := by
      rw [show -(v i) = Real.log (1 + C) + -(x * apLargeRate k (u i)) by dsimp [v]; ring,
        Real.exp_add, Real.exp_log (by linarith only [hC])]
    simpa only [he] using apLarge_joint_tail P hJ color X hind u v
      (fun i hi => (hmarg i (u i) hi).trans_eq (congrArg ENNReal.ofReal (he i).symm))
  · filter_upwards [ae_cor_cost_ball_finite_and_timeIn_attained F hzero P hP] with ω hgeo hω
    have hfin (i : Fin k) : T i ω < ⊤ :=
      apertureBallTime_lt_top ((hb i).2.2.1.trans
        (mul_le_mul_of_nonneg_right hB (by linarith only [hL] : 0 ≤ L))) ω
    have hT (i : Fin k) : (passageTime ω (z i.castSucc) (z i.succ) : ℝ) ≤ (T i ω).toReal := by
      obtain ⟨γ, _, _, hγ⟩ := hgeo.2 (apertureBallEdges (z i.castSucc) R) _ _ (hfin i)
      change (walkCost ω γ : ℝ≥0∞) = T i ω at hγ
      rw [← hγ, ENNReal.coe_toReal]
      exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)
    have hpass := (apLarge_passage_sum ω z).trans (Finset.sum_le_sum (fun i _ => hT i))
    rw [show z 0 = 0 from apLarge_vertex_zero y,
      show z (Fin.last k) = vtx n y from apLarge_vertex_last y hk₀.ne'] at hpass
    have hnorm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2.2.2.1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm
    have hscale : (k : ℝ) * L = n := by dsimp [L]; field_simp
    rw [mul_add, ← mul_assoc, hscale, ht] at hnorm
    have hz : 3 * D / 4 < ∑ i, Z i ω := by
      simp only [Z, ← Finset.sum_div, Finset.sum_sub_distrib]
      apply (lt_div_iff₀ (mul_pos c.Q_pos hA)).2
      have he : 3 * D / 4 * (c.Q * A) = 3 * (d * c.Q) / 4 := by dsimp [D]; field_simp
      rw [he]
      change d * c.Q < _ at hω
      linarith only [hω, hpass, hnorm, hround]
    have hka : (k : ℝ) * a = D / 4 := by dsimp [a]; field_simp
    exact apLarge_clip_sum hD hka.le _ hz

/-- Upper part of the large-tail-parameter contradiction. -/
theorem apertureRecord_upper_ratio_tendsto_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hx : Tendsto S.x atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun j => (P {ω | d * S.Q j <
        (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
          (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j)}).toReal / Real.exp (-S.x j))
      atTop (𝓝 0) := by
  have hQ := apertureRecordQ_pos F hexp hzero P hP μ hμ t₀ S
  let c := S.chart hQ
  obtain ⟨_, _, hsizes⟩ := apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨hsmall, _, hslope, hQdiv, hwidth, _⟩ := hsizes S hQ
  obtain ⟨C₀, hC₀, hpair⟩ := exists_measure_aperture_pair_le F hexp hzero P hP μ hμ t₀ ht₀
    d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨B, C, β, hB, hC, hβ, hbad⟩ := exists_measure_apertureBallTime_ne_le F hW
  let A := 6 * C₀
  let D := d / A
  let J := ⌈2 * B + 5⌉₊ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := div_pos hd hA
  have hJ : 0 < J := Nat.succ_pos _
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hJB : 2 * B + 5 ≤ (J : ℝ) := (Nat.le_ceil _).trans (by dsimp [J]; push_cast; linarith)
  have hκ : 1 / (J : ℝ) ≤ 1 := (div_le_iff₀ hJr).2 (by
    simpa only [one_mul] using (show 1 ≤ (J : ℝ) by exact_mod_cast hJ))
  obtain ⟨rate₀, hrate₀, hsum⟩ := exists_measure_sum_ge_le_of_tail 1 (D / 2) (1 / (J : ℝ))
    zero_lt_one (half_pos hD) (one_div_pos.mpr hJr) hκ
  have hrateDiv : Tendsto (fun k : ℕ => rate₀ * (k : ℝ) ^ ((1 : ℝ) / 21)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 21)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hrate₀
  obtain ⟨k, hk, hrate⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hrateDiv.eventually_ge_atTop 2)).exists
  have hk₀ : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
  obtain ⟨K, hK, hsumk⟩ := hsum k (1 + C) (by omega) (by linarith only [hC])
  let a := D / (4 * (k : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hLdiv : Tendsto (fun j => (S.n j : ℝ) / k) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop).atTop_div_const hkR
  have hs : ∀ᶠ j in atTop, |(c j).slope| ≤ 3 / 2 :=
    (hslope.abs.eventually (gt_mem_nhds (show |t₀| < 3 / 2 by linarith only [ht₀]))).mono
      (fun _ hj => le_of_lt hj)
  have hv₀ := (hx.atTop_mul_const (apLargeRate_pos hk₀ ha)).eventually_ge_atTop 1
  have hv₁ : ∀ᶠ j in atTop,
      S.x j * apLargeRate k (D + a) ≤ β * ((S.n j : ℝ) / k) := by
    have hh := (hsmall.mul_const (apLargeRate k (D + a)))
    rw [zero_mul] at hh
    filter_upwards [hh.eventually (gt_mem_nhds (div_pos hβ hkR))]
      with j hj
    have hn' : 0 < (S.n j : ℝ) := (c j).length_pos
    change S.x j / (S.n j : ℝ) * apLargeRate k (D + a) < β / (k : ℝ) at hj
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn'] at hj
    convert hj.le using 1
    ring
  let E (j : ℕ) := {ω | d * S.Q j <
      (passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
        (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j)}
  have hprob : ∀ᶠ j in atTop, P (E j) ≤ ENNReal.ofReal
      (K * Real.exp (-(rate₀ * (k : ℝ) ^ ((1 : ℝ) / 21) * S.x j))) := by
    filter_upwards [hLdiv.eventually_ge_atTop 10, hs, hwidth.eventually_ge_atTop (6 * (k : ℝ)),
      hQdiv.eventually_ge_atTop ((k : ℝ) * (μ.val (pt2 1 0) + μ.val (pt2 0 1)) * 4 / d),
      hpair S hQ, hv₀, hv₁] with j hLj hsj hwj hQj hpj hv₀j hv₁j
    have hround : (k : ℝ) * (μ.val (pt2 1 0) + μ.val (pt2 0 1)) ≤ d * (c j).Q / 4 := by
      have hh := (div_le_iff₀ hd).mp hQj
      linarith only [hh]
    have hcoeff : A / 6 = C₀ := by dsimp [A]; ring
    obtain ⟨X, hX, htail, hsub⟩ := apLarge_fixed_chords F hP hW.2 μ (S.n j) k J (S.y j) (c j)
      rfl rfl hk hJ B C β A d (S.x j) hB hJB hC.le hA hd (zero_lt_one.trans_le (S.one_le_x j))
      hLj hsj hwj hround (fun u v hv => hbad P hP u v _ (by positivity) hv)
      (by simpa only [hcoeff] using hpj) hv₀j hv₁j
    refine (measure_mono_ae hsub).trans (hsumk P k X (S.x j) (by rw [one_mul]) (S.one_le_x j) hX ?_)
    intro u _
    exact htail u
  have hbound : ∀ᶠ j in atTop, (P (E j)).toReal / Real.exp (-S.x j) ≤
      K * Real.exp (-S.x j) := by
    filter_upwards [hprob] with j hj
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    apply (div_le_iff₀ (Real.exp_pos _)).2
    refine hh.trans ?_
    rw [mul_assoc K, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
    have he := mul_le_mul_of_nonneg_right hrate (zero_le_one.trans (S.one_le_x j))
    linarith only [he]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall (fun _ => by positivity)) hbound
  simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp hx)).const_mul K

end FPPLattice
