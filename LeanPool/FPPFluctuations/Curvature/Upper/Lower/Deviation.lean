/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Cover
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Extension
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Grid
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Reflection
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Scale
import LeanPool.FPPFluctuations.Curvature.Upper.Lower.Short
import LeanPool.FPPFluctuations.Curvature.Upper.Large.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Record.Core
import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Estimates
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Large negative deviations of records from disjoint cheap pieces (pl:968–981). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem upperLower_union_bound {ι : Type*} [Fintype ι]
    (P : Measure (Config 1)) (E : ι → Set (Config 1)) {D : ℝ}
    (hE : ∀ i, P (E i) ≤ ENNReal.ofReal D) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * D) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : ι, ENNReal.ofReal D := tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem upperLower_prefactor {D x : ℝ} (hx : 2 * D ≤ x) :
    D * Real.exp (-(2 * x)) ≤ Real.exp (-x) / 2 := by
  have hh : D ≤ Real.exp x / 2 := by
    linarith only [hx, Real.add_one_le_exp x]
  calc
    _ ≤ (Real.exp x / 2) * Real.exp (-(2 * x)) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

private theorem upperLower_absorb_marginal {C v : ℝ} (hv : 2 * (C + 1) ≤ v) :
    C * Real.exp (-v) ≤ Real.exp (-(v / 2)) := by
  have hc : C ≤ Real.exp (v / 2) := by
    linarith only [hv, Real.add_one_le_exp (v / 2)]
  calc
    _ ≤ Real.exp (v / 2) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem upper_lower_cell_bound {n t w h H δ : ℝ}
    (hδ' : 2 * δ ≤ 1) (hh : 0 < h) (hh' : h ≤ δ / 200) :
    let B : ℤ := ⌈H / h⌉ + 1
    let J := H + 3
    ∀ {i : ScLargeLowerCell B} {p : Vertex 1}, p ∈ scLargeLowerCell n t w h i →
      max |scCoordR n p| |scCoordY t w p| ≤ J := by
  intro B J i p hp
  have hB (j : Finset.Icc (-B) B) : |(j.val : ℝ)| ≤ (B : ℝ) := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp j.property))
  have hceil : (B : ℝ) ≤ H / h + 2 := by
    dsimp [B]
    push_cast
    linarith only [Int.ceil_lt_add_one (H / h)]
  have hc (j : Finset.Icc (-B) B) : |h * (j.val : ℝ)| ≤ H + 2 * h := by
    rw [abs_mul, abs_of_pos hh]
    have hprod := mul_le_mul_of_nonneg_left ((hB j).trans hceil) hh.le
    rwa [mul_add, mul_div_cancel₀ _ hh.ne', mul_comm h 2] at hprod
  rw [max_le_iff]
  obtain ⟨hp₁, hp₂⟩ := hp
  constructor
  · have herr := (abs_sub_abs_le_abs_sub _ _).trans hp₁
    change _ - |h * (i.1.val : ℝ)| ≤ _ at herr
    dsimp only [J]
    linarith only [herr, hc i.1, hh', hδ']
  · have herr := (abs_sub_abs_le_abs_sub _ _).trans hp₂
    change _ - |h * (i.2.val : ℝ)| ≤ _ at herr
    dsimp only [J]
    linarith only [herr, hc i.2, hh', hδ']

private theorem upper_lower_marginal_constant {C : ℝ} (hC : 0 < C) :
    let b₀ := min 1 (1 / (5 * C))
    0 < b₀ ∧ b₀ ≤ 1 ∧ 5 * C * b₀ ≤ 1 := by
  intro b₀
  have hb₀ : 0 < b₀ := lt_min zero_lt_one (by positivity)
  have hb₀' : b₀ ≤ 1 := min_le_left _ _
  have hbC : 5 * C * b₀ ≤ 1 := by
    simpa only [mul_comm (5 * C), div_mul_cancel₀ _ (show 5 * C ≠ 0 by positivity)] using
      mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (5 * C))) (show 0 ≤ 5 * C by positivity)
  exact ⟨hb₀, hb₀', hbC⟩

private theorem upper_lower_grid_index {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ≤ c * (k : ℝ) ^ (ρ / 2) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 /
      c))
  let k := max k₀ 2
  have hk₂ : 2 ≤ k := le_max_right _ _
  have hrate : 2 ≤ c * (k : ℝ) ^ (ρ / 2) := by
    have h := (div_le_iff₀ hc).mp (hk₀ k (le_max_left _ _))
    simpa only [Function.comp_apply, mul_comm] using h
  exact ⟨k, hk₂, hrate⟩

private theorem upper_lower_transverse_norm_pos (μ : PtNorm 1) : 0 < μ.1 (pt2 0 1) := by
  apply lt_of_le_of_ne (apply_nonneg _ _)
  intro he
  have hh := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.2 _ he.symm)
  change (1 : ℝ) = 0 at hh
  exact one_ne_zero hh

private theorem upper_lower_wide_parameter {H : ℝ} (hH : 0 ≤ H) :
    let ε₀ := 1 / (4 * (H + 3))
    0 < ε₀ ∧ ε₀ * (2 * (H + 3)) ≤ 1 / 2 := by
  intro ε₀
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₃ : ε₀ * (2 * (H + 3)) ≤ 1 / 2 := by
    dsimp [ε₀]
    field_simp
    linarith only [hH]
  exact ⟨hε₀, hε₃⟩

private theorem upper_lower_linear_scale (μ : PtNorm 1) {n : ℕ} {A x t ρ q Cw w Q : ℝ}
    (hn : 1 ≤ n) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ht : |t| ≤ 1)
    (hq : 0 < q) (hZ : 1 ≤ A * x) (hw : 0 < w) (hwC : w ≤ Cw * n)
    (hQlow : q * (A * x) ^ 2 * (n : ℝ) ^ ρ ≤ Q)
    (hQdef : Q = envelopeB μ ρ (A * x) n t) (hwdef : w = scWidth μ n t Q) :
    let W := max 1 Cw
    let L := μ.1 (pt2 0 1)
    w ≤ W * n ∧ Q ≤ max Cw (L * W) * n ∧ q * A * x ≤ Q := by
  intro W L
  let Z := A * x
  have hL : 0 ≤ L := apply_nonneg _ _
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans_le hnR
  have hwW : w ≤ W * n := hwC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le)
  obtain ⟨_, _, hWidth⟩ := scWidth_bounds μ hρ hρ'.le
  have hpbound := (hWidth n Z t hn hZ (ht.trans (by norm_num))).2.2.2
  rw [← hQdef, ← hwdef] at hpbound
  have hQw : Q ≤ L * w := by
    apply (div_le_iff₀ hw).mp
    linarith only [hpbound, abs_nonneg (symmSecant μ t (w / n))]
  have hQlin : Q ≤ max Cw (L * W) * n := calc
    _ ≤ L * w := hQw
    _ ≤ L * W * n := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwW hL
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le
  have hqAx : q * A * x ≤ Q := calc
    _ = q * Z := mul_assoc _ _ _
    _ ≤ q * Z ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hZ (by decide : 2 ≠ 0)) hq.le
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hnR hρ.le)).trans hQlow
  exact ⟨hwW, hQlin, hqAx⟩

private theorem upper_lower_small_cutoffs {N n : ℕ} {x Q V α weight gap : ℝ}
    (hN : 1 ≤ (N : ℝ)) (hn' : 0 < (n : ℝ)) (hx₁ : 1 ≤ x)
    (hV : 0 < V) (hw : 0 < weight) :
    let η₀ := min (1 / (N : ℝ)) (min (gap / weight) (α / V))
    x ≤ η₀ * n → Q ≤ η₀ * n → N ≤ n ∧ V * x ≤ α * n ∧ Q * weight ≤ gap * n := by
  intro η₀ hxsmall hQsmall
  have hnN : N ≤ n := by
    have h := hx₁.trans (hxsmall.trans (mul_le_mul_of_nonneg_right (min_le_left (1 / (N : ℝ)) _)
      hn'.le))
    rw [one_div_mul_eq_div, le_div_iff₀ (zero_lt_one.trans_le hN), one_mul] at h
    exact_mod_cast h
  have hrateBack : V * x ≤ α * n := by
    have hh : x ≤ α / V * n := hxsmall.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hn'.le)
    have hm := mul_le_mul_of_nonneg_left hh hV.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hV.ne'] at hm
  have hQback : Q * weight ≤ gap * n := by
    have hh := hQsmall.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hn'.le)
    have hm := mul_le_mul_of_nonneg_right hh hw.le
    rwa [mul_right_comm, div_mul_cancel₀ _ hw.ne'] at hm
  exact ⟨hnN, hrateBack, hQback⟩

private theorem upper_lower_tilt_bounds (μ : PtNorm 1) {n w Q t b : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q)
    (heq : n * secondDiff μ t (w / n) = Q)
    (hb : ∀ s, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) (cap : Bool) :
    let tilt := if cap then symmSecant μ t (w / n) else b
    (if cap then tilt = symmSecant μ t (w / n)
      else ∀ s, slopeCost μ t + tilt * (s - t) ≤ slopeCost μ s) ∧ |tilt - b| ≤ Q / w := by
  cases cap
  · refine ⟨hb, ?_⟩
    change |b - b| ≤ Q / w
    rw [sub_self, abs_zero]
    positivity
  · refine ⟨rfl, ?_⟩
    have h := abs_symmSecant_sub_le μ (div_pos hw hn) hb
    rwa [div_div_eq_mul_div, mul_comm _ n, heq] at h

private theorem upper_lower_path_cover (P : Measure (Config 1)) (μ : PtNorm 1)
    {n k M : ℕ} {y : ℤ} {D Q w h loss : ℝ} (Back : Set (Config 1)) (tilt : Bool → ℝ)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hn' : 0 < (n : ℝ)) (hw : 0 < w) (hQ : 0 < Q)
    (hh : 0 < h) (hloss : 0 ≤ loss) (hmass : (M : ℝ) * k * loss ≤ 1 / 8)
    (hMbig' : 27 + D ≤ (M : ℝ) / 10)
    (hnstep : 1 ≤ (n : ℝ) * ((1 / (k : ℝ)) / 10)) (hwstep : 2 ≤ w * ((1 / (k : ℝ)) / 10))
    (hδ' : 2 * (1 / (k : ℝ)) ≤ 1) (ht₂ : |(y : ℝ) / n| ≤ 2)
    (hae : ∀ᵐ ω ∂P, ∀ u v : Vertex 1, ∃ γ : (latticeGraph 1).Walk u v,
      γ.IsPath ∧ walkCost ω γ = passageTime ω u v) :
    let t := (y : ℝ) / n
    let δ := 1 / (k : ℝ)
    let η := δ / 40
    let H : ℝ := 2 * (M : ℝ) + 2
    let J := H + 3
    let Dback := 12 * (1 + H) + 1
    let B : ℤ := ⌈H / h⌉ + 1
    let I := (ScLargeLowerCell B × ScLargeLowerCell B) ⊕ ScLargeLowerList (M * k) B
    let Events : I → Set (Config 1) :=
      Sum.elim (fun ij => scLargeLowerRemainderBad μ n t w Q (tilt true) H D
        (scLargeLowerCell n t w h ij.1) (scLargeLowerCell n t w h ij.2))
        (scLargeLowerListEvent μ n t w Q h δ loss k M tilt)
    (∀ {ω : Config 1}, ω ∉ Back → ∀ {p z : Vertex 1},
      max |scCoordR n p| |scCoordY t w p| ≤ J → max |scCoordR n z| |scCoordY t w z| ≤ J →
      max |scCoordR n (z - p)| |scCoordY t w (z - p)| ≤ J → scCoordR n (z - p) ≤ -η →
        Dback ≤ ((passageTime ω p z : ℝ) - scLinear μ t (tilt true) (z - p)) / Q) →
    P {ω | (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t < -(Q / 4)} ≤
      P ((⋃ i, Events i) ∪ Back) := by
  intro t δ η H J Dback B I Events hGood
  have hH : 0 ≤ H := by dsimp [H]; positivity
  apply measure_mono_ae
  filter_upwards [hae] with ω hgeo hω
  by_cases hback : ω ∈ Back
  · exact Or.inr hback
  obtain ⟨γ, hγ, hcost⟩ := hgeo 0 (vtx n y)
  have hcheap : (CurvatureVariance.walkCost ω γ : ℝ) < (n : ℝ) * slopeCost μ t - Q / 4 := by
    rw [hcost]
    exact lt_sub_iff_add_lt.mpr (by linarith only [show
      (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t < -(Q / 4) from hω])
  have hh' := upperLower_cover μ γ hγ hk hM hn' hw hQ hh hloss hmass
    hMbig' tilt hnstep hwstep ht₂ ?_ hcheap
  · apply Or.inl
    rw [mem_iUnion]
    rcases hh' with ⟨i, j, hij⟩ | ⟨l, hl⟩
    · exact ⟨Sum.inl (i, j), hij⟩
    · exact ⟨Sum.inr l, hl⟩
  · intro p hp hr hd
    have hend : max |scCoordR n (vtx n y)| |scCoordY t w (vtx n y)| ≤ J := by
      have hnne := hn'.ne'
      simp only [scCoordR, scCoordY, vtx, Int.cast_natCast, div_self hnne,
        show t * (n : ℝ) = y from div_mul_cancel₀ _ hnne, sub_self, zero_div, abs_one, abs_zero,
        max_eq_left zero_le_one]
      dsimp only [J]
      linarith only [hH]
    have hHJ : H ≤ J := by dsimp [J]; linarith
    exact hGood hback (hp.trans hHJ) hend (hd.trans hHJ) (by dsimp [η]; linarith only [hr,
      hδ'])

private theorem upper_lower_short_bound (μ : PtNorm 1) (P : Measure (Config 1))
    (Back : Set (Config 1)) {B : ℤ} (i j : ScLargeLowerCell B) (cap : Bool)
    {n t w Q b h loss C θ ρ x s s₀ d b₀ k W α : ℝ} (hn' : 0 < n)
    (hw : 0 < w) (hQ : 0 < Q) (hd : 0 < secondDiff μ t (w / n)) (hkpos : 0 < k)
    (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ht : |t| ≤ 1)
    (hW₀ : 0 < W) (hwW : w ≤ W * n) (hround : C / Q ≤ h)
    (hb₀ : 0 < b₀) (hb₀' : b₀ ≤ 1) (hbC : 5 * C * b₀ ≤ 1)
    (hxpos : 0 < x) (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hsu : s ≤ d + s₀)
    (hrateBack : (2 + b₀ * k ^ ρ * (d + s₀)) * x ≤ α * n)
    (hBackP : P Back ≤ ENNReal.ofReal (Real.exp (-(α * n)))) :
    let δ := 1 / k
    let a := δ / 20
    let mfun (u : ℝ) := min (k ^ ρ * u) (Real.sqrt (k ^ ρ * u))
    2 * δ ≤ 1 → h = θ * a → 0 < h → h ≤ δ / 200 →
    (C + 1) * h ≤ loss → (C + 1) * h ≤ a →
    2 * (max 1 C + 1) / (b₀ * mfun s₀) ≤ x →
    ((scLargeLowerCellCenter h j).1 - (scLargeLowerCellCenter h i).1 < -a →
      P {ω | ∃ u ∈ scLargeLowerCell n t w h i,
        ∃ z ∈ scLargeLowerCell n t w h j,
        scLargeLowerStepOK n t w δ cap u z ∧ scCoordR n (z - u) ≤ -(δ / 40) ∧
        ((passageTime ω u z : ℝ) - scLinear μ t b (z - u)) / Q < 14 * δ} ≤ P Back) →
    (let r := (scLargeLowerCellCenter h j).1 - (scLargeLowerCellCenter h i).1;
      let Y := (scLargeLowerCellCenter h j).2 - (scLargeLowerCellCenter h i).2;
      let R := r + 2 * a;
      ∀ v : ℝ, 1 ≤ v → a / 2 ≤ R → |t + w / n * (Y / R)| ≤ 1 + W * 80 →
        P (scLargeLowerBadPair μ t b Q
          (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
          (fun _ _ => scLargeLowerExtentLevel μ n t w Q ρ C θ a R Y x v cap)) ≤
          ENNReal.ofReal (C * Real.exp (-v))) →
    P (witnessEvent (scStepWitness (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
      (scLargeLowerStepThreshold μ n t w Q b δ loss cap s))) ≤
      ENNReal.ofReal (Real.exp (-((b₀ / 2) * x * mfun s))) := by
  intro δ a mfun hδ' hhdef hh hh' hloss hloss' hx hback hext
  have hδ : 0 < δ := one_div_pos.mpr hkpos
  let v := b₀ * x * mfun s
  obtain ⟨hv, hv₁, herror⟩ := scLargeLower_marginal_budget (ρ := ρ)
    hkpos hC (zero_lt_one.trans_le (le_max_left 1 C)) hb₀ hb₀' hbC hxpos hs₀ hs
    hx
  have hs' := hs₀.le.trans hs
  have hvn : v ≤ α * n := by
    have hm := (min_le_left (k ^ ρ * s) (Real.sqrt (k ^ ρ * s))).trans
      (mul_le_mul_of_nonneg_left hsu (by positivity))
    have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hb₀.le hxpos.le)
    dsimp only [v]
    nlinarith only [hh, hrateBack, hxpos,
      show (2 + b₀ * k ^ ρ * (d + s₀)) * x =
        2 * x + b₀ * x * (k ^ ρ * (d + s₀)) by ring]
  have he := upperLower_short_measure μ (P := P) i j (b := b) (vBack := P Back) cap hn' hw
    hQ hd hδ hδ'
    hhdef hh.le hh' hC hρ hρ' ht hW₀.le hwW hround hloss hloss' herror hs'
  refine (he ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · exact hback
  · refine hBackP.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ Real.exp (-v) := Real.exp_le_exp.mpr (neg_le_neg hvn)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _)
  · exact hext v hv₁
  · have h' := upperLower_absorb_marginal hv
    convert h' using 2
    dsimp [v]
    ring

private theorem upper_lower_finish_measure {ι : Type*} [Fintype ι]
    (P : Measure (Config 1)) (E Back : Set (Config 1)) (Events : ι → Set (Config 1))
    {C Ck x α n : ℝ} (hC : 0 ≤ C)
    (hEvents : ∀ i, P (Events i) ≤ ENNReal.ofReal (max C Ck * Real.exp (-(2 * x))))
    (hBackP : P Back ≤ ENNReal.ofReal (Real.exp (-(α * n))))
    (hcover : P E ≤ P ((⋃ i, Events i) ∪ Back))
    (hh : 2 * x ≤ α * n) (hx : 2 * ((Fintype.card ι : ℝ) * max C Ck + 1) ≤ x) :
    P E ≤ ENNReal.ofReal (Real.exp (-x) / 2) := by
  refine hcover.trans ((measure_union_le _ _).trans ?_)
  have hBack' : P Back ≤ ENNReal.ofReal (Real.exp (-(2 * x))) :=
    hBackP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hh)))
  refine (add_le_add (upperLower_union_bound P Events hEvents) hBack').trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((Fintype.card ι : ℝ) * max C Ck + 1) * Real.exp (-(2 * x)) := by ring
    _ ≤ _ := upperLower_prefactor hx

/-- Lower deviation step of u:bounded (pl:968–981). -/
theorem upper_large_lowerDeviation (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
      UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
        ENNReal.ofReal (Real.exp (-x)) <
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} →
        P {ω | (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n) <
            -(envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4)} ≤
          ENNReal.ofReal (Real.exp (-x) / 2) := by
  classical
  obtain ⟨q, Cw, hq, hCw, hScales⟩ := upper_failure_scales F hF P hP μ hμ ρ hρ hρ'
  let W := max 1 Cw
  have hW : 1 ≤ W := le_max_left _ _
  have hW₀ := zero_lt_one.trans_le hW
  obtain ⟨C, θ₀, hC, hθ₀, hExt⟩ :=
    upperLower_extension F hF P hP μ hμ ρ hρ hρ' W (1 + W * 80) hW₀
  obtain ⟨M, hM, hMbig⟩ := scLargeLower_exists_cap hρ hρ' hC
  have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos := zero_lt_one.trans_le hM₁
  let L := μ.1 (pt2 0 1)
  let H : ℝ := 2 * (M : ℝ) + 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let D := 48 * C * (H + 3) ^ (1 - ρ / 2)
  have hMbig' : 27 + D ≤ (M : ℝ) / 10 := by
    simpa only [D, H, add_assoc, show (2 : ℝ) + 3 = 5 by norm_num] using hMbig
  let θ := min θ₀ (1 / (10 * ((C + 1) * M)))
  obtain ⟨hθ, hθ', hθM, hθC, hθlim⟩ := scLargeLower_angle_budget hθ₀ hC hM₁
  let d : ℝ := 1 / 8
  let b₀ := min 1 (1 / (5 * C))
  obtain ⟨hb₀, hb₀', hbC⟩ := upper_lower_marginal_constant hC
  obtain ⟨c, hc, hGrid⟩ :=
    upperLower_grid_measure hρ (half_pos hb₀) hMpos (show 0 < d by norm_num [d])
  obtain ⟨k, hk₂, hrate⟩ := upper_lower_grid_index hc hρ
  have hk : 1 ≤ k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
  have hkpos := (by norm_num : (0 : ℝ) < 2).trans_le hk'
  obtain ⟨Ck, hCk, hGridk⟩ := hGrid k hk
  let δ : ℝ := 1 / k
  let a := δ / 20
  let h := θ * a
  let loss := (C + 1) * h
  obtain ⟨hδ, hδ', ha, ha', hh, hh', hloss, hloss', hmass⟩ :=
    scLargeLower_grid_budget hk' hC hθ hθlim hθC hθM
  obtain ⟨n₁, hn₁, hExt₁⟩ := hExt θ a hθ hθ' ha ha'
  let ε₀ := 1 / (4 * (H + 3))
  obtain ⟨hε₀, hε₃⟩ := upper_lower_wide_parameter hH
  obtain ⟨Bw, hBw, hWide⟩ := upperLower_measure_wide F hF P hP μ hμ hε₀
  let J := H + 3
  let K := (W + 2) * J
  let η := δ / 40
  let g := L / 2
  have hL₀ : 0 < L := upper_lower_transverse_norm_pos μ
  have hg : 0 < g := by dsimp [g]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : 0 < K := by dsimp [K, J]; positivity
  let εback := (g * η) / K
  have hεback : 0 < εback := by dsimp [εback]; positivity
  have hεK : εback * K ≤ g * η := by
    dsimp [εback]
    rw [div_mul_cancel₀ _ hK.ne']
  let Dback := 12 * (1 + H) + 1
  obtain ⟨α, hα, Nb, hBack⟩ := upperLower_measure_crude_box F hF P hP μ hμ hK hη hεback
  let N := max n₁ (max Nb (10 * k))
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hn₁.trans (le_max_left _ _)
  let η₀ := min (1 / (N : ℝ)) (min (g * η / (J + Dback))
    (α / (2 + b₀ * (k : ℝ) ^ ρ * (d + d / (4 * (M : ℝ) * k)))))
  have hη₀ : 0 < η₀ := by
    dsimp [η₀, Dback, J]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨Bs, hBs, hSmall⟩ := upperLower_failure_small hq
    (show 0 < max Cw (L * W) from hCw.trans_le (le_max_left _ _)) hη₀
  let NQ := max (C / h) (20 / (q * δ))
  let A₁ := max Bs (max Bw (NQ / q))
  have hA₁ : 1 ≤ A₁ := hBs.trans (le_max_left _ _)
  let B : ℤ := ⌈H / h⌉ + 1
  let I := (ScLargeLowerCell B × ScLargeLowerCell B) ⊕ ScLargeLowerList (M * k) B
  let U := (Fintype.card I : ℝ) * max C Ck + 1
  let mfun (u : ℝ) := min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u))
  let s₀ := d / (4 * (M : ℝ) * k)
  have hs₀ : 0 < s₀ := by dsimp [s₀, d]; positivity
  let X₀ := max 1 (max (2 * U) (2 * (max 1 C + 1) / (b₀ * mfun s₀)))
  have hX₀ : 1 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, A₁, hX₀, hA₁, ?_⟩
  intro n A hn hA hreg y hy x hx hfail
  let t := (y : ℝ) / n
  let Z := A * x
  let Q := envelopeB μ ρ Z n t
  let w := scWidth μ n t Q
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans_le hnR
  have ht : |t| ≤ 1 := by
    change |(y : ℝ) / n| ≤ 1
    rwa [abs_div, abs_of_pos hn', div_le_one hn']
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  have hx₁ := hX₀.trans hx
  have hxpos := zero_lt_one.trans_le hx₁
  have hA' := hA₁.trans hA
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hA' hx₁
  have hxZ : x ≤ Z := le_mul_of_one_le_left hxpos.le hA'
  obtain ⟨hQup, hQlow, hwlow, hwQ, hwC⟩ := hScales n Z x y hn hZ hx₁ hxZ hy hfail
  have hQ : 0 < Q := (show 0 < q * Z ^ 2 * (n : ℝ) ^ ρ by positivity).trans_le hQlow
  have hw : 0 < w := (mul_pos hq hQ).trans_le hwlow
  by_cases hwε : w ≤ ε₀ * n
  swap
  · exact hWide n y A x Q w ((show 1 ≤ n from hn)) hy
      ((le_max_left _ _).trans ((le_max_right _ _).trans hA)) hx₁ hQ.le (le_of_not_ge hwε) hwQ
  obtain ⟨hwW, hQlin, hqAx⟩ :=
    upper_lower_linear_scale μ hn hρ hρ' ht hq hZ hw hwC hQlow rfl rfl
  have ⟨hxsmall, hQsmall⟩ := hSmall hnR ((le_max_left _ _).trans hA) hx₁ hqAx hQlin
    (hQup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hV : 0 < 2 + b₀ * (k : ℝ) ^ ρ * (d + s₀) := by positivity
  have hJD : 0 < J + Dback := by dsimp [J, Dback]; positivity
  obtain ⟨hnN, hrateBack, hQback⟩ := upper_lower_small_cutoffs hN hn' hx₁ hV hJD hxsmall hQsmall
  have hQin : NQ ≤ Q := by
    have hh := (div_le_iff₀ hq).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hA))
    rw [mul_comm A q] at hh
    exact hh.trans ((le_mul_of_one_le_right (by positivity) hx₁).trans hqAx)
  have hnmesh : 10 * (k : ℝ) ≤ n := by exact_mod_cast
    ((le_max_right Nb (10 * k)).trans ((le_max_right n₁ _).trans hnN))
  obtain ⟨hround, hwstep, hnstep⟩ :=
    scLargeLower_mesh_resolution (δ := δ) (h := h) hq hδ hh hQ rfl hkpos hnmesh hQin hwlow
  obtain ⟨hhquarter, herr⟩ := scLargeLower_remainder_budget (θ := θ) (h := h) hθ hθC hδ' hh' hround
  have heq := (scWidth_spec μ hn' hQ t).2
  have hd : 0 < secondDiff μ t (w / n) := by
    rw [← heq] at hQ
    exact pos_of_mul_pos_right hQ hn'.le
  obtain ⟨b, hb, _, hζ⟩ := exists_upperSupport μ
    (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ) t ht
  let tilt (cap : Bool) := if cap then symmSecant μ t (w / n) else b
  have htilt (cap : Bool) := upper_lower_tilt_bounds μ hn' hw hQ heq hb cap
  have hprofile := upperTailProfile_of_upperRecordTail P μ hρ hρ' hA' hx₁ hreg
  have hExt' (a' : ℝ) (hal : a ≤ a') (hau : a' ≤ 1) (cap : Bool)
      (i j : ScLargeLowerCell B) :=
    hExt₁ n Z x t a' ((le_max_left _ _).trans hnN) hal hau hZ hx₁ ht hprofile
      hwQ hwW cap (tilt cap) (htilt cap).1 i j
  let Back : Set (Config 1) := {ω | ∃ p z : Vertex 1, ‖point p‖ ≤ K * n ∧ ‖point z‖ ≤ K * n ∧
        η * n ≤ ‖point z - point p‖ ∧
        (passageTime ω p z : ℝ) < μ.1 (point z - point p) - εback * ‖point z - point p‖}
  have hBackP : P Back ≤ ENNReal.ofReal (Real.exp (-(α * n))) :=
    hBack n ((le_max_left _ _).trans ((le_max_right _ _).trans hnN))
  have hGood (cap : Bool) {ω : Config 1} (hω : ω ∉ Back) {p z : Vertex 1}
      (hp : max |scCoordR n p| |scCoordY t w p| ≤ J)
      (hz : max |scCoordR n z| |scCoordY t w z| ≤ J)
      (hd : max |scCoordR n (z - p)| |scCoordY t w (z - p)| ≤ J)
      (hr : scCoordR n (z - p) ≤ -η) :
      Dback ≤ ((passageTime ω p z : ℝ) - scLinear μ t (tilt cap) (z - p)) / Q := by
    exact upperLower_good_backward F P hP μ hμ hn' hw hQ (by dsimp [J]; positivity)
      hη hεback.le hg ht hwW le_rfl hεK hQback hb hζ (htilt cap).2 hω hp hz hd hr
  have hcell {i : ScLargeLowerCell B} {p : Vertex 1} (hp : p ∈ scLargeLowerCell n t w h i) :
      max |scCoordR n p| |scCoordY t w p| ≤ J := upper_lower_cell_bound hδ' hh hh' hp
  have hshort (cap : Bool) (i j : ScLargeLowerCell B) (s : ℝ) (hs : s₀ ≤ s) (hsu : s ≤ d + s₀) :
      P (witnessEvent (scStepWitness (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
        (scLargeLowerStepThreshold μ n t w Q (tilt cap) δ loss cap s))) ≤
        ENNReal.ofReal (Real.exp (-((b₀ / 2) * x * mfun s))) := by
    refine upper_lower_short_bound μ P Back i j cap (b := tilt cap) hn' hw hQ hd hkpos hC
      hρ hρ' ht hW₀ hwW hround hb₀ hb₀' hbC hxpos hs₀ hs hsu hrateBack hBackP hδ' rfl
      hh hh' le_rfl hloss' ((le_max_right _ _).trans ((le_max_right 1 _).trans hx)) ?_ ?_
    · intro _
      apply measure_mono
      rintro ω ⟨p, hp, z, hz, hok, hr, hc⟩
      by_contra hb
      have hh := hGood cap hb (hcell hp) (hcell hz)
        (hok.1.trans (by dsimp [J]; linarith only [hδ', hH])) hr
      dsimp only [Dback] at hh
      linarith only [hh, hc, hδ', hH]
    · intro r Y R v hv hr hτ
      exact hExt' a le_rfl ha' cap i j hr hτ v hv
  have hrem (i j : ScLargeLowerCell B) :
      P (scLargeLowerRemainderBad μ n t w Q (tilt true) H D
        (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)) ≤
        ENNReal.ofReal (C * Real.exp (-(4 * x))) := by
    refine scLargeLower_remainder_measure μ i j hn' hw hd hH
      hhquarter hx₁ hC hρ hρ' ht₂ hε₀.le hwε hε₃ herr ?_
    intro hr hτ
    have hv : (1 : ℝ) ≤ 4 * x := by linarith only [hx₁]
    simpa only [scLargeLowerExtentLevel, mul_one] using
      (hExt' 1 ha' le_rfl true i j (by simpa only [mul_one] using hr)
        (by simpa only [mul_one] using hτ.trans (show (5 / 2 : ℝ) ≤ 1 + W * 80 by
          linarith only [hW])) (4 * x) hv)
  let Events : I → Set (Config 1) :=
    Sum.elim (fun ij => scLargeLowerRemainderBad μ n t w Q (tilt true) H D
      (scLargeLowerCell n t w h ij.1) (scLargeLowerCell n t w h ij.2))
      (scLargeLowerListEvent μ n t w Q h δ loss k M tilt)
  have hEvents (i : I) : P (Events i) ≤ ENNReal.ofReal (max C Ck * Real.exp (-(2 * x))) := by
    cases i with
    | inl ij =>
      exact (hrem ij.1 ij.2).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith only [hxpos]))
          (Real.exp_nonneg _) (hC.le.trans (le_max_left _ _))))
    | inr l =>
      have hm : (l.1.val : ℝ) ≤ (M : ℝ) * k := by
        exact_mod_cast Nat.lt_succ_iff.mp l.1.isLt
      have hp := hGridk hP hm hxpos _ (fun i s hs hu => hshort l.2.1 (l.2.2 i.castSucc) (l.2.2
        i.succ) s hs hu)
      refine hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hxpos.le)))
        (Real.exp_nonneg _) (hCk.le.trans (le_max_right _ _))))
  have hae := CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
    (m := 1) le_rfl F hF.assumptionW.2 P hP
  have hcover : P {ω | (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t < -(Q / 4)} ≤
      P ((⋃ i, Events i) ∪ Back) :=
    upper_lower_path_cover P μ Back tilt hk hM hn' hw hQ hh hloss hmass hMbig'
      hnstep hwstep hδ' ht₂ hae (hGood true)
  refine upper_lower_finish_measure P _ Back Events hC.le hEvents hBackP hcover ?_
    ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hv : 0 ≤ b₀ * (k : ℝ) ^ ρ * (d + s₀) := by positivity
  nlinarith only [hrateBack, mul_nonneg hv hxpos.le]

/-- Lemma u:bounded (pl:950–982) in uniform form. -/
theorem upper_large_regime (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ X₀ A₁ : ℝ, 1 ≤ X₀ ∧ 1 ≤ A₁ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₁ ≤ A →
      UpperRecordTail P μ ρ n A → ∀ y : ℤ, |(y : ℝ)| ≤ n → ∀ x : ℝ, X₀ ≤ x →
        P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨Xu, Au, hXu, hAu, hu⟩ := upper_large_upperDeviation F hF P hP μ hμ ρ hρ hρ'
  obtain ⟨Xl, Al, _, _, hl⟩ := upper_large_lowerDeviation F hF P hP μ hμ ρ hρ hρ'
  refine ⟨max Xu Xl, max Au Al, hXu.trans (le_max_left _ _), hAu.trans (le_max_left _ _), ?_⟩
  intro n A hn hA hrecord y hy x hx
  by_contra! hfail
  have hupper := hu n A hn ((le_max_left _ _).trans hA) hrecord y hy x ((le_max_left _ _).trans hx)
    hfail
  have hlower := hl n A hn ((le_max_right _ _).trans hA) hrecord y hy x ((le_max_right _ _).trans
    hx) hfail
  let t := (y : ℝ) / n
  let q := envelopeB μ ρ (A * x) n t / 4
  let D (ω : Config 1) := (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t
  have hsplit : {ω | q < |D ω|} = {ω | q < D ω} ∪ {ω | D ω < -q} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, abs_eq_max_neg, lt_max_iff]
    exact or_congr_right (by constructor <;> intro h <;> linarith only [h])
  apply hfail.not_ge
  change P {ω | q < |D ω|} ≤ _
  rw [hsplit]
  calc
    _ ≤ P {ω | q < D ω} + P {ω | D ω < -q} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-x) / 2) + ENNReal.ofReal (Real.exp (-x) / 2) :=
      add_le_add hupper hlower
    _ = _ := by
      have hh := div_nonneg (Real.exp_nonneg (-x)) (zero_le_two : (0 : ℝ) ≤ 2)
      rw [← ENNReal.ofReal_add hh hh, add_halves]

end FPPCurvature
