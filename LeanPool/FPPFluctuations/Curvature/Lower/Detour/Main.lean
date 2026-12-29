/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Detour.Band
import LeanPool.FPPFluctuations.Curvature.Lower.Detour.Connectors
import LeanPool.FPPFluctuations.Curvature.Lower.Detour.Staircase
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.CommonSupport
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Face
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Main
import LeanPool.FPPFluctuations.Curvature.Lower.Side.Placement
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Strict.Useful
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.PowSave.Staircase
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The three-path replacement at a switch, with a uniform saving (pl:1454–1529). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

/-- The statement assumed as `h_secondDiff_le_rpow_and_isC1HolderOnCircle` in
`detour_replacement_of_useful_of_inputs`. -/
private abbrev SecondDiffLeRpowAndIsC1HolderOnCircleInput : Prop :=
    ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε)

/-- The conclusion of `detour_replacement_of_useful_of_inputs`. -/
private abbrev DetourReplacementOfUsefulOfInputsConclusion (F : Measure ℝ≥0)
    (μ : PtNorm 1) (K : ℕ) (A₀ a κ : ℝ) : Prop :=
    ∃ D cstar : ℝ, 1 ≤ D ∧ 0 < cstar ∧ ∃ η S₀ D₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ 1 ≤ D₀ ∧
    ∀ S : ℝ, S₀ ≤ S →
    ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p lag : ℝ) (ψ : ℤ → ℝ),
      2 ≤ n → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∀ (ω : Config 1) (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
        (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
        (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
      IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ' →
      let z := Q.getVert r
      let z' := Q.getVert (r + 1)
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
      ∃ (k₁ : ℕ) (u w : Vertex 1) (σ₁ : (latticeGraph 1).Walk (γ.getVert k₁) u)
        (σ₂ : (latticeGraph 1).Walk u w) (σ₃ : (latticeGraph 1).Walk w z'),
        k₁ ≤ γ.length ∧
        σ₁.IsPath ∧ σ₂.IsPath ∧ σ₃.IsPath ∧
        IsStripWalk 0 n σ₁ ∧ IsStripWalk 0 n σ₂ ∧ IsStripWalk 0 n σ₃ ∧
        (∀ x ∈ σ₁.support ++ σ₂.support ++ σ₃.support, ‖point x - point z‖ ≤ D * S) ∧
        (∀ x ∈ σ₂.support, PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) ∧
        ENNReal.ofReal ((walkCost ω σ₁ : ℝ) + (minWeight F : ℝ) * σ₂.length +
            (walkCost ω σ₃ : ℝ) + cstar * S) ≤
          stripTime 0 n ω (γ.getVert k₁) z'

private theorem detour_replacement_of_useful_of_inputs_core_part1 (L c β : ℝ) (_hβ : 0 < β) :
    let e : ℝ := c * β / 16
    let C : ℝ := 1 / β
    ∀ (_hC : 0 < C) (δ₀ : ℝ),
    let δ : ℝ := min δ₀ (min 1 (e / L))
    ∀ (S : ℝ) (n : ℕ) (j : ℤ) (y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx (↑n : ℤ) y))
      (r : ℕ),
    let z : Vertex 1 := Q.getVert r
    ∀ (q : Pt 1) (_hqn : ‖q‖ ≤ 1 / β) (v : Pt 1) (_hqv : inner ℝ q v = 1),
    let ν : Pt 1 := ccwNormal q
    let b : Pt 1 := point z + (δ * S) • ν
    ∀ (u : Vertex 1) (_hu : ‖point u - (b - (2 * S) • v)‖ ≤ 1)
      (_h : inner ℝ q (point u - (b - (2 * S) • v)) ≤ ‖q‖ * ‖point u - (b - (2 * S) • v)‖),
    inner ℝ q (point u - point z) ≤ -2 * S + C := by
  intro e C hC δ₀ δ S n j y Q r z q hqn v hqv ν b u hu h
  have h' := mul_le_mul hqn hu (norm_nonneg _) hC.le
  have heq : point u - point z =
      (point u - (b - (2 * S) • v)) + ((δ * S) • ν - (2 * S) • v) := by
    dsimp only [b]; abel
  have hproj : inner ℝ q ((δ * S) • ν - (2 * S) • v) = -2 * S := by
    dsimp only [ν]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hqv, side_inner_ccwNormal]
    ring
  rw [heq, inner_add_right, hproj]
  change _ ≤ C * 1 at h'
  linarith only [h, h']

private theorem detour_replacement_of_useful_of_inputs_core_hw (F : Measure ℝ≥0) (μ : PtNorm 1)
    (lo L : ℝ) (hL : 0 < L)
    (hbounds : ∀ (x : Pt 1), lo * ‖x‖ ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) x ∧ ((↑μ : Seminorm
        ℝ (Pt 1)) : Pt 1 → ℝ) x ≤ L * ‖x‖) (c : ℝ) (_hc : 0 < c) (β : ℝ) (_hβ : 0 < β) :
    let e : ℝ := c * β / 16
    let B : ℝ := max 1 (3 / lo)
    let C : ℝ := 1 / β
    ∀ (δ₀ : ℝ) (_hδ₀ : 0 < δ₀),
    let δ : ℝ := min δ₀ (min 1 (e / L))
    ∀ (_hδ : 0 < δ) (S₂ : ℝ) (S₁ : ℝ) (M : ℝ) (_hM : 1 ≤ M),
    let T : ℝ := (↑(minWeight F) : ℝ)
    let N : ℝ := max (12 * C) (max ((6 + 6 * C * B) / δ) ((C + 2 * T + 2 * L) / e))
    let S₀ : ℝ := max (max S₁ S₂) (max M N)
    ∀ (S : ℝ) (_hS : S₀ ≤ S) (n : ℕ) (j : ℤ) (y : ℤ)
      (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx (↑n : ℤ) y)) (r : ℕ),
    let z : Vertex 1 := Q.getVert r
    let z' : Vertex 1 := Q.getVert (r + 1)
    ∀ (_hSM : M ≤ S) (_hSp : 0 < S) (q : Pt 1) (v : Pt 1) (_hqv : inner ℝ q v = 1) (_hq₀ : q ≠ 0),
    let ν : Pt 1 := ccwNormal q
    let b : Pt 1 := point z + (δ * S) • ν
    ∀ (w : Vertex 1) (_hw : ‖point w - (b - S • v)‖ ≤ 1) (_hr : r < Q.length)
      (_hcut : ‖point z' - point z‖ ≤ 1),
    ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (point z' - point w) ≤ S * ((↑μ : Seminorm ℝ (Pt 1)) :
        Pt 1 → ℝ) v + L * δ * S + 2 * L := by
  intro e B C δ₀ hδ₀ δ hδ S₂ S₁ M hM T N S₀ S hS n j y Q r z z' hSM hSp q v hqv hq₀ ν b w hw hr
    hcut
  let E := point w - (b - S • v)
  have hE : ‖E‖ ≤ 1 := hw
  have heq : point z' - point w = S • v - (δ * S) • ν + (point z' - point z - E) := by
    dsimp only [b, E]; abel
  have hErr : ‖point z' - point z - E‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hE, hcut])
  have hnν : ‖ν‖ = 1 := side_norm_ccwNormal hq₀
  rw [heq]
  apply (map_add_le_add μ.val _ _).trans
  have hA := map_sub_le_add μ.val (S • v) ((δ * S) • ν)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hSp.le,
    Real.norm_of_nonneg (mul_nonneg hδ.le hSp.le)] at hA
  have hμν := (hbounds ν).2
  rw [hnν, mul_one] at hμν
  have hEμ := (hbounds (point z' - point z - E)).2.trans (mul_le_mul_of_nonneg_left hErr hL.le)
  nlinarith only [hA, hEμ, mul_le_mul_of_nonneg_left hμν (mul_nonneg hδ.le hSp.le)]

/-- The proof of `detour_replacement_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem detour_replacement_of_useful_of_inputs_core
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : SecondDiffLeRpowAndIsC1HolderOnCircleInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (K : ℕ) (A₀ a κ : ℝ) (hA₀ : 0 < A₀) (ha : 0 < a) (hκ : 0 < κ) :
    DetourReplacementOfUsefulOfInputsConclusion F μ K A₀ a κ := by
  unfold DetourReplacementOfUsefulOfInputsConclusion
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    have h := (h_secondDiff_le_rpow_and_isC1HolderOnCircle
      F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)).2.1
    rwa [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at h
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨lo, L, hlo, hL, hbounds⟩ := PtNorm.exists_bounds μ
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_useful F hU
  obtain ⟨β, hβ, hcone⟩ := exists_common_support_at_switch μ hC1 hrefl K A₀ a κ hA₀ ha hκ
  -- Reserve separate shares for the reach, connector errors and rounding.
  let e := c * β / 16
  have he : 0 < e := by dsimp only [e]; positivity
  let B := max 1 (3 / lo)
  have hB : 1 ≤ B := le_max_left _ _
  have hBlo : 3 ≤ B * lo := (div_le_iff₀ hlo).mp (le_max_right 1 _)
  let C := 1 / β
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨R, Λ, hR, hΛ, hside⟩ :=
    detourBand_strictSecond μ hC1 hrefl K A₀ a κ β hA₀ ha hκ hβ
  -- Use the side theorem at its radius and request reach out to the whole band.
  let R' := max R (5 * B)
  obtain ⟨Cr, hCr, hcone⟩ := hcone R' (hR.trans (le_max_left _ _))
  obtain ⟨δ₀, hδ₀, hside⟩ := hside Cr hCr
  let δ := min δ₀ (min 1 (e / L))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min one_pos (by positivity))
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hLδ : L * δ ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A₁, hA₁, hside⟩ := hside δ hδ (min_le_left _ _)
  have hdecay : Tendsto (fun A : ℝ => Cr * A ^ (-(1 : ℝ) / 4)) atTop (𝓝 (Cr * 0)) := by
    refine tendsto_const_nhds.mul ?_
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp
    (hdecay.eventually (gt_mem_nhds (show Cr * 0 < e by simpa only [mul_zero] using he)))
  let A := max A₁ A₂
  have hA : 2 ≤ A := hA₁.trans (le_max_left _ _)
  have hCrA : Cr * A ^ (-(1 : ℝ) / 4) ≤ e := (hA₂ A (le_max_right _ _)).le
  obtain ⟨θ₀, hθ₀, hside⟩ := hside A (le_max_left _ _)
  let θ := min θ₀ (min (1 / 4) (e / 5))
  have hθ : 0 < θ := lt_min hθ₀ (lt_min (by norm_num) (by positivity))
  have hθone : θ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hθe : 5 * θ ≤ e := by
    have h : θ ≤ e / 5 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h]
  obtain ⟨η₂, S₂, D₂, hη₂, hS₂, hD₂, hside⟩ := hside θ hθ (min_le_left _ _)
  obtain ⟨η₁, S₁, D₁, hη₁, hS₁, hD₁, hcone⟩ := hcone A θ Λ hA hθ hΛ
  let H := max (A + 1) (5 * B)
  have hH : 1 ≤ H := (show 1 ≤ A + 1 by linarith only [hA]).trans (le_max_left _ _)
  obtain ⟨D, M, hD, hM, hconn⟩ := detour_exists_local_connectors μ K hA₀ ha hH he
  let T := (minWeight F : ℝ)
  let N := max (12 * C) (max ((6 + 6 * C * B) / δ) ((C + 2 * T + 2 * L) / e))
  let S₀ := max (max S₁ S₂) (max M N)
  let D₀ := max D₁ D₂
  refine ⟨D, c * β / 2, hH.trans hD, by positivity, min η₁ η₂, S₀, D₀, lt_min hη₁ hη₂,
    hM.trans ((le_max_left _ _).trans (le_max_right _ _)), le_max_of_le_left hD₁, ?_⟩
  intro S hS n I₁ I₂ g₁ g₂ p lag ψ hn hp hψ f hoff ω i j y Q r γ γ' hsw z z' hz htest
  have hSM : M ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hSp : 0 < S := zero_lt_one.trans_le (hM.trans hSM)
  have hSN : N ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have hψ₁ : ∀ a b : ℤ, |ψ a - ψ b| ≤ η₁ * |(a : ℝ) - b| := fun a b =>
    (hψ a b).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  have hψ₂ : ∀ a b : ℤ, |ψ a - ψ b| ≤ η₂ * |(a : ℝ) - b| := fun a b =>
    (hψ a b).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  obtain ⟨q, hq, hfwd, hqn, hin, -, hout, ⟨k₂, hk₂, hk₂far, hk₂near, hk₂reach⟩, hk₁⟩ :=
    hcone S ((le_max_left _ _).trans ((le_max_left _ _).trans hS))
      n I₁ I₂ g₁ g₂ p lag ψ hn hp hψ₁ hoff ω i j y Q r γ γ' hsw
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hSp.le).trans hz) htest
  obtain ⟨v, hμv, hqv, _, hband⟩ :=
    hside S ((le_max_right _ _).trans ((le_max_left _ _).trans hS))
      n I₁ I₂ g₁ g₂ p lag ψ hn hp hψ₂ hoff ω i j y Q r γ γ' hsw
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le).trans hz)
      htest q hq hfwd hqn hin hout
      ⟨k₂, hk₂, hk₂far, hk₂near, fun x hx hxR => hk₂reach x hx
        (hxR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSp.le))⟩
  obtain ⟨k₁, hk₁, _, hknear, hreach⟩ := hk₁
  have hvB : ‖v‖ ≤ B := by
    apply le_of_mul_le_mul_left _ hlo
    nlinarith only [(hbounds v).1, hμv, hθone, hBlo]
  have hq₀ : q ≠ 0 := by
    intro heq
    simp [heq] at hqv
  have hv₀ : v ≠ 0 := by
    intro heq
    simp [heq] at hqv
  have hvβ : β ≤ ‖v‖ := by
    have h := (real_inner_le_norm q v).trans
      (mul_le_mul_of_nonneg_right hqn (norm_nonneg v))
    rw [hqv, one_div, inv_mul_eq_div, le_div_iff₀ hβ, one_mul] at h
    exact h
  let ν := ccwNormal q
  let b := point z + (δ * S) • ν
  obtain ⟨u, w, σ₂, h₂p, hu, hw, hlen, hsupp⟩ := detour_exists_staircase b v hSp hv₀
  have hnear (x : Vertex 1) (hx : x ∈ σ₂.support) (y : Vertex 1) (hy : ‖point y - point x‖ ≤ 1) :
      y ∈ detourBand z q v S δ := by
    obtain ⟨s, hs, hs', hdist⟩ := hsupp x hx
    have hδS : 6 + 6 * C * B ≤ δ * S := by
      rw [mul_comm δ S]
      exact (div_le_iff₀ hδ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hSN))
    apply detour_mem_band_of_close hq₀ hqv hSp hqn hvB hC.le hδ
      ((le_max_left _ _).trans hSN) hδS hs hs'
    exact (norm_sub_le_norm_sub_add_norm_sub (point y) (point x) _).trans
      (by change _ + ‖point x - (b - (s * S) • v)‖ ≤ 3; linarith only [hy, hdist])
  have hmid (x : Vertex 1) (hx : x ∈ σ₂.support) : x ∈ detourBand z q v S δ :=
    hnear x hx x (by simp)
  have hmidR (x : Vertex 1) (hx : x ∈ σ₂.support) : ‖point x - point z‖ ≤ 5 * B * S :=
    (side_band_bounds hq₀ hqv hB hvB hSp.le hδ hδone (hmid x hx)).1
  have h₂s := detour_strip_of_band_margin σ₂ (fun x hx y hy => (hband y (hnear x hx y hy)).1)
  have hus := (hband u (hmid u σ₂.start_mem_support)).1
  have hws := (hband w (hmid w σ₂.end_mem_support)).1
  rcases hsw with ⟨hr, _, _, _, _, hQ, _, _, _, _, _, _, hγ, _⟩
  have hstart : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have has := contact_support_inStrip γ hγ hstart (Walk.getVert_mem_support γ k₁)
  have hzs := contact_support_inStrip Q hQ
    (show InStrip 0 n (vtx 0 j) from ⟨le_rfl, Int.natCast_nonneg n⟩) (Walk.getVert_mem_support Q r)
  have hz's := contact_support_inStrip γ hγ hstart γ.end_mem_support
  have hcut : ‖point z' - point z‖ ≤ 1 := (norm_point_sub_point_of_adj (Q.adj_getVert_succ
  hr).symm).le
  have hreg := htest z (stripCompare_mem_box (by simp))
  have hnS : S ≤ (n : ℝ) := calc
    _ ≤ D₀ * S := le_mul_of_one_le_left hSp.le (le_max_of_le_left hD₁)
    _ ≤ (z.1 : ℝ) := hz
    _ ≤ (n : ℝ) := by exact_mod_cast hzs.2
  have hHrad (x : Vertex 1) (hx : x ∈ σ₂.support) : ‖point x - point z‖ ≤ H * S :=
    (hmidR x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le)
  have haR : ‖point (γ.getVert k₁) - point z‖ ≤ H * S :=
    (hknear k₁ le_rfl hk₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hSp.le)
  obtain ⟨σ₁, h₁p, h₁s, h₁R, h₁cost, _⟩ := hconn hSM hnS hreg has hus haR
    (hHrad u σ₂.start_mem_support)
  obtain ⟨σ₃, h₃p, h₃s, h₃R, _, h₃cost⟩ := hconn hSM hnS hreg hws hz's
    (hHrad w σ₂.end_mem_support)
    (hcut.trans ((hM.trans hSM).trans (le_mul_of_one_le_left hSp.le hH)))
  refine ⟨k₁, u, w, σ₁, σ₂, σ₃, hk₁, h₁p, h₂p, h₃p, h₁s, h₂s, h₃s, ?_,
    fun x hx => (hband x (hmid x hx)).2, ?_⟩
  · intro x hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact h₁R x hx
    · exact (hHrad x hx).trans (mul_le_mul_of_nonneg_right hD hSp.le)
    · exact h₃R x hx
  have hureach := hreach u hus ((hmidR u σ₂.start_mem_support).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le))
  have huq : inner ℝ q (point u - point z) ≤ -2 * S + C := by
    have h := real_inner_le_norm q (point u - (b - (2 * S) • v))
    exact detour_replacement_of_useful_of_inputs_core_part1 L c β hβ hC δ₀ S n j y Q r q hqn v hqv
      u hu h
  have hwμ : μ.val (point z' - point w) ≤ S * μ.val v + L * δ * S + 2 * L := by
    exact detour_replacement_of_useful_of_inputs_core_hw F μ lo L hL hbounds c hc β hβ δ₀ hδ₀ hδ
      S₂ S₁ M hM S hS n j y Q r hSM hSp q v hqv hq₀ w hw hr hcut
  have hgapv := hgap P hP μ hμ v.fst (v.snd 0)
  rw [dirs_pt2_coords] at hgapv
  have hℓ : β ≤ |v.fst| + |v.snd 0| := hvβ.trans (powSave_norm_le_abs_coords v)
  have h₂cost : T * (σ₂.length : ℝ) ≤ S * (1 + 2 * θ - c * β) + 2 * T := by
    have hT : 0 ≤ T := NNReal.coe_nonneg _
    have hb := mul_le_mul_of_nonneg_left hlen hT
    have hcℓ := mul_le_mul_of_nonneg_left hℓ hc.le
    have h : T * (|v.fst| + |v.snd 0|) ≤ 1 + 2 * θ - c * β := by
      change ((minWeight F : ℝ) + c) * (|v.fst| + |v.snd 0|) ≤ μ.val v at hgapv
      dsimp only [T]
      linarith only [hgapv, hcℓ, hμv, mul_add ((minWeight F : ℝ) + c) |v.fst| |v.snd 0|,
        add_mul (minWeight F : ℝ) c (|v.fst| + |v.snd 0|)]
    nlinarith only [hb, mul_le_mul_of_nonneg_left h hSp.le]
  have hround : C + 2 * T + 2 * L ≤ e * S := by
    rw [mul_comm e S]
    exact (div_le_iff₀ he).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hSN))
  have hfin := stripTime_lt_top (show (0 : ℤ) + 2 ≤ n by exact_mod_cast hn) ω has hz's
  rw [← ENNReal.ofReal_toReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  change (walkCost ω σ₁ : ℝ) + T * (σ₂.length : ℝ) + (walkCost ω σ₃ : ℝ) +
    c * β / 2 * S ≤ _
  have hmargin : 6 * e ≤ c * β / 2 := by dsimp only [e]; linarith only [mul_pos hc hβ]
  nlinarith only [h₁cost, hureach, huq, h₃cost, hwμ, h₂cost, hround,
    mul_le_mul_of_nonneg_right hμv hSp.le, mul_le_mul_of_nonneg_right hθe hSp.le,
    mul_le_mul_of_nonneg_right hCrA hSp.le, mul_le_mul_of_nonneg_right hLδ hSp.le,
    mul_le_mul_of_nonneg_right hmargin hSp.le]

/-- `s:detour` (pl:1454–1529): a portion of the prefix `γ` of `π₁` ending at `z'` has a replacement
inside `B(z, D S)` by three paths, the middle one of strict type 2; charging `Tmin` per middle
edge, it saves `c_* S`. -/
theorem detour_replacement_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure
        P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℕ) (A₀ a κ : ℝ) (hA₀ : 0 < A₀) (ha : 0 < a)
    (hκ : 0 < κ) :
    ∃ D cstar : ℝ, 1 ≤ D ∧ 0 < cstar ∧ ∃ η S₀ D₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ 1 ≤ D₀ ∧
    ∀ S : ℝ, S₀ ≤ S →
    ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p lag : ℝ) (ψ : ℤ → ℝ),
      2 ≤ n → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∀ (ω : Config 1) (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
        (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
        (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
      IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ' →
      let z := Q.getVert r
      let z' := Q.getVert (r + 1)
      D₀ * S ≤ (z.1 : ℝ) →
      (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
      ∃ (k₁ : ℕ) (u w : Vertex 1) (σ₁ : (latticeGraph 1).Walk (γ.getVert k₁) u)
        (σ₂ : (latticeGraph 1).Walk u w) (σ₃ : (latticeGraph 1).Walk w z'),
        k₁ ≤ γ.length ∧
        σ₁.IsPath ∧ σ₂.IsPath ∧ σ₃.IsPath ∧
        IsStripWalk 0 n σ₁ ∧ IsStripWalk 0 n σ₂ ∧ IsStripWalk 0 n σ₃ ∧
        (∀ x ∈ σ₁.support ++ σ₂.support ++ σ₃.support, ‖point x - point z‖ ≤ D * S) ∧
        (∀ x ∈ σ₂.support, PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) ∧
        ENNReal.ofReal ((walkCost ω σ₁ : ℝ) + (minWeight F : ℝ) * σ₂.length +
            (walkCost ω σ₃ : ℝ) + cstar * S) ≤
          stripTime 0 n ω (γ.getVert k₁) z' :=
  detour_replacement_of_useful_of_inputs_core h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P
    hP μ hμ K A₀ a κ hA₀ ha hκ

end FPPCurvature
