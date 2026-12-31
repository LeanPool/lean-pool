/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import LeanPool.FPPFluctuations.Lattice.Dirs.Estimates
import LeanPool.FPPFluctuations.Lattice.Dirs.Chord
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.Dirs.Induction
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleBound
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.ApGeom.Bounds
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Terminal localization and the initial angular bound for the backward induction. -/

public section

open Filter InnerProductGeometry
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem dirs_norm_pt2_le (a b : ℝ) : ‖pt2 a b‖ ≤ |a| + |b| := by
  rw [apGeom_pt2_norm, Real.sqrt_le_left (by positivity)]
  nlinarith only [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem dirs_term_compare {N : ℤ} (hN : 2 ≤ N) (ω : Config 1)
    (f : ℤ → ℝ) {p : Vertex 1} (hp : InStrip 0 N p) {j : ℤ}
    (γ : (latticeGraph 1).Walk p (vtx N j))
    (hmin : (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) = termCost N ω f p) (k : ℤ) :
    (walkCost ω γ : ℝ) + f j ≤ contactDist N ω p (vtx N k) + f k := by
  rw [← EReal.coe_le_coe_iff, hmin, EReal.coe_add, contactDist_coe hN ω hp
    (crude_inStrip_vtx_right (by omega) k)]
  exact iInf_le _ k

private theorem dirs_vertical_lower (μ : PtNorm 1) {D b : ℝ} (hD : 0 ≤ D) :
    μ.val (pt2 0 1) * |b| - μ.val (pt2 1 0) * D ≤ μ.val (pt2 D b) := by
  have he : pt2 D b + (-D) • pt2 1 0 = b • pt2 0 1 := by
    rw [apGeom_pt2_smul, apGeom_pt2_smul]
    apply pt_ext
    · change D + -D * 1 = b * 0
      ring
    · ext i
      fin_cases i
      change b + -D * 0 = b * 1
      ring
  have hh := map_add_le_add μ.val (pt2 D b) ((-D) • pt2 1 0)
  rw [he, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hD] at hh
  linarith only [hh]

private theorem dirs_rounded_chord_cost (μ : PtNorm 1) {D Dμ t₀ b' : ℝ}
    (hD : 0 ≤ D) (hDμ : 0 ≤ Dμ)
    (hμ : μ.val (pt2 0 (b' - D * t₀)) ≤ Dμ * ‖pt2 0 (b' - D * t₀)‖)
    (hround : |b' - D * t₀| ≤ 1) :
    μ.val (pt2 D b') ≤ D * slopeCost μ t₀ + Dμ := by
  have heq : pt2 D b' = D • pt2 1 t₀ + pt2 0 (b' - D * t₀) := by
    rw [apGeom_pt2_smul]
    apply pt_ext
    · change D = D * 1 + 0
      ring
    · ext i
      fin_cases i
      change b' = D * t₀ + (b' - D * t₀)
      ring
  have hnorm : ‖pt2 0 (b' - D * t₀)‖ ≤ 1 :=
    (dirs_norm_pt2_le _ _).trans (by simpa using hround)
  rw [heq]
  refine (map_add_le_add μ.val _ _).trans ?_
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (hD)]
  have hh := mul_le_mul_of_nonneg_left hnorm (hDμ)
  exact add_le_add_right (hμ.trans (by simpa only [mul_one] using hh)) _

private theorem dirs_length_to_radius {D s J c₁ d : ℝ} (hD : 1 ≤ D) (hDs : D ≤ s)
    (hJ : 0 ≤ J) (hc₁ : 0 < c₁) {length : ℕ} (hz : d ≤ length)
    (hlen : (length : ℝ) ≤ (⌈(1 + J / c₁) * D⌉₊ : ℕ)) :
    d ≤ (3 + J / c₁) * s := by
  have hm := Nat.ceil_lt_add_one (show 0 ≤ (1 + J / c₁) * D by positivity)
  have hMD := mul_le_mul_of_nonneg_left hDs (show 0 ≤ 3 + J / c₁ by positivity)
  exact hz.trans (by linarith only [hlen, hm, hMD, hD])

private theorem dirs_angle_bound {c E D P β s : ℝ} {x v : Pt 1}
    (hc : 0 < c) (hE : 0 ≤ E) (hDpos : 0 < D) (hP : 1 ≤ P) (hβ : 0 ≤ β)
    (hDs : D ≤ s) (hsP : s ≤ P * D)
    (hquad : c * s * angle x v ^ 2 ≤ E * D ^ (1 - 2 * β)) :
    angle x v ≤ (Real.sqrt (E / c) * P ^ β) * s ^ (-β) := by
  have hsp : 0 < s := hDpos.trans_le hDs
  have hdiv : E * D ^ (1 - 2 * β) = E * (D * (D ^ (-β)) ^ 2) := by
    have hh : D * (D ^ (-β)) ^ 2 = D ^ (1 - 2 * β) := by
      calc
        _ = D ^ (1 : ℝ) * (D ^ (-β)) ^ (2 : ℝ) := by rw [Real.rpow_one, Real.rpow_two]
        _ = _ := by
          rw [← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]
          congr 1
          ring
    rw [hh]
  have hθD : angle x v ≤ Real.sqrt (E / c) * D ^ (-β) := by
    apply (sq_le_sq₀ (angle_nonneg _ _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < c * D by positivity)
    have hh := mul_le_mul_of_nonneg_left hDs
      (show 0 ≤ c * angle x v ^ 2 by positivity)
    rw [hdiv] at hquad
    have heq : c * D * (E / c * (D ^ (-β)) ^ 2) = E * (D * (D ^ (-β)) ^ 2) := by field_simp
    rw [heq]
    linarith only [hh, hquad]
  have hneg : D ^ (-β) ≤ P ^ β * s ^ (-β) := by
    have hh := Real.rpow_le_rpow_of_nonpos hsp hsP (neg_nonpos.mpr hβ)
    rw [Real.mul_rpow (by positivity : 0 ≤ P) hDpos.le,
      Real.rpow_neg (by positivity : 0 ≤ P), inv_mul_eq_div, div_le_iff₀ (show 0 < P ^ β by
        positivity)] at hh
    simpa only [mul_comm] using hh
  exact hθD.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hneg (by positivity))

private theorem dirs_exists_terminal_bounds_part1 (μ : PtNorm 1) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (b₀ α L : ℝ) (hL : 0 < L) (v : ℝ≥0) (θ aS C c₁ Cs a β : ℝ) (haS : 1 / 2 < aS)
    (haS₁ : aS < (0.6 : ℝ)) (ha : aS < a) (hβ : 0 < β) (hβa : a ≤ 1 - 2 * β) (hβα : 2 * β ≤ α)
    (A T₁ : ℝ) (hA : 1 ≤ A) (_hT₁ : 1 ≤ T₁) (H T₂ : ℝ) (hH : 1 ≤ H)
    (hchord : ∀ (N : ℤ), 2 ≤ N → ∀ (p : Vertex 1) (l : ℝ), T₂ ≤ l → ∀ (ω : Config 1), RegAbove μ v
        θ aS C c₁ Cs N p l ω → ∀ (R : ℝ), l ≤ R → ∀ (x y : Vertex 1), ‖point x - point p‖ ≤ R →
        ‖point y - point p‖ ≤ R → InStrip 0 N x → InStrip 0 N y → |(↑(y.2 0 - x.2 0) : ℝ)| ≤ 2 *
        |(↑(y.1 - x.1) : ℝ)| → (stripTime 0 N ω x y).toReal ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 →
        ℝ) (point y - point x) + H * R ^ a) (T₃ Dμ : ℝ) (hDμ : 1 ≤ Dμ)
    (hμ : ∀ (w : Pt 1), ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) w ≤ Dμ * ‖w‖) (c : ℝ) (hc : 0 < c)
    (hangle : ∀ (a b : ℝ), c * ‖pt2 a b‖ * angle (pt2 a b) (pt2 1 t₀) ^ 2 ≤ ((↑μ : Seminorm ℝ (Pt
        1)) : Pt 1 → ℝ) (pt2 a b) - ((slopeCost μ t₀ - b₀ * t₀) * a + b₀ * b)) (κ ρ : ℝ)
    (hκ : 0 < κ) (_hρ : 0 < ρ)
    (_hvertical : ∀ (t : ℝ), |t - t₀| ≤ ρ → ∀ (p : ℝ), (∀ (s : ℝ), slopeCost μ t + p * (s - t) ≤
        slopeCost μ s) → |p| ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - κ)
    (_hq : ∀ (u : ℝ), slopeCost μ t₀ + b₀ * (u - t₀) ≤ slopeCost μ u)
    (_hgap : |b₀| ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - κ) (T₄ T₅ : ℝ) :
    let P : ℝ := 1 + 4 * (2 * A + ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 1 0) + κ / 2) / κ
    ∀ (_hP : 1 ≤ P),
    let J : ℝ := 2 * A + (|b₀| + κ / 2) * P
    let E : ℝ := Dμ + |b₀| + H * 3 ^ a + A * P ^ aS + L * (P + 2)
    ∀ (_hE : 0 < E),
    let B : ℝ := √(E / c) * P ^ β
    let T : ℝ := max T₁ (max T₂ (max T₃ (max T₄ T₅)))
    ∀ (_hT : 1 ≤ T) (_hTT₂ : T₂ ≤ T) (N : ℤ) (_hN : 2 ≤ N) (p : Vertex 1) (_hp : InStrip 0 N p)
      (l : ℝ) (_hl : T ≤ l) (_hD : 4 * l ≤ (↑(N - p.1) : ℝ)) (ω : Config 1)
      (_hreg : RegAbove μ v θ aS C c₁ Cs N p l ω) (f : ℤ → ℝ)
      (_hf : ∀ (i j : ℤ), |f i + b₀ * (↑i : ℝ) - (f j + b₀ * (↑j : ℝ))| ≤ L * (↑N : ℝ) ^ (-α) *
          |(↑i : ℝ) - (↑j : ℝ)|) (j : ℤ) (γ : (latticeGraph 1).Walk p (vtx N j))
      (_hmin : (↑((↑(walkCost ω γ) : ℝ) + f j) : EReal) = termCost N ω f p),
    let i : ℤ := p.2 0
    let D : ℝ := (↑(N - p.1) : ℝ)
    let y : Vertex 1 := vtx N j
    let s : ℝ := ‖point y - point p‖
    let b : ℝ := (↑j : ℝ) - (↑i : ℝ)
    ∀ (_hD₀' : 1 ≤ D) (_hDl : l ≤ D) (_hDN : D ≤ (↑N : ℝ)) (_hy : point y - point p = pt2 D b)
      (_hDs : D ≤ s) (_hsb : s ≤ D + |b|) (_habs : |b| ≤ s)
      (_hfreelower : -(A * s ^ aS) ≤ (↑(passageTime ω p y) : ℝ) - ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1
          → ℝ) (pt2 D b)) (_hfreecost : (↑(passageTime ω p (vtx N j)) : ℝ) ≤ (↑(walkCost ω γ) : ℝ))
      (_hhorizontal : ‖point (vtx N i) - point p‖ = D)
      (_htest : (stripTime 0 N ω p (vtx N i)).toReal ≤ A * (‖point (vtx N i) - point p‖ + D ^ aS) ∧
          ((A * D) ^ (0.9 : ℝ) ≤ (↑N : ℝ) → |(stripTime 0 N ω p (vtx N i)).toReal - ((↑μ :
          Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (point (vtx N i) - point p)| ≤ A * D ^ (0.85 : ℝ)))
      (_hcost₀ : (↑(walkCost ω γ) : ℝ) + f j ≤ contactDist N ω p (vtx N i) + f i)
      (_hpowD : D ^ aS ≤ D) (_hcost₁ : (↑(walkCost ω γ) : ℝ) + f j ≤ 2 * A * D + f i)
      (_hpen : -(L * (↑N : ℝ) ^ (-α) * |(↑j : ℝ) - (↑i : ℝ)|) ≤ f j + b₀ * (↑j : ℝ) - (f i + b₀ *
          (↑i : ℝ))) (_hsep : f i - f j ≤ b₀ * b + κ / 2 * |b|) (_hpw : A * s ^ aS ≤ κ / 4 * s)
      (_hvis : ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) * |b| - ((↑μ : Seminorm ℝ (Pt 1)) :
          Pt 1 → ℝ) (pt2 1 0) * D ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 D b))
      (_hbilin : b₀ * b ≤ |b₀| * |b|)
      (_hgapb : |b₀| * |b| ≤ (((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - κ) * |b|)
      (_hsP : s ≤ P * D) (_hcost : (↑(walkCost ω γ) : ℝ) ≤ J * D),
    angle (point (vtx N j) - point p) (pt2 1 t₀) ≤ B * ‖point (vtx N j) - point p‖ ^ (-β) := by
  intro P hP J E hE B T hT hTT₂ N hN p hp l hl hD ω hreg f hf j γ hmin i D y s b hD₀' hDl hDN hy
    hDs hsb habs hfreelower hfreecost hhorizontal htest hcost₀ hpowD hcost₁ hpen hsep hpw hvis
      hbilin hgapb hsP hcost
  let k : ℤ := i + ⌊D * t₀⌋
  let b' : ℝ := (k : ℝ) - i
  have hround : |b' - D * t₀| ≤ 1 := by
    dsimp [b', k]
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (D * t₀)],
      by linarith [Int.floor_le (D * t₀)]⟩
  have hb' : |b'| ≤ 2 * D := by
    have hh := (abs_sub_abs_le_abs_sub b' (D * t₀)).trans hround
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ D)] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left ht₀ (show 0 ≤ D by linarith), hD₀']
  have hy' : point (vtx N k) - point p = pt2 D b' := by rw [dirs_point_sub_pt2]; simp [D, b', i,
    vtx]
  have hy'R : ‖point (vtx N k) - point p‖ ≤ 3 * D := by
    rw [hy']
    exact (dirs_norm_pt2_le D b').trans (by rw [abs_of_nonneg (by linarith : 0 ≤ D)]; linarith)
  have hupper := hchord N hN p l (hTT₂.trans hl) ω hreg (3 * D) (by linarith only [hDl, hD₀'])
    p (vtx N k) (by simpa using (show 0 ≤ 3 * D by positivity)) hy'R hp
    (crude_inStrip_vtx_right (by omega) k) (by
      change |((k - p.2 0 : ℤ) : ℝ)| ≤ 2 * |D|
      rw [Int.cast_sub, abs_of_nonneg (by linarith : 0 ≤ D)]
      exact hb')
  have hroundcost :=
    dirs_rounded_chord_cost μ (by linarith : 0 ≤ D) (zero_le_one.trans hDμ) (hμ _) hround
  have hpen' := (abs_le.mp (hf k j)).2
  have hkdiff : |(k : ℝ) - j| ≤ (P + 2) * D := by
    rw [show (k : ℝ) - j = b' - b by dsimp [b', b]; ring]
    exact (abs_sub _ _).trans (by linarith only [hb', habs.trans hsP])
  have hnα : (N : ℝ) ^ (-α) ≤ D ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hDN (by linarith)
  have hε := mul_le_mul (mul_le_mul_of_nonneg_left hnα hL.le) hkdiff (abs_nonneg _)
    (by positivity : 0 ≤ L * D ^ (-α))
  have hpen'' : f k - f j ≤ b₀ * (b - b') + L * (P + 2) * D ^ (1 - 2 * β) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hD₀'
      (show -α + 1 ≤ 1 - 2 * β by linarith)
    have hh : L * D ^ (-α) * ((P + 2) * D) ≤ L * (P + 2) * D ^ (1 - 2 * β) := by
      rw [show L * D ^ (-α) * ((P + 2) * D) = L * (P + 2) * (D ^ (-α) * D ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add (by linarith : 0 < D)]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    dsimp [b, b']
    linarith only [hpen', hε, hh]
  have hc' := dirs_term_compare hN ω f hp γ hmin k
  change (walkCost ω γ : ℝ) + f j ≤ (stripTime 0 N ω p (vtx N k)).toReal + f k at hc'
  rw [hy'] at hupper
  have hbround : b₀ * (D * t₀ - b') ≤ |b₀| := by
    have hh := mul_le_mul_of_nonneg_left hround (abs_nonneg b₀)
    rw [abs_sub_comm, ← abs_mul, mul_one] at hh
    exact (le_abs_self _).trans hh
  have hpow₁ : (3 * D) ^ a ≤ (3 : ℝ) ^ a * D ^ (1 - 2 * β) := by
    rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ D)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD₀' hβa) (by positivity)
  have hpow₂ : s ^ aS ≤ P ^ aS * D ^ (1 - 2 * β) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hsP (by linarith)).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ P) (by linarith : 0 ≤ D)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD₀' (by linarith)) (by
      positivity)
  have hpow₃ := Real.one_le_rpow hD₀' (show 0 ≤ 1 - 2 * β by linarith)
  have hfinal := hangle D b
  rw [← hy] at hfinal hfreelower
  change c * s * _ ≤ _ at hfinal
  change (passageTime ω p y : ℝ) ≤ _ at hfreecost
  have hquad : c * s * angle (point y - point p) (pt2 1 t₀) ^ 2 ≤ E * D ^ (1 - 2 * β) := by
    dsimp [E]
    nlinarith only [hfinal, hfreelower, hfreecost, hc', hupper, hroundcost, hpen'', hbround,
      mul_le_mul_of_nonneg_left hpow₁ (show 0 ≤ H by positivity),
      mul_le_mul_of_nonneg_left hpow₂ (show 0 ≤ A by positivity),
      mul_le_mul_of_nonneg_left hpow₃ (show 0 ≤ Dμ + |b₀| by positivity)]
  exact dirs_angle_bound hc hE.le (by linarith) hP hβ.le hDs hsP hquad

theorem dirs_exists_terminal_bounds (μ : PtNorm 1) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (α L : ℝ) (hα : 0 < α) (hL : 0 < L)
    (v : ℝ≥0) (θ aS C c₁ Cs a β : ℝ) (hθ : 0 < θ) (haS : 1 / 2 < aS)
    (haS₁ : aS < 0.6) (hC : 0 < C) (hc₁ : 0 < c₁) (hCs : 0 < Cs)
    (ha : aS < a) (hβ : 0 < β) (hβa : a ≤ 1 - 2 * β) (hβα : 2 * β ≤ α) :
    ∃ M B T : ℝ, 1 ≤ M ∧ 0 < B ∧ 1 ≤ T ∧
      ∀ (N : ℤ), 2 ≤ N → ∀ p : Vertex 1, InStrip 0 N p →
      ∀ l : ℝ, T ≤ l → 4 * l ≤ ((N - p.1 : ℤ) : ℝ) →
      ∀ ω : Config 1, RegAbove μ v θ aS C c₁ Cs N p l ω →
      ∀ f : ℤ → ℝ,
        (∀ i j : ℤ, |(f i + b₀ * i) - (f j + b₀ * j)| ≤ L * (N : ℝ) ^ (-α) * |(i : ℝ) - j|) →
        ∀ (j : ℤ) (γ : (latticeGraph 1).Walk p (vtx N j)), γ.IsPath →
          (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) = termCost N ω f p →
          (∀ z ∈ γ.support, ‖point z - point p‖ ≤ M * ‖point (vtx N j) - point p‖) ∧
          angle (point (vtx N j) - point p) (pt2 1 t₀) ≤
            B * ‖point (vtx N j) - point p‖ ^ (-β) := by
  obtain ⟨A, T₁, hA, hT₁, hloc⟩ :=
    exists_regAbove_estimates μ v θ aS C c₁ Cs hθ haS haS₁ hC hc₁ hCs
  obtain ⟨H, T₂, hH, _, hchord⟩ :=
    dirs_exists_strip_chord_upper μ v θ aS C c₁ Cs a hθ haS haS₁ hC hc₁ hCs ha
  obtain ⟨T₃, _, hprefix⟩ := dirs_exists_prefix_cost_cutoff aS Cs (by linarith) (by linarith) hCs
  obtain ⟨Dμ, hDμ, hμ⟩ := dirs_exists_norm_upper μ
  obtain ⟨c, hc, hangle⟩ := exists_mul_angle_sq_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨κ, ρ, hκ, hρ, hvertical⟩ :=
    exists_abs_subgradient_le_norm_e2_sub_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  have hder := hasDerivAt_slopeCost_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  have hq := reg_deriv_supporting_slope μ hder.differentiableAt
  rw [hder.deriv] at hq
  have hgap := hvertical t₀ (by simpa using hρ.le) b₀ hq
  obtain ⟨T₄, h₄⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le (C := L)
    (show 0 < κ / 2 by positivity) hα)
  obtain ⟨T₅, h₅⟩ := eventually_atTop.mp (dirs_eventually_mul_rpow_le (C := A)
    (show 0 < κ / 4 by positivity) (show (0 : ℝ) < 1 - aS by linarith))
  let P := 1 + 4 * (2 * A + μ.val (pt2 1 0) + κ / 2) / κ
  have hP : 1 ≤ P := by
    dsimp [P]
    have h : 0 ≤ 4 * (2 * A + μ.val (pt2 1 0) + κ / 2) / κ := by positivity
    linarith
  let J := 2 * A + (|b₀| + κ / 2) * P
  have hJ : 0 < J := by dsimp [J]; positivity
  let M := 3 + J / c₁
  have hM : 1 ≤ M := by dsimp [M]; linarith [div_nonneg hJ.le hc₁.le]
  let E := Dμ + |b₀| + H * (3 : ℝ) ^ a + A * P ^ aS + L * (P + 2)
  have hE : 0 < E := by dsimp [E]; positivity
  let B := Real.sqrt (E / c) * P ^ β
  let T := max T₁ (max T₂ (max T₃ (max T₄ T₅)))
  have hT : 1 ≤ T := hT₁.trans (le_max_left _ _)
  have hTT₂ : T₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT₃ : T₃ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTT₄ : T₄ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hTT₅ : T₅ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨M, B, T, hM, by positivity, hT, ?_⟩
  intro N hN p hp l hl hD ω hreg f hf j γ hpath hmin
  let i := p.2 0
  let D : ℝ := ((N - p.1 : ℤ) : ℝ)
  let y := vtx N j
  let s := ‖point y - point p‖
  let b : ℝ := (j : ℝ) - i
  have hD₀' : 1 ≤ D := by linarith only [hT, hl, hD]
  have hDl : l ≤ D := by linarith only [hT, hl, hD]
  have hDN : D ≤ N := by
    dsimp [D]
    rw [Int.cast_sub]
    have h := (show (0 : ℝ) ≤ p.1 by exact_mod_cast hp.1)
    linarith
  have hy : point y - point p = pt2 D b := by rw [dirs_point_sub_pt2]; simp [y, D, b, i, vtx]
  have hDs : D ≤ s := by
    rw [show s = ‖point y - point p‖ from rfl, hy]
    exact (le_abs_self D).trans (stripCompare_abs_fst_le_norm (pt2 D b))
  have hsb : s ≤ D + |b| := by
    rw [show s = ‖point y - point p‖ from rfl, hy]
    simpa only [abs_of_nonneg (by linarith : 0 ≤ D)] using dirs_norm_pt2_le D b
  have habs : |b| ≤ s := by
    rw [show s = ‖point y - point p‖ from rfl, hy]
    exact stripCompare_abs_snd_le_norm (pt2 D b)
  have hαN : L * (N : ℝ) ^ (-α) ≤ κ / 2 := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using h₄ N (hTT₄.trans (hl.trans (hDl.trans
      hDN)))
  have hps : ‖point p - point p‖ ≤ s := by
    rw [sub_self, norm_zero]
    exact (zero_le_one.trans hD₀').trans hDs
  have hfreelower := (abs_le.mp (hloc N hN p l ((le_max_left _ _).trans hl) ω hreg s
    (hDl.trans hDs) p y hps le_rfl).1).1
  have hfreecost := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)
  have hhorizontal : ‖point (vtx N i) - point p‖ = D := by
    rw [dirs_point_sub_pt2, show (vtx N i).1 = N from rfl,
      show (vtx N i).2 0 = p.2 0 from rfl, sub_self, ← Int.cast_sub, apGeom_pt2_norm,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq (by linarith)]
  have htest := (hloc N hN p l ((le_max_left _ _).trans hl) ω hreg D hDl p (vtx N i)
    (by simpa using (show 0 ≤ D by linarith)) hhorizontal.le).2.2.2 hp
      (crude_inStrip_vtx_right (by omega) i)
  have hcost₀ := dirs_term_compare hN ω f hp γ hmin i
  have hpowD := Real.rpow_le_rpow_of_exponent_le hD₀' (show aS ≤ 1 by linarith)
  rw [Real.rpow_one] at hpowD
  have hcost₁ : (walkCost ω γ : ℝ) + f j ≤ 2 * A * D + f i := by
    have hh := htest.1
    change contactDist N ω p (vtx N i) ≤ _ at hh
    rw [hhorizontal] at hh
    nlinarith only [hcost₀, hh, mul_le_mul_of_nonneg_left hpowD (show 0 ≤ A by positivity)]
  have hpen := (abs_le.mp (hf j i)).1
  have hsep : f i - f j ≤ b₀ * b + (κ / 2) * |b| := by
    have hh := mul_le_mul_of_nonneg_right hαN (abs_nonneg b)
    dsimp [b] at *
    linarith only [hpen, hh]
  have hpw : A * s ^ aS ≤ (κ / 4) * s := by
    have hh := h₅ s (hTT₅.trans (hl.trans (hDl.trans hDs)))
    rw [show -(1 - aS) = aS - 1 by ring, Real.rpow_sub (by linarith : 0 < s),
      Real.rpow_one, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s), neg_zero, Real.rpow_zero,
        mul_one] at hh
    exact hh
  have hvis := dirs_vertical_lower μ (D := D) (b := b) (by linarith)
  rw [hy] at hfreelower
  have hbilin : b₀ * b ≤ |b₀| * |b| := by rw [← abs_mul]; exact le_abs_self _
  have hgapb := mul_le_mul_of_nonneg_right hgap (abs_nonneg b)
  have hsP : s ≤ P * D := by
    have hsκ := mul_le_mul_of_nonneg_left hsb (show 0 ≤ κ / 2 by positivity)
    have hPD : (κ / 4) * (P * D) =
        (2 * A + μ.val (pt2 1 0) + κ / 2) * D + κ / 4 * D := by dsimp [P]; field_simp; ring
    apply le_of_mul_le_mul_left _ (show 0 < κ / 4 by positivity)
    rw [hPD]
    linarith only [hfreelower, hfreecost, hcost₁, hsep, hpw, hvis, hbilin, hgapb, hsκ,
      mul_nonneg hκ.le (show 0 ≤ D by linarith)]
  have hcost : (walkCost ω γ : ℝ) ≤ J * D := by
    dsimp [J]
    have hh := mul_le_mul_of_nonneg_left (habs.trans hsP) (show 0 ≤ |b₀| + κ / 2 by positivity)
    linarith only [hcost₁, hsep, hbilin, hh]
  refine ⟨?_, ?_⟩
  · intro z hz
    let m := ⌈(1 + J / c₁) * D⌉₊
    have hm := Nat.le_ceil ((1 + J / c₁) * D)
    have hmD : D ≤ m := (le_mul_of_one_le_left (by linarith : 0 ≤ D)
      (by linarith [div_nonneg hJ.le hc₁.le] : 1 ≤ 1 + J / c₁)).trans hm
    have hmlen : γ.length < m := by
      by_contra! h
      have hh := hprefix hreg m (hTT₃.trans (hl.trans (hDl.trans hmD))) (hDl.trans hmD)
        (by simpa only [sub_self, norm_zero] using Nat.cast_nonneg (α := ℝ) m) γ hpath h
      have hm' := mul_le_mul_of_nonneg_left hm hc₁.le
      have he : c₁ * ((1 + J / c₁) * D) = (c₁ + J) * D := by field_simp
      rw [he] at hm'
      linarith only [hh, hm', hcost, mul_nonneg hc₁.le (show 0 ≤ D by linarith)]
    exact dirs_length_to_radius hD₀' hDs hJ.le hc₁
      (locTest_norm_support_le_length γ hz) (by exact_mod_cast hmlen.le)
  · exact dirs_exists_terminal_bounds_part1 μ t₀ ht₀ b₀ α L hL v θ aS C c₁ Cs a β haS haS₁ ha hβ
      hβa hβα A T₁ hA hT₁ H T₂ hH hchord T₃ Dμ hDμ hμ c hc hangle κ ρ hκ hρ hvertical hq hgap T₄
      T₅ hP hE hT hTT₂ N hN p hp l hl hD ω hreg f hf j γ hmin hD₀' hDl hDN hy hDs hsb habs
      hfreelower hfreecost hhorizontal htest hcost₀ hpowD hcost₁ hpen hsep hpw hvis hbilin hgapb
      hsP hcost

end FPPLattice
