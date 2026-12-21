/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Upfzbzm, PackConcl
module

public import LeanPool.Kepler.Text.Packing.LeafCell.SumGammaEstimate
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.Ox3q1h.RealModel
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Qzyzmjc.Qzyzmjc

/-! ### Certified numerics for `tau0`/`mm2` (2026-09-19 fill)

`Flyspeck_constants.bounds` (`#1.54065 < tau0`, `#0.02541 < mm2`) is proved
from first principles: Mathlib's rational π-interval
(`pi_gt_d6`/`pi_lt_d6`, error `10⁻⁶`) plus an alternating-series Taylor
bracket of `sin` derived to order 9 (each step by a derivative-sign
monotonicity argument on `[0, ∞)`, bootstrapped from Mathlib's
`Real.sin_ge_sub_cube`). The bracket pins `arcsin(1/3)` to
`0.3398369 < arcsin(1/3) < 0.3398370` (error `10⁻⁷`), which determines
`sol0 = π/2 − 3·arcsin(1/3)`, `tau0 = 60·arcsin(1/3) − 6π` and
`mm2 = (6·sol0 − π)·√2/(6·tau0)` with ample slack for the two Flyspeck
bounds. All final comparisons are exact rational `norm_num` checks. -/

@[expose] public section

/-! ### Section: `Upfzbzm` -/
noncomputable section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Support kit (UPFZBZM_support_lemmas.hl) -/

private theorem p19_nonneg_of_deriv_nonneg {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
    (fun x hx => hd x (by simpa [interior_Ici] using hx : 0 < x).le)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  linarith

private theorem p19_nonpos_of_deriv_nonpos {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → deriv f x ≤ 0) {t : ℝ} (ht : 0 ≤ t) : f t ≤ 0 := by
  have h := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
    (fun x hx => hd x (by simpa [interior_Ici] using hx : 0 < x).le)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  linarith

private theorem p19_cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
  sub_nonpos.mp <| p19_nonpos_of_deriv_nonpos
    (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) x =
          -Real.sin x + x - x ^ 3 / 6 := by simp (disch := fun_prop); ring
      rw [hd]; linarith [Real.sin_ge_sub_cube hx]) ht

private theorem p19_sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 :=
  sub_nonpos.mp <| p19_nonpos_of_deriv_nonpos
    (f := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) x =
          Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) := by simp (disch := fun_prop); ring
      rw [hd]; linarith [p19_cos_le_taylor4 hx]) ht

private theorem p19_cos_ge_taylor6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t :=
  sub_nonneg.mp <| p19_nonneg_of_deriv_nonneg
    (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) x =
          -Real.sin x + x - x ^ 3 / 6 + x ^ 5 / 120 := by simp (disch := fun_prop); ring
      rw [hd]; linarith [p19_sin_le_taylor5 hx]) ht

private theorem p19_sin_ge_taylor7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t :=
  sub_nonneg.mp <| p19_nonneg_of_deriv_nonneg
    (f := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) x =
          Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
        simp (disch := fun_prop); ring
      rw [hd]; linarith [p19_cos_ge_taylor6 hx]) ht

private theorem p19_cos_le_taylor8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 :=
  sub_nonpos.mp <| p19_nonpos_of_deriv_nonpos
    (f := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.cos s -
          (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) x =
          -Real.sin x + x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
        simp (disch := fun_prop); ring
      rw [hd]; linarith [p19_sin_ge_taylor7 hx]) ht

private theorem p19_sin_le_taylor9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 :=
  sub_nonpos.mp <| p19_nonpos_of_deriv_nonpos
    (f := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880))
    (by fun_prop) (by fun_prop) (by simp)
    (fun x hx => by
      have hd : deriv (fun s : ℝ => Real.sin s -
          (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) x =
          Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) := by
        simp (disch := fun_prop); ring
      rw [hd]; linarith [p19_cos_le_taylor8 hx]) ht

private theorem p19_arcsin_bounds :
    (0.3398369 : ℝ) < Real.arcsin (1 / 3) ∧ Real.arcsin (1 / 3) < 0.3398370 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  set a := Real.arcsin (1 / 3) with hdef
  have hamem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have ht1mem : (0.3398369 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have ht2mem : (0.3398370 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hsa : Real.sin a = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have h9 := p19_sin_le_taylor9 (t := 0.3398369) (by norm_num)
  have hlt : Real.sin 0.3398369 < Real.sin a := by
    rw [hsa]
    have hr : 0.3398369 - 0.3398369 ^ 3 / 6 + 0.3398369 ^ 5 / 120
        - 0.3398369 ^ 7 / 5040 + 0.3398369 ^ 9 / 362880 < (1 : ℝ) / 3 := by norm_num
    linarith
  have h7 := p19_sin_ge_taylor7 (t := 0.3398370) (by norm_num)
  have hgt : Real.sin a < Real.sin 0.3398370 := by
    rw [hsa]
    have hr : (1 : ℝ) / 3 < 0.3398370 - 0.3398370 ^ 3 / 6 + 0.3398370 ^ 5 / 120
        - 0.3398370 ^ 7 / 5040 := by norm_num
    linarith
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt ht1mem hamem).mp hlt,
    (Real.strictMonoOn_sin.lt_iff_lt hamem ht2mem).mp hgt⟩

/-- The regular-tetrahedron solid angle in `arcsin` form:
`sol0 = π/2 − 3·arcsin(1/3)` (via `Real.arccos_eq_pi_div_two_sub_arcsin`). -/
private theorem p19_sol0_eq : sol0 = Real.pi / 2 - 3 * Real.arcsin (1 / 3) := by
  have h : Real.arccos (1 / 3) = Real.pi / 2 - Real.arcsin (1 / 3) :=
    Real.arccos_eq_pi_div_two_sub_arcsin _
  change 3 * Real.arccos (1 / 3) - Real.pi = _
  rw [h]; ring

/-- Flyspeck-constants bound `#1.54065 < tau0` (UPFZBZM_support_lemmas.hl:93),
PROVED here (2026-09-19 pass): Mathlib's certified π-interval
(`Real.pi_gt_d6`/`Real.pi_lt_d6`) + a rigorous 9th-order Taylor bracket of
`sin` (private `p19_sin_le_taylor9`/`p19_sin_ge_taylor7` above) pin
`arcsin(1/3)` between `0.3398369` and `0.3398370`; `tau0 = 60·arcsin(1/3) − 6π`
(unfolded via `Real.arccos_eq_pi_div_two_sub_arcsin`) then gives the bound
with slack `6·10⁻⁶`. No `Flyspeck_constants` dependency remains. -/
private theorem tau0_gt_p19 : 1.54065 < tau0 := by
  obtain ⟨hlow, _⟩ := p19_arcsin_bounds
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsol := p19_sol0_eq
  change (1.54065 : ℝ) < 4 * Real.pi - 20 * sol0
  rw [hsol]
  linarith

/-- Flyspeck-constants bound `#0.02541 < mm2` (UPFZBZM_support_lemmas.hl:101),
PROVED here (2026-09-19 pass) on the same `arcsin(1/3)` bracket
(`p19_arcsin_bounds`): `6·sol0 − π = 2π − 18·arcsin(1/3) > 0.166118`,
`tau0 ≤ 1.540668`, `√2 > 1.414213` (exact rational square check), and
`0.02541 · 9.244008 < 0.166118 · 1.414213` (exact) chain to the bound
with slack `3.5·10⁻⁶`. -/
private theorem mm2_gt_p19 : 0.02541 < mm2 := by
  obtain ⟨hlow, hupp⟩ := p19_arcsin_bounds
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsol := p19_sol0_eq
  have hN : (0.166118 : ℝ) < 6 * sol0 - Real.pi := by rw [hsol]; linarith
  have htauub : tau0 ≤ 1.540668 := by
    have h6 : tau0 = 60 * Real.arcsin (1 / 3) - 6 * Real.pi := by
      change 4 * Real.pi - 20 * sol0 = _
      rw [hsol]; ring
    linarith
  have hs2 : (1.414213 : ℝ) < Real.sqrt 2 := by
    have hsq : (1.414213 : ℝ) ^ 2 < 2 := by norm_num
    exact Real.lt_sqrt_of_sq_lt hsq
  have h6t : (6 : ℝ) * tau0 ≤ 9.244008 := by linarith
  have key : (0.02541 : ℝ) * (6 * tau0) < (6 * sol0 - Real.pi) * Real.sqrt 2 := by
    have hle : (0.166118 : ℝ) ≤ 6 * sol0 - Real.pi := by linarith
    have hprod : (0.166118 : ℝ) * 1.414213 < (6 * sol0 - Real.pi) * Real.sqrt 2 :=
      mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hle hs2 (by norm_num)
        (Real.sqrt_nonneg 2)
    have step1 : (0.02541 : ℝ) * (6 * tau0) ≤ 0.02541 * 9.244008 :=
      mul_le_mul_of_nonneg_left h6t (by norm_num)
    calc (0.02541 : ℝ) * (6 * tau0) ≤ 0.02541 * 9.244008 := step1
      _ < 0.166118 * 1.414213 := by norm_num
      _ < (6 * sol0 - Real.pi) * Real.sqrt 2 := hprod
  have hmm : mm2 = (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0) := rfl
  rw [hmm, lt_div_iff₀ (c := 6 * tau0) (by
    have htau0pos : (0 : ℝ) < tau0 :=
      lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 1.54065) tau0_gt_p19
    linarith)]
  exact key

/-- HOL `tau0_not_zero` (UPFZBZM_support_lemmas.hl:91). -/
theorem tau0_not_zero : tau0 ≠ 0 := by
  have h : (0 : ℝ) < tau0 := lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 1.54065) tau0_gt_p19
  exact ne_of_gt h

/-- HOL `ZERO_LT_MM2_LEMMA` (UPFZBZM_support_lemmas.hl:100). -/
theorem ZERO_LT_MM2_LEMMA : (0 : ℝ) < mm2 := by
  have := mm2_gt_p19
  linarith

/-- HOL `ZERO_LE_MM2_LEMMA` (UPFZBZM_support_lemmas.hl:194). -/
theorem ZERO_LE_MM2_LEMMA : 0 ≤ mm2 := le_of_lt ZERO_LT_MM2_LEMMA

/-- HOL `SQRT_OF_32_lemma` (UPFZBZM_support_lemmas.hl:134). -/
theorem SQRT_OF_32_lemma : Real.sqrt 32 = 8 * Real.sqrt (1 / 2) := by
  rw [show (32 : ℝ) = 8 ^ 2 * (1 / 2) from by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- HOL `m1_minus_12m2` (UPFZBZM_support_lemmas.hl:147): the density gap
identity `mm1 - 12 * mm2 = sqrt(1/2)`; combined with `SQRT_OF_32_lemma` this
is exactly `sqrt 32 = 8 * (mm1 - 12 * mm2)`. -/
theorem m1_minus_12m2 : mm1 - 12 * mm2 = Real.sqrt (1 / 2) := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 from by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hin : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div zero_le_one 2, Real.sqrt_one, div_eq_div_iff (by positivity) (by norm_num),
      ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : tau0 ≠ 0 := tau0_not_zero
  have htau : tau0 = 4 * (Real.pi - 5 * sol0) := by
    unfold tau0 sol0
    ring
  have hD : Real.pi - 5 * sol0 ≠ 0 := by
    intro h0
    apply hne
    rw [htau, h0]
    ring
  have h4D : (4 : ℝ) * (Real.pi - 5 * sol0) ≠ 0 := mul_ne_zero (by norm_num) hD
  have h24D : (24 : ℝ) * (Real.pi - 5 * sol0) ≠ 0 := mul_ne_zero (by norm_num) hD
  have key : mm1 - 12 * mm2 = Real.sqrt 2 / 2 := by
    unfold mm1 mm2
    rw [h8, htau]
    apply mul_right_cancel₀ (b := 24 * (Real.pi - 5 * sol0)) h24D
    field_simp [hD, h4D]
    apply mul_right_cancel₀ hD
    field_simp
    ring
  rw [key, hin]

/-- HOL `pos_lemma` (UPFZBZM_support_lemmas.hl:345): a nonnegativity
constraint on the quadratic-growth constant is removable. -/
theorem pos_lemma (Q : ℝ → ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → Q r ≤ C * r ^ 2) ↔
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → Q r ≤ C * r ^ 2 := by
  constructor
  · rintro ⟨C, -, hC⟩
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    refine ⟨|C|, abs_nonneg C, fun r hr => ?_⟩
    calc Q r ≤ C * r ^ 2 := hC r hr
      _ ≤ |C| * r ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg r)

/-- HOL `negligible_fun_any_C` (UPFZBZM_support_lemmas.hl:366): the
`negligible_fun_0` definition with the C-nonnegativity stripped
(`pos_lemma` applied to `negligible_fun_p`). -/
theorem negligible_fun_any_C (f : V3 → ℝ) (S : Set V3) :
    negligibleFun0 f S ↔ ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      setSum (S ∩ Metric.ball 0 r) f ≤ C * r ^ 2 := by
  unfold negligibleFun0 negligibleFunP
  exact pos_lemma _

/-! ## sum_gamma.hl: SUM_GAMMAX_LMFUN_ESTIMATE (parallel-owned Auto18) -/

/-- GIANT — HOL `SUM_GAMMAX_LMFUN_ESTIMATE` (sum_gamma.hl:53-62): the
cell-cluster inequality (plus TSKAJXY) forces a quadratic lower bound on the
total `gammaX` deficit of the Marchal cells inside `ball 0 r`. The HL proof
(in sum_gamma.hl, module `Sum_gammax_lmfun_estimate`) picks uniform constants
cc1 (BOUND_GAMMA_X_lmfun), cc2 (CARD_MCELL_CONTAINS_POINT_klemma), cc3
(beta-bump bound) and re-groups the cluster sums over the finite cell family.

NEEDS: the leaf_cell / sum_gamma kit — SHIM (2026-09-19): the parallel
PackingAuto18 olean HAS landed in this checkout, so the `_p19` copy now
discharges to `Kepler.Text.PackingAuto18.SUM_GAMMAX_LMFUN_ESTIMATE`
(statement-identical; that theorem is still `sorry`ed upstream in Auto18 —
the giant leaf-cell/sum_gamma chains carry `sorry` there — so this is a
documented transitive-shim fill, deleting the statement duplication). -/
theorem SUM_GAMMAX_LMFUN_ESTIMATE_p19 (V : Set V3) :
    ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V → 1 ≤ r →
      cellClusterInequality V → TSKAJXY_statement →
      c * r ^ 2 ≤ setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
        (fun X => gammaX V X lmfun) :=
  SUM_GAMMAX_LMFUN_ESTIMATE V

/-! ## UPFZBZM.hl -/

/-- HOL `voronoi_open` (sphere.hl:304; pack1.hl:153). `_p19` copy:
PackingAuto2's `voronoiOpen` and PackingAuto16's `voronoiOpenP16` have
identical bodies but are private to their files — keep one public copy at
merge. -/
def voronoiOpenP19 (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

/-- Delta bridge: `fccCompatible` (whose body mentions PackingAuto2's
private `voronoi_open`) transfers along any functional-equality verbatim; the
private constant and the `_p19` copy are definitionally equal (identical
bodies), so a single `exact` closes the transfer. -/
private theorem p19_fcc_congr (V : Set V3) (G : V3 → ℝ)
    (h : ∀ v ∈ V, Real.sqrt 32 ≤ volume.real (voronoiOpenP19 V v) + G v) :
    fccCompatible G V := h

/-- HOL `FCC_COMPATABILITY_FUNC` (UPFZBZM.hl:58-105, part 1 of UPFZBZM):
the explicit functional `G = -vol(voronoi_open) + 8 mm1 - 8 mm2 * (edge
lmfun-sum)` is `fcc_compatible`. Core: `vol(voronoi_open) + G v = 8 mm1 -
8 mm2 * (edge sum)` and `edge sum ≤ 12` (`lmfunInequality`) give
`sqrt 32 = 8 * (mm1 - 12 * mm2) ≤ 8 mm1 - 8 mm2 * (edge sum)`.

DISCHARGES: none (internal part of UPFZBZM; feeds the capstone). -/
theorem FCC_COMPATABILITY_FUNC (V : Set V3) (_hs : saturated V) (_hp : Packing V)
    (_hcc : cellClusterInequality V) (_hT : TSKAJXY_statement)
    (hlm : lmfunInequality V) (G : V3 → ℝ)
    (hG : G = fun u => -volume.real (voronoiOpenP19 V u) + 8 * mm1 -
      8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
        (fun v => lmfun (hl [u, v]))) : fccCompatible G V := by
  subst hG
  refine p19_fcc_congr V _ ?_
  intro v hv
  show Real.sqrt 32 ≤ volume.real (voronoiOpenP19 V v) +
    (-volume.real (voronoiOpenP19 V v) + 8 * mm1 -
      8 * mm2 * setSum {w | w ∈ V ∧ w ≠ v ∧ dist v w ≤ 2 * h0}
        (fun w => lmfun (hl [v, w])))
  obtain ⟨S, hSdef, hsum⟩ : ∃ S : ℝ,
      S = setSum {w | w ∈ V ∧ w ≠ v ∧ dist v w ≤ 2 * h0}
        (fun w => lmfun (hl [v, w])) ∧ S ≤ 12 :=
    ⟨_, rfl, hlm v hv⟩
  rw [← hSdef]
  have h8 : 8 * mm2 * S ≤ 96 * mm2 := by
    have h10 : (8 : ℝ) * mm2 * S ≤ 8 * mm2 * 12 :=
      mul_le_mul_of_nonneg_left hsum (by linarith [ZERO_LE_MM2_LEMMA])
    have h12 : (8 : ℝ) * mm2 * 12 = 96 * mm2 := by ring
    linarith
  have key : Real.sqrt 32 = 8 * mm1 - 96 * mm2 := by
    rw [SQRT_OF_32_lemma, ← m1_minus_12m2]
    ring
  calc Real.sqrt 32 = 8 * mm1 - 96 * mm2 := key
    _ ≤ 8 * mm1 - 8 * mm2 * S := by linarith
    _ = volume.real (voronoiOpenP19 V v) +
        (-volume.real (voronoiOpenP19 V v) + 8 * mm1 - 8 * mm2 * S) := by ring

/-! ### setSum rearrangement kit for the `NEGLIGIBLE_FUNC` body

UPFZBZM.hl:113-220 runs the whole part-2 argument as `SUM_ADD`/`SUM_SUB`/
`SUM_NEG`/`SUM_CONST`/`SUM_LMUL` re-indexings of HOL `sum` over the finite
families `V ∩ ball (vec 0, r)` and `B = {X | X ⊆ ball (vec 0, r) ∧ mcell_set
V X}`. The Lean `setSum` (junk 0 on infinite sets) supports the same
algebra; `_p19`-private to avoid clashing with the parallel lanes
(cf. PackingAuto2's private `setSumCongr_p2`). -/

/-- Pointwise congruence of the summand (same junk-0 convention on both
sides; pattern of PackingAuto2's private `setSumCongr_p2`). -/
private theorem p19_setSumCongr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  by_cases hs : Set.Finite s <;> simp only [setSum, hs, ↓reduceDIte]
  exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)

/-- HOL `SUM_ADD` in `setSum` form. -/
private theorem p19_setSum_add {α : Type*} {s : Set α} (f g : α → ℝ) :
    setSum s (fun a => f a + g a) = setSum s f + setSum s g := by
  by_cases hs : Set.Finite s <;> simp only [setSum, hs, ↓reduceDIte]
  · exact Finset.sum_add_distrib
  · simp

/-- HOL `SUM_SUB` in `setSum` form. -/
private theorem p19_setSum_sub {α : Type*} {s : Set α} (f g : α → ℝ) :
    setSum s (fun a => f a - g a) = setSum s f - setSum s g := by
  by_cases hs : Set.Finite s <;> simp only [setSum, hs, ↓reduceDIte]
  · rw [Finset.sum_sub_distrib]
  · simp

/-- HOL `SUM_NEG` in `setSum` form. -/
private theorem p19_setSum_neg {α : Type*} {s : Set α} (f : α → ℝ) :
    setSum s (fun a => -f a) = -setSum s f := by
  by_cases hs : Set.Finite s <;> simp only [setSum, hs, ↓reduceDIte]
  · rw [Finset.sum_neg_distrib]
  · simp

/-- HOL `SUM_LMUL` in `setSum` form. -/
private theorem p19_setSum_smul {α : Type*} {s : Set α} (c : ℝ) (f : α → ℝ) :
    setSum s (fun a => c * f a) = c * setSum s f := by
  by_cases hs : Set.Finite s <;> simp only [setSum, hs, ↓reduceDIte]
  · exact (Finset.mul_sum _ _ _).symm
  · simp

/-- HOL `SUM_CONST` in `setSum` form, folded into the `Nat.card` shape of
`KIZHLTL2` (finiteness consumed from `Statement.Packing.finite_inter_ball`). -/
private theorem p19_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  simp only [setSum, hs, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

/-- The `T1 + T2 + T3 = Σ_B gammaX` regrouping core over the finite cell
family `B` (finiteness is consumed exactly where the HL proof consumes
`FINITE_MCELL_SET_LEMMA`, PackingAuto15). -/
private theorem p19_setSum_split3 {s : Set (Set V3)} (hf : s.Finite)
    (volF tsF inG : Set V3 → ℝ) (a b : ℝ) :
    setSum s volF - a * setSum s tsF + b * setSum s inG
      = setSum s (fun X => volF X - a * tsF X + b * inG X) := by
  simp only [setSum, hf, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- The epsilon-fixed pair representation of an edge: if `e` is a two-point
set `{u, v}` then `Classical.epsilon` returns a pair whose unordered pair is
`e` (used to align the `gammaX` and `KIZHLTL4` guard encodings). -/
private theorem p19_epsilon_pair {e : Set V3} (h : ∃ p : V3 × V3, e = {p.1, p.2}) :
    {(Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).1,
      (Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).2} = e :=
  Eq.symm (Classical.epsilon_spec_aux (by infer_instance)
    (fun w : V3 × V3 => e = {w.1, w.2}) h)

open Classical in
/-- The two encodings of the cell-edge inner sum agree: `gammaX` (PA2:448)
guards on `e ∈ edgeX V X` and then fixes the pair representation `q` of `e`
by `Classical.epsilon`, while `KIZHLTL4` (PackingAuto16:310) fixes `q` first
and guards on `{q.1, q.2} ∈ edgeX V X`. On the summation domain `edgeX V X`
every `e` is a pair `{u, v}`, so the two guards coincide. -/
private theorem p19_inner_guard_congr (V X : Set V3) :
    setSum (edgeX V X) (fun e =>
        if e ∈ edgeX V X then
          let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
          dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
        else 0)
      = setSum (edgeX V X) (fun e =>
          let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
          if {q.1, q.2} ∈ edgeX V X then
            dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
          else 0) := by
  refine p19_setSumCongr (fun e he => ?_)
  simp only [edgeX, Set.mem_ofPred_eq] at he
  obtain ⟨u, v, rfl, hu, hv, hne⟩ := he
  have hmemUV : {u, v} ∈ edgeX V X := ⟨u, v, rfl, hu, hv, hne⟩
  simp only []
  rw [p19_epsilon_pair (e := {u, v}) ⟨(u, v), rfl⟩]

/-- GIANT — HOL `NEGLIGIBLE_FUNC` (UPFZBZM.hl:66-220, part 2 of UPFZBZM):
the same functional `G` has quadratic growth (`negligible_fun_0`). HL proof
architecture: split `sum (V ∩ ball 0 r) G = sum f1 + sum f3 - sum f4`
(SUM_ADD/SUB/NEG/CONST/LMUL over the finite packing — NEEDS FINITE_PACK_LEMMA
/ `Packing3.KIUMVTC`); bound `sum f1` by KIZHLTL1 (volume of the cells vs
Voronoi volume, `c * r^2`), `sum f3` (`&CARD * 8 mm1`) by KIZHLTL2
(`c' * r^2`), the edge term `f4` by KIZHLTL4 (`c'' * r^2`), and the total
`T1 + T2 + T3 = sum {X | X ⊆ ball 0 r ∧ mcell_set V X} (gammaX V X lmfun)`
by SUM_GAMMAX_LMFUN_ESTIMATE (`c''' * r^2`) — the regrouping is SUM_ADD/SUB/
LMUL over the finite cell family (NEEDS FINITE_MCELL_SET_LEMMA, PackingAuto15)
plus the `gammaX` unfolding; the witness constant is `G = -c''' - c - c' -
c''`.

DISCHARGES: none (internal part of UPFZBZM; feeds the capstone). -/
theorem NEGLIGIBLE_FUNC (V : Set V3) (hs : saturated V) (hp : Packing V)
    (hcc : cellClusterInequality V) (_hT : TSKAJXY_statement)
    (_hlm : lmfunInequality V) (G : V3 → ℝ)
    (hG : G = fun u => -volume.real (voronoiOpenP19 V u) + 8 * mm1 -
      8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
        (fun v => lmfun (hl [u, v]))) : negligibleFun0 G V := by
  subst hG
  classical
  rw [negligible_fun_any_C]
  -- the four upstream inputs (KIZHLTL.hl ×3 + sum_gamma.hl)
  obtain ⟨c, hc1⟩ := KIZHLTL1 V
  obtain ⟨c', hc2⟩ := KIZHLTL2 V
  obtain ⟨c'', hc3⟩ := KIZHLTL4 V
  obtain ⟨c''', hc4⟩ := SUM_GAMMAX_LMFUN_ESTIMATE_p19 V
  refine ⟨-c''' - c - c' - c'', fun r hr => ?_⟩
  -- finiteness of the two summation families (HL FINITE_PACK_LEMMA via
  -- `Statement.Packing.finite_inter_ball`, FINITE_MCELL_SET_LEMMA via PA15)
  have hfinV : (V ∩ Metric.ball 0 r).Finite := hp.finite_inter_ball r
  have hfinB : ({X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}).Finite :=
    FINITE_MCELL_SET_LEMMA V r hp hs
  -- the three cell-family aggregates (HL abbreviations T1/T2/T3)
  obtain ⟨T1, hT1⟩ : ∃ T : ℝ,
      T = setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} volume.real :=
    ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : ℝ, T = -((2 * mm1 / Real.pi) *
      setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (totalSolid V)) :=
    ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T : ℝ, T = (8 * mm2 / Real.pi) *
      setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
        (fun X : Set V3 => setSum (edgeX V X) fun e =>
          let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
          if {q.1, q.2} ∈ edgeX V X then
            dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
          else 0) :=
    ⟨_, rfl⟩
  -- Σ_B gammaX unfolds to the vol / totalSolid / edge triple, with the
  -- inner epsilon-guard aligned to KIZHLTL4's encoding
  have hgam : setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
      (fun X => gammaX V X lmfun)
      = setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (fun X : Set V3 =>
          volume.real X - (2 * mm1 / Real.pi) * totalSolid V X
            + (8 * mm2 / Real.pi) * setSum (edgeX V X) fun e =>
              let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
              if {q.1, q.2} ∈ edgeX V X then
                dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
              else 0) := by
    refine p19_setSumCongr (fun X _ => ?_)
    unfold gammaX
    rw [p19_inner_guard_congr V X]
  -- the `T1 + T2 + T3 = Σ_B gammaX` regrouping over the finite family B
  have hsplitB : setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} volume.real
        - (2 * mm1 / Real.pi) *
          setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (totalSolid V)
        + (8 * mm2 / Real.pi) *
          setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
            (fun X : Set V3 => setSum (edgeX V X) fun e =>
              let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
              if {q.1, q.2} ∈ edgeX V X then
                dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
              else 0)
      = setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (fun X : Set V3 =>
          volume.real X - (2 * mm1 / Real.pi) * totalSolid V X
            + (8 * mm2 / Real.pi) * setSum (edgeX V X) fun e =>
              let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
              if {q.1, q.2} ∈ edgeX V X then
                dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
              else 0) :=
    p19_setSum_split3 hfinB volume.real (totalSolid V) (fun X : Set V3 =>
      setSum (edgeX V X) fun e =>
        let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
        if {q.1, q.2} ∈ edgeX V X then
          dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
        else 0) (2 * mm1 / Real.pi) (8 * mm2 / Real.pi)
  have hregroup : T1 + T2 + T3
      = setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
          (fun X => gammaX V X lmfun) := by
    linarith [hT1, hT2, hT3, hsplitB, hgam]
  have hkey : c''' * r ^ 2 ≤ T1 + T2 + T3 := by
    linarith [hc4 r hs hp hr hcc _hT, hregroup]
  -- sum(V ∩ ball 0 r) G = sum f1 + sum f3 - sum f4 (HL f1/f2/f3/f4/f5 split)
  have hsplit : setSum (V ∩ Metric.ball 0 r)
        (fun u : V3 => -volume.real (voronoiOpenP19 V u) + 8 * mm1 -
          8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
            (fun v => lmfun (hl [u, v])))
      = setSum (V ∩ Metric.ball 0 r)
          (fun u : V3 => -volume.real (voronoiOpenP19 V u)) +
        setSum (V ∩ Metric.ball 0 r) (fun u : V3 => 8 * mm1 -
          8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
            (fun v => lmfun (hl [u, v]))) := by
    have hre : setSum (V ∩ Metric.ball 0 r)
        (fun u : V3 => -volume.real (voronoiOpenP19 V u) + 8 * mm1 -
          8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
            (fun v => lmfun (hl [u, v])))
        = setSum (V ∩ Metric.ball 0 r) (fun u : V3 =>
            -volume.real (voronoiOpenP19 V u) +
              (8 * mm1 - 8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
                (fun v => lmfun (hl [u, v])))) :=
      p19_setSumCongr (fun u _ => by ring)
    rw [hre, p19_setSum_add]
  have hsplit2 : setSum (V ∩ Metric.ball 0 r) (fun u : V3 => 8 * mm1 -
        8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v])))
      = setSum (V ∩ Metric.ball 0 r) (fun _ : V3 => (8 : ℝ) * mm1)
        - 8 * mm2 * setSum (V ∩ Metric.ball 0 r) (fun u : V3 =>
            setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
              (fun v => lmfun (hl [u, v]))) := by
    rw [p19_setSum_sub, p19_setSum_smul (8 * mm2) (fun u : V3 =>
      setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0} (fun v => lmfun (hl [u, v])))]
  -- bound sum f1 by KIZHLTL1 (voronoiOpenP16 summand is definitionally the
  -- voronoiOpenP19 one, so the ascribed statement type-checks verbatim)
  have hb1 : setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} volume.real
        + c * r ^ 2
      ≤ setSum (V ∩ Metric.ball 0 r)
          (fun u : V3 => volume.real (voronoiOpenP19 V u)) :=
    hc1 r hs hp hr
  have hneg1 : setSum (V ∩ Metric.ball 0 r)
      (fun u : V3 => -volume.real (voronoiOpenP19 V u))
      = -setSum (V ∩ Metric.ball 0 r)
          (fun u : V3 => volume.real (voronoiOpenP19 V u)) :=
    p19_setSum_neg _
  have hb1' : setSum (V ∩ Metric.ball 0 r)
      (fun u : V3 => -volume.real (voronoiOpenP19 V u)) ≤ -T1 - c * r ^ 2 := by
    linarith [hneg1, hb1, hT1]
  -- bound sum f3 by KIZHLTL2 (SUM_CONST fold + card shape)
  have hb2 : ((Nat.card ((V ∩ Metric.ball 0 r : Set V3)) : ℕ) : ℝ) * 8 * mm1
        + c' * r ^ 2
      ≤ (2 * mm1 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (totalSolid V) :=
    hc2 r hs hp hr
  have hconst : setSum (V ∩ Metric.ball 0 r) (fun _ : V3 => (8 : ℝ) * mm1)
      = ((Nat.card ((V ∩ Metric.ball 0 r : Set V3)) : ℕ) : ℝ) * 8 * mm1 :=
    p19_setSum_const hfinV (8 * mm1) |>.trans (by ring)
  have hb2' : setSum (V ∩ Metric.ball 0 r) (fun _ : V3 => (8 : ℝ) * mm1)
      ≤ -T2 - c' * r ^ 2 := by
    linarith [hconst, hb2, hT2]
  -- bound sum f4 by KIZHLTL4
  have hb3 : (8 * mm2 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
          (fun X : Set V3 => setSum (edgeX V X) fun e =>
            let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
            if {q.1, q.2} ∈ edgeX V X then
              dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
            else 0)
      + c'' * r ^ 2 ≤
      8 * mm2 * setSum (V ∩ Metric.ball 0 r)
        (fun u : V3 => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v]))) :=
    hc3 r hs hp hr
  have hb3' : T3 + c'' * r ^ 2 ≤ 8 * mm2 * setSum (V ∩ Metric.ball 0 r)
      (fun u : V3 => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
        (fun v => lmfun (hl [u, v]))) := by
    linarith [hT3, hb3]
  -- witness arithmetic: C = -c''' - c - c' - c''
  have hwit : (-c''' - c - c' - c'') * r ^ 2
      = -(c''' * r ^ 2) - (c * r ^ 2 + c' * r ^ 2 + c'' * r ^ 2) := by ring
  linarith [hsplit, hsplit2, hb1', hb2', hb3', hkey, hwit]

/-- HOL `UPFZBZM` (UPFZBZM.hl:227-235), the book-lemma capstone: from the
cluster/density hypothesis bundle there exists an `fcc_compatible` and
`negligible_fun_0` functional (witness: the functional of parts 1-2).

DISCHARGES: PackingAuto2.UPFZBZM_concl (PackingAuto2.lean:850). -/
theorem UPFZBZM (V : Set V3) (hs : saturated V) (hp : Packing V)
    (hcc : cellClusterInequality V) (hT : TSKAJXY_statement)
    (hlm : lmfunInequality V) :
    ∃ G : V3 → ℝ, negligibleFun0 G V ∧ fccCompatible G V := by
  refine ⟨fun u => -volume.real (voronoiOpenP19 V u) + 8 * mm1 -
    8 * mm2 * setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
      (fun v => lmfun (hl [u, v])),
    NEGLIGIBLE_FUNC V hs hp hcc hT hlm _ rfl,
    FCC_COMPATABILITY_FUNC V hs hp hcc hT hlm _ rfl⟩

/-! ## RDWKARC.hl -/

/-- HOL `JGXZYGW` (pack1.hl:519) — `_p19` copy. NOTE: PackingAuto1 carries a
ported `JGXZYGW` (over `Space3` with its private `fcc_compatible`-style
hypotheses), but its olean is not built in this checkout, so the statement is
copied here against the PackingAuto2 encoding (`volume.real`,
`fccCompatible`, `negligibleFunP`). NEEDS discharged (2026-09-29): the chain
is now carried by the new leaf module `Kepler.Text.PackingJGXZYGW`
(`jgxzygw_p`, axioms standard-three only); see docs/jgxzygw-scout.md §5. -/
private theorem JGXZYGW_p19 (S : Set V3) (p : V3) (hV : Packing S)
    (hs : saturated S)
    (hA : ∃ A : V3 → ℝ, fccCompatible A S ∧ negligibleFunP A S p) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r) /
        volume.real (Metric.ball p r) ≤ Real.pi / Real.sqrt 18 + c / r := by
  obtain ⟨A, hfcc, hneg⟩ := hA
  obtain ⟨C, hC0, hC⟩ := hneg
  exact jgxzygw_p S p hV hs ⟨A, fun v hv => hfcc v hv, C, hC0,
    fun r hr hfin => by simpa only [setSum, hfin, ↓reduceDIte] using hC r hr⟩

/-- HOL `JGXZYGW_KY` (RDWKARC.hl:76-91): `JGXZYGW` at the origin with the
`negligible_fun_0` functional form. -/
theorem JGXZYGW_KY (S : Set V3) (hV : Packing S) (hs : saturated S)
    (hA : ∃ A : V3 → ℝ, fccCompatible A S ∧ negligibleFun0 A S) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball (0 : V3) r) /
        volume.real (Metric.ball (0 : V3) r) ≤ Real.pi / Real.sqrt 18 + c / r :=
  JGXZYGW_p19 S 0 hV hs hA

/-- HOL `PACKING_TRANS` (RDWKARC.hl:115): packings are translation
invariant. -/
theorem PACKING_TRANS (V : Set V3) (hV : Packing V) (x : V3) :
    Packing {u | u + x ∈ V} := fun u hu v hv hlt =>
  add_right_cancel (hV _ hu _ hv (by simpa only [dist_add_right] using hlt))

/-- The circumradius of a two-point set is half the distance
(RDWKARC.hl `RADV_TRANS_EQ` core: `radV {u,v}` via `Marchal_cells_3.HL_2`). -/
private theorem radV_pair (u v : V3) (huv : u ≠ v) :
    radV {u, v} = dist u v / 2 := by
  have hmem : AffineMap.lineMap (k := ℝ) u v (1 / 2) ∈ (affineSpan ℝ {u, v} : Set V3) :=
    AffineMap.lineMap_mem_affineSpan_pair (1 / 2) u v
  have hmd1 : dist u v / 2 = dist (AffineMap.lineMap (k := ℝ) u v (1 / 2)) u := by
    rw [dist_lineMap_left]
    norm_num
    ring
  have hmd2 : dist u v / 2 = dist (AffineMap.lineMap (k := ℝ) u v (1 / 2)) v := by
    rw [dist_lineMap_right]
    norm_num
    ring
  have hwit : ∃ y : V3, y ∈ (affineSpan ℝ {u, v} : Set V3) ∧
      ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist y w := by
    refine ⟨AffineMap.lineMap (k := ℝ) u v (1 / 2), hmem, dist u v / 2, fun w hw => ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | rfl
    · exact hmd1
    · exact hmd2
  have hcc : (fun v0 : V3 => v0 ∈ (affineSpan ℝ {u, v} : Set V3) ∧
      ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist v0 w) (circumcenter {u, v}) :=
    Classical.epsilon_spec hwit
  obtain ⟨hccmem, c₀, hc₀⟩ := hcc
  have hu : u ∈ (affineSpan ℝ {u, v} : Set V3) := mem_affineSpan (k := ℝ) (by simp)
  have hdir : circumcenter {u, v} - u ∈ vectorSpan ℝ {u, v} := by
    have h5 : circumcenter {u, v} -ᵥ u ∈ (affineSpan ℝ {u, v}).direction :=
      AffineSubspace.vsub_mem_direction hccmem hu
    rwa [direction_affineSpan] at h5
  rw [vectorSpan_pair (k := ℝ) u v] at hdir
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
  have ht' : t • (u - v) = circumcenter {u, v} - u := ht
  have hduv : dist u v ≠ 0 := fun hzz => huv (dist_eq_zero.mp hzz)
  have h1 : |t| * dist u v = dist (circumcenter {u, v}) u := by
    rw [dist_eq_norm, dist_eq_norm, ← ht', norm_smul, Real.norm_eq_abs]
  have hv2 : circumcenter {u, v} - v = (t + 1) • (u - v) := by
    rw [show (t + 1) • (u - v) = t • (u - v) + (u - v) from by rw [add_smul, one_smul], ht']
    abel
  have h2 : |t + 1| * dist u v = dist (circumcenter {u, v}) v := by
    rw [dist_eq_norm, dist_eq_norm, hv2, norm_smul, Real.norm_eq_abs]
  have habs : |t| = |t + 1| := by
    have h3 : |t| * dist u v = |t + 1| * dist u v := by
      rw [h1, h2, ← hc₀ _ (Set.mem_insert u {v}),
        ← hc₀ _ (Set.mem_insert_of_mem _ (by simp))]
    exact mul_right_cancel₀ hduv h3
  have hhalf : t = -(1 / 2) := by
    rcases abs_eq_abs.mp habs with h | h
    · linarith
    · linarith
  have hfin : dist (circumcenter {u, v}) u = dist u v / 2 := by
    rw [← h1, hhalf, abs_of_neg (show (0 : ℝ) > -(1 / 2) from by norm_num)]
    ring
  have hQ : (fun c : ℝ => ∀ w ∈ ({u, v} : Set V3),
      c = dist (circumcenter {u, v}) w) (radV {u, v}) :=
    Classical.epsilon_spec
      (p := fun c : ℝ => ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter {u, v}) w)
      ⟨c₀, hc₀⟩
  rw [hQ u (Set.mem_insert u {v})]
  exact hfin

/-- HOL `RADV_TRANS_EQ` (RDWKARC.hl:171): the circumradius of a pair is
translation invariant. -/
theorem RADV_TRANS_EQ (u v x : V3) (h : ¬(u = v)) :
    radV {u, v} = radV {u + x, v + x} := by
  rw [radV_pair u v h, radV_pair (u + x) (v + x) (by simp [h]), dist_add_right]

end Kepler.Text
end

/-! ### Section: `PackConcl` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory EuclideanGeometry

/-- `hl` re-indexing bridge: `hl [0, a] = hl [u, a + u]` for `a ≠ 0`
(RDWKARC.hl closing segment; via `RADV_TRANS_EQ` and the `setOfList` pair
form, same route as PA2's private `hlPairAdd_p2`). -/
private theorem hlPairAdd_pc {a u : V3} (ha : a ≠ 0) : hl [0, a] = hl [u, a + u] := by
  classical
  have hsl : ∀ x y : V3, ([x, y].toFinset : Set V3) = {x, y} := by
    intro x y
    ext b
    simp
  have hkey := RADV_TRANS_EQ (0 : V3) a u (Ne.symm ha)
  rw [zero_add] at hkey
  change radV (([0, a] : List V3).toFinset : Set V3) =
    radV (([u, a + u] : List V3).toFinset : Set V3)
  rw [hsl, hsl]
  exact hkey

/-- `setSum` respects pointwise congruence of the summand (same route as PA2's
private `setSumCongr_p2`). -/
private theorem setSumCongr_pc {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  by_cases hs : Set.Finite s
  · unfold setSum
    simp only [hs, ↓reduceDIte]
    exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)
  · unfold setSum
    simp only [hs, ↓reduceDIte]

/-- `setSum` re-indexes along an injective image (Lean form of HOL
`SUM_EQ_GENERAL_INVERSES`; junk convention wagers finiteness on both sides,
same route as PA2's private `setSumImage_p2`). -/
private theorem setSumImage_pc (g : V3 → V3) (A : Set V3) (f : V3 → ℝ)
    (hinj : Set.InjOn g A) (hA : A.Finite) :
    setSum (g '' A) f = setSum A (fun a => f (g a)) := by
  classical
  have himg : (g '' A).Finite := hA.image g
  unfold setSum
  simp only [himg, hA, ↓reduceDIte, Set.Finite.toFinset_image g hA himg,
    Finset.sum_image (fun a ha b hb h => hinj (hA.mem_toFinset.mp ha)
      (hA.mem_toFinset.mp hb) h)]

/-- HOL `RDWKARC` (RDWKARC.hl:180-314), `_pc` re-wiring of the
`RDWKARC_concl` assembly: unpack `¬kepler_conjecture` to a failing witness
`V`; if `lmfunInequality V` held, `UPFZBZM` (PackingAuto19) + `JGXZYGW_KY`
would give the density bound — contradiction; hence some `u ∈ V` has edge
lmfun-sum `> 12`; the witness `{v | v + u ∈ V} ∩ ballAnnulus` is a packing
(`PACKING_TRANS`) inside the annulus, and its annulus sum re-indexes along
`v ↦ v + u` to the `V`-edge sum (`setSumImage_pc` / `setSumCongr_pc`,
packing separation for the `v = u` junk case, `hl` translation invariance via
`RADV_TRANS_EQ`).

Replaces the `PackingAuto2.RDWKARC_concl` consumer edge of
`PACKING_CHAPTER_MAIN_CONCLUSION` (F1 UPFZBZM re-wire, 2026-11-03). -/
theorem rdwkarcConcl_pc : ¬keplerConjecture →
    (∀ V : Set V3, Packing V → saturated V → cellClusterInequality V) →
    TSKAJXY_statement →
    ∃ V : Set V3, Packing V ∧ V ⊆ ballAnnulus ∧ ¬localAnnulusInequality V := by
  intro hkc hcc hT
  -- RDWKARC.hl:189-193 — unpack `¬kepler_conjecture` to a failing witness.
  obtain ⟨V, hP, hs, hden⟩ : ∃ V : Set V3, Packing V ∧ saturated V ∧
      ¬(∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        volume.real (((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 r : Set V3)) /
          volume.real (Metric.ball (0 : V3) r) ≤ Real.pi / Real.sqrt 18 + c / r) := by
    by_contra hex
    refine hkc fun V hV => ?_
    by_contra hc
    exact hex ⟨V, hV.1, hV.2, hc⟩
  -- RDWKARC.hl:196-215 — `lmfunInequality V` would give the density bound
  -- via UPFZBZM + JGXZYGW_KY; contradiction.
  have hnlm : ¬lmfunInequality V := by
    intro hlm
    obtain ⟨G, hG0, hGf⟩ := UPFZBZM V hs hP (hcc V hP hs) hT hlm
    exact hden (JGXZYGW_KY V hP hs ⟨G, hGf, hG0⟩)
  -- RDWKARC.hl:217-222 — extract `u ∈ V` with edge lmfun-sum > 12.
  obtain ⟨u, hu, hsum⟩ : ∃ u : V3, u ∈ V ∧
      12 < setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
        (fun v => lmfun (hl [u, v])) := by
    by_contra hall
    push Not at hall
    exact hnlm hall
  have hPT : Packing {v : V3 | v + u ∈ V} := PACKING_TRANS V hP u
  -- Membership of the witness in terms of distances (annulus ↔ edge set).
  have hAann : ∀ v : V3, v ∈ {w : V3 | w + u ∈ V} ∩ ballAnnulus →
      v + u ∈ V ∧ dist 0 v ≤ 2 * h0 ∧ 2 ≤ dist 0 v := by
    intro v hv
    rw [Set.mem_inter_iff] at hv
    obtain ⟨hm, hann⟩ := hv
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball] at hann
    refine ⟨hm, ?_, ?_⟩
    · rw [dist_comm]; exact hann.1
    · rw [dist_comm]; exact le_of_not_gt hann.2
  have hballmem : ∀ v : V3, dist 0 v ≤ 2 * h0 → 2 ≤ dist 0 v → v ∈ ballAnnulus := by
    intro v hle h2
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball]
    refine ⟨?_, ?_⟩
    · rw [dist_comm]; exact hle
    · intro hb
      rw [dist_comm] at hb
      exact absurd hb (not_lt.2 h2)
  have hAfin : ({v : V3 | v + u ∈ V} ∩ ballAnnulus).Finite := by
    refine Set.Finite.subset (hPT.finite_inter_ball (2 * h0 + 1)) ?_
    intro v hv
    obtain ⟨hm, hle, -⟩ := hAann v hv
    refine Set.mem_inter hm (Metric.mem_ball.2 ?_)
    rw [dist_comm]
    linarith
  refine ⟨{v : V3 | v + u ∈ V} ∩ ballAnnulus, ?_, Set.inter_subset_right, ?_⟩
  · -- packing of the witness: PACKING_TRANS then subset.
    intro a ha b hb hlt
    rw [Set.mem_inter_iff] at ha hb
    exact hPT a ha.1 b hb.1 hlt
  · -- RDWKARC.hl:226-314 — the annulus sum re-indexes to the V-edge sum.
    intro hLAI
    have hinj : Set.InjOn (fun a : V3 => a + u)
        ({v : V3 | v + u ∈ V} ∩ ballAnnulus) := fun _ _ _ _ h => add_right_cancel h
    have hTeq : {v : V3 | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0} =
        (fun a : V3 => a + u) '' ({v : V3 | v + u ∈ V} ∩ ballAnnulus) := by
      ext w
      constructor
      · rintro ⟨hwV, hwu, hdu⟩
        have hdu2 : dist 0 (w - u) = dist u w := by
          rw [dist_eq_norm, dist_eq_norm]; abel_nf
        have h2wu : 2 ≤ dist u w := Packing.dist_ge_two hP hu hwV (Ne.symm hwu)
        have hVin : w - u + u = w := by abel
        have hinV : (w - u) + u ∈ V := by rw [hVin]; exact hwV
        have hle : dist 0 (w - u) ≤ 2 * h0 := by rw [hdu2]; exact hdu
        have h2 : 2 ≤ dist 0 (w - u) := by rw [hdu2]; exact h2wu
        refine ⟨w - u, Set.mem_inter hinV (hballmem _ hle h2), hVin⟩
      · rintro ⟨a, ha, rfl⟩
        change a + u ∈ {v : V3 | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
        obtain ⟨haV, hle, ha2⟩ := hAann a ha
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0] at ha2
          rw [dist_self] at ha2
          linarith
        refine ⟨haV, ?_, ?_⟩
        · intro h
          have h' : a + u = (0 : V3) + u := by rw [zero_add]; exact h
          exact ha0 (add_right_cancel h')
        · have hd : dist u (a + u) = dist 0 a := by
            rw [dist_eq_norm, dist_eq_norm]; abel_nf
          rw [hd]; exact hle
    have key : setSum ({v : V3 | v + u ∈ V} ∩ ballAnnulus)
        (fun w => lmfun (hl [0, w])) =
        setSum {v : V3 | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v])) := by
      rw [hTeq, setSumImage_pc (fun a : V3 => a + u) _ _ hinj hAfin]
      refine setSumCongr_pc fun a ha => ?_
      obtain ⟨-, -, ha2⟩ := hAann a ha
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0] at ha2
        rw [dist_self] at ha2
        linarith
      change lmfun (hl [0, a]) = lmfun (hl [u, a + u])
      rw [hlPairAdd_pc ha0]
    unfold localAnnulusInequality at hLAI
    rw [key] at hLAI
    linarith

/-- `PackingAuto25.PACKING_CHAPTER_MAIN_CONCLUSION` (PA25:12302), the e2e
packing-chapter capstone.  Statement verbatim to the PA25 anchor; the body
routes through `rdwkarcConcl_pc` (PA19 `UPFZBZM` real proof) and supplies
the two `RDWKARC_concl` antecedents from the caller's `hnl` / `hox`:
`hcc` is the `OXLZLEZ` kernel and the pointwise `TSKAJXY_statement` is
PA21's `TSKAJXY` at the bank `hnl`. -/
theorem PACKING_CHAPTER_MAIN_CONCLUSION_discharged (hkc : ¬ keplerConjecture)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) :
    ∃ V : Set V3, Packing V ∧ V ⊆ ballAnnulus ∧ ¬ localAnnulusInequality V := by
  refine rdwkarcConcl_pc hkc ?_ ?_
  · intro V hp hs
    exact OXLZLEZ V hnl hox hp hs
  · intro V X hs hp hm hcrit
    exact TSKAJXY V X hnl hs hp hm hcrit

end Kepler.Text
end
