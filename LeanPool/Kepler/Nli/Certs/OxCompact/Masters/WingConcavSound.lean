/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.Bern2DSound
public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4Mono

/-!
# Wing Concav Sound

Kepler.Nli.OxCompact.Masters.WingConcavSound — Soundness of 0-`atan`, 0-`sqrt` Euclidean Schläfli
Wing Concavity & Universal `6D → 7 Canonical V4 Wing Corners` Collapse Theorems.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact


/-! ## 0. O(1)-Lookup `FoldI` Prefix Stepping Helpers -/

private theorem nthOptG_zero {α : Type} (x : α) (xs : List α) : OxI.nthOptG (x :: xs) 0 = some x :=
  rfl
private theorem nthOptG_ofNat {α : Type} (x : α) (xs : List α) (n : Nat) (h : n ≠ 0) :
    OxI.nthOptG (x :: xs) n = OxI.nthOptG xs (n - 1) := by cases n <;> simp_all [OxI.nthOptG]

private theorem nthOptG_app_lt {α : Type} : ∀ (m acc : List α) {k : Nat}, k < m.length →
    OxI.nthOptG (m ++ acc) k = OxI.nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, _ + 1, hk => nthOptG_app_lt ms acc (Nat.lt_of_succ_lt_succ hk)

private theorem idxG_app_lt' {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (hk : k < base) : OxI.idxGetG (m ++ acc) k = OxI.idxGetG acc k :=
  idxGetI_append m acc k (hb.symm ▸ hk)

private theorem idxG_app_off {α : Type} {m acc : List α} {base j : Nat} (hb : acc.length = base)
    (hj : j < m.length) : OxI.idxGetG (m ++ acc) (base + j) = OxI.nthOptG m (m.length - 1 - j) := by
  unfold OxI.idxGetG
  have hlen : (m ++ acc).length = m.length + base := by rw [List.length_append, hb]
  rw [hlen, show m.length + base - 1 - (base + j) = m.length - 1 - j by omega]
  exact nthOptG_app_lt m acc (by omega)

private theorem idxG_app_base {α : Type} {m acc : List α} {base : Nat} (hb : acc.length = base)
    (hm : 0 < m.length) : OxI.idxGetG (m ++ acc) base = OxI.nthOptG m (m.length - 1) := by
  simpa using idxG_app_off (j := 0) hb hm

private theorem idxG_head_app {α : Type} (f : α) (m acc : List α) {k : Nat}
    (hk : k = acc.length + m.length) : OxI.idxGetG ((f :: m) ++ acc) k = some f := by
  rw [List.cons_append, show k = (m ++ acc).length by simp [hk]; omega]
  exact idxGetI_cons_top f (m ++ acc)

private theorem foldI_cons_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {nd : OxI.NNode n} {ns : List (OxI.NNode n)} {m acc : List α} :
    FoldI step (nd :: ns) (m ++ acc) =
      match step (m ++ acc) nd with | some v => FoldI step ns ((v :: m) ++ acc) | none => none :=
        rfl

private theorem foldI_nil_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {m acc : List α} : FoldI step [] (m ++ acc) = some (m ++ acc) := rfl

private theorem op_ok_of_allB {l : List (OxI.NNode 6)}
    (hl : (l.all fun nd => decide (nd.op ≤ 7 ∨ nd.op = 11)) = true) {nd : OxI.NNode 6} (h : nd ∈ l)
      :
    nd.op ≤ 7 ∨ nd.op = 11 :=
  of_decide_eq_true (List.all_eq_true.mp hl nd h)

/-! ## 1. Real target `-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂²` & algebraic properties -/

/-- Second-derivative inequality target for a wing in the Ox debt estimate. -/
noncomputable def oxD2WingTarget (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let dc1 : ℝ := gchi1R * (-gR)
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let cd0 := c0 * x 1 - c1 * x 0; let cd2 := c2 * x 1 - c1 * x 2
  let cd3 := c3 * x 1 - c1 * x 3; let cd5 := c5 * x 1 - c1 * x 5
  let termA := (cd0 * x 0 * dXPartY 2 x + cd5 * x 5 * dXPartY 3 x) * Ua⁻¹
  let termB := (cd2 * x 2 * dXPartY 0 x + cd3 * x 3 * dXPartY 5 x) * Ub⁻¹
  let ddX0 := (x 1 * 2) * (x 3 * x 3 + x 4 * x 4 - x 5 * x 5)
  let ddX1 := (x 1 * (x 4 * x 4)) * (-4)
  let ddX2 := (x 1 * 2) * (x 5 * x 5 + x 4 * x 4 - x 3 * x 3)
  let ddX3 := (x 1 * 2) * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)
  let ddX5 := (x 1 * 2) * (x 2 * x 2 + x 4 * x 4 - x 0 * x 0)
  let dUa := (x 1 * 4) * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)
  let dUb := (x 1 * 4) * (x 2 * x 2 + x 3 * x 3 - x 1 * x 1)
  let dcd4 := c4 - x 4 * dc1; let dcd0 := c0 - x 0 * dc1; let dcd5 := c5 - x 5 * dc1
  let dcd2 := c2 - x 2 * dc1; let dcd3 := c3 - x 3 * dc1
  let d_opp := dcd4 * x 4
  let dnA := (dcd0 * x 0 * dXPartY 2 x + cd0 * x 0 * ddX2) + (dcd5 * x 5 * dXPartY 3 x + cd5 * x 5 *
    ddX3)
  let dnB := (dcd2 * x 2 * dXPartY 0 x + cd2 * x 2 * ddX0) + (dcd3 * x 3 * dXPartY 5 x + cd3 * x 3 *
    ddX5)
  let d_termA := (dnA - termA * dUa) * Ua⁻¹
  let d_termB := (dnB - termB * dUb) * Ub⁻¹
  let d_alg1 := (dXPartY 1 x + x 1 * ddX1) * (gR / 12) + ((d_opp - d_termA) - d_termB) * 2
  let part1 := d_alg1 - oxDerivAlg2 cfg x * ((x 1 * dXPartY 1 x) * (deltaXY x)⁻¹)
  let qA := (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * Ua⁻¹
  let qB := (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * Ub⁻¹
  let part2 := (dc1 * (-2)) * ((x 4 * x 4 - qA) - qB)
  0 - (part1 + part2)

theorem oxD2WingTarget_congr {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrVal cfg1.cB : ℝ) = (qrVal cfg2.cB : ℝ)) :
    oxD2WingTarget cfg1 x = oxD2WingTarget cfg2 x := by
  have hc : ∀ k : Fin 6, oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := fun k => by
    unfold oxDerivCoef
    simp [hg, hlm, hB]
  unfold oxD2WingTarget oxDerivAlg2; simp only [hg, hc]

theorem oxD2WingTarget_convex_B {cfgLo cfgHi cfg : OxDebtCfg} {x : Fin 6 → ℝ} {t : ℝ}
    (hg1 : cfgLo.gHalf = cfg.gHalf) (hg2 : cfgHi.gHalf = cfg.gHalf)
    (hlm1 : cfgLo.lmMask = cfg.lmMask) (hlm2 : cfgHi.lmMask = cfg.lmMask)
    (hB : (qrVal cfg.cB : ℝ) = (1 - t) * (qrVal cfgLo.cB : ℝ) + t * (qrVal cfgHi.cB : ℝ)) :
    oxD2WingTarget cfg x = (1 - t) * oxD2WingTarget cfgLo x + t * oxD2WingTarget cfgHi x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 →
      oxDerivCoef cfgLo k x = oxDerivCoef cfg k x ∧ oxDerivCoef cfgHi k x = oxDerivCoef cfg k x :=
    fun k hk => by unfold oxDerivCoef; simp [hg1, hg2, hlm1, hlm2, hk]
  have hc0 : oxDerivCoef cfg 0 x = (1 - t) * oxDerivCoef cfgLo 0 x + t * oxDerivCoef cfgHi 0 x := by
    unfold oxDerivCoef; simp only [hg1, hg2, hlm1, hlm2, ↓reduceIte]; rw [hB]; ring
  unfold oxD2WingTarget oxDerivAlg2
  rw [hg1, hg2, (hc_other 1 (by decide)).1, (hc_other 1 (by decide)).2,
      (hc_other 2 (by decide)).1, (hc_other 2 (by decide)).2,
      (hc_other 3 (by decide)).1, (hc_other 3 (by decide)).2,
      (hc_other 4 (by decide)).1, (hc_other 4 (by decide)).2,
      (hc_other 5 (by decide)).1, (hc_other 5 (by decide)).2, hc0]
  ring

theorem oxD2WingTarget_pos_of_endpoints {cfgLo cfgHi cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg1 : cfgLo.gHalf = cfg.gHalf) (hg2 : cfgHi.gHalf = cfg.gHalf)
    (hlm1 : cfgLo.lmMask = cfg.lmMask) (hlm2 : cfgHi.lmMask = cfg.lmMask)
    (hlo : (qrVal cfgLo.cB : ℝ) ≤ (qrVal cfg.cB : ℝ))
    (hhi : (qrVal cfg.cB : ℝ) ≤ (qrVal cfgHi.cB : ℝ))
    (hposLo : 0 < oxD2WingTarget cfgLo x) (hposHi : 0 < oxD2WingTarget cfgHi x) :
    0 < oxD2WingTarget cfg x := by
  rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
  · rw [oxD2WingTarget_congr hg1.symm hlm1.symm (by linarith)]; exact hposLo
  · set t : ℝ := ((qrVal cfg.cB : ℝ) - (qrVal cfgLo.cB : ℝ)) / ((qrVal cfgHi.cB : ℝ) - (qrVal
    cfgLo.cB : ℝ))
    have hden : 0 < (qrVal cfgHi.cB : ℝ) - (qrVal cfgLo.cB : ℝ) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    rw [oxD2WingTarget_convex_B (t := t) hg1 hg2 hlm1 hlm2 (by
      dsimp only [t]
      field_simp [ne_of_gt hden]
      ring)]
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [← ht0']; linarith
    · linarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (le_of_lt hposLo), mul_pos ht0' hposHi]

theorem oxD2WingTarget_scale_half {cfgQ cfgH : OxDebtCfg} {x : Fin 6 → ℝ}
    (hQ : cfgQ.gHalf = false) (hH : cfgH.gHalf = true)
    (hlm : cfgQ.lmMask = cfgH.lmMask)
    (hB : (qrVal cfgQ.cB : ℝ) = 2 * (qrVal cfgH.cB : ℝ)) :
    oxD2WingTarget cfgH x = (1 / 2 : ℝ) * oxD2WingTarget cfgQ x := by
  have hc : ∀ k : Fin 6, oxDerivCoef cfgH k x = (1 / 2 : ℝ) * oxDerivCoef cfgQ k x := fun k => by
    unfold oxDerivCoef; rw [hQ, hH, hlm, hB]
    cases cfgH.lmMask k <;> by_cases hk : k = 0 <;> simp [hk] <;> ring
  unfold oxD2WingTarget oxDerivAlg2
  rw [hQ, hH, hc 0, hc 1, hc 2, hc 3, hc 4, hc 5]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-! ## 2. Analytic second derivative `oxDeriv2_hasDerivAt_y2` -/

private theorem hasDerivAt_sq_mul (a : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * a) a :=
  ((by simpa using hasDerivAt_pow 2 a : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a ^ 1)
    a).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => show t * t = t ^ 2 by ring)).congr_deriv (by ring)

private theorem hasDerivAt_quad_y2 {f : ℝ → ℝ} (a : ℝ) {c d y : ℝ}
    (heq : ∀ t, f t = a * (t * t) + c) (hd : 2 * a * y = d) : HasDerivAt f d y := by
  have hfun : f = fun t => a * (t * t) + c := funext heq
  rw [hfun]; exact (((hasDerivAt_sq_mul y).const_mul a).add_const c).congr_deriv (by linarith)

private theorem poly_deriv_y2_ups (a b y : ℝ) :
    HasDerivAt (fun t : ℝ => upsX (t * t) (a * a) (b * b)) ((y * 4) * (a * a + b * b - y * y)) y :=
      by
  rw [show (fun t : ℝ => upsX (t * t) (a * a) (b * b)) =
      fun t => -(t * t) * (t * t) + (2 * (a * a + b * b)) * (t * t) - (a * a - b * b) * (a * a - b *
        b) by
    funext t; unfold upsX; ring]
  have hsq := hasDerivAt_sq_mul y
  exact (((hsq.neg.mul hsq).add (hsq.const_mul (2 * (a * a + b * b)))).sub_const _).congr_deriv (by
    dsimp only [Pi.neg_apply]; ring)

private theorem poly_deriv_y2_delta (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => deltaXY (Function.update x 1 t)) (2 * x 1 * dXPartY 1 x) (x 1) := by
  rw [show (fun t => deltaXY (Function.update x 1 t)) =
      fun t => (-(x 4 * x 4)) * ((t * t) * (t * t))
        + (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)) * (t * t)
        + (deltaXY x - dXPartY 1 x * (x 1 * x 1) - (x 4 * x 4) * (x 1 * x 1) * (x 1 * x 1)) by
    funext t; unfold deltaXY dXPartY deltaX g4dDX2; simp [Function.update]; ring]
  have hsq := hasDerivAt_sq_mul (x 1)
  exact ((((hsq.mul hsq).const_mul (-(x 4 * x 4))).add
    (hsq.const_mul (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)))).add_const _).congr_deriv (by
      ring)

theorem oxDeriv2_hasDerivAt_y2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask1 : cfg.lmMask 1 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hUa : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hUb : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) :
    HasDerivAt (fun t => oxDerivTarget .d2 cfg (Function.update x 1 t) /
        Real.sqrt (deltaXY (Function.update x 1 t)))
      (-oxD2WingTarget cfg x / Real.sqrt (deltaXY x)) (x 1) := by
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  set dc1 : ℝ := gchi1R * (-gR)
  have hD_nhds : ∀ᶠ t in nhds (x 1), 0 < deltaXY (Function.update x 1 t) :=
    (poly_deriv_y2_delta x).continuousAt.eventually (lt_mem_nhds (by simpa [Function.update_eq_self]
      using hd))
  have hfeq : (fun t => oxDerivTarget .d2 cfg (Function.update x 1 t) /
      Real.sqrt (deltaXY (Function.update x 1 t))) =ᶠ[nhds (x 1)]
      (fun t => oxDerivAlg2 cfg (Function.update x 1 t) /
        Real.sqrt (deltaXY (Function.update x 1 t)) +
        (qrVal cfg.cBb : ℝ) - gchi1R * gR * dihY t (x 2) (x 0) (x 4) (x 5) (x 3)) := by
    filter_upwards [hD_nhds] with t ht
    unfold oxDerivTarget dihYPerm
    have hsne : Real.sqrt (deltaXY (Function.update x 1 t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    simp only [Function.update, show (0 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 1 by decide,
      show (3 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 1 by decide, show (5 : Fin 6) ≠ 1 by
        decide, ↓reduceDIte]
    field_simp [hsne]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfeq
  have hdc1 : HasDerivAt (fun t => oxDerivCoef cfg 1 (Function.update x 1 t)) dc1 (x 1) := by
    rw [show (fun t => oxDerivCoef cfg 1 (Function.update x 1 t)) = fun t => (gchi0R + t * gchi1R) *
      (-gR) by
      funext t; unfold oxDerivCoef; simp [hmask1, Function.update_self, show (1 : Fin 6) ≠ 0 by
        decide, gR]]
    exact ((((hasDerivAt_id (x 1)).mul_const gchi1R).const_add gchi0R).mul_const (-gR)).congr_deriv
      (by ring)
  have hcd : ∀ (k : Fin 6), k ≠ 1 →
      HasDerivAt (fun t => oxDerivCoef cfg k (Function.update x 1 t) * t -
          oxDerivCoef cfg 1 (Function.update x 1 t) * x k)
        (oxDerivCoef cfg k x - x k * dc1) (x 1) := fun k hk => by
    rw [show (fun t => oxDerivCoef cfg k (Function.update x 1 t) * t - oxDerivCoef cfg 1
      (Function.update x 1 t) * x k) =
        fun t => oxDerivCoef cfg k x * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x k by
      funext t; unfold oxDerivCoef; simp [Function.update_of_ne hk]]
    exact (((hasDerivAt_id (x 1)).const_mul (oxDerivCoef cfg k x)).sub (hdc1.mul_const (x
      k))).congr_deriv (by ring)
  have hdX0 : HasDerivAt (fun t => dXPartY 0 (Function.update x 1 t)) ((x 1 * 2) * (x 3 * x 3 + x 4
    * x 4 - x 5 * x 5)) (x 1) :=
    hasDerivAt_quad_y2 (x 3 * x 3 + x 4 * x 4 - x 5 * x 5) (c := dXPartY 0 (Function.update x 1 0))
      (fun t => by unfold dXPartY g4dDX1; simp [Function.update]; ring) (by ring)
  have hdX1 : HasDerivAt (fun t => dXPartY 1 (Function.update x 1 t)) ((x 1 * (x 4 * x 4)) * (-4))
    (x 1) :=
    hasDerivAt_quad_y2 (-2 * (x 4 * x 4)) (c := dXPartY 1 (Function.update x 1 0)) (fun t => by
      unfold dXPartY g4dDX2; simp [Function.update]; ring) (by ring)
  have hdX2 : HasDerivAt (fun t => dXPartY 2 (Function.update x 1 t)) ((x 1 * 2) * (x 5 * x 5 + x 4
    * x 4 - x 3 * x 3)) (x 1) :=
    hasDerivAt_quad_y2 (x 5 * x 5 + x 4 * x 4 - x 3 * x 3) (c := dXPartY 2 (Function.update x 1 0))
      (fun t => by unfold dXPartY g4dDX3; simp [Function.update]; ring) (by ring)
  have hdX3 : HasDerivAt (fun t => dXPartY 3 (Function.update x 1 t)) ((x 1 * 2) * (x 0 * x 0 + x 4
    * x 4 - x 2 * x 2)) (x 1) :=
    hasDerivAt_quad_y2 (x 0 * x 0 + x 4 * x 4 - x 2 * x 2) (c := dXPartY 3 (Function.update x 1 0))
      (fun t => by unfold dXPartY deltaX4; simp [Function.update]; ring) (by ring)
  have hdX5 : HasDerivAt (fun t => dXPartY 5 (Function.update x 1 t)) ((x 1 * 2) * (x 2 * x 2 + x 4
    * x 4 - x 0 * x 0)) (x 1) :=
    hasDerivAt_quad_y2 (x 2 * x 2 + x 4 * x 4 - x 0 * x 0) (c := dXPartY 5 (Function.update x 1 0))
      (fun t => by unfold dXPartY g4dDX6; simp [Function.update]; ring) (by ring)
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := ne_of_gt hUa
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := ne_of_gt hUb
  have hd_alg2 : HasDerivAt (fun t => oxDerivAlg2 cfg (Function.update x 1 t)) _ (x 1) :=
    ((((hasDerivAt_id (x 1)).mul hdX1).mul_const (gR / 12)).add
      (((((hcd 4 (by decide)).mul_const (x 4)).sub
        (((((hcd 0 (by decide)).mul_const (x 0)).mul hdX2).add (((hcd 5 (by decide)).mul_const (x
          5)).mul hdX3)).mul
          ((poly_deriv_y2_ups (x 0) (x 5) (x 1)).inv hUa_ne))).sub
        (((((hcd 2 (by decide)).mul_const (x 2)).mul hdX0).add (((hcd 3 (by decide)).mul_const (x
          3)).mul hdX5)).mul
          ((poly_deriv_y2_ups (x 2) (x 3) (x 1)).inv hUb_ne))).mul_const 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        unfold oxDerivAlg2; simp only [Function.update, show (0 : Fin 6) ≠ 1 by decide,
          show (2 : Fin 6) ≠ 1 by decide, show (3 : Fin 6) ≠ 1 by decide,
          show (4 : Fin 6) ≠ 1 by decide, show (5 : Fin 6) ≠ 1 by decide, ↓reduceDIte, gR]; rfl)
  have hD_ne : deltaXY x ≠ 0 := ne_of_gt hd
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hd_sD : HasDerivAt (fun t => Real.sqrt (deltaXY (Function.update x 1 t)))
      (2 * x 1 * dXPartY 1 x / (2 * Real.sqrt (deltaXY x))) (x 1) := by
    simpa [Function.update_eq_self] using (poly_deriv_y2_delta x).sqrt (by
      simpa [Function.update_eq_self] using hD_ne)
  have htot := ((hd_alg2.div hd_sD (by simpa [Function.update_eq_self] using hsD_ne)).add_const
    (qrVal cfg.cBb : ℝ)).sub
    ((dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1) (by
      rw [g4d_deltaY_p231564]
      exact hd)).const_mul (gchi1R * gR))
  refine htot.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, id_eq, Function.update_eq_self]
  unfold g4dDDihY1 g4dDihX1
  rw [g4d_deltaX_p231564, show Real.sqrt (4 * (x 1 * x 1) * deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x
    2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) =
        2 * x 1 * Real.sqrt (deltaXY x) by
      rw [show 4 * (x 1 * x 1) * deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4)
        (x 5 * x 5) =
          (2 * x 1) * (2 * x 1) * deltaXY x by unfold deltaXY; ring,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by linarith [hpos 1])],
      dXPartY_eq_dX4_4 x, show g4dDX1 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x
        3 * x 3) = dXPartY 1 x by
        simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring,
      show deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY
        x from rfl]
  have hschlafli2 :
      dXPartY 4 x * deltaXY x + x 1 * x 1 * dXPartY 4 x * dXPartY 1 x -
        2 * (x 1 * x 1) * deltaXY x * (-2 * (x 1 * x 1) + x 2 * x 2 + x 0 * x 0 - 2 * (x 4 * x 4) +
          x 5 * x 5 + x 3 * x 3) =
      -((x 4 * x 4) * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3
        * x 3))
        - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 *
          x 3)
        - (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * upsX (x 1 * x 1) (x 0 * x 0) (x 5 *
          x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6;
      ring
  have hsqD2 : Real.sqrt (deltaXY x) ^ 2 = deltaXY x := Real.sq_sqrt (le_of_lt hd)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  rw [hschlafli2]; unfold oxD2WingTarget oxDerivAlg2; dsimp only [gR, dc1]
  generalize upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = Ua at hUa_ne ⊢
  generalize upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = Ub at hUb_ne ⊢
  generalize deltaXY x = D at hD_ne hsD_ne hsqD2 ⊢
  field_simp [hsD_ne, hD_ne, hUa_ne, hUb_ne, hy1_ne]; rw [hsqD2]; ring

/-! ## 3. Elementary 1D Concavity & 2-Piece Wing Endpoint Reduction -/

theorem min_le_of_second_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a b, ∃ d : ℝ, HasDerivAt f' d t ∧ d ≤ 0) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  have _ := hab
  have hanti : AntitoneOn f' (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => let ⟨_, hd, _⟩ := hf' t ht; hd.continuousAt.continuousWithinAt)
    (fun t ht => let ⟨_, hd, _⟩ := hf' t (interior_subset ht);
      hd.differentiableAt.differentiableWithinAt)
    (fun t ht => let ⟨_, hd, hd0⟩ := hf' t (interior_subset ht); hd.deriv ▸ hd0)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · exact min_le_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxb; · exact min_le_right _ _
  obtain ⟨c₁, hc1, hs1⟩ := exists_deriv_eq_slope f hax
    (fun t ht => (hf t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2)
      hx.2⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨c₂, hc2, hs2⟩ := exists_deriv_eq_slope f hxb
    (fun t ht => (hf t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨le_trans hx.1 (le_of_lt ht.1), le_of_lt
      ht.2⟩).differentiableAt.differentiableWithinAt)
  have h1 : c₁ ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) hx.2⟩
  have h2 : c₂ ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  have hle : (f b - f x) / (b - x) ≤ (f x - f a) / (x - a) := by
    rw [← hs1, ← hs2, (hf c₁ h1).deriv, (hf c₂ h2).deriv]
    exact hanti h1 h2 (le_of_lt (lt_trans hc1.2 hc2.1))
  rw [div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at hle
  by_cases hfab : f a ≤ f b
  · rw [min_eq_left hfab]; nlinarith
  · rw [min_eq_right (le_of_not_ge hfab)]; nlinarith

theorem min_le_of_mono_then_concave {f f' : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hmono : ∀ t ∈ Set.Ioo a c, 0 ≤ f' t)
    (hconc : ∀ t ∈ Set.Icc c b, ∃ d : ℝ, HasDerivAt f' d t ∧ d ≤ 0) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  have hm : MonotoneOn f (Set.Icc a c) := monotoneOn_of_deriv_nonneg (convex_Icc a c)
    (fun t ht => (hf t ⟨ht.1, le_trans ht.2 hcb⟩).continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨(interior_subset ht).1, le_trans (interior_subset ht).2
      hcb⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [interior_Icc] at ht; rw [(hf t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2)
      hcb⟩).deriv]; exact hmono t ht)
  have hfac : f a ≤ f c := hm (Set.left_mem_Icc.mpr hac) (Set.right_mem_Icc.mpr hac) hac
  intro x hx
  by_cases hxc : x ≤ c
  · exact le_trans (min_le_left _ _) (hm (Set.left_mem_Icc.mpr hac) ⟨hx.1, hxc⟩ hx.1)
  · exact le_trans (min_le_min_right (f b) hfac)
      (min_le_of_second_deriv_nonpos hcb (fun t ht => hf t ⟨le_trans hac ht.1, ht.2⟩) hconc x
        ⟨le_of_not_ge hxc, hx.2⟩)

/-! ## 4. Symbolic DAG fold & vocabulary soundness for `mkOxD2WingNodes` -/

private theorem fold_heronUps_local {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre :
  DerivPreludeInv ns acc)
    (a b c : Fin 6) :
    ∃ (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (heronUpsNodes a.val b.val c.val acc.length) acc =
        some ((fun x => upsX (x a * x a) (x b * x b) (x c * x c)) :: more ++ acc) ∧
      more.length = 9 := by
  set base := acc.length
  have hlen : 49 ≤ base := hpre.hlen
  have hb : acc.length = base := rfl
  have ha := hpre.hy a; have hb' := hpre.hy b; have hc := hpre.hy c
  unfold heronUpsNodes; rw [show acc = [] ++ acc from rfl]
  simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
    [foldI_cons_app, foldI_nil_app, evalOxFun6I, evalNodeFunI, mk2,
     idxG_app_lt' hb, idxG_app_off hb, idxG_app_base hb, nthOptG_zero, nthOptG_ofNat,
     List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       ha, hb', hc]
  simp only [List.nil_append]
  rw [show (fun x : Fin 6 → ℝ => (x a + x b + x c) * (x a + x b - x c) * ((x a + x c - x b) * (x b +
    x c - x a))) =
      fun x => upsX (x a * x a) (x b * x b) (x c * x c) from funext fun x => upsX_sq_heron (x a) (x
        b) (x c)]
  exact ⟨_, rfl, rfl⟩

private theorem fold_derivCoefBlock_local {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre :
  DerivPreludeInv ns acc)
    (cfg : OxDebtCfg) (k : Fin 6) (negGIdx bIdx : Nat)
    (hng_lt : negGIdx < acc.length) (hb_lt : bIdx < acc.length)
    (hng : OxI.idxGetG acc negGIdx = some (fun _ => -(if cfg.gHalf then (1 : ℝ) / 2 else 1)))
    (hb : OxI.idxGetG acc bIdx = some (fun _ => (qrVal cfg.cB : ℝ))) :
    ∃ (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length) acc =
        some (more ++ acc) ∧
      more.length = (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length).length ∧
      OxI.idxGetG (more ++ acc) (acc.length + more.length - 1) = some (oxDerivCoef cfg k) := by
  set base := acc.length; have hlen : 49 ≤ base := hpre.hlen; have hbEq : acc.length = base := rfl
  have hyk := hpre.hy k; unfold derivCoefBlock
  cases hlm : cfg.lmMask k <;> cases hk0 : (k == 0) <;> (
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [show acc = [] ++ acc from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalOxFun6I, evalNodeFunI, mk2,
       idxG_app_lt' hbEq, idxG_app_off hbEq, idxG_app_base hbEq, nthOptG_zero,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel,
       show base + 3 - 1 = base + 2 by omega, Nat.reduceAdd, Nat.reduceSub,
       hyk, hpre.h4Mm1Pi, hpre.hGchi0, hpre.hGchi1, hng, hb]
    simp only [List.nil_append]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [idxG_head_app _ _ acc (by simp [base])]
    congr 1; funext x; unfold oxDerivCoef
    have hkeq : k = 0 ↔ (k == 0) = true := beq_iff_eq.symm
    simp [hlm, hk0, hkeq])

private theorem derivPrelude_c0_c4 (acc0 : List ((Fin 6 → ℝ) → ℝ))
    (h : FoldI evalOxFun6I (derivPreludeNodes false OxI.dZero OxI.dZero OxI.dZero OxI.dZero) [] =
      some acc0) :
    OxI.idxGetG acc0 12 = some (fun _ => (0 : ℝ)) ∧ OxI.idxGetG acc0 16 = some (fun _ => (4 : ℝ)) :=
      by
  unfold derivPreludeNodes mk2 mkc mks mk7 at h
  dsimp only [ite_false, Bool.false_eq_true, FoldI, evalOxFun6I, evalNodeFunI, oxLit7R,
    OxI.idxGetG, OxI.nthOptG, List.length_cons, List.length_nil] at h
  injection h with h; subst h
  have hq0 : (qrVal (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrVal]
  have hq4 : (qrVal (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrVal]
  exact ⟨by simp [OxI.idxGetG, OxI.nthOptG, hq0], by simp [OxI.idxGetG, OxI.nthOptG, hq4]⟩

private theorem foldI_suffix {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α} :
    ∀ (ns : List (OxI.NNode n)) (a b : List α), FoldI step ns a = some b → ∃ m, b = m ++ a
  | [], _, _, h => by simp only [FoldI, Option.some.injEq] at h; exact ⟨[], by simp [h]⟩
  | _ :: rs, a, b, h => by
    simp only [FoldI] at h
    cases hs : step a _ with
    | none => rw [hs] at h; cases h
    | some g => rw [hs] at h; obtain ⟨m, hm⟩ := foldI_suffix rs (g :: a) b h; exact ⟨m ++ [g], by
      simpa [List.append_assoc] using hm⟩

private theorem opaque_fn (f : (Fin 6 → ℝ) → ℝ) : ∃ g : (Fin 6 → ℝ) → ℝ, g = f := ⟨f, rfl⟩

private theorem g_old {m acc : List ((Fin 6 → ℝ) → ℝ)} {base k : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base) (hk : k < base) (hv : OxI.idxGetG acc k = some v) :
    OxI.idxGetG (m ++ acc) k = some v := by
  rw [idxG_app_lt' hb hk, hv]

private theorem g_new {m acc : List ((Fin 6 → ℝ) → ℝ)} {base j : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base) (hj : j < m.length := by
      first | decide | (dsimp only [List.length]; decide))
    (hv : OxI.nthOptG m (m.length - 1 - j) = some v := by rfl) :
    OxI.idxGetG (m ++ acc) (base + j) = some v := by
  rw [idxG_app_off hb hj, hv]

private theorem g_new0 {m acc : List ((Fin 6 → ℝ) → ℝ)} {base : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base) (hj : 0 < m.length := by
      first | decide | (dsimp only [List.length]; decide))
    (hv : OxI.nthOptG m (m.length - 1) = some v := by rfl) :
    OxI.idxGetG (m ++ acc) base = some v := by
  simpa using g_new hb hj (by simpa using hv)

private theorem step_c {q : OxI.QR} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ}
    (hv : v = fun _ => (qrVal q : ℝ))
    (hrest : FoldI evalOxFun6I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun6I (mkc q :: ns) (m ++ acc) = some res := by
  have h1 : evalOxFun6I (m ++ acc) (mkc q) = some v := by rw [hv]; rfl
  simp only [FoldI, h1]; exact hrest

private theorem step_add {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa) (hb : OxI.idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x + fb x)
    (hrest : FoldI evalOxFun6I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun6I (mk2 2 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalOxFun6I (m ++ acc) (mk2 2 a b) = some v := by
    simp only [evalOxFun6I, evalNodeFunI, mk2, ha, hb, hv]
  simp only [FoldI, h1]; exact hrest

private theorem step_sub {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa) (hb : OxI.idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x - fb x)
    (hrest : FoldI evalOxFun6I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun6I (mk2 3 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalOxFun6I (m ++ acc) (mk2 3 a b) = some v := by
    simp only [evalOxFun6I, evalNodeFunI, mk2, ha, hb, hv]
  simp only [FoldI, h1]; exact hrest

private theorem step_mul {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa) (hb : OxI.idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x * fb x)
    (hrest : FoldI evalOxFun6I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun6I (mk2 4 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalOxFun6I (m ++ acc) (mk2 4 a b) = some v := by
    simp only [evalOxFun6I, evalNodeFunI, mk2, ha, hb, hv]
  simp only [FoldI, h1]; exact hrest

private theorem step_inv {a : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa v : (Fin 6 → ℝ) → ℝ}
    (ha : OxI.idxGetG (m ++ acc) a = some fa)
    (hv : v = fun x => (fa x)⁻¹)
    (hrest : FoldI evalOxFun6I ns ((v :: m) ++ acc) = some res) :
    FoldI evalOxFun6I (mk2 5 a 0 :: ns) (m ++ acc) = some res := by
  have h1 : evalOxFun6I (m ++ acc) (mk2 5 a 0) = some v := by
    simp only [evalOxFun6I, evalNodeFunI, mk2, ha, hv]
  simp only [FoldI, h1]; exact hrest

private theorem fold_algTail_d2 {cfg : OxDebtCfg} {bAlg c0 c1 c2 c3 c4 c5 : Nat}
    {acc2 : List ((Fin 6 → ℝ) → ℝ)} (hdx2 : DxAllInv false acc2) (hl2 : acc2.length = bAlg + 20)
    (hb : 105 ≤ bAlg ∧ c0 < bAlg ∧ c1 < bAlg ∧ c2 < bAlg ∧ c3 < bAlg ∧ c4 < bAlg ∧ c5 < bAlg)
    (hUa : OxI.idxGetG acc2 (bAlg + 9) = some (fun x => upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)))
    (hUb : OxI.idxGetG acc2 (bAlg + 19) = some (fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)))
    (hc0 : OxI.idxGetG acc2 c0 = some (oxDerivCoef cfg 0))
    (hc1 : OxI.idxGetG acc2 c1 = some (oxDerivCoef cfg 1))
    (hc2 : OxI.idxGetG acc2 c2 = some (oxDerivCoef cfg 2))
    (hc3 : OxI.idxGetG acc2 c3 = some (oxDerivCoef cfg 3))
    (hc4 : OxI.idxGetG acc2 c4 = some (oxDerivCoef cfg 4))
    (hc5 : OxI.idxGetG acc2 c5 = some (oxDerivCoef cfg 5)) :
    let r := bAlg + 20
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let fUa : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
    let fUb : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
    let cd0 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0
    let cd5 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5
    let cd2 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2
    let cd3 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3
    let tA : (Fin 6 → ℝ) → ℝ := fun x => (cd0 x * x 0 * dXPartY 2 x + cd5 x * x 5 * dXPartY 3 x) *
      (fUa x)⁻¹
    let tB : (Fin 6 → ℝ) → ℝ := fun x => (cd2 x * x 2 * dXPartY 0 x + cd3 x * x 3 * dXPartY 5 x) *
      (fUb x)⁻¹
    ∃ mAlg,
      FoldI evalOxFun6I
        [mk2 5 (bAlg + 9) 0, mk2 5 (bAlg + 19) 0,
         mk2 4 c4 1, mk2 4 c1 4, mk2 3 (r+2) (r+3), mk2 4 (r+4) 4,
         mk2 4 c0 1, mk2 4 c1 0, mk2 3 (r+6) (r+7), mk2 4 (r+8) 0, mk2 4 (r+9) 75,
         mk2 4 c5 1, mk2 4 c1 5, mk2 3 (r+11) (r+12), mk2 4 (r+13) 5, mk2 4 (r+14) 84,
         mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17),
         mk2 4 c2 1, mk2 4 c1 2, mk2 3 (r+19) (r+20), mk2 4 (r+21) 2, mk2 4 (r+22) 57,
         mk2 4 c3 1, mk2 4 c1 3, mk2 3 (r+24) (r+25), mk2 4 (r+26) 3, mk2 4 (r+27) 102,
         mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30),
         mk2 4 (r+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
         mk2 4 1 66, mk2 4 (r+34) (r+33), mk2 2 (r+35) (r+32)] acc2 = some (mAlg ++ acc2) ∧
      mAlg.length = 37 ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 0) = some (fun x => (fUa x)⁻¹) ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 1) = some (fun x => (fUb x)⁻¹) ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 8) = some cd0 ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 13) = some cd5 ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 17) = some tA ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 21) = some cd2 ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 26) = some cd3 ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 30) = some tB ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 33) = some (fun _ => gR / 12) ∧
      OxI.idxGetG (mAlg ++ acc2) (r + 36) = some (oxDerivAlg2 cfg) := by
  have hy0 := hdx2.pre.hy 0; have hy1 := hdx2.pre.hy 1; have hy2 := hdx2.pre.hy 2
  have hy3 := hdx2.pre.hy 3; have hy4 := hdx2.pre.hy 4; have hy5 := hdx2.pre.hy 5
  have hcVol : (qrVal (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩) : ℝ) =
      (if cfg.gHalf then (1 : ℝ) / 2 else 1) / 12 := by
    cases cfg.gHalf <;> norm_num [qrVal]
  let fUa : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let fUb : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  obtain ⟨a0, ha0⟩ := opaque_fn (fun x => (fUa x)⁻¹)
  obtain ⟨a1, ha1⟩ := opaque_fn (fun x => (fUb x)⁻¹)
  obtain ⟨a2, ha2⟩ := opaque_fn (fun x => oxDerivCoef cfg 4 x * x 1)
  obtain ⟨a3, ha3⟩ := opaque_fn (fun x => oxDerivCoef cfg 1 x * x 4)
  obtain ⟨a4, ha4⟩ := opaque_fn (fun x => a2 x - a3 x)
  obtain ⟨a5, ha5⟩ := opaque_fn (fun x => a4 x * x 4)
  obtain ⟨a6, ha6⟩ := opaque_fn (fun x => oxDerivCoef cfg 0 x * x 1)
  obtain ⟨a7, ha7⟩ := opaque_fn (fun x => oxDerivCoef cfg 1 x * x 0)
  obtain ⟨a8, ha8⟩ := opaque_fn (fun x => a6 x - a7 x)
  obtain ⟨a9, ha9⟩ := opaque_fn (fun x => a8 x * x 0)
  obtain ⟨a10, ha10⟩ := opaque_fn (fun x => a9 x * dXPartY 2 x)
  obtain ⟨a11, ha11⟩ := opaque_fn (fun x => oxDerivCoef cfg 5 x * x 1)
  obtain ⟨a12, ha12⟩ := opaque_fn (fun x => oxDerivCoef cfg 1 x * x 5)
  obtain ⟨a13, ha13⟩ := opaque_fn (fun x => a11 x - a12 x)
  obtain ⟨a14, ha14⟩ := opaque_fn (fun x => a13 x * x 5)
  obtain ⟨a15, ha15⟩ := opaque_fn (fun x => a14 x * dXPartY 3 x)
  obtain ⟨a16, ha16⟩ := opaque_fn (fun x => a10 x + a15 x)
  obtain ⟨a17, ha17⟩ := opaque_fn (fun x => a16 x * a0 x)
  obtain ⟨a18, ha18⟩ := opaque_fn (fun x => a5 x - a17 x)
  obtain ⟨a19, ha19⟩ := opaque_fn (fun x => oxDerivCoef cfg 2 x * x 1)
  obtain ⟨a20, ha20⟩ := opaque_fn (fun x => oxDerivCoef cfg 1 x * x 2)
  obtain ⟨a21, ha21⟩ := opaque_fn (fun x => a19 x - a20 x)
  obtain ⟨a22, ha22⟩ := opaque_fn (fun x => a21 x * x 2)
  obtain ⟨a23, ha23⟩ := opaque_fn (fun x => a22 x * dXPartY 0 x)
  obtain ⟨a24, ha24⟩ := opaque_fn (fun x => oxDerivCoef cfg 3 x * x 1)
  obtain ⟨a25, ha25⟩ := opaque_fn (fun x => oxDerivCoef cfg 1 x * x 3)
  obtain ⟨a26, ha26⟩ := opaque_fn (fun x => a24 x - a25 x)
  obtain ⟨a27, ha27⟩ := opaque_fn (fun x => a26 x * x 3)
  obtain ⟨a28, ha28⟩ := opaque_fn (fun x => a27 x * dXPartY 5 x)
  obtain ⟨a29, ha29⟩ := opaque_fn (fun x => a23 x + a28 x)
  obtain ⟨a30, ha30⟩ := opaque_fn (fun x => a29 x * a1 x)
  obtain ⟨a31, ha31⟩ := opaque_fn (fun x => a18 x - a30 x)
  obtain ⟨a32, ha32⟩ := opaque_fn (fun x => a31 x * 2)
  obtain ⟨a33, ha33⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (if cfg.gHalf then (1 : ℝ) / 2 else 1) / 12)
  obtain ⟨a34, ha34⟩ := opaque_fn (fun x => x 1 * dXPartY 1 x)
  obtain ⟨a35, ha35⟩ := opaque_fn (fun x => a34 x * a33 x)
  obtain ⟨a36, ha36⟩ := opaque_fn (fun x => a35 x + a32 x)
  let mAlg : List ((Fin 6 → ℝ) → ℝ) :=
    [a36, a35, a34, a33, a32, a31, a30, a29, a28, a27, a26, a25, a24, a23, a22, a21, a20, a19,
     a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0]
  have hfold : FoldI evalOxFun6I
      [mk2 5 (bAlg + 9) 0, mk2 5 (bAlg + 19) 0,
       mk2 4 c4 1, mk2 4 c1 4, mk2 3 (bAlg+20+2) (bAlg+20+3), mk2 4 (bAlg+20+4) 4,
       mk2 4 c0 1, mk2 4 c1 0, mk2 3 (bAlg+20+6) (bAlg+20+7), mk2 4 (bAlg+20+8) 0, mk2 4 (bAlg+20+9)
         75,
       mk2 4 c5 1, mk2 4 c1 5, mk2 3 (bAlg+20+11) (bAlg+20+12), mk2 4 (bAlg+20+13) 5, mk2 4
         (bAlg+20+14) 84,
       mk2 2 (bAlg+20+10) (bAlg+20+15), mk2 4 (bAlg+20+16) (bAlg+20), mk2 3 (bAlg+20+5)
         (bAlg+20+17),
       mk2 4 c2 1, mk2 4 c1 2, mk2 3 (bAlg+20+19) (bAlg+20+20), mk2 4 (bAlg+20+21) 2, mk2 4
         (bAlg+20+22) 57,
       mk2 4 c3 1, mk2 4 c1 3, mk2 3 (bAlg+20+24) (bAlg+20+25), mk2 4 (bAlg+20+26) 3, mk2 4
         (bAlg+20+27) 102,
       mk2 2 (bAlg+20+23) (bAlg+20+28), mk2 4 (bAlg+20+29) (bAlg+20+1), mk2 3 (bAlg+20+18)
         (bAlg+20+30),
       mk2 4 (bAlg+20+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
       mk2 4 1 66, mk2 4 (bAlg+20+34) (bAlg+20+33), mk2 2 (bAlg+20+35) (bAlg+20+32)] acc2 = some
         (mAlg ++ acc2) := by
    rw [show acc2 = [] ++ acc2 from rfl]
    refine
      step_inv (g_old hl2 (by omega) hUa) ha0 <|
      step_inv (g_old hl2 (by omega) hUb) ha1 <|
      step_mul (g_old hl2 (by omega) hc4) (g_old hl2 (by omega) hy1) ha2 <|
      step_mul (g_old hl2 (by omega) hc1) (g_old hl2 (by omega) hy4) ha3 <|
      step_sub (g_new hl2) (g_new hl2) ha4 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hy4) ha5 <|
      step_mul (g_old hl2 (by omega) hc0) (g_old hl2 (by omega) hy1) ha6 <|
      step_mul (g_old hl2 (by omega) hc1) (g_old hl2 (by omega) hy0) ha7 <|
      step_sub (g_new hl2) (g_new hl2) ha8 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hy0) ha9 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hdx2.hdx2) ha10 <|
      step_mul (g_old hl2 (by omega) hc5) (g_old hl2 (by omega) hy1) ha11 <|
      step_mul (g_old hl2 (by omega) hc1) (g_old hl2 (by omega) hy5) ha12 <|
      step_sub (g_new hl2) (g_new hl2) ha13 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hy5) ha14 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hdx2.hdx3) ha15 <|
      step_add (g_new hl2) (g_new hl2) ha16 <|
      step_mul (g_new hl2) (g_new0 hl2) ha17 <|
      step_sub (g_new hl2) (g_new hl2) ha18 <|
      step_mul (g_old hl2 (by omega) hc2) (g_old hl2 (by omega) hy1) ha19 <|
      step_mul (g_old hl2 (by omega) hc1) (g_old hl2 (by omega) hy2) ha20 <|
      step_sub (g_new hl2) (g_new hl2) ha21 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hy2) ha22 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hdx2.hdx0) ha23 <|
      step_mul (g_old hl2 (by omega) hc3) (g_old hl2 (by omega) hy1) ha24 <|
      step_mul (g_old hl2 (by omega) hc1) (g_old hl2 (by omega) hy3) ha25 <|
      step_sub (g_new hl2) (g_new hl2) ha26 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hy3) ha27 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hdx2.hdx5) ha28 <|
      step_add (g_new hl2) (g_new hl2) ha29 <|
      step_mul (g_new hl2) (g_new hl2) ha30 <|
      step_sub (g_new hl2) (g_new hl2) ha31 <|
      step_mul (g_new hl2) (g_old hl2 (by omega) hdx2.pre.hc2) ha32 <|
      step_c (by rw [hcVol]; exact ha33) <|
      step_mul (g_old hl2 (by omega) hy1) (g_old hl2 (by omega) hdx2.hdx1) ha34 <|
      step_mul (g_new hl2) (g_new hl2) ha35 <|
      step_add (g_new hl2) (g_new hl2) ha36 rfl
  have e0 : a0 = fun x => (fUa x)⁻¹ := ha0
  have e1 : a1 = fun x => (fUb x)⁻¹ := ha1
  have e8 : a8 = fun x => oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0 := by
    simp only [ha8, ha7, ha6]
  have e13 : a13 = fun x => oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5 := by
    simp only [ha13, ha12, ha11]
  have e17 : a17 = fun x => (a8 x * x 0 * dXPartY 2 x + a13 x * x 5 * dXPartY 3 x) * (fUa x)⁻¹ := by
    simp only [ha17, ha16, ha15, ha14, ha10, ha9, ha0]
  rw [e8, e13] at e17
  have e21 : a21 = fun x => oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2 := by
    simp only [ha21, ha20, ha19]
  have e26 : a26 = fun x => oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3 := by
    simp only [ha26, ha25, ha24]
  have e30 : a30 = fun x => (a21 x * x 2 * dXPartY 0 x + a26 x * x 3 * dXPartY 5 x) * (fUb x)⁻¹ :=
    by
    simp only [ha30, ha29, ha28, ha27, ha23, ha22, ha1]
  rw [e21, e26] at e30
  have e33 : a33 = fun _ => (if cfg.gHalf then (1 : ℝ) / 2 else 1) / 12 := ha33
  have e36 : a36 = oxDerivAlg2 cfg := by
    have e5 : a5 = fun x => (oxDerivCoef cfg 4 x * x 1 - oxDerivCoef cfg 1 x * x 4) * x 4 := by
      simp only [ha5, ha4, ha3, ha2]
    funext x; unfold oxDerivAlg2
    simp only [ha36, ha35, ha34, e33, ha32, ha31, ha18, e5, e17, e30]; rfl
  have hmAlgLen : mAlg.length = 37 := rfl
  refine ⟨mAlg, hfold, rfl,
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 0) =
      some a0 from rfl, e0],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 1) =
      some a1 from rfl, e1],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 8) =
      some a8 from rfl, e8],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 13)
      = some a13 from rfl, e13],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 17)
      = some a17 from rfl, e17],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 21)
      = some a21 from rfl, e21],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 26)
      = some a26 from rfl, e26],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 30)
      = some a30 from rfl, e30],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 33)
      = some a33 from rfl, e33],
    by rw [idxG_app_off hl2 (by rw [hmAlgLen]; omega), show OxI.nthOptG mAlg (mAlg.length - 1 - 36)
      = some a36 from rfl, e36]⟩

private theorem wingTailPrefixFunctions (cfg : OxDebtCfg) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 :
      (Fin 6 → ℝ) → ℝ,
      w0 = (fun x => (deltaXY x)⁻¹) ∧
      w1 = (fun _ => gchi1R * -(if cfg.gHalf then (1 : ℝ) / 2 else 1)) ∧
      w2 = (fun x => x 1 * 2) ∧
      w3 = (fun x => x 3 * x 3 + x 4 * x 4) ∧
      w4 = (fun x => w3 x - x 5 * x 5) ∧
      w5 = (fun x => w2 x * w4 x) ∧
      w6 = (fun x => x 1 * (x 4 * x 4)) ∧
      w7 = (fun _ : Fin 6 → ℝ => (-4 : ℝ)) ∧
      w8 = (fun x => w6 x * w7 x) ∧
      w9 = (fun x => x 5 * x 5 + x 4 * x 4) ∧
      w10 = (fun x => w9 x - x 3 * x 3) ∧
      w11 = (fun x => w2 x * w10 x) ∧
      w12 = (fun x => x 0 * x 0 + x 4 * x 4) ∧
      w13 = (fun x => w12 x - x 2 * x 2) ∧
      w14 = (fun x => w2 x * w13 x) ∧
      w15 = (fun x => x 2 * x 2 + x 4 * x 4) ∧
      w16 = (fun x => w15 x - x 0 * x 0) ∧
      w17 = (fun x => w2 x * w16 x) ∧
      w18 = (fun x => x 1 * 4) ∧
      w19 = (fun x => x 0 * x 0 + x 5 * x 5) ∧
      w20 = (fun x => w19 x - x 1 * x 1) ∧
      w21 = (fun x => w18 x * w20 x) ∧
      w22 = (fun x => x 2 * x 2 + x 3 * x 3) ∧
      w23 = (fun x => w22 x - x 1 * x 1) ∧
      w24 = (fun x => w18 x * w23 x) := by
  obtain ⟨w0, hw0⟩ := opaque_fn (fun x => (deltaXY x)⁻¹)
  obtain ⟨w1, hw1⟩ := opaque_fn (fun _ => gchi1R * -(if cfg.gHalf then (1 : ℝ) / 2 else 1))
  obtain ⟨w2, hw2⟩ := opaque_fn (fun x => x 1 * 2)
  obtain ⟨w3, hw3⟩ := opaque_fn (fun x => x 3 * x 3 + x 4 * x 4)
  obtain ⟨w4, hw4⟩ := opaque_fn (fun x => w3 x - x 5 * x 5)
  obtain ⟨w5, hw5⟩ := opaque_fn (fun x => w2 x * w4 x)
  obtain ⟨w6, hw6⟩ := opaque_fn (fun x => x 1 * (x 4 * x 4))
  obtain ⟨w7, hw7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (-4 : ℝ))
  obtain ⟨w8, hw8⟩ := opaque_fn (fun x => w6 x * w7 x)
  obtain ⟨w9, hw9⟩ := opaque_fn (fun x => x 5 * x 5 + x 4 * x 4)
  obtain ⟨w10, hw10⟩ := opaque_fn (fun x => w9 x - x 3 * x 3)
  obtain ⟨w11, hw11⟩ := opaque_fn (fun x => w2 x * w10 x)
  obtain ⟨w12, hw12⟩ := opaque_fn (fun x => x 0 * x 0 + x 4 * x 4)
  obtain ⟨w13, hw13⟩ := opaque_fn (fun x => w12 x - x 2 * x 2)
  obtain ⟨w14, hw14⟩ := opaque_fn (fun x => w2 x * w13 x)
  obtain ⟨w15, hw15⟩ := opaque_fn (fun x => x 2 * x 2 + x 4 * x 4)
  obtain ⟨w16, hw16⟩ := opaque_fn (fun x => w15 x - x 0 * x 0)
  obtain ⟨w17, hw17⟩ := opaque_fn (fun x => w2 x * w16 x)
  obtain ⟨w18, hw18⟩ := opaque_fn (fun x => x 1 * 4)
  obtain ⟨w19, hw19⟩ := opaque_fn (fun x => x 0 * x 0 + x 5 * x 5)
  obtain ⟨w20, hw20⟩ := opaque_fn (fun x => w19 x - x 1 * x 1)
  obtain ⟨w21, hw21⟩ := opaque_fn (fun x => w18 x * w20 x)
  obtain ⟨w22, hw22⟩ := opaque_fn (fun x => x 2 * x 2 + x 3 * x 3)
  obtain ⟨w23, hw23⟩ := opaque_fn (fun x => w22 x - x 1 * x 1)
  obtain ⟨w24, hw24⟩ := opaque_fn (fun x => w18 x * w23 x)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19,
    w20, w21, w22, w23, w24, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12,
    hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24⟩

private theorem fold_d2WingTail {cfg : OxDebtCfg} {bAlg c0 c2 c3 c4 c5 : Nat}
    {accA : List ((Fin 6 → ℝ) → ℝ)} (hdxA : DxAllInv false accA) (hlA : accA.length = bAlg + 57)
    (hb : 105 ≤ bAlg ∧ c0 < bAlg ∧ c2 < bAlg ∧ c3 < bAlg ∧ c4 < bAlg ∧ c5 < bAlg)
    (hc0A : OxI.idxGetG accA 12 = some (fun _ => (0 : ℝ)))
    (hc4A : OxI.idxGetG accA 16 = some (fun _ => (4 : ℝ)))
    (hngA : OxI.idxGetG accA 103 = some (fun _ => -(if cfg.gHalf then (1 : ℝ) / 2 else 1)))
    (h_c0 : OxI.idxGetG accA c0 = some (oxDerivCoef cfg 0))
    (h_c2 : OxI.idxGetG accA c2 = some (oxDerivCoef cfg 2))
    (h_c3 : OxI.idxGetG accA c3 = some (oxDerivCoef cfg 3))
    (h_c4 : OxI.idxGetG accA c4 = some (oxDerivCoef cfg 4))
    (h_c5 : OxI.idxGetG accA c5 = some (oxDerivCoef cfg 5))
    (h_invUa : OxI.idxGetG accA (bAlg + 20 + 0) = some (fun x => (upsX (x 1 * x 1) (x 0 * x 0) (x 5
      * x 5))⁻¹))
    (h_invUb : OxI.idxGetG accA (bAlg + 20 + 1) = some (fun x => (upsX (x 1 * x 1) (x 2 * x 2) (x 3
      * x 3))⁻¹))
    (h_cd0 : OxI.idxGetG accA (bAlg + 20 + 8) = some (fun x => oxDerivCoef cfg 0 x * x 1 -
      oxDerivCoef cfg 1 x * x 0))
    (h_cd5 : OxI.idxGetG accA (bAlg + 20 + 13) = some (fun x => oxDerivCoef cfg 5 x * x 1 -
      oxDerivCoef cfg 1 x * x 5))
    (h_termA : OxI.idxGetG accA (bAlg + 20 + 17) = some (fun x =>
      ((oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0) * x 0 * dXPartY 2 x +
       (oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5) * x 5 * dXPartY 3 x) *
      (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹))
    (h_cd2 : OxI.idxGetG accA (bAlg + 20 + 21) = some (fun x => oxDerivCoef cfg 2 x * x 1 -
      oxDerivCoef cfg 1 x * x 2))
    (h_cd3 : OxI.idxGetG accA (bAlg + 20 + 26) = some (fun x => oxDerivCoef cfg 3 x * x 1 -
      oxDerivCoef cfg 1 x * x 3))
    (h_termB : OxI.idxGetG accA (bAlg + 20 + 30) = some (fun x =>
      ((oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2) * x 2 * dXPartY 0 x +
       (oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3) * x 3 * dXPartY 5 x) *
      (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹))
    (h_cVol : OxI.idxGetG accA (bAlg + 20 + 33) = some (fun _ => (if cfg.gHalf then (1 : ℝ) / 2 else
      1) / 12))
    (h_alg1 : OxI.idxGetG accA (bAlg + 20 + 36) = some (oxDerivAlg2 cfg)) :
    ∃ (fOut : (Fin 6 → ℝ) → ℝ) (restT : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (d2WingTailNodes c0 c2 c3 c4 c5 bAlg) accA = some (fOut :: restT) ∧
      (∀ x, fOut x = oxD2WingTarget cfg x) := by
  have hy0 := hdxA.pre.hy 0; have hy1 := hdxA.pre.hy 1; have hy2 := hdxA.pre.hy 2
  have hy3 := hdxA.pre.hy 3; have hy4 := hdxA.pre.hy 4; have hy5 := hdxA.pre.hy 5
  have hx0 := hdxA.pre.hx 0; have hx1 := hdxA.pre.hx 1; have hx2 := hdxA.pre.hx 2
  have hx3 := hdxA.pre.hx 3; have hx4 := hdxA.pre.hx 4; have hx5 := hdxA.pre.hx 5
  have hqM4 : (qrVal (⟨-4, 0⟩ : OxI.QR) : ℝ) = -4 := by norm_num [qrVal]
  have hqM2 : (qrVal (⟨-2, 0⟩ : OxI.QR) : ℝ) = -2 := by norm_num [qrVal]
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19,
    w20, w21, w22, w23, w24, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12,
    hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24⟩ :=
    wingTailPrefixFunctions cfg
  obtain ⟨w25, hw25⟩ := opaque_fn (fun x => x 4 * w1 x)
  obtain ⟨w26, hw26⟩ := opaque_fn (fun x => oxDerivCoef cfg 4 x - w25 x)
  obtain ⟨w27, hw27⟩ := opaque_fn (fun x => w26 x * x 4)
  obtain ⟨w28, hw28⟩ := opaque_fn (fun x => x 0 * w1 x)
  obtain ⟨w29, hw29⟩ := opaque_fn (fun x => oxDerivCoef cfg 0 x - w28 x)
  obtain ⟨w30, hw30⟩ := opaque_fn (fun x => w29 x * x 0)
  obtain ⟨w31, hw31⟩ := opaque_fn (fun x => w30 x * dXPartY 2 x)
  obtain ⟨w32, hw32⟩ := opaque_fn (fun x => (oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0)
    * x 0)
  obtain ⟨w33, hw33⟩ := opaque_fn (fun x => w32 x * w11 x)
  obtain ⟨w34, hw34⟩ := opaque_fn (fun x => w31 x + w33 x)
  obtain ⟨w35, hw35⟩ := opaque_fn (fun x => x 5 * w1 x)
  obtain ⟨w36, hw36⟩ := opaque_fn (fun x => oxDerivCoef cfg 5 x - w35 x)
  obtain ⟨w37, hw37⟩ := opaque_fn (fun x => w36 x * x 5)
  obtain ⟨w38, hw38⟩ := opaque_fn (fun x => w37 x * dXPartY 3 x)
  obtain ⟨w39, hw39⟩ := opaque_fn (fun x => (oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5)
    * x 5)
  obtain ⟨w40, hw40⟩ := opaque_fn (fun x => w39 x * w14 x)
  obtain ⟨w41, hw41⟩ := opaque_fn (fun x => w38 x + w40 x)
  obtain ⟨w42, hw42⟩ := opaque_fn (fun x => w34 x + w41 x)
  obtain ⟨w43, hw43⟩ := opaque_fn (fun x => x 2 * w1 x)
  obtain ⟨w44, hw44⟩ := opaque_fn (fun x => oxDerivCoef cfg 2 x - w43 x)
  obtain ⟨w45, hw45⟩ := opaque_fn (fun x => w44 x * x 2)
  obtain ⟨w46, hw46⟩ := opaque_fn (fun x => w45 x * dXPartY 0 x)
  obtain ⟨w47, hw47⟩ := opaque_fn (fun x => (oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2)
    * x 2)
  obtain ⟨w48, hw48⟩ := opaque_fn (fun x => w47 x * w5 x)
  obtain ⟨w49, hw49⟩ := opaque_fn (fun x => w46 x + w48 x)
  obtain ⟨w50, hw50⟩ := opaque_fn (fun x => x 3 * w1 x)
  obtain ⟨w51, hw51⟩ := opaque_fn (fun x => oxDerivCoef cfg 3 x - w50 x)
  obtain ⟨w52, hw52⟩ := opaque_fn (fun x => w51 x * x 3)
  obtain ⟨w53, hw53⟩ := opaque_fn (fun x => w52 x * dXPartY 5 x)
  obtain ⟨w54, hw54⟩ := opaque_fn (fun x => (oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3)
    * x 3)
  obtain ⟨w55, hw55⟩ := opaque_fn (fun x => w54 x * w17 x)
  obtain ⟨w56, hw56⟩ := opaque_fn (fun x => w53 x + w55 x)
  obtain ⟨w57, hw57⟩ := opaque_fn (fun x => w49 x + w56 x)
  obtain ⟨w58, hw58⟩ := opaque_fn (fun x =>
    ((oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0) * x 0 * dXPartY 2 x +
     (oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5) * x 5 * dXPartY 3 x) *
    (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ * w21 x)
  obtain ⟨w59, hw59⟩ := opaque_fn (fun x => w42 x - w58 x)
  obtain ⟨w60, hw60⟩ := opaque_fn (fun x => w59 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹)
  obtain ⟨w61, hw61⟩ := opaque_fn (fun x =>
    ((oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2) * x 2 * dXPartY 0 x +
     (oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3) * x 3 * dXPartY 5 x) *
    (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹ * w24 x)
  obtain ⟨w62, hw62⟩ := opaque_fn (fun x => w57 x - w61 x)
  obtain ⟨w63, hw63⟩ := opaque_fn (fun x => w62 x * (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹)
  obtain ⟨w64, hw64⟩ := opaque_fn (fun x => w27 x - w60 x)
  obtain ⟨w65, hw65⟩ := opaque_fn (fun x => w64 x - w63 x)
  obtain ⟨w66, hw66⟩ := opaque_fn (fun x => w65 x * 2)
  obtain ⟨w67, hw67⟩ := opaque_fn (fun x => x 1 * w8 x)
  obtain ⟨w68, hw68⟩ := opaque_fn (fun x => dXPartY 1 x + w67 x)
  obtain ⟨w69, hw69⟩ := opaque_fn (fun x => w68 x * ((if cfg.gHalf then (1 : ℝ) / 2 else 1) / 12))
  obtain ⟨w70, hw70⟩ := opaque_fn (fun x => w69 x + w66 x)
  obtain ⟨w71, hw71⟩ := opaque_fn (fun x => x 1 * dXPartY 1 x)
  obtain ⟨w72, hw72⟩ := opaque_fn (fun x => w71 x * w0 x)
  obtain ⟨w73, hw73⟩ := opaque_fn (fun x => oxDerivAlg2 cfg x * w72 x)
  obtain ⟨w74, hw74⟩ := opaque_fn (fun x => w70 x - w73 x)
  obtain ⟨w75, hw75⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (-2 : ℝ))
  obtain ⟨w76, hw76⟩ := opaque_fn (fun x => w1 x * w75 x)
  obtain ⟨w77, hw77⟩ := opaque_fn (fun x => x 0 * x 0 * dXPartY 2 x)
  obtain ⟨w78, hw78⟩ := opaque_fn (fun x => x 5 * x 5 * dXPartY 3 x)
  obtain ⟨w79, hw79⟩ := opaque_fn (fun x => w77 x + w78 x)
  obtain ⟨w80, hw80⟩ := opaque_fn (fun x => w79 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹)
  obtain ⟨w81, hw81⟩ := opaque_fn (fun x => x 2 * x 2 * dXPartY 0 x)
  obtain ⟨w82, hw82⟩ := opaque_fn (fun x => x 3 * x 3 * dXPartY 5 x)
  obtain ⟨w83, hw83⟩ := opaque_fn (fun x => w81 x + w82 x)
  obtain ⟨w84, hw84⟩ := opaque_fn (fun x => w83 x * (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹)
  obtain ⟨w85, hw85⟩ := opaque_fn (fun x => x 4 * x 4 - w80 x)
  obtain ⟨w86, hw86⟩ := opaque_fn (fun x => w85 x - w84 x)
  obtain ⟨w87, hw87⟩ := opaque_fn (fun x => w76 x * w86 x)
  obtain ⟨w88, hw88⟩ := opaque_fn (fun x => w74 x + w87 x)
  obtain ⟨w89, hw89⟩ := opaque_fn (fun x => 0 - w88 x)
  let mTail : List ((Fin 6 → ℝ) → ℝ) :=
    [w89, w88, w87, w86, w85, w84, w83, w82, w81, w80, w79, w78, w77, w76, w75, w74, w73, w72,
     w71, w70, w69, w68, w67, w66, w65, w64, w63, w62, w61, w60, w59, w58, w57, w56, w55, w54,
     w53, w52, w51, w50, w49, w48, w47, w46, w45, w44, w43, w42, w41, w40, w39, w38, w37, w36,
     w35, w34, w33, w32, w31, w30, w29, w28, w27, w26, w25, w24, w23, w22, w21, w20, w19, w18,
     w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
  have hfold : FoldI evalOxFun6I (d2WingTailNodes c0 c2 c3 c4 c5 bAlg) accA = some (mTail ++ accA)
    := by
    unfold d2WingTailNodes; dsimp only
    rw [show accA = [] ++ accA from rfl]
    refine
      step_inv (g_old hlA (by omega) hdxA.pre.hD) hw0 <|
      step_mul (g_old hlA (by omega) hdxA.pre.hGchi1) (g_old hlA (by omega) hngA) hw1 <|
      step_mul (g_old hlA (by omega) hy1) (g_old hlA (by omega) hdxA.pre.hc2) hw2 <|
      step_add (g_old hlA (by omega) hx3) (g_old hlA (by omega) hx4) hw3 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx5) hw4 <|
      step_mul (g_new hlA) (g_new hlA) hw5 <|
      step_mul (g_old hlA (by omega) hy1) (g_old hlA (by omega) hx4) hw6 <|
      step_c (by rw [hqM4]; exact hw7) <|
      step_mul (g_new hlA) (g_new hlA) hw8 <|
      step_add (g_old hlA (by omega) hx5) (g_old hlA (by omega) hx4) hw9 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx3) hw10 <|
      step_mul (g_new hlA) (g_new hlA) hw11 <|
      step_add (g_old hlA (by omega) hx0) (g_old hlA (by omega) hx4) hw12 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx2) hw13 <|
      step_mul (g_new hlA) (g_new hlA) hw14 <|
      step_add (g_old hlA (by omega) hx2) (g_old hlA (by omega) hx4) hw15 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx0) hw16 <|
      step_mul (g_new hlA) (g_new hlA) hw17 <|
      step_mul (g_old hlA (by omega) hy1) (g_old hlA (by omega) hc4A) hw18 <|
      step_add (g_old hlA (by omega) hx0) (g_old hlA (by omega) hx5) hw19 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx1) hw20 <|
      step_mul (g_new hlA) (g_new hlA) hw21 <|
      step_add (g_old hlA (by omega) hx2) (g_old hlA (by omega) hx3) hw22 <|
      step_sub (g_new hlA) (g_old hlA (by omega) hx1) hw23 <|
      step_mul (g_new hlA) (g_new hlA) hw24 <|
      step_mul (g_old hlA (by omega) hy4) (g_new hlA) hw25 <|
      step_sub (g_old hlA (by omega) h_c4) (g_new hlA) hw26 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hy4) hw27 <|
      step_mul (g_old hlA (by omega) hy0) (g_new hlA) hw28 <|
      step_sub (g_old hlA (by omega) h_c0) (g_new hlA) hw29 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hy0) hw30 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hdxA.hdx2) hw31 <|
      step_mul (g_old hlA (by omega) h_cd0) (g_old hlA (by omega) hy0) hw32 <|
      step_mul (g_new hlA) (g_new hlA) hw33 <|
      step_add (g_new hlA) (g_new hlA) hw34 <|
      step_mul (g_old hlA (by omega) hy5) (g_new hlA) hw35 <|
      step_sub (g_old hlA (by omega) h_c5) (g_new hlA) hw36 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hy5) hw37 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hdxA.hdx3) hw38 <|
      step_mul (g_old hlA (by omega) h_cd5) (g_old hlA (by omega) hy5) hw39 <|
      step_mul (g_new hlA) (g_new hlA) hw40 <|
      step_add (g_new hlA) (g_new hlA) hw41 <|
      step_add (g_new hlA) (g_new hlA) hw42 <|
      step_mul (g_old hlA (by omega) hy2) (g_new hlA) hw43 <|
      step_sub (g_old hlA (by omega) h_c2) (g_new hlA) hw44 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hy2) hw45 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hdxA.hdx0) hw46 <|
      step_mul (g_old hlA (by omega) h_cd2) (g_old hlA (by omega) hy2) hw47 <|
      step_mul (g_new hlA) (g_new hlA) hw48 <|
      step_add (g_new hlA) (g_new hlA) hw49 <|
      step_mul (g_old hlA (by omega) hy3) (g_new hlA) hw50 <|
      step_sub (g_old hlA (by omega) h_c3) (g_new hlA) hw51 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hy3) hw52 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hdxA.hdx5) hw53 <|
      step_mul (g_old hlA (by omega) h_cd3) (g_old hlA (by omega) hy3) hw54 <|
      step_mul (g_new hlA) (g_new hlA) hw55 <|
      step_add (g_new hlA) (g_new hlA) hw56 <|
      step_add (g_new hlA) (g_new hlA) hw57 <|
      step_mul (g_old hlA (by omega) h_termA) (g_new hlA) hw58 <|
      step_sub (g_new hlA) (g_new hlA) hw59 <|
      step_mul (g_new hlA) (g_old hlA (by omega) h_invUa) hw60 <|
      step_mul (g_old hlA (by omega) h_termB) (g_new hlA) hw61 <|
      step_sub (g_new hlA) (g_new hlA) hw62 <|
      step_mul (g_new hlA) (g_old hlA (by omega) h_invUb) hw63 <|
      step_sub (g_new hlA) (g_new hlA) hw64 <|
      step_sub (g_new hlA) (g_new hlA) hw65 <|
      step_mul (g_new hlA) (g_old hlA (by omega) hdxA.pre.hc2) hw66 <|
      step_mul (g_old hlA (by omega) hy1) (g_new hlA) hw67 <|
      step_add (g_old hlA (by omega) hdxA.hdx1) (g_new hlA) hw68 <|
      step_mul (g_new hlA) (g_old hlA (by omega) h_cVol) hw69 <|
      step_add (g_new hlA) (g_new hlA) hw70 <|
      step_mul (g_old hlA (by omega) hy1) (g_old hlA (by omega) hdxA.hdx1) hw71 <|
      step_mul (g_new hlA) (g_new0 hlA) hw72 <|
      step_mul (g_old hlA (by omega) h_alg1) (g_new hlA) hw73 <|
      step_sub (g_new hlA) (g_new hlA) hw74 <|
      step_c (by rw [hqM2]; exact hw75) <|
      step_mul (g_new hlA) (g_new hlA) hw76 <|
      step_mul (g_old hlA (by omega) hx0) (g_old hlA (by omega) hdxA.hdx2) hw77 <|
      step_mul (g_old hlA (by omega) hx5) (g_old hlA (by omega) hdxA.hdx3) hw78 <|
      step_add (g_new hlA) (g_new hlA) hw79 <|
      step_mul (g_new hlA) (g_old hlA (by omega) h_invUa) hw80 <|
      step_mul (g_old hlA (by omega) hx2) (g_old hlA (by omega) hdxA.hdx0) hw81 <|
      step_mul (g_old hlA (by omega) hx3) (g_old hlA (by omega) hdxA.hdx5) hw82 <|
      step_add (g_new hlA) (g_new hlA) hw83 <|
      step_mul (g_new hlA) (g_old hlA (by omega) h_invUb) hw84 <|
      step_sub (g_old hlA (by omega) hx4) (g_new hlA) hw85 <|
      step_sub (g_new hlA) (g_new hlA) hw86 <|
      step_mul (g_new hlA) (g_new hlA) hw87 <|
      step_add (g_new hlA) (g_new hlA) hw88 <|
      step_sub (g_old hlA (by omega) hc0A) (g_new hlA) hw89 rfl
  refine ⟨w89, _, hfold, fun x => ?_⟩
  unfold oxD2WingTarget; dsimp only
  simp only [hw89, hw88, hw87, hw86, hw85, hw84, hw83, hw82, hw81, hw80, hw79, hw78, hw77,
    hw76, hw75, hw74, hw73, hw72, hw71, hw70, hw69, hw68, hw67, hw66, hw65, hw64, hw63, hw62, hw61,
    hw60, hw59, hw58, hw57, hw56, hw55, hw54, hw53, hw52, hw51, hw50, hw49, hw48, hw47, hw46, hw45,
    hw44, hw43, hw42, hw41, hw40, hw39, hw38, hw37, hw36, hw35, hw34, hw33, hw32, hw31, hw30, hw29,
    hw28, hw27, hw26, hw25, hw24, hw23, hw22, hw21, hw20, hw19, hw18, hw17, hw16, hw15, hw14, hw13,
    hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1, hw0]

theorem mkOxD2WingNodes_eval (cfg : OxDebtCfg) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxD2WingNodes cfg) [] = some (f :: rest) ∧
      (∀ x, f x = oxD2WingTarget cfg x) := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude false OxI.dZero OxI.dZero OxI.dZero OxI.dZero
  obtain ⟨hc0_0, hc4_0⟩ := derivPrelude_c0_c4 acc0 hf0
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  obtain ⟨mDx, hmDx⟩ := foldI_suffix dxAllNodes acc0 acc1 hf1
  have hc0_1 : OxI.idxGetG acc1 12 = some (fun _ => (0 : ℝ)) := by
    rw [hmDx, idxGetI_append mDx acc0 12 (by omega)]
    exact hc0_0
  have hc4_1 : OxI.idxGetG acc1 16 = some (fun _ => (4 : ℝ)) := by
    rw [hmDx, idxGetI_append mDx acc0 16 (by omega)]
    exact hc4_0
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let fNegG : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  let fB : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cB : ℝ)
  have hfHead : FoldI evalOxFun6I [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] acc1 =
    some ([fB, fNegG] ++ acc1) := by
    have hq : (qrVal (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩) : ℝ) = -gR := by
      dsimp only [gR]; cases cfg.gHalf <;> norm_num [qrVal]
    exact fold_cons_eq (by simp only [evalOxFun6I, evalNodeFunI, mkc, hq]; rfl) (fold_cons_eq rfl
      rfl)
  set accH := [fB, fNegG] ++ acc1; have hlH : accH.length = 105 := by simp [accH, hl1]
  have hdxH : DxAllInv false accH := hdx1.append [fB, fNegG]
  have hngH : OxI.idxGetG accH 103 = some fNegG := by rw [idxG_app_base hl1 (by simp)]; rfl
  have hbH : OxI.idxGetG accH 104 = some fB := idxG_head_app fB [fNegG] acc1 (by simp [hl1])
  obtain ⟨cm0, hfk0, hlk0, hgk0⟩ := fold_derivCoefBlock_local hdxH.pre cfg 0 103 104 (by omega) (by
    omega) hngH hbH
  set accK0 := cm0 ++ accH; have hdxK0 := hdxH.append cm0
  have hng0 : OxI.idxGetG accK0 103 = some fNegG := by
    rw [idxGetI_append cm0 accH 103 (by omega)]
    exact hngH
  have hb0 : OxI.idxGetG accK0 104 = some fB := by
    rw [idxGetI_append cm0 accH 104 (by omega)]
    exact hbH
  have hlK0 : 105 ≤ accK0.length := by simp [accK0, hlH]
  obtain ⟨cm1, hfk1, hlk1, hgk1⟩ := fold_derivCoefBlock_local hdxK0.pre cfg 1 103 104 (by simp
    [hlH]) (by simp [hlH]) hng0 hb0
  set accK1 := cm1 ++ accK0; have hdxK1 := hdxK0.append cm1
  have hng1 : OxI.idxGetG accK1 103 = some fNegG := by
    rw [idxGetI_append cm1 accK0 103 (by omega)]
    exact hng0
  have hb1 : OxI.idxGetG accK1 104 = some fB := by
    rw [idxGetI_append cm1 accK0 104 (by omega)]
    exact hb0
  have hlK1 : 105 ≤ accK1.length := by simp [accK1]; omega
  obtain ⟨cm2, hfk2, hlk2, hgk2⟩ := fold_derivCoefBlock_local hdxK1.pre cfg 2 103 104
    (by simp [hlH]; omega) (by simp [hlH]; omega) hng1 hb1
  set accK2 := cm2 ++ accK1; have hdxK2 := hdxK1.append cm2
  have hng2 : OxI.idxGetG accK2 103 = some fNegG := by
    rw [idxGetI_append cm2 accK1 103 (by omega)]
    exact hng1
  have hb2 : OxI.idxGetG accK2 104 = some fB := by
    rw [idxGetI_append cm2 accK1 104 (by omega)]
    exact hb1
  have hlK2 : 105 ≤ accK2.length := by simp [accK2]; omega
  obtain ⟨cm3, hfk3, hlk3, hgk3⟩ := fold_derivCoefBlock_local hdxK2.pre cfg 3 103 104
    (by simp [hlH]; omega) (by simp [hlH]; omega) hng2 hb2
  set accK3 := cm3 ++ accK2; have hdxK3 := hdxK2.append cm3
  have hng3 : OxI.idxGetG accK3 103 = some fNegG := by
    rw [idxGetI_append cm3 accK2 103 (by omega)]
    exact hng2
  have hb3 : OxI.idxGetG accK3 104 = some fB := by
    rw [idxGetI_append cm3 accK2 104 (by omega)]
    exact hb2
  have hlK3 : 105 ≤ accK3.length := by simp [accK3]; omega
  obtain ⟨cm4, hfk4, hlk4, hgk4⟩ := fold_derivCoefBlock_local hdxK3.pre cfg 4 103 104
    (by simp [hlH]; omega) (by simp [hlH]; omega) hng3 hb3
  set accK4 := cm4 ++ accK3; have hdxK4 := hdxK3.append cm4
  have hng4 : OxI.idxGetG accK4 103 = some fNegG := by
    rw [idxGetI_append cm4 accK3 103 (by omega)]
    exact hng3
  have hb4 : OxI.idxGetG accK4 104 = some fB := by
    rw [idxGetI_append cm4 accK3 104 (by omega)]
    exact hb3
  obtain ⟨cm5, hfk5, hlk5, hgk5⟩ := fold_derivCoefBlock_local hdxK4.pre cfg 5 103 104
    (by simp [hlH]; omega) (by simp [hlH]; omega) hng4 hb4
  set accP := cm5 ++ accK4; have hdxP := hdxK4.append cm5
  have hcm_pos : ∀ (il iz : Bool) (k n b base : Nat), 1 ≤ (derivCoefBlock il iz k n b base).length
    := fun il iz _ _ _ _ => by
    unfold derivCoefBlock; cases il <;> cases iz <;> simp
  have hl0p : 1 ≤ cm0.length := hlk0 ▸ hcm_pos _ _ _ _ _ _
  have hl1p : 1 ≤ cm1.length := hlk1 ▸ hcm_pos _ _ _ _ _ _
  have hl2p : 1 ≤ cm2.length := hlk2 ▸ hcm_pos _ _ _ _ _ _
  have hl3p : 1 ≤ cm3.length := hlk3 ▸ hcm_pos _ _ _ _ _ _
  have hl4p : 1 ≤ cm4.length := hlk4 ▸ hcm_pos _ _ _ _ _ _
  have hl5p : 1 ≤ cm5.length := hlk5 ▸ hcm_pos _ _ _ _ _ _
  set c0 := accH.length + cm0.length - 1; set c1 := accK0.length + cm1.length - 1
  set c2 := accK1.length + cm2.length - 1; set c3 := accK2.length + cm3.length - 1
  set c4 := accK3.length + cm4.length - 1; set c5 := accK4.length + cm5.length - 1
  set bAlg := accP.length
  have hlenP : 105 ≤ bAlg ∧ c0 < bAlg ∧ c1 < bAlg ∧ c2 < bAlg ∧ c3 < bAlg ∧ c4 < bAlg ∧ c5 < bAlg :=
    by
    simp only [bAlg, c0, c1, c2, c3, c4, c5, accP, accK4, accK3, accK2, accK1, accK0,
      List.length_append, hlH]; omega
  obtain ⟨mUa, hfUa, hlUa⟩ := fold_heronUps_local hdxP.pre 1 0 5
  let fUa : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  set acc1' := (fUa :: mUa) ++ accP
  have hl1' : acc1'.length = bAlg + 10 := by simp [acc1', hlUa, bAlg]; omega
  obtain ⟨mUb, hfUb, hlUb⟩ := fold_heronUps_local (hdxP.append (fUa :: mUa)).pre 1 2 3
  let fUb : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  set acc2 := (fUb :: mUb) ++ acc1'
  have hl2 : acc2.length = bAlg + 20 := by simp [acc2, hlUb, hl1']; omega
  have hdx2 := (hdxP.append (fUa :: mUa)).append (fUb :: mUb)
  have hUa_get : OxI.idxGetG acc2 (bAlg + 9) = some fUa := by
    rw [show acc2 = (fUb :: mUb) ++ acc1' from rfl, idxGetI_append _ acc1' (bAlg + 9) (by omega)]
    exact idxG_head_app fUa mUa accP (by simp [hlUa, bAlg])
  have hUb_get : OxI.idxGetG acc2 (bAlg + 19) = some fUb := idxG_head_app fUb mUb acc1' (by simp
    [hlUb, hl1'])
  have liftP : ∀ {k f}, k < bAlg → OxI.idxGetG accP k = some f → OxI.idxGetG acc2 k = some f := fun
    hk hg => by
    rw [show acc2 = ((fUb :: mUb) ++ (fUa :: mUa)) ++ accP by simp [acc2, acc1', List.append_assoc],
      idxGetI_append _ accP _ hk, hg]
  have hc0_2 : OxI.idxGetG acc2 c0 = some (oxDerivCoef cfg 0) := liftP hlenP.2.1 (by
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1) ++ accK0 by simp [accP, accK4, accK3, accK2,
      accK1, List.append_assoc],
        idxGetI_append _ accK0 _ (by simp [accK0, c0]; omega)]; exact hgk0)
  have hc1_2 : OxI.idxGetG acc2 c1 = some (oxDerivCoef cfg 1) := liftP hlenP.2.2.1 (by
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2) ++ accK1 by simp [accP, accK4, accK3, accK2,
      List.append_assoc],
        idxGetI_append _ accK1 _ (by simp [accK1, c1]; omega)]; exact hgk1)
  have hc2_2 : OxI.idxGetG acc2 c2 = some (oxDerivCoef cfg 2) := liftP hlenP.2.2.2.1 (by
    rw [show accP = (cm5 ++ cm4 ++ cm3) ++ accK2 by simp [accP, accK4, accK3, List.append_assoc],
        idxGetI_append _ accK2 _ (by simp [accK2, c2]; omega)]; exact hgk2)
  have hc3_2 : OxI.idxGetG acc2 c3 = some (oxDerivCoef cfg 3) := liftP hlenP.2.2.2.2.1 (by
    rw [show accP = (cm5 ++ cm4) ++ accK3 by simp [accP, accK4, List.append_assoc],
        idxGetI_append _ accK3 _ (by simp [accK3, c3]; omega)]; exact hgk3)
  have hc4_2 : OxI.idxGetG acc2 c4 = some (oxDerivCoef cfg 4) := liftP hlenP.2.2.2.2.2.1 (by
    rw [show accP = cm5 ++ accK4 from rfl, idxGetI_append _ accK4 _ (by simp [accK4, c4]; omega)];
      exact hgk4)
  have hc5_2 : OxI.idxGetG acc2 c5 = some (oxDerivCoef cfg 5) := liftP hlenP.2.2.2.2.2.2 hgk5
  obtain ⟨mAlg, hfAlgTail, hlAlg, h_iUa, h_iUb, h_cd0, h_cd5, h_tA, h_cd2, h_cd3, h_tB, h_cV, h_a1⟩
    :=
    fold_algTail_d2 hdx2 hl2 hlenP hUa_get hUb_get hc0_2 hc1_2 hc2_2 hc3_2 hc4_2 hc5_2
  set accA := mAlg ++ acc2; have hlA : accA.length = bAlg + 57 := by simp [accA, hlAlg, hl2]; omega
  have hA1 : ∀ {k}, k < 103 → OxI.idxGetG accA k = OxI.idxGetG acc1 k := fun hk => by
    rw [show accA = (mAlg ++ (fUb :: mUb) ++ (fUa :: mUa) ++ cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1 ++ cm0
      ++ [fB, fNegG]) ++ acc1 by
          simp [accA, acc2, acc1', accP, accK4, accK3, accK2, accK1, accK0, accH,
            List.append_assoc],
        idxGetI_append _ acc1 _ (by omega)]
  have hAH : OxI.idxGetG accA 103 = some fNegG := by
    rw [show accA = (mAlg ++ (fUb :: mUb) ++ (fUa :: mUa) ++ cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1 ++ cm0)
      ++ accH by
          simp [accA, acc2, acc1', accP, accK4, accK3, accK2, accK1, accK0, List.append_assoc],
        idxGetI_append _ accH 103 (by omega), hngH]
  have hA2 : ∀ {k}, k < bAlg → OxI.idxGetG accA k = OxI.idxGetG acc2 k := fun hk => idxGetI_append
    mAlg acc2 _ (by omega)
  obtain ⟨fOut, restT, hfT, heqT⟩ := fold_d2WingTail (hdx2.append mAlg) hlA
    ⟨hlenP.1, hlenP.2.1, hlenP.2.2.2.1, hlenP.2.2.2.2.1, hlenP.2.2.2.2.2.1, hlenP.2.2.2.2.2.2⟩
    (by rw [hA1 (by omega), hc0_1]) (by rw [hA1 (by omega), hc4_1]) hAH
    (by rw [hA2 hlenP.2.1, hc0_2]) (by rw [hA2 hlenP.2.2.2.1, hc2_2]) (by rw [hA2 hlenP.2.2.2.2.1,
      hc3_2])
    (by rw [hA2 hlenP.2.2.2.2.2.1, hc4_2]) (by rw [hA2 hlenP.2.2.2.2.2.2, hc5_2])
    h_iUa h_iUb h_cd0 h_cd5 h_tA h_cd2 h_cd3 h_tB h_cV h_a1
  have hfoldPre : FoldI evalOxFun6I
      ((derivPreludeNodes false OxI.dZero OxI.dZero OxI.dZero OxI.dZero ++ dxAllNodes) ++
       [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] ++
       derivCoefBlock (cfg.lmMask 0) true  0 103 104 105 ++
       derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length ++
       derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length ++
       derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length ++
       derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length ++
       derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length) [] = some accP :=
    fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hf0 hf1) hfHead)
        (hlH ▸ hfk0)) hfk1) hfk2) hfk3) hfk4) hfk5
  have hfoldAlg : FoldI evalOxFun6I
      (derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 bAlg) accP = some accA := by
    unfold derivAlgBody; exact fold_append_chain (fold_append_chain hfUa (hl1' ▸ hfUb)) hfAlgTail
  refine ⟨fOut, restT, ?_, heqT⟩
  unfold mkOxD2WingNodes; dsimp only
  simp only [show (derivCoefBlock (cfg.lmMask 0) true 0 103 104 105).length = cm0.length from hlH ▸
    hlk0.symm,
    show 105 + cm0.length = accK0.length by simp [accK0, hlH]; omega,
    show (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length).length = cm1.length from
      hlk1.symm,
    show accK0.length + cm1.length = accK1.length by simp [accK1]; omega,
    show (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length).length = cm2.length from
      hlk2.symm,
    show accK1.length + cm2.length = accK2.length by simp [accK2]; omega,
    show (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length).length = cm3.length from
      hlk3.symm,
    show accK2.length + cm3.length = accK3.length by simp [accK3]; omega,
    show (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length).length = cm4.length from
      hlk4.symm,
    show accK3.length + cm4.length = accK4.length by simp [accK4]; omega,
    show (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length).length = cm5.length from
      hlk5.symm,
    show accK4.length + cm5.length = bAlg by simp [bAlg, accP]; omega,
    show accK0.length - 1 = c0 by dsimp only [c0, accK0]; simp; omega,
    show accK1.length - 1 = c1 by dsimp only [c1, accK1]; simp; omega,
    show accK2.length - 1 = c2 by dsimp only [c2, accK2]; simp; omega,
    show accK3.length - 1 = c3 by dsimp only [c3, accK3]; simp; omega,
    show accK4.length - 1 = c4 by dsimp only [c4, accK4]; simp; omega,
    show bAlg - 1 = c5 by dsimp only [c5, bAlg, accP]; simp; omega]
  simpa only [List.append_assoc] using fold_append_chain (fold_append_chain hfoldPre hfoldAlg) hfT

theorem mkOxD2WingNodes_vocab (cfg : OxDebtCfg) :
    ∀ nd ∈ mkOxD2WingNodes cfg, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd; unfold mkOxD2WingNodes at hnd; simp only [List.mem_append] at hnd
  have hcb : ∀ il iz k n b base, ∀ m ∈ derivCoefBlock il iz k n b base, m.op ≤ 7 ∨ m.op = 11 := fun
    il iz _ _ _ _ m hm => by
    unfold derivCoefBlock at hm; cases il <;> cases iz <;> exact op_ok_of_allB rfl hm
  have hhu : ∀ a b c base, ∀ m ∈ heronUpsNodes a b c base, m.op ≤ 7 ∨ m.op = 11 := fun _ _ _ _ m hm
    =>
    op_ok_of_allB rfl hm
  have hdx : ∀ a b c d e f base, ∀ m ∈ dxOneNodes a b c d e f base, m.op ≤ 7 ∨ m.op = 11 := fun _ _
    _ _ _ _ _ m hm =>
    op_ok_of_allB rfl hm
  have halg : ∀ cfg v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 c4 c0 c5 c2 c3 c1 bAlg,
      ∀ m ∈ derivAlgBody cfg v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 c4 c0 c5 c2 c3 c1 bAlg,
        m.op ≤ 7 ∨ m.op = 11 := fun cfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm => by
    unfold derivAlgBody at hm; simp only [List.mem_append] at hm
    rcases hm with (h|h)|h
    · exact hhu _ _ _ _ m h
    · exact hhu _ _ _ _ m h
    · exact op_ok_of_allB (by cases cfg.gHalf <;> rfl) h
  have htail : ∀ c0 c2 c3 c4 c5 bAlg, ∀ m ∈ d2WingTailNodes c0 c2 c3 c4 c5 bAlg, m.op ≤ 7 ∨ m.op =
    11 :=
    fun _ _ _ _ _ _ m hm => op_ok_of_allB rfl hm
  rcases hnd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact op_ok_of_allB rfl h
  · unfold dxAllNodes at h; simp only [List.mem_append] at h
    rcases h with (((((h|h)|h)|h)|h)|h) <;> exact hdx _ _ _ _ _ _ _ nd h
  · exact op_ok_of_allB (by cases cfg.gHalf <;> rfl) h
  · exact hcb _ _ _ _ _ _ nd h
  · exact hcb _ _ _ _ _ _ nd h
  · exact hcb _ _ _ _ _ _ nd h
  · exact hcb _ _ _ _ _ _ nd h
  · exact hcb _ _ _ _ _ _ nd h
  · exact hcb _ _ _ _ _ _ nd h
  · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
  · exact htail _ _ _ _ _ _ nd h

/-! ## 5. Universal `6D → 7 Canonical V4 Wing Corners` Collapse Theorems -/

theorem checkDerivRootCoreB_eq (cfg : OxDebtCfg) (root : CBox6) :
    checkDerivRootCoreB cfg root = checkDerivRootB cfg root := rfl

theorem coord_le_28284_of_checkDerivRootB (cfg : OxDebtCfg) (root : CBox6)
    (h : checkDerivRootB cfg root = true) :
    ∀ x, root.mem x → ∀ i : Fin 6, x i ≤ 28284 / 10000 := by
  unfold checkDerivRootB at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro x hx i
  have hq := (qrVal_le _ _).mp (h.2 i (List.mem_finRange i)).1.2
  rw [show qrVal (⟨28284, 9999⟩ : OxI.QR) = (28284 : ℚ) / 10000 by norm_num [qrVal]] at hq
  have hq' : (qrVal (root.hi i) : ℝ) ≤ ((28284 : ℚ) / 10000 : ℚ) := by exact_mod_cast hq
  have hq'' : (qrVal (root.hi i) : ℝ) ≤ 28284 / 10000 := by push_cast at hq'; exact hq'
  exact le_trans (hx i).2 hq''

private theorem ox_wing_collapse_y2_gen (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root)
    (hleU : ∀ x, root.mem x → ∀ i : Fin 6, x i ≤ 28284 / 10000)
    (hmask1 : cfg.lmMask 1 = true)
    (hlo1 : root.lo 1 = wLoQR) (hhi1 : root.hi 1 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x) :
    min (oxGenFCfg cfg (Function.update x 1 (qrVal wLoQR : ℝ)))
        (oxGenFCfg cfg (Function.update x 1 (qrVal wHiQR : ℝ))) ≤ oxGenFCfg cfg x := by
  set a : ℝ := (qrVal wLoQR : ℝ); set b : ℝ := (qrVal wHiQR : ℝ)
  have hb_lt : b < 2 * h0 := by dsimp only [b, wHiQR]; rw [qrVal_eq_div]; unfold h0; norm_num
  have hmem_t : ∀ t ∈ Set.Icc a b, root.mem (Function.update x 1 t) := fun t ht i => by
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, hlo1, hhi1]; exact ht
    · simp only [Function.update_of_ne hi]; exact hx i
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => oxGenFCfg cfg (Function.update x 1 s))
        (oxDerivTarget .d2 cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1
          t))) t := fun t ht => by
    have hmt := hmem_t t ht
    rw [show (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
        fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s) by funext s; simp
          [Function.update_idem]]
    simpa only [Function.update_self] using
      oxGenFCfg_hasDerivAt_y2 cfg (Function.update x 1 t) hmask1 (hroot.coord_pos _ hmt)
        (by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]) (hroot.lm_ok _ hmt)
        (by simp only [Function.update_self]; linarith [ht.2, hb_lt])
  have hmono : ∀ t ∈ Set.Ioo a cut,
      0 ≤ oxDerivTarget .d2 cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1
        t)) := fun t ht =>
    div_nonneg (hd1 _ (hmem_t t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hcut_hi⟩)
      (by simpa only [Function.update_self] using ht.1) (by simpa only [Function.update_self] using
        ht.2)) (Real.sqrt_nonneg _)
  have hconc : ∀ t ∈ Set.Icc cut b, ∃ d : ℝ,
      HasDerivAt (fun s => oxDerivTarget .d2 cfg (Function.update x 1 s) / Real.sqrt (deltaXY
        (Function.update x 1 s))) d t ∧ d ≤ 0 := fun t ht => by
    have hmt := hmem_t t ⟨le_trans hcut_lo ht.1, ht.2⟩
    have hge2 := hroot.coord_ge2 _ hmt; have huU := hleU _ hmt
    rw [show (fun s => oxDerivTarget .d2 cfg (Function.update x 1 s) / Real.sqrt (deltaXY
      (Function.update x 1 s))) =
        fun s => oxDerivTarget .d2 cfg (Function.update (Function.update x 1 t) 1 s) /
          Real.sqrt (deltaXY (Function.update (Function.update x 1 t) 1 s)) by funext s; simp
            [Function.update_idem]]
    refine ⟨-oxD2WingTarget cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1
      t)),
      by simpa only [Function.update_self] using (oxDeriv2_hasDerivAt_y2 cfg (Function.update x 1 t)
        hmask1 (hroot.coord_pos _ hmt)
        (by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt])
        (upsX_pos_of_bounds (hge2 1) (huU 1) (hge2 0) (huU 0) (hge2 5) (huU 5))
        (upsX_pos_of_bounds (hge2 1) (huU 1) (hge2 2) (huU 2) (hge2 3) (huU 3))),
      div_nonpos_of_nonpos_of_nonneg (by linarith [hd2 _ hmt (by simpa only [Function.update_self]
        using ht.1)]) (Real.sqrt_nonneg _)⟩
  simpa only [Function.update_eq_self] using
    min_le_of_mono_then_concave hcut_lo hcut_hi hf_deriv hmono hconc (x 1) (by
      have h1 := hx 1
      rw [hlo1, hhi1] at h1
      exact h1)

/-- Six-edge length vector at a wing corner with the first and fourth lengths free. -/
noncomputable def cornerVec6 (k : Fin 7) (y1 y4 : ℝ) : Fin 6 → ℝ :=
  let w := cornerWingsQR k
  vec6 y1 (qrVal w.1 : ℝ) (qrVal w.2.1 : ℝ) y4 (qrVal w.2.2.1 : ℝ) (qrVal w.2.2.2 : ℝ)

private theorem oxGenFCfg_wing_corner (cfg : OxDebtCfg) (y1 y4 : ℝ) (b1 b2 b4 b5 : Bool)
    (hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4)) :
    0 < oxGenFCfg cfg (vec6 y1 (if b1 then (qrVal wLoQR : ℝ) else qrVal wHiQR)
      (if b2 then (qrVal wLoQR : ℝ) else qrVal wHiQR) y4
      (if b4 then (qrVal wLoQR : ℝ) else qrVal wHiQR)
      (if b5 then (qrVal wLoQR : ℝ) else qrVal wHiQR)) := by
  cases b1 <;> cases b2 <;> cases b4 <;> cases b5
  · exact hcorners 6
  · exact hcorners 5
  · rw [← oxGenFCfg_perm_pub cfg 0]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
  · exact hcorners 3
  · rw [← oxGenFCfg_perm_pub cfg 1]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
  · exact hcorners 4
  · exact hcorners 2
  · exact hcorners 1
  · rw [← oxGenFCfg_perm_pub cfg 2]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 0]; convert hcorners 2 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 0]; convert hcorners 4 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 0]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 1]; convert hcorners 3 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 1]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
  · rw [← oxGenFCfg_perm_pub cfg 2]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
  · exact hcorners 0

theorem ox_wing_collapse_7corners_pt (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x)
    (hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k (x 0) (x 3))) :
    0 < oxGenFCfg cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hleU := coord_le_28284_of_checkDerivRootB cfg root hrootB
  set a : ℝ := (qrVal wLoQR : ℝ); set b : ℝ := (qrVal wHiQR : ℝ)
  have hab : a ≤ b := le_trans hcut_lo hcut_hi
  have hmem_perm : ∀ (p : Fin 3) {y : Fin 6 → ℝ}, root.mem y → root.mem (fun i => y (oxIdxOf p i))
    := fun p y hy i => by
    have hlw : ∀ j : Fin 6, j ≠ 0 → j ≠ 3 → root.lo j = wLoQR ∧ root.hi j = wHiQR := fun j h0 h3 =>
      by
      fin_cases j <;> simp_all
    by_cases h0 : i = 0
    · subst h0; have : oxIdxOf p 0 = 0 := by fin_cases p <;> rfl
      dsimp only; rw [this]; exact hy 0
    · by_cases h3 : i = 3
      · subst h3; have : oxIdxOf p 3 = 3 := by fin_cases p <;> rfl
        dsimp only; rw [this]; exact hy 3
      · have hp0 : oxIdxOf p i ≠ 0 := by fin_cases p <;> fin_cases i <;> simp_all [oxIdxOf, cOxIdx1,
        cOxIdx2, cOxIdx3, vec6]
        have hp3 : oxIdxOf p i ≠ 3 := by fin_cases p <;> fin_cases i <;> simp_all [oxIdxOf, cOxIdx1,
          cOxIdx2, cOxIdx3, vec6]
        have h1 := hlw i h0 h3; have h2 := hlw (oxIdxOf p i) hp0 hp3
        have hy' := hy (oxIdxOf p i); rw [h2.1, h2.2] at hy'; rw [h1.1, h1.2]; exact hy'
  have hstep_w : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) → ∀ (y : Fin 6 → ℝ), root.mem y →
      ∃ v : ℝ, (v = a ∨ v = b) ∧ root.mem (Function.update y w v) ∧ oxGenFCfg cfg (Function.update y
        w v) ≤ oxGenFCfg cfg y := by
    intro w hw y hy
    have hmin_w : min (oxGenFCfg cfg (Function.update y w a)) (oxGenFCfg cfg (Function.update y w
      b)) ≤ oxGenFCfg cfg y := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut
          hcut_lo hcut_hi hd1 hd2 hy
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut
          hcut_lo hcut_hi hd1 hd2 (hmem_perm 0 hy)
        have hu : ∀ v, Function.update (fun i => y (oxIdxOf 0 i)) 1 v = fun i => (Function.update y
          2 v) (oxIdxOf 0 i) := fun _ => funext fun i => by fin_cases i <;> rfl
        rwa [hu a, hu b, oxGenFCfg_perm_pub cfg 0, oxGenFCfg_perm_pub cfg 0, oxGenFCfg_perm_pub cfg
          0] at h1
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut
          hcut_lo hcut_hi hd1 hd2 (hmem_perm 1 hy)
        have hu : ∀ v, Function.update (fun i => y (oxIdxOf 1 i)) 1 v = fun i => (Function.update y
          4 v) (oxIdxOf 1 i) := fun _ => funext fun i => by fin_cases i <;> rfl
        rwa [hu a, hu b, oxGenFCfg_perm_pub cfg 1, oxGenFCfg_perm_pub cfg 1, oxGenFCfg_perm_pub cfg
          1] at h1
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut
          hcut_lo hcut_hi hd1 hd2 (hmem_perm 2 hy)
        have hu : ∀ v, Function.update (fun i => y (oxIdxOf 2 i)) 1 v = fun i => (Function.update y
          5 v) (oxIdxOf 2 i) := fun _ => funext fun i => by fin_cases i <;> rfl
        rwa [hu a, hu b, oxGenFCfg_perm_pub cfg 2, oxGenFCfg_perm_pub cfg 2, oxGenFCfg_perm_pub cfg
          2] at h1
    have hmem_v : ∀ v, (v = a ∨ v = b) → root.mem (Function.update y w v) := fun v hv i => by
      by_cases hi : i = w
      · subst hi; simp only [Function.update_self]
        have : root.lo i = wLoQR ∧ root.hi i = wHiQR := by rcases hw with rfl | rfl | rfl | rfl <;>
          simp [hloW, hhiW]
        rw [this.1, this.2]; rcases hv with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · simp only [Function.update_of_ne hi]; exact hy i
    by_cases hle : oxGenFCfg cfg (Function.update y w a) ≤ oxGenFCfg cfg (Function.update y w b)
    · exact ⟨a, Or.inl rfl, hmem_v a (Or.inl rfl), min_eq_left hle ▸ hmin_w⟩
    · exact ⟨b, Or.inr rfl, hmem_v b (Or.inr rfl), min_eq_right (le_of_not_ge hle) ▸ hmin_w⟩
  obtain ⟨v1, hv1, hm1, hle1⟩ := hstep_w 1 (Or.inl rfl) x hx
  obtain ⟨v2, hv2, hm2, hle2⟩ := hstep_w 2 (Or.inr (Or.inl rfl)) _ hm1
  obtain ⟨v4, hv4, hm4, hle4⟩ := hstep_w 4 (Or.inr (Or.inr (Or.inl rfl))) _ hm2
  obtain ⟨v5, hv5, _, hle5⟩ := hstep_w 5 (Or.inr (Or.inr (Or.inr rfl))) _ hm4
  refine lt_of_lt_of_le ?_ (le_trans hle5 (le_trans hle4 (le_trans hle2 hle1)))
  rw [show Function.update (Function.update (Function.update (Function.update x 1 v1) 2 v2) 4 v4) 5
    v5 = vec6 (x 0) v1 v2 (x 3) v4 v5 by
    funext i; fin_cases i <;> simp [vec6, Function.update]]
  have hv_bool : ∀ v, (v = a ∨ v = b) → ∃ fl : Bool, v = if fl then a else b := fun v hv =>
    hv.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨b1, rfl⟩ := hv_bool v1 hv1
  obtain ⟨b2, rfl⟩ := hv_bool v2 hv2
  obtain ⟨b4, rfl⟩ := hv_bool v4 hv4
  obtain ⟨b5, rfl⟩ := hv_bool v5 hv5
  exact oxGenFCfg_wing_corner cfg (x 0) (x 3) b1 b2 b4 b5 hcorners

theorem ox_wing_collapse_7corners_gen (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    (hcorners : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 3) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 3) : ℝ) →
      0 < oxGenFCfg cfg (cornerVec6 k y1 y4)) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := fun x hx =>
  ox_wing_collapse_7corners_pt cfg root hrootB hmask1 hloW hhiW cut hcut_lo hcut_hi hd1 hd2 hx
    (fun k => hcorners k (x 0) (x 3) (hx 0).1 (hx 0).2 (hx 3).1 (hx 3).2)

theorem ox_wing_collapse_7corners_pt_d2 (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (hd2 : ∀ x, root.mem x → 0 < oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x)
    (hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k (x 0) (x 3))) :
    0 < oxGenFCfg cfg x :=
  ox_wing_collapse_7corners_pt cfg root hrootB hmask1 hloW hhiW
    (qrVal wLoQR : ℝ) le_rfl (by dsimp [wLoQR, wHiQR]; rw [qrVal_eq_div, qrVal_eq_div]; norm_num)
    (fun _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    (fun y hy _ => le_of_lt (hd2 y hy)) hx hcorners

theorem ox_wing_collapse_7corners (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (hd2 : ∀ x, root.mem x → 0 < oxD2WingTarget cfg x)
    (hcorners : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 3) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 3) : ℝ) →
      0 < oxGenFCfg cfg (cornerVec6 k y1 y4)) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x :=
  ox_wing_collapse_7corners_gen cfg root hrootB hmask1 hloW hhiW
    (qrVal wLoQR : ℝ) le_rfl (by dsimp [wLoQR, wHiQR]; rw [qrVal_eq_div, qrVal_eq_div]; norm_num)
    (fun _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    (fun x hx _ => le_of_lt (hd2 x hx)) hcorners

end Kepler.Nli.OxCompact.Masters
