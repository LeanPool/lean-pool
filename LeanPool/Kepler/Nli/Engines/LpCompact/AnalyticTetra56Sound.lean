/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.SoundBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticTetra56

/-!
# Analytic Tetra56Sound

Kepler.Nli.Engines.LpCompact.AnalyticTetra56Sound — Zero-`Taylor*` Soundness for `AnalyticTetra56`.

Imports ONLY `FlatCoreV2Sound`, `AnalyticTetra56`, and `Mathlib.Tactic.Ring`
(zero `Kepler.Text.*` or `Taylor*` imports; reusable directly by `PentHexDirect`, `QuadDirect`,
and Wave 2 `LpCompact`/`Tier1Diet`).

Proves `V2Sound.SActiveEncl` soundness for:
  - `mkTetraPre56` (`deltaX(x0..x5)`)
  - `mkEulerA2Jet56` (`2 * eulerA(y0..y5)`)
  - `mkD4Jet0`, `mkD4Jet1`, `mkD4Jet2` (`deltaX4` cyclic permutations)
  - `tetraMulAff0K`, `tetraMulAff1K`, `tetraMulAff2K` (exact equivalence with `sMulJetS56`)
  - `evalDihAnalytic56` and `evalTetraGeomAnalytic56K`.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact.AnalyticTetra56Sound

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6)
open Kepler.Nli.Engines.OxCompact.Partial2
  (coord partial1 partial2 differentiableAt_partial1 partial2_eq_fderiv_fderiv)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound


/-! ## 1. Pure-Mathlib Real Tetrahedron Polynomials -/

/-- Tetrahedral discriminant as a polynomial of the six squared edge lengths. -/
def tDeltaX (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  x0 * x3 * (-x0 + x1 + x2 - x3 + x4 + x5) +
  x1 * x4 * (x0 - x1 + x2 + x3 - x4 + x5) +
  x2 * x5 * (x0 + x1 - x2 + x3 + x4 - x5) -
  x1 * x2 * x3 - x0 * x2 * x4 - x0 * x1 * x5 - x3 * x4 * x5

/-- Discriminant partial derivative in the fourth squared-edge coordinate. -/
def tDeltaX4 (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  -x1 * x2 - x0 * x3 + x1 * x4 + x2 * x5 - x4 * x5 +
  x0 * (-x0 + x1 + x2 - x3 + x4 + x5)

/-- Doubled Euler denominator in the solid-angle formula evaluated on ordinary edge lengths. -/
def tTwoEulerAY (y0 y1 y2 y3 y4 y5 : ℝ) : ℝ :=
  2 * (y0 * y1 * y2) +
  (y0 * (y1 * y1 + y2 * y2 - y3 * y3) +
   y1 * (y0 * y0 + y2 * y2 - y4 * y4) +
   y2 * (y0 * y0 + y1 * y1 - y5 * y5))

/-- Tetrahedral discriminant evaluated at the squares of the ordinary edge lengths. -/
def tDeltaY (y : Fin 6 → ℝ) : ℝ :=
  tDeltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)

/-- Doubled Euler denominator in the jet coordinate representation. -/
def tEulerA2Y (y : Fin 6 → ℝ) : ℝ :=
  tTwoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)

/-- Discriminant derivative polynomial for the dihedral angle at coordinate zero. -/
def tD4At0Y (y : Fin 6 → ℝ) : ℝ :=
  tDeltaX4 (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)

/-- Discriminant derivative polynomial for the dihedral angle at coordinate one. -/
def tD4At1Y (y : Fin 6 → ℝ) : ℝ :=
  tDeltaX4 (y 1 * y 1) (y 2 * y 2) (y 0 * y 0) (y 4 * y 4) (y 5 * y 5) (y 3 * y 3)

/-- Discriminant derivative polynomial for the dihedral angle at coordinate two. -/
def tD4At2Y (y : Fin 6 → ℝ) : ℝ :=
  tDeltaX4 (y 2 * y 2) (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) (y 3 * y 3) (y 4 * y 4)

/-! ## 2. Basic `SI` Helpers & Partial-Derivative Utilities -/

theorem siMem_tetraTwo : siMem tetraSiTwo56 2 := AnalyticBase56.siTwo_mem

private theorem siQuadK_eq (I : SI) : siQuadK I = siDbl (siDbl I) := by
  change siDblK (siDblK I) = siDbl (siDbl I); simp only [siDblK_eq]

private abbrev siMem_quad := @AnalyticBase56.siMem_quad'
private abbrev siMem_dbl' := @AnalyticBase56.siMem_dbl'
private abbrev bool_casesOn_eq_ite := @AnalyticBase56.bool_casesOn_eq_ite
private abbrev option_casesOn_eq_match := @AnalyticBase56.option_casesOn_eq_match

private theorem contDiffAt_coord (k : Fin 6) (x : Fin 6 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x :=
  (AnalyticBase56.contDiffCoord6 k).contDiffAt

private theorem t_linCoord_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) (k : Fin 3) :
    let kf : Fin 6 := ⟨k.val, by omega⟩
    let sEff : SI := match k.val with
      | 0 => if box.a.a0 then siOne56 else .zero
      | 1 => if box.a.a1 then siOne56 else .zero
      | _ => if box.a.a2 then siOne56 else .zero
    let g : SVec6 := match k.val with
      | 0 => ⟨sEff, .zero, .zero, .zero, .zero, .zero⟩
      | 1 => ⟨.zero, sEff, .zero, .zero, .zero, .zero⟩
      | _ => ⟨.zero, .zero, sEff, .zero, .zero, .zero⟩
    SActiveEncl box b (fun x => x kf) (.lin (box.c.get kf) g) := by
  let kf : Fin 6 := ⟨k.val, by omega⟩
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      partial1 i (fun y : Fin 6 → ℝ => y kf) x = if i = kf then 1 else 0 := by
    intro i x
    have hfd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf).hasFDerivAt (x :=
      x)
    unfold partial1
    have heq : (fun y : Fin 6 → ℝ => y kf) = ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6
      => ℝ) kf) := rfl
    rw [heq, hfd.fderiv]; simp [coord, Pi.single_apply, eq_comm]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ), partial2 j i (fun y : Fin 6 → ℝ => y kf) x = 0 := by
    intro j i x; unfold partial2
    rw [show (fun y => partial1 i (fun z : Fin 6 → ℝ => z kf) y) = fun _ => if i = kf then 1 else 0
      from funext (hp1 i)]
    simp
  refine {
    diff2 := fun x _ => contDiffAt_coord kf x
    v_mem := hb.c_mem kf
    g_mem := fun i hi => by
      rw [hp1 i]
      fin_cases k <;> fin_cases i <;>
        (simp only [kf, SJet56.getG, SVec6.get, SBoxA.get] at hi ⊢;
         first | (simp only [hi, ↓reduceIte]; exact siMem_one) | simp [siMem])
    e_mem := fun i j _ _ ξ _ => by rw [hp2 j i ξ]; simp [SJet56.getE, siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

private theorem siMem_boxCoord {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (i : Fin 6) {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (if box.a.get i then siInflate (box.c.get i) (box.w.get i) else box.c.get i) (x i) := by
  cases hi : box.a.get i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := sBoxOk_inactive_delta_zero hb hx hi
    have heq : x i = boxMidV2 b i := by linarith
    rw [heq]; exact hb.c_mem i
  · simp only [↓reduceIte]
    exact siMem_inflate (hb.c_mem i) (sBoxOk_delta_bound hb hx i)

private theorem siMem_boxSq {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (i : Fin 6) {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    let yi := if box.a.get i then siInflate (box.c.get i) (box.w.get i) else box.c.get i
    let xi := if box.a.get i then siMul56 yi yi else siMul56 (box.c.get i) (box.c.get i)
    siMem xi (x i * x i) := by
  dsimp only
  cases hi : box.a.get i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 := sBoxOk_inactive_delta_zero hb hx hi
    have heq : x i = boxMidV2 b i := by linarith
    rw [heq]; exact siMem_mul56 (hb.c_mem i) (hb.c_mem i)
  · simp only [↓reduceIte]
    have hy := siMem_inflate (hb.c_mem i) (sBoxOk_delta_bound hb hx i)
    exact siMem_mul56 hy hy

private theorem partial1_eq_of_upd {i : Fin 6} {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (Function.update x i t)) d (x i)) :
    partial1 i f x = d := by
  have hupd_eq : (fun t : ℝ => Function.update x i t) = fun t : ℝ => x + (t - x i) • coord i := by
    funext t k
    by_cases h : k = i
    · subst h; simp [coord]
    · simp [coord, h]
  have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (coord i) (x i) := by
    rw [hupd_eq]
    simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (coord i)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update x i t)) (fderiv ℝ f x (coord i)) (x i) :=
    hfx.comp_hasDerivAt (x i) hupd
  exact hcomp.unique hd

private theorem partial2_comm {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 6) :
    partial2 j i f x = partial2 i j f x := by
  rw [partial2_eq_fderiv_fderiv hf j i, partial2_eq_fderiv_fderiv hf i j]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (coord j) (coord i)

private theorem hasDerivAt_poly4 (a0 a1 a2 a3 a4 t : ℝ) :
    HasDerivAt (fun s => a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4)
      (a1 + 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3) t := by
  have h0 : HasDerivAt (fun _ : ℝ => a0) 0 t := hasDerivAt_const t a0
  have h1 : HasDerivAt (fun s : ℝ => a1 * s) a1 t := by simpa using (hasDerivAt_id t).const_mul a1
  have h2 : HasDerivAt (fun s : ℝ => a2 * s ^ 2) (2 * a2 * t) t := by
    have := (hasDerivAt_pow 2 t).const_mul a2; convert this using 1; ring
  have h3 : HasDerivAt (fun s : ℝ => a3 * s ^ 3) (3 * a3 * t ^ 2) t := by
    have := (hasDerivAt_pow 3 t).const_mul a3; convert this using 1; ring
  have h4 : HasDerivAt (fun s : ℝ => a4 * s ^ 4) (4 * a4 * t ^ 3) t := by
    have := (hasDerivAt_pow 4 t).const_mul a4; convert this using 1; ring
  convert (((h0.add h1).add h2).add h3).add h4 using 1; ring

private theorem partial1_of_poly4 {i : Fin 6} {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    {a0 a1 a2 a3 a4 d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (heq : ∀ t, f (Function.update x i t) = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4)
    (hd : a1 + 2 * a2 * x i + 3 * a3 * x i ^ 2 + 4 * a4 * x i ^ 3 = d) :
    partial1 i f x = d := by
  refine partial1_eq_of_upd hf ?_
  rw [show (fun t => f (Function.update x i t)) = fun t => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 +
    a4 * t ^ 4 from funext heq]
  rw [← hd]; exact hasDerivAt_poly4 a0 a1 a2 a3 a4 (x i)

private theorem p2_poly {f : (Fin 6 → ℝ) → ℝ} {i j : Fin 6} {ξ : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f ξ)
    {a0 a1 a2 a3 d : ℝ}
    (heq : ∀ t, partial1 i f (Function.update ξ j t) = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3)
    (hd : a1 + 2 * a2 * ξ j + 3 * a3 * ξ j ^ 2 = d) :
    partial2 j i f ξ = d := by
  unfold partial2
  refine partial1_eq_of_upd (differentiableAt_partial1 hf i) ?_
  rw [show (fun t => partial1 i f (Function.update ξ j t)) = fun t => a0 + a1 * t + a2 * t ^ 2 + a3
    * t ^ 3 + 0 * t ^ 4 from by funext t; rw [heq t]; ring]
  rw [show d = a1 + 2 * a2 * ξ j + 3 * a3 * ξ j ^ 2 + 4 * 0 * ξ j ^ 3 by linarith]
  exact hasDerivAt_poly4 a0 a1 a2 a3 0 (ξ j)

private theorem p2_poly4 {f : (Fin 6 → ℝ) → ℝ} {i j : Fin 6} {ξ : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f ξ)
    {a0 a1 a2 a3 a4 d : ℝ}
    (heq : ∀ t, partial1 i f (Function.update ξ j t) = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 *
      t ^ 4)
    (hd : a1 + 2 * a2 * ξ j + 3 * a3 * ξ j ^ 2 + 4 * a4 * ξ j ^ 3 = d) :
    partial2 j i f ξ = d := by
  unfold partial2
  refine partial1_eq_of_upd (differentiableAt_partial1 hf i) ?_
  rw [show (fun t => partial1 i f (Function.update ξ j t)) = fun t => a0 + a1 * t + a2 * t ^ 2 + a3
    * t ^ 3 + a4 * t ^ 4 from funext heq]
  rw [← hd]; exact hasDerivAt_poly4 a0 a1 a2 a3 a4 (ξ j)

private theorem p2_zero {f : (Fin 6 → ℝ) → ℝ} {i j : Fin 6} {ξ : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f ξ)
    (heq : ∀ t, partial1 i f (Function.update ξ j t) = partial1 i f ξ) :
    partial2 j i f ξ = 0 :=
  p2_poly hf (a0 := partial1 i f ξ) (a1 := 0) (a2 := 0) (a3 := 0) (by intro t; rw [heq t]; ring) (by
    ring)

/-! ## 3. Exact `ContDiffAt` & First Partials of `tDeltaY`, `tEulerA2Y`, `tD4_{0,1,2}Y` -/

private theorem contDiffAt_tDeltaY (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 tDeltaY x := by
  unfold tDeltaY tDeltaX
  have h := fun k : Fin 6 => contDiffAt_coord k x
  fun_prop

private theorem contDiffAt_tEulerA2Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 tEulerA2Y x := by
  unfold tEulerA2Y tTwoEulerAY
  have h := fun k : Fin 6 => contDiffAt_coord k x
  fun_prop

private theorem contDiffAt_tD4_0Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 tD4At0Y x := by
  unfold tD4At0Y tDeltaX4
  have h := fun k : Fin 6 => contDiffAt_coord k x
  fun_prop

private theorem contDiffAt_tD4_1Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 tD4At1Y x := by
  unfold tD4At1Y tDeltaX4
  have h := fun k : Fin 6 => contDiffAt_coord k x
  fun_prop

private theorem contDiffAt_tD4_2Y (x : Fin 6 → ℝ) : ContDiffAt ℝ 2 tD4At2Y x := by
  unfold tD4At2Y tDeltaX4
  have h := fun k : Fin 6 => contDiffAt_coord k x
  fun_prop

private theorem delta_p1_0 (x : Fin 6 → ℝ) :
    partial1 0 tDeltaY x = 2 * (x 0 * (x 3 * x 3 * (x 1 * x 1 + x 2 * x 2 - x 0 * x 0 - x 3 * x 3 +
      (x 4 * x 4 + x 5 * x 5) - x 0 * x 0) + (x 1 * x 1 - x 2 * x 2) * (x 4 * x 4 - x 5 * x 5))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 1 * x 1 * (x 4 * x 4) * (-(x 1 * x 1) + x 2 * x 2 + x 3 * x 3 - x 4 * x 4 + x 5 * x 5)
      +
           x 2 * x 2 * (x 5 * x 5) * (x 1 * x 1 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4 - x 5 * x 5) -
           x 1 * x 1 * (x 2 * x 2) * (x 3 * x 3) - x 3 * x 3 * (x 4 * x 4) * (x 5 * x 5))
    (a1 := 0)
    (a2 := x 3 * x 3 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 4 * x 4 + x 5 * x 5) +
           x 1 * x 1 * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) - x 2 * x 2 * (x 4 * x 4) - x 1 * x 1 *
             (x 5 * x 5))
    (a3 := 0) (a4 := -(x 3 * x 3))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem delta_p1_1 (x : Fin 6 → ℝ) :
    partial1 1 tDeltaY x = 2 * (x 1 * (x 4 * x 4 * (x 0 * x 0 + x 2 * x 2 - x 1 * x 1 - x 4 * x 4 +
      (x 3 * x 3 + x 5 * x 5) - x 1 * x 1) + (x 2 * x 2 - x 0 * x 0) * (x 5 * x 5 - x 3 * x 3))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 0 * x 0 * (x 3 * x 3) * (-(x 0 * x 0) + x 2 * x 2 - x 3 * x 3 + x 4 * x 4 + x 5 * x 5)
      +
           x 2 * x 2 * (x 5 * x 5) * (x 0 * x 0 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4 - x 5 * x 5) -
           x 0 * x 0 * (x 2 * x 2) * (x 4 * x 4) - x 3 * x 3 * (x 4 * x 4) * (x 5 * x 5))
    (a1 := 0)
    (a2 := x 4 * x 4 * (x 0 * x 0 + x 2 * x 2 + x 3 * x 3 - x 4 * x 4 + x 5 * x 5) +
           x 0 * x 0 * (x 3 * x 3) + x 2 * x 2 * (x 5 * x 5) - x 2 * x 2 * (x 3 * x 3) - x 0 * x 0 *
             (x 5 * x 5))
    (a3 := 0) (a4 := -(x 4 * x 4))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem delta_p1_2 (x : Fin 6 → ℝ) :
    partial1 2 tDeltaY x = 2 * (x 2 * (x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 - x 5 * x 5 +
      (x 3 * x 3 + x 4 * x 4) - x 2 * x 2) + (x 0 * x 0 - x 1 * x 1) * (x 3 * x 3 - x 4 * x 4))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 0 * x 0 * (x 3 * x 3) * (-(x 0 * x 0) + x 1 * x 1 - x 3 * x 3 + x 4 * x 4 + x 5 * x 5)
      +
           x 1 * x 1 * (x 4 * x 4) * (x 0 * x 0 - x 1 * x 1 + x 3 * x 3 - x 4 * x 4 + x 5 * x 5) -
           x 0 * x 0 * (x 1 * x 1) * (x 5 * x 5) - x 3 * x 3 * (x 4 * x 4) * (x 5 * x 5))
    (a1 := 0)
    (a2 := x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 3 * x 3 + x 4 * x 4 - x 5 * x 5) +
           x 0 * x 0 * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) - x 1 * x 1 * (x 3 * x 3) - x 0 * x 0 *
             (x 4 * x 4))
    (a3 := 0) (a4 := -(x 5 * x 5))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem delta_p1_3 (x : Fin 6 → ℝ) :
    partial1 3 tDeltaY x = 2 * (x 3 * (x 0 * x 0 * (x 1 * x 1 + x 2 * x 2 - x 0 * x 0 - x 3 * x 3 +
      (x 4 * x 4 + x 5 * x 5) - x 3 * x 3) + (x 1 * x 1 - x 5 * x 5) * (x 4 * x 4 - x 2 * x 2))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 1 * x 1 * (x 4 * x 4) * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 - x 4 * x 4 + x 5 * x 5) +
           x 2 * x 2 * (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 4 * x 4 - x 5 * x 5) -
           x 0 * x 0 * (x 2 * x 2) * (x 4 * x 4) - x 0 * x 0 * (x 1 * x 1) * (x 5 * x 5))
    (a1 := 0)
    (a2 := x 0 * x 0 * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5) +
           x 1 * x 1 * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) - x 1 * x 1 * (x 2 * x 2) - x 4 * x 4 *
             (x 5 * x 5))
    (a3 := 0) (a4 := -(x 0 * x 0))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem delta_p1_4 (x : Fin 6 → ℝ) :
    partial1 4 tDeltaY x = 2 * (x 4 * (x 1 * x 1 * (x 0 * x 0 + x 2 * x 2 - x 1 * x 1 - x 4 * x 4 +
      (x 3 * x 3 + x 5 * x 5) - x 4 * x 4) + (x 2 * x 2 - x 3 * x 3) * (x 5 * x 5 - x 0 * x 0))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 0 * x 0 * (x 3 * x 3) * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 5 * x 5)
      +
           x 2 * x 2 * (x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 3 * x 3 - x 5 * x 5) -
           x 1 * x 1 * (x 2 * x 2) * (x 3 * x 3) - x 0 * x 0 * (x 1 * x 1) * (x 5 * x 5))
    (a1 := 0)
    (a2 := x 1 * x 1 * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 5 * x 5) +
           x 0 * x 0 * (x 3 * x 3) + x 2 * x 2 * (x 5 * x 5) - x 0 * x 0 * (x 2 * x 2) - x 3 * x 3 *
             (x 5 * x 5))
    (a3 := 0) (a4 := -(x 1 * x 1))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem delta_p1_5 (x : Fin 6 → ℝ) :
    partial1 5 tDeltaY x = 2 * (x 5 * (x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 - x 5 * x 5 +
      (x 3 * x 3 + x 4 * x 4) - x 5 * x 5) + (x 0 * x 0 - x 4 * x 4) * (x 3 * x 3 - x 1 * x 1))) :=
  partial1_of_poly4 ((contDiffAt_tDeltaY x).differentiableAt (by norm_num))
    (a0 := x 0 * x 0 * (x 3 * x 3) * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 4 * x 4)
      +
           x 1 * x 1 * (x 4 * x 4) * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 + x 3 * x 3 - x 4 * x 4) -
           x 1 * x 1 * (x 2 * x 2) * (x 3 * x 3) - x 0 * x 0 * (x 2 * x 2) * (x 4 * x 4))
    (a1 := 0)
    (a2 := x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4) +
           x 0 * x 0 * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) - x 0 * x 0 * (x 1 * x 1) - x 3 * x 3 *
             (x 4 * x 4))
    (a3 := 0) (a4 := -(x 2 * x 2))
    (fun t => by unfold tDeltaY tDeltaX; simp [Function.update]; ring) (by ring)

private theorem euler_p1_0 (x : Fin 6 → ℝ) : partial1 0 tEulerA2Y x = 2 * (x 1 * x 2) + (x 1 * x 1 +
  x 2 * x 2 - x 3 * x 3) + 2 * (x 0 * (x 1 + x 2)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := x 1 * (x 2 * x 2 - x 4 * x 4) + x 2 * (x 1 * x 1 - x 5 * x 5))
    (a1 := 2 * (x 1 * x 2) + (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) (a2 := x 1 + x 2) (a3 := 0) (a4 :=
      0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)
private theorem euler_p1_1 (x : Fin 6 → ℝ) : partial1 1 tEulerA2Y x = 2 * (x 0 * x 2) + (x 0 * x 0 +
  x 2 * x 2 - x 4 * x 4) + 2 * (x 1 * (x 0 + x 2)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := x 0 * (x 2 * x 2 - x 3 * x 3) + x 2 * (x 0 * x 0 - x 5 * x 5))
    (a1 := 2 * (x 0 * x 2) + (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) (a2 := x 0 + x 2) (a3 := 0) (a4 :=
      0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)
private theorem euler_p1_2 (x : Fin 6 → ℝ) : partial1 2 tEulerA2Y x = 2 * (x 0 * x 1) + (x 0 * x 0 +
  x 1 * x 1 - x 5 * x 5) + 2 * (x 2 * (x 0 + x 1)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := x 0 * (x 1 * x 1 - x 3 * x 3) + x 1 * (x 0 * x 0 - x 4 * x 4))
    (a1 := 2 * (x 0 * x 1) + (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) (a2 := x 0 + x 1) (a3 := 0) (a4 :=
      0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)
private theorem euler_p1_3 (x : Fin 6 → ℝ) : partial1 3 tEulerA2Y x = -(2 * (x 0 * x 3)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := 2 * (x 0 * x 1 * x 2) + x 0 * (x 1 * x 1 + x 2 * x 2) + x 1 * (x 0 * x 0 + x 2 * x 2 - x
      4 * x 4) + x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
    (a1 := 0) (a2 := -(x 0)) (a3 := 0) (a4 := 0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)
private theorem euler_p1_4 (x : Fin 6 → ℝ) : partial1 4 tEulerA2Y x = -(2 * (x 1 * x 4)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := 2 * (x 0 * x 1 * x 2) + x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) + x 1 * (x 0 * x 0 + x
      2 * x 2) + x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
    (a1 := 0) (a2 := -(x 1)) (a3 := 0) (a4 := 0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)
private theorem euler_p1_5 (x : Fin 6 → ℝ) : partial1 5 tEulerA2Y x = -(2 * (x 2 * x 5)) :=
  partial1_of_poly4 ((contDiffAt_tEulerA2Y x).differentiableAt (by norm_num))
    (a0 := 2 * (x 0 * x 1 * x 2) + x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) + x 1 * (x 0 * x 0 + x
      2 * x 2 - x 4 * x 4) + x 2 * (x 0 * x 0 + x 1 * x 1))
    (a1 := 0) (a2 := -(x 2)) (a3 := 0) (a4 := 0)
    (fun t => by unfold tEulerA2Y tTwoEulerAY; simp [Function.update]; ring) (by ring)

private theorem d4_0_p1_0 (x : Fin 6 → ℝ) : partial1 0 tD4At0Y x = 2 * (x 0 * (x 1 * x 1 + x 2 * x 2
  + (x 4 * x 4 + x 5 * x 5) - 2 * (x 0 * x 0) - 2 * (x 3 * x 3))) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 2 * x 2) + x 1 * x 1 * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) - x 4 * x
      4 * (x 5 * x 5))
    (a1 := 0) (a2 := x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5 - 2 * (x 3 * x 3)) (a3 := 0) (a4
      := -1)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_0_p1_1 (x : Fin 6 → ℝ) : partial1 1 tD4At0Y x = 2 * (x 1 * (x 0 * x 0 - x 2 * x 2
  + x 4 * x 4)) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 3 * x 3) + x 2 * x 2 * (x 5 * x 5) - x 4 * x 4 * (x 5 * x 5) + x 0 * x
      0 * (-(x 0 * x 0) + x 2 * x 2 - x 3 * x 3 + x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := x 0 * x 0 - x 2 * x 2 + x 4 * x 4) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_0_p1_2 (x : Fin 6 → ℝ) : partial1 2 tD4At0Y x = 2 * (x 2 * (x 0 * x 0 - x 1 * x 1
  + x 5 * x 5)) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) - x 4 * x 4 * (x 5 * x 5) + x 0 * x
      0 * (-(x 0 * x 0) + x 1 * x 1 - x 3 * x 3 + x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := x 0 * x 0 - x 1 * x 1 + x 5 * x 5) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_0_p1_3 (x : Fin 6 → ℝ) : partial1 3 tD4At0Y x = -(4 * (x 3 * (x 0 * x 0))) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 2 * x 2) + x 1 * x 1 * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) - x 4 * x
      4 * (x 5 * x 5) + x 0 * x 0 * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := -(2 * (x 0 * x 0))) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_0_p1_4 (x : Fin 6 → ℝ) : partial1 4 tD4At0Y x = 2 * (x 4 * (x 0 * x 0 + x 1 * x 1
  - x 5 * x 5)) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 2 * x 2) - x 0 * x 0 * (x 3 * x 3) + x 2 * x 2 * (x 5 * x 5) + x 0 * x
      0 * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 5 * x 5))
    (a1 := 0) (a2 := x 0 * x 0 + x 1 * x 1 - x 5 * x 5) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_0_p1_5 (x : Fin 6 → ℝ) : partial1 5 tD4At0Y x = 2 * (x 5 * (x 0 * x 0 + x 2 * x 2
  - x 4 * x 4)) :=
  partial1_of_poly4 ((contDiffAt_tD4_0Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 2 * x 2) - x 0 * x 0 * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) + x 0 * x
      0 * (-(x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - x 3 * x 3 + x 4 * x 4))
    (a1 := 0) (a2 := x 0 * x 0 + x 2 * x 2 - x 4 * x 4) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At0Y tDeltaX4; simp [Function.update]; ring) (by ring)

private theorem d4_1_p1_0 (x : Fin 6 → ℝ) : partial1 0 tD4At1Y x = 2 * (x 0 * (x 1 * x 1 - x 2 * x 2
  + x 3 * x 3)) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) - x 3 * x 3 * (x 5 * x 5) + x 1 * x
      1 * (-(x 1 * x 1) + x 2 * x 2 + x 3 * x 3 - x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := x 1 * x 1 - x 2 * x 2 + x 3 * x 3) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_1_p1_1 (x : Fin 6 → ℝ) : partial1 1 tD4At1Y x = 2 * (x 1 * (x 0 * x 0 + x 2 * x 2
  + (x 3 * x 3 + x 5 * x 5) - 2 * (x 1 * x 1) - 2 * (x 4 * x 4))) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 0 * x 0) + x 2 * x 2 * (x 5 * x 5) + x 0 * x 0 * (x 3 * x 3) - x 5 * x
      5 * (x 3 * x 3))
    (a1 := 0) (a2 := x 0 * x 0 + x 2 * x 2 + x 3 * x 3 + x 5 * x 5 - 2 * (x 4 * x 4)) (a3 := 0) (a4
      := -1)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_1_p1_2 (x : Fin 6 → ℝ) : partial1 2 tD4At1Y x = 2 * (x 2 * (x 1 * x 1 - x 0 * x 0
  + x 5 * x 5)) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 1 * x 1) * (x 4 * x 4) + x 0 * x 0 * (x 3 * x 3) - x 3 * x 3 * (x 5 * x 5) + x 1 * x
      1 * (x 0 * x 0 - x 1 * x 1 + x 3 * x 3 - x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := x 1 * x 1 - x 0 * x 0 + x 5 * x 5) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_1_p1_3 (x : Fin 6 → ℝ) : partial1 3 tD4At1Y x = 2 * (x 3 * (x 0 * x 0 + x 1 * x 1
  - x 5 * x 5)) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 0 * x 0) - x 1 * x 1 * (x 4 * x 4) + x 2 * x 2 * (x 5 * x 5) + x 1 * x
      1 * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 - x 4 * x 4 + x 5 * x 5))
    (a1 := 0) (a2 := x 0 * x 0 + x 1 * x 1 - x 5 * x 5) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_1_p1_4 (x : Fin 6 → ℝ) : partial1 4 tD4At1Y x = -(4 * (x 4 * (x 1 * x 1))) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 0 * x 0) + x 2 * x 2 * (x 5 * x 5) + x 0 * x 0 * (x 3 * x 3) - x 3 * x
      3 * (x 5 * x 5) + x 1 * x 1 * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 5 * x 5))
    (a1 := 0) (a2 := -(2 * (x 1 * x 1))) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_1_p1_5 (x : Fin 6 → ℝ) : partial1 5 tD4At1Y x = 2 * (x 5 * (x 1 * x 1 + x 2 * x 2
  - x 3 * x 3)) :=
  partial1_of_poly4 ((contDiffAt_tD4_1Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 0 * x 0) - x 1 * x 1 * (x 4 * x 4) + x 0 * x 0 * (x 3 * x 3) + x 1 * x
      1 * (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 + x 3 * x 3 - x 4 * x 4))
    (a1 := 0) (a2 := x 1 * x 1 + x 2 * x 2 - x 3 * x 3) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At1Y tDeltaX4; simp [Function.update]; ring) (by ring)

private theorem d4_2_p1_0 (x : Fin 6 → ℝ) : partial1 0 tD4At2Y x = 2 * (x 0 * (x 2 * x 2 - x 1 * x 1
  + x 3 * x 3)) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 5 * x 5) + x 1 * x 1 * (x 4 * x 4) - x 3 * x 3 * (x 4 * x 4) + x 2 * x
      2 * (x 1 * x 1 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4 - x 5 * x 5))
    (a1 := 0) (a2 := x 2 * x 2 - x 1 * x 1 + x 3 * x 3) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_2_p1_1 (x : Fin 6 → ℝ) : partial1 1 tD4At2Y x = 2 * (x 1 * (x 2 * x 2 - x 0 * x 0
  + x 4 * x 4)) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 2 * x 2) * (x 5 * x 5) + x 0 * x 0 * (x 3 * x 3) - x 3 * x 3 * (x 4 * x 4) + x 2 * x
      2 * (x 0 * x 0 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4 - x 5 * x 5))
    (a1 := 0) (a2 := x 2 * x 2 - x 0 * x 0 + x 4 * x 4) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_2_p1_2 (x : Fin 6 → ℝ) : partial1 2 tD4At2Y x = 2 * (x 2 * (x 0 * x 0 + x 1 * x 1
  + (x 3 * x 3 + x 4 * x 4) - 2 * (x 2 * x 2) - 2 * (x 5 * x 5))) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 1 * x 1) + x 0 * x 0 * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) - x 3 * x
      3 * (x 4 * x 4))
    (a1 := 0) (a2 := x 0 * x 0 + x 1 * x 1 + x 3 * x 3 + x 4 * x 4 - 2 * (x 5 * x 5)) (a3 := 0) (a4
      := -1)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_2_p1_3 (x : Fin 6 → ℝ) : partial1 3 tD4At2Y x = 2 * (x 3 * (x 0 * x 0 + x 2 * x 2
  - x 4 * x 4)) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 1 * x 1) - x 2 * x 2 * (x 5 * x 5) + x 1 * x 1 * (x 4 * x 4) + x 2 * x
      2 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 4 * x 4 - x 5 * x 5))
    (a1 := 0) (a2 := x 0 * x 0 + x 2 * x 2 - x 4 * x 4) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_2_p1_4 (x : Fin 6 → ℝ) : partial1 4 tD4At2Y x = 2 * (x 4 * (x 1 * x 1 + x 2 * x 2
  - x 3 * x 3)) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 1 * x 1) - x 2 * x 2 * (x 5 * x 5) + x 0 * x 0 * (x 3 * x 3) + x 2 * x
      2 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 3 * x 3 - x 5 * x 5))
    (a1 := 0) (a2 := x 1 * x 1 + x 2 * x 2 - x 3 * x 3) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)
private theorem d4_2_p1_5 (x : Fin 6 → ℝ) : partial1 5 tD4At2Y x = -(4 * (x 5 * (x 2 * x 2))) :=
  partial1_of_poly4 ((contDiffAt_tD4_2Y x).differentiableAt (by norm_num))
    (a0 := -(x 0 * x 0) * (x 1 * x 1) + x 0 * x 0 * (x 3 * x 3) + x 1 * x 1 * (x 4 * x 4) - x 3 * x
      3 * (x 4 * x 4) + x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 + x 3 * x 3 + x 4 * x 4))
    (a1 := 0) (a2 := -(2 * (x 2 * x 2))) (a3 := 0) (a4 := 0)
    (fun t => by unfold tD4At2Y tDeltaX4; simp [Function.update]; ring) (by ring)

/-! ## 4. `TetraPre56` Invariant & Analytic Jet Soundness Theorems -/

private theorem delta_diag_mem {dxb xi xo : ℝ} {dxb_s xi_s xo_s : SI}
    (hdx : siMem dxb_s dxb) (hxi : siMem xi_s xi) (hxo : siMem xo_s xo) :
    siMem (siSub (siDbl dxb_s) (siDbl (siDbl (siDbl (siMul56 xi_s xo_s)))))
      (2 * dxb - 2 * (4 * (xi * xo))) :=
  siMem_sub (siMem_dbl' hdx) (siMem_dbl' (siMem_quad (siMem_mul56 hxi hxo)))

private theorem delta_off_mem {yi yj h : ℝ} {yi_s yj_s h_s : SI}
    (hyi : siMem yi_s yi) (hyj : siMem yj_s yj) (hh : siMem h_s h) :
    siMem (siDbl (siDbl (siMul56 (siMul56 yi_s yj_s) h_s))) (4 * (yi * yj * h)) :=
  siMem_quad (siMem_mul56 (siMem_mul56 hyi hyj) hh)

private theorem q4_mem {yi yj : ℝ} {yi_s yj_s : SI}
    (hyi : siMem yi_s yi) (hyj : siMem yj_s yj) :
    siMem (siDbl (siDbl (siMul56 yi_s yj_s))) (4 * (yi * yj)) :=
  siMem_quad (siMem_mul56 hyi hyj)

private structure PreOk (box : SBox56) (b : CBox6) (p : TetraPre56) : Prop where
  c_mem : ∀ i : Fin 6, siMem (match i.val with
    | 0 => p.c0
    | 1 => p.c1
    | 2 => p.c2
    | 3 => p.c3
    | 4 => p.c4
    | _ => p.c5) (boxMidV2 b i)
  cx_mem : ∀ i : Fin 6, siMem (match i.val with
    | 0 => p.cx0
    | 1 => p.cx1
    | 2 => p.cx2
    | 3 => p.cx3
    | 4 => p.cx4
    | _ => p.cx5) (boxMidV2 b i * boxMidV2 b i)
  by_mem : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
    | 0 => p.by0
    | 1 => p.by1
    | 2 => p.by2
    | 3 => p.by3
    | 4 => p.by4
    | _ => p.by5) (ξ i)
  bx_mem : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with
    | 0 => p.bx0
    | 1 => p.bx1
    | 2 => p.bx2
    | 3 => p.bx3
    | 4 => p.bx4
    | _ => p.bx5) (ξ i * ξ i)
  a1c : siMem p.a1c (boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 3 *
    boxMidV2 b 3)
  a2c : siMem p.a2c (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 2 * boxMidV2 b 2 - boxMidV2 b 4 *
    boxMidV2 b 4)
  a3c : siMem p.a3c (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 - boxMidV2 b 5 *
    boxMidV2 b 5)
  dx3c : siMem p.dx3c (tD4At0Y (boxMidV2 b))
  dx4c : siMem p.dx4c (tD4At1Y (boxMidV2 b))
  dx5c : siMem p.dx5c (tD4At2Y (boxMidV2 b))
  u0b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.u0b (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 0 * ξ 0 - ξ 3 * ξ 3
    + (ξ 4 * ξ 4 + ξ 5 * ξ 5))
  u1b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.u1b (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 1 * ξ 1 - ξ 4 * ξ 4
    + (ξ 3 * ξ 3 + ξ 5 * ξ 5))
  u2b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.u2b (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 2 * ξ 2 - ξ 5 * ξ 5
    + (ξ 3 * ξ 3 + ξ 4 * ξ 4))
  a1b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.a1b (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3)
  a2b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.a2b (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4)
  a3b : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → siMem p.a3b (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5)

private theorem mkTetraPre56_ok {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    PreOk box b (mkTetraPre56 box) := by
  have hc := fun i : Fin 6 => hb.c_mem i
  have hcx := fun i : Fin 6 => siMem_mul56 (hc i) (hc i)
  have hby := fun (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) i => siMem_boxCoord hb i hξ
  have hbx := fun (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) i => siMem_boxSq hb i hξ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp only [mkTetraPre56]
    · simpa [SBoxC.get] using hc 0
    · simpa [SBoxC.get] using hc 1
    · simpa [SBoxC.get] using hc 2
    · simpa [SBoxC.get] using hc 3
    · simpa [SBoxC.get] using hc 4
    · simpa [SBoxC.get] using hc 5
  · intro i; fin_cases i <;> dsimp only [mkTetraPre56]
    · simpa [siMul56K_eq, SBoxC.get] using hcx 0
    · simpa [siMul56K_eq, SBoxC.get] using hcx 1
    · simpa [siMul56K_eq, SBoxC.get] using hcx 2
    · simpa [siMul56K_eq, SBoxC.get] using hcx 3
    · simpa [siMul56K_eq, SBoxC.get] using hcx 4
    · simpa [siMul56K_eq, SBoxC.get] using hcx 5
  · intro ξ hξ i; fin_cases i <;> (dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite,
    siInflateK_eq])
    · cases h : box.a.a0 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 0
    · cases h : box.a.a1 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 1
    · cases h : box.a.a2 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 2
    · cases h : box.a.a3 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 3
    · cases h : box.a.a4 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 4
    · cases h : box.a.a5 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hby ξ hξ 5
  · intro ξ hξ i; fin_cases i <;> (dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite,
    siInflateK_eq, siMul56K_eq])
    · cases h : box.a.a0 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 0
    · cases h : box.a.a1 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 1
    · cases h : box.a.a2 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 2
    · cases h : box.a.a3 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 3
    · cases h : box.a.a4 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 4
    · cases h : box.a.a5 <;> simpa [h, SBoxA.get, SBoxC.get, SBoxW.get] using hbx ξ hξ 5
  · dsimp only [mkTetraPre56]
    simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hcx 1) (hcx 2)) (hcx 3)
  · dsimp only [mkTetraPre56]
    simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hcx 0) (hcx 2)) (hcx 4)
  · dsimp only [mkTetraPre56]
    simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hcx 0) (hcx 1)) (hcx 5)
  · dsimp only [mkTetraPre56]; simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    have hu0 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 1) (hcx 2)) (hcx 0)) (hcx 3))
      (siMem_add (hcx 4) (hcx 5))
    have h := siMem_add (siMem_mul56 (hcx 0) (siMem_sub hu0 (hcx 3))) (siMem_mul56 (siMem_sub (hcx
      1) (hcx 5)) (siMem_sub (hcx 4) (hcx 2)))
    convert h using 1
    · simp only [SBoxC.get]
    · unfold tD4At0Y tDeltaX4; ring
  · dsimp only [mkTetraPre56]; simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    have hu1 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 0) (hcx 2)) (hcx 1)) (hcx 4))
      (siMem_add (hcx 3) (hcx 5))
    have h := siMem_add (siMem_mul56 (hcx 1) (siMem_sub hu1 (hcx 4))) (siMem_mul56 (siMem_sub (hcx
      2) (hcx 3)) (siMem_sub (hcx 5) (hcx 0)))
    convert h using 1
    · simp only [SBoxC.get]
    · unfold tD4At1Y tDeltaX4; ring
  · dsimp only [mkTetraPre56]; simp only [siSubK_eq, siAddK_eq, siMul56K_eq]
    have hu2 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 0) (hcx 1)) (hcx 2)) (hcx 5))
      (siMem_add (hcx 3) (hcx 4))
    have h := siMem_add (siMem_mul56 (hcx 2) (siMem_sub hu2 (hcx 5))) (siMem_mul56 (siMem_sub (hcx
      0) (hcx 4)) (siMem_sub (hcx 3) (hcx 1)))
    convert h using 1
    · simp only [SBoxC.get]
    · unfold tD4At2Y tDeltaX4; ring
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_add (siMem_sub (siMem_sub (siMem_add (hbx ξ hξ 1) (hbx ξ hξ 2)) (hbx ξ hξ 0)) (hbx ξ
      hξ 3)) (siMem_add (hbx ξ hξ 4) (hbx ξ hξ 5))
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_add (siMem_sub (siMem_sub (siMem_add (hbx ξ hξ 0) (hbx ξ hξ 2)) (hbx ξ hξ 1)) (hbx ξ
      hξ 4)) (siMem_add (hbx ξ hξ 3) (hbx ξ hξ 5))
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_add (siMem_sub (siMem_sub (siMem_add (hbx ξ hξ 0) (hbx ξ hξ 1)) (hbx ξ hξ 2)) (hbx ξ
      hξ 5)) (siMem_add (hbx ξ hξ 3) (hbx ξ hξ 4))
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hbx ξ hξ 1) (hbx ξ hξ 2)) (hbx ξ hξ 3)
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hbx ξ hξ 0) (hbx ξ hξ 2)) (hbx ξ hξ 4)
  · intro ξ hξ; dsimp only [mkTetraPre56]; simp only [bool_casesOn_eq_ite, siInflateK_eq, siSubK_eq,
    siAddK_eq, siMul56K_eq]
    exact siMem_sub (siMem_add (hbx ξ hξ 0) (hbx ξ hξ 1)) (hbx ξ hξ 5)

private def deltaHessian56 (a0 a1 a2 a3 a4 a5 : Bool)
    (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 : SI) : SHess6 :=
  let u0b := siAddK (siSubK (siSubK (siAddK x1 x2) x0) x3) (siAddK x4 x5)
  let u1b := siAddK (siSubK (siSubK (siAddK x0 x2) x1) x4) (siAddK x3 x5)
  let u2b := siAddK (siSubK (siSubK (siAddK x0 x1) x2) x5) (siAddK x3 x4)
  let mkD (dxb xi xo : SI) := siSubK (siDblK dxb) (siDblK (siQuadK (siMul56K xi xo)))
  let mkO (yi yj h : SI) := siQuadK (siMul56K (siMul56K yi yj) h)
  let r012 := SRow012.mk
    (if a0 then mkD (siAddK (siMul56K x3 (siSubK u0b x0)) (siMul56K (siSubK x1 x2) (siSubK x4
      x5))) x0 x3 else .zero)
    (if a1 && a0 then mkO y1 y0 (siSubK (siAddK x3 x4) x5) else .zero)
    (if a1 then mkD (siAddK (siMul56K x4 (siSubK u1b x1)) (siMul56K (siSubK x2 x0) (siSubK x5
      x3))) x1 x4 else .zero)
    (if a2 && a0 then mkO y2 y0 (siAddK (siSubK x3 x4) x5) else .zero)
    (if a2 && a1 then mkO y2 y1 (siAddK (siSubK x4 x3) x5) else .zero)
    (if a2 then mkD (siAddK (siMul56K x5 (siSubK u2b x2)) (siMul56K (siSubK x0 x1) (siSubK x3
      x4))) x2 x5 else .zero)
  let r3 := if a3 then some (SRow3.mk
    (if a0 then mkO y3 y0 (siSubK (siSubK u0b x0) x3) else .zero)
    (if a1 then mkO y3 y1 (siAddK (siSubK x0 x2) x4) else .zero)
    (if a2 then mkO y3 y2 (siAddK (siSubK x0 x1) x5) else .zero)
    (mkD (siAddK (siMul56K x0 (siSubK u0b x3)) (siMul56K (siSubK x1 x5) (siSubK x4 x2))) x3 x0))
      else none
  let r4 := if a4 then some (SRow4.mk
    (if a0 then mkO y4 y0 (siAddK (siSubK x1 x2) x3) else .zero)
    (if a1 then mkO y4 y1 (siSubK (siSubK u1b x1) x4) else .zero)
    (if a2 then mkO y4 y2 (siAddK (siSubK x1 x0) x5) else .zero)
    (if a3 then mkO y4 y3 (siSubK (siAddK x0 x1) x5) else .zero)
    (mkD (siAddK (siMul56K x1 (siSubK u1b x4)) (siMul56K (siSubK x2 x3) (siSubK x5 x0))) x4 x1))
      else none
  let r5 := if a5 then some (SRow5.mk
    (if a0 then mkO y5 y0 (siAddK (siSubK x2 x1) x3) else .zero)
    (if a1 then mkO y5 y1 (siAddK (siSubK x2 x0) x4) else .zero)
    (if a2 then mkO y5 y2 (siSubK (siSubK u2b x2) x5) else .zero)
    (if a3 then mkO y5 y3 (siSubK (siAddK x0 x2) x4) else .zero)
    (if a4 then mkO y5 y4 (siSubK (siAddK x1 x2) x3) else .zero)
    (mkD (siAddK (siMul56K x2 (siSubK u2b x5)) (siMul56K (siSubK x0 x4) (siSubK x3 x1))) x5 x2))
      else none
  SHess6.mk r012 r3 r4 r5

private theorem deltaHessian56_firstRows
    (a0 a1 a2 a3 a4 a5 : Bool)
    (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 : SI)
    (ξ : Fin 6 → ℝ)
    (hy0 : siMem y0 (ξ 0)) (hy1 : siMem y1 (ξ 1)) (hy2 : siMem y2 (ξ 2))
    (hx0 : siMem x0 (ξ 0 * ξ 0)) (hx1 : siMem x1 (ξ 1 * ξ 1)) (hx2 : siMem x2 (ξ 2 * ξ 2))
    (hx3 : siMem x3 (ξ 3 * ξ 3)) (hx4 : siMem x4 (ξ 4 * ξ 4)) (hx5 : siMem x5 (ξ 5 * ξ 5))
    (i j : Fin 6)
    (hi : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ i = true)
    (hj : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ j = true)
    (hle : j.val ≤ i.val) (hrow : i.val < 3) :
    siMem ((deltaHessian56 a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5).get i j)
      (partial2 j i tDeltaY ξ) := by
  have hd := contDiffAt_tDeltaY ξ
  have hu0 := siMem_add (siMem_sub (siMem_sub (siMem_add hx1 hx2) hx0) hx3) (siMem_add hx4 hx5)
  have hu1 := siMem_add (siMem_sub (siMem_sub (siMem_add hx0 hx2) hx1) hx4) (siMem_add hx3 hx5)
  have hu2 := siMem_add (siMem_sub (siMem_sub (siMem_add hx0 hx1) hx2) hx5) (siMem_add hx3 hx4)
  have mkO_eq : ∀ yi yj h, siQuadK (siMul56K (siMul56K yi yj) h) =
      siDbl (siDbl (siMul56 (siMul56 yi yj) h)) := fun _ _ _ => by
    simp only [siQuadK_eq, siMul56K_eq]
  have hsw : ∀ a b : Fin 6, partial2 b a tDeltaY ξ = partial2 a b tDeltaY ξ := fun a b =>
    partial2_comm hd a b
  have hoff : ∀ (a b : Fin 6) (c : ℝ),
      (∀ t, partial1 a tDeltaY (Function.update ξ b t) = partial1 a tDeltaY (Function.update ξ b 0)
        + 0 * t + (2 * ξ a * c) * t ^ 2 + 0 * t ^ 3) →
        partial2 b a tDeltaY ξ = 4 * (ξ b * ξ a * c) := fun a b c he => p2_poly hd he (by ring)
  unfold deltaHessian56
  dsimp only
  fin_cases i <;> fin_cases j <;> dsimp only at hle hrow <;> try omega
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi, ↓reduceIte, siSubK_eq,
    siAddK_eq, siMul56K_eq, siDblK_eq, siQuadK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 3 * ξ 3 *
      (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3 + ξ 4 * ξ 4 + ξ 5 * ξ 5) + (ξ 1 * ξ 1 - ξ 2 * ξ 2) * (ξ 4
      * ξ 4 - ξ 5 * ξ 5))) (a2 := 0) (a3 := -(4 * (ξ 3 * ξ 3))) (fun t => by
        rw [delta_p1_0]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx3 (siMem_sub hu0 hx0)) (siMem_mul56
      (siMem_sub hx1 hx2) (siMem_sub hx4 hx5))) hx0 hx3 using 2; ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, Bool.and_self,
    ↓reduceIte, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨1, by decide⟩ : Fin 6) = 1 from rfl,
      hsw 1 0, hoff 0 1 (ξ 3 * ξ 3 + ξ 4 * ξ 4 - ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_0, delta_p1_0]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy1 hy0 (siMem_sub (siMem_add hx3 hx4) hx5)
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi, siSubK_eq,
    siAddK_eq, siMul56K_eq, siQuadK_eq, siDblK_eq]
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 4 * ξ 4 *
      (ξ 0 * ξ 0 + ξ 2 * ξ 2 + ξ 3 * ξ 3 - ξ 4 * ξ 4 + ξ 5 * ξ 5) + (ξ 2 * ξ 2 - ξ 0 * ξ 0) * (ξ 5
      * ξ 5 - ξ 3 * ξ 3))) (a2 := 0) (a3 := -(4 * (ξ 4 * ξ 4))) (fun t => by
        rw [delta_p1_1]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx4 (siMem_sub hu1 hx1)) (siMem_mul56
      (siMem_sub hx2 hx0) (siMem_sub hx5 hx3))) hx1 hx4 using 2
    · simp only [ite_true]
    · ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨2, by decide⟩ : Fin 6) = 2 from rfl,
      hsw 2 0, hoff 0 2 (ξ 3 * ξ 3 - ξ 4 * ξ 4 + ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_0, delta_p1_0]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy2 hy0 (siMem_add (siMem_sub hx3 hx4) hx5)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (⟨2, by decide⟩ : Fin 6) = 2 from rfl,
      hsw 2 1, hoff 1 2 (ξ 4 * ξ 4 - ξ 3 * ξ 3 + ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_1, delta_p1_1]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy2 hy1 (siMem_add (siMem_sub hx4 hx3) hx5)
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi, ↓reduceIte, siSubK_eq,
    siAddK_eq, siMul56K_eq, siDblK_eq, siQuadK_eq]
    rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 5 * ξ 5 *
      (ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 3 * ξ 3 + ξ 4 * ξ 4 - ξ 5 * ξ 5) + (ξ 0 * ξ 0 - ξ 1 * ξ 1) * (ξ 3
      * ξ 3 - ξ 4 * ξ 4))) (a2 := 0) (a3 := -(4 * (ξ 5 * ξ 5))) (fun t => by
        rw [delta_p1_2]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx5 (siMem_sub hu2 hx2)) (siMem_mul56
      (siMem_sub hx0 hx1) (siMem_sub hx3 hx4))) hx2 hx5 using 2; ring

private theorem deltaHessian56_lastRows
    (a0 a1 a2 a3 a4 a5 : Bool)
    (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 : SI)
    (ξ : Fin 6 → ℝ)
    (hy0 : siMem y0 (ξ 0)) (hy1 : siMem y1 (ξ 1)) (hy2 : siMem y2 (ξ 2))
    (hy3 : siMem y3 (ξ 3)) (hy4 : siMem y4 (ξ 4)) (hy5 : siMem y5 (ξ 5))
    (hx0 : siMem x0 (ξ 0 * ξ 0)) (hx1 : siMem x1 (ξ 1 * ξ 1)) (hx2 : siMem x2 (ξ 2 * ξ 2))
    (hx3 : siMem x3 (ξ 3 * ξ 3)) (hx4 : siMem x4 (ξ 4 * ξ 4)) (hx5 : siMem x5 (ξ 5 * ξ 5))
    (i j : Fin 6)
    (hi : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ i = true)
    (hj : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ j = true)
    (hle : j.val ≤ i.val) (hrow : 3 ≤ i.val) :
    siMem ((deltaHessian56 a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5).get i j)
      (partial2 j i tDeltaY ξ) := by
  have hd := contDiffAt_tDeltaY ξ
  have hu0 := siMem_add (siMem_sub (siMem_sub (siMem_add hx1 hx2) hx0) hx3) (siMem_add hx4 hx5)
  have hu1 := siMem_add (siMem_sub (siMem_sub (siMem_add hx0 hx2) hx1) hx4) (siMem_add hx3 hx5)
  have hu2 := siMem_add (siMem_sub (siMem_sub (siMem_add hx0 hx1) hx2) hx5) (siMem_add hx3 hx4)
  have mkO_eq : ∀ yi yj h, siQuadK (siMul56K (siMul56K yi yj) h) =
      siDbl (siDbl (siMul56 (siMul56 yi yj) h)) := fun _ _ _ => by
    simp only [siQuadK_eq, siMul56K_eq]
  have hsw : ∀ a b : Fin 6, partial2 b a tDeltaY ξ = partial2 a b tDeltaY ξ := fun a b =>
    partial2_comm hd a b
  have hoff : ∀ (a b : Fin 6) (c : ℝ),
      (∀ t, partial1 a tDeltaY (Function.update ξ b t) = partial1 a tDeltaY (Function.update ξ b 0)
        + 0 * t + (2 * ξ a * c) * t ^ 2 + 0 * t ^ 3) →
        partial2 b a tDeltaY ξ = 4 * (ξ b * ξ a * c) := fun a b c he => p2_poly hd he (by ring)
  unfold deltaHessian56
  dsimp only
  fin_cases i <;> fin_cases j <;> dsimp only at hle hrow <;> try omega
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, ↓reduceIte,
    siSubK_eq, siAddK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨3, by decide⟩ : Fin 6) = 3 from rfl,
      hsw 3 0, p2_poly4 hd (a0 := partial1 0 tDeltaY (Function.update ξ 3 0)) (a1 := 0) (a2 := 2 *
      ξ 0 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - 2 * (ξ 0 * ξ 0) + ξ 4 * ξ 4 + ξ 5 * ξ 5)) (a3 := 0) (a4 :=
      -(2 * ξ 0)) (fun t => by
        rw [delta_p1_0, delta_p1_0]
        simp [Function.update]
        ring) rfl]
    convert delta_off_mem hy3 hy0 (siMem_sub (siMem_sub hu0 hx0) hx3) using 2
    · simp only [ite_true, Option.getD_some, siMul56K_eq, siQuadK_eq, hj]
    · ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (⟨3, by decide⟩ : Fin 6) = 3 from rfl,
      hsw 3 1, hoff 1 3 (ξ 0 * ξ 0 - ξ 2 * ξ 2 + ξ 4 * ξ 4) (fun t => by
        rw [delta_p1_1, delta_p1_1]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy3 hy1 (siMem_add (siMem_sub hx0 hx2) hx4)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, show (⟨3, by decide⟩ : Fin 6) = 3 from rfl,
      hsw 3 2, hoff 2 3 (ξ 0 * ξ 0 - ξ 1 * ξ 1 + ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_2, delta_p1_2]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy3 hy2 (siMem_add (siMem_sub hx0 hx1) hx5)
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi, ↓reduceIte,
    siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, siQuadK_eq]
    rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 0 * ξ 0 *
      (-(ξ 0 * ξ 0) + ξ 1 * ξ 1 + ξ 2 * ξ 2 + ξ 4 * ξ 4 + ξ 5 * ξ 5) + (ξ 1 * ξ 1 - ξ 5 * ξ 5) *
      (ξ 4 * ξ 4 - ξ 2 * ξ 2))) (a2 := 0) (a3 := -(4 * (ξ 0 * ξ 0))) (fun t => by
        rw [delta_p1_3]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx0 (siMem_sub hu0 hx3)) (siMem_mul56
      (siMem_sub hx1 hx5) (siMem_sub hx4 hx2))) hx3 hx0 using 2
    · simp only [Option.getD_some]
    · ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨4, by decide⟩ : Fin 6) = 4 from rfl,
      hsw 4 0, hoff 0 4 (ξ 1 * ξ 1 - ξ 2 * ξ 2 + ξ 3 * ξ 3) (fun t => by
        rw [delta_p1_0, delta_p1_0]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy4 hy0 (siMem_add (siMem_sub hx1 hx2) hx3)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (⟨4, by decide⟩ : Fin 6) = 4 from rfl,
      hsw 4 1, p2_poly4 hd (a0 := partial1 1 tDeltaY (Function.update ξ 4 0)) (a1 := 0) (a2 := 2 *
      ξ 1 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - 2 * (ξ 1 * ξ 1) + ξ 3 * ξ 3 + ξ 5 * ξ 5)) (a3 := 0) (a4 :=
      -(2 * ξ 1)) (fun t => by
        rw [delta_p1_1, delta_p1_1]
        simp [Function.update]
        ring) rfl]
    convert delta_off_mem hy4 hy1 (siMem_sub (siMem_sub hu1 hx1) hx4) using 2; ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, show (⟨4, by decide⟩ : Fin 6) = 4 from rfl,
      hsw 4 2, hoff 2 4 (ξ 1 * ξ 1 - ξ 0 * ξ 0 + ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_2, delta_p1_2]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy4 hy2 (siMem_add (siMem_sub hx1 hx0) hx5)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, show (⟨4, by decide⟩ : Fin 6) = 4 from rfl,
      hsw 4 3, hoff 3 4 (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5) (fun t => by
        rw [delta_p1_3, delta_p1_3]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy4 hy3 (siMem_sub (siMem_add hx0 hx1) hx5)
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi,
    siSubK_eq, siAddK_eq, siMul56K_eq, siQuadK_eq, siDblK_eq]
    rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 1 * ξ 1 *
      (ξ 0 * ξ 0 - ξ 1 * ξ 1 + ξ 2 * ξ 2 + ξ 3 * ξ 3 + ξ 5 * ξ 5) + (ξ 2 * ξ 2 - ξ 3 * ξ 3) * (ξ 5
      * ξ 5 - ξ 0 * ξ 0))) (a2 := 0) (a3 := -(4 * (ξ 1 * ξ 1))) (fun t => by
        rw [delta_p1_4]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx1 (siMem_sub hu1 hx4)) (siMem_mul56
      (siMem_sub hx2 hx3) (siMem_sub hx5 hx0))) hx4 hx1 using 2
    · simp only [ite_true, Option.getD_some]
    · ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, show (⟨5, by decide⟩ : Fin 6) = 5 from rfl,
      hsw 5 0, hoff 0 5 (ξ 2 * ξ 2 - ξ 1 * ξ 1 + ξ 3 * ξ 3) (fun t => by
        rw [delta_p1_0, delta_p1_0]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy5 hy0 (siMem_add (siMem_sub hx2 hx1) hx3)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, show (⟨5, by decide⟩ : Fin 6) = 5 from rfl,
      hsw 5 1, hoff 1 5 (ξ 2 * ξ 2 - ξ 0 * ξ 0 + ξ 4 * ξ 4) (fun t => by
        rw [delta_p1_1, delta_p1_1]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy5 hy1 (siMem_add (siMem_sub hx2 hx0) hx4)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj, ↓reduceIte,
    Option.getD_some, mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, show (⟨5, by decide⟩ : Fin 6) = 5 from rfl,
      hsw 5 2, p2_poly4 hd (a0 := partial1 2 tDeltaY (Function.update ξ 5 0)) (a1 := 0) (a2 := 2 *
      ξ 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - 2 * (ξ 2 * ξ 2) + ξ 3 * ξ 3 + ξ 4 * ξ 4)) (a3 := 0) (a4 :=
      -(2 * ξ 2)) (fun t => by
        rw [delta_p1_2, delta_p1_2]
        simp [Function.update]
        ring) rfl]
    convert delta_off_mem hy5 hy2 (siMem_sub (siMem_sub hu2 hx2) hx5) using 2; ring
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, show (⟨5, by decide⟩ : Fin 6) = 5 from rfl,
      hsw 5 3, hoff 3 5 (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4) (fun t => by
        rw [delta_p1_3, delta_p1_3]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy5 hy3 (siMem_sub (siMem_add hx0 hx2) hx4)
  · simp only [SBoxA.get] at hi hj; dsimp only [SHess6.get]; simp only [hi, hj,
    mkO_eq, siSubK_eq, siAddK_eq]
    rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, show (⟨5, by decide⟩ : Fin 6) = 5 from rfl,
      hsw 5 4, hoff 4 5 (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3) (fun t => by
        rw [delta_p1_4, delta_p1_4]
        simp [Function.update]
        ring)]
    exact delta_off_mem hy5 hy4 (siMem_sub (siMem_add hx1 hx2) hx3)
  · simp only [SBoxA.get] at hi; dsimp only [SHess6.get]; simp only [hi, ↓reduceIte,
    siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, siQuadK_eq]
    rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, p2_poly hd (a0 := 0) (a1 := 2 * (ξ 2 * ξ 2 *
      (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 2 * ξ 2 + ξ 3 * ξ 3 + ξ 4 * ξ 4) + (ξ 0 * ξ 0 - ξ 4 * ξ 4) * (ξ 3
      * ξ 3 - ξ 1 * ξ 1))) (a2 := 0) (a3 := -(4 * (ξ 2 * ξ 2))) (fun t => by
        rw [delta_p1_5]
        simp [Function.update]
        ring) rfl]
    convert delta_diag_mem (siMem_add (siMem_mul56 hx2 (siMem_sub hu2 hx5)) (siMem_mul56
      (siMem_sub hx0 hx4) (siMem_sub hx3 hx1))) hx5 hx2 using 2
    · simp only [Option.getD_some]
    · ring
private theorem mkTetraPre56_delta_e_core
    (a0 a1 a2 a3 a4 a5 : Bool)
    (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 : SI)
    (ξ : Fin 6 → ℝ)
    (hy0 : siMem y0 (ξ 0)) (hy1 : siMem y1 (ξ 1)) (hy2 : siMem y2 (ξ 2))
    (hy3 : siMem y3 (ξ 3)) (hy4 : siMem y4 (ξ 4)) (hy5 : siMem y5 (ξ 5))
    (hx0 : siMem x0 (ξ 0 * ξ 0)) (hx1 : siMem x1 (ξ 1 * ξ 1)) (hx2 : siMem x2 (ξ 2 * ξ 2))
    (hx3 : siMem x3 (ξ 3 * ξ 3)) (hx4 : siMem x4 (ξ 4 * ξ 4)) (hx5 : siMem x5 (ξ 5 * ξ 5))
    (i j : Fin 6)
    (hi : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ i = true)
    (hj : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ j = true) :
    let u0b := siAddK (siSubK (siSubK (siAddK x1 x2) x0) x3) (siAddK x4 x5)
    let u1b := siAddK (siSubK (siSubK (siAddK x0 x2) x1) x4) (siAddK x3 x5)
    let u2b := siAddK (siSubK (siSubK (siAddK x0 x1) x2) x5) (siAddK x3 x4)
    let mkD (dxb xi xo : SI) := siSubK (siDblK dxb) (siDblK (siQuadK (siMul56K xi xo)))
    let mkO (yi yj h : SI) := siQuadK (siMul56K (siMul56K yi yj) h)
    let r012 := SRow012.mk
      (if a0 then mkD (siAddK (siMul56K x3 (siSubK u0b x0)) (siMul56K (siSubK x1 x2) (siSubK x4
        x5))) x0 x3 else .zero)
      (if a1 && a0 then mkO y1 y0 (siSubK (siAddK x3 x4) x5) else .zero)
      (if a1 then mkD (siAddK (siMul56K x4 (siSubK u1b x1)) (siMul56K (siSubK x2 x0) (siSubK x5
        x3))) x1 x4 else .zero)
      (if a2 && a0 then mkO y2 y0 (siAddK (siSubK x3 x4) x5) else .zero)
      (if a2 && a1 then mkO y2 y1 (siAddK (siSubK x4 x3) x5) else .zero)
      (if a2 then mkD (siAddK (siMul56K x5 (siSubK u2b x2)) (siMul56K (siSubK x0 x1) (siSubK x3
        x4))) x2 x5 else .zero)
    let r3 := if a3 then some (SRow3.mk
      (if a0 then mkO y3 y0 (siSubK (siSubK u0b x0) x3) else .zero)
      (if a1 then mkO y3 y1 (siAddK (siSubK x0 x2) x4) else .zero)
      (if a2 then mkO y3 y2 (siAddK (siSubK x0 x1) x5) else .zero)
      (mkD (siAddK (siMul56K x0 (siSubK u0b x3)) (siMul56K (siSubK x1 x5) (siSubK x4 x2))) x3 x0))
        else none
    let r4 := if a4 then some (SRow4.mk
      (if a0 then mkO y4 y0 (siAddK (siSubK x1 x2) x3) else .zero)
      (if a1 then mkO y4 y1 (siSubK (siSubK u1b x1) x4) else .zero)
      (if a2 then mkO y4 y2 (siAddK (siSubK x1 x0) x5) else .zero)
      (if a3 then mkO y4 y3 (siSubK (siAddK x0 x1) x5) else .zero)
      (mkD (siAddK (siMul56K x1 (siSubK u1b x4)) (siMul56K (siSubK x2 x3) (siSubK x5 x0))) x4 x1))
        else none
    let r5 := if a5 then some (SRow5.mk
      (if a0 then mkO y5 y0 (siAddK (siSubK x2 x1) x3) else .zero)
      (if a1 then mkO y5 y1 (siAddK (siSubK x2 x0) x4) else .zero)
      (if a2 then mkO y5 y2 (siSubK (siSubK u2b x2) x5) else .zero)
      (if a3 then mkO y5 y3 (siSubK (siAddK x0 x2) x4) else .zero)
      (if a4 then mkO y5 y4 (siSubK (siAddK x1 x2) x3) else .zero)
      (mkD (siAddK (siMul56K x2 (siSubK u2b x5)) (siMul56K (siSubK x0 x4) (siSubK x3 x1))) x5 x2))
        else none
    siMem ((SHess6.mk r012 r3 r4 r5).get i j) (partial2 j i tDeltaY ξ) := by
  change siMem ((deltaHessian56 a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5).get i j)
    (partial2 j i tDeltaY ξ)
  have hLower (a b : Fin 6) (hba : b.val ≤ a.val)
      (ha : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ a = true)
      (hb : SBoxA.get ⟨a0, a1, a2, a3, a4, a5⟩ b = true) :
      siMem ((deltaHessian56 a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5).get a b)
        (partial2 b a tDeltaY ξ) := by
    by_cases hrow : a.val < 3
    · exact deltaHessian56_firstRows a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5
        x0 x1 x2 x3 x4 x5 ξ
        hy0 hy1 hy2 hx0 hx1 hx2 hx3 hx4 hx5 a b ha hb hba hrow
    · exact deltaHessian56_lastRows a0 a1 a2 a3 a4 a5 y0 y1 y2 y3 y4 y5
        x0 x1 x2 x3 x4 x5 ξ
        hy0 hy1 hy2 hy3 hy4 hy5 hx0 hx1 hx2 hx3 hx4 hx5 a b ha hb hba (Nat.le_of_not_gt hrow)
  by_cases hle : j.val ≤ i.val
  · exact hLower i j hle hi hj
  · have hget (H : SHess6) : H.get j i = H.get i j := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [← hget, partial2_comm (contDiffAt_tDeltaY ξ) i j]
    exact hLower j i (by omega) hj hi

private theorem mkTetraPre56_delta_e_mem {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    (i j : Fin 6) (hi : box.a.get i = true) (hj : box.a.get j = true)
    (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) :
    siMem ((mkTetraPre56 box).delta.getE i j) (partial2 j i tDeltaY ξ) := by
  have hpre := mkTetraPre56_ok hb
  have h := mkTetraPre56_delta_e_core box.a.a0 box.a.a1 box.a.a2 box.a.a3 box.a.a4 box.a.a5
    (mkTetraPre56 box).by0 (mkTetraPre56 box).by1 (mkTetraPre56 box).by2
    (mkTetraPre56 box).by3 (mkTetraPre56 box).by4 (mkTetraPre56 box).by5
    (mkTetraPre56 box).bx0 (mkTetraPre56 box).bx1 (mkTetraPre56 box).bx2
    (mkTetraPre56 box).bx3 (mkTetraPre56 box).bx4 (mkTetraPre56 box).bx5
    ξ (hpre.by_mem ξ hξ 0) (hpre.by_mem ξ hξ 1) (hpre.by_mem ξ hξ 2)
    (hpre.by_mem ξ hξ 3) (hpre.by_mem ξ hξ 4) (hpre.by_mem ξ hξ 5)
    (hpre.bx_mem ξ hξ 0) (hpre.bx_mem ξ hξ 1) (hpre.bx_mem ξ hξ 2)
    (hpre.bx_mem ξ hξ 3) (hpre.bx_mem ξ hξ 4) (hpre.bx_mem ξ hξ 5) i j hi hj
  simpa only [mkTetraPre56, SJet56.getE, bool_casesOn_eq_ite] using h

theorem mkTetraPre56_delta_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    SActiveEncl box b tDeltaY (mkTetraPre56 box).delta := by
  have hc := fun i : Fin 6 => hb.c_mem i
  have hcx := fun i : Fin 6 => siMem_mul56 (hc i) (hc i)
  refine {
    diff2 := fun x _ => contDiffAt_tDeltaY x
    v_mem := ?_, g_mem := ?_, e_mem := mkTetraPre56_delta_e_mem hb
    const_ok := fun _ h => by dsimp only [mkTetraPre56] at h; cases h
    lin_ok := fun _ _ h => by dsimp only [mkTetraPre56] at h; cases h
    hess_rows := fun _ _ _ h => by
      dsimp only [mkTetraPre56] at h; cases h
      exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · dsimp only [mkTetraPre56, SJet56.val]; simp only [siSubK_eq, siAddK_eq, siMul56K_eq, siQuadK_eq
    ]
    have ha1 := siMem_sub (siMem_add (hcx 1) (hcx 2)) (hcx 3)
    have ha2 := siMem_sub (siMem_add (hcx 0) (hcx 2)) (hcx 4)
    have ha3 := siMem_sub (siMem_add (hcx 0) (hcx 1)) (hcx 5)
    have h := siMem_sub
      (siMem_add (siMem_mul56 (siMem_quad (hcx 0)) (siMem_mul56 (hcx 1) (hcx 2))) (siMem_mul56
        (siMem_mul56 ha1 ha2) ha3))
      (siMem_add (siMem_add (siMem_mul56 (hcx 0) (siMem_mul56 ha1 ha1)) (siMem_mul56 (hcx 1)
        (siMem_mul56 ha2 ha2)))
        (siMem_mul56 (hcx 2) (siMem_mul56 ha3 ha3)))
    convert h using 1
    · simp only [SBoxC.get]
    · unfold tDeltaY tDeltaX; ring
  · intro i hi
    have hu0 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 1) (hcx 2)) (hcx 0)) (hcx 3))
      (siMem_add (hcx 4) (hcx 5))
    have hu1 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 0) (hcx 2)) (hcx 1)) (hcx 4))
      (siMem_add (hcx 3) (hcx 5))
    have hu2 := siMem_add (siMem_sub (siMem_sub (siMem_add (hcx 0) (hcx 1)) (hcx 2)) (hcx 5))
      (siMem_add (hcx 3) (hcx 4))
    fin_cases i
    · change box.a.a0 = true at hi; rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, delta_p1_0]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 0) (siMem_add (siMem_mul56 (hcx 3) (siMem_sub hu0 (hcx 0)))
        (siMem_mul56 (siMem_sub (hcx 1) (hcx 2)) (siMem_sub (hcx 4) (hcx 5)))))
    · change box.a.a1 = true at hi; rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, delta_p1_1]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 1) (siMem_add (siMem_mul56 (hcx 4) (siMem_sub hu1 (hcx 1)))
        (siMem_mul56 (siMem_sub (hcx 2) (hcx 0)) (siMem_sub (hcx 5) (hcx 3)))))
    · change box.a.a2 = true at hi; rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, delta_p1_2]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 2) (siMem_add (siMem_mul56 (hcx 5) (siMem_sub hu2 (hcx 2)))
        (siMem_mul56 (siMem_sub (hcx 0) (hcx 1)) (siMem_sub (hcx 3) (hcx 4)))))
    · change box.a.a3 = true at hi; rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, delta_p1_3]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 3) (siMem_add (siMem_mul56 (hcx 0) (siMem_sub hu0 (hcx 3)))
        (siMem_mul56 (siMem_sub (hcx 1) (hcx 5)) (siMem_sub (hcx 4) (hcx 2)))))
    · change box.a.a4 = true at hi; rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, delta_p1_4]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 4) (siMem_add (siMem_mul56 (hcx 1) (siMem_sub hu1 (hcx 4)))
        (siMem_mul56 (siMem_sub (hcx 2) (hcx 3)) (siMem_sub (hcx 5) (hcx 0)))))
    · change box.a.a5 = true at hi; rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, delta_p1_5]
      dsimp only [mkTetraPre56, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 5) (siMem_add (siMem_mul56 (hcx 2) (siMem_sub hu2 (hcx 5)))
        (siMem_mul56 (siMem_sub (hcx 0) (hcx 4)) (siMem_sub (hcx 3) (hcx 1)))))

theorem mkEulerA2Jet56_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    SActiveEncl box b tEulerA2Y (mkEulerA2Jet56 box.a (mkTetraPre56 box)) := by
  have hp := mkTetraPre56_ok hb
  have hc := fun i : Fin 6 => hp.c_mem i
  refine {
    diff2 := fun x _ => contDiffAt_tEulerA2Y x
    v_mem := ?_, g_mem := ?_, e_mem := ?_
    const_ok := fun _ h => by dsimp only [mkEulerA2Jet56] at h; cases h
    lin_ok := fun _ _ h => by dsimp only [mkEulerA2Jet56] at h; cases h
    hess_rows := fun _ _ _ h => by
      dsimp only [mkEulerA2Jet56] at h; cases h
      exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · dsimp only [mkEulerA2Jet56, SJet56.val]; simp only [siAddK_eq, siMul56K_eq, siDblK_eq]
    have h := siMem_add (siMem_dbl' (siMem_mul56 (siMem_mul56 (hc 0) (hc 1)) (hc 2)))
      (siMem_add (siMem_add (siMem_mul56 (hc 0) hp.a1c) (siMem_mul56 (hc 1) hp.a2c)) (siMem_mul56
        (hc 2) hp.a3c))
    convert h using 1; unfold tEulerA2Y tTwoEulerAY; ring
  · intro i hi
    fin_cases i
    · change box.a.a0 = true at hi; rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, euler_p1_0]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_add (siMem_add (siMem_dbl' (siMem_mul56 (hc 1) (hc 2))) hp.a1c) (siMem_dbl'
        (siMem_mul56 (hc 0) (siMem_add (hc 1) (hc 2))))
    · change box.a.a1 = true at hi; rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, euler_p1_1]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_add (siMem_add (siMem_dbl' (siMem_mul56 (hc 0) (hc 2))) hp.a2c) (siMem_dbl'
        (siMem_mul56 (hc 1) (siMem_add (hc 0) (hc 2))))
    · change box.a.a2 = true at hi; rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, euler_p1_2]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_add (siMem_add (siMem_dbl' (siMem_mul56 (hc 0) (hc 1))) hp.a3c) (siMem_dbl'
        (siMem_mul56 (hc 2) (siMem_add (hc 0) (hc 1))))
    · change box.a.a3 = true at hi; rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, euler_p1_3]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_neg (siMem_dbl' (siMem_mul56 (hc 0) (hc 3)))
    · change box.a.a4 = true at hi; rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, euler_p1_4]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_neg (siMem_dbl' (siMem_mul56 (hc 1) (hc 4)))
    · change box.a.a5 = true at hi; rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, euler_p1_5]
      dsimp only [mkEulerA2Jet56, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_neg (siMem_dbl' (siMem_mul56 (hc 2) (hc 5)))
  · intro i j hi hj ξ hξ
    have hd := contDiffAt_tEulerA2Y ξ
    have hy := fun k => hp.by_mem ξ hξ k
    have hs := siMem_dbl' (siMem_add (siMem_add (hy 0) (hy 1)) (hy 2))
    have hsw : ∀ a b : Fin 6, partial2 b a tEulerA2Y ξ = partial2 a b tEulerA2Y ξ := fun a b =>
      partial2_comm hd a b
    have p00 : partial2 0 0 tEulerA2Y ξ = 2 * (ξ 1 + ξ 2) := p2_poly hd (a0 := 2 * (ξ 1 * ξ 2) + (ξ
      1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3)) (a1 := 2 * (ξ 1 + ξ 2)) (a2 := 0) (a3 := 0) (fun t => by
        rw [euler_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p10 : partial2 1 0 tEulerA2Y ξ = 2 * (ξ 0 + ξ 1 + ξ 2) := p2_poly hd (a0 := ξ 2 * ξ 2 - ξ 3
      * ξ 3 + 2 * (ξ 0 * ξ 2)) (a1 := 2 * (ξ 2 + ξ 0)) (a2 := 1) (a3 := 0) (fun t => by
        rw [euler_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p11 : partial2 1 1 tEulerA2Y ξ = 2 * (ξ 0 + ξ 2) := p2_poly hd (a0 := 2 * (ξ 0 * ξ 2) + (ξ
      0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4)) (a1 := 2 * (ξ 0 + ξ 2)) (a2 := 0) (a3 := 0) (fun t => by
        rw [euler_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p20 : partial2 2 0 tEulerA2Y ξ = 2 * (ξ 0 + ξ 1 + ξ 2) := p2_poly hd (a0 := ξ 1 * ξ 1 - ξ 3
      * ξ 3 + 2 * (ξ 0 * ξ 1)) (a1 := 2 * (ξ 1 + ξ 0)) (a2 := 1) (a3 := 0) (fun t => by
        rw [euler_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p21 : partial2 2 1 tEulerA2Y ξ = 2 * (ξ 0 + ξ 1 + ξ 2) := p2_poly hd (a0 := ξ 0 * ξ 0 - ξ 4
      * ξ 4 + 2 * (ξ 1 * ξ 0)) (a1 := 2 * (ξ 0 + ξ 1)) (a2 := 1) (a3 := 0) (fun t => by
        rw [euler_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p22 : partial2 2 2 tEulerA2Y ξ = 2 * (ξ 0 + ξ 1) := p2_poly hd (a0 := 2 * (ξ 0 * ξ 1) + (ξ
      0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5)) (a1 := 2 * (ξ 0 + ξ 1)) (a2 := 0) (a3 := 0) (fun t => by
        rw [euler_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p30 : partial2 3 0 tEulerA2Y ξ = -(2 * ξ 3) := by
      rw [hsw 0 3]; exact p2_poly hd (a0 := 0) (a1 := -(2 * ξ 3)) (a2 := 0) (a3 := 0) (fun t => by
        rw [euler_p1_3]; simp [Function.update]; ring) (by ring)
    have p33 : partial2 3 3 tEulerA2Y ξ = -(2 * ξ 0) := p2_poly hd (a0 := 0) (a1 := -(2 * ξ 0)) (a2
      := 0) (a3 := 0) (fun t => by
        rw [euler_p1_3]
        simp [Function.update]
        ring) (by ring)
    have p41 : partial2 4 1 tEulerA2Y ξ = -(2 * ξ 4) := by
      rw [hsw 1 4]
      exact p2_poly hd (a0 := 0) (a1 := -(2 * ξ 4)) (a2 := 0) (a3 := 0)
        (fun t => by
          rw [euler_p1_4]
          simp [Function.update]
          ring) (by ring)
    have p44 : partial2 4 4 tEulerA2Y ξ = -(2 * ξ 1) := p2_poly hd (a0 := 0) (a1 := -(2 * ξ 1)) (a2
      := 0) (a3 := 0) (fun t => by
        rw [euler_p1_4]
        simp [Function.update]
        ring) (by ring)
    have p52 : partial2 5 2 tEulerA2Y ξ = -(2 * ξ 5) := by
      rw [hsw 2 5]
      exact p2_poly hd (a0 := 0) (a1 := -(2 * ξ 5)) (a2 := 0) (a3 := 0)
        (fun t => by
          rw [euler_p1_5]
          simp [Function.update]
          ring) (by ring)
    have p55 : partial2 5 5 tEulerA2Y ξ = -(2 * ξ 2) := p2_poly hd (a0 := 0) (a1 := -(2 * ξ 2)) (a2
      := 0) (a3 := 0) (fun t => by
        rw [euler_p1_5]
        simp [Function.update]
        ring) (by ring)
    have z31 : partial2 1 3 tEulerA2Y ξ = 0 :=
      p2_zero (i := 3) (j := 1) hd (fun t => by
        rw [euler_p1_3, euler_p1_3]
        simp [Function.update])
    have z32 : partial2 2 3 tEulerA2Y ξ = 0 :=
      p2_zero (i := 3) (j := 2) hd (fun t => by
        rw [euler_p1_3, euler_p1_3]
        simp [Function.update])
    have z40 : partial2 0 4 tEulerA2Y ξ = 0 :=
      p2_zero (i := 4) (j := 0) hd (fun t => by
        rw [euler_p1_4, euler_p1_4]
        simp [Function.update])
    have z42 : partial2 2 4 tEulerA2Y ξ = 0 :=
      p2_zero (i := 4) (j := 2) hd (fun t => by
        rw [euler_p1_4, euler_p1_4]
        simp [Function.update])
    have z43 : partial2 3 4 tEulerA2Y ξ = 0 :=
      p2_zero (i := 4) (j := 3) hd (fun t => by
        rw [euler_p1_4, euler_p1_4]
        simp [Function.update])
    have z50 : partial2 0 5 tEulerA2Y ξ = 0 :=
      p2_zero (i := 5) (j := 0) hd (fun t => by
        rw [euler_p1_5, euler_p1_5]
        simp [Function.update])
    have z51 : partial2 1 5 tEulerA2Y ξ = 0 :=
      p2_zero (i := 5) (j := 1) hd (fun t => by
        rw [euler_p1_5, euler_p1_5]
        simp [Function.update])
    have z53 : partial2 3 5 tEulerA2Y ξ = 0 :=
      p2_zero (i := 5) (j := 3) hd (fun t => by
        rw [euler_p1_5, euler_p1_5]
        simp [Function.update])
    have z54 : partial2 4 5 tEulerA2Y ξ = 0 :=
      p2_zero (i := 5) (j := 4) hd (fun t => by
        rw [euler_p1_5, euler_p1_5]
        simp [Function.update])
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj; dsimp only [mkEulerA2Jet56, SJet56.getE, SHess6.get];
       simp only [bool_casesOn_eq_ite, hi, hj, Bool.and_self, Option.getD_some,
         siAddK_eq, siDblK_eq, siNegK_eq,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
    · rw [p00]; exact siMem_dbl' (siMem_add (hy 1) (hy 2))
    · rw [p10]; exact hs
    · rw [p20]; exact hs
    · rw [p30]; exact siMem_neg (siMem_dbl' (hy 3))
    · rw [hsw 0 4, z40]; exact siMem_zero
    · rw [hsw 0 5, z50]; exact siMem_zero
    · rw [hsw 1 0, p10]; exact hs
    · rw [p11]; exact siMem_dbl' (siMem_add (hy 0) (hy 2))
    · rw [p21]; exact hs
    · rw [hsw 1 3, z31]; exact siMem_zero
    · rw [p41]; exact siMem_neg (siMem_dbl' (hy 4))
    · rw [hsw 1 5, z51]; exact siMem_zero
    · rw [hsw 2 0, p20]; exact hs
    · rw [hsw 2 1, p21]; exact hs
    · rw [p22]; exact siMem_dbl' (siMem_add (hy 0) (hy 1))
    · rw [hsw 2 3, z32]; exact siMem_zero
    · rw [hsw 2 4, z42]; exact siMem_zero
    · rw [p52]; exact siMem_neg (siMem_dbl' (hy 5))
    · rw [hsw 3 0, p30]; exact siMem_neg (siMem_dbl' (hy 3))
    · rw [z31]; exact siMem_zero
    · rw [z32]; exact siMem_zero
    · rw [p33]; exact siMem_neg (siMem_dbl' (hy 0))
    · rw [hsw 3 4, z43]; exact siMem_zero
    · rw [hsw 3 5, z53]; exact siMem_zero
    · rw [z40]; exact siMem_zero
    · rw [hsw 4 1, p41]; exact siMem_neg (siMem_dbl' (hy 4))
    · rw [z42]; exact siMem_zero
    · rw [z43]; exact siMem_zero
    · rw [p44]; exact siMem_neg (siMem_dbl' (hy 1))
    · rw [hsw 4 5, z54]; exact siMem_zero
    · rw [z50]; exact siMem_zero
    · rw [z51]; exact siMem_zero
    · rw [hsw 5 2, p52]; exact siMem_neg (siMem_dbl' (hy 5))
    · rw [z53]; exact siMem_zero
    · rw [z54]; exact siMem_zero
    · rw [p55]; exact siMem_neg (siMem_dbl' (hy 2))

theorem mkD4Jet0_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    SActiveEncl box b tD4At0Y (mkD4Jet0 box.a (mkTetraPre56 box)) := by
  have hp := mkTetraPre56_ok hb
  have hc := fun i : Fin 6 => hp.c_mem i
  have hcx := fun i : Fin 6 => hp.cx_mem i
  refine {
    diff2 := fun x _ => contDiffAt_tD4_0Y x
    v_mem := hp.dx3c, g_mem := ?_, e_mem := ?_
    const_ok := fun _ h => by dsimp only [mkD4Jet0] at h; cases h
    lin_ok := fun _ _ h => by dsimp only [mkD4Jet0] at h; cases h
    hess_rows := fun _ _ _ h => by
      dsimp only [mkD4Jet0] at h; cases h
      exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · intro i hi; fin_cases i
    · change box.a.a0 = true at hi; rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, d4_0_p1_0]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      convert siMem_dbl' (siMem_mul56 (hc 0) (siMem_sub (siMem_sub (siMem_add (siMem_add (hcx 1)
        (hcx 2)) (siMem_add (hcx 4) (hcx 5))) (siMem_dbl' (hcx 0))) (siMem_dbl' (hcx 3)))) using 1
    · change box.a.a1 = true at hi; rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, d4_0_p1_1]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 1) (siMem_add (siMem_sub (hcx 0) (hcx 2)) (hcx 4)))
    · change box.a.a2 = true at hi; rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, d4_0_p1_2]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 2) (siMem_add (siMem_sub (hcx 0) (hcx 1)) (hcx 5)))
    · change box.a.a3 = true at hi; rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, d4_0_p1_3]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siQuadK_eq]
      exact siMem_neg (siMem_quad (siMem_mul56 (hc 3) (hcx 0)))
    · change box.a.a4 = true at hi; rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, d4_0_p1_4]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 4) hp.a3c)
    · change box.a.a5 = true at hi; rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, d4_0_p1_5]
      dsimp only [mkD4Jet0, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 5) hp.a2c)
  · intro i j hi hj ξ hξ
    have hd := contDiffAt_tD4_0Y ξ
    have hy := fun k => hp.by_mem ξ hξ k; have hx := fun k => hp.bx_mem ξ hξ k
    dsimp only [mkTetraPre56] at hy hx
    have hsw : ∀ a b : Fin 6, partial2 b a tD4At0Y ξ = partial2 a b tD4At0Y ξ := fun a b =>
      partial2_comm hd a b
    have p00 : partial2 0 0 tD4At0Y ξ =
      2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 0 * ξ 0 - ξ 3 * ξ 3 + (ξ 4 * ξ
      4 + ξ 5 * ξ 5) - ξ 0 * ξ 0 - ξ 3 * ξ 3) - 4 * (2 * (ξ 0 * ξ 0)) :=
      p2_poly hd (a0 := 0) (a1 := 2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 + ξ 4 * ξ 4 + ξ 5 * ξ 5 - 2 * (ξ 3 * ξ
        3))) (a2 := 0) (a3 := -4) (fun t => by
          rw [d4_0_p1_0]
          simp [Function.update]
          ring) (by
        ring)
    have p10 : partial2 1 0 tD4At0Y ξ = 4 * (ξ 1 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At0Y
      (Function.update ξ 1 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_0, d4_0_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p11 : partial2 1 1 tD4At0Y ξ = 2 * (ξ 0 * ξ 0 - ξ 2 * ξ 2 + ξ 4 * ξ 4) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 - ξ 2 * ξ 2 + ξ 4 * ξ 4)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p20 : partial2 2 0 tD4At0Y ξ = 4 * (ξ 2 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At0Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_0, d4_0_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p21 : partial2 2 1 tD4At0Y ξ = -(4 * (ξ 2 * ξ 1)) := p2_poly hd (a0 := partial1 1 tD4At0Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := -(2 * ξ 1)) (a3 := 0) (fun t => by
        rw [d4_0_p1_1, d4_0_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p22 : partial2 2 2 tD4At0Y ξ = 2 * (ξ 0 * ξ 0 - ξ 1 * ξ 1 + ξ 5 * ξ 5) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 - ξ 1 * ξ 1 + ξ 5 * ξ 5)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p30 : partial2 3 0 tD4At0Y ξ = -(2 * (4 * (ξ 3 * ξ 0))) := p2_poly hd (a0 := partial1 0
      tD4At0Y (Function.update ξ 3 0)) (a1 := 0) (a2 := -(4 * ξ 0)) (a3 := 0) (fun t => by
        rw [d4_0_p1_0, d4_0_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p33 : partial2 3 3 tD4At0Y ξ = -(4 * (ξ 0 * ξ 0)) := p2_poly hd (a0 := 0) (a1 := -(4 * (ξ 0
      * ξ 0))) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_3]
        simp [Function.update]
        ring) (by
      ring)
    have p40 : partial2 4 0 tD4At0Y ξ = 4 * (ξ 4 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At0Y
      (Function.update ξ 4 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_0, d4_0_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p41 : partial2 4 1 tD4At0Y ξ = 4 * (ξ 4 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At0Y
      (Function.update ξ 4 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_0_p1_1, d4_0_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p44 : partial2 4 4 tD4At0Y ξ = 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_4]
        simp [Function.update]
        ring) (by ring)
    have p50 : partial2 5 0 tD4At0Y ξ = 4 * (ξ 5 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At0Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_0, d4_0_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p52 : partial2 5 2 tD4At0Y ξ = 4 * (ξ 5 * ξ 2) := p2_poly hd (a0 := partial1 2 tD4At0Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := 2 * ξ 2) (a3 := 0) (fun t => by
        rw [d4_0_p1_2, d4_0_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p54 : partial2 5 4 tD4At0Y ξ = -(4 * (ξ 5 * ξ 4)) := p2_poly hd (a0 := partial1 4 tD4At0Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := -(2 * ξ 4)) (a3 := 0) (fun t => by
        rw [d4_0_p1_4, d4_0_p1_4]
        simp [Function.update]
        ring) (by ring)
    have p55 : partial2 5 5 tD4At0Y ξ = 2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_0_p1_5]
        simp [Function.update]
        ring) (by ring)
    have z31 : partial2 1 3 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_3, d4_0_p1_3]; simp
      [Function.update])
    have z32 : partial2 2 3 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_3, d4_0_p1_3]; simp
      [Function.update])
    have z42 : partial2 2 4 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_4, d4_0_p1_4]; simp
      [Function.update])
    have z43 : partial2 3 4 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_4, d4_0_p1_4]; simp
      [Function.update])
    have z51 : partial2 1 5 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_5, d4_0_p1_5]; simp
      [Function.update])
    have z53 : partial2 3 5 tD4At0Y ξ = 0 := p2_zero hd (fun t => by rw [d4_0_p1_5, d4_0_p1_5]; simp
      [Function.update])
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj; dsimp only [mkD4Jet0, SJet56.getE, SHess6.get];
       simp only [bool_casesOn_eq_ite, hi, hj, Bool.and_self, Option.getD_some,
         siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, siNegK_eq, siQuadK_eq,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
    · rw [p00]
      exact siMem_sub (siMem_dbl' (siMem_sub (siMem_sub (hp.u0b ξ hξ) (hx 0)) (hx 3)))
        (siMem_quad (siMem_dbl' (hx 0)))
    · rw [p10]; exact q4_mem (hy 1) (hy 0)
    · rw [p20]; exact q4_mem (hy 2) (hy 0)
    · rw [p30]; exact siMem_neg (siMem_dbl' (q4_mem (hy 3) (hy 0)))
    · rw [p40]; exact q4_mem (hy 4) (hy 0)
    · rw [p50]; exact q4_mem (hy 5) (hy 0)
    · rw [hsw 1 0, p10]; exact q4_mem (hy 1) (hy 0)
    · rw [p11]; exact siMem_dbl' (siMem_add (siMem_sub (hx 0) (hx 2)) (hx 4))
    · rw [p21]; exact siMem_neg (q4_mem (hy 2) (hy 1))
    · rw [hsw 1 3, z31]; exact siMem_zero
    · rw [p41]; exact q4_mem (hy 4) (hy 1)
    · rw [hsw 1 5, z51]; exact siMem_zero
    · rw [hsw 2 0, p20]; exact q4_mem (hy 2) (hy 0)
    · rw [hsw 2 1, p21]; exact siMem_neg (q4_mem (hy 2) (hy 1))
    · rw [p22]; exact siMem_dbl' (siMem_add (siMem_sub (hx 0) (hx 1)) (hx 5))
    · rw [hsw 2 3, z32]; exact siMem_zero
    · rw [hsw 2 4, z42]; exact siMem_zero
    · rw [p52]; exact q4_mem (hy 5) (hy 2)
    · rw [hsw 3 0, p30]; exact siMem_neg (siMem_dbl' (q4_mem (hy 3) (hy 0)))
    · rw [z31]; exact siMem_zero
    · rw [z32]; exact siMem_zero
    · rw [p33]; exact siMem_neg (siMem_quad (hx 0))
    · rw [hsw 3 4, z43]; exact siMem_zero
    · rw [hsw 3 5, z53]; exact siMem_zero
    · rw [hsw 4 0, p40]; exact q4_mem (hy 4) (hy 0)
    · rw [hsw 4 1, p41]; exact q4_mem (hy 4) (hy 1)
    · rw [z42]; exact siMem_zero
    · rw [z43]; exact siMem_zero
    · rw [p44]; exact siMem_dbl' (hp.a3b ξ hξ)
    · rw [p54]; exact siMem_neg (q4_mem (hy 5) (hy 4))
    · rw [hsw 5 0, p50]; exact q4_mem (hy 5) (hy 0)
    · rw [z51]; exact siMem_zero
    · rw [hsw 5 2, p52]; exact q4_mem (hy 5) (hy 2)
    · rw [z53]; exact siMem_zero
    · rw [hsw 5 4, p54]; exact siMem_neg (q4_mem (hy 5) (hy 4))
    · rw [p55]; exact siMem_dbl' (hp.a2b ξ hξ)

theorem mkD4Jet1_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    SActiveEncl box b tD4At1Y (mkD4Jet1 box.a (mkTetraPre56 box)) := by
  have hp := mkTetraPre56_ok hb
  have hc := fun i : Fin 6 => hp.c_mem i
  have hcx := fun i : Fin 6 => hp.cx_mem i
  refine {
    diff2 := fun x _ => contDiffAt_tD4_1Y x
    v_mem := hp.dx4c, g_mem := ?_, e_mem := ?_
    const_ok := fun _ h => by dsimp only [mkD4Jet1] at h; cases h
    lin_ok := fun _ _ h => by dsimp only [mkD4Jet1] at h; cases h
    hess_rows := fun _ _ _ h => by
      dsimp only [mkD4Jet1] at h; cases h
      exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · intro i hi; fin_cases i
    · change box.a.a0 = true at hi; rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, d4_1_p1_0]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 0) (siMem_add (siMem_sub (hcx 1) (hcx 2)) (hcx 3)))
    · change box.a.a1 = true at hi; rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, d4_1_p1_1]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      convert siMem_dbl' (siMem_mul56 (hc 1) (siMem_sub (siMem_sub (siMem_add (siMem_add (hcx 0)
        (hcx 2)) (siMem_add (hcx 3) (hcx 5))) (siMem_dbl' (hcx 1))) (siMem_dbl' (hcx 4)))) using 1
    · change box.a.a2 = true at hi; rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, d4_1_p1_2]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 2) (siMem_add (siMem_sub (hcx 1) (hcx 0)) (hcx 5)))
    · change box.a.a3 = true at hi; rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, d4_1_p1_3]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 3) hp.a3c)
    · change box.a.a4 = true at hi; rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, d4_1_p1_4]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siQuadK_eq]
      exact siMem_neg (siMem_quad (siMem_mul56 (hc 4) (hcx 1)))
    · change box.a.a5 = true at hi; rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, d4_1_p1_5]
      dsimp only [mkD4Jet1, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 5) hp.a1c)
  · intro i j hi hj ξ hξ
    have hd := contDiffAt_tD4_1Y ξ
    have hy := fun k => hp.by_mem ξ hξ k; have hx := fun k => hp.bx_mem ξ hξ k
    dsimp only [mkTetraPre56] at hy hx
    have hsw : ∀ a b : Fin 6, partial2 b a tD4At1Y ξ = partial2 a b tD4At1Y ξ := fun a b =>
      partial2_comm hd a b
    have p00 : partial2 0 0 tD4At1Y ξ = 2 * (ξ 1 * ξ 1 - ξ 2 * ξ 2 + ξ 3 * ξ 3) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 1 * ξ 1 - ξ 2 * ξ 2 + ξ 3 * ξ 3)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p10 : partial2 1 0 tD4At1Y ξ = 4 * (ξ 1 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At1Y
      (Function.update ξ 1 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_0, d4_1_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p11 : partial2 1 1 tD4At1Y ξ =
      2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 1 * ξ 1 - ξ 4 * ξ 4 + (ξ 3 * ξ
      3 + ξ 5 * ξ 5) - ξ 1 * ξ 1 - ξ 4 * ξ 4) - 4 * (2 * (ξ 1 * ξ 1)) :=
      p2_poly hd (a0 := 0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 + ξ 3 * ξ 3 + ξ 5 * ξ 5 - 2 * (ξ 4 * ξ
        4))) (a2 := 0) (a3 := -4) (fun t => by
          rw [d4_1_p1_1]
          simp [Function.update]
          ring) (by
        ring)
    have p20 : partial2 2 0 tD4At1Y ξ = -(4 * (ξ 2 * ξ 0)) := p2_poly hd (a0 := partial1 0 tD4At1Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := -(2 * ξ 0)) (a3 := 0) (fun t => by
        rw [d4_1_p1_0, d4_1_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p21 : partial2 2 1 tD4At1Y ξ = 4 * (ξ 2 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At1Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_1_p1_1, d4_1_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p22 : partial2 2 2 tD4At1Y ξ = 2 * (ξ 1 * ξ 1 - ξ 0 * ξ 0 + ξ 5 * ξ 5) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 1 * ξ 1 - ξ 0 * ξ 0 + ξ 5 * ξ 5)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p30 : partial2 3 0 tD4At1Y ξ = 4 * (ξ 3 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At1Y
      (Function.update ξ 3 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_0, d4_1_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p31 : partial2 3 1 tD4At1Y ξ = 4 * (ξ 3 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At1Y
      (Function.update ξ 3 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_1_p1_1, d4_1_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p33 : partial2 3 3 tD4At1Y ξ = 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 5 * ξ 5)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_3]
        simp [Function.update]
        ring) (by ring)
    have p41 : partial2 4 1 tD4At1Y ξ = -(2 * (4 * (ξ 4 * ξ 1))) := p2_poly hd (a0 := partial1 1
      tD4At1Y (Function.update ξ 4 0)) (a1 := 0) (a2 := -(4 * ξ 1)) (a3 := 0) (fun t => by
        rw [d4_1_p1_1, d4_1_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p44 : partial2 4 4 tD4At1Y ξ = -(4 * (ξ 1 * ξ 1)) := p2_poly hd (a0 := 0) (a1 := -(4 * (ξ 1
      * ξ 1))) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_4]
        simp [Function.update]
        ring) (by
      ring)
    have p51 : partial2 5 1 tD4At1Y ξ = 4 * (ξ 5 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At1Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_1_p1_1, d4_1_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p52 : partial2 5 2 tD4At1Y ξ = 4 * (ξ 5 * ξ 2) := p2_poly hd (a0 := partial1 2 tD4At1Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := 2 * ξ 2) (a3 := 0) (fun t => by
        rw [d4_1_p1_2, d4_1_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p53 : partial2 5 3 tD4At1Y ξ = -(4 * (ξ 5 * ξ 3)) := p2_poly hd (a0 := partial1 3 tD4At1Y
      (Function.update ξ 5 0)) (a1 := 0) (a2 := -(2 * ξ 3)) (a3 := 0) (fun t => by
        rw [d4_1_p1_3, d4_1_p1_3]
        simp [Function.update]
        ring) (by ring)
    have p55 : partial2 5 5 tD4At1Y ξ = 2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_1_p1_5]
        simp [Function.update]
        ring) (by ring)
    have z32 : partial2 2 3 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_3, d4_1_p1_3]; simp
      [Function.update])
    have z40 : partial2 0 4 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_4, d4_1_p1_4]; simp
      [Function.update])
    have z42 : partial2 2 4 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_4, d4_1_p1_4]; simp
      [Function.update])
    have z43 : partial2 3 4 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_4, d4_1_p1_4]; simp
      [Function.update])
    have z50 : partial2 0 5 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_5, d4_1_p1_5]; simp
      [Function.update])
    have z54 : partial2 4 5 tD4At1Y ξ = 0 := p2_zero hd (fun t => by rw [d4_1_p1_5, d4_1_p1_5]; simp
      [Function.update])
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj; dsimp only [mkD4Jet1, SJet56.getE, SHess6.get];
       simp only [bool_casesOn_eq_ite, hi, hj, Bool.and_self, Option.getD_some,
         siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, siNegK_eq, siQuadK_eq,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
    · rw [p00]; exact siMem_dbl' (siMem_add (siMem_sub (hx 1) (hx 2)) (hx 3))
    · rw [p10]; exact q4_mem (hy 1) (hy 0)
    · rw [p20]; exact siMem_neg (q4_mem (hy 2) (hy 0))
    · rw [p30]; exact q4_mem (hy 3) (hy 0)
    · rw [hsw 0 4, z40]; exact siMem_zero
    · rw [hsw 0 5, z50]; exact siMem_zero
    · rw [hsw 1 0, p10]; exact q4_mem (hy 1) (hy 0)
    · rw [p11]
      exact siMem_sub (siMem_dbl' (siMem_sub (siMem_sub (hp.u1b ξ hξ) (hx 1)) (hx 4)))
        (siMem_quad (siMem_dbl' (hx 1)))
    · rw [p21]; exact q4_mem (hy 2) (hy 1)
    · rw [p31]; exact q4_mem (hy 3) (hy 1)
    · rw [p41]; exact siMem_neg (siMem_dbl' (q4_mem (hy 4) (hy 1)))
    · rw [p51]; exact q4_mem (hy 5) (hy 1)
    · rw [hsw 2 0, p20]; exact siMem_neg (q4_mem (hy 2) (hy 0))
    · rw [hsw 2 1, p21]; exact q4_mem (hy 2) (hy 1)
    · rw [p22]; exact siMem_dbl' (siMem_add (siMem_sub (hx 1) (hx 0)) (hx 5))
    · rw [hsw 2 3, z32]; exact siMem_zero
    · rw [hsw 2 4, z42]; exact siMem_zero
    · rw [p52]; exact q4_mem (hy 5) (hy 2)
    · rw [hsw 3 0, p30]; exact q4_mem (hy 3) (hy 0)
    · rw [hsw 3 1, p31]; exact q4_mem (hy 3) (hy 1)
    · rw [z32]; exact siMem_zero
    · rw [p33]; exact siMem_dbl' (hp.a3b ξ hξ)
    · rw [hsw 3 4, z43]; exact siMem_zero
    · rw [p53]; exact siMem_neg (q4_mem (hy 5) (hy 3))
    · rw [z40]; exact siMem_zero
    · rw [hsw 4 1, p41]; exact siMem_neg (siMem_dbl' (q4_mem (hy 4) (hy 1)))
    · rw [z42]; exact siMem_zero
    · rw [z43]; exact siMem_zero
    · rw [p44]; exact siMem_neg (siMem_quad (hx 1))
    · rw [hsw 4 5, z54]; exact siMem_zero
    · rw [z50]; exact siMem_zero
    · rw [hsw 5 1, p51]; exact q4_mem (hy 5) (hy 1)
    · rw [hsw 5 2, p52]; exact q4_mem (hy 5) (hy 2)
    · rw [hsw 5 3, p53]; exact siMem_neg (q4_mem (hy 5) (hy 3))
    · rw [z54]; exact siMem_zero
    · rw [p55]; exact siMem_dbl' (hp.a1b ξ hξ)

theorem mkD4Jet2_encl {box : SBox56} {b : CBox6} (hb : SBoxOk box b) :
    SActiveEncl box b tD4At2Y (mkD4Jet2 box.a (mkTetraPre56 box)) := by
  have hp := mkTetraPre56_ok hb
  have hc := fun i : Fin 6 => hp.c_mem i
  have hcx := fun i : Fin 6 => hp.cx_mem i
  refine {
    diff2 := fun x _ => contDiffAt_tD4_2Y x
    v_mem := hp.dx5c, g_mem := ?_, e_mem := ?_
    const_ok := fun _ h => by dsimp only [mkD4Jet2] at h; cases h
    lin_ok := fun _ _ h => by dsimp only [mkD4Jet2] at h; cases h
    hess_rows := fun _ _ _ h => by
      dsimp only [mkD4Jet2] at h; cases h
      exact ⟨fun ha => by simp [ha], fun ha => by simp [ha], fun ha => by simp [ha]⟩ }
  · intro i hi; fin_cases i
    · change box.a.a0 = true at hi; rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, d4_2_p1_0]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 0) (siMem_add (siMem_sub (hcx 2) (hcx 1)) (hcx 3)))
    · change box.a.a1 = true at hi; rw [show (⟨1, by decide⟩ : Fin 6) = 1 from rfl, d4_2_p1_1]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 1) (siMem_add (siMem_sub (hcx 2) (hcx 0)) (hcx 4)))
    · change box.a.a2 = true at hi; rw [show (⟨2, by decide⟩ : Fin 6) = 2 from rfl, d4_2_p1_2]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq]
      convert siMem_dbl' (siMem_mul56 (hc 2) (siMem_sub (siMem_sub (siMem_add (siMem_add (hcx 0)
        (hcx 1)) (siMem_add (hcx 3) (hcx 4))) (siMem_dbl' (hcx 2))) (siMem_dbl' (hcx 5)))) using 1
    · change box.a.a3 = true at hi; rw [show (⟨3, by decide⟩ : Fin 6) = 3 from rfl, d4_2_p1_3]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 3) hp.a2c)
    · change box.a.a4 = true at hi; rw [show (⟨4, by decide⟩ : Fin 6) = 4 from rfl, d4_2_p1_4]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siMul56K_eq, siDblK_eq]
      exact siMem_dbl' (siMem_mul56 (hc 4) hp.a1c)
    · change box.a.a5 = true at hi; rw [show (⟨5, by decide⟩ : Fin 6) = 5 from rfl, d4_2_p1_5]
      dsimp only [mkD4Jet2, SJet56.getG, SVec6.get]; simp only [hi,
        siNegK_eq, siMul56K_eq, siQuadK_eq]
      exact siMem_neg (siMem_quad (siMem_mul56 (hc 5) (hcx 2)))
  · intro i j hi hj ξ hξ
    have hd := contDiffAt_tD4_2Y ξ
    have hy := fun k => hp.by_mem ξ hξ k; have hx := fun k => hp.bx_mem ξ hξ k
    dsimp only [mkTetraPre56] at hy hx
    have hsw : ∀ a b : Fin 6, partial2 b a tD4At2Y ξ = partial2 a b tD4At2Y ξ := fun a b =>
      partial2_comm hd a b
    have p00 : partial2 0 0 tD4At2Y ξ = 2 * (ξ 2 * ξ 2 - ξ 1 * ξ 1 + ξ 3 * ξ 3) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 2 * ξ 2 - ξ 1 * ξ 1 + ξ 3 * ξ 3)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p10 : partial2 1 0 tD4At2Y ξ = -(4 * (ξ 1 * ξ 0)) := p2_poly hd (a0 := partial1 0 tD4At2Y
      (Function.update ξ 1 0)) (a1 := 0) (a2 := -(2 * ξ 0)) (a3 := 0) (fun t => by
        rw [d4_2_p1_0, d4_2_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p11 : partial2 1 1 tD4At2Y ξ = 2 * (ξ 2 * ξ 2 - ξ 0 * ξ 0 + ξ 4 * ξ 4) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 2 * ξ 2 - ξ 0 * ξ 0 + ξ 4 * ξ 4)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p20 : partial2 2 0 tD4At2Y ξ = 4 * (ξ 2 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At2Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_0, d4_2_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p21 : partial2 2 1 tD4At2Y ξ = 4 * (ξ 2 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At2Y
      (Function.update ξ 2 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_2_p1_1, d4_2_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p22 : partial2 2 2 tD4At2Y ξ =
      2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 - ξ 2 * ξ 2 - ξ 5 * ξ 5 + (ξ 3 * ξ
      3 + ξ 4 * ξ 4) - ξ 2 * ξ 2 - ξ 5 * ξ 5) - 4 * (2 * (ξ 2 * ξ 2)) :=
      p2_poly hd (a0 := 0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 3 * ξ 3 + ξ 4 * ξ 4 - 2 * (ξ 5 * ξ
        5))) (a2 := 0) (a3 := -4) (fun t => by
          rw [d4_2_p1_2]
          simp [Function.update]
          ring) (by
        ring)
    have p30 : partial2 3 0 tD4At2Y ξ = 4 * (ξ 3 * ξ 0) := p2_poly hd (a0 := partial1 0 tD4At2Y
      (Function.update ξ 3 0)) (a1 := 0) (a2 := 2 * ξ 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_0, d4_2_p1_0]
        simp [Function.update]
        ring) (by ring)
    have p32 : partial2 3 2 tD4At2Y ξ = 4 * (ξ 3 * ξ 2) := p2_poly hd (a0 := partial1 2 tD4At2Y
      (Function.update ξ 3 0)) (a1 := 0) (a2 := 2 * ξ 2) (a3 := 0) (fun t => by
        rw [d4_2_p1_2, d4_2_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p33 : partial2 3 3 tD4At2Y ξ = 2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 0 * ξ 0 + ξ 2 * ξ 2 - ξ 4 * ξ 4)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_3]
        simp [Function.update]
        ring) (by ring)
    have p41 : partial2 4 1 tD4At2Y ξ = 4 * (ξ 4 * ξ 1) := p2_poly hd (a0 := partial1 1 tD4At2Y
      (Function.update ξ 4 0)) (a1 := 0) (a2 := 2 * ξ 1) (a3 := 0) (fun t => by
        rw [d4_2_p1_1, d4_2_p1_1]
        simp [Function.update]
        ring) (by ring)
    have p42 : partial2 4 2 tD4At2Y ξ = 4 * (ξ 4 * ξ 2) := p2_poly hd (a0 := partial1 2 tD4At2Y
      (Function.update ξ 4 0)) (a1 := 0) (a2 := 2 * ξ 2) (a3 := 0) (fun t => by
        rw [d4_2_p1_2, d4_2_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p43 : partial2 4 3 tD4At2Y ξ = -(4 * (ξ 4 * ξ 3)) := p2_poly hd (a0 := partial1 3 tD4At2Y
      (Function.update ξ 4 0)) (a1 := 0) (a2 := -(2 * ξ 3)) (a3 := 0) (fun t => by
        rw [d4_2_p1_3, d4_2_p1_3]
        simp [Function.update]
        ring) (by ring)
    have p44 : partial2 4 4 tD4At2Y ξ = 2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3) := p2_poly hd (a0 :=
      0) (a1 := 2 * (ξ 1 * ξ 1 + ξ 2 * ξ 2 - ξ 3 * ξ 3)) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_4]
        simp [Function.update]
        ring) (by ring)
    have p52 : partial2 5 2 tD4At2Y ξ = -(2 * (4 * (ξ 5 * ξ 2))) := p2_poly hd (a0 := partial1 2
      tD4At2Y (Function.update ξ 5 0)) (a1 := 0) (a2 := -(4 * ξ 2)) (a3 := 0) (fun t => by
        rw [d4_2_p1_2, d4_2_p1_2]
        simp [Function.update]
        ring) (by ring)
    have p55 : partial2 5 5 tD4At2Y ξ = -(4 * (ξ 2 * ξ 2)) := p2_poly hd (a0 := 0) (a1 := -(4 * (ξ 2
      * ξ 2))) (a2 := 0) (a3 := 0) (fun t => by
        rw [d4_2_p1_5]
        simp [Function.update]
        ring) (by
      ring)
    have z31 : partial2 1 3 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_3, d4_2_p1_3]; simp
      [Function.update])
    have z40 : partial2 0 4 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_4, d4_2_p1_4]; simp
      [Function.update])
    have z50 : partial2 0 5 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_5, d4_2_p1_5]; simp
      [Function.update])
    have z51 : partial2 1 5 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_5, d4_2_p1_5]; simp
      [Function.update])
    have z53 : partial2 3 5 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_5, d4_2_p1_5]; simp
      [Function.update])
    have z54 : partial2 4 5 tD4At2Y ξ = 0 := p2_zero hd (fun t => by rw [d4_2_p1_5, d4_2_p1_5]; simp
      [Function.update])
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj; dsimp only [mkD4Jet2, SJet56.getE, SHess6.get];
       simp only [bool_casesOn_eq_ite, hi, hj, Bool.and_self, Option.getD_some,
         siSubK_eq, siAddK_eq, siMul56K_eq, siDblK_eq, siNegK_eq, siQuadK_eq,
         Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
    · rw [p00]; exact siMem_dbl' (siMem_add (siMem_sub (hx 2) (hx 1)) (hx 3))
    · rw [p10]; exact siMem_neg (q4_mem (hy 1) (hy 0))
    · rw [p20]; exact q4_mem (hy 2) (hy 0)
    · rw [p30]; exact q4_mem (hy 3) (hy 0)
    · rw [hsw 0 4, z40]; exact siMem_zero
    · rw [hsw 0 5, z50]; exact siMem_zero
    · rw [hsw 1 0, p10]; exact siMem_neg (q4_mem (hy 1) (hy 0))
    · rw [p11]; exact siMem_dbl' (siMem_add (siMem_sub (hx 2) (hx 0)) (hx 4))
    · rw [p21]; exact q4_mem (hy 2) (hy 1)
    · rw [hsw 1 3, z31]; exact siMem_zero
    · rw [p41]; exact q4_mem (hy 4) (hy 1)
    · rw [hsw 1 5, z51]; exact siMem_zero
    · rw [hsw 2 0, p20]; exact q4_mem (hy 2) (hy 0)
    · rw [hsw 2 1, p21]; exact q4_mem (hy 2) (hy 1)
    · rw [p22]
      exact siMem_sub (siMem_dbl' (siMem_sub (siMem_sub (hp.u2b ξ hξ) (hx 2)) (hx 5)))
        (siMem_quad (siMem_dbl' (hx 2)))
    · rw [p32]; exact q4_mem (hy 3) (hy 2)
    · rw [p42]; exact q4_mem (hy 4) (hy 2)
    · rw [p52]; exact siMem_neg (siMem_dbl' (q4_mem (hy 5) (hy 2)))
    · rw [hsw 3 0, p30]; exact q4_mem (hy 3) (hy 0)
    · rw [z31]; exact siMem_zero
    · rw [hsw 3 2, p32]; exact q4_mem (hy 3) (hy 2)
    · rw [p33]; exact siMem_dbl' (hp.a2b ξ hξ)
    · rw [p43]; exact siMem_neg (q4_mem (hy 4) (hy 3))
    · rw [hsw 3 5, z53]; exact siMem_zero
    · rw [z40]; exact siMem_zero
    · rw [hsw 4 1, p41]; exact q4_mem (hy 4) (hy 1)
    · rw [hsw 4 2, p42]; exact q4_mem (hy 4) (hy 2)
    · rw [hsw 4 3, p43]; exact siMem_neg (q4_mem (hy 4) (hy 3))
    · rw [p44]; exact siMem_dbl' (hp.a1b ξ hξ)
    · rw [hsw 4 5, z54]; exact siMem_zero
    · rw [z50]; exact siMem_zero
    · rw [z51]; exact siMem_zero
    · rw [hsw 5 2, p52]; exact siMem_neg (siMem_dbl' (q4_mem (hy 5) (hy 2)))
    · rw [z53]; exact siMem_zero
    · rw [z54]; exact siMem_zero
    · rw [p55]; exact siMem_neg (siMem_quad (hx 2))

/-! ## 5. `tetraMulAff*K` Equivalence & `evalTetraGeomAnalytic56K` Soundness -/

private abbrev at_siAdd_zero_l := @AnalyticBase56.siAdd_zero_l
private abbrev at_siAdd_zero_r := @AnalyticBase56.siAdd_zero_r
private abbrev at_siMul56_zero_l := @AnalyticBase56.siMul56_zero_l
private abbrev at_siMul56_zero_r := @AnalyticBase56.siMul56_zero_r
private abbrev at_siMul56_comm := @AnalyticBase56.siMul56_comm

private theorem sPB56K_eq_spec (box : SBox56) (X : SJet56) : sPB56K box X = sPB56Spec box X :=
  sPB56_eq box X

theorem tetraMulAff0K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    tetraMulAff0K box av s B = sMulJetS56 box (.lin av ⟨s, .zero, .zero, .zero, .zero, .zero⟩) B :=
      by
  cases B with
  | const bv =>
    cases bv <;> simp [tetraMulAff0K, sMulJetS56, sMulJetK56, mulKG, siMul56K_eq, at_siMul56_zero_l]
  | lin bv bg =>
    simp only [tetraMulAff0K, sMulJetS56, sMulG56, sMulLinH, sMulELin56, bool_casesOn_eq_ite,
      siMul56K_eq, siAddK_eq, at_siAdd_zero_r, at_siMul56_zero_l, at_siMul56_zero_r]
    simp only [at_siMul56_comm s bg.p0, at_siMul56_comm s bg.p1, at_siMul56_comm s bg.p2,
      at_siMul56_comm s bg.p3, at_siMul56_comm s bg.p4, at_siMul56_comm s bg.p5]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [tetraMulAff0K, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56K_eq_spec,
      gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
        bool_casesOn_eq_ite,
      wAbsK_eq, natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq,
      Nat.add_zero, at_siAdd_zero_l, at_siAdd_zero_r, at_siMul56_zero_l, at_siMul56_zero_r]
    simp only [at_siMul56_comm s (sPB56Spec box _).p0, at_siMul56_comm s (sPB56Spec box _).p1,
      at_siMul56_comm s (sPB56Spec box _).p2, at_siMul56_comm s (sPB56Spec box _).p3,
      at_siMul56_comm s (sPB56Spec box _).p4, at_siMul56_comm s (sPB56Spec box _).p5]
    cases r3 <;> cases r4 <;> cases r5 <;> simp

theorem tetraMulAff1K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    tetraMulAff1K box av s B = sMulJetS56 box (.lin av ⟨.zero, s, .zero, .zero, .zero, .zero⟩) B :=
      by
  cases B with
  | const bv =>
    cases bv <;> simp [tetraMulAff1K, sMulJetS56, sMulJetK56, mulKG, siMul56K_eq, at_siMul56_zero_l]
  | lin bv bg =>
    simp only [tetraMulAff1K, sMulJetS56, sMulG56, sMulLinH, sMulELin56, bool_casesOn_eq_ite,
      siMul56K_eq, siAddK_eq, at_siAdd_zero_l, at_siAdd_zero_r, at_siMul56_zero_l,
        at_siMul56_zero_r]
    simp only [at_siMul56_comm s bg.p0, at_siMul56_comm s bg.p1, at_siMul56_comm s bg.p2,
      at_siMul56_comm s bg.p3, at_siMul56_comm s bg.p4, at_siMul56_comm s bg.p5]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [tetraMulAff1K, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56K_eq_spec,
      gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
        bool_casesOn_eq_ite,
      wAbsK_eq, natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq,
      Nat.zero_add, Nat.add_zero, at_siAdd_zero_l, at_siAdd_zero_r, at_siMul56_zero_l,
        at_siMul56_zero_r]
    simp only [at_siMul56_comm s (sPB56Spec box _).p0, at_siMul56_comm s (sPB56Spec box _).p1,
      at_siMul56_comm s (sPB56Spec box _).p2, at_siMul56_comm s (sPB56Spec box _).p3,
      at_siMul56_comm s (sPB56Spec box _).p4, at_siMul56_comm s (sPB56Spec box _).p5]
    cases r3 <;> cases r4 <;> cases r5 <;> simp

theorem tetraMulAff2K_eq (box : SBox56) (av s : SI) (B : SJet56) :
    tetraMulAff2K box av s B = sMulJetS56 box (.lin av ⟨.zero, .zero, s, .zero, .zero, .zero⟩) B :=
      by
  cases B with
  | const bv =>
    cases bv <;> simp [tetraMulAff2K, sMulJetS56, sMulJetK56, mulKG, siMul56K_eq, at_siMul56_zero_l]
  | lin bv bg =>
    simp only [tetraMulAff2K, sMulJetS56, sMulG56, sMulLinH, sMulELin56, bool_casesOn_eq_ite,
      siMul56K_eq, siAddK_eq, at_siAdd_zero_l, at_siAdd_zero_r, at_siMul56_zero_l,
        at_siMul56_zero_r]
    simp only [at_siMul56_comm s bg.p0, at_siMul56_comm s bg.p1, at_siMul56_comm s bg.p2,
      at_siMul56_comm s bg.p3, at_siMul56_comm s bg.p4, at_siMul56_comm s bg.p5]
  | full bv bg be =>
    rcases be with ⟨r012, r3, r4, r5⟩
    simp only [tetraMulAff2K, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56Spec, sPB56K_eq_spec,
      gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
        bool_casesOn_eq_ite,
      wAbsK_eq, natCeilShift56K_eq, siInflateK_eq, siMul56K_eq, siAddK_eq,
      Nat.zero_add, Nat.add_zero, at_siAdd_zero_l, at_siAdd_zero_r, at_siMul56_zero_l,
        at_siMul56_zero_r]
    simp only [at_siMul56_comm s (sPB56Spec box _).p0, at_siMul56_comm s (sPB56Spec box _).p1,
      at_siMul56_comm s (sPB56Spec box _).p2, at_siMul56_comm s (sPB56Spec box _).p3,
      at_siMul56_comm s (sPB56Spec box _).p4, at_siMul56_comm s (sPB56Spec box _).p5]
    cases r3 <;> cases r4 <;> cases r5 <;> simp

private abbrev at_arctan_shift_lo := @AnalyticBase56.arctan_shift_lo
private abbrev at_arctan_shift_hi := @AnalyticBase56.arctan_shift_hi

theorem evalDihAnalytic56_sound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {pi2 pi4 threePi4 : SI}
    (hpi2 : siMem pi2 (Real.pi / 2)) (hpi4 : siMem pi4 (Real.pi / 4))
    (h3pi4 : siMem threePi4 (3 * (Real.pi / 4)))
    (tag : Nat) {fd4 fDen : (Fin 6 → ℝ) → ℝ} {d4 yTwoSqrtD res : SJet56}
    (hd4 : SActiveEncl box b fd4 d4) (hDen : SActiveEncl box b fDen yTwoSqrtD)
    (hev : evalDihAnalytic56 box pi2 pi4 threePi4 tag d4 yTwoSqrtD = some res) :
    ∃ fD : (Fin 6 → ℝ) → ℝ,
      SActiveEncl box b fD res ∧
      (∀ x, boxMemV2 b x → fD x = Real.pi / 2 + Real.arctan (-(fd4 x) * (fDen x)⁻¹)) := by
  unfold evalDihAnalytic56 at hev
  simp only [sInvJet56K_eq, sAtanJet56K_eq, sMulJetS56K_eq, sSubJet56K_eq, sAddJet56K_eq,
    bool_casesOn_eq_ite, option_casesOn_eq_match, Nat.beq_eq] at hev
  cases hinvD : sInvJet56 true box yTwoSqrtD with
  | none => simp only [hinvD] at hev; cases hev
  | some invDen =>
    simp only [hinvD] at hev
    have hinvDen := (sActiveEncl_inv hb hDen hinvD).2
    have ht := sActiveEncl_mulS hb (sActiveEncl_sub hb (sActiveEncl_const 0 siMem_zero) hd4) hinvDen
    by_cases ht0 : tag = 0
    · simp only [ht0, ↓reduceIte] at hev
      split at hev
      · cases hev
      · rename_i atT hatT
        injection hev with hres; subst hres
        exact ⟨_, sActiveEncl_add hb (sActiveEncl_const _ hpi2) (sActiveEncl_atan hb ht hatT),
          fun _ _ => by simp only [zero_sub]⟩
    · simp only [ht0, ↓reduceIte] at hev
      by_cases ht1 : tag = 1
      · simp only [ht1, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i inv1mt hinv1
          have h1mt := sActiveEncl_sub hb (sActiveEncl_const 1 siMem_one) ht
          have ⟨hpos1, hinv1E⟩ := sActiveEncl_inv hb h1mt hinv1
          have hu := sActiveEncl_mulS hb (sActiveEncl_add hb ht (sActiveEncl_const 1 siMem_one))
            hinv1E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            refine ⟨_, sActiveEncl_add hb (sActiveEncl_const _ hpi4) (sActiveEncl_atan hb hu hatT),
              fun x hx => ?_⟩
            have hlt : (0 - fd4 x) * (fDen x)⁻¹ < 1 := by have hp := hpos1 rfl x hx; linarith
            rw [at_arctan_shift_lo hlt]; simp only [zero_sub]
      · simp only [ht1, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i invtp1 hinv2
          have htp1 := sActiveEncl_add hb ht (sActiveEncl_const 1 siMem_one)
          have ⟨hpos2, hinv2E⟩ := sActiveEncl_inv hb htp1 hinv2
          have hu := sActiveEncl_mulS hb (sActiveEncl_sub hb ht (sActiveEncl_const 1 siMem_one))
            hinv2E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            refine ⟨_, sActiveEncl_add hb (sActiveEncl_const _ h3pi4) (sActiveEncl_atan hb hu hatT),
              fun x hx => ?_⟩
            have hgt : -1 < (0 - fd4 x) * (fDen x)⁻¹ := by have hp := hpos2 rfl x hx; linarith
            rw [at_arctan_shift_hi hgt]; simp only [zero_sub]

/-- Soundness of `evalTetraGeomAnalytic56K`, returning raw `arctan` formulas for `sol` and `dih0..2`
(independent of `Kepler.Text.*`). -/
theorem evalTetraGeomAnalytic56K_sound {box : SBox56} {b : CBox6} (hb : SBoxOk box b)
    {pi2 pi4 threePi4 : SI}
    (hpi2 : siMem pi2 (Real.pi / 2)) (hpi4 : siMem pi4 (Real.pi / 4))
    (h3pi4 : siMem threePi4 (3 * (Real.pi / 4)))
    {tags : Nat} {s0 s1 s2 s3 : QR} {sol dih0 dih1 dih2 : SJet56}
    (hev : evalTetraGeomAnalytic56K box pi2 pi4 threePi4 tags s0 s1 s2 s3 = some (sol, dih0, dih1,
      dih2)) :
    ∃ (fSol fD0 fD1 fD2 : (Fin 6 → ℝ) → ℝ),
      SActiveEncl box b fSol sol ∧
      SActiveEncl box b fD0 dih0 ∧
      SActiveEncl box b fD1 dih1 ∧
      SActiveEncl box b fD2 dih2 ∧
      (∀ x, boxMemV2 b x → 0 < tDeltaY x) ∧
      (∀ x, boxMemV2 b x → fSol x = Real.arctan (Real.sqrt (tDeltaY x) * (tEulerA2Y x)⁻¹) * 2) ∧
      (∀ x, boxMemV2 b x → fD0 x = Real.pi / 2 + Real.arctan (-(tD4At0Y x) * (x 0 * (Real.sqrt
        (tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, boxMemV2 b x → fD1 x = Real.pi / 2 + Real.arctan (-(tD4At1Y x) * (x 1 * (Real.sqrt
        (tDeltaY x) * 2))⁻¹)) ∧
      (∀ x, boxMemV2 b x → fD2 x = Real.pi / 2 + Real.arctan (-(tD4At2Y x) * (x 2 * (Real.sqrt
        (tDeltaY x) * 2))⁻¹)) := by
  unfold evalTetraGeomAnalytic56K at hev
  simp only [sSqrtJet56K_eq, sMulJetK56K_eq, sInvJet56K_eq, sAtanJet56K_eq, sMulJetS56K_eq,
    bool_casesOn_eq_ite, option_casesOn_eq_match, tetraMulAff0K_eq, tetraMulAff1K_eq,
      tetraMulAff2K_eq] at hev
  have hDel := mkTetraPre56_delta_encl hb
  cases hsq : sSqrtJet56 box s0 s1 s2 s3 (mkTetraPre56 box).delta with
  | none => simp only [hsq] at hev; cases hev
  | some sqrtD =>
    simp only [hsq] at hev
    obtain ⟨hDelPos, hSD⟩ := sActiveEncl_sqrt hb hDel hsq
    have h2SD := sActiveEncl_mulK hb hSD (sActiveEncl_const 2 siMem_tetraTwo)
    have hEA2 := mkEulerA2Jet56_encl hb
    cases hinvE : sInvJet56 true box (mkEulerA2Jet56 box.a (mkTetraPre56 box)) with
    | none => simp only [hinvE] at hev; cases hev
    | some invEA2 =>
      simp only [hinvE] at hev
      have hinvEA2 := (sActiveEncl_inv hb hEA2 hinvE).2
      cases hatS : sAtanJet56 box (sMulJetS56 box sqrtD invEA2) with
      | none => simp only [hatS] at hev; cases hev
      | some atSol =>
        simp only [hatS] at hev
        have hSol := sActiveEncl_mulK hb
          (sActiveEncl_atan hb (sActiveEncl_mulS hb hSD hinvEA2) hatS)
          (sActiveEncl_const 2 siMem_tetraTwo)
        have hDen0 := sActiveEncl_mulS hb (t_linCoord_encl hb 0) h2SD
        have hDen1 := sActiveEncl_mulS hb (t_linCoord_encl hb 1) h2SD
        have hDen2 := sActiveEncl_mulS hb (t_linCoord_encl hb 2) h2SD
        cases hd0 : evalDihAnalytic56 box pi2 pi4 threePi4 (tags % 4) (mkD4Jet0 box.a (mkTetraPre56
          box))
            (sMulJetS56 box (.lin box.c.c0 ⟨if box.a.a0 then siOne56 else .zero, .zero, .zero,
              .zero, .zero, .zero⟩) (sMulJetK56 sqrtD tetraSiTwo56)) with
        | none => simp only [hd0] at hev; cases hev
        | some rD0 =>
          simp only [hd0] at hev
          cases hd1 : evalDihAnalytic56 box pi2 pi4 threePi4 ((tags / 4) % 4) (mkD4Jet1 box.a
            (mkTetraPre56 box))
              (sMulJetS56 box (.lin box.c.c1 ⟨.zero, if box.a.a1 then siOne56 else .zero, .zero,
                .zero, .zero, .zero⟩) (sMulJetK56 sqrtD tetraSiTwo56)) with
          | none => simp only [hd1] at hev; cases hev
          | some rD1 =>
            simp only [hd1] at hev
            cases hd2 : evalDihAnalytic56 box pi2 pi4 threePi4 ((tags / 16) % 4) (mkD4Jet2 box.a
              (mkTetraPre56 box))
                (sMulJetS56 box (.lin box.c.c2 ⟨.zero, .zero, if box.a.a2 then siOne56 else .zero,
                  .zero, .zero, .zero⟩) (sMulJetK56 sqrtD tetraSiTwo56)) with
            | none => simp only [hd2] at hev; cases hev
            | some rD2 =>
              simp only [hd2, Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨fD0, hD0, hD0_eq⟩ := evalDihAnalytic56_sound hb hpi2 hpi4 h3pi4 (tags % 4)
                (mkD4Jet0_encl hb) hDen0 hd0
              obtain ⟨fD1, hD1, hD1_eq⟩ := evalDihAnalytic56_sound hb hpi2 hpi4 h3pi4 ((tags / 4) %
                4) (mkD4Jet1_encl hb) hDen1 hd1
              obtain ⟨fD2, hD2, hD2_eq⟩ := evalDihAnalytic56_sound hb hpi2 hpi4 h3pi4 ((tags / 16) %
                4) (mkD4Jet2_encl hb) hDen2 hd2
              exact ⟨_, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hDelPos,
                fun _ _ => rfl, hD0_eq, hD1_eq, hD2_eq⟩

end Kepler.Nli.Engines.LpCompact.AnalyticTetra56Sound
