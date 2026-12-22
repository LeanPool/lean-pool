/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import LeanPool.LiYau.Form.Core

/-! # Point evaluation on a form with a resistance bound -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : FormData μ F} {s t : ℝ}


/-- Continuous form representatives satisfying the metric energy inequality. -/
def Resistance (D : FormData μ F) : Prop :=
  ∀ a : F, ∃ f : X → ℝ, Continuous f ∧ ⇑(D.j a) =ᵐ[μ] f ∧
    ∀ x y, (f x - f y)^2 ≤ dist x y * D.energy a a

namespace Resistance
variable (P : D.Resistance)

/-- Choose the continuous form representative supplied by the resistance condition. -/
def rep (a : F) : X → ℝ := (P a).choose

theorem cont (a : F) : Continuous (P.rep a) := (P a).choose_spec.1
theorem ae (a : F) : ⇑(D.j a) =ᵐ[μ] P.rep a := (P a).choose_spec.2.1
theorem bound (a : F) (x y : X) :
    (P.rep a x - P.rep a y)^2 ≤ dist x y * D.energy a a := (P a).choose_spec.2.2 x y

variable [μ.IsOpenPosMeasure]

/-- Evaluate the continuous form representative at x as a linear functional. -/
def eval (x : X) : F →ₗ[ℝ] ℝ where
  toFun a := P.rep a x
  map_add' a b := congrFun (Measure.eq_of_ae_eq
    ((P.ae (a+b)).symm.trans (rep_add (P.ae a) (P.ae b))) (P.cont _)
    ((P.cont a).add (P.cont b))) x
  map_smul' c a := congrFun (Measure.eq_of_ae_eq
    ((P.ae (c • a)).symm.trans (rep_smul (P.ae a) c)) (P.cont _)
    (continuous_const.mul (P.cont a))) x

theorem difference (a b : F) (x : X) : P.rep (a-b) x = P.rep a x - P.rep b x :=
  map_sub (P.eval x) a b

variable [CompleteSpace F]

theorem eval_continuous (x : X) : Continuous (P.eval x) := by
  apply LinearMap.continuous_of_isClosed_graph
  apply IsSeqClosed.isClosed
  intro u v m l
  let f := fun n => (u n).1 - v.1
  have a : Tendsto f atTop (𝓝 0) := by simpa [f] using l.fst_nhds.sub_const v.1
  have j := (D.j.continuous.tendsto 0).comp a
  rw [map_zero] at j
  obtain ⟨k,hk,e⟩ := (tendstoInMeasure_of_tendsto_Lp j).exists_seq_tendsto_ae
  let : Nonempty X := ⟨x⟩
  obtain ⟨y,hy,hz,i⟩ := (e.and ((Lp.coeFn_zero ℝ 2 μ).and
    (ae_all_iff.mpr (fun n => P.ae (f n))))).exists
  have t : Tendsto (fun n => P.rep (f (k n)) y) atTop (𝓝 0) := by
    rw [hz] at hy
    exact hy.congr' (Eventually.of_forall fun n => i (k n))
  have b : Tendsto (fun n => P.rep (f (k n)) x) atTop (𝓝 (v.2 - P.rep v.1 x)) := by
    refine ((l.snd_nhds.comp hk.tendsto_atTop).sub_const (P.rep v.1 x)).congr' ?_
    exact Eventually.of_forall fun n =>
      (congrArg (fun z => z - P.rep v.1 x) (show P.rep (u (k n)).1 x = (u (k n)).2
        from Eq.symm (m (k n)))).symm.trans (P.difference _ _ _).symm
  have r := a.comp hk.tendsto_atTop
  have qc : Continuous (fun z => D.energy z z) := by fun_prop
  have q := (qc.tendsto 0).comp r
  have g := le_of_tendsto_of_tendsto ((b.sub t).pow 2) (q.const_mul (dist x y))
    (Eventually.of_forall fun n => P.bound (f (k n)) x y)
  have zeroLimit : (v.2 - P.rep v.1 x) ^ 2 ≤ 0 := by
    simpa using g
  have zeroSquare : (v.2 - P.rep v.1 x) ^ 2 = 0 := le_antisymm zeroLimit (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp zeroSquare)

/-- Evaluate the continuous form representative at x as a bounded functional. -/
def evaluation (x : X) : F →L[ℝ] ℝ := ⟨P.eval x,P.eval_continuous x⟩

end Resistance
end
end LiYau.FormData
