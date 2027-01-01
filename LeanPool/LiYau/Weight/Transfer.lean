/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Target
public import LeanPool.LiYau.Form.SpeedLink
public import LeanPool.LiYau.Weight.Poisson

/-! # Li–Yau transfer and the scale-invariant equivalence for any weighted kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)
variable [CompleteSpace X] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
  {q : ℝ → X → X → ℝ}


open FormData.IsDirichlet.Kernel
variable {R A δ : ℝ} (J : w.TargetKernel H d i q)

/-- The Li–Yau inequality for the changed form in the metric obtained from the new weight. -/
def TargetLY (q : ℝ → X → X → ℝ) (A Λ δ : ℝ) : Prop :=
  let j := w.changed H d i
  let e := w.changed_dominant H d i
  let : MetricSpace X := w.metric H d i
  j.HasLY e q A Λ δ

include K J

theorem transfer (ha : 0 < A) (hd : 0 < δ) (hr : 0 < R)
    (L : H.HasLY d p A (A / R ^ 2) δ) :
    w.TargetLY H d i q (speedA (w.b/w.a) A δ)
      (speedA (w.b/w.a) A δ / (w.a*R)^2) (speedDelta (w.b/w.a) A δ) :=
  @speed_LY X F _ _ μ _ _ _ D H _ _ _ _ _ d R A δ p i _ _ K
    X (w.Domain H) (w.metric H d i) _ w.vol _ _ _ (w.form H)
    (w.changed H d i) _ _ _ _ _ (w.changed_dominant H d i) (w.intrinsic H d i)
    (w.complete H d i) _ q J (w.speed H d i K J) (w.harmonic H)
    ha hd hr L

theorem transfer_global (ha : 0 < A) (hd : 0 < δ) (L : H.HasLY d p A 0 δ) :
    w.TargetLY H d i q (speedA (w.b/w.a) A δ) 0 (speedDelta (w.b/w.a) A δ) :=
  @speed_global X F _ _ μ _ _ _ D H _ _ _ _ _ d A δ p i _ _ K
    X (w.Domain H) (w.metric H d i) _ w.vol _ _ _ (w.form H)
    (w.changed H d i) _ _ _ _ _ (w.changed_dominant H d i) (w.intrinsic H d i)
    (w.complete H d i) _ q J (w.speed H d i K J) (w.harmonic H)
    ha hd L

theorem scale_invariant_iff :
    (∃ A δ, 0 < A ∧ 1 ≤ δ ∧ H.HasLY d p A 0 δ) ↔
      ∃ A δ, 0 < A ∧ 1 ≤ δ ∧ w.TargetLY H d i q A 0 δ :=
  @speed_iff X F _ _ μ _ _ _ D H _ _ _ _ _ d p i _ _ K
    X (w.Domain H) (w.metric H d i) _ w.vol _ _ _ (w.form H)
    (w.changed H d i) _ _ _ _ _ (w.changed_dominant H d i) (w.intrinsic H d i)
    (w.complete H d i) _ q J (w.speed H d i K J) (w.harmonic H)

end Weight
end
end LiYau
