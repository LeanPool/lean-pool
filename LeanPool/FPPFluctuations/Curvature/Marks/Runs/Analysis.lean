/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Bridge
public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.RunCost
public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Decompose
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tube minima and charged bounds for a fixed choice and a fixed layered walk. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Fixed data and the real values of the tube minima in the strength-rule fields. -/
structure RunAnalysis {c : ℕ} (T : RunSetup c) (η M : ℝ) where
  fit : ∀ l, (T.tube l).Fits
  separates : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l
    a
  δpos : 0 < T.base.δ₀
  count : c ≤ 2
  offsets : ∀ l, |T.b l| ≤ T.base.D
  Lpos : 2 ≤ T.base.L
  αle : T.base.α ≤ 1
  αge : 1 / 2 ≤ T.base.α
  Kpos : 0 < T.base.K
  Dpos : 2 ≤ T.base.D
  ηpos : 0 < η
  cpos : 0 < T.base.c₁
  scales : T.base.RunScales η M
  choiceCost : T.S = T.base.missedCharge * T.base.K
  boxSmall : (T.base.R + (T.base.D + 1 / 2) * T.base.w) ≤ η * T.base.W
  strengths : 20 * T.base.B₁ ≤ T.base.B₂
  unit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
    tangentLine T.base.μ T.base.t (deriv (slopeCost T.base.μ) T.base.t) (y - x) ≤
      T.base.PK * T.base.Qs
  success : ChannelSuccess T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀ T.base.K
    T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.W
    T.base.H₁ T.base.B₁ T.base.B₂ T.base.Qm T.base.ω T.base.fresh
  /-- Real representative of the minimum accumulated cost in each channel. -/
  U : Fin c → ℕ → ℝ
  U_eq : ∀ l j, j ≤ T.base.K → (T.tube l).value (T.schedule l) j = (U l j : EReal)
  tracks : ∀ l j, j ≤ T.base.K → |U l j - T.target l * j / T.base.K| ≤ 3 * T.base.B₂ * T.base.Qs

namespace RunAnalysis

variable {c : ℕ} {T : RunSetup c} {η M : ℝ} (A : RunAnalysis T η M)

include A

theorem runs_valid :
    IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice :=
  T.runs_choice_valid A.fit A.separates A.δpos A.count

theorem runs_oldTests : ChannelOldTests T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀
  T.base.K
    T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.Qm T.base.W T.base.ω :=
      A.success.1

theorem runs_box_close {l : Fin c} {j : ℕ} (hj : j < T.base.K)
    {z : Vertex 1} (hz : z ∈ (T.tube l).sites j) :
    |T.base.height z - T.f l (T.base.time z)| ≤ η := by
  let h := A.fit l
  obtain ⟨hl, hh⟩ := TubeSetup.tubes_box_cols hz
  have hw : T.base.w ≠ 0 := by
    have := h.w_ge
    change 1 ≤ T.base.w at this
    linarith only [this]
  have hc : (T.base.R / T.base.w + T.base.D + 1 / 2) * T.base.w ≤ 10 * η / 10 * T.base.W := by
    rw [add_assoc, add_mul, div_mul_cancel₀ _ hw]
    convert A.boxSmall using 1
    ring
  have hz' : |chanOffset T.base.t T.base.L T.base.i₀ T.base.y₀ z -
      (nearestGrid T.base.α T.base.K j (T.f l) T.base.w T.base.W : ℝ) * ⌊T.base.w⌋| ≤
      T.base.R / T.base.w * T.base.w := by
    rw [div_mul_cancel₀ _ hw]
    exact hz.2.2
  have hnear := tubes_near_grid_in_tube (δ₀ := 10 * η) hj h.α_pos h.D_nonneg h.w_ge h.width_pos
    h.interval_width hc h.curve_lip
    (tubes_channelTime_mem h.r_pos h.K_pos h.length_eq hl hh) hz'
  change |T.base.height z - T.f l (T.base.time z)| ≤ 10 * η / 10 at hnear
  linarith only [hnear]

theorem runs_box_bounded {l : Fin c} {j : ℕ} (hj : j < T.base.K)
    {z : Vertex 1} (hz : z ∈ (T.tube l).sites j) : |T.base.height z| ≤ T.base.D + η := by
  have h := (A.fit l).curve_bound _ (T.runs_box_time (A.fit l) hj hz)
  change |T.f l (T.base.time z)| ≤ T.base.D at h
  linarith only [h, A.runs_box_close hj hz, abs_sub_abs_le_abs_sub (T.base.height z) (T.f l
    (T.base.time z))]

theorem runs_charged_run {u v : Vertex 1} (p : ChannelWalk u v)
    (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p)
    {l : Fin c} {i j a b : ℕ} (hij : i ≤ j) (hma : T.markAt p i l a) (hmb : T.markAt p j l b)
    (ht : ∀ k, i ≤ k → k ≤ j + 1 → T.insideAt p l k) :
    T.b l * (((b : ℝ) + 1 - a) / T.base.K) - η ≤
      T.base.scaledCost T.field (p.segment i (j + 1) (by omega)) +
         T.base.missedCharge * ((b : ℝ) + 1 - a) := by
  have ha := (T.runs_mark_bounds p hma).2
  have hb := (T.runs_mark_bounds p hmb).2
  have hpr : 0 < T.base.Qs / T.base.channelQ := A.scales.short_pos
  have hQs : 0 < T.base.Qs := by simpa only [zero_mul] using (lt_div_iff₀ A.scales.Q_pos).mp hpr
  have hPQs := mul_nonneg (zero_le_one.trans A.scales.PK_ge) hQs.le
  have hbelow := T.runs_field_below A.runs_valid.1 A.success
  have hc := T.runs_run_cost A.fit A.separates A.δpos A.runs_valid hbelow A.Lpos hPQs A.unit
    A.runs_oldTests
    p hp hij hma hmb ht (A.U_eq l a ha.le) (A.U_eq l (b + 1) hb)
  have hlo := (abs_le.mp (A.tracks l (b + 1) hb)).1
  have hhi := (abs_le.mp (A.tracks l a ha.le)).2
  have hPK : 4 * T.base.PK ≤ 2 * T.base.B₂ := by
    linarith only [A.scales.PK_ge, A.scales.PK_le, A.strengths]
  have hcost : T.target l * ((b : ℝ) + 1 - a) / T.base.K - 8 * T.base.B₂ * T.base.Qs ≤
      T.base.cost T.field (p.segment i (j + 1) (by omega)) := by
    rw [Nat.cast_add, Nat.cast_one] at hlo
    have he : T.target l * ((b : ℝ) + 1 - a) / T.base.K =
        T.target l * ((b : ℝ) + 1) / T.base.K - T.target l * a / T.base.K := by ring
    rw [he]
    have hPK' := mul_le_mul_of_nonneg_right hPK hQs.le
    ring_nf at hc hlo hhi hPK' ⊢
    linarith only [hc, hlo, hhi, hPK']
  have hd := div_le_div_of_nonneg_right hcost A.scales.Q_pos.le
  have htgt : (T.target l * ((b : ℝ) + 1 - a) / T.base.K) / T.base.channelQ =
      T.b l * (((b : ℝ) + 1 - a) / T.base.K) - T.base.missedCharge * ((b : ℝ) + 1 - a) := by
    have hK : (T.base.K : ℝ) ≠ 0 := (Nat.cast_pos.mpr A.Kpos).ne'
    change ((-T.S + T.b l) * T.base.channelQ * _ / _) / _ = _
    rw [A.choiceCost]
    field_simp [A.scales.Q_pos.ne', hK]
    ring
  rw [sub_div, htgt, mul_div_assoc] at hd
  change _ ≤ T.base.scaledCost T.field _ at hd
  have hl := A.scales.loss
  change 8 * T.base.B₂ * (T.base.Qs / T.base.channelQ) ≤ η at hl
  linarith only [hd, hl]

theorem runs_charged_run_weak {u v : Vertex 1} (p : ChannelWalk u v)
    (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p)
    {l : Fin c} {i j a b : ℕ} (hij : i ≤ j) (hma : T.markAt p i l a) (hmb : T.markAt p j l b)
    (ht : ∀ k, i ≤ k → k ≤ j + 1 → T.insideAt p l k) :
    -T.base.D - η ≤ T.base.scaledCost T.field (p.segment i (j + 1) (by omega)) +
         T.base.missedCharge * ((b : ℝ) + 1 - a) := by
  have h₀ : (0 : ℝ) ≤ (b : ℝ) + 1 - a := by
    have h : (a : ℝ) ≤ b := by exact_mod_cast T.runs_mark_order p A.fit hp hij hma hmb
    linarith only [h]
  have h₁ : (b : ℝ) + 1 - a ≤ T.base.K := by
    have h : ((b + 1 : ℕ) : ℝ) ≤ T.base.K := by exact_mod_cast (T.runs_mark_bounds p hmb).2
    push_cast at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) a]
  have hK : (0 : ℝ) < T.base.K := Nat.cast_pos.mpr A.Kpos
  have hLo := (abs_le.mp (A.offsets l)).1
  have hmul := mul_le_mul_of_nonneg_right hLo (div_nonneg h₀ hK.le)
  have hf : ((b : ℝ) + 1 - a) / T.base.K ≤ 1 := (div_le_iff₀ hK).2 (by simpa only [one_mul] using
    h₁)
  have hmul' := mul_le_mul_of_nonpos_left hf
    (show -T.base.D ≤ 0 by linarith only [A.Dpos])
  have hr := A.runs_charged_run p hp hij hma hmb ht
  linarith only [hr, hmul, hmul']

end RunAnalysis
end FPPCurvature
