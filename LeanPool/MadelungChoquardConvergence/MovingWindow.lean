/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.MovingWork
public import LeanPool.SchrodingerPoissonConvergence.StandingSlowWindow

/-! # Native slow-time continuation for a time-dependent comparison

This extends the standing-reference induction to an arbitrary comparison
satisfying checked spatial and temporal budgets. The time-change terms
are estimated by MovingWork before the outgoing link re-enters the energy cap.
-/

@[expose] public section

namespace C19Madelung

open Complex Filter Finset Stage1Native.SharedAction C19SchrodingerPoisson
open scoped Topology
noncomputable section

/-- Uniform coefficient controlling compensated work on a moving reference. -/
def movingWorkRate (A B : ℝ) : ℝ :=
  (4771 + 190 * A + 76 * B) * 100000 ^ 2 + 500000

/-- From two matched initial layers and reference-only budgets, this
propagates the live matter and regulator errors for a fixed slow window.
In particular, no a priori bounds on the future live fields are premises. -/
theorem Launch.moving_slow_window (u₀ : Launch) (ref : History) (eps : ℝ) (z : ℂ)
    (mu : ℝ) (carrier : Carrier u₀.h z mu)
    (hh : 0 < u₀.h) (hhStep : u₀.h ≤ 1 / 32) (he : 0 < eps) (he₁ : eps ≤ 1) (hhe : u₀.h ≤ eps)
    (hzPhase : 1 / 2 ≤ z.re) (hzGap : 4 * u₀.h ≤ |z.im|)
    (N : ℕ) {K D A B T : ℝ}
    (hK : 0 < K) (hD : D ≤ eps ^ 2 * K) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hwindow : (N : ℝ) * (u₀.h * eps ^ 2) ≤ T)
    (hsmall : K * Real.exp (movingWorkRate A B * T) ≤ eps ^ 2 / 2000000)
    (hinit : u₀.layer 0 = ref 0 ∧ u₀.layer 1 = ref 1)
    (hA3 : ∀ j, SpatialBound 3 (ref j).1 (eps / 4864))
    (hc : ∀ j i, ‖(ref j).2 i - 19‖ ≤ eps ^ 2 / 1216)
    (hRefFar : ∀ j, Tendsto (ref j).1 cofinite (𝓝 0) ∧ Tendsto (ref j).2 cofinite (𝓝 19))
    (href : ∀ n < N, SlowSpatialReference u₀.h eps ref n D)
    (htime : ∀ n < N, MovingTemporalBudget u₀.h eps z ref n K A B) :
    let E := liveRelativeEnergy u₀.h eps z u₀.layer ref
    ∀ n ≤ N, IncomingEnergyBounds u₀.h eps z (u₀.matterError ref) (u₀.regulatorError ref) n
      (K * Real.exp (movingWorkRate A B * T)) ∧
      E n ≤ (K * Real.exp (movingWorkRate A B * T)) ^ 2 := by
  intro E
  let h := u₀.h
  change 0 < h at hh
  change h ≤ 1 / 32 at hhStep
  let live := u₀.layer
  let u := u₀.matterError ref
  let v := u₀.regulatorError ref
  let rate := movingWorkRate A B
  let tick := h * eps ^ 2
  let cap (n : ℕ) := K * Real.exp (rate * ((n : ℝ) * tick))
  have hRate : 0 ≤ rate := by
    have ha : 0 ≤ A := by linarith only [hA]
    dsimp only [rate, movingWorkRate]
    positivity
  have hTick : 0 ≤ tick := by dsimp only [tick]; positivity
  have hCapPos (n : ℕ) : 0 < cap n := mul_pos hK (Real.exp_pos _)
  have hKcap (n : ℕ) : K ≤ cap n := by
    have ht : 0 ≤ rate * ((n : ℝ) * tick) := by positivity
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr ht) hK.le
    simpa only [mul_one] using h
  have hcapWindow (n : ℕ) (hn : n ≤ N) : cap n ≤ K * Real.exp (rate * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hTick).trans hwindow) hRate)) hK.le
  have hcapStep (n : ℕ) : cap (n + 1) = cap n * Real.exp (rate * tick) := by
    dsimp only [cap]
    have ht : rate * ((↑(n + 1) : ℝ) * tick) = rate * ((n : ℝ) * tick) + rate * tick := by
      push_cast; ring
    rw [ht, Real.exp_add, mul_assoc]
  have hError₀ : u 0 = 0 ∧ v 0 = 0 := by
    constructor <;> funext i <;> simp [u, v, Launch.matterError, Launch.regulatorError, hinit.1]
  have hError₁ : u 1 = 0 ∧ v 1 = 0 := by
    constructor <;> funext i <;> simp [u, v, Launch.matterError, Launch.regulatorError, hinit.2]
  have hPrep : Tendsto u₀.p0 cofinite (𝓝 0) ∧ Tendsto u₀.c0 cofinite (𝓝 19) ∧
      Tendsto u₀.p1 cofinite (𝓝 0) ∧ Tendsto u₀.c1 cofinite (𝓝 19) := by
    change Tendsto (u₀.layer 0).1 cofinite (𝓝 0) ∧ Tendsto (u₀.layer 0).2 cofinite (𝓝 19) ∧
      Tendsto (u₀.layer 1).1 cofinite (𝓝 0) ∧ Tendsto (u₀.layer 1).2 cofinite (𝓝 19)
    rw [hinit.1, hinit.2]
    exact ⟨(hRefFar 0).1, (hRefFar 0).2, (hRefFar 1).1, (hRefFar 1).2⟩
  have hlf (j : ℕ) : Tendsto (live j).1 cofinite (𝓝 0) ∧
      Tendsto (live j).2 cofinite (𝓝 19) :=
    live_quiet_far_field h u₀.p0 u₀.c0 u₀.p1 u₀.c1 hPrep.1 hPrep.2.1 hPrep.2.2.1 hPrep.2.2.2 j
  have huf (j : ℕ) : Tendsto (u j) cofinite (𝓝 0) := by
    change Tendsto (fun i => (live j).1 i - (ref j).1 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hlf j).1.sub (hRefFar j).1
  have hvf (j : ℕ) : Tendsto (v j) cofinite (𝓝 0) := by
    change Tendsto (fun i => (live j).2 i - (ref j).2 i) cofinite (𝓝 0)
    simpa only [sub_self] using (hlf j).2.sub (hRefFar j).2
  have hm3 (j : ℕ) : SpatialBound 3 (ref j).1 eps := (hA3 j).mono (by linarith only [he])
  have hweakRef (j : ℕ) (i : CubicSite) : ‖(ref j).2 i - 19‖ ≤ eps ^ 2 / 608 :=
    (hc j i).trans (by nlinarith only [sq_nonneg eps])
  have hstate (n : ℕ) (hn : n ≤ N) :
      (∃ U V, OldLayerBounds (u n) (v n) U V) ∧ IncomingEnergyBounds h eps z u v n (cap n) ∧
      (∀ i, ‖(live n).2 i - 19‖ ≤ eps ^ 2 / 608) ∧ (∀ i, ‖(live (n + 1)).2 i - 19‖ ≤ eps ^ 2 /
        608) ∧
      E n ≤ (cap n) ^ 2 := by
    induction n with
    | zero =>
      have hold : OldLayerBounds (u 0) (v 0) (2 * K / eps) (15 * K) := by
        rw [hError₀.1, hError₀.2]
        exact zero_old_layer (by positivity) (by positivity)
      refine ⟨⟨_, _, hold⟩, zero_incoming_link h eps z u v hh.le he (hCapPos 0).le
        hError₀.1 hError₁.1 hError₀.2 hError₁.2, ?_, ?_, ?_⟩
      · intro i
        change ‖(u₀.layer 0).2 i - 19‖ ≤ eps ^ 2 / 608
        rw [hinit.1]
        exact hweakRef 0 i
      · intro i
        change ‖(u₀.layer 1).2 i - 19‖ ≤ eps ^ 2 / 608
        rw [hinit.2]
        exact hweakRef 1 i
      · dsimp only [E]
        rw [live_relative_energy_init h eps z live ref hinit.1 hinit.2]
        exact sq_nonneg _
    | succ n ih =>
      have hlt : n < N := by omega
      obtain ⟨⟨_, _, hold⟩, hin, hw₀, hw₁, hprev⟩ := ih hlt.le
      have hmid := incoming_old_layer hin
      have hKs := (hcapWindow n hlt.le).trans hsmall
      have hKD := hD.trans (mul_le_mul_of_nonneg_left (hKcap n) (sq_nonneg eps))
      obtain ⟨hraw, _, _, hw₂⟩ := u₀.outgoing_neighbor_budget ref n carrier hh (hhe.trans he₁) he
        he₁
        (hCapPos n) hKs hKD (href n hlt) (hc (n + 2)) hPrep hRefFar hin
      have hs₀ := relative_link_summable_of_norms h eps z live ref n (sq_nonneg eps) hold hin
        (hm3 n) (hm3 (n + 1)) (fun i => (hw₀ i).trans (by nlinarith [sq_nonneg eps]))
        (fun i => (hw₁ i).trans (by nlinarith [sq_nonneg eps]))
      have hs₁ := relative_link_summable_of_norms h eps z live ref (n + 1) (sq_nonneg eps) hmid hraw
        (hm3 (n + 1)) (hm3 (n + 2)) (fun i => (hw₁ i).trans (by nlinarith [sq_nonneg eps]))
        (fun i => (hw₂ i).trans (by nlinarith [sq_nonneg eps]))
      have htimeK := htime n hlt
      have hmono := mul_le_mul_of_nonneg_left (hKcap n) (sq_nonneg eps)
      have htCap : MovingTemporalBudget h eps z ref n (cap n) A B :=
        ⟨htimeK.matterMeanThird, htimeK.matterMeanPointwise, htimeK.regulatorMeanPointwise,
          htimeK.matterCentering.mono hmono, fun i =>
            (htimeK.regulatorCentering i).trans
              (mul_le_mul_of_nonneg_left (hKcap n) (pow_nonneg he.le _)),
          htimeK.matterChange, htimeK.regulatorChange⟩
      have hd := u₀.moving_relative_work ref n eps z mu carrier hh he he₁ hhe hzGap
        (hCapPos n) hKs hKD hA hB (href n hlt) htCap (hc (n + 2)) hPrep hRefFar hin hs₀ hs₁
      have hStep : E (n + 1) - E n ≤ rate * tick * (cap n) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hKD
          (mul_nonneg (by positivity : 0 ≤ 5 * h) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100000)
            (hCapPos n).le))
        change E (n + 1) - E n ≤ _ at hd
        dsimp only [rate, tick, movingWorkRate]
        nlinarith only [hd, ht]
      have hecap : E (n + 1) ≤ (cap (n + 1)) ^ 2 := by
        have ht : 1 + rate * tick ≤ Real.exp (2 * (rate * tick)) := by
          linarith only [Real.add_one_le_exp (2 * (rate * tick)), mul_nonneg hRate hTick]
        calc
          _ ≤ (cap n) ^ 2 * (1 + rate * tick) := by nlinarith only [hprev, hStep]
          _ ≤ (cap n) ^ 2 * Real.exp (2 * (rate * tick)) := mul_le_mul_of_nonneg_left ht
            (sq_nonneg _)
          _ = _ := by
            rw [hcapStep, mul_pow, show 2 * (rate * tick) = rate * tick + rate * tick by ring,
              Real.exp_add]
            ring
      have hweak (j : ℕ) (hj : j ∈ ({n + 1, n + 2} : Finset ℕ)) (i : CubicSite) :
          ‖(ref j).2 i - 19 + v j i‖ ≤ eps ^ 2 / 608 := by
        rw [show (ref j).2 i - 19 + v j i = (live j).2 i - 19 by
          dsimp only [v, Launch.regulatorError, live]
          ring]
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hw₁ i
        · exact hw₂ i
      have hfnew := incoming_energy_controls_middle h eps z (fun j => (ref j).1)
        (fun j i => (ref j).2 i - 19) u v (n + 1) hh hhStep he he₁ carrier.unit hzPhase hzGap
          (hCapPos
          (n + 1)).le
        (fun j _ => ⟨(hA3 j).summable_power, Real.tsum_le_of_sum_le (fun i => pow_nonneg
          (norm_nonneg _) 3) (hA3 j).2⟩)
        hweak (fun j _ => hvf j) (huf (n + 2)) hmid.matter.summable_power hmid.matterBonds
          hmid.regulatorBonds
        hraw.matterIncrement.summable_power hraw.regulatorIncrement.summable_power hecap
      exact ⟨⟨_, _, hmid⟩, hfnew, hw₁, hw₂, hecap⟩
  intro n hn
  obtain ⟨_, hin, _, _, hE⟩ := hstate n hn
  have hcap := hcapWindow n hn
  exact ⟨incoming_budget_mono hh.le he (hCapPos n).le hcap hin,
    hE.trans (pow_le_pow_left₀ (hCapPos n).le hcap 2)⟩

end
end C19Madelung
