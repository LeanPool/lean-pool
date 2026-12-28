/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.LinkSummability
public import LeanPool.SchrodingerPoissonConvergence.SlowLiveWork

/-! # Native continuation for a standing reference on a fixed slow window -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter Finset Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- A resolution-independent amplification constant for the absolute
    compensated work on one link. -/
def standingWorkRate (A : ℝ) : ℝ := (4771 + 190 * A) * 100000 ^ 2 + 500000

/-- Start at the two prepared standing layers. Under quantitative reference
    bounds alone, all the native links on a fixed positive slow interval
    re-enter the same coercive energy range. Both native fields remain live. -/
theorem standing_live_slow_window (h eps : ℝ) (z w : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hw : ‖w‖ = 1) (hh : 0 < h) (hhStep : h ≤ 1 / 32) (he : 0 < eps) (he₁ : eps ≤ 1) (hhe : h ≤ eps)
    (hzPhase : 1 / 2 ≤ z.re) (hzGap : 4 * h ≤ |z.im|)
    (p c : Profile CubicSite) (N : ℕ) {K D A T : ℝ}
    (hK : 0 < K) (hD : D ≤ eps ^ 2 * K) (hA : 1 ≤ A)
    (hwindow : (N : ℝ) * (h * eps ^ 2) ≤ T)
    (hsmall : K * Real.exp (standingWorkRate A * T) ≤ eps ^ 2 / 2000000)
    (hp : SpatialBound 3 p (eps / 4864)) (hc : ∀ i, ‖c i - 19‖ ≤ eps ^ 2 / 1216)
    (hpFar : Tendsto p cofinite (𝓝 0)) (hcFar : Tendsto c cofinite (𝓝 19))
    (hphase : ‖w - z‖ ≤ h * eps ^ 2 * A) :
    let live := standingLive h w p c
    let ref := standingReference w p c
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    (∀ n < N, SlowSpatialReference h eps ref n D) →
    (∀ n < N, SpatialBound 2 (fun i => centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n +
      1)).1 i)
      (eps ^ 2 * K)) →
    ∀ n ≤ N, IncomingEnergyBounds h eps z u v n (K * Real.exp (standingWorkRate A * T)) ∧
      liveRelativeEnergy h eps z live ref n ≤ (K * Real.exp (standingWorkRate A * T)) ^ 2 := by
  intro live ref u v href hcenter
  let E := liveRelativeEnergy h eps z live ref
  let rate := standingWorkRate A
  let tick := h * eps ^ 2
  let cap (n : ℕ) := K * Real.exp (rate * ((n : ℝ) * tick))
  have hRate : 0 ≤ rate := by
    have ha : 0 ≤ A := by linarith only [hA]
    dsimp only [rate, standingWorkRate]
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
  have hinit : live 0 = ref 0 ∧ live 1 = ref 1 := standing_live_initial_layers h w p c
  have hError₀ : u 0 = 0 ∧ v 0 = 0 := by
    constructor <;> funext i <;> simp [u, v, hinit.1]
  have hError₁ : u 1 = 0 ∧ v 1 = 0 := by
    constructor <;> funext i <;> simp [u, v, hinit.2]
  have hrf (j : ℕ) : Tendsto (ref j).1 cofinite (𝓝 0) := by
    change Tendsto (fun i => w ^ j * p i) cofinite (𝓝 0)
    simpa only [mul_zero] using hpFar.const_mul (w ^ j)
  have hlf (j : ℕ) : Tendsto (live j).1 cofinite (𝓝 0) ∧ Tendsto (live j).2 cofinite (𝓝 19) := by
    have hp1 : Tendsto (phaseScale w p) cofinite (𝓝 0) := by
      change Tendsto (fun i => w * p i) cofinite (𝓝 0)
      simpa only [mul_zero] using hpFar.const_mul w
    exact live_quiet_far_field h p c (phaseScale w p) c hpFar hcFar hp1 hcFar j
  have huf (j : ℕ) : Tendsto (u j) cofinite (𝓝 0) := by
    simpa only [u, sub_self] using (hlf j).1.sub (hrf j)
  have hvf (j : ℕ) : Tendsto (v j) cofinite (𝓝 0) := by
    simpa only [v, ref, standingReference, sub_self] using (hlf j).2.sub hcFar
  have hA3 (j : ℕ) : SpatialBound 3 (ref j).1 (eps / 4864) := by
    change SpatialBound 3 (fun i => w ^ j * p i) (eps / 4864)
    simpa only [norm_pow, hw, one_pow, one_mul] using hp.mul_const (w ^ j)
  have hm3 (j : ℕ) : SpatialBound 3 (ref j).1 eps := (hA3 j).mono (by linarith only [he])
  have hpε : SpatialBound 3 p eps := hp.mono (by linarith only [he])
  have hweakRef (i : CubicSite) : ‖c i - 19‖ ≤ eps ^ 2 / 608 :=
    (hc i).trans (div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by norm_num))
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
        rw [hinit.1]
        exact hweakRef i
      · intro i
        change ‖(live 1).2 i - 19‖ ≤ _
        rw [hinit.2]
        exact hweakRef i
      · dsimp only [E]
        rw [live_relative_energy_init h eps z live ref hinit.1 hinit.2]
        exact sq_nonneg _
    | succ n ih =>
      have hlt : n < N := by omega
      obtain ⟨⟨_, _, hold⟩, hin, hw₀, hw₁, hprev⟩ := ih hlt.le
      have hmid := incoming_old_layer hin
      have hKs := (hcapWindow n hlt.le).trans hsmall
      have hKD := hD.trans (mul_le_mul_of_nonneg_left (hKcap n) (sq_nonneg eps))
      obtain ⟨hraw, hw₂⟩ := slow_outgoing_admissible h eps z mu carrier hh (hhe.trans he₁) he he₁
        p c (phaseScale w p) c ref n (hCapPos n) hKs hKD (href n hlt) hc hin (huf (n + 1)) (hvf (n
          + 1))
        (huf (n + 2)) (hvf (n + 2))
      have hs₀ := relative_link_summable_of_norms h eps z live ref n (sq_nonneg eps) hold hin
        (hm3 n) (hm3 (n + 1)) (fun i => (hw₀ i).trans (by nlinarith [sq_nonneg eps]))
        (fun i => (hw₁ i).trans (by nlinarith [sq_nonneg eps]))
      have hs₁ := relative_link_summable_of_norms h eps z live ref (n + 1) (sq_nonneg eps) hmid hraw
        (hm3 (n + 1)) (hm3 (n + 2)) (fun i => (hw₁ i).trans (by nlinarith [sq_nonneg eps]))
        (fun i => (hw₂ i).trans (by nlinarith [sq_nonneg eps]))
      have hcShift := (hcenter n hlt).mono (mul_le_mul_of_nonneg_left (hKcap n) (sq_nonneg eps))
      obtain ⟨_, _, _, hWork⟩ := standing_live_work h eps z w mu carrier hw hh he he₁ hhe hzGap p
        c n
        (hCapPos n) hKs hKD hA hpε hc hphase (href n hlt) hcShift hin
        (huf (n + 1)) (hvf (n + 1)) (huf (n + 2)) (hvf (n + 2))
      have hd := hWork hs₀ hs₁
      have hStep : E (n + 1) - E n ≤ rate * tick * (cap n) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hKD
          (mul_nonneg (by positivity : 0 ≤ 5 * h) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100000)
            (hCapPos n).le))
        change E (n + 1) - E n ≤ _ at hd
        dsimp only [rate, tick, standingWorkRate]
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
        rw [show (ref j).2 i - 19 + v j i = (live j).2 i - 19 by dsimp only [v]; ring]
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hw₁ i
        · exact hw₂ i
      have hfnew := incoming_energy_controls_middle h eps z (fun j => (ref j).1)
        (fun j i => (ref j).2 i - 19) u v (n + 1) hh hhStep he he₁ carrier.unit hzPhase hzGap
          (hCapPos (n + 1)).le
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
end C19SchrodingerPoisson
