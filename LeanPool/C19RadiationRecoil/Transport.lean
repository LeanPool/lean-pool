/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Wide

/-! # Time-integrated matter transport on the live coupled lattice -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac LeanGauge.Matter C19Core.CoarseGraining
open scoped BigOperators
noncomputable section

section Finite

variable {S E : Type} [Fintype S] [Fintype E]

/-- First moment of the native time-link charge in a declared position chart.
The factor of the positive time step makes the launch charge equal to one. -/
def chargeMoment (h : ℝ) (x : S → ℝ) (old now : State S) : ℝ :=
  ∑ i, x i * (h * charge h old now i)

/-- Signed sum of the charge crossing directed action bonds in a chart. -/
def chargeTransfer (x : S → ℝ) (b : E → Bond S) (q : State S) : ℝ :=
  ∑ e, (x (b e).target - x (b e).source) * flux q (b e)

private theorem sum_point (x : S → ℝ) (i : S) :
    ∑ j, x j * point j i = x i := by
  classical
  simp only [point, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem sum_outward (x : S → ℝ) (b : E → Bond S) (q : State S) :
    ∑ i, x i * outward q b i = -chargeTransfer x b q := by
  classical
  simp only [outward, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_point,
    chargeTransfer, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem moment_step (h : ℝ) (hh : h ≠ 0) (x : S → ℝ) (b : E → Bond S)
    (p q : State S) :
    chargeMoment h x q (LeanGauge.advance h b p q) - chargeMoment h x p q =
      h ^ 2 * chargeTransfer x b q := by
  have localChange (i : S) :
      h * charge h q (LeanGauge.advance h b p q) i - h * charge h p q i =
      -(h ^ 2 * outward q b i) := by
    have c := continuity h hh p q (LeanGauge.advance h b p q) b rfl i
    have c' := (div_eq_iff hh).mp (eq_neg_of_add_eq_zero_left c)
    linear_combination h * c'
  simp only [chargeMoment, ← Finset.sum_sub_distrib, ← mul_sub, localChange, mul_neg,
    Finset.sum_neg_distrib]
  calc
    -(∑ i, x i * (h ^ 2 * outward q b i)) =
        -(h ^ 2 * ∑ i, x i * outward q b i) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_outward]; ring

/-- Accumulated material motion over a window equals the weighted flux
through all native directed bonds during that window. -/
theorem moment_window (h : ℝ) (hh : h ≠ 0) (x : S → ℝ) (b : E → Bond S)
    (p q : State S) (start count : ℕ) :
    let L := layers (LeanGauge.advance h b) p q
    chargeMoment h x (L (start + count)).1 (L (start + count)).2 -
      chargeMoment h x (L start).1 (L start).2 =
      h ^ 2 * ∑ k ∈ Finset.range count, chargeTransfer x b (L (start + k)).2 := by
  let L := layers (LeanGauge.advance h b) p q
  let F := fun n => chargeMoment h x (L (start + n)).1 (L (start + n)).2
  change F count - F 0 = _
  rw [← Finset.sum_range_sub F count, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact moment_step h hh x b (L (start + k)).1 (L (start + k)).2

end Finite

variable {N : ℕ} [NeZero N]

/-- The exact action history of the widened illuminated or control launch. -/
def history (N : ℕ) [NeZero N] (lit : Bool) (dir : ℝ) (n : ℕ) :
    State (ZMod N) × State (ZMod N) :=
  layers (step dt) (launch N lit true dir) (launch N lit false dir) n

omit [NeZero N] in
theorem launch_charge (lit old : Bool) (dir : ℝ) :
    (launch N lit old dir).psi = fun z => if z = 0 then
      vec (if old then 1 - Complex.I else 1) 0 0 else 0 := rfl

theorem rescaled_charge_conserved (lit : Bool) (dir : ℝ) (n : ℕ) :
    ∑ z, dt * charge dt (history N lit dir n).1 (history N lit dir n).2 z = 1 := by
  induction n with
  | zero =>
      have site (z : ZMod N) :
          dt * charge dt (launch N lit true dir) (launch N lit false dir) z =
          if z = 0 then 1 else 0 := by
        have hh (x : ℝ) : dt * (x / dt) = x := by field_simp [dt_pos.ne']
        simp only [charge, hh, launch_charge]
        by_cases hz : z = 0 <;>
          simp [hz, vec, cross, Fin.sum_univ_three]
      simp only [history, layers, site, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ k hk =>
      simp only [history, layers] at hk ⊢
      simp only [← Finset.mul_sum] at hk ⊢
      unfold step
      rw [total_charge dt dt_pos.ne' _ _ _ (c19Bond (geometry N)) rfl]
      exact hk

theorem moment_mirror (h : ℝ) (x : ZMod N → ℝ) (odd : ∀ z, x (-z) = -x z)
    (p q : State (ZMod N)) :
    chargeMoment h x (mirror p) (mirror q) = -chargeMoment h x p q := by
  change ∑ i, x i * (h * charge h p q (-i)) = _
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun i => x i * (h * charge h p q (-i)))]
  simp [odd, chargeMoment, Finset.sum_neg_distrib]

theorem mirror_history (lit : Bool) (dir : ℝ) (n : ℕ) :
    layers (step dt) (mirror (launch N lit true dir)) (mirror (launch N lit false dir)) n =
      (mirror (history N lit dir n).1, mirror (history N lit dir n).2) :=
  layers_reflect (step dt) mirror (mirror_step dt) _ _ n

omit [NeZero N] in
theorem no_pulse_mirror_launch (old : Bool) (dir : ℝ) :
    mirror (launch N false old dir) = launch N false old dir := by
  apply state_ext <;> funext z
  · simp [mirror, launch, stateOfLayer, sampleAt, neg_eq_zero]
  · simp [mirror, launch, stateOfLayer, sampleAt]

theorem no_pulse_moment_zero (dir : ℝ) (n : ℕ) (x : ZMod N → ℝ)
    (odd : ∀ z, x (-z) = -x z) :
    chargeMoment dt x (history N false dir n).1 (history N false dir n).2 = 0 := by
  have e := mirror_history (N := N) false dir n
  rw [no_pulse_mirror_launch, no_pulse_mirror_launch] at e
  have ep : (history N false dir n).1 = mirror (history N false dir n).1 :=
    congrArg Prod.fst e
  have eq : (history N false dir n).2 = mirror (history N false dir n).2 :=
    congrArg Prod.snd e
  have m := moment_mirror dt x odd (history N false dir n).1 (history N false dir n).2
  rw [← ep, ← eq] at m
  linarith

theorem reflected_window (lit : Bool) (dir : ℝ) (start count : ℕ) (x : ZMod N → ℝ)
    (odd : ∀ z, x (-z) = -x z) :
    let L := layers (step dt) (mirror (launch N lit true dir)) (mirror (launch N lit false dir))
    let H := history N lit dir
    chargeMoment dt x (L (start + count)).1 (L (start + count)).2 -
        chargeMoment dt x (L start).1 (L start).2 =
      -(chargeMoment dt x (H (start + count)).1 (H (start + count)).2 -
        chargeMoment dt x (H start).1 (H start).2) := by
  dsimp only
  rw [mirror_history, mirror_history, moment_mirror dt x odd, moment_mirror dt x odd]
  ring

end
end RadiationPressure.Wide
