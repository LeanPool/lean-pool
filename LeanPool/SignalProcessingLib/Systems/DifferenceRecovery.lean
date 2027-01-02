/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Examples
public import LeanPool.SignalProcessingLib.Signals.Decay

/-!
# What information does a first difference discard?

On two-sided sequences the ambiguity is exactly a constant offset. A known
reference sample or a vanishing tail fixes it. In particular, equal first
differences identify any two finite-energy inputs. This is an injectivity
result and gives no bound on an inverse operator.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter
open scoped Topology

variable {V : Type*} {x y : DTSignal V}

/-- On the whole integer axis first differences identify a signal up to a constant. -/
theorem firstDifference_eq_iff [AddCommGroup V] :
    firstDifference x = firstDifference y ↔ ∃ c : V, ∀ n : ℤ, x n - y n = c := by
  constructor
  · intro he
    have hp : Function.Periodic (fun n => x n - y n) 1 := by
      intro n
      have h : x (n + 1) - x n = y (n + 1) - y n := by
        simpa only [firstDifference, add_sub_cancel_right] using congrFun he (n + 1)
      exact sub_eq_sub_iff_sub_eq_sub.mp h
    refine ⟨x 0 - y 0, fun n => ?_⟩
    simpa using hp.zsmul n 0
  · rintro ⟨c, hc⟩
    funext n
    exact sub_eq_sub_iff_sub_eq_sub.mp ((hc n).trans (hc (n - 1)).symm)

/-- A single reference value fixes the missing offset. -/
theorem eq_of_firstDifference_eq_of_anchor [AddCommGroup V]
    (he : firstDifference x = firstDifference y) {n : ℤ} (hn : x n = y n) : x = y := by
  obtain ⟨c, hc⟩ := firstDifference_eq_iff.mp he
  have hz : c = 0 := (hc n).symm.trans (sub_eq_zero.mpr hn)
  exact funext fun k => sub_eq_zero.mp ((hc k).trans hz)

/-- Agreement of the tails in the limit is another way to fix the missing offset. -/
theorem eq_of_firstDifference_eq_of_limit [NormedAddCommGroup V]
    (he : firstDifference x = firstDifference y) {v : V}
    (hx : Tendsto x atTop (𝓝 v)) (hy : Tendsto y atTop (𝓝 v)) : x = y := by
  obtain ⟨c, hc⟩ := firstDifference_eq_iff.mp he
  have h : Tendsto (fun _ : ℤ => c) atTop (𝓝 (v - v)) := by
    simpa only [hc] using hx.sub hy
  rw [sub_self] at h
  have hz : c = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact funext fun k => sub_eq_zero.mp ((hc k).trans hz)

/-- The two-sided first-difference operator is injective on finite-energy inputs. -/
theorem firstDifference_injOn_finiteEnergy [NormedAddCommGroup V] :
    Set.InjOn (firstDifference : System ℤ V) {z | ∃ E, HasDTEnergy z E} := by
  rintro u ⟨A, hu⟩ v ⟨B, hv⟩ he
  exact eq_of_firstDifference_eq_of_limit he (hu.tendsto_zero.mono_left atTop_le_cofinite)
    (hv.tendsto_zero.mono_left atTop_le_cofinite)

end SignalProcessingLib
