/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Decay
public import LeanPool.SignalProcessingLib.Systems.TimeMaps
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Integer changes of sampling rate

Decimation reads one congruence class. Expansion by zero insertion places the
original sequence on a sublattice. No interpolation or antialias filter is implicit.
-/

@[expose] public section

namespace SignalProcessingLib

variable {V : Type*} {k : ℤ}

/-- Retain the samples at multiples of `k`. -/
def decimate (k : ℤ) : System ℤ V := timeMap (fun n => k * n)

/-- Insert zeros away from multiples of `k`. The intended rate factor is positive. -/
def expandZeros [Zero V] (k : ℤ) : System ℤ V :=
  fun x n => if k ∣ n then x (n / k) else 0

theorem decimate_shift (k d : ℤ) (x : DTSignal V) :
    decimate k (shift (k * d) x) = shift d (decimate k x) := by
  funext n
  simp [decimate, timeMap, shift, mul_sub]

theorem decimate_sample (k : ℤ) (τ : ℝ) (x : CTSignal V) :
    decimate k (sample τ x) = sample (k * τ) x := by
  funext n
  simp only [decimate, timeMap, sample, Int.cast_mul, mul_assoc, mul_left_comm]

theorem decimate_periodic (k : ℤ) {x : DTSignal V} {p : ℤ} (h : Function.Periodic x p) :
    Function.Periodic (decimate k x) p := by
  intro n
  simp only [decimate, timeMap, mul_add]
  exact h.zsmul k _

theorem not_recoverable_decimate [Nontrivial V] (hk : 1 < k) :
    ¬ Recoverable (decimate k : System ℤ V) := by
  rw [decimate, recoverable_timeMap_iff]
  intro h
  obtain ⟨n, hn⟩ := h 1
  have hd : k ∣ 1 := ⟨n, hn.symm⟩
  exact hk.not_ge (Int.le_of_dvd (by decide) hd)

section Expansion

variable [Zero V] {x : DTSignal V}

theorem expandZeros_mul (hk : k ≠ 0) (x : DTSignal V) (n : ℤ) :
    expandZeros k x (k * n) = x n := by
  rw [expandZeros, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hk]

theorem decimate_expandZeros (hk : k ≠ 0) (x : DTSignal V) :
    decimate k (expandZeros k x) = x :=
  funext (expandZeros_mul hk x)

theorem recoverable_expandZeros (hk : k ≠ 0) : Recoverable (expandZeros k : System ℤ V) :=
  ⟨decimate k, decimate_expandZeros hk⟩

theorem expandZeros_decimate (hk : k ≠ 0) (x : DTSignal V) (n : ℤ) :
    expandZeros k (decimate k x) n = if k ∣ n then x n else 0 := by
  by_cases hn : k ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [expandZeros_mul hk, ite_eq_left (dvd_mul_right _ _)]
    rfl
  · simp [expandZeros, hn]

theorem periodic_expandZeros_iff (hk : k ≠ 0) (hx : x ≠ 0) (N : ℤ) :
    Function.Periodic (expandZeros k x) N ↔ ∃ p : ℤ, N = k * p ∧ Function.Periodic x p := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, x n ≠ 0 := by
      by_contra! hz
      exact hx (funext hz)
    have hd : k ∣ k * n + N := by
      by_contra hd
      have he := h (k * n)
      rw [expandZeros_mul hk, expandZeros, ite_eq_right hd] at he
      exact hn he.symm
    obtain ⟨p, rfl⟩ := (dvd_add_right (dvd_mul_right k n)).mp hd
    refine ⟨p, rfl, fun j => ?_⟩
    have he := h (k * j)
    rwa [← mul_add, expandZeros_mul hk, expandZeros_mul hk] at he
  · rintro ⟨p, rfl, hp⟩ n
    by_cases hn : k ∣ n
    · obtain ⟨j, rfl⟩ := hn
      rw [← mul_add, expandZeros_mul hk, expandZeros_mul hk, hp]
    · have hn' : ¬ k ∣ n + k * p := by rwa [dvd_add_left (dvd_mul_right k p)]
      simp [expandZeros, hn, hn']

theorem fundamentalPeriod_expandZeros (hk : 0 < k) (hx : x ≠ 0) {p : ℤ}
    (hp : FundamentalPeriod x p) : FundamentalPeriod (expandZeros k x) (k * p) := by
  refine ⟨mul_pos hk hp.1, (periodic_expandZeros_iff hk.ne' hx _).mpr ⟨p, rfl, hp.2.1⟩, ?_⟩
  intro N hn he
  obtain ⟨q, rfl, hq⟩ := (periodic_expandZeros_iff hk.ne' hx N).mp he
  exact mul_le_mul_of_nonneg_left (hp.2.2 q (pos_of_mul_pos_right hn hk.le) hq) hk.le

end Expansion

section Energy

variable [NormedAddCommGroup V] {x : DTSignal V} {E : ℝ}

theorem HasDTEnergy.expand_zeros (h : HasDTEnergy x E) (hk : k ≠ 0) :
    HasDTEnergy (expandZeros k x) E := by
  have hinj : Function.Injective (fun n : ℤ => k * n) := fun _ _ he => mul_left_cancel₀ hk he
  unfold HasDTEnergy
  apply (hinj.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, expandZeros_mul hk, HasDTEnergy] using h
  · intro n hn
    have hd : ¬ k ∣ n := fun ⟨m, he⟩ => hn ⟨m, he.symm⟩
    simp [expandZeros, hd]

theorem HasDTEnergy.decimated (h : HasDTEnergy x E) (hk : k ≠ 0) :
    ∃ F ≤ E, HasDTEnergy (decimate k x) F := by
  have hs : HasSum (fun n => ‖x n‖ ^ 2) E := h
  have hinj : Function.Injective (fun n : ℤ => k * n) := fun _ _ he => mul_left_cancel₀ hk he
  refine ⟨_, ?_, (hs.summable.comp_injective hinj).hasSum⟩
  rw [← hs.tsum_eq]
  exact tsum_comp_le_tsum_of_inj hs.summable (fun _ => sq_nonneg _) hinj

end Energy

end SignalProcessingLib
