/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Periodic
public import TauCeti.Topology.Algebra.Group.Compact.Recurrence
public import Mathlib.Analysis.Complex.Circle

/- Source: https://github.com/gpartin/LeanQuantumRecurrenceDerivation/blob/d7d8ba377f49a0aa93cb296f8044cf5ae7b6f229/LeanQuantumRecurrenceDerivation/TauCetiRecurrence.lean (MIT upstream; new pool contribution under Apache 2.0). -/

/-! # Uniform spatial return from the independent compact-group theorem
The native finite-band phase roots belong to a compact product of circles.
Tau Ceti's independent uniform recurrence theorem supplies a bound independent
of the stable step and input packet. The same return tick simultaneously
reconstructs every transverse packet at every site and starting tick, not only
its overlap with its initial state. The result is confined to the prepared
finite, periodic free sector. -/

open Complex Filter C19SpeedLimit C19Core.CoarseGraining LeanDirac
open scoped Topology
@[expose] public section

namespace C19Recurrence
noncomputable section

/-- Uniform recurrence for *all* phase tuples from Tau Ceti's compact group
result, including an arbitrary strictly positive prescribed waiting time. -/
theorem tau_uniform_phase_return {ι : Type*} [Finite ι] {ε : ℝ} (he : 0 < ε)
    (N : ℕ) : ∃ B : ℕ, ∀ z : ι → Circle, ∃ n : ℕ,
      N < n ∧ n ≤ (N + 1) * B ∧ ∀ i, ‖(z i : ℂ)^n - 1‖ < ε := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set (ι → Circle) := {z | ∀ i, ‖(z i : ℂ) - 1‖ < ε}
  have hU : U ∈ 𝓝 (1 : ι → Circle) := by
    change ∀ᶠ z : ι → Circle in 𝓝 1, ∀ i, ‖(z i : ℂ) - 1‖ < ε
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun z : ι → Circle => ‖(z i : ℂ) - 1‖ := by fun_prop
    exact hc.continuousAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨B, hB⟩ := TauCeti.exists_forall_exists_pow_mem_of_mem_nhds_one hU
  refine ⟨B, fun z => ?_⟩
  obtain ⟨m, hm, hz⟩ := hB (z ^ (N+1))
  have hm' := Finset.mem_Icc.mp hm
  refine ⟨(N+1)*m, ?_, Nat.mul_le_mul_left _ hm'.2, fun i => ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_right _ hm'.1)
  · have hh := hz i
    simpa [Pi.pow_apply, pow_mul] using hh

/-- The actual stable native packet root lies on the unit circle. -/
theorem tau_packet_root_norm (L : ℕ) {h : ℝ} (hs : StableBand h)
    (j : PacketMode L) : ‖harmonicPhaseStep h (packetRates L j)‖ = 1 := by
  change ‖harmonicPhaseStep h (modalRate L j.1)‖ = 1
  rw [core_root_eq_exp hs.1.le ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L j.1))
    (stable_packet_modes L hs j)]
  simp

/-- Every stable native tick step supplies an actual tuple in the compact
phase group, without a fitted root or prescribed continuum frequency. -/
def nativeCircleTuple (L : ℕ) {h : ℝ} (hs : StableBand h) :
    PacketMode L → Circle := fun j =>
  ⟨harmonicPhaseStep h (packetRates L j), mem_sphere_zero_iff_norm.2
    (tau_packet_root_norm L hs j)⟩

private theorem tau_character_norm (L : ℕ) [NeZero L] (k x : PeriodicCubicSite L) :
    ‖torusChar L k x‖ = 1 := by
  change ‖ZMod.stdAddChar (∑ axis, k axis * x axis)‖ = 1
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Simultaneous control of all modes gives a literal pointwise return of a
whole native packet at *any* starting tick. The coefficient sum controls the
absolute field error without assuming normalization. -/
theorem packet_return_readout (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    {ε : ℝ} {n : ℕ} (hr : ∀ k : PacketMode L,
      ‖harmonicPhaseStep h (packetRates L k)^n - 1‖ < ε)
    (a : PacketMode L → ℂ) (t : ℕ) (j : Fin 2) (x : PeriodicCubicSite L) :
    ‖packet L h a (t+n) j x - packet L h a t j x‖ ≤ ε * ∑ k, ‖a (k,j)‖ := by
  unfold packet synthesis
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  let r := harmonicPhaseStep h (packetRates L (k,j))
  have hroot : ‖r‖ = 1 := tau_packet_root_norm L hs (k,j)
  change ‖torusChar L k x * (r^(t+n) * a (k,j)) -
    torusChar L k x * (r^t * a (k,j))‖ ≤ ε * ‖a (k,j)‖
  have hfactor : torusChar L k x * (r^(t+n) * a (k,j)) -
    torusChar L k x * (r^t * a (k,j)) =
    (torusChar L k x * r^t) * ((r^n - 1) * a (k,j)) := by
    rw [pow_add]
    ring
  rw [hfactor, norm_mul, norm_mul, norm_mul, tau_character_norm, norm_pow,
    hroot, one_pow, mul_one, one_mul]
  exact mul_le_mul_of_nonneg_right (hr (k,j)).le (norm_nonneg _)

/-- There is a finite bound independent of the native stable step and packet.
For each stable step, one common return delay works at every spatial point,
for both transverse components, at every initial tick and every packet. -/
theorem tau_uniform_native_return (L : ℕ) [NeZero L] {ε : ℝ} (he : 0 < ε)
    (N : ℕ) : ∃ B : ℕ, ∀ {h : ℝ}, StableBand h → ∃ n : ℕ,
      N < n ∧ n ≤ (N+1)*B ∧ ∀ (a : PacketMode L → ℂ) (t : ℕ)
        (j : Fin 2) (x : PeriodicCubicSite L),
      ‖packet L h a (t+n) j x - packet L h a t j x‖ ≤ ε * ∑ k, ‖a (k,j)‖ := by
  obtain ⟨B,hB⟩ := tau_uniform_phase_return (ι := PacketMode L) he N
  refine ⟨B, fun {h} hs => ?_⟩
  obtain ⟨n, hn, hb, hr⟩ := hB (nativeCircleTuple L hs)
  exact ⟨n, hn, hb, packet_return_readout L hs hr⟩

/-- The actual independently certified two-mode packet can be chosen, so the
return claim is not a consequence restricted to a zero field. -/
theorem tau_edge_return_witness {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ B : ℕ, ∃ h : ℝ, StableBand h ∧ ∑ k, normSq (edgePacket k) = 1 ∧
      ∃ n : ℕ, N < n ∧ n ≤ (N+1)*B ∧ ∀ (t : ℕ)
        (j : Fin 2) (x : PeriodicCubicSite 4),
      ‖packet 4 h edgePacket (t+n) j x - packet 4 h edgePacket t j x‖ ≤
        ε * ∑ k, ‖edgePacket (k,j)‖ := by
  obtain ⟨B,hB⟩ := tau_uniform_native_return 4 he N
  obtain ⟨h,hs,_⟩ := exists_band_tick_four_step
  obtain ⟨n,hn,hb,hr⟩ := hB hs
  exact ⟨B,h,hs,edgePacket_normalized,n,hn,hb,hr edgePacket⟩

end
end C19Recurrence
