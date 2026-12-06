/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ComplexDynamics.EquicontinuousBounded
public import LeanPool.EremenkosConjecture.ComplexDynamics.Trapping

/-! # Equicontinuous Iterates -/

@[expose] public section

open Set Metric Function Filter
open scoped Topology Uniformity

namespace ComplexDynamics

/-- An eventually uniformly bounded family of entire functions is
equicontinuous as a family of sphere-valued maps on a smaller closed disc. -/
theorem equicontinuousOn_spherical_of_eventually_bounded_on_ball
    {F : ℕ → ℂ → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hf : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ z ∈ ball a r, ‖F n z‖ ≤ M) :
    EquicontinuousOn (fun n z => (F n z : RiemannSphere))
      (closedBall a (r / 2)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let K := closedBall a (r / 2)
  have htail : EquicontinuousOn (fun n z => (F (n + N) z : RiemannSphere)) K :=
    equicontinuousOn_spherical_of_bounded_on_ball hr hM
      (fun n => hf (n + N))
      (fun n z hz => hN (n + N) (Nat.le_add_left _ _) z hz)
  have hhead : EquicontinuousOn (fun i : Fin N => (fun z => (F i z : RiemannSphere))) K :=
    equicontinuousOn_finite.mpr fun i =>
      (OnePoint.continuous_coe.comp (hf i).continuous).continuousOn
  intro x hx V hV
  have hTail := htail x hx V hV
  have hHead := hhead x hx V hV
  filter_upwards [hTail, hHead] with y hyTail hyHead n
  by_cases hn : n < N
  · exact hyHead ⟨n, hn⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    subst n
    simpa only [Nat.add_comm N k] using hyTail k

/-- An entire function with a bounded invariant open region is locally
equicontinuous at every point whose orbit eventually enters that region. -/
theorem exists_equicontinuous_neighbourhood_of_iterate_mem_bounded_invariant
    {f : ℂ → ℂ} (hf : IsEntire f) {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hi : MapsTo f U U)
    {z : ℂ} {N : ℕ} (hz : (f^[N]) z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      EquicontinuousOn (fun n w => ((f^[n]) w : RiemannSphere)) V := by
  have hpre : IsOpen ((f^[N]) ⁻¹' U) := hU.preimage (hf.continuous.iterate N)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre z hz
  obtain ⟨M, hM, hbound⟩ := hb.exists_pos_norm_le
  have ht : ∀ᶠ n : ℕ in atTop, ∀ w ∈ ball z r, ‖(f^[n]) w‖ ≤ M := by
    filter_upwards [eventually_ge_atTop N] with n hn w hw
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hbound _ (hi.iterate k (hball hw))
  have heq := equicontinuousOn_spherical_of_eventually_bounded_on_ball hr hM
    (fun n => hf.iterate n) ht
  exact ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr),
    heq.mono ball_subset_closedBall⟩

end ComplexDynamics
