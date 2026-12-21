/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon015Reconstruction

/-! A uniform finite-time transfer bound and an obstruction at initial time. -/

@[expose] public section
namespace KleinGordonFormal
noncomputable section

/-- Neither initial phase needs a Fourier representation. -/
theorem tail_stability (dt E T : ℝ) (n : ℕ) (p q : ScalarPhase)
    (hd : 0 ≤ dt) (h1 : dt ≤ 1) (he : 0 ≤ E) (time : n * dt ≤ T)
    (start : PhaseErrorBound p q E) :
    PhaseErrorBound (nativePhaseEvolution dt p n) (nativePhaseEvolution dt q n)
      (Real.exp ((forceLipschitz + 1) * T) * E) := by
  have hb := general_phase_iteration_bound dt E 0
    (nativePhaseEvolution dt p) (nativePhaseEvolution dt q)
    (fun _ _ => 0) hd h1 he le_rfl (fun _ => rfl) (fun _ => rfl)
    start (fun _ _ => by simp) n
  apply phaseErrorBound_mono hb
  simpa using iterationError_finite_time_bound dt E 0 T n hd he le_rfl time

/-- The position and staggered velocity of an arbitrary perturbation of an
approximant cost at most the amplified initial tail at every physical point. -/
theorem transfer (dt E T h L M : ℝ) (n : ℕ) (p q ref : ScalarPhase)
    (hd : 0 ≤ dt) (h1 : dt ≤ 1) (he : 0 ≤ E) (time : n * dt ≤ T)
    (start : PhaseErrorBound p q E)
    (approximation : PhaseErrorBound ref (nativePhaseEvolution dt p n) M)
    (hh : 0 < h) (hl : 0 ≤ L)
    (r : Reference h L ref.position) (s : Reference h L ref.velocity)
    (x : Location) :
    let budget := M + L * (3 * h) + Real.exp ((forceLipschitz + 1) * T) * E
    |r.value x - (nativePhaseEvolution dt q n).position (cell h x)| ≤ budget ∧
    |s.value x - (nativePhaseEvolution dt q n).velocity (cell h x)| ≤ budget := by
  have hb := tail_stability dt E T n p q hd h1 he time start
  exact ⟨(abs_sub_le _ ((nativePhaseEvolution dt p n).position (cell h x)) _).trans
    (add_le_add (reconstruction_error hh hl r approximation.1 x) (hb.1 _)),
    (abs_sub_le _ ((nativePhaseEvolution dt p n).velocity (cell h x)) _).trans
    (add_le_add (reconstruction_error hh hl s approximation.2 x) (hb.2 _))⟩

/-- Unit position at the origin with vanishing velocity. -/
def spike : ScalarPhase :=
  ⟨fun i => if i = (0,0,0) then 1 else 0, fun _ => 0⟩

theorem spike_bounded : PhaseBound spike 1 := by
  constructor
  · intro i
    simp [spike]
    split <;> norm_num
  · intro i
    simp [spike]

/-- The same single-site initial condition has a unit discrepancy between
two arbitrarily fine piecewise constant reconstructions in a fixed box. -/
theorem spike_gap (h : ℝ) (hh : 0 < h) (small : h ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      spike.position (cell h (x, 0, 0)) = 1 ∧
      spike.position (cell (h / 2) (x, 0, 0)) = 0 := by
  refine ⟨h/2, by positivity, by linarith, ?_, ?_⟩
  · have ht : h/2/h = 1/2 := by field_simp
    norm_num [spike,cell,ht]
  · have ht : h/2/(h/2) = 1 := div_self (by positivity)
    norm_num [spike,cell,ht]

/-- Even on the unit segment and at the initial layer there is no common
uniform limit for all sufficiently fine scales. -/
theorem no_uniform_spike_limit (f : ℝ → ℝ) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
       ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
       |spike.position (cell h (x, 0, 0)) - f x| < 1 / 2 := by
  rintro ⟨δ, hd, close⟩
  let h := min δ 1
  have hp : 0 < h := lt_min hd one_pos
  have hs : h ≤ δ := min_le_left _ _
  obtain ⟨x,hx,h1,a,b⟩ := spike_gap h hp (min_le_right _ _)
  have c := close h hp hs x hx h1
  have d := close (h/2) (by positivity) (by linarith) x hx h1
  rw [a,abs_lt] at c
  rw [b,abs_lt] at d
  linarith

end
end KleinGordonFormal
