/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Regimes

/-! # Obstructions, kill criteria, capstone

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only. Concrete
pairs below are witnesses inside the relations, not
physical values.

Obstructions proved, not hidden: one differential
fall cannot separate field, hesitance, and coupling
gap, because only their product enters; signed displacement
evolution is blind to a common coupling shift while
the Eötvös readout is not; one body's acceleration
cannot separate field from coupling; the Eötvös
readout alone cannot fix hesitance without the
couplings. Kill criteria are exact shapes: null
exactly at zero width or equal couplings, curvature
sign exactly coupling ordering, three-body closure,
field scaling of the differential with field
cancellation in the readout, width monotonicity, and
quadratic step growth of the deviation from null.
Mismatch kills, no refit.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

/-! ## Obstructions -/

theorem diffAccel_product_degeneracy
    (g h c1 c2 t : Rat) :
    diffAccel (t * g) h c1 c2
      = diffAccel g (t * h) c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem diffAccel_product_witness :
    diffAccel 2 (1 / 2) 1 0 = diffAccel 1 1 1 0
    ∧ (2 : Rat) ≠ 1 ∧ (1 / 2 : Rat) ≠ 1 := by
  refine ⟨?_, by grind, by grind⟩
  rw [diffAccel_eq, diffAccel_eq]
  grind

theorem separation_common_shift_blind
    (tau g h c1 c2 t d0 u0 : Rat) (n : Nat) :
    sepAt tau (diffAccel g h (c1 + t) (c2 + t)) d0 u0 n
      = sepAt tau (diffAccel g h c1 c2) d0 u0 n := by
  rw [diffAccel_common_shift]

theorem eotvos_common_shift_witness :
    eotvos 1 (1 / 2) 1 0 ≠ eotvos 1 (1 / 2) 2 1 := by
  unfold eotvos accel
  grind

theorem single_body_witness :
    accel 2 (1 / 2) 0 = accel 1 (1 / 2) 2
    ∧ (2 : Rat) ≠ 1 := by
  refine ⟨?_, by grind⟩
  unfold accel
  grind

theorem eotvos_alone_witness :
    eotvos 1 (1 / 2) 1 (-1) = eotvos 1 (1 / 4) 2 (-2)
    ∧ (1 / 2 : Rat) ≠ 1 / 4 := by
  refine ⟨?_, by grind⟩
  rw [eotvos_opposite_coupling (by grind),
    eotvos_opposite_coupling (by grind)]
  grind

theorem width_scale_witness :
    hesitance 2 2 = hesitance 1 1
    ∧ (2 : Rat) ≠ 1 := by
  refine ⟨?_, by grind⟩
  unfold hesitance
  grind

theorem separation_product_blind
    (tau d0 u0 : Rat) (n : Nat) :
    sepAt tau (diffAccel 2 (1 / 2) 1 0) d0 u0 n
      = sepAt tau (diffAccel 1 1 1 0) d0 u0 n := by
  rw [diffAccel_product_witness.1]

/-! ## Kill-criteria shapes -/

theorem deviation_step_cross
    (tau delta d0 u0 : Rat) (m n : Nat) :
    (sepAt tau delta d0 u0 n - sepAt tau 0 d0 u0 n)
        * (m * (m + 1))
      = (sepAt tau delta d0 u0 m
          - sepAt tau 0 d0 u0 m)
        * (n * (n + 1)) := by
  rw [sep_deviation_from_null, sep_deviation_from_null]
  grind

theorem rest_deviation_ratio
    {tau delta d0 : Rat} (htau : tau ≠ 0)
    (hdelta : delta ≠ 0) {m n : Nat} (hm : 0 < m) :
    (sepAt tau delta d0 0 n - d0)
        / (sepAt tau delta d0 0 m - d0)
      = (n * (n + 1)) / (m * (m + 1)) := by
  rw [sepAt_rest_closed, sepAt_rest_closed]
  have hm' : (m : Rat) ≠ 0 := by
    by_cases hc : (m : Rat) = 0
    · exfalso
      have h2 : m = 0 := by
        by_cases h3 : m = 0
        · exact h3
        · exfalso
          have h4 : (0:Rat) < m := by
            cases m with
            | zero => exact absurd rfl h3
            | succ k => exact nat_cast_pos_succ k
          grind
      omega
    · exact hc
  have hm1 : ((m : Rat) + 1) ≠ 0 := by
    have h2 := nat_cast_nonneg m
    grind
  grind

theorem kill_null_shape
    {g sigma H c1 c2 : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (hden : 0 < 2 + hesitance sigma H * (c1 + c2)) :
    eotvos g (hesitance sigma H) c1 c2 = 0
      ↔ sigma = 0 ∨ c1 = c2 :=
  (eotvos_null_condition hg hH hs hden).1

theorem kill_curvature_shape
    {tau g sigma H c1 c2 d0 u0 : Rat}
    (htau : 0 < tau) (hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma) (n : Nat) :
    0 < sepAt tau
          (diffAccel g (hesitance sigma H) c1 c2)
          d0 u0 (n + 2)
        - 2 * sepAt tau
            (diffAccel g (hesitance sigma H) c1 c2)
            d0 u0 (n + 1)
        + sepAt tau
            (diffAccel g (hesitance sigma H) c1 c2)
            d0 u0 n
    ↔ c2 < c1 := by
  rw [sep_second_diff_pos_iff (by grind)]
  exact diffAccel_pos_iff hg (hesitance_pos hs hH)

theorem kill_field_shape
    {g1 g2 h c1 c2 : Rat} (hg1 : g1 ≠ 0)
    (hg2 : g2 ≠ 0) (hh : h ≠ 0) (hc : c1 ≠ c2) :
    diffAccel g1 h c1 c2 / diffAccel g2 h c1 c2
      = g1 / g2
    ∧ eotvos g1 h c1 c2
      = eotvos g2 h c1 c2 := by
  refine ⟨diffAccel_field_ratio hg2 hh hc, ?_⟩
  rw [eotvos_formula hg1, eotvos_formula hg2]

theorem kill_three_body_shape
    (g h c1 c2 c3 : Rat) :
    diffAccel g h c1 c2 + diffAccel g h c2 c3
      = diffAccel g h c1 c3
    ∧ diffAccel g h c1 c2 * (c1 - c3)
      = diffAccel g h c1 c3 * (c1 - c2) :=
  ⟨diffAccel_three_body_add g h c1 c2 c3,
    diffAccel_three_body_cross g h c1 c2 c3⟩

/-! ## Main declarations: falsification -/

/-- Main: readout obstructions. One differential fall
sees only the field-hesitance-gap product, signed displacement
is blind to common coupling shifts that the Eötvös
readout sees, one body cannot separate field from
coupling, and the readout alone cannot fix hesitance
without couplings. -/
theorem readout_obstructions
    (tau d0 u0 : Rat) (n : Nat) :
    diffAccel 2 (1 / 2) 1 0 = diffAccel 1 1 1 0
    ∧ sepAt tau (diffAccel 2 (1 / 2) 1 0) d0 u0 n
      = sepAt tau (diffAccel 1 1 1 0) d0 u0 n
    ∧ (∀ g h c1 c2 t : Rat,
        sepAt tau (diffAccel g h (c1 + t) (c2 + t))
            d0 u0 n
          = sepAt tau (diffAccel g h c1 c2) d0 u0 n)
    ∧ eotvos 1 (1 / 2) 1 0 ≠ eotvos 1 (1 / 2) 2 1
    ∧ accel 2 (1 / 2) 0 = accel 1 (1 / 2) 2
    ∧ eotvos 1 (1 / 2) 1 (-1)
      = eotvos 1 (1 / 4) 2 (-2) := by
  refine ⟨diffAccel_product_witness.1,
    separation_product_blind tau d0 u0 n, ?_,
    eotvos_common_shift_witness,
    single_body_witness.1, eotvos_alone_witness.1⟩
  intro g h c1 c2 t
  exact separation_common_shift_blind
    tau g h c1 c2 t d0 u0 n

/-- Main: exact kill criteria. Null exactly at zero
width or equal couplings, curvature sign exactly
coupling ordering, three-body closure and cross
condition, differential field scaling with readout
field cancellation, and quadratic step growth of the
deviation from null. Mismatch kills, no refit. -/
theorem falsification_kill_criteria
    {tau g sigma H c1 c2 c3 d0 u0 : Rat}
    (htau : 0 < tau) (hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma)
    (hden : 0 < 2 + hesitance sigma H * (c1 + c2))
    (n : Nat) :
    (eotvos g (hesitance sigma H) c1 c2 = 0
      ↔ sigma = 0 ∨ c1 = c2)
    ∧ (0 < sepAt tau
            (diffAccel g (hesitance sigma H) c1 c2)
            d0 u0 (n + 2)
          - 2 * sepAt tau
              (diffAccel g (hesitance sigma H) c1 c2)
              d0 u0 (n + 1)
          + sepAt tau
              (diffAccel g (hesitance sigma H) c1 c2)
              d0 u0 n
      ↔ c2 < c1)
    ∧ diffAccel g (hesitance sigma H) c1 c2
        + diffAccel g (hesitance sigma H) c2 c3
      = diffAccel g (hesitance sigma H) c1 c3
    ∧ (∀ t : Rat, t ≠ 0
        → eotvos (t * g) (hesitance sigma H) c1 c2
          = eotvos g (hesitance sigma H) c1 c2)
    ∧ (∀ m : Nat,
        (sepAt tau
              (diffAccel g (hesitance sigma H) c1 c2)
              d0 u0 n
            - sepAt tau 0 d0 u0 n)
            * (m * (m + 1))
          = (sepAt tau
                (diffAccel g (hesitance sigma H) c1 c2)
                d0 u0 m
              - sepAt tau 0 d0 u0 m)
            * (n * (n + 1))) := by
  refine ⟨kill_null_shape hg hH (by grind) hden,
    kill_curvature_shape htau hg hH hs n,
    diffAccel_three_body_add g _ c1 c2 c3, ?_, ?_⟩
  · intro t ht
    exact eotvos_field_cancel (by grind) ht
  · intro m
    exact deviation_step_cross tau _ d0 u0 m n

/-- Main capstone: exact universality at zero width,
closed-form pair evolution with exact curvature,
driven coupling attainment of any signed displacement target,
eventual exceedance under nonzero differential
acceleration, readout saturation inside unit
magnitude at unit couplings, and the product
obstruction. Candidate only. -/
theorem capstone_equivalence_principle_interface
    {tau g sigma H c1 c2 d0 u0 target : Rat}
    (htau : 0 < tau) (hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma)
    (hc : c2 < c1) (hsum : 0 < c1 + c2)
    (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hc2 : 0 ≤ c2) (hc2' : c2 ≤ 1)
    {n : Nat} (hn : 0 < n) :
    eotvos g (hesitance 0 H) c1 c2 = 0
    ∧ 0 < eotvos g (hesitance sigma H) c1 c2
    ∧ sepAt tau
          (diffAccel g (hesitance sigma H) c1 c2)
          d0 u0 n
        = d0 + n * tau * u0
          + tau * tau
            * diffAccel g (hesitance sigma H) c1 c2
            * (n * (n + 1) / 2)
    ∧ sepAt tau
          (diffAccel g (hesitance sigma H)
            (c2 + driveDelta tau d0 u0 target n
              / (g * hesitance sigma H))
            c2)
          d0 u0 n = target
    ∧ (∀ B : Rat, ∃ m : Nat,
        B < sepAt tau
          (diffAccel g (hesitance sigma H) c1 c2)
          d0 u0 m)
    ∧ absR (eotvos g (hesitance sigma H) c1 c2) < 1
    ∧ diffAccel 2 (1 / 2) 1 0 = diffAccel 1 1 1 0 := by
  have hg' : g ≠ 0 := by grind
  have hh : hesitance sigma H ≠ 0 := by
    intro hc0
    have h2 := (hesitance_eq_zero_iff hH
      (by grind)).mp hc0
    grind
  have hdelta : 0 < diffAccel g
      (hesitance sigma H) c1 c2 :=
    (diffAccel_pos_iff hg
      (hesitance_pos hs hH)).mpr hc
  refine ⟨(width_zero_universality g H c1 c2 hg').1,
    ?_, sepAt_closed tau _ d0 u0 n,
    driven_coupling_attains hg' hh (by grind) hn,
    ?_,
    (eotvos_bound_saturation hg hH hs hc hsum
      hc1 hc1' hc2 hc2').1,
    diffAccel_product_witness.1⟩
  · exact (eotvos_bound_saturation hg hH hs hc hsum
      hc1 hc1' hc2 hc2').2.2.2.2
  · intro B
    exact sepAt_eventually_gt htau hdelta B
