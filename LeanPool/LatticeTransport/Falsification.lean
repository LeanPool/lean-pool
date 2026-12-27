/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Dispersion

/-! # Falsification and capstone

Candidate model only. Claims only what Lean proves.

Each headline result is stated as a kill criterion: an observation that
would refute the model, the support assumption, or the stable-coupling
claim, with no wiggle room. A signal beyond the cone, an energy jump not
equal to the boundary flux, a squared group velocity above one in the band,
or a positive discriminant inside the band each kill a named part of the
claim. The coupling itself is identified by the front amplitude, so it
cannot be retuned after the fact to absorb a failure. Credit fences are in
`Basic`. -/

namespace LeanPool.LatticeTransport

public section

theorem coupling_identified_by_front (c : Rat) :
    evolve c (fun _ => 0) (deltaAt 0) 2 1 = c := by
  have h := front_amplitude c 1; grind

theorem coupling_eq_of_front_eq {c d : Rat}
    (h : evolve c (fun _ => 0) (deltaAt 0) 2 1
      = evolve d (fun _ => 0) (deltaAt 0) 2 1) :
    c = d := by
  rw [coupling_identified_by_front,
    coupling_identified_by_front] at h
  exact h

theorem numeric_quarter_coupling :
    groupVelSq (1 / 4) 0 = 1 / 4
      ∧ disc (1 / 4) 4 = -3
      ∧ freqSinSq (1 / 4) 1 = 1 / 4
      ∧ (0 : Rat) ≤ 1 / 4 ∧ (1 : Rat) / 4 ≤ 1 := by
  unfold groupVelSq disc freqSinSq
  refine ⟨by grind, by grind, by grind, by grind,
    by grind⟩

theorem numeric_unit_coupling :
    disc 1 4 = 0
      ∧ ∀ A : Rat, A < 1 → groupVelSq 1 A = 1 := by
  refine ⟨by unfold disc; grind,
    fun A hA => groupVelSq_one_coupling hA⟩

theorem numeric_double_coupling :
    disc 2 4 = 32 ∧ (1 : Rat) < 4 * 2 - 3
      ∧ freqSinSq 2 1 = 2 := by
  unfold disc freqSinSq
  refine ⟨by grind, by grind, by grind⟩

/-- Main: kill criteria. Each clause is a contrapositive of a proved headline,
so each is exactly as strong as the result it tests. -/
theorem falsification_kill_criteria {c : Rat}
    {u : Nat → Nat → Rat} {a b t x N : Nat}
    {A κ : Rat} :
    (u t x ≠ 0 → b + t < x →
        ¬Sol c u ∨ ¬SupportedRight (u 0) b
          ∨ ¬SupportedRight (u 1) b)
      ∧ (u t x ≠ 0 → x + t < a →
          ¬Sol c u ∨ ¬SupportedLeft (u 0) a
            ∨ ¬SupportedLeft (u 1) a)
      ∧ (1 ≤ N →
          energy c u (t + 1) N - energy c u t N
            ≠ flux c u t N →
          ¬Sol c u)
      ∧ (0 ≤ A → A < 1 → 1 < groupVelSq c A →
          ¬(0 < c ∧ c ≤ 1))
      ∧ (0 ≤ κ → κ ≤ 4 → 0 < disc c κ →
          c < 0 ∨ 1 < c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hne hx
    by_cases hu : Sol c u
    · by_cases h0 : SupportedRight (u 0) b
      · by_cases h1 : SupportedRight (u 1) b
        · exact absurd
            (finite_speed_right hu h0 h1 t x hx) hne
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h0)
    · exact Or.inl hu
  · intro hne hx
    by_cases hu : Sol c u
    · by_cases h0 : SupportedLeft (u 0) a
      · by_cases h1 : SupportedLeft (u 1) a
        · exact absurd
            (finite_speed_left hu h0 h1 t x hx) hne
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h0)
    · exact Or.inl hu
  · intro hN hne hu
    exact hne (energy_flux_identity hu t N hN)
  · intro hA0 hA1 hgt ⟨hc0, hc1⟩
    have h := (group_velocity_bound hc0 hc1 hA0
      hA1).2.2.1
    grind
  · intro hκ0 hκ4 hpos
    by_cases hc : c < 0 ∨ 1 < c
    · exact hc
    · have hstable : 0 ≤ c ∧ c ≤ 1 := by
        constructor <;> grind
      have h := ((stability_threshold c).mpr hstable)
        κ hκ0 hκ4
      grind

/-- Main: capstone. For a stable coupling the model has finite speed one with
sharp front, exact segment energy balance with nonnegative energy, squared
group velocity at most `c`, and oscillatory band; outside the stable range
the checkerboard grows by an explicit factor. Candidate only: whether a
physical lattice realizes this update, and at what coupling, remains open
and is exactly what the kill criteria test. -/
theorem capstone_lattice_transport {c : Rat}
    {u : Nat → Nat → Rat} (hu : Sol c u)
    {a b : Nat}
    (h0r : SupportedRight (u 0) b)
    (h1r : SupportedRight (u 1) b)
    (h0l : SupportedLeft (u 0) a)
    (h1l : SupportedLeft (u 1) a) :
    (∀ t x, (b + t < x → u t x = 0)
        ∧ (x + t < a → u t x = 0))
      ∧ (∀ t N, 1 ≤ N →
          energy c u (t + 1) N - energy c u t N
            = flux c u t N)
      ∧ ((0 ≤ c ∧ c ≤ 1) →
          (∀ t N, 1 ≤ N → 0 ≤ energy c u t N)
            ∧ (∀ κ : Rat, 0 ≤ κ → κ ≤ 4 →
                disc c κ ≤ 0)
            ∧ (∀ A : Rat, 0 < c → 0 ≤ A → A < 1 →
                groupVelSq c A ≤ c))
      ∧ ((c < 0 ∨ 1 < c) →
          ∃ r : Rat, 1 < r
            ∧ ∀ t, r ^ t
                ≤ genSeq (r + 1) 1 1 (t + 1))
      ∧ (c ≠ 0 → ∀ t,
          evolve c (fun _ => 0) (deltaAt 0) (t + 1) t
            = c ^ t
            ∧ evolve c (fun _ => 0) (deltaAt 0)
                (t + 1) t ≠ 0) := by
  refine ⟨fun t x =>
      finite_speed hu h0r h1r h0l h1l t x,
    fun t N hN => energy_flux_identity hu t N hN,
    ?_, ?_, ?_⟩
  · intro hstable
    refine ⟨fun t N hN =>
        (energy_nonneg_stable hstable.1 hstable.2
          u t N hN).1,
      (stability_threshold c).mpr hstable, ?_⟩
    intro A hc0 hA0 hA1
    exact (group_velocity_bound hc0 hstable.2 hA0
      hA1).2.1
  · intro hc
    obtain ⟨r, hr, hpow, -⟩ :=
      checkerboard_growth_outside hc
    exact ⟨r, hr, hpow⟩
  · intro hc t
    exact ⟨(front_sharp hc t).1,
      (front_sharp hc t).2.1⟩
end

end LeanPool.LatticeTransport
