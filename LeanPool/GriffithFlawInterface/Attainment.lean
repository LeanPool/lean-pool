/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.GriffithFlawInterface.Evolution
public import LeanPool.GriffithFlawInterface.Interval

/-! # Attainment and obstruction

Every tolerance is attained: supercritical orbits
exceed any bound and subcritical orbits fall below
any level in finite steps, and stress scaling drives
critical width below any positive tolerance or above
any bound. Exact finite arrival at critical width is
obstructed from any different start. Driven margin,
critical-stress-squared, and slope targets are
attained uniquely inside their true feasible ranges,
existence and uniqueness stated separately; driven
energy targets are characterized exactly by a
rational-square condition, so most energy levels
below the barrier are not attained at any rational
width unless the deficit over drive is a square. -/

namespace LeanPool.GriffithFlawInterface

public section

theorem orbit_exceeds {lam crit a0 B : Rat} (hlam : 0 < lam)
    (h0 : crit < a0) : ∃ n : Nat, B < crackOrbit lam crit a0 n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - crit) / (lam * (a0 - crit)))
  refine ⟨n, ?_⟩
  have hpos : (0 : Rat) < lam * (a0 - crit) :=
    Rat.mul_pos hlam (by grind)
  have h1 : B - crit < n * (lam * (a0 - crit)) :=
    (Rat.div_lt_iff hpos).mp hn
  have h2 : (1 + (n : Rat) * lam) * (a0 - crit)
      ≤ (1 + lam) ^ n * (a0 - crit) :=
    Rat.mul_le_mul_of_nonneg_right (bernoulli (by grind) n)
      (by grind)
  rw [orbit_eq]
  grind

theorem orbit_below {lam crit a0 eps : Rat} (hlam : 0 < lam)
    (h0 : a0 < crit) :
    ∃ n : Nat, crackOrbit lam crit a0 n < eps := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((crit - eps) / (lam * (crit - a0)))
  refine ⟨n, ?_⟩
  have hpos : (0 : Rat) < lam * (crit - a0) :=
    Rat.mul_pos hlam (by grind)
  have h1 : crit - eps < n * (lam * (crit - a0)) :=
    (Rat.div_lt_iff hpos).mp hn
  have h2 : (1 + (n : Rat) * lam) * (crit - a0)
      ≤ (1 + lam) ^ n * (crit - a0) :=
    Rat.mul_le_mul_of_nonneg_right (bernoulli (by grind) n)
      (by grind)
  rw [orbit_eq]
  grind

theorem critWidth_nat_stress {s E g : Rat} {n : Nat}
    (hn : (n : Rat) ≠ 0) :
    critWidth (n * s) E g = critWidth s E g / (n : Rat) ^ 2 := by
  unfold critWidth
  have h1 : (n : Rat) ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos hn)
  grind

theorem critWidth_div_nat_stress {s E g : Rat} {n : Nat}
    (hn : (n : Rat) ≠ 0) :
    critWidth (s / n) E g = (n : Rat) ^ 2 * critWidth s E g := by
  unfold critWidth
  have h1 : (n : Rat) ^ 2 ≠ 0 := ne_zero_of_pos (sq_pos hn)
  grind

theorem crit_below_eps {s E g eps : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) (heps : 0 < eps) :
    ∃ n : Nat, 0 < n ∧ critWidth (n * s) E g < eps := by
  obtain ⟨n, hn⟩ := exists_nat_gt (critWidth s E g / eps)
  have hcrit := critWidth_pos hs hE hg
  have hn0 : (0 : Rat) < n := by
    have h : (0 : Rat) < critWidth s E g / eps :=
      div_pos_of_pos hcrit heps
    grind
  refine ⟨n, by
    by_cases h : n = 0
    · rw [h] at hn0; grind
    · omega, ?_⟩
  rw [critWidth_nat_stress (ne_zero_of_pos hn0)]
  have hn1 : (1 : Rat) ≤ n := by
    by_cases h : n = 0
    · rw [h] at hn0; grind
    · have h2 : (((n - 1 + 1 : Nat)) : Rat)
          = ((n - 1 : Nat) : Rat) + 1 := by simp
      have h3 : n - 1 + 1 = n := by omega
      rw [h3] at h2
      have h4 := nat_cast_nonneg (n - 1)
      grind
  have hsq : (n : Rat) ≤ (n : Rat) ^ 2 := by
    have h := Rat.mul_le_mul_of_nonneg_left hn1 (show (0 : Rat) ≤ (n : Rat) by grind)
    grind
  have hle : critWidth s E g / (n : Rat) ^ 2
      ≤ critWidth s E g / n :=
    div_anti hcrit hn0 (sq_pos (ne_zero_of_pos hn0)) hsq
  have hlt : critWidth s E g / (n : Rat) < eps := by
    rw [Rat.div_lt_iff hn0]
    have h := (Rat.div_lt_iff heps).mp hn
    grind
  grind

theorem crit_above_bound {s E g B : Rat} (hs : 0 < s)
    (hE : 0 < E) (hg : 0 < g) :
    ∃ n : Nat, 0 < n ∧ B < critWidth (s / n) E g := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / critWidth s E g)
  have hcrit := critWidth_pos hs hE hg
  by_cases hn0 : n = 0
  · refine ⟨1, by omega, ?_⟩
    rw [hn0] at hn
    have h1 : B / critWidth s E g < 0 := by grind
    have h2 : B < 0 := by
      have h3 := (Rat.div_lt_iff hcrit).mp h1
      grind
    have h4 : critWidth (s / (1 : Nat)) E g
        = critWidth s E g := by
      rw [critWidth_div_nat_stress (by grind)]; grind
    rw [h4]; grind
  · have hnpos : (0 : Rat) < n := by
      have h := nat_cast_nonneg n
      by_cases h2 : (n : Rat) = 0
      · exfalso
        have h3 : n = 0 := by
          by_cases h4 : n = 0
          · exact h4
          · have h5 : (1 : Rat) ≤ n := by
              have h6 : (((n - 1 + 1 : Nat)) : Rat)
                  = ((n - 1 : Nat) : Rat) + 1 := by simp
              have h7 : n - 1 + 1 = n := by omega
              rw [h7] at h6
              have h8 := nat_cast_nonneg (n - 1)
              grind
            grind
        exact hn0 h3
      · grind
    refine ⟨n, by omega, ?_⟩
    rw [critWidth_div_nat_stress (ne_zero_of_pos hnpos)]
    have hn1 : (1 : Rat) ≤ n := by
      have h6 : (((n - 1 + 1 : Nat)) : Rat)
          = ((n - 1 : Nat) : Rat) + 1 := by simp
      have h7 : n - 1 + 1 = n := by omega
      rw [h7] at h6
      have h8 := nat_cast_nonneg (n - 1)
      grind
    have hsq : (n : Rat) ≤ (n : Rat) ^ 2 := by
      have h := Rat.mul_le_mul_of_nonneg_left hn1 (show (0 : Rat) ≤ (n : Rat) by grind)
      grind
    have h1 : B < n * critWidth s E g :=
      (Rat.div_lt_iff hcrit).mp hn
    have h2 : (n : Rat) * critWidth s E g
        ≤ (n : Rat) ^ 2 * critWidth s E g :=
      Rat.mul_le_mul_of_nonneg_right hsq (by grind)
    grind

theorem energy_zero_iff {s E g a : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    energy s E g a = 0 ↔ a = 0 ∨ a = 2 * critWidth s E g := by
  have hd := drive_pos hs hE
  have hfac : energy s E g a = a * (2 * g - drive s E * a) := by
    unfold energy; grind
  rw [hfac]
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h2 : 2 * g - drive s E * a = 0 := by
        by_cases hc : 2 * g - drive s E * a = 0
        · exact hc
        · exfalso
          exact mul_ne_zero_rat ha hc h
      have h3 := drive_mul_critWidth (g := g) hs hE
      have h4 : drive s E * a
          = drive s E * (2 * critWidth s E g) := by grind
      have h5 := congrArg (fun x => x / drive s E) h4
      grind
  · rintro (rfl | rfl)
    · grind
    · have h3 := drive_mul_critWidth (g := g) hs hE
      grind

theorem driven_margin {s E g t : Rat}
    (ht : t ≤ critWidth s E g) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ margin s E g sigma = t
      ∧ ∀ w : Rat, margin s E g w = t → w = sigma :=
  ⟨critWidth s E g - t, by grind, by unfold margin; grind,
    fun w hw => by
      have h : margin s E g w
          = margin s E g (critWidth s E g - t) := by
        rw [hw]; unfold margin; grind
      exact margin_injective h⟩

theorem driven_critStressSq {E g r : Rat} (hE : 0 < E)
    (hg : 0 < g) (hr : 0 < r) :
    ∃ sigma : Rat, 0 < sigma ∧ critStressSq E g sigma = r
      ∧ ∀ w : Rat, 0 < w → critStressSq E g w = r
        → w = sigma :=
  ⟨recSigma E g r, recSigma_pos hE hg hr,
    critStressSq_recSigma hE hg hr,
    fun w hw hwr => critStressSq_injective hE hg hw
      (recSigma_pos hE hg hr) (by rw [hwr,
        critStressSq_recSigma hE hg hr])⟩

theorem driven_slope {s E g t : Rat} (hs : 0 < s)
    (hE : 0 < E) (ht : t ≤ 2 * g) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ slope s E g sigma = t
      ∧ ∀ w : Rat, slope s E g w = t → w = sigma := by
  have hd := drive_pos hs hE
  refine ⟨(g - t / 2) / drive s E, ?_, ?_, fun w hw => ?_⟩
  · apply div_nonneg_of_nonneg _ hd
    grind
  · unfold slope
    have h1 : drive s E ≠ 0 := ne_zero_of_pos hd
    grind
  · apply slope_injective hs hE
    rw [hw]
    unfold slope
    have h1 : drive s E ≠ 0 := ne_zero_of_pos hd
    grind

theorem driven_energy_square {s E g y : Rat} (hs : 0 < s)
    (hE : 0 < E) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ energy s E g sigma = y)
      ↔ ∃ d : Rat, d ^ 2 = (barrier s E g - y) / drive s E
        ∧ (0 ≤ critWidth s E g + d
          ∨ 0 ≤ critWidth s E g - d) := by
  have hd := drive_pos hs hE
  constructor
  · rintro ⟨sigma, hsg, hy⟩
    refine ⟨sigma - critWidth s E g, ?_, Or.inl (by grind)⟩
    rw [energy_eq_barrier_sub hs hE] at hy
    have h1 : drive s E ≠ 0 := ne_zero_of_pos hd
    grind
  · rintro ⟨d, hd2, hcase⟩
    have henergy : ∀ sigma : Rat,
        (sigma - critWidth s E g) ^ 2 = d ^ 2
        → energy s E g sigma = y := by
      intro sigma hsig
      rw [energy_eq_barrier_sub hs hE, hsig, hd2]
      have h1 : drive s E ≠ 0 := ne_zero_of_pos hd
      grind
    rcases hcase with h | h
    · exact ⟨critWidth s E g + d, h,
        henergy _ (by grind)⟩
    · exact ⟨critWidth s E g - d, h,
        henergy _ (by grind)⟩

/-! ## Main declarations -/

theorem tolerance_attainment :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hlam : 0 < lam),
    (critWidth s E g < a0 → ∀ B : Rat, ∃ n : Nat,
        B < crackOrbit lam (critWidth s E g) a0 n) ∧
    (a0 < critWidth s E g → ∀ eps : Rat, ∃ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n < eps) ∧
    (∀ eps : Rat, 0 < eps → ∃ n : Nat, 0 < n
        ∧ critWidth (n * s) E g < eps) ∧
    (∀ B : Rat, ∃ n : Nat, 0 < n
        ∧ B < critWidth (s / n) E g) := by
  intro s E g lam a0 hs hE hg hlam
  exact ⟨fun h B => orbit_exceeds hlam h,
    fun h eps => orbit_below hlam h,
    fun eps heps => crit_below_eps hs hE hg heps,
    fun B => crit_above_bound hs hE hg⟩

theorem finite_arrival_obstruction :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hlam : 0 < lam),
    (a0 ≠ critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          ≠ critWidth s E g) ∧
    (∀ a : Rat, slope s E g a = 0
        ↔ a = critWidth s E g) ∧
    (∀ a : Rat, energy s E g a = barrier s E g
        ↔ a = critWidth s E g) ∧
    (∀ a : Rat, energy s E g a = 0
        ↔ a = 0 ∨ a = 2 * critWidth s E g) ∧
    (∀ a : Rat, energy s E g a ≤ barrier s E g) ∧
    (∀ r : Rat, r ≤ 0 → ∀ sigma : Rat, 0 < sigma
        → critStressSq E g sigma ≠ r) := by
  intro s E g lam a0 hs hE hg hlam
  refine ⟨fun h n => orbit_ne_crit hlam h n,
    fun a => slope_zero_iff hs hE,
    fun a => energy_eq_barrier_iff hs hE,
    fun a => energy_zero_iff hs hE,
    fun a => energy_le_barrier hs hE,
    fun r hr sigma hsg h => ?_⟩
  have hpos := critStressSq_pos hE hg hsg
  grind

theorem driven_attainment :
    ∀ {s E g : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g),
    (∀ t : Rat, t ≤ critWidth s E g → ∃ sigma : Rat,
        0 ≤ sigma ∧ margin s E g sigma = t
        ∧ ∀ w : Rat, margin s E g w = t → w = sigma) ∧
    (∀ r : Rat, 0 < r → ∃ sigma : Rat, 0 < sigma
        ∧ critStressSq E g sigma = r
        ∧ ∀ w : Rat, 0 < w → critStressSq E g w = r
          → w = sigma) ∧
    (∀ t : Rat, t ≤ 2 * g → ∃ sigma : Rat, 0 ≤ sigma
        ∧ slope s E g sigma = t
        ∧ ∀ w : Rat, slope s E g w = t → w = sigma) ∧
    (∀ y : Rat, (∃ sigma : Rat, 0 ≤ sigma
        ∧ energy s E g sigma = y)
        ↔ ∃ d : Rat, d ^ 2 = (barrier s E g - y) / drive s E
          ∧ (0 ≤ critWidth s E g + d
            ∨ 0 ≤ critWidth s E g - d)) ∧
    (∀ y : Rat, barrier s E g < y → ∀ sigma : Rat,
        energy s E g sigma ≠ y) := by
  intro s E g hs hE hg
  refine ⟨fun t ht => driven_margin ht,
    fun r hr => driven_critStressSq hE hg hr,
    fun t ht => driven_slope hs hE ht,
    fun y => driven_energy_square hs hE,
    fun y hy sigma h => ?_⟩
  have hle := energy_le_barrier (g := g) (a := sigma) hs hE
  grind

/-- A positive critical-stress-squared target can be attained by a positive
width within the specimen precisely when it is at least the boundary readout. -/
theorem specimen_stress_target_iff :
    ∀ {E g H r : Rat} (_hE : 0 < E) (_hg : 0 < g) (_hH : 0 < H) (_hr : 0 < r),
      (∃ w : Rat, 0 < w ∧ w ≤ H ∧ critStressSq E g w = r) ↔
        critStressSq E g H ≤ r := by
  intro E g H r hE hg hH hr
  constructor
  · rintro ⟨w, hw, hwH, rfl⟩
    exact div_anti (Rat.mul_pos hg hE) hw hH hwH
  · intro bound
    have widthPositive := recSigma_pos hE hg hr
    have boundaryPositive := critStressSq_pos hE hg hH
    have widthBound := div_anti (Rat.mul_pos hg hE) boundaryPositive hr bound
    change recSigma E g r ≤ recSigma E g (critStressSq E g H) at widthBound
    rw [recSigma_critStressSq hE hg hH] at widthBound
    exact ⟨recSigma E g r, widthPositive, widthBound, critStressSq_recSigma hE hg hr⟩

end

end GriffithFlawInterface

end LeanPool
