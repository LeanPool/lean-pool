/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Basic
public import LeanPool.OrbitalDecayInterface.Evolution

/-! # Orbital decay interface: attainment

Width attains every rate tolerance and every lifetime
target, the quartic eventually falls below every target,
exact arrival at coalescence is characterized with a
no-arrival witness, and driven width, coefficient, and
quartic targets are attained uniquely.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known orbital
decay relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.OrbitalDecayInterface

public section


theorem rate_below_tolerance {k H tol : Rat} (hk : 0 < k)
    (hH : 0 < H) (htol : 0 < tol) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ rate k H sigma < tol := by
  refine ⟨H * (k / tol), by
    exact Rat.mul_nonneg (by grind)
      (div_nonneg_of_nonneg_of_pos (by grind) htol), ?_⟩
  have heq : rate k H (H * (k / tol))
      = k * H / (H + H * (k / tol)) := by
    unfold rate soft
    have e3 : H + H * (k / tol) ≠ 0 := by
      have h1 : 0 < H * (k / tol) :=
        Rat.mul_pos hH (div_pos_of_pos_of_pos hk htol)
      grind
    grind
  rw [heq, Rat.div_lt_iff (by
    have h1 : 0 < H * (k / tol) :=
      Rat.mul_pos hH (div_pos_of_pos_of_pos hk htol)
    grind : (0 : Rat) < H + H * (k / tol))]
  have e2 : tol ≠ 0 := by grind
  have h1 : tol * (H * (k / tol)) = H * k := by grind
  have hpos : 0 < tol * H := Rat.mul_pos htol hH
  grind

theorem lifetime_above_target {q k H T : Rat} (hq : 0 < q)
    (hk : 0 < k) (hH : 0 < H) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ T < lifetime q k H sigma := by
  refine ⟨absR (critWidth q k H T) + H, by
    have := absR_nonneg (critWidth q k H T); grind, ?_⟩
  have hc : critWidth q k H T < absR (critWidth q k H T) + H := by
    have h1 := le_absR (critWidth q k H T); grind
  have hat := lifetime_at_critWidth (q := q) (k := k) (H := H)
    (T := T) hq hk hH
  have hdiff := lifetime_sub_lifetime (q := q) (k := k) (H := H)
    (s1 := critWidth q k H T)
    (s2 := absR (critWidth q k H T) + H) hk hH
  have hpos : 0 < q * (absR (critWidth q k H T) + H
      - critWidth q k H T) / (k * H) :=
    div_pos_of_pos_of_pos (Rat.mul_pos hq (by grind))
      (Rat.mul_pos hk hH)
  grind

/-- Main: tolerance attainment exact. -/
theorem tolerance_attainment {q0 k H sigma tol T target : Rat}
    (hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma)
    (htol : 0 < tol) :
    (∃ s : Rat, 0 ≤ s ∧ rate k H s < tol)
    ∧ (∃ s : Rat, 0 ≤ s ∧ T < lifetime q0 k H s)
    ∧ (∃ n : Nat, quarticIter q0 k H sigma n < target)
    ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0) := by
  exact ⟨rate_below_tolerance hk hH htol,
    lifetime_above_target hq hk hH,
    quartic_eventually_below hk hH hs,
    quartic_crossing hk hH hs⟩

/-- Main: exact arrival at coalescence characterized;
arrival is not guaranteed, with an explicit witness. -/
theorem finite_arrival_obstruction {q0 k H sigma : Rat}
    (hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (∀ n : Nat, quarticIter q0 k H sigma n = 0
        ↔ q0 = (n : Rat) * rate k H sigma)
    ∧ (∀ n : Nat, quarticIter q0 k H sigma n = 0
        ↔ (n : Rat) = lifetime q0 k H sigma)
    ∧ (∀ n : Nat, quarticIter 1 2 1 0 n ≠ 0) := by
  refine ⟨fun n => ?_, fun n => quarticIter_eq_zero_iff hq hk hH hs n,
    fun n => ?_⟩
  · rw [quarticIter_closed]; constructor <;> intro h <;> grind
  · rw [quarticIter_closed]
    have hrate : rate 2 1 0 = 2 := by
      unfold rate soft; grind
    rw [hrate]
    intro h
    have hcast := nat_cast_nonneg n
    by_cases hn : n = 0
    · rw [hn] at h; grind
    · have hpos : (1 : Rat) ≤ n := by
        cases n with
        | zero => omega
        | succ m =>
          have hc : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by simp
          have hm := nat_cast_nonneg m
          grind
      grind

/-- Main: driven targets attained uniquely. -/
theorem driven_attainment {q k H T y : Rat}
    (hq : 0 < q) (hk : 0 < k) (hH : 0 < H)
    (hT : sharpLifetime q k < T) (hy : 0 < y) (hyk : y < k) :
    (∃ s : Rat, 0 ≤ s ∧ lifetime q k H s = T
      ∧ ∀ s2 : Rat, 0 ≤ s2 → lifetime q k H s2 = T → s2 = s)
    ∧ (∃ s : Rat, 0 ≤ s ∧ rate k H s = y
      ∧ ∀ s2 : Rat, 0 ≤ s2 → rate k H s2 = y → s2 = s)
    ∧ (∃ kk : Rat, rate kk H (critWidth q k H T) = y
      ∧ ∀ kk2 : Rat, rate kk2 H (critWidth q k H T) = y
          → kk2 = kk)
    ∧ (∃ qq : Rat, lifetime qq k H (critWidth q k H T) = T
      ∧ ∀ qq2 : Rat, lifetime qq2 k H (critWidth q k H T) = T
          → qq2 = qq) := by
  have hc := critWidth_pos_of_target hq hk hH hT
  have hat := lifetime_at_critWidth (q := q) (k := k) (H := H)
    (T := T) hq hk hH
  have hrec := recoveredSigma_pos_of_rate_lt hk hH hy hyk
  refine ⟨⟨critWidth q k H T, by grind, hat, fun s2 hs2 h => ?_⟩,
    ⟨recoveredSigma k H y, by grind, rate_recoveredSigma hk hH hy,
      fun s2 hs2 h => ?_⟩,
    ⟨recoveredCoeff H (critWidth q k H T) y,
      rate_recoveredCoeff hH (by grind), fun kk2 h => ?_⟩,
    ⟨recoveredQuartic k H (critWidth q k H T) T,
      lifetime_recoveredQuartic hk hH (by grind), fun qq2 h => ?_⟩⟩
  · exact lifetime_inj_width hq hk hH hs2 (by grind) (by rw [h, hat])
  · have e := recoveredSigma_rate (k := k) (H := H) (sigma := s2)
      hk hH hs2
    rw [h] at e; exact e.symm
  · have e := recoveredCoeff_rate (k := kk2) (H := H)
      (sigma := critWidth q k H T) hH (by grind)
    rw [h] at e; exact e.symm
  · have e := recoveredQuartic_lifetime (q := qq2) (k := k) (H := H)
      (sigma := critWidth q k H T) hk hH (by grind)
    rw [h] at e; exact e.symm

