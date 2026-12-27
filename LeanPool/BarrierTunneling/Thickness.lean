/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BarrierTunneling.Decay

/-!
# Barrier tunnelling: thickness for a target

Candidate model only. Claims only what Lean proves.

How thick must the barrier be to suppress transmission
below a target `eps`? Three answers, in increasing
sharpness. Existence: for every `eps > 0` some
thickness works, proved from Bernoulli's inequality
and the Archimedean property of `Rat`, with no
logarithm and no real numbers. Minimality: there is a
least such thickness, every greater thickness also
works, and every smaller one fails; the set of working
thicknesses is exactly an upward ray. Exact
thresholds: for concrete decay factors the least
thickness is computed exactly and the threshold is an
if-and-only-if in `n`, by monotonicity against the two
neighbouring values. The decay factor is declared;
these are statements about the declared model.
-/

namespace LeanPool.BarrierTunneling

public section

/-! ## Bernoulli and Archimedean inputs -/

theorem nat_cast_nonneg (n : Nat) :
    (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem nat_cast_add (n k : Nat) :
    (((n + k : Nat)) : Rat) = (n : Rat) + k := by
  induction k with
  | zero => grind
  | succ j ih =>
    have hstep : n + (j + 1) = (n + j) + 1 := by omega
    have h1 : (((n + j + 1 : Nat)) : Rat)
        = ((n + j : Nat) : Rat) + 1 := by simp
    have h2 : (((j + 1 : Nat)) : Rat)
        = (j : Rat) + 1 := by simp
    rw [hstep, h1, ih, h2]
    grind

theorem bernoulli {d : Rat} (hd : 0 ≤ d) (n : Nat) :
    1 + n * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_eq]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    have hnn : (0 : Rat) ≤ k * d * d := by
      have hk : (0 : Rat) ≤ k := nat_cast_nonneg k
      have h1 := Rat.mul_nonneg hk hd
      exact Rat.mul_nonneg h1 hd
    have hmul := Rat.mul_le_mul_of_nonneg_right ih
      (show (0 : Rat) ≤ 1 + d by grind)
    grind

theorem exists_nat_gt (x : Rat) :
    ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat))
            ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int))
          = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Powers eventually beat any target -/

theorem pow_lt_target {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ n : Nat, q ^ n < eps := by
  -- Bernoulli applied to `1 / q = 1 + (1 - q) / q`
  -- bounds `q ^ n` by the reciprocal of a linear term.
  have hd : 0 < (1 - q) / q := by
    rw [Rat.lt_div_iff hq0]
    grind
  have hqd : q * (1 + (1 - q) / q) = 1 := by grind
  obtain ⟨n, hn⟩ :=
    exists_nat_gt ((1 / eps) / ((1 - q) / q))
  refine ⟨n + 1, ?_⟩
  have hbern := bernoulli
    (show (0 : Rat) ≤ ((1 - q) / q) by grind) (n + 1)
  have hprod : q ^ (n + 1)
      * (1 + ((1 - q) / q)) ^ (n + 1) = 1 := by
    rw [← mul_pow_eq, hqd, one_pow_eq]
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  have hn' : 1 / eps < ((n : Rat) + 1) * ((1 - q) / q) := by
    have h1 : (1 / eps) / ((1 - q) / q) < n := hn
    rw [Rat.div_lt_iff hd] at h1
    have h2 : (n : Rat) * ((1 - q) / q)
        ≤ ((n : Rat) + 1) * ((1 - q) / q) := by
      apply Rat.mul_le_mul_of_nonneg_right _ (by grind)
      grind
    grind
  have hbig : 1 / eps < (1 + ((1 - q) / q)) ^ (n + 1) := by
    rw [hcast] at hbern
    grind
  have hqpos : 0 < q ^ (n + 1) := pow_pos_of_pos hq0 _
  by_cases hlt : q ^ (n + 1) < eps
  · exact hlt
  · exfalso
    have hle : eps ≤ q ^ (n + 1) := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hle
      (show (0 : Rat) ≤ (1 + ((1 - q) / q)) ^ (n + 1) by
        exact pow_nonneg_of_nonneg (by grind) _)
    rw [hprod] at hmul
    have h1 : (1 : Rat) / eps * eps = 1 := by grind
    have h2 := mul_lt_mul_of_pos_right hbig heps
    grind

theorem transmission_lt_target {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ n : Nat, transmission q n < eps := by
  have hq2pos : 0 < q ^ 2 := sq_pos_of_ne (by grind)
  have hq2lt : q ^ 2 < 1 := by
    have h := mul_lt_mul_of_pos hq1
      (show q ≤ 1 by grind)
      (show (0 : Rat) ≤ q by grind) hq0
    grind
  obtain ⟨n, hn⟩ := pow_lt_target hq2pos hq2lt heps
  refine ⟨n, ?_⟩
  have hform := (transmission_pow_form hq0
    (by grind) n).1
  grind

/-! ## The least working thickness -/

theorem exists_minimal_of_exists
    {P : Nat → Prop} [DecidablePred P]
    (h : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ N : Nat,
      (∀ k : Nat, k ≤ N → ¬ P k)
        ∨ ∃ m : Nat, m ≤ N ∧ P m
            ∧ ∀ k : Nat, k < m → ¬ P k := by
    intro N
    induction N with
    | zero =>
      by_cases h0 : P 0
      · exact Or.inr ⟨0, by omega, h0,
          fun k hk => by omega⟩
      · exact Or.inl (fun k hk => by
          have : k = 0 := by omega
          rw [this]; exact h0)
    | succ N ih =>
      cases ih with
      | inl hnone =>
        by_cases hN : P (N + 1)
        · exact Or.inr ⟨N + 1, by omega, hN,
            fun k hk => hnone k (by omega)⟩
        · exact Or.inl (fun k hk => by
            by_cases hkN : k ≤ N
            · exact hnone k hkN
            · have : k = N + 1 := by omega
              rw [this]; exact hN)
      | inr hex =>
        obtain ⟨m, hmle, hmP, hmmin⟩ := hex
        exact Or.inr ⟨m, by omega, hmP, hmmin⟩
  cases key n with
  | inl hnone => exact absurd hn (hnone n (by omega))
  | inr hex =>
    obtain ⟨m, _, hmP, hmmin⟩ := hex
    exact ⟨m, hmP, hmmin⟩

/-- Main: for `0 < q < 1` and any target `eps > 0`
there is a least thickness `N` with transmission at
most `eps`; every thickness from `N` on also works,
and every smaller thickness fails, with transmission
strictly above `eps`. The working thicknesses form
exactly the upward ray from `N`, and `N` is the exact
answer to "how thick is thick enough" for the
declared decay factor. No logarithm is used: the
threshold is characterized, not approximated. -/
theorem thickness_minimal {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (heps : 0 < eps) :
    ∃ N : Nat, transmission q N ≤ eps
      ∧ (∀ n : Nat, N ≤ n → transmission q n ≤ eps)
      ∧ (∀ k : Nat, k < N → eps < transmission q k) := by
  obtain ⟨n, hn⟩ := transmission_lt_target hq0 hq1 heps
  obtain ⟨N, hN, hmin⟩ := exists_minimal_of_exists
    (P := fun n => transmission q n ≤ eps)
    ⟨n, by grind⟩
  refine ⟨N, hN, fun n hnN => ?_, fun k hk => ?_⟩
  · have hmono := (transmission_strict_anti hq0 hq1
      N n).2.1 hnN
    grind
  · have hnot := hmin k hk
    grind

theorem thickness_works_upward {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) {n m : Nat}
    (hn : transmission q n ≤ eps) (h : n ≤ m) :
    transmission q m ≤ eps := by
  have hmono := (transmission_strict_anti hq0 hq1
    n m).2.1 h
  grind

theorem thickness_fails_downward {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) {n m : Nat}
    (hn : eps < transmission q n) (h : m ≤ n) :
    eps < transmission q m := by
  have hmono := (transmission_strict_anti hq0 hq1
    m n).2.1 h
  grind

theorem thickness_target_monotone {q eps delta : Rat}
    (hq0 : 0 < q) (hq1 : q < 1)
    (heps : 0 < eps) (hdelta : 0 < delta)
    (h : eps ≤ delta) :
    ∃ N M : Nat, N ≤ M
      ∧ transmission q N ≤ delta
      ∧ transmission q M ≤ eps := by
  obtain ⟨N, hN, _, _⟩ := thickness_minimal hq0 hq1 hdelta
  obtain ⟨M, hM, hup, _⟩ := thickness_minimal hq0 hq1 heps
  by_cases hNM : N ≤ M
  · exact ⟨N, M, hNM, hN, hM⟩
  · refine ⟨M, M, by omega, ?_, hM⟩
    grind

/-! ## Exact thresholds for concrete decay factors -/

theorem threshold_of_values {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) {N : Nat}
    (hbelow : eps < transmission q (N - 1))
    (hat : transmission q N ≤ eps)
    (hN : 0 < N) (n : Nat) :
    transmission q n ≤ eps ↔ N ≤ n := by
  constructor
  · intro hn
    by_cases hle : N ≤ n
    · exact hle
    · exfalso
      have hmono := (transmission_strict_anti hq0 hq1
        n (N - 1)).2.1 (by omega)
      grind
  · intro hn
    exact thickness_works_upward hq0 hq1 hat hn

/-- Main: exact thickness thresholds, as
if-and-only-ifs in the thickness. Decay `1 / 2` per
site reaches transmission at most `1 / 1000` exactly
from `5` sites; decay `2 / 3` reaches at most
`1 / 100` exactly from `6` sites; decay `1 / 3`
reaches at most `1 / 1000000` exactly from `7` sites.
Each is sharp: one site fewer and the target is
missed, by the neighbouring value and monotonicity.
These are the exact threshold inequalities for the
declared factors, with no rounding anywhere. -/
theorem exact_thresholds (n : Nat) :
    (transmission (1 / 2) n ≤ 1 / 1000 ↔ 5 ≤ n)
      ∧ (transmission (2 / 3) n ≤ 1 / 100 ↔ 6 ≤ n)
      ∧ (transmission (1 / 3) n ≤ 1 / 1000000
          ↔ 7 ≤ n) := by
  refine ⟨?_, ?_, ?_⟩
  · apply threshold_of_values (by grind) (by grind)
      (N := 5) _ _ (by omega) n
    · unfold transmission; grind
    · unfold transmission; grind
  · apply threshold_of_values (by grind) (by grind)
      (N := 6) _ _ (by omega) n
    · unfold transmission; grind
    · unfold transmission; grind
  · apply threshold_of_values (by grind) (by grind)
      (N := 7) _ _ (by omega) n
    · unfold transmission; grind
    · unfold transmission; grind

theorem threshold_values :
    transmission (1 / 2) 4 = 1 / 256
      ∧ transmission (1 / 2) 5 = 1 / 1024
      ∧ transmission (2 / 3) 5 = 1024 / 59049
      ∧ transmission (2 / 3) 6 = 4096 / 531441
      ∧ transmission (1 / 3) 6 = 1 / 531441
      ∧ transmission (1 / 3) 7 = 1 / 4782969 := by
  unfold transmission
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem thickness_doubling_target {q eps : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) {n : Nat}
    (hn : transmission q n ≤ eps) :
    transmission q (2 * n) ≤ eps ^ 2
      ∧ transmission q (2 * n) ≤ transmission q n := by
  constructor
  · rw [transmission_double_thickness]
    by_cases heps : 0 ≤ eps
    · have hpos : 0 ≤ transmission q n :=
        by have := transmission_pos hq0 n; grind
      have h := mul_le_mul_of_nonneg hn hn hpos hpos
      grind
    · have hpos := transmission_pos hq0 n
      grind
  · have hmono := (transmission_strict_anti hq0 hq1
      n (2 * n)).2.1 (by omega)
    exact hmono

end

end LeanPool.BarrierTunneling
