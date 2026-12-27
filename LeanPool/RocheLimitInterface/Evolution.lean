/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RocheLimitInterface.Basic

/-! # Roche limit interface: inspiral evolution

A satellite inspiralling in cubed distance crosses
the cubed Roche distance in finite steps and stays
inside it: the margin falls by exactly the declared
decrement each step, turns negative at the crossing,
and accumulated margin has an exact quadratic
closed form. A satellite density ramp crosses the
critical density in finite steps and stays intact.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.RocheLimitInterface

public section

theorem inspiral_closed (x0 d : Rat) (n : Nat) :
    inspiral x0 d n = x0 - n * d := rfl

theorem inspiral_step (x0 d : Rat) (n : Nat) :
    inspiral x0 d (n + 1) = inspiral x0 d n - d := by
  show x0 - ((n + 1 : Nat) : Rat) * d
      = x0 - (n : Rat) * d - d
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem inspiral_antitone {x0 d : Rat} (hd : 0 < d)
    {m n : Nat} (h : m ≤ n) :
    inspiral x0 d n ≤ inspiral x0 d m := by
  show x0 - (n : Rat) * d ≤ x0 - (m : Rat) * d
  have hcast : (m : Rat) ≤ (n : Rat) := by
    exact Rat.natCast_le_natCast.mpr h
  have key : (m : Rat) * d ≤ (n : Rat) * d :=
    Rat.mul_le_mul_of_nonneg_right hcast (by grind)
  grind

theorem margin_step {C P S H sigma x0 d : Rat}
    (n : Nat) :
    margin C P S H sigma (inspiral x0 d (n + 1))
      = margin C P S H sigma (inspiral x0 d n) - d := by
  show inspiral x0 d (n + 1)
        - rocheCube C P S H sigma
      = inspiral x0 d n - rocheCube C P S H sigma - d
  rw [inspiral_step]
  grind

theorem inspiral_crossing
    {C P S H sigma x0 d : Rat}
    (_hC : 0 < C) (_hP : 0 < P) (_hS : 0 < S)
    (_hH : 0 < H) (_hs : 0 < sigma) (hd : 0 < d) :
    ∃ n : Nat, inspiral x0 d n
        < rocheCube C P S H sigma
      ∧ ∀ m : Nat, n ≤ m
        → inspiral x0 d m
          < rocheCube C P S H sigma := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((x0 - rocheCube C P S H sigma) / d)
  refine ⟨n, ?_, ?_⟩
  · have h2 : x0 - rocheCube C P S H sigma
        < (n : Rat) * d := by
      have h3 := (Rat.div_lt_iff hd).mp hn
      grind
    show x0 - (n : Rat) * d
        < rocheCube C P S H sigma
    grind
  · intro m hm
    have hle : inspiral x0 d m ≤ inspiral x0 d n :=
      inspiral_antitone hd hm
    have hlt : inspiral x0 d n
        < rocheCube C P S H sigma := by
      have h2 : x0 - rocheCube C P S H sigma
          < (n : Rat) * d := by
        have h3 := (Rat.div_lt_iff hd).mp hn
        grind
      show x0 - (n : Rat) * d
          < rocheCube C P S H sigma
      grind
    grind

theorem margin_eventually_negative
    {C P S H sigma x0 d : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hd : 0 < d) :
    ∃ n : Nat, margin C P S H sigma
        (inspiral x0 d n) < 0 := by
  obtain ⟨n, hn, -⟩ := inspiral_crossing
    hC hP hS hH hs hd
  exact ⟨n, margin_neg_iff.mpr hn⟩

theorem densityRamp_closed (S0 d : Rat) (n : Nat) :
    densityRamp S0 d n = S0 + n * d := rfl

theorem densityRamp_step (S0 d : Rat) (n : Nat) :
    densityRamp S0 d (n + 1)
      = densityRamp S0 d n + d := by
  show S0 + ((n + 1 : Nat) : Rat) * d
      = S0 + (n : Rat) * d + d
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem densityRamp_monotone {S0 d : Rat}
    (hd : 0 < d) {m n : Nat} (h : m ≤ n) :
    densityRamp S0 d m ≤ densityRamp S0 d n := by
  show S0 + (m : Rat) * d ≤ S0 + (n : Rat) * d
  have hcast : (m : Rat) ≤ (n : Rat) :=
    Rat.natCast_le_natCast.mpr h
  have key : (m : Rat) * d ≤ (n : Rat) * d :=
    Rat.mul_le_mul_of_nonneg_right hcast (by grind)
  grind

theorem density_crossing
    {C P H sigma x S0 d : Rat} (hd : 0 < d) :
    ∃ n : Nat, critSat C P H sigma x
        < densityRamp S0 d n
      ∧ ∀ m : Nat, n ≤ m
        → critSat C P H sigma x
          < densityRamp S0 d m := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((critSat C P H sigma x - S0) / d)
  have hlt : critSat C P H sigma x
      < densityRamp S0 d n := by
    have h2 : critSat C P H sigma x - S0
        < (n : Rat) * d := by
      have h3 := (Rat.div_lt_iff hd).mp hn
      grind
    show critSat C P H sigma x < S0 + (n : Rat) * d
    grind
  refine ⟨n, hlt, ?_⟩
  intro m hm
  have hle : densityRamp S0 d n ≤ densityRamp S0 d m :=
    densityRamp_monotone hd hm
  grind

theorem marginSum_closed
    (C P S H sigma x0 d : Rat) (n : Nat) :
    marginSum C P S H sigma x0 d n
      = n * (x0 - rocheCube C P S H sigma)
        - d * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  induction n with
  | zero =>
    show (0 : Rat)
        = ((0 : Nat) : Rat)
            * (x0 - rocheCube C P S H sigma)
          - d * (((0 : Nat) : Rat)
            * (((0 : Nat) : Rat) - 1) / 2)
    grind
  | succ k ih =>
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    show marginSum C P S H sigma x0 d k
          + margin C P S H sigma (inspiral x0 d k)
        = ((k + 1 : Nat) : Rat)
            * (x0 - rocheCube C P S H sigma)
          - d * (((k + 1 : Nat) : Rat)
            * (((k + 1 : Nat) : Rat) - 1) / 2)
    rw [ih, hcast]
    show (k : Rat) * (x0 - rocheCube C P S H sigma)
          - d * ((k : Rat) * ((k : Rat) - 1) / 2)
          + (x0 - (k : Rat) * d
            - rocheCube C P S H sigma)
        = ((k : Rat) + 1)
            * (x0 - rocheCube C P S H sigma)
          - d * (((k : Rat) + 1)
            * (((k : Rat) + 1) - 1) / 2)
    grind

theorem marginSum_step
    (C P S H sigma x0 d : Rat) (n : Nat) :
    marginSum C P S H sigma x0 d (n + 1)
      = marginSum C P S H sigma x0 d n
        + margin C P S H sigma (inspiral x0 d n) :=
  rfl

theorem evolution_closed_form
    {C P S H sigma x0 d S0 : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hd : 0 < d)
    (n : Nat) :
    inspiral x0 d n = x0 - n * d
      ∧ inspiral x0 d (n + 1) = inspiral x0 d n - d
      ∧ margin C P S H sigma (inspiral x0 d (n + 1))
          = margin C P S H sigma (inspiral x0 d n) - d
      ∧ densityRamp S0 d n = S0 + n * d
      ∧ (∃ k : Nat, inspiral x0 d k
            < rocheCube C P S H sigma
          ∧ ∀ m : Nat, k ≤ m
            → inspiral x0 d m
              < rocheCube C P S H sigma)
      ∧ (∃ k : Nat, critSat C P H sigma x0
            < densityRamp S0 d k) := by
  obtain ⟨k, hk, -⟩ := density_crossing
    (C := C) (P := P) (H := H) (sigma := sigma)
    (x := x0) (S0 := S0) hd
  exact ⟨inspiral_closed x0 d n,
    inspiral_step x0 d n, margin_step n,
    densityRamp_closed S0 d n,
    inspiral_crossing hC hP hS hH hs hd,
    ⟨k, hk⟩⟩

theorem accumulation_exact
    {C P S H sigma x0 d : Rat}
    (hC : 0 < C) (hP : 0 < P) (hS : 0 < S)
    (hH : 0 < H) (hs : 0 < sigma) (hd : 0 < d)
    (n : Nat) :
    marginSum C P S H sigma x0 d n
        = n * (x0 - rocheCube C P S H sigma)
          - d * ((n : Rat) * ((n : Rat) - 1) / 2)
      ∧ marginSum C P S H sigma x0 d (n + 1)
          = marginSum C P S H sigma x0 d n
            + margin C P S H sigma (inspiral x0 d n)
      ∧ ∃ k : Nat, margin C P S H sigma
            (inspiral x0 d k) < 0 := by
  exact ⟨marginSum_closed C P S H sigma x0 d n,
    marginSum_step C P S H sigma x0 d n,
    margin_eventually_negative hC hP hS hH hs hd⟩
