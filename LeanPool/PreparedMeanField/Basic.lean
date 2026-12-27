/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential
public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Dynamics
public import LeanPool.SectorPhaseEvolution.PreparedBridge

/-!
# Prepared mean-field dynamics: N-site averaging

Candidate only. Claims only what is proved below.

The energy law extends the merged `PreparedStability` package:
its `Potential`, `Chain`, and `Dynamics` modules are
imported directly and transitively use Mathlib. The merged
`Dynamics` module proves exact two-site transfer relaxation.
In the finite mean-field update, every site moves the same
fraction `t` of the way toward the profile mean,

  `x -> x + t * (mean - x)`,

iterated. This is declared model dynamics, stated as
such; it is not derived from full C19 dynamics, and no
physical relaxation rate is claimed. What is proved is
exact: sum, mean, and length are conserved; the iterate
has the closed form `mean + (1 - t)^n * (x - mean)` at
every site; on a pair the step is exactly the merged
two-site `relaxStep`. The earlier `SectorPhaseEvolution`
formalization gives the same finite mean-field update,
mean conservation, explicit iterates, and variance stability.
Its `PreparedBridge` also records the two-sector agreement
with `PreparedStability`. This module keeps list-facing
bridges for arbitrary finite profiles and supplies the
 deviation moments and bond jumps used by the exact energy
laws.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem
is imported. The numbers `361` and `19` come from that
action through `PreparedStability`. No number is added.
Preparation existence, full C19 stability, and any
measured bounce remain open.
-/

namespace LeanPool.PreparedMeanField

public section

open LeanPool.PreparedStability

/-- Mean density of a finite profile. The empty profile
has mean `0` by the division convention; every statement
that needs a genuine mean carries nonemptiness or is
checked on the empty profile separately. -/
@[expose] def mfMean (xs : List Rat) : Rat :=
  stabSum xs / (xs.length : Rat)

/-- One mean-field averaging step at rate `t`: every site
moves fraction `t` toward the profile mean. Declared
model dynamics. -/
@[expose] def mfStep (t : Rat) (xs : List Rat) : List Rat :=
  let m := mfMean xs
  xs.map (fun x => x + t * (m - x))

/-- Iterated mean-field averaging. -/
@[expose] def mfIter (t : Rat) : Nat → List Rat → List Rat
  | 0, xs => xs
  | n + 1, xs => mfStep t (mfIter t n xs)

/-- Deviation moment of order `k` about a reference `m`:
sum of `(x - m)^k` over sites. Own recursion, core only. -/
@[expose] def mfMoment (k : Nat) (m : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - m) ^ k + mfMoment k m xs

theorem mfMean_nil : mfMean [] = 0 := by
  show (0 : Rat) / (0 : Rat) = 0; grind

theorem mfMean_singleton (x : Rat) : mfMean [x] = x := by
  show (x + 0) / ((1 : Nat) : Rat) = x; grind

theorem length_pos_of_ne_nil' {xs : List Rat} (h : xs ≠ []) :
    (0 : Rat) < (xs.length : Rat) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons a xs => simp; grind

theorem mfStep_nil (t : Rat) : mfStep t [] = [] := rfl

theorem mfStep_singleton (t x : Rat) : mfStep t [x] = [x] := by
  have hmean := mfMean_singleton x
  unfold mfStep
  simp only [List.map_cons, List.map_nil]
  grind

theorem mfIter_zero (t : Rat) (xs : List Rat) :
    mfIter t 0 xs = xs := rfl

theorem mfIter_succ (t : Rat) (n : Nat) (xs : List Rat) :
    mfIter t (n + 1) xs = mfStep t (mfIter t n xs) := rfl

theorem mfMoment_nil (k : Nat) (m : Rat) :
    mfMoment k m [] = 0 := rfl

theorem mfMoment_cons (k : Nat) (m x : Rat) (xs : List Rat) :
    mfMoment k m (x :: xs)
      = (x - m) ^ k + mfMoment k m xs := rfl

/-- Sum over an affine image of a profile. -/
theorem stabSum_map_affine (a b : Rat) :
    ∀ xs : List Rat,
      stabSum (xs.map (fun x => a * x + b))
        = a * stabSum xs + b * (xs.length : Rat)
  | [] => by show (0 : Rat) = a * 0 + b * ((0 : Nat) : Rat); grind
  | x :: xs => by
      have ih := stabSum_map_affine a b xs
      simp only [List.map_cons, List.length_cons]
      show (a * x + b) + stabSum (xs.map (fun x => a * x + b))
          = a * (x + stabSum xs)
            + b * ((xs.length + 1 : Nat) : Rat)
      rw [ih]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

/-- Length over any mapped profile. -/
theorem length_map' (f : Rat → Rat) (xs : List Rat) :
    (xs.map f).length = xs.length := List.length_map f

/-- Sum of the scaled-deviation profile about its own
mean is the original sum: deviations sum to zero. -/
theorem stabSum_map_deviation (s : Rat) (xs : List Rat) :
    stabSum (xs.map (fun x => mfMean xs + s * (x - mfMean xs)))
      = stabSum xs := by
  by_cases h : xs = []
  · subst h; rfl
  · have hlen : (xs.length : Rat) ≠ 0 := by
      have := length_pos_of_ne_nil' h
      grind
    have hmean : (xs.length : Rat) * mfMean xs = stabSum xs := by
      unfold mfMean; grind
    have hmap : xs.map (fun x => mfMean xs + s * (x - mfMean xs))
        = xs.map (fun x => s * x + (mfMean xs - s * mfMean xs)) := by
      apply List.map_congr_left
      intro x _
      grind
    rw [hmap, stabSum_map_affine]
    grind

/-- The mean of the scaled-deviation profile is the
original mean. -/
theorem mfMean_map_deviation (s : Rat) (xs : List Rat) :
    mfMean (xs.map (fun x => mfMean xs + s * (x - mfMean xs)))
      = mfMean xs := by
  show stabSum (xs.map
        (fun x => mfMean xs + s * (x - mfMean xs)))
      / ((xs.map
        (fun x => mfMean xs + s * (x - mfMean xs))).length : Rat)
    = mfMean xs
  rw [stabSum_map_deviation, length_map']
  rfl

/-- One step in deviation form: the step is the
scaled-deviation profile with scale `1 - t`. -/
theorem mfStep_eq_map_deviation (t : Rat) (xs : List Rat) :
    mfStep t xs
      = xs.map (fun x => mfMean xs + (1 - t) * (x - mfMean xs)) := by
  unfold mfStep
  apply List.map_congr_left
  intro x _
  grind

theorem mfStep_length (t : Rat) (xs : List Rat) :
    (mfStep t xs).length = xs.length := by
  unfold mfStep; exact length_map' _ xs

theorem mfStep_sum (t : Rat) (xs : List Rat) :
    stabSum (mfStep t xs) = stabSum xs := by
  rw [mfStep_eq_map_deviation, stabSum_map_deviation]

theorem mfStep_mean (t : Rat) (xs : List Rat) :
    mfMean (mfStep t xs) = mfMean xs := by
  rw [mfStep_eq_map_deviation, mfMean_map_deviation]

theorem mfIter_length (t : Rat) (xs : List Rat) :
    ∀ n : Nat, (mfIter t n xs).length = xs.length
  | 0 => rfl
  | n + 1 => by
      rw [mfIter_succ, mfStep_length]
      exact mfIter_length t xs n

theorem mfIter_sum (t : Rat) (xs : List Rat) :
    ∀ n : Nat, stabSum (mfIter t n xs) = stabSum xs
  | 0 => rfl
  | n + 1 => by
      rw [mfIter_succ, mfStep_sum]
      exact mfIter_sum t xs n

theorem mfIter_mean (t : Rat) (xs : List Rat) :
    ∀ n : Nat, mfMean (mfIter t n xs) = mfMean xs
  | 0 => rfl
  | n + 1 => by
      rw [mfIter_succ, mfStep_mean]
      exact mfIter_mean t xs n

/-- Closed form of the iterate: every site deviation from
the conserved mean scales by exactly `(1 - t)^n`, with
the merged `geomPow`. -/
theorem mfIter_closed_form (t : Rat) (xs : List Rat) :
    ∀ n : Nat,
      mfIter t n xs
        = xs.map (fun x =>
            mfMean xs + geomPow (1 - t) n * (x - mfMean xs))
  | 0 => by
      simp only [mfIter_zero, geomPow_zero]
      have hmap : xs.map (fun x => mfMean xs + 1 * (x - mfMean xs))
          = xs.map (fun x => x) := by
        apply List.map_congr_left
        intro x _
        grind
      rw [hmap]
      exact (List.map_id xs).symm
  | n + 1 => by
      have ih := mfIter_closed_form t xs n
      rw [mfIter_succ, ih, mfStep_eq_map_deviation,
        mfMean_map_deviation]
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      rw [geomPow_succ]
      grind

theorem mfIter_add (t : Rat) (xs : List Rat) (n : Nat) :
    ∀ m : Nat,
      mfIter t (m + n) xs = mfIter t m (mfIter t n xs)
  | 0 => by simp [mfIter_zero]
  | m + 1 => by
      have ih := mfIter_add t xs n m
      have e : m + 1 + n = (m + n) + 1 := by omega
      rw [e, mfIter_succ, mfIter_succ, ih]

/-- Main 1: profile facts. Length, sum, and mean are
conserved by the step and every iterate; empty and
singleton profiles are fixed; the mean of a nonempty
profile is the genuine average. -/
theorem mean_field_profile (t : Rat) (xs : List Rat) (n : Nat) :
    (mfStep t xs).length = xs.length
      ∧ stabSum (mfStep t xs) = stabSum xs
      ∧ mfMean (mfStep t xs) = mfMean xs
      ∧ (mfIter t n xs).length = xs.length
      ∧ stabSum (mfIter t n xs) = stabSum xs
      ∧ mfMean (mfIter t n xs) = mfMean xs
      ∧ mfStep t [] = []
      ∧ (∀ x : Rat, mfStep t [x] = [x])
      ∧ (xs ≠ [] →
          (xs.length : Rat) * mfMean xs = stabSum xs) := by
  refine ⟨mfStep_length t xs, mfStep_sum t xs,
    mfStep_mean t xs, mfIter_length t xs n,
    mfIter_sum t xs n, mfIter_mean t xs n, mfStep_nil t,
    mfStep_singleton t, ?_⟩
  intro h
  have hlen : (xs.length : Rat) ≠ 0 := by
    have := length_pos_of_ne_nil' h
    grind
  unfold mfMean; grind

theorem mfStep_pair (t a b : Rat) :
    mfStep t [a, b]
      = [(relaxStep t a b).1, (relaxStep t a b).2] := by
  have hmean : mfMean [a, b] = (a + b) / 2 := by
    show (a + (b + 0)) / ((2 : Nat) : Rat) = (a + b) / 2
    grind
  unfold mfStep relaxStep
  simp only [List.map_cons, List.map_nil]
  rw [hmean]
  have h1 : a + t * ((a + b) / 2 - a) = a - t * ((a - b) / 2) := by
    grind
  have h2 : b + t * ((a + b) / 2 - b) = b + t * ((a - b) / 2) := by
    grind
  rw [h1, h2]

/-- Main 2: pair reduction. On two sites the mean-field
step is exactly the merged two-site `relaxStep`, and the
iterate is the merged `relaxIter`. The N-site dynamics
extends the merged dynamics; it does not replace it. -/
theorem pair_reduction (t a b : Rat) (n : Nat) :
    mfStep t [a, b]
        = [(relaxStep t a b).1, (relaxStep t a b).2]
      ∧ mfIter t n [a, b]
        = [(relaxIter t n (a, b)).1, (relaxIter t n (a, b)).2] := by
  refine ⟨mfStep_pair t a b, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mfIter_succ, ih,
        mfStep_pair t (relaxIter t n (a, b)).1
          (relaxIter t n (a, b)).2, relaxIter_succ]

/-- Main 3: iterate closed form, with the deviation scale
named. At `t = 1` one step lands on the uniform mean
profile; at `t = 0` nothing moves. -/
theorem iterate_closed_form (t : Rat) (xs : List Rat) (n : Nat) :
    mfIter t n xs
        = xs.map (fun x =>
            mfMean xs + geomPow (1 - t) n * (x - mfMean xs))
      ∧ mfStep 1 xs
        = xs.map (fun _ => mfMean xs)
      ∧ mfStep 0 xs = xs := by
  refine ⟨mfIter_closed_form t xs n, ?_, ?_⟩
  · rw [mfStep_eq_map_deviation]
    apply List.map_congr_left
    intro x _
    grind
  · rw [mfStep_eq_map_deviation]
    have hmap : xs.map (fun x => mfMean xs + (1 - 0) * (x - mfMean xs))
        = xs.map (fun x => x) := by
      apply List.map_congr_left
      intro x _
      grind
    rw [hmap]
    exact List.map_id xs

end
end LeanPool.PreparedMeanField
