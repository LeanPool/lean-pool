/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Precise
public import LeanPool.DBonacciShifts.ProbeCount
meta import LeanPoolLinters.Challenge

/-!
# State bounds and suffix tests for shifted d-bonacci words

The first seven statements cover machines on padded and positive canonical inputs.
Four statements describe legal suffixes that separate phases. The last two concern
distinguishing prefixes with the same number of trailing ones.
-/

challenge_pair

open Multinacci Multinacci.CanonicalPoint Multinacci.Probes

public theorem problem_logarithmic :
    ∀ (d s k : ℕ) (_hd : 2 ≤ d) (_h : 2 ^ k ≤ s) (n : ℕ) (m : Machine n)
      (_ok : ∀ w, observe m w = shiftedBy d s w),
    d + (d - 1) * (k + 1) ≤ n :=
  Multinacci.logarithmic

public theorem problem_lower :
    ∀ (d s k : ℕ) (_hd : 2 ≤ d) (_h : cut d k < s) (n : ℕ) (m : Machine n)
      (_ok : ∀ w, observe m w = shiftedBy d s w),
    d + (d - 1) * (k + 1) ≤ n :=
  Multinacci.lower

public theorem problem_fibonacci :
    ∀ (s k : ℕ) (_h : 2 ^ k ≤ s) (n : ℕ) (m : Machine n)
      (_ok : ∀ w, observe m w = shiftedBy 2 s w),
    k + 3 ≤ n :=
  Multinacci.fibonacci

public theorem problem_complete :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (n : ℕ) (a : Machine n)
      (_ok : ∀ v, legal d 0 (true :: v) = true →
        observe a (true :: v) = shiftedBy d s (true :: v)),
    ∃ b : Machine n, b.output = a.output ∧
      (∀ r, b.step r false = a.step r false) ∧
      (∀ r, b.step r true = a.step r true ∨ b.step r true = none) ∧
      ∀ w, observe b w = shiftedBy d s w :=
  Multinacci.CanonicalPoint.complete

public theorem problem_same_budget :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (n : ℕ),
    (∃ a : Machine n, ∀ v, legal d 0 (true :: v) = true →
        observe a (true :: v) = shiftedBy d s (true :: v)) ↔
    (∃ b : Machine n, ∀ w, observe b w = shiftedBy d s w) :=
  Multinacci.CanonicalPoint.same_budget

public theorem problem_full_bound :
    ∀ (d s k : ℕ) (_hd : 2 ≤ d) (_hs : cut d k < s)
      (n : ℕ) (a : Machine n)
      (_ok : ∀ v, legal d 0 (true :: v) = true →
        observe a (true :: v) = shiftedBy d s (true :: v)),
    d + (d - 1) * (k + 1) ≤ n :=
  Multinacci.CanonicalPoint.full_bound

public theorem problem_inclusive :
    ∀ (d s k : ℕ) (_hd : 2 ≤ d) (_hs : cut d k ≤ s)
      (n : ℕ) (a : Machine n)
      (_ok : ∀ v, legal d 0 (true :: v) = true →
        observe a (true :: v) = shiftedBy d s (true :: v)),
    d + (d - 1) * k ≤ n :=
  Multinacci.CanonicalPoint.inclusive

public theorem problem_one_probe :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (pos : Bool) (w : List Bool),
    Probe d s pos w ↔ safeProbe d w ∧
      (value d w + s = cut d w.length ∨
        (d - 1 ≤ w.length ∧ value d w + s = cut d w.length + 2 ^ (d - 2))) :=
  Multinacci.Probes.one_probe

public theorem problem_unique_small :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (_hs : s < 2 ^ (d - 1)) (pos : Bool),
    ∃! w, Probe d s pos w :=
  Multinacci.Probes.unique_small

public theorem problem_exactly_two :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (_hs : 2 ^ (d - 1) ≤ s) (pos : Bool),
    ∃ u v : List Bool, u ≠ v ∧
      value d u + s = cut d u.length ∧
      value d v + s = cut d v.length + 2 ^ (d - 2) ∧
      v.length ≤ u.length ∧ u.length ≤ v.length + 1 ∧
      (u.length = v.length + 1 ↔ cut d v.length < s) ∧
      ∀ w, Probe d s pos w ↔ w = u ∨ w = v :=
  Multinacci.Probes.exactly_two

public theorem problem_width :
    ∀ (d s l : ℕ) (_hd : 2 ≤ d) (pos : Bool),
    (∃ w : List Bool, Probe d s pos w ∧ w.length ≤ l) ↔
      (if s < 2 ^ (d - 1) then s else s - 2 ^ (d - 2)) ≤ cut d l :=
  Multinacci.Probes.width

open Multinacci.Late

public theorem problem_cutoff :
    ∀ (d s j : ℕ) (_hd : 2 ≤ d) (_lo : cut d j < s) (_hi : s ≤ cut d (j + 1)),
    (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
      phase 0 p = phase 0 q → j < u.length →
      shiftedBy d s (p ++ u) = shiftedBy d s (q ++ u)) ∧
    (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
      phase 0 p = phase 0 q ∧ u.length = j ∧
      shiftedBy d s (p ++ u) ≠ shiftedBy d s (q ++ u)) :=
  Multinacci.Late.cutoff

public theorem problem_precise :
    ∀ (d s : ℕ) (_hd : 2 ≤ d) (_hs : 0 < s),
    ∃! j : ℕ, cut d j < s ∧ s ≤ cut d (j + 1) ∧
      (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
        phase 0 p = phase 0 q → j < u.length →
        shiftedBy d s (p ++ u) = shiftedBy d s (q ++ u)) ∧
      (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
        phase 0 p = phase 0 q ∧ u.length = j ∧
        legal d 0 (p ++ u) = true ∧ legal d 0 (q ++ u) = true ∧
        shiftedBy d s (p ++ u) ≠ shiftedBy d s (q ++ u)) :=
  Multinacci.Late.precise
