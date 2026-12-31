/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.EnsembleAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.SemiDiscrete.KernelAux

/-! # Ensemble -/

@[expose] public section

/-! # Well-definedness of the O'Connell--Yor geometric transform

Source: O'Connell 0910.0069, the transform preceding `gmy`.
-/

open MeasureTheory Set

namespace PathLaws.Polymer.OCY

/-- The elementary transform preceding O'Connell `gmy` has at most one output. -/
theorem elementary_transform_unique (N : ℕ) (i : Fin N)
    (η ξ ζ : EnsemblePaths N) (hξ : elementaryTransform N i η ξ)
    (hζ : elementaryTransform N i η ζ) : ξ = ζ := by
  funext j
  apply ContinuousMap.ext
  intro t
  exact (hξ t).2.2 j |>.trans ((hζ t).2.2 j).symm

/-- Every finite composition in O'Connell `gmy` has at most one output. -/
theorem transform_steps_unique (N : ℕ) (word : List (Fin N))
    (η ξ ζ : EnsemblePaths N) (hξ : transformSteps N word η ξ)
    (hζ : transformSteps N word η ζ) : ξ = ζ := by
  induction word generalizing η with
  | nil => exact hξ.trans hζ.symm
  | cons i word ih =>
    obtain ⟨α, hα, hαξ⟩ := hξ
    obtain ⟨β, hβ, hβζ⟩ := hζ
    have hab := elementary_transform_unique N i η α β hα hβ
    subst β
    exact ih α hαξ hβζ

/-- Composing finite words gives the literal composition in O'Connell `gmy`. -/
theorem transform_steps_append (N : ℕ) (a b : List (Fin N))
    (η ξ : EnsemblePaths N) :
    transformSteps N (a ++ b) η ξ ↔
      ∃ ζ, transformSteps N a η ζ ∧ transformSteps N b ζ ξ := by
  induction a generalizing η with
  | nil =>
    constructor
    · intro h
      exact ⟨η, rfl, h⟩
    · rintro ⟨ζ, hζ, hξ⟩
      subst ζ
      exact hξ
  | cons i a ih =>
    simp only [List.cons_append, transformSteps, ih]
    constructor
    · rintro ⟨α, hα, β, hβ, hξ⟩
      exact ⟨β, ⟨α, hα, hβ⟩, hξ⟩
    · rintro ⟨β, ⟨α, hα, hβ⟩, hξ⟩
      exact ⟨α, hα, β, hβ, hξ⟩

/-- The descending elementary indices in a single sweep of O'Connell `gmy`. -/
def descendingWord (N r : ℕ) (hr : r ≤ N) : List (Fin N) :=
  (List.finRange r).reverse.map (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)

/-- One sweep in O'Connell `gmy` starts at its largest index. -/
theorem descendingWord_succ (N r : ℕ) (hr : r + 1 ≤ N) :
    descendingWord N (r + 1) hr =
      ⟨r, hr⟩ :: descendingWord N r (Nat.le_trans (Nat.le_succ r) hr) := by
  simp only [descendingWord, List.finRange_succ_last, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.singleton_append,
      ← List.map_reverse, List.map_map]
  rfl

/-- The first completed sweeps in the word preceding O'Connell `gmy`. -/
def prefixWord (N k : ℕ) (hk : k ≤ N) : List (Fin N) :=
  (List.finRange k).flatMap fun q => descendingWord N (q.val + 1)
    (Nat.le_trans (Nat.succ_le_of_lt q.isLt) hk)

/-- Appending the next sweep in O'Connell `gmy` extends the finite word. -/
theorem prefixWord_succ (N k : ℕ) (hk : k + 1 ≤ N) :
    prefixWord N (k + 1) hk =
      prefixWord N k (Nat.le_trans (Nat.le_succ k) hk) ++
        descendingWord N (k + 1) hk := by
  simp only [prefixWord, List.finRange_succ_last, List.flatMap_append,
    List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- The approved word in O'Connell `gmy` is the full sequence of sweeps. -/
theorem prefixWord_full (N : ℕ) : prefixWord N N le_rfl = transformWord N := rfl

/-- The logarithmic exponents after the first completed sweeps of O'Connell
`gmy`: unprocessed curves still have exponent zero. -/
def rowSlopes (N k : ℕ) (j : Fin (N + 1)) : ℤ :=
  if j.val ≤ k then (k : ℤ) - 2 * j.val else 0

/-- The logarithmic exponents during a descending sweep in O'Connell `gmy`.
The curve at the next unprocessed index carries the moving exponent. -/
def sweepSlopes (N k r : ℕ) (j : Fin (N + 1)) : ℤ :=
  if j.val < r then (k : ℤ) - 2 * j.val
  else if j.val = r then (k : ℤ) + 1 - r
  else if j.val ≤ k + 1 then (k : ℤ) + 1 - 2 * j.val else 0

/-- At the start of a sweep in O'Connell `gmy`, the preceding row gives the
entrance exponents. -/
theorem sweepSlopes_start (N k : ℕ) :
    sweepSlopes N k (k + 1) = rowSlopes N k := by
  funext j
  simp only [sweepSlopes, rowSlopes]
  split_ifs <;> omega

/-- Completing a sweep in O'Connell `gmy` gives the next row of exponents. -/
theorem sweepSlopes_end (N k : ℕ) :
    sweepSlopes N k 0 = rowSlopes N (k + 1) := by
  funext j
  simp only [sweepSlopes, rowSlopes]
  split_ifs <;> omega

/-- The next integral in O'Connell `gmy` has exponent equal to its index,
so its entrance singularity is integrable. -/
theorem sweepSlopes_gap (N k r : ℕ) (hr : r < N) :
    sweepSlopes N k (r + 1) (Fin.succ ⟨r, hr⟩) -
      sweepSlopes N k (r + 1) (Fin.castSucc ⟨r, hr⟩) = (r : ℤ) := by
  simp only [sweepSlopes, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- The elementary exponent update in O'Connell `gmy` preserves the explicit
sweep invariant. -/
theorem sweepSlopes_update (N k r : ℕ) (hr : r < N) (hrk : r ≤ k) :
    (fun j => sweepSlopes N k (r + 1) j + (r + 1 : ℤ) *
      ((Pi.single (Fin.castSucc ⟨r, hr⟩) 1 : Fin (N + 1) → ℤ) j -
        (Pi.single (Fin.succ ⟨r, hr⟩) 1 : Fin (N + 1) → ℤ) j)) =
      sweepSlopes N k r := by
  funext j
  have hi : (j = Fin.castSucc ⟨r, hr⟩) ↔ j.val = r := Fin.ext_iff
  have hj : (j = Fin.succ ⟨r, hr⟩) ↔ j.val = r + 1 := Fin.ext_iff
  simp only [Pi.single_apply, hi, hj, sweepSlopes]
  split_ifs <;> omega

/-- Continuous remainder paths are propagated along a finite word in O'Connell
`gmy`, using only the normalized elementary construction. -/
noncomputable def wordRemainder (N : ℕ) : List (Fin N) → InputPaths N → InputPaths N
  | [], f => f
  | i :: word, f => wordRemainder N word (regularizedStep N i f)

/-- Finite normalized compositions in O'Connell `gmy` are continuous. -/
theorem continuous_wordRemainder (N : ℕ) (word : List (Fin N)) :
    Continuous (wordRemainder N word) := by
  induction word with
  | nil => exact continuous_id
  | cons i word ih => exact ih.comp (continuous_regularizedStep N i)

/-- Normalized compositions respect concatenation of the words in O'Connell
`gmy`. -/
theorem wordRemainder_append (N : ℕ) (a b : List (Fin N)) (f : InputPaths N) :
    wordRemainder N (a ++ b) f = wordRemainder N b (wordRemainder N a f) := by
  induction a generalizing f with
  | nil => rfl
  | cons i a ih => exact ih (regularizedStep N i f)

/-- Each descending sweep in O'Connell `gmy` is well-defined, with the
explicit logarithmic entrance exponents and continuous remainders. -/
theorem transform_sweep (N k r : ℕ) (hr : r ≤ N) (hrk : r ≤ k + 1)
    (f : InputPaths N) :
    transformSteps N (descendingWord N r hr) (logLift N (sweepSlopes N k r) f)
      (logLift N (sweepSlopes N k 0) (wordRemainder N (descendingWord N r hr) f)) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [descendingWord_succ]
    refine ⟨logLift N (sweepSlopes N k r) (regularizedStep N ⟨r, hr⟩ f), ?_, ?_⟩
    · have hgap := sweepSlopes_gap N k r hr
      have hs := regularizedStep_spec N ⟨r, hr⟩ (sweepSlopes N k (r + 1)) f hgap
      rw [sweepSlopes_update N k r hr (by omega)] at hs
      exact hs
    · exact ih (Nat.le_trans (Nat.le_succ r) hr) (by omega) _

/-- The completed sweeps preceding O'Connell `gmy` have the explicit entrance
exponents and continuous remainders, for arbitrary continuous inputs. -/
theorem transform_prefix (N k : ℕ) (hk : k ≤ N) (f : InputPaths N) :
    transformSteps N (prefixWord N k hk) (logLift N (rowSlopes N 0) f)
      (logLift N (rowSlopes N k) (wordRemainder N (prefixWord N k hk) f)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixWord_succ, wordRemainder_append]
    apply (transform_steps_append N _ _ _ _).2
    refine ⟨logLift N (rowSlopes N k)
      (wordRemainder N (prefixWord N k (Nat.le_trans (Nat.le_succ k) hk)) f),
        ih (Nat.le_trans (Nat.le_succ k) hk), ?_⟩
    simpa only [sweepSlopes_start, sweepSlopes_end] using
      transform_sweep N k (k + 1) hk le_rfl
        (wordRemainder N (prefixWord N k (Nat.le_trans (Nat.le_succ k) hk)) f)

/-- The initial zero exponents in O'Connell `gmy` give exactly the approved
restriction of the continuous inputs to positive time. -/
theorem logLift_initial (N : ℕ) (w : InputPaths N) :
    logLift N (rowSlopes N 0) w = positiveRestriction N w := by
  have hc : rowSlopes N 0 = fun _ => 0 := by
    funext j
    simp only [rowSlopes]
    split_ifs <;> omega
  rw [hc]
  funext j
  apply ContinuousMap.ext
  intro t
  simp only [logLift, positiveRestriction, ContinuousMap.coe_mk, Int.cast_zero,
    zero_mul, zero_add]
  apply congrArg (w j)
  exact NNReal.eq (Real.coe_toNNReal t.val t.property.le)

/-- The literal finite word preceding O'Connell `gmy` has the constructed
continuous output, for every continuous input. -/
theorem transform_full (N : ℕ) (w : InputPaths N) :
    transformSteps N (transformWord N) (positiveRestriction N w)
      (logLift N (rowSlopes N N) (wordRemainder N (transformWord N) w)) := by
  simpa only [prefixWord_full, logLift_initial] using transform_prefix N N le_rfl w

/-- The transform preceding O'Connell `gmy` is well-defined on continuous input
paths, and has a unique continuous positive-time output. -/
theorem existsUnique_transform_output_provider (N : ℕ) (w : InputPaths N) :
    ∃! η : EnsemblePaths N,
      transformSteps N (transformWord N) (positiveRestriction N w) η := by
  -- Construct the output from the normalized descending sweeps.
  refine ⟨logLift N (rowSlopes N N) (wordRemainder N (transformWord N) w),
    transform_full N w, ?_⟩
  -- Each elementary graph, and therefore its finite composition, is single-valued.
  intro η hη
  exact transform_steps_unique N _ _ _ _ hη (transform_full N w)

/-- The geometric transform preceding O'Connell `gmy` determines a unique map;
this is the well-definedness statement before any probabilistic construction. -/
theorem existsUnique_ocy_transform_provider (N : ℕ) :
    ∃! T : InputPaths N → EnsemblePaths N, isOcyTransform N T := by
  -- Use the same explicit finite construction simultaneously for all inputs.
  refine ⟨fun w => logLift N (rowSlopes N N) (wordRemainder N (transformWord N) w),
    transform_full N, ?_⟩
  intro T hT
  funext w
  exact transform_steps_unique N _ _ _ _ (hT w) (transform_full N w)

/-- The geometric transform of O'Connell `gmy` is measurable as a map into the
space of continuous curves on positive time. -/
theorem measurable_ocy_transform_provider (N : ℕ) (T : OCYTransform N) :
    Measurable T.val := by
  -- Uniqueness identifies any transform with the continuous normalized construction.
  have heq : T.val = fun w =>
      logLift N (rowSlopes N N) (wordRemainder N (transformWord N) w) := by
    funext w
    exact transform_steps_unique N _ _ _ _ (T.property w) (transform_full N w)
  rw [heq]
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  exact ((continuous_logLift N (rowSlopes N N)).comp
    (continuous_wordRemainder N (transformWord N))).measurable

/-- Positivity of the partition function in O'Connell `sym` and `dp` holds for
all continuous rows and every strictly positive time. -/
theorem ocy_partition_pos (N : ℕ) (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (t : PositiveTime) :
    0 < (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
      ⟨(0, (N : ℤ)), by positivity⟩ ⟨(0, t.val), t.property.le⟩).val := by
  exact (PathLaws.Polymer.SemiDiscrete.zSd_pos_iff_provider B _ _ _).2 (Or.inr t.property)

/-- With one curve, the identity in O'Connell `sym` and `dp` is the
zero-dimensional simplex formula and zero-start normalization. -/
theorem ocy_first_curve_eq_log_zSd_zero (T : OCYTransform 0)
    (B : PathLaws.Polymer.SemiDiscrete.Environment)
    (hB : ∀ i : Fin (0 + 1), B (i.val : ℤ) 0 = 0) (t : PositiveTime) :
    T.val (reversedRows 0 B) 0 t = Real.log
      (PathLaws.Polymer.SemiDiscrete.zSd B ⟨1, by norm_num⟩
        ⟨(0, (0 : ℤ)), by positivity⟩ ⟨(0, t.val), t.property.le⟩).val := by
  have hT := T.property (reversedRows 0 B)
  have heq : T.val (reversedRows 0 B) = positiveRestriction 0 (reversedRows 0 B) := hT
  rw [heq, PathLaws.Polymer.SemiDiscrete.zSd_same_level_provider]
  have hzero : B 0 0 = 0 := hB 0
  simp only [positiveRestriction, reversedRows, ContinuousMap.coe_mk, Fin.val_zero,
    Nat.cast_zero, sub_zero, one_mul, hzero, Real.log_exp]
  rfl

end PathLaws.Polymer.OCY

end
