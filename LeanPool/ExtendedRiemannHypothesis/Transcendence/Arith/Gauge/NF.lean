/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Gauge.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Geometry.Minima

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)

universe u v

variable {K : Type u} [Field K] [NumberField K]

open scoped Classical in
instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

open scoped Classical in
@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

open scoped Classical in
@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

open scoped Classical in
theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

open scoped Classical in
theorem light_place (f : Place K → ℝ) :
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl

variable {V : Type v}

open scoped Classical in
/-- Points in the adelic ball, with log dilation `t` at infinity. -/
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}

open scoped Classical in
theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl

open scoped Classical in
/-- `Rounds g E` budgets the possible loss from rounding finite norms **up**
to the value group. Examples: `E=0` for lattice norms. -/
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x

variable [AddCommGroup V] [Module K V]

open scoped Classical in
/-- Projective-height successive minimum (starting at index zero). -/
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)

variable (K)

open scoped Classical in
/-- Cost of obtaining a bounded field basis of algebraic integers.
Can be bounded using any particular basis (the set in question is
nonempty). -/
def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})

open scoped Classical in
/-- A field-dependent bound; not optimized. -/
def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K

open scoped Classical in
theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

open scoped Classical in
theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)

variable {K}

open scoped Classical in
/-- Error per dimension. -/
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)

open scoped Classical in
/-- Inhomogeneous scalar approximation (assembly interface). -/
class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)

open scoped Classical in
/-- Number-field minima and counts (assembly interface). -/
class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E

end OAI.NumberTheory.Transcendence.Arith.Gauge
