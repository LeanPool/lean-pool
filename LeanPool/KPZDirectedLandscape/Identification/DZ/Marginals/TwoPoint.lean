/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.Profiles

import LeanPool.KPZDirectedLandscape.Identification.Independence.TouchingSlices
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Rat

/-!
# One-coordinate two-point laws (A-K4 node U3)

Dauvergne–Zhang (arXiv:2412.13032, Lemma 3.4, display (20)): if two space-time points
`u₁, u₂ ∈ R⁴↑` differ in exactly one coordinate, then `(K(u₁), K(u₂))` has the same law under
two laws satisfying `IsDLLaw`.

* Same times, different endpoint `y`: a function of a row (`map_fieldRow_eq`).
* Same times, different start `x`: a function of a column (`map_fieldColumn_eq`).
* Different end time `t₁ < t₂`: by metric composition at time `t₁`,
  `K(x, s; y, t₂) = sup_{q ∈ ℚ} K(x, s; q, t₁) + K(q, t₁; y, t₂)`, a function of the row of the
  slab `(s, t₁)` and the column of the slab `(t₁, t₂)`. These are independent (touching
  independence, `isDLLaw_iIndepFun_slice_of_disjoint_Ioo`) with the same marginal laws, so their
  joint law is the same (DZ (19)).
* Different start time `s₁ < s₂`: the same with the composition at time `s₂`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KPZIdentification.DZ

open KPZDirectedLandscape

/-- For a continuous function, the least upper bound of its range is the supremum over the
rationals. -/
theorem ciSup_rat_eq_of_isLUB {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (ha : IsLUB (range g) a) :
    ⨆ q : ℚ, g q = a := by
  refine IsLUB.ciSup_eq ⟨?_, fun b hb => ha.2 ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ha.1 (mem_range_self _)
  · rintro _ ⟨x, rfl⟩
    have hclosed : IsClosed {z : ℝ | g z ≤ b} := isClosed_le hg continuous_const
    have hdense : range ((↑) : ℚ → ℝ) ⊆ {z : ℝ | g z ≤ b} := by
      rintro _ ⟨q, rfl⟩
      exact hb (mem_range_self q)
    have := hclosed.closure_subset_iff.mpr hdense (Rat.denseRange_cast x)
    exact this

/-- The metric composition through time `r` of a row and a column, as a supremum over the
rationals. -/
@[expose] noncomputable def ratComp (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ := ⨆ q : ℚ, p.1 q + p.2 q

theorem measurable_ratComp : Measurable ratComp :=
  Measurable.iSup fun q => ((continuous_eval_const (q : ℝ)).measurable.comp measurable_fst).add
    ((continuous_eval_const (q : ℝ)).measurable.comp measurable_snd)

/-- Under metric composition, `K(x, s; y, t)` is the rational composition of the row of the slab
`(s, r)` from `x` and the column of the slab `(r, t)` into `y`. -/
theorem ae_fieldAt_eq_ratComp {μ : FieldLaw} (hμ : metric_composition μ) {s r t : ℝ}
    (hsr : s < r) (hrt : r < t) :
    ∀ᵐ K ∂(μ : Measure Field), ∀ x y, fieldAt K s t (hsr.trans hrt) x y =
      ratComp (fieldRow s r hsr x K, fieldColumn r t hrt y K) := by
  filter_upwards [hμ] with K hK x y
  exact (ciSup_rat_eq_of_isLUB ((fieldRow s r hsr x K).continuous.add
    (fieldColumn r t hrt y K).continuous) (hK s r t x y hsr hrt)).symm

/-- **DZ (19).** The row of the slab `(s, r)` and the column of the touching slab `(r, t)` have the
same joint law under two `IsDLLaw` laws. -/
theorem map_rowCol_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s r t : ℝ}
    (hsr : s < r) (hrt : r < t) (x y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldRow s r hsr x K, fieldColumn r t hrt y K)) =
      (ν : Measure Field).map (fun K => (fieldRow s r hsr x K, fieldColumn r t hrt y K)) := by
  have hst : ∀ i, ![s, r] i < ![r, t] i := Fin.forall_fin_two.mpr ⟨hsr, hrt⟩
  have hdisj : Pairwise fun i j => Disjoint (Ioo (![s, r] i) (![r, t] i))
      (Ioo (![s, r] j) (![r, t] j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ioo_disjoint_Ioo]
  have hindep (ρ : FieldLaw) (hρ : IsDLLaw ρ) :
      IndepFun (fieldRow s r hsr x) (fieldColumn r t hrt y) (ρ : Measure Field) := by
    have h := (Independence.isDLLaw_iIndepFun_slice_of_disjoint_Ioo hρ 2 _ _ hst hdisj).indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
    have hrow : Measurable fun S : C(ℝ × ℝ, ℝ) => S.comp ⟨fun z : ℝ => (x, z), by fun_prop⟩ :=
      (ContinuousMap.continuous_precomp _).measurable
    have hcol : Measurable fun S : C(ℝ × ℝ, ℝ) => S.comp ⟨fun z : ℝ => (z, y), by fun_prop⟩ :=
      (ContinuousMap.continuous_precomp _).measurable
    exact h.comp hrow hcol
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_fieldRow s r hsr x).aemeasurable
      (measurable_fieldColumn r t hrt y).aemeasurable).mp (hindep μ hμ),
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_fieldRow s r hsr x).aemeasurable
      (measurable_fieldColumn r t hrt y).aemeasurable).mp (hindep ν hν),
    map_fieldRow_eq hμ hν hsr x, map_fieldColumn_eq hμ hν hrt y]

/-- Transfer along an almost-sure representation through the row/column pair. -/
theorem map_eq_of_ae_rowCol {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s r t : ℝ}
    (hsr : s < r) (hrt : r < t) (x y : ℝ) {β : Type*} [MeasurableSpace β] (F : Field → β)
    (Φ : C(ℝ, ℝ) × C(ℝ, ℝ) → β) (hΦ : Measurable Φ)
    (hF : ∀ ρ : FieldLaw, IsDLLaw ρ → ∀ᵐ K ∂(ρ : Measure Field),
      F K = Φ (fieldRow s r hsr x K, fieldColumn r t hrt y K)) :
    (μ : Measure Field).map F = (ν : Measure Field).map F := by
  have hpair : Measurable fun K => (fieldRow s r hsr x K, fieldColumn r t hrt y K) :=
    (measurable_fieldRow s r hsr x).prodMk (measurable_fieldColumn r t hrt y)
  have e : (fun K => Φ (fieldRow s r hsr x K, fieldColumn r t hrt y K)) =
      Φ ∘ fun K => (fieldRow s r hsr x K, fieldColumn r t hrt y K) := rfl
  rw [Measure.map_congr (hF μ hμ), Measure.map_congr (hF ν hν), e,
    ← Measure.map_map hΦ hpair, ← Measure.map_map hΦ hpair, map_rowCol_eq hμ hν hsr hrt x y]

/-- **Two points, different end times (DZ (20)).** -/
theorem map_pair_endTime_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t₁ t₂ : ℝ}
    (h₁ : s < t₁) (h₂ : t₁ < t₂) (x y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t₁ h₁ x y, fieldAt K s t₂ (h₁.trans h₂) x y)) =
      (ν : Measure Field).map
        (fun K => (fieldAt K s t₁ h₁ x y, fieldAt K s t₂ (h₁.trans h₂) x y)) := by
  refine map_eq_of_ae_rowCol hμ hν h₁ h₂ x y _ (fun p => (p.1 y, ratComp p))
    (((continuous_eval_const y).measurable.comp measurable_fst).prodMk measurable_ratComp)
    fun ρ hρ => ?_
  filter_upwards [ae_fieldAt_eq_ratComp hρ.2.1 h₁ h₂] with K hK
  rw [hK x y]
  rfl

/-- **Two points, different start times (DZ (20)).** -/
theorem map_pair_startTime_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s₁ s₂ t : ℝ}
    (h₁ : s₁ < s₂) (h₂ : s₂ < t) (x y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s₁ t (h₁.trans h₂) x y, fieldAt K s₂ t h₂ x y)) =
      (ν : Measure Field).map
        (fun K => (fieldAt K s₁ t (h₁.trans h₂) x y, fieldAt K s₂ t h₂ x y)) := by
  refine map_eq_of_ae_rowCol hμ hν h₁ h₂ x y _ (fun p => (ratComp p, p.2 x))
    (measurable_ratComp.prodMk ((continuous_eval_const x).measurable.comp measurable_snd))
    fun ρ hρ => ?_
  filter_upwards [ae_fieldAt_eq_ratComp hρ.2.1 h₁ h₂] with K hK
  rw [hK x y]
  rfl

/-- **Two points, different endpoints (DZ (20)).** -/
theorem map_pair_endPoint_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (x y₁ y₂ : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t hst x y₁, fieldAt K s t hst x y₂)) =
      (ν : Measure Field).map (fun K => (fieldAt K s t hst x y₁, fieldAt K s t hst x y₂)) := by
  have hΦ : Measurable fun f : C(ℝ, ℝ) => (f y₁, f y₂) :=
    (continuous_eval_const y₁).measurable.prodMk (continuous_eval_const y₂).measurable
  have h := congrArg (Measure.map fun f : C(ℝ, ℝ) => (f y₁, f y₂)) (map_fieldRow_eq hμ hν hst x)
  rwa [Measure.map_map hΦ (measurable_fieldRow s t hst x),
    Measure.map_map hΦ (measurable_fieldRow s t hst x)] at h

/-- **Two points, different start points (DZ (20)).** -/
theorem map_pair_startPoint_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (x₁ x₂ y : ℝ) :
    (μ : Measure Field).map (fun K => (fieldAt K s t hst x₁ y, fieldAt K s t hst x₂ y)) =
      (ν : Measure Field).map (fun K => (fieldAt K s t hst x₁ y, fieldAt K s t hst x₂ y)) := by
  have hΦ : Measurable fun f : C(ℝ, ℝ) => (f x₁, f x₂) :=
    (continuous_eval_const x₁).measurable.prodMk (continuous_eval_const x₂).measurable
  have h := congrArg (Measure.map fun f : C(ℝ, ℝ) => (f x₁, f x₂))
    (map_fieldColumn_eq hμ hν hst y)
  rwa [Measure.map_map hΦ (measurable_fieldColumn s t hst y),
    Measure.map_map hΦ (measurable_fieldColumn s t hst y)] at h

/-- **One-point laws.** -/
theorem map_fieldAt_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ}
    (hst : s < t) (x y : ℝ) :
    (μ : Measure Field).map (fun K => fieldAt K s t hst x y) =
      (ν : Measure Field).map (fun K => fieldAt K s t hst x y) := by
  have h := congrArg (Measure.map fun f : C(ℝ, ℝ) => f y) (map_fieldRow_eq hμ hν hst x)
  rwa [Measure.map_map (continuous_eval_const y).measurable (measurable_fieldRow s t hst x),
    Measure.map_map (continuous_eval_const y).measurable (measurable_fieldRow s t hst x)] at h

end KPZIdentification.DZ

end
