/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Regularize

/-!
# Strongly local regular Dirichlet forms

The domain is modeled by a complete space in the graph norm. The two
density conditions concern the same core of continuous compactly supported
representatives. No heat-equation conclusions occur in the form hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F)

/-- Regular symmetric Dirichlet form data, with strong locality.
Completeness in the form norm is required separately via CompleteSpace F. -/
structure IsDirichlet : Prop where
  injective : Function.Injective D.j
  dense : DenseRange D.j
  symm : ∀ a b, D.energy a b = D.energy b a
  nonneg : ∀ a, 0 ≤ D.energy a a
  graph : ∀ a, ‖a‖^2 = ‖D.j a‖^2 + D.energy a a
  markov : ∀ a, ∃ b, (∀ᵐ x ∂μ, D.j b x = min 1 (max 0 (D.j a x))) ∧
    D.energy b b ≤ D.energy a a
  core : Dense {a : F | ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ ⇑(D.j a) =ᵐ[μ] g}
  uniform : ∀ g : X → ℝ, Continuous g → HasCompactSupport g → ∀ ε : ℝ, 0 < ε →
    ∃ a : F, ∃ h : X → ℝ, Continuous h ∧ HasCompactSupport h ∧ ⇑(D.j a) =ᵐ[μ] h ∧
      ∀ x, |h x - g x| < ε
  stronglyLocal : ∀ O : Set X, IsOpen O → ∀ φ : F, D.Test O φ → ∀ f : F, ∀ c : ℝ,
    (∀ᵐ x ∂μ, x ∈ O → D.j f x = c) → D.energy f φ = 0

variable {D} {O U : Set X} {I : Set ℝ}

lemma IsDirichlet.locality (hd : D.IsDirichlet) : D.Local :=
  fun V hv φ hφ f => hd.stronglyLocal V hv φ hφ f 0

/-- Uniform approximation, scaling and Markov truncation produce an
element of F equal to one on a prescribed compact set. -/
theorem IsDirichlet.oneOn [LocallyCompactSpace X] (hd : D.IsDirichlet)
    {K : Set X} (hk : IsCompact K) : ∃ b : F, ∀ᵐ x ∂μ, x ∈ K → D.j b x = 1 := by
  obtain ⟨g,hg,_,hgc,_⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (by simp : Disjoint K (∅ : Set X))
  obtain ⟨a,h,_,_,he,ha⟩ := hd.uniform g g.continuous hgc (1/2) (by norm_num)
  obtain ⟨b,hb,_⟩ := hd.markov ((2:ℝ) • a)
  refine ⟨b,?_⟩
  rw [map_smul] at hb
  filter_upwards [hb,he,Lp.coeFn_smul (2:ℝ) (D.j a)] with x hx hx' hs
  intro hK
  rw [hx,hs,Pi.smul_apply,smul_eq_mul,hx',min_eq_left]
  have h1 : g x = 1 := hg hK
  exact le_trans (by linarith [(abs_lt.mp (ha x)).1] : (1:ℝ) ≤ 2*h x) (le_max_right _ _)

variable [LocallyCompactSpace X]

/-- Although constants need not lie in F globally, they solve the local
heat equation even on spaces of infinite measure. -/
theorem IsDirichlet.weak_const (hd : D.IsDirichlet) (c : ℝ)
    (hi : MeasurableSet I) (hu : MeasurableSet U) :
    D.Weak I U (fun _ _ => c) := by
  refine ⟨measurable_const.indicator (hi.prod hu),?_⟩
  intro J hj _ _ V hv hk _
  obtain ⟨b,hb⟩ := hd.oneOn hk
  let f := fun _ : ℝ => c • b
  have ha : ∀ᵐ x ∂μ, x ∈ V → D.j (c • b) x = c := by
    rw [map_smul]
    filter_upwards [hb,Lp.coeFn_smul c (D.j b)] with x hx he
    intro h
    rw [he,Pi.smul_apply,smul_eq_mul,hx (subset_closure h),mul_one]
  refine ⟨J.indicator f,⟨?_,?_⟩,?_⟩
  · rw [memLp_indicator_iff_restrict hj.measurableSet.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by simpa using hj.measure_lt_top⟩
    exact memLp_const _
  · refine Eventually.of_forall fun s hs => ?_
    rw [indicator_of_mem hs]
    exact ha
  have he : D.Equation J V f := by
    apply equation_of_slice contDiff_const hj
    intro t _ φ hφ
    rw [hd.stronglyLocal V hv φ hφ (c • b) c ha]
    simp
  exact he.indicator_window Subset.rfl Subset.rfl

theorem IsDirichlet.affine (hd : D.IsDirichlet) {u : ℝ → X → ℝ} (hw : D.Weak I U u)
    (hi : MeasurableSet I) (hu : MeasurableSet U) (a c : ℝ) :
    D.Weak I U (fun s x => a*u s x + c) :=
  (hw.smul a).add (hd.weak_const c hi hu)

end LiYau.FormData
