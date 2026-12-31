/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import LeanPool.KPZDirectedLandscape.Identification.Independence.PointwiseLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Independence of two-time slices on touching intervals (A-K4 node U1)

`incrementIndependent μ` gives independence of the two-time spatial slices
`(x, y) ↦ K(x, s_i; y, t_i)` for finitely many pairwise disjoint *closed* intervals `[s_i, t_i]`.
Here it is extended to intervals that are only pairwise disjoint as *open* intervals, so that
endpoints may touch (DOV arXiv:1812.00309, the remark after Definition 1.4: "extends to intervals
that share an endpoint by continuity"; Dauvergne–Zhang arXiv:2412.13032, Definition 2.1).

Proof: replace each `[s_i, t_i]` by `[s_i + (t_i - s_i)/(n+2), t_i]`. These closed intervals
are pairwise disjoint, so the shrunk slices are independent. For every continuous field `K`
the shrunk slices converge to the original slices in `C(ℝ × ℝ, ℝ)` (compact-open topology),
and independence passes to the almost-sure limit (`indep_iIndepFun_of_ae_tendsto`).
-/

public section

namespace KPZIdentification.Independence

open Filter MeasureTheory ProbabilityTheory Set KPZDirectedLandscape
open scoped Topology

/-- The space-time points `(x, u; y, t)` of the slice with start time `u < t`, as a continuous
family in `u`. -/
@[expose] def touchSlicePoints (t : ℝ) : C({u : ℝ // u < t}, C(ℝ × ℝ, R4up)) :=
  ContinuousMap.curry
    ⟨fun p : {u : ℝ // u < t} × (ℝ × ℝ) => ⟨(p.2.1, p.1.val, p.2.2, t), p.1.property⟩, by fun_prop⟩

/-- The host's two-time slice is the composition with `touchSlicePoints`. -/
theorem touchSlice_eq_comp (K : Field) {s t : ℝ} (hst : s < t) :
    K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, s, z.2, t), hst⟩, by fun_prop⟩ =
      K.comp (touchSlicePoints t ⟨s, hst⟩) :=
  ContinuousMap.ext fun _ => rfl

/-- The two-time slice depends continuously on its start time. -/
theorem tendsto_touchSlice {K : Field} {t : ℝ} {a : ℕ → ℝ} {s : ℝ} (ha : ∀ n, a n < t)
    (hs : s < t) (hlim : Tendsto a atTop (𝓝 s)) :
    Tendsto (fun n => K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, a n, z.2, t), ha n⟩, by fun_prop⟩) atTop
      (𝓝 (K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, s, z.2, t), hs⟩, by fun_prop⟩)) := by
  simp_rw [touchSlice_eq_comp]
  have hsub : Tendsto (fun n => (⟨a n, ha n⟩ : {u : ℝ // u < t})) atTop (𝓝 ⟨s, hs⟩) :=
    tendsto_subtype_rng.mpr hlim
  exact ((ContinuousMap.continuous_postcomp K).tendsto _).comp
    (((touchSlicePoints t).continuous.tendsto _).comp hsub)

/-- A two-time slice is a measurable function of the field. -/
theorem measurable_touchSlice {s t : ℝ} (hst : s < t) :
    Measurable (fun K : Field => K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, s, z.2, t), hst⟩, by fun_prop⟩)
      :=
  (ContinuousMap.continuous_precomp _).measurable

/-- Shrinking the left endpoints keeps open-disjoint intervals apart as closed intervals. -/
theorem disjoint_Icc_of_disjoint_Ioo {s₁ t₁ s₂ t₂ a₁ a₂ : ℝ} (h₁ : s₁ < a₁) (h₂ : s₂ < a₂)
    (h : Disjoint (Ioo s₁ t₁) (Ioo s₂ t₂)) : Disjoint (Icc a₁ t₁) (Icc a₂ t₂) := by
  rw [Ioo_disjoint_Ioo] at h
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  have hmax : max s₁ s₂ < max a₁ a₂ :=
    max_lt (lt_max_of_lt_left h₁) (lt_max_of_lt_right h₂)
  have hx : max a₁ a₂ ≤ min t₁ t₂ :=
    (max_le hx₁.1 hx₂.1).trans (le_min hx₁.2 hx₂.2)
  linarith

/-- The shrunk left endpoint `s + (t - s)/(n + 2)`. -/
noncomputable def touchShrink (s t : ℝ) (n : ℕ) : ℝ := s + (t - s) / ((n : ℝ) + 2)

theorem lt_touchShrink {s t : ℝ} (hst : s < t) (n : ℕ) : s < touchShrink s t n := by
  unfold touchShrink
  have : 0 < (t - s) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hst) (by positivity)
  linarith

theorem touchShrink_lt {s t : ℝ} (hst : s < t) (n : ℕ) : touchShrink s t n < t := by
  unfold touchShrink
  have hn : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
  have : (t - s) / ((n : ℝ) + 2) < t - s := div_lt_self (sub_pos.mpr hst) hn
  linarith

theorem tendsto_touchShrink (s t : ℝ) : Tendsto (touchShrink s t) atTop (𝓝 s) := by
  have h : Tendsto (fun n : ℕ => (t - s) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  rw [show touchShrink s t = fun n : ℕ => s + (t - s) / ((n : ℝ) + 2) from rfl]
  simpa using (tendsto_const_nhds (x := s)).add h

/-- **Touching independence (U1).** Under `incrementIndependent μ`, the two-time slices
`(x, y) ↦ K(x, s_i; y, t_i)` are independent whenever the *open* intervals `(s_i, t_i)` are
pairwise disjoint (endpoints may coincide). -/
theorem iIndepFun_slice_of_disjoint_Ioo {μ : FieldLaw} (hμ : incrementIndependent μ)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    iIndepFun (β := fun _ => C(ℝ × ℝ, ℝ))
      (fun i K => K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, s i, z.2, t i), hst i⟩, by fun_prop⟩)
      (μ : Measure Field) := by
  have ha : ∀ n i, touchShrink (s i) (t i) n < t i := fun n i => touchShrink_lt (hst i) n
  refine indep_iIndepFun_of_ae_tendsto (X := fun _ => C(ℝ × ℝ, ℝ))
    (Y := fun n i K =>
      K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, touchShrink (s i) (t i) n, z.2, t i), ha n i⟩, by fun_prop⟩)
    (fun n i => measurable_touchSlice (ha n i)) (fun i => measurable_touchSlice (hst i))
    (ae_of_all _ fun K i => tendsto_touchSlice (ha · i) (hst i) (tendsto_touchShrink _ _))
    (Eventually.of_forall fun n => ?_)
  refine hμ k (fun i => touchShrink (s i) (t i) n) t (ha n) fun i j hij => ?_
  exact disjoint_Icc_of_disjoint_Ioo (lt_touchShrink (hst i) n) (lt_touchShrink (hst j) n)
    (hdisj hij)

/-- **Touching independence (U1)** for a law satisfying `IsDLLaw`. -/
theorem isDLLaw_iIndepFun_slice_of_disjoint_Ioo {μ : FieldLaw} (hμ : IsDLLaw μ)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :
    iIndepFun (β := fun _ => C(ℝ × ℝ, ℝ))
      (fun i K => K.comp ⟨fun (z : ℝ × ℝ) => ⟨(z.1, s i, z.2, t i), hst i⟩, by fun_prop⟩)
      (μ : Measure Field) :=
  iIndepFun_slice_of_disjoint_Ioo hμ.1 k s t hst hdisj

end KPZIdentification.Independence

end
