/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfCovariance
public import LeanPool.Gichev.Extension.SurfPolynomial

/-!
# Reduction of the surface problem to isothermal coordinates
-/

@[expose] public section

/-!
Harmonicity in a reference chart, and Taylor forms in a prescribed
oriented isothermal chart. The degree and orders in the conclusions are
computed in the reference chart. We need the metric pullback law, not
an assumption that the functions solve a Euclidean equation.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ}
  {D : ℤ} {a b : Chart o} {c e : ℂ} {μ : ℝ}

/-- The second chart is isothermal for the metric of the first and preserves orientation. -/
structure IsothermalFor (a b : Chart o) : Prop where
  regular : a.metric.Regular
  compatible : a.Compatible b
  oriented : 0 < jac (a.transition b)
  tensor : a.metric.Pullback b.metric (a.transition b)
  conformal : b.metric.Isothermal

lemma Compatible.symm (h : a.Compatible b) : b.Compatible a := ⟨h.backward, h.forward⟩

lemma Compatible.twice (h : a.Compatible b) (s : ContDiffAt ℝ 2 (a.pull u) 0) :
    ContDiffAt ℝ 2 (b.pull u) 0 := by
  have t : ContDiffAt ℝ 2 (a.pull u) (a.transition b 0) := by rwa [transition_zero]
  have d := (Filter.Eventually.self_of_nhds h.forward).of_le (m := 2) (by simp)
  exact (t.comp _ d).congr_of_eventuallyEq (a.pull_transition b u).symm

lemma transition_tendsto (a b : Chart o) : Tendsto (a.transition b) (𝓝 0) (𝓝 0) := by
  have t := (b.param.continuousAt b.origin).tendsto
  have s := (a.param.symm.continuousAt a.target).tendsto
  rw [b.centre] at t
  rw [a.back_centre] at s
  exact s.comp t

lemma transition_zero_iff (a b : Chart o) (w : Plane) :
    w ∘ a.transition b =ᶠ[𝓝 0] 0 ↔ w =ᶠ[𝓝 0] 0 := by
  constructor
  · intro h
    filter_upwards [(b.transition_tendsto a).eventually h, b.transition_inverse a] with z hz e
    exact (congrArg w e).symm.trans hz
  intro h
  exact (a.transition_tendsto b).eventually h

theorem IsothermalFor.laplace (h : a.IsothermalFor b) (s : ContDiffAt ℝ 2 (a.pull u) 0) :
    b.metric.laplace (b.pull u) =ᶠ[𝓝 0] a.metric.laplace (a.pull u) ∘ a.transition b :=
  (b.metric.laplace_congr (a.pull_transition b u).symm).trans
    (MetricData.covariance h.regular h.tensor h.compatible.forward (a.transition_zero b)
      h.oriented s)

theorem IsothermalFor.harmonic (h : a.IsothermalFor b) : a.Harmonic u ↔ b.Harmonic u := by
  constructor
  · rintro ⟨s, w⟩
    exact ⟨h.compatible.twice s, (h.laplace s).trans ((a.transition_zero_iff b _).mpr w)⟩
  rintro ⟨s, w⟩
  have d := h.compatible.symm.twice s
  exact ⟨d, (a.transition_zero_iff b _).mp ((h.laplace d).symm.trans w)⟩

theorem IsothermalFor.euclidean (h : a.IsothermalFor b) :
    a.Harmonic u ↔ HarmonicAt (b.pull u) 0 :=
  h.harmonic.trans (MetricData.isothermal_iff h.conformal)

lemma IsothermalFor.smooth (h : a.IsothermalFor b) (p : a.Harmonic u) : Smooth (a.pull u) :=
  h.compatible.symm.smooth (h.conformal.smooth (h.harmonic.mp p))

theorem IsothermalFor.leading (h : a.IsothermalFor b) (p : a.Harmonic u)
    (hk : 0 < k) (ho : a.Order u k) :
    ∃ c : ℂ, c ≠ 0 ∧ b.Taylor u k = piece k c ∧
      a.Taylor u k ∘ fderiv ℝ (a.transition b) 0 = piece k c := by
  obtain ⟨o, w⟩ := change_order h.compatible (h.smooth p) ho
  obtain ⟨c, n, e⟩ := leading_form h.conformal (h.harmonic.mp p) hk o
  exact ⟨c, n, e, w.symm.trans e⟩

theorem IsothermalFor.index_iff (h : a.IsothermalFor b) (p : a.Harmonic u)
    (q : a.Harmonic v) : a.Index u v D ↔ b.Index u v D := by
  have s := h.smooth p
  have t := h.smooth q
  refine ⟨oriented_index h.compatible h.oriented s t, ?_⟩
  intro d
  have i := a.isolated_iff.mp (b.isolated_iff.mpr (LocalDegree.isolated d))
  obtain ⟨m, M, _⟩ := degree_exists (pair_cont s t) i
  have eq := unique_degree (pair_cont (h.compatible.smooth s) (h.compatible.smooth t))
    (oriented_index h.compatible h.oriented s t M) d
  exact eq ▸ M

/-- Harmonicity and order in chart `a` with the leading term prescribed in chart `b`. -/
def Initial (a b : Chart o) (u : S → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  a.Harmonic u ∧ a.Order u k ∧ b.Taylor u k = piece k c

/-- Indices in chart `a` attainable with leading terms specified in chart `b`. -/
def RangeAt (a b : Chart o) (k l : ℕ) (c e : ℂ) (D : ℤ) : Prop :=
  ∃ u v : S → ℝ, a.Initial b u k c ∧ a.Initial b v l e ∧
    u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D

lemma IsothermalFor.initial (h : a.IsothermalFor b) :
    a.Initial b u k c ↔ b.Prescribed u k c := by
  constructor
  · rintro ⟨p, j, w⟩
    exact ⟨h.harmonic.mp p, (change_order h.compatible (h.smooth p) j).1, w⟩
  rintro ⟨p, j, w⟩
  exact ⟨h.harmonic.mpr p, (change_order h.compatible.symm (h.conformal.smooth p) j).1, w⟩

theorem IsothermalFor.range (h : a.IsothermalFor b) :
    a.RangeAt b k l c e D ↔ b.Occurs k l c e D := by
  constructor
  · rintro ⟨u, v, p, q, uz, vz, i, d⟩
    exact ⟨u, v, h.initial.mp p, h.initial.mp q, uz, vz, i, (h.index_iff p.1 q.1).mp d⟩
  rintro ⟨u, v, p, q, uz, vz, i, d⟩
  have P := h.initial.mpr p
  have Q := h.initial.mpr q
  exact ⟨u, v, P, Q, uz, vz, i, (h.index_iff P.1 Q.1).mpr d⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart
end
