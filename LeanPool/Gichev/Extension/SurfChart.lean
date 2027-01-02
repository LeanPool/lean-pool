/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfIsothermal

/-!
# Nodal orders and indices in a surface chart
-/

@[expose] public section

/-!
A pointed surface coordinate is an open partial homeomorphism with its
actual domain, together with the metric coefficients in that coordinate.
The orientation used for the index is that of the parametrization.
All equations below are equations of germs. No global extension
or global eigenfunction assertion is built into the realization theorem.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace
open scoped ContDiff

/-- A local parametrization centered at `o` together with metric coefficients. -/
structure Chart {S : Type*} [TopologicalSpace S] (o : S) where
  /-- Local parametrization of the surface by an open subset of the complex plane. -/
  param : OpenPartialHomeomorph ℂ S
  origin : 0 ∈ param.source
  centre : param 0 = o
  /-- Metric coefficients in the coordinates of this chart. -/
  metric : MetricData

/-- The functions have no common zero in a punctured neighborhood of `o`. -/
def Punctured {S : Type*} [TopologicalSpace S] (o : S) (u v : S → ℝ) : Prop :=
  ∀ᶠ x in 𝓝[≠] o, u x ≠ 0 ∨ v x ≠ 0

namespace Chart
variable {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ}
  {c e : ℂ} {D : ℤ} {μ ν : ℝ} {a : Chart o}

/-- Express a surface function in the planar coordinates of the chart. -/
def pull (a : Chart o) (u : S → ℝ) : Plane := u ∘ a.param
/-- Compose a planar function with the inverse chart to obtain a surface function. -/
def extend (a : Chart o) (u : Plane) : S → ℝ := u ∘ a.param.symm

/-- The first nonzero derivative in chart coordinates has order `k`. -/
def Order (a : Chart o) (u : S → ℝ) (k : ℕ) := JetOrder (a.pull u) k
/-- Homogeneous Taylor term of order `k` in the chart coordinates. -/
def Taylor (a : Chart o) (u : S → ℝ) (k : ℕ) := taylorTerm (a.pull u) k
/-- The pair of functions has local degree `D` in this chart. -/
def Index (a : Chart o) (u v : S → ℝ) (D : ℤ) := LocalDegree (couple (a.pull u) (a.pull v)) D
/-- The chart representative is harmonic for the chart metric. -/
def Harmonic (a : Chart o) (u : S → ℝ) := a.metric.Harmonic (a.pull u)
/-- The chart representative solves the Laplace–Beltrami eigenvalue equation with parameter `μ`. -/
def Eigen (a : Chart o) (u : S → ℝ) (μ : ℝ) := a.metric.Eigen (a.pull u) μ

/-- A harmonic germ has order `k` and leading term specified by `c` in this chart. -/
def Prescribed (a : Chart o) (u : S → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  a.Harmonic u ∧ a.Order u k ∧ a.Taylor u k = piece k c

/-- Two harmonic germs with the given leading terms realize index `D` at an isolated zero. -/
def Occurs (a : Chart o) (k l : ℕ) (c e : ℂ) (D : ℤ) : Prop :=
  ∃ u v : S → ℝ, a.Prescribed u k c ∧ a.Prescribed v l e ∧
    u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D

lemma origin_eq (a : Chart o) (u : S → ℝ) : a.pull u 0 = u o := by
  simp [pull, a.centre]

lemma pull_extend (a : Chart o) (f : Plane) : a.pull (a.extend f) =ᶠ[𝓝 0] f := by
  filter_upwards [a.param.open_source.mem_nhds a.origin] with z hz
  exact congrArg f (a.param.left_inv hz)

lemma target (a : Chart o) : o ∈ a.param.target :=
  (congrArg (fun x => x ∈ a.param.target) a.centre).mp (a.param.map_source a.origin)

lemma back_centre (a : Chart o) : a.param.symm o = 0 :=
  (congrArg a.param.symm a.centre.symm).trans (a.param.left_inv a.origin)

lemma outward (a : Chart o) : Tendsto a.param (𝓝[≠] 0) (𝓝[≠] o) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have c := (a.param.continuousAt a.origin).tendsto
    rw [a.centre] at c
    exact c.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (a.param.open_source.mem_nhds a.origin)] with z hz hs
  intro eq
  exact hz ((a.param.left_inv hs).symm.trans ((congrArg a.param.symm eq).trans a.back_centre))

lemma inward (a : Chart o) : Tendsto a.param.symm (𝓝[≠] o) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have c := (a.param.symm.continuousAt a.target).tendsto
    rw [a.back_centre] at c
    exact c.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (a.param.open_target.mem_nhds a.target)] with z hz hs
  intro eq
  exact hz ((a.param.right_inv hs).symm.trans ((congrArg a.param eq).trans a.centre))

theorem isolated_iff (a : Chart o) :
    Punctured o u v ↔ Isolated (couple (a.pull u) (a.pull v)) := by
  constructor
  · intro h
    filter_upwards [a.outward.eventually h] with z hz
    intro eq
    exact hz.elim (fun n => n (congrArg Complex.re eq)) (fun n => n (congrArg Complex.im eq))
  intro h
  filter_upwards [a.inward.eventually h,
    mem_nhdsWithin_of_mem_nhds (a.param.open_target.mem_nhds a.target)] with z hz hs
  by_contra! e
  apply hz
  simp [couple, pull, a.param.right_inv hs, e.1, e.2, Complex.ext_iff]

theorem eigen_index (r : a.metric.Regular) (hk : 0 < k) (hl : 0 < l)
    (su : Smooth (a.pull u)) (sv : Smooth (a.pull v)) (hu : a.Order u k) (hv : a.Order v l)
    (eu : a.Eigen u μ) (ev : a.Eigen v ν) (iso : Punctured o u v) :
    u o = 0 ∧ v o = 0 ∧ ∃! D : ℤ, a.Index u v D ∧ D.natAbs ≤ Nat.gcd k l := by
  have H := MetricData.eigen_index r hk hl su sv hu hv eu ev (a.isolated_iff.mp iso)
  rw [a.origin_eq, a.origin_eq] at H
  exact H

theorem leading_form (h : a.metric.Isothermal) (p : a.Harmonic u) (hk : 0 < k)
    (ho : a.Order u k) : ∃ c : ℂ, c ≠ 0 ∧ a.Taylor u k = piece k c :=
  MetricData.leading_form h p hk ho

lemma prescribed_iff (h : a.metric.Isothermal) (hk : 0 < k) (n : c ≠ 0) :
    a.Prescribed u k c ↔ Leading (a.pull u) k c :=
  MetricData.prescribed_iff h hk n

lemma extend_leading (a : Chart o) {f : Plane} (z : Leading f k c) :
    Leading (a.pull (a.extend f)) k c := by
  have H := a.pull_extend f
  refine ⟨(harmonicAt_congr_nhds H).mpr z.1, H.self_of_nhds.trans z.2.1, fun x => ?_⟩
  apply (z.2.2 x).congr'
  filter_upwards [(rayPt_tendsto x).eventually H] with r hr
  rw [hr]

lemma extend_index (a : Chart o) {f g : Plane} (d : LocalDegree (couple f g) D) :
    a.Index (a.extend f) (a.extend g) D := by
  apply d.congr
  filter_upwards [a.pull_extend f, a.pull_extend g] with z u v
  exact Complex.ext u.symm v.symm

lemma lift_pair (h : a.metric.Isothermal) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) {f g : Plane} (u : Leading f k c) (v : Leading g l e)
    (d : LocalDegree (couple f g) D) :
    a.Prescribed (a.extend f) k c ∧ a.Prescribed (a.extend g) l e ∧
    a.extend f o = 0 ∧ a.extend g o = 0 ∧ Punctured o (a.extend f) (a.extend g) ∧
    a.Index (a.extend f) (a.extend g) D := by
  have U := a.extend_leading u
  have V := a.extend_leading v
  have D' : LocalDegree (couple (a.pull (a.extend f)) (a.pull (a.extend g))) D :=
    a.extend_index d
  exact ⟨(prescribed_iff h hk n).mpr U, (prescribed_iff h hl m).mpr V,
    (a.origin_eq _).symm.trans U.2.1, (a.origin_eq _).symm.trans V.2.1,
    a.isolated_iff.mpr D'.isolated, D'⟩

/-- Both directions, including realization as local functions on the surface. -/
theorem occurs_iff (h : a.metric.Isothermal) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) : a.Occurs k l c e D ↔ PairRange k l c e D := by
  constructor
  · rintro ⟨u, v, U, V, _, _, _, d⟩
    exact ⟨_, _, (prescribed_iff h hk n).mp U, (prescribed_iff h hl m).mp V, d⟩
  rintro ⟨f, g, u, v, d⟩
  exact ⟨_, _, lift_pair h hk hl n m u v d⟩

theorem shared_indices (h : a.metric.Isothermal) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : SharedRay k l c e) :
    a.Occurs k l c e D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l :=
  (occurs_iff h hk hl n m).trans (shared_spectrum hk hl n m ray)

theorem separated_indices (h : a.metric.Isothermal) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (ray : ¬SharedRay k l c e) :
    (∃! D, a.Occurs k l c e D) ∧
    ∀ D, a.Occurs k l c e D → D = 0 ∨ D.natAbs = k.gcd l := by
  simp_rw [occurs_iff h hk hl n m]
  exact ⟨separate_unique hk hl n ray, fun _ => separate_restriction hk hl n ray⟩

end Chart
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
