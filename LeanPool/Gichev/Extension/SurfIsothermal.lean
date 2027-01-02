/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfMetric
public import LeanPool.Gichev.Three.FixedForms

/-!
# Elliptic leading terms and indices in isothermal coordinates
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace Laplacian
open scoped ContDiff

variable {u v : Plane} {k l : ℕ} {D : ℤ} {M : Symbol} {L K : Operator}

/-- Version with the usual (first nonzero Fréchet differential) orders. -/
theorem elliptic_jet_index (hk : 0 < k) (hl : 0 < l) (su : Smooth u) (sv : Smooth v)
    (hu : JetOrder u k) (hv : JetOrder v l)
    (a : L.Regular) (b : K.Regular) (common : L.Common K)
    (sol : L.Solves u) (sol' : K.Solves v)
    (iso : Isolated (couple u v)) :
    u 0 = 0 ∧ v 0 = 0 ∧ ∃! D : ℤ,
      LocalDegree (couple u v) D ∧ D.natAbs ≤ Nat.gcd k l :=
  elliptic_index hk hl su sv ((order_iff su).mp hu) ((order_iff sv).mp hv)
    a b common sol sol' iso

/-- One oriented normalization of the *actual* leading Taylor form. -/
theorem elliptic_leading (hk : 0 < k) (s : Smooth u) (h : JetOrder u k)
    (a : L.Regular) (sol : L.Solves u) {α : ℝ} (n : α ≠ 0) (m : L.symbol 0 = M.scale α)
    {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) (chol : M = ⟨x ^ 2, x * y, y ^ 2 + z ^ 2⟩) :
    ∃ c : ℂ, c ≠ 0 ∧ taylorTerm u k ∘ triangular x y z = piece k c := by
  obtain ⟨p, np⟩ := h.limits s
  have sm := (freeze a s sol p).1
  have A := normalized_harmonic sm (principal_eq n m s a sol p) chol
  exact frozen_form hk (p.linear _) (nonzero_linear np (triangular_surj hx hz _)) A

lemma Smooth.twice (h : Smooth u) : ContDiffAt ℝ 2 u 0 :=
  (Filter.Eventually.self_of_nhds h).of_le (by simp)

lemma piece_nonzero (hk : 0 < k) {c : ℂ} (n : c ≠ 0) : piece k c ≠ 0 := by
  intro e
  apply n
  apply piece_inj hk
  intro x
  rw [e]
  simp [piece]

namespace MetricData
variable {g : MetricData} {μ ν : ℝ}

/-- Eigenvalues need not be equal, and the coordinate need not be isothermal. -/
theorem eigen_index (r : g.Regular) (hk : 0 < k) (hl : 0 < l)
    (su : Smooth u) (sv : Smooth v) (hu : JetOrder u k) (hv : JetOrder v l)
    (eu : g.Eigen u μ) (ev : g.Eigen v ν) (iso : Isolated (couple u v)) :
    u 0 = 0 ∧ v 0 = 0 ∧ ∃! D : ℤ,
      LocalDegree (couple u v) D ∧ D.natAbs ≤ Nat.gcd k l :=
  elliptic_jet_index hk hl su sv hu hv (r.op μ) (r.op ν) (r.common μ ν)
    (eu.solves r su.twice) (ev.solves r sv.twice) iso

/-- Near zero the metric is a positive scalar multiple of the Euclidean metric. -/
def Isothermal (g : MetricData) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), 0 < g.E z ∧ g.F z = 0 ∧ g.G z = g.E z

lemma Isothermal.coeff (h : g.Isothermal) :
    ∀ᶠ z in 𝓝 (0 : ℂ), g.vol z = g.E z ∧ g.A z = 1 ∧ g.B z = 0 ∧ g.C z = 1 := by
  filter_upwards [h] with z hz
  have a : g.vol z = g.E z := by
    rw [vol, det, hz.2.1, hz.2.2, ←pow_two, zero_pow two_ne_zero, sub_zero,
      Real.sqrt_sq hz.1.le]
  simp [A, B, C, a, hz.2.1, hz.2.2, hz.1.ne']

lemma Isothermal.divergence_eq (h : g.Isothermal) (s : ContDiffAt ℝ 2 u 0) :
    g.divergence u =ᶠ[𝓝 0] Δ u := by
  have x : row g.A g.B u =ᶠ[𝓝 0] (fun z => first u z 1) := by
    filter_upwards [h.coeff] with z hz
    simp [row, hz.2.1, hz.2.2.1]
  have y : row g.B g.C u =ᶠ[𝓝 0] (fun z => first u z Complex.I) := by
    filter_upwards [h.coeff] with z hz
    simp [row, hz.2.2.1, hz.2.2.2]
  filter_upwards [x.fderiv (𝕜 := ℝ), y.fderiv (𝕜 := ℝ), s.eventually (by simp)] with z ex ey d
  rw [laplacian_second, ← derivative_first d, ← derivative_first d, divergence]
  exact congrArg₂ (· + ·) (congrArg (fun a : ℂ →L[ℝ] ℝ => a 1) ex)
    (congrArg (fun a : ℂ →L[ℝ] ℝ => a Complex.I) ey)

/-- In an isothermal chart, the two metric density factors cancel inside
the divergence. Only the outer reciprocal conformal factor remains. -/
theorem isothermal_laplace (h : g.Isothermal) (s : ContDiffAt ℝ 2 u 0) :
    g.laplace u =ᶠ[𝓝 0] (fun z => (Δ u) z / g.E z) := by
  filter_upwards [h.coeff, h.divergence_eq s] with z a e
  rw [laplace, e, a.1]

theorem isothermal_iff (h : g.Isothermal) : g.Harmonic u ↔ HarmonicAt u 0 := by
  constructor
  · rintro ⟨s, a⟩
    refine ⟨s, ?_⟩
    filter_upwards [a, h, isothermal_laplace h s] with z hz p e
    rw [e] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right p.1.ne'
  rintro ⟨s, a⟩
  refine ⟨s, ?_⟩
  filter_upwards [a, isothermal_laplace h s] with z hz e
  rw [e, hz, Pi.zero_apply, zero_div]

lemma Isothermal.smooth (h : g.Isothermal) (a : g.Harmonic u) : Smooth u := by
  filter_upwards [((isothermal_iff h).mp a).eventually] with z hz
  exact (HarmonicAt.analyticAt (show HarmonicAt u z from hz)).contDiffAt

theorem leading_form (h : g.Isothermal) (a : g.Harmonic u) (hk : 0 < k) (o : JetOrder u k) :
    ∃ c : ℂ, c ≠ 0 ∧ taylorTerm u k = piece k c := by
  obtain ⟨r, n⟩ := o.limits (h.smooth a)
  obtain ⟨c, e⟩ := harmonic_ray_limits ((isothermal_iff h).mp a) hk r
  refine ⟨c, ?_, e⟩
  intro hc
  apply n
  ext z
  simp [e, hc, piece]

/-- A harmonic germ has the prescribed order and leading homogeneous term. -/
def Prescribed (g : MetricData) (u : Plane) (k : ℕ) (c : ℂ) : Prop :=
  g.Harmonic u ∧ JetOrder u k ∧ taylorTerm u k = piece k c

lemma prescribed_iff (h : g.Isothermal) (hk : 0 < k) {c : ℂ} (n : c ≠ 0) :
    g.Prescribed u k c ↔ Leading u k c := by
  constructor
  · rintro ⟨a, o, e⟩
    exact rayLimits_leading ((isothermal_iff h).mp a) hk (e ▸ (o.limits (h.smooth a)).1)
  intro w
  have a := (isothermal_iff h).mpr w.1
  have s := h.smooth a
  have r := leading_rayLimits hk w
  have o := (order_iff s).mpr (show HasOrder u k from ⟨_, r, piece_nonzero hk n⟩)
  exact ⟨a, o, funext fun z => tendsto_nhds_unique ((o.limits s).1 z) (r z)⟩

end MetricData
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
