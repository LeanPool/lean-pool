/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Compactness.Compact
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import LeanPool.Hilbert16.Proof.Geometry.AlignedPeriodicTube
public import LeanPool.Hilbert16.Proof.Geometry.AnnularPeriodicCrossings
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Finite first-return chains from nearby periodic orbits

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_PeriodicTubeCapture`.

The geometric capture step supplies finite closed chains for the same actual return map
used in the source. Together with scalar exclusion of such chains, it implies isolation
in the frozen target's sense. The two geometric substeps are the separate obligations
`G14C_AlignedPeriodicTube` and `G14C_AnnularPeriodicCrossings`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- Every periodic solution contained in a sufficiently small neighborhood of the reference
orbit yields a finite closed chain of the supplied first-return map in the prescribed
open interval `J`, with its successive return times adding up to its supplied period.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G14C_PeriodicTubeCapture`.
The proof expands the geometric capture argument omitted by the source.

The reference and competing curves satisfy the existing `Hilbert16Target.PeriodicSolution`.
The input section and return data are exactly those of `returnOrbitIsolation`, without
its two derivative hypotheses on `P`. The sets `I`, `V`, and `J` are open real intervals.
All supplied functions are total, but smoothness and the trajectory equation are required
only on the displayed open domains. The open set `Ω` contains the whole closed flight
strip, including both endpoints. Smoothness of `γ` is derived from its ODE by induction
on differentiability order; no initial agreement with `η · a` is added. The neighborhood
`U` is chosen before `β` and `L`.

The total sequences `x` and `d` are constrained only through index `m`. Their initial
time is zero and final time is exactly `L`; closure includes both section endpoints.
Membership and section identities hold for `k ≤ m`, and both transition equations hold
for `k < m`. The positive natural number `m` counts all turns of a possibly repeated
period. There is no derivative assumption on `P`, invariant-interval assumption,
invariance assumption on `U`, or global completeness assumption on the field.

Proof:

1. Bootstrap the reference curve directly from its ODE. Write f=fieldValue X. PolynomialJacobian
   gives global smoothness of f. The supplied ODE implies differentiability and continuity of
   gamma and identifies deriv gamma with f composed with gamma. Prove ContDiff Real n gamma by
   induction on the natural n. The zero case is continuity. For the successor, the induction
   hypothesis and smoothness of f make f composed with gamma C^n, and contDiff_succ_iff_deriv
   upgrades gamma to C^(n+1). The extra analytic clause of that Mathlib theorem is vacuous at
   finite n. Finally contDiff_infty assembles all finite orders. This derives smoothness
   directly from the ODE and the same polynomial-field regularity; no identification of gamma
   with eta, completeness, or nearby-flow existence is required.

2. Exclude self intersections within the first period. If 0<=u<v<T and gamma(u)=gamma(v), the
   translated curves t↦gamma(u+t) and t↦gamma(v+t) solve the same C1 autonomous field on all
   real times, by translation of the supplied derivatives. Apply continuousEndpointUniqueness
   with state domain and time domain both univ and initial time 0. The domain is open, the field
   is C1 there, the time domain is order connected, both curves are continuous and take values
   in univ, and their ODEs hold on its interior. At time -u this gives gamma(0)=gamma(v-u).
   Since 0<v-u<T and gamma(0)=iota(a) with a in I, this contradicts the no-earlier-section-hit
   premise. The reverse ordering follows by symmetry, proving injectivity on [0,T). The existing
   uniqueness theorem internally supplies compact Lipschitz bounds; no global Lipschitz constant
   is assumed.

3. Obtain the aligned annular chart. Apply alignedPeriodicTube to f,gamma,T and the given
   transverse section. PolynomialJacobian gives smoothness of f; step 1 gives smoothness of
   gamma; step 2 gives half-open injectivity. The given PeriodicSolution provides positive T,
   periodicity and the ODE. Nonvanishing of the reference field is supplied, as are the section
   smoothness, its initial identity, and transversality at a in V subset I. Obtain epsilon,H
   with the exact phase-zero section identity, smoothness and periodicity, positive inverse
   phase speed, and homeomorphisms onto the images of every smaller positive strip. The
   quantitative lower bound 3/4 implies the strictly positive speed needed by
   annularPeriodicCrossings.

4. Choose the narrow neighborhood using continuity. Openness of J and a in J give rho>0 with
   ball(a,rho) subset J. Smoothness of P on open V implies continuity at a; using P(a)=a, choose
   sigma>0 such that |u-a|<sigma implies |P(u)-a|<epsilon. Let
   delta=min(epsilon,min(rho,sigma)). It is positive and at most epsilon. Whenever |r|<delta,
   a+r lies in J and |P(a+r)-a|<epsilon. Set U=H image (Real times (-delta,delta)); the chart
   theorem gives U open and range gamma subset U. Only open-radius bounds are used, so no
   closed-radius or invariant-neighborhood hypothesis is needed.

5. Extract the finite closed list of actual cut hits. For any supplied periodic beta,L with
   range beta subset U, apply annularPeriodicCrossings using the broad epsilon chart and the
   narrow radius delta. The field is continuous by PolynomialJacobian; beta has positive period,
   periodicity and the required derivative by PeriodicSolution. The chart homeomorphism and
   forward formula come from step 3 at radius epsilon, and its phase bound gives positive
   inverse speed. Obtain s,m>0,d,r with d(0)=0,d(m)=L,r(m)=r(0), increasing consecutive times,
   radial membership, exact cut hits and no broad-cut hits between them. Define x(k)=a+r(k) for
   every natural k. For k<=m the narrow-radius bounds give x(k) in J and
   beta(s+d(k))=iota(x(k)). Closure of r gives closure of x.

6. Compare each supplied return flight on its full closed time interval. Fix k<m, write u=x(k)
   in J subset V, theta=tau(u)>0 and Delta=d(k+1)-d(k)>0. On [0,theta], hstrip puts (t,u) in
   Omega, so the supplied eta ODE gives HasDerivAt for t↦eta(t,u) at every point, hence
   continuity on the closed interval. The shifted beta curve t↦beta(s+d(k)+t) is globally
   differentiable by translation and solves the same field. Apply continuousEndpointUniqueness
   on [0,theta], with initial time 0, state domain univ, and the C1 field from
   PolynomialJacobian. Every state-membership premise is trivial for univ; the closed interval
   is order connected; interior ODEs follow from the displayed derivatives. Initial equality
   follows from eta(0,u)=iota(u)=beta(s+d(k)). Thus both curves agree on the full closed flight.
   The uniqueness theorem handles the endpoint initial time, so no interval enlargement is
   required.

7. Identify the return time and section coordinate. If Delta<theta, comparison at Delta gives
   eta(Delta,u)=beta(s+d(k+1))=iota(x(k+1)), a point in the whole section iota image I,
   contradicting the no-intermediate-section-hit premise for the supplied eta flight. If
   theta<Delta, comparison at theta and the endpoint equation give
   beta(s+d(k)+theta)=iota(P(u)). The choice of delta gives |P(u)-a|<epsilon, so the cut
   identity makes this equal to H(0,P(u)-a), a broad-cut hit strictly between consecutive d
   values, also impossible. Therefore theta=Delta, or d(k+1)=d(k)+tau(x(k)). Comparing the
   common endpoint with the next hit yields iota(x(k+1))=iota(P(u)); both arguments lie in I,
   and injectivity of the given subtype embedding gives x(k+1)=P(u). All claimed finite-chain
   equations follow without requiring any invariance or least period.

Edge cases: a center with `P = id` satisfies capture and gives constant chains at nearby
coordinates; it does not imply isolation. If `L` is a repeated period, `m` may exceed one.
The reference parameter interval `[0,T]` has equal endpoint values, so the annular
construction uses the circle quotient, not injectivity on that closed interval. Only
the short given section is identified with the annular cut; global properness of the
section is not assumed. A repelling return need not preserve `J` or the chosen `U`.
-/
theorem periodicTubeCapture
    (X : Hilbert16Target.PolynomialVectorField)
    (γ : ℝ → Hilbert16Target.Plane) (T : ℝ)
    (hγ_periodic : Hilbert16Target.PeriodicSolution X γ T)
    (hγ_regular : ∀ t, Hilbert16Target.fieldValue X (γ t) ≠ 0)
    (I V : Set ℝ) (hI_open : IsOpen I) (_hI_interval : Set.OrdConnected I)
    (hV_open : IsOpen V) (_hV_interval : Set.OrdConnected V) (hVI : V ⊆ I)
    (a : ℝ) (ha : a ∈ V)
    (ι : ℝ → Hilbert16Target.Plane)
    (hι_smooth : ContDiffOn ℝ ∞ ι I)
    (hι_embedding : Topology.IsEmbedding (fun u : I ↦ ι u))
    (htransverse : ∀ u ∈ I,
      Hilbert16Target.fieldValue X (ι u) 0 * deriv ι u 1 -
        Hilbert16Target.fieldValue X (ι u) 1 * deriv ι u 0 ≠ 0)
    (hγ_start : γ 0 = ι a)
    (hγ_avoid : ∀ t ∈ Set.Ioo 0 T, γ t ∉ ι '' I)
    (P τ : ℝ → ℝ) (hP_smooth : ContDiffOn ℝ ∞ P V)
    (_hτ_smooth : ContDiffOn ℝ ∞ τ V) (hP_mem : ∀ u ∈ V, P u ∈ I)
    (hτ_pos : ∀ u ∈ V, 0 < τ u)
    (hfixed : P a = a) (_hperiod : τ a = T)
    (η : ℝ → ℝ → Hilbert16Target.Plane)
    (Ω : Set (ℝ × ℝ)) (_hΩ_open : IsOpen Ω)
    (hstrip : ∀ u ∈ V, ∀ t ∈ Set.Icc 0 (τ u), (t, u) ∈ Ω)
    (_hη_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω)
    (hη_ode : ∀ z ∈ Ω,
      HasDerivAt (fun t ↦ η t z.2) (Hilbert16Target.fieldValue X (η z.1 z.2)) z.1)
    (hstart : ∀ u ∈ V, η 0 u = ι u)
    (hend : ∀ u ∈ V, η (τ u) u = ι (P u))
    (havoid : ∀ u ∈ V, ∀ t ∈ Set.Ioo 0 (τ u), η t u ∉ ι '' I)
    (J : Set ℝ) (hJ_open : IsOpen J) (_hJ_interval : Set.OrdConnected J)
    (haJ : a ∈ J) (hJV : J ⊆ V) :
    ∃ U : Set Hilbert16Target.Plane, IsOpen U ∧ Set.range γ ⊆ U ∧
      ∀ (β : ℝ → Hilbert16Target.Plane) (L : ℝ),
        Hilbert16Target.PeriodicSolution X β L → Set.range β ⊆ U →
        ∃ (s : ℝ) (m : ℕ) (x d : ℕ → ℝ),
          0 < m ∧ d 0 = 0 ∧ d m = L ∧ x m = x 0 ∧
          (∀ k ≤ m, x k ∈ J ∧ β (s + d k) = ι (x k)) ∧
          (∀ k < m, d (k + 1) = d k + τ (x k) ∧ x (k + 1) = P (x k)) := by
  let f := Hilbert16Target.fieldValue X
  have hf : ContDiff ℝ ∞ f := (polynomialJacobian X).1
  have hf1 : ContDiffOn ℝ 1 f Set.univ := (hf.of_le (by simp)).contDiffOn
  have hγode : ∀ t, HasDerivAt γ (f (γ t)) t := hγ_periodic.2.2.1
  have hγD : Differentiable ℝ γ := fun t ↦ (hγode t).differentiableAt
  have hγder : deriv γ = f ∘ γ := funext (fun t ↦ (hγode t).deriv)
  have hγsm : ContDiff ℝ ∞ γ := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hγD.continuous
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hγD, by simp, ?_⟩
      rw [hγder]
      exact (hf.of_le (by simp)).comp ih
  have hno (u v : ℝ) (hu : u ∈ Set.Ico 0 T) (hv : v ∈ Set.Ico 0 T)
      (hlt : u < v) (heq : γ u = γ v) : False := by
    have hp (t : ℝ) : HasDerivAt (fun t ↦ γ (u + t)) (f (γ (u + t))) t :=
      HasDerivAt.comp_const_add u t (hγode (u + t))
    have hq (t : ℝ) : HasDerivAt (fun t ↦ γ (v + t)) (f (γ (v + t))) t :=
      HasDerivAt.comp_const_add v t (hγode (v + t))
    have he := continuousEndpointUniqueness Set.univ f isOpen_univ hf1
      Set.univ Set.ordConnected_univ 0 (Set.mem_univ 0)
      (fun t ↦ γ (u + t)) (fun t ↦ γ (v + t))
      (fun t _ ↦ (hp t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hq t).continuousAt.continuousWithinAt)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun t _ ↦ hp t) (fun t _ ↦ hq t) (by simpa using heq)
    have hzero : γ 0 = γ (v - u) := by
      simpa [sub_eq_add_neg] using he (Set.mem_univ (-u))
    apply hγ_avoid (v - u) ⟨by linarith, by linarith [hu.1, hv.2]⟩
    exact ⟨a, hVI ha, hγ_start.symm.trans hzero⟩
  have hγinj : Set.InjOn γ (Set.Ico 0 T) := by
    intro u hu v hv heq
    rcases lt_trichotomy u v with hlt | he | hgt
    · exact (hno u v hu hv hlt heq).elim
    · exact he
    · exact (hno v u hv hu hgt heq.symm).elim
  obtain ⟨ε, H, hε, hpatch, hHsm, hHper, hHcore, hHcut, hHinj, hphase, hcharts⟩ :=
    alignedPeriodicTube f hf γ hγsm T hγ_periodic.1 hγ_periodic.2.1 hγode
      hγ_regular hγinj I hI_open a (hVI ha) ι hι_smooth hγ_start
      (by simpa only [hγ_start] using htransverse a (hVI ha))
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.isOpen_iff.mp hJ_open a haJ
  have hPc : ContinuousAt P a :=
    (hP_smooth.contDiffAt (hV_open.mem_nhds ha)).continuousAt
  obtain ⟨σ, hσ, hσP⟩ := Metric.continuousAt_iff.mp hPc ε hε
  let δ := min ε (min ρ σ)
  have hδ : 0 < δ := lt_min hε (lt_min hρ hσ)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδσ : δ ≤ σ := (min_le_right _ _).trans (min_le_right _ _)
  have hsmallJ (r : ℝ) (hr : |r| < δ) : a + r ∈ J := by
    apply hρJ
    simpa [Metric.mem_ball, Real.dist_eq] using hr.trans_le hδρ
  have hsmallP (r : ℝ) (hr : |r| < δ) : |P (a + r) - a| < ε := by
    have hd : dist (a + r) a < σ := by
      simpa [Real.dist_eq] using hr.trans_le hδσ
    simpa [Real.dist_eq, hfixed] using hσP hd
  obtain ⟨hUb, _, e, he⟩ := hcharts ε hε le_rfl
  obtain ⟨hUn, hγUn, _⟩ := hcharts δ hδ hδε
  refine ⟨H '' ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ), hUn, hγUn, ?_⟩
  intro β L hβ hβrange
  have hphase' : ∀ z ∈ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-ε) ε),
      ∃ A : (ℝ × ℝ) ≃L[ℝ] Hilbert16Target.Plane,
        HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) z ∧
        0 < (A.symm (f (H z))).1 := by
    intro z hz
    obtain ⟨A, hA, hlow, _⟩ := hphase z hz
    exact ⟨A, hA, by linarith⟩
  obtain ⟨s, m, d, r, hs, hm, hd0, hdm, hrm, hcross, hbetween⟩ :=
    annularPeriodicCrossings T ε hγ_periodic.1 hε f hf.continuous H
      (hHsm.of_le (by simp)) hHper hUb e he hphase' δ hδ hδε L hβ.1 β
      hβ.2.1 hβ.2.2.1 hβrange
  let x : ℕ → ℝ := fun k ↦ a + r k
  have hx (k : ℕ) (hk : k ≤ m) : x k ∈ J :=
    hsmallJ (r k) (hcross k hk).2.1
  have hhit (k : ℕ) (hk : k ≤ m) : β (s + d k) = ι (x k) :=
    (hcross k hk).2.2.trans (hHcut (r k) ((hcross k hk).2.1.trans_le hδε))
  refine ⟨s, m, x, d, hm, hd0, hdm, ?_, ?_, ?_⟩
  · simp only [x, hrm]
  · intro k hk
    exact ⟨hx k hk, hhit k hk⟩
  · intro k hk
    have hk0 : k ≤ m := hk.le
    have hk1 : k + 1 ≤ m := hk
    have hu : x k ∈ V := hJV (hx k hk0)
    have hθ : 0 < τ (x k) := hτ_pos (x k) hu
    have hΔ : 0 < d (k + 1) - d k := sub_pos.mpr (hbetween k hk).1
    have hηD (t : ℝ) (ht : t ∈ Set.Icc 0 (τ (x k))) :
        HasDerivAt (fun t ↦ η t (x k)) (f (η t (x k))) t :=
      hη_ode (t, x k) (hstrip (x k) hu t ht)
    have hβD (t : ℝ) : HasDerivAt (fun t ↦ β (s + d k + t))
        (f (β (s + d k + t))) t :=
      HasDerivAt.comp_const_add (s + d k) t (hβ.2.2.1 (s + d k + t))
    have heq := continuousEndpointUniqueness Set.univ f isOpen_univ hf1
      (Set.Icc 0 (τ (x k))) Set.ordConnected_Icc 0 ⟨le_rfl, hθ.le⟩
      (fun t ↦ η t (x k)) (fun t ↦ β (s + d k + t))
      (fun t ht ↦ (hηD t ht).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hβD t).continuousAt.continuousWithinAt)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun t ht ↦ hηD t (interior_subset ht)) (fun t _ ↦ hβD t)
      (by simpa only [add_zero] using (hstart (x k) hu).trans (hhit k hk0).symm)
    have htime : τ (x k) = d (k + 1) - d k := by
      rcases lt_trichotomy (d (k + 1) - d k) (τ (x k)) with hlt | hequal | hgt
      · have heflight := heq ⟨hΔ.le, hlt.le⟩
        have hbad : η (d (k + 1) - d k) (x k) = ι (x (k + 1)) := calc
          _ = β (s + d k + (d (k + 1) - d k)) := heflight
          _ = β (s + d (k + 1)) := congrArg β (by ring)
          _ = ι (x (k + 1)) := hhit (k + 1) hk1
        exact (havoid (x k) hu _ ⟨hΔ, hlt⟩
          ⟨x (k + 1), hVI (hJV (hx (k + 1) hk1)), hbad.symm⟩).elim
      · exact hequal.symm
      · have heend : η (τ (x k)) (x k) = β (s + d k + τ (x k)) :=
          heq ⟨hθ.le, le_rfl⟩
        have hp := hsmallP (r k) (hcross k hk0).2.1
        have hcut : H (0, P (x k) - a) = ι (P (x k)) := by
          simpa only [add_sub_cancel] using hHcut (P (x k) - a) hp
        have hbad : β (s + (d k + τ (x k))) = H (0, P (x k) - a) := by
          rw [← add_assoc, ← heend, hend (x k) hu, hcut]
        exact ((hbetween k hk).2 (d k + τ (x k)) (by linarith) (by linarith)
          ⟨P (x k) - a, abs_lt.mp hp, hbad.symm⟩).elim
    have hnext : d (k + 1) = d k + τ (x k) := by linarith
    refine ⟨hnext, ?_⟩
    have heend : η (τ (x k)) (x k) = β (s + d k + τ (x k)) :=
          heq ⟨hθ.le, le_rfl⟩
    have heimage : ι (x (k + 1)) = ι (P (x k)) := by
      rw [← hhit (k + 1) hk1, hnext, ← add_assoc, ← heend, hend (x k) hu]
    exact congrArg Subtype.val (hι_embedding.injective
      (a₁ := ⟨x (k + 1), hVI (hJV (hx (k + 1) hk1))⟩)
      (a₂ := ⟨P (x k), hP_mem (x k) hu⟩) heimage)

end Hilbert16
