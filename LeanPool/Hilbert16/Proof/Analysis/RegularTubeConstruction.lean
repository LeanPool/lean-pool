/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import LeanPool.Hilbert16.Proof.Analysis.RegularTubeImmersion
public import LeanPool.Hilbert16.Proof.Analysis.CompactArcProduct
public import LeanPool.Hilbert16.Proof.Analysis.SmoothInjectiveChart

/-!
# Construction of the embedded regular tube

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. This is the analytic construction part of
G11A. The consequences for inverse coordinates and section avoidance are proved separately.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Construct the actual smooth augmented tube chart, confined to the prescribed open set.

Source: source §2.4, lines 269–280, expanding steps 1–8 of G11A_EmbeddedRegularTube.
The original field and physical time are retained. The chart and trajectories are output
witnesses, not assumed inverse maps or selected first returns. The supplied reference
buffer and compact injectivity give one common open product for all nearby parameters.
The remaining analytic obligation is precisely the following eight-step construction.

1. Fix an open O containing gamma([a,b]); use O=U when no extra confinement is requested. On the
given open reference time domain, gamma^{-1}(O) is open and contains [a,b]. Apply the compact-
open margin to [a,b], intersecting with the reference time domain and the interior of
[a-eta,b+eta]. Choose kappa>0 so J=[a-kappa,b+kappa] and a slightly larger closed interval are
still in this intersection. The reference remains injective and regular on J. This is why the
hypothesis has an eta buffer. The eventual I can be (a-kappa/2,b+kappa/2); no confinement of the
entire original eta-buffered arc is needed.

2. Lift the open parameter/state domain to an open parameter/time/state domain and put
F(p,t,z)=X(p,z). Apply G09D to gamma on the larger compact time interval from step 1 with base
parameter zero and initial time zero. Its hypotheses follow from the supplied actual solution and
the compact reference graph in the field domain. Obtain the jointly smooth solution map
Phi(p,s,xi;t) on an open neighborhood of the reference initial data and a common open time
interval containing J, with the ODE, initial identity and uniqueness. Set
Psi(p,t,r)=Phi(p,0,sigma(r);t). Since sigma(0)=gamma(0), shrink to an open product of p near zero
and |r|<delta0<r0 where this is defined for all t near J. C08 extracts common products from the
compact time set if required. The composition is jointly smooth, Psi(p,0,r)=sigma(r), and
uniqueness gives Psi(0,t,0)=gamma(t). All equations refer to the original X_p in physical time.

3. Fix t in J and write F_t(xi)=Phi(0,0,xi;t) near gamma(0). Apply G09D again along the same
reference interval, now with initial time t and initial state gamma(t); evaluation of this
solution at time zero gives a smooth B_t near gamma(t). By continuity shrink the two state
neighborhoods so the compositions are defined. For xi near gamma(0), the solution starting at
time zero from xi and the one starting at time t from F_t(xi) have the same value at t. G09D
uniqueness on their common interval containing zero and t gives B_t(F_t(xi))=xi. The same
argument for initial data near gamma(t) gives F_t(B_t(y))=y. Differentiating both local
identities proves D B_t and D F_t are mutual inverses. Their finite-dimensional derivatives
therefore form continuous linear equivalences. This uses local backward solutions on a finite
interval, not completeness or a pre-assumed globally invertible flow.

4. For the fixed t, compare F_t(gamma(h)) with gamma(t+h) for h near zero. The translated path
u↦gamma(u+h) solves the same autonomous equation; the time buffer ensures it is defined on the
connected interval from zero to t. It has initial value gamma(h), so G09D uniqueness gives
F_t(gamma(h))=gamma(t+h). Differentiating at h=0 yields D
F_t(gamma(0))[X(0,gamma(0))]=X(0,gamma(t)). The two columns of D_(t,r)Psi at (0,t,0) are
therefore D F_t applied to X(0,gamma(0)) and sigma_prime(0). The original determinant hypothesis
makes those two input vectors linearly independent, and step 3 preserves independence. Thus the
spatial determinant is nonzero at every t in J. The calculation does not require a fixed sign for
this determinant.

5. Define H(p,t,r)=(p,Psi(p,t,r)) on its existing open solution domain, extended arbitrarily
outside only for total-function notation. At each c_t=(0,t,0), its derivative sends (v,w) to
(v,A_t v+B_t w), where w=(dt,dr), B_t=D_(t,r)Psi is invertible by step 4 and A_t is the parameter
derivative. Its explicit inverse is (v,z)↦(v,B_t^{-1}(z-A_t v)); hence it is a continuous linear
equivalence, including when the parameter dimension is zero. Joint smoothness implies C1, so the
existing C1 inverse-chart-source leaf gives an open partial homeomorphism with forward map H and
c_t in its source. This provides local injectivity on a neighborhood of each c_t, not yet uniform
injectivity. The spatial determinant is continuous on the open smooth solution domain; its
nonzero locus is open and contains every c_t.

6. Let C={(0,t,0):t in J}, a compact subset of the augmented source. On C, equality of H values
is equality of gamma values, so reference injectivity on J proves H injective on C. Smoothness on
the open solution domain gives ambient continuity at every point of C. Step 5 supplies local
injectivity neighborhoods there. Apply Set.InjOn.exists_isOpen_superset to this H and C, with
Hausdorff target Q×Plane, to obtain an OPEN neighborhood W0 of C on which H is injective. For
clarity, the Mathlib proof controls pairs of points in C×C: near a diagonal pair use local
injectivity; near a distinct pair continuity and distinct image values exclude collisions;
compactness gives one common neighborhood. This single augmented application controls all nearby
parameters simultaneously and eliminates any unproved compact-subsequence argument.

7. Intersect W0 with the open solution domain, the nonzero-spatial-determinant locus from step 5,
and the preimage of O under Psi. Every point of C remains inside by steps 1, 2 and 4. Reorder
coordinates as ((p,r),t) and apply C08 at ((0,0),J). Extract one open parameter neighborhood V of
zero and 0<delta<r0 such that V×(-delta,delta)×J lies in this intersection. Restrict t to
I=(a-kappa/2,b+kappa/2)⊆J. On the resulting open product D=V×I×(-delta,delta), H is injective,
jointly smooth, has invertible derivative everywhere, remains in the original field domain, and
Psi takes values in O. All restrictions are finite and preserve [a,b] and time zero.

8. At every x in D, repeat the C1 inverse-chart construction using the nonzero determinant, and
restrict its source to D. The local chart image is open. These images cover H(D), so H(D) is
open. Since H is injective on D, each image point has a unique inverse there; on the image of
every local chart this inverse agrees with that chart inverse. Thus the local inverses glue to a
continuous global inverse of H:D→H(D), with both inverse identities. At EACH y in H(D), choose
its local chart around x=H^{-1}(y). H is smooth on D and its derivative at x is a continuous
linear equivalence; apply M_G11A_SmoothInverseChart to prove that the local inverse is smooth at
y. Local agreement proves the global inverse smooth at every y, hence smooth on the open image.
No intersection of infinitely many order-dependent neighborhoods is taken. These actual inverse
identities and regularity are the desired smooth diffeomorphism.
-/
theorem regularTubeConstruction
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set (ℝ × ℝ)) (Ω : Set (Q × (ℝ × ℝ)))
    (X : Q → (ℝ × ℝ) → (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (hUΩ : ∀ z ∈ U, (0, z) ∈ Ω)
    (a b η : ℝ) (ha : a < 0) (hb : 0 < b) (hη : 0 < η)
    (J₀ : Set ℝ) (hJ₀ : IsOpen J₀) (hbuffer : Icc (a - η) (b + η) ⊆ J₀)
    (γ : ℝ → ℝ × ℝ)
    (hγode : ∀ t ∈ J₀, HasDerivAt γ (X 0 (γ t)) t)
    (hγU : MapsTo γ (Icc (a - η) (b + η)) U)
    (hγregular : ∀ t ∈ Icc (a - η) (b + η), X 0 (γ t) ≠ 0)
    (hγinj : InjOn γ (Icc (a - η) (b + η)))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (σ : ℝ → ℝ × ℝ)
    (hσ : ContDiffOn ℝ ∞ σ (Ioo (-r₀) r₀))
    (_hσembedding : Topology.IsEmbedding (fun r : Ioo (-r₀) r₀ ↦ σ r))
    (hσU : MapsTo σ (Ioo (-r₀) r₀) U) (hσbase : σ 0 = γ 0)
    (htransverse : (X 0 (σ 0)).1 * (deriv σ 0).2 -
      (X 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O) (hγO : MapsTo γ (Icc a b) O) :
    ∃ (V : Set Q) (δ A B : ℝ) (Ψ : Q → ℝ → ℝ → ℝ × ℝ)
      (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × (ℝ × ℝ))),
      let I : Set ℝ := Ioo A B
      let J : Set ℝ := Ioo (-δ) δ
      IsOpen V ∧ (0 : Q) ∈ V ∧ 0 < δ ∧ δ < r₀ ∧
      a - η < A ∧ A < a ∧ b < B ∧ B < b + η ∧
      e.source = V ×ˢ (I ×ˢ J) ∧
      (∀ z ∈ e.source, e z = (z.1, Ψ z.1 z.2.1 z.2.2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ V, ∀ r ∈ J, Ψ p 0 r = σ r) ∧
      (∀ t ∈ I, Ψ 0 t 0 = γ t) ∧
      (∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J,
        HasDerivAt (fun u ↦ Ψ p u r) (X p (Ψ p t r)) t ∧
        (p, Ψ p t r) ∈ Ω ∧ Ψ p t r ∈ O) := by
  obtain ⟨A, B, D, Ψ, hAη, hAa, hbB, hBη, hD, hcentral, hΨ, hd, hbase, href, hode⟩ :=
    regularTubeImmersion U Ω X hΩ hX hUΩ a b η ha hb hη J₀ hJ₀ hbuffer γ
      hγode hγU hγregular r₀ hr₀ σ hσ hσU hσbase htransverse O hO hγO
  let H : Q × (ℝ × ℝ) → Q × (ℝ × ℝ) := fun z ↦ (z.1, Ψ z.1 z.2.1 z.2.2)
  have hbuffer' : Icc A B ⊆ Icc (a - η) (b + η) := by
    intro t ht
    exact ⟨hAη.le.trans ht.1, ht.2.trans hBη.le⟩
  have hinj : InjOn H ((fun t ↦ ((0 : Q), t, (0 : ℝ))) '' Icc A B) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ heq
    have hγeq : γ t = γ u := by
      simpa only [H, href t ht, href u hu] using congrArg Prod.snd heq
    rw [hγinj (hbuffer' ht) (hbuffer' hu) hγeq]
  obtain ⟨V, δ, hV, h0V, hδ, hδr, hsub, hi⟩ :=
    compactArcProduct (0 : Q) H (Icc A B) isCompact_Icc D hD hcentral hinj
      (fun t ht ↦ (hΨ.contDiffAt (hD.mem_nhds (hcentral t ht))).continuousAt)
      (fun t ht ↦ by
        obtain ⟨L, hL⟩ := hd (0, t, 0) (hcentral t ht)
        have hc := hΨ.contDiffAt (hD.mem_nhds (hcentral t ht))
        let c := hc.toOpenPartialHomeomorph H hL (by simp)
        exact ⟨c.source,
          c.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hL (by simp)),
          c.injOn⟩) r₀ hr₀
  let P := V ×ˢ (Ioo A B ×ˢ Ioo (-δ) δ)
  have hP : IsOpen P := hV.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hPc : P ⊆ V ×ˢ (Icc A B ×ˢ Ioo (-δ) δ) := by
    intro z hz
    exact ⟨hz.1, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, hz.2.2⟩
  have hPD : P ⊆ D := hPc.trans hsub
  obtain ⟨e, he, heH, hesmooth, heinv⟩ :=
    smoothInjectiveChart H P hP (hi.mono hPc) (hΨ.mono hPD)
      (fun z hz ↦ hd z (hPD hz))
  refine ⟨V, δ, A, B, Ψ, e, hV, h0V, hδ, hδr, hAη, hAa, hbB, hBη, he,
    ?_, hesmooth, heinv, ?_, ?_, ?_⟩
  · intro z _
    exact congrFun heH z
  · intro p hp r hr
    apply hbase p r
    apply hPD
    exact ⟨hp, ⟨lt_trans hAa ha, lt_trans hb hbB⟩, hr⟩
  · intro t ht
    exact href t ⟨ht.1.le, ht.2.le⟩
  · intro p hp t ht r hr
    exact hode (p, t, r) (hPD ⟨hp, ht, hr⟩)

end Hilbert16
