/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothFlowBootstrap
public import LeanPool.Hilbert16.Proof.Analysis.CompactFlowGluing
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith

/-! # Smooth nonautonomous solutions via the augmented autonomous field
Source: §2.4, lines 265–274; DAG node `G09D_SmoothNonautonomousFlow`.
Only existence, smoothness and comparison are constructed here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Construct smooth finite-time nonautonomous solutions around a compact reference path.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–274;
coord/PROOF_ROUTE.md, Section 2 item 4. This expands the omitted smooth ODE argument.

Proof:

1. Autonomize the smooth field. On the open augmented state domain Omega in Q times R times E set
G(p,r,x)=(0,1,F(p,r,x)). Smooth projection, constants and pairing give a smooth autonomous field
on exactly Omega. The product is finite-dimensional. Define the elapsed-time reference
beta(u)=(p0,t0+u,gamma(t0+u)) on [a-t0,b-t0]. Continuity and the given interior ODE imply beta
solves G on that interval's interior, stays in Omega, and starts at beta(0)=(p0,t0,gamma(t0)). The
endpoint and singleton assumptions are exactly preserved.

2. Construct and glue smooth local flows. Apply the pointwise existence conclusion of
SmoothFlowBootstrap to G. Choose its local radius, neighborhood and solution map at every point of
Omega, with arbitrary total choices elsewhere; no smooth dependence of these choices on the center
is needed. CompactFlowGluing at order infinity applies to beta with initial time zero. Obtain
delta>0, an open data neighborhood A, and a jointly smooth augmented map Xi(u,d) on
(a-t0-delta,b-t0+delta) times A, solving G, with Xi(0,d)=d and agreement with beta at the
reference data.

3. Identify the parameter and clock coordinates. For d=(p,s,x) in A, project the augmented ODE:
the parameter-coordinate derivative is zero, and the derivative of the clock coordinate minus u is
zero. Apply IsOpen.is_const_of_deriv_eq_zero on the connected open elapsed-time interval to each
of these vector-valued maps, using their values at u=0. Thus these coordinates are p and s+u on
the entire product. The remaining coordinate has derivative F(p,s+u,pi_E Xi(u,d)).

4. Choose one rectangular physical-time domain. Take epsilon=delta/4 and J=(a-epsilon,b+epsilon).
Shrink A to W by the open conditions abs(s-t0)<delta/4 and s in J. Both hold at the reference
data, including when t0 is an endpoint and when a=b. For d in W and t in J, u=t-s lies in
(a-t0-delta,b-t0+delta). Define Phi(d,t)=pi_E Xi(t-s,d). The smooth substitution and projection
give joint smoothness on W times J, its initial identity is Xi(0,d)=d, the clock identity gives
(p,t,Phi(d,t)) in Omega, and the chain rule gives the original F-ODE. The reference identity
follows by evaluating beta at t-t0.

5. Transport interval uniqueness back from the augmented equation. For an order-connected
comparison interval I containing s=d.time and a supplied continuous Omega-valued solution y,
restrict to I intersect J. Augment both y(t) and Phi(d,t) to (p,t,y(t)) and (p,t,Phi(d,t)). They
are continuous on that order-connected interval, solve G on its interior, stay in Omega and agree
at s. ContinuousEndpointUniqueness yields equality throughout the intersection. Projection proves
the required comparison, including any endpoints. This uses no global completeness or
parameter-uniform bounds outside the displayed neighborhood.
-/
theorem smoothNonautonomousFlow
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (Q × ℝ × E)) (F : Q → ℝ → E → E)
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : Q × ℝ × E ↦ F z.1 z.2.1 z.2.2) Ω)
    (a b t₀ : ℝ) (p₀ : Q) (γ : ℝ → E)
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContinuousOn γ (Icc a b))
    (hγode : ∀ t ∈ Ioo a b, HasDerivAt γ (F p₀ t (γ t)) t)
    (hγΩ : ∀ t ∈ Icc a b, (p₀, t, γ t) ∈ Ω) :
    ∃ (ε : ℝ) (W : Set (Q × ℝ × E)) (Φ : (Q × ℝ × E) → ℝ → E),
      let J : Set ℝ := Ioo (a - ε) (b + ε)
      0 < ε ∧ IsOpen W ∧ (p₀, t₀, γ t₀) ∈ W ∧
      (∀ d ∈ W, d.2.1 ∈ J) ∧
      ContDiffOn ℝ ∞ (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2) (W ×ˢ J) ∧
      (∀ d ∈ W, Φ d d.2.1 = d.2.2) ∧
      (∀ d ∈ W, ∀ t ∈ J, (d.1, t, Φ d t) ∈ Ω) ∧
      (∀ d ∈ W, ∀ t ∈ J, HasDerivAt (Φ d) (F d.1 t (Φ d t)) t) ∧
      (∀ t ∈ Icc a b, Φ (p₀, t₀, γ t₀) t = γ t) ∧
      (∀ d ∈ W, ∀ I : Set ℝ, OrdConnected I → d.2.1 ∈ I →
        ∀ y : ℝ → E, ContinuousOn y I →
          (∀ t ∈ interior I, HasDerivAt y (F d.1 t (y t)) t) →
          (∀ t ∈ I, (d.1, t, y t) ∈ Ω) →
          y d.2.1 = d.2.2 → ∀ t ∈ I ∩ J, y t = Φ d t) := by
  classical
  let G : (Q × ℝ × E) → (Q × ℝ × E) := fun z ↦ (0, 1, F z.1 z.2.1 z.2.2)
  have hG : ContDiffOn ℝ ∞ G Ω :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hF)
  have hG₁ : ContDiffOn ℝ 1 G Ω := hG.of_le (by simp)
  -- Choose local maps pointwise; no regularity of the choice in its center is needed.
  have hex : ∀ z : Q × ℝ × E, ∃ (h : ℝ) (U : Set (Q × ℝ × E))
      (φ : ℝ → (Q × ℝ × E) → Q × ℝ × E), z ∈ Ω →
      0 < h ∧ IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × (Q × ℝ × E) ↦ φ p.1 p.2)
        (Ioo (-h) h ×ˢ U) ∧
      (∀ x ∈ U, φ 0 x = x) ∧
      (∀ t ∈ Ioo (-h) h, ∀ x ∈ U, φ t x ∈ Ω) ∧
      (∀ t ∈ Ioo (-h) h, ∀ x ∈ U,
        HasDerivAt (fun s ↦ φ s x) (G (φ t x)) t) := by
    intro z
    by_cases hz : z ∈ Ω
    · obtain ⟨h, U, φ, hp⟩ := (smoothFlowBootstrap Ω G hΩ hG).2 z hz
      exact ⟨h, U, φ, fun _ ↦ hp⟩
    · exact ⟨1, ∅, fun _ x ↦ x, fun hz' ↦ (hz hz').elim⟩
  choose h U φ hlocal using hex
  -- Keep the reference clock at its original time t₀; this is a translated elapsed clock.
  let β : ℝ → Q × ℝ × E := fun t ↦ (p₀, t, γ t)
  have hβ : ContinuousOn β (Icc a b) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hγ)
  have hβode : ∀ t ∈ Ioo a b, HasDerivAt β (G (β t)) t := by
    intro t ht
    exact (hasDerivAt_const t p₀).prodMk ((hasDerivAt_id t).prodMk (hγode t ht))
  obtain ⟨δ, A, Ξ, hδ, hA, hbase, _, hΞ, hinit, hmaps, hode, href, _⟩ :=
    compactFlowGluing Ω G hΩ hG₁ ⊤ (by simp) h U φ hlocal
      a b t₀ β hab ht₀ hβ hβode hγΩ
  let K : Set ℝ := Ioo (a - δ) (b + δ)
  have ht₀K : t₀ ∈ K := ⟨by linarith [ht₀.1],
    by linarith [ht₀.2]⟩
  have hpder (d) (hd : d ∈ A) (r) (hr : r ∈ K) :
      HasDerivAt (fun u ↦ (Ξ u d).1) 0 r := by
    simpa [G] using (hode r hr d hd).hasFDerivAt.fst.hasDerivAt
  have hcder (d) (hd : d ∈ A) (r) (hr : r ∈ K) :
      HasDerivAt (fun u ↦ (Ξ u d).2.1) 1 r := by
    simpa [G] using (hode r hr d hd).hasFDerivAt.snd.fst.hasDerivAt
  have hparam (d) (hd : d ∈ A) (r) (hr : r ∈ K) : (Ξ r d).1 = d.1 := by
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hpder d hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hpder d hd u hu).deriv) hr ht₀K
    simpa [hinit d hd] using heq
  have hclock (d) (hd : d ∈ A) (r) (hr : r ∈ K) :
      (Ξ r d).2.1 = d.2.1 + r - t₀ := by
    have hzero (u) (hu : u ∈ K) :
        HasDerivAt (fun v ↦ (Ξ v d).2.1 - v) 0 u := by
      simpa using! (hcder d hd u hu).sub (hasDerivAt_id u)
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hzero u hu).deriv) hr ht₀K
    rw [hinit d hd] at heq
    linarith
  let ε := δ / 4
  let J : Set ℝ := Ioo (a - ε) (b + ε)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let W : Set (Q × ℝ × E) :=
    (A ∩ {d | |d.2.1 - t₀| < ε}) ∩ {d | d.2.1 ∈ J}
  have hW : IsOpen W :=
    (hA.inter (isOpen_lt ((continuous_snd.fst.sub continuous_const).abs)
      continuous_const)).inter (isOpen_Ioo.preimage continuous_snd.fst)
  have hbaseW : (p₀, t₀, γ t₀) ∈ W := by
    refine ⟨⟨hbase, ?_⟩, ?_⟩
    · simpa using hε
    · exact ⟨by dsimp [J]; linarith [ht₀.1], by dsimp [J]; linarith [ht₀.2]⟩
  have hshift (d) (hd : d ∈ W) (t) (ht : t ∈ J) : t - d.2.1 + t₀ ∈ K := by
    have hd' := abs_lt.mp (show |d.2.1 - t₀| < ε from hd.1.2)
    change a - ε < t ∧ t < b + ε at ht
    change a - δ < t - d.2.1 + t₀ ∧ t - d.2.1 + t₀ < b + δ
    dsimp [ε] at hd' ht
    constructor <;> linarith [hd'.1, hd'.2, ht.1, ht.2]
  let Φ : (Q × ℝ × E) → ℝ → E := fun d t ↦ (Ξ (t - d.2.1 + t₀) d).2.2
  have hΦ : ContDiffOn ℝ ∞ (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2)
      (W ×ˢ J) := by
    have hsub : ContDiff ℝ ∞ (fun z : (Q × ℝ × E) × ℝ ↦
        (z.2 - z.1.2.1 + t₀, z.1)) :=
      ((contDiff_snd.sub contDiff_fst.snd.fst).add contDiff_const).prodMk contDiff_fst
    exact (hΞ.comp (s := W ×ˢ J) hsub.contDiffOn (fun z hz ↦ ⟨hshift z.1 hz.1 z.2 hz.2,
      hz.1.1.1⟩)).snd.snd
  have hΦinit (d) (hd : d ∈ W) : Φ d d.2.1 = d.2.2 := by
    simp [Φ, hinit d hd.1.1]
  have hcoords (d) (hd : d ∈ W) (t) (ht : t ∈ J) :
      Ξ (t - d.2.1 + t₀) d = (d.1, t, Φ d t) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact hparam d hd.1.1 _ (hshift d hd t ht)
    rw [hclock d hd.1.1 _ (hshift d hd t ht)]
    ring
  have hΦmaps (d) (hd : d ∈ W) (t) (ht : t ∈ J) : (d.1, t, Φ d t) ∈ Ω := by
    rw [← hcoords d hd t ht]
    exact hmaps _ (hshift d hd t ht) d hd.1.1
  have hΦode (d) (hd : d ∈ W) (t) (ht : t ∈ J) :
      HasDerivAt (Φ d) (F d.1 t (Φ d t)) t := by
    have hstate : HasDerivAt (fun u ↦ (Ξ u d).2.2)
        (F d.1 t (Φ d t)) (t - d.2.1 + t₀) := by
      simpa [hcoords d hd t ht, G] using (hode _ (hshift d hd t ht) d
        hd.1.1).hasFDerivAt.snd.snd.hasDerivAt
    simpa [Φ, Function.comp_def] using! hstate.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).sub_const d.2.1).add_const t₀)
  refine ⟨ε, W, Φ, hε, hW, hbaseW, fun d hd ↦ hd.2, hΦ,
    hΦinit, hΦmaps, hΦode, ?_, ?_⟩
  · intro t ht
    have heq := congrArg (fun z : Q × ℝ × E ↦ z.2.2) (href t ht)
    simpa [Φ, β] using heq
  · intro d hd I hI hs y hy hyode hyΩ hyinit t ht
    let L := I ∩ J
    have hsL : d.2.1 ∈ L := ⟨hs, hd.2⟩
    have hΦcont : ContinuousOn (Φ d) J := by
      exact hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u hu ↦ ⟨hd, hu⟩)
    have heq := continuousEndpointUniqueness Ω G hΩ hG₁ L
      (hI.inter ordConnected_Ioo) d.2.1 hsL
      (fun u ↦ (d.1, u, y u)) (fun u ↦ (d.1, u, Φ d u))
      (continuousOn_const.prodMk (continuousOn_id.prodMk (hy.mono inter_subset_left)))
      (continuousOn_const.prodMk (continuousOn_id.prodMk
        (hΦcont.mono inter_subset_right)))
      (fun u hu ↦ hyΩ u hu.1)
      (fun u hu ↦ hΦmaps d hd u hu.2)
      (fun u hu ↦ (hasDerivAt_const u d.1).prodMk
        ((hasDerivAt_id u).prodMk (hyode u (interior_mono inter_subset_left hu))))
      (fun u hu ↦ (hasDerivAt_const u d.1).prodMk
        ((hasDerivAt_id u).prodMk (hΦode d hd u (interior_subset hu).2)))
      (by rw [hyinit, hΦinit d hd])
    exact congrArg (fun z : Q × ℝ × E ↦ z.2.2) (heq ht)

end Hilbert16
