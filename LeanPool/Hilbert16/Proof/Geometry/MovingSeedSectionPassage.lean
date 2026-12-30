/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage

/-! # Moving Seed Section Passage -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

private theorem perpendicular_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : (-v.2, v.1) ≠ (0 : ℝ × ℝ) := by
  intro h
  apply hv
  have h1 : -v.2 = 0 := congrArg Prod.fst h
  have h2 : v.1 = 0 := congrArg Prod.snd h
  exact Prod.ext h2 (neg_eq_zero.1 h1)

private theorem perpendicular_det_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    -v.2 * v.2 - v.1 * v.1 ≠ 0 := by
  intro h
  apply hv
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h1 h2

/-- A smooth moving initial point near a regular reference arc has a smooth first
hit on a shortened signed section, with a common compact corridor and time window.
Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3 lines 232–250,
§2.4 lines 269–274; PROOF_ROUTE Section 2 items 3–4.
DAG node: G11D_MovingSeedSectionPassage. No saddle or infinite-time premise is used.

Proof: identify Plane with real pairs by ContinuousLinearEquiv.finTwoArrow and
transport the field, domain, curve and section through this equivalence. Write
X₀=X(0,γ(-T)), which is nonzero. Choose the fixed vector n=(-X₀.2,X₀.1).
The incoming moving section i(q,x)=b(q)+x*n is smooth, injective in x and transverse
at (0,0), since its determinant with X₀ is -‖X₀‖₂². Openness of Ω and continuity
of b shrink parameters and the incoming interval so its whole product lies in Ω.
Use the outgoing section o(q,y)=S.parametrization y. Its left inverse gives scalar
injectivity. Its smoothness, domain and central transversality are the given data.
Choose a common positive section radius r₀<δ for both sections. Restrict the original
parameter neighborhood for the incoming product, retaining zero and all other data.

Apply localPassage to the shifted reference t↦γ(t-T), 0≤t≤T. It supplies a compact
regular corridor C, an open parameter neighborhood, a passage P, a flight time θ
near T and paths c on an open time strip containing every actual flight interval.
The reference compact arc lies in C. Fix any 0<a₀<r₀ and apply its entire-closed-patch
avoidance clause: a reference hit at y∈[-a₀,a₀] and time t<T would give a forbidden
hit of the original S.image at t-T<0. Evaluate the resulting local passage at input
coordinate x=0, which belongs to every positive input interval. Take r=a₀, define
s(q)=P(q,0).2 and η(q,t)=c(q,0,t), and restrict to the neighborhood delivered by that
avoidance clause. Put u(q)=o(q,s(q)). Smoothness of P and o gives smoothness of u
on that neighborhood, and the base identities give u(0)=γ(0).

Use lo=T-w and hi=T+w from localPassage. Since 0<w<T, these are positive ordered
bounds containing both T and every θ(q). The path starts at b(q), ends at
S.parametrization(s(q)), solves X with ordinary derivatives on [0,θ(q)], stays in C,
and avoids the whole closed output patch before θ(q), hence also its open image.
Transport back to Plane. Linear equivalences preserve the ODE, smoothness,
compactness, nonvanishing and all equalities. No completeness or reference
injectivity beyond the stated first-hit avoidance is needed. -/
theorem movingSeedSectionPassage
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) Ω)
    (T : ℝ) (hT : 0 < T) (γ : ℝ → Plane)
    (hγ : ∀ t ∈ Icc (-T) 0, HasDerivAt γ (X 0 (γ t)) t)
    (hγdomain : ∀ t ∈ Icc (-T) 0, (0, γ t) ∈ Ω)
    (hγregular : ∀ t ∈ Icc (-T) 0, X 0 (γ t) ≠ 0)
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0)
    (hsection : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (q, S.parametrization s) ∈ Ω)
    (htransverse : (deriv S.parametrization 0) 0 * X 0 (S.parametrization 0) 1 -
      (deriv S.parametrization 0) 1 * X 0 (S.parametrization 0) 0 ≠ 0)
    (hnoCross : ∀ t ∈ Ico (-T) 0, γ t ∉ S.image)
    (b : Q → Plane) (hb : ContDiffOn ℝ ∞ b U) (hbzero : b 0 = γ (-T))
    (δ : ℝ) (hδ : 0 < δ) (hδS : δ < S.radius) :
    ∃ (W : Set Q) (r lo hi : ℝ) (C : Set Plane)
      (u : Q → Plane) (θ s : Q → ℝ) (η : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < r ∧ r ≤ δ ∧
      0 < lo ∧ lo < hi ∧ T ∈ Ioo lo hi ∧
      IsCompact C ∧
      (∀ q ∈ W, ∀ z ∈ C, (q, z) ∈ Ω ∧ X q z ≠ 0) ∧
      (∀ t ∈ Icc (-T) 0, γ t ∈ C) ∧
      ContDiffOn ℝ ∞ u W ∧ u 0 = γ 0 ∧
      (∀ q ∈ W, s q ∈ Ioo (-r) r ∧ θ q ∈ Ioo lo hi ∧
        u q = S.parametrization (s q) ∧ η q 0 = b q ∧
        η q (θ q) = S.parametrization (s q) ∧
        (∀ t ∈ Icc 0 (θ q), HasDerivAt (η q) (X q (η q t)) t) ∧
        (∀ t ∈ Icc 0 (θ q), η q t ∈ C) ∧
        ∀ t ∈ Ico 0 (θ q), η q t ∉ S.parametrization '' Ioo (-r) r) := by
  classical
  let E : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω' : Set (Q × (ℝ × ℝ)) := {p | (p.1, E.symm p.2) ∈ Ω}
  let X' : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun q z ↦ E (X q (E.symm z))
  let γ' : ℝ → ℝ × ℝ := fun t ↦ E (γ (t - T))
  have hΩ' : IsOpen Ω' :=
    hΩ.preimage (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))
  have hX' : ContDiffOn ℝ ∞ (fun p : Q × (ℝ × ℝ) ↦ X' p.1 p.2) Ω' :=
    E.contDiff.comp_contDiffOn (hX.comp
      (contDiffOn_fst.prodMk (E.symm.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun _ h ↦ h))
  have hshift (t : ℝ) (ht : t ∈ Icc 0 T) : t - T ∈ Icc (-T) 0 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt γ' (X' 0 (γ' t)) t := by
    have hd := (hγ (t - T) (hshift t ht)).scomp t ((hasDerivAt_id t).sub_const T)
    simpa [γ', X', Function.comp_def] using E.hasFDerivAt.comp_hasDerivAt t hd
  have hγΩ' (t : ℝ) (ht : t ∈ Icc 0 T) : (0, γ' t) ∈ Ω' := by
    simpa [Ω', γ'] using hγdomain (t - T) (hshift t ht)
  have hγreg' (t : ℝ) (ht : t ∈ Icc 0 T) : X' 0 (γ' t) ≠ 0 := by
    simpa [X', γ'] using hγregular (t - T) (hshift t ht)
  let v := E (X 0 (γ (-T)))
  have hv : v ≠ 0 := by
    simpa [v] using hγregular (-T) (show -T ∈ Icc (-T) 0 from ⟨le_rfl, by linarith⟩)
  let n : ℝ × ℝ := (-v.2, v.1)
  have hn : n ≠ 0 := perpendicular_ne_zero hv
  let i : Q → ℝ → ℝ × ℝ := fun q x ↦ E (b q) + x • n
  let o : Q → ℝ → ℝ × ℝ := fun _ y ↦ E (S.parametrization y)
  have hb0 : ContinuousAt b 0 := hb.continuousOn.continuousAt (hU.mem_nhds hzero)
  have hinc : ContinuousAt (fun z : Q × ℝ ↦ (z.1, E.symm (i z.1 z.2))) (0, 0) :=
    continuousAt_fst.prodMk (E.symm.continuousAt.comp'
      ((E.continuousAt.comp'
        (hb0.comp' (f := fun z : Q × ℝ ↦ z.1) (x := (0, 0)) continuousAt_fst)).add
        (continuousAt_snd.smul continuousAt_const)))
  have hincΩ : {z : Q × ℝ | (z.1, E.symm (i z.1 z.2)) ∈ Ω} ∈ 𝓝 (0, 0) := by
    apply hinc (hΩ.mem_nhds _)
    simpa [i, hbzero] using hγdomain (-T)
      (show -T ∈ Icc (-T) 0 from ⟨le_rfl, by linarith⟩)
  obtain ⟨A, B, hA, h0A, hB, h0B, hAB⟩ := mem_nhds_prod_iff'.mp hincΩ
  obtain ⟨e, he, heB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds h0B)
  let U₀ := U ∩ A
  have hU₀ : IsOpen U₀ := hU.inter hA
  have h0U₀ : (0 : Q) ∈ U₀ := ⟨hzero, h0A⟩
  let r₀ : ℝ := min e δ / 2
  have hr₀ : 0 < r₀ := div_pos (lt_min he hδ) (by norm_num)
  have hr₀e : r₀ < e := by dsimp [r₀]; linarith [min_le_left e δ]
  have hr₀δ : r₀ < δ := by dsimp [r₀]; linarith [min_le_right e δ]
  have hr₀S : r₀ < S.radius := hr₀δ.trans hδS
  have hsmall : Ioo (-r₀) r₀ ⊆ Ioo (-S.radius) S.radius := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hr₀S⟩
  have hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U₀ ×ˢ Ioo (-r₀) r₀) :=
    (E.contDiff.comp_contDiffOn (hb.comp (s := U₀ ×ˢ Ioo (-r₀) r₀) contDiffOn_fst (fun _ h ↦
      h.1.1))).add
      (contDiffOn_snd.smul contDiffOn_const)
  have ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U₀ ×ˢ Ioo (-r₀) r₀) :=
    E.contDiff.comp_contDiffOn
      (S.parametrization_smooth.comp (s := U₀ ×ˢ Ioo (-r₀) r₀) contDiffOn_snd (fun _ h ↦
        hsmall h.2))
  have hi_inj : ∀ q ∈ U₀, InjOn (i q) (Ioo (-r₀) r₀) := by
    intro q _ x _ y _ h
    exact smul_left_injective ℝ hn (add_left_cancel h)
  have ho_inj : ∀ q ∈ U₀, InjOn (o q) (Ioo (-r₀) r₀) := by
    intro q _ x hx y hy h
    have hxy := congrArg S.coordinate (E.injective h)
    simpa only [S.left_inverse x (hsmall hx), S.left_inverse y (hsmall hy)] using hxy
  have hi_mem : ∀ q ∈ U₀, ∀ x ∈ Ioo (-r₀) r₀, (q, i q x) ∈ Ω' := by
    intro q hq x hx
    exact hAB (show (q, x) ∈ A ×ˢ B from ⟨hq.2, heB (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
        (show -e < x ∧ x < e from ⟨by linarith [hx.1], hx.2.trans hr₀e⟩))⟩)
  have ho_mem : ∀ q ∈ U₀, ∀ y ∈ Ioo (-r₀) r₀, (q, o q y) ∈ Ω' := by
    intro q hq y hy
    simpa [Ω', o] using hsection q hq.1 y (hsmall hy)
  have hi_base : i 0 0 = γ' 0 := by simp [i, γ', hbzero]
  have ho_base : o 0 0 = γ' T := by simp [o, γ', hcenter]
  have hi_trans : (deriv (i 0) 0).1 * (X' 0 (γ' 0)).2 -
      (deriv (i 0) 0).2 * (X' 0 (γ' 0)).1 ≠ 0 := by
    have hd : deriv (i 0) 0 = n := by
      simpa [i] using (((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (E (b 0))).deriv
    rw [hd]
    simp only [X', γ', zero_sub, E.symm_apply_apply]
    exact perpendicular_det_ne_zero hv
  have ho_trans : (deriv (o 0) 0).1 * (X' 0 (γ' T)).2 -
      (deriv (o 0) 0).2 * (X' 0 (γ' T)).1 ≠ 0 := by
    have hd : deriv (o 0) 0 = E (deriv S.parametrization 0) := by
      apply (E.hasFDerivAt.comp_hasDerivAt 0 _).deriv
      have hSd : ContDiffAt ℝ ∞ S.parametrization 0 :=
        S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds
          (show 0 ∈ Ioo (-S.radius) S.radius from
            ⟨by linarith [S.radius_pos], S.radius_pos⟩))
      exact (hSd.differentiableAt (by simp)).hasDerivAt
    rw [hd]
    have hE (z : Plane) : E z = (z 0, z 1) := rfl
    simp only [X', γ', sub_self, E.symm_apply_apply, ← hcenter]
    simpa only [hE] using htransverse
  obtain ⟨V, r, R, w, ε, C, P, θ, c, sign,
      hV, h0V, hVU, hr, hrr₀, hR, hRr₀, hw, hwT, hε, hC, hγC, hregC,
      hsource, htarget, hPfst, hPinvfst, hP, hPinv, hP0, hθ, hθ0, hθmem,
      hc, hc0, hcend, hcderiv, hcC, hcγ, hunique, hderiv, hsign, hpos,
      hinvderiv, hback, hfirst⟩ :=
    localPassage U₀ 0 Ω' X' hU₀ h0U₀ hΩ' hX' T γ' hT hγ' hγΩ' hγreg'
      r₀ hr₀ i o hi ho hi_inj ho_inj hi_mem ho_mem hi_base ho_base hi_trans ho_trans
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀
  have har₀ : a < r₀ := half_lt_self hr₀
  have hano : ∀ t ∈ Ico 0 T, ∀ y ∈ Icc (-a) a, γ' t ≠ o 0 y := by
    intro t ht y hy heq
    apply hnoCross (t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨y, ⟨?_, ?_⟩, (E.injective heq).symm⟩
    · linarith [hy.1]
    · linarith [hy.2]
  obtain ⟨W, d, hW, h0W, hWV, hd, hdr, havoid⟩ := hfirst a ha har₀ hano
  have hWsource (q : Q) (hq : q ∈ W) : (q, 0) ∈ P.source := by
    rw [hsource]
    exact ⟨hWV hq, ⟨by linarith, hr⟩⟩
  have h0d : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd⟩
  have hsmem (q : Q) (hq : q ∈ W) : (P (q, 0)).2 ∈ Ioo (-a) a :=
    (havoid q hq 0 h0d).1
  have htime (q : Q) (hq : q ∈ W) (t : ℝ) (ht : t ∈ Icc 0 (θ q 0)) :
      t ∈ Ioo (-ε) (T + w + ε) := by
    have hθq := hθmem (q, 0) (hWsource q hq)
    exact ⟨by linarith [ht.1], by linarith [ht.2, hθq.2]⟩
  refine ⟨W, a, T - w, T + w, E.symm '' C,
    (fun q ↦ S.parametrization (P (q, 0)).2), (fun q ↦ θ q 0),
    (fun q ↦ (P (q, 0)).2), (fun q t ↦ E.symm (c q 0 t)),
    hW, h0W, (fun q hq ↦ (hVU (hWV hq)).1), ha, ?_,
    by linarith, by linarith, ⟨by linarith, by linarith⟩,
    hC.image E.symm.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · exact (har₀.trans hr₀δ).le
  · intro q hq z hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨hΩz, hXz⟩ := hregC q (hWV hq) z' hz'
    refine ⟨hΩz, ?_⟩
    intro heq
    apply hXz
    simp [X', heq]
  · intro t ht
    refine ⟨γ' (t + T), interior_subset (hγC (t + T) ?_), ?_⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp [γ']
  · apply S.parametrization_smooth.comp
      ((hP.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ hWsource q hq)).snd)
    intro q hq
    change (P (q, 0)).2 ∈ Ioo (-S.radius) S.radius
    have hm := hsmem q hq
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · simpa only [hP0] using hcenter
  · intro q hq
    have hqP := hWsource q hq
    refine ⟨hsmem q hq, hθmem (q, 0) hqP, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hc0 (q, 0) hqP, i, zero_smul, add_zero, E.symm_apply_apply]
    · simp only [hcend (q, 0) hqP, o, E.symm_apply_apply]
    · intro t ht
      simpa [Function.comp_def, X'] using
        E.symm.hasFDerivAt.comp_hasDerivAt t (hcderiv (q, 0) hqP t (htime q hq t ht))
    · intro t ht
      exact ⟨c q 0 t, hcC (q, 0) hqP t (htime q hq t ht), rfl⟩
    · intro t ht hhit
      obtain ⟨y, hy, heq⟩ := hhit
      apply (havoid q hq 0 h0d).2 t ht y (Ioo_subset_Icc_self hy)
      change c q 0 t = E (S.parametrization y)
      rw [heq, E.apply_symm_apply]

end Hilbert16.SeparatrixGap
