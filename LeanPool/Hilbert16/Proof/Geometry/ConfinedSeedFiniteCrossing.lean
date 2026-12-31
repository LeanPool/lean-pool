/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage

/-!
# Finite continuation of a smooth separatrix seed to the central section

Source: §2.3, lines 232–249; §2.4, lines 265–267. These results retain the smooth
crossing time and its reference value. Identification with the selected separatrix
hit, comparison of rays, and change to physical time are separate obligations.
-/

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

/-- Finite regular continuation from a moving seed, retaining the smooth time,
coordinate, and path. Source: the regular passage in §2.3–§2.4.

Use `localPassage` after introducing an affine transverse section through the seed
and transporting Plane to real pairs. Evaluate the incoming coordinate at zero.
The final clause retains compact first-hit stability conditionally on reference
avoidance of the chosen closed patch; the continued crossing itself needs no such
avoidance assumption. This strengthens the information exposed by
`movingSeedSectionPassage` without changing that frozen declaration. -/
theorem movingSeedFiniteCrossing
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
    (b : Q → Plane) (hb : ContDiffOn ℝ ∞ b U) (hbzero : b 0 = γ (-T))
    (δ : ℝ) (hδ : 0 < δ) (hδS : δ < S.radius) :
    ∃ (W : Set Q) (r lo hi ε : ℝ) (K : Set Plane)
      (θ s : Q → ℝ) (η : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < r ∧ r ≤ δ ∧
      0 < lo ∧ lo < hi ∧ T ∈ Ioo lo hi ∧ 0 < ε ∧
      IsCompact K ∧
      (∀ q ∈ W, ∀ z ∈ K, (q, z) ∈ Ω ∧ X q z ≠ 0) ∧
      ContDiffOn ℝ ∞ θ W ∧ θ 0 = T ∧ ContinuousAt θ 0 ∧
      ContDiffOn ℝ ∞ s W ∧ s 0 = 0 ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ η z.1 z.2) (W ×ˢ Ioo (-ε) (hi + ε)) ∧
      (∀ t ∈ Icc 0 T, η 0 t = γ (t - T)) ∧
      (∀ q ∈ W, s q ∈ Ioo (-r) r ∧ θ q ∈ Ioo lo hi ∧
        η q 0 = b q ∧ η q (θ q) = S.parametrization (s q) ∧
        (∀ t ∈ Ioo (-ε) (hi + ε),
          HasDerivAt (η q) (X q (η q t)) t ∧ η q t ∈ K) ∧
        ∀ t ∈ Ioo lo hi, ∀ y ∈ Ioo (-r) r,
          η q t = S.parametrization y → t = θ q ∧ y = s q) ∧
      (∀ a : ℝ, 0 < a → a < r →
        (∀ t ∈ Ico (-T) 0, ∀ y ∈ Icc (-a) a, γ t ≠ S.parametrization y) →
        ∃ W' : Set Q, IsOpen W' ∧ (0 : Q) ∈ W' ∧ W' ⊆ W ∧
          ∀ q ∈ W', s q ∈ Ioo (-a) a ∧
            ∀ t ∈ Ico 0 (θ q), ∀ y ∈ Icc (-a) a, η q t ≠ S.parametrization y) := by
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
  have hfst : MapsTo (Prod.fst : Q × ℝ → Q) (U₀ ×ˢ Ioo (-r₀) r₀) U :=
    fun _ h ↦ h.1.1
  have hsnd : MapsTo (Prod.snd : Q × ℝ → ℝ) (U₀ ×ˢ Ioo (-r₀) r₀)
      (Ioo (-S.radius) S.radius) :=
    fun _ h ↦ hsmall h.2
  have hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U₀ ×ˢ Ioo (-r₀) r₀) :=
    (E.contDiff.comp_contDiffOn (hb.comp contDiffOn_fst hfst)).add
      (contDiffOn_snd.smul contDiffOn_const)
  have ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U₀ ×ˢ Ioo (-r₀) r₀) :=
    E.contDiff.comp_contDiffOn (S.parametrization_smooth.comp contDiffOn_snd hsnd)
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
  have hsource0 (q : Q) (hq : q ∈ V) : (q, 0) ∈ P.source := by
    rw [hsource]
    exact ⟨hq, ⟨by linarith, hr⟩⟩
  have hθsmooth : ContDiffOn ℝ ∞ (fun q ↦ θ q 0) V :=
    hθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ hsource0 q hq)
  refine ⟨V, R, T - w, T + w, ε, E.symm '' C,
    (fun q ↦ θ q 0), (fun q ↦ (P (q, 0)).2), (fun q t ↦ E.symm (c q 0 t)),
    hV, h0V, (fun q hq ↦ (hVU hq).1), hR, (hRr₀.trans hr₀δ).le,
    by linarith, by linarith, ⟨by linarith, by linarith⟩, hε,
    hC.image E.symm.continuous, ?_, hθsmooth, hθ0,
    hθsmooth.continuousOn.continuousAt (hV.mem_nhds h0V), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq z hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨hΩz, hXz⟩ := hregC q hq z' hz'
    refine ⟨hΩz, ?_⟩
    intro heq
    apply hXz
    simp [X', heq]
  · exact (hP.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun q hq ↦ hsource0 q hq)).snd
  · simp only [hP0]
  · apply E.symm.contDiff.comp_contDiffOn
    exact hc.comp ((contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd)
      (fun z hz ↦ ⟨hsource0 z.1 hz.1, hz.2⟩)
  · intro t ht
    simp only [hcγ t ht, γ', E.symm_apply_apply]
  · intro q hq
    have hqP := hsource0 q hq
    refine ⟨(htarget (P.map_source hqP)).2, hθmem (q, 0) hqP, ?_, ?_, ?_, ?_⟩
    · simp only [hc0 (q, 0) hqP, i, zero_smul, add_zero, E.symm_apply_apply]
    · simp only [hcend (q, 0) hqP, o, E.symm_apply_apply]
    · intro t ht
      refine ⟨?_, ⟨c q 0 t, hcC (q, 0) hqP t ht, rfl⟩⟩
      simpa [Function.comp_def, X'] using
        E.symm.hasFDerivAt.comp_hasDerivAt t (hcderiv (q, 0) hqP t ht)
    · intro t ht y hy heq
      apply hunique (q, 0) hqP t ht y hy
      change c q 0 t = E (S.parametrization y)
      rw [← heq, E.apply_symm_apply]
  · intro a ha haR havoid
    have hano : ∀ t ∈ Ico 0 T, ∀ y ∈ Icc (-a) a, γ' t ≠ o 0 y := by
      intro t ht y hy heq
      exact havoid (t - T) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
        (E.injective heq)
    obtain ⟨W', d, hW', h0W', hWV, hd, _, havoid'⟩ :=
      hfirst a ha (haR.trans hRr₀) hano
    refine ⟨W', hW', h0W', hWV, ?_⟩
    intro q hq
    have hgood := havoid' q hq 0 (show (0 : ℝ) ∈ Ioo (-d) d from ⟨by linarith, hd⟩)
    refine ⟨hgood.1, ?_⟩
    intro t ht y hy heq
    apply hgood.2 t ht y hy
    change c q 0 t = E (S.parametrization y)
    rw [← heq, E.apply_symm_apply]

end Hilbert16.SeparatrixGap

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Continue the smooth seed in `separatrixConfinedRayFirstHit` back to a nearby
central-section crossing. The flight time is positive, smooth and equal to R at
zero. Source: §2.3, lines 232–249; §2.4, lines 265–267.

Only finite data are used: the seed is smooth and agrees with the reference orbit
at the supplied time. The signed field points from the seed toward the central
section, hence is the negative of the field used for the confined saddleward tail.
The zero-parameter divided field is X0; its complete reference orbit is regular.
The inherited section has the same parametrization as D.crossSection, so the
reference transversality and domain inclusion apply. Invoke movingSeedFiniteCrossing
on V intersect C.parameters. The last clause is the exact compact first-hit
interface for the parent, and is conditional only on reference patch avoidance.
No assertion identifies this crossing with the actually selected hit. -/
theorem confinedSeedFiniteCrossing {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (V : Set (I → ℝ)) (hV : IsOpen V) (h0V : (0 : I → ℝ) ∈ V)
    (u : (I → ℝ) → Plane) (hu : ContDiffOn ℝ ∞ u V)
    (R : ℝ) (hR : 0 < R)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) = u 0) :
    let X : (I → ℝ) → Plane → Plane :=
      fun q x ↦ (if stable then (-1 : ℝ) else 1) • D.dividedField T q x
    let γ : ℝ → Plane := fun t ↦ if stable then D.gamma (-t) else D.gamma t
    ∃ (W : Set (I → ℝ)) (r lo hi ε : ℝ) (K : Set Plane)
      (θ s : (I → ℝ) → ℝ) (η : (I → ℝ) → ℝ → Plane),
      IsOpen W ∧ (0 : I → ℝ) ∈ W ∧ W ⊆ V ∩ C.parameters ∧
      0 < r ∧ r ≤ C.crossSection.radius / 2 ∧
      0 < lo ∧ lo < hi ∧ R ∈ Ioo lo hi ∧ 0 < ε ∧
      IsCompact K ∧
      (∀ q ∈ W, ∀ z ∈ K, z ∈ D.domain ∧ X q z ≠ 0) ∧
      ContDiffOn ℝ ∞ θ W ∧ θ 0 = R ∧ ContinuousAt θ 0 ∧
      ContDiffOn ℝ ∞ s W ∧ s 0 = 0 ∧
      ContDiffOn ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ η z.1 z.2) (W ×ˢ Ioo (-ε) (hi + ε)) ∧
      (∀ t ∈ Icc 0 R, η 0 t = γ (t - R)) ∧
      (∀ q ∈ W, s q ∈ Ioo (-r) r ∧ θ q ∈ Ioo lo hi ∧
        η q 0 = u q ∧ η q (θ q) = C.crossSection.parametrization (s q) ∧
        (∀ t ∈ Ioo (-ε) (hi + ε),
          HasDerivAt (η q) (X q (η q t)) t ∧ η q t ∈ K) ∧
        ∀ t ∈ Ioo lo hi, ∀ y ∈ Ioo (-r) r,
          η q t = C.crossSection.parametrization y → t = θ q ∧ y = s q) ∧
      (∀ a : ℝ, 0 < a → a < r →
        (∀ t ∈ Ico (-R) 0, ∀ y ∈ Icc (-a) a, γ t ≠ C.crossSection.parametrization y) →
        ∃ W' : Set (I → ℝ), IsOpen W' ∧ (0 : I → ℝ) ∈ W' ∧ W' ⊆ W ∧
          ∀ q ∈ W', s q ∈ Ioo (-a) a ∧
            ∀ t ∈ Ico 0 (θ q), ∀ y ∈ Icc (-a) a, η q t ≠ C.crossSection.parametrization y) := by
  classical
  dsimp only
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (-1 : ℝ) else 1) • D.dividedField T q x
  let γ : ℝ → Plane := fun t ↦ if stable then D.gamma (-t) else D.gamma t
  have hγ : IsIntegralCurve γ (fun _ ↦ X 0) := by
    intro t
    cases stable
    · simpa only [γ, X, Bool.false_eq_true, ↓reduceIte, one_smul] using
        D.gamma_divided_integralCurve T C.time_nonneg t
    · simpa only [γ, X, ↓reduceIte, Function.comp_def] using
        (D.gamma_divided_integralCurve T C.time_nonneg (-t)).scomp t (hasDerivAt_neg t)
  have hγdom (t : ℝ) : γ t ∈ D.domain := by
    cases stable <;> exact D.gamma_mem_domain _
  have hγreg (t : ℝ) : X 0 (γ t) ≠ 0 := by
    cases stable <;>
      simpa only [X, γ, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul,
        neg_ne_zero, D.dividedField_zero T C.time_nonneg (D.gamma_mem_domain _)] using
        D.gamma_regular _
  have hX : ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ X z.1 z.2)
      (univ ×ˢ D.domain) := by
    exact (contDiffOn_const (c := if stable then (-1 : ℝ) else 1)).smul
      (D.dividedField_joint_smooth T C.time_nonneg univ)
  have hcenter : C.crossSection.parametrization 0 = γ 0 := by
    rw [C.section_parametrization, D.section_zero]
    cases stable <;> simp [γ]
  have hsection (q : I → ℝ) (_ : q ∈ V ∩ C.parameters)
      (s : ℝ) (hs : s ∈ Ioo (-C.crossSection.radius) C.crossSection.radius) :
      (q, C.crossSection.parametrization s) ∈ (univ : Set (I → ℝ)) ×ˢ D.domain := by
    refine ⟨mem_univ _, D.section_in_domain ?_⟩
    rw [C.section_parametrization]
    exact ⟨s, ⟨by linarith [hs.1, C.section_radius_le],
      hs.2.trans_le C.section_radius_le⟩, rfl⟩
  have htrans : (deriv C.crossSection.parametrization 0) 0 *
      X 0 (C.crossSection.parametrization 0) 1 -
      (deriv C.crossSection.parametrization 0) 1 *
      X 0 (C.crossSection.parametrization 0) 0 ≠ 0 := by
    rw [C.section_parametrization, D.section_zero]
    dsimp only [X]
    rw [D.dividedField_zero T C.time_nonneg (D.gamma_mem_domain 0)]
    cases stable <;> simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
      Pi.neg_apply] <;> intro h <;> apply D.section_transverse <;> nlinarith
  have hseed : u 0 = γ (-R) := by
    rw [← href]
    cases stable
    · exact B.unstable_reference (-R) (by linarith)
    · simpa only [γ, ↓reduceIte, neg_neg] using B.stable_reference R hR.le
  have h := SeparatrixGap.movingSeedFiniteCrossing
    (V ∩ C.parameters) (hV.inter C.parameters_open) ⟨h0V, C.zero_mem⟩
    (univ ×ˢ D.domain) (isOpen_univ.prod D.domain_open) X hX R hR γ
    (fun t _ ↦ hγ t) (fun t _ ↦ ⟨mem_univ _, hγdom t⟩)
    (fun t _ ↦ hγreg t) C.crossSection hcenter hsection htrans u
    (hu.mono inter_subset_left) hseed (C.crossSection.radius / 2)
    (half_pos C.crossSection.radius_pos) (half_lt_self C.crossSection.radius_pos)
  simpa only [Set.mem_prod, Set.mem_univ, true_and] using h

end Hilbert16.Melnikov
