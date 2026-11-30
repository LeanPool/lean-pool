/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.RescaledDulacTransport
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Recovering a physical orbit graph from the normalized passage
Source: PROOF_ROUTE.md §2 item 4, corrected manuscript draft Lemma 2.3 (published as Lemma 7.1). -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16

/-- The normalized positive orbit pulls back to an actual decreasing physical graph.
Source: PROOF_ROUTE.md §2 item 4; manuscript §2.4, lines 265–274.
Proof: set U0=Phi(r), V0=Psi(r), s=Psi(t)/V0 and y(v)=Psi(v)/V0.
Strict increase gives 0<s<1 and s≤y(v)≤1 on [t,r]. Define
u(v)=Phi_inverse(U0*X(s,y(v))). Positivity and X≤1 place the inverse argument
in (0,U0], whence 0<u(v)≤r. The initial identity and exit expansion give the
endpoint values. All chart arguments lie in open domains, so the scalar chain
rule applies at both endpoints too. For its differential equation, test the
forward orbit_transport identity on the affine curve with prescribed tangent
-u(v)*A(p,u(v),v)/v at v and on the identity vertical coordinate. The resulting
normalized tangent equals the one in X's ODE. The derivative of the inverse
chart is the reciprocal of its positive forward derivative, hence cancellation
gives exactly u'=-u*A/v. Positivity of A on the input square makes this derivative
negative. The mean value theorem on [t,r] yields u(r)<u(t)=r. -/
theorem recovered_dulac_orbit {m : ℕ}
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (P : Set (Fin m → ℝ))
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (nuMin : ℝ)
    (N : AxisNormalization.Data A P Ω nuMin) (r eta : ℝ)
    (hr : 0 < r) (hrin : r < N.inputRadius)
    (hsections : ∀ p ∈ P, N.uChart.forward p r ∈ Ioo 0 N.outputRadius ∧
      N.vChart.forward p r ∈ Ioo 0 N.outputRadius)
    (Q : RescaledDulacPassage A P Ω nuMin N r eta)
    (p : Fin m → ℝ) (hp : p ∈ P) (t : ℝ) (ht : t ∈ Ioo 0 r) :
    ∃ U : ℝ → ℝ,
      ContinuousOn U (Icc t r) ∧ U t = r ∧ U r = Q.physicalExit p t ∧
      Q.physicalExit p t < r ∧
      (∀ v ∈ Icc t r, 0 < U v ∧ U v ≤ r) ∧
      (∀ v ∈ Icc t r, HasDerivAt U (-U v * A p (U v, v) / v) v) := by
  have hpN := N.parameters_contains hp
  let F := N.uChart.forward p
  let G := N.uChart.inverse p
  let H := N.vChart.forward p
  let U₀ := F r
  let V₀ := H r
  let y := fun v ↦ H v / V₀
  let s := y t
  let x := fun v ↦ U₀ * Q.X p s (y v)
  let U := fun v ↦ G (x v)
  have hi0 : (0 : ℝ) ∈ Ioo (-N.inputRadius) N.inputRadius :=
    ⟨neg_neg_of_pos N.inputRadius_pos, N.inputRadius_pos⟩
  have ho0 : (0 : ℝ) ∈ Ioo (-N.outputRadius) N.outputRadius :=
    ⟨neg_neg_of_pos N.outputRadius_pos, N.outputRadius_pos⟩
  have hrmem : r ∈ Ioo (-N.inputRadius) N.inputRadius :=
    ⟨hi0.1.trans hr, hrin⟩
  have hvinput (v) (hv : v ∈ Icc t r) : v ∈ Ioo (-N.inputRadius) N.inputRadius :=
    ⟨hi0.1.trans (ht.1.trans_le hv.1), hv.2.trans_lt hrin⟩
  have htmem := hvinput t ⟨le_rfl, ht.2.le⟩
  have hU₀ : U₀ ∈ Ioo 0 N.outputRadius := (hsections p hp).1
  have hV₀ : V₀ ∈ Ioo 0 N.outputRadius := (hsections p hp).2
  have hHpos (v) (hv : v ∈ Icc t r) : 0 < H v := by
    have h := N.vChart.forward_strictMono p hpN hi0 (hvinput v hv) (ht.1.trans_le hv.1)
    rwa [N.vChart.forward_zero p hpN] at h
  have hs : s ∈ Ioo 0 1 := by
    refine ⟨div_pos (hHpos t ⟨le_rfl, ht.2.le⟩) hV₀.1, ?_⟩
    exact (div_lt_one hV₀.1).mpr
      (N.vChart.forward_strictMono p hpN htmem hrmem ht.2)
  have hy (v) (hv : v ∈ Icc t r) : y v ∈ Icc s 1 := by
    refine ⟨(div_le_div_iff_of_pos_right hV₀.1).mpr
      ((N.vChart.forward_strictMono p hpN).monotoneOn htmem (hvinput v hv) hv.1), ?_⟩
    exact (div_le_one hV₀.1).mpr
      ((N.vChart.forward_strictMono p hpN).monotoneOn (hvinput v hv) hrmem hv.2)
  have hx (v) (hv : v ∈ Icc t r) : 0 < x v ∧ x v ≤ U₀ :=
    ⟨mul_pos hU₀.1 (Q.bounds p hp s hs (y v) (hy v hv)).1,
      mul_le_of_le_one_right hU₀.1.le (Q.bounds p hp s hs (y v) (hy v hv)).2⟩
  have hxmem (v) (hv : v ∈ Icc t r) : x v ∈ Ioo (-N.outputRadius) N.outputRadius :=
    ⟨ho0.1.trans (hx v hv).1, (hx v hv).2.trans_lt hU₀.2⟩
  have hU₀mem : U₀ ∈ Ioo (-N.outputRadius) N.outputRadius :=
    ⟨ho0.1.trans hU₀.1, hU₀.2⟩
  have hGr : G U₀ = r := N.uChart.inverse_forward p hpN r hrmem hU₀mem
  have hUb (v) (hv : v ∈ Icc t r) : 0 < U v ∧ U v ≤ r := by
    constructor
    · have h := N.uChart.inverse_strictMono p hpN ho0 (hxmem v hv) (hx v hv).1
      rwa [N.uChart.inverse_zero p hpN] at h
    · calc
        U v ≤ G U₀ := (N.uChart.inverse_strictMono p hpN).monotoneOn
          (hxmem v hv) hU₀mem (hx v hv).2
        _ = r := hGr
  have hUt : U t = r := by
    change G (U₀ * Q.X p s s) = r
    rw [Q.initial p hp s hs, mul_one, hGr]
  have hUr : U r = Q.physicalExit p t := by
    have hyr : y r = 1 := div_self hV₀.1.ne'
    change G (U₀ * Q.X p s (y r)) = _
    rw [hyr, Q.exit p hp s hs]
    exact congrArg G (mul_assoc _ _ _).symm
  have hFd (u) (hu : u ∈ Ioo (-N.inputRadius) N.inputRadius) :
      HasDerivAt F (deriv F u) u :=
    (((N.uChart.forward_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz ↦ ⟨hpN, hz⟩)) u hu).contDiffAt
        (isOpen_Ioo.mem_nhds hu)).differentiableAt (by simp) |>.hasDerivAt
  have hHd (v) (hv : v ∈ Ioo (-N.inputRadius) N.inputRadius) :
      HasDerivAt H (deriv H v) v :=
    (((N.vChart.forward_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz ↦ ⟨hpN, hz⟩)) v hv).contDiffAt
        (isOpen_Ioo.mem_nhds hv)).differentiableAt (by simp) |>.hasDerivAt
  have hGd (z) (hz : z ∈ Ioo (-N.outputRadius) N.outputRadius) :
      HasDerivAt G (deriv F (G z))⁻¹ z := by
    have hGcOn : ContinuousOn G (Ioo (-N.outputRadius) N.outputRadius) :=
      N.uChart.inverse_smooth.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun w hw ↦ ⟨hpN, hw⟩)
    have hGc : ContinuousAt G z := (hGcOn z hz).continuousAt (isOpen_Ioo.mem_nhds hz)
    exact HasDerivAt.of_local_left_inverse hGc
      (hFd (G z) (N.uChart.inverse_mem p hpN z hz))
      (N.uChart.forward_deriv_pos p hpN _ (N.uChart.inverse_mem p hpN z hz)).ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz)
        (fun w hw ↦ N.uChart.forward_inverse p hpN w hw))
  have hUd (v) (hv : v ∈ Icc t r) : HasDerivAt U (-U v * A p (U v, v) / v) v := by
    have hvpos := ht.1.trans_le hv.1
    have humem : U v ∈ Ioo (-N.inputRadius) N.inputRadius :=
      ⟨hi0.1.trans (hUb v hv).1, (hUb v hv).2.trans_lt hrin⟩
    have hFuv : F (U v) = x v := N.uChart.forward_inverse p hpN _ (hxmem v hv)
    have hHv : H v ∈ Ioo 0 N.outputRadius :=
      ⟨hHpos v hv, (((N.vChart.forward_strictMono p hpN).monotoneOn
        (hvinput v hv) hrmem hv.2).trans_lt hV₀.2)⟩
    let du := -U v * A p (U v, v) / v
    let l := fun w ↦ U v + du * (w - v)
    have hl : HasDerivAt l du v := by
      convert (((hasDerivAt_id v).sub_const v).const_mul du).const_add (U v) using 1
      · funext w; rfl
      · ring
    have hlv : l v = U v := by simp [l]
    have hfl : deriv (fun w ↦ F (l w)) v = deriv F (U v) * du := by
      have h := ((hFd (U v) humem).comp_of_eq v hl hlv.symm).deriv
      exact h
    have htransport := N.orbit_transport p hpN l (fun w ↦ w) v du 1 hl
      (hasDerivAt_id v)
      (by rw [hlv]; exact ⟨(hUb v hv).1, humem.2⟩)
      ⟨hvpos, (hvinput v hv).2⟩
      (by
        change F (l v) ∈ Ioo 0 N.outputRadius
        rw [hlv, hFuv]
        exact ⟨(hx v hv).1, (hxmem v hv).2⟩)
      hHv one_ne_zero (by
        rw [hlv]
        dsimp [du]
        field_simp [hvpos.ne', (hUb v hv).1.ne'])
    change (deriv (fun w ↦ F (l w)) v / F (l v)) / (deriv H v / H v) =
      -A p (0, 0) + AxisNormalization.normalizedError A N.uChart.inverse
        N.vChart.inverse p (F (l v), H v) at htransport
    rw [hfl, hlv, hFuv] at htransport
    have he : -A p (0, 0) + AxisNormalization.normalizedError A
        N.uChart.inverse N.vChart.inverse p (U₀ * Q.X p s (y v), V₀ * y v) =
        (deriv F (U v) * du / x v) / (deriv H v / H v) := by
      rw [show V₀ * y v = H v by dsimp [y]; field_simp [hV₀.1.ne']]
      exact htransport.symm
    have hd := (hGd (x v) (hxmem v hv)).comp v
      (((Q.orbit_deriv p hp s hs (y v) (hy v hv)).comp v
        ((hHd v (hvinput v hv)).div_const V₀)).const_mul U₀)
    change HasDerivAt U
      ((deriv F (U v))⁻¹ * (U₀ *
        ((Q.X p s (y v) * (-A p (0, 0) + AxisNormalization.normalizedError A
          N.uChart.inverse N.vChart.inverse p
            (U₀ * Q.X p s (y v), V₀ * y v)) / y v) * (deriv H v / V₀)))) v at hd
    rw [he] at hd
    convert hd using 1
    change du = _
    have ha : deriv F (U v) ≠ 0 := (N.uChart.forward_deriv_pos p hpN _ humem).ne'
    have hb : deriv H v ≠ 0 := (N.vChart.forward_deriv_pos p hpN _ (hvinput v hv)).ne'
    have hX : Q.X p s (H v / V₀) ≠ 0 := (Q.bounds p hp s hs (y v) (hy v hv)).1.ne'
    have hvv := (hHpos v hv).ne'
    dsimp only [y, x]
    field_simp [ha, hb, hX, hvv, hV₀.1.ne', hU₀.1.ne']
  have hUc : ContinuousOn U (Icc t r) := fun v hv ↦ (hUd v hv).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn U (Icc t r) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hUc (by
      intro v hv
      have hvi : v ∈ Icc t r := interior_subset hv
      rw [(hUd v hvi).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (hUb v hvi).1)
        (N.coefficient_pos p hpN _
          ⟨⟨hi0.1.trans (hUb v hvi).1, (hUb v hvi).2.trans_lt hrin⟩,
            hvinput v hvi⟩)) (ht.1.trans_le hvi.1))
  refine ⟨U, hUc, hUt, hUr, ?_, hUb, hUd⟩
  calc
    Q.physicalExit p t = U r := hUr.symm
    _ < U t := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    _ = r := hUt

end Hilbert16
