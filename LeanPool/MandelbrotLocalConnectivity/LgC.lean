/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import LeanPool.MandelbrotLocalConnectivity.Koebe

/-! # Graphs of hybrid classes in a slice, III: the abstract graph theorem

`E` is a complex Banach space, `C` a property of its points ("has class `y`"), `e` a vector such
that every line in the direction `e` meets `C` at most once in an open set `W`. Paper proof:
`notes-review/Lyubich99-plan.md`, section 3, P9.
* `impl`: the implicit function theorem for one analytic equation;
* `transv`: if `C` is near `m` the zero set of an analytic `Ψ` with `DΨ(m) ≠ 0`, then `DΨ(m) e ≠ 0`;
* `graph`: if moreover `C` is closed and the points of `C` over a ball stay away from the ends of
  the segments `|l| ≤ r`, then `C` is the graph of one analytic function over the ball. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **the implicit function theorem for one analytic equation** -/
theorem impl {G : E × ℂ → ℂ} {a : E} {b : ℂ} (hG : AnalyticAt ℂ G (a, b))
    (h0 : G (a, b) = 0) (hd : fderiv ℂ G (a, b) (0, 1) ≠ 0) :
    ∃ ξ : E → ℂ, AnalyticAt ℂ ξ a ∧ ξ a = b ∧ ∀ᶠ p in 𝓝 (a, b), (G p = 0 ↔ ξ p.1 = p.2) :=
  by
  have hc : ContDiffAt ℂ ⊤ G (a, b) := hG.contDiffAt
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : (fderiv ℂ G (a, b) ∘L .inr ℂ E ℂ).IsInvertible :=
    by
    refine
      ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd), ContinuousLinearMap.ext_ring ?_⟩
    simp [Units.smul_def]
  refine
    ⟨hc.implicitFunction hn hi, by
      have h1 :=
        contDiffWithinAt_omega_iff_analyticWithinAt.1
          (contDiffWithinAt_univ.2 (hc.contDiffAt_implicitFunction hn hi));
      rwa [analyticWithinAt_univ] at h1, hc.implicitFunction_apply_self hn hi, ?_⟩
  have := hc.eventually_apply_eq_iff_implicitFunction hn hi
  rwa [h0] at this

variable {C : E → Prop} {W : Set E} {e : E}

omit [CompleteSpace E] in
/-- **a direction whose lines meet the class at most once is transverse to it** -/
theorem transv (hW : IsOpen W)
    (huniq : ∀ h ∈ W, ∀ l : ℂ, h + l • e ∈ W → C h → C (h + l • e) → l = 0) {m : E}
    (hm : m ∈ W) (hCm : C m) {Ψ : E → ℂ} (hΨ : AnalyticAt ℂ Ψ m)
    (hC : ∀ᶠ h in 𝓝 m, (C h ↔ Ψ h = 0)) {v : E} (hv : fderiv ℂ Ψ m v ≠ 0) :
    fderiv ℂ Ψ m e ≠ 0 := by
  intro he
  let L : ℂ × ℂ →L[ℂ] E :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight e +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  have hL : ∀ p, L p = p.1 • e + p.2 • v := fun p => by simp [L]
  have hL0 : m + L (0, 0) = m := by rw [hL]; simp
  have hin : HasFDerivAt (fun p => m + L p) L ((0 : ℂ), (0 : ℂ)) :=
    L.hasFDerivAt.const_add m
  have hG : AnalyticAt ℂ (fun p => Ψ (m + L p)) ((0 : ℂ), (0 : ℂ)) :=
    AnalyticAt.comp (g := Ψ) (by rw [hL0]; exact hΨ) (analyticAt_const.add (L.analyticAt _))
  have hGd : fderiv ℂ (fun p => Ψ (m + L p)) ((0 : ℂ), (0 : ℂ)) = (fderiv ℂ Ψ m).comp L :=
    by
    have h1 : HasFDerivAt Ψ (fderiv ℂ Ψ m) (m + L (0, 0)) := by rw [hL0]; exact
        hΨ.differentiableAt.hasFDerivAt
    exact
      (HasFDerivAt.comp ((0 : ℂ), (0 : ℂ)) (g := Ψ) (f := fun p => m + L p) h1 hin).fderiv
  have hΨ0 : Ψ m = 0 := hC.self_of_nhds.1 hCm
  obtain ⟨ξ, x1, x2, x3⟩ :=
    impl hG (by simp only [hL0, hΨ0])
      (by rw [hGd]; simpa [hL] using hv)
        -- the curve `t ↦ m + t e + ξ(t) v` is in the class
  have hcurve : Tendsto (fun t : ℂ => (t, ξ t)) (𝓝 0) (𝓝 (0, 0)) :=
    by
    have := (continuousAt_id (x := (0 : ℂ))).prodMk x1.continuousAt
    have := this.tendsto; simp only [id, x2] at this; exact this
  have hc2 : Tendsto (fun t : ℂ => m + L (t, ξ t)) (𝓝 0) (𝓝 m) := by
    have := (hin.continuousAt.tendsto).comp hcurve; rwa [hL0] at this
  have hzero : ∀ᶠ t in 𝓝 (0 : ℂ), Ψ (m + L (t, ξ t)) = 0 :=
    (hcurve.eventually x3).mono fun t ht => ht.2 rfl
  have hall :
    ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ ξ t ∧ m + L (t, ξ t) ∈ W ∧ C (m + L (t, ξ t)) :=
    by
    filter_upwards [x1.eventually_analyticAt, hc2.eventually_mem (hW.mem_nhds hm),
      hc2.eventually hC, hzero] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3.2 h4⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hinj : InjOn ξ (ball 0 δ) := fun s hs t ht hst =>
    by
    obtain ⟨-, s2, s3⟩ := hδ' s hs
    obtain ⟨-, t2, t3⟩ := hδ' t ht
    have h5 : m + L (t, ξ t) = m + L (s, ξ s) + (t - s) • e := by
      rw [hL, hL, ← hst, sub_smul]; abel
    rw [h5] at t2 t3
    exact (sub_eq_zero.1 (huniq _ s2 _ t2 s3 t3)).symm
  refine
    Koebe.deriv_ne_zero_of_injOn isOpen_ball
      (fun t ht => (hδ' t ht).1.differentiableAt.differentiableWithinAt) hinj
      (mem_ball_self hδ)
      ?_
        -- its velocity
  have h6 : HasDerivAt (fun t : ℂ => m + L (t, ξ t)) (L (1, deriv ξ 0)) 0 :=
    by
    have h7 : HasDerivAt (fun t : ℂ => (t, ξ t)) (1, deriv ξ 0) 0 :=
      (hasDerivAt_id 0).prodMk x1.differentiableAt.hasDerivAt
    exact (L.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h7).const_add m
  have h8 :
    HasDerivAt (fun t : ℂ => Ψ (m + L (t, ξ t))) (fderiv ℂ Ψ m (L (1, deriv ξ 0))) 0 :=
    by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := Ψ) ?_ h6
    rw [x2, hL0]; exact hΨ.differentiableAt.hasFDerivAt
  have h9 := h8.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  rw [hL, map_add, map_smul, map_smul, he, smul_zero, zero_add, smul_eq_mul] at h9
  exact (mul_eq_zero.1 h9).resolve_right hv

/-- **The graph theorem.** -/
theorem graph (hW : IsOpen W)
    (huniq : ∀ h ∈ W, ∀ l : ℂ, h + l • e ∈ W → C h → C (h + l • e) → l = 0)
    (hloc :
      ∀ m ∈ W,
        C m →
          ∃ Ψ : E → ℂ,
            AnalyticAt ℂ Ψ m ∧ (∀ᶠ h in 𝓝 m, (C h ↔ Ψ h = 0)) ∧ ∃ v, fderiv ℂ Ψ m v ≠ 0)
    (hcl :
      ∀ (h : ℕ → E) (k : E),
        (∀ n, h n ∈ W) → k ∈ W → Tendsto h atTop (𝓝 k) → (∀ n, C (h n)) → C k)
    {h₀ : E} {ρ r : ℝ} (hr : 0 < r)
    (hBW : ∀ h ∈ ball h₀ ρ, ∀ l : ℂ, ‖l‖ ≤ r → h + l • e ∈ W)
    (hend : ∀ h ∈ ball h₀ ρ, ∀ l : ℂ, ‖l‖ ≤ r → C (h + l • e) → ‖l‖ < r / 2)
    (hne : ∃ h ∈ ball h₀ ρ, C h) :
    ∃ Λ : E → ℂ,
      AnalyticOnNhd ℂ Λ (ball h₀ ρ) ∧
        ∀ h ∈ ball h₀ ρ, ‖Λ h‖ < r / 2 ∧ ∀ l : ℂ, ‖l‖ ≤ r → (C (h + l • e) ↔ l = Λ h) :=
  by
  have hun :
    ∀ h ∈ ball h₀ ρ,
      ∀ l l' : ℂ, ‖l‖ ≤ r → ‖l'‖ ≤ r → C (h + l • e) → C (h + l' • e) → l' = l :=
    fun h hh l l' hl hl' c c' =>
    by
    have h1 : h + l' • e = h + l • e + (l' - l) • e := by rw [sub_smul]; abel
    have h2 := hBW h hh l' hl'
    rw [h1] at h2 c'
    exact
      sub_eq_zero.1
        (huniq _ (hBW h hh l hl) _ h2 c c')
          -- the local graphs
  have key :
    ∀ h ∈ ball h₀ ρ,
      ∀ l : ℂ,
        ‖l‖ ≤ r →
          C (h + l • e) →
            ∃ ξ : E → ℂ, AnalyticAt ℂ ξ h ∧ ∀ᶠ h' in 𝓝 h, ‖ξ h'‖ < r ∧ C (h' + ξ h' • e) :=
    fun h hh l hl c =>
    by
    obtain ⟨Ψ, a1, a2, v, a3⟩ := hloc _ (hBW h hh l hl) c
    have a4 := transv hW huniq (hBW h hh l hl) c a1 a2 a3
    let L : E × ℂ →L[ℂ] E :=
      ContinuousLinearMap.fst ℂ E ℂ + (ContinuousLinearMap.snd ℂ E ℂ).smulRight e
    have hL : ∀ p, L p = p.1 + p.2 • e := fun p => by simp [L]
    have b1 : AnalyticAt ℂ (fun p => Ψ (L p)) (h, l) :=
      AnalyticAt.comp (g := Ψ) (by rw [hL]; exact a1) (L.analyticAt _)
    have b2 : fderiv ℂ (fun p => Ψ (L p)) (h, l) = (fderiv ℂ Ψ (h + l • e)).comp L :=
      by
      have h1 : HasFDerivAt Ψ (fderiv ℂ Ψ (h + l • e)) (L (h, l)) :=
        by
        rw [hL]
        exact a1.differentiableAt.hasFDerivAt
      exact (HasFDerivAt.comp (h, l) (g := Ψ) (f := L) h1 L.hasFDerivAt).fderiv
    obtain ⟨ξ, x1, x2, x3⟩ :=
      impl b1 (by rw [hL]; exact a2.self_of_nhds.1 c) (by rw [b2]; simpa [hL] using a4)
    refine ⟨ξ, x1, ?_⟩
    have hc1 : Tendsto (fun h' => (h', ξ h')) (𝓝 h) (𝓝 (h, l)) := by
      have := ((continuousAt_id (x := h)).prodMk x1.continuousAt).tendsto;
      simp only [id, x2] at this; exact this
    have hc2 : Tendsto (fun h' => h' + ξ h' • e) (𝓝 h) (𝓝 (h + l • e)) := by
      have := (L.continuous.tendsto (h, l)).comp hc1;
      simpa only [Function.comp_def, hL] using this
    have hlr : ‖ξ h‖ < r := by rw [x2]; have := hend h hh l hl c; linarith
    filter_upwards [x1.continuousAt.norm.eventually_lt_const hlr, hc2.eventually a2,
      hc1.eventually x3] with h' h1 h2 h3
    exact
      ⟨h1, h2.2 (by have := h3.2 rfl; rwa [hL] at this)⟩
        -- the set over which the class has a point
  let S : Set E := {h | ∃ l : ℂ, ‖l‖ ≤ r ∧ C (h + l • e)}
  have hSo : IsOpen (ball h₀ ρ ∩ S) :=
    isOpen_iff_mem_nhds.2 fun h ⟨hh, l, hl, c⟩ =>
      by
      obtain ⟨ξ, -, x⟩ := key h hh l hl c
      filter_upwards [x, isOpen_ball.mem_nhds hh] with h' h1 h2 using
        ⟨h2, ξ h', h1.1.le, h1.2⟩
  have hSc : IsOpen (ball h₀ ρ \ S) :=
    by
    refine isOpen_iff_mem_nhds.2 fun h ⟨hh, hn⟩ => ?_
    by_contra hcon
    have hfr : ∃ᶠ h' in 𝓝 h, h' ∈ ball h₀ ρ ∧ h' ∈ S :=
      by
      have h1 : ∃ᶠ h' in 𝓝 h, h' ∉ ball h₀ ρ \ S := not_eventually.1 hcon
      exact
        (h1.and_eventually (isOpen_ball.mem_nhds hh)).mono fun h' h2 =>
          ⟨h2.2, by by_contra h3; exact h2.1 ⟨h2.2, h3⟩⟩
    obtain ⟨u, hu, hs⟩ := exists_seq_forall_of_frequently hfr
    choose l hl c using fun n => (hs n).2
    obtain ⟨l₀, hl₀, φ, hφ, hlim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun n =>
        mem_closedBall_zero_iff.2 (hl n)
    have hl₀' := mem_closedBall_zero_iff.1 hl₀
    exact
      hn
        ⟨l₀, hl₀',
          hcl (fun n => u (φ n) + l (φ n) • e) _ (fun n => hBW _ (hs _).1 _ (hl _))
            (hBW h hh _ hl₀') ((hu.comp hφ.tendsto_atTop).add (hlim.smul_const e)) fun n =>
            c _⟩
  have hall : ball h₀ ρ ⊆ S := by
    obtain ⟨h, hh, c⟩ := hne
    have :=
      (convex_ball h₀ ρ).isPreconnected.subset_left_of_subset_union hSo hSc
        (disjoint_left.2 fun x h1 h2 => h2.2 h1.2)
        (fun x hx => by by_cases hS : x ∈ S; exacts [.inl ⟨hx, hS⟩, .inr ⟨hx, hS⟩])
        ⟨h, hh, hh, 0, by simpa using hr.le, by simpa using c⟩
    exact this.trans inter_subset_right
  choose! Λ hΛ hΛC using hall
  refine
    ⟨Λ, fun h hh => ?_, fun h hh =>
      ⟨hend h hh _ (hΛ hh) (hΛC hh), fun l hl =>
        ⟨fun c => hun h hh _ _ (hΛ hh) hl (hΛC hh) c, fun h1 => h1 ▸ hΛC hh⟩⟩⟩
  obtain ⟨ξ, x1, x2⟩ := key h hh _ (hΛ hh) (hΛC hh)
  refine x1.congr ?_
  filter_upwards [x2, isOpen_ball.mem_nhds hh] with h' h1 h2
  exact hun h' h2 _ _ (hΛ h2) h1.1.le (hΛC h2) h1.2

end MLC.Lg
