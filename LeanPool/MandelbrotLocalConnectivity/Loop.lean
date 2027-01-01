/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Analytic.Uniqueness

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import LeanPool.MandelbrotLocalConnectivity.CircleMap

/-! # From the polynomial to Lemma 3.4 of [Jas26b]

`q` is a holomorphic map of the strip `0 < Re s < h` into `ℂ \ (K ∪ E)`, `2πi`-periodic, winding
once
around `K`, whose end `Re s = 0` tends to `K`. (In the paper `q` is the annular cover of
`ℂ \ (K ∪ E)`, and `h = 2π²/L`. Being a covering is not needed.) The polynomial `P` is a covering
off its
critical values, so `q` lifts to `q₁` with `P ∘ q₁ = q`, and `g = log Θ∘q`, `g₁ = log Θ∘q₁`
satisfy the
hypotheses of `Harnack.lemma_3_4`. -/

@[expose] public section

open Set Filter Topology Complex Metric Polynomial
open scoped Real

namespace MLC.Harnack

/-- The strip `0 < Re s < h`. -/
def vstrip (h : ℝ) : Set ℂ := re ⁻¹' Ioo 0 h

lemma isOpen_vstrip {h : ℝ} : IsOpen (vstrip h) := isOpen_Ioo.preimage continuous_re

lemma convex_vstrip {h : ℝ} : Convex ℝ (vstrip h) := (convex_Ioo 0 h).linear_preimage Complex.reLm

lemma add_mem_vstrip {h : ℝ} {s : ℂ} (hs : s ∈ vstrip h) (T : ℝ) : s + T * I ∈ vstrip h := by
  have : (s + T * I).re = s.re := by simp
  change (s + T * I).re ∈ Ioo 0 h
  rw [this]; exact hs

/-- A continuous lift of a holomorphic map through a holomorphic local homeomorphism is
holomorphic. -/
lemma differentiableOn_of_lift {p f u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hu : ContinuousOn u U) (hpu : ∀ s ∈ U, p (u s) = f s)
    (hp : ∀ s ∈ U, ∃ p', p' ≠ 0 ∧ HasStrictDerivAt p p' (u s)) : DifferentiableOn ℂ u U := by
  intro s hs
  obtain ⟨p', hp0, hp'⟩ := hp s hs
  have h1 := hp'.to_localInverse hp0
  rw [hpu s hs] at h1
  have h2 := h1.hasDerivAt.differentiableAt.comp s (hf.differentiableAt (hU.mem_nhds hs))
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 := (hp'.hasStrictFDerivAt_equiv hp0).eventually_left_inverse
  filter_upwards [(hu.continuousAt (hU.mem_nhds hs)).eventually h3, hU.mem_nhds hs] with z hz hzU
  rw [hpu z hzU] at hz
  exact hz.symm

/-- Lifting from the strip through a covering. -/
lemma exists_lift_vstrip {p f : ℂ → ℂ} {Y : Set ℂ} {h : ℝ} (cov : IsCoveringMapOn p Y)
    (hf : ContinuousOn f (vstrip h)) (hfY : ∀ s ∈ vstrip h, f s ∈ Y) {s₀ z₀ : ℂ}
    (hs₀ : s₀ ∈ vstrip h) (hz₀ : p z₀ = f s₀) :
    ∃ u : ℂ → ℂ, ContinuousOn u (vstrip h) ∧ u s₀ = z₀ ∧ ∀ s ∈ vstrip h, p (u s) = f s := by
  classical
  have : ContractibleSpace (vstrip h) := convex_vstrip.contractibleSpace ⟨s₀, hs₀⟩
  have : LocallyPathConnectedSpace (vstrip h) := isOpen_vstrip.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨fun s : vstrip h => f s, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(vstrip h, ℂ))
    (a₀ := ⟨s₀, hs₀⟩) (e₀ := z₀) hz₀ fun s => hfY s s.property
  let u : ℂ → ℂ := fun s => if hs : s ∈ vstrip h then F ⟨s, hs⟩ else 0
  have hu : ∀ s : vstrip h, u s = F s := fun s => by simp [u]
  refine ⟨u, ?_, (hu ⟨s₀, hs₀⟩).trans hF0, fun s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert map_continuous F using 1
    ext s; exact hu s
  · rw [hu ⟨s, hs⟩]; exact congrFun hF ⟨s, hs⟩

/-- A continuous function with `exp f = 1` on a connected set is constant. -/
lemma const_of_exp_eq_one {f : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U) (hf : ContinuousOn f U)
    (h1 : ∀ s ∈ U, exp (f s) = 1) {s t : ℂ} (hs : s ∈ U) (ht : t ∈ U) : f s = f t := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  refine hU.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩ hf
    (fun z hz => ?_) hs ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 z hz)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩

/--
The return `P : V' \\ K → V \\ K` in the exterior coordinate `Θ : ℂ \\ K → {|w| > 1}`, where it is
the
circle map `A`, and `B` is the lift of `A` under `exp`: `B (ζ + 2πi) = B ζ + 4πi` is degree two.
-/
structure Return (P : ℂ[X]) (K E V V' : Set ℂ) (Θ A B : ℂ → ℂ) (ρ : ℝ) : Prop where
  K_closed : IsClosed K
  K_inv : ∀ z ∈ K, P.eval z ∈ K
  crit : ∀ c, P.derivative.eval c = 0 → P.eval c ∈ K ∪ E
  V'_open : IsOpen V'
  proper : ∀ z ∈ closure V', P.eval z ∈ V → z ∈ V'
  surj : ∀ v ∈ V \ K, ∃ z ∈ V', P.eval z = v
  Θ_diff : DifferentiableOn ℂ Θ Kᶜ
  Θ_norm : ∀ z ∉ K, 1 < ‖Θ z‖
  Θ_collar : ∀ z ∈ V' \ K, ‖Θ z‖ < Real.exp ρ
  conj : ∀ z ∈ V' \ K, P.eval z ∈ V → A (Θ z) = Θ (P.eval z)
  A_diff : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ A w
  B_cont : ContinuousOn B (vstrip ρ)
  B_inj : InjOn B (vstrip ρ)
  B_exp : ∀ ζ ∈ vstrip ρ, exp (B ζ) = A (exp ζ)
  B_period : ∀ ζ ∈ vstrip ρ, B (ζ + (2 * π : ℝ) * I) = B ζ + (4 * π : ℝ) * I
  B_proper : ∀ η > 0, ∃ η' > 0, ∀ ζ ∈ vstrip ρ, (B ζ).re ≤ η' → ζ.re ≤ η

/-- A holomorphic strip around `K` of width `h`, winding once. -/
structure Annulus (K E V : Set ℂ) (Θ q g : ℂ → ℂ) (h : ℝ) : Prop where
  h_pos : 0 < h
  diff : DifferentiableOn ℂ q (vstrip h)
  avoid : ∀ s ∈ vstrip h, q s ∉ K ∪ E
  tends : ∀ η > 0, ∃ δ > 0, ∀ s ∈ vstrip h, s.re < δ → q s ∈ V ∧ ‖Θ (q s)‖ ≤ Real.exp η
  g_cont : ContinuousOn g (vstrip h)
  g_exp : ∀ s ∈ vstrip h, exp (g s) = Θ (q s)
  winds : ∀ s ∈ vstrip h, g (s + (2 * π : ℝ) * I) = g s + 2 * π * I

variable {P : ℂ[X]} {K E V V' : Set ℂ} {Θ A B q g : ℂ → ℂ} {ρ h : ℝ}

lemma re_of_exp {ζ w : ℂ} (hw : exp ζ = w) : Real.exp ζ.re = ‖w‖ := by rw [← hw, Complex.norm_exp]

theorem Annulus.half (R : Return P K E V V' Θ A B ρ) (N : Annulus K E V Θ q g h) {x₀ : ℝ}
    (hx : 0 < x₀) (hxh : 2 * x₀ ≤ h) : Half g x₀ (2 * π) := by
  have hsub : {s : ℂ | 0 < s.re ∧ s.re < 2 * x₀} ⊆ vstrip h := fun s hs => ⟨hs.1, hs.2.trans_le hxh⟩
  have hK : ∀ s ∈ vstrip h, q s ∉ K := fun s hs hk => N.avoid s hs (Or.inl hk)
  have hd : DifferentiableOn ℂ g (vstrip h) :=
    differentiableOn_of_lift (p := exp) isOpen_vstrip (R.Θ_diff.comp N.diff hK) N.g_cont N.g_exp
      fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  refine ⟨hx, Real.two_pi_pos, hd.mono hsub, fun s h0 h1 => ?_, fun η hη => ?_, fun s h0 h1 => ?_⟩
  · have hs := hsub ⟨h0, h1⟩
    rw [← Real.one_lt_exp_iff, re_of_exp (N.g_exp s hs)]
    exact R.Θ_norm _ (hK s hs)
  · obtain ⟨δ, hδ, hδ'⟩ := N.tends η hη
    refine ⟨δ, hδ, fun s h0 h1 h2 => ?_⟩
    have hs := hsub ⟨h0, h2⟩
    rw [← Real.exp_le_exp, re_of_exp (N.g_exp s hs)]
    exact (hδ' s hs h1).2
  · exact N.winds s (hsub ⟨h0, h1⟩)

/-- The lift `q₁` and `g₁ = log Θ∘q₁`. -/
theorem Annulus.exists_half (R : Return P K E V V' Θ A B ρ) (N : Annulus K E V Θ q g h) {x₀ : ℝ}
    (hx : 0 < x₀) (hxh : 2 * x₀ ≤ h) : ∃ g₁ : ℂ → ℂ, Half g₁ x₀ (4 * π) ∧
      ∃ δ > 0, ∀ s : ℂ, 0 < s.re → s.re < δ → A (exp (g₁ s)) = exp (g s) := by
  have hh := N.h_pos
  have hK : ∀ s ∈ vstrip h, q s ∉ K := fun s hs hk => N.avoid s hs (Or.inl hk)
  -- the part of the strip that `q` maps into `V`
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := N.tends 1 one_pos
  set δ := min δ₀ h
  have hδ : 0 < δ := lt_min hδ₀ hh
  have hδh : vstrip δ ⊆ vstrip h := fun s hs => ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have hqV : ∀ s ∈ vstrip δ, q s ∈ V := fun s hs =>
    (hδ₀' s (hδh hs) (hs.2.trans_le (min_le_left _ _))).1
  let s₀ : ℂ := (δ / 2 : ℝ)
  have hs₀ : s₀ ∈ vstrip δ := by
    change (((δ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 δ
    rw [ofReal_re]; constructor <;> linarith
  -- lift `q` through `P`
  have hcrit : ∀ s ∈ vstrip h, q s ∈ (P.eval '' {k | P.derivative.eval k = 0})ᶜ := by
    rintro s hs ⟨c, hc, hcs⟩
    exact N.avoid s hs (hcs ▸ R.crit c hc)
  obtain ⟨z₀, hz₀V, hz₀⟩ := R.surj (q s₀) ⟨hqV _ hs₀, hK _ (hδh hs₀)⟩
  obtain ⟨q₁, hq₁c, hq₁0, hq₁⟩ := exists_lift_vstrip P.isCoveringMapOn_eval N.diff.continuousOn
    hcrit (hδh hs₀) hz₀
  have hq₁d : DifferentiableOn ℂ q₁ (vstrip h) :=
    differentiableOn_of_lift (p := fun z => P.eval z) isOpen_vstrip N.diff hq₁c hq₁ fun s hs =>
      ⟨P.derivative.eval (q₁ s), fun h0 => hcrit s hs ⟨_, h0, hq₁ s hs⟩, P.hasStrictDerivAt _⟩
  have hq₁K : ∀ s ∈ vstrip h, q₁ s ∉ K := fun s hs hk => hK s hs (hq₁ s hs ▸ R.K_inv _ hk)
  -- near the axis the lift stays in `V'`
  have hq₁V : ∀ s ∈ vstrip δ, q₁ s ∈ V' := by
    have hpre : IsPreconnected (q₁ '' vstrip δ) :=
      convex_vstrip.isPreconnected.image _ (hq₁c.mono hδh)
    have := hpre.subset_of_closure_inter_subset R.V'_open
      ⟨q₁ s₀, mem_image_of_mem _ hs₀, by rw [hq₁0]; exact hz₀V⟩ (by
        rintro _ ⟨hz, s, hs, rfl⟩
        exact R.proper _ hz (by rw [hq₁ s (hδh hs)]; exact hqV s hs))
    exact fun s hs => this (mem_image_of_mem _ hs)
  -- the logarithm
  have hΘq : DifferentiableOn ℂ (fun s => Θ (q₁ s)) (vstrip h) := R.Θ_diff.comp hq₁d hq₁K
  have hΘ0 : ∀ s ∈ vstrip h, Θ (q₁ s) ≠ 0 := fun s hs h0 => by
    have := R.Θ_norm _ (hq₁K s hs)
    rw [h0, norm_zero] at this; linarith
  obtain ⟨g₁, hg₁c, -, hg₁⟩ := exists_lift_vstrip isCoveringMapOn_exp hΘq.continuousOn hΘ0
    (hδh hs₀) (exp_log (hΘ0 _ (hδh hs₀)))
  have hg₁d : DifferentiableOn ℂ g₁ (vstrip h) :=
    differentiableOn_of_lift (p := exp) isOpen_vstrip hΘq hg₁c hg₁
      fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hpos : ∀ s ∈ vstrip h, 0 < (g₁ s).re := fun s hs => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hg₁ s hs)]; exact R.Θ_norm _ (hq₁K s hs)
  have hcol : ∀ s ∈ vstrip δ, g₁ s ∈ vstrip ρ := fun s hs => by
    refine ⟨hpos s (hδh hs), ?_⟩
    rw [← Real.exp_lt_exp, re_of_exp (hg₁ s (hδh hs))]
    exact R.Θ_collar _ ⟨hq₁V s hs, hq₁K s (hδh hs)⟩
  have hrel : ∀ s ∈ vstrip δ, A (exp (g₁ s)) = exp (g s) := fun s hs => by
    have hs' := hδh hs
    rw [hg₁ s hs', N.g_exp s hs', ← hq₁ s hs']
    exact R.conj _ ⟨hq₁V s hs, hq₁K s hs'⟩ (by rw [hq₁ s hs']; exact hqV s hs)
  have hBexp : ∀ s ∈ vstrip δ, exp (B (g₁ s)) = exp (g s) := fun s hs => by
    rw [R.B_exp _ (hcol s hs), hrel s hs]
  -- the period of `g₁` near the axis
  have hper : ∀ s ∈ vstrip δ, g₁ (s + (4 * π : ℝ) * I) = g₁ s + 2 * π * I := by
    intro s hs
    have hs' := add_mem_vstrip hs (4 * π)
    have hc := const_of_exp_eq_one (f := fun s => B (g₁ s) - g s) convex_vstrip.isPreconnected
      ((R.B_cont.comp (hg₁c.mono hδh) hcol).sub (N.g_cont.mono hδh))
      (fun z hz => by rw [exp_sub, hBexp z hz, div_self (exp_ne_zero _)]) hs' hs
    have hg4 : g (s + (4 * π : ℝ) * I) = g s + (4 * π : ℝ) * I := by
      have h1 := N.winds s (hδh hs)
      have h2 := N.winds _ (add_mem_vstrip (hδh hs) (2 * π))
      have e : s + (4 * π : ℝ) * I = s + (2 * π : ℝ) * I + (2 * π : ℝ) * I := by push_cast; ring
      rw [e, h2, h1]; push_cast; ring
    have hB : B (g₁ (s + (4 * π : ℝ) * I)) = B (g₁ s + (2 * π : ℝ) * I) := by
      rw [R.B_period _ (hcol s hs)]
      change B (g₁ (s + (4 * π : ℝ) * I)) - g (s + (4 * π : ℝ) * I) = B (g₁ s) - g s at hc
      rw [hg4] at hc
      linear_combination hc
    rw [R.B_inj (hcol _ hs') (add_mem_vstrip (hcol s hs) _) hB]
    push_cast; ring
  -- the period on the whole strip, by the identity theorem
  have hper' : ∀ s ∈ vstrip h, g₁ (s + (4 * π : ℝ) * I) = g₁ s + 2 * π * I := by
    have hd1 : DifferentiableOn ℂ (fun s => g₁ (s + (4 * π : ℝ) * I)) (vstrip h) :=
      hg₁d.comp (by fun_prop) fun s hs => add_mem_vstrip hs _
    have hd2 : DifferentiableOn ℂ (fun s => g₁ s + 2 * π * I) (vstrip h) := hg₁d.add_const _
    exact (hd1.analyticOnNhd isOpen_vstrip).eqOn_of_preconnected_of_eventuallyEq
      (hd2.analyticOnNhd isOpen_vstrip) convex_vstrip.isPreconnected (hδh hs₀)
      (eventually_of_mem (isOpen_vstrip.mem_nhds hs₀) hper)
  have hsub : {s : ℂ | 0 < s.re ∧ s.re < 2 * x₀} ⊆ vstrip h := fun s hs => ⟨hs.1, hs.2.trans_le hxh⟩
  refine ⟨g₁, ⟨hx, by positivity, hg₁d.mono hsub, fun s h0 h1 => hpos s (hsub ⟨h0, h1⟩),
    fun η hη => ?_, fun s h0 h1 => hper' s (hsub ⟨h0, h1⟩)⟩, δ, hδ, fun s h0 h1 => hrel s ⟨h0, h1⟩⟩
  obtain ⟨η', hη', hB⟩ := R.B_proper η hη
  obtain ⟨d, hd, hd'⟩ := N.tends η' hη'
  refine ⟨min d δ, lt_min hd hδ, fun s h0 h1 _ => ?_⟩
  have hs : s ∈ vstrip δ := ⟨h0, h1.trans_le (min_le_right _ _)⟩
  refine hB _ (hcol s hs) ?_
  rw [← Real.exp_le_exp, re_of_exp (hBexp s hs), N.g_exp s (hδh hs)]
  exact (hd' s (hδh hs) (h1.trans_le (min_le_left _ _))).2

/-- **Lemma 3.4** from the polynomial: a strip of width `h` with `L = 2π²/h`. -/
theorem lemma_3_4_of_annulus (R : Return P K E V V' Θ A B ρ) {L : ℝ} (hL : 0 < L)
    (N : Annulus K E V Θ q g (2 * π ^ 2 / L)) {w : ℂ} (hw : ‖w‖ = 1) :
    Real.log ‖deriv A w‖ ≤ (12 * π + 1) * (1 + L) := by
  have hpi := Real.pi_pos
  have hx : 0 < min 1 (π ^ 2 / L) := lt_min one_pos (by positivity)
  have hxh : 2 * min 1 (π ^ 2 / L) ≤ 2 * π ^ 2 / L := by
    rw [mul_div_assoc]; gcongr; exact min_le_right _ _
  obtain ⟨g₁, H₁, hrel⟩ := N.exists_half R hx hxh
  exact lemma_3_4 hL.le (by rw [ite_eq_right hL.ne']) (N.half R hx hxh) H₁ R.A_diff hrel hw

/-! ### Sanity check: `P = X²`, `K` the closed unit disk, `q = exp` satisfy all the hypotheses -/

end MLC.Harnack
