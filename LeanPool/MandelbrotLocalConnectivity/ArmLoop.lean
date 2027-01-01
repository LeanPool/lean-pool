/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom
public import LeanPool.MandelbrotLocalConnectivity.CenterArc
public import LeanPool.MandelbrotLocalConnectivity.LoopLength

/-! # The sides of the arm and a loop around the critical value, [Jas26b, Section 11]

Everything is at the center `c = c_H` of a satellite component in a chain. `X = ℂ \ W`, `F = fⁿ`,
`L = Lp p = log (10 p)`, `B = Bp p = exp √L`.
`e(t) = exp (2πit)` is `ex t`; the point of height `s = 2^{-d}` and external angle `ϑ` is `ψ (exp
(s + 2πiϑ))`. A constant `C` bounds the constants
of the earlier sections; all constants of this file are chosen from `C` alone, before `p`, the
component, `k`, `n`, `l`, `h`.

| paper | here |
|---|---|
| Lemma 11.1 | `Rays.lemma_11_1` |
| Lemma 11.2(a), (b) | `Rays.lemma_11_2a`, `Rays.lemma_11_2b` |
| Proposition 11.3 | `Rays.prop_11_3` |
| Lemma 11.4 | `Rays.lemma_11_4`, with the Jordan domain hypothesis in `Rays.IsCap` |
| Lemma 11.5 | `Rays.exists_Pl` and the curve `Γ_l` in `Rays.IsPl.boundary` |
| (11.2) | `Rays.gamma_near` |
| short paths do not wind | `no_winding`; the count of preimages: `Dyn.net` |
| the disks `Δ_i` | `Dyn.sep` |
| Proposition 11.6 | `Rays.prop_11_6` |

Hypotheses. ACCEPTED: `Cusp.Uniformization`, `JordanIndex` (Jordan curve theorem with winding
numbers); fields of `Dyn`, `Rays` and `Rays.Portrait` marked so
(Riemann maps and their extension, Böttcher coordinates, local connectivity of the Julia set,
plane topology of the rays); `Rays.IsCap` (Jordan, Riemann,
Carathéodory). NEW: `OuterBoundary` (the outer boundary of a finite union of balls, p. 57, plane
topology without dynamics); `Center.Data` (Section 6);
`Dyn.inj_arm` (Lemma 6.9(d)), `Dyn.disk` (Lemma 6.1(a)); `Rays.Input` (Proposition 10.7,
Proposition 9.5(a), Lemma 9.3(a)); fields `vertex_only`, `two`,
`arm_sec`, `β_f`, `fix` of `Rays.Portrait` (Lemma 5.2(a), (b)). Everything else in Section 11 is
proved.

That the structures `Dyn`, `Rays`, `Rays.Portrait` describe the center is not proved here. -/

@[expose] public section

section PartA

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate unitInterval ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section Disk

/-! ## 1. The hyperbolic distance of the unit disk -/

/-- the hyperbolic distance (curvature `-1`) of the unit disk -/
noncomputable def dd (a b : ℂ) : ℝ := Real.log ((1 + pd a b) / (1 - pd a b))

lemma mem_ball1 {u : ℂ} : u ∈ ball (0 : ℂ) 1 ↔ ‖u‖ < 1 := mem_ball_zero_iff

lemma pd_eq_φ (a b : ℂ) : ‖Pick.φ a b‖ = pd a b := by rw [Pick.φ, norm_div, pd, norm_sub_rev]

lemma ee_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 ≤ (1 + pd a b) / (1 - pd a b) := by
  have h1 := pd_lt_one ha hb
  have h2 := pd_nonneg a b
  rw [le_div_iff₀ (by linarith)]; linarith

lemma exp_dd {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Real.exp (dd a b) = (1 + pd a b) / (1 - pd a b) :=
  Real.exp_log (by linarith [ee_pos ha hb])

lemma dd_nonneg {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 ≤ dd a b :=
  Real.log_nonneg (ee_pos ha hb)

lemma dd_comm (a b : ℂ) : dd a b = dd b a := by rw [dd, dd, pd_comm]

lemma exp_dd_zero {u : ℂ} (hu : ‖u‖ < 1) : Real.exp (dd 0 u) = Pick.E u := by
  rw [exp_dd (by simp) hu, pd_zero, Pick.E]

lemma dd_self (a : ℂ) : dd a a = 0 := by simp [dd, pd]

/-- monotonicity in the pseudohyperbolic distance -/
lemma dd_le_dd {a b a' b' : ℂ} (ha' : ‖a'‖ < 1) (hb' : ‖b'‖ < 1) (h : pd a b ≤ pd a' b') :
    dd a b ≤ dd a' b' := by
  have h1 := pd_lt_one ha' hb'
  have h2 := pd_nonneg a b
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma pd_le_of_dd {a b a' b' : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ha' : ‖a'‖ < 1)
    (hb' : ‖b'‖ < 1) (h : dd a b ≤ dd a' b') : pd a b ≤ pd a' b' :=
  by
  have h1 := pd_lt_one ha' hb'
  have h2 := pd_lt_one ha hb
  have h3 := Real.exp_le_exp.2 h
  rw [exp_dd ha hb, exp_dd ha' hb', div_le_div_iff₀ (by linarith) (by linarith)] at h3
  nlinarith

/-- Schwarz–Pick -/
lemma dd_map {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1)) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    dd (F a) (F b) ≤ dd a b :=
  dd_le_dd ha hb (pd_le hF hm (mem_ball1.2 ha) (mem_ball1.2 hb))

lemma mob_neg_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖mob (-a) b‖ < 1 :=
  norm_mob_lt (by simpa using ha) hb

lemma dd_mob {a b : ℂ} : dd a b = dd 0 (mob (-a) b) := by rw [dd, dd, pd_zero, pd_eq]

lemma dd_tri {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    dd a c ≤ dd a b + dd b c :=
  by
  have hna : ‖-a‖ < 1 := by simpa using ha
  have h1 := Pick.E_tri (mob_neg_lt ha hc) (mob_neg_lt ha hb)
  rw [pd_eq_φ] at h1
  have h2 :=
    pd_le (differentiableOn_mob hna) (mapsTo_mob hna) (mem_ball1.2 hb) (mem_ball1.2 hc)
  have h3 := pd_lt_one hb hc
  have h4 := pd_nonneg (mob (-a) b) (mob (-a) c)
  have h5 : Pick.E (mob (-a) c) ≤ Pick.E (mob (-a) b) * ((1 + pd b c) / (1 - pd b c)) :=
    by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Pick.E_pos (mob_neg_lt ha hb)).le)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [← exp_dd_zero (mob_neg_lt ha hc), ← exp_dd_zero (mob_neg_lt ha hb), ← dd_mob, ←
    dd_mob, ← exp_dd hb hc, ← Real.exp_add, Real.exp_le_exp] at h5
  exact h5

/-- invariance under automorphisms -/
lemma dd_mob_mob {a x y : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    dd (mob a x) (mob a y) = dd x y :=
  by
  have hna : ‖-a‖ < 1 := by simpa using ha
  refine le_antisymm (dd_map (differentiableOn_mob ha) (mapsTo_mob ha) hx hy) ?_
  have :=
    dd_map (differentiableOn_mob hna) (mapsTo_mob hna) (norm_mob_lt ha hx)
      (norm_mob_lt ha hy)
  have e : ∀ z : ℂ, ‖z‖ < 1 → mob (-a) (mob a z) = z := fun z hz => by
    have := mob_neg_mob (a := -a) (z := z) hna hz; rwa [neg_neg] at this
  rwa [e x hx, e y hy] at this

lemma dd_eq_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : dd a b ≤ 0) : a = b := by
  have h1 := pd_le_of_dd ha hb ha ha (by rwa [dd_self])
  have h2 : pd a a = 0 := by simp [pd]
  have h3 : pd a b = 0 := le_antisymm (h2 ▸ h1) (pd_nonneg _ _)
  rw [pd, div_eq_zero_iff] at h3
  rcases h3 with h3 | h3
  · exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · have := Pick.den_ne ha hb
    exact absurd (norm_eq_zero.1 h3) this

/-- points of a radius -/
lemma dd_real {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    dd 0 (t : ℂ) = dd 0 (s : ℂ) + dd (s : ℂ) (t : ℂ) :=
  by
  have hs1 : s < 1 := by linarith
  have nt : ‖(t : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact ht
  have ns : ‖(s : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg hs]; exact hs1
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hst1 : 0 < 1 - s * t := by nlinarith
  have hst2 : 1 - s * t ≠ 0 := hst1.ne'
  have hp : pd (s : ℂ) (t : ℂ) = (t - s) / (1 - s * t) :=
    by
    rw [pd, conj_ofReal, norm_sub_rev]
    norm_cast
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hst1.le]
  apply Real.exp_injective
  rw [Real.exp_add, exp_dd_zero nt, exp_dd_zero ns, exp_dd ns nt, hp, Pick.E, Pick.E,
    norm_real, norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  have h1 : 1 - t ≠ 0 := by linarith
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 : 1 - (t - s) / (1 - s * t) ≠ 0 :=
    by
    have : 1 - (t - s) / (1 - s * t) = (1 - t) * (1 + s) / (1 - s * t) := by
      rw [eq_div_iff hst2, sub_mul, div_mul_cancel₀ _ hst2]; ring
    rw [this]; have : 0 < (1 - t) * (1 + s) := mul_pos (by linarith) (by linarith)
    positivity
  have h4 :
    (1 + (t - s) / (1 - s * t)) / (1 - (t - s) / (1 - s * t)) =
      (1 + t) * (1 - s) / ((1 - t) * (1 + s)) :=
    by
    have e1 : 1 + (t - s) / (1 - s * t) = (1 + t) * (1 - s) / (1 - s * t) := by
      rw [eq_div_iff hst2, add_mul, div_mul_cancel₀ _ hst2]; ring
    have e2 : 1 - (t - s) / (1 - s * t) = (1 - t) * (1 + s) / (1 - s * t) := by
      rw [eq_div_iff hst2, sub_mul, div_mul_cancel₀ _ hst2]; ring
    rw [e1, e2, div_div_div_cancel_right₀ hst1.ne']
  have h5 : 1 + s ≠ 0 := by linarith
  rw [h4]; field_simp

lemma pd_continuousOn : ContinuousOn (fun x : ℂ × ℂ => pd x.1 x.2) (ball 0 1 ×ˢ ball 0 1) :=
  by
  refine
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      norm_ne_zero_iff.2 (Pick.den_ne (mem_ball1.1 hx.1) (mem_ball1.1 hx.2))

lemma dd_continuousOn : ContinuousOn (fun x : ℂ × ℂ => dd x.1 x.2) (ball 0 1 ×ˢ ball 0 1) :=
  by
  have h : ∀ x ∈ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 : Set (ℂ × ℂ)), 1 - pd x.1 x.2 ≠ 0 :=
    fun x hx => by have := pd_lt_one (mem_ball1.1 hx.1) (mem_ball1.1 hx.2); linarith
  refine
    ContinuousOn.log
      ((continuousOn_const.add pd_continuousOn).div (continuousOn_const.sub pd_continuousOn)
        h)
      fun x hx => ?_
  have := ee_pos (mem_ball1.1 hx.1) (mem_ball1.1 hx.2); linarith

/-- a bounded hyperbolic distance keeps away from the circle -/
lemma norm_le_of_dd {R S : ℝ} (hR : R < 1) :
    ∃ R' < 1, ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ < 1 → dd u v ≤ S → ‖v‖ ≤ R' :=
  by
  set M := (1 + max R 0) / (1 - max R 0) * Real.exp (max S 0) with hM
  have hR0 : max R 0 < 1 := max_lt hR one_pos
  have hR1 : 0 ≤ max R 0 := le_max_right _ _
  have hM0 : 0 < M := mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)
  refine
    ⟨1 - 1 / (M + 1), by
      have : 0 < 1 / (M + 1) := by positivity
      linarith, fun u v hu hv h => ?_⟩
  have hu1 : ‖u‖ < 1 := by linarith
  have h1 := dd_tri (a := 0) (by simp) hu1 hv
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, exp_dd_zero hv, exp_dd_zero hu1] at h2
  have h3 : Pick.E u ≤ (1 + max R 0) / (1 - max R 0) := by
    rw [Pick.E, div_le_div_iff₀ (by linarith) (by linarith)];
    nlinarith [le_max_left R 0, norm_nonneg u]
  have h4 : Pick.E v ≤ M :=
    h2.trans
      (mul_le_mul h3 (Real.exp_le_exp.2 (h.trans (le_max_left _ _))) (Real.exp_pos _).le
        (div_nonneg (by linarith) (by linarith)))
  rw [Pick.E, div_le_iff₀ (by linarith)] at h4
  rw [le_sub_comm, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg v]

end Disk

section Lifts

/-! ## 2. Lifts through a universal covering -/

variable {X Y : Set ℂ} {P : ℂ → ℂ}

/-- a disk in `X` is evenly covered: a branch of the inverse through a given point -/
lemma _root_.MLC.Cusp.Univ.disk_section (h : Univ X P) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ball x r ⊆ X) {z : ℂ} (hz : ‖z‖ < 1) (hzx : P z ∈ ball x r) :
    ∃ s : ℂ → ℂ,
      DifferentiableOn ℂ s (ball x r) ∧
        MapsTo s (ball x r) (ball 0 1) ∧ (∀ y ∈ ball x r, P (s y) = y) ∧ s (P z) = z :=
  by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hin : ∀ y ∈ ball x r, (y - x) / r ∈ ball (0 : ℂ) 1 := fun y hy =>
    by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_lt_one hr, ← dist_eq_norm]
    exact hy
  have hback : ∀ y : ℂ, x + r * ((y - x) / r) = y := fun y => by field_simp; ring
  obtain ⟨F, h1, h2, h3, h4⟩ :=
    h.lift (fun t => x + r * t) (by fun_prop)
      (fun t ht =>
        hb
          (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.le]
            have := mem_ball_zero_iff.1 ht; nlinarith))
      _ (hin _ hzx) z (mem_ball1.2 hz) (hback _).symm
  refine
    ⟨fun y => F ((y - x) / r), h1.comp (by fun_prop) hin, fun y hy => h2 (hin y hy),
      fun y hy => by rw [h3 _ (hin y hy), hback], h4⟩

/-- Uniqueness of lifts, for a map that is injective near each point of the first path. -/
lemma lift_eq {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S) {q : ℂ → ℂ}
    {f g : T → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hq : ∀ t ∈ S, ∃ V, IsOpen V ∧ f t ∈ V ∧ InjOn
        q V)
    (he : ∀ t ∈ S, q (f t) = q (g t)) {t₀ : T} (ht₀ : t₀ ∈ S) (h0 : f t₀ = g t₀) : ∀ t ∈ S, f t =
        g t := by
  classical
  by_contra! hc
  obtain ⟨t₁, ht₁, hne⟩ := hc
  -- both sets are open in `S`
  have h1 : ∀ t ∈ S, f t = g t → ∀ᶠ s in 𝓝[S] t, f s = g s := fun t ht heq => by
    obtain ⟨V, hV, htV, hi⟩ := hq t ht
    filter_upwards [hf t ht (hV.mem_nhds htV), hg t ht (hV.mem_nhds (heq ▸ htV)),
        self_mem_nhdsWithin] with s h1 h2 h3
      using hi h1 h2 (he s h3)
  have h2 : ∀ t ∈ S, f t ≠ g t → ∀ᶠ s in 𝓝[S] t, f s ≠ g s := fun t ht hne =>
    ((hf t ht).prodMk_nhds (hg t ht)).eventually (isOpen_ne_fun continuous_fst continuous_snd
        |>.mem_nhds hne)
  have h3 : ∀ x ∈ S, ∀ y ∈ S, (f x = g x ↔ f y = g y) := by
    have key : IsLocallyConstant (fun x : S => (f x = g x : Prop)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨x, hx⟩
      have : ∀ᶠ s in 𝓝[S] x, (f s = g s) = (f x = g x) := by
        by_cases h : f x = g x
        · filter_upwards [h1 x hx h] with s hs; simp [hs, h]
        · filter_upwards [h2 x hx h] with s hs; simp [hs, h]
      rw [nhdsWithin_eq_map_subtypeVal hx] at this
      exact this
    intro x hx y hy
    have := isPreconnected_iff_preconnectedSpace.1 hS
    exact iff_of_eq (key.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)
  exact hne ((h3 t₀ ht₀ t₁ ht₁).1 h0)

lemma _root_.MLC.Cusp.Univ.inj_near (h : Univ X P) {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ InjOn P V :=
  by
  obtain ⟨V, h1, h2, -, h3⟩ := h.local_inj (mem_ball1.2 hu)
  exact ⟨V, h1, h2, h3⟩

/-- Path lifting. -/
lemma _root_.MLC.Cusp.Univ.path_lift (h : Univ X P) (hX : IsOpen X) {γ : I → ℂ}
    (hγ : Continuous γ) (hγX : ∀ t, γ t ∈ X) {a : ℂ} (ha : ‖a‖ < 1) (haγ : P a = γ 0) :
    ∃ δ : I → ℂ, Continuous δ ∧ (∀ t, ‖δ t‖ < 1) ∧ (∀ t, P (δ t) = γ t) ∧ δ 0 = a := by
  classical
  choose! r hr hrX using fun x (hx : x ∈ X) => Metric.isOpen_iff.1 hX x hx
  obtain ⟨t, t0, tm, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (ι := X) (c := fun x =>
      γ ⁻¹' ball x.val (r x.val)) (fun x => isOpen_ball.preimage hγ)
      (fun s _ =>
        mem_iUnion.2
          ⟨⟨γ s, hγX s⟩, show γ s ∈ ball (γ s) (r (γ s)) from mem_ball_self (hr _ (hγX s))⟩)
  have key :
    ∀ m : ℕ,
      ∃ δ : I → ℂ,
        ContinuousOn δ (Icc 0 (t m)) ∧
          (∀ s ∈ Icc 0 (t m), ‖δ s‖ < 1 ∧ P (δ s) = γ s) ∧ δ 0 = a :=
    by
    intro m
    induction m with
    | zero =>
      exact
        ⟨fun _ => a, continuousOn_const, fun s hs =>
          by
          have : s = 0 := le_antisymm (t0 ▸ hs.2) hs.1
          rw [this]; exact ⟨ha, haγ⟩, rfl⟩
    | succ m ih =>
      obtain ⟨δ, h1, h2, h3⟩ := ih
      obtain ⟨x, hx⟩ := ht m
      have hm : t m ∈ Icc 0 (t m) := ⟨bot_le, le_rfl⟩
      have hmm : t m ≤ t (m + 1) := tm m.le_succ
      obtain ⟨s, k1, k2, k3, k4⟩ :=
        h.disk_section (hr _ x.property) (hrX _ x.property) (h2 _ hm).1
          (by rw [(h2 _ hm).2]; exact hx ⟨le_rfl, hmm⟩)
      rw [(h2 _ hm).2] at k4
      refine ⟨fun u => if u ≤ t m then δ u else s (γ u), ?_, fun u hu => ?_, by simp [h3]⟩
      · have hsub : Icc 0 (t (m + 1)) = Icc 0 (t m) ∪ Icc (t m) (t (m + 1)) :=
          (Icc_union_Icc_eq_Icc bot_le hmm).symm
        rw [hsub]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact h1.congr fun u hu => ite_eq_left hu.2
        · have : ContinuousOn (fun u => s (γ u)) (Icc (t m) (t (m + 1))) :=
            k1.continuousOn.comp hγ.continuousOn hx
          refine this.congr fun u hu => ?_
          rcases eq_or_lt_of_le hu.1 with h' | h'
          · simp only [← h', le_refl, ite_true, k4]
          · exact ite_eq_right (not_le.2 h')
      · by_cases hum : u ≤ t m
        · simp only [hum, ite_true]; exact h2 u ⟨hu.1, hum⟩
        · have hu' := hx ⟨(not_le.1 hum).le, hu.2⟩
          simp only [hum, ite_false]; exact ⟨mem_ball1.1 (k2 hu'), k3 _ hu'⟩
  obtain ⟨δ, h1, h2, h3⟩ := key N
  have hu : Icc 0 (t N) = univ := by rw [hN N le_rfl]; exact eq_univ_of_forall fun s => ⟨bot_le,
      le_top⟩
  rw [hu] at h1 h2
  exact
    ⟨δ, continuousOn_univ.1 h1, fun s => (h2 s (mem_univ _)).1, fun s =>
      (h2 s (mem_univ _)).2, h3⟩

/-- Lifting a continuous map from a convex set, open or not. -/
theorem _root_.MLC.Cusp.Univ.lift_convex (h : Univ X P) (hX : IsOpen X) {K : Set ℂ}
    (hK : Convex ℝ K) {g : ℂ → ℂ} (hg : ContinuousOn g K) (hgX : MapsTo g K X) {y₀ a : ℂ}
    (hy₀ : y₀ ∈ K) (ha : ‖a‖ < 1) (hPa : P a = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G K ∧ (∀ y ∈ K, ‖G y‖ < 1) ∧ (∀ y ∈ K, P (G y) = g y) ∧ G y₀ = a :=
  by
  classical
  have hmem : ∀ x : I × K, y₀ + ((x.1 : ℝ) : ℂ) * (x.2 - y₀) ∈ K := fun x =>
    by
    have := hK hy₀ x.2.property (sub_nonneg.2 x.1.property.2) x.1.property.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hc : Continuous fun x : I × K => g (y₀ + ((x.1 : ℝ) : ℂ) * (x.2 - y₀)) :=
    hg.comp_continuous (by fun_prop) hmem
  choose δ h1 h2 h3 h4 using fun y : K =>
    h.path_lift hX (γ := fun t : I => g (y₀ + ((t : ℝ) : ℂ) * (y - y₀)))
      (hc.comp (Continuous.prodMk_left y)) (fun t => hgX (hmem (t, y))) ha
      (by simp [hPa])
        -- the covering as a local homeomorphism
  let q : ball (0 : ℂ) 1 → ℂ := fun z => P z
  have hq : IsLocalHomeomorph q :=
    by
    refine IsLocalHomeomorph.mk _ fun z => ?_
    have hs := (h.diff.analyticAt (isOpen_ball.mem_nhds z.property)).hasStrictDerivAt
    let e := (hs.hasStrictFDerivAt_equiv (h.deriv_ne z z.property)).toOpenPartialHomeomorph P
    let i :=
      (isOpen_ball (x := (0 : ℂ)) (ε :=
            1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        (Subtype.val : ball (0 : ℂ) 1 → ℂ)
    exact
      ⟨i.trans e,
        by
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
        exact ⟨mem_univ _, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _⟩,
        fun x _ => rfl⟩
  have hcont :=
    hq.continuous_lift (T2Space.isSeparatedMap _) (A := K) ⟨_, hc⟩ (g := fun x =>
      ⟨δ x.2 x.1, mem_ball1.2 (h2 _ _)⟩) (by ext x; exact h3 _ _)
      (by
        have :
          (fun y : K => (⟨δ y 0, mem_ball1.2 (h2 _ _)⟩ : ball (0 : ℂ) 1)) = fun _ =>
            ⟨a, mem_ball1.2 ha⟩ :=
          funext fun y => Subtype.ext (h4 y)
        change Continuous (fun y : K => (⟨δ y 0, mem_ball1.2 (h2 _ _)⟩ : ball (0 : ℂ) 1))
        rw [this]; exact continuous_const)
      (fun y => (h1 y).subtype_mk _)
  let G : ℂ → ℂ := fun y => if hy : y ∈ K then δ ⟨y, hy⟩ 1 else 0
  have hG : ∀ y (hy : y ∈ K), G y = δ ⟨y, hy⟩ 1 := fun y hy => dite_eq_left hy
  refine
    ⟨G, ?_, fun y hy => by rw [hG y hy]; exact h2 _ _, fun y hy => by
      rw [hG y hy, h3]
      simp, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict G = fun y => δ y 1 := funext fun y => hG y y.property
    rw [this]
    exact continuous_subtypeVal.comp (hcont.comp (Continuous.prodMk_right (1 : I)))
  · rw [hG y₀ hy₀, ← h4 ⟨y₀, hy₀⟩]
    have : (fun t : I => δ ⟨y₀, hy₀⟩ t) = fun _ => δ ⟨y₀, hy₀⟩ 0 :=
      funext fun t =>
        lift_eq (S := univ) isPreconnected_univ (q := P) (h1 _).continuousOn
          continuousOn_const (fun t _ => h.inj_near (h2 _ _))
          (fun t _ => by simp only [h3]; simp) (mem_univ 0) rfl t (mem_univ _)
    exact congrFun this 1

/-- Two universal coverings of the same domain differ by an isometry. -/
lemma transfer {P Q : ℂ → ℂ} (hP : Univ X P) (hQ : Univ X Q) {a b : ℂ} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) (hab : Q b = P a) :
    ∃ T : ℂ → ℂ,
      DifferentiableOn ℂ T (ball 0 1) ∧
        MapsTo T (ball 0 1) (ball 0 1) ∧
          (∀ z : ℂ, ‖z‖ < 1 → Q (T z) = P z) ∧
            T a = b ∧ ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dd (T x) (T y) = dd x y :=
  by
  obtain ⟨T, h1, h2, h3, h4⟩ :=
    hQ.lift P hP.diff hP.maps a (mem_ball1.2 ha) b (mem_ball1.2 hb) hab
  obtain ⟨S, k1, k2, k3, k4⟩ :=
    hP.lift Q hQ.diff hQ.maps b (mem_ball1.2 hb) a (mem_ball1.2 ha) hab.symm
  have hid : EqOn (fun z => S (T z)) (fun z => z) (ball 0 1) :=
    hP.lift_unique (F := fun z => S (T z)) (G := fun z => z) (k1.comp h1 h2)
      differentiableOn_id (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) (mem_ball1.2 ha) (by simp only [h4, k4])
  refine
    ⟨T, h1, h2, fun z hz => h3 z (mem_ball1.2 hz), h4, fun x y hx hy =>
      le_antisymm (dd_map h1 h2 hx hy) ?_⟩
  have :=
    dd_map k1 k2 (mem_ball1.1 (h2 (mem_ball1.2 hx))) (mem_ball1.1 (h2 (mem_ball1.2 hy)))
  rwa [show S (T x) = x from hid (mem_ball1.2 hx),
    show S (T y) = y from hid (mem_ball1.2 hy)] at this

/-- Composition with the covering `z ↦ z² + c`, whose critical value is a puncture. -/
lemma univ_sq {c : ℂ} {F : Set ℂ} (hc : c ∈ F) (h : Univ (pre c F)ᶜ P) :
    Univ Fᶜ fun z => P z ^ 2 + c :=
  by
  have hd : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt (fun z => P z ^ 2 + c) (2 * P z * deriv P z) z :=
    fun z hz => by
    simpa using
      ((h.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hz))).hasDerivAt.fun_pow
            2).add_const
        c
  refine
    ⟨(h.diff.pow 2).add_const c, fun z hz hz' => h.maps hz hz', fun z hz => ?_,
      fun f hf hfm a ha b hb hab => ?_⟩
  · rw [(hd z (mem_ball1.1 hz)).deriv]
    refine mul_ne_zero (mul_ne_zero two_ne_zero fun h0 => h.maps hz ?_) (h.deriv_ne z hz)
    change P z ^ 2 + c ∈ F; rw [h0]; simpa using hc
  · obtain ⟨g, h1, -, h3, h4⟩ :=
      (cov_sq c hc).lift isOpen_ball (convex_ball 0 1) hf hfm ha (mem_univ (P b)) hab
    obtain ⟨G, k1, k2, k3, k4⟩ :=
      h.lift g h1 (fun z hz hz' => hfm hz (by rw [← h3 z hz]; exact hz')) a ha b hb h4.symm
    exact ⟨G, k1, k2, fun z hz => by rw [k3 z hz, h3 z hz], k4⟩

end Lifts
end MLC.ArmLoop

end PartA

section PartB

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section Growth

/-! ## 3. The injectivity radius and the growth of the argument -/

variable {X : Set ℂ} {P : ℂ → ℂ}

lemma univ_aut (h : Univ X P) {T S : ℂ → ℂ} (hT : DifferentiableOn ℂ T (ball 0 1))
    (hTm : MapsTo T (ball 0 1) (ball 0 1)) (hS : DifferentiableOn ℂ S (ball 0 1))
    (hSm : MapsTo S (ball 0 1) (ball 0 1)) (hST : ∀ z : ℂ, ‖z‖ < 1 → S (T z) = z)
    (hTS : ∀ z : ℂ, ‖z‖ < 1 → T (S z) = z) : Univ X fun z => P (T z) :=
  by
  have hdT : ∀ z ∈ ball (0 : ℂ) 1, deriv T z ≠ 0 := fun z hz h0 =>
    by
    have h1 : HasDerivAt T (deriv T z) z :=
      (hT.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt S (deriv S (T z)) (T z) :=
      (hS.differentiableAt (isOpen_ball.mem_nhds (hTm hz))).hasDerivAt
    have h3 := h2.comp z h1
    have h4 : S ∘ T =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hST y (mem_ball1.1 hy)
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id z)
    rw [h0, mul_zero] at h5; exact zero_ne_one h5
  refine
    ⟨h.diff.comp hT hTm, h.maps.comp hTm, fun z hz => ?_, fun f hf hfm a ha b hb hab => ?_⟩
  · have h1 : HasDerivAt T (deriv T z) z :=
      (hT.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt P (deriv P (T z)) (T z) :=
      (h.diff.differentiableAt (isOpen_ball.mem_nhds (hTm hz))).hasDerivAt
    have h3 := h2.comp z h1
    rw [Function.comp_def] at h3
    rw [h3.deriv]; exact mul_ne_zero (h.deriv_ne _ (hTm hz)) (hdT z hz)
  · obtain ⟨F, h1, h2, h3, h4⟩ := h.lift f hf hfm a ha (T b) (hTm hb) hab
    exact
      ⟨fun z => S (F z), hS.comp h1 h2, hSm.comp h2, fun z hz => by
        rw [hTS _ (mem_ball1.1 (h2 hz)), h3 z hz], by
        simp only [h4, hST b (mem_ball1.1 hb)]⟩

lemma mob_mob_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have := mob_neg_mob (a := -a) (z := z) (by simpa using ha) hz; rwa [neg_neg] at this

lemma univ_mob (h : Univ X P) {a : ℂ} (ha : ‖a‖ < 1) : Univ X fun z => P (mob a z) :=
  by
  have hna : ‖-a‖ < 1 := by simpa using ha
  exact
    univ_aut h (differentiableOn_mob ha) (mapsTo_mob ha) (differentiableOn_mob hna)
      (mapsTo_mob hna) (fun z hz => mob_mob_neg ha hz) fun z hz => mob_neg_mob ha hz

lemma univ_rot (h : Univ X P) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : Univ X fun z => P (ζ * z) :=
  by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have hm : ∀ x : ℂ, ‖x‖ = 1 → MapsTo (fun z => x * z) (ball (0 : ℂ) 1) (ball 0 1) :=
    fun x hx z hz => by rw [mem_ball1] at hz ⊢; rwa [norm_mul, hx, one_mul]
  exact
    univ_aut h (by fun_prop) (hm ζ hζ) (S := fun z => ζ⁻¹ * z) (by fun_prop)
      (hm _ (by rw [norm_inv, hζ, inv_one])) (fun z _ => by field_simp) fun z _ => by
      field_simp

/-- a quadratic polynomial without zeros in the disk -/
lemma quad_lower {A B D v : ℂ} (hA : A ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ < 1 → A * z ^ 2 + B * z + D ≠ 0) (hv : ‖v‖ < 1) :
    ‖D‖ * (1 - ‖v‖) ^ 2 ≤ ‖A * v ^ 2 + B * v + D‖ :=
  by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - 4 * A * D) (n := 2) two_pos
  set r₁ := (-B + s) / (2 * A)
  set r₂ := (-B - s) / (2 * A)
  have hf : ∀ z : ℂ, A * z ^ 2 + B * z + D = A * ((z - r₁) * (z - r₂)) := fun z => by
    simp only [r₁, r₂]; field_simp; linear_combination hs
  have hr : ∀ r : ℂ, A * r ^ 2 + B * r + D = 0 → 1 ≤ ‖r‖ := fun r h0 => by
    by_contra! hc
    exact h r hc h0
  have h1 := hr r₁ (by rw [hf]; ring)
  have h2 := hr r₂ (by rw [hf]; ring)
  have h3 : D = A * (r₁ * r₂) := by have := hf 0; simp at this; linear_combination this
  have key : ∀ r : ℂ, 1 ≤ ‖r‖ → ‖r‖ * (1 - ‖v‖) ≤ ‖v - r‖ := fun r hr =>
    by
    have h4 := norm_sub_norm_le r v
    rw [norm_sub_rev] at h4
    nlinarith [norm_nonneg v]
  rw [hf, h3, norm_mul, norm_mul, norm_mul, norm_mul]
  have h5 :=
    mul_le_mul (key r₁ h1) (key r₂ h2) (mul_nonneg (norm_nonneg _) (by linarith))
      (norm_nonneg _)
  calc
    _ = ‖A‖ * (‖r₁‖ * (1 - ‖v‖) * (‖r₂‖ * (1 - ‖v‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)

/-- **(2.7)**, in the form used here: a deck transformation that moves `0` by `b` moves `v` at
least by about `|b| / E v`. -/
lemma disp (h : Univ X P) {b : ℂ} (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hPb : P b = P 0) {γ : ℂ → ℂ}
    (hγ : DifferentiableOn ℂ γ (ball 0 1))
    (hγm : MapsTo γ (ball 0 1) (ball 0 1)) (hPγ : ∀ z ∈ ball (0 : ℂ) 1, P (γ z) = P z)
        (hγ0 : γ 0 = b)
    (hiso : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, pd (γ x) (γ y) = pd x y) {v : ℂ}
        (hv : ‖v‖ < 1) :
    ‖b‖ ^ 2 * ((1 - ‖v‖ ^ 2) * (1 - ‖γ v‖ ^ 2)) ≤ Pick.E v ^ 2 * ‖v - γ v‖ ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the inverse
  obtain ⟨σ, k1, k2, k3, k4, -⟩ := h.deck (mem_ball1.2 hb) h00 hPb.symm
  have hγσ : EqOn (fun z => γ (σ z)) (fun z => z) (ball 0 1) :=
    h.lift_unique (F := fun z => γ (σ z)) (G := fun z => z) (hγ.comp k1 k2) differentiableOn_id
        (fun z hz => hγm (k2 hz))
      (fun z hz => by rw [hPγ _ (k2 hz), k3 z hz]) (mem_ball1.2 hb) (by simp only [k4, hγ0])
  set a := σ 0 with ha
  have ha1 : ‖a‖ < 1 := mem_ball1.1 (k2 h00)
  have hγa : γ a = 0 := hγσ h00
  -- `γ (mob a z) = ζ z`
  have hg : DifferentiableOn ℂ (fun z => γ (mob a z)) (ball 0 1) := hγ.comp (differentiableOn_mob
      ha1) (mapsTo_mob ha1)
  have hg0 : γ (mob a 0) = 0 := by rw [mob_zero, hγa]
  have hgn : ∀ z : ℂ, ‖z‖ < 1 → ‖γ (mob a z)‖ = ‖z‖ := fun z hz => by
    have := hiso a (mem_ball1.2 ha1) (mob a z) (mapsTo_mob ha1 (mem_ball1.2 hz))
    rwa [hγa, pd_zero, pd_eq, mob_mob_neg ha1 hz] at this
  obtain ⟨ζ, hζ1, hζ2⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hg
    (by rw [hg0]; exact ((hγm.comp (mapsTo_mob ha1))).mono_right ball_subset_closedBall)
    ⟨1 / 2, by rw [mem_ball1]; norm_num, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hg0, sub_zero, sub_zero, norm_div,
          hgn _ (by norm_num)]; norm_num⟩
  have hζ : ‖ζ‖ = 1 := by simpa using hζ1
  have hform : ∀ z : ℂ, ‖z‖ < 1 → γ (mob a z) = ζ * z := fun z hz => by
    have := hζ2 (mem_ball1.2 hz)
    simp only [hg0, sub_zero, smul_eq_mul, zero_add] at this
    rw [this, mul_comm]
  have hv' : ∀ z : ℂ, ‖z‖ < 1 → γ z = ζ * ((z - a) / (1 - conj a * z)) := fun z hz => by
    have := hform (mob (-a) z) (mob_neg_lt ha1 hz)
    rw [mob_neg_mob ha1 hz] at this
    rw [this, mob, map_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hab : b = -(ζ * a) := by rw [← hγ0, hv' 0 (by simp)]; simp
  have ha0 : a ≠ 0 := fun h0 => hb0 (by rw [hab, h0]; simp)
  have hnab : ‖b‖ = ‖a‖ := by rw [hab, norm_neg, norm_mul, hζ, one_mul]
  -- no fixed points
  have hQ : ∀ z : ℂ, ‖z‖ < 1 → conj a * z ^ 2 + (ζ - 1) * z + -(ζ * a) ≠ 0 := fun z hz h0 => by
    have h1 := Pick.den_ne ha1 hz
    have h2 : γ z = z := by
      rw [hv' z hz, ← mul_div_assoc, div_eq_iff h1]; linear_combination h0
    have h3 := h.lift_unique (G := fun z => z) hγ differentiableOn_id hγm (fun z hz => hPγ z hz)
        (mem_ball1.2 hz) h2 h00
    exact hb0 (hγ0 ▸ h3)
  have hq : ‖-(ζ * a)‖ * (1 - ‖v‖) ^ 2 ≤ ‖conj a * v ^ 2 + (ζ - 1) * v + -(ζ * a)‖ :=
    quad_lower ((map_ne_zero _).2 ha0) hQ hv
  have hd := Pick.den_ne ha1 hv
  have hdiff : (v - γ v) * (1 - conj a * v) = -(conj a * v ^ 2 + (ζ - 1) * v + -(ζ * a)) := by
    have e : γ v * (1 - conj a * v) = ζ * (v - a) := by rw [hv' v hv, mul_assoc, div_mul_cancel₀ _
        hd]
    linear_combination -e
  have h1 : ‖v - γ v‖ * ‖1 - conj a * v‖ = ‖conj a * v ^ 2 + (ζ - 1) * v + -(ζ * a)‖ :=
      by rw [← norm_mul, hdiff, norm_neg]
  have h2 : (1 - ‖γ v‖ ^ 2) * ‖1 - conj a * v‖ ^ 2 = (1 - ‖v‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
    have := Pick.φ_sq ha1 hv
    rw [hv' v hv, norm_mul, hζ, one_mul, ← Pick.φ, this, div_mul_cancel₀ _ (by positivity)]
  rw [norm_neg, norm_mul, hζ, one_mul] at hq
  have hn := norm_pos_iff.2 hd
  have hv0 := norm_nonneg v
  have h3 : 0 < 1 - ‖v‖ := by linarith
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ‖1 - conj a * v‖ ^ 2)
  have h4 : (‖a‖ * (1 - ‖v‖) ^ 2) ^ 2 ≤ (‖v - γ v‖ * ‖1 - conj a * v‖) ^ 2 := by rw [h1]; gcongr
  have h5 : Pick.E v ^ 2 * (1 - ‖v‖) ^ 4 = (1 - ‖v‖ ^ 2) ^ 2 := by rw [Pick.E]; field_simp; ring
  have hE : 0 < Pick.E v := Pick.E_pos hv
  calc _ = ‖a‖ ^ 2 * (1 - ‖v‖ ^ 2) * ((1 - ‖γ v‖ ^ 2) * ‖1 - conj a * v‖ ^ 2) := by rw [hnab]; ring
    _ = ‖a‖ ^ 2 * (1 - ‖v‖ ^ 2) ^ 2 * (1 - ‖a‖ ^ 2) := by rw [h2]; ring
    _ ≤ ‖a‖ ^ 2 * (1 - ‖v‖ ^ 2) ^ 2 * 1 := by gcongr; nlinarith [norm_nonneg a]
    _ = Pick.E v ^ 2 * (‖a‖ * (1 - ‖v‖) ^ 2) ^ 2 := by rw [mul_one, ← h5]; ring
    _ ≤ Pick.E v ^ 2 * (‖v - γ v‖ * ‖1 - conj a * v‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- The injectivity radius of `X` at `z` is at least `ρ`. -/
def Inj (X : Set ℂ) (z : ℂ) (ρ : ℝ) : Prop :=
  ∀ P : ℂ → ℂ, Univ X P → P 0 = z → InjOn P {u | ‖u‖ < 1 ∧ dd 0 u < ρ}

lemma Inj.ball {ρ : ℝ} (h : Inj X (P 0) (ρ := ρ)) (hP : Univ X P) (hρ : ρ ≤ 1) :
    InjOn P (ball 0 (ρ / 4)) :=
  by
  refine (h P hP rfl).mono fun u hu => ?_
  have hu' := mem_ball_zero_iff.1 hu
  have h0 := norm_nonneg u
  have h1 : ‖u‖ < 1 := by linarith
  refine ⟨h1, ?_⟩
  rw [← Real.exp_lt_exp, exp_dd_zero h1]
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp ρ)
  rw [Pick.E, div_lt_iff₀ (by linarith)]; nlinarith

/-- the embedded disk at a point at distance `log (E v)` from the base point -/
lemma inj_at (hP : Univ X P) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hi : InjOn P (ball 0 r))
    {v : ℂ} (hv : ‖v‖ < 1) : InjOn (fun z => P (mob v z)) (ball 0 (r / (4 * Pick.E v))) :=
  by
  have hE1 : 1 ≤ Pick.E v := by rw [Pick.E, le_div_iff₀ (by linarith)]; linarith [norm_nonneg v]
  set s := r / (4 * Pick.E v) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 4 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  intro x hx y hy hxy
  have hx' := mem_ball_zero_iff.1 hx
  have hy' := mem_ball_zero_iff.1 hy
  have hx1 : ‖x‖ < 1 := by linarith
  have hy1 : ‖y‖ < 1 := by linarith
  have mx := mapsTo_mob hv (mem_ball1.2 hx1)
  have my := mapsTo_mob hv (mem_ball1.2 hy1)
  obtain ⟨γ, h1, h2, h3, h4, -, h6⟩ := hP.deck mx my hxy.symm
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hb0 : γ 0 = 0
  · -- the identity
    have h5 :=
      hP.lift_unique (G := fun z => z) h1 differentiableOn_id h2 (fun z hz => h3 z hz) h00
        hb0 mx
    have h7 : mob v x = mob v y := by rw [← h4]; exact h5.symm
    rw [← mob_mob_neg hv hx1, h7, mob_mob_neg hv hy1]
  · exfalso
    have hb := mem_ball1.1 (h2 h00)
    have hbr : r ≤ ‖γ 0‖ := by
      by_contra! hc
      exact hb0 (hi (mem_ball_zero_iff.2 hc) (mem_ball_self hr0) (h3 0 h00))
    have hd := disp hP hb hb0 (h3 0 h00) h1 h2 h3 rfl h6 hv
    have hγv :=
      mem_ball1.1
        (h2 (mem_ball1.2 hv))
          -- `pd v (γ v)` is small
    have ht := dd_tri hv (mem_ball1.1 my) hγv
    have e1 : dd v (mob v y) = dd 0 y := by
      have := dd_mob_mob hv (x := 0) (y := y) (by simp) hy1; rwa [mob_zero] at this
    have e2 : dd (mob v y) (γ v) = dd 0 x :=
      by
      rw [← h4, dd_comm, dd, h6 v (mem_ball1.2 hv) _ mx, ← dd]
      have := dd_mob_mob hv (x := 0) (y := x) (by simp) hx1; rwa [mob_zero] at this
    have es : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hs0.le]
    have hs' : ‖(s : ℂ)‖ < 1 := by rw [es]; linarith
    have e3 : ∀ z : ℂ, ‖z‖ < s → dd 0 z ≤ dd 0 (s : ℂ) := fun z hz =>
      dd_le_dd (by simp) hs' (by rw [pd_zero, pd_zero, es]; exact hz.le)
    have h5 : dd v (γ v) ≤ dd 0 (s : ℂ) + dd 0 (s : ℂ) := by
      rw [e1, e2] at ht
      linarith [e3 x hx', e3 y hy']
    have h7 := Real.exp_le_exp.2 h5
    rw [Real.exp_add, exp_dd hv hγv, exp_dd (by simp) hs', pd_zero, es] at h7
    set q := pd v (γ v) with hq
    have hq0 : 0 ≤ q := pd_nonneg _ _
    have hq1 : q < 1 := pd_lt_one hv hγv
    have h8 : q * (1 + s ^ 2) ≤ 2 * s :=
      by
      rw [div_mul_div_comm,
        div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))] at h7
      nlinarith
    have h9 : q ^ 2 * (1 - s ^ 2) ^ 2 ≤ (2 * s) ^ 2 * (1 - q ^ 2) :=
      by
      have : (q * (1 + s ^ 2)) ^ 2 ≤ (2 * s) ^ 2 := by gcongr
      nlinarith
        -- in terms of `v - γ v`
    have hden := norm_pos_iff.2 (Pick.den_ne hv hγv)
    have h10 : q ^ 2 * ‖1 - conj v * γ v‖ ^ 2 = ‖v - γ v‖ ^ 2 := by
      rw [hq, pd, div_pow, div_mul_cancel₀ _ (by positivity)]
    have h11 := Pick.sq_one_sub v (γ v)
    rw [norm_sub_rev (γ v) v] at h11
    have h12 :
      ‖v - γ v‖ ^ 2 * (1 - s ^ 2) ^ 2 ≤ (2 * s) ^ 2 * ((1 - ‖v‖ ^ 2) * (1 - ‖γ v‖ ^ 2)) :=
      by
      have h13 : (1 - q ^ 2) * ‖1 - conj v * γ v‖ ^ 2 = (1 - ‖v‖ ^ 2) * (1 - ‖γ v‖ ^ 2) :=
        by rw [sub_mul, h10, h11]; ring
      rw [← h10, ← h13]
      have := mul_le_mul_of_nonneg_right h9 (sq_nonneg ‖1 - conj v * γ v‖)
      linarith
    have hpos : 0 < (1 - ‖v‖ ^ 2) * (1 - ‖γ v‖ ^ 2) := mul_pos (Pick.pos hv) (Pick.pos hγv)
    set Z := (1 - ‖v‖ ^ 2) * (1 - ‖γ v‖ ^ 2) with hZ
    have h14 : r ^ 2 * Z ≤ Pick.E v ^ 2 * ‖v - γ v‖ ^ 2 := le_trans (by gcongr) hd
    have h15 : Pick.E v * (4 * s) = r := by rw [hs]; field_simp
    have h16 : (4 * s) ^ 2 * Z ≤ ‖v - γ v‖ ^ 2 :=
      by
      rw [← h15, mul_pow, mul_assoc] at h14
      exact le_of_mul_le_mul_left h14 (by positivity)
    have h17 : (15 / 16 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
    have h18 : (4 * s) ^ 2 * Z * (15 / 16) ^ 2 ≤ (2 * s) ^ 2 * Z :=
      by
      refine le_trans ?_ h12
      gcongr
    have e4 := mul_pos (pow_pos hs0 2) hpos
    have e5 : (4 * s) ^ 2 * Z * (15 / 16) ^ 2 = 225 / 16 * (s ^ 2 * Z) := by ring
    have e6 : (2 * s) ^ 2 * Z = 4 * (s ^ 2 * Z) := by ring
    linarith

/-- Koebe's quarter theorem at a point with an embedded disk; `w` is omitted. -/
lemma rate (hP : Univ X P) {w : ℂ} (hw : w ∉ X) {v : ℂ} (hv : ‖v‖ < 1) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hi : InjOn (fun z => P (mob v z)) (ball 0 s)) :
    s * (‖deriv P v‖ * (1 - ‖v‖ ^ 2)) / 4 ≤ ‖P v - w‖ :=
  by
  have hd : HasDerivAt (fun z => P (mob v z)) (deriv P v * ((1 - ‖v‖ ^ 2 : ℝ) : ℂ)) 0 :=
    by
    refine HasDerivAt.comp (h₂ := P) 0 ?_ (hasDerivAt_mob v)
    rw [mob_zero];
    exact (hP.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hv))).hasDerivAt
  have h1 := quarter' hs0 (((univ_mob hP hv).diff).mono (ball_subset_ball hs1)) hi
  simp only [mob_zero] at h1
  rw [hd.deriv, norm_mul, norm_real, Real.norm_of_nonneg (Pick.pos hv).le] at h1
  by_contra! hc
  obtain ⟨z, hz, hzw⟩ :=
    h1 (show w ∈ ball (P v) _ by rw [mem_ball, dist_comm, dist_eq_norm]; exact hc)
  exact hw (hzw ▸ (univ_mob hP hv).maps (ball_subset_ball hs1 hz))

/-- A branch of `log (P - w)`. -/
lemma exists_logP (hP : Univ X P) {w : ℂ} (hw : w ∉ X) :
    ∃ Φ : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 → HasDerivAt Φ (deriv P z / (P z - w)) z) ∧
        ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z - w :=
  by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, P z - w ≠ 0 := fun z hz h =>
    hw (sub_eq_zero.1 h ▸ hP.maps hz)
  obtain ⟨l, -, h1, h2⟩ := Koebe.exists_log (hP.diff.sub_const w) hne
  have h0 := hne 0 (mem_ball_self one_pos)
  refine ⟨fun z => l z + log (P 0 - w), fun z hz => ?_, fun z hz => ?_⟩
  · have := (h1 z (mem_ball1.2 hz)).add_const (log (P 0 - w))
    rwa [deriv_sub_const] at this
  · rw [exp_add, h2 z (mem_ball1.2 hz), exp_log h0, div_mul_cancel₀ _ h0]

/--
**The growth of the argument**, [Jas26b, p. 55]: a path of length `s` from a point at which the
injectivity radius is
bounded below changes the logarithm of `P - w` at most by `C e^s`. -/
theorem log_growth (hP : Univ X P) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hi : InjOn P (ball 0 r)) {w : ℂ} (hw : w ∉ X) {Φ : ℂ → ℂ}
    (hΦ : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt Φ (deriv P z / (P z - w)) z) {u : ℂ}
    (hu : ‖u‖ < 1) : ‖Φ u - Φ 0‖ ≤ 16 / r * Pick.E u :=
  by
  have hu0 := norm_nonneg u
  have hbound : ∀ v : ℂ, ‖v‖ < 1 → ‖deriv P v / (P v - w)‖ ≤ 16 / r / (1 - ‖v‖) ^ 2 :=
    fun v hv =>
    by
    have hE1 : 1 ≤ Pick.E v := by
      rw [Pick.E, le_div_iff₀ (by linarith)]
      linarith [norm_nonneg v]
    have h1 := rate hP hw hv (s := r / (4 * Pick.E v)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith) (inj_at hP hr0 hr1 hi hv)
    have h2 : 0 < ‖P v - w‖ :=
      norm_pos_iff.2 fun h => hw (sub_eq_zero.1 h ▸ hP.maps (mem_ball1.2 hv))
    have h3 : 0 < 1 - ‖v‖ := by linarith
    have h4 :
      r / (4 * Pick.E v) * (‖deriv P v‖ * (1 - ‖v‖ ^ 2)) / 4 =
        r * (1 - ‖v‖) ^ 2 / 16 * ‖deriv P v‖ :=
      by rw [Pick.E]; have := norm_nonneg v; field_simp; ring
    rw [h4] at h1
    rw [norm_div, div_div, div_le_div_iff₀ h2 (by positivity)]
    linarith
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * u‖ = t * ‖u‖ ∧ ‖(t : ℂ) * u‖ < 1 := fun t ht =>
    by
    have : ‖(t : ℂ) * u‖ = t * ‖u‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact ⟨this, by rw [this]; nlinarith [ht.1, ht.2]⟩
  have hd :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Φ (t * u) - Φ 0) (deriv P (t * u) / (P (t * u) - w) * u) t :=
    fun t ht =>
    by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const u
    exact ((hΦ _ (hin t ht).2).comp t h1).sub_const _
  have hB :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => 16 / r * (1 / (1 - t * ‖u‖)))
        (16 / r * (‖u‖ / (1 - t * ‖u‖) ^ 2)) t :=
    fun t ht =>
    by
    have hne : 1 - t * ‖u‖ ≠ 0 := by
      have := (hin t ht).2; rw [(hin t ht).1] at this
      linarith
    have h1 := (((hasDerivAt_id' t).mul_const ‖u‖).const_sub 1).fun_inv hne
    simp only [one_mul, neg_neg] at h1
    simpa [one_div] using h1.const_mul (16 / r)
  have key :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t : ℝ => Φ (t * u) - Φ 0)
      (a := 0) (b := 1) (f' := fun t => deriv P (t * u) / (P (t * u) - w) * u) (B :=
      fun t : ℝ => 16 / r * (1 / (1 - t * ‖u‖))) (B' := fun t =>
      16 / r * (‖u‖ / (1 - t * ‖u‖) ^ 2))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by
        simp only [ofReal_zero, zero_mul, sub_self, norm_zero, sub_zero, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, mul_one]
        positivity)
      (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by
        have h1 := hbound _ (hin t (Ico_subset_Icc_self ht)).2
        rw [(hin t (Ico_subset_Icc_self ht)).1] at h1
        rw [norm_mul]
        calc
          _ ≤ 16 / r / (1 - t * ‖u‖) ^ 2 * ‖u‖ := by gcongr
          _ = _ := by ring)
      (right_mem_Icc.2 zero_le_one)
  simp only [ofReal_one, one_mul] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Pick.E]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end Growth
end MLC.ArmLoop

end PartB

section PartC

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section Winding

/-! ## 4. Winding numbers -/

lemma exp_inj_near (z : ℂ) : ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn exp V :=
  by
  have h1 :=
    ((hasStrictDerivAt_exp z).hasStrictFDerivAt_equiv
        (exp_ne_zero z)).eventually_left_inverse
  obtain ⟨V, hV, hVo, hz⟩ := _root_.eventually_nhds_iff.1 h1
  exact ⟨V, hVo, hz, fun x hx y hy hxy => by rw [← hV x hx, ← hV y hy, hxy]⟩

/-- Two branches of a logarithm differ by a constant. -/
lemma log_unique {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S)
    {L₁ L₂ : T → ℂ} (h₁ : ContinuousOn L₁ S) (h₂ : ContinuousOn L₂ S)
    (he : ∀ t ∈ S, exp (L₁ t) = exp (L₂ t)) {x y : T} (hx : x ∈ S) (hy : y ∈ S) :
    L₁ y - L₁ x = L₂ y - L₂ x :=
  by
  have h0 : exp (L₁ x - L₂ x) = 1 := by rw [exp_sub, he x hx, div_self (exp_ne_zero _)]
  have :=
    lift_eq hS (q := exp) h₁ (g := fun t => L₂ t + (L₁ x - L₂ x))
      (h₂.add continuousOn_const) (fun t _ => exp_inj_near _)
      (fun t ht => by rw [exp_add, h0, mul_one, he t ht]) hx (by ring) y hy
  rw [this]; ring

lemma two_pi_le {z : ℂ} (h : exp z = 1) (h0 : z ≠ 0) : 2 * π ≤ ‖z‖ :=
  by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
  have hm0 : m ≠ 0 := fun h => h0 (by rw [hm, h]; simp)
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have h2 : ‖z‖ = |(m : ℝ)| * (2 * π) :=
    by
    rw [hm, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [h2]; nlinarith [Real.pi_pos]

lemma simply_univ : IsSimplyConnected (univ : Set ℝ) := by
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  unfold IsSimplyConnected; infer_instance

lemma exists_log_path {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {q : ℂ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q :=
  by
  set g : ℝ → ℂ := IccExtend (zero_le_one' ℝ) ((Icc 0 1).domRestrict J) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.1 hJ).Icc_extend'
  have hge : ∀ t ∈ Icc (0 : ℝ) 1, g t = J t := fun t ht => IccExtend_of_mem _ _ ht
  have hne : ∀ t, g t - q ≠ 0 := fun t => sub_ne_zero.2 (hq _ (projIcc 0 1 zero_le_one t).property)
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ) (U := univ) simply_univ isOpen_univ
      (g := fun t => g t - q) (by fun_prop) (by rintro ⟨t, -, ht⟩; exact hne t ht)
  exact ⟨L, h1.mono (subset_univ _), fun t ht => by rw [← hge t ht]; exact h2 (mem_univ t)⟩

/-- The winding number about `q` of a closed path `J` on `[0, 1]` that omits `q`. -/
noncomputable def wind (J : ℝ → ℂ) (q : ℂ) : ℂ :=
  open Classical in
    if h :
        ∃ L : ℝ → ℂ,
          ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q then
      (h.choose 1 - h.choose 0) / (2 * π * I)
    else 0

lemma wind_eq {J : ℝ → ℂ} {q : ℂ} {L : ℝ → ℂ} (h1 : ContinuousOn L (Icc 0 1))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q) : L 1 - L 0 = 2 * π * I * wind J q :=
  by
  have h :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - q :=
    ⟨L, h1, h2⟩
  rw [wind, dite_eq_left h, mul_div_cancel₀ _ two_pi_I_ne_zero]
  exact
    log_unique isPreconnected_Icc h1 h.choose_spec.1
      (fun t ht => by rw [h2 t ht, h.choose_spec.2 t ht]) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)

/--
**Jordan curve theorem with winding numbers.** PROVED (`PlaneRest.jordanIndex`; textbook): the
winding numbers of a simple closed curve about the
points off the curve are all `0` or `1`, or all `0` or `-1`. -/
def JordanIndex : Prop :=
  ∀ J : ℝ → ℂ,
    ContinuousOn J (Icc 0 1) →
      J 0 = J 1 →
        InjOn J (Ico 0 1) →
          ∃ ε : ℂ,
            (ε = 1 ∨ ε = -1) ∧
              ∀ q : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) → wind J q = 0 ∨ wind J q = ε

/-- the winding number is locally constant off the curve -/
lemma wind_const {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {S : Set ℂ}
    (hS : IsPreconnected S)
    (hd : ∀ q ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : wind J x =
        wind J y := by
  have hloc : ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, wind J q' = wind J q := fun q hq => by
    have hc : IsCompact (J '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hJ
    have hq' : q ∉ J '' Icc 0 1 := by rintro ⟨t, ht, h⟩; exact hd q hq t ht h
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl q hq'
    have hfar : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖J t - q‖ := fun t ht => by
      by_contra! h
      exact hb (by rwa [mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
    obtain ⟨L, h1, h2⟩ := exists_log_path hJ (hd q hq)
    filter_upwards [ball_mem_nhds q hδ] with q' hq'
    rw [mem_ball, dist_eq_norm] at hq'
    -- `log (1 - (q' - q) / (J - q))`
    have hs : ∀ t ∈ Icc (0 : ℝ) 1, J t - q ≠ 0 ∧ 1 - (q' - q) / (J t - q) ∈ slitPlane :=
        fun t ht => by
      have h3 := hfar t ht
      refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
      have h4 : ‖(q' - q) / (J t - q)‖ < 1 := by rw [norm_div, div_lt_one (by linarith)]; linarith
      left
      have := re_le_norm ((q' - q) / (J t - q))
      rw [sub_re, one_re]; linarith
    have h5 : ContinuousOn (fun t => L t + log (1 - (q' - q) / (J t - q))) (Icc 0 1) := by
      have k1 : ContinuousOn (fun t => J t - q) (Icc 0 1) := hJ.sub continuousOn_const
      have k2 : ContinuousOn (fun t => (q' - q) / (J t - q)) (Icc 0 1) :=
        ContinuousOn.div (f := fun _ => q' - q) continuousOn_const k1 fun t ht => (hs t ht).1
      have k3 : ContinuousOn (fun t => 1 - (q' - q) / (J t - q)) (Icc 0 1) :=
        ContinuousOn.sub (f := fun _ => (1 : ℂ)) continuousOn_const k2
      exact h1.add (ContinuousOn.clog k3 fun t ht => (hs t ht).2)
    have h8 : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t + log (1 - (q' - q) / (J t - q))) = J t - q' :=
        fun t ht => by
      rw [exp_add, exp_log (slitPlane_ne_zero (hs t ht).2), h2 t ht, mul_sub, mul_div_cancel₀ _
          (hs t ht).1]; ring
    have h6 := wind_eq (J := J) (q := q') (L := fun t => L t + log (1 - (q' - q) / (J t - q))) h5 h8
    have h7 := wind_eq h1 h2
    simp only [h01] at h6
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [← h6, ← h7]; ring
  have key : IsLocallyConstant fun q : S => wind J q := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨q, hq⟩
    have := (hloc q hq).filter_mono (nhdsWithin_le_nhds (s := S))
    rw [nhdsWithin_eq_map_subtypeVal hq] at this
    exact this
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact key.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/--
**Argument principle** for a polynomial along a path: the logarithm of `R ∘ J` is the sum of those
of `J - r`.
-/
lemma log_poly {R : Polynomial ℂ} (hR : R ≠ 0) {J : ℝ → ℂ} {L : ℂ → ℝ → ℂ}
    (hL :
      ∀ r ∈ R.roots,
        ContinuousOn (L r) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L r t) = J t - r)
    {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (hΨe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Ψ t) = R.eval (J t)) :
    Ψ 1 - Ψ 0 = ∑ r ∈ R.roots.toFinset, (R.roots.count r : ℂ) * (L r 1 - L r 0) := by
  classical
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hR
  have hev :
    ∀ z, R.eval z = R.leadingCoeff * ∏ r ∈ R.roots.toFinset, (z - r) ^ R.roots.count r :=
    fun z => by
    conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Finset.prod_multiset_map_count]
    simp
  have h1 :=
    log_unique (S := Icc (0 : ℝ) 1) isPreconnected_Icc hΨ (L₂ := fun t =>
      log R.leadingCoeff + ∑ r ∈ R.roots.toFinset, (R.roots.count r : ℂ) * L r t)
      (continuousOn_const.add
        (continuousOn_finsetSum _ fun r hr =>
          continuousOn_const.mul (hL r (Multiset.mem_toFinset.1 hr)).1))
      (fun t ht => by
        rw [hΨe t ht, hev, exp_add, exp_log hlc, exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [exp_natCast_mul, (hL r (Multiset.mem_toFinset.1 hr)).2 t ht])
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [h1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/--
[Jas26b, p. 56]: a Jordan curve that surrounds `w` is mapped by `q` to a curve that winds at least
`M` times about `q w = w`,
if `q - w` vanishes at `w` to the order `M`. -/
lemma jordan_contra (hJI : JordanIndex) {q : Polynomial ℂ} {w : ℂ} {M : ℕ}
    (hq : q - Polynomial.C w ≠ 0) (hM : M ≤ (q - Polynomial.C w).rootMultiplicity w)
    (hM0 : 0 < M) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1)
    (hinj : InjOn J (Ico 0 1)) (hav : ∀ t ∈ Icc (0 : ℝ) 1, q.eval (J t) ≠ w)
    (hw : wind J w ≠ 0) {Ψ : ℝ → ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (hΨe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Ψ t) = q.eval (J t) - w)
    (hb : ‖Ψ 1 - Ψ 0‖ < 2 * π * M) : False := by
  classical
  obtain ⟨ε, hε, hind⟩ := hJI J hJ h01 hinj
  set R := q - Polynomial.C w with hRdef
  have hRe : ∀ z, R.eval z = q.eval z - w := fun z => by simp [hRdef]
  have hoff : ∀ r ∈ R.roots, ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ r := fun r hr t ht h =>
    by
    have := (Polynomial.mem_roots hq).1 hr
    rw [Polynomial.IsRoot, hRe, ← h] at this
    exact hav t ht (sub_eq_zero.1 this)
  have hwr : w ∈ R.roots := by
    rw [Polynomial.mem_roots hq, ← Polynomial.rootMultiplicity_pos hq]; omega
  choose! L hL using fun r (hr : r ∈ R.roots) => exists_log_path hJ (hoff r hr)
  have h1 := log_poly hq hL hΨ (fun t ht => by rw [hΨe t ht, hRe])
  have hr : ∀ r ∈ R.roots, ∃ e : ℕ, wind J r = e * ε := fun r hr =>
    by
    rcases hind r (hoff r hr) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose! e he using hr
  have hew : e w = 1 :=
    by
    have h2 := (hind w (hoff w hwr)).resolve_left hw
    have h3 := he w hwr
    have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
    rw [h2] at h3
    have : (e w : ℂ) = 1 := mul_right_cancel₀ hε0 (by rw [one_mul]; exact h3.symm)
    exact_mod_cast this
  have h2 :
    Ψ 1 - Ψ 0 = 2 * π * I * ε * ((∑ r ∈ R.roots.toFinset, R.roots.count r * e r : ℕ) : ℂ) :=
    by
    rw [h1]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Multiset.mem_toFinset.1 hr
    rw [wind_eq (hL r hr').1 (hL r hr').2, he r hr']; ring
  have h3 : M ≤ ∑ r ∈ R.roots.toFinset, R.roots.count r * e r :=
    by
    refine
      le_trans ?_
        (Finset.single_le_sum (f := fun r => R.roots.count r * e r)
          (fun _ _ => Nat.zero_le _) (Multiset.mem_toFinset.2 hwr))
    simp only [hew, mul_one, Polynomial.count_roots]; exact hM
  have hεn : ‖ε‖ = 1 := by rcases hε with h | h <;> simp [h]
  rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, hεn, norm_I, norm_natCast, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two, mul_one, mul_one] at hb
  have h4 : (M : ℝ) ≤ ((∑ r ∈ R.roots.toFinset, R.roots.count r * e r : ℕ) : ℝ) := by
    exact_mod_cast h3
  have := Real.pi_pos
  nlinarith

end Winding
end MLC.ArmLoop

end PartC

section PartD

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section Short

/-! ## 5. Short paths between points of `Σ_h` do not wind -/

/--
`Σ₀` in the internal coordinate: the circle `|b| = 1/2` and the part `1/2 ≤ b ≤ 1` of the arm.
-/
def S₀ : Set ℂ :=
  {b | ‖b‖ = 1 / 2 ∨ ∃ t ∈ Icc (1 / 2 : ℝ) 1, b = t}

lemma S₀_norm {b : ℂ} (hb : b ∈ S₀) : 1 / 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 1 := by
  rcases hb with h | ⟨t, ht, rfl⟩
  · rw [h]; norm_num
  · rw [norm_real, Real.norm_of_nonneg (by linarith [ht.1])]; exact ht

lemma isCompact_S₀ : IsCompact S₀ := by
  have : S₀ = sphere (0 : ℂ) (1 / 2) ∪ (fun t : ℝ => (t : ℂ)) '' Icc (1 / 2) 1 := by
    ext b; simp only [S₀, mem_ofPred_eq, mem_union, mem_sphere_zero_iff_norm, mem_image]
    refine or_congr Iff.rfl ⟨fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩, fun ⟨t, h, e⟩ => ⟨t, h, e.symm⟩⟩
  rw [this]; exact (isCompact_sphere _ _).union (isCompact_Icc.image continuous_ofReal)

/--
`Σ_h` in the internal coordinate, `M = 2^h`: the circle `|b| = (1/2)^{1/M}` and the `M` spokes.
-/
def Sh (M : ℕ) : Set ℂ :=
  {b | b ^ M ∈ S₀}

lemma Sh_norm {M : ℕ} (hM : 0 < M) {b : ℂ} (hb : b ∈ Sh M) : ‖b‖ ≤ 1 ∧ b ≠ 0 := by
  have h := S₀_norm hb
  rw [norm_pow] at h
  refine ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 h.2, fun h0 => ?_⟩
  rw [h0, norm_zero, zero_pow hM.ne'] at h; linarith [h.1]

lemma isCompact_Sh {M : ℕ} (hM : 0 < M) : IsCompact (Sh M) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isCompact_S₀.isClosed.preimage (continuous_pow M)) fun _ hb =>
    mem_closedBall_zero_iff.2 (Sh_norm hM hb).1

/-- points of the radii to the points of `Σ_h` -/
lemma radius_Sh {M : ℕ} {c : ℂ} (hc : c ∈ Sh M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x : ℂ) * c ∈ Sh M ∨ ‖(x : ℂ) * c‖ ^ M < 1 / 2 :=
  by
  have h1 := pow_le_one₀ (n := M) hx.1 hx.2
  have h2 := pow_nonneg hx.1 M
  have h3 : ((x : ℂ) * c) ^ M = ((x ^ M : ℝ) : ℂ) * c ^ M := by rw [mul_pow, ofReal_pow]
  have h4 : ‖(x : ℂ) * c‖ ^ M = x ^ M * ‖c ^ M‖ := by
    rw [← norm_pow, h3, norm_mul, norm_real, Real.norm_of_nonneg h2]
  rcases hc with h | ⟨t, ht, h⟩
  · rcases eq_or_lt_of_le h1 with h5 | h5
    · left; left; rw [h3, h5]; simp [h]
    · right; rw [h4, h]; linarith
  · rw [h] at h3 h4
    rcases le_or_gt (1 / 2) (x ^ M * t) with h5 | h5
    · left; right;
      exact ⟨x ^ M * t, ⟨h5, by nlinarith [ht.1, ht.2]⟩, by rw [h3]; push_cast; ring⟩
    · right; rw [h4, norm_real, Real.norm_of_nonneg (by linarith [ht.1])]; exact h5

/-- The closing path from `b'` to `b`, along a radius or along two radii. -/
lemma exists_closing {b b' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) (hne : b ≠ b') :
    ∃ κ : ℝ → ℂ,
      Continuous κ ∧
        κ 0 = b' ∧
          κ 1 = b ∧
            InjOn κ (Icc 0 1) ∧
              ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, κ t = x * b ∨ κ t = x * b' :=
  by
  by_cases h : ∃ x : ℝ, 0 < x ∧ b' = x * b
  · obtain ⟨x, hx, rfl⟩ := h
    have hx1 : x ≠ 1 := fun h => hne (by simp [h])
    refine
      ⟨fun t => (((1 - t) * x + t : ℝ) : ℂ) * b, by fun_prop, by simp, by simp,
        fun s hs t ht hst => ?_, fun t ht => ?_⟩
    · have h1 := mul_right_cancel₀ hb hst
      have h2 : (1 - s) * x + s = (1 - t) * x + t := by exact_mod_cast h1
      have h3 : (s - t) * (1 - x) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exact absurd (by linarith) hx1
    · have h1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx.le
      rcases le_or_gt x 1 with h2 | h2
      · exact ⟨(1 - t) * x + t, ⟨by linarith [ht.1], by nlinarith [ht.1, ht.2]⟩, Or.inl rfl⟩
      · refine
          ⟨(1 - t) + t / x, ⟨by have := div_nonneg ht.1 hx.le; linarith [ht.2], ?_⟩,
            Or.inr ?_⟩
        · have : t / x ≤ t := div_le_self ht.1 h2.le
          linarith
        · have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
          push_cast; field_simp
  · push Not at h
    refine
      ⟨fun t => ((max (1 - 2 * t) 0 : ℝ) : ℂ) * b' + ((max (2 * t - 1) 0 : ℝ) : ℂ) * b, by
        fun_prop, ?_, ?_, ?_, fun t ht => ?_⟩
    · norm_num
    · norm_num
    · have key :
        ∀ s t : ℝ,
          s ≤ t →
            ((max (1 - 2 * s) 0 : ℝ) : ℂ) * b' + ((max (2 * s - 1) 0 : ℝ) : ℂ) * b =
                ((max (1 - 2 * t) 0 : ℝ) : ℂ) * b' + ((max (2 * t - 1) 0 : ℝ) : ℂ) * b →
              s = t :=
        fun s t hst he => by
        rcases le_or_gt t (1 / 2) with h1 | h1
        · rw [max_eq_left (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith)] at he
          simpa [hb'] using he
        · rw [max_eq_right (by linarith : 1 - 2 * t ≤ 0),
            max_eq_left (by linarith : 0 ≤ 2 * t - 1)] at he
          rcases le_or_gt (1 / 2) s with h3 | h3
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at he
            simpa [hb] using he
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at he
            exfalso
            refine h ((2 * t - 1) / (1 - 2 * s)) (div_pos (by linarith) (by linarith)) ?_
            have h4 : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by linarith : (1 - 2 * s : ℝ) ≠ 0)
            rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff h4]
            simp only [ofReal_zero, zero_mul, add_zero, zero_add] at he
            rw [mul_comm]; exact he
      intro s _ t _ he
      rcases le_total s t with h' | h'
      · exact key s t h' he
      · exact (key t s h' he.symm).symm
    · rcases le_or_gt t (1 / 2) with h1 | h1
      · exact
          ⟨1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩,
            Or.inr
              (by
                change _ + _ = _
                rw [max_eq_left (by linarith), max_eq_right (by linarith)]; simp)⟩
      · exact
          ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
            Or.inl
              (by
                change _ + _ = _
                rw [max_eq_right (by linarith), max_eq_left (by linarith)]; simp)⟩

/--
What the winding argument uses: `q = F^h`, `M = 2^h`, `X = ℂ \ W`, `Y = q⁻¹ X`, `g` the inverse of
the internal coordinate of `D₁`,
`w = w_i` with `i ≠ 1`. -/
structure WindData (X Y : Set ℂ) (q : Polynomial ℂ) (g : ℂ → ℂ) (M : ℕ) (w : ℂ) : Prop where
  open_Y : IsOpen Y
  conn_Y : IsPreconnected Y
  univ : ∀ P : ℂ → ℂ, Univ Y P → Univ X fun z => q.eval (P z)
  M_pos : 0 < M
  gc : ContinuousOn g (closedBall 0 1)
  gi : InjOn g (closedBall 0 1)
  gd : DifferentiableOn ℂ g (ball 0 1)
  gq : ∀ b : ℂ, ‖b‖ ≤ 1 → q.eval (g b) = g (b ^ M)
  gw : ∀ b : ℂ, ‖b‖ ≤ 1 → g b ≠ w
  gY : ∀ b ∈ Sh M, g b ∈ Y
  wX : w ∉ X
  ne : q - Polynomial.C w ≠ 0
  mult : M ≤ (q - Polynomial.C w).rootMultiplicity w

/-- a branch of the inverse of a continuous injection of a compact set is continuous -/
lemma inv_cont {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hi : InjOn g K) : ∃ s : ℂ → ℂ, ContinuousOn s (g '' K) ∧ ∀ b ∈ K, s (g b) = b := by
  classical
  refine
    ⟨Function.invFunOn g K, ?_, fun b hb =>
      hi (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb (Function.invFunOn_eq ⟨b, hb, rfl⟩)⟩
  have hl : ∀ b ∈ K, Function.invFunOn g K (g b) = b := fun b hb =>
    hi (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb (Function.invFunOn_eq ⟨b, hb, rfl⟩)
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine
    ⟨g '' (t ∩ K),
      ((hK.inter_left ht).image_of_continuousOn (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h1, b, hb, rfl⟩
    exact ⟨⟨b, ⟨by simpa [hl b hb] using h1, hb⟩, rfl⟩, b, hb, rfl⟩
  · rintro ⟨⟨b, ⟨h1, hb⟩, rfl⟩, h2⟩
    exact ⟨by simpa [hl b hb] using h1, h2⟩

lemma _root_.MLC.Cusp.Univ.open_image {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X)
    {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) : IsOpen (P '' U) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hz1 := hU1 hz
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hX _ (h.maps hz1)
  obtain ⟨s, h1, h2, h3, h4⟩ := h.disk_section hr hb (mem_ball1.1 hz1) (mem_ball_self hr)
  have h5 : ContinuousAt s (P z) := (h1.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  filter_upwards [h5 (hU.mem_nhds (by rw [h4]; exact hz)), ball_mem_nhds _ hr] with y hy1
    hy2 using ⟨s y, hy1, h3 y hy2⟩

/-- a compact set of the base is covered by a compact set -/
lemma _root_.MLC.Cusp.Univ.compact_cover {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P)
    (hX : IsOpen X) (hc : IsPreconnected X) {K : Set ℂ} (hK : IsCompact K) (hKX : K ⊆ X) :
    ∃ R < 1, ∀ y ∈ K, ∃ u : ℂ, ‖u‖ ≤ R ∧ P u = y :=
  by
  have hR : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 1) < 1 := fun n =>
    by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨n, hn⟩ :=
    hK.elim_directed_cover (fun n : ℕ => P '' ball 0 (1 - 1 / ((n : ℝ) + 1)))
      (fun n => h.open_image hX isOpen_ball (ball_subset_ball (hR n).le))
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := h.surj hX hc y (hKX hy)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball1.1 hz))
        exact mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 (by linarith), rfl⟩)
      (Monotone.directed_le fun m n hmn =>
        image_mono
          (ball_subset_ball
            (by
              have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) :=
                one_div_le_one_div_of_le (by positivity) (by gcongr)
              linarith)))
  exact
    ⟨_, hR n, fun y hy => by
      obtain ⟨u, hu, e⟩ := hn hy
      exact ⟨u, (mem_ball_zero_iff.1 hu).le, e⟩⟩

variable {X Y : Set ℂ} {q : Polynomial ℂ} {g : ℂ → ℂ} {M : ℕ} {w : ℂ}

/-- A shortest path with nonzero winding number, moved to a radius of the disk. -/
lemma exists_shortest (H : WindData X Y q g M w) {P Φ ℓ : ℂ → ℂ} (hP : Univ Y P) (hΦ :
    ContinuousOn Φ (ball 0 1))
    (hΦe : ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z - w) (hℓ : ContinuousOn ℓ (closedBall 0 1))
    (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w) {u₀ v₀ b₀ b₀' : ℂ} (hu₀ : ‖u₀‖ < 1)
        (hv₀ : ‖v₀‖ < 1) (hb₀ : b₀ ∈ Sh M) (hb₀' : b₀' ∈ Sh M)
    (e₀ : P u₀ = g b₀) (e₀' : P v₀ = g b₀') (hbad : Φ v₀ - Φ u₀ ≠ ℓ b₀' - ℓ b₀) :
    ∃ (Q Θ : ℂ → ℂ) (R : ℝ) (b b' : ℂ), Univ Y Q ∧ ContinuousOn Θ (ball 0 1) ∧ (∀ z : ℂ,
        ‖z‖ < 1 → exp (Θ z) = Q z - w) ∧ 0 ≤ R ∧ R < 1 ∧
      b ∈ Sh M ∧ b' ∈ Sh M ∧ Q 0 = g b ∧ Q R = g b' ∧ Θ R - Θ 0 ≠ ℓ b' - ℓ b ∧ dd 0 (R : ℂ)
          ≤ dd u₀ v₀ ∧
      ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → Q x = g c → Q y =
          g c' → Θ y - Θ x ≠ ℓ c' - ℓ c → dd 0 (R : ℂ) ≤ dd x y := by
  have hM := H.M_pos
  have hsub : Sh M ⊆ closedBall 0 1 := fun b hb => mem_closedBall_zero_iff.2 (Sh_norm hM hb).1
  have hcomp : IsCompact (g '' Sh M) := (isCompact_Sh hM).image_of_continuousOn (H.gc.mono hsub)
  obtain ⟨R₀, hR₀, hcov⟩ := hP.compact_cover H.open_Y H.conn_Y hcomp (by
      rintro _ ⟨b, hb, rfl⟩; exact H.gY b hb)
  obtain ⟨R₁, hR₁, hR₁'⟩ := norm_le_of_dd (S := dd u₀ v₀) hR₀
  -- differences that are not equal differ by `2π`
  have hgap : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y =
      g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      2 * π ≤ ‖Φ y - Φ x - (ℓ c' - ℓ c)‖ := fun x y c c' hx hy hc hc' h1 h2 h3 => by
    refine two_pi_le ?_ (sub_ne_zero.2 h3)
    have k1 := sub_ne_zero.2 (H.gw c (Sh_norm hM hc).1)
    have k2 := sub_ne_zero.2 (H.gw c' (Sh_norm hM hc').1)
    rw [exp_sub, exp_sub, exp_sub, hΦe y hy, hΦe x hx, hℓe _ (Sh_norm hM hc').1, hℓe _ (Sh_norm hM
        hc).1, h1, h2]
    field_simp
  let A : Set (ℂ × ℂ × ℂ × ℂ) := (closedBall 0 R₀ ×ˢ closedBall 0 R₁ ×ˢ Sh M ×ˢ Sh M)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_Sh hM).prod (isCompact_Sh hM)))
  have hA1 : ∀ x ∈ A, x.1 ∈ ball (0 : ℂ) 1 := fun x hx => closedBall_subset_ball hR₀ hx.1
  have hA2 : ∀ x ∈ A, x.2.1 ∈ ball (0 : ℂ) 1 := fun x hx => closedBall_subset_ball hR₁ hx.2.1
  have hA3 : ∀ x ∈ A, x.2.2.1 ∈ closedBall (0 : ℂ) 1 := fun x hx => hsub hx.2.2.1
  have hA4 : ∀ x ∈ A, x.2.2.2 ∈ closedBall (0 : ℂ) 1 := fun x hx => hsub hx.2.2.2
  have c1 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => P x.1 - g x.2.2.1) A :=
    (hP.diff.continuousOn.comp (by fun_prop) hA1).sub (H.gc.comp (by fun_prop) hA3)
  have c2 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => P x.2.1 - g x.2.2.2) A :=
    (hP.diff.continuousOn.comp (by fun_prop) hA2).sub (H.gc.comp (by fun_prop) hA4)
  have c3 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => ‖Φ x.2.1 - Φ x.1 - (ℓ x.2.2.2 - ℓ x.2.2.1)‖) A :=
    (((hΦ.comp (by fun_prop) hA2).sub (hΦ.comp (by fun_prop) hA1)).sub
      ((hℓ.comp (by fun_prop) hA4).sub (hℓ.comp (by fun_prop) hA3))).norm
  have c4 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => dd x.1 x.2.1) A :=
    dd_continuousOn.comp (f := fun x : ℂ × ℂ × ℂ × ℂ => (x.1, x.2.1)) (by fun_prop)
        fun x hx => ⟨hA1 x hx, hA2 x hx⟩
  let B : Set (ℂ × ℂ × ℂ × ℂ) := A ∩ (fun x => ((P x.1 - g x.2.2.1, P x.2.1 - g x.2.2.2),
      ‖Φ x.2.1 - Φ x.1 - (ℓ x.2.2.2 - ℓ x.2.2.1)‖)) ⁻¹'
    (({0} ×ˢ {0}) ×ˢ Ici (2 * π))
  have hB : IsCompact B := hA.of_isClosed_subset
    (((c1.prodMk c2).prodMk c3).preimage_isClosed_of_isClosed hA.isClosed
      ((isClosed_singleton.prod isClosed_singleton).prod isClosed_Ici)) inter_subset_left
  -- every bad pair can be moved into `B`
  have hmove : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y =
      g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      dd x y ≤ dd u₀ v₀ → ∃ x' y', (x', y', c, c') ∈ B ∧ dd x' y' = dd x y := fun x y c c' hx hy
          hc hc' h1 h2 h3 h4 => by
    obtain ⟨x', hx', e1⟩ := hcov (g c) ⟨c, hc, rfl⟩
    have hx'1 : ‖x'‖ < 1 := by linarith
    obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP hx hx'1 (by rw [e1, h1])
    have hy' := mem_ball1.1 (k2 (mem_ball1.2 hy))
    have e2 : dd x' (γ y) = dd x y := by rw [← k4, k5 x y hx hy]
    have e3 : Φ (γ y) - Φ x' = Φ y - Φ x := by
      rw [← k4]
      exact log_unique (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (L₁ :=
          fun z => Φ (γ z)) (hΦ.comp k1.continuousOn k2) hΦ
        (fun z hz => by rw [hΦe _ (mem_ball1.1 (k2 hz)), hΦe _ (mem_ball1.1 hz), k3 z (mem_ball1.1
            hz)]) (mem_ball1.2 hx) (mem_ball1.2 hy)
    refine ⟨x', γ y, ⟨⟨mem_closedBall_zero_iff.2 hx', mem_closedBall_zero_iff.2 (hR₁' _ _ hx' hy'
        (e2 ▸ h4)), hc, hc'⟩,
      ⟨⟨by simp [e1], by simp [k3 y hy, h2]⟩, ?_⟩⟩, e2⟩
    simp only [mem_Ici]; rw [e3]; exact hgap x y c c' hx hy hc hc' h1 h2 h3
  obtain ⟨x₁, y₁, hB₁, hd₁⟩ := hmove _ _ _ _ hu₀ hv₀ hb₀ hb₀' e₀ e₀' hbad le_rfl
  obtain ⟨⟨u, v, b, b'⟩, hm, hmin⟩ := hB.exists_isMinOn ⟨_, hB₁⟩ (c4.mono inter_subset_left)
  obtain ⟨hmA, ⟨hm1, hm2⟩, hm3⟩ := hm
  simp only [mem_singleton_iff, sub_eq_zero, mem_Ici] at hm1 hm2 hm3
  have hu : ‖u‖ < 1 := mem_ball1.1 (hA1 _ hmA)
  have hv : ‖v‖ < 1 := mem_ball1.1 (hA2 _ hmA)
  have hle : dd u v ≤ dd u₀ v₀ := by
    have := hmin hB₁; simp only [mem_ofPred_eq] at this; rw [hd₁] at this; exact this
  have hne : Φ v - Φ u ≠ ℓ b' - ℓ b := fun h => by
    rw [h, sub_self, norm_zero] at hm3; linarith [Real.pi_pos]
  have hmin' : ∀ x y c c' : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → c ∈ Sh M → c' ∈ Sh M → P x = g c → P y =
      g c' → Φ y - Φ x ≠ ℓ c' - ℓ c →
      dd u v ≤ dd x y := fun x y c c' hx hy hc hc' h1 h2 h3 => by
    rcases le_or_gt (dd x y) (dd u₀ v₀) with h | h
    · obtain ⟨x', y', h4, h5⟩ := hmove x y c c' hx hy hc hc' h1 h2 h3 h
      have := hmin h4; simp only [mem_ofPred_eq] at this; rw [h5] at this; exact this
    · linarith
  -- move to a radius
  set t := mob (-u) v with ht
  have ht1 : ‖t‖ < 1 := mob_neg_lt hu hv
  obtain ⟨ζ, hζ, hζt⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * (‖t‖ : ℂ) = t := by
    by_cases h0 : t = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨t / ‖t‖, ?_, div_mul_cancel₀ _ hn⟩
      rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  have hζm : MapsTo (fun z => ζ * z) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by
    rw [mem_ball1] at hz ⊢; rwa [norm_mul, hζ, one_mul]
  have hζl : ∀ z : ℂ, ‖z‖ < 1 → ‖ζ * z‖ < 1 := fun z hz => mem_ball1.1 (hζm (mem_ball1.2 hz))
  have hiso : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dd (mob u (ζ * x)) (mob u (ζ * y)) = dd x y :=
      fun x y hx hy => by
    rw [dd_mob_mob hu (hζl x hx) (hζl y hy), dd, dd]
    have : pd (ζ * x) (ζ * y) = pd x y := by
      have hz : conj ζ * ζ = 1 := by rw [conj_mul', hζ]; simp
      rw [pd, pd, ← mul_sub, norm_mul, hζ, one_mul, map_mul, show conj ζ * conj x * (ζ * y) =
          conj ζ * ζ * (conj x * y) by ring, hz, one_mul]
    rw [this]
  have hmv : mob u (ζ * ((‖t‖ : ℝ) : ℂ)) = v := by rw [hζt, ht, mob_neg_mob hu hv]
  have hmu : mob u (ζ * 0) = u := by rw [mul_zero, mob_zero]
  have hR1 : ‖((‖t‖ : ℝ) : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]
  have hdR : dd 0 ((‖t‖ : ℝ) : ℂ) = dd u v := by rw [← hiso 0 _ (by simp) hR1, hmv, hmu]
  have hT : ∀ z : ℂ, ‖z‖ < 1 → ‖mob u (ζ * z)‖ < 1 := fun z hz => norm_mob_lt hu (hζl z hz)
  refine ⟨fun z => P (mob u (ζ * z)), fun z => Φ (mob u (ζ * z)), ‖t‖, b, b', univ_rot (univ_mob
      hP hu) hζ, ?_, fun z hz => hΦe _ (hT z hz),
    norm_nonneg _, ht1, hmA.2.2.1, hmA.2.2.2, by simp only [hmu, hm1], by simp only [hmv, hm2],
        by simp only [hmu, hmv]; exact hne,
    by rw [hdR]; exact hle, fun x y c c' hx hy hc hc' h1 h2 h3 => ?_⟩
  · exact hΦ.comp ((differentiableOn_mob hu).continuousOn.comp (by fun_prop) hζm)
      ((mapsTo_mob hu).comp hζm)
  · rw [hdR, ← hiso x y hx hy]
    exact hmin' _ _ c c' (hT x hx) (hT y hy) hc hc' h1 h2 h3

end Short
end MLC.ArmLoop

end PartD

section PartE

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section NoWind

/-- a shortest repetition of a locally injective path is a simple loop -/
lemma exists_simple_loop {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1))
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V, IsOpen V ∧ t ∈ V ∧ InjOn J (V ∩ Icc 0 1))
    (hrep : ¬InjOn J (Icc 0 1)) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ J s = J t ∧ InjOn J (Ico s t) :=
  by
  choose! V hVo hV hVi using hloc
  obtain ⟨δ, hδ, hL⟩ :=
    lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1) (c := fun i : Icc (0 : ℝ) 1 => V i)
      isCompact_Icc (fun i => hVo i i.property) (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, hV t ht⟩)
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J s = J t → s < t → δ ≤ t - s :=
    fun s hs t ht h hst => by
    by_contra! hc
    obtain ⟨i, hi⟩ := hL s hs
    have :=
      hVi i i.property ⟨hi (mem_ball_self hδ), hs⟩
        ⟨hi (by rw [mem_ball, Real.dist_eq, abs_of_pos] <;> linarith), ht⟩ h
    linarith
  let K : Set (ℝ × ℝ) :=
    (Icc 0 1 ×ˢ Icc 0 1) ∩ (fun x => (J x.1 - J x.2, x.2 - x.1)) ⁻¹' ({0} ×ˢ Ici δ)
  have hK : IsCompact K :=
    by
    have hc :=
      isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    refine
      hc.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed ?_ hc.isClosed
          (isClosed_singleton.prod isClosed_Ici))
        inter_subset_left
    have m1 : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx => hx.1
    have m2 : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx => hx.2
    exact
      ((hJ.comp continuousOn_fst m1).sub (hJ.comp continuousOn_snd m2)).prodMk (by fun_prop)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J s = J t → s < t → (s, t) ∈ K :=
    fun s hs t ht h hst => ⟨⟨hs, ht⟩, by simp [h], hfar s hs t ht h hst⟩
  have hne : K.Nonempty := by
    simp only [InjOn, not_forall] at hrep
    obtain ⟨s, hs, t, ht, h, hst⟩ := hrep
    rcases lt_or_gt_of_ne hst with h' | h'
    · exact ⟨_, hmem s hs t ht h h'⟩
    · exact ⟨_, hmem t ht s hs h.symm h'⟩
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, h1, h2⟩, hmin⟩ :=
    hK.exists_isMinOn hne (f := fun x : ℝ × ℝ => x.2 - x.1) (by fun_prop)
  simp only [mem_singleton_iff, mem_Ici, sub_eq_zero] at h1 h2 hs ht
  refine ⟨s, t, hs.1, by linarith, ht.2, h1, fun x hx y hy hxy => ?_⟩
  have key : ∀ x ∈ Ico s t, ∀ y ∈ Ico s t, J x = J y → ¬x < y := fun x hx y hy hxy hlt =>
    by
    have :=
      hmin
        (hmem x ⟨hs.1.trans hx.1, hx.2.le.trans ht.2⟩ y
          ⟨hs.1.trans hy.1, hy.2.le.trans ht.2⟩ hxy hlt)
    simp only [mem_ofPred_eq] at this
    linarith [hx.1, hy.2]
  exact le_antisymm (not_lt.1 (key y hy x hx hxy.symm)) (not_lt.1 (key x hx y hy hxy))

/-- two paths in sequence -/
noncomputable def cat (J₁ J₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then J₁ (2 * t) else J₂ (2 * t - 1)

lemma cat_zero {J₁ J₂ : ℝ → ℂ} : cat J₁ J₂ 0 = J₁ 0 := by simp [cat]
lemma cat_one {J₁ J₂ : ℝ → ℂ} : cat J₁ J₂ 1 = J₂ 1 := by norm_num [cat]

lemma cat_cont {J₁ J₂ : ℝ → ℂ} (h₁ : ContinuousOn J₁ (Icc 0 1))
    (h₂ : ContinuousOn J₂ (Icc 0 1)) (h : J₁ 1 = J₂ 0) :
    ContinuousOn (cat J₁ J₂) (Icc 0 1) :=
  by
  have hI : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hI]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine
      (h₁.comp (f := fun t => 2 * t) (by fun_prop) fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht => ?_
    simp only [cat, Function.comp]; rw [ite_eq_left ht.2]
  · refine
      (h₂.comp (f := fun t => 2 * t - 1) (by fun_prop) fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
        fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with h3 | h3
    · rw [← h3]; norm_num [cat, h]
    · simp only [cat, Function.comp]; rw [ite_eq_right (by linarith)]

lemma cat_forall {J₁ J₂ : ℝ → ℂ} {p : ℝ → ℂ → Prop}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, p (t / 2) (J₁ t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, p ((t + 1) / 2) (J₂ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, p t (cat J₁ J₂ t) := fun t ht =>
  by
  rw [cat]; split_ifs with h
  · have := h₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
  · have := h₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero] at this

lemma cat_exp {J₁ J₂ L₁ L₂ : ℝ → ℂ} {f : ℂ → ℂ}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₁ t) = f (J₁ t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, exp (L₂ t) = f (J₂ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, exp (cat L₁ L₂ t) = f (cat J₁ J₂ t) := fun t ht =>
  by
  rw [cat, cat]; split_ifs with h
  · exact h₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact h₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

/-- two simple arcs with the same endpoints and disjoint interiors -/
lemma cat_inj {J₁ J₂ : ℝ → ℂ} (h₁ : InjOn J₁ (Icc 0 1)) (h₂ : InjOn J₂ (Icc 0 1))
    (h : J₁ 1 = J₂ 0) (h' : J₂ 1 = J₁ 0)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, J₁ s ≠ J₂ t) :
    InjOn (cat J₁ J₂) (Ico 0 1) :=
  by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx :
    ∀ s ∈ Ico (0 : ℝ) 1,
      ∀ t ∈ Ico (0 : ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t → cat J₁ J₂ s ≠ cat J₁ J₂ t :=
    fun s hs t ht h3 h4 h5 =>
    by
    rw [cat, cat, ite_eq_left h3, ite_eq_right (by linarith)] at h5
    have ht' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rcases eq_or_lt_of_le hs.1 with h6 | h6
    · rw [← h6, mul_zero, ← h'] at h5
      have := h₂ h11 ht' h5; linarith [ht.2]
    · rcases eq_or_lt_of_le h3 with h7 | h7
      · rw [h7, mul_div_cancel₀ _ (two_ne_zero' ℝ), h] at h5
        have := h₂ h01 ht' h5; linarith
      · exact hd (2 * s) ⟨by linarith, by linarith⟩ _ ht' h5
  intro s hs t ht hst
  rcases le_or_gt s (1 / 2) with h3 | h3 <;> rcases le_or_gt t (1 / 2) with h4 | h4
  · rw [cat, cat, ite_eq_left h3, ite_eq_left h4] at hst
    have := h₁ ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ hst;
    linarith
  · exact absurd hst (hx s hs t ht h3 h4)
  · exact absurd hst.symm (hx t ht s hs h4 h3)
  · rw [cat, cat, ite_eq_right (by linarith), ite_eq_right (by linarith)] at hst
    have := h₂ ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ hst;
    linarith

variable {X Y : Set ℂ} {q : Polynomial ℂ} {g : ℂ → ℂ} {M : ℕ} {w : ℂ}

lemma ray_in {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(t : ℂ) * R‖ = t * R ∧ ‖(t : ℂ) * R‖ < 1 := by
  have : ‖(t : ℂ) * R‖ = t * R := by
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hR0]
  exact ⟨this, by rw [this]; nlinarith [ht.1, ht.2]⟩

private lemma log_increment_inside_circle {X Y : Set ℂ} {q : Polynomial ℂ}
    {g ℓ Θ : ℂ → ℂ} {M : ℕ} {w : ℂ} (H : WindData X Y q g M w)
    {J₁ : ℝ → ℂ} (hJ₁c : ContinuousOn J₁ (Icc 0 1)) {a a' : ℂ}
    (ha : a ∈ Sh M) (ha' : a' ∈ Sh M) (hJ₁0 : J₁ 0 = g a) (hJ₁1 : J₁ 1 = g a')
    (hℓ : ContinuousOn ℓ (closedBall 0 1)) (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w)
    {R : ℝ} (hΘc : ContinuousOn (fun t : ℝ => Θ (t * R)) (Icc 0 1))
    (hΘe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Θ (t * R)) = J₁ t - w)
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Sh M, J₁ t ≠ g c)
    (hin : ∃ t ∈ Ioo (0 : ℝ) 1, J₁ t ∈ g '' {c : ℂ | ‖c‖ ^ M < 1 / 2}) :
    Θ R - Θ 0 = ℓ a' - ℓ a := by
  have hM := H.M_pos
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set In : Set ℂ := {c | ‖c‖ ^ M < 1 / 2}
  have hInb : ∀ c ∈ In, ‖c‖ < 1 := fun c hc => by
    by_contra! h
    have := one_le_pow₀ (n := M) h
    have : ‖c‖ ^ M < 1 / 2 := hc
    linarith
  have hInb' : ∀ c : ℂ, ‖c‖ ^ M ≤ 1 / 2 → ‖c‖ < 1 := fun c hc => by
    by_contra! h; have := one_le_pow₀ (n := M) h; linarith
  have hInS : ∀ c : ℂ, ‖c‖ ^ M ≤ 1 / 2 → c ∉ In → c ∈ Sh M := fun c h1 h2 => by
    left; rw [norm_pow]; exact le_antisymm h1 (not_lt.1 h2)
  obtain ⟨t₀, ht₀, hJt₀⟩ := hin
  have hInc : IsClosed {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have hKc : IsCompact {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := (isCompact_closedBall (0 : ℂ)
      1).of_isClosed_subset hInc
    fun c hc => mem_closedBall_zero_iff.2 (hInb' c hc).le
  have hKs : {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} ⊆ closedBall 0 1 := fun c hc =>
      mem_closedBall_zero_iff.2 (hInb' c hc).le
  have hgK : IsClosed (g '' {c : ℂ | ‖c‖ ^ M ≤ 1 / 2}) := (hKc.image_of_continuousOn
      (H.gc.mono hKs)).isClosed
  have hIno : IsOpen In := isOpen_lt (by fun_prop) continuous_const
  have hgo : IsOpen (g '' In) := by
    have hgi := H.gi.mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    have := H.gd.analyticOnNhd isOpen_ball
    rcases this.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have k := hgi (mem_ball_self one_pos) (mem_ball1.2 (by norm_num : ‖(1 / 2 : ℂ)‖ < 1))
        ((hc _ (mem_ball_self one_pos)).trans (hc _ (mem_ball1.2 (by norm_num))).symm)
      norm_num at k
    · exact h In (fun c hc => mem_ball1.2 (hInb c hc)) hIno
  -- stays inside
  have hstay : ∀ t ∈ Ioo (0 : ℝ) 1, J₁ t ∈ g '' In := by
    have hpre : IsPreconnected (J₁ '' Ioo 0 1) := isPreconnected_Ioo.image _ (hJ₁c.mono
        Ioo_subset_Icc_self)
    have hle : In ⊆ {c : ℂ | ‖c‖ ^ M ≤ 1 / 2} := fun c hc => le_of_lt (show ‖c‖ ^ M < 1 / 2
        from hc)
    have hsub := hpre.subset_left_of_subset_union hgo hgK.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (image_mono hle hy))
      (by rintro _ ⟨t, ht, rfl⟩
          by_cases h : J₁ t ∈ g '' {c : ℂ | ‖c‖ ^ M ≤ 1 / 2}
          · obtain ⟨c, hc, hct⟩ := h
            left; by_contra h2
            exact hint t ht c (hInS c hc fun h3 => h2 ⟨c, h3, hct⟩) hct.symm
          · exact Or.inr h) ⟨J₁ t₀, mem_image_of_mem J₁ ht₀, hJt₀⟩
    exact fun t ht => hsub ⟨t, ht, rfl⟩
  have hstay' : ∀ t ∈ Icc (0 : ℝ) 1, J₁ t ∈ g '' closedBall 0 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hJ₁0]; exact ⟨a, mem_closedBall_zero_iff.2 (Sh_norm hM ha).1, rfl⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hJ₁1]; exact ⟨a', mem_closedBall_zero_iff.2 (Sh_norm hM ha').1, rfl⟩
    obtain ⟨c, hc, hct⟩ := hstay t ⟨h, h'⟩
    exact ⟨c, mem_closedBall_zero_iff.2 (hInb c hc).le, hct⟩
  obtain ⟨s, hs, hsg⟩ := inv_cont (isCompact_closedBall (0 : ℂ) 1) H.gc H.gi
  have hsm : MapsTo (fun t => s (J₁ t)) (Icc 0 1) (closedBall 0 1) := fun t ht => by
    obtain ⟨c, hc, hct⟩ := hstay' t ht
    simp only [← hct, hsg c hc]; exact hc
  have h1 := log_unique isPreconnected_Icc hΘc (L₂ := fun t => ℓ (s (J₁ t))) (hℓ.comp (hs.comp
      hJ₁c hstay') hsm)
    (fun t ht => by
      obtain ⟨c, hc, hct⟩ := hstay' t ht
      have h2 : s (J₁ t) = c := by rw [← hct, hsg c hc]
      simp only [h2]
      rw [hΘe t ht, hℓe _ (mem_closedBall_zero_iff.1 hc), hct]) h01 h11
  simp only [hJ₁0, hJ₁1, hsg a (mem_closedBall_zero_iff.2 (Sh_norm hM ha).1),
      hsg a' (mem_closedBall_zero_iff.2 (Sh_norm hM ha').1),
    ofReal_one, one_mul, ofReal_zero, zero_mul] at h1
  exact h1

private lemma radial_distance_sub {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    dd ((s : ℂ) * R) ((t : ℂ) * R) = dd 0 ((t : ℂ) * R) - dd 0 ((s : ℂ) * R) := by
  have htR : t * R < 1 := by
    obtain ⟨h, hn⟩ := ray_in hR0 hR1 ht
    rwa [← h]
  have h := dd_real (s := s * R) (t := t * R) (mul_nonneg hs.1 hR0) (by gcongr) htR
  push_cast at h
  linarith

/-- **Short paths do not wind**, [Jas26b, pp. 55-56]. If the ends of a path of `Y` of length at
most `S` lie on `Σ_h`, and
`C e^S` is less than `2^h`, then the change of `log (z - w)` along the path is that along `D₁`. -/
theorem no_winding (hJI : JordanIndex) (H : WindData X Y q g M w) {r A S : ℝ} (hr0 : 0 < r) (hr1 :
    r ≤ 1) (hinj : ∀ b ∈ S₀, ∀ P : ℂ → ℂ, Univ X P → P 0 = g b → InjOn P (ball 0 r)) {P Φ ℓ : ℂ →
    ℂ} (hP : Univ Y P) (hΦ : ContinuousOn Φ (ball 0 1)) (hΦe : ∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) = P z
    - w) (hℓ : ContinuousOn ℓ (closedBall 0 1)) (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w) (hA
    : ∀ b ∈ S₀, ∀ b' ∈ S₀, ‖ℓ b' - ℓ b‖ ≤ A) (hS : 32 / r * Real.exp S + A < 2 * π * M) {u v b b'
    : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hb : b ∈ Sh M) (hb' : b' ∈ Sh M) (e : P u = g b) (e' : P v
    = g b') (huv : dd u v ≤ S) : Φ v - Φ u = ℓ b' - ℓ b := by
  by_contra hbad
  obtain ⟨Q, Θ, R, a, a', hQ, hΘ, hΘe, hR0, hR1, ha, ha', e0, eR, hbad', hd, hmin⟩ :=
    exists_shortest H hP hΦ hΦe hℓ hℓe hu hv hb hb' e e' hbad
  have hM := H.M_pos
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA _ ha _ ha)
  have hRn : ‖(R : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hR0]
  have hRpos : 0 < R := by
    rcases eq_or_lt_of_le hR0 with h | h
    · exfalso; rw [← h] at eR hbad'
      have h1 : a = a' := H.gi (mem_closedBall_zero_iff.2 (Sh_norm hM ha).1)
        (mem_closedBall_zero_iff.2 (Sh_norm hM ha').1) (by rw [← e0, ← eR]; simp)
      exact hbad' (by simp [h1])
    · exact h
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * R‖ < 1 := fun t ht => (ray_in hR0 hR1 ht).2
  have hzb : MapsTo (fun t : ℝ => (t : ℂ) * R) (Icc 0 1) (ball (0 : ℂ) 1) := fun t ht =>
      mem_ball1.2 (hz t ht)
  -- lengths along the radius
  have hadd := radial_distance_sub hR0 hR1
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → 0 < dd ((s : ℂ) * R) ((t : ℂ) * R)
      := fun s hs t ht hst => by
    refine lt_of_le_of_ne (dd_nonneg (hz s hs) (hz t ht)) fun h0 => ?_
    have h1 := dd_eq_zero (hz s hs) (hz t ht) h0.ge
    have h2 : (s : ℂ) = t := mul_right_cancel₀ (by exact_mod_cast hRpos.ne') h1
    exact hst.ne (by exact_mod_cast h2)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the path
  set J₁ : ℝ → ℂ := fun t => Q (t * R) with hJ₁
  have hJ₁c : ContinuousOn J₁ (Icc 0 1) := hQ.diff.continuousOn.comp (by fun_prop) hzb
  have hJ₁0 : J₁ 0 = g a := by simp [hJ₁, e0]
  have hJ₁1 : J₁ 1 = g a' := by simp [hJ₁, eR]
  have hΘc : ContinuousOn (fun t : ℝ => Θ (t * R)) (Icc 0 1) := hΘ.comp (by fun_prop) hzb
  -- the image under `q`
  have hUX := H.univ Q hQ
  have hqw : ∀ z : ℂ, ‖z‖ < 1 → q.eval (Q z) ≠ w := fun z hz h => H.wX (h ▸ hUX.maps (mem_ball1.2
      hz))
  obtain ⟨Ψ, hΨd, hΨe⟩ := exists_logP hUX H.wX
  have hΨc : ContinuousOn (fun t : ℝ => Ψ (t * R)) (Icc 0 1) :=
    ContinuousOn.comp (fun z hz => (hΨd z (mem_ball1.1 hz)).continuousAt.continuousWithinAt)
        (by fun_prop) hzb
  have haS : a ^ M ∈ S₀ := ha
  have haS' : a' ^ M ∈ S₀ := ha'
  have hgrow : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ψ (t * R) - Ψ 0‖ ≤ 16 / r * Real.exp S := fun t ht => by
    have h1 := log_growth hUX hr0 hr1 (hinj _ haS _ hUX (by simp only [e0]; exact H.gq a (Sh_norm
        hM ha).1)) H.wX hΨd (hz t ht)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← exp_dd_zero (hz t ht), Real.exp_le_exp]
    have h2 := hadd t ht 1 h11 ht.2
    have h3 := dd_nonneg (hz t ht) (hz 1 h11)
    simp only [ofReal_one, one_mul] at h2 h3
    linarith
  have hexp : 0 < 16 / r * Real.exp S := by positivity
  have h32 : 32 / r * Real.exp S = 16 / r * Real.exp S + 16 / r * Real.exp S := by ring
  by_cases hsimple : InjOn J₁ (Icc 0 1)
  · -- a simple arc; it meets `Σ_h` only at its ends
    have hint : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Sh M, J₁ t ≠ g c := fun t ht c hc h => by
      have ht' := Ioo_subset_Icc_self ht
      have k1 := hadd t ht' 1 h11 ht'.2
      have k2 := hlt t ht' 1 h11 ht.2
      have k3 := hlt 0 h01 t ht' ht.1
      simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at k1 k2 k3
      by_cases h1 : Θ (t * R) - Θ 0 = ℓ c - ℓ a
      · have := hmin (t * R) R c a' (hz t ht') hRn hc ha' h eR fun h2 => hbad' (by
          linear_combination h1 + h2)
        linarith
      · have := hmin 0 (t * R) a c (by simp) (hz t ht') ha hc e0 h h1
        linarith
    set In : Set ℂ := {c | ‖c‖ ^ M < 1 / 2} with hIn
    have hInb : ∀ c ∈ In, ‖c‖ < 1 := fun c hc => by
      by_contra! h; have := one_le_pow₀ (n := M) h; have : ‖c‖ ^ M < 1 / 2 := hc; linarith
    by_cases hin : ∃ t ∈ Ioo (0 : ℝ) 1, J₁ t ∈ g '' In
    · exact hbad' (log_increment_inside_circle H hJ₁c ha ha' hJ₁0 hJ₁1 hℓ hℓe hΘc
        (fun t ht => hΘe _ (hz t ht)) hint hin)
    · -- close the arc in `D₁`
      push Not at hin
      have haa : a' ≠ a := fun h => by
        have := hsimple h01 h11 (by rw [hJ₁0, hJ₁1, h]); norm_num at this
      obtain ⟨κ, hκc, hκ0, hκ1, hκi, hκr⟩ := exists_closing (Sh_norm hM ha).2 (Sh_norm hM ha').2
          haa.symm
      have hκS : ∀ t ∈ Icc (0 : ℝ) 1, κ t ∈ Sh M ∨ κ t ∈ In := fun t ht => by
        obtain ⟨x, hx, h | h⟩ := hκr t ht
        · rw [h]; exact radius_Sh ha hx
        · rw [h]; exact radius_Sh ha' hx
      have hκb : MapsTo κ (Icc 0 1) (closedBall 0 1) := fun t ht => mem_closedBall_zero_iff.2 (by
        rcases hκS t ht with h | h
        · exact (Sh_norm hM h).1
        · exact (hInb _ h).le)
      have hκb' : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1 := fun t ht => mem_closedBall_zero_iff.1 (hκb ht)
      have hκM : ∀ t ∈ Icc (0 : ℝ) 1, ‖κ t ^ M‖ ≤ 1 :=
        fun t ht => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hκb' t ht)
      set J₂ : ℝ → ℂ := fun t => g (κ t)
      have hJ₂c : ContinuousOn J₂ (Icc 0 1) := H.gc.comp hκc.continuousOn hκb
      have hj1 : J₁ 1 = J₂ 0 := by rw [hJ₁1]; simp only [J₂, hκ0]
      have hj2 : J₂ 1 = J₁ 0 := by rw [hJ₁0]; simp only [J₂, hκ1]
      have hLc : ContinuousOn (fun t => ℓ (κ t) + (Θ R - ℓ a')) (Icc 0 1) := (hℓ.comp
          hκc.continuousOn hκb).add continuousOn_const
      have hκMc : MapsTo (fun t => κ t ^ M) (Icc 0 1) (closedBall 0 1) := fun t ht =>
          mem_closedBall_zero_iff.2 (hκM t ht)
      have hEa : exp (Θ R - ℓ a') = 1 := by
        rw [exp_sub, hΘe _ hRn, hℓe _ (Sh_norm hM ha').1, eR, div_self (sub_ne_zero.2 (H.gw _
            (Sh_norm hM ha').1))]
      have hEb : exp (Ψ R - ℓ (a' ^ M)) = 1 := by
        have h1 : ‖a' ^ M‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (Sh_norm hM ha').1
        rw [exp_sub, hΨe _ hRn, hℓe _ h1, eR, H.gq _ (Sh_norm hM ha').1, div_self (sub_ne_zero.2
            (H.gw _ h1))]
      have hw1 := wind_eq (J := cat J₁ J₂) (q := w) (cat_cont hΘc hLc (by simp [hκ0]))
        (cat_exp (f := fun z => z - w) (fun t ht => hΘe _ (hz t ht)) fun t ht => by
          rw [exp_add, hEa, mul_one, hℓe _ (hκb' t ht)])
      rw [cat_one, cat_zero, hκ1] at hw1
      refine jordan_contra hJI (J := cat J₁ J₂) H.ne H.mult hM (cat_cont hJ₁c hJ₂c hj1) (by rw
        [cat_zero, cat_one, hj2]) (cat_inj hsimple (fun s hs t ht hst => hκi hs ht (H.gi (hκb hs)
        (hκb ht) hst)) hj1 hj2 fun s hs t ht h => ?_) (cat_forall (p := fun _ z => q.eval z ≠ w)
        (fun t ht => hqw _ (hz t ht)) fun t ht => ?_) (fun h0 => ?_) (Ψ := cat (fun t => Ψ (t *
        R)) fun t => ℓ (κ t ^ M) + (Ψ R - ℓ (a' ^ M))) (cat_cont hΨc ((hℓ.comp (by fun_prop)
        hκMc).add continuousOn_const) (by simp [hκ0])) (cat_exp (f := fun z => q.eval z - w) (fun
        t ht => hΨe _ (hz t ht)) fun t ht => ?_) ?_
      · rcases hκS t ht with h1 | h1
        · exact hint s hs _ h1 h
        · exact hin s hs ⟨_, h1, h.symm⟩
      · simp only [J₂]; rw [H.gq _ (hκb' t ht)]; exact H.gw _ (hκM t ht)
      · rw [h0, mul_zero] at hw1
        simp only [ofReal_zero, zero_mul] at hw1
        exact hbad' (by linear_combination hw1)
      · rw [exp_add, hEb, mul_one, hℓe _ (hκM t ht)]; simp only [J₂]; rw [H.gq _ (hκb' t ht)]
      · rw [cat_one, cat_zero, hκ1]
        have h1 := hgrow 1 h11
        simp only [ofReal_one, one_mul] at h1
        have h2 := hA _ haS' _ haS
        have h3 : ℓ (a ^ M) + (Ψ R - ℓ (a' ^ M)) - Ψ ((0 : ℝ) * R) = (ℓ (a ^ M) - ℓ (a' ^ M))
            + (Ψ R - Ψ 0) := by simp; ring
        rw [h3]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        linarith
  · -- a repetition
    obtain ⟨s, t, hs0, hst, ht1, hrep, hloop⟩ := exists_simple_loop hJ₁c (fun t ht => by
      obtain ⟨V, hVo, hzV, hVi⟩ := hQ.inj_near (hz t ht)
      refine ⟨(fun t : ℝ => (t : ℂ) * R) ⁻¹' V, hVo.preimage (by fun_prop), hzV, fun x hx y hy hxy
          => ?_⟩
      have h1 := hVi hx.1 hy.1 hxy
      have h2 : (x : ℂ) = y := mul_right_cancel₀ (by exact_mod_cast hRpos.ne') h1
      exact_mod_cast h2) hsimple
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
    by_cases hwz : Θ (t * R) = Θ (s * R)
    · -- remove the loop
      obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hQ hQ (hz t ht) (hz s hs) hrep
      have hγR := mem_ball1.1 (k2 (mem_ball1.2 hRn))
      have h1 : Θ (γ R) - Θ (γ (t * R)) = Θ R - Θ (t * R) := log_unique (S := ball (0 : ℂ) 1)
        (convex_ball _ _).isPreconnected (L₁ := fun z => Θ (γ z)) (hΘ.comp k1.continuousOn k2) hΘ
        (fun z hz => by rw [hΘe _ (mem_ball1.1 (k2 hz)), hΘe _ (mem_ball1.1 hz), k3 z (mem_ball1.1
        hz)]) (mem_ball1.2 (hz t ht)) (mem_ball1.2 hRn)
      rw [k4, hwz] at h1
      have h2 := hmin 0 (γ R) a a' (by simp) hγR ha ha' e0 (by rw [k3 _ hRn, eR])
          fun h => hbad' (by linear_combination h - h1)
      have h3 := dd_tri (a := 0) (b := (s : ℂ) * R) (c := γ R) (by simp) (hz s hs) hγR
      have h4 := k5 (t * R) R (hz t ht) hRn
      rw [k4] at h4
      have h5 := hadd t ht 1 h11 ht1
      have h6 := hadd s hs t ht hst.le
      have h7 := hlt s hs t ht hst
      simp only [ofReal_one, one_mul] at h5
      linarith
    · -- the loop winds
      set τ : ℝ → ℝ := fun x => s + (t - s) * x
      have hτ : MapsTo τ (Icc 0 1) (Icc 0 1) := fun x hx =>
        ⟨by have := mul_nonneg (sub_nonneg.2 hst.le) hx.1; simp only [τ]; linarith,
          by have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hst.le); simp only [τ]; linarith⟩
      have hτc : ContinuousOn τ (Icc 0 1) := by fun_prop
      have hτ0 : τ 0 = s := by simp [τ]
      have hτ1 : τ 1 = t := by simp [τ]
      have hw1 := wind_eq (J := fun x => J₁ (τ x)) (q := w) (L := fun x => Θ (τ x * R))
          (hΘc.comp hτc hτ) fun x hx => hΘe _ (hz _ (hτ hx))
      simp only [hτ0, hτ1] at hw1
      refine jordan_contra hJI (J := fun x => J₁ (τ x)) H.ne H.mult hM (hJ₁c.comp hτc hτ)
          (by simp only [hτ0, hτ1, hrep])
        (fun x hx y hy hxy => ?_) (fun x hx => hqw _ (hz _ (hτ hx))) (fun h0 => ?_) (Ψ :=
            fun x => Ψ (τ x * R))
        (hΨc.comp hτc hτ) (fun x hx => hΨe _ (hz _ (hτ hx))) ?_
      · have hm : ∀ x ∈ Ico (0 : ℝ) 1, τ x ∈ Ico s t := fun x hx =>
          ⟨by have := mul_nonneg (sub_nonneg.2 hst.le) hx.1; simp only [τ]; linarith,
            by have := mul_lt_mul_of_pos_left hx.2 (sub_pos.2 hst); simp only [τ]; linarith⟩
        have := hloop (hm x hx) (hm y hy) hxy
        simp only [τ] at this
        exact mul_left_cancel₀ (sub_pos.2 hst).ne' (by linarith)
      · rw [h0, mul_zero, sub_eq_zero] at hw1; exact hwz hw1
      · simp only [hτ0, hτ1]
        have h3 : Ψ (t * R) - Ψ (s * R) = (Ψ (t * R) - Ψ 0) - (Ψ (s * R) - Ψ 0) := by ring
        rw [h3]
        refine lt_of_le_of_lt (norm_sub_le _ _) ?_
        linarith [hgrow s hs, hgrow t ht]

end NoWind
end MLC.ArmLoop

end PartE

section PartF

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section Loop

/-! ## 6. The loop -/

/-- `x` and `y` are joined by a path of length at most `S`; `P` is a universal covering. -/
def Near (P : ℂ → ℂ) (S : ℝ) (x y : ℂ) : Prop :=
  ∃ u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ P u = x ∧ P v = y ∧ dd u v ≤ S

lemma Near.symm {P : ℂ → ℂ} {S : ℝ} {x y : ℂ} (h : Near P S x y) : Near P S y x := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, u, h2, h1, h4, h3, by rwa [dd_comm]⟩

lemma Near.at {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {S : ℝ} {u : ℂ} (hu : ‖u‖ < 1) {y : ℂ}
    (h : Near P S (P u) y) : ∃ v : ℂ, ‖v‖ < 1 ∧ P v = y ∧ dd u v ≤ S :=
  by
  obtain ⟨u', v', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP h1 hu h3.symm
  exact
    ⟨γ v', mem_ball1.1 (k2 (mem_ball1.2 h2)), by rw [k3 _ h2, h4], by
      rw [← k4, k5 _ _ h1 h2]; exact h5⟩

lemma Near.trans {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {S S' : ℝ} {x y z : ℂ}
    (h : Near P S x y) (h' : Near P S' y z) : Near P (S + S') x z :=
  by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  rw [← h4] at h'
  obtain ⟨w, k1, k2, k3⟩ := h'.at hP h2
  exact ⟨u, w, h1, k1, h3, k2, (dd_tri h1 h2 k1).trans (by linarith)⟩

lemma Near.mono {P : ℂ → ℂ} {S S' : ℝ} {x y : ℂ} (h : Near P S x y) (hS : S ≤ S') :
    Near P S' x y := by
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨u, v, h1, h2, h3, h4, h5.trans hS⟩

/--
The open ball of radius `s` about `p` in the metric of which `P` is the universal covering.
-/
def Bl (P : ℂ → ℂ) (p : ℂ) (s : ℝ) : Set ℂ :=
  {z | ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ P a = p ∧ P b = z ∧ dd a b < s}

/-- the disk of hyperbolic radius `s` about `a` is connected -/
lemma dd_ball {a : ℂ} (ha : ‖a‖ < 1) {s : ℝ} (hs : 0 < s) :
    IsConnected {b : ℂ | ‖b‖ < 1 ∧ dd a b < s} :=
  by
  have h0 : IsConnected (mob a '' {b : ℂ | ‖b‖ < 1 ∧ dd 0 b < s}) :=
    by
    refine
      IsConnected.image ⟨⟨0, show _ ∧ _ from ⟨by simp, by rwa [dd_self]⟩⟩, ?_⟩ _
        ((differentiableOn_mob ha).continuousOn.mono fun b hb => mem_ball1.2 hb.1)
    refine Convex.isPreconnected ?_
    have :
      {b : ℂ | ‖b‖ < 1 ∧ dd 0 b < s} =
        {b : ℂ | ‖b‖ < 1 ∧ ‖b‖ < (Real.exp s - 1) / (Real.exp s + 1)} :=
      by
      ext b; refine and_congr_right fun hb => ?_
      have := Real.exp_pos s
      rw [← Real.exp_lt_exp, exp_dd_zero hb, Pick.E, div_lt_iff₀ (by linarith),
        lt_div_iff₀ (by linarith)]
      constructor <;> intro h <;> nlinarith
    rw [this]
    have h2 :
      {b : ℂ | ‖b‖ < 1 ∧ ‖b‖ < (Real.exp s - 1) / (Real.exp s + 1)} =
        ball 0 1 ∩ ball 0 ((Real.exp s - 1) / (Real.exp s + 1)) :=
      by ext b; simp
    rw [h2]; exact (convex_ball _ _).inter (convex_ball _ _)
  convert h0 using 1
  ext b; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mob (-a) b, ⟨mob_neg_lt ha h1, by rwa [← dd_mob]⟩, mob_neg_mob ha h1⟩
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    refine ⟨norm_mob_lt ha h1, ?_⟩
    have := dd_mob_mob ha (x := 0) (y := c) (by simp) h1
    rw [mob_zero] at this; rwa [this]

lemma Bl_eq {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) (s : ℝ) :
    Bl P (P a) s = P '' {b : ℂ | ‖b‖ < 1 ∧ dd a b < s} :=
  by
  ext z; constructor
  · rintro ⟨a', b, h1, h2, h3, h4, h5⟩
    obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP h1 ha h3.symm
    exact
      ⟨γ b, ⟨mem_ball1.1 (k2 (mem_ball1.2 h2)), by rw [← k4, k5 _ _ h1 h2]; exact h5⟩, by
        rw [k3 _ h2, h4]⟩
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, b, ha, h1, rfl, rfl, h2⟩

lemma Bl_conn {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) {s : ℝ}
    (hs : 0 < s) : IsConnected (Bl P (P a) s) :=
  by
  rw [Bl_eq hP ha]
  exact (dd_ball ha hs).image _ (hP.diff.continuousOn.mono fun b hb => mem_ball1.2 hb.1)

/--
A piecewise smooth path on `[0, 1]`: between the finitely many points of `T` it is continuously
differentiable up to the ends, with
nonvanishing derivative. -/
def PwSmooth (J : ℝ → ℂ) : Prop :=
  ContinuousOn J (Icc 0 1) ∧
    ∃ T : Finset ℝ,
      ∀ a b : ℝ,
        0 ≤ a →
          a < b →
            b ≤ 1 →
              Disjoint (Ioo a b) (T : Set ℝ) →
                ContDiffOn ℝ 1 J (Icc a b) ∧ ∀ t ∈ Icc a b, derivWithin J (Icc a b) t ≠ 0

/-- The hyperbolic length of `J` in `X`. -/
noncomputable def len (X : Set ℂ) (J : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (lam X (J t) * ‖deriv J t‖)

/-- The unbounded component of the complement of the closure of `V`. -/
def outer (V : Set ℂ) : Set ℂ :=
  {z | z ∈ (closure V)ᶜ ∧ ¬Bornology.IsBounded (connectedComponentIn (closure V)ᶜ z)}

/--
**The outer boundary of a finite union of balls.** NEW, PROVED (`OuterB.outerBoundary`; an
argument of the proof of [Jas26b, Proposition 11.6], p. 57: "We choose the
radii generically, so that all intersections, also self-intersections, are transverse and no three
arcs pass through a point. … So the
outer boundary of `V` is a piecewise smooth Jordan curve"). It is a statement of elementary plane
topology without dynamics:
`E` is any finite set with two points, `N` any finite set in `Y = ℂ \ E`, the balls are those of
the hyperbolic metric of `Y`, and a circle of
radius `s` in the universal covering has length `2 π sinh s`. -/
def OuterBoundary : Prop :=
  ∀ (E : Set ℂ),
    E.Finite →
      E.Nontrivial →
        ∀ P : ℂ → ℂ,
          Univ Eᶜ P →
            ∀ (N : Finset ℂ),
              (N : Set ℂ) ⊆ Eᶜ →
                ∀ R : ℝ,
                  0 < R →
                    IsConnected (⋃ p ∈ N, Bl P p R) →
                      ∃ s : ℂ → ℝ,
                        (∀ p ∈ N, R ≤ s p ∧ s p ≤ R + 1) ∧
                          ∃ J : ℝ → ℂ,
                            PwSmooth J ∧
                              J 0 = J 1 ∧
                                InjOn J (Ico 0 1) ∧
                                  (∀ t ∈ Icc (0 : ℝ) 1,
                                      (∃ p ∈ N,
                                          ∃ a b : ℂ,
                                            ‖a‖ < 1 ∧
                                              ‖b‖ < 1 ∧
                                                P a = p ∧ P b = J t ∧ dd a b = s p) ∧
                                        J t ∉ ⋃ p ∈ N, Bl P p (s p) ∧
                                          J t ∈ closure (outer (⋃ p ∈ N, Bl P p (s p)))) ∧
                                    (∀ z ∈ ⋃ p ∈ N, Bl P p (s p),
                                        wind J z = 1 ∨ wind J z = -1) ∧
                                      len Eᶜ J ≤
                                        ENNReal.ofReal
                                          (N.card * (2 * π * Real.sinh (R + 1)))

lemma sub_of_frontier {S O : Set ℂ} (hS : IsPreconnected S) (hO : IsOpen O)
    (hm : (S ∩ O).Nonempty) (hd : ∀ z ∈ S, z ∉ frontier O) : S ⊆ O :=
  hS.subset_left_of_subset_union hO isClosed_closure.isOpen_compl
    (disjoint_left.2 fun _ hz hz' => hz' (subset_closure hz))
    (fun z hz => by
      by_cases h : z ∈ O
      · exact Or.inl h
      · exact Or.inr fun hc => hd z hz ⟨hc, by rwa [hO.interior_eq]⟩)
    hm

/-- the outer region does not meet a bounded open set whose boundary lies in `V` -/
lemma outer_disjoint {V O : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (hf : frontier O ⊆ V) : Disjoint (closure (outer V)) O :=
  by
  rw [disjoint_comm, disjoint_left]
  intro z hz hzc
  obtain ⟨x, hx, hxo⟩ := mem_closure_iff.1 hzc O hO hz
  refine hxo.2 (hOb.subset ?_)
  exact
    sub_of_frontier isPreconnected_connectedComponentIn hO
      ⟨x, mem_connectedComponentIn hxo.1, hx⟩ fun v hv hvf =>
      connectedComponentIn_subset _ _ hv (subset_closure (hf hvf))

lemma lam_unit' {l l' d e : ℝ} (h1 : l * (d * (e * (1 / 4))) ≤ 2) (h2 : l' * d = 2 / e)
    (hd : 0 < d) (he : 0 < e) : l ≤ 4 * l' :=
  by
  rw [eq_div_iff he.ne'] at h2
  refine le_of_mul_le_mul_right ?_ (mul_pos hd he)
  calc
    _ = 4 * (l * (d * (e * (1 / 4)))) := by ring
    _ ≤ 4 * 2 := by gcongr
    _ = _ := by rw [← h2]; ring

/--
the density increases at most by a constant factor (`coth (1/2)` in the paper, here `4`) from `Y`
to a set that contains the unit ball
of `Y` -/
lemma lam_unit {Y Ω : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) (hY : IsOpen Y) {u : ℂ}
    (hu : ‖u‖ < 1) (hsub : Bl P (P u) 1 ⊆ Ω) : lam Ω (P u) ≤ 4 * lam Y (P u) := by
  -- the unit ball has radius `tanh (1/2) ≥ 1/4`
  have hq : ∀ z : ℂ, ‖z‖ < 1 → ‖mob u (1 / 4 * z)‖ < 1 ∧ P (mob u (1 / 4 * z)) ∈ Ω :=
    fun z hz =>
    by
    have h1 : ‖1 / 4 * z‖ < 1 / 4 := by rw [norm_mul]; norm_num; linarith
    have h2 := norm_mob_lt hu (h1.trans (by norm_num))
    refine ⟨h2, hsub ⟨u, _, hu, h2, rfl, rfl, ?_⟩⟩
    have h3 := dd_mob_mob hu (x := 0) (y := 1 / 4 * z) (by simp) (by linarith)
    rw [mob_zero] at h3
    rw [h3, ← Real.exp_lt_exp, exp_dd_zero (by linarith)]
    have := Real.exp_one_gt_d9
    refine lt_trans ?_ this
    rw [Pick.E, div_lt_iff₀ (by linarith)]; linarith
  have hd :
    HasDerivAt (fun z : ℂ => P (mob u (1 / 4 * z)))
      (deriv P u * (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4))) 0 :=
    by
    have h1 : HasDerivAt (fun z : ℂ => 1 / 4 * z) (1 / 4) 0 := by
      have := (hasDerivAt_id' (0 : ℂ)).const_mul (1 / 4 : ℂ); rwa [mul_one] at this
    have h0 : (1 / 4 : ℂ) * 0 = 0 := mul_zero _
    have h2 :
      HasDerivAt (fun z : ℂ => mob u (1 / 4 * z)) (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4)) 0 :=
      HasDerivAt.comp_of_eq (h₂ := mob u) (h := fun z : ℂ => 1 / 4 * z) 0 (hasDerivAt_mob u)
        h1 h0.symm
    have h3 : HasDerivAt P (deriv P u) u :=
      (hP.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hu))).hasDerivAt
    exact
      HasDerivAt.comp_of_eq (h₂ := P) (h := fun z : ℂ => mob u (1 / 4 * z)) 0 h3 h2
        (by simp only [h0, mob_zero])
  have hm : MapsTo (fun z : ℂ => 1 / 4 * z) (ball 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball1] at hz ⊢; rw [norm_mul]; norm_num; linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => P (mob u (1 / 4 * z))) (ball 0 1) :=
    hP.diff.comp (g := P) (f := fun z : ℂ => mob u (1 / 4 * z))
      ((differentiableOn_mob hu).comp (g := mob u) (f := fun z : ℂ => 1 / 4 * z)
        (by fun_prop) hm)
      fun z hz => mem_ball1.2 (hq z (mem_ball1.1 hz)).1
  have h1 :=
    lam_mul_le hdiff (X := Ω) (fun z hz => (hq z (mem_ball1.1 hz)).2) (t := 0) (by simp)
  have h2 := hP.lam_mul hY (mem_ball1.2 hu)
  rw [hd.deriv] at h1
  have hp := Pick.pos hu
  have hn :
    ‖deriv P u * (((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (1 / 4))‖ =
      ‖deriv P u‖ * ((1 - ‖u‖ ^ 2) * (1 / 4)) :=
    by rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hp.le]; norm_num
  rw [hn, mul_zero, mob_zero, norm_zero] at h1
  exact
    lam_unit' (h1.trans (by norm_num)) h2 (norm_pos_iff.2 (hP.deriv_ne u (mem_ball1.2 hu)))
      hp

end Loop
end MLC.ArmLoop

end PartF

section PartG

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp

section LoopThm

lemma isConnected_Sh {M : ℕ} (hM : 0 < M) : IsConnected (Sh M) :=
  by
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ M = 1 / 2 := by
    refine
      ⟨(1 / 2 : ℝ) ^ ((M : ℝ)⁻¹), by positivity,
        Real.rpow_inv_natCast_pow (by norm_num) hM.ne'⟩
  have hcirc : sphere (0 : ℂ) ρ ⊆ Sh M := fun b hb => by
    left
    rw [norm_pow, mem_sphere_zero_iff_norm.1 hb, hρ]
  have hsc : IsConnected (sphere (0 : ℂ) ρ) :=
    by
    refine ⟨NormedSpace.sphere_nonempty.2 hρ0.le, (isPreconnected_sphere ?_ 0 ρ)⟩
    rw [rank_real_complex]; norm_num
  obtain ⟨b₀, hb₀⟩ := hsc.1
  refine ⟨⟨b₀, hcirc hb₀⟩, isPreconnected_of_forall b₀ fun b hb => ?_⟩
  rcases id hb with h | ⟨t, ht, h⟩
  · refine ⟨_, hcirc, hb₀, mem_sphere_zero_iff_norm.2 ?_, hsc.2⟩
    rw [norm_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) hρ0.le hM.ne').1 (h.trans hρ.symm)
  · have hb0 := (Sh_norm hM hb).2
    have hbn := norm_pos_iff.2 hb0
    have hbt : ‖b‖ ^ M = t := by
      rw [← norm_pow, h, norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
    have hle : ρ ≤ ‖b‖ :=
      (pow_le_pow_iff_left₀ hρ0.le hbn.le hM.ne').1 (by rw [hρ, hbt]; exact ht.1)
    set f : ℝ → ℂ := fun x => (x : ℂ) * b with hf
    have hfc : Continuous f := by fun_prop
    have hseg : f '' Icc (ρ / ‖b‖) 1 ⊆ Sh M :=
      by
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      right
      refine ⟨x ^ M * t, ⟨?_, ?_⟩, by simp only [hf]; rw [mul_pow, h]; push_cast; ring⟩
      · have : ρ ≤ x * ‖b‖ := (div_le_iff₀ hbn).1 hx.1
        rw [← hbt, ← mul_pow, ← hρ]; gcongr
      · have := pow_le_one₀ (n := M) hx0 hx.2
        nlinarith [ht.1, ht.2]
    have hone : ρ / ‖b‖ ≤ 1 := (div_le_one hbn).2 hle
    have he : f (ρ / ‖b‖) ∈ sphere (0 : ℂ) ρ :=
      by
      rw [mem_sphere_zero_iff_norm]; simp only [hf]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    refine
      ⟨sphere 0 ρ ∪ f '' Icc (ρ / ‖b‖) 1, union_subset hcirc hseg, Or.inl hb₀,
        Or.inr ⟨1, ⟨hone, le_rfl⟩, by simp [hf]⟩, ?_⟩
    exact
      hsc.2.union _ he ⟨_, ⟨le_rfl, hone⟩, rfl⟩
        (isPreconnected_Icc.image _ hfc.continuousOn)

/-- a branch of `log (g - w)` on the closed disk -/
lemma exists_log_disk {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1)) {w : ℂ}
    (hw : ∀ b : ℂ, ‖b‖ ≤ 1 → g b ≠ w) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (closedBall 0 1) ∧ ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w :=
  by
  -- the radial retraction
  set ret : ℂ → ℂ := fun z => (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z with hret
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hrc : Continuous ret :=
    (continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun z => (hpos z).ne')).mul
      continuous_id
  have hrn : ∀ z, ‖ret z‖ ≤ 1 := fun z =>
    by
    simp only [hret];
    rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos z).le),
      inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → ret z = z := fun z hz => by simp [hret, max_eq_left hz]
  have hgc : Continuous fun z => g (ret z) :=
    hg.comp_continuous hrc fun z => mem_closedBall_zero_iff.2 (hrn z)
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    by
    have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (X := ℂ) (U := univ) hsc isOpen_univ (g :=
      fun z => g (ret z) - w) (hgc.sub continuous_const).continuousOn
      (by rintro ⟨z, -, hz⟩; exact hw _ (hrn z) (sub_eq_zero.1 hz))
  exact
    ⟨L, h1.mono (subset_univ _), fun b hb => by have := h2 (mem_univ b); simp
        only [Function.comp, hre b hb] at this; exact this⟩

/-- **[Jas26b, Proposition 11.6], the construction of the curve.** Given the net, the distances
and the bound for winding numbers. -/
theorem loop_of_net (hO : OuterBoundary) {E : Set ℂ} (hE : E.Finite) (hE' : E.Nontrivial)
    {P : ℂ → ℂ} (hP : Univ Eᶜ P)
    {g : ℂ → ℂ} {M : ℕ} (hM : 0 < M) (hg : ContinuousOn g (closedBall 0 1)) (hgY : ∀ b ∈ Sh M,
        g b ∈ Eᶜ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {N : Finset ℂ} (hN : (N : Set ℂ) ⊆ Sh M) (hnet : ∀ b ∈ Sh M, ∃ b' ∈ N, Near P 1 (g b) (g b'))
    {Pl : Set ℂ} (hPo : IsOpen Pl) (hPb : Bornology.IsBounded Pl) (hPc : IsConnected Pl)
        (hΓ : ∀ z ∈ frontier Pl, ∃ b ∈ Sh M, Near P ρ z (g b))
    {ι : Type*} {w : ι → ℂ} {Δ : ι → Set ℂ} (hwE : ∀ i, w i ∈ E) (hgw : ∀ i, ∀ b : ℂ,
        ‖b‖ ≤ 1 → g b ≠ w i)
    (hΔ : ∀ i, IsPreconnected (Δ i)) (hΔw : ∀ i, w i ∈ Δ i) (hsep : ∀ i, ∀ z ∈ Δ i, ∀ b ∈ Sh M,
        ¬ Near P (ρ + 5) z (g b))
    (hnw : ∀ i, ∀ Φ ℓ : ℂ → ℂ, ContinuousOn Φ (ball 0 1) → (∀ z : ℂ, ‖z‖ < 1 → exp (Φ z) =
        P z - w i) → ContinuousOn ℓ (closedBall 0 1) →
      (∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = g b - w i) → ∀ u v b b' : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → b ∈ Sh M →
          b' ∈ Sh M → P u = g b → P v = g b' →
        dd u v ≤ 2 * ρ + 7 → Φ v - Φ u = ℓ b' - ℓ b) :
    ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1,
        J t ∈ (closure Pl ∪ ⋃ i, Δ i)ᶜ) ∧
      (∀ z ∈ closure Pl, wind J z = 1 ∨ wind J z = -1) ∧ (∀ i, ∀ z ∈ Δ i, wind J z = 0) ∧
      len (closure Pl ∪ ⋃ i, Δ i)ᶜ J ≤ 4 * ENNReal.ofReal (N.card * (2 * π * Real.sinh (ρ + 3)))
          := by
  classical
  have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hYc : IsPreconnected Eᶜ := (isPathConnected_compl hE).isConnected.isPreconnected
  have hsub : Sh M ⊆ closedBall 0 1 := fun b hb => mem_closedBall_zero_iff.2 (Sh_norm hM hb).1
  have hsurj := hP.surj hYo hYc
  -- the net in the plane
  set N' : Finset ℂ := N.image g with hN'
  have hN'Y : (N' : Set ℂ) ⊆ Eᶜ := fun z hz => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz; exact hgY b (hN hb)
  have hcover : ∀ b ∈ Sh M, ∃ b' ∈ N, g b' ∈ N' ∧ Near P 1 (g b') (g b) := fun b hb => by
    obtain ⟨b', h1, h2⟩ := hnet b hb; exact ⟨b', h1, Finset.mem_image_of_mem _ h1, h2.symm⟩
  have hballc : ∀ p ∈ N', IsConnected (Bl P p (ρ + 2)) := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := hsurj p (hN'Y hp); exact Bl_conn hP (mem_ball1.1 ha) (by linarith)
  have hself : ∀ p ∈ N', p ∈ Bl P p (ρ + 2) := fun p hp => by
    obtain ⟨a, ha, rfl⟩ := hsurj p (hN'Y hp)
    exact ⟨a, a, mem_ball1.1 ha, mem_ball1.1 ha, rfl, rfl, by rw [dd_self]; linarith⟩
  have hconn : IsConnected (⋃ p ∈ N', Bl P p (ρ + 2)) := by
    have hS : IsConnected (g '' Sh M) := (isConnected_Sh hM).image _ (hg.mono hsub)
    have hSV : g '' Sh M ⊆ ⋃ p ∈ N', Bl P p (ρ + 2) := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨b', -, h1, u, v, h2, h3, h4, h5, h6⟩ := hcover b hb
      exact mem_biUnion h1 ⟨u, v, h2, h3, h4, h5, by linarith⟩
    obtain ⟨x₀, hx₀⟩ := hS.1
    refine ⟨⟨x₀, hSV hx₀⟩, isPreconnected_of_forall x₀ fun z hz => ?_⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    have hpS : p ∈ g '' Sh M := by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp; exact ⟨b, hN hb,
        rfl⟩
    exact ⟨g '' Sh M ∪ Bl P p (ρ + 2), union_subset hSV (subset_biUnion_of_mem (u :=
        fun p => Bl P p (ρ + 2)) hp), Or.inl hx₀, Or.inr hzp,
      hS.2.union p hpS (hself p hp) (hballc p hp).2⟩
  obtain ⟨s, hs, J, hJs, h01, hinj, hJ, hJw, hJl⟩ := hO E hE hE' P hP N' hN'Y (ρ + 2)
      (by linarith) hconn
  set V := ⋃ p ∈ N', Bl P p (s p) with hV
  have hJc := hJs.1
  have hinV : ∀ {z b : ℂ}, b ∈ Sh M → Near P (ρ + 0) z (g b) → z ∈ V := fun {z b} hb hz => by
    obtain ⟨b', -, h1, h2⟩ := hcover b hb
    obtain ⟨u, v, h3, h4, h5, h6, h7⟩ := Near.trans hP h2 hz.symm
    exact mem_biUnion h1 ⟨u, v, h3, h4, h5, h6, by linarith [(hs _ h1).1]⟩
  have hfV : frontier Pl ⊆ V := fun z hz => by
    obtain ⟨b, hb, h⟩ := hΓ z hz; exact hinV hb (by rwa [add_zero])
  -- a net point near each point of the curve
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ Sh M, Near P (ρ + 3) (J t) (g b) := fun t ht => by
    obtain ⟨⟨p, hp, a, b, h1, h2, h3, h4, h5⟩, -, -⟩ := hJ t ht
    have hp' := (hs p hp).2
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨b₀, hN hb₀, b, a, h2, h1, h4, h3, by rw [dd_comm, h5]; linarith⟩
  -- the unit ball about a point of the curve
  have hunit : ∀ t ∈ Icc (0 : ℝ) 1, Bl P (J t) 1 ⊆ (closure Pl ∪ ⋃ i, Δ i)ᶜ := fun t ht => by
    obtain ⟨⟨p, hp, a, b, -, h2, -, h4, -⟩, hJV, hJo⟩ := hJ t ht
    have hfr : ∀ z ∈ Bl P (J t) 1, z ∉ frontier Pl := fun z hz hf => by
      obtain ⟨b₀, hb₀, h⟩ := hΓ z hf
      obtain ⟨b', -, k1, k2⟩ := hcover b₀ hb₀
      have k3 := Near.trans hP k2 h.symm
      obtain ⟨u, v, m1, m2, m3, m4, m5⟩ := k3
      obtain ⟨x, y, l1, l2, l3, l4, l5⟩ := hz
      obtain ⟨y', n1, n2, n3⟩ := Near.at hP m2 (S := dd y x) (y := J t) ⟨y, x, l2, l1, by rw [l4,
          m4], l3, le_rfl⟩
      refine hJV (mem_biUnion k1 ⟨u, y', m1, n1, m3, n2, ?_⟩)
      have := dd_tri m1 m2 n1
      rw [dd_comm] at l5
      linarith [(hs _ k1).1]
    have hout : Bl P (J t) 1 ⊆ (closure Pl)ᶜ := by
      have hbc : IsConnected (Bl P (J t) 1) := by rw [← h4]; exact Bl_conn hP h2 one_pos
      have hJb : J t ∈ Bl P (J t) 1 := ⟨b, b, h2, h2, h4, h4, by rw [dd_self]; exact one_pos⟩
      have hJP : J t ∉ Pl := disjoint_left.1 (outer_disjoint hPo hPb hfV) hJo
      intro z hz hzc
      have hzP : z ∈ Pl := by
        by_contra h; exact hfr z hz ⟨hzc, by rwa [hPo.interior_eq]⟩
      exact hJP (sub_of_frontier hbc.2 hPo ⟨z, hz, hzP⟩ hfr hJb)
    intro z hz hz'
    rcases hz' with h | h
    · exact hout hz h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨b₀, hb₀, k⟩ := hnear t ht
      obtain ⟨x, y, l1, l2, l3, l4, l5⟩ := hz
      exact hsep i z hi b₀ hb₀ ((Near.trans hP (S := 1) ⟨y, x, l2, l1, l4, l3,
          by rw [dd_comm]; exact l5.le⟩ k).mono (by linarith))
  have hJY : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u : ℂ, ‖u‖ < 1 ∧ P u = J t := fun t ht => by
    obtain ⟨⟨p, hp, a, b, -, h2, -, h4, -⟩, -, -⟩ := hJ t ht; exact ⟨b, h2, h4⟩
  have hJΩ : ∀ t ∈ Icc (0 : ℝ) 1, J t ∈ (closure Pl ∪ ⋃ i, Δ i)ᶜ := fun t ht => by
    obtain ⟨u, h1, h2⟩ := hJY t ht
    exact hunit t ht ⟨u, u, h1, h1, h2, h2, by rw [dd_self]; exact one_pos⟩
  refine ⟨J, hJs, h01, hinj, hJΩ, fun z hz => ?_, fun i z hz => ?_, ?_⟩
  · -- the piece is inside
    have hne : (frontier Pl).Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨hPc.1, fun h => ?_⟩
      rw [h] at hPb
      exact NormedSpace.unbounded_univ ℝ ℂ hPb
    obtain ⟨y, hy⟩ := hne
    rw [wind_const hJc h01 hPc.closure.2 (fun q hq t ht h => hJΩ t ht (Or.inl (h ▸ hq))) hz hy.1]
    exact hJw y (hfV hy)
  · -- the disks are outside
    rw [wind_const hJc h01 (hΔ i) (fun q hq t ht h => hJΩ t ht (Or.inr (mem_iUnion.2 ⟨i,
        h ▸ hq⟩))) hz (hΔw i)]
    obtain ⟨Φ, hΦd, hΦe⟩ := exists_logP hP (w := w i) fun h => h (hwE i)
    have hΦ : ContinuousOn Φ (ball 0 1) := fun z hz => (hΦd z (mem_ball1.1
        hz)).continuousAt.continuousWithinAt
    obtain ⟨ℓ, hℓ, hℓe⟩ := exists_log_disk hg (hgw i)
    -- lift the curve
    have hJc' : Continuous fun t : unitInterval => J t := hJc.comp_continuous
        continuous_subtypeVal fun t => t.property
    obtain ⟨u₀, hu₀, hu₀'⟩ := hJY 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ, hδc, hδ1, hδP, hδ0⟩ := hP.path_lift hYo hJc' (fun t => by
      obtain ⟨u, h1, h2⟩ := hJY t t.property; rw [← h2]; exact hP.maps (mem_ball1.2 h1)) hu₀ hu₀'
    choose b hb hbn using fun t : unitInterval => hnear t t.property
    have : ∀ t : unitInterval, ∃ a : ℂ, ‖a‖ < 1 ∧ P a = g (b t) ∧ dd (δ t) a ≤ ρ + 3 := fun t =>
      Near.at hP (hδ1 t) (by rw [hδP t]; exact hbn t)
    choose a ha haP had using this
    have hcomp : ∀ t t' : unitInterval, ∀ x : ℂ, ‖x‖ < 1 → P x = g (b t) → dd (δ t')
        x ≤ ρ + 3 + 1 → Φ x - ℓ (b t) = Φ (a t') - ℓ (b t') :=
      fun t t' x hx hxP hd => by
        have h1 := dd_tri (ha t') (hδ1 t') hx
        rw [dd_comm (a t') (δ t')] at h1
        have := hnw i Φ ℓ hΦ hΦe hℓ hℓe (a t') x (b t') (b t) (ha t') hx (hb t') (hb t) (haP t')
            hxP (by linarith [had t'])
        linear_combination this
    have hlc : IsLocallyConstant fun t : unitInterval => Φ (a t) - ℓ (b t) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      have hc : ContinuousAt (fun t' : unitInterval => dd (δ t) (δ t')) t := by
        have h1 := dd_continuousOn.comp_continuous (f := fun t' : unitInterval => (δ t, δ t'))
            (by fun_prop)
          fun t' => ⟨mem_ball1.2 (hδ1 _), mem_ball1.2 (hδ1 _)⟩
        exact h1.continuousAt
      have h0 : dd (δ t) (δ t) < 1 := by rw [dd_self]; exact one_pos
      filter_upwards [hc.eventually_lt_const h0] with t' ht'
      exact hcomp t' t (a t') (ha t') (haP t') (by
        have := dd_tri (hδ1 t) (hδ1 t') (ha t')
        linarith [had t'])
    have hconst : Φ (a 1) - ℓ (b 1) = Φ (a 0) - ℓ (b 0) := hlc.apply_eq_of_preconnectedSpace 1 0
    -- the deck transformation from the start to the end
    obtain ⟨γ, k1, k2, k3, k4, k5⟩ := transfer hP hP (hδ1 0) (hδ1 1)
        (by rw [hδP, hδP]; exact h01.symm)
    have h2 := hcomp 0 1 (γ (a 0)) (mem_ball1.1 (k2 (mem_ball1.2 (ha 0)))) (by rw [k3 _ (ha 0),
        haP])
      (by rw [← k4, k5 _ _ (hδ1 0) (ha 0)]; linarith [had 0])
    have h3 : Φ (γ (δ 0)) - Φ (γ (a 0)) = Φ (δ 0) - Φ (a 0) :=
      log_unique (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (L₁ := fun z => Φ (γ z))
          (hΦ.comp k1.continuousOn k2) hΦ
        (fun z hz => by rw [hΦe _ (mem_ball1.1 (k2 hz)), hΦe _ (mem_ball1.1 hz), k3 z (mem_ball1.1
            hz)])
        (mem_ball1.2 (ha 0)) (mem_ball1.2 (hδ1 0))
    rw [k4] at h3
    have h4 : Φ (δ 1) = Φ (δ 0) := by linear_combination h3 + h2 + hconst
    have h5 := wind_eq (J := J) (q := w i) (L := fun t => Φ (δ (projIcc 0 1 zero_le_one t)))
      ((hΦ.comp_continuous hδc fun t => mem_ball1.2 (hδ1 t)).comp continuous_projIcc).continuousOn
      (fun t ht => by rw [hΦe _ (hδ1 _), hδP, projIcc_of_mem _ ht])
    have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [e1, e0, h4, sub_self] at h5
    exact (mul_eq_zero.1 h5.symm).resolve_left two_pi_I_ne_zero
  · -- the length
    have hJl' : len Eᶜ J ≤ ENNReal.ofReal (N.card * (2 * π * Real.sinh (ρ + 3))) := by
      refine hJl.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show ρ + 2 + 1 = ρ + 3 by ring]
      have h1 : (N'.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_image_le
      have h2 : 0 ≤ Real.sinh (ρ + 3) := Real.sinh_nonneg_iff.2 (by linarith)
      have := Real.pi_pos
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine le_trans ?_ (mul_le_mul_right hJl' 4)
    rw [len, len, ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num)]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    obtain ⟨u, h1, h2⟩ := hJY t ht
    have h3 := lam_unit (Ω := (closure Pl ∪ ⋃ i, Δ i)ᶜ) hP hYo h1 (by rw [h2]; exact hunit t ht)
    rw [h2] at h3
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

end LoopThm
end MLC.ArmLoop

end PartG

section PartH

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center

/-- `f z = z² + c` -/
noncomputable def f (c z : ℂ) : ℂ := z ^ 2 + c

/--
The center `c = c_H`: the cycle `W`, the internal coordinates and the based disk at the vertex `α`
of `D₁`. `C` bounds the constants
of the results of Sections 5 and 6 that are used. `β i` is the inverse of the internal coordinate
`b_i`, extended to the closed disk;
`α = β 1 1`; `pr` is the based disk at `α`. -/
structure Dyn (C : ℝ) where
  /-- the based disks of Section 6, with their inverse lifts -/
  D : Data C
  /-- The quadratic parameter at the center. -/
  c : ℂ
  /-- The critical orbit at the center, indexed by integers. -/
  w : ℤ → ℂ
  w_one : w 1 = c
  w_succ : ∀ i, w (i + 1) = f c (w i)
  /-- the cycle has exact period `n` -/
  w_eq : ∀ i j, w i = w j ↔ ((D.k * D.nm : ℕ) : ℤ) ∣ i - j
  /-- The inverse internal coordinates of the basins extended to the closed disk. -/
  β : ℤ → ℂ → ℂ
  /--
  ACCEPTED (Riemann, Carathéodory; [Mil00b, Lemma 4.6]): `b_i` extends to a homeomorphism of the
  closed basin
  -/
  β_cont : ∀ i, ContinuousOn (β i) (closedBall 0 1)
  β_inj : ∀ i, InjOn (β i) (closedBall 0 1)
  β_diff : ∀ i, DifferentiableOn ℂ (β i) (ball 0 1)
  β_zero : ∀ i, β i 0 = w i
  /-- ACCEPTED (Böttcher; [Jas26b, Lemma 5.1(a)] at the center): `b_i ∘ F = b_i²`, `F = fⁿ`
  -/
  β_F : ∀ i, ∀ b : ℂ, ‖b‖ ≤ 1 → (f c)^[D.k * D.nm] (β i b) = β i (b ^ 2)
  /-- ACCEPTED (Fatou): the closed basin `D_i` contains no other point of `W` -/
  β_w : ∀ i, ∀ b : ℂ, ‖b‖ ≤ 1 → b ≠ 0 → β i b ∉ range w
  /-- The based covering disk at the landing point of the first arm. -/
  pr : ℂ → ℂ
  /-- ACCEPTED (uniformization) -/
  pr_univ : Univ (range w)ᶜ pr
  pr_zero : pr 0 = β 1 1
  /-- `D.R 1` is the inverse lift of `F` (Section 6.1) -/
  pr_R : ∀ u : ℂ, ‖u‖ < 1 → (f c)^[D.k * D.nm] (pr (D.R 1 u)) = pr u
  /--
  `D.arm 1` is the lift from `0` of the arm of `D₁`, parametrized by `b₁ = e^{-2πs}` (Lemma 6.9)
  -/
  pr_arm : ∀ s : ℝ, 0 < s → pr (D.arm 1 s) = β 1 (Real.exp (-(2 * π * s)) : ℝ)
  arm_zero : Tendsto (D.arm 1) (𝓝[>] 0) (𝓝 0)
  /--
  NEW, [Jas26b, Lemma 6.9(d)]: the injectivity radius of `X` is at least `1 / C` at the points of
  the arm of `D₁` with `1/2 ≤ b₁ ≤ 1`
    and at all points with `|b₁| = 1/2` -/
  inj_arm : ∀ b ∈ S₀, Inj (range w)ᶜ (β 1 b) (1 / C)
  /--
  NEW, [Jas26b, Lemma 6.1(a)]: `D(w_i, σ_i / C) ⊂ {|b_i| < 1/2}`, `σ_i` the distance of `w_i` to
  the other points of `W`
  -/
  disk : ∀ i, ball (w i) (spacing (range w) (w i) / C) ⊆ β i '' ball 0 (1 / 2)

namespace Dyn
variable {C : ℝ} (G : Dyn C)

/-- `n = k n₋` -/
abbrev n : ℕ := G.D.k * G.D.nm
/-- `W` -/
abbrev W : Set ℂ := range G.w
/-- the return `F = fⁿ` -/
noncomputable def F : ℂ → ℂ := (f G.c)^[G.n]
/-- `Δ_i = D(w_i, ε_Δ σ_i)` of Section 11.4, `ε_Δ = 1 / C` -/
noncomputable def Δ (i : ℤ) : Set ℂ := ball (G.w i) (spacing G.W (G.w i) / C)

lemma n_pos : 0 < G.n := Nat.mul_pos (by have := G.D.two_le; omega) G.D.nm_pos
lemma two_le_n : 2 ≤ G.n := le_trans G.D.two_le (Nat.le_mul_of_pos_right _ G.D.nm_pos)

lemma W_finite : G.W.Finite := by
  have hn : (0 : ℤ) < (G.n : ℤ) := by exact_mod_cast G.n_pos
  refine ((finite_Ico (0 : ℤ) G.n).image G.w).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i % G.n, ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩
  rw [G.w_eq]
  exact ⟨-(i / G.n), by have := Int.emod_add_mul_ediv i G.n; push_cast at this ⊢; linarith⟩

lemma W_nontrivial : G.W.Nontrivial := by
  refine ⟨G.w 0, ⟨0, rfl⟩, G.w 1, ⟨1, rfl⟩, fun h => ?_⟩
  have h1 := (G.w_eq 0 1).1 h
  have h2 := Int.le_of_dvd one_pos (by simpa using h1 : ((G.D.k * G.D.nm : ℕ) : ℤ) ∣ 1)
  have := G.two_le_n
  have h3 : ((2 : ℕ) : ℤ) ≤ ((G.D.k * G.D.nm : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h3 h2; linarith

lemma iter_w (m : ℕ) (i : ℤ) : (f G.c)^[m] (G.w i) = G.w (i + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← G.w_succ]; congr 1; push_cast; ring

/-- `W_m = f^{-m}(W)`, so that `X_m = ℂ \ W_m` -/
def Wm (m : ℕ) : Set ℂ := {z | (f G.c)^[m] z ∈ G.W}

lemma Wm_succ (m : ℕ) : G.Wm (m + 1) = pre G.c (G.Wm m) := by
  ext z; simp only [Wm, mem_ofPred_eq, Function.iterate_succ_apply]; rfl

lemma Wm_finite (m : ℕ) : (G.Wm m).Finite := by
  induction m with
  | zero => exact G.W_finite
  | succ m ih => rw [G.Wm_succ]; exact pre_finite _ ih

lemma W_sub (m : ℕ) : G.W ⊆ G.Wm m := by
  rintro _ ⟨i, rfl⟩; exact ⟨i + m, (G.iter_w m i).symm⟩

lemma Wm_nontrivial (m : ℕ) : (G.Wm m).Nontrivial := G.W_nontrivial.mono (G.W_sub m)

/-- `f^m` as a polynomial -/
noncomputable def Q (m : ℕ) : Polynomial ℂ := (fun p => p ^ 2 + Polynomial.C G.c)^[m] Polynomial.X

lemma Q_eval (m : ℕ) (z : ℂ) : (G.Q m).eval z = (f G.c)^[m] z := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Q, f]
    simp

lemma univ_Q (m : ℕ) {P : ℂ → ℂ} (hP : Univ (G.Wm m)ᶜ P) :
    Univ G.Wᶜ fun z => (G.Q m).eval (P z) := by
  induction m generalizing P with
  | zero =>
    have e : G.Wm 0 = G.W := rfl
    rw [e] at hP; simpa [Q] using hP
  | succ m ih =>
    rw [G.Wm_succ] at hP
    have h1 := ih (univ_sq (G.W_sub m ⟨1, G.w_one⟩) hP)
    refine (congrArg (Univ G.Wᶜ) (funext fun z => ?_)).mp h1
    rw [Q_eval, Q_eval, Function.iterate_succ_apply]; rfl

lemma F_iter (h : ℕ) (i : ℤ) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    (f G.c)^[h * G.n] (G.β i b) = G.β i (b ^ 2 ^ h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih,
      G.β_F i _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb), ← pow_mul, ←
      pow_succ]

lemma w_zero : G.w 0 = 0 := by
  have := G.w_succ 0
  rw [zero_add, G.w_one, f] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -this)

lemma Q_step (i : ℤ) (m : ℕ) : G.Q (m + 1) - Polynomial.C (G.w (i + (m + 1 : ℕ))) =
    (G.Q m - Polynomial.C (G.w (i + m))) * (G.Q m + Polynomial.C (G.w (i + m))) := by
  have h : G.w (i + (m + 1 : ℕ)) = G.w (i + m) ^ 2 + G.c := by
    have := G.w_succ (i + m)
    rw [f] at this; rw [← this]; congr 1; push_cast; ring
  rw [h, Q, Function.iterate_succ_apply', ← Q]; simp only [map_add, map_pow]; ring

lemma mult_mono {i : ℤ} {a : Polynomial ℂ} {m : ℕ}
    (hd : a ∣ G.Q m - Polynomial.C (G.w (i + m))) (j : ℕ) :
    a ∣ G.Q (m + j) - Polynomial.C (G.w (i + (m + j : ℕ))) := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [← add_assoc, Q_step]; exact ih.mul_right _

lemma exists_phase {n : ℕ} (hn : 0 < n) (a : ℤ) : ∃ j : ℕ, j < n ∧ (n : ℤ) ∣ a + j := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg (-a) hn'.ne'
  refine ⟨((-a) % n).toNat, (Int.toNat_lt h1).2 (Int.emod_lt_of_pos _ hn'), -((-a) / n), ?_⟩
  have h2 := Int.emod_add_mul_ediv (-a) n
  rw [Int.toNat_of_nonneg h1]; linarith

lemma mult_double {i : ℤ} {a : Polynomial ℂ} {m : ℕ} (hd : a ∣ G.Q m - Polynomial.C (G.w (i + m))) :
    a * a ∣ G.Q (m + G.n) - Polynomial.C (G.w (i + (m + G.n : ℕ))) := by
  obtain ⟨j, hj, hj'⟩ := exists_phase G.n_pos (i + m)
  have h1 := G.mult_mono hd j
  have hw : G.w (i + (m + j : ℕ)) = 0 := by
    rw [← G.w_zero, G.w_eq, sub_zero]; push_cast at hj' ⊢; rwa [← add_assoc]
  have h2 : a * a ∣ G.Q (m + j + 1) - Polynomial.C (G.w (i + (m + j + 1 : ℕ))) := by
    rw [Q_step, hw, map_zero, sub_zero, add_zero]
    rw [hw, map_zero, sub_zero] at h1
    exact mul_dvd_mul h1 h1
  have h3 := G.mult_mono h2 (G.n - (j + 1))
  have e : m + j + 1 + (G.n - (j + 1)) = m + G.n := by omega
  rw [e] at h3; exact h3

/-- `F^h` has local degree at least `2^h` at the points of `W` -/
lemma mult (h : ℕ) (i : ℤ) :
    (Polynomial.X - Polynomial.C (G.w i)) ^ 2 ^ h ∣ G.Q (h * G.n) - Polynomial.C (G.w i) :=
  by
  have key :
    ∀ h : ℕ,
      (Polynomial.X - Polynomial.C (G.w i)) ^ 2 ^ h ∣
        G.Q (h * G.n) - Polynomial.C (G.w (i + (h * G.n : ℕ))) :=
    by
    intro h
    induction h with
    | zero => simp [Q]
    | succ h ih => rw [pow_succ, mul_comm (2 ^ h) 2, two_mul, pow_add, Nat.succ_mul]; exact
        G.mult_double ih
  have hw : G.w (i + (h * G.n : ℕ)) = G.w i := by rw [G.w_eq]; exact ⟨h, by push_cast; ring⟩
  have := key h
  rw [hw] at this; exact this

lemma Sh_mem {h : ℕ} {b : ℂ} (hb : b ∈ Sh (2 ^ h)) : G.β 1 b ∈ (G.Wm (h * G.n))ᶜ := fun hm => by
  have h1 := Sh_norm (by positivity) hb
  rw [Wm, mem_ofPred_eq, G.F_iter h 1 h1.1] at hm
  exact G.β_w 1 _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1.1) (pow_ne_zero _ h1.2) hm

/-- The hypotheses of the winding argument hold. -/
lemma windData (h : ℕ) {i : ℤ} (hi : ¬((G.D.k * G.D.nm : ℕ) : ℤ) ∣ i - 1) :
    WindData G.Wᶜ (G.Wm (h * G.n))ᶜ (G.Q (h * G.n)) (G.β 1) (2 ^ h) (G.w i) :=
  by
  have hgw : ∀ b : ℂ, ‖b‖ ≤ 1 → G.β 1 b ≠ G.w i := fun b hb he =>
    by
    rcases eq_or_ne b 0 with h0 | h0
    · rw [h0, G.β_zero] at he; exact hi ((G.w_eq i 1).1 he.symm)
    · exact G.β_w 1 b hb h0 ⟨i, he.symm⟩
  have hne : G.Q (h * G.n) - Polynomial.C (G.w i) ≠ 0 := fun h0 =>
    by
    have h1 := congrArg (Polynomial.eval (G.β 1 0)) h0
    rw [Polynomial.eval_sub, Q_eval, G.F_iter h 1 (by simp), Polynomial.eval_C,
      Polynomial.eval_zero, zero_pow (by positivity)] at h1
    exact hgw 0 (by simp) (sub_eq_zero.1 h1)
  refine
    ⟨(G.Wm_finite _).isClosed.isOpen_compl,
      (isPathConnected_compl (G.Wm_finite _)).isConnected.isPreconnected, fun P hP =>
      G.univ_Q _ hP, by positivity, G.β_cont 1, G.β_inj 1, G.β_diff 1, fun b hb => by
      rw [Q_eval, G.F_iter h 1 hb], hgw, fun b hb => G.Sh_mem hb, fun hm => hm ⟨i, rfl⟩,
      hne, ?_⟩
  exact (Polynomial.le_rootMultiplicity_iff hne).2 (G.mult h i)

end Dyn
end MLC.ArmLoop

end PartH

section PartI

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center

/-- `log 2 / (2π)`, the parameter of the point `x₀` of the arm -/
noncomputable def s₀ : ℝ := Real.log 2 / (2 * π)

lemma s₀_pos : 0 < s₀ := div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma vel_int {C : ℝ} (D : Data C) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (D.vel 1) volume a b :=
  ((D.vel_cont 1).mono fun s hs => by
      rw [uIcc_of_le hab] at hs
      exact mem_Ioi.2 (ha.trans_le hs.1)).intervalIntegrable

/-- Lemma 6.9(c), for all parts of the arm outside modulus `1/2` -/
lemma arm_int {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ,
      1 ≤ K ∧
        ∀ (D : Data C) (s s' : ℝ),
          0 < s → s ≤ s' → s' ≤ s₀ → ∫ t in s..s', D.vel 1 t ≤ K * Real.log (10 * D.k) :=
  by
  obtain ⟨K, hK, h⟩ := Data.lemma_6_9c hC
  refine ⟨K, hK, fun D s s' hs hss hs' => ?_⟩
  obtain ⟨J, hJ⟩ :=
    exists_pow_lt_of_lt_one (show 0 < s / s₀ from div_pos hs s₀_pos)
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 : s₀ / 2 ^ J ≤ s :=
    by
    rw [lt_div_iff₀ s₀_pos, one_div, inv_pow] at hJ
    rw [div_eq_inv_mul]; exact hJ.le
  have h0 : 0 < s₀ / 2 ^ J := by have := s₀_pos; positivity
  refine le_trans ?_ (h D 1 J)
  refine
    intervalIntegral.integral_mono_interval h1 hss hs' ?_
      (vel_int D h0 (h1.trans (hss.trans hs')))
  refine
    (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht => D.vel_nonneg 1 (h0.trans ht.1))

/-- the change of a function along the arm, by the hyperbolic size of its derivative -/
lemma along_arm {C : ℝ} (D : Data C) {Φ Φ' : ℂ → ℂ} {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦ : ∀ t ∈ Icc a b, HasDerivAt Φ (Φ' (D.arm 1 t)) (D.arm 1 t))
    (hb : ∀ t ∈ Icc a b, ‖Φ' (D.arm 1 t)‖ ≤ c * (2 / (1 - ‖D.arm 1 t‖ ^ 2))) :
    ‖Φ (D.arm 1 b) - Φ (D.arm 1 a)‖ ≤ c * ∫ t in a..b, D.vel 1 t :=
  by
  have hd :
    ∀ t ∈ Icc a b,
      HasDerivAt (fun t => Φ (D.arm 1 t) - Φ (D.arm 1 a))
        (Φ' (D.arm 1 t) * deriv (D.arm 1) t) t :=
    fun t ht =>
    ((hΦ t ht).comp t
          (D.arm_deriv 1 (ha.trans_le ht.1)).differentiableAt.hasDerivAt).sub_const
      _
  have hI :
    ∀ t ∈ Icc a b, HasDerivAt (fun x => c * ∫ t in a..x, D.vel 1 t) (c * D.vel 1 t) t :=
    fun t ht => by
    have ht0 : 0 < t := ha.trans_le ht.1
    refine
      (intervalIntegral.integral_hasDerivAt_right (vel_int D ha ht.1) ?_
            ((D.vel_cont 1).continuousAt (Ioi_mem_nhds ht0))).const_mul
        c
    exact ((D.vel_cont 1).stronglyMeasurableAtFilter isOpen_Ioi t ht0)
  exact
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t =>
      Φ (D.arm 1 t) - Φ (D.arm 1 a)) (a := a) (b := b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
      (fun t ht => (hI t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hI t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by
        have h1 := hb t (Ico_subset_Icc_self ht)
        rw [norm_mul]
        calc
          _ ≤ c * (2 / (1 - ‖D.arm 1 t‖ ^ 2)) * ‖deriv (D.arm 1) t‖ := by gcongr
          _ = _ := by rw [Data.vel]; ring)
      (right_mem_Icc.2 hab)

/-- Schwarz–Pick for the derivative, at any point -/
lemma norm_deriv_pick {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv F z‖ / (1 - ‖F z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) :=
  by
  have h1 :=
    norm_deriv_le_pick (F := fun x => F (mob z x))
      (hF.comp (differentiableOn_mob hz) (mapsTo_mob hz)) (hm.comp (mapsTo_mob hz))
  have h2 : HasDerivAt (fun x => F (mob z x)) (deriv F z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) 0 :=
    HasDerivAt.comp_of_eq (h₂ := F) (h := mob z) 0
      (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 hz))).hasDerivAt
      (hasDerivAt_mob z) (mob_zero z).symm
  have hp := Pick.pos hz
  rw [h2.deriv, norm_mul, norm_real, Real.norm_of_nonneg hp.le, mob_zero] at h1
  have hp' := Pick.pos (mem_ball1.1 (hm (mem_ball1.2 hz)))
  rw [div_le_div_iff₀ hp' hp, one_mul]; exact h1

/-- the distance is at most the length of the arm -/
lemma dd_arm {C : ℝ} (D : Data C) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : dd (D.arm 1 a) (D.arm 1 b)
  ≤ ∫ t in a..b, D.vel 1 t := by
  set p := D.arm 1 a with hp
  have hp1 : ‖p‖ < 1 := D.arm_lt 1 ha
  have hnp : ‖-p‖ < 1 := by simpa using hp1
  set q := mob (-p) (D.arm 1 b) with hq
  have hq1 : ‖q‖ < 1 := mob_neg_lt hp1 (D.arm_lt 1 (ha.trans_le hab))
  obtain ⟨ζ, hζ, hζq⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * q = ‖q‖ := by
    by_cases h0 : q = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨conj q / ‖q‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
        rw [div_mul_eq_mul_div, conj_mul', div_eq_iff hn]; ring
  -- the hyperbolic coordinate along the diameter
  set m : ℂ → ℂ := fun z => ζ * mob (-p) z with hm
  have hmn : ∀ z : ℂ, ‖z‖ < 1 → ‖m z‖ < 1 := fun z hz => by
    rw [hm]
    simp only
    rw [norm_mul, hζ, one_mul]
    exact norm_mob_lt hnp hz
  have hmd : DifferentiableOn ℂ m (ball 0 1) := (differentiableOn_mob hnp).const_mul ζ
  have hs : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ∈ slitPlane ∧ 1 - z ∈ slitPlane := fun z hz => by
    have h1 := (abs_le.1 (abs_re_le_norm z))
    exact ⟨Or.inl (by rw [add_re, one_re]; linarith), Or.inl (by rw [sub_re, one_re]; linarith)⟩
  set ψ : ℂ → ℂ := fun z => log (1 + z) - log (1 - z) with hψ
  have hψd : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt ψ (2 / (1 - z ^ 2)) z := fun z hz => by
    obtain ⟨h1, h2⟩ := hs z hz
    have h3 := ((hasDerivAt_id' z).const_add 1).clog h1
    have h4 := ((hasDerivAt_id' z).const_sub 1).clog h2
    refine (h3.sub h4).congr_deriv ?_
    have k1 := slitPlane_ne_zero h1
    have k2 := slitPlane_ne_zero h2
    have k3 : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
      exact mul_ne_zero k1 k2
    field_simp; ring
  have hmain := along_arm D (Φ := fun z => ψ (m z)) (Φ' := fun z => 2 / (1 - m z ^ 2) * deriv m z)
    (c := 1) ha hab
    (fun t ht => by
      have hz := D.arm_lt 1 (ha.trans_le ht.1)
      exact HasDerivAt.comp (h₂ := ψ) _ (hψd _ (hmn _ hz)) (hmd.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball1.2 hz))).hasDerivAt)
    (fun t ht => by
      set z := D.arm 1 t
      have hz : ‖z‖ < 1 := D.arm_lt 1 (ha.trans_le ht.1)
      have h1 := norm_deriv_pick hmd (fun x hx => mem_ball1.2 (hmn x (mem_ball1.1 hx))) hz
      have h2 := Pick.pos (hmn z hz)
      have h3 : 1 - ‖m z‖ ^ 2 ≤ ‖1 - m z ^ 2‖ := by
        have := norm_sub_norm_le 1 (m z ^ 2); rwa [norm_one, norm_pow] at this
      rw [norm_mul, norm_div, Complex.norm_two, one_mul]
      calc 2 / ‖1 - m z ^ 2‖ * ‖deriv m z‖ ≤ 2 / (1 - ‖m z‖ ^ 2) * ‖deriv m z‖ := by gcongr
        _ = 2 * (‖deriv m z‖ / (1 - ‖m z‖ ^ 2)) := by ring
        _ ≤ 2 * (1 / (1 - ‖z‖ ^ 2)) := by gcongr
        _ = _ := by ring)
  have e1 : m (D.arm 1 b) = ‖q‖ := hζq
  have e2 : m p = 0 := by simp [hm, mob]
  have hq0 := norm_nonneg q
  have e3 : ψ (‖q‖ : ℂ) - ψ 0 = ((dd p (D.arm 1 b) : ℝ) : ℂ) := by
    rw [dd, pd_eq, ← hq, Real.log_div (by linarith) (by linarith)]
    simp only [hψ, add_zero, sub_zero, log_one]
    push_cast
    rw [← ofReal_one, ← ofReal_add, ← ofReal_sub, ofReal_log (by linarith), ofReal_log (by
      linarith)]
  simp only [e1, ← hp, e2, e3, one_mul, norm_real] at hmain
  exact (le_abs_self _).trans hmain

end MLC.ArmLoop

end PartI

section PartJ

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center

/-- the closed right half-plane -/
def Hr : Set ℂ := {y | 0 ≤ y.re}

lemma Hr_convex : Convex ℝ Hr := convex_halfSpace_re_ge 0
lemma zero_Hr : (0 : ℂ) ∈ Hr := by simp [Hr]
lemma exp_Hr {y : ℂ} (hy : y ∈ Hr) : ‖exp (-y)‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff, neg_re]; exact neg_nonpos.2 hy
lemma real_Hr {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) ∈ Hr := by simpa [Hr] using ht

namespace Dyn
variable {C : ℝ} (G : Dyn C)

lemma X_open : IsOpen G.Wᶜ := G.W_finite.isClosed.isOpen_compl

lemma exists_A :
    ∃ A : ℂ → ℂ,
      ContinuousOn A Hr ∧
        (∀ y ∈ Hr, ‖A y‖ < 1) ∧ (∀ y ∈ Hr, G.pr (A y) = G.β 1 (exp (-y))) ∧ A 0 = 0 :=
  G.pr_univ.lift_convex G.X_open Hr_convex (g := fun y => G.β 1 (exp (-y)))
    ((G.β_cont 1).comp (by fun_prop) fun y hy => mem_closedBall_zero_iff.2 (exp_Hr hy))
    (fun y hy => G.β_w 1 _ (exp_Hr hy) (exp_ne_zero _)) zero_Hr (by simp)
    (by rw [G.pr_zero]; simp)

/--
The lift to the based disk of the closed basin `D₁` without `w₁`, in the coordinate `y` with `b₁ =
e^{-y}`.
-/
noncomputable def A : ℂ → ℂ :=
  G.exists_A.choose
lemma A_cont : ContinuousOn G.A Hr := G.exists_A.choose_spec.1
lemma A_lt {y : ℂ} (hy : y ∈ Hr) : ‖G.A y‖ < 1 := G.exists_A.choose_spec.2.1 y hy
lemma A_pr {y : ℂ} (hy : y ∈ Hr) : G.pr (G.A y) = G.β 1 (exp (-y)) :=
  G.exists_A.choose_spec.2.2.1 y hy
lemma A_zero : G.A 0 = 0 := G.exists_A.choose_spec.2.2.2

/-- the lifted arm -/
lemma A_arm {s : ℝ} (hs : 0 < s) : G.A ((2 * π * s : ℝ) : ℂ) = G.D.arm 1 s := by
  classical
  have hpi := Real.pi_pos
  set a : ℝ → ℂ := fun t => if t ≤ 0 then 0 else G.D.arm 1 t with ha
  have ha0 : ∀ t, 0 < t → a t = G.D.arm 1 t := fun t ht => ite_eq_right (not_le.2 ht)
  have hac : ContinuousOn a (Ici 0) := fun t ht =>
    by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
    · rw [← h, ← insert_Ioi, continuousWithinAt_insert_self]
      have h1 : a 0 = 0 := ite_eq_left le_rfl
      rw [ContinuousWithinAt, h1]
      exact
        G.arm_zero.congr'
          (by filter_upwards [self_mem_nhdsWithin] with t ht using (ha0 t ht).symm)
    · have h1 : ContinuousAt (G.D.arm 1) t := (G.D.arm_deriv 1 h).continuousAt
      exact
        (h1.congr
            (by
              filter_upwards [lt_mem_nhds h] with x hx using
                (ha0 x hx).symm)).continuousWithinAt
  have hm : ∀ t : ℝ, 0 ≤ t → ((2 * π * t : ℝ) : ℂ) ∈ Hr := fun t ht =>
    real_Hr (by positivity)
  have key :=
    lift_eq (S := Ici (0 : ℝ)) isPreconnected_Ici (q := G.pr) (f := fun t =>
      G.A ((2 * π * t : ℝ) : ℂ)) (g := a) (G.A_cont.comp (by fun_prop) hm) hac
      (fun t ht => G.pr_univ.inj_near (G.A_lt (hm t ht)))
      (fun t ht => by
        rw [G.A_pr (hm t ht)]
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
        · have h1 : a t = 0 := ite_eq_left h.ge
          rw [h1, G.pr_zero, ← h]; simp
        · rw [ha0 t h, G.pr_arm t h, ← ofReal_neg, ← ofReal_exp])
      (mem_Ici.2 le_rfl)
      (by
        have h1 : a 0 = 0 := ite_eq_left le_rfl
        rw [h1]; simp only [mul_zero, ofReal_zero]; exact G.A_zero)
  rw [← ha0 s hs]; exact key s hs.le

lemma Y_open (m : ℕ) : IsOpen (G.Wm m)ᶜ := (G.Wm_finite m).isClosed.isOpen_compl
lemma Y_surj (m : ℕ) {P : ℂ → ℂ} (hP : Univ (G.Wm m)ᶜ P) :
    ∀ y ∈ (G.Wm m)ᶜ, ∃ u : ℂ, ‖u‖ < 1 ∧ P u = y := fun y hy =>
  by
  obtain ⟨u, hu, h⟩ :=
    hP.surj (G.Y_open m) (isPathConnected_compl (G.Wm_finite m)).isConnected.isPreconnected
      y hy
  exact ⟨u, mem_ball1.1 hu, h⟩

lemma iter_inj_near (m : ℕ) {P : ℂ → ℂ} (hP : Univ (G.Wm m)ᶜ P) {z : ℂ}
    (hz : z ∈ (G.Wm m)ᶜ) : ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn (f G.c)^[m] V :=
  by
  obtain ⟨u, hu, rfl⟩ := G.Y_surj m hP z hz
  obtain ⟨V, h1, h2, h3⟩ := (G.univ_Q m hP).inj_near hu
  refine
    ⟨P '' (V ∩ ball 0 1),
      hP.open_image (G.Y_open m) (h1.inter isOpen_ball) inter_subset_right,
      ⟨u, ⟨h2, mem_ball1.2 hu⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [h3 hx.1 hy.1 (by simp only [G.Q_eval]; exact hxy)]

/--
**Pulling back by `F^h`**: the lifts from `Y` over the closed basin, along the internal ray of an
angle `j / 2^h` (`ζ = e(j / 2^h)`).
-/
lemma spoke (h : ℕ) {P : ℂ → ℂ} (hP : Univ (G.Wm (h * G.n))ᶜ P) {ζ : ℂ}
    (hζ : ζ ^ 2 ^ h = 1) :
    ∃ T : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 → ‖T z‖ < 1) ∧
        ContinuousOn T (ball 0 1) ∧
          (∀ z : ℂ, ‖z‖ < 1 → (f G.c)^[h * G.n] (P (T z)) = G.pr z) ∧
            (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dd (T x) (T y) = dd x y) ∧
              ∀ y ∈ Hr, P (T (G.A y)) = G.β 1 (ζ * exp (-y / 2 ^ h)) :=
  by
  have hM : 0 < 2 ^ h := by positivity
  have hζn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 this
  have hζY : ζ ∈ Sh (2 ^ h) := by right; exact ⟨1, by norm_num, by rw [hζ]; simp⟩
  obtain ⟨a, ha, hPa⟩ := G.Y_surj _ hP _ (G.Sh_mem hζY)
  obtain ⟨T, k1, k2, k3, k4, k5⟩ :=
    transfer G.pr_univ (G.univ_Q _ hP) (a := 0) (by simp) ha
      (by rw [G.Q_eval, hPa, G.F_iter h 1 hζn.le, hζ, G.pr_zero])
  have hQT : ∀ z : ℂ, ‖z‖ < 1 → (f G.c)^[h * G.n] (P (T z)) = G.pr z := fun z hz => by
    rw [← G.Q_eval]; exact k3 z hz
  have hpow : ∀ y : ℂ, (ζ * exp (-y / 2 ^ h)) ^ 2 ^ h = exp (-y) := fun y => by
    rw [mul_pow, hζ, one_mul, ← exp_natCast_mul]; congr 1; push_cast; field_simp
  have hle : ∀ y ∈ Hr, ‖ζ * exp (-y / 2 ^ h)‖ ≤ 1 := fun y hy =>
    by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 ?_
    rw [← norm_pow, hpow]; exact exp_Hr hy
  refine ⟨T, fun z hz => mem_ball1.1 (k2 (mem_ball1.2 hz)), k1.continuousOn, hQT, k5, ?_⟩
  refine
    lift_eq Hr_convex.isPreconnected (q := (f G.c)^[h * G.n]) (f := fun y => P (T (G.A y)))
      (g := fun y => G.β 1 (ζ * exp (-y / 2 ^ h)))
      (hP.diff.continuousOn.comp
        (k1.continuousOn.comp G.A_cont fun y hy => mem_ball1.2 (G.A_lt hy)) fun y hy =>
        k2 (mem_ball1.2 (G.A_lt hy)))
      ((G.β_cont 1).comp (by fun_prop) fun y hy => mem_closedBall_zero_iff.2 (hle y hy))
      (fun y hy => G.iter_inj_near _ hP (hP.maps (k2 (mem_ball1.2 (G.A_lt hy)))))
      (fun y hy => ?_) zero_Hr ?_
  · rw [hQT _ (G.A_lt hy), G.A_pr hy, G.F_iter h 1 (hle y hy), hpow]
  · simp only [G.A_zero, k4, hPa]; simp

/-! ### The change of the argument along `Σ₀` -/

lemma inj_at_arm (hC : 1 ≤ C) {b : ℂ} (hb : b ∈ S₀) {P : ℂ → ℂ} (hP : Univ G.Wᶜ P)
    (h0 : P 0 = G.β 1 b) : InjOn P (ball 0 (1 / (4 * C))) :=
  by
  have h1 := G.inj_arm b hb
  rw [← h0] at h1
  have := Inj.ball h1 hP (by rw [div_le_one (by linarith)]; exact hC)
  rwa [div_div, mul_comm C 4] at this

lemma exp_S₀ {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.log 2) : exp (-(t : ℂ)) ∈ S₀ := by
  right
  refine ⟨Real.exp (-t), ⟨?_, by rw [Real.exp_le_one_iff]; linarith⟩, by push_cast; rfl⟩
  have : Real.exp (-Real.log 2) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  rwa [Real.exp_neg, Real.exp_log two_pos, ← one_div] at this

lemma two_pi_s₀ : 2 * π * s₀ = Real.log 2 := by rw [s₀]; field_simp

/-- the arm part -/
lemma var_arm (hC : 1 ≤ C) {i : ℤ} {ℓ : ℂ → ℂ} (hℓ : ContinuousOn ℓ (closedBall 0 1))
    (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = G.β 1 b - G.w i) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ s₀) :
    ‖ℓ (exp (-((2 * π * s : ℝ) : ℂ))) - ℓ (1 / 2)‖ ≤ 8 * C * ∫ t in s..s₀, G.D.vel 1 t :=
  by
  have hpi := Real.pi_pos
  have hC0 : 0 < C := by linarith
  have hwX : G.w i ∉ G.Wᶜ := fun h => h ⟨i, rfl⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_logP G.pr_univ hwX
  have hmem : ∀ t ∈ Icc s s₀, (0 ≤ 2 * π * t ∧ 2 * π * t ≤ Real.log 2) := fun t ht => by
    rw [← two_pi_s₀];
    exact ⟨by have := hs.trans_le ht.1; positivity, by have := ht.2; gcongr⟩
  have h1 :=
    along_arm G.D (Φ := Φ) (Φ' := fun z => deriv G.pr z / (G.pr z - G.w i)) (c := 8 * C) hs
      hs' (fun t ht => hΦ _ (G.D.arm_lt 1 (hs.trans_le ht.1)))
      (fun t ht => by
        have ht0 := hs.trans_le ht.1
        set v := G.D.arm 1 t with hv
        have hv1 : ‖v‖ < 1 := G.D.arm_lt 1 ht0
        have hb := exp_S₀ (hmem t ht).1 (hmem t ht).2
        have hprv : G.pr v = G.β 1 (exp (-((2 * π * t : ℝ) : ℂ))) := by
          rw [hv, ← G.A_arm ht0, G.A_pr (real_Hr (hmem t ht).1)]
        have h2 :=
          rate G.pr_univ hwX hv1 (s := 1 / (4 * C)) (by positivity)
            (by rw [div_le_one (by positivity)]; linarith)
            (G.inj_at_arm hC hb (univ_mob G.pr_univ hv1)
              (by simp only [mob_zero]; exact hprv))
        have h3 : 0 < ‖G.pr v - G.w i‖ :=
          norm_pos_iff.2 fun h => hwX (sub_eq_zero.1 h ▸ G.pr_univ.maps (mem_ball1.2 hv1))
        have h4 := Pick.pos hv1
        rw [norm_div, div_le_iff₀ h3]
        have h5 :
          8 * C * (2 / (1 - ‖v‖ ^ 2)) *
              (1 / (4 * C) * (‖deriv G.pr v‖ * (1 - ‖v‖ ^ 2)) / 4) =
            ‖deriv G.pr v‖ :=
          by field_simp; norm_num
        calc
          _ =
              8 * C * (2 / (1 - ‖v‖ ^ 2)) *
                (1 / (4 * C) * (‖deriv G.pr v‖ * (1 - ‖v‖ ^ 2)) / 4) :=
            h5.symm
          _ ≤ _ := by gcongr)
  have hmH : ∀ t ∈ Icc s s₀, ((2 * π * t : ℝ) : ℂ) ∈ Hr := fun t ht => real_Hr (hmem t ht).1
  have h2 :=
    log_unique (S := Icc s s₀) isPreconnected_Icc (L₁ := fun t =>
      ℓ (exp (-((2 * π * t : ℝ) : ℂ)))) (L₂ := fun t => Φ (G.D.arm 1 t))
      (hℓ.comp (by fun_prop) fun t ht => mem_closedBall_zero_iff.2 (exp_Hr (hmH t ht)))
      (fun t ht =>
        ((hΦ _ (G.D.arm_lt 1 (hs.trans_le ht.1))).continuousAt.comp
            (G.D.arm_deriv 1 (hs.trans_le ht.1)).continuousAt).continuousWithinAt)
      (fun t ht => by
        rw [hℓe _ (exp_Hr (hmH t ht)), hΦe _ (G.D.arm_lt 1 (hs.trans_le ht.1)), ←
          G.A_arm (hs.trans_le ht.1), G.A_pr (hmH t ht)])
      (left_mem_Icc.2 hs') (right_mem_Icc.2 hs')
  have e : exp (-((2 * π * s₀ : ℝ) : ℂ)) = 1 / 2 := by
    rw [two_pi_s₀, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos];
    push_cast; norm_num
  simp only [e] at h2
  rw [norm_sub_rev, h2]; exact h1

/-- the circle -/
lemma var_circle {i : ℤ} (hi : ¬ ((G.D.k * G.D.nm : ℕ) : ℤ) ∣ i - 1) {ℓ : ℂ → ℂ} (hℓ :
    ContinuousOn ℓ (closedBall 0 1))
    (hℓe : ∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = G.β 1 b - G.w i) {b : ℂ} (hb : ‖b‖ = 1 / 2)
        : ‖ℓ b - ℓ (1 / 2)‖ ≤ 8 := by
  have hgw := (G.windData 0 hi).gw
  have hne : ∀ z ∈ ball (0 : ℂ) 1, G.β 1 z - G.w i ≠ 0 := fun z hz => sub_ne_zero.2 (hgw z
      (mem_ball1.1 hz).le)
  obtain ⟨Λ, -, h1, h2⟩ := Koebe.exists_log ((G.β_diff 1).sub_const (G.w i)) hne
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hder : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv (fun z => G.β 1 z - G.w i)
      z / (G.β 1 z - G.w i)‖ ≤ 8 := fun z hz => by
    have hz' := mem_closedBall_zero_iff.1 hz
    have hbs : ball z (1 / 2) ⊆ ball 0 1 := fun y hy => by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball1]; calc ‖y‖ = ‖(y - z) + z‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < 1 := by linarith
    have h3 := quarter' (a := z) (r := 1 / 2) (by norm_num) ((G.β_diff 1).mono hbs)
        ((G.β_inj 1).mono (hbs.trans ball_subset_closedBall))
    have h4 : 1 / 2 * ‖deriv (G.β 1) z‖ / 4 ≤ ‖G.β 1 z - G.w i‖ := by
      by_contra! hc
      obtain ⟨y, hy, hyw⟩ := h3 (show G.w i ∈ ball (G.β 1 z)
        _ by rw [mem_ball, dist_comm, dist_eq_norm]; exact hc)
      exact hgw y (mem_ball1.1 (hbs hy)).le hyw
    rw [norm_div, deriv_sub_const, div_le_iff₀ (norm_pos_iff.2 (hne z (hsub hz)))]; linarith
  have hhalf : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by rw [mem_closedBall_zero_iff]; norm_num
  have hb' : b ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_zero_iff.2 hb.le
  have h3 := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f :=
      Λ)
    (f' := fun z => deriv (fun z => G.β 1 z - G.w i) z / (G.β 1 z - G.w i)) (fun z hz => (h1 z
        (hsub hz)).hasDerivWithinAt) hder hhalf hb'
  have h4 := log_unique (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (L₁ := ℓ)
    (L₂ := fun z => Λ z + log (G.β 1 0 - G.w i)) (hℓ.mono ball_subset_closedBall)
    (ContinuousOn.add (fun z hz => (h1 z hz).continuousAt.continuousWithinAt) continuousOn_const)
    (fun z hz => by
      rw [hℓe z (mem_ball1.1 hz).le, exp_add, h2 z hz, exp_log (hne 0 (mem_ball_self one_pos)),
          div_mul_cancel₀ _ (hne 0 (mem_ball_self one_pos))])
    (hsub hhalf) (hsub hb')
  rw [h4, add_sub_add_right_eq_sub]
  refine h3.trans ?_
  have h5 : ‖b - 1 / 2‖ ≤ 1 := (norm_sub_le _ _).trans (by rw [hb]; norm_num)
  linarith

/-- **the change of `log (z - w_i)` between points of `Σ₀` is at most `C log (10 k)`** -/
theorem var_S₀ (hC : 1 ≤ C) :
    ∃ A₀ : ℝ,
      1 ≤ A₀ ∧
        ∀ (G : Dyn C) (i : ℤ),
          ¬((G.D.k * G.D.nm : ℕ) : ℤ) ∣ i - 1 →
            ∀ ℓ : ℂ → ℂ,
              ContinuousOn ℓ (closedBall 0 1) →
                (∀ b : ℂ, ‖b‖ ≤ 1 → exp (ℓ b) = G.β 1 b - G.w i) →
                  ∀ b ∈ S₀, ∀ b' ∈ S₀, ‖ℓ b' - ℓ b‖ ≤ A₀ * Real.log (10 * G.D.k) :=
  by
  obtain ⟨K, hK, hI⟩ := arm_int hC
  refine ⟨2 * (8 * C * K + 8), by nlinarith, fun G i hi ℓ hℓ hℓe => ?_⟩
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hlog : 1 ≤ Real.log (10 * G.D.k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hpi := Real.pi_pos
  have key : ∀ b ∈ S₀, ‖ℓ b - ℓ (1 / 2)‖ ≤ (8 * C * K + 8) * Real.log (10 * G.D.k) :=
    by
    have harm :
      ∀ s : ℝ,
        0 < s →
          s ≤ s₀ →
            ‖ℓ (exp (-((2 * π * s : ℝ) : ℂ))) - ℓ (1 / 2)‖ ≤
              (8 * C * K + 8) * Real.log (10 * G.D.k) :=
      fun s hs hs' => by
      refine (G.var_arm hC hℓ hℓe hs hs').trans ?_
      have := hI G.D s s₀ hs hs' le_rfl
      calc
        _ ≤ 8 * C * (K * Real.log (10 * G.D.k)) := by gcongr
        _ ≤ _ := by nlinarith
    rintro b (hb | ⟨t, ht, rfl⟩)
    · refine (G.var_circle hi hℓ hℓe hb).trans ?_
      have : 0 ≤ 8 * C * K := by positivity
      nlinarith
    · rcases eq_or_lt_of_le ht.2 with h | h
      · -- the vertex, by continuity
        have h1 :
          Tendsto (fun s : ℝ => ℓ (exp (-((2 * π * s : ℝ) : ℂ)))) (𝓝[>] 0)
            (𝓝 (ℓ (exp (-((2 * π * (0 : ℝ) : ℝ) : ℂ))))) :=
          by
          have h2 : ContinuousOn (fun s : ℝ => ℓ (exp (-((2 * π * s : ℝ) : ℂ)))) (Ici 0) :=
            hℓ.comp (by fun_prop) fun s hs =>
              mem_closedBall_zero_iff.2
                (exp_Hr (real_Hr (by have : (0 : ℝ) ≤ s := hs; positivity)))
          exact (h2 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        have h3 :=
          le_of_tendsto ((h1.sub_const (ℓ (1 / 2))).norm)
            (by filter_upwards [Ioc_mem_nhdsGT s₀_pos] with s hs using harm s hs.1 hs.2)
        rw [h]; simpa using h3
      · have ht0 : 0 < t := by linarith [ht.1]
        set s := -Real.log t / (2 * π) with hs
        have hl : 0 < -Real.log t := neg_pos.2 (Real.log_neg ht0 h)
        have hs0 : 0 < s := by positivity
        have e : 2 * π * s = -Real.log t := by rw [hs]; field_simp
        have hs1 : s ≤ s₀ :=
          by
          have h1 : 2 * π * s ≤ 2 * π * s₀ :=
            by
            rw [e, two_pi_s₀]
            have := Real.log_le_log (by norm_num) ht.1
            rw [one_div, Real.log_inv] at this; linarith
          exact le_of_mul_le_mul_left h1 (by positivity)
        have h2 := harm s hs0 hs1
        rw [e, ← ofReal_neg, neg_neg, ← ofReal_exp, Real.exp_log ht0] at h2
        exact h2
  intro b hb b' hb'
  have h1 : ℓ b' - ℓ b = (ℓ b' - ℓ (1 / 2)) - (ℓ b - ℓ (1 / 2)) := by ring
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  linarith [key b hb, key b' hb']

end Dyn
end MLC.ArmLoop

end PartJ

section PartK

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center

namespace Dyn
variable {C : ℝ} (G : Dyn C)

/-! ### The net of `Σ_h` -/

/-- the points `y` over `Σ₀`: the arm and the circle -/
def Yl : Set ℂ :=
  {y |
    (∃ t ∈ Icc (0 : ℝ) (Real.log 2), y = t) ∨
      ∃ θ ∈ Icc (0 : ℝ) (2 * π), y = Real.log 2 - θ * I}

lemma circ_re (θ : ℝ) : ((Real.log 2 : ℂ) - θ * I).re = Real.log 2 := by
  rw [sub_re, ofReal_re, mul_I_re, ofReal_im]; ring

lemma Yl_Hr {y : ℂ} (hy : y ∈ Yl) : y ∈ Hr := by
  rcases hy with ⟨t, ht, rfl⟩ | ⟨θ, -, rfl⟩
  · exact real_Hr ht.1
  · have := Real.log_pos (one_lt_two (α := ℝ)); simp only [Hr, mem_ofPred_eq]
    rw [circ_re]; exact this.le

lemma norm_exp_circle (θ : ℝ) : ‖exp (-((Real.log 2 : ℂ) - θ * I))‖ = 1 / 2 := by
  rw [norm_exp]
  have : (-((Real.log 2 : ℂ) - θ * I)).re = -Real.log 2 := by
    rw [neg_re, circ_re]
  rw [this, Real.exp_neg, Real.exp_log two_pos, one_div]

lemma Yl_S₀ {y : ℂ} (hy : y ∈ Yl) : exp (-y) ∈ S₀ := by
  rcases hy with ⟨t, ht, rfl⟩ | ⟨θ, -, rfl⟩
  · exact exp_S₀ ht.1 ht.2
  · left; exact norm_exp_circle θ

lemma exists_Yl {b : ℂ} (hb : b ∈ S₀) : ∃ y ∈ Yl, exp (-y) = b :=
  by
  rcases hb with h | ⟨t, ht, rfl⟩
  · -- the argument in `[0, 2π)`
    have hb0 : b ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ ∈ Icc (0 : ℝ) (2 * π), exp (θ * I) = exp (arg b * I) :=
      by
      have h1 := neg_pi_lt_arg b
      have h2 := arg_le_pi b
      rcases le_or_gt 0 (arg b) with h3 | h3
      · exact ⟨arg b, ⟨h3, by linarith [Real.pi_pos]⟩, rfl⟩
      · refine ⟨arg b + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
        push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    refine ⟨_, Or.inr ⟨θ, hθ, rfl⟩, ?_⟩
    rw [neg_sub, sub_eq_add_neg, exp_add, hθ', ← ofReal_neg, ← ofReal_exp, Real.exp_neg,
      Real.exp_log two_pos, ← one_div, ← h, mul_comm]
    exact norm_mul_exp_arg_mul_I b
  · have ht0 : 0 < t := by linarith [ht.1]
    refine
      ⟨_, Or.inl ⟨-Real.log t, ⟨neg_nonneg.2 (Real.log_nonpos ht0.le ht.2), ?_⟩, rfl⟩, ?_⟩
    · have := Real.log_le_log (by norm_num) ht.1
      rw [one_div, Real.log_inv] at this; linarith
    · rw [← ofReal_neg, neg_neg, ← ofReal_exp, Real.exp_log ht0]

/-- nearby points of the circle -/
lemma dd_circle {θ θ' : ℝ} (h : |θ - θ'| ≤ 1 / 2) : dd (G.A (Real.log 2 - θ * I))
    (G.A (Real.log 2 - θ' * I)) ≤ 1 := by
  have hl := Real.log_two_gt_d9
  have hre : ∀ x : ℝ, ((Real.log 2 : ℂ) - x * I).re = Real.log 2 := circ_re
  have hl0 : 0 < Real.log 2 := by linarith
  set y : ℂ := Real.log 2 - θ * I with hy
  set y' : ℂ := Real.log 2 - θ' * I with hy'
  have hw : 0 < y.re := by rw [hre]; exact hl0
  have hw' : 0 < y'.re := by rw [hre]; exact hl0
  have hyH : y ∈ Hr := hw.le
  -- a holomorphic lift
  have hpd : ∀ z : ℂ, ‖z‖ < 1 → hp y z ∈ Hr := fun z hz => (hp_re hw hz).le
  have hd : DifferentiableOn ℂ (fun z => G.β 1 (exp (-hp y z))) (ball 0 1) :=
    (G.β_diff 1).comp (fun z hz => ((hasDerivAt_hp y (mem_ball1.1
        hz)).differentiableAt.neg.cexp).differentiableWithinAt)
      fun z hz => by
        rw [mem_ball1, norm_exp, Real.exp_lt_one_iff, neg_re]; exact neg_neg_of_pos (hp_re hw
            (mem_ball1.1 hz))
  obtain ⟨B, k1, k2, k3, k4⟩ := G.pr_univ.lift _ hd (fun z hz => G.β_w 1 _ (exp_Hr (hpd z
      (mem_ball1.1 hz))) (exp_ne_zero _)) 0 (by simp)
    (G.A y) (mem_ball1.2 (G.A_lt hyH)) (by rw [G.A_pr hyH, hp_zero])
  have hcont : ContinuousOn (fun z => G.A (hp y z)) (ball 0 1) :=
    G.A_cont.comp (fun z hz => (hasDerivAt_hp y (mem_ball1.1 hz)).continuousAt.continuousWithinAt)
        fun z hz => hpd z (mem_ball1.1 hz)
  have heq := lift_eq (S := ball (0 : ℂ) 1) (convex_ball _ _).isPreconnected (q := G.pr)
      k1.continuousOn hcont
    (fun z hz => G.pr_univ.inj_near (mem_ball1.1 (k2 hz))) (fun z hz => by rw [k3 z hz,
        G.A_pr (hpd z (mem_ball1.1 hz))])
    (mem_ball_self one_pos) (by rw [k4, hp_zero])
  have hz := hpi_lt hw hw'
  have h1 := heq _ (mem_ball1.2 hz)
  rw [hp_hpi hw hw'] at h1
  have h2 := dd_map k1 k2 (a := 0) (b := hpi y y') (by simp) hz
  rw [k4, h1] at h2
  refine h2.trans ?_
  have h3 : ‖hpi y y'‖ ≤ 1 / 4 / Real.log 2 := by
    have e1 : ‖y' - y‖ ≤ 1 / 2 := by
      have : y' - y = ((θ - θ' : ℝ) : ℂ) * I := by rw [hy, hy']; push_cast; ring
      rw [this, norm_mul, norm_I, mul_one, norm_real]; exact h
    have e2 : 2 * Real.log 2 ≤ ‖y' + conj y‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [add_re, conj_re, hre, hre]; linarith
    rw [hpi, norm_div, div_div, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have h4 : ‖hpi y y'‖ ≤ 0.37 := h3.trans (by rw [div_le_iff₀ hl0]; linarith)
  rw [← Real.exp_le_exp, exp_dd_zero hz, Pick.E, div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_one_gt_d9]

/-- nearby points of the arm -/
lemma dd_arm' {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    dd (G.A ((2 * π * s : ℝ) : ℂ)) (G.A ((2 * π * s' : ℝ) : ℂ)) ≤
      ∫ t in s..s', G.D.vel 1 t :=
  by rw [G.A_arm hs, G.A_arm (hs.trans_le hss)]; exact dd_arm G.D hs hss
/-- a `1`-net of `Σ₀` in the based disk, with `C log (10 k)` points -/
lemma net₀ (hC : 1 ≤ C) : ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ G : Dyn C, ∃ Ys : Finset ℂ, (Ys : Set ℂ)
  ⊆ Yl ∧ (Ys.card : ℝ) ≤ K₁ * Real.log (10 * G.D.k) ∧
    ∀ y ∈ Yl, ∃ y' ∈ Ys, dd (G.A y) (G.A y') ≤ 1 := by
  classical
  obtain ⟨K, hK, hI⟩ := arm_int hC
  refine ⟨K + 17, by linarith, fun G => ?_⟩
  have hpi := Real.pi_pos
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hlog : 1 ≤ Real.log (10 * G.D.k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  set V : ℝ → ℝ := fun s => ∫ t in s..s₀, G.D.vel 1 t with hV
  have hV0 : ∀ s, 0 < s → s ≤ s₀ → 0 ≤ V s := fun s hs hs' =>
    intervalIntegral.integral_nonneg hs' fun t ht => G.D.vel_nonneg 1 (hs.trans_le ht.1)
  have hVd : ∀ s s', 0 < s → s ≤ s' → s' ≤ s₀ → dd (G.A ((2 * π * s : ℝ) : ℂ)) (G.A ((2 * π * s' :
    ℝ) : ℂ)) ≤ V s - V s' := fun s s' h1 h2 h3 => by
    refine (G.dd_arm' h1 h2).trans (le_of_eq ?_)
    have := intervalIntegral.integral_add_adjacent_intervals (vel_int G.D h1 h2) (vel_int G.D
      (h1.trans_le h2) h3)
    simp only [hV]; linarith
  set m := ⌊K * Real.log (10 * G.D.k)⌋₊ with hm
  -- one point in each class
  let S : ℕ → Set ℝ := fun j => {s | 0 < s ∧ s ≤ s₀ ∧ ⌊V s⌋₊ = j}
  let pt : ℕ → ℝ := fun j => if h : (S j).Nonempty then h.choose else 0
  have hpt : ∀ j, (S j).Nonempty → pt j ∈ S j := fun j h => by simp only [pt, dite_eq_left h]; exact
    h.choose_spec
  have hpt0 : ∀ j, 0 ≤ pt j ∧ pt j ≤ s₀ := fun j => by
    by_cases h : (S j).Nonempty
    · exact ⟨(hpt j h).1.le, (hpt j h).2.1⟩
    · simp only [pt, dite_eq_right h]; exact ⟨le_rfl, s₀_pos.le⟩
  set Y₁ : Finset ℂ := (Finset.range (m + 1)).image fun j => ((2 * π * pt j : ℝ) : ℂ)
  set Y₂ : Finset ℂ := (Finset.range 14).image fun j : ℕ => (Real.log 2 : ℂ) - ((min (j / 2 : ℝ)
    (2 * π) : ℝ) : ℂ) * I
  refine ⟨insert 0 (Y₁ ∪ Y₂), ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inl ⟨0, ⟨le_rfl, Real.log_nonneg one_le_two⟩, by simp⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      refine Or.inl ⟨_, ⟨by have := (hpt0 j).1; positivity, ?_⟩, rfl⟩
      rw [← two_pi_s₀]; have := (hpt0 j).2; gcongr
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact Or.inr ⟨_, ⟨by positivity, min_le_right _ _⟩, rfl⟩
  · have h1 : (insert 0 (Y₁ ∪ Y₂)).card ≤ (m + 1) + 14 + 1 := by
      have a1 := Finset.card_insert_le (0 : ℂ) (Y₁ ∪ Y₂)
      have a2 := Finset.card_union_le Y₁ Y₂
      have a3 : Y₁.card ≤ m + 1 := Finset.card_image_le.trans (by rw [Finset.card_range])
      have a4 : Y₂.card ≤ 14 := Finset.card_image_le.trans (by rw [Finset.card_range])
      omega
    have h2 : (m : ℝ) ≤ K * Real.log (10 * G.D.k) := Nat.floor_le (by positivity)
    have h3 : ((insert 0 (Y₁ ∪ Y₂)).card : ℝ) ≤ (m + 1) + 14 + 1 := by exact_mod_cast h1
    nlinarith
  · rintro y (⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · rcases eq_or_lt_of_le ht.1 with h | h
      · exact ⟨0, Finset.mem_insert_self _ _, by rw [← h, ofReal_zero, dd_self]; exact zero_le_one⟩
      · set s := t / (2 * π) with hs
        have hs0 : 0 < s := by positivity
        have e : 2 * π * s = t := by rw [hs]; field_simp
        have hs1 : s ≤ s₀ := by rw [hs, s₀]; have := ht.2; gcongr
        have hmem : s ∈ S ⌊V s⌋₊ := ⟨hs0, hs1, rfl⟩
        obtain ⟨p1, p2, p3⟩ := hpt _ ⟨s, hmem⟩
        have hr : ⌊V s⌋₊ ∈ Finset.range (m + 1) := by
          rw [Finset.mem_range, Nat.lt_succ_iff]; exact Nat.floor_le_floor (hI G.D s s₀ hs0 hs1
            le_rfl)
        refine ⟨((2 * π * pt ⌊V s⌋₊ : ℝ) : ℂ), Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨_, hr, rfl⟩)), ?_⟩
        rw [← e]
        have q1 := Nat.floor_le (hV0 s hs0 hs1)
        have q2 := Nat.lt_floor_add_one (V s)
        have q3 := Nat.floor_le (hV0 _ p1 p2)
        have q4 := Nat.lt_floor_add_one (V (pt ⌊V s⌋₊))
        rw [p3] at q3 q4
        rcases le_total s (pt ⌊V s⌋₊) with h' | h'
        · exact (hVd _ _ hs0 h' p2).trans (by linarith)
        · rw [dd_comm]; exact (hVd _ _ p1 h' hs1).trans (by linarith)
    · have h1 : ⌊2 * θ⌋₊ < 14 := by
        rw [Nat.floor_lt (by linarith [hθ.1])]; have := Real.pi_lt_d2; push_cast; linarith [hθ.2]
      have h2 := Nat.floor_le (show 0 ≤ 2 * θ by linarith [hθ.1])
      have h3 := Nat.lt_floor_add_one (2 * θ)
      refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⌊2 * θ⌋₊,
        Finset.mem_range.2 h1, rfl⟩)), ?_⟩
      refine G.dd_circle ?_
      rw [min_eq_left (by linarith [hθ.2]), abs_le]; constructor <;> linarith

/--
**the net of `Σ_h`**: `C 2^h log (10 k)` points, counted over `Σ₀` with at most `2^h` preimages at
each point
-/
theorem net (hC : 1 ≤ C) :
    ∃ K₁ : ℝ,
      1 ≤ K₁ ∧
        ∀ (G : Dyn C) (h : ℕ),
          ∃ N : Finset ℂ,
            (N : Set ℂ) ⊆ Sh (2 ^ h) ∧
              (N.card : ℝ) ≤ 2 ^ h * (K₁ * Real.log (10 * G.D.k)) ∧
                ∀ P : ℂ → ℂ,
                  Univ (G.Wm (h * G.n))ᶜ P →
                    ∀ b ∈ Sh (2 ^ h), ∃ b' ∈ N, Near P 1 (G.β 1 b) (G.β 1 b') :=
  by
  classical
  obtain ⟨K₁, hK₁, hnet⟩ := net₀ hC
  refine ⟨K₁, hK₁, fun G h => ?_⟩
  obtain ⟨Ys, h1, h2, h3⟩ := hnet G
  have hM : 0 < 2 ^ h := by positivity
  set R : Finset ℂ := (Polynomial.nthRoots (2 ^ h) (1 : ℂ)).toFinset with hR
  have hRmem : ∀ ζ : ℂ, ζ ∈ R ↔ ζ ^ 2 ^ h = 1 := fun ζ => by
    rw [hR, Multiset.mem_toFinset, Polynomial.mem_nthRoots hM]
  have hRc : R.card ≤ 2 ^ h :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hpow : ∀ ζ y : ℂ, ζ ^ 2 ^ h = 1 → (ζ * exp (-y / 2 ^ h)) ^ 2 ^ h = exp (-y) :=
    fun ζ y hζ => by
    rw [mul_pow, hζ, one_mul, ← exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  refine
    ⟨(R ×ˢ Ys).image fun x => x.1 * exp (-x.2 / 2 ^ h), fun b hb => ?_, ?_, fun P hP b hb =>
      ?_⟩
  · obtain ⟨⟨ζ, y⟩, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.1 hx
    rw [Sh, mem_ofPred_eq, hpow _ _ ((hRmem _).1 hx1)]; exact Yl_S₀ (h1 hx2)
  · refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
    rw [Finset.card_product, Nat.cast_mul]
    have : (R.card : ℝ) ≤ 2 ^ h := by exact_mod_cast hRc
    gcongr
  · obtain ⟨y, hy, hyb⟩ := exists_Yl (show b ^ 2 ^ h ∈ S₀ from hb)
    set ζ := b / exp (-y / 2 ^ h) with hζ
    have hζb : ζ * exp (-y / 2 ^ h) = b := div_mul_cancel₀ _ (exp_ne_zero _)
    have hζ1 : ζ ^ 2 ^ h = 1 :=
      by
      have : exp (-y / 2 ^ h) ^ 2 ^ h = exp (-y) := by have := hpow 1 y (one_pow _); rwa [one_mul]
          at this
      rw [hζ, div_pow, this, hyb, div_self (pow_ne_zero _ (Sh_norm hM hb).2)]
    obtain ⟨y', hy', hd⟩ := h3 y hy
    obtain ⟨T, t1, -, -, t4, t5⟩ := G.spoke h hP hζ1
    have hy'' := Yl_Hr (h1 hy')
    refine
      ⟨_, Finset.mem_image.2 ⟨(ζ, y'), Finset.mem_product.2 ⟨(hRmem _).2 hζ1, hy'⟩, rfl⟩,
        T (G.A y), T (G.A y'), t1 _ (G.A_lt (Yl_Hr hy)), t1 _ (G.A_lt hy''), by
        rw [t5 _ (Yl_Hr hy), hζb], t5 _ hy'', ?_⟩
    rw [t4 _ _ (G.A_lt (Yl_Hr hy)) (G.A_lt hy'')]; exact hd

/-! ### The distance of the disks `Δ_i` -/

/-- **the disks `Δ_i` are far from `Σ_h`**: `d_Y(Δ_i ∩ Y, Σ_h) ≥ h log 2 - C`. -/
theorem sep (hU : Uniformization) (hC : 1 ≤ C) {i : ℤ} {h : ℕ} {P : ℂ → ℂ} (hP : Univ (G.Wm (h *
    G.n))ᶜ P) {S : ℝ}
    {z b : ℂ} (hz : z ∈ G.Δ i) (hb : b ∈ Sh (2 ^ h)) (hS : Near P S z (G.β 1 b)) : 2 ^ h *
        Real.log 2 ≤ 4 * π * C * Real.exp S := by
  obtain ⟨b₁, hb₁, rfl⟩ := G.disk i hz
  obtain ⟨u, v, hu, hv, hPu, hPv, hd⟩ := hS
  have hb₁n := mem_ball_zero_iff.1 hb₁
  have hM : 0 < 2 ^ h := by positivity
  have hπ := Real.pi_pos
  have hC0 : 0 < C := by linarith
  have hb0 : b₁ ≠ 0 := fun h0 => by
    have h1 := hP.maps (mem_ball1.2 hu)
    rw [hPu, h0, G.β_zero] at h1
    exact h1 (G.W_sub _ ⟨i, rfl⟩)
  obtain ⟨p, hpc⟩ := hU.chart G.W G.W_finite G.W_nontrivial (G.w i) ⟨i, rfl⟩
  obtain ⟨Fc, c1, c2, c3, c4, -, c6, -⟩ := hpc.compare ⟨i, rfl⟩ (G.β_diff i) (G.β_zero i)
    fun x hx hx0 => G.β_w i x (mem_ball1.1 hx).le hx0
  set x := b₁ ^ 2 ^ h with hx
  have hx1 : ‖x‖ ≤ (1 / 2) ^ 2 ^ h := by rw [hx, norm_pow]; gcongr
  have hx1' : ‖x‖ < 1 := lt_of_le_of_lt hx1 (pow_lt_one₀ (by norm_num) (by norm_num) hM.ne')
  have hx0 : x ≠ 0 := pow_ne_zero _ hb0
  set t := Fc x with ht
  have ht0 : t ≠ 0 := c3 x (mem_ball1.2 hx1') hx0
  have htn : ‖t‖ ≤ (1 / 2) ^ 2 ^ h := (c6 x (mem_ball1.2 hx1')).trans hx1
  -- the height of the first end
  set y₁ := -log t with hy₁
  have hy₁e : exp (-y₁) = t := by rw [hy₁, neg_neg, exp_log ht0]
  have hy₁r : 2 ^ h * Real.log 2 ≤ y₁.re := by
    rw [hy₁, neg_re, log_re]
    have := Real.log_le_log (norm_pos_iff.2 ht0) htn
    rw [Real.log_pow, one_div, Real.log_inv] at this
    push_cast at this; linarith
  have hl2 := Real.log_pos (one_lt_two (α := ℝ))
  have hy₁0 : 0 < y₁.re := lt_of_lt_of_le (by positivity) hy₁r
  have hq1 : (fun z => (G.Q (h * G.n)).eval (P z)) u = p (exp (-hp y₁ 0)) := by
    simp only []; rw [G.Q_eval, hPu, G.F_iter h i (by linarith), hp_zero, hy₁e, ht,
        c4 x (mem_ball1.2 hx1')]
  obtain ⟨T, k1, k2, k3, k4, k5⟩ := transfer (G.univ_Q _ hP) (hpc.univ hy₁0) hu (b := 0) (by simp)
      hq1.symm
  have hv' := mem_ball1.1 (k2 (mem_ball1.2 hv))
  have hd' : dd 0 (T v) ≤ S := by rw [← k4, k5 _ _ hu hv]; exact hd
  -- the height of the second end
  set y₂ := hp y₁ (T v) with hy₂
  have hy₂0 : 0 < y₂.re := hp_re hy₁0 hv'
  have hp2 : p (exp (-y₂)) = G.β 1 (b ^ 2 ^ h) := by
    rw [hy₂, k3 v hv, G.Q_eval, hPv, G.F_iter h 1 (Sh_norm hM hb).1]
  have hinj := G.inj_at_arm hC hb (hpc.univ hy₂0) (by simp only [hp_zero]; exact hp2)
  have hy₂b : y₂.re ≤ 4 * π * C := by
    set y₃ := y₂ + 2 * π * I with hy₃
    have hy₃r : y₃.re = y₂.re := by simp [hy₃]
    have hy₃0 : 0 < y₃.re := by rw [hy₃r]; exact hy₂0
    have hlt := hpi_lt hy₂0 hy₃0
    have hne : hpi y₂ y₃ ≠ 0 := by
      rw [hpi]
      refine div_ne_zero ?_ (hpi_den hy₂0 hy₃0)
      rw [hy₃, add_sub_cancel_left]; exact two_pi_I_ne_zero
    have hge : 1 / (4 * C) ≤ ‖hpi y₂ y₃‖ := by
      by_contra! hc
      refine hne (hinj (mem_ball_zero_iff.2 hc) (mem_ball_self (by positivity)) ?_)
      simp only [hp_hpi hy₂0 hy₃0, hp_zero]
      rw [hy₃, neg_add, exp_add, exp_neg (2 * π * I), exp_two_pi_mul_I, inv_one, mul_one]
    have h1 : ‖hpi y₂ y₃‖ ≤ 2 * π / (2 * y₂.re) := by
      rw [hpi, norm_div, hy₃, add_sub_cancel_left]
      have e1 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos hπ]
      rw [e1]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ((le_of_eq ?_).trans
          (re_le_norm _))
      simp; ring
    have h2 := hge.trans h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    linarith
  -- comparison of the heights
  have hE : y₁.re ≤ y₂.re * Pick.E (T v) := by
    have h1 : y₁.re * (1 - ‖T v‖) / (1 + ‖T v‖) ≤ y₂.re := by
      have h2 := normSq_pos.2 (one_sub_ne hv')
      have h3 : y₂.re = y₁.re * (1 - ‖T v‖ ^ 2) / normSq (1 - T v) := by
        rw [hy₂, hp, div_re, ← add_div, Complex.sq_norm, normSq_apply (T v)]
        congr 1
        simp only [add_re, add_im, mul_re, mul_im, conj_re, conj_im, sub_re, sub_im, one_re, one_im]
        ring
      have h4 : normSq (1 - T v) ≤ (1 + ‖T v‖) ^ 2 := by
        rw [normSq_eq_norm_sq]
        have := norm_sub_le 1 (T v); rw [norm_one] at this; gcongr
      have h5 := norm_nonneg (T v)
      rw [h3, div_le_div_iff₀ (by positivity) h2]
      calc y₁.re * (1 - ‖T v‖) * normSq (1 - T v) ≤ y₁.re * (1 - ‖T v‖) * (1 + ‖T v‖) ^ 2 := by
            have : 0 ≤ 1 - ‖T v‖ := by linarith
            gcongr
        _ = _ := by ring
    have h5 := norm_nonneg (T v)
    have h6 : 0 < 1 - ‖T v‖ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [Pick.E, ← mul_div_assoc, le_div_iff₀ h6]; exact h1
  have hES : Pick.E (T v) ≤ Real.exp S := by rw [← exp_dd_zero hv']; exact Real.exp_le_exp.2 hd'
  have hE0 := Pick.E_pos hv'
  calc _ ≤ y₁.re := hy₁r
    _ ≤ y₂.re * Pick.E (T v) := hE
    _ ≤ _ := by gcongr

end Dyn
end MLC.ArmLoop

end PartK

section PartL

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

lemma sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx; linarith

lemma pow_two_bounds {C₁₈ x : ℝ} (hC : 0 ≤ C₁₈) (hx : 0 ≤ x) :
    Real.exp (C₁₈ * x / 2) ≤ 2 ^ ⌈C₁₈ * x⌉₊ ∧
      (2 : ℝ) ^ ⌈C₁₈ * x⌉₊ ≤ 2 * Real.exp (C₁₈ * x) :=
  by
  have h0 : 0 ≤ C₁₈ * x := by positivity
  have h1 := Nat.le_ceil (C₁₈ * x)
  have h2 := (Nat.ceil_lt_add_one h0).le
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ ⌈C₁₈ * x⌉₊ = Real.exp (⌈C₁₈ * x⌉₊ * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [e]
  constructor
  · rw [Real.exp_le_exp]; nlinarith
  · calc
      Real.exp (⌈C₁₈ * x⌉₊ * Real.log 2) ≤ Real.exp (Real.log 2 + C₁₈ * x) := by
        rw [Real.exp_le_exp]; nlinarith
      _ = _ := by rw [Real.exp_add, Real.exp_log two_pos]

/-- the two conditions on `h` -/
lemma numeric₁ {C A₀ C₁₉ x lk M : ℝ} (hC : 1 ≤ C) (hA₀ : 1 ≤ A₀) (hC₁₉ : 1 ≤ C₁₉)
    (hx1 : 1 ≤ x) (hlk : lk ≤ 2 * Real.exp x)
    (hM :
      (128 * C * Real.exp 7 + 2 * A₀ + 8 * π * C * Real.exp 5) *
          Real.exp ((2 * C₁₉ + 1) * x) ≤
        M) :
    32 / (1 / (4 * C)) * Real.exp (2 * (C₁₉ * x) + 7) + A₀ * lk < 2 * π * M ∧
      ¬(M * Real.log 2 ≤ 4 * π * C * Real.exp (C₁₉ * x + 5)) :=
  by
  have hC0 : 0 < C := by linarith
  have hπ := Real.pi_gt_three
  have he7 : Real.exp (2 * (C₁₉ * x) + 7) ≤ Real.exp 7 * Real.exp ((2 * C₁₉ + 1) * x) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have he5 : Real.exp (C₁₉ * x + 5) ≤ Real.exp 5 * Real.exp ((2 * C₁₉ + 1) * x) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have hex : Real.exp x ≤ Real.exp ((2 * C₁₉ + 1) * x) := by rw [Real.exp_le_exp]; nlinarith
  set e := Real.exp ((2 * C₁₉ + 1) * x) with he
  have he0 : 0 < e := Real.exp_pos _
  have h4 : 0 < π * C * Real.exp 5 * e := by positivity
  have h7 : 0 < (128 * C * Real.exp 7 + 2 * A₀) * e := by positivity
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  constructor
  · have h1 : 32 / (1 / (4 * C)) = 128 * C := by field_simp; norm_num
    rw [h1]
    have h2 : 128 * C * Real.exp (2 * (C₁₉ * x) + 7) ≤ 128 * C * (Real.exp 7 * e) := by
      gcongr
    have h3 : A₀ * lk ≤ A₀ * (2 * e) := by gcongr; exact hlk.trans (by gcongr)
    have h5 : M ≤ 2 * π * M := by nlinarith
    linarith
  · intro hc
    have h2 : 4 * π * C * Real.exp (C₁₉ * x + 5) ≤ 4 * π * C * (Real.exp 5 * e) := by gcongr
    have l1 := Real.log_two_gt_d9
    have h9 : 8 * (π * C * Real.exp 5 * e) < M := by linarith
    have h10 : M * 0.6 ≤ M * Real.log 2 := by gcongr; linarith
    linarith

/-- the length -/
lemma numeric₂ {C₁₈ C₁₉ K₁ x lk N h : ℝ} (hC₁₉ : 1 ≤ C₁₉) (hK₁ : 1 ≤ K₁) (hx1 : 1 ≤ x)
    (hlk0 : 0 ≤ lk) (hlk : lk ≤ 2 * Real.exp x) (_hh0 : 0 ≤ h)
    (hh : h ≤ 2 * Real.exp (C₁₈ * x)) (hN : N ≤ h * (K₁ * lk))
    (hc₂0 : 0 ≤ Real.log (32 * π * Real.exp 3 * K₁)) :
    4 * (N * (2 * π * Real.sinh (C₁₉ * x + 3))) ≤
      Real.exp x ^ (C₁₈ + 1 + C₁₉ + Real.log (32 * π * Real.exp 3 * K₁)) :=
  by
  have hπ := Real.pi_pos
  have hsinh : Real.sinh (C₁₉ * x + 3) ≤ Real.exp 3 * Real.exp (C₁₉ * x) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_add, add_comm 3]; linarith [Real.exp_pos (-(C₁₉ * x + 3))]
  rw [← Real.exp_mul]
  have hsinh0 : 0 ≤ Real.sinh (C₁₉ * x + 3) := Real.sinh_nonneg_iff.2 (by positivity)
  have hN' : N ≤ 2 * Real.exp (C₁₈ * x) * (K₁ * (2 * Real.exp x)) := hN.trans (by gcongr)
  calc
    4 * (N * (2 * π * Real.sinh (C₁₉ * x + 3))) ≤
        4 *
          (2 * Real.exp (C₁₈ * x) * (K₁ * (2 * Real.exp x)) *
            (2 * π * (Real.exp 3 * Real.exp (C₁₉ * x) / 2))) :=
      by gcongr
    _ ≤
        (32 * π * Real.exp 3 * K₁) *
          (Real.exp (C₁₈ * x) * Real.exp x * Real.exp (C₁₉ * x)) :=
      by
      have :
        0 ≤ π * Real.exp 3 * K₁ * (Real.exp (C₁₈ * x) * Real.exp x * Real.exp (C₁₉ * x)) :=
        by positivity
      linarith
    _ = Real.exp (Real.log (32 * π * Real.exp 3 * K₁) + (C₁₈ * x + x + C₁₉ * x)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ _ := by rw [Real.exp_le_exp]; nlinarith

/-- **[Jas26b, Proposition 11.6], the second part of the proof**: from the closeness (11.2) of
`Γ_l = ∂P_l` to `Σ_h`, `h = ⌈C₁₈ √L⌉`, to the
curve. `C₁₈` depends only on `C` and `C₁₉`. -/
theorem loop_quant (hU : Uniformization) (hJI : JordanIndex) (hO : OuterBoundary) {C : ℝ}
    (hC : 1 ≤ C) {C₁₉ : ℝ} (hC₁₉ : 1 ≤ C₁₉) :
    ∃ C₁₈ C' : ℝ, 1 ≤ C₁₈ ∧ 1 ≤ C' ∧ ∀ (p : ℝ) (G : Dyn C), 1 ≤ p → (G.D.k : ℝ) ≤ p → ∀ (P : ℂ → ℂ),
      Univ (G.Wm (⌈C₁₈ * √(Lp p)⌉₊ * G.n))ᶜ P → ∀ Pl : Set ℂ, IsOpen Pl →
          Bornology.IsBounded Pl → IsConnected Pl →
        (∀ z ∈ frontier Pl, ∃ b ∈ Sh (2 ^ ⌈C₁₈ * √(Lp p)⌉₊), Near P (C₁₉ * √(Lp p)) z (G.β 1 b)) →
      ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, G.Δ i)ᶜ) ∧
        (∀ z ∈ closure Pl, wind J z = 1 ∨ wind J z = -1) ∧ (∀ i : {i : ℤ // ¬ (G.n : ℤ)
            ∣ i - 1}, ∀ z ∈ G.Δ i, wind J z = 0) ∧
        len (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, G.Δ i)ᶜ J ≤ ENNReal.ofReal
            (Bp p ^ C') := by
  obtain ⟨A₀, hA₀, hvar⟩ := Dyn.var_S₀ hC
  obtain ⟨K₁, hK₁, hnet⟩ := Dyn.net hC
  have hC0 : 0 < C := by linarith
  have hπ := Real.pi_pos
  set Λ : ℝ := 128 * C * Real.exp 7 + 2 * A₀ + 8 * π * C * Real.exp 5 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 128 * C * Real.exp 7 + 8 * π * C * Real.exp 5 := by positivity
    linarith
  set c₀ := Real.log Λ with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg hΛ1
  set C₁₈ := 2 * (2 * C₁₉ + 1 + c₀) with hC₁₈
  set c₂ := Real.log (32 * π * Real.exp 3 * K₁) with hc₂
  have hc₂0 : 0 ≤ c₂ := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 32 * π := by linarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) hK₁
  refine ⟨C₁₈, C₁₈ + 1 + C₁₉ + c₂, by linarith, by linarith, fun p G hp hkp P hP Pl hPo
      hPb hPc hΓ => ?_⟩
  set x := √(Lp p) with hx
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hL1 : 1 ≤ Lp p := by
    change 1 ≤ Real.log (10 * p)
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.2 hL1
  have hx0 : 0 ≤ x := by linarith
  have hxL : x ^ 2 = Lp p := Real.sq_sqrt (by linarith)
  have hlogk : Real.log (10 * G.D.k) ≤ 2 * Real.exp x := by
    refine le_trans ?_ (sq_le_exp hx0)
    rw [hxL]; exact Real.log_le_log (by positivity) (by gcongr)
  have hlogk0 : 0 ≤ Real.log (10 * G.D.k) := Real.log_nonneg (by linarith)
  set h := ⌈C₁₈ * x⌉₊ with hh
  obtain ⟨hM1, hM2⟩ := pow_two_bounds (show 0 ≤ C₁₈ by linarith) hx0
  rw [← hh] at hM1 hM2
  -- the main lower bound for `2^h`
  have hΛM : Λ * Real.exp ((2 * C₁₉ + 1) * x) ≤ 2 ^ h := by
    refine le_trans ?_ hM1
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hΛ1), ← Real.exp_add, Real.exp_le_exp, hC₁₈, ← hc₀]
    nlinarith
  obtain ⟨hcond, hsepc⟩ := numeric₁ hC hA₀ hC₁₉ hx1 hlogk hΛM
  obtain ⟨N, hN, hNc, hNn⟩ := hnet G h
  obtain ⟨J, j1, j2, j3, j4, j5, j6, j7⟩ := loop_of_net hO (G.Wm_finite _)
      (G.Wm_nontrivial _) hP (g := G.β 1) (M := 2 ^ h) (by positivity)
    (G.β_cont 1) (fun b hb => G.Sh_mem hb) (ρ := C₁₉ * x) (by positivity) hN (hNn P hP)
        hPo hPb hPc hΓ
    (ι := {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}) (w := fun i => G.w i) (Δ := fun i => G.Δ i)
        (fun i => G.W_sub _ ⟨i, rfl⟩)
    (fun i => (G.windData h i.property).gw) (fun i => (convex_ball _ _).isPreconnected)
    (fun i => mem_ball_self (div_pos (spacing_pos G.W_finite G.W_nontrivial _) hC0))
    (fun i z hz b hb hnear => hsepc (G.sep hU hC hP hz hb hnear))
    (fun i Φ ℓ hΦ hΦe hℓ hℓe u v b b' hu hv hb hb' e1 e2 hd =>
      no_winding hJI (G.windData h i.property) (r := 1 / (4 * C)) (by positivity)
          (by rw [div_le_one (by positivity)]; linarith)
        (fun b hb P hP h0 => G.inj_at_arm hC hb hP h0) hP hΦ hΦe hℓ hℓe (hvar G i i.property ℓ hℓ
            hℓe) (by push_cast; exact hcond) hu hv hb hb' e1 e2 hd)
  refine ⟨J, j1, j2, j3, j4, j5, j6, j7.trans ?_⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact numeric₂ hC₁₉ hK₁ hx1 hlogk0 hlogk (by positivity) hM2 hNc hc₂0

end MLC.ArmLoop

end PartL

section PartM

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

/-- `e(t) = exp(2πit)` -/
noncomputable def ex (t : ℝ) : ℂ := exp (2 * π * t * I)

lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, show (2 * π * t * I : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring];
  exact norm_exp_ofReal_mul_I _

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  rw [ex, ex, ex, ← exp_add]; congr 1; push_cast; ring

lemma ex_eq_one {t : ℝ} : ex t = 1 ↔ ∃ m : ℤ, t = m := by
  rw [ex, exp_eq_one_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have h2 : (t : ℂ) = m := mul_right_cancel₀ two_pi_I_ne_zero (by linear_combination h)
  exact_mod_cast h2

lemma ex_eq {s t : ℝ} : ex s = ex t ↔ ∃ m : ℤ, s = t + m := by
  have h0 : ex t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_ex]; exact one_ne_zero)
  have h1 : ex s = ex (s - t) * ex t := by rw [← ex_add, sub_add_cancel]
  rw [h1, mul_eq_right₀ h0, ex_eq_one]
  exact exists_congr fun m => ⟨fun h => by linarith, fun h => by linarith⟩

lemma ex_int (m : ℤ) : ex m = 1 := ex_eq_one.2 ⟨m, rfl⟩
lemma ex_zero : ex 0 = 1 := by simp [ex]
lemma ex_pow (t : ℝ) (m : ℕ) : ex t ^ m = ex (m * t) := by
  rw [ex, ex, ← exp_natCast_mul]; congr 1; push_cast; ring

lemma ex_cont : Continuous ex := by unfold ex; fun_prop

/-- the unit circle -/
lemma exists_ex {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, ex t = z := by
  refine ⟨arg z / (2 * π), ?_⟩
  have := norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul] at this
  refine Eq.trans ?_ this
  have h0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [ex]; congr 1; push_cast; field_simp

/-- `exp (s + 2πiθ)`, the point of height `s` and angle `θ` in the Böttcher coordinate -/
lemma exp_ray (s θ : ℝ) : exp (s + 2 * π * θ * I) = (Real.exp s : ℂ) * ex θ := by
  rw [exp_add, ex, ofReal_exp]

/--
The external rays and the results of Sections 9 and 10. `p` bounds the denominators, `L = log (10
p)`. `ψ` is the inverse Böttcher
map, on `|z| ≥ 1`; the point of height `s` (that is, depth `d` with `s = 2^{-d}`) and external
angle `ϑ` is `ψ (exp (s + 2πiϑ))`.
-/
structure Rays (C p : ℝ) extends Dyn C where
  /-- the denominators of the chain are at most `p` -/
  k_le : (D.k : ℝ) ≤ p
  /-- The inverse external Böttcher coordinate on the closed exterior of the unit disk. -/
  ψ : ℂ → ℂ
  /--
  ACCEPTED (Böttcher, Carathéodory; [Mil90, 17.4–17.5]; quoted in [Jas26b, Lemma 5.1(b)]): this
  field and the next three
  -/
  ψ_cont : ContinuousOn ψ {z | 1 ≤ ‖z‖}
  ψ_diff : DifferentiableOn ℂ ψ {z | 1 < ‖z‖}
  ψ_inj : InjOn ψ {z | 1 < ‖z‖}
  ψ_f : ∀ z : ℂ, 1 ≤ ‖z‖ → ψ (z ^ 2) = f c (ψ z)
  /--
  ACCEPTED: the circle is mapped to the Julia set, which contains no point of an open basin …
  -/
  ψ_J : ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ i, ∀ b : ℂ, ‖b‖ < 1 → ψ z ≠ β i b
  /--
  … and the exterior to the basin of infinity, which contains no point of the Julia set or of a
  closed basin
  -/
  ψ_out :
    ∀ z : ℂ, 1 < ‖z‖ → (∀ y : ℂ, ‖y‖ = 1 → ψ z ≠ ψ y) ∧ ∀ i, ∀ b : ℂ, ‖b‖ ≤ 1 → ψ z ≠ β i b
  /--
  ACCEPTED (local connectivity of the Julia set): every point of `∂D_i` is the landing point of an
  external ray
  -/
  land : ∀ i, ∀ φ : ℝ, ∃ ϑ : ℝ, ψ (ex ϑ) = β i (ex φ)
  /--
  the length of the pair `(i, φ, ϑ)` at depth `d` (Definition 9.1): the infimum of the `X`-lengths
  of the admissible paths homotopic to
    the path of the pair. Only the two results below are used. -/
  plen : ℤ → ℝ → ℝ → ℝ → ℝ

/--
**Definition 9.1**: `(i, φ, ϑ)` is a pair: `φ ≠ 0` is periodic under doubling, and the internal
ray of `D_i` of angle `φ` and the external
ray of angle `ϑ` land at the same point. -/
structure Rays.IsPair {C p : ℝ} (G : Rays C p) (i : ℤ) (φ ϑ : ℝ) : Prop where
  per : ∃ q : ℕ, 0 < q ∧ ∃ m : ℤ, (2 ^ q - 1) * φ = m
  ne : ∀ m : ℤ, φ ≠ m
  eq : G.ψ (ex ϑ) = G.β i (ex φ)

/--
**Definition 9.2**, in `D₁`: `u` is the end of the lifted path that follows the arm of `D₁` from
`α` to modulus `1/2`, winds by `φ`, follows
the internal ray of angle `φ` to its landing point and then the external ray of angle `ϑ` to
height `s = 2^{-d}` (`s = 0` for `d = ∞`).
`A` is the lift of the closed basin without `w₁` along the arm, and `B` the lift of the exterior
along the external ray.
-/
def Rays.IsEnd {C p : ℝ} (G : Rays C p) (φ ϑ s : ℝ) (u : ℂ) : Prop :=
  ∃ B : ℂ → ℂ,
    ContinuousOn B Hr ∧
      (∀ y ∈ Hr, ‖B y‖ < 1) ∧
        (∀ y ∈ Hr, G.pr (B y) = G.ψ (exp y)) ∧
          B (2 * π * ϑ * I) = G.A (-(2 * π * φ * I)) ∧ u = B (s + 2 * π * ϑ * I)

/-- NEW, PROVED where used (`ArmWire.input`): the inputs from Sections 9 and 10. -/
structure Rays.Input {C p : ℝ} (G : Rays C p) : Prop where
  /--
  NEW, [Jas26b, Proposition 10.7]: every pair has length at most `D⋆ L` at every real depth `d ≥ n
  L²`
  -/
  prop_10_7 :
    ∀ i φ ϑ, G.IsPair i φ ϑ → ∀ d : ℝ, G.n * Lp p ^ 2 ≤ d → G.plen i φ ϑ d ≤ C * Lp p
  /--
  NEW, [Jas26b, Proposition 9.5(a)], (9.4) for a pair in `D₁`, without the last term. The
  constants `B₀` (in `τ`) and `C₁₁` of the paper are
    replaced by a common bound `C`: Lemma 9.4 holds for every integer `τ ≥ B₀ (log (2K) + log L)`.
  -/
  prop_9_5a :
    ∀ K x₁ x₂ : ℝ,
      2 ≤ K →
        0 ≤ x₁ →
          x₁ < x₂ →
            (∀ i φ ϑ,
                G.IsPair i φ ϑ →
                  ∀ d : ℝ, G.n * x₁ ≤ d → d ≤ G.n * x₂ → G.plen i φ ϑ d ≤ K) →
              ∀ φ ϑ,
                G.IsPair 1 φ ϑ →
                  φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
                    ∀ d : ℝ,
                      G.n * (x₁ + ⌈C * (Real.log (2 * K) + Real.log (Lp p))⌉₊ + 1) ≤ d →
                        d ≤ G.n * x₂ →
                          ∀ u,
                            G.IsEnd φ ϑ (2 ^ (-d)) u →
                              dd 0 u ≤
                                Real.log G.D.k +
                                  C * (1 + ⌈C * (Real.log (2 * K) + Real.log (Lp p))⌉₊ + √K)
  /-- NEW, [Jas26b, Lemma 9.3(a)], (9.1) at the end of the lifted path -/
  lemma_9_3a :
    ∀ φ ϑ,
      G.IsPair 1 φ ϑ →
        φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
          ∀ d : ℝ,
            0 ≤ d →
              ∀ u, G.IsEnd φ ϑ (2 ^ (-d)) u → ‖u - G.D.η 1‖ ≤ C * (1 / G.D.k + (1 - ‖u‖))

/-- bounded distance from bounded comparison with the deficits -/
lemma dd_bound {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T : ℝ} (hT : 0 ≤ T) (h1 : ‖u - v‖ ≤ T * (1
    - ‖u‖)) (h2 : ‖u - v‖ ≤ T * (1 - ‖v‖)) :
    dd u v ≤ Real.log (4 * (1 + T ^ 2)) := by
  have a1 := norm_nonneg u
  have a2 := norm_nonneg v
  have h3 : ‖u - v‖ ^ 2 ≤ T ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
    calc ‖u - v‖ ^ 2 = ‖u - v‖ * ‖u - v‖ := sq _
      _ ≤ T * (1 - ‖u‖) * (T * (1 - ‖v‖)) := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hT (by
          linarith))
      _ = T ^ 2 * ((1 - ‖u‖) * (1 - ‖v‖)) := by ring
      _ ≤ _ := by gcongr <;> nlinarith
  have h4 := Pick.φ_bound hu hv (sq_nonneg T) h3
  rw [pd_eq_φ, pd_comm] at h4
  have h5 := pd_nonneg u v
  have h6 := pd_lt_one hu hv
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ (by positivity)] at h4
  nlinarith

namespace Rays
variable {C p : ℝ} (G : Rays C p)

/-- moving radially inwards to the deficit `1/k` -/
lemma exists_radial {k X : ℝ} (hk : 2 ≤ k) {u : ℂ} (hu : ‖u‖ < 1) (hX : 0 ≤ X)
    (hd : dd 0 u ≤ Real.log k + X) :
    ∃ u' : ℂ,
      ‖u'‖ < 1 ∧
        dd u u' ≤ X ∧
          1 / k ≤ 1 - ‖u'‖ ∧
            (u' = u ∨ (1 - ‖u‖ ≤ 1 / k ∧ 1 - ‖u'‖ = 1 / k ∧ ‖u - u'‖ ≤ 1 / k)) :=
  by
  rcases le_or_gt (1 / k) (1 - ‖u‖) with h | h
  · exact ⟨u, hu, by rw [dd_self]; exact hX, h, Or.inl rfl⟩
  · have hk0 : 0 < k := by linarith
    have h1k : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
    set r := 1 - 1 / k with hr
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by
      have : 0 < 1 / k := by positivity
      linarith
    have hn : 0 < ‖u‖ := by linarith
    have hnc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set ζ := u / ‖u‖ with hζ
    have hζ1 : ‖ζ‖ = 1 := by rw [hζ, norm_div, norm_real, norm_norm, div_self hn.ne']
    have hζu : ζ * (‖u‖ : ℝ) = u := div_mul_cancel₀ _ hnc
    have e : ∀ t : ℝ, 0 ≤ t → ‖ζ * t‖ = t := fun t ht => by
      rw [norm_mul, hζ1, one_mul, norm_real, Real.norm_of_nonneg ht]
    have hiso : dd u (ζ * r) = dd ((‖u‖ : ℝ) : ℂ) (r : ℂ) :=
      by
      rw [← hζu, dd, dd]
      have : pd (ζ * (‖u‖ : ℝ)) (ζ * r) = pd ((‖u‖ : ℝ) : ℂ) (r : ℂ) :=
        by
        have hz : conj ζ * ζ = 1 := by rw [conj_mul', hζ1]; simp
        rw [pd, pd, ← mul_sub, norm_mul, hζ1, one_mul, map_mul,
          show
            conj ζ * conj ((‖u‖ : ℝ) : ℂ) * (ζ * r) =
              conj ζ * ζ * (conj ((‖u‖ : ℝ) : ℂ) * r)
            by ring,
          hz, one_mul]
      rw [hζu] at this ⊢; rw [this]
    have hadd := dd_real hr0.le (show r ≤ ‖u‖ by linarith) hu
    have h0u : dd 0 ((‖u‖ : ℝ) : ℂ) = dd 0 u := by
      rw [dd, dd, pd_zero, pd_zero, norm_real, norm_norm]
    have h0r : Real.log k ≤ dd 0 (r : ℂ) :=
      by
      rw [dd, pd_zero, norm_real, Real.norm_of_nonneg hr0.le]
      refine Real.log_le_log hk0 ?_
      rw [show 1 - r = 1 / k by rw [hr]; ring, div_div_eq_mul_div, div_one]; nlinarith
    refine ⟨ζ * r, by rw [e r hr0.le]; exact hr1, ?_, ?_, Or.inr ⟨h.le, ?_, ?_⟩⟩
    · rw [hiso, dd_comm]; linarith
    · rw [e r hr0.le, hr]; linarith
    · rw [e r hr0.le, hr]; ring
    · have : u - ζ * r = ζ * ((‖u‖ - r : ℝ) : ℂ) :=
        by
        have h9 : ζ * (‖u‖ : ℂ) = u := hζu
        push_cast; rw [mul_sub, h9]
      rw [this, e _ (by linarith), hr]; linarith

/--
**the second half of the proof of Lemma 11.1**: a point with (9.1) and (11.1) lies near the arm
-/
lemma near_arm (hC : 1 ≤ C) :
    ∃ K₂ : ℝ,
      1 ≤ K₂ ∧
        ∀ (p : ℝ) (G : Rays C p) (u : ℂ) (X : ℝ),
          ‖u‖ < 1 →
            0 ≤ X →
              dd 0 u ≤ Real.log G.D.k + X →
                ‖u - G.D.η 1‖ ≤ C * (1 / G.D.k + (1 - ‖u‖)) →
                  ∃ t ∈ Icc (0 : ℝ) (Real.log 2), dd u (G.A t) ≤ X + K₂ :=
  by
  obtain ⟨C₉, hC₉, h69⟩ := Data.lemma_6_9a hC
  obtain ⟨K, hK, h69b⟩ := Data.lemma_6_9b hC
  set C₂ := 2 * C + 1 with hC₂
  set T := C₂ + K + (C₂ + 1) * C₉ ^ 2 with hT
  have hT0 : 1 ≤ T := by nlinarith
  refine ⟨Real.log (4 * (1 + T ^ 2)) + 1, ?_, fun p G u X hu hX hd h91 => ?_⟩
  · linarith [Real.log_nonneg (show 1 ≤ 4 * (1 + T ^ 2) by nlinarith)]
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hk0 : (0 : ℝ) < G.D.k := by linarith
  have hπ := Real.pi_pos
  obtain ⟨u', hu', h1, h2, h3⟩ := exists_radial hk2 hu hX hd
  have h4 : ‖u' - G.D.η 1‖ ≤ C₂ * (1 - ‖u'‖) :=
    by
    rcases h3 with rfl | ⟨h8, h3, h5⟩
    · refine h91.trans ?_; nlinarith
    · have h6 : ‖u' - G.D.η 1‖ ≤ ‖u - u'‖ + ‖u - G.D.η 1‖ := by
        rw [norm_sub_rev u u']; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h7 : C * (1 / G.D.k + (1 - ‖u‖)) ≤ C * (1 / G.D.k + 1 / G.D.k) := by gcongr
      rw [h3, hC₂]; linarith
  suffices h : ∃ t ∈ Icc (0 : ℝ) (Real.log 2), dd u' (G.A t) ≤ Real.log (4 * (1 + T ^ 2))
    by
    obtain ⟨t, ht, h5⟩ := h
    exact ⟨t, ht, (dd_tri hu hu' (G.A_lt (real_Hr ht.1))).trans (by linarith)⟩
  have hx0 : G.A ((Real.log 2 : ℝ) : ℂ) = G.D.x 1 := by
    rw [← Dyn.two_pi_s₀, G.A_arm s₀_pos, Data.x_eq_arm]; rfl
  have harm : ∀ t ∈ Icc (0 : ℝ) (Real.log 2), ‖G.A t - G.D.η 1‖ ≤ K * (1 - ‖G.A t‖) :=
    fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, ofReal_zero, G.A_zero, zero_sub, norm_neg, G.D.norm_η, norm_zero]; linarith
    · have e : 2 * π * (t / (2 * π)) = t := by field_simp
      have := h69b G.D 1 (t / (2 * π)) (by positivity)
      rwa [← G.A_arm (by positivity), e] at this
  have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases le_or_gt ‖u'‖ ‖G.D.x 1‖ with h5 | h5
  · -- The point of the arm of the same modulus.
    have hmA : MapsTo (fun t : ℝ => (t : ℂ)) (Icc 0 (Real.log 2)) Hr := fun t ht =>
      real_Hr ht.1
    have hc : ContinuousOn (fun t : ℝ => ‖G.A t‖) (Icc 0 (Real.log 2)) :=
      (G.A_cont.comp (by fun_prop) hmA).norm
    obtain ⟨t, ht, h6⟩ :=
      intermediate_value_Icc hl2 hc
        (show ‖u'‖ ∈ Icc ‖G.A ((0 : ℝ) : ℂ)‖ ‖G.A ((Real.log 2 : ℝ) : ℂ)‖ from
          ⟨by rw [ofReal_zero, G.A_zero, norm_zero]; exact norm_nonneg _, by
            rw [hx0]
            exact h5⟩)
    simp only at h6
    have h7 := harm t ht
    have h8 : ‖u' - G.A t‖ ≤ T * (1 - ‖u'‖) :=
      by
      have := norm_sub_le_norm_sub_add_norm_sub u' (G.D.η 1) (G.A t)
      rw [norm_sub_rev (G.D.η 1)] at this
      rw [h6] at h7
      have h9 : (C₂ + K) * (1 - ‖u'‖) ≤ T * (1 - ‖u'‖) :=
        by
        have : 0 ≤ 1 - ‖u'‖ := by linarith
        have h10 : 0 ≤ (C₂ + 1) * C₉ ^ 2 := by positivity
        gcongr; linarith
      linarith
    exact
      ⟨t, ht, dd_bound hu' (G.A_lt (real_Hr ht.1)) (by linarith) h8 (by rw [h6]; exact h8)⟩
  · -- The point `x₀`.
    obtain ⟨g1, g2, g3, g4⟩ := h69 G.D 1
    refine ⟨Real.log 2, ⟨hl2, le_rfl⟩, ?_⟩
    rw [hx0]
    have h6 : ‖u' - G.D.x 1‖ ≤ (C₂ + 1) * C₉ / G.D.k :=
      by
      have := norm_sub_le_norm_sub_add_norm_sub u' (G.D.η 1) (G.D.x 1)
      rw [norm_sub_rev (G.D.η 1)] at this
      have h7 : C₂ * (1 - ‖u'‖) ≤ C₂ * (C₉ / G.D.k) := by gcongr; linarith
      calc
        _ ≤ C₂ * (C₉ / G.D.k) + C₉ / G.D.k := by linarith
        _ = _ := by ring
    have hx1 : ‖G.D.x 1‖ < 1 := G.D.norm_x 1
    have h8 : (C₂ + 1) * C₉ ≤ T :=
      by
      have : (C₂ + 1) * C₉ ≤ (C₂ + 1) * C₉ ^ 2 := by gcongr; nlinarith
      linarith
    refine dd_bound hu' hx1 (by linarith) (h6.trans ?_) (h6.trans ?_)
    · calc
        (C₂ + 1) * C₉ / G.D.k = (C₂ + 1) * C₉ * (1 / G.D.k) := by ring
        _ ≤ T * (1 - ‖u'‖) := by gcongr
    · calc
        (C₂ + 1) * C₉ / G.D.k = (C₂ + 1) * C₉ ^ 2 * (1 / (C₉ * G.D.k)) := by field_simp
        _ ≤ T * (1 - ‖G.D.x 1‖) := by gcongr; linarith

end Rays
end MLC.ArmLoop

end PartM

section PartN

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

lemma log_le_two_sqrt' {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := log_le_two_sqrt hx

/-- the choice of `K = C L`, `x₁ = L²` in Proposition 9.5(a), and of `p⋆` -/
lemma choice {C : ℝ} (hC : 1 ≤ C) :
    ∃ c₃ : ℝ,
      1 ≤ c₃ ∧
        ∀ L : ℝ,
          c₃ ≤ √L →
            2 ≤ C * L ∧
              1 ≤ L ∧
                (⌈C * (Real.log (2 * (C * L)) + Real.log L)⌉₊ : ℝ) + 1 ≤ L ^ 2 ∧
                  C * (1 + ⌈C * (Real.log (2 * (C * L)) + Real.log L)⌉₊ + √(C * L)) ≤
                    C * (1 + c₃ + C) * √L :=
  by
  have hl : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  refine
    ⟨C * Real.log (2 * C) + 4 * C + 3, by nlinarith [mul_nonneg (by linarith : 0 ≤ C) hl],
      fun L hL => ?_⟩
  set c₃ := C * Real.log (2 * C) + 4 * C + 3 with hc₃
  have hCl := mul_nonneg (by linarith : 0 ≤ C) hl
  set x := √L with hx
  have hx1 : 2 ≤ x := by linarith
  have hL0 : 0 < L := by by_contra! h; rw [hx, Real.sqrt_eq_zero_of_nonpos h] at hx1; linarith
  have hxL : x ^ 2 = L := Real.sq_sqrt hL0.le
  have hL4 : 4 ≤ L := by rw [← hxL]; nlinarith
  have h1 : Real.log L ≤ 2 * x := log_le_two_sqrt' hL0.le
  have h2 : Real.log (2 * (C * L)) = Real.log (2 * C) + Real.log L := by
    rw [← mul_assoc, Real.log_mul (by positivity) hL0.ne']
  have hlL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have h3 : (⌈C * (Real.log (2 * (C * L)) + Real.log L)⌉₊ : ℝ) + 2 ≤ c₃ * x :=
    by
    have h4 :=
      (Nat.ceil_lt_add_one
          (show 0 ≤ C * (Real.log (2 * (C * L)) + Real.log L) by rw [h2]; positivity)).le
    have h5 : C * (Real.log (2 * (C * L)) + Real.log L) ≤ C * (Real.log (2 * C) + 4 * x) :=
      mul_le_mul_of_nonneg_left (by rw [h2]; linarith) (by linarith)
    rw [hc₃]; nlinarith
  have h6 : √(C * L) ≤ C * x :=
    by
    rw [Real.sqrt_mul (by linarith), ← hx]; gcongr
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  refine ⟨by nlinarith, by linarith, ?_, ?_⟩
  · have h7 : c₃ * x ≤ L ^ 2 :=
      by
      have : c₃ * x ≤ x * x := by gcongr
      nlinarith
    linarith
  · have h8 :
      1 + (⌈C * (Real.log (2 * (C * L)) + Real.log L)⌉₊ : ℝ) + √(C * L) ≤
        (1 + c₃ + C) * x :=
      by nlinarith
    calc
      _ ≤ C * ((1 + c₃ + C) * x) := by gcongr
      _ = _ := by ring

lemma exists_pstar (c : ℝ) : ∃ ps : ℝ, 1 ≤ ps ∧ ∀ p : ℝ, ps ≤ p → c ≤ √(Lp p) := by
  refine ⟨max 1 (Real.exp (c ^ 2)), le_max_left _ _, fun p hp => ?_⟩
  refine (le_abs_self c).trans (Real.abs_le_sqrt ?_)
  have h1 : 1 ≤ p := (le_max_left _ _).trans hp
  change c ^ 2 ≤ Real.log (10 * p)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [(le_max_right _ _).trans hp]

namespace Rays
variable {C p : ℝ}

lemma ray_Hr {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : (s + 2 * π * θ * I : ℂ) ∈ Hr :=
  by
  have : (s + 2 * π * θ * I : ℂ).re = s := by
    rw [show (s + 2 * π * θ * I : ℂ) = s + ((2 * π * θ : ℝ) : ℂ) * I by push_cast; ring,
      add_re, ofReal_re, mul_I_re, ofReal_im];
    ring
  rw [Hr, mem_ofPred_eq, this]; exact hs

lemma one_le_exp {y : ℂ} (hy : y ∈ Hr) : 1 ≤ ‖exp y‖ := by rw [norm_exp]; exact Real.one_le_exp hy

variable (G : Rays C p)

lemma ψ_W {z : ℂ} (hz : 1 ≤ ‖z‖) : G.ψ z ∈ G.Wᶜ := by
  rintro ⟨i, hi⟩
  exact G.ψ_J z hz i 0 (by simp) (by rw [G.β_zero, hi])

lemma ψ_exp_cont : ContinuousOn (fun y => G.ψ (exp y)) Hr :=
  G.ψ_cont.comp (by fun_prop) fun _ hy => one_le_exp hy

variable {G}
lemma IsEnd.lt {φ ϑ s : ℝ} {u : ℂ} (h : G.IsEnd φ ϑ s u) (hs : 0 ≤ s) : ‖u‖ < 1 := by
  obtain ⟨B, -, h1, -, -, rfl⟩ := h; exact h1 _ (ray_Hr hs ϑ)
variable (G)

lemma A_ray (φ : ℝ) : (-(2 * π * φ * I) : ℂ) ∈ Hr ∧ exp (-(-(2 * π * φ * I) : ℂ)) = ex φ := by
  refine ⟨?_, by rw [neg_neg]; rfl⟩
  have := ray_Hr (le_refl (0 : ℝ)) (-φ)
  convert this using 1; push_cast; ring

/-- the lift of the exterior exists -/
lemma exists_B {φ ϑ : ℝ} (h : G.ψ (ex ϑ) = G.β 1 (ex φ)) :
    ∃ B : ℂ → ℂ,
      ContinuousOn B Hr ∧
        (∀ y ∈ Hr, ‖B y‖ < 1) ∧
          (∀ y ∈ Hr, G.pr (B y) = G.ψ (exp y)) ∧
            B (2 * π * ϑ * I) = G.A (-(2 * π * φ * I)) :=
  by
  have h0 : (2 * π * ϑ * I : ℂ) ∈ Hr := by have := ray_Hr (le_refl (0 : ℝ)) ϑ; simpa using this
  refine
    G.pr_univ.lift_convex G.X_open Hr_convex G.ψ_exp_cont
      (fun y hy => G.ψ_W (one_le_exp hy)) h0 (G.A_lt (A_ray φ).1) ?_
  rw [G.A_pr (A_ray φ).1, (A_ray φ).2, ← h]; rfl

/-- **[Jas26b, Lemma 11.1].** -/
theorem lemma_11_1 (hC : 1 ≤ C) :
    ∃ K₃ ps : ℝ,
      1 ≤ K₃ ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : Rays C p,
                G.Input →
                  ∀ φ ϑ : ℝ,
                    G.IsPair 1 φ ϑ →
                      φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
                        ∀ d : ℝ,
                          2 * G.n * Lp p ^ 2 ≤ d →
                            ∀ u,
                              G.IsEnd φ ϑ (2 ^ (-d)) u →
                                dd 0 u ≤ Real.log G.D.k + K₃ * √(Lp p) ∧
                                  ∃ t ∈ Icc (0 : ℝ) (Real.log 2),
                                    dd u (G.A t) ≤ K₃ * √(Lp p) :=
  by
  obtain ⟨c₃, hc₃, hch⟩ := choice hC
  obtain ⟨K₂, hK₂, hnear⟩ := near_arm hC
  obtain ⟨ps, hps, hpL⟩ := exists_pstar c₃
  refine
    ⟨C * (1 + c₃ + C) + K₂, ps, by nlinarith, hps, fun p hp G hG φ ϑ hpair hφ d hd u hu =>
      ?_⟩
  have hx := hpL p hp
  obtain ⟨h1, h2, h3, h4⟩ := hch _ hx
  have hx1 : 1 ≤ √(Lp p) := hc₃.trans hx
  have hn : (0 : ℝ) < G.n := by exact_mod_cast G.n_pos
  have hL2 : 1 ≤ Lp p ^ 2 := one_le_pow₀ h2
  have hdn : 2 * Lp p ^ 2 ≤ d / G.n := by rw [le_div_iff₀ hn]; linarith
  have hd' : G.n * (d / G.n) = d := mul_div_cancel₀ _ hn.ne'
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have h5 :=
    hG.prop_9_5a (C * Lp p) (Lp p ^ 2) (d / G.n) h1 (by positivity) (by linarith)
      (fun i φ ϑ hp d' h1 _ => hG.prop_10_7 i φ ϑ hp d' h1) φ ϑ hpair hφ d
      (by
        calc
          G.n * (Lp p ^ 2 + ⌈C * (Real.log (2 * (C * Lp p)) + Real.log (Lp p))⌉₊ + 1) ≤
              G.n * (2 * Lp p ^ 2) :=
            by gcongr; linarith
          _ ≤ d := by linarith)
      (by rw [hd']) u hu
  have h6 : dd 0 u ≤ Real.log G.D.k + C * (1 + c₃ + C) * √(Lp p) := h5.trans (by linarith)
  have hX : 0 ≤ C * (1 + c₃ + C) * √(Lp p) := by positivity
  have hu1 : ‖u‖ < 1 := hu.lt (by positivity)
  obtain ⟨t, ht, h7⟩ := hnear p G u _ hu1 hX h6 (hG.lemma_9_3a φ ϑ hpair hφ d hd0 u hu)
  have h8 : K₂ ≤ K₂ * √(Lp p) := le_mul_of_one_le_right (by linarith) hx1
  exact ⟨h6.trans (by rw [add_mul]; nlinarith), t, ht, h7.trans (by rw [add_mul]; linarith)⟩

/-! ### Sectors -/

/-- the external ray of angle `θ` with its landing point -/
def Ray (θ : ℝ) : Set ℂ := {z | ∃ s : ℝ, 0 ≤ s ∧ z = G.ψ (exp (s + 2 * π * θ * I))}

/--
**Sectors** (Section 11.3): the open domain bounded by the rays of angles `a < b` that contains
the rays with angles between
-/
noncomputable def Sec (a b : ℝ) : Set ℂ :=
  connectedComponentIn (G.Ray a ∪ G.Ray b)ᶜ
    (G.ψ (exp ((1 : ℝ) + 2 * π * ((a + b) / 2 : ℝ) * I)))

/-- the rays of angles `a < b` are consecutive at the vertex of `D_v` -/
structure Cons (v : ℤ) (a b : ℝ) : Prop where
  lt : a < b
  lt' : b < a + 1
  land_a : G.ψ (ex a) = G.β v 1
  land_b : G.ψ (ex b) = G.β v 1
  no : ∀ θ ∈ Ioo a b, G.ψ (ex θ) ≠ G.β v 1

/-- The vertices, arms and rays: facts of plane topology, and Lemma 5.2. -/
structure Portrait : Prop where
  /--
  ACCEPTED (Jordan curve theorem for the two rays): a ray or a landing point in a sector has its
  angle between the two angles
  -/
  sec_ray :
    ∀ v a b,
      G.Cons v a b →
        ∀ θ s : ℝ,
          0 ≤ s → G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec a b → ∃ θ' ∈ Ioo a b, ex θ' = ex θ
  /--
  ACCEPTED (Schoenflies: a closed sector is homeomorphic to a closed half-plane, so it is simply
  connected)
  -/
  sec_log :
    ∀ v a b,
      G.Cons v a b →
        ∀ q ∉ G.Sec a b ∪ (G.Ray a ∪ G.Ray b),
          ∃ L : ℂ → ℂ,
            ContinuousOn L (G.Sec a b ∪ (G.Ray a ∪ G.Ray b)) ∧
              ∀ z ∈ G.Sec a b ∪ (G.Ray a ∪ G.Ray b), exp (L z) = z - q
  /--
  ACCEPTED (plane topology: disjoint rays from the points of the Jordan curve `∂D₁` to `∞`, in the
  same cyclic order as the points)
  -/
  order :
    ∀ a b,
      G.Cons 1 a b →
        G.w 1 ∈ G.Sec a b →
          ∀ φ φ' θ θ' : ℝ,
            0 < φ →
              φ < φ' →
                φ' < 1 →
                  θ ∈ Ioo a b →
                    θ' ∈ Ioo a b →
                      G.ψ (ex θ) = G.β 1 (ex φ) → G.ψ (ex θ') = G.β 1 (ex φ') → θ < θ'
  /--
  NEW, [Jas26b, Lemma 5.2(a)] (from [Mil00b]): the vertex of `D_v` is the only vertex on `∂D_v` …
  -/
  vertex_only : ∀ i v, ∀ b : ℂ, ‖b‖ ≤ 1 → G.β i b = G.β v 1 → b = 1
  /-- … at least two rays land at each vertex … -/
  two : ∀ v θ, G.ψ (ex θ) = G.β v 1 → ∃ θ' ∈ Ioo θ (θ + 1), G.ψ (ex θ') = G.β v 1
  /--
  … and the arms and the rays alternate: each sector at a vertex contains exactly one of the arms
  there.
  -/
  arm_sec :
    ∀ v a b,
      G.Cons v a b →
        (∃ i, G.β i 1 = G.β v 1 ∧ G.w i ∈ G.Sec a b) ∧
          ∀ i j,
            G.β i 1 = G.β v 1 →
              G.β j 1 = G.β v 1 → G.w i ∈ G.Sec a b → G.w j ∈ G.Sec a b → G.w i = G.w j
  /--
  NEW, [Jas26b, Lemma 5.2] (the vertices form a cycle; from the internal coordinates, Lemma
  5.1(a)): `f` maps the vertex of `D_i` to that of
    `D_{i+1}` -/
  β_f : ∀ i, f G.c (G.β i 1) = G.β (i + 1) 1
  /--
  NEW, [Jas26b, Lemma 5.2(b)] (from [Mil00b, Lemma 2.7 and Theorem 1.1]): `F` fixes the rays at
  the vertices
  -/
  fix : ∀ v θ, G.ψ (ex θ) = G.β v 1 → ∃ m : ℤ, (2 ^ G.n - 1) * θ = m

lemma ψ_iter (m : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) : (f G.c)^[m] (G.ψ z) = G.ψ (z ^ 2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ←
      G.ψ_f _ (by rw [norm_pow]; exact one_le_pow₀ hz), ← pow_mul, ← pow_succ]

lemma ψ_ne_of_lt {z y : ℂ} (hz : 1 < ‖z‖) (hy : ‖y‖ = 1) : G.ψ z ≠ G.ψ y := (G.ψ_out z hz).1 y hy

lemma exp_ray_norm (s θ : ℝ) : ‖exp (s + 2 * π * θ * I : ℂ)‖ = Real.exp s := by
  rw [exp_ray, norm_mul, norm_ex, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma exp_ray_zero (θ : ℝ) : exp ((0 : ℝ) + 2 * π * θ * I : ℂ) = ex θ := by
  rw [ofReal_zero, zero_add]; rfl

/-- a point of a closed basin on a ray is the landing point -/
lemma basin_ray {i : ℤ} {b : ℂ} (hb : ‖b‖ ≤ 1) {θ : ℝ} (h : G.β i b ∈ G.Ray θ) :
    G.β i b = G.ψ (ex θ) := by
  obtain ⟨s, hs, h⟩ := h
  rcases eq_or_lt_of_le hs with h0 | h0
  · rw [h, ← h0, exp_ray_zero]
  · exact
      absurd h.symm
        ((G.ψ_out _ (by rw [exp_ray_norm]; exact Real.one_lt_exp_iff.2 h0)).2 i b hb)

lemma isPreconnected_closedBall_diff : IsPreconnected (closedBall (0 : ℂ) 1 \ { 1 }) :=
  by
  refine
    (StarConvex.isPathConnected (a := (0 : ℂ)) ?_
        (show (0 : ℂ) ∈ closedBall (0 : ℂ) 1 \ { 1 } by simp)).isConnected.isPreconnected
  intro x hx s t hs ht hst
  rw [smul_zero, zero_add]
  have hx' := mem_closedBall_zero_iff.1 hx.1
  have ht1 : t ≤ 1 := by linarith
  have hn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  refine
    ⟨mem_closedBall_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg x]), fun h => hx.2 ?_⟩
  have h1 : t • x = 1 := h
  rw [h1, norm_one] at hn
  have h2 : t = 1 := by nlinarith [norm_nonneg x]
  rw [h2, one_smul] at h1; exact h1

variable {G}

lemma Cons.basin_sec (hP : G.Portrait) {v : ℤ} {a b : ℝ} (hc : G.Cons v a b) {i : ℤ}
    (hi : G.w i ∈ G.Sec a b) {x : ℂ} (hx : ‖x‖ ≤ 1) (hne : x ≠ 1 ∨ G.β i 1 ≠ G.β v 1) :
    G.β i x ∈ G.Sec a b :=
  by
  have key :
    ∀ S : Set ℂ,
      IsPreconnected S →
        S ⊆ closedBall 0 1 →
          (0 : ℂ) ∈ S →
            x ∈ S → (∀ y ∈ S, y ≠ 1 ∨ G.β i 1 ≠ G.β v 1) → G.β i x ∈ G.Sec a b :=
    by
    intro S hS hSb h0 hxS hSn
    have h1 : IsPreconnected (G.β i '' S) := hS.image _ ((G.β_cont i).mono hSb)
    have h2 : G.β i '' S ⊆ (G.Ray a ∪ G.Ray b)ᶜ :=
      by
      rintro _ ⟨y, hy, rfl⟩ hy'
      have hyn := mem_closedBall_zero_iff.1 (hSb hy)
      have h3 : G.β i y = G.β v 1 := by
        rcases hy' with h | h
        · rw [G.basin_ray hyn h, hc.land_a]
        · rw [G.basin_ray hyn h, hc.land_b]
      have h4 := hP.vertex_only i v y hyn h3
      rcases hSn y hy with h | h
      · exact h h4
      · exact h (by rw [h4] at h3; exact h3)
    have h3 : G.w i ∈ G.β i '' S := ⟨0, h0, G.β_zero i⟩
    have h4 := h1.subset_connectedComponentIn h3 h2 ⟨x, hxS, rfl⟩
    rw [Sec, connectedComponentIn_eq hi]; exact h4
  by_cases h : G.β i 1 = G.β v 1
  · have hx1 : x ≠ 1 := hne.resolve_right (fun h' => h' h)
    exact
      key _ isPreconnected_closedBall_diff sdiff_subset ⟨by simp, by simp⟩
        ⟨mem_closedBall_zero_iff.2 hx, hx1⟩ fun y hy => Or.inl hy.2
  · exact
      key _ (convex_closedBall 0 1).isPreconnected subset_rfl (by simp)
        (mem_closedBall_zero_iff.2 hx) fun y _ => Or.inr h

/-- the rays that land on `∂D₁` off `α` lie in `S₁` -/
lemma Cons.inside (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (h1 : G.w 1 ∈ G.Sec a b)
    {θ φ : ℝ} (h : G.ψ (ex θ) = G.β 1 (ex φ)) (hφ : ex φ ≠ 1) :
    ∃ θ' ∈ Ioo a b, ex θ' = ex θ :=
  by
  refine hP.sec_ray 1 a b hc θ 0 le_rfl ?_
  rw [exp_ray_zero, h]
  exact hc.basin_sec hP h1 (norm_ex φ).le (Or.inl hφ)

end Rays
end MLC.ArmLoop

end PartN

section PartO

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

/-- `φ` is a periodic angle, `φ ≠ 0` mod `1` -/
def Per (φ : ℝ) : Prop := (∃ q : ℕ, 0 < q ∧ ∃ m : ℤ, (2 ^ q - 1) * φ = m) ∧ ∀ m : ℤ, φ ≠ m

lemma per_right (φ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ φ' ∈ Ioo φ (φ + ε), Per φ' :=
  by
  set δ := min ε (⌊φ⌋ + 1 - φ) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith [Int.lt_floor_add_one φ])
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (1 / δ + 2) (one_lt_two (α := ℝ))
  have hN : 0 < (2 : ℝ) ^ q - 1 :=
    by
    have : 0 < 1 / δ := by positivity
    linarith
  have hNδ : 1 < ((2 : ℝ) ^ q - 1) * δ :=
    by
    have h1 : 1 / δ < 2 ^ q - 1 := by linarith
    rwa [div_lt_iff₀ hδ0] at h1
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h] at hN; norm_num at hN
  set N := (2 : ℝ) ^ q - 1 with hNd
  have h1 := Int.lt_floor_add_one (N * φ)
  have h2 := Int.floor_le (N * φ)
  have h3 : φ < (⌊N * φ⌋ + 1) / N := by rw [lt_div_iff₀ hN]; linarith
  have h4 : (⌊N * φ⌋ + 1) / N < φ + δ := by rw [div_lt_iff₀ hN]; nlinarith
  refine
    ⟨(⌊N * φ⌋ + 1) / N, ⟨h3, h4.trans_le (by gcongr; exact min_le_left _ _)⟩,
      ⟨q, hq0, ⌊N * φ⌋ + 1, ?_⟩, fun m hm => ?_⟩
  · rw [mul_div_cancel₀ _ hN.ne']; push_cast; ring
  · rw [hm] at h3 h4
    have h5 : δ ≤ ⌊φ⌋ + 1 - φ := min_le_right _ _
    have h6 : (m : ℝ) < ⌊φ⌋ + 1 := by linarith
    have h7 : m < ⌊φ⌋ + 1 := by exact_mod_cast h6
    exact absurd (Int.lt_add_one_iff.1 h7) (not_le.2 (Int.floor_lt.2 h3))

lemma Per.neg {φ : ℝ} (h : Per φ) : Per (-φ) := by
  obtain ⟨⟨q, hq, m, hm⟩, h2⟩ := h
  exact ⟨⟨q, hq, -m, by push_cast; linarith⟩, fun m hm => h2 (-m) (by push_cast; linarith)⟩

lemma per_left (φ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ φ' ∈ Ioo (φ - ε) φ, Per φ' := by
  obtain ⟨x, hx, h⟩ := per_right (-φ) hε
  exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, h.neg⟩

/-- the representative in `(-1/2, 1/2)` -/
lemma Per.repr {φ : ℝ} (h : Per φ) :
    ∃ φ' ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), Per φ' ∧ ex φ' = ex φ :=
  by
  obtain ⟨⟨q, hq, m, hm⟩, h2⟩ := h
  have h3 := abs_sub_round φ
  have hne : ∀ x : ℝ, (∃ m : ℤ, x = φ + m) → 2 * x ≠ 1 ∧ 2 * x ≠ -1 :=
    by
    rintro x ⟨l, hl⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hx : 2 * x * (2 ^ (r + 1) - 1) = ((2 * (m + l * (2 ^ (r + 1) - 1)) : ℤ) : ℝ) :=
      by
      simp only [Nat.succ_eq_add_one, pow_succ] at hm ⊢
      push_cast; rw [hl]; linear_combination 2 * hm
    constructor <;> intro h <;> rw [h] at hx
    · have h4 : (1 * (2 ^ (r + 1) - 1) : ℤ) = 2 * (m + l * (2 ^ (r + 1) - 1)) := by
        exact_mod_cast hx
      rw [pow_succ] at h4; omega
    · have h4 : (-1 * (2 ^ (r + 1) - 1) : ℤ) = 2 * (m + l * (2 ^ (r + 1) - 1)) := by
        exact_mod_cast hx
      rw [pow_succ] at h4; omega
  have h5 := hne (φ - round φ) ⟨-round φ, by push_cast; ring⟩
  rw [abs_le] at h3
  refine
    ⟨φ - round φ,
      ⟨lt_of_le_of_ne h3.1 fun h => h5.2 (by linarith),
        lt_of_le_of_ne h3.2 fun h => h5.1 (by linarith)⟩,
      ⟨⟨q, hq, m - round φ * (2 ^ q - 1), by push_cast; linear_combination hm⟩, fun l hl =>
        h2 (l + round φ) (by push_cast; linarith)⟩,
      ex_eq.2 ⟨-round φ, by push_cast; ring⟩⟩

namespace Rays
variable {C p : ℝ} {G : Rays C p}

lemma exists_Y (G : Rays C p) (hU : Uniformization) (m : ℕ) : ∃ P, Univ (G.Wm m)ᶜ P := by
  have hw : G.w 0 ∈ G.Wm m := G.W_sub m ⟨0, rfl⟩
  obtain ⟨q, hq⟩ := hU.chart _ (G.Wm_finite m) (G.Wm_nontrivial m) _ hw
  obtain ⟨v, hv⟩ := (isPathConnected_compl (G.Wm_finite m)).nonempty
  obtain ⟨P, hP, -⟩ := hq.exists_univ (isPathConnected_compl (G.Wm_finite m)) hv
  exact ⟨P, hP⟩

/-- the ends do not depend on the representative of the external angle -/
lemma IsEnd.shift {φ ϑ ϑ' s : ℝ} {u : ℂ} (h : G.IsEnd φ ϑ s u) (he : ex ϑ' = ex ϑ) :
    G.IsEnd φ ϑ' s u := by
  obtain ⟨m, hm⟩ := ex_eq.1 he
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
  have hs : ∀ y ∈ Hr, y - 2 * π * m * I ∈ Hr := fun y hy =>
    by
    have : (y - 2 * π * m * I).re = y.re := by
      rw [show (2 * π * m * I : ℂ) = ((2 * π * m : ℝ) : ℂ) * I by push_cast; ring, sub_re,
        mul_I_re, ofReal_im];
      ring
    rw [Hr, mem_ofPred_eq, this]; exact hy
  refine
    ⟨fun y => B (y - 2 * π * m * I), h1.comp (by fun_prop) hs, fun y hy => h2 _ (hs y hy),
      fun y hy => ?_, ?_, ?_⟩
  · rw [h3 _ (hs y hy), exp_sub, show (2 * π * m * I : ℂ) = m * (2 * π * I) by ring,
      exp_int_mul_two_pi_mul_I, div_one]
  · rw [← h4, hm]; push_cast; ring_nf
  · rw [h5, hm]; congr 1; push_cast; ring

lemma ψ_ex_tendsto {ι : Type*} {l : Filter ι} {ϑs : ι → ℝ} {ϑ : ℝ}
    (h : Tendsto ϑs l (𝓝 ϑ)) : Tendsto (fun j => G.ψ (ex (ϑs j))) l (𝓝 (G.ψ (ex ϑ))) :=
  (G.ψ_cont _ (show ex ϑ ∈ {z : ℂ | 1 ≤ ‖z‖} from (norm_ex _).ge)).tendsto.comp
    (tendsto_nhdsWithin_iff.2
      ⟨(ex_cont.tendsto ϑ).comp h, Eventually.of_forall fun _ => (norm_ex _).ge⟩)

lemma β_ex_tendsto {ι : Type*} {l : Filter ι} {φs : ι → ℝ} {φ : ℝ} (i : ℤ)
    (h : Tendsto φs l (𝓝 φ)) : Tendsto (fun j => G.β i (ex (φs j))) l (𝓝 (G.β i (ex φ))) :=
  (G.β_cont i _
        (show ex φ ∈ closedBall (0 : ℂ) 1 from
          mem_closedBall_zero_iff.2 (norm_ex _).le)).tendsto.comp
    (tendsto_nhdsWithin_iff.2
      ⟨(ex_cont.tendsto φ).comp h,
        Eventually.of_forall fun _ => mem_closedBall_zero_iff.2 (norm_ex _).le⟩)

lemma ex_ne_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ex x ≠ 1 := fun h => by
  obtain ⟨l, rfl⟩ := ex_eq_one.1 h
  have h4 : 0 < l := by exact_mod_cast h0
  have h5 : l < 1 := by exact_mod_cast h1
  omega

/--
the limit of representatives in `[a, b]` of angles whose landing points tend to `α` is `a` or `b`
-/
lemma limit_rep {a b : ℝ} (hc : G.Cons 1 a b) {lo hi : ℝ} (hsub : Icc lo hi ⊆ Icc a b)
    {ts θs ys : ℕ → ℝ} {t : ℝ} (ht : Tendsto ts atTop (𝓝 t)) (hy : Tendsto ys atTop (𝓝 0))
    (hl : ∀ j, G.ψ (ex (ts j)) = G.β 1 (ex (ys j)))
    (hev : ∀ᶠ j in atTop, θs j ∈ Icc lo hi ∧ ex (θs j) = ex (ts j)) :
    ∃ θ ∈ Icc lo hi, ex θ = ex t ∧ (θ = a ∨ θ = b) :=
  by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  obtain ⟨θ, hθ, τ, hτ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun j => θs (j + j₀)) (fun j => (hj₀ _ (by omega)).1)
  have h2 : Tendsto (fun j => ex (ts (τ j + j₀))) atTop (𝓝 (ex t)) :=
    (ex_cont.tendsto t).comp (ht.comp ((tendsto_add_atTop_nat j₀).comp hτ.tendsto_atTop))
  have h3 : Tendsto (fun j => ex (θs (τ j + j₀))) atTop (𝓝 (ex θ)) :=
    (ex_cont.tendsto θ).comp hlim
  have h4 : ex θ = ex t :=
    tendsto_nhds_unique h3 (h2.congr fun j => ((hj₀ _ (by omega)).2).symm)
  refine ⟨θ, hθ, h4, ?_⟩
  have h8 :=
    tendsto_nhds_unique (G.ψ_ex_tendsto ht)
      ((G.β_ex_tendsto 1 hy).congr fun j => (hl j).symm)
  rw [ex_zero, ← h4] at h8
  by_contra! hne
  have h9 := hsub hθ
  exact hc.no θ ⟨lt_of_le_of_ne h9.1 (Ne.symm hne.1), lt_of_le_of_ne h9.2 hne.2⟩ h8

/-- a reference ray in `S₁` -/
lemma exists_ref (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (h1 : G.w 1 ∈ G.Sec a b) :
    ∃ θr ∈ Ioo a b, G.ψ (ex θr) = G.β 1 (ex (1 / 2)) := by
  obtain ⟨θr₀, hr₀⟩ := G.land 1 (1 / 2)
  obtain ⟨θr, hr, hr'⟩ := hc.inside hP h1 hr₀ (ex_ne_one (by norm_num) (by norm_num))
  exact ⟨θr, hr, by rw [hr']; exact hr₀⟩

lemma limit_right (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (h1 : G.w 1 ∈ G.Sec a b)
    {ts ys : ℕ → ℝ} {t : ℝ} (ht : Tendsto ts atTop (𝓝 t)) (hy : Tendsto ys atTop (𝓝 0))
    (hl : ∀ j, G.ψ (ex (ts j)) = G.β 1 (ex (ys j))) (hside : ∀ j, 0 < ys j) : ex t = ex a :=
  by
  obtain ⟨θr, hr, hr₀⟩ := exists_ref hP hc h1
  have hex : ∀ j, ys j < 1 / 2 → ∃ θ ∈ Icc a θr, ex θ = ex (ts j) := fun j hj =>
    by
    obtain ⟨θ, h2, h3⟩ := hc.inside hP h1 (hl j) (ex_ne_one (hside j) (by linarith))
    exact
      ⟨θ,
        ⟨h2.1.le,
          (hP.order a b hc h1 _ _ θ θr (hside j) hj (by norm_num) h2 hr
              (by rw [h3]; exact hl j) hr₀).le⟩,
        h3⟩
  choose! θs h2 h3 using hex
  obtain ⟨θ, h4, h5, h6⟩ :=
    limit_rep hc (θs := θs) (Icc_subset_Icc_right hr.2.le) ht hy hl
      (by
        filter_upwards [hy.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with j
          hj using ⟨h2 j hj, h3 j hj⟩)
  rcases h6 with h6 | h6
  · rw [← h5, h6]
  · exact absurd hr.2 (not_lt.2 (h6 ▸ h4.2))

lemma limit_left (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (h1 : G.w 1 ∈ G.Sec a b)
    {ts ys : ℕ → ℝ} {t : ℝ} (ht : Tendsto ts atTop (𝓝 t)) (hy : Tendsto ys atTop (𝓝 0))
    (hl : ∀ j, G.ψ (ex (ts j)) = G.β 1 (ex (ys j))) (hside : ∀ j, ys j < 0) : ex t = ex b :=
  by
  obtain ⟨θr, hr, hr₀⟩ := exists_ref hP hc h1
  have hex : ∀ j, -(1 / 2) < ys j → ∃ θ ∈ Icc θr b, ex θ = ex (ts j) := fun j hj =>
    by
    have h0 := hside j
    have hland' : G.ψ (ex (ts j)) = G.β 1 (ex (ys j + 1)) := by
      rw [hl j, ex_add, show ex 1 = 1 by simpa using ex_int 1, mul_one]
    obtain ⟨θ, h2, h3⟩ := hc.inside hP h1 hland' (ex_ne_one (by linarith) (by linarith))
    exact
      ⟨θ,
        ⟨(hP.order a b hc h1 (1 / 2) (ys j + 1) θr θ (by norm_num) (by linarith)
              (by linarith) hr h2 hr₀ (by rw [h3]; exact hland')).le,
          h2.2.le⟩,
        h3⟩
  choose! θs h2 h3 using hex
  obtain ⟨θ, h4, h5, h6⟩ :=
    limit_rep hc (θs := θs) (Icc_subset_Icc_left hr.1.le) ht hy hl
      (by
        filter_upwards [hy.eventually_const_lt (show -(1 / 2 : ℝ) < 0 by norm_num)] with j
          hj using ⟨h2 j hj, h3 j hj⟩)
  rcases h6 with h6 | h6
  · exact absurd hr.1 (not_lt.2 (h6 ▸ h4.1))
  · rw [← h5, h6]

/--
**the angles of the rays that land at points `x(φ_j)`, `φ_j → φ` from one side**, [Jas26b, proof
of Lemma 11.2(a)]. `2^m φ` is an integer.
-/
lemma limit_angle (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (h1 : G.w 1 ∈ G.Sec a b)
    {m : ℕ} {φ : ℝ} {M : ℤ} (hM : 2 ^ m * φ = M) {φs ϑs : ℕ → ℝ} {ϑ : ℝ}
    (hφ : Tendsto φs atTop (𝓝 φ)) (hϑ : Tendsto ϑs atTop (𝓝 ϑ))
    (hl : ∀ j, G.ψ (ex (ϑs j)) = G.β 1 (ex (φs j))) :
    ((∀ j, φ < φs j) → ex (2 ^ (m * G.n) * ϑ) = ex a) ∧
      ((∀ j, φs j < φ) → ex (2 ^ (m * G.n) * ϑ) = ex b) :=
  by
  have hland : ∀ j, G.ψ (ex (2 ^ (m * G.n) * ϑs j)) = G.β 1 (ex (2 ^ m * (φs j - φ))) :=
    fun j => by
    have h2 := G.ψ_iter (m * G.n) (z := ex (ϑs j)) (norm_ex _).ge
    rw [hl, G.F_iter m 1 (norm_ex _).le, ex_pow, ex_pow] at h2
    push_cast at h2
    rw [← h2, mul_sub, hM]; congr 1
    exact ex_eq.2 ⟨M, by ring⟩
  have hδ : Tendsto (fun j => 2 ^ m * (φs j - φ)) atTop (𝓝 0) := by
    have := (hφ.sub_const φ).const_mul ((2 : ℝ) ^ m); rwa [sub_self, mul_zero] at this
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  exact
    ⟨fun hs =>
      limit_right hP hc h1 (hϑ.const_mul _) hδ hland fun j =>
        mul_pos hm0 (sub_pos.2 (hs j)),
      fun hs =>
      limit_left hP hc h1 (hϑ.const_mul _) hδ hland fun j =>
        mul_neg_of_pos_of_neg hm0 (sub_neg.2 (hs j))⟩

/--
`f^N` is injective near its regular points, so two rays with the same landing point and the same
image coincide
-/
lemma side_unique (hU : Uniformization) (N : ℕ) {ϑ ϑ' : ℝ} (h : G.ψ (ex ϑ) = G.ψ (ex ϑ'))
    (h' : ex (2 ^ N * ϑ) = ex (2 ^ N * ϑ')) : ex ϑ = ex ϑ' :=
  by
  obtain ⟨P, hP⟩ := G.exists_Y hU N
  have hx : G.ψ (ex ϑ) ∈ (G.Wm N)ᶜ := fun hm =>
    by
    rw [Dyn.Wm, mem_ofPred_eq, G.ψ_iter N (norm_ex _).ge] at hm
    exact G.ψ_W (by rw [norm_pow, norm_ex, one_pow]) hm
  obtain ⟨V, hVo, hxV, hVi⟩ := G.iter_inj_near N hP hx
  have hcont :
    ∀ θ : ℝ, G.ψ (ex θ) ∈ V → ∀ᶠ s in 𝓝[>] (0 : ℝ), G.ψ ((Real.exp s : ℂ) * ex θ) ∈ V :=
    fun θ hθ =>
    by
    have h1 : ContinuousOn (fun s : ℝ => G.ψ ((Real.exp s : ℂ) * ex θ)) (Ici 0) :=
      G.ψ_cont.comp (by fun_prop) fun s hs => by
        rw [mem_ofPred_eq, norm_mul, norm_ex, mul_one, norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le];
        exact Real.one_le_exp hs
    have h2 := (h1 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine h2 (hVo.mem_nhds ?_)
    simpa using hθ
  obtain ⟨s, h1, h2, h3⟩ :=
    ((hcont ϑ hxV).and ((hcont ϑ' (h ▸ hxV)).and self_mem_nhdsWithin)).exists
  have hs : 1 < Real.exp s := Real.one_lt_exp_iff.2 h3
  have hn : ∀ θ : ℝ, 1 < ‖(Real.exp s : ℂ) * ex θ‖ := fun θ => by
    rw [norm_mul, norm_ex, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le];
    exact hs
  have h4 := hVi h1 h2 (by
    rw [G.ψ_iter N (hn _).le, G.ψ_iter N (hn _).le, mul_pow, mul_pow, ex_pow, ex_pow];
        push_cast; rw [h'])
  have h5 := G.ψ_inj (hn _) (hn _) h4
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s).ne') h5

/-- (11.1) and the distance from the lifted arm -/
def Good (G : Rays C p) (K : ℝ) (u : ℂ) : Prop :=
  dd 0 u ≤ Real.log G.D.k + K * √(Lp p) ∧ ∃ t ∈ Icc (0 : ℝ) (Real.log 2), dd u (G.A t) ≤ K * √(Lp p)

lemma dd_tendsto {ι : Type*} {l : Filter ι} {us : ι → ℂ} {u v : ℂ} (h : Tendsto us l (𝓝 u))
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : Tendsto (fun i => dd v (us i)) l (𝓝 (dd v u)) :=
  by
  have h1 : ContinuousAt (fun x => dd v x) u :=
    by
    have h2 : ContinuousOn (fun x => dd v x) (ball 0 1) :=
      dd_continuousOn.comp (f := fun x : ℂ => (v, x)) (by fun_prop) fun x hx =>
        ⟨mem_ball1.2 hv, hx⟩
    exact h2.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 hu))
  exact h1.tendsto.comp h

lemma exists_nearest (G : Rays C p) {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ t ∈ Icc (0 : ℝ) (Real.log 2),
      ∀ t' ∈ Icc (0 : ℝ) (Real.log 2), dd u (G.A t) ≤ dd u (G.A t') :=
  by
  have hmr : MapsTo (fun t : ℝ => (t : ℂ)) (Icc 0 (Real.log 2)) Hr := fun t ht =>
    real_Hr ht.1
  have hA : ContinuousOn (fun t : ℝ => G.A t) (Icc 0 (Real.log 2)) :=
    G.A_cont.comp continuous_ofReal.continuousOn hmr
  have hd : ContinuousOn (fun x => dd u x) (ball 0 1) :=
    dd_continuousOn.comp (f := fun x : ℂ => (u, x)) (by fun_prop) fun x hx =>
      ⟨mem_ball1.2 hu, hx⟩
  have hc : ContinuousOn (fun t : ℝ => dd u (G.A t)) (Icc 0 (Real.log 2)) :=
    hd.comp hA fun t ht => mem_ball1.2 (G.A_lt (real_Hr ht.1))
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, Real.log_nonneg one_le_two⟩⟩ hc
  exact ⟨t, ht, fun t' ht' => hmin ht'⟩

lemma good_closed {ι : Type*} {l : Filter ι} [l.NeBot] {us : ι → ℂ} {u : ℂ} {K : ℝ}
    (h : Tendsto us l (𝓝 u)) (hu : ‖u‖ < 1) (hg : ∀ᶠ i in l, G.Good K (us i)) :
    G.Good K u :=
  by
  refine ⟨le_of_tendsto (dd_tendsto h hu (by simp)) (hg.mono fun i hi => hi.1), ?_⟩
  obtain ⟨t, ht, hmin⟩ := G.exists_nearest hu
  refine ⟨t, ht, ?_⟩
  have h1 : Tendsto (fun i => dd u (us i) + K * √(Lp p)) l (𝓝 (dd u u + K * √(Lp p))) :=
    (dd_tendsto h hu hu).add_const _
  rw [dd_self, zero_add] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [hg, h.eventually (isOpen_ball.mem_nhds (mem_ball1.2 hu))] with i hi hi1
  obtain ⟨t', ht', h2⟩ := hi.2
  have h4 := dd_tri hu (mem_ball1.1 hi1) (G.A_lt (real_Hr ht'.1))
  linarith [hmin t' ht']

/--
periodic angles that tend to `φ` from the side of `σ`, with the angles of rays at their points
-/
lemma exists_approx (G : Rays C p) {a b σ : ℝ} (hσ : σ = a ∨ σ = b) (φ : ℝ) :
    ∃ φs φr ϑs : ℕ → ℝ,
      Tendsto φs atTop (𝓝 φ) ∧
        ((σ = a ∧ ∀ j, φ < φs j) ∨ (σ = b ∧ ∀ j, φs j < φ)) ∧
          (∀ j, φr j ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ Per (φr j) ∧ ex (φr j) = ex (φs j)) ∧
            ∀ j, ϑs j ∈ Icc (0 : ℝ) 1 ∧ G.ψ (ex (ϑs j)) = G.β 1 (ex (φs j)) :=
  by
  obtain ⟨φs, hφs, hper, hφside⟩ :
    ∃ φs : ℕ → ℝ,
      Tendsto φs atTop (𝓝 φ) ∧
        (∀ j, Per (φs j)) ∧ ((σ = a ∧ ∀ j, φ < φs j) ∨ (σ = b ∧ ∀ j, φs j < φ)) :=
    by
    have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rcases hσ with h | h
    · choose φs h2 h3 using fun j : ℕ =>
        per_right φ (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
      refine ⟨φs, ?_, h3, Or.inl ⟨h, fun j => (h2 j).1⟩⟩
      have h4 := h0.const_add φ; rw [add_zero] at h4
      exact
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
          (fun j => (h2 j).1.le) fun j => (h2 j).2.le
    · choose φs h2 h3 using fun j : ℕ =>
        per_left φ (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
      refine ⟨φs, ?_, h3, Or.inr ⟨h, fun j => (h2 j).2⟩⟩
      have h4 := h0.const_sub φ; rw [sub_zero] at h4
      exact
        tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds
          (fun j => (h2 j).1.le) fun j => (h2 j).2.le
  choose φr hr using fun j => (hper j).repr
  have hang : ∀ j, ∃ θ ∈ Icc (0 : ℝ) 1, G.ψ (ex θ) = G.β 1 (ex (φs j)) := fun j =>
    by
    obtain ⟨θ, h2⟩ := G.land 1 (φs j)
    refine ⟨Int.fract θ, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have h3 : ex (Int.fract θ) = ex θ :=
      ex_eq.2 ⟨-⌊θ⌋, by push_cast; exact (sub_eq_add_neg θ _)⟩
    rw [h3, h2]
  choose ϑs hϑ using hang
  exact
    ⟨φs, φr, ϑs, hφs, hφside, fun j => ⟨(hr j).1, (hr j).2.1, (hr j).2.2⟩, fun j =>
      ⟨(hϑ j).1, (hϑ j).2⟩⟩

lemma ray0_Hr (θ : ℝ) : (2 * π * θ * I : ℂ) ∈ Hr := by
  have := ray_Hr (le_refl (0 : ℝ)) θ; simpa using this

/--
the ends of the lifted paths converge: near the limit the lifts are given by the same maps
-/
lemma good_limit {K : ℝ} {φr ϑs : ℕ → ℝ} {φ' ϑ' s : ℝ} (hs : 0 ≤ s)
    (hφ : Tendsto φr atTop (𝓝 φ')) (hϑ : Tendsto ϑs atTop (𝓝 ϑ'))
    (hl : ∀ j, G.ψ (ex (ϑs j)) = G.β 1 (ex (φr j)))
    (hg : ∀ j u, G.IsEnd (φr j) (ϑs j) s u → G.Good K u) {u : ℂ} (hu : G.IsEnd φ' ϑ' s u) :
    G.Good K u := by
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hu
  have c1 : Continuous fun θ : ℝ => (2 * π * θ * I : ℂ) := by fun_prop
  have c2 : Continuous fun θ : ℝ => (-(2 * π * θ * I) : ℂ) := by fun_prop
  have c3 : Continuous fun θ : ℝ => (s + 2 * π * θ * I : ℂ) := by fun_prop
  have hB : Tendsto (fun j => B (2 * π * ϑs j * I)) atTop (𝓝 (B (2 * π * ϑ' * I))) :=
    (b1 _ (ray0_Hr ϑ')).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨(c1.tendsto ϑ').comp hϑ, Eventually.of_forall fun j => ray0_Hr _⟩)
  have hA :
    Tendsto (fun j => G.A (-(2 * π * φr j * I))) atTop (𝓝 (G.A (-(2 * π * φ' * I)))) :=
    (G.A_cont _ (A_ray φ').1).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨(c2.tendsto φ').comp hφ, Eventually.of_forall fun j => (A_ray _).1⟩)
  obtain ⟨V, hVo, hxV, hVi⟩ := G.pr_univ.inj_near (b2 _ (ray0_Hr ϑ'))
  have hev : ∀ᶠ j in atTop, B (2 * π * ϑs j * I) = G.A (-(2 * π * φr j * I)) :=
    by
    filter_upwards [hB.eventually (hVo.mem_nhds hxV),
      hA.eventually (hVo.mem_nhds (b4 ▸ hxV))] with j h2 h3
    refine hVi h2 h3 ?_
    rw [b3 _ (ray0_Hr _), G.A_pr (A_ray _).1, (A_ray _).2, ← hl]; rfl
  have hu :
    Tendsto (fun j => B (s + 2 * π * ϑs j * I)) atTop (𝓝 (B (s + 2 * π * ϑ' * I))) :=
    (b1 _ (ray_Hr hs ϑ')).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨(c3.tendsto ϑ').comp hϑ, Eventually.of_forall fun j => ray_Hr hs _⟩)
  exact
    good_closed hu (b2 _ (ray_Hr hs _))
      (hev.mono fun j hj => hg j _ ⟨B, b1, b2, b3, hj, rfl⟩)

/-- the case `d = ∞` -/
lemma good_zero {K φ' ϑ' δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ s : ℝ, 0 < s → s ≤ δ → ∀ u, G.IsEnd φ' ϑ' s u → G.Good K u) {u : ℂ}
    (hu : G.IsEnd φ' ϑ' 0 u) : G.Good K u :=
  by
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hu
  have c : Continuous fun x : ℝ => (x + 2 * π * ϑ' * I : ℂ) := by fun_prop
  have hlim :
    Tendsto (fun x : ℝ => B (x + 2 * π * ϑ' * I)) (𝓝[>] 0)
      (𝓝 (B ((0 : ℝ) + 2 * π * ϑ' * I))) :=
    by
    refine
      (b1 _ (ray_Hr le_rfl ϑ')).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(c.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with x hx using ray_Hr (le_of_lt hx) _
  refine good_closed hlim (b2 _ (ray_Hr le_rfl _)) ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
  exact hpos x hx.1 hx.2 _ ⟨B, b1, b2, b3, b4, rfl⟩

/--
**[Jas26b, Lemma 11.2(a)].** `φ` is dyadic (`2^m φ` an integer). The side rays `R_φ^±` are the
rays that land at the point `x(φ)` of `∂D₁` with
internal angle `φ` and that `F^m`, which is conformal near `x(φ)` and maps the internal ray of
angle `φ` to the arm, takes to `R^±`, whose
angles are `σ = a, b`. For each there is a representative `φ̂` of `φ`, which is `0` if `φ = 0`,
such that the points `u^±(d)`, `2nL² ≤ d ≤ ∞`,
satisfy (11.1) and lie at distance at most `C √L` from the lifted arm between `0` and `x₀`.
-/
theorem lemma_11_2a (hU : Uniformization) (hC : 1 ≤ C) :
    ∃ K₃ ps : ℝ,
      1 ≤ K₃ ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ σ : ℝ,
                            (σ = a ∨ σ = b) →
                              ∀ (m : ℕ) (φ : ℝ) (M : ℤ),
                                2 ^ m * φ = M →
                                  ∀ ϑ : ℝ,
                                    G.ψ (ex ϑ) = G.β 1 (ex φ) →
                                      ex (2 ^ (m * G.n) * ϑ) = ex σ →
                                        ∃ φ' ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
                                          ex φ' = ex φ ∧
                                            (ex φ = 1 → φ' = 0) ∧
                                              ∀ s : ℝ,
                                                0 ≤ s →
                                                  s ≤ 2 ^ (-(2 * G.n * Lp p ^ 2)) →
                                                    ∀ u, G.IsEnd φ' ϑ s u → G.Good K₃ u :=
  by
  obtain ⟨K₃, ps, hK₃, hps, h11⟩ := lemma_11_1 hC
  refine ⟨K₃, ps, hK₃, hps, fun p hp G hI hP a b hc h1 σ hσ m φ M hM ϑ hl hside => ?_⟩
  obtain ⟨φs, φr, ϑs, hφs, hφside, hr, hϑ⟩ := G.exists_approx hσ φ
  have hl2 : ∀ j, G.ψ (ex (ϑs j)) = G.β 1 (ex (φr j)) := fun j => by
    rw [(hr j).2.2]
    exact (hϑ j).2
  obtain ⟨⟨φ', ϑ'⟩, hmem, τ, hτ, hlim⟩ :=
    (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2) |>.prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq
      (x := fun j => (φr j, ϑs j)) (fun j => ⟨Ioo_subset_Icc_self (hr j).1, (hϑ j).1⟩)
  have hφ' : Tendsto (fun j => φr (τ j)) atTop (𝓝 φ') :=
    (continuous_fst.tendsto _).comp hlim
  have hϑ' : Tendsto (fun j => ϑs (τ j)) atTop (𝓝 ϑ') :=
    (continuous_snd.tendsto _).comp hlim
  have hexφ : ex φ' = ex φ :=
    tendsto_nhds_unique ((ex_cont.tendsto φ').comp hφ')
      (((ex_cont.tendsto φ).comp (hφs.comp hτ.tendsto_atTop)).congr fun j =>
        ((hr (τ j)).2.2).symm)
  have hland' : G.ψ (ex ϑ') = G.β 1 (ex φ') :=
    tendsto_nhds_unique (G.ψ_ex_tendsto hϑ')
      ((G.β_ex_tendsto 1 hφ').congr fun j => (hl2 (τ j)).symm)
  have hang' :=
    limit_angle hP hc h1 hM (hφs.comp hτ.tendsto_atTop) hϑ' (fun j => (hϑ (τ j)).2)
  have hside' : ex (2 ^ (m * G.n) * ϑ') = ex σ :=
    by
    rcases hφside with ⟨h, h2⟩ | ⟨h, h2⟩
    · rw [h]; exact hang'.1 fun j => h2 _
    · rw [h]; exact hang'.2 fun j => h2 _
  have hϑeq : ex ϑ' = ex ϑ :=
    side_unique hU (m * G.n) (by rw [hland', hexφ, hl]) (by rw [hside', hside])
  have hδ : (0 : ℝ) < 2 ^ (-(2 * G.n * Lp p ^ 2)) := by positivity
  have hpos :
    ∀ s : ℝ,
      0 < s → s ≤ 2 ^ (-(2 * G.n * Lp p ^ 2)) → ∀ u, G.IsEnd φ' ϑ' s u → G.Good K₃ u :=
    fun s hs hs' u hu =>
    by
    refine good_limit hs.le hφ' hϑ' (fun j => hl2 _) (fun j v hv => ?_) hu
    have hd : (2 : ℝ) ^ (-(-Real.logb 2 s)) = s :=
      by rw [neg_neg]; exact Real.rpow_logb two_pos (by norm_num) hs
    have h2 := (Real.logb_le_iff_le_rpow one_lt_two hs).2 hs'
    exact
      h11 p hp G hI (φr (τ j)) (ϑs (τ j)) ⟨(hr _).2.1.1, (hr _).2.1.2, hl2 _⟩ (hr _).1
        (-Real.logb 2 s) (by linarith) v (by rw [hd]; exact hv)
  refine ⟨φ', hmem.1, hexφ, fun h => ?_, fun s hs hs' u hu => ?_⟩
  · obtain ⟨l, hl⟩ := ex_eq_one.1 (hexφ.trans h)
    have h2 := hmem.1
    simp only [hl] at h2
    have h3 : (-1 : ℝ) < l := by linarith [h2.1]
    have h4 : (l : ℝ) < 1 := by linarith [h2.2]
    have h3' : -1 < l := by exact_mod_cast h3
    have h4' : l < 1 := by exact_mod_cast h4
    have h5 : l = 0 := by omega
    rw [hl, h5]; simp
  · replace hu := hu.shift hϑeq
    rcases eq_or_lt_of_le hs with h0 | h0
    · rw [← h0] at hu; exact good_zero hδ hpos hu
    · exact hpos s h0 hs' u hu

end Rays
end MLC.ArmLoop

end PartO

section PartP

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength
namespace Rays
variable {C p : ℝ} {G : Rays C p}

lemma R_lt (i : ℤ) {u : ℂ} (hu : ‖u‖ < 1) : ‖G.D.R i u‖ < 1 := G.D.maps i _ u hu
lemma R_zero (i : ℤ) : G.D.R i 0 = 0 := G.D.zero i _
lemma R_cont (i : ℤ) : ContinuousOn (G.D.R i) (ball 0 1) := (G.D.diff i _).continuousOn

/-- the end of a lifted path is unique -/
lemma IsEnd.unique {φ ϑ s : ℝ} (hs : 0 ≤ s) {u v : ℂ} (hu : G.IsEnd φ ϑ s u)
    (hv : G.IsEnd φ ϑ s v) : u = v :=
  by
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hu
  obtain ⟨B', c1, c2, c3, c4, rfl⟩ := hv
  exact
    lift_eq Hr_convex.isPreconnected (q := G.pr) b1 c1
      (fun y hy => G.pr_univ.inj_near (b2 y hy)) (fun y hy => by rw [b3 y hy, c3 y hy])
      (ray0_Hr ϑ) (by rw [b4, c4]) _ (ray_Hr hs ϑ)

lemma exists_end {φ ϑ : ℝ} (h : G.ψ (ex ϑ) = G.β 1 (ex φ)) (s : ℝ) : ∃ u, G.IsEnd φ ϑ s u := by
  obtain ⟨B, h1, h2, h3, h4⟩ := G.exists_B h
  exact ⟨_, B, h1, h2, h3, h4, rfl⟩

/-- **[Jas26b, Lemma 11.2(b)].** `u^±(d + n) = I (u^±(d))` for the rays `R^±` at `α` and `φ̂ = 0`;
heights `2^{-(d+n)} = 2^{-d} / 2^n`. -/
theorem lemma_11_2b (hU : Uniformization) (hP : G.Portrait) {ϑ : ℝ} (hϑ : G.ψ (ex ϑ) = G.β 1 1)
    {s : ℝ} {u : ℂ}
    (hu : G.IsEnd 0 ϑ s u) : G.IsEnd 0 ϑ (s / 2 ^ G.n) (G.D.R 1 u) := by
  obtain ⟨m, hm⟩ := hP.fix 1 ϑ hϑ
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hu
  have hmc : ((2 : ℂ) ^ G.n - 1) * ϑ = m := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hm
  -- the multiplication by `2^n` about `2πiϑ`
  set g : ℂ → ℂ := fun y => 2 ^ G.n * y - m * (2 * π * I) with hg
  have hgH : MapsTo g Hr Hr := fun y hy => by
    have e1 : (g y).re = 2 ^ G.n * y.re := by
      rw [hg]; simp only
      rw [show (2 ^ G.n * y - m * (2 * π * I) : ℂ) = ((2 ^ G.n : ℝ) : ℂ) * y - ((m * (2 * π) : ℝ)
          : ℂ) * I by push_cast; ring,
        sub_re, re_ofReal_mul, mul_I_re, ofReal_im]; ring
    rw [Hr, mem_ofPred_eq, e1]; exact mul_nonneg (by positivity) hy
  have hgc : Continuous g := by fun_prop
  have hge : ∀ y, exp (g y) = exp y ^ 2 ^ G.n := fun y => by
    rw [hg]; simp only; rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one,
        ← exp_natCast_mul]; push_cast;
        rfl
  have hg0 : ∀ t : ℂ, g (t / 2 ^ G.n + 2 * π * ϑ * I) = t + 2 * π * ϑ * I := fun t => by
    rw [hg]; simp only
    have : (2 : ℂ) ^ G.n * (t / 2 ^ G.n) = t := by field_simp
    linear_combination this + 2 * π * I * hmc
  have hA0 : G.A (-(2 * π * ((0 : ℝ) : ℂ) * I)) = 0 :=
    by rw [ofReal_zero, mul_zero, zero_mul, neg_zero]; exact G.A_zero
  have hlt : ∀ y ∈ Hr, ‖B (g y)‖ < 1 := fun y hy => b2 _ (hgH hy)
  have hc : ContinuousOn (fun y => G.D.R 1 (B (g y))) Hr :=
    (R_cont 1).comp (b1.comp hgc.continuousOn hgH) fun y hy => mem_ball1.2 (hlt y hy)
  have hbase : G.D.R 1 (B (g (2 * π * ϑ * I))) = 0 := by
    have h3 : g (2 * π * ϑ * I) = 2 * π * ϑ * I := by have := hg0 0; simpa using this
    rw [h3, b4, hA0, R_zero]
  obtain ⟨P, hPY⟩ := G.exists_Y hU G.n
  have hFpr : ∀ y ∈ Hr, (f G.c)^[G.n] (G.pr (G.D.R 1 (B (g y)))) = G.ψ (exp y ^ 2 ^ G.n) :=
      fun y hy => by
    rw [← hge, ← b3 _ (hgH hy)]; exact G.pr_R _ (hlt y hy)
  have key := lift_eq Hr_convex.isPreconnected (q := (f G.c)^[G.n]) (f := fun y => G.pr (G.D.R 1
      (B (g y)))) (g := fun y => G.ψ (exp y))
    (G.pr_univ.diff.continuousOn.comp hc fun y hy => mem_ball1.2 (R_lt 1 (hlt y hy))) G.ψ_exp_cont
    (fun y hy => G.iter_inj_near _ hPY (fun hm => by
      rw [Dyn.Wm, mem_ofPred_eq, hFpr y hy] at hm
      exact G.ψ_W (by rw [norm_pow]; exact one_le_pow₀ (one_le_exp hy)) hm))
    (fun y hy => by rw [hFpr y hy, G.ψ_iter _ (one_le_exp hy)]) (ray0_Hr ϑ)
    (by rw [hbase, G.pr_zero, ← hϑ]; rfl)
  refine ⟨fun y => G.D.R 1 (B (g y)), hc, fun y hy => R_lt 1 (hlt y hy), key, by rw [hA0]; exact
      hbase, ?_⟩
  have := hg0 s
  simp only
  rw [show ((s / 2 ^ G.n : ℝ) : ℂ) = (s : ℂ) / 2 ^ G.n by push_cast; ring, this]

lemma end_iter (hU : Uniformization) (hP : G.Portrait) {ϑ : ℝ} (hϑ : G.ψ (ex ϑ) = G.β 1 1)
    {s : ℝ} {u : ℂ} (hu : G.IsEnd 0 ϑ s u) (j : ℕ) :
    G.IsEnd 0 ϑ (s / 2 ^ (j * G.n)) ((G.D.R 1)^[j] u) := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have := lemma_11_2b hU hP hϑ ih
    rw [Function.iterate_succ_apply', Nat.succ_mul, pow_add, ← div_div]; exact this

lemma one_sub_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x :=
  by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_eq_one_div,
    div_le_iff₀ (by linarith)]
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith)
  nlinarith

/-- the turns: `N₁ = O(X)` turns to `D₁`, then the modulus contracts by `1 - c₇/k` -/
lemma turns (hC : 1 ≤ C) : ∃ K₄ : ℝ, 1 ≤ K₄ ∧ ∀ (p : ℝ) (G : Rays C p) (u : ℂ) (X : ℝ),
    ‖u‖ < 1 → 0 ≤ X → dd 0 u ≤ Real.log G.D.k + X →
    ∀ y : ℝ, 0 ≤ y → ∀ j : ℕ, K₄ * (X + 1) + K₄ * y ≤ j → ‖(G.D.R 1)^[j] u‖ < (1 - 1 / G.D.k)
        * Real.exp (-(y / G.D.k)) := by
  obtain ⟨q, hq0, hq1, h67a⟩ := Data.lemma_6_7a hC le_rfl
  obtain ⟨c₇, hc0, hc1, h67b⟩ := Data.lemma_6_7b hC
  have hl : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  set K := max (1 / -Real.log q) (1 / c₇) + 2 with hK
  have hK1 : 1 / -Real.log q ≤ K - 2 := by
    rw [hK]
    linarith only [le_max_left (1 / -Real.log q) (1 / c₇)]
  have hK2 : 1 / c₇ ≤ K - 2 := by rw [hK]; linarith [le_max_right (1 / -Real.log q) (1 / c₇)]
  have hK3 : 0 < 1 / c₇ := by positivity
  refine ⟨K, by linarith, fun p G u X hu hX hd y hy j hj => ?_⟩
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hk0 : (0 : ℝ) < G.D.k := by linarith
  have h1k : 1 / (G.D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (G.D.k : ℝ) := by positivity
  set us : ℕ → ℂ := fun j => (G.D.R 1)^[j] u with hus
  have hsucc : ∀ j, us (j + 1) = G.D.R 1 (us j) := fun j => Function.iterate_succ_apply' _ _ _
  have hlt : ∀ j, ‖us j‖ < 1 := fun j => by
    induction j with
    | zero => exact hu
    | succ j ih => rw [hsucc]; exact R_lt 1 ih
  -- the first time in `D₁`
  obtain ⟨i, hi, hiD⟩ : ∃ i : ℕ, (i : ℝ) ≤ X / -Real.log q + 1 ∧ ‖us i‖ < 1 - 1 / G.D.k := by
    set N := ⌈X / -Real.log q⌉₊ with hN
    refine ⟨N, (Nat.ceil_lt_add_one (by positivity)).le, ?_⟩
    by_contra! hcon
    have hmono : ∀ i j, us i ∈ {v : ℂ | ‖v‖ < 1 - 1 / G.D.k} → us (i + j) ∈ {v : ℂ | ‖v‖ < 1 - 1 /
        G.D.k} := fun i j h => by
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [← add_assoc, hsucc]
        have h1 := h67b G.D 1 _ (le_of_lt ih)
        have h2 : (1 - c₇ / G.D.k) * ‖us (i + j)‖ ≤ ‖us (i + j)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith [show 0 < c₇ / G.D.k by positivity])
        exact (h1.trans h2).trans_lt ih
    have hall : ∀ i ≤ N, 1 - 1 / G.D.k ≤ ‖us i‖ := fun i hi => by
      by_contra! h
      have := hmono i (N - i) h
      rw [Nat.add_sub_cancel' hi] at this
      exact absurd this (not_lt.2 hcon)
    have hE : ∀ i ≤ N, Pick.E (us i) ≤ q ^ i * Pick.E u := fun i hi => by
      induction i with
      | zero => simp [hus]
      | succ i ih =>
        rw [hsucc]
        refine (h67a G.D 1 (by linarith) _ (hlt i) (hall i (by omega))).trans ?_
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih (by omega)) hq0.le
    have h3 := hE N le_rfl
    have h4 : Pick.E u ≤ G.D.k * Real.exp X := by
      rw [← exp_dd_zero hu]; refine (Real.exp_le_exp.2 hd).trans ?_; rw [Real.exp_add,
          Real.exp_log hk0]
    have h5 : q ^ N * Real.exp X ≤ 1 := by
      have h7 : q ^ N = Real.exp (N * Real.log q) := by rw [Real.exp_natCast_mul, Real.exp_log hq0]
      rw [h7, ← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have h6 := Nat.le_ceil (X / -Real.log q)
      rw [div_le_iff₀ hl, ← hN] at h6; linarith
    have h6 : Pick.E (us N) ≤ G.D.k := by
      calc _ ≤ q ^ N * Pick.E u := h3
        _ ≤ q ^ N * (G.D.k * Real.exp X) := by gcongr
        _ = G.D.k * (q ^ N * Real.exp X) := by ring
        _ ≤ G.D.k * 1 := by gcongr
        _ = _ := mul_one _
    have h7 : (G.D.k : ℝ) < Pick.E (us N) := by
      rw [Pick.E, lt_div_iff₀ (by linarith [hlt N])]
      have h8 : G.D.k * (1 - ‖us N‖) ≤ G.D.k * (1 / G.D.k) := by gcongr; linarith
      rw [mul_one_div_cancel hk0.ne'] at h8
      linarith
    linarith
  -- the later turns
  have hc7k : c₇ / G.D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hlater : ∀ m, ‖us (i + m)‖ ≤ (1 - c₇ / G.D.k) ^ m * ‖us i‖ ∧ ‖us (i + m)‖ ≤ 1 - 1 / G.D.k
      := fun m => by
    induction m with
    | zero => simpa using hiD.le
    | succ m ih =>
      rw [← add_assoc, hsucc]
      have h1 := h67b G.D 1 _ ih.2
      have h0 : 0 < c₇ / G.D.k := by positivity
      refine ⟨h1.trans ?_, h1.trans ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
          ih.2)⟩
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 (by linarith)
  have hij : (i : ℝ) + y / c₇ ≤ j := by
    have h1 : X / -Real.log q ≤ (K - 2) * X := by rw [div_eq_mul_one_div, mul_comm]; gcongr
    have h2 : y / c₇ ≤ (K - 2) * y := by rw [div_eq_mul_one_div, mul_comm]; gcongr
    have : 0 ≤ (K - 2) := by linarith
    nlinarith
  have hyc : 0 ≤ y / c₇ := by positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by exact_mod_cast (by linarith : (i : ℝ)
      ≤ j))
  have hm : y / c₇ ≤ m := by push_cast at hij; linarith
  refine (hlater m).1.trans_lt ?_
  have h1 : (1 - c₇ / G.D.k) ^ m ≤ Real.exp (-(y / G.D.k)) := by
    calc _ ≤ Real.exp (-(c₇ / G.D.k)) ^ m := by
          gcongr
          · linarith
          · linarith [Real.add_one_le_exp (-(c₇ / G.D.k))]
      _ = Real.exp (-(c₇ / G.D.k * m)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        rw [div_le_iff₀ hc0] at hm
        rw [div_mul_eq_mul_div]; gcongr; linarith
  calc _ ≤ Real.exp (-(y / G.D.k)) * ‖us i‖ := by gcongr
    _ < Real.exp (-(y / G.D.k)) * (1 - 1 / G.D.k) := by gcongr
    _ = _ := mul_comm _ _

/-- **[Jas26b, Proposition 11.3].** `u^±(d)` are the ends of the lifts of `R^±`, the rays at `α`
that bound `S₁`, whose angles are `σ = a, b`.
`D_a = {|u| < 1 - a / k}`. -/
theorem prop_11_3 (hU : Uniformization) (hC : 1 ≤ C) : ∃ C₁₇ ps : ℝ, 1 ≤ C₁₇ ∧ 1 ≤ ps ∧ ∀
    p : ℝ, ps ≤ p → ∀ G : Rays C p, G.Input → G.Portrait →
    ∀ a b : ℝ, G.Cons 1 a b → G.w 1 ∈ G.Sec a b → ∀ σ : ℝ, (σ = a ∨ σ = b) → ∀ d : ℝ, ∀ u,
        G.IsEnd 0 σ (2 ^ (-d)) u →
      (G.n * (2 * Lp p ^ 2 + C₁₇ * √(Lp p)) ≤ d → ‖u‖ < 1 - 1 / G.D.k) ∧
      (∀ x : ℝ, 1 ≤ x → x < G.D.k / 2 → G.n * (2 * Lp p ^ 2 + C₁₇ * √(Lp p) + C₁₇ * x)
          ≤ d → ‖u‖ < 1 - x / G.D.k) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → G.n * (2 * Lp p ^ 2 + C₁₇ * √(Lp p) + C₁₇ * G.D.k *
          Real.log (2 / x)) ≤ d → ‖u‖ ≤ x := by
  obtain ⟨K₃, ps, hK₃, hps, h112⟩ := lemma_11_2a hU hC
  obtain ⟨K₄, hK₄, hturn⟩ := turns hC
  obtain ⟨ps', hps', hpL⟩ := exists_pstar 1
  set C₁₇ := K₄ * (K₃ + 2) + 1 with hC₁₇
  have hC1 : 2 * K₄ + 1 ≤ C₁₇ := by nlinarith
  refine ⟨C₁₇, max ps ps', by nlinarith, hps.trans (le_max_left _ _), fun p hp G hI hP a b
      hc h1 σ hσ d u hu => ?_⟩
  have hx1 := hpL p ((le_max_right _ _).trans hp)
  have hn : (0 : ℝ) < G.n := by exact_mod_cast G.n_pos
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hk0 : (0 : ℝ) < G.D.k := by linarith
  have h1k : 1 / (G.D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (G.D.k : ℝ) := by positivity
  have hσl : G.ψ (ex σ) = G.β 1 1 := by rcases hσ with rfl | rfl; exacts [hc.land_a, hc.land_b]
  have e0 : ex 0 = 1 := ex_zero
  -- reduction to the depth `d₀ ∈ [2nL², 2nL² + n)`
  have main : ∀ y : ℝ, 0 ≤ y → G.n * (2 * Lp p ^ 2 + C₁₇ * √(Lp p) + K₄ * y)
      ≤ d → ‖u‖ < (1 - 1 / G.D.k) * Real.exp (-(y / G.D.k)) := by
    intro y hy hd
    have hz : 0 ≤ (d - 2 * G.n * Lp p ^ 2) / G.n := by
      refine div_nonneg ?_ hn.le
      have : 0 ≤ G.n * (C₁₇ * √(Lp p) + K₄ * y) := by positivity
      nlinarith
    set j := ⌊(d - 2 * G.n * Lp p ^ 2) / G.n⌋₊ with hj
    have hj1 : (j : ℝ) * G.n ≤ d - 2 * G.n * Lp p ^ 2 := (le_div_iff₀ hn).1 (Nat.floor_le hz)
    have hj2 : (d - 2 * G.n * Lp p ^ 2) / G.n < j + 1 := Nat.lt_floor_add_one _
    have hj3 : C₁₇ * √(Lp p) + K₄ * y ≤ (d - 2 * G.n * Lp p ^ 2) / G.n :=
        by rw [le_div_iff₀ hn]; nlinarith
    obtain ⟨u₀, hu₀⟩ := G.exists_end (φ := 0) (ϑ := σ) (by rw [e0]; exact hσl)
        (2 ^ (-(d - j * G.n)))
    have hs0 : (0 : ℝ) ≤ 2 ^ (-(d - j * G.n)) := by positivity
    obtain ⟨φ', -, -, h3, h4⟩ := h112 p ((le_max_left _ _).trans hp) G hI hP a b hc h1 σ
        hσ 0 0 0 (by simp) σ (by rw [e0]; exact hσl) (by simp)
    rw [h3 e0] at h4
    have h5 := (h4 _ hs0 (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) u₀ hu₀).1
    have h6 := end_iter hU hP hσl hu₀ j
    have h7 : (2 : ℝ) ^ (-(d - j * G.n)) / 2 ^ (j * G.n) = 2 ^ (-d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; congr 1; push_cast; ring
    rw [h7] at h6
    rw [hu.unique (by positivity) h6]
    refine hturn p G u₀ (K₃ * √(Lp p)) (hu₀.lt hs0) (by positivity) h5 y hy j ?_
    have h8 : K₄ * (K₃ * √(Lp p) + 1) + 1 ≤ C₁₇ * √(Lp p) := by rw [hC₁₇]; nlinarith
    linarith
  refine ⟨fun hd => ?_, fun x hx hxk hd => ?_, fun x hx hx4 hd => ?_⟩
  · have := main 0 le_rfl (by rw [mul_zero, add_zero]; exact hd)
    simpa using this
  · have h2 := main (2 * x) (by linarith) (le_trans (mul_le_mul_of_nonneg_left (by
      nlinarith) hn.le) hd)
    have h3 : x / G.D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
    have h4 := one_sub_exp (show 0 ≤ x / G.D.k by positivity) h3
    rw [← mul_div_assoc] at h4
    have h5 := Real.exp_pos (-(2 * x / G.D.k))
    nlinarith
  · have hl : 0 ≤ Real.log (2 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
    have h2 := main (G.D.k * Real.log (2 / x)) (by positivity) (le_trans
        (mul_le_mul_of_nonneg_left (by
      have h9 : 0 ≤ G.D.k * Real.log (2 / x) := by positivity
      nlinarith) hn.le) hd)
    rw [mul_div_cancel_left₀ _ hk0.ne', Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
    have : (1 - 1 / (G.D.k : ℝ)) * (x / 2) ≤ x := by nlinarith
    linarith

end Rays
end MLC.ArmLoop

end PartP

section PartQ

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

lemma ex_half : ex (1 / 2) = -1 := by
  rw [ex, show (2 * π * ((1 / 2 : ℝ) : ℂ) * I : ℂ) = π * I by push_cast; ring, exp_pi_mul_I]

namespace Rays
variable {C p : ℝ} {G : Rays C p}

lemma ψ_ray_tendsto (G : Rays C p) (θ : ℝ) :
    Tendsto (fun s : ℝ => G.ψ (exp (s + 2 * π * θ * I))) (𝓝[>] 0) (𝓝 (G.ψ (ex θ))) :=
  by
  have h1 := G.ψ_exp_cont _ (ray0_Hr θ)
  have h2 :
    Tendsto (fun s : ℝ => (s + 2 * π * θ * I : ℂ)) (𝓝[>] 0) (𝓝[Hr] (2 * π * θ * I)) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 :=
        ((show Continuous fun s : ℝ => (s + 2 * π * θ * I : ℂ) by fun_prop).tendsto
              0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      rw [ofReal_zero, zero_add] at h3; exact h3
    · filter_upwards [self_mem_nhdsWithin] with s hs using ray_Hr (le_of_lt hs) θ
  exact h1.tendsto.comp h2

lemma ψ_sq (G : Rays C p) {z : ℂ} (hz : 1 ≤ ‖z‖) : G.ψ z ^ 2 = G.ψ (z ^ 2) - G.c := by
  rw [G.ψ_f z hz, f]; ring

/-- `ψ` is odd -/
lemma ψ_neg (G : Rays C p) {z : ℂ} (hz : 1 ≤ ‖z‖) : G.ψ (-z) = -G.ψ z :=
  by
  have key : ∀ z : ℂ, 1 < ‖z‖ → G.ψ (-z) = -G.ψ z := fun z hz =>
    by
    have h1 := G.ψ_sq hz.le
    have h2 := G.ψ_sq (z := -z) (by rw [norm_neg]; exact hz.le)
    rw [neg_sq, ← h1] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · have h3 := G.ψ_inj (show 1 < ‖-z‖ by rwa [norm_neg]) hz h
      have h4 : z = 0 := by linear_combination -h3 / 2
      rw [h4, norm_zero] at hz; linarith
    · exact h
  rcases eq_or_lt_of_le hz with h | h
  · obtain ⟨θ, rfl⟩ := exists_ex h.symm
    have e : ∀ s : ℝ, exp (s + 2 * π * (θ + 1 / 2 : ℝ) * I) = -exp (s + 2 * π * θ * I) :=
      fun s => by rw [exp_ray, exp_ray, ex_add, ex_half]; ring
    have h1 := G.ψ_ray_tendsto (θ + 1 / 2)
    have h2 := (G.ψ_ray_tendsto θ).neg
    rw [ex_add, ex_half, mul_neg_one] at h1
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [e, key]; rw [exp_ray_norm]; exact Real.one_lt_exp_iff.2 hs
  · exact key z h

/-- the points over the closed exterior are in the closed exterior -/
lemma ψ_root (G : Rays C p) (m : ℕ) :
    ∀ {x w : ℂ},
      1 ≤ ‖w‖ → (f G.c)^[m] x = G.ψ w → ∃ w' : ℂ, 1 ≤ ‖w'‖ ∧ w' ^ 2 ^ m = w ∧ x = G.ψ w' :=
  by
  induction m with
  | zero => intro x w hw h; exact ⟨w, hw, by simp, h⟩
  | succ m ih =>
    intro x w hw h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨w₁, h1, h2, h3⟩ := ih hw h
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w₁ two_pos
    have hv1 : 1 ≤ ‖v‖ := by
      rw [← hv, norm_pow] at h1; by_contra! hlt; nlinarith [norm_nonneg v]
    have h4 : x ^ 2 = G.ψ v ^ 2 := by rw [G.ψ_sq hv1, hv, ← h3, f]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact ⟨v, hv1, by rw [pow_succ', pow_mul, hv, h2], h5⟩
    · exact
        ⟨-v, by rwa [norm_neg], by rw [pow_succ', pow_mul, neg_sq, hv, h2], by
          rw [h5, G.ψ_neg hv1]⟩

lemma ray_ne {s s' θ θ' : ℝ} (hs : 0 < s) (hs' : 0 ≤ s') (h : ex θ ≠ ex θ') :
    G.ψ (exp (s + 2 * π * θ * I)) ≠ G.ψ (exp (s' + 2 * π * θ' * I)) := fun he =>
  by
  have h1 : 1 < ‖exp (s + 2 * π * θ * I : ℂ)‖ := by
    rw [exp_ray_norm]
    exact Real.one_lt_exp_iff.2 hs
  rcases eq_or_lt_of_le hs' with h0 | h0
  · rw [← h0, exp_ray_zero] at he; exact G.ψ_ne_of_lt h1 (norm_ex _) he
  · have h2 :=
      G.ψ_inj h1
        (show 1 < ‖exp (s' + 2 * π * θ' * I : ℂ)‖ by
          rw [exp_ray_norm]
          exact Real.one_lt_exp_iff.2 h0)
        he
    have h3 := congrArg norm h2
    rw [exp_ray_norm, exp_ray_norm] at h3
    rw [exp_ray, exp_ray, h3] at h2
    exact h (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s').ne') h2)

lemma ex_ne_of_mem {a θ : ℝ} (h1 : a < θ) (h2 : θ < a + 1) : ex θ ≠ ex a := fun h => by
  have : ex (θ - a) = 1 := by
    obtain ⟨m, hm⟩ := ex_eq.1 h; exact ex_eq_one.2 ⟨m, by linarith⟩
  exact ex_ne_one (by linarith) (by linarith) this

/-- the exterior part of a sector -/
lemma Cons.exterior {v : ℤ} {a b : ℝ} (hc : G.Cons v a b) {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ioo a b) : G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec a b :=
  by
  set E : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo a b with hE
  have hEc : IsPreconnected E := ((convex_Ioi 0).prod (convex_Ioo a b)).isPreconnected
  have hcont : ContinuousOn (fun x : ℝ × ℝ => G.ψ (exp (x.1 + 2 * π * x.2 * I))) E :=
    G.ψ_exp_cont.comp (f := fun x : ℝ × ℝ => (x.1 + 2 * π * x.2 * I : ℂ)) (by fun_prop)
      fun x hx => ray_Hr (le_of_lt hx.1) x.2
  have h1 := hEc.image _ hcont
  have hm := hc.lt
  have hm' := hc.lt'
  refine
    h1.subset_connectedComponentIn
      ⟨((1 : ℝ), (a + b) / 2),
        ⟨show (0 : ℝ) < 1 from one_pos, show a < (a + b) / 2 by linarith,
          show (a + b) / 2 < b by linarith⟩,
        rfl⟩
      ?_ ⟨(s, θ), ⟨hs, hθ⟩, rfl⟩
  rintro _ ⟨x, hx, rfl⟩ hcon
  have hx2 : a < x.2 ∧ x.2 < b := hx.2
  rcases hcon with ⟨s', hs', h⟩ | ⟨s', hs', h⟩
  · exact ray_ne hx.1 hs' (ex_ne_of_mem hx2.1 (by linarith)) h
  · exact ray_ne hx.1 hs' (fun h => ex_ne_of_mem hx2.2 (by linarith) h.symm) h

lemma N_pos (G : Rays C p) : (0 : ℝ) < 2 ^ G.n - 1 := by
  have : (1 : ℝ) < 2 ^ G.n := one_lt_pow₀ one_lt_two G.n_pos.ne'
  linarith

/-- the next ray at a vertex -/
lemma exists_cons (hP : G.Portrait) {v : ℤ} {θ₁ θ₂ : ℝ} (h1 : G.ψ (ex θ₁) = G.β v 1)
    (h2 : G.ψ (ex θ₂) = G.β v 1) (h : θ₁ < θ₂) (h' : θ₂ < θ₁ + 1) :
    ∃ b ≤ θ₂, G.Cons v θ₁ b := by
  classical
  have hN := G.N_pos
  set N : ℝ := 2 ^ G.n - 1 with hNd
  obtain ⟨m₁, hm₁⟩ := hP.fix v θ₁ h1
  have hint : ∀ θ, θ₁ < θ → G.ψ (ex θ) = G.β v 1 → ∃ m : ℕ, 0 < m ∧ θ = θ₁ + m / N :=
    fun θ hθ hl => by
    obtain ⟨m, hm⟩ := hP.fix v θ hl
    have h3 : (0 : ℝ) < (m - m₁ : ℤ) := by
      push_cast
      rw [← hm, ← hm₁, ← mul_sub]
      exact mul_pos hN (by linarith)
    have h4 : 0 < m - m₁ := by exact_mod_cast h3
    refine ⟨(m - m₁).toNat, by omega, ?_⟩
    have h5 : (((m - m₁).toNat : ℤ) : ℝ) = m - m₁ := by
      rw [Int.toNat_of_nonneg h4.le]
      push_cast; ring
    rw [Int.cast_natCast] at h5
    rw [h5, ← hm, ← hm₁]; field_simp; ring
  obtain ⟨m₂, hm₂, hθ₂⟩ := hint θ₂ h h2
  have hex : ∃ m : ℕ, 0 < m ∧ G.ψ (ex (θ₁ + m / N)) = G.β v 1 :=
    ⟨m₂, hm₂, by rw [← hθ₂]; exact h2⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have g3 : θ₁ + (Nat.find hex : ℝ) / N ≤ θ₂ := by
    rw [hθ₂]
    gcongr
    exact_mod_cast Nat.find_min' hex ⟨hm₂, by rw [← hθ₂]; exact h2⟩
  refine ⟨_, g3, ?_, by linarith, h1, g2, fun θ hθ hl => ?_⟩
  · have : 0 < (Nat.find hex : ℝ) / N := div_pos (by exact_mod_cast g1) hN
    linarith
  · obtain ⟨m, hm, rfl⟩ := hint θ hθ.1 hl
    have h5 := hθ.2
    have h6 : (m : ℝ) < Nat.find hex :=
      by
      have :=
        (div_lt_div_iff_of_pos_right hN).1
          (show (m : ℝ) / N < (Nat.find hex : ℝ) / N by linarith)
      exact this
    exact Nat.find_min hex (by exact_mod_cast h6) ⟨hm, hl⟩

/-- a sector of least width exists -/
lemma exists_least (hP : G.Portrait) :
    ∃ v a b, G.Cons v a b ∧ ∀ v' a' b', G.Cons v' a' b' → b - a ≤ b' - a' := by
  classical
  have hN := G.N_pos
  have hint : ∀ v a b, G.Cons v a b → ∃ m : ℕ, (2 ^ G.n - 1) * (b - a) = m :=
    fun v a b hc => by
    obtain ⟨m₁, h1⟩ := hP.fix v a hc.land_a
    obtain ⟨m₂, h2⟩ := hP.fix v b hc.land_b
    have h3 : (0 : ℝ) < (m₂ - m₁ : ℤ) := by
      push_cast
      rw [← h1, ← h2, ← mul_sub]
      exact mul_pos hN (by linarith [hc.lt])
    have h4 : 0 < m₂ - m₁ := by exact_mod_cast h3
    refine ⟨(m₂ - m₁).toNat, ?_⟩
    have h5 : (((m₂ - m₁).toNat : ℤ) : ℝ) = m₂ - m₁ := by
      rw [Int.toNat_of_nonneg h4.le]
      push_cast; ring
    rw [Int.cast_natCast] at h5
    rw [h5, mul_sub, h1, h2]
  have hex : ∃ m : ℕ, ∃ v a b, G.Cons v a b ∧ (2 ^ G.n - 1) * (b - a) = m :=
    by
    obtain ⟨θ, h1⟩ := G.land 1 0
    rw [ex_zero] at h1
    obtain ⟨θ', h2, h3⟩ := hP.two 1 θ h1
    obtain ⟨b, -, hb⟩ := exists_cons hP h1 h3 h2.1 h2.2
    obtain ⟨m, hm⟩ := hint _ _ _ hb
    exact ⟨m, 1, θ, b, hb, hm⟩
  obtain ⟨v, a, b, hc, hm⟩ := Nat.find_spec hex
  refine ⟨v, a, b, hc, fun v' a' b' hc' => ?_⟩
  obtain ⟨m, hm'⟩ := hint _ _ _ hc'
  have h1 : (Nat.find hex : ℝ) ≤ m := by
    exact_mod_cast Nat.find_min' hex ⟨v', a', b', hc', hm'⟩
  rw [← hm, ← hm'] at h1
  exact le_of_mul_le_mul_left h1 hN

/-- a sector of least width contains no vertex -/
lemma Cons.no_vertex (hP : G.Portrait) {v : ℤ} {a b : ℝ} (hc : G.Cons v a b)
    (hmin : ∀ v' a' b', G.Cons v' a' b' → b - a ≤ b' - a') (i : ℤ) : G.β i 1 ∉ G.Sec a b :=
  fun hi => by
  obtain ⟨θ, h1⟩ := G.land i 0
  rw [ex_zero] at h1
  obtain ⟨θ', h2, h3⟩ := hP.two i θ h1
  have hin : ∀ t, G.ψ (ex t) = G.β i 1 → ∃ t' ∈ Ioo a b, ex t' = ex t := fun t ht =>
    hP.sec_ray v a b hc t 0 le_rfl (by rw [exp_ray_zero, ht]; exact hi)
  obtain ⟨t₁, k1, k2⟩ := hin θ h1
  obtain ⟨t₂, k3, k4⟩ := hin θ' h3
  have hne : t₁ ≠ t₂ := fun h => ex_ne_of_mem h2.1 h2.2 (by rw [← k2, ← k4, h])
  have hb := hc.lt'
  have key :
    ∀ t t',
      t ∈ Ioo a b →
        t' ∈ Ioo a b → G.ψ (ex t) = G.β i 1 → G.ψ (ex t') = G.β i 1 → t < t' → False :=
    fun t t' ht ht' hl hl' hlt =>
    by
    obtain ⟨b', h5, h6⟩ := exists_cons hP hl hl' hlt (by linarith [ht.1, ht'.2])
    linarith [hmin _ _ _ h6, ht.1, ht'.2]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key _ _ k1 k3 (by rw [k2, h1]) (by rw [k4, h3]) h
  · exact key _ _ k3 k1 (by rw [k4, h3]) (by rw [k2, h1]) h

/-- **the branch of `f⁻¹` halves the width** -/
lemma Cons.halve (hP : G.Portrait) {v : ℤ} {a b : ℝ} (hc : G.Cons v a b) {i : ℤ}
    (hi : G.β i 1 = G.β v 1) (hcS : G.c ∉ G.Sec a b ∪ (G.Ray a ∪ G.Ray b)) :
    ∃ δ : ℝ, G.ψ (ex (a / 2 + δ)) = G.β (i - 1) 1 ∧ G.ψ (ex (b / 2 + δ)) = G.β (i - 1) 1 :=
  by
  obtain ⟨L, hL, hLe⟩ := hP.sec_log v a b hc _ hcS
  set K := G.Sec a b ∪ (G.Ray a ∪ G.Ray b) with hK
  have hsq : ∀ z ∈ K, exp (L z / 2) ^ 2 = z - G.c := fun z hz => by
    rw [← hLe z hz, ← exp_natCast_mul]; congr 1; push_cast; ring
  have hsc : ContinuousOn (fun z => exp (L z / 2)) K := (hL.div_const 2).cexp
  have hvK : G.β v 1 ∈ K :=
    Or.inr
      (Or.inl ⟨0, le_rfl, by rw [exp_ray_zero, hc.land_a]⟩)
        -- the branch at the preceding vertex
  obtain ⟨S, hSc, hSq, hSv⟩ :
    ∃ S : ℂ → ℂ,
      ContinuousOn S K ∧ (∀ z ∈ K, S z ^ 2 = z - G.c) ∧ S (G.β v 1) = G.β (i - 1) 1 :=
    by
    have h1 := hP.β_f (i - 1)
    rw [sub_add_cancel, hi, f] at h1
    have h2 : G.β (i - 1) 1 ^ 2 = exp (L (G.β v 1) / 2) ^ 2 := by rw [hsq _ hvK, ← h1]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨_, hsc, hsq, h.symm⟩
    · exact ⟨_, hsc.neg, fun z hz => by rw [Pi.neg_apply, neg_sq]; exact hsq z hz, h.symm⟩
  set E : Set (ℝ × ℝ) := Ioi 0 ×ˢ Icc a b with hE
  have hEc : IsPreconnected E := ((convex_Ioi 0).prod (convex_Icc a b)).isPreconnected
  have hEK : ∀ x ∈ E, G.ψ (exp (x.1 + 2 * π * x.2 * I)) ∈ K := fun x hx =>
    by
    have hx2 : a ≤ x.2 ∧ x.2 ≤ b := hx.2
    have hx1 : 0 < x.1 := hx.1
    rcases eq_or_lt_of_le hx2.1 with h | h
    · exact Or.inr (Or.inl ⟨x.1, hx1.le, by rw [h]⟩)
    rcases eq_or_lt_of_le hx2.2 with h' | h'
    · exact Or.inr (Or.inr ⟨x.1, hx1.le, by rw [h']⟩)
    · exact Or.inl (hc.exterior hx1 ⟨h, h'⟩)
  have hc1 : ContinuousOn (fun x : ℝ × ℝ => S (G.ψ (exp (x.1 + 2 * π * x.2 * I)))) E :=
    hSc.comp
      (G.ψ_exp_cont.comp (f := fun x : ℝ × ℝ => (x.1 + 2 * π * x.2 * I : ℂ)) (by fun_prop)
        fun x hx => ray_Hr (le_of_lt hx.1) x.2)
      hEK
  have e2 :
    ∀ x : ℝ × ℝ,
      ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 : ℝ) * I : ℂ) = (x.1 + 2 * π * x.2 * I) / 2 :=
    fun x => by push_cast; ring
  have hc2 :
    ContinuousOn (fun x : ℝ × ℝ => G.ψ (exp ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 : ℝ) * I)))
      E :=
    G.ψ_exp_cont.comp (f := fun x : ℝ × ℝ =>
      ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 : ℝ) * I : ℂ)) (by fun_prop) fun x hx =>
      ray_Hr (half_pos hx.1).le _
  have hsqE :
    ∀ x ∈ E,
      S (G.ψ (exp (x.1 + 2 * π * x.2 * I))) ^ 2 =
        G.ψ (exp ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 : ℝ) * I)) ^ 2 :=
    fun x hx => by
    rw [hSq _ (hEK x hx), G.ψ_sq (one_le_exp (ray_Hr (half_pos hx.1).le _)), e2, ←
      exp_natCast_mul];
    congr 3; push_cast; ring
  have hsign :=
    hEc.eq_or_eq_neg_of_sq_eq hc1 hc2 (fun x hx => hsqE x hx)
      (fun {x} hx h0 => by
        have h3 := hsqE x hx
        rw [h0, hSq _ (hEK x hx)] at h3
        refine hcS ?_
        have h4 : G.ψ (exp (x.1 + 2 * π * x.2 * I)) = G.c := by linear_combination h3
        rw [← h4]; exact hEK x hx)
  obtain ⟨δ, hδ⟩ :
    ∃ δ : ℝ,
      ∀ x ∈ E,
        S (G.ψ (exp (x.1 + 2 * π * x.2 * I))) =
          G.ψ (exp ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 + δ : ℝ) * I)) :=
    by
    rcases hsign with h | h
    · exact ⟨0, fun x hx => by rw [add_zero]; exact h hx⟩
    · refine ⟨1 / 2, fun x hx => ?_⟩
      have h3 :
        exp ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 + 1 / 2 : ℝ) * I) =
          -exp ((x.1 / 2 : ℝ) + 2 * π * (x.2 / 2 : ℝ) * I) :=
        by rw [exp_ray, exp_ray, ex_add, ex_half]; ring
      rw [h3, G.ψ_neg (one_le_exp (ray_Hr (half_pos hx.1).le _))]; exact h hx
  have hend : ∀ θ ∈ Icc a b, G.ψ (ex θ) = G.β v 1 → G.ψ (ex (θ / 2 + δ)) = G.β (i - 1) 1 :=
    fun θ hθ hl =>
    by
    have h1 :
      Tendsto (fun s : ℝ => S (G.ψ (exp (s + 2 * π * θ * I)))) (𝓝[>] 0) (𝓝 (S (G.β v 1))) :=
      by
      refine
        (hSc _ hvK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl ▸ G.ψ_ray_tendsto θ, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with s hs using hEK (s, θ) ⟨hs, hθ⟩
    have h2 : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have :=
          ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0));
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with s hs using half_pos (show 0 < s from hs)
    have h3 := (G.ψ_ray_tendsto (θ / 2 + δ)).comp h2
    rw [← hSv]
    refine tendsto_nhds_unique h3 (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using hδ (s, θ) ⟨hs, hθ⟩
  exact ⟨δ, hend a ⟨le_rfl, hc.lt.le⟩ hc.land_a, hend b ⟨hc.lt.le, le_rfl⟩ hc.land_b⟩

lemma w_notin_ray (G : Rays C p) (i : ℤ) (θ : ℝ) : G.w i ∉ G.Ray θ := by
  rintro ⟨s, hs, h⟩
  exact G.ψ_W (one_le_exp (ray_Hr hs θ)) ⟨i, h⟩

/-- **the sector of least width is the critical value sector** -/
lemma Cons.least (hP : G.Portrait) {v : ℤ} {a b : ℝ} (hc : G.Cons v a b)
    (hmin : ∀ v' a' b', G.Cons v' a' b' → b - a ≤ b' - a') :
    G.β 1 1 = G.β v 1 ∧ G.w 1 ∈ G.Sec a b ∧ ∀ i, G.w i ∈ G.Sec a b → G.w i = G.w 1 :=
  by
  obtain ⟨⟨i, h1, h2⟩, h3⟩ := hP.arm_sec v a b hc
  have hall : ∀ j, G.w j ∈ G.Sec a b → G.w j = G.w i := fun j hj =>
    by
    refine h3 j i ?_ h1 hj h2
    by_contra hne
    exact hc.no_vertex hP hmin j (hc.basin_sec hP hj (by simp) (Or.inr hne))
  have hw : G.w 1 ∈ G.Sec a b := by
    by_contra hw
    obtain ⟨δ, k1, k2⟩ :=
      hc.halve hP h1
        (by
          rw [← G.w_one]; rintro (h | h | h)
          · exact hw h
          · exact G.w_notin_ray 1 a h
          · exact G.w_notin_ray 1 b h)
    have := hc.lt
    have := hc.lt'
    obtain ⟨b', h5, h6⟩ := exists_cons hP k1 k2 (by linarith) (by linarith)
    linarith [hmin _ _ _ h6]
  have hv : G.β 1 1 = G.β v 1 := by
    by_contra hne
    exact hc.no_vertex hP hmin 1 (hc.basin_sec hP hw (by simp) (Or.inr hne))
  exact ⟨hv, hw, fun j hj => (hall j hj).trans (hall 1 hw).symm⟩

/-- … and is unique, and has least width -/
lemma S₁_least (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b) (hw : G.w 1 ∈ G.Sec a b) :
    ∀ v' a' b', G.Cons v' a' b' → b - a ≤ b' - a' :=
  by
  obtain ⟨v, a₀, b₀, hc₀, hmin⟩ := exists_least hP
  obtain ⟨h1, h2, -⟩ := hc₀.least hP hmin
  have hc₁ : G.Cons 1 a₀ b₀ :=
    ⟨hc₀.lt, hc₀.lt', by rw [h1]; exact hc₀.land_a, by rw [h1]; exact hc₀.land_b, by
      rw [h1]; exact hc₀.no⟩
  obtain ⟨t, ht, k1⟩ := exists_ref hP hc hw
  obtain ⟨t', ht', k2⟩ := hc₁.inside hP h2 k1 (ex_ne_one (by norm_num) (by norm_num))
  obtain ⟨m, hm⟩ := ex_eq.1 k2
  have hl : ∀ θ : ℝ, G.ψ (ex (θ + m)) = G.ψ (ex θ) := fun θ => by
    rw [ex_add, ex_int, mul_one]
  have hl' : ∀ θ : ℝ, G.ψ (ex (θ - m)) = G.ψ (ex θ) := fun θ => by
    rw [← hl (θ - m), sub_add_cancel]
  have e : b - a ≤ b₀ - a₀ :=
    by
    have g1 : a₀ ≤ a + m := by
      by_contra! h
      exact
        hc.no (a₀ - m) ⟨by linarith, by linarith [ht'.1, ht.2]⟩
          (by rw [hl']; exact hc₁.land_a)
    have g2 : b + m ≤ b₀ := by
      by_contra! h
      exact
        hc.no (b₀ - m) ⟨by linarith [ht'.2, ht.1], by linarith⟩
          (by rw [hl']; exact hc₁.land_b)
    linarith
  exact fun v' a' b' h => e.trans (hmin v' a' b' h)

/-- `P₀ = S₁ ∩ {G_c < 1}`; the points with `G_c ≥ 1` are the points `ψ z`, `|z| ≥ e` -/
noncomputable def P₀ (G : Rays C p) (a b : ℝ) : Set ℂ := G.Sec a b \ G.ψ '' {z | Real.exp 1 ≤ ‖z‖}

/--
**`P₀` is a Jordan domain**, and its boundary consists of the arcs of the rays of angles `a, b` up
to height `1` and of the cap. ACCEPTED:
these arcs form a Jordan curve; the Riemann map of the inside extends to the closed disk (Riemann,
Carathéodory). This is the first claim of
[Jas26b, Lemma 11.4], for which the paper gives no argument.
PROVED where used (`OuterB.exists_isCap`); the labels give the origin. -/
structure IsCap (G : Rays C p) (a b : ℝ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (closedBall 0 1)
  inj : InjOn g (closedBall 0 1)
  diff : DifferentiableOn ℂ g (ball 0 1)
  zero : g 0 = G.w 1
  ball : g '' ball 0 1 = G.P₀ a b
  sphere :
    g '' sphere 0 1 =
      {z |
        ∃ s ∈ Icc (0 : ℝ) 1,
          ∃ θ ∈ Icc a b, (θ = a ∨ θ = b ∨ s = 1) ∧ z = G.ψ (exp (s + 2 * π * θ * I))}

/--
**[Jas26b, Lemma 11.4].** `D₁ ⊂ P₀`, and `w₁` is the only point of `W` in `P₀`; that `P₀` is a
Jordan domain is `IsCap`.
-/
theorem lemma_11_4 (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b)
    (hw : G.w 1 ∈ G.Sec a b) : G.β 1 '' ball 0 1 ⊆ G.P₀ a b ∧ G.W ∩ G.P₀ a b = {G.w 1} :=
  by
  have h1 : G.β 1 '' ball 0 1 ⊆ G.P₀ a b :=
    by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 := mem_ball_zero_iff.1 hx
    refine
      ⟨hc.basin_sec hP hw hx1.le
          (Or.inl fun h => by rw [h, norm_one] at hx1; exact lt_irrefl _ hx1),
        ?_⟩
    rintro ⟨z, hz, h⟩
    exact G.ψ_J z ((Real.one_le_exp zero_le_one).trans hz) 1 x hx1 h
  refine ⟨h1, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact (hc.least hP (S₁_least hP hc hw)).2.2 i hi.1
  · rintro _ rfl
    exact ⟨⟨1, rfl⟩, h1 ⟨0, by simp, G.β_zero 1⟩⟩

end Rays
end MLC.ArmLoop

end PartQ

section PartR

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

/-- an injective holomorphic map is open -/
lemma open_of_inj {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : InjOn g (ball 0 1)) {s : Set ℂ} (hs : s ⊆ ball 0 1) (hso : IsOpen s) :
    IsOpen (g '' s) :=
  by
  rcases
    (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball 0 1).isPreconnected with
    ⟨w, h⟩ | h
  · have h1 :=
      hi (show (0 : ℂ) ∈ ball (0 : ℂ) 1 by simp)
        (show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
        (by rw [h _ (by simp), h _ (by rw [mem_ball_zero_iff]; norm_num)])
    norm_num at h1
  · exact h s hs hso

/-- comparison of two holomorphic coordinates at a point -/
lemma exists_kappa {β g : ℂ → ℂ} (hβ : DifferentiableOn ℂ β (ball 0 1))
    (hβi : InjOn β (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hgi : InjOn g (ball 0 1)) (h0 : g 0 = β 0) :
    ∃ ρ : ℝ,
      0 < ρ ∧
        ρ ≤ 1 ∧
          ∃ Λ : ℂ → ℂ,
            ContinuousOn Λ (ball 0 ρ) ∧
              ∀ ζ ∈ ball (0 : ℂ) ρ, ‖ζ * exp (Λ ζ)‖ < 1 ∧ β (ζ * exp (Λ ζ)) = g ζ :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hO := open_of_inj hβ hβi subset_rfl isOpen_ball
  obtain ⟨ρ₀, hρ₀, hsub⟩ :=
    Metric.mem_nhds_iff.1
      ((hg.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)).preimage_mem_nhds
        (hO.mem_nhds ⟨0, h00, h0.symm⟩))
  set ρ := min ρ₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  set T := Function.invFunOn β (ball 0 1) with hT
  have hTm : MapsTo T (β '' ball 0 1) (ball 0 1) := fun x hx => Function.invFunOn_mem hx
  have hTe : ∀ x ∈ β '' ball 0 1, β (T x) = x := fun x hx => Function.invFunOn_eq hx
  have hTd := differentiableOn_of_rightInverse isOpen_ball hβ hβi hO hTm hTe
  have hsc : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (ball 0 1) (ball 0 ρ) := fun z hz =>
    by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]; nlinarith
  have hb1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1
  have hgO : MapsTo g (ball 0 ρ) (β '' ball 0 1) := fun z hz =>
    hsub (ball_subset_ball (min_le_left _ _) hz)
  set κ : ℂ → ℂ := fun z => T (g (ρ * z)) with hκ
  have hκd : DifferentiableOn ℂ κ (ball 0 1) :=
    hTd.comp (hg.comp (by fun_prop) fun z hz => hb1 (hsc hz)) fun z hz => hgO (hsc hz)
  have hκe : ∀ z ∈ ball (0 : ℂ) 1, β (κ z) = g (ρ * z) := fun z hz => hTe _ (hgO (hsc hz))
  have hκm : ∀ z ∈ ball (0 : ℂ) 1, κ z ∈ ball (0 : ℂ) 1 := fun z hz => hTm (hgO (hsc hz))
  have hκi : InjOn κ (ball 0 1) := fun x hx y hy h =>
    by
    have h1 : g (ρ * x) = g (ρ * y) := by rw [← hκe x hx, ← hκe y hy, h]
    exact mul_left_cancel₀ hρc (hgi (hb1 (hsc hx)) (hb1 (hsc hy)) h1)
  have hκ0 : κ 0 = 0 := hβi (hκm 0 h00) h00 (by rw [hκe 0 h00, mul_zero, h0])
  set q := dslope κ 0 with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hκd
  have hqz : ∀ z : ℂ, z * q z = κ z := fun z =>
    by
    have := sub_smul_dslope κ 0 z
    rw [sub_zero, hκ0, sub_zero, smul_eq_mul] at this; exact this
  have hq0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h =>
    by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hq, dslope_same] at h;
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hκd hκi h00 h
    · have h1 := hqz z
      rw [h, mul_zero] at h1
      exact hz0 (hκi hz h00 (by rw [← h1, hκ0]))
  obtain ⟨l, -, hl, hle⟩ := Koebe.exists_log hqd hq0
  have hdiv : MapsTo (fun ζ : ℂ => ζ / ρ) (ball 0 ρ) (ball 0 1) := fun ζ hζ =>
    by
    rw [mem_ball_zero_iff] at hζ ⊢
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_lt_one hρ0]
  refine ⟨ρ, hρ0, hρ1, fun ζ => l (ζ / ρ) + Complex.log (q 0 / ρ), ?_, fun ζ hζ => ?_⟩
  · have hlc : ContinuousOn l (ball 0 1) := fun z hz =>
      (hl z hz).continuousAt.continuousWithinAt
    exact (hlc.comp (by fun_prop) hdiv).add continuousOn_const
  · have e : ζ * exp (l (ζ / ρ) + Complex.log (q 0 / ρ)) = κ (ζ / ρ) :=
      by
      rw [exp_add, hle _ (hdiv hζ), Complex.exp_log (div_ne_zero (hq0 0 h00) hρc), ← hqz]
      have := hq0 0 h00
      field_simp
    rw [e]
    exact
      ⟨mem_ball_zero_iff.1 (hκm _ (hdiv hζ)), by
        rw [hκe _ (hdiv hζ), mul_div_cancel₀ _ hρc]⟩

lemma norm_exp_neg (y : ℂ) : ‖exp (-y)‖ = Real.exp (-y.re) := by rw [norm_exp, neg_re]

namespace Rays
variable {C p : ℝ} {G : Rays C p}

/-- **the lift of `g (e^{-y})` by `F^l`**: the piece `P_l` in the logarithmic coordinate. In the
disk `D₁` the map `F^l` is `b ↦ b^{2^l}`, so
near `w₁` the lift is `b₁ = e^{-y/2^l} e^{Λ/2^l}`. -/
lemma exists_lift (hU : Uniformization) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = G.w 1) (hgW : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ≠ 0 →
        g ζ ∈ G.Wᶜ) (l : ℕ) :
    ∃ H : ℂ → ℂ, ContinuousOn H Hr ∧ (∀ y ∈ Hr, (f G.c)^[l * G.n] (H y) = g (exp (-y)))
        ∧ (∀ y ∈ Hr, H y ∈ (G.Wm (l * G.n))ᶜ) ∧
      (∀ y ∈ Hr, ∀ y' ∈ Hr, H y = H y' ↔ exp (-y / 2 ^ l) = exp (-y' / 2 ^ l)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ Λ : ℂ → ℂ, ContinuousOn Λ (ball 0 ρ) ∧ ∀ y ∈ Hr, exp (-y)
          ∈ ball (0 : ℂ) ρ →
        ‖exp ((-y + Λ (exp (-y))) / 2 ^ l)‖ < 1 ∧ H y = G.β 1 (exp ((-y + Λ (exp (-y))) / 2 ^ l))
            := by
  obtain ⟨ρ, hρ0, hρ1, Λ, hΛ, hκ⟩ := exists_kappa (G.β_diff 1) ((G.β_inj 1).mono
      ball_subset_closedBall) hgd (hgi.mono ball_subset_closedBall)
    (by rw [hg0, G.β_zero])
  have hM : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  -- the explicit lift
  set E : ℂ → ℂ := fun y => exp ((-y + Λ (exp (-y))) / 2 ^ l) with hE
  have hEp : ∀ y, E y ^ 2 ^ l = exp (-y) * exp (Λ (exp (-y))) := fun y => by
    rw [hE]; simp only
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; field_simp
  have hE1 : ∀ y, exp (-y) ∈ ball (0 : ℂ) ρ → ‖E y‖ < 1 := fun y hy => by
    have h1 := (hκ _ hy).1
    rw [← hEp, norm_pow] at h1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 h1
  have hEF : ∀ y, exp (-y) ∈ ball (0 : ℂ) ρ → (f G.c)^[l * G.n] (G.β 1 (E y)) = g (exp (-y)) :=
      fun y hy => by
    rw [G.F_iter l 1 (hE1 y hy).le, hEp, (hκ _ hy).2]
  have hEY : ∀ y, exp (-y) ∈ ball (0 : ℂ) ρ → G.β 1 (E y) ∈ (G.Wm (l * G.n))ᶜ := fun y hy hm => by
    rw [Dyn.Wm, mem_ofPred_eq, G.F_iter l 1 (hE1 y hy).le] at hm
    exact G.β_w 1 _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hE1 y hy).le)
        (pow_ne_zero _ (exp_ne_zero _)) hm
  -- the lift
  obtain ⟨P, hP⟩ := G.exists_Y hU (l * G.n)
  have hgm : ∀ y ∈ Hr, g (exp (-y)) ∈ G.Wᶜ := fun y hy => hgW _ (exp_Hr hy) (exp_ne_zero _)
  set r := max 0 (-Real.log ρ) + 1 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrb : ∀ y : ℂ, r ≤ y.re → exp (-y) ∈ ball (0 : ℂ) ρ := fun y hy => by
    rw [mem_ball_zero_iff, norm_exp_neg, ← Real.lt_log_iff_exp_lt hρ0]
    linarith [le_max_right 0 (-Real.log ρ)]
  have hbr : ∀ y : ℂ, exp (-y) ∈ ball (0 : ℂ) ρ → -Real.log ρ < y.re := fun y hy => by
    rw [mem_ball_zero_iff, norm_exp_neg, ← Real.lt_log_iff_exp_lt hρ0] at hy; linarith
  have hrH : (r : ℂ) ∈ Hr := real_Hr hr0.le
  obtain ⟨a, ha, hPa⟩ := G.Y_surj _ hP _ (hEY r (hrb r (by simp)))
  obtain ⟨B, b1, b2, b3, b4⟩ := (G.univ_Q _ hP).lift_convex G.X_open Hr_convex (g :=
      fun y => g (exp (-y)))
    (hg.comp (by fun_prop) fun y hy => mem_closedBall_zero_iff.2 (exp_Hr hy))
        hgm hrH ha (by rw [G.Q_eval, hPa]; exact hEF r (hrb r (by simp)))
  set H : ℂ → ℂ := fun y => P (B y) with hH
  have hHc : ContinuousOn H Hr := hP.diff.continuousOn.comp b1 fun y hy => mem_ball1.2 (b2 y hy)
  have hHF : ∀ y ∈ Hr, (f G.c)^[l * G.n] (H y) = g (exp (-y)) :=
      fun y hy => by rw [← G.Q_eval]; exact b3 y hy
  have hHY : ∀ y ∈ Hr, H y ∈ (G.Wm (l * G.n))ᶜ := fun y hy => hP.maps (mem_ball1.2 (b2 y hy))
  have hloc : ∀ y ∈ Hr, ∃ V, IsOpen V ∧ H y ∈ V ∧ InjOn (f G.c)^[l * G.n] V := fun y hy =>
      G.iter_inj_near _ hP (hHY y hy)
  have hSm : MapsTo (fun y : ℂ => exp (-y)) {y : ℂ | y ∈ Hr ∧ exp (-y) ∈ ball (0 : ℂ) ρ}
      (ball 0 ρ) := fun y hy => hy.2
  -- the two lifts agree
  have hS : IsPreconnected {y : ℂ | y ∈ Hr ∧ exp (-y) ∈ ball (0 : ℂ) ρ} := by
    have e : {y : ℂ | y ∈ Hr ∧ exp (-y) ∈ ball (0 : ℂ) ρ} = {y : ℂ | 0 ≤ y.re} ∩ {y : ℂ |
        -Real.log ρ < y.re} := by
      ext y; refine and_congr_right fun _ => ⟨hbr y, fun h => ?_⟩
      rw [mem_ball_zero_iff, norm_exp_neg, ← Real.lt_log_iff_exp_lt hρ0]
      have : -Real.log ρ < y.re := h
      linarith
    rw [e]; exact ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_gt _)).isPreconnected
  have hagree := lift_eq hS (q := (f G.c)^[l * G.n]) (f := H) (g := fun y => G.β 1 (E y))
      (hHc.mono fun y hy => hy.1)
    ((G.β_cont 1).comp ((((continuous_neg.continuousOn).add (hΛ.comp (by fun_prop)
        hSm)).div_const _).cexp)
      fun y hy => mem_closedBall_zero_iff.2 (hE1 y hy.2).le) (fun y hy => hloc y hy.1)
    (fun y hy => by rw [hHF y hy.1, hEF y hy.2]) (t₀ := (r : ℂ)) ⟨hrH, hrb r (by simp)⟩
        (by simp only [hH, b4, hPa])
  -- translations
  have hshift : ∀ (m : ℤ), ∀ y ∈ Hr, y + m * (2 * π * I) ∈ Hr := fun m y hy => by
    have : (y + m * (2 * π * I)).re = y.re := by
      rw [show (m * (2 * π * I) : ℂ) = ((m * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, add_re,
          mul_I_re, ofReal_im]; ring
    rw [Hr, mem_ofPred_eq, this]; exact hy
  have hesh : ∀ (m : ℤ) (y : ℂ), exp (-(y + m * (2 * π * I))) = exp (-y) := fun m y => by
    rw [neg_add, exp_add, ← neg_mul, ← Int.cast_neg, exp_int_mul_two_pi_mul_I, mul_one]
  have htrans : ∀ (m : ℤ) (y₀ : ℂ), y₀ ∈ Hr → H (y₀ + m * (2 * π * I)) = H y₀ → ∀ y ∈ Hr,
      H (y + m * (2 * π * I)) = H y := fun m y₀ hy₀ h0 =>
    lift_eq Hr_convex.isPreconnected (q := (f G.c)^[l * G.n]) (hHc.comp (by fun_prop) (hshift m))
        hHc (fun y hy => hloc _ (hshift m y hy))
      (fun y hy => by rw [hHF _ (hshift m y hy), hHF y hy, hesh]) hy₀ h0
  have hEsh : ∀ (m : ℤ) (y : ℂ), E (y + m * (2 * π * I)) = E y * exp (-(m * (2 * π * I)) / 2 ^ l)
      := fun m y => by
    rw [hE]; simp only; rw [hesh, ← exp_add]; congr 1; ring
  have hexm : ∀ (m : ℤ) (y : ℂ), exp (-(y + m * (2 * π * I)) / 2 ^ l) = exp (-y / 2 ^ l)
      * exp (-(m * (2 * π * I)) / 2 ^ l) := fun m y => by
    rw [← exp_add]; congr 1; ring
  have hrr := hrb r (by simp)
  have hrrm : ∀ m : ℤ, exp (-((r : ℂ) + m * (2 * π * I))) ∈ ball (0 : ℂ) ρ :=
      fun m => by rw [hesh]; exact hrr
  refine ⟨H, hHc, hHF, hHY, fun y hy y' hy' => ⟨fun h => ?_, fun h => ?_⟩, ρ, hρ0, hρ1, Λ, hΛ,
      fun y hy hyρ => ⟨hE1 y hyρ, hagree y ⟨hy, hyρ⟩⟩⟩
  · have h1 : exp (-y) = exp (-y') := hgi (mem_closedBall_zero_iff.2 (exp_Hr hy))
      (mem_closedBall_zero_iff.2 (exp_Hr hy'))
      (by rw [← hHF y hy, ← hHF y' hy', h])
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : y' = y + m * (2 * π * I) := by linear_combination hm
    have h3 := htrans m y hy (by rw [← h2, h]) r hrH
    rw [hagree _ ⟨hrH, hrr⟩, hagree _ ⟨hshift m r hrH, hrrm m⟩] at h3
    have h4 := (G.β_inj 1) (mem_closedBall_zero_iff.2 (hE1 _ (hrrm m)).le)
        (mem_closedBall_zero_iff.2 (hE1 _ hrr).le) h3
    rw [hEsh] at h4
    have h5 : exp (-(m * (2 * π * I)) / 2 ^ l) = 1 := mul_eq_left₀ (exp_ne_zero _) |>.1 h4
    rw [h2, hexm, h5, mul_one]
  · have h1 : exp (-y) = exp (-y') := by
      have e : ∀ y : ℂ, exp (-y) = exp (-y / 2 ^ l) ^ 2 ^ l :=
          fun y => by rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
      rw [e, e, h]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : y' = y + m * (2 * π * I) := by linear_combination hm
    rw [h2, hexm] at h
    have h5 : exp (-(m * (2 * π * I)) / 2 ^ l) = 1 := mul_eq_left₀ (exp_ne_zero _) |>.1 h.symm
    rw [h2]
    refine (htrans m r hrH ?_ y hy).symm
    rw [hagree _ ⟨hrH, hrr⟩, hagree _ ⟨hshift m r hrH, hrrm m⟩, hEsh, h5, mul_one]

end Rays
end MLC.ArmLoop

end PartR

section PartS

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength
namespace Rays
variable {C p : ℝ} {G : Rays C p}

/-- `P_l`, the component of `F^{-l}(P₀)` that contains `w₁` -/
noncomputable def Pl (G : Rays C p) (a b : ℝ) (l : ℕ) : Set ℂ :=
  connectedComponentIn ((f G.c)^[l * G.n] ⁻¹' G.P₀ a b) (G.w 1)

/-- The parametrization of the closed piece `P_l`: `F^l (g_l z) = g (z^{2^l})`. -/
structure IsPl (G : Rays C p) (a b : ℝ) (g : ℂ → ℂ) (l : ℕ) (gl H : ℂ → ℂ) : Prop where
  cont : ContinuousOn gl (closedBall 0 1)
  inj : InjOn gl (closedBall 0 1)
  zero : gl 0 = G.w 1
  model : ∀ z : ℂ, ‖z‖ ≤ 1 → (f G.c)^[l * G.n] (gl z) = g (z ^ 2 ^ l)
  int : gl '' ball 0 1 = G.Pl a b l
  bd : gl '' sphere 0 1 = frontier (G.Pl a b l)
  closed : gl '' closedBall 0 1 = closure (G.Pl a b l)
  bdd : Bornology.IsBounded (G.Pl a b l)
  opn : IsOpen (G.Pl a b l)
  conn : IsConnected (G.Pl a b l)
  basin : G.β 1 '' ball 0 1 ⊆ G.Pl a b l
  W : G.W ∩ G.Pl a b l = {G.w 1}
  /-- the logarithmic parametrization -/
  Hc : ContinuousOn H Hr
  HF : ∀ y ∈ Hr, (f G.c)^[l * G.n] (H y) = g (exp (-y))
  HY : ∀ y ∈ Hr, H y ∈ (G.Wm (l * G.n))ᶜ
  Hgl : ∀ y ∈ Hr, H y = gl (exp (-y / 2 ^ l))

lemma exists_pow_log (l : ℕ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) :
    -(2 ^ l * Complex.log z) ∈ Hr ∧
      exp (- -(2 ^ l * Complex.log z) / 2 ^ l) = z ∧
        exp (- -(2 ^ l * Complex.log z)) = z ^ 2 ^ l :=
  by
  have hM : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [Hr, mem_ofPred_eq, show (2 : ℂ) ^ l = ((2 ^ l : ℝ) : ℂ) by push_cast; rfl, neg_re,
      re_ofReal_mul, Complex.log_re]
    have := Real.log_nonpos (norm_nonneg z) hz1
    have h2 : (0 : ℝ) < 2 ^ l := by positivity
    nlinarith
  · rw [neg_neg, mul_div_cancel_left₀ _ hM, Complex.exp_log hz]
  · rw [neg_neg,
      show (2 : ℂ) ^ l * Complex.log z = ((2 ^ l : ℕ) : ℂ) * Complex.log z by push_cast; rfl,
      exp_natCast_mul, Complex.exp_log hz]

lemma punct_conn : IsPreconnected (ball (0 : ℂ) 1 \ {0}) :=
  by
  have e : ball (0 : ℂ) 1 \ {0} = (fun y : ℂ => exp (-y)) '' {y : ℂ | 0 < y.re} :=
    by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨-Complex.log z, ?_, by simp only [neg_neg]; exact Complex.exp_log h2⟩
      rw [mem_ofPred_eq, neg_re, Complex.log_re, neg_pos]
      exact Real.log_neg (norm_pos_iff.2 h2) (mem_ball_zero_iff.1 h1)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by
        rw [mem_ball_zero_iff, norm_exp_neg, Real.exp_lt_one_iff]
        have : 0 < y.re := hy
        linarith, exp_ne_zero _⟩
  rw [e]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ (by fun_prop)

/-- the continuity of the parametrization -/
lemma gl_cont {l : ℕ} {H gl β : ℂ → ℂ} {w : ℂ} (hHc : ContinuousOn H Hr)
    (hgH : ∀ y ∈ Hr, H y = gl (exp (-y / 2 ^ l))) (hβ : ContinuousOn β (closedBall 0 1))
    (hβ0 : β 0 = w) (hgl0 : gl 0 = w) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {Λ : ℂ → ℂ}
    (hΛ : ContinuousOn Λ (ball 0 ρ))
    (hHρ :
      ∀ y ∈ Hr,
        exp (-y) ∈ ball (0 : ℂ) ρ →
          ‖exp ((-y + Λ (exp (-y))) / 2 ^ l)‖ < 1 ∧
            H y = β (exp ((-y + Λ (exp (-y))) / 2 ^ l))) :
    ContinuousOn gl (closedBall 0 1) :=
  by
  have hM : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  have hMr : (0 : ℝ) < 2 ^ l := by positivity
  intro z₀ hz₀
  have hz₀1 := mem_closedBall_zero_iff.1 hz₀
  rcases eq_or_ne z₀ 0 with rfl | h0
  · -- near `0` the map is `β (z exp (Λ (z^N) / N))`
    refine ContinuousAt.continuousWithinAt ?_
    set k : ℂ → ℂ := fun z => z * exp (Λ (z ^ 2 ^ l) / 2 ^ l) with hk
    have hk0 : k 0 = 0 := by simp [hk]
    have hpow : ∀ z : ℂ, ‖z‖ < ρ → z ^ 2 ^ l ∈ ball (0 : ℂ) ρ := fun z hz =>
      by
      rw [mem_ball_zero_iff, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (by linarith) (by positivity)).trans_lt hz
    have hkc : ContinuousAt k 0 :=
      by
      have h1 : ContinuousAt Λ ((0 : ℂ) ^ 2 ^ l) :=
        hΛ.continuousAt (isOpen_ball.mem_nhds (hpow 0 (by simpa using hρ0)))
      exact
        continuousAt_id.mul
          ((ContinuousAt.comp (f := fun z : ℂ => z ^ 2 ^ l) h1 (by fun_prop)).div_const
              _).cexp
    have hβk : ContinuousAt (fun z => β (k z)) 0 :=
      by
      have h1 : ContinuousAt β (k 0) := by rw [hk0]; exact hβ.continuousAt (closedBall_mem_nhds _
          one_pos)
      exact h1.comp hkc
    refine hβk.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
    have hz1 := mem_ball_zero_iff.1 hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hk0, hβ0, hgl0]
    · obtain ⟨h1, h2, h3⟩ := exists_pow_log l hz0 (by linarith : ‖z‖ ≤ 1)
      have h4 := (hHρ _ h1 (by rw [h3]; exact hpow z hz1)).2
      rw [hgH _ h1, h2, h3, neg_neg, add_div, mul_div_cancel_left₀ _ hM, exp_add,
        Complex.exp_log hz0] at h4
      exact h4.symm
  · -- a local logarithm
    set L : ℂ → ℂ := fun z => -(2 ^ l * (Complex.log z₀ + Complex.log (z / z₀))) with hL
    have hLc : ContinuousAt L z₀ :=
      by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / z₀)) z₀ :=
        ContinuousAt.clog (by fun_prop) (by rw [div_self h0]; exact one_mem_slitPlane)
      exact (continuousAt_const.mul (continuousAt_const.add h1)).neg
    have hLe : ∀ z : ℂ, z ≠ 0 → exp (-L z / 2 ^ l) = z := fun z hz =>
      by
      rw [hL]; simp only
      rw [neg_neg, mul_div_cancel_left₀ _ hM, exp_add, Complex.exp_log h0,
        Complex.exp_log (div_ne_zero hz h0)];
      field_simp
    have hLH : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → L z ∈ Hr := fun z hz hz1 =>
      by
      rw [Hr, mem_ofPred_eq, hL]; simp only
      rw [show (2 : ℂ) ^ l = ((2 ^ l : ℝ) : ℂ) by push_cast; rfl, neg_re, re_ofReal_mul,
        add_re, Complex.log_re, Complex.log_re, norm_div,
        Real.log_div (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 h0)]
      have := Real.log_nonpos (norm_nonneg z) hz1
      nlinarith
    have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, z ≠ 0 ∧ ‖z‖ ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0), self_mem_nhdsWithin] with
        z h1 h2 using ⟨h1, mem_closedBall_zero_iff.1 h2⟩
    have h1 : Tendsto L (𝓝[closedBall 0 1] z₀) (𝓝[Hr] (L z₀)) :=
      tendsto_nhdsWithin_iff.2
        ⟨hLc.tendsto.mono_left nhdsWithin_le_nhds, hev.mono fun z hz => hLH z hz.1 hz.2⟩
    have h2 := (hHc _ (hLH z₀ h0 hz₀1)).tendsto.comp h1
    rw [hgH _ (hLH z₀ h0 hz₀1), hLe z₀ h0] at h2
    refine Tendsto.congr' ?_ h2
    filter_upwards [hev] with z hz
    simp only [Function.comp]
    rw [hgH _ (hLH z hz.1 hz.2), hLe z hz.1]

/-- lifts of open maps are open -/
lemma open_lift {q H h : ℂ → ℂ} (hq : Continuous q) {O : Set ℂ} (hO : IsOpen O)
    (hH : ContinuousOn H O) (hloc : ∀ y ∈ O, ∃ V, IsOpen V ∧ H y ∈ V ∧ InjOn q V)
    (he : ∀ y ∈ O, q (H y) = h y) (hh : ∀ s ⊆ O, IsOpen s → IsOpen (h '' s)) :
    IsOpen (H '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨V, hV, hyV, hVi⟩ := hloc y hy
  have hN := hH.isOpen_inter_preimage hO hV
  have hM := hh _ inter_subset_left hN
  filter_upwards [hV.mem_nhds hyV,
    (hM.preimage hq).mem_nhds
      (mem_preimage.2
        (mem_image_of_mem h (show y ∈ O ∩ H ⁻¹' V from ⟨hy, hyV⟩) |> fun k => by
          rw [he y hy]; exact k))] with
    x hx hx'
  obtain ⟨y', ⟨h1, h2⟩, h3⟩ := hx'
  exact ⟨y', h1, hVi h2 hx (by rw [he y' h1, h3])⟩

lemma cont_iter (G : Rays C p) (m : ℕ) : Continuous (f G.c)^[m] := by
  have : Continuous (f G.c) := by unfold f; fun_prop
  exact this.iterate m

/-- **[Jas26b, Lemma 11.5], first part.** -/
theorem exists_Pl (hU : Uniformization) (hP : G.Portrait) {a b : ℝ} (hc : G.Cons 1 a b)
    (hw : G.w 1 ∈ G.Sec a b) {g : ℂ → ℂ} (hg : G.IsCap a b g)
    (l : ℕ) : ∃ gl H, G.IsPl a b g l gl H := by
  classical
  obtain ⟨h114, hWP⟩ := lemma_11_4 hP hc hw
  have hgW : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ≠ 0 → g ζ ∈ G.Wᶜ := fun ζ h1 h0 hm => by
    rcases lt_or_eq_of_le h1 with h | h
    · have h2 : g ζ ∈ G.W ∩ G.P₀ a b := ⟨hm, by rw [← hg.ball]; exact ⟨ζ, mem_ball_zero_iff.2 h,
        rfl⟩⟩
      rw [hWP, mem_singleton_iff, ← hg.zero] at h2
      exact h0 (hg.inj (mem_closedBall_zero_iff.2 h1) (by simp) h2)
    · have h2 : g ζ ∈ g '' Metric.sphere 0 1 := ⟨ζ, mem_sphere_zero_iff_norm.2 h, rfl⟩
      rw [hg.sphere] at h2
      obtain ⟨s, hs, θ, -, -, h3⟩ := h2
      exact G.ψ_W (one_le_exp (ray_Hr hs.1 θ)) (h3 ▸ hm)
  obtain ⟨H, hHc, hHF, hHY, hHi, ρ, hρ0, hρ1, Λ, hΛ, hHρ⟩ := exists_lift hU hg.cont hg.inj hg.diff
      hg.zero hgW l
  set q := (f G.c)^[l * G.n] with hq
  have hM : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  set gl : ℂ → ℂ := fun z => if z = 0 then G.w 1 else H (-(2 ^ l * Complex.log z)) with hgl
  have gl0 : gl 0 = G.w 1 := by simp [hgl]
  have gl1 : ∀ z : ℂ, z ≠ 0 → gl z = H (-(2 ^ l * Complex.log z)) := fun z hz => by simp [hgl, hz]
  have hHgl : ∀ y ∈ Hr, H y = gl (exp (-y / 2 ^ l)) := fun y hy => by
    have h1 : ‖exp (-y / 2 ^ l)‖ ≤ 1 := by
      have : exp (-y / 2 ^ l) ^ 2 ^ l = exp (-y) :=
        by rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
      have h2 := exp_Hr hy
      rw [← this, norm_pow] at h2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 h2
    obtain ⟨k1, k2, -⟩ := exists_pow_log l (exp_ne_zero (-y / 2 ^ l)) h1
    rw [gl1 _ (exp_ne_zero _)]; exact ((hHi y hy _ k1).2 k2.symm)
  have hwm : G.w 1 ∈ G.Wm (l * G.n) := G.W_sub _ ⟨1, rfl⟩
  have hglY : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → gl z ∈ (G.Wm (l * G.n))ᶜ := fun z hz hz1 => by
      rw [gl1 z hz]; exact hHY _ (exists_pow_log l hz hz1).1
  have hglc : ContinuousOn gl (closedBall 0 1) := gl_cont hHc hHgl (G.β_cont 1) (G.β_zero 1)
      gl0 hρ0 hρ1 hΛ hHρ
  have hgli : InjOn gl (closedBall 0 1) := fun x hx y hy h => by
    have hx1 := mem_closedBall_zero_iff.1 hx
    have hy1 := mem_closedBall_zero_iff.1 hy
    rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
    · rfl
    · exact absurd hwm (by rw [← gl0, h]; exact hglY y hy0 hy1)
    · exact absurd hwm (by rw [← gl0, ← h]; exact hglY x hx0 hx1)
    · obtain ⟨k1, k2, -⟩ := exists_pow_log l hx0 hx1
      obtain ⟨k3, k4, -⟩ := exists_pow_log l hy0 hy1
      rw [gl1 x hx0, gl1 y hy0, hHi _ k1 _ k3, k2, k4] at h; exact h
  have hqw : q (G.w 1) = G.w 1 := by
    rw [hq, G.iter_w, G.w_eq]; exact ⟨l, by push_cast; ring⟩
  have hmodel : ∀ z : ℂ, ‖z‖ ≤ 1 → q (gl z) = g (z ^ 2 ^ l) := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [gl0, hqw, zero_pow (by positivity), hg.zero]
    · obtain ⟨k1, -, k3⟩ := exists_pow_log l hz0 hz
      rw [gl1 z hz0, hHF _ k1, k3]
  have hqc : Continuous q := G.cont_iter _
  have hP0 : ∀ z : ℂ, ‖z‖ ≤ 1 → (q (gl z) ∈ G.P₀ a b ↔ ‖z‖ < 1) := fun z hz => by
    have hzp : ‖z ^ 2 ^ l‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    rw [hmodel z hz, ← hg.ball]
    refine ⟨fun h => ?_, fun h => ⟨_, by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h (by positivity), rfl⟩⟩
    obtain ⟨x, hx, hxe⟩ := h
    have h1 := hg.inj (ball_subset_closedBall hx) (mem_closedBall_zero_iff.2 hzp) hxe
    rw [h1, mem_ball_zero_iff, norm_pow] at hx
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 hx
  -- the open set `O = P_l \ {w₁}`
  set O := H '' {y : ℂ | 0 < y.re} with hO
  have hOgl : O = gl '' (ball 0 1 \ {0}) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : 0 < y.re := hy
      refine ⟨exp (-y / 2 ^ l), ⟨?_, exp_ne_zero _⟩, (hHgl y hy'.le).symm⟩
      rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff, show (-y / 2 ^ l : ℂ) =
          ((1 / 2 ^ l : ℝ) : ℂ) * -y by push_cast; ring, re_ofReal_mul, neg_re]
      have : (0 : ℝ) < 1 / 2 ^ l := by positivity
      nlinarith
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hz1 := mem_ball_zero_iff.1 hz
      refine ⟨_, ?_, (gl1 z hz0).symm⟩
      rw [mem_ofPred_eq, show (2 : ℂ) ^ l = ((2 ^ l : ℝ) : ℂ) by push_cast; rfl, neg_re,
          re_ofReal_mul, Complex.log_re]
      have := Real.log_neg (norm_pos_iff.2 hz0) hz1
      have h2 : (0 : ℝ) < 2 ^ l := by positivity
      nlinarith
  obtain ⟨PY, hPY⟩ := G.exists_Y hU (l * G.n)
  have hsubH : {y : ℂ | 0 < y.re} ⊆ Hr := fun y hy => show 0 ≤ y.re from le_of_lt hy
  have hOo : IsOpen O := by
    refine open_lift hqc (isOpen_lt continuous_const continuous_re) (hHc.mono hsubH)
        (fun y hy => G.iter_inj_near _ hPY (hHY y (hsubH hy)))
      (fun y hy => hHF y (hsubH hy)) (fun s hs hso => ?_)
    have e : (fun y : ℂ => g (exp (-y))) '' s = g '' (exp '' (Neg.neg '' s)) := by rw
        [image_image, image_image]
    rw [e]
    refine open_of_inj hg.diff (hg.inj.mono ball_subset_closedBall) ?_ (Complex.isOpenMap_exp _
        ((Homeomorph.neg ℂ).isOpenMap _ hso))
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_exp_neg, Real.exp_lt_one_iff]
    have : 0 < y.re := hs hy
    linarith
  have hballO : gl '' ball 0 1 = O ∪ {G.w 1} := by
    have e1 : ({G.w 1} : Set ℂ) = gl '' {0} := by rw [image_singleton, gl0]
    have e2 : ball (0 : ℂ) 1 = (ball 0 1 \ {0}) ∪ {0} := by ext z; by_cases h : z = 0 <;> simp [h]
    rw [hOgl, e1, ← image_union, ← e2]
  have hKc : IsCompact (gl '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn
      hglc
  have hclos : ∀ x, x ∈ closure (gl '' ball 0 1) → q x ∈ G.P₀ a b → x ∈ gl '' ball 0 1 :=
      fun x hx hqx => by
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hKc.isClosed hx
    exact ⟨z, mem_ball_zero_iff.2 ((hP0 z (mem_closedBall_zero_iff.1 hz)).1 hqx), rfl⟩
  have hqβ : ∀ x : ℂ, ‖x‖ < 1 → q (G.β 1 x) ∈ G.P₀ a b := fun x hx => by
    rw [hq, G.F_iter l 1 hx.le]
    exact h114 ⟨_, by rw [mem_ball_zero_iff, norm_pow]; exact
            pow_lt_one₀ (norm_nonneg _) hx (by positivity), rfl⟩
  -- `D₁ ⊂ P_l`
  have hβO : G.β 1 '' (ball 0 1 \ {0}) ⊆ O := by
    refine sub_of_frontier (punct_conn.image _ ((G.β_cont 1).mono fun x hx =>
        ball_subset_closedBall hx.1)) hOo ?_ ?_
    · set y : ℂ := ((max 0 (-Real.log ρ) + 1 : ℝ) : ℂ) with hy
      have hy0 : 0 < y.re := by rw [hy, ofReal_re]; positivity
      have hyρ : exp (-y) ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, norm_exp_neg, ← Real.lt_log_iff_exp_lt hρ0, hy, ofReal_re]
        linarith [le_max_right 0 (-Real.log ρ)]
      obtain ⟨h1, h2⟩ := hHρ y hy0.le hyρ
      exact ⟨H y, ⟨_, ⟨mem_ball_zero_iff.2 h1, exp_ne_zero _⟩, h2.symm⟩, y, hy0, rfl⟩
    · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩ hf
      have hx1 := mem_ball_zero_iff.1 hx
      have h1 := hclos _ (closure_mono (by rw [hballO]; exact subset_union_left) hf.1) (hqβ x hx1)
      rw [hballO] at h1
      rcases h1 with h1 | h1
      · exact hf.2 (by rwa [hOo.interior_eq])
      · rw [mem_singleton_iff, ← G.β_zero 1] at h1
        exact hx0 (G.β_inj 1 (ball_subset_closedBall hx) (by simp) h1)
  have hβU : G.β 1 '' ball 0 1 ⊆ gl '' ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hballO]
    rcases eq_or_ne x 0 with rfl | h0
    · right; exact G.β_zero 1
    · left; exact hβO ⟨x, ⟨hx, h0⟩, rfl⟩
  have hUo : IsOpen (gl '' ball 0 1) := by
    have e : gl '' ball 0 1 = O ∪ G.β 1 '' ball 0 1 := by
      refine Subset.antisymm ?_ (union_subset (by rw [hballO]; exact subset_union_left) hβU)
      rw [hballO]; exact union_subset_union_right _ (by rintro _ rfl; exact ⟨0, by simp,
          G.β_zero 1⟩)
    rw [e]; exact hOo.union (open_of_inj (G.β_diff 1) ((G.β_inj 1).mono ball_subset_closedBall)
        subset_rfl isOpen_ball)
  have hw1 : G.w 1 ∈ gl '' ball 0 1 := ⟨0, by simp, gl0⟩
  have hwq : G.w 1 ∈ q ⁻¹' G.P₀ a b := by rw [mem_preimage, hqw]; exact h114 ⟨0, by simp,
      G.β_zero 1⟩
  have hUconn : IsPreconnected (gl '' ball 0 1) := (convex_ball 0 1).isPreconnected.image _
      (hglc.mono ball_subset_closedBall)
  have hPlq : ∀ x ∈ G.Pl a b l, q x ∈ G.P₀ a b := fun x hx => (connectedComponentIn_subset _ _ hx
      : x ∈ q ⁻¹' G.P₀ a b)
  have hball : gl '' ball 0 1 = G.Pl a b l := by
    refine Subset.antisymm (hUconn.subset_connectedComponentIn hw1 ?_) (sub_of_frontier
        isPreconnected_connectedComponentIn hUo
      ⟨G.w 1, mem_connectedComponentIn hwq, hw1⟩ fun x hx hf => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hP0 z (mem_closedBall_zero_iff.1 (ball_subset_closedBall hz))).2 (mem_ball_zero_iff.1
          hz)
    · exact hf.2 (by rw [hUo.interior_eq]; exact hclos x hf.1 (hPlq x hx))
  have hclosed : gl '' closedBall 0 1 = closure (G.Pl a b l) := by
    rw [← hball]
    refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall) hKc.isClosed)
    have h1 : ContinuousOn gl (closure (ball 0 1)) :=
      by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hglc
    have h2 := h1.image_closure
    rw [closure_ball (0 : ℂ) one_ne_zero] at h2
    exact h2
  have hsph : gl '' Metric.sphere 0 1 = frontier (G.Pl a b l) := by
    rw [frontier, ← hball, hUo.interior_eq, hball, ← hclosed, ← hball, ← hgli.image_sdiff_subset
        ball_subset_closedBall, closedBall_sdiff_ball]
  refine ⟨gl, H, hglc, hgli, gl0, hmodel, hball, hsph, hclosed, ?_, by rw [← hball]; exact hUo,
    ⟨⟨G.w 1, by rw [← hball]; exact hw1⟩, by rw [← hball]; exact hUconn⟩, by rw [← hball]; exact
        hβU, ?_, hHc, hHF, hHY, hHgl⟩
  · rw [← hball]; exact hKc.isBounded.subset (image_mono ball_subset_closedBall)
  · refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨⟨1, rfl⟩, by rw [← hball]; exact hw1⟩)
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    have h1 : q (G.w i) ∈ G.P₀ a b := hPlq _ hi
    have h2 : q (G.w i) = G.w i := by rw [hq, G.iter_w, G.w_eq]; exact ⟨l, by push_cast; ring⟩
    rw [← hWP]; exact ⟨⟨i, rfl⟩, by rw [← h2]; exact h1⟩

end Rays
end MLC.ArmLoop

end PartS

section PartT

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength

lemma pow_exp (m : ℕ) (y : ℂ) : exp ((2 : ℂ) ^ m * y) = exp y ^ 2 ^ m := by
  rw [← exp_natCast_mul]; push_cast; rfl

lemma two_pow_mul_Hr {m : ℕ} {y : ℂ} (hy : y ∈ Hr) : (2 : ℂ) ^ m * y ∈ Hr := by
  rw [Hr, mem_ofPred_eq, show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul];
  exact mul_nonneg (by positivity) hy

/-- the points over a point of the closed exterior, in polar coordinates -/
lemma polar_root {m : ℕ} {s θ : ℝ} {w : ℂ} (h : w ^ 2 ^ m = exp (s + 2 * π * θ * I)) :
    ∃ ϑ : ℝ, w = exp ((s / 2 ^ m : ℝ) + 2 * π * ϑ * I) ∧ ∃ k : ℤ, 2 ^ m * ϑ = θ + k :=
  by
  have hM : 2 ^ m ≠ 0 := by positivity
  have hMr : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : ‖w‖ = Real.exp (s / 2 ^ m) :=
    by
    refine (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hM).1 ?_
    rw [← norm_pow, h, Rays.exp_ray_norm, ← Real.exp_natCast_mul]; congr 1; push_cast;
    field_simp
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by rw [h1]; exact_mod_cast (Real.exp_pos _).ne'
  obtain ⟨ϑ, hϑ⟩ :=
    exists_ex (z := w / ‖w‖)
      (by rw [norm_div, norm_real, norm_norm, div_self (by exact_mod_cast hw0)])
  have h2 : w = exp ((s / 2 ^ m : ℝ) + 2 * π * ϑ * I) := by
    rw [exp_ray, hϑ, ← h1, mul_div_cancel₀ _ hw0]
  refine ⟨ϑ, h2, ex_eq.1 ?_⟩
  have h3 :
    exp ((s / 2 ^ m : ℝ) + 2 * π * ϑ * I) ^ 2 ^ m = exp (s + 2 * π * (2 ^ m * ϑ : ℝ) * I) :=
    by rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
  rw [← h2, h, exp_ray, exp_ray] at h3
  exact (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s).ne') h3).symm

namespace Rays
variable {C p : ℝ} {G : Rays C p}

lemma IsPl.mem_bd {a b : ℝ} {g : ℂ → ℂ} {l : ℕ} {gl H : ℂ → ℂ} (h : G.IsPl a b g l gl H)
    {x : ℂ} : x ∈ frontier (G.Pl a b l) ↔ ∃ y : ℂ, y.re = 0 ∧ H y = x :=
  by
  rw [← h.bd]; constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; norm_num at hz1
    obtain ⟨k1, k2, -⟩ := exists_pow_log l hz0 hz1.le
    refine ⟨_, ?_, by rw [h.Hgl _ k1, k2]⟩
    rw [show (2 : ℂ) ^ l = ((2 ^ l : ℝ) : ℂ) by push_cast; rfl, neg_re, re_ofReal_mul,
      Complex.log_re, hz1, Real.log_one, mul_zero, neg_zero]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨exp (-y / 2 ^ l), ?_, (h.Hgl y hy.ge).symm⟩
    rw [mem_sphere_zero_iff_norm, norm_exp,
      show (-y / 2 ^ l : ℂ) = ((1 / 2 ^ l : ℝ) : ℂ) * -y by push_cast; ring, re_ofReal_mul,
      neg_re, hy]
    simp

/-- **lifting of paths in `∂P₀` to `Γ_l`** -/
lemma IsPl.path (hU : Uniformization) {a b : ℝ} {g : ℂ → ℂ} (hg : G.IsCap a b g) {l : ℕ}
    {gl H : ℂ → ℂ} (h : G.IsPl a b g l gl H) {ω : ℝ → ℂ} (hω : ContinuousOn ω (Icc 0 1))
    (hωH : ∀ t ∈ Icc (0 : ℝ) 1, ω t ∈ Hr)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, G.ψ (exp (2 ^ (l * G.n) * ω t)) ∈ g '' sphere 0 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : G.ψ (exp (ω t₀)) ∈ frontier (G.Pl a b l)) :
    ∀ t ∈ Icc (0 : ℝ) 1, G.ψ (exp (ω t)) ∈ frontier (G.Pl a b l) :=
  by
  have hq :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (f G.c)^[l * G.n] (G.ψ (exp (ω t))) = G.ψ (exp (2 ^ (l * G.n) * ω t)) :=
    fun t ht => by rw [G.ψ_iter _ (one_le_exp (hωH t ht)), pow_exp]
  obtain ⟨s, hsc, hsi⟩ := inv_cont (isCompact_closedBall 0 1) hg.cont hg.inj
  have hc1 : ContinuousOn (fun t => G.ψ (exp (2 ^ (l * G.n) * ω t))) (Icc 0 1) :=
    G.ψ_exp_cont.comp (f := fun t => (2 : ℂ) ^ (l * G.n) * ω t) (continuousOn_const.mul hω)
      fun t ht => two_pow_mul_Hr (hωH t ht)
  set J : ℝ → ℂ := fun t => s (G.ψ (exp (2 ^ (l * G.n) * ω t))) with hJ
  have hJc : ContinuousOn J (Icc 0 1) :=
    hsc.comp hc1 fun t ht => image_mono sphere_subset_closedBall (hs t ht)
  have hJs : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ = 1 ∧ g (J t) = G.ψ (exp (2 ^ (l * G.n) * ω t)) :=
    fun t ht => by
    obtain ⟨z, hz, hze⟩ := hs t ht
    have : J t = z := by rw [hJ]; simp only; rw [← hze, hsi z (sphere_subset_closedBall hz)]
    rw [this]; exact ⟨mem_sphere_zero_iff_norm.1 hz, hze⟩
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_path hJc (q := 0) fun t ht h0 => by
    have := (hJs t ht).1; rw [h0, norm_zero] at this; norm_num at this
  simp only [sub_zero] at hΛe
  have hΛr : ∀ t ∈ Icc (0 : ℝ) 1, (Λ t).re = 0 := fun t ht => by
    have := (hJs t ht).1
    rw [← hΛe t ht, norm_exp] at this; exact Real.exp_eq_one_iff _ |>.1 this
  obtain ⟨y₀, hy₀, hHy₀⟩ := h.mem_bd.1 h0
  have hex : exp (Λ t₀) = exp (-y₀) := by
    rw [hΛe t₀ ht₀]
    refine
      hg.inj (mem_closedBall_zero_iff.2 (hJs t₀ ht₀).1.le)
        (mem_closedBall_zero_iff.2 (by rw [norm_exp_neg, hy₀]; simp)) ?_
    rw [(hJs t₀ ht₀).2, ← hq t₀ ht₀, ← hHy₀, h.HF y₀ hy₀.ge]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 hex
  set y : ℝ → ℂ := fun t => -Λ t + k * (2 * π * I) with hy
  have hyr : ∀ t ∈ Icc (0 : ℝ) 1, (y t).re = 0 := fun t ht =>
    by
    rw [hy]; simp only
    rw [show (k * (2 * π * I) : ℂ) = ((k * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, add_re,
      mul_I_re, ofReal_im, neg_re, hΛr t ht];
    ring
  have hye : ∀ t ∈ Icc (0 : ℝ) 1, exp (-y t) = J t := fun t ht =>
    by
    rw [← hΛe t ht, hy]; simp only
    rw [neg_add, neg_neg, exp_add, ← neg_mul, ← Int.cast_neg, exp_int_mul_two_pi_mul_I,
      mul_one]
  have hyH : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ Hr := fun t ht => (hyr t ht).ge
  have hy0 : y t₀ = y₀ := by rw [hy]; simp only; linear_combination -hk
  obtain ⟨P, hP⟩ := G.exists_Y hU (l * G.n)
  have key :=
    lift_eq (convex_Icc (0 : ℝ) 1).isPreconnected (q := (f G.c)^[l * G.n]) (f := fun t =>
      H (y t)) (g := fun t => G.ψ (exp (ω t)))
      (h.Hc.comp (hΛ.neg.add continuousOn_const) hyH) (G.ψ_exp_cont.comp hω hωH)
      (fun t ht => G.iter_inj_near _ hP (h.HY _ (hyH t ht)))
      (fun t ht => by rw [h.HF _ (hyH t ht), hye t ht, hq t ht, (hJs t ht).2]) ht₀
      (by simp only [hy0, hHy₀])
  exact fun t ht => h.mem_bd.2 ⟨y t, hyr t ht, key t ht⟩

lemma ray_scale (m : ℕ) (s ϑ : ℝ) :
    (2 : ℂ) ^ m * ((s / 2 ^ m : ℝ) + 2 * π * ϑ * I) = s + 2 * π * (2 ^ m * ϑ : ℝ) * I :=
  by
  have : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast; field_simp

lemma exp_congr_angle {s θ θ' : ℝ} (h : ex θ = ex θ') :
    exp (s + 2 * π * θ * I) = exp (s + 2 * π * θ' * I) := by rw [exp_ray, exp_ray, h]

/-- the points of `Γ_l` over `α` are the points `x (j / 2^l)` -/
lemma IsPl.vertex {a b : ℝ} (hc : G.Cons 1 a b) {g : ℂ → ℂ} (hg : G.IsCap a b g) {l : ℕ}
    {gl H : ℂ → ℂ} (h : G.IsPl a b g l gl H) :
    (∀ j : ℕ, G.β 1 (ex (j / 2 ^ l)) ∈ frontier (G.Pl a b l)) ∧
      ∀ x ∈ frontier (G.Pl a b l),
        (f G.c)^[l * G.n] x = G.β 1 1 → ∃ j : ℕ, j < 2 ^ l ∧ x = G.β 1 (ex (j / 2 ^ l)) :=
  by
  classical
  have hMr : (0 : ℝ) < 2 ^ l := by positivity
  obtain ⟨ζ₀, hζ₀, hζe⟩ : G.β 1 1 ∈ g '' sphere 0 1 := by
    rw [hg.sphere]; exact
      ⟨0, ⟨le_rfl, zero_le_one⟩, a, ⟨le_rfl, hc.lt.le⟩, Or.inl rfl, by
        rw [exp_ray_zero, hc.land_a]⟩
  have hζ1 := mem_sphere_zero_iff_norm.1 hζ₀
  have hx : ∀ j : ℕ, ∃ x : ℂ, ‖x‖ = 1 ∧ x ^ 2 ^ l = ζ₀ ∧ gl x = G.β 1 (ex (j / 2 ^ l)) :=
    fun j =>
    by
    have h1 : G.β 1 (ex (j / 2 ^ l)) ∈ closure (G.Pl a b l) :=
      by
      refine closure_mono h.basin ?_
      have h2 : ContinuousOn (G.β 1) (closure (Metric.ball 0 1)) := by
        rw [closure_ball (0 : ℂ) one_ne_zero]; exact G.β_cont 1
      refine h2.image_closure ⟨_, ?_, rfl⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 (norm_ex _).le
    rw [← h.closed] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have hx1 := mem_closedBall_zero_iff.1 hx
    have h3 : g (x ^ 2 ^ l) = g ζ₀ :=
      by
      rw [← h.model x hx1, hxe, G.F_iter l 1 (norm_ex _).le, hζe, ex_pow]; congr 1
      exact ex_eq_one.2 ⟨j, by push_cast; field_simp⟩
    have h4 :=
      hg.inj
        (mem_closedBall_zero_iff.2
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1))
        (sphere_subset_closedBall hζ₀) h3
    refine ⟨x, ?_, h4, hxe⟩
    rw [← h4, norm_pow] at hζ1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 hζ1
  choose x hx1 hx2 hx3 using hx
  refine
    ⟨fun j => by rw [← h.bd]; exact ⟨x j, mem_sphere_zero_iff_norm.2 (hx1 j), hx3 j⟩,
      fun z hz hzα => ?_⟩
  rw [← h.bd] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  have hzζ : z ^ 2 ^ l = ζ₀ :=
    by
    rw [h.model z hz1.le, ← hζe] at hzα
    exact
      hg.inj (mem_closedBall_zero_iff.2 (by rw [norm_pow, hz1, one_pow]))
        (sphere_subset_closedBall hζ₀) hzα
  have hinj : InjOn x (Finset.range (2 ^ l) : Set ℕ) := fun i hi j hj hij =>
    by
    have h1 : ex (i / 2 ^ l) = ex (j / 2 ^ l) :=
      G.β_inj 1 (mem_closedBall_zero_iff.2 (norm_ex _).le)
        (mem_closedBall_zero_iff.2 (norm_ex _).le) (by rw [← hx3, ← hx3, hij])
    obtain ⟨m, hm⟩ := ex_eq.1 h1
    have h2 : (i : ℝ) = j + m * 2 ^ l := by field_simp at hm; linarith
    have h3 : (i : ℤ) = j + m * 2 ^ l := by exact_mod_cast h2
    have h4 : (i : ℤ) < 2 ^ l := by exact_mod_cast Finset.mem_range.1 hi
    have h5 : (j : ℤ) < 2 ^ l := by exact_mod_cast Finset.mem_range.1 hj
    have h6 : m = 0 := by
      have h7 : (0 : ℤ) < 2 ^ l := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with h8 | h8
      · have : m * 2 ^ l ≤ -1 * 2 ^ l := by gcongr; omega
        omega
      · have : 1 * 2 ^ l ≤ m * 2 ^ l := by gcongr; omega
        omega
    rw [h6] at h3; omega
  have hsub : (Finset.range (2 ^ l)).image x ⊆ (Polynomial.nthRoots (2 ^ l) ζ₀).toFinset :=
    fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]; exact hx2 j
  have heq :=
    Finset.eq_of_subset_of_card_le hsub
      (by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  have hzm : z ∈ (Polynomial.nthRoots (2 ^ l) ζ₀).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]; exact hzζ
  rw [← heq] at hzm
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hzm
  exact ⟨j, Finset.mem_range.1 hj, hx3 j⟩

/-- the side with a point on it starts at a point `x (j / 2^l)` -/
lemma IsPl.side_start (hU : Uniformization) {a b : ℝ} (hc : G.Cons 1 a b) {g : ℂ → ℂ}
    (hg : G.IsCap a b g) {l : ℕ} {gl H : ℂ → ℂ} (h : G.IsPl a b g l gl H) {σ : ℝ}
    (hσ : σ = a ∨ σ = b) {s ϑ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hϑ : ex (2 ^ (l * G.n) * ϑ) = ex σ)
    (hx : G.ψ (exp ((s / 2 ^ (l * G.n) : ℝ) + 2 * π * ϑ * I)) ∈ frontier (G.Pl a b l)) :
    ∃ j : ℕ, j < 2 ^ l ∧ G.ψ (ex ϑ) = G.β 1 (ex (j / 2 ^ l)) :=
  by
  have hσl : G.ψ (ex σ) = G.β 1 1 := by rcases hσ with rfl | rfl; exacts [hc.land_a, hc.land_b]
  have hσm : σ ∈ Icc a b := by
    rcases hσ with rfl | rfl
    exacts [⟨le_rfl, hc.lt.le⟩, ⟨hc.lt.le, le_rfl⟩]
  have hσ' : ∀ s' : ℝ, σ = a ∨ σ = b ∨ s' = 1 := fun _ =>
    hσ.elim Or.inl fun h => Or.inr (Or.inl h)
  have key :=
    h.path hU hg (ω := fun t : ℝ => ((t * s / 2 ^ (l * G.n) : ℝ) + 2 * π * ϑ * I : ℂ))
      (by fun_prop) (fun t ht => ray_Hr (by have := hs.1; have := ht.1; positivity) ϑ)
      (fun t ht => by
        rw [ray_scale, exp_congr_angle hϑ, hg.sphere]
        exact
          ⟨t * s, ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩, σ, hσm,
            hσ' _, rfl⟩)
      (t₀ := 1) ⟨zero_le_one, le_rfl⟩ (by simpa only [one_mul] using hx) 0
      ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, zero_div] at key
  rw [exp_ray_zero] at key
  refine (h.vertex hc hg).2 _ key ?_
  rw [G.ψ_iter _ (norm_ex _).ge, ex_pow]; push_cast; rw [hϑ, hσl]

/-- **[Jas26b, Lemma 11.5], second part**: the curve `Γ_l = ∂P_l` consists of the points `x (j /
2^l)`, of the arcs of the rays `R^±_{j/2^l}` from
these points up to the height `2^{-ln}`, and of arcs of the equipotential of this height, each of
angular width `(b - a) / 2^{ln} < 2^{-ln}`, which
begin at the ends of the `2^l` rays `R^+_{j/2^l}`. The rays `R^±_φ` are the rays that land at `x
(φ)` and that `F^l` maps to `R^±`. -/
theorem IsPl.boundary (hU : Uniformization) {a b : ℝ} (hc : G.Cons 1 a b)
    {g : ℂ → ℂ} (hg : G.IsCap a b g) {l : ℕ} {gl H : ℂ → ℂ}
    (h : G.IsPl a b g l gl H) (z : ℂ) : z ∈ frontier (G.Pl a b l) ↔
    ∃ j : ℕ, j < 2 ^ l ∧ ∃ ϑ : ℝ, G.ψ (ex ϑ) = G.β 1 (ex (j / 2 ^ l)) ∧
      ∃ s ∈ Icc (0 : ℝ) 1, ((ex (2 ^ (l * G.n) * ϑ) = ex a ∨ ex (2 ^ (l * G.n) * ϑ) = ex b) ∧
          z = G.ψ (exp ((s / 2 ^ (l * G.n) : ℝ) + 2 * π * ϑ * I))) ∨
        (ex (2 ^ (l * G.n) * ϑ) = ex a ∧
          z = G.ψ (exp ((1 / 2 ^ (l * G.n) : ℝ) +
            2 * π * (ϑ + s * ((b - a) / 2 ^ (l * G.n)) : ℝ) * I))) := by
  set m := l * G.n with hm
  have hMr : (0 : ℝ) < 2 ^ m := by positivity
  have hab : 0 < b - a := by linarith [hc.lt]
  -- the path along a cap
  let capParameter (ϑ t : ℝ) : ℂ :=
    (1 / 2 ^ m : ℝ) + 2 * π * (ϑ + t * ((b - a) / 2 ^ m) : ℝ) * I
  have cap : ∀ ϑ : ℝ, ex (2 ^ m * ϑ) = ex a → ∀ t₀ ∈ Icc (0 : ℝ) 1,
      G.ψ (exp (capParameter ϑ t₀)) ∈ frontier (G.Pl a b l) →
      ∀ t ∈ Icc (0 : ℝ) 1, G.ψ (exp (capParameter ϑ t)) ∈ frontier (G.Pl a b l) :=
    fun ϑ hϑ t₀ ht₀ h0 =>
    h.path hU hg (ω := capParameter ϑ) (by unfold capParameter; fun_prop)
      (fun t ht => ray_Hr (by positivity) _) (fun t ht => by
        have e : ex (2 ^ m * (ϑ + t * ((b - a) / 2 ^ m))) = ex (a + t * (b - a)) := by
          rw [ex_add, ← hϑ, ← ex_add]; congr 1; field_simp
        dsimp only [capParameter]
        rw [ray_scale, exp_congr_angle e, hg.sphere]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, _, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
          Or.inr (Or.inr rfl), rfl⟩) ht₀ h0
  constructor
  · intro hz
    -- the image in `∂P₀`
    obtain ⟨y, hy, hyz⟩ := h.mem_bd.1 hz
    have h1 : (f G.c)^[m] z ∈ g '' sphere 0 1 := by
      rw [← hyz, h.HF y hy.ge]
      exact ⟨_, mem_sphere_zero_iff_norm.2 (by rw [norm_exp_neg, hy]; simp), rfl⟩
    rw [hg.sphere] at h1
    obtain ⟨s, hs, θ, hθ, hcase, h2⟩ := h1
    obtain ⟨w, -, hw, rfl⟩ := G.ψ_root m (one_le_exp (ray_Hr hs.1 θ)) h2
    obtain ⟨ϑ, rfl, k, hk⟩ := polar_root hw
    have hϑ : ex (2 ^ m * ϑ) = ex θ := ex_eq.2 ⟨k, hk⟩
    rcases or_assoc.2 hcase with hθ' | rfl
    · obtain ⟨j, hj, h3⟩ := h.side_start hU hc hg hθ' hs hϑ hz
      refine ⟨j, hj, ϑ, h3, s, hs, Or.inl ⟨?_, rfl⟩⟩
      rcases hθ' with rfl | rfl
      · exact Or.inl hϑ
      · exact Or.inr hϑ
    · set t := (θ - a) / (b - a) with ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hθ.1]) hab.le, by
        rw [ht, div_le_one hab]
        linarith [hθ.2]⟩
      set ϑa := ϑ + (a - θ) / 2 ^ m with hϑa
      have e1 : ϑ = ϑa + t * ((b - a) / 2 ^ m) := by rw [hϑa, ht]; field_simp; ring
      have e2 : ex (2 ^ m * ϑa) = ex a := by
        refine ex_eq.2 ⟨k, ?_⟩; rw [hϑa, mul_add, hk]; field_simp; ring
      have h4 := cap ϑa e2 t ht01 (by
        dsimp only [capParameter]
        rwa [← e1]) 0 ⟨le_rfl, zero_le_one⟩
      dsimp only [capParameter] at h4
      rw [zero_mul, add_zero] at h4
      obtain ⟨j, hj, h5⟩ := h.side_start hU hc hg (Or.inl rfl) ⟨zero_le_one, le_rfl⟩ e2 h4
      exact ⟨j, hj, ϑa, h5, t, ht01, Or.inr ⟨e2, by rw [← e1]⟩⟩
  · rintro ⟨j, hj, ϑ, h1, s, hs, h2⟩
    have hstart : G.ψ (ex ϑ) ∈ frontier (G.Pl a b l) := by rw [h1]; exact (h.vertex hc hg).1 j
    have side : ∀ σ : ℝ, (σ = a ∨ σ = b) → ex (2 ^ m * ϑ) = ex σ → ∀ t ∈ Icc (0 : ℝ) 1,
        G.ψ (exp ((t / 2 ^ m : ℝ) + 2 * π * ϑ * I)) ∈ frontier (G.Pl a b l) := fun σ hσ hϑ => by
      have hσm : σ ∈ Icc a b := by
        rcases hσ with rfl | rfl
        exacts [⟨le_rfl, hc.lt.le⟩, ⟨hc.lt.le, le_rfl⟩]
      refine h.path hU hg (ω := fun t : ℝ => ((t / 2 ^ m : ℝ) + 2 * π * ϑ * I : ℂ)) (by fun_prop)
        (fun t ht => ray_Hr (by have := ht.1; positivity) ϑ) (fun t ht => ?_)
        (t₀ := 0) ⟨le_rfl, zero_le_one⟩ ?_
      · rw [ray_scale, exp_congr_angle hϑ, hg.sphere]
        exact ⟨t, ht, σ, hσm, hσ.elim Or.inl fun h => Or.inr (Or.inl h), rfl⟩
      · simp only [zero_div]; rw [exp_ray_zero]; exact hstart
    rcases h2 with ⟨h3 | h3, rfl⟩ | ⟨h3, rfl⟩
    · exact side a (Or.inl rfl) h3 s hs
    · exact side b (Or.inr rfl) h3 s hs
    · refine cap ϑ h3 0 ⟨le_rfl, zero_le_one⟩ ?_ s hs
      dsimp only [capParameter]
      rw [zero_mul, add_zero]
      exact side a (Or.inl rfl) h3 1 ⟨zero_le_one, le_rfl⟩

end Rays
end MLC.ArmLoop

end PartT

section PartU

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.ArmLoop
open MLC.Cusp MLC.Center MLC.LoopLength
namespace Rays
variable {C p : ℝ} {G : Rays C p}

lemma ψ_Wm (G : Rays C p) (m : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) : G.ψ z ∈ (G.Wm m)ᶜ := fun hm => by
  rw [Dyn.Wm, mem_ofPred_eq, G.ψ_iter m hz] at hm
  exact G.ψ_W (by rw [norm_pow]; exact one_le_pow₀ hz) hm

/--
**the caps**: two points of the equipotential of height `s` with angles at distance at most `s`
are at bounded distance; the exterior is
covered by the right half-plane -/
lemma cap_near (G : Rays C p) {m : ℕ} {P : ℂ → ℂ} (hP : Univ (G.Wm m)ᶜ P) {s θ θ' : ℝ}
    (hs : 0 < s) (h : |θ' - θ| ≤ s) :
    Near P 4 (G.ψ (exp (s + 2 * π * θ' * I))) (G.ψ (exp (s + 2 * π * θ * I))) :=
  by
  have hre : ∀ t : ℝ, (s + 2 * π * t * I : ℂ).re = s := fun t => by
    rw [show (s + 2 * π * t * I : ℂ) = s + ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
      add_re, ofReal_re, mul_I_re, ofReal_im];
    ring
  set y : ℂ := s + 2 * π * θ * I with hy
  set y' : ℂ := s + 2 * π * θ' * I with hy'
  have hyr : 0 < y.re := by rw [hre]; exact hs
  have hyr' : 0 < y'.re := by rw [hre]; exact hs
  have hlt : ∀ v ∈ ball (0 : ℂ) 1, 0 < (hp y v).re := fun v hv =>
    hp_re hyr (mem_ball_zero_iff.1 hv)
  have h1e : ∀ v ∈ ball (0 : ℂ) 1, exp (hp y v) ∈ {z : ℂ | 1 < ‖z‖} := fun v hv => by
    rw [mem_ofPred_eq, norm_exp]; exact Real.one_lt_exp_iff.2 (hlt v hv)
  have hd : DifferentiableOn ℂ (fun v => G.ψ (exp (hp y v))) (ball 0 1) :=
    by
    have h2 : DifferentiableOn ℂ (fun v => exp (hp y v)) (ball 0 1) := fun v hv =>
      (hasDerivAt_hp y
          (mem_ball_zero_iff.1 hv)).differentiableAt.cexp.differentiableWithinAt
    exact G.ψ_diff.comp h2 h1e
  obtain ⟨u, hu, hPu⟩ := G.Y_surj m hP _ (G.ψ_Wm m (one_le_exp hyr.le))
  obtain ⟨T, k1, k2, k3, k4⟩ :=
    hP.lift _ hd (fun v hv => G.ψ_Wm m (le_of_lt (h1e v hv))) 0 (by simp) u
      (mem_ball_zero_iff.2 hu) (by rw [hPu, hp_zero])
  have hv := hpi_lt hyr hyr'
  refine
    ⟨T (hpi y y'), u, mem_ball_zero_iff.1 (k2 (mem_ball_zero_iff.2 hv)), hu, by
      rw [k3 _ (mem_ball_zero_iff.2 hv), hp_hpi hyr hyr'], hPu, ?_⟩
  rw [← k4, dd_comm]
  refine
    (dd_map k1 k2 (by simp) hv).trans
      ?_
        -- the distance in the half-plane
  have hsq : ‖hpi y y'‖ ^ 2 ≤ (24 / 25) ^ 2 :=
    by
    have e1 : y' - y = ((2 * π * (θ' - θ) : ℝ) : ℂ) * I := by rw [hy, hy']; push_cast; ring
    have e2 : y' + conj y = ((2 * s : ℝ) : ℂ) + ((2 * π * (θ' - θ) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hy, hy'] <;> ring
    rw [hpi, norm_div, div_pow, e1, e2, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add_mul_I, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one]
    have h3 : (θ' - θ) ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h4 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [div_le_iff₀ (by positivity)]
    have h5 : π ^ 2 * (θ' - θ) ^ 2 ≤ 10 * s ^ 2 :=
      mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)
    nlinarith
  have hr : ‖hpi y y'‖ ≤ 24 / 25 := le_of_sq_le_sq hsq (by norm_num)
  rw [dd, pd_zero,
    Real.log_le_iff_le_exp (div_pos (by linarith [norm_nonneg (hpi y y')]) (by linarith))]
  rw [div_le_iff₀ (by linarith)]
  have h6 : (49 : ℝ) ≤ Real.exp 4 :=
    by
    have h7 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      (49 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [norm_nonneg (hpi y y')]

/-- **(11.2) for the sides**: the end of the lift of the segment lies on a spoke -/
lemma side_near (_hU : Uniformization) {h : ℕ} {P : ℂ → ℂ} (hP : Univ (G.Wm (h * G.n))ᶜ P)
    {φ' ψ₀ ϑ s K : ℝ} (hs : 0 ≤ s) (hl : G.ψ (ex ϑ) = G.β 1 (ex ψ₀))
    (hφ : ex φ' = ex (2 ^ h * ψ₀))
    (hgood : ∀ u, G.IsEnd φ' (2 ^ (h * G.n) * ϑ) s u → G.Good K u) :
    ∃ b ∈ Sh (2 ^ h),
      Near P (K * √(Lp p)) (G.ψ (exp ((s / 2 ^ (h * G.n) : ℝ) + 2 * π * ϑ * I)))
        (G.β 1 b) :=
  by
  have hM : (2 : ℂ) ^ h ≠ 0 := pow_ne_zero _ two_ne_zero
  have hMr : (0 : ℝ) < 2 ^ h := by positivity
  have hN : (2 : ℂ) ^ (h * G.n) ≠ 0 := pow_ne_zero _ two_ne_zero
  set ϑ' := 2 ^ (h * G.n) * ϑ with hϑ'
  have hl' : G.ψ (ex ϑ') = G.β 1 (ex φ') :=
    by
    have h1 := G.ψ_iter (h * G.n) (z := ex ϑ) (norm_ex _).ge
    rw [hl, G.F_iter h 1 (norm_ex _).le, ex_pow, ex_pow] at h1
    push_cast at h1; rw [hφ, h1]
  set ζ := ex (ψ₀ - φ' / 2 ^ h) with hζ
  have hζ1 : ζ ^ 2 ^ h = 1 := by
    rw [hζ, ex_pow]
    obtain ⟨m, hm⟩ := ex_eq.1 hφ
    refine ex_eq_one.2 ⟨-m, ?_⟩
    push_cast; rw [mul_sub, mul_div_cancel₀ _ hMr.ne', hm]; ring
  obtain ⟨T, k1, k2, k3, k4, k5⟩ := G.spoke h hP hζ1
  obtain ⟨B, b1, b2, b3, b4⟩ := G.exists_B hl'
  have hdivH : ∀ y ∈ Hr, y / 2 ^ (h * G.n) ∈ Hr := fun y hy =>
    by
    rw [Hr, mem_ofPred_eq,
      show (y / 2 ^ (h * G.n) : ℂ) = ((1 / 2 ^ (h * G.n) : ℝ) : ℂ) * y by push_cast; ring,
      re_ofReal_mul]
    exact mul_nonneg (by positivity) hy
  have e0 : (2 * π * ϑ' * I : ℂ) / 2 ^ (h * G.n) = 2 * π * ϑ * I := by
    rw [hϑ']
    push_cast
    field_simp
  have hq : ∀ y ∈ Hr, (f G.c)^[h * G.n] (P (T (B y))) = G.ψ (exp y) := fun y hy => by
    rw [k3 _ (b2 y hy), b3 y hy]
      -- the lift of the ray
  have key :=
    lift_eq Hr_convex.isPreconnected (q := (f G.c)^[h * G.n]) (f := fun y => P (T (B y)))
      (g := fun y => G.ψ (exp (y / 2 ^ (h * G.n))))
      (hP.diff.continuousOn.comp (k2.comp b1 fun y hy => mem_ball1.2 (b2 y hy)) fun y hy =>
        mem_ball1.2 (k1 _ (b2 y hy)))
      (G.ψ_exp_cont.comp (by fun_prop) hdivH)
      (fun y hy => G.iter_inj_near _ hP (hP.maps (mem_ball1.2 (k1 _ (b2 y hy)))))
      (fun y hy => by
        rw [hq y hy, G.ψ_iter _ (one_le_exp (hdivH y hy)), ← pow_exp, mul_div_cancel₀ _ hN])
      (ray0_Hr ϑ')
      (by
        rw [b4, k5 _ (A_ray φ').1, e0]
        change _ = G.ψ (ex ϑ)
        rw [hl]; congr 1
        have e1 : exp (-(-(2 * π * φ' * I)) / 2 ^ h : ℂ) = ex (φ' / 2 ^ h) := by
          rw [ex]
          congr 1
          push_cast
          ring
        rw [e1, hζ, ← ex_add, sub_add_cancel])
  have hsH := ray_Hr hs ϑ'
  obtain ⟨-, t, ht, hdt⟩ := hgood _ ⟨B, b1, b2, b3, b4, rfl⟩
  refine
    ⟨ζ * exp (-(t : ℂ) / 2 ^ h), ?_, T (B (s + 2 * π * ϑ' * I)), T (G.A t), k1 _ (b2 _ hsH),
      k1 _ (G.A_lt (real_Hr ht.1)), ?_, k5 _ (real_Hr ht.1), ?_⟩
  · rw [Sh, mem_ofPred_eq, mul_pow, hζ1, one_mul, ← exp_natCast_mul]
    have e2 : ((2 ^ h : ℕ) : ℂ) * (-(t : ℂ) / 2 ^ h) = -(t : ℂ) := by push_cast; field_simp
    rw [e2]; exact Dyn.exp_S₀ ht.1 ht.2
  · rw [key _ hsH]; congr 2
    rw [add_div, e0]; push_cast; rfl
  · rw [k4 _ _ (b2 _ hsH) (G.A_lt (real_Hr ht.1))]; exact hdt

/--
**(11.2)**: `d_Y (z, Σ_h) ≤ C₁₉ √L` for `z ∈ Γ_l`, with `C₁₉` absolute, if `l - h ≥ 2 L²`.
-/
theorem gamma_near (hU : Uniformization) (hC : 1 ≤ C) :
    ∃ C₁₉ ps : ℝ,
      1 ≤ C₁₉ ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ g,
                            G.IsCap a b g →
                              ∀ h l : ℕ,
                                (h : ℝ) + 2 * Lp p ^ 2 ≤ l →
                                  ∀ gl H,
                                    G.IsPl a b g l gl H →
                                      ∀ P,
                                        Univ (G.Wm (h * G.n))ᶜ P →
                                          ∀ z ∈ frontier (G.Pl a b l),
                                            ∃ b' ∈ Sh (2 ^ h),
                                              Near P (C₁₉ * √(Lp p)) z (G.β 1 b') :=
  by
  obtain ⟨K₃, ps, hK₃, hps, h112⟩ := lemma_11_2a hU hC
  obtain ⟨ps', hps', hpL⟩ := exists_pstar 1
  refine
    ⟨K₃ + 4, max ps ps', by linarith, hps.trans (le_max_left _ _),
      fun p hp G hI hP a b hc hw g hg h l hhl gl H hPl P hPu z hz => ?_⟩
  have hx1 := hpL p ((le_max_right _ _).trans hp)
  have hle : h ≤ l :=
    by
    have : (h : ℝ) ≤ l := by nlinarith [sq_nonneg (Lp p)]
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hr : 2 * Lp p ^ 2 ≤ r := by push_cast at hhl; linarith
  have hn0 : (0 : ℝ) < G.n := by exact_mod_cast G.n_pos
  have epow : (2 : ℝ) ^ ((h + r) * G.n) = 2 ^ (r * G.n) * 2 ^ (h * G.n) := by
    rw [← pow_add]; congr 1; ring
  have epow' : (2 : ℝ) ^ (h + r) = 2 ^ r * 2 ^ h := by rw [← pow_add]; congr 1; ring
      -- the sides
  have sides :
    ∀ (σ : ℝ),
      (σ = a ∨ σ = b) →
        ∀ (j : ℕ) (ϑ : ℝ),
          G.ψ (ex ϑ) = G.β 1 (ex (j / 2 ^ (h + r))) →
            ex (2 ^ ((h + r) * G.n) * ϑ) = ex σ →
              ∀ s ∈ Icc (0 : ℝ) 1,
                ∃ b' ∈ Sh (2 ^ h),
                  Near P (K₃ * √(Lp p))
                    (G.ψ (exp ((s / 2 ^ ((h + r) * G.n) : ℝ) + 2 * π * ϑ * I)))
                    (G.β 1 b') :=
    by
    intro σ hσ j ϑ hl hϑ s hs
    have e1 : (2 : ℝ) ^ h * (j / 2 ^ (h + r)) = j / 2 ^ r := by rw [epow']; field_simp
    have hl' : G.ψ (ex (2 ^ (h * G.n) * ϑ)) = G.β 1 (ex (j / 2 ^ r)) :=
      by
      have h1 := G.ψ_iter (h * G.n) (z := ex ϑ) (norm_ex _).ge
      rw [hl, G.F_iter h 1 (norm_ex _).le, ex_pow, ex_pow] at h1
      push_cast at h1; rw [← h1, e1]
    obtain ⟨φ', -, hφ', -, hgood⟩ :=
      h112 p ((le_max_left _ _).trans hp) G hI hP a b hc hw σ hσ r (j / 2 ^ r) j
        (by push_cast; field_simp) (2 ^ (h * G.n) * ϑ) hl' (by rw [← mul_assoc, ← epow, hϑ])
    have h2 : s / 2 ^ (r * G.n) ≤ 2 ^ (-(2 * G.n * Lp p ^ 2)) :=
      by
      rw [Real.rpow_neg two_pos.le, div_eq_mul_inv]
      have h3 : (2 : ℝ) ^ (2 * G.n * Lp p ^ 2) ≤ 2 ^ (r * G.n) :=
        by
        rw [← Real.rpow_natCast 2 (r * G.n)];
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have h9 := mul_le_mul_of_nonneg_right hr hn0.le
        rw [Nat.cast_mul r G.n]; linarith
      calc
        s * (2 ^ (r * G.n))⁻¹ ≤ 1 * (2 ^ (2 * G.n * Lp p ^ 2))⁻¹ := by gcongr; exact hs.2
        _ = _ := one_mul _
    have h4 :=
      side_near hU hPu (s := s / 2 ^ (r * G.n)) (K := K₃) (by have := hs.1; positivity) hl
        (by rw [hφ', e1]) (fun u hu => hgood _ (by have := hs.1; positivity) h2 u hu)
    rwa [show s / 2 ^ (r * G.n) / 2 ^ (h * G.n) = s / 2 ^ ((h + r) * G.n) by
        rw [epow, div_div]] at
      h4
  obtain ⟨j, -, ϑ, hl, s, hs, h1⟩ := (hPl.boundary hU hc hg z).1 hz
  rcases h1 with ⟨h1 | h1, rfl⟩ | ⟨h1, rfl⟩
  · obtain ⟨b', hb', h2⟩ := sides a (Or.inl rfl) j ϑ hl h1 s hs
    exact ⟨b', hb', h2.mono (by gcongr; linarith)⟩
  · obtain ⟨b', hb', h2⟩ := sides b (Or.inr rfl) j ϑ hl h1 s hs
    exact ⟨b', hb', h2.mono (by gcongr; linarith)⟩
  · obtain ⟨b', hb', h2⟩ := sides a (Or.inl rfl) j ϑ hl h1 1 ⟨zero_le_one, le_rfl⟩
    have hw1 : b - a < 1 := by linarith [hc.lt']
    have hw0 : 0 < b - a := by linarith [hc.lt]
    have h3 :=
      G.cap_near hPu (s := 1 / 2 ^ ((h + r) * G.n)) (θ := ϑ) (θ' :=
        ϑ + s * ((b - a) / 2 ^ ((h + r) * G.n))) (by positivity)
        (by
          have h5 : 0 ≤ s * ((b - a) / 2 ^ ((h + r) * G.n)) := by have := hs.1; positivity
          rw [add_sub_cancel_left, abs_of_nonneg h5, mul_div_assoc']
          gcongr; nlinarith [hs.1, hs.2])
    refine ⟨b', hb', (h3.trans hPu h2).mono ?_⟩
    nlinarith

/--
**[Jas26b, Proposition 11.6].** There is an absolute constant `C'` such that for `p ≥ p⋆`, at
the center of a component `H` in a chain with
denominators at most `p`, and `l = ⌈4 L²⌉`, there is a piecewise smooth Jordan curve `J` in `Ω_l =
ℂ \ (PBar_l ∪ ⋃_{i ≠ 1} Δ_i)` with `P_l` inside
(winding number `± 1`) and all `Δ_i`, `i ≠ 1`, outside (winding number `0`), whose length in the
hyperbolic metric of `Ω_l` is at most `B^{C'}`,
`B = exp √L`. The constants `C'`, `p⋆` are chosen before the component, so `k`, `n`, `l` do not
enter. -/
theorem prop_11_6 (hU : Uniformization) (hJI : JordanIndex) (hO : OuterBoundary)
    (hC : 1 ≤ C) :
    ∃ C' ps : ℝ,
      1 ≤ C' ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ g,
                            G.IsCap a b g →
                              ∃ J : ℝ → ℂ,
                                PwSmooth J ∧
                                  J 0 = J 1 ∧
                                    InjOn J (Ico 0 1) ∧
                                      (∀ t ∈ Icc (0 : ℝ) 1,
                                          J t ∈
                                            (closure (G.Pl a b ⌈4 * Lp p ^ 2⌉₊) ∪
                                                ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                  G.Δ i)ᶜ) ∧
                                        (∀ z ∈ closure (G.Pl a b ⌈4 * Lp p ^ 2⌉₊),
                                            wind J z = 1 ∨ wind J z = -1) ∧
                                          (∀ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                              ∀ z ∈ G.Δ i, wind J z = 0) ∧
                                            len
                                                (closure (G.Pl a b ⌈4 * Lp p ^ 2⌉₊) ∪
                                                    ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                      G.Δ i)ᶜ
                                                J ≤
                                              ENNReal.ofReal (Bp p ^ C') :=
  by
  obtain ⟨C₁₉, ps, hC₁₉, hps, hnear⟩ := gamma_near hU hC
  obtain ⟨C₁₈, C', hC₁₈, hC', hloop⟩ := loop_quant hU hJI hO hC hC₁₉
  obtain ⟨ps', hps', hpL⟩ := exists_pstar (C₁₈ + 1)
  refine
    ⟨C', max ps ps', hC', hps.trans (le_max_left _ _), fun p hp G hI hP a b hc hw g hg =>
      ?_⟩
  have hp1 : 1 ≤ p := (hps.trans (le_max_left _ _)).trans hp
  have hx := hpL p ((le_max_right _ _).trans hp)
  obtain ⟨gl, H, hPl⟩ := exists_Pl hU hP hc hw hg ⌈4 * Lp p ^ 2⌉₊
  obtain ⟨P, hPu⟩ := G.exists_Y hU (⌈C₁₈ * √(Lp p)⌉₊ * G.n)
  have hL0 : 0 ≤ Lp p := Real.log_nonneg (by linarith)
  have hxL : √(Lp p) ^ 2 = Lp p := Real.sq_sqrt hL0
  have hhl : (⌈C₁₈ * √(Lp p)⌉₊ : ℝ) + 2 * Lp p ^ 2 ≤ ⌈4 * Lp p ^ 2⌉₊ :=
    by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C₁₈ * √(Lp p) by positivity)).le
    have h2 := Nat.le_ceil (4 * Lp p ^ 2)
    set x := √(Lp p)
    have h0 : 2 ≤ x := by linarith
    have h4 : (C₁₈ + 1) * x ≤ x * x := by gcongr
    have h5 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 2 ≤ Lp p ^ 2 := by rw [← hxL]; nlinarith
    linarith
  exact
    hloop p G.toDyn hp1 G.k_le P hPu _ hPl.opn hPl.bdd hPl.conn
      (hnear p ((le_max_left _ _).trans hp) G hI hP a b hc hw g hg _ _ hhl gl H hPl P hPu)

end Rays
end MLC.ArmLoop

end PartU
