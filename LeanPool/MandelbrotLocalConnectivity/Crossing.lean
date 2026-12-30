/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Homotopy.Lifting
public import LeanPool.MandelbrotLocalConnectivity.Frontier
public import LeanPool.MandelbrotLocalConnectivity.Record
public import LeanPool.MandelbrotLocalConnectivity.Shrink
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Section 22 of [Jas26b]: the crossing, and the deduction of Theorem 1.3

* `crossing`: a connected set that meets both vertical sides of a rectangle and a path between the
  horizontal
  sides meet. Proved (by lifting the difference through `exp`), so no plane topology is assumed.
* `Inputs`: the statements of earlier sections that Section 22.1 uses at one record, each marked
  NEW or
  ACCEPTED. Parameter rays, equipotentials, depths and the wake are concrete, built from the
  exterior map `Φ`
  of `M` (`ExtMap`, ACCEPTED).
* `Inputs.piece_a` ... `Inputs.piece_e`, `Inputs.barrier`: the path (a)-(e) across the rectangle.
* `Inputs.prop_22_1`: Proposition 22.1. `secondStep_of_inputs`: the diameter bound of Theorem 1.3.

`RecordInputs` is CONDITIONAL mathematics: it is not proved here, and no concrete instance is
given (one would be
a proof of Sections 2 and 14-21 for some nest). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real unitInterval

namespace MLC.Crossing

/-! ## Plane topology: two crossings of a rectangle meet -/

/-- A continuous real function with `cos ≥ 0` that starts in `[-π/2, π/2]` stays there. -/
lemma stay {g : I → ℝ} (hg : Continuous g) (hc : ∀ t, 0 ≤ Real.cos (g t)) {t₀ : I}
    (h0 : |g t₀| ≤ π / 2) (t : I) : |g t| ≤ π / 2 :=
  by
  have hpi := Real.pi_pos
  have hr : (range g).OrdConnected := (isPreconnected_range hg).ordConnected
  rw [abs_le] at h0 ⊢
  constructor
  · by_contra h
    push Not at h
    have hm : max (g t) (-π) ∈ range g :=
      hr.out (mem_range_self t) (mem_range_self t₀)
        ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    obtain ⟨u, hu⟩ := hm
    have h1 := hc u
    rw [hu, ← Real.cos_add_two_pi] at h1
    have h2 : -π ≤ max (g t) (-π) := le_max_right _ _
    have h3 : max (g t) (-π) < -(π / 2) := max_lt h (by linarith)
    exact
      absurd h1 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)))
  · by_contra h
    push Not at h
    have hm : min (g t) π ∈ range g :=
      hr.out (mem_range_self t₀) (mem_range_self t)
        ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
    obtain ⟨u, hu⟩ := hm
    have h1 := hc u
    rw [hu] at h1
    have h2 : min (g t) π ≤ π := min_le_right _ _
    have h3 : π / 2 < min (g t) π := lt_min h (by linarith)
    exact absurd h1 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h3 (by linarith)))

/-- Two paths, one from left to right and one from below to above, meet. The proof lifts the
difference
through `exp` and follows its argument around the boundary of the square. -/
theorem paths_meet {γ δ : I → ℂ} (hγ : Continuous γ) (hδ : Continuous δ)
    (h1 : ∀ t, (γ 0).re ≤ (δ t).re) (h2 : ∀ t, (δ t).re ≤ (γ 1).re)
    (h3 : ∀ s, (δ 0).im ≤ (γ s).im) (h4 : ∀ s, (γ s).im ≤ (δ 1).im) : ∃ s t, γ s = δ t := by
  by_contra hne
  push Not at hne
  have hpi := Real.pi_pos
  let F : C(I × I, ℂ) := ⟨fun x => γ x.1 - δ x.2, by fun_prop⟩
  have hF : ∀ x, F x ≠ 0 := fun x => sub_ne_zero.2 (hne _ _)
  obtain ⟨L, hL⟩ : ∃ L : C(I × I, ℂ), ∀ x, exp (L x) = F x := by
    let r : C(ℝ × ℝ, I × I) := ⟨fun x => (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2),
      by fun_prop⟩
    obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (F.comp r)
      (a₀ := (0, 0)) (e₀ := log (F (r (0, 0)))) (exp_log (hF _)) (fun x => hF (r x))
    refine ⟨L.comp ⟨fun x : I × I => ((x.1 : ℝ), (x.2 : ℝ)), by fun_prop⟩, fun x => ?_⟩
    have := congrFun hL ((x.1 : ℝ), (x.2 : ℝ))
    simpa [r] using this
  -- the argument, normalized at the corner `(0,0)`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, -π < (L (0, 0)).im - k * (2 * π) ∧ (L (0, 0)).im - k * (2 * π) ≤ π := by
    have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) (L (0, 0)).im
    refine ⟨toIocDiv Real.two_pi_pos (-π) (L (0, 0)).im, ?_⟩
    rw [toIocMod, zsmul_eq_mul] at h
    exact ⟨h.1, h.2.trans (by linarith)⟩
  let B : I × I → ℝ := fun x => (L x).im - k * (2 * π)
  have hB : Continuous B := by fun_prop
  have hre : ∀ x, (F x).re = Real.exp (L x).re * Real.cos (B x) := fun x => by
    rw [← hL, exp_re, Real.cos_sub_int_mul_two_pi]
  have him : ∀ x, (F x).im = Real.exp (L x).re * Real.sin (B x) := fun x => by
    rw [← hL, exp_im, Real.sin_sub_int_mul_two_pi]
  have c1 : ∀ t, Real.cos (B (0, t)) ≤ 0 := fun t => by
    have : (F (0, t)).re ≤ 0 := by simpa [F] using h1 t
    rw [hre] at this; exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  have c2 : ∀ t, 0 ≤ Real.cos (B (1, t)) := fun t => by
    have : 0 ≤ (F (1, t)).re := by simpa [F] using h2 t
    rw [hre] at this; exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  have c3 : ∀ s, 0 ≤ Real.sin (B (s, 0)) := fun s => by
    have : 0 ≤ (F (s, 0)).im := by simpa [F] using h3 s
    rw [him] at this; exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  have c4 : ∀ s, Real.sin (B (s, 1)) ≤ 0 := fun s => by
    have : (F (s, 1)).im ≤ 0 := by simpa [F] using h4 s
    rw [him] at this; exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  -- corner (0,0): argument in [π/2, π]
  have a0 : 0 ≤ B (0, 0) := by
    by_contra h; push Not at h
    exact absurd (c3 0) (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt h hk.1))
  have a1 : π / 2 ≤ B (0, 0) := by
    by_contra h; push Not at h
    exact absurd (c1 0) (not_le.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩))
  have a2 : B (0, 0) ≤ π := hk.2
  -- lower side
  have b1 := stay (g := fun s => B (s, 0) - π / 2) (by fun_prop)
    (fun s => by rw [Real.cos_sub_pi_div_two]; exact c3 s) (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at b1
  have b2 : B (1, 0) ≤ π / 2 := by
    by_contra h; push Not at h
    exact absurd (c2 0) (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)))
  -- right side
  have d1 := stay (g := fun t => B (1, t)) (by fun_prop) c2 (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at d1
  have d2 : B (1, 1) ≤ 0 := by
    by_contra h; push Not at h
    exact absurd (c4 1) (not_le.2 (Real.sin_pos_of_pos_of_lt_pi h (by linarith)))
  -- upper side
  have e1 := stay (g := fun s => B (s, 1) + π / 2) (by fun_prop)
    (fun s => by rw [Real.cos_add_pi_div_two]; linarith [c4 s]) (t₀ := 1)
    (by rw [abs_le]; constructor <;> linarith) 0
  rw [abs_le] at e1
  -- left side
  have f1 := stay (g := fun t => B (0, t) - π) (by fun_prop)
    (fun t => by rw [Real.cos_sub_pi]; linarith [c1 t]) (t₀ := 0)
    (by rw [abs_le]; constructor <;> linarith) 1
  rw [abs_le] at f1
  linarith [f1.1, e1.2]

/-- The nearest-point retraction to a rectangle. -/
noncomputable def clamp (a b c d : ℝ) (z : ℂ) : ℂ := ⟨max a (min b z.re), max c (min d z.im)⟩

lemma continuous_clamp (a b c d : ℝ) : Continuous (clamp a b c d) :=
  by
  have :
    clamp a b c d = fun z : ℂ =>
      ((max a (min b z.re) : ℝ) : ℂ) + (max c (min d z.im) : ℝ) * Complex.I :=
    by ext z; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

lemma clamp_of_mem {a b c d : ℝ} {z : ℂ} (h : z ∈ Icc a b ×ℂ Icc c d) : clamp a b c d z = z := by
  obtain ⟨h1, h2⟩ := h
  simp only [mem_preimage, mem_Icc] at h1 h2
  apply Complex.ext <;> simp [clamp, h1.1, h1.2, h2.1, h2.2]

lemma clamp_mem {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (z : ℂ) :
    clamp a b c d z ∈ Icc a b ×ℂ Icc c d :=
  ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩

/-- **The crossing lemma.** In a closed rectangle, a connected set `K` that meets both vertical
sides and a
path that joins the horizontal sides inside the rectangle intersect. (The paper deduces this from
the Jordan
curve theorem, for compact `K` that does not meet the horizontal sides; neither is needed.) -/
theorem crossing {a b c d : ℝ} {K : Set ℂ} (hK : IsPreconnected K)
    (hKR : K ⊆ Icc a b ×ℂ Icc c d) (hl : ∃ z ∈ K, z.re = a) (hr : ∃ z ∈ K, z.re = b)
    {S : Set ℂ} (hS : S ⊆ Icc a b ×ℂ Icc c d) {x y : ℂ} (hx : x.im = c) (hy : y.im = d)
    (hxy : JoinedIn S x y) : (K ∩ S).Nonempty := by
  obtain ⟨δ, hδ⟩ := hxy
  by_contra hKS
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hKS
  obtain ⟨z₀, hz₀, hz₀a⟩ := hl
  obtain ⟨z₁, hz₁, hz₁b⟩ := hr
  have hab : a ≤ b := by have := (hKR hz₀).1; simp only [mem_preimage, mem_Icc] at this; linarith
  have hcd : c ≤ d := by have := (hKR hz₀).2; simp only [mem_preimage, mem_Icc] at this; linarith
  -- a neighbourhood of `K` whose retraction to the rectangle misses the path
  let V : Set ℂ := (clamp a b c d) ⁻¹' (range δ)ᶜ
  have hV : IsOpen V := (isCompact_range δ.continuous).isClosed.isOpen_compl.preimage
    (continuous_clamp a b c d)
  have hKV : K ⊆ V := fun z hz => by
    change clamp a b c d z ∉ range δ
    rw [clamp_of_mem (hKR hz)]
    rintro ⟨t, rfl⟩
    exact Set.disjoint_left.1 hKS hz (hδ t)
  have hC : IsOpen (connectedComponentIn V z₀) := hV.connectedComponentIn
  have hCc : IsConnected (connectedComponentIn V z₀) :=
    isConnected_connectedComponentIn_iff.2 (hKV hz₀)
  have hsub := hK.subset_connectedComponentIn hz₀ hKV
  obtain ⟨γ, hγ⟩ := (hC.isConnected_iff_isPathConnected.1 hCc).joinedIn z₀ (hsub hz₀) z₁ (hsub hz₁)
  have hδR := fun t => hS (hδ t)
  have hγR := fun t => clamp_mem hab hcd (γ t)
  simp only [Complex.mem_reProdIm, mem_Icc] at hδR hγR
  obtain ⟨s, t, hst⟩ := paths_meet (γ := fun s => clamp a b c d (γ s)) (δ := δ)
    ((continuous_clamp a b c d).comp γ.continuous) δ.continuous
    (fun t => by simp only [γ.source]; rw [clamp_of_mem (hKR hz₀), hz₀a]; exact (hδR t).1.1)
    (fun t => by simp only [γ.target]; rw [clamp_of_mem (hKR hz₁), hz₁b]; exact (hδR t).1.2)
    (fun s => by rw [δ.source, hx]; exact (hγR s).2.1)
    (fun s => by rw [δ.target, hy]; exact (hγR s).2.2)
  exact connectedComponentIn_subset _ _ (hγ s) ⟨t, hst.symm⟩

/-! ## Boundary bumping (Lemma 2.5) -/

lemma isCompact_component {F : Set ℂ} (hF : IsCompact F) {a : ℂ} (ha : a ∈ F) :
    IsCompact (connectedComponentIn F a) := by
  refine hF.of_isClosed_subset (closure_subset_iff_isClosed.1 ?_) (connectedComponentIn_subset _ _)
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn ha))
    (closure_minimal (connectedComponentIn_subset _ _) hF.isClosed)

/-- [Jas26b, Lemma 2.5], deduced from `Record.lt_of_component`. -/
theorem bump {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) {u : ℂ → ℝ} (hu : ContinuousOn
    u K)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) {ρ : ℝ} (hau : u a ≤ ρ) (hbu : ρ ≤ u b) :
    ∃ K' ⊆ K, IsCompact K' ∧ IsPreconnected K' ∧ a ∈ K' ∧ (∀ c ∈ K', u c ≤ ρ) ∧ ∃ c ∈ K', u c =
        ρ := by
  have haF : a ∈ {c ∈ K | u c ≤ ρ} := ⟨ha, hau⟩
  have hF : IsCompact {c ∈ K | u c ≤ ρ} :=
    hK.of_isClosed_subset (hu.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
        fun c hc => hc.1
  refine ⟨connectedComponentIn {c ∈ K | u c ≤ ρ} a,
    fun c hc => (connectedComponentIn_subset _ _ hc).1, isCompact_component hF haF,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn haF,
    fun c hc => (connectedComponentIn_subset _ _ hc).2, ?_⟩
  by_contra h
  push Not at h
  exact absurd hbu (not_le.2 ((Record.lt_of_component hK hc hu ha hau h).1 b hb))

/-! ## The coordinate `T`, parameter rays, the wake -/

/-- The parameter with coordinate `T`: `c = ψ_H(e^{2πi/T})` (Section 2.3). -/
noncomputable def coord (ψ : ℂ → ℂ) (T : ℂ) : ℂ := ψ (exp (2 * π * Complex.I / T))

/-- The point of the parameter ray of angle `x` at which `G_M = G`. -/
noncomputable def rayG (Φ : ℂ → ℂ) (x G : ℝ) : ℂ := Φ (exp (G + 2 * π * Complex.I * x))

/--
The point of depth `n d` on the parameter ray of angle `x`: `G_c(0) = 2^{-nd}`, `G_M(c) = 2^{1-nd}`.
-/
noncomputable def rayPt (Φ : ℂ → ℂ) (n : ℕ) (x d : ℝ) : ℂ :=
  rayG Φ x ((2 : ℝ) ^ (1 - n * d))

/-- `g` is the value `G_c(0)` of the Green function of `f_c` at the critical point. -/
def IsGreen (c : ℂ) (g : ℝ) : Prop :=
  Tendsto (fun m : ℕ => Real.log (max 1 ‖(f c)^[m] 0‖) / 2 ^ m) atTop (𝓝 g)

/-- `Φ` is the inverse of the Böttcher coordinate of the parameter plane, from `|w| > 1` onto the
complement of `M`. PROVED where used (`Btt.extMap`; Douady-Hubbard). -/
structure ExtMap (Φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ {w | 1 < ‖w‖}
  inj : InjOn Φ {w | 1 < ‖w‖}
  image : Φ '' {w | 1 < ‖w‖} = Mᶜ
  /-- `Φ(w) → ∞` as `w → ∞` -/
  infty : Tendsto Φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  /-- `G_c(0) = G_M(c)/2` -/
  green : ∀ w, 1 < ‖w‖ → IsGreen (Φ w) (Real.log ‖w‖ / 2)

/-- The two parameter rays of angles `ϑ₀`, `ϑ₁` with the point `r` at which they land. -/
noncomputable def cut (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (r : ℂ) : Set ℂ :=
  (rayG Φ ϑ₀ '' Ioi 0 ∪ rayG Φ ϑ₁ '' Ioi 0) ∪ { r }

/--
The wake of the component with center `a`: the component of `a` in the complement of the two rays
that
land at the root `r`, and of `r`. -/
noncomputable def wake (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (r a : ℂ) : Set ℂ :=
  connectedComponentIn (cut Φ ϑ₀ ϑ₁ r)ᶜ a

lemma norm_exp_ray (x G : ℝ) : ‖exp (G + 2 * π * Complex.I * x)‖ = Real.exp G := by
  rw [Complex.norm_exp]; congr 1; simp

section rays
variable {Φ : ℂ → ℂ} (hΦ : ExtMap Φ)
include hΦ

lemma rayG_notMem (x : ℝ) {G : ℝ} (hG : 0 < G) : rayG Φ x G ∉ M := by
  have h : rayG Φ x G ∈ Φ '' {w | 1 < ‖w‖} :=
    mem_image_of_mem _ (by rw [mem_ofPred_eq, norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG)
  rwa [hΦ.image] at h

lemma continuousOn_rayG (x : ℝ) : ContinuousOn (rayG Φ x) (Ioi 0) := by
  refine hΦ.diff.continuousOn.comp (by fun_prop) fun G hG => ?_
  rw [mem_ofPred_eq, norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG

lemma continuousOn_rayG_angle {G : ℝ} (hG : 0 < G) (s : Set ℝ) :
    ContinuousOn (fun x => rayG Φ x G) s :=
  by
  refine hΦ.diff.continuousOn.comp (by fun_prop) fun x _ => ?_
  rw [mem_ofPred_eq, norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG

lemma isGreen_rayG (x : ℝ) {G : ℝ} (hG : 0 < G) : IsGreen (rayG Φ x G) (G / 2) := by
  have := hΦ.green (exp (G + 2 * π * Complex.I * x))
    (by rw [norm_exp_ray]; exact Real.one_lt_exp_iff.2 hG)
  rwa [norm_exp_ray, Real.log_exp] at this

omit hΦ in
/-- A landing ray, extended by its landing point at `G = 0`, is continuous. -/
lemma continuousOn_landing {x : ℝ} {r : ℂ} (hc : ContinuousOn (rayG Φ x) (Ioi 0))
    (hl : Tendsto (rayG Φ x) (𝓝[>] 0) (𝓝 r)) :
    ContinuousOn (fun G => if 0 < G then rayG Φ x G else r) (Ici 0) := by
  intro G hG
  rcases eq_or_lt_of_le (mem_Ici.1 hG) with rfl | hG'
  · have h1 : Tendsto (fun G => if 0 < G then rayG Φ x G else r) (𝓝[>] 0) (𝓝 r) :=
      hl.congr' (by filter_upwards [self_mem_nhdsWithin] with G hG; rw [ite_eq_left (mem_Ioi.1 hG)])
    have h2 : ContinuousWithinAt (fun G => if 0 < G then rayG Φ x G else r) (Ioi 0) (0 : ℝ) := by
      simpa [ContinuousWithinAt] using h1
    rw [← insert_Ioi]; exact continuousWithinAt_insert_self.2 h2
  · have h1 : ContinuousAt (rayG Φ x) G := hc.continuousAt (Ioi_mem_nhds hG')
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hG'] with y hy; rw [ite_eq_left (mem_Ioi.1 hy)]

lemma isClosed_ray {x : ℝ} {r : ℂ} (hl : Tendsto (rayG Φ x) (𝓝[>] 0) (𝓝 r)) :
    IsClosed (rayG Φ x '' Ioi 0 ∪ {r}) := by
  let h : ℝ → ℂ := fun G => if 0 < |G| then rayG Φ x |G| else r
  have hc : Continuous h := (continuousOn_landing (continuousOn_rayG hΦ x) hl).comp_continuous
    continuous_abs fun G => abs_nonneg G
  have ht : Tendsto h (cocompact ℝ) (cocompact ℂ) := by
    have h1 : Tendsto (fun G : ℝ => |G|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (rayG Φ x) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine hΦ.infty.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_exp_ray]; exact Real.tendsto_exp_atTop
    refine (h2.comp h1).congr' ?_
    filter_upwards [h1.eventually (eventually_gt_atTop 0)] with G hG
    simp only [h, ite_eq_left hG, Function.comp]
  have hp : IsProperMap h := isProperMap_iff_tendsto_cocompact.2 ⟨hc, ht⟩
  have e : range h = rayG Φ x '' Ioi 0 ∪ {r} := by
    ext z; constructor
    · rintro ⟨G, rfl⟩
      by_cases hG : 0 < |G|
      · left; exact ⟨|G|, hG, by simp only [h, ite_eq_left hG]⟩
      · right; simp only [h, ite_eq_right hG, mem_singleton_iff]
    · rintro (⟨G, hG, rfl⟩ | hz)
      · exact ⟨G, by simp only [h, abs_of_pos (mem_Ioi.1 hG), ite_eq_left (mem_Ioi.1 hG)]⟩
      · exact ⟨0, by simpa [h] using hz.symm⟩
  rw [← e]; exact hp.isClosedMap.isClosed_range

lemma isClosed_cut {ϑ₀ ϑ₁ : ℝ} {r : ℂ} (h0 : Tendsto (rayG Φ ϑ₀) (𝓝[>] 0) (𝓝 r))
    (h1 : Tendsto (rayG Φ ϑ₁) (𝓝[>] 0) (𝓝 r)) : IsClosed (cut Φ ϑ₀ ϑ₁ r) := by
  have : cut Φ ϑ₀ ϑ₁ r = (rayG Φ ϑ₀ '' Ioi 0 ∪ {r}) ∪ (rayG Φ ϑ₁ '' Ioi 0 ∪ {r}) := by
    ext z; simp only [cut, mem_union]; tauto
  rw [this]; exact (isClosed_ray hΦ h0).union (isClosed_ray hΦ h1)

end rays

/-- Lifting an arc through an injective continuous map on a compact set. -/
lemma lift_arc {R S : Set ℂ} (hR : IsCompact R) (hSR : S ⊆ R) {g : ℂ → ℂ} (hg : ContinuousOn g R)
    (hi : InjOn g R) {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (h : ∀ r ∈ Icc a b, ∃ T ∈ S, g T = c r) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hxa : g x = c a)
    (hyb : g y = c b) : JoinedIn S x y := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have he : IsClosedEmbedding (R.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding (injOn_iff_injective.1 hi)
  choose! τ hτS hτ using h
  have hτc : ContinuousOn τ (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let τ' : Icc a b → R := fun r => ⟨τ r, hSR (hτS r r.property)⟩
    have h1 : Continuous τ' := by
      rw [he.isInducing.continuous_iff]
      have : R.domRestrict g ∘ τ' = (Icc a b).domRestrict c := by ext r; exact hτ r r.property
      rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hc
    exact continuous_subtypeVal.comp h1
  have hj := (((convex_Icc a b).isPathConnected ⟨a, left_mem_Icc.2 hab⟩).joinedIn a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab)).map hτc
  have ea : τ a = x := hi (hSR (hτS a (left_mem_Icc.2 hab))) (hSR hx)
    ((hτ a (left_mem_Icc.2 hab)).trans hxa.symm)
  have eb : τ b = y := hi (hSR (hτS b (right_mem_Icc.2 hab))) (hSR hy)
    ((hτ b (right_mem_Icc.2 hab)).trans hyb.symm)
  rw [ea, eb] at hj
  exact hj.mono (image_subset_iff.2 fun r hr => hτS r hr)

/-! ## The inputs of Section 22.1 -/

/--
The absolute constants of Lemma 2.3: in its proof `R_T ≥ 2 C₀` and `4π/R_T < r₁ ≤ 1`. The constant
`C` serves
in all the other statements (each of them stays true when its constant grows). -/
structure Consts (C C₀ RT r₁ : ℝ) : Prop where
  one_le : 1 ≤ C
  C₀_pos : 0 < C₀
  RT_ge : 2 * C₀ ≤ RT
  r₁_gt : 4 * π / RT < r₁
  r₁_le : r₁ ≤ 1

/-- What Section 22.1 uses about one large record with `0 < t`. `H` is the component of period `n`
with parent
`Hm`, root `rH`, center `a` and conformal radius `s`; `N` is the copy attached at the internal
angle `t`, with
root `cRoot`; `ψ` is the multiplier chart of `H`, extended; `μ` is the multiplier of the cycle of
`H` on `N`; `Φ` is
the exterior map of `M`; `ϑ₀ < ϑ₁` are the angles of the rays at `rH`, and `γ` is the smaller of
the two angles
at the root of the sibling `S`, attached to `H` at the internal angle `1/q`. `U = 1 + log²(2p)`.
"`c` has the coordinate `T`" means `R_T < |T|` and `c = coord ψ T`. -/
structure Inputs (H Hm N : Set ℂ) (rH a cRoot : ℂ) (s : ℝ) (ψ μ Φ : ℂ → ℂ) (t ϑ₀ ϑ₁ γ : ℝ) (n q : ℕ)
    (C C₀ RT r₁ U : ℝ) (J₀ : ℕ) : Prop where
  /-- NEW [Jas26b, Thm 2.1 and Lemma 2.2(a)]: the chart near `1` -/
  chart_diff : ∀ w ∈ ball (1 : ℂ) r₁, DifferentiableAt ℂ ψ w ∧ ‖deriv ψ w‖ ≤ C * s
  /-- NEW [Jas26b, Thm 2.1] -/
  chart_inj : InjOn ψ (ball 1 r₁)
  /-- ACCEPTED (Douady-Hubbard): the multiplier parametrizes `H` -/
  chart_disk : ψ '' ball 0 1 = H
  /-- ACCEPTED: the root has multiplier `1` -/
  chart_one : ψ 1 = rH
  /-- ACCEPTED (definition of the internal angle): `N` is attached at `ψ_H(e(t))` -/
  chart_attach : ψ (exp (2 * π * Complex.I * t)) = cRoot
  /-- NEW [Jas26b, Lemma 2.3(b)], second half: `Im T > C₀` lies in the parent, outside the closed
  wake -/
  parent_side : ∀ T : ℂ, RT < ‖T‖ → C₀ < T.im → coord ψ T ∈ Hm ∧ coord ψ T ∉ closure (wake Φ ϑ₀ ϑ₁
      rH a)
  /-- [Jas26b, Lemma 2.6]; ACCEPTED content (its proof is by citation of Milnor and Haïssinsky) -/
  copy_closure : N ∩ closure H = {cRoot}
  /-- [Jas26b, Lemma 2.6], last assertion; ACCEPTED content -/
  copy_parent : N ∩ Hm = ∅
  /-- [Jas26b, Prop 3.1(b)] (Milnor): the multiplier is defined along `N`, and is `e(t)` at the
  root -/
  mult_cont : ContinuousOn μ N
  mult_root : μ cRoot = exp (2 * π * Complex.I * t)
  /-- NEW [Jas26b, Lemma 2.7(a)] with `ζ = 1` and `r₀ = min(r₁, 2π/R_T)/4` -/
  mult_chart : ∀ r, ‖exp (2 * π * Complex.I * t) - 1‖ < r → r ≤ min r₁ (2 * π / RT) / 4 →
    ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - 1‖ ≤ r} cRoot, c = ψ (μ c)
  /-- ACCEPTED (Milnor 2000, Thm 1.2): the rays of angles `ϑ₀`, `ϑ₁` land at the root of `H` -/
  land₀ : Tendsto (rayG Φ ϑ₀) (𝓝[>] 0) (𝓝 rH)
  land₁ : Tendsto (rayG Φ ϑ₁) (𝓝[>] 0) (𝓝 rH)
  /-- [Jas26b, Prop 14.1(b)] (Douady's tuning of angles): the ray of angle `γ` lands at the root
  of `S` -/
  landγ : Tendsto (rayG Φ γ) (𝓝[>] 0) (𝓝 (ψ (exp (2 * π * Complex.I / q))))
  angle_lt : ϑ₀ < γ
  /-- NEW [Jas26b, Lemma 16.4] with `ε = π/2`, the bound on the Green function -/
  green_le : ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 3 * π / 2 → ∀ g, IsGreen (ψ (exp v)) g →
    g ≤ C * (2 : ℝ) ^ (-(J * n : ℝ))
  /-- NEW [Jas26b, Prop 17.13], the ray of angle `ϑ₀` -/
  ray₀ : ∀ d : ℝ, C * U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord ψ T = rayPt Φ n ϑ₀ d ∧ ‖T - d‖ ≤ C * U
  /-- NEW [Jas26b, Prop 17.13], the ray of angle `ϑ₁`: `T = -d(1+o(1))`, used with `o(1) ≤ 1/2` -/
  ray₁ : ∀ d : ℝ, C * U ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord ψ T = rayPt Φ n ϑ₁ d ∧ ‖T + d‖ ≤ d / 2
  /-- NEW [Jas26b, Lemma 17.14], the connector -/
  connector : ∃ T₀ : ℂ, RT < ‖T₀‖ ∧ coord ψ T₀ = rayPt Φ n ϑ₀ (q - 4) ∧ ‖T₀ - q‖ ≤ C * U ∧
    ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧ coord ψ T = rayPt Φ n x (q - 4) ∧
      ‖T - T₀‖ ≤ C * (2 : ℝ) ^ (-(3 * n : ℝ))
  /-- NEW [Jas26b, Prop 21.5], the ray of the sibling -/
  sibling : ∀ d : ℝ, (q : ℝ) - 4 ≤ d → ∃ T : ℂ, RT < ‖T‖ ∧ coord ψ T = rayPt Φ n γ d ∧
    ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ)

/-- General facts, proved for the tuning data below. -/
structure Basic (H Hm N : Set ℂ) (rH a cRoot : ℂ) (n : ℕ) : Prop where
  H_sub : H ⊆ M
  Hm_sub : Hm ⊆ M
  N_sub : N ⊆ M
  N_comp : IsCompact N
  N_conn : IsPreconnected N
  a_mem : a ∈ H
  c_mem : cRoot ∈ N
  root_mem : rH ∈ M
  root_H : rH ∉ H
  root_N : rH ∉ N
  n_pos : 1 ≤ n

/-- "For large `p`": the inequalities between `q` and the constants that the proof uses. -/
structure Large (t : ℝ) (q : ℕ) (C RT r₁ U : ℝ) (J₀ : ℕ) : Prop where
  q_ge : (100 : ℝ) ≤ q
  U_ge : 1 ≤ U
  CU_le : C * U ≤ q / 100
  logC_le : Real.logb 2 C ≤ q / 100
  pow_le : (q : ℝ) ^ (1 / 4 : ℝ) ≤ q / 4
  RT_le : 100 * RT ≤ q
  r_le : 20 * π / q ≤ min r₁ (2 * π / RT) / 4
  J_le : J₀ ≤ q / 2
  t_pos : 0 < t
  t_le : t ≤ 1 / (q : ℝ) ^ 2

section core
variable {H Hm N : Set ℂ} {rH a cRoot : ℂ} {s : ℝ} {ψ μ Φ : ℂ → ℂ} {t ϑ₀ ϑ₁ γ : ℝ} {n q : ℕ}
  {C C₀ RT r₁ U : ℝ} {J₀ : ℕ}

namespace Consts
variable (K : Consts C C₀ RT r₁)
include K

lemma RT_pos : 0 < RT := by linarith [K.C₀_pos, K.RT_ge]

lemma r₁_pos : 0 < r₁ := lt_trans (by have := K.RT_pos; positivity) K.r₁_gt

lemma norm_v {T : ℂ} (hT : RT < ‖T‖) : ‖2 * π * Complex.I / T‖ < r₁ / 2 := by
  have h0 := K.RT_pos
  have e : ‖2 * π * Complex.I / T‖ = 2 * π / ‖T‖ := by simp [abs_of_pos Real.pi_pos]
  rw [e]
  calc 2 * π / ‖T‖ ≤ 2 * π / RT := by gcongr
    _ = 4 * π / RT / 2 := by ring
    _ < r₁ / 2 := by linarith [K.r₁_gt]

lemma exp_mem {T : ℂ} (hT : RT < ‖T‖) : exp (2 * π * Complex.I / T) ∈ ball (1 : ℂ) r₁ := by
  have h1 := K.norm_v hT
  rw [mem_ball_iff_norm]
  have := Complex.norm_exp_sub_one_le (x := 2 * π * Complex.I / T) (by linarith [K.r₁_le])
  linarith

lemma exp_inj {T T' : ℂ} (hT : RT < ‖T‖) (hT' : RT < ‖T'‖)
    (h : exp (2 * π * Complex.I / T) = exp (2 * π * Complex.I / T')) : T = T' :=
  by
  have h1 := K.norm_v hT
  have h2 := K.norm_v hT'
  have b1 := (abs_le.1 (Complex.abs_im_le_norm (2 * π * Complex.I / T)))
  have b2 := (abs_le.1 (Complex.abs_im_le_norm (2 * π * Complex.I / T')))
  have hp := Real.pi_gt_three
  have hr := K.r₁_le
  have :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith)
      (by linarith) h
  have n0 : T ≠ 0 := norm_pos_iff.1 (K.RT_pos.trans hT)
  have n1 : T' ≠ 0 := norm_pos_iff.1 (K.RT_pos.trans hT')
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [div_eq_div_iff n0 n1] at this
  exact (mul_left_cancel₀ hpi this).symm

end Consts

/-- `Re (2πi/T) = 2π Im T/|T|²`, formula (2.3). -/
lemma re_v (T : ℂ) : (2 * π * Complex.I / T).re = 2 * π * T.im / ‖T‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]; simp

namespace Inputs
variable (S : Inputs H Hm N rH a cRoot s ψ μ Φ t ϑ₀ ϑ₁ γ n q C C₀ RT r₁ U J₀) (K : Consts C C₀ RT
    r₁)
include S K

/-- [Jas26b, Lemma 2.3(a)], first half. -/
lemma coord_inj : InjOn (coord ψ) {T | RT < ‖T‖} := fun _ hT _ hT' h =>
  K.exp_inj hT hT' (S.chart_inj (K.exp_mem hT) (K.exp_mem hT') h)

lemma coord_cont : ContinuousOn (coord ψ) {T | RT < ‖T‖} :=
  by
  intro T hT
  have n0 : T ≠ 0 := norm_pos_iff.1 (K.RT_pos.trans hT)
  have h1 : ContinuousAt (fun T : ℂ => exp (2 * π * Complex.I / T)) T := by
    fun_prop (disch := exact n0)
  exact
    (ContinuousAt.comp (f := fun T : ℂ => exp (2 * π * Complex.I / T)) (g := ψ)
        (S.chart_diff _ (K.exp_mem hT)).1.continuousAt h1).continuousWithinAt

/-- The root of `H` has no coordinate `T`. -/
lemma coord_ne_root {T : ℂ} (hT : RT < ‖T‖) : coord ψ T ≠ rH := by
  intro h
  rw [← S.chart_one] at h
  have h1 := S.chart_inj (K.exp_mem hT) (mem_ball_self K.r₁_pos) h
  have n0 : T ≠ 0 := norm_pos_iff.1 (K.RT_pos.trans hT)
  have hb := K.norm_v hT
  have b1 := (abs_le.1 (Complex.abs_im_le_norm (2 * π * Complex.I / T)))
  have hp := Real.pi_gt_three
  have hr := K.r₁_le
  have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := 2 * π * Complex.I / T) (y := 0)
    (by linarith) (by linarith) (by simp; linarith) (by simp; linarith) (by rw [h1, exp_zero])
  exact div_ne_zero (by simp [Real.pi_ne_zero]) n0 h2

omit K in
/-- [Jas26b, Lemma 2.3(b)], first half. -/
lemma mem_H {T : ℂ} (h0 : 0 < ‖T‖) (hi : T.im < 0) : coord ψ T ∈ H := by
  rw [← S.chart_disk]
  refine mem_image_of_mem _ ?_
  rw [mem_ball_zero_iff, Complex.norm_exp, re_v, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)

omit K in
/-- [Jas26b, Lemma 2.3(c)] for points outside `M`. -/
lemma im_bounds (B : Basic H Hm N rH a cRoot n) {T : ℂ} (h0 : 0 < ‖T‖) (hT : RT < ‖T‖)
    (hM : coord ψ T ∉ M) : 0 ≤ T.im ∧ T.im ≤ C₀ := by
  constructor
  · by_contra h; push Not at h; exact hM (B.H_sub (S.mem_H h0 h))
  · by_contra h; push Not at h; exact hM (B.Hm_sub (S.parent_side T hT h).1)

end Inputs

/-! ## The barrier -/

/-- The rectangle `R` of Section 22. -/
noncomputable def Rect (C₀ : ℝ) (q : ℕ) : Set ℂ := Icc ((q : ℝ) / 2) (2 * q) ×ℂ Icc (-1) (C₀ + 1)

/-- The part of the rectangle outside the copy. -/
def Good (ψ : ℂ → ℂ) (N : Set ℂ) (C₀ : ℝ) (q : ℕ) : Set ℂ := {T ∈ Rect C₀ q | coord ψ T ∉ N}

lemma mem_Rect {T : ℂ} : T ∈ Rect C₀ q ↔
    ((q : ℝ) / 2 ≤ T.re ∧ T.re ≤ 2 * q) ∧ (-1 ≤ T.im ∧ T.im ≤ C₀ + 1) := Iff.rfl

lemma isCompact_Rect : IsCompact (Rect C₀ q) := isCompact_Icc.reProdIm isCompact_Icc

lemma vertical {S : Set ℂ} {x y₁ y₂ : ℝ} (h : y₁ ≤ y₂) (hS : ∀ y ∈ Icc y₁ y₂, (⟨x, y⟩ : ℂ) ∈ S) :
    JoinedIn S ⟨x, y₁⟩ ⟨x, y₂⟩ := by
  have hc : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := by
      ext y; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have hj := (((convex_Icc y₁ y₂).isPathConnected ⟨y₁, left_mem_Icc.2 h⟩).joinedIn y₁
    (left_mem_Icc.2 h) y₂ (right_mem_Icc.2 h)).map hc.continuousOn
  exact hj.mono (image_subset_iff.2 hS)

lemma exists_depth (hn : 1 ≤ n) {G : ℝ} (hG : 0 < G) : ∃ d : ℝ, (2 : ℝ) ^ (1 - n * d) = G := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨(1 - Real.logb 2 G) / n, ?_⟩
  rw [mul_div_cancel₀ _ hn', sub_sub_cancel]
  exact Real.rpow_logb (by norm_num) (by norm_num) hG

lemma depth_le_iff (hn : 1 ≤ n) {d d' : ℝ} :
    (2 : ℝ) ^ (1 - n * d) ≤ (2 : ℝ) ^ (1 - n * d') ↔ d' ≤ d :=
  by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_le_rpow_left_iff (by norm_num), sub_le_sub_iff_left,
    mul_le_mul_iff_right₀ hn']

namespace Large
variable (L : Large t q C RT r₁ U J₀) (K : Consts C C₀ RT r₁)
include L

lemma q_lt : 2 * (q : ℝ) < 1 / t := by
  have hq := L.q_ge
  have h1 : (q : ℝ) ^ 2 ≤ 1 / t := by
    rw [le_div_iff₀ L.t_pos]
    have := L.t_le
    rw [le_div_iff₀ (by positivity)] at this; linarith
  nlinarith

lemma RT_lt {T : ℂ} (hT : T ∈ Rect C₀ q) : RT < ‖T‖ := by
  have h1 := (abs_le.1 (Complex.abs_re_le_norm T)).2
  have h2 := (mem_Rect.1 hT).1.1
  linarith [L.RT_le, L.q_ge]

lemma norm_pos {T : ℂ} (hT : T ∈ Rect C₀ q) : 0 < ‖T‖ := by
  have h1 := (abs_le.1 (Complex.abs_re_le_norm T)).2
  have h2 := (mem_Rect.1 hT).1.1
  linarith [L.q_ge]

end Large

namespace Inputs
variable (S : Inputs H Hm N rH a cRoot s ψ μ Φ t ϑ₀ ϑ₁ γ n q C C₀ RT r₁ U J₀) (K : Consts C C₀ RT
    r₁)
  (B : Basic H Hm N rH a cRoot n) (L : Large t q C RT r₁ U J₀) (hΦ : ExtMap Φ)

include S in
lemma coord_c : coord ψ ((1 / t : ℝ) : ℂ) = cRoot := by
  rw [← S.chart_attach, coord]; congr 2; push_cast; rw [div_div_eq_mul_div, div_one]

include S K L in
/-- `N` meets the closure of `H` only at `T = 1/t`. -/
lemma notMem_of_closure {T : ℂ} (hT : T ∈ Rect C₀ q) (h : coord ψ T ∈ closure H) :
    coord ψ T ∉ N := by
  intro hN
  have h1 : coord ψ T ∈ ({ cRoot } : Set ℂ) := S.copy_closure ▸ ⟨hN, h⟩
  have hq := L.q_lt
  have hq1 := L.q_ge
  have h2 : RT < ‖((1 / t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact lt_of_lt_of_le (by linarith [L.RT_le]) (le_abs_self _)
  have h3 := S.coord_inj K (L.RT_lt hT) h2 (h1.trans S.coord_c.symm)
  have h4 := (mem_Rect.1 hT).1.2
  rw [h3, Complex.ofReal_re] at h4
  linarith

include S L B hΦ in
/-- A point near the vertical line `Re T = q` whose parameter lies on a parameter ray is good. -/
lemma good_of_ray {T : ℂ} (hT : RT < ‖T‖) (h1 : (q : ℝ) / 2 ≤ T.re) (h2 : T.re ≤ 2 * q) {x G : ℝ}
    (hG : 0 < G) (h : coord ψ T = rayG Φ x G) : T ∈ Good ψ N C₀ q := by
  have hM : coord ψ T ∉ M := h ▸ rayG_notMem hΦ x hG
  have h0 : 0 < ‖T‖ := by
    have := (abs_le.1 (Complex.abs_re_le_norm T)).2; linarith [L.q_ge]
  obtain ⟨b1, b2⟩ := S.im_bounds B h0 hT hM
  exact ⟨mem_Rect.2 ⟨⟨h1, h2⟩, by linarith, by linarith⟩, fun hN => hM (B.N_sub hN)⟩

omit K L in
lemma re_near {T : ℂ} {x : ℝ} (h : ‖T - q‖ ≤ x) (hx : x ≤ q / 4) :
    (q : ℝ) / 2 ≤ T.re ∧ T.re ≤ 2 * q := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (T - q)).trans h)
  simp only [Complex.sub_re, Complex.natCast_re] at h1
  constructor <;> linarith

include S K L in
/-- (a) The segment from `T = q - i` to `T = q`. -/
lemma piece_a : JoinedIn (Good ψ N C₀ q) (⟨q, -1⟩ : ℂ) (q : ℂ) := by
  have hq := L.q_ge
  have hR : ∀ y ∈ Icc (-1 : ℝ) 0, (⟨q, y⟩ : ℂ) ∈ Rect C₀ q := fun y hy =>
    mem_Rect.2 ⟨⟨by simp only; linarith, by simp only; linarith⟩, hy.1, by
      have := K.C₀_pos; simp only; linarith [hy.2]⟩
  have h := vertical (S := Good ψ N C₀ q) (x := q) (y₁ := -1) (y₂ := 0) (by norm_num) fun y hy => by
    refine ⟨hR y hy, S.notMem_of_closure K L (hR y hy) ?_⟩
    rcases lt_or_eq_of_le hy.2 with h | rfl
    · exact subset_closure (S.mem_H (L.norm_pos (hR y hy)) h)
    · have hc : ContinuousAt (coord ψ) (⟨q, 0⟩ : ℂ) :=
        (S.coord_cont K).continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (L.RT_lt (hR 0 hy)))
      have hv : Tendsto (fun y : ℝ => (⟨q, y⟩ : ℂ)) (𝓝[<] 0) (𝓝 ⟨q, 0⟩) := by
        have h1 : (fun y : ℝ => (⟨q, y⟩ : ℂ)) = fun y : ℝ => ((q : ℝ) : ℂ) + y * Complex.I := by
          ext y; exact Complex.mk_eq_add_mul_I _ _
        have h2 : Continuous fun y : ℝ => (⟨q, y⟩ : ℂ) := by rw [h1]; fun_prop
        exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto (hc.tendsto.comp hv) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with y hy
      exact S.mem_H (L.norm_pos (hR y ⟨hy.1.le, hy.2.le⟩)) hy.2
  have e : (⟨q, 0⟩ : ℂ) = (q : ℂ) := by apply Complex.ext <;> simp
  rwa [e] at h

include S K B L hΦ in
/-- (b) The ray of the sibling, from its landing point to its point of depth `n(q-4)`. -/
lemma piece_b {T : ℂ} (hT : RT < ‖T‖) (hTq : ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ))
    (h : coord ψ T = rayPt Φ n γ (q - 4)) : JoinedIn (Good ψ N C₀ q) (q : ℂ) T := by
  have hn := B.n_pos
  set G₁ : ℝ := (2 : ℝ) ^ (1 - n * ((q : ℝ) - 4))
  have hG₁ : 0 < G₁ := by positivity
  have hgood : ∀ T : ℂ, RT < ‖T‖ → ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ) → ∀ G, 0 < G →
      coord ψ T = rayG Φ γ G → T ∈ Good ψ N C₀ q := fun T h1 h2 G hG h3 => by
    obtain ⟨b1, b2⟩ := re_near h2.le L.pow_le
    exact S.good_of_ray B L hΦ h1 b1 b2 hG h3
  have hq0 := (piece_a S K L).target_mem
  have hcq : coord ψ (q : ℂ) = ψ (exp (2 * π * Complex.I / q)) := rfl
  refine lift_arc (R := Rect C₀ q) (S := Good ψ N C₀ q) isCompact_Rect (fun T h => h.1)
    ((S.coord_cont K).mono fun T h => L.RT_lt h) ((S.coord_inj K).mono fun T h => L.RT_lt h)
    (c := fun G => if 0 < G then rayG Φ γ G else ψ (exp (2 * π * Complex.I / q))) hG₁.le
    ((continuousOn_landing (continuousOn_rayG hΦ γ) S.landγ).mono Icc_subset_Ici_self) ?_ hq0
    (hgood T hT hTq G₁ hG₁ h) (by simp [hcq]) (by simp only [ite_eq_left hG₁]; exact h)
  intro G hG
  rcases eq_or_lt_of_le hG.1 with rfl | hG0
  · exact ⟨q, hq0, by simp [hcq]⟩
  · obtain ⟨d, rfl⟩ := exists_depth hn hG0
    obtain ⟨T', h1, h2, h3⟩ := S.sibling d ((depth_le_iff hn).1 hG.2)
    exact ⟨T', hgood T' h1 h3 _ hG0 h2, by simp only [ite_eq_left hG0]; exact h2⟩

include S K B L hΦ in
/-- (c) The arc of the equipotential of depth `n(q-4)` between the rays of angles `ϑ₀` and `γ`. -/
lemma piece_c {T T₀ : ℂ} (hT : RT < ‖T‖) (hTq : ‖T - q‖ < (q : ℝ) ^ (1 / 4 : ℝ))
    (h : coord ψ T = rayPt Φ n γ (q - 4)) (hT₀ : RT < ‖T₀‖) (h₀ : coord ψ T₀ = rayPt Φ n ϑ₀ (q - 4))
    (hq₀ : ‖T₀ - q‖ ≤ C * U) (hc : ∀ x ∈ Icc ϑ₀ γ, ∃ T : ℂ, RT < ‖T‖ ∧
      coord ψ T = rayPt Φ n x (q - 4) ∧ ‖T - T₀‖ ≤ C * (2 : ℝ) ^ (-(3 * n : ℝ))) :
    JoinedIn (Good ψ N C₀ q) T₀ T := by
  have hG₁ : (0 : ℝ) < (2 : ℝ) ^ (1 - n * ((q : ℝ) - 4)) := by positivity
  have hq := L.q_ge
  have hg : ∀ x, ∀ T : ℂ, RT < ‖T‖ → coord ψ T = rayPt Φ n x (q - 4) → ‖T - q‖ ≤ q / 4 →
      T ∈ Good ψ N C₀ q := fun x T h1 h2 h3 => by
    obtain ⟨b1, b2⟩ := re_near h3 le_rfl
    exact S.good_of_ray B L hΦ h1 b1 b2 hG₁ h2
  refine lift_arc (R := Rect C₀ q) (S := Good ψ N C₀ q) isCompact_Rect (fun T h => h.1)
    ((S.coord_cont K).mono fun T h => L.RT_lt h) ((S.coord_inj K).mono fun T h => L.RT_lt h)
    (c := fun x => rayPt Φ n x (q - 4)) S.angle_lt.le
    (continuousOn_rayG_angle hΦ hG₁ _) ?_ (hg _ _ hT₀ h₀ (by linarith [L.CU_le]))
    (hg _ _ hT h (hTq.le.trans L.pow_le)) h₀ h
  intro x hx
  obtain ⟨T', h1, h2, h3⟩ := hc x hx
  refine ⟨T', hg x T' h1 h2 ?_, h2⟩
  have h4 : (2 : ℝ) ^ (-(3 * n : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
  have h5 : C * (2 : ℝ) ^ (-(3 * n : ℝ)) ≤ C * U :=
    mul_le_mul_of_nonneg_left (h4.trans L.U_ge) (by linarith [K.one_le])
  calc ‖T' - q‖ = ‖(T' - T₀) + (T₀ - q)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ q / 4 := by linarith [L.CU_le]

include S K B L hΦ in
/--
The depth of a point of a parameter ray on the vertical lines near `Re T = q` is at least `n q/3`.
This is the use of Lemma 16.4 in (d). -/
lemma depth_ge {T : ℂ} (hre : 99 / 100 * (q : ℝ) ≤ T.re) {x d : ℝ}
    (h : coord ψ T = rayPt Φ n x d) : (q : ℝ) / 3 ≤ d :=
  by
  have hq := L.q_ge
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast B.n_pos
  have hpi := Real.pi_pos
  have hC : 0 < C := by linarith [K.one_le]
  have hG : (0 : ℝ) < (2 : ℝ) ^ (1 - n * d) := by positivity
  have h1 : IsGreen (coord ψ T) ((2 : ℝ) ^ (1 - n * d) / 2) := by
    rw [h]
    exact isGreen_rayG hΦ x hG
  have hTn : 99 / 100 * (q : ℝ) ≤ ‖T‖ := hre.trans (Complex.re_le_norm T)
  have hTp : 0 < ‖T‖ := by linarith
  have hJ1 : ((q / 2 : ℕ) : ℝ) ≤ q / 2 := Nat.cast_div_le
  have hJ2 : (q : ℝ) / 2 - 1 ≤ ((q / 2 : ℕ) : ℝ) :=
    by
    have : q ≤ 2 * (q / 2) + 1 := by omega
    have : (q : ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h2 :=
    S.green_le (q / 2) L.J_le (2 * π * Complex.I / T)
      (by
        have e :
          ‖((q / 2 : ℕ) : ℂ) * (2 * π * Complex.I / T)‖ =
            ((q / 2 : ℕ) : ℝ) * (2 * π / ‖T‖) :=
          by rw [norm_mul, Complex.norm_natCast]; congr 1; simp [abs_of_pos Real.pi_pos]
        rw [e, ← mul_div_assoc, div_le_iff₀ hTp]
        calc
          ((q / 2 : ℕ) : ℝ) * (2 * π) ≤ q / 2 * (2 * π) := by gcongr
          _ = π * q := by ring
          _ ≤ π * (3 / 2 * ‖T‖) := by gcongr; linarith
          _ = _ := by ring)
      _ h1
  have h3 : (2 : ℝ) ^ (1 - n * d) / 2 = (2 : ℝ) ^ (-(n * d)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h4 :
    C * (2 : ℝ) ^ (-(((q / 2 : ℕ) : ℝ) * n)) =
      (2 : ℝ) ^ (Real.logb 2 C - ((q / 2 : ℕ) : ℝ) * n) :=
    by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hC]
  rw [h3, h4, Real.rpow_le_rpow_left_iff (by norm_num)] at h2
  have hl0 : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) K.one_le
  have hl := L.logC_le
  have h5 : (n : ℝ) * (((q / 2 : ℕ) : ℝ) - Real.logb 2 C - d) ≤ 0 := by nlinarith
  have h6 : ((q / 2 : ℕ) : ℝ) - Real.logb 2 C - d ≤ 0 := by
    by_contra h; push Not at h
    nlinarith
  linarith

include S K B L hΦ in
/-- (d), first part. On the vertical line through `T₁` there is a highest point `T₂` of the
rectangle whose
parameter lies on the two rays at the root of `H`; it lies on the ray of angle `ϑ₀`, at a depth `n
d₂` with
`d₂ = q + O(U)`. -/
lemma highest {T₁ : ℂ} (h₁ : RT < ‖T₁‖) (hc : coord ψ T₁ = rayPt Φ n ϑ₀ (q - 4)) (hq₁ : ‖T₁ - q‖ ≤
    C * U) :
    ∃ y₂ d₂ : ℝ, (⟨T₁.re, y₂⟩ : ℂ) ∈ Rect C₀ q ∧ coord ψ ⟨T₁.re, y₂⟩ = rayPt Φ n ϑ₀ d₂ ∧
      (q : ℝ) / 3 ≤ d₂ ∧ |d₂ - q| ≤ 2 * (C * U) ∧
      ∀ y ∈ Ioc y₂ (C₀ + 1), coord ψ ⟨T₁.re, y⟩ ∉ cut Φ ϑ₀ ϑ₁ rH := by
  have hq := L.q_ge
  have hC₀ := K.C₀_pos
  have hre := abs_le.1 ((Complex.abs_re_le_norm (T₁ - q)).trans hq₁)
  simp only [Complex.sub_re, Complex.natCast_re] at hre
  have hCU := L.CU_le
  have hG₁ : (0 : ℝ) < (2 : ℝ) ^ (1 - n * ((q : ℝ) - 4)) := by positivity
  have hR : ∀ y ∈ Icc (-1 : ℝ) (C₀ + 1), (⟨T₁.re, y⟩ : ℂ) ∈ Rect C₀ q := fun y hy =>
    mem_Rect.2 ⟨⟨by simp only; linarith, by simp only; linarith⟩, hy⟩
  have hv : Continuous fun y : ℝ => (⟨T₁.re, y⟩ : ℂ) := by
    have h1 : (fun y : ℝ => (⟨T₁.re, y⟩ : ℂ)) = fun y : ℝ => ((T₁.re : ℝ) : ℂ) + y * Complex.I := by
      ext y; exact Complex.mk_eq_add_mul_I _ _
    rw [h1]; fun_prop
  -- the set of heights is compact and not empty
  have hcomp : IsCompact {y ∈ Icc (-1 : ℝ) (C₀ + 1) | coord ψ ⟨T₁.re, y⟩ ∈ cut Φ ϑ₀ ϑ₁ rH} := by
    have h1 : ContinuousOn (fun y : ℝ => coord ψ ⟨T₁.re, y⟩) (Icc (-1) (C₀ + 1)) :=
      (S.coord_cont K).comp hv.continuousOn fun y hy => L.RT_lt (hR y hy)
    exact isCompact_Icc.of_isClosed_subset
      (h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_cut hΦ S.land₀ S.land₁))
          fun y h => h.1
  have hne : {y ∈ Icc (-1 : ℝ) (C₀ + 1) | coord ψ ⟨T₁.re, y⟩ ∈ cut Φ ϑ₀ ϑ₁ rH}.Nonempty := by
    obtain ⟨⟨-, b1, b2⟩, -⟩ := S.good_of_ray B L hΦ h₁ (by linarith) (by linarith) hG₁ hc
    refine ⟨T₁.im, ⟨b1, b2⟩, Or.inl (Or.inl ⟨_, hG₁, ?_⟩)⟩
    exact hc.symm
  obtain ⟨y₂, ⟨hy, hcut⟩, hmax⟩ := hcomp.exists_isGreatest hne
  have hT₂ := L.RT_lt (hR y₂ hy)
  -- the point of a ray at this height
  have hdepth : ∀ x, coord ψ ⟨T₁.re, y₂⟩ ∈ rayG Φ x '' Ioi 0 → ∃ d, (q : ℝ) / 3 ≤ d ∧
      coord ψ ⟨T₁.re, y₂⟩ = rayPt Φ n x d := by
    rintro x ⟨G, hG, hGe⟩
    obtain ⟨d, rfl⟩ := exists_depth B.n_pos (mem_Ioi.1 hG)
    exact ⟨d, S.depth_ge K B L hΦ (by simp only; linarith) hGe.symm, hGe.symm⟩
  obtain ⟨d₂, hd, hd'⟩ : ∃ d, (q : ℝ) / 3 ≤ d ∧ coord ψ ⟨T₁.re, y₂⟩ = rayPt Φ n ϑ₀ d := by
    rcases hcut with (h | h) | h
    · exact hdepth _ h
    · -- on the ray of angle `ϑ₁` the real part is negative
      exfalso
      obtain ⟨d, hd, hd'⟩ := hdepth _ h
      obtain ⟨T, e1, e2, e3⟩ := S.ray₁ d (by linarith)
      have e4 := S.coord_inj K e1 hT₂ (e2.trans hd'.symm)
      have e5 := abs_le.1 ((Complex.abs_re_le_norm (T + d)).trans e3)
      rw [e4] at e5
      simp only [Complex.add_re, Complex.ofReal_re] at e5
      linarith
    · exact absurd h (S.coord_ne_root K hT₂)
  refine ⟨y₂, d₂, hR y₂ hy, hd', hd, ?_, fun y hy' hy'' => ?_⟩
  · obtain ⟨T, e1, e2, e3⟩ := S.ray₀ d₂ (by linarith)
    have e4 := S.coord_inj K e1 hT₂ (e2.trans hd'.symm)
    have e5 := abs_le.1 ((Complex.abs_re_le_norm (T - d₂)).trans e3)
    rw [e4] at e5
    simp only [Complex.sub_re, Complex.ofReal_re] at e5
    rw [abs_le]; constructor <;> linarith
  · exact absurd (hmax ⟨⟨hy.1.trans hy'.1.le, hy'.2⟩, hy''⟩) (not_le.2 hy'.1)

include S K B L hΦ in
/-- (d), second part. The ray of angle `ϑ₀` between two of its points at depths `n(q + O(U))`. -/
lemma piece_d {T₁ T₂ : ℂ} (h₁ : RT < ‖T₁‖) (h₂ : RT < ‖T₂‖) {d₁ d₂ : ℝ}
    (hc₁ : coord ψ T₁ = rayPt Φ n ϑ₀ d₁) (hc₂ : coord ψ T₂ = rayPt Φ n ϑ₀ d₂)
    (hd₁ : |d₁ - q| ≤ q / 10) (hd₂ : |d₂ - q| ≤ q / 10) : JoinedIn (Good ψ N C₀ q) T₁ T₂ := by
  wlog hle : d₂ ≤ d₁ generalizing T₁ T₂ d₁ d₂
  · exact (this h₂ h₁ hc₂ hc₁ hd₂ hd₁ (not_le.1 hle).le).symm
  have hq := L.q_ge
  have hCU := L.CU_le
  rw [abs_le] at hd₁ hd₂
  have hpos : ∀ d : ℝ, (0 : ℝ) < (2 : ℝ) ^ (1 - n * d) := fun d => by positivity
  have hg : ∀ d ∈ Icc d₂ d₁, ∃ T ∈ Good ψ N C₀ q, RT < ‖T‖ ∧ coord ψ T = rayPt Φ n ϑ₀ d := by
    intro d hd
    obtain ⟨T, e1, e2, e3⟩ := S.ray₀ d (by linarith [hd.1])
    have e5 := abs_le.1 ((Complex.abs_re_le_norm (T - d)).trans e3)
    simp only [Complex.sub_re, Complex.ofReal_re] at e5
    exact ⟨T, S.good_of_ray B L hΦ e1 (by linarith [hd.1]) (by linarith [hd.2]) (hpos d) e2, e1, e2⟩
  have hg₁ : T₁ ∈ Good ψ N C₀ q := by
    obtain ⟨T, e0, e1, e2⟩ := hg d₁ (right_mem_Icc.2 hle)
    rwa [← S.coord_inj K e1 h₁ (e2.trans hc₁.symm)]
  have hg₂ : T₂ ∈ Good ψ N C₀ q := by
    obtain ⟨T, e0, e1, e2⟩ := hg d₂ (left_mem_Icc.2 hle)
    rwa [← S.coord_inj K e1 h₂ (e2.trans hc₂.symm)]
  refine lift_arc (R := Rect C₀ q) (S := Good ψ N C₀ q) isCompact_Rect (fun T h => h.1)
    ((S.coord_cont K).mono fun T h => L.RT_lt h) ((S.coord_inj K).mono fun T h => L.RT_lt h)
    (c := rayG Φ ϑ₀) ((depth_le_iff B.n_pos).2 hle)
    ((continuousOn_rayG hΦ ϑ₀).mono fun G hG => (hpos d₁).trans_le hG.1) ?_ hg₁ hg₂ hc₁ hc₂
  intro G hG
  obtain ⟨d, rfl⟩ := exists_depth B.n_pos ((hpos d₁).trans_le hG.1)
  obtain ⟨T, e0, -, e2⟩ := hg d ⟨(depth_le_iff B.n_pos).1 hG.2, (depth_le_iff B.n_pos).1 hG.1⟩
  exact ⟨T, e0, e2⟩

include hΦ in
lemma disjoint_cut {A : Set ℂ} (hA : A ⊆ M) (hr : rH ∉ A) : A ⊆ (cut Φ ϑ₀ ϑ₁ rH)ᶜ := by
  rintro c hc ((⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) | h)
  · exact rayG_notMem hΦ _ hG (hA hc)
  · exact rayG_notMem hΦ _ hG (hA hc)
  · exact hr (mem_singleton_iff.1 h ▸ hc)

include S B hΦ in
/-- The copy lies in the wake of `H`. -/
lemma copy_subset_wake (hH : IsPreconnected H) : N ⊆ wake Φ ϑ₀ ϑ₁ rH a := by
  have hc : cRoot ∈ closure H := by
    have : cRoot ∈ N ∩ closure H := S.copy_closure ▸ mem_singleton cRoot
    exact this.2
  have h1 : IsPreconnected (insert cRoot H) :=
    hH.subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
  have h2 : cRoot ∈ wake Φ ϑ₀ ϑ₁ rH a := by
    refine h1.subset_connectedComponentIn (mem_insert_of_mem _ B.a_mem) ?_ (mem_insert _ _)
    refine disjoint_cut hΦ (insert_subset (B.N_sub B.c_mem) B.H_sub) ?_
    rintro (h | h)
    · exact B.root_N (h ▸ B.c_mem)
    · exact B.root_H h
  rw [wake, connectedComponentIn_eq h2]
  exact B.N_conn.subset_connectedComponentIn B.c_mem (disjoint_cut hΦ B.N_sub B.root_N)

include S K B L hΦ in
/--
(e) The vertical segment above the highest point `T₂` of the two rays misses the wake, so also `N`:
its image is connected, does not meet the boundary of the wake above `T₂`, and its upper end is
outside.
-/
lemma piece_e (hH : IsPreconnected H) {x y₂ : ℝ} (hT₂ : (⟨x, y₂⟩ : ℂ) ∈ Good ψ N C₀ q)
    (hcut : ∀ y ∈ Ioc y₂ (C₀ + 1), coord ψ ⟨x, y⟩ ∉ cut Φ ϑ₀ ϑ₁ rH) :
    JoinedIn (Good ψ N C₀ q) (⟨x, y₂⟩ : ℂ) ⟨x, C₀ + 1⟩ :=
  by
  obtain ⟨⟨hx, hy⟩, hN₂⟩ := hT₂
  have hR : ∀ y ∈ Icc y₂ (C₀ + 1), (⟨x, y⟩ : ℂ) ∈ Rect C₀ q := fun y h =>
    mem_Rect.2 ⟨hx, hy.1.trans h.1, h.2⟩
  have hv : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) :=
    by
    have h1 : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := by
      ext y; exact Complex.mk_eq_add_mul_I _ _
    rw [h1]; fun_prop
  refine vertical hy.2 fun y h => ⟨hR y h, fun hN => ?_⟩
  rcases eq_or_lt_of_le h.1 with rfl | hlt
  · exact hN₂ hN
  have hE : IsPreconnected ((fun y : ℝ => coord ψ ⟨x, y⟩) '' Ioc y₂ (C₀ + 1)) :=
    isPreconnected_Ioc.image _
      ((S.coord_cont K).comp hv.continuousOn fun y hy => L.RT_lt (hR y ⟨hy.1.le, hy.2⟩))
  have hw := S.copy_subset_wake B hΦ hH hN
  have htop : coord ψ ⟨x, C₀ + 1⟩ ∈ wake Φ ϑ₀ ϑ₁ rH a :=
    by
    rw [wake, connectedComponentIn_eq hw]
    exact
      hE.subset_connectedComponentIn ⟨y, ⟨hlt, h.2⟩, rfl⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hcut z hz)
        ⟨C₀ + 1, ⟨hlt.trans_le h.2, le_rfl⟩, rfl⟩
  exact
    (S.parent_side ⟨x, C₀ + 1⟩ (L.RT_lt (hR _ ⟨hy.2, le_rfl⟩)) (by simp)).2
      (subset_closure htop)

include S K B L hΦ in
/--
**The path across the rectangle**, from the lower side to the upper side, outside the copy.
-/
theorem barrier (hH : IsPreconnected H) :
    ∃ x : ℝ, JoinedIn (Good ψ N C₀ q) (⟨q, -1⟩ : ℂ) ⟨x, C₀ + 1⟩ :=
  by
  have hq := L.q_ge
  have hCU := L.CU_le
  obtain ⟨T, hT, hTc, hTq⟩ := S.sibling (q - 4) le_rfl
  obtain ⟨T₁, h₁, hc₁, hq₁, harc⟩ := S.connector
  obtain ⟨y₂, d₂, hR₂, hc₂, -, hd₂, hcut⟩ := S.highest K B L hΦ h₁ hc₁ hq₁
  have h₂ := L.RT_lt hR₂
  have hG₂ : (0 : ℝ) < (2 : ℝ) ^ (1 - n * d₂) := by positivity
  have hgood := S.good_of_ray B L hΦ h₂ (mem_Rect.1 hR₂).1.1 (mem_Rect.1 hR₂).1.2 hG₂ hc₂
  exact
    ⟨T₁.re,
      (S.piece_a K L).trans <|
        (S.piece_b K B L hΦ hT hTq hTc).trans <|
          (S.piece_c K B L hΦ hT hTq hTc h₁ hc₁ hq₁ harc).symm.trans <|
            (S.piece_d K B L hΦ h₁ h₂ hc₁ hc₂ (by rw [abs_le]; constructor <;> linarith)
                  (hd₂.trans (by linarith))).trans <|
              S.piece_e K B L hΦ hH hgood hcut⟩

/-! ## The copy in the strip -/

/-- The coordinate `T = 2πi/log μ` along the copy. -/
noncomputable def Tc (μ : ℂ → ℂ) (c : ℂ) : ℂ := 2 * π * Complex.I / log (μ c)

/-- The part `Q` of the copy: the component of `{|μ - 1| ≤ 20π/q}` through the root. -/
noncomputable def Qset (N : Set ℂ) (μ : ℂ → ℂ) (q : ℕ) (cRoot : ℂ) : Set ℂ :=
  connectedComponentIn {c ∈ N | ‖μ c - 1‖ ≤ 20 * π / q} cRoot

include L in
lemma r_facts : 20 * π / q ≤ 1 / 4 * r₁ ∧ 20 * π / q ≤ 1 / 4 * (2 * π / RT) := by
  have h := L.r_le
  constructor
  · linarith [min_le_left r₁ (2 * π / RT)]
  · linarith [min_le_right r₁ (2 * π / RT)]

include S L in
lemma root_small : ‖μ cRoot - 1‖ < 20 * π / q ∧ ‖μ cRoot - 1‖ ≤ 2 * π / q ∧ 2 * π * t ≤ 1 := by
  have hq := L.q_ge
  have hq0 : (0 : ℝ) < q := by linarith
  have hp := Real.pi_pos
  have ht := L.t_pos
  have h1 : ‖(2 * π * Complex.I * t : ℂ)‖ = 2 * π * t := by simp [abs_of_pos hp, abs_of_pos ht]
  have h3 : t ≤ 1 / 100 * (1 / q) := by
    refine L.t_le.trans ?_
    have : 1 / (q : ℝ) ^ 2 = 1 / q * (1 / q) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hq) (by positivity)
  have h4 : 1 / (q : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hq
  have h5 : 2 * π * t ≤ 1 := by nlinarith [Real.pi_lt_four]
  have h6 := Complex.norm_exp_sub_one_le (x := 2 * π * Complex.I * t) (by rw [h1]; exact h5)
  rw [h1] at h6
  have h7 : 2 * (2 * π * t) ≤ 2 * π * (1 / q) := by
    have : 0 < 1 / (q : ℝ) := by positivity
    nlinarith
  rw [S.mult_root]
  have e1 : 2 * π / q = 2 * π * (1 / q) := by ring
  have e2 : 20 * π / q = 20 * π * (1 / q) := by ring
  have h8 : 0 < π * (1 / (q : ℝ)) := by positivity
  refine ⟨?_, ?_, h5⟩
  · rw [e2]; linarith
  · rw [e1]; linarith

include S K B L in
/-- [Jas26b, Lemma 2.7(a),(b)] on `Q`, with the sizes of `T` used in Section 22.1. -/
lemma on_Q {c : ℂ} (hc : c ∈ Qset N μ q cRoot) :
    c ∈ N ∧
      c = ψ (μ c) ∧
        ‖μ c - 1‖ ≤ 20 * π / q ∧
          exp (log (μ c)) = μ c ∧
            log (μ c) ≠ 0 ∧
              ‖log (μ c)‖ ≤ 2 * ‖μ c - 1‖ ∧
                (q : ℝ) / 20 ≤ ‖Tc μ c‖ ∧
                  coord ψ (Tc μ c) = c ∧
                    (0 ≤ (Tc μ c).im ∧ (Tc μ c).im ≤ C₀) ∧
                      (‖μ c - 1‖ = 20 * π / q → ‖Tc μ c‖ ≤ q / 5) :=
  by
  have hq := L.q_ge
  have hq0 : (0 : ℝ) < q := by linarith
  have hp := Real.pi_pos
  obtain ⟨r1, -⟩ := r_facts L
  obtain ⟨hcN, hcr⟩ := connectedComponentIn_subset _ _ hc
  have hr4 : 20 * π / q ≤ 1 / 4 := r1.trans (by linarith [K.r₁_le])
  have hψ : c = ψ (μ c) :=
    S.mult_chart _ (by rw [← S.mult_root]; exact (S.root_small L).1) L.r_le c hc
  have h1 : μ c ≠ 1 := fun h => B.root_N (by rw [← S.chart_one, ← h, ← hψ]; exact hcN)
  have h0 : μ c ≠ 0 := fun h => by rw [h] at hcr; norm_num at hcr; linarith
  have he : exp (log (μ c)) = μ c := exp_log h0
  have hv0 : log (μ c) ≠ 0 := fun h => h1 (by rw [← he, h, exp_zero])
  have hv : ‖log (μ c)‖ ≤ 2 * ‖μ c - 1‖ :=
    by
    have := Complex.norm_log_one_add_half_le_self (z := μ c - 1) (by linarith)
    rw [add_sub_cancel] at this; linarith [norm_nonneg (μ c - 1)]
  have hvp : 0 < ‖log (μ c)‖ := norm_pos_iff.2 hv0
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hTn : ‖Tc μ c‖ = 2 * π / ‖log (μ c)‖ := by simp [Tc, abs_of_pos hp]
  have hTq : (q : ℝ) / 20 ≤ ‖Tc μ c‖ :=
    by
    rw [hTn, le_div_iff₀ hvp]
    calc
      (q : ℝ) / 20 * ‖log (μ c)‖ ≤ q / 20 * (2 * (20 * π / q)) := by gcongr; linarith
      _ = 2 * π := by field_simp
  have hTc : coord ψ (Tc μ c) = c := by rw [coord, Tc, div_div_cancel₀ hpi, he, ← hψ]
  have hTR : RT < ‖Tc μ c‖ := by linarith [L.RT_le]
  refine ⟨hcN, hψ, hcr, he, hv0, hv, hTq, hTc, ⟨?_, ?_⟩, fun heq => ?_⟩
  · by_contra h
    push Not at h
    have h2 := S.mem_H (K.RT_pos.trans hTR) h
    rw [hTc] at h2
    have h3 : c ∈ ({ cRoot } : Set ℂ) := S.copy_closure ▸ ⟨hcN, subset_closure h2⟩
    have hq2 := L.q_lt
    have h4 : RT < ‖((1 / t : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real]
      exact lt_of_lt_of_le (by linarith [L.RT_le]) (le_abs_self _)
    have h5 :=
      S.coord_inj K hTR h4 (hTc.trans ((mem_singleton_iff.1 h3).trans S.coord_c.symm))
    rw [h5, Complex.ofReal_im] at h
    exact lt_irrefl _ h
  · by_contra h
    push Not at h
    have h2 := (S.parent_side _ hTR h).1
    rw [hTc] at h2
    exact (S.copy_parent ▸ (⟨hcN, h2⟩ : c ∈ N ∩ Hm) : c ∈ (∅ : Set ℂ))
  · have h2 := Complex.norm_exp_sub_one_le (x := log (μ c)) (by linarith)
    rw [he, heq] at h2
    rw [hTn, div_le_iff₀ hvp]
    calc
      2 * π = q / 5 * (20 * π / q / 2) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

include S L in
lemma Tc_root : Tc μ cRoot = ((1 / t : ℝ) : ℂ) := by
  obtain ⟨-, -, h⟩ := S.root_small L
  have ht := L.t_pos
  have hp := Real.pi_gt_three
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : log (μ cRoot) = 2 * π * Complex.I * t := by
    rw [S.mult_root]
    have h2 : (2 * π * Complex.I * t : ℂ).im = 2 * π * t := by simp
    exact log_exp (by rw [h2]; nlinarith) (by rw [h2]; linarith)
  rw [Tc, e]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast; field_simp

include S K B L hΦ in
/-- **The crossing argument**: `|μ - 1| = 20π/q` at no point of `Q`. -/
theorem no_crossing (hH : IsPreconnected H) : ∀ c ∈ Qset N μ q cRoot, ‖μ c - 1‖ ≠ 20 * π / q := by
  intro b hb hbr
  have hq := L.q_ge
  have hp := Real.pi_pos
  have hcRoot : cRoot ∈ {c ∈ N | ‖μ c - 1‖ ≤ 20 * π / q} := ⟨B.c_mem, (S.root_small L).1.le⟩
  have hcRootQ : cRoot ∈ Qset N μ q cRoot := mem_connectedComponentIn hcRoot
  have hμn : ContinuousOn (fun c => ‖μ c - 1‖) N := (S.mult_cont.sub continuousOn_const).norm
  have hQc : IsCompact (Qset N μ q cRoot) := isCompact_component
    (B.N_comp.of_isClosed_subset (hμn.preimage_isClosed_of_isClosed B.N_comp.isClosed isClosed_Iic)
      fun c hc => hc.1) hcRoot
  have hTcont : ContinuousOn (Tc μ) (Qset N μ q cRoot) := by
    intro c hc
    obtain ⟨h1, -, h2, -, h3, -⟩ := S.on_Q K B L hc
    have h4 : μ c ∈ slitPlane := by
      have : ‖μ c - 1‖ < 1 := by linarith [(r_facts L).1, K.r₁_le]
      simpa using Complex.mem_slitPlane_of_norm_lt_one this
    have h5 : ContinuousWithinAt μ (Qset N μ q cRoot) c :=
      (S.mult_cont c h1).mono fun x hx => (connectedComponentIn_subset _ _ hx).1
    have h6 : ContinuousWithinAt (fun c => log (μ c)) (Qset N μ q cRoot) c := h5.clog h4
    have h7 : ContinuousWithinAt (fun _ : ℂ => (2 * π * Complex.I : ℂ)) (Qset N μ q cRoot) c :=
      continuousWithinAt_const
    exact h7.div h6 h3
  have hre0 : (Tc μ cRoot).re = 1 / t := by rw [S.Tc_root L, Complex.ofReal_re]
  have hq2 := L.q_lt
  -- the part with `Re T ≥ q/2`
  have hbT : (Tc μ b).re ≤ q / 2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := S.on_Q K B L hb
    linarith [Complex.re_le_norm (Tc μ b), h hbr]
  have hure : ContinuousOn (fun c => (Tc μ c).re) (Qset N μ q cRoot) :=
    Complex.continuous_re.comp_continuousOn hTcont
  obtain ⟨Q₁, h1Q, h1c, h1p, h1a, h1b, P, hP, hPe⟩ := bump hQc isPreconnected_connectedComponentIn
    (u := fun c => -(Tc μ c).re) hure.neg hcRootQ hb (ρ := -(q / 2)) (by linarith) (by linarith)
  have hPe' : (Tc μ P).re = q / 2 := by linarith
  -- the part with `Re T ≤ 2q`
  obtain ⟨Q₂, h2Q, h2c, h2p, h2a, h2b, P', hP', hPe''⟩ := bump h1c h1p (u := fun c => (Tc μ c).re)
    (hure.mono h1Q) hP h1a (ρ := 2 * q) (by linarith) (by linarith)
  have h2Q' : Q₂ ⊆ Qset N μ q cRoot := h2Q.trans h1Q
  obtain ⟨x, hx⟩ := S.barrier K B L hΦ hH
  obtain ⟨z, ⟨c, hc, rfl⟩, hz⟩ := crossing (a := q / 2) (b := 2 * q) (c := -1) (d := C₀ + 1)
    (h2p.image _ (hTcont.mono h2Q')) (by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨-, -, -, -, -, -, -, -, ⟨h1, h2⟩, -⟩ := S.on_Q K B L (h2Q' hc)
      have := h1b c (h2Q hc)
      exact ⟨⟨by linarith, h2b c hc⟩, ⟨by linarith, by linarith⟩⟩)
    ⟨_, mem_image_of_mem _ h2a, hPe'⟩ ⟨_, mem_image_of_mem _ hP', hPe''⟩
    (S := Good ψ N C₀ q) (fun T h => h.1) rfl rfl hx
  obtain ⟨h1, -, -, -, -, -, -, h2, -⟩ := S.on_Q K B L (h2Q' hc)
  exact hz.2 (h2.symm ▸ h1)

include S K B L hΦ in
/-- **[Jas26b, Proposition 22.1]**, for one record, with "large `p`" spelled out in `Large`. -/
theorem prop_22_1 (hH : IsPreconnected H) (hs : 0 ≤ s) :
    (∀ c ∈ N, ‖μ c - 1‖ < 20 * π / q ∧ 0 ≤ Real.log ‖μ c‖ ∧
      Real.log ‖μ c‖ ≤ 800 * π * C₀ / (q : ℝ) ^ 2) ∧
    ∀ c ∈ N, ∀ c' ∈ N, ‖c - c'‖ ≤ 42 * π * C * s / q := by
  have hq := L.q_ge
  have hq0 : (0 : ℝ) < q := by linarith
  have hp := Real.pi_pos
  have hμn : ContinuousOn (fun c => ‖μ c - 1‖) N := (S.mult_cont.sub continuousOn_const).norm
  obtain ⟨hlt, hQ⟩ := Record.lt_of_component B.N_comp B.N_conn hμn B.c_mem (S.root_small L).1.le
    (S.no_crossing K B L hΦ hH)
  have hNQ : ∀ c ∈ N, c ∈ Qset N μ q cRoot := fun c hc => by rw [Qset, hQ]; exact hc
  refine ⟨fun c hc => ⟨hlt c hc, ?_⟩, fun c hc c' hc' => ?_⟩
  · obtain ⟨-, -, -, he, hv0, -, hT, -, ⟨h1, h2⟩, -⟩ := S.on_Q K B L (hNQ c hc)
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hT0 : 0 < ‖Tc μ c‖ := by linarith
    have e : Real.log ‖μ c‖ = 2 * π * (Tc μ c).im / ‖Tc μ c‖ ^ 2 := by
      rw [← re_v, Tc, div_div_cancel₀ hpi, Complex.log_re]
    rw [e]
    refine ⟨by positivity, ?_⟩
    have hC₀ := K.C₀_pos
    calc 2 * π * (Tc μ c).im / ‖Tc μ c‖ ^ 2 ≤ 2 * π * C₀ / (q / 20) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  · have hsub : closedBall (1 : ℂ) (20 * π / q) ⊆ ball 1 r₁ :=
      closedBall_subset_ball (by linarith [(r_facts L).1, K.r₁_pos])
    have hmem : ∀ c ∈ N, μ c ∈ closedBall (1 : ℂ) (20 * π / q) := fun c hc => by
      rw [mem_closedBall_iff_norm]; exact (hlt c hc).le
    have h1 := (convex_closedBall (1 : ℂ) (20 * π / q)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (S.chart_diff w (hsub hw)).1) (fun w hw => (S.chart_diff w (hsub hw)).2)
      (hmem c' hc') (hmem c hc)
    rw [← (S.on_Q K B L (hNQ c hc)).2.1, ← (S.on_Q K B L (hNQ c' hc')).2.1] at h1
    have h2 : ‖μ c - μ c'‖ ≤ 20 * π / q + 20 * π / q := by
      calc ‖μ c - μ c'‖ = ‖(μ c - 1) - (μ c' - 1)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add (hlt c hc).le (hlt c' hc').le
    have hCs : 0 ≤ C * s := mul_nonneg (by linarith [K.one_le]) hs
    calc ‖c - c'‖ ≤ C * s * ‖μ c - μ c'‖ := h1
      _ ≤ C * s * (20 * π / q + 20 * π / q) := by gcongr
      _ = 40 * (π * (C * s) / q) := by ring
      _ ≤ 42 * (π * (C * s) / q) := by gcongr; norm_num
      _ = _ := by ring

end Inputs
end core

/-! ## "For large `p`" -/

/-- `U = 1 + log²(2p)` (Section 14.1). -/
noncomputable def Up (p : ℕ) : ℝ := 1 + Real.log (2 * p) ^ 2

/-- `q = ⌊p^{θ/2}⌋` (Theorem 1.3). -/
noncomputable def qp (θ : ℝ) (p : ℕ) : ℕ := ⌊(p : ℝ) ^ (θ / 2)⌋₊

/-- `U = o(q)`, in the form `U = o(p^{θ/2})`. -/
lemma tendsto_Up {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun p : ℕ => Up p / (p : ℝ) ^ (θ / 2)) atTop (𝓝 0) :=
  by
  have h1 : Tendsto (fun p : ℕ => (2 * p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h2 :=
    ((isLittleO_log_rpow_atTop (by linarith : 0 < θ / 4)).comp_tendsto
        h1).tendsto_div_nhds_zero
  have h3 : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(θ / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h4 := h3.add ((h2.pow 2).const_mul ((2 : ℝ) ^ (θ / 2)))
  have h4' :
    Tendsto
      (fun p : ℕ =>
        (p : ℝ) ^ (-(θ / 2)) +
          (2 : ℝ) ^ (θ / 2) * (Real.log (2 * p) / (2 * p : ℝ) ^ (θ / 4)) ^ 2)
      atTop (𝓝 0) :=
    by simpa [Function.comp_def] using h4
  refine h4'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e1 : ((2 * p : ℝ) ^ (θ / 4)) ^ 2 = (2 : ℝ) ^ (θ / 2) * (p : ℝ) ^ (θ / 2) :=
    by
    rw [← Real.mul_rpow (by norm_num) hp'.le, ← Real.rpow_natCast, ←
      Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have e2 : (0 : ℝ) < (2 : ℝ) ^ (θ / 2) := by positivity
  have e3 : (0 : ℝ) < (p : ℝ) ^ (θ / 2) := by positivity
  rw [div_pow, e1, Real.rpow_neg hp'.le, Up]
  field_simp

lemma rpow_quarter_le {x : ℝ} (hx : 256 ≤ x) : x ^ (1 / 4 : ℝ) ≤ x / 4 := by
  have hx0 : 0 < x := by linarith
  set y := x ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have h4 : y ^ 4 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h5 : 4 ≤ y := by
    by_contra h
    push Not at h
    have : y ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ h hy0.le (by norm_num)
    rw [h4] at this; norm_num at this; linarith
  have h6 : 4 ^ 3 * y ≤ y ^ 3 * y := by gcongr
  have h7 : y ^ 3 * y = x := by rw [← h4]; ring
  linarith

theorem exists_large {C C₀ RT r₁ θ : ℝ} (K : Consts C C₀ RT r₁) (hθ : 0 < θ) (J₀ : ℕ) :
    ∃ p₀ : ℕ,
      ∀ p : ℕ,
        p₀ ≤ p →
          (p : ℝ) ^ (-θ) < 1 / 2 ∧
            ∀ t : ℝ, 0 < t → t ≤ (p : ℝ) ^ (-θ) → Large t (qp θ p) C RT r₁ (Up p) J₀ :=
  by
  have hx : Tendsto (fun p : ℕ => (p : ℝ) ^ (θ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun p : ℕ => (qp θ p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hx)
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ (-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hU := tendsto_Up hθ
  have hC : 0 < C := by linarith [K.one_le]
  have hr₁ := K.r₁_pos
  have hRT := K.RT_pos
  have hpi := Real.pi_pos
  have hm : 0 < min r₁ (2 * π / RT) / 4 :=
    by
    have : 0 < 2 * π / RT := by positivity
    have := lt_min hr₁ this
    linarith
  obtain ⟨p₀, h⟩ :=
    eventually_atTop.1
      (((((hx.eventually_ge_atTop 2).and
                    (hq.eventually_ge_atTop
                      (max 256
                        (max (100 * Real.logb 2 C)
                          (max (100 * RT)
                            (max (2 * J₀ + 1) (20 * π / (min r₁ (2 * π / RT) / 4)))))))).and
                (hU.eventually
                  (ge_mem_nhds (show (0 : ℝ) < 1 / (200 * C) by positivity)))).and
            (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).and
        (eventually_gt_atTop 0))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨⟨⟨⟨h2, hmax⟩, hUp⟩, htp⟩, hp0⟩ := h p hp
  simp only [max_le_iff] at hmax
  obtain ⟨q1, q2, q3, q4, q5⟩ := hmax
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hq0 : (0 : ℝ) < qp θ p := by linarith
  have hfl : (qp θ p : ℝ) ≤ (p : ℝ) ^ (θ / 2) := Nat.floor_le (by positivity)
  have hfl' : (p : ℝ) ^ (θ / 2) < qp θ p + 1 := Nat.lt_floor_add_one _
  refine
    ⟨htp, fun t ht0 ht1 =>
      ⟨by linarith, ?_, ?_, by linarith, ?_, by linarith, ?_, ?_, ht0, ?_⟩⟩
  · have := sq_nonneg (Real.log (2 * p)); unfold Up; linarith
  · rw [div_le_iff₀ (by positivity)] at hUp
    have h3 : C * Up p ≤ (p : ℝ) ^ (θ / 2) / 200 := by
      calc
        C * Up p ≤ C * (1 / (200 * C) * (p : ℝ) ^ (θ / 2)) := by gcongr
        _ = _ := by field_simp
    linarith
  · exact rpow_quarter_le q1
  · rw [div_le_iff₀ hm] at q5
    rw [div_le_iff₀ hq0]; linarith
  · have : 2 * J₀ + 1 ≤ qp θ p := by exact_mod_cast q4
    omega
  · refine ht1.trans ?_
    rw [Real.rpow_neg hp'.le, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc
      (qp θ p : ℝ) ^ 2 ≤ ((p : ℝ) ^ (θ / 2)) ^ 2 := by gcongr
      _ = (p : ℝ) ^ θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp'.le]; congr 1
        push_cast; ring

/-! ## Complex conjugation (Section 14.1) -/

lemma iterate_conj (c z : ℂ) (n : ℕ) :
    (f (starRingEnd ℂ c))^[n] (starRingEnd ℂ z) = starRingEnd ℂ ((f c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [f]

lemma conj_mem_M {c : ℂ} (hc : c ∈ M) : starRingEnd ℂ c ∈ M := by
  rw [mem_M_iff] at hc ⊢
  intro n
  have := iterate_conj c 0 n
  rw [map_zero] at this
  rw [this, Complex.norm_conj]; exact hc n

lemma hasDerivAt_f (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).add_const c
  exact h

lemma conj_mem_Card {c : ℂ} (hc : c ∈ Card) : starRingEnd ℂ c ∈ Card := by
  obtain ⟨z, h1, h2⟩ := hc
  have hd : ∀ c z : ℂ, deriv (f c) z = 2 * z := fun c z => (hasDerivAt_f c z).deriv
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · have := iterate_conj c z 1
    simpa [h1] using this
  · rw [hd] at h2 ⊢; simpa using h2

/-- Complex conjugation on `M`. -/
noncomputable def conjM (x : M) : M := ⟨starRingEnd ℂ x, conj_mem_M x.property⟩

@[simp] lemma conjM_conjM (x : M) : conjM (conjM x) = x := Subtype.ext (Complex.conj_conj _)

/-- Classical facts on the rotation numbers of satellite copies. ACCEPTED: `rot i = a/p` in lowest
terms, in
`(-1/2, 1/2]`, with `p ≥ 2`; and conjugation carries the satellite copy at `t` to the one at `-t`
and commutes
with tuning (Section 14.1 of [Jas26b] uses this without citation). -/
structure RotFacts (T : TuningData) (rot : T.P → ℝ) : Prop where
  rot_ne : ∀ i, T.satellite i → rot i ≠ 0
  conj : ∃ κ : T.P → T.P, ∀ i, T.period (κ i) = T.period i ∧ (T.satellite i → T.satellite (κ i)) ∧
    (T.satellite i → |rot i| < 1 / 2 → rot (κ i) = -rot i) ∧ ∀ x, T.τ (κ i) (conjM x) =
        conjM (T.τ i x)

section conj
variable {T : TuningData} {κ : T.P → T.P} (hκ : ∀ i x, T.τ (κ i) (conjM x) = conjM (T.τ i x))
include hκ

lemma comp_conj (w : List T.P) (x : M) : T.comp (w.map κ) (conjM x) = conjM (T.comp w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, TuningData.comp, Function.comp_apply, ih, hκ]

lemma conj_mem_copy {w : List T.P} {x : M} (hx : x ∈ T.copy w) : conjM x ∈ T.copy (w.map κ) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨conjM y, comp_conj hκ w y⟩

lemma conj_center (w : List T.P) : T.center (w.map κ) = starRingEnd ℂ (T.center w) := by
  have h : conjM ⟨0, zero_mem_M⟩ = ⟨0, zero_mem_M⟩ := Subtype.ext (map_zero _)
  have := comp_conj hκ w ⟨0, zero_mem_M⟩
  rw [h] at this
  exact congrArg Subtype.val this

lemma conj_main (w : List T.P) : T.main (w.map κ) = starRingEnd ℂ '' T.main w := by
  ext c; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨conjM x, conj_mem_Card hx, rfl⟩, rfl⟩, ?_⟩
    have := comp_conj hκ w (conjM x)
    rw [conjM_conjM] at this
    exact (congrArg Subtype.val this).symm
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨conjM x, conj_mem_Card hx, rfl⟩, congrArg Subtype.val (comp_conj hκ w x)⟩

lemma conj_unif {w : List T.P} {ψ : ℂ → ℂ} (h : Unif ψ (T.main w) (T.center w)) :
    ∃ ψ', Unif ψ' (T.main (w.map κ)) (T.center (w.map κ)) ∧ ‖deriv ψ' 0‖ = ‖deriv ψ 0‖ := by
  have hb : ∀ z ∈ ball (0 : ℂ) 1, starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [Complex.norm_conj]
  have hd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (starRingEnd ℂ ∘ ψ ∘ starRingEnd ℂ)
      (starRingEnd ℂ (deriv ψ (starRingEnd ℂ z))) z := fun z hz => by
    have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hb z hz))).hasDerivAt
    simpa using h1.conj_conj
  refine ⟨starRingEnd ℂ ∘ ψ ∘ starRingEnd ℂ,
    ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz z' hz' e
    have := h.inj (hb z hz) (hb z' hz') ((starRingEnd ℂ).injective e)
    exact (starRingEnd ℂ).injective this
  · rw [conj_main hκ, ← h.image, image_comp, image_comp]
    congr 2
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact hb y hy
    · intro hz; exact ⟨_, hb z hz, Complex.conj_conj z⟩
  · rw [conj_center hκ, ← h.zero]; simp
  · rw [(hd 0 (mem_ball_self one_pos)).deriv, map_zero, Complex.norm_conj]

end conj

/-! ## Theorem 1.3 -/

lemma quarter_notMem_Card : (1 / 4 : ℂ) ∉ Card := by
  rintro ⟨z, h1, h2⟩
  have h3 : (z - 1 / 2) ^ 2 = 0 := by unfold f at h1; linear_combination h1
  have h4 : z = 1 / 2 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h3)
  rw [(hasDerivAt_f _ z).deriv, h4] at h2
  norm_num at h2

/-- The general facts about the levels of a nest hold for any `TuningData`. -/
lemma basic (T : TuningData) [T.Quarter] (hM : IsPreconnected M) (l : ℕ → T.P) (n : ℕ) :
    Basic (T.main (T.pre l n)) (T.main (T.pre l (n - 1)))
      (Subtype.val '' T.copy (T.pre l (n + 1))) (T.root (T.pre l n)) (T.center (T.pre l n))
      (T.root (T.pre l (n + 1))) (T.lvlPeriod l n)
    where
  H_sub := T.main_subset_M _
  Hm_sub := T.main_subset_M _
  N_sub := by rintro _ ⟨x, -, rfl⟩; exact x.property
  N_comp := T.isCompact_copy _
  N_conn := T.isPreconnected_copy hM _
  a_mem :=
    ⟨_,
      ⟨⟨0, zero_mem_M⟩,
        ⟨0, by simp [f], by
          change ‖deriv (f 0) 0‖ < 1
          rw [(hasDerivAt_f 0 0).deriv]; simp⟩,
        rfl⟩,
      rfl⟩
  c_mem := ⟨_, ⟨_, rfl⟩, rfl⟩
  root_mem := (T.comp (T.pre l n) ⟨1 / 4, quarter_mem_M⟩).property
  root_H := by
    rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have := T.comp_injective _ (Subtype.val_injective h)
    rw [this] at hx; exact quarter_notMem_Card hx
  root_N := by
    rintro ⟨_, ⟨x, rfl⟩, h⟩
    rw [T.pre_add, T.comp_append] at h
    have := T.comp_injective _ (Subtype.val_injective h)
    exact
      T.quarter_notMem (l n) x
        (by simpa [TuningData.pre, TuningData.comp] using congrArg Subtype.val this)
  n_pos :=
    Nat.succ_le_of_lt
      (Finset.prod_pos fun k _ => lt_of_lt_of_le two_pos (T.two_le_period (l k)))

end MLC.Crossing
