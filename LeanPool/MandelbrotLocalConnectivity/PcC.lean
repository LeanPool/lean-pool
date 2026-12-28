/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PcA
public import LeanPool.MandelbrotLocalConnectivity.PcB
public import LeanPool.MandelbrotLocalConnectivity.LyA
public import LeanPool.MandelbrotLocalConnectivity.LgB

/-! # Empty interior of the filled Julia set, III: the theorem

Paper proof: `notes-review/PartB-proof-2.md`, Lemma 3.
* `off_id`: a quasiconformal homeomorphism that commutes with `f_x`, `x ∈ ∂M`, is holomorphic
  outside the filled Julia set and tangent to the identity at infinity is the identity outside the
  interior of the filled Julia set;
* `no_wander`: for `x ∈ ∂M` the interior of the filled Julia set has no wandering component
  (Sullivan's argument in the one case where one parameter is enough: the parameter of the
  deformation cannot move, so the deformation is trivial outside the component);
* `no_interior`: for `c ∈ ∂M` in small copies of arbitrarily large period, not the root of these
  copies, the filled Julia set has no interior. -/

public section

open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Pc
open MLC.HC MLC.Lit MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb MLC.TnE MLC.Mr MLC.Str
  NoWanderingDomains

variable {x : ℂ}

lemma fj_eq (x : ℂ) : FJ x = {z | Gr x z = 0} := RootActual.Kf_eq x

/-- **a conjugacy of `f_x` to itself, conformal outside the filled Julia set, is trivial there** -/
theorem off_id (hx : x ∈ frontier M) {k : ℂ ≃ₜ ℂ} {K : ℝ} (hk : IsQCGeometric k K) (hd : ∀ z,
    k (f x z) = f x (k z)) (hh : DifferentiableOn ℂ k (FJ x)ᶜ) (hinf : Tendsto (fun z => k z /
    z) (cocompact ℂ) (𝓝 1)) {z : ℂ} (hz : z ∉ intK x) : k z = z := by
  have hxM := isClosed_M.frontier_subset hx
  have h2 := PrimCopy.norm_two hxM
  have hKf := PrimCopy.f_Kf h2
  obtain ⟨α, β, -, h3⟩ := Ly.affine_off (y := ⟨x, hxM⟩) (g₁ := f x) (N := univ)
      hx (PrimCopy.f_ql h2) (PrimCopy.f_cls hxM (Lg.fj_conn hxM)) hk isOpen_univ (subset_univ
      _) (by unfold f; fun_prop) (fun z _ => hd z) (by rw [hKf]; exact hh)
  rw [hKf] at h3
  have hKc : IsCompact (FJ x) := RootActual.Kf_compact x
  -- the constants
  have n2 : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ n : ℕ in atTop, (n : ℂ) ∉ FJ x := n2.eventually hKc.compl_mem_cocompact
  have hα : α = 1 := by
    have l1 : Tendsto (fun n : ℕ => α + β * (n : ℂ)⁻¹) atTop (𝓝 (α + β * 0)) :=
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul β).const_add α
    rw [mul_zero, add_zero] at l1
    refine tendsto_nhds_unique (l1.congr' ?_) (hinf.comp n2)
    filter_upwards [ev, eventually_ne_atTop 0] with n h4 h5
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h5
    simp only [Function.comp]; rw [h3 _ h4]; field_simp
  subst hα
  have hβ : ∀ w ∉ FJ x, β = 2 * w * β + β ^ 2 := fun w hw => by
    have h4 := hd w
    rw [h3 w hw, h3 _ fun h => hw (fj_iff.1 h)] at h4
    simp only [f] at h4; linear_combination h4
  have hβ0 : β = 0 := by
    obtain ⟨n, h4, h5⟩ := (ev.and ((tendsto_add_atTop_nat 1).eventually ev)).exists
    have e1 := hβ _ h4; have e2 := hβ _ h5
    push_cast at e2
    linear_combination (e2 - e1) / (-2)
  have h4 : EqOn k id (FJ x)ᶜ := fun w hw => by rw [h3 w hw, hβ0]; simp
  refine h4.closure k.continuous continuous_id ?_
  rw [closure_compl, mem_compl_iff, fj_eq]; exact hz

/-- **no wandering component over a boundary point of the Mandelbrot set** -/
theorem no_wander (hx : x ∈ frontier M) {z₀ : ℂ} (hz : z₀ ∈ intK x)
    (hw : ∀ i j, i ≠ j → Disjoint (cp x ((f x)^[i] z₀)) (cp x ((f x)^[j] z₀))) : False := by
  -- a later image has an orbit that avoids `0`
  wlog h0 : ∀ i, (0 : ℂ) ∉ cp x ((f x)^[i] z₀) generalizing z₀
  · push Not at h0
    obtain ⟨m, hm⟩ := h0
    refine this (z₀ := (f x)^[m + 1] z₀) (iter_intK hz _) (fun i j hij => ?_) fun i hi => ?_
    · rw [← iterate_add_apply, ← iterate_add_apply]; exact hw _ _ (by omega)
    · rw [← iterate_add_apply] at hi; exact disjoint_left.1 (hw _ m (by omega)) hi hm
  have hxM := isClosed_M.frontier_subset hx
  obtain ⟨ρ, hρ, hD⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((cp_open (c := x)).mem_nhds (mem_cp hz))
  obtain ⟨μ, m1, m2, m3, m4, m5, m6⟩ :=
    spread hz hw h0 (isCompact_closedBall z₀ ρ) hD (κ := 1 / 4) (by norm_num)
  obtain ⟨r₀, c, k, hr, hc, hk⟩ :=
    disk hxM m1 (by norm_num) (by norm_num) (.of_forall m2)
      (fun z hz' => m3 z fun h => hz' (by rw [fj_eq]; exact interior_subset h))
      (.of_forall m4)
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have h1r : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr
  have hcM : ∀ t ∈ ball (0 : ℂ) r₀, c t ∈ M := fun t ht =>
    by
    obtain ⟨-, a2, a3, -⟩ := hk t ht
    have h1 : k t 0 ∈ k t '' FJ x := mem_image_of_mem _ hxM
    rw [glob_img a3, a2] at h1; exact h1
  have c0 : c 0 = x := by
    obtain ⟨⟨L, a1⟩, a2, a3, -, -, a6⟩ := hk 0 h0r
    refine
      (eq_of_hyb hxM (hcM 0 h0r) a1 isOpen_univ (subset_univ _) (fun z _ => a3 z)
          (glob_img a3) ?_).symm
    filter_upwards [a6] with z hz _ using
      hol_of_dz hz.1
        (by rw [hz.2.2, zero_mul, zero_mul])
          -- the parameter does not move
  have c1 : c 1 = x :=
    by
    rcases
      (hc.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball (0 : ℂ) r₀).isPreconnected with
      ⟨w, hw⟩ | ho
    · rw [hw 1 h1r, ← hw 0 h0r, c0]
    · have h2 : c '' ball 0 r₀ ⊆ interior M :=
        interior_maximal (by rintro _ ⟨t, ht, rfl⟩; exact hcM t ht)
          (ho _ subset_rfl isOpen_ball)
      exact absurd (h2 ⟨0, h0r, c0⟩) hx.2
  obtain ⟨⟨L, a1⟩, -, a3, a4, a5, a6⟩ := hk 1 h1r
  rw [c1] at a3
  refine
    no_corr a1 cp_open ((intK_bdd x).subset cp_sub) hρ hD
      (fun z hz' => off_id hx a1 a3 a4 a5 fun hi => ?_) ?_ ?_
  · rw [(cp_open (c := x)).frontier_eq] at hz'
    exact hz'.2 (cp_closed hz'.1 hi)
  · filter_upwards [a6] with z h1 h2
    rw [h1.2.2, m5 z (ball_subset_closedBall h2)]; push_cast; ring
  · filter_upwards [a6] with z h1 h2 h3
    rw [h1.2.2, m6 z h2 h3, mul_zero, zero_mul]

/--
**Lemma 3.** For `c ∈ ∂M` in small copies of arbitrarily large period, not the root of these
copies, the filled Julia set of `f_c` has no interior.
-/
theorem no_interior {c : ℂ} (hc : c ∈ frontier M) (hd : Deep c) :
    interior (Prim.fill c) = ∅ :=
  by
  rw [MFacts.int_fill, eq_empty_iff_forall_notMem]
  intro z hz
  refine no_wander hc hz fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact wander hd hz h
  · exact (wander hd hz h).symm

end MLC.Pc
