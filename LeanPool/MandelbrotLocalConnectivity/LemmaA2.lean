/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import LeanPool.MandelbrotLocalConnectivity.QuadDiff
public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.DiskGeom
public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.NearNeutral

/-! # Lemma A.2 of [Jas26b]: the identity lemma

`lemma_A_2` (`ToId`, `PartB`, `PartC`). The first of three parts; the overview is in
`MLC/Identity.lean`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Ident
open Quad (Cycle)

/-! ## 1. Normal families along an ultrafilter -/

lemma equiLip {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r B : ℝ}
    (h : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r, ‖F j w‖ ≤ B) :
    ∀ᶠ j in l, ∀ w ∈ ball x r, dist (F j w) (F j x) ≤ 2 * B / r * dist w x := by
  filter_upwards [h] with j ⟨h1, h2⟩ w hw
  rw [dist_eq_norm, dist_eq_norm]
  exact Near.osc h1 h2 hw

/-- A bounded family of numbers converges along an ultrafilter. -/
lemma exists_lim {ι : Type*} {𝒰 : Ultrafilter ι} {u : ι → ℂ} {B : ℝ} (h : ∀ᶠ j in 𝒰, ‖u j‖ ≤ B) :
    ∃ l : ℂ, Tendsto u 𝒰 (𝓝 l) ∧ ‖l‖ ≤ B := by
  obtain ⟨l, hl, hl'⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (𝒰.map u)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (h.mono fun j hj => by simpa using hj)))
  exact ⟨l, hl', by simpa using hl⟩

/-- **Montel's theorem** along an ultrafilter: a locally bounded family of holomorphic functions
converges locally
uniformly. -/
theorem montel {ι : Type*} {𝒰 : Ultrafilter ι} {U : Set ℂ} (hU : IsOpen U) {F : ι → ℂ → ℂ}
    (hb : ∀ x ∈ U, ∃ r > 0, ∃ B : ℝ, ∀ᶠ j in 𝒰, DifferentiableOn ℂ (F j) (ball x r)
        ∧ ∀ w ∈ ball x r, ‖F j w‖ ≤ B) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn F g 𝒰 U := by
  choose! r hr B hB using hb
  have hB0 : ∀ x ∈ U, 0 ≤ B x := fun x hx => by
    obtain ⟨j, hj⟩ := (hB x hx).exists
    exact (norm_nonneg _).trans (hj.2 x (mem_ball_self (hr x hx)))
  let C : ℂ → ℝ := fun x => 2 * B x / r x + 1
  have hC : ∀ x ∈ U, 0 < C x := fun x hx => by
    have := hB0 x hx; have := hr x hx; positivity
  have hL : ∀ x ∈ U, ∀ᶠ j in 𝒰, ∀ w ∈ ball x (r x), dist (F j w) (F j x) ≤ C x * dist w x :=
      fun x hx => by
    filter_upwards [equiLip (hB x hx)] with j hj w hw
    refine (hj w hw).trans ?_
    gcongr; simp only [C]; linarith
  have hlim : ∀ u ∈ U, ∃ l, Tendsto (fun j => F j u) 𝒰 (𝓝 l) := fun u hu => by
    obtain ⟨l, hl, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun j => F j u) (B := B u)
      ((hB u hu).mono fun j hj => hj.2 u (mem_ball_self (hr u hu)))
    exact ⟨l, hl⟩
  choose! g hg using hlim
  have hgL : ∀ u ∈ U, ∀ w ∈ U, w ∈ ball u (r u) → dist (g w) (g u) ≤ C u * dist w u :=
    fun u hu w hw hwu => le_of_tendsto ((hg w hw).dist (hg u hu)) ((hL u hu).mono fun j hj => hj w
        hwu)
  have hloc : TendstoLocallyUniformlyOn F g 𝒰 U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε v hvU
    have hCv := hC v hvU
    have hδ : 0 < min (r v) (ε / (3 * C v)) := lt_min (hr v hvU) (by positivity)
    refine ⟨ball v (min (r v) (ε / (3 * C v))) ∩ U,
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin, ?_⟩
    filter_upwards [hL v hvU, (hg v hvU).eventually (ball_mem_nhds _ (by positivity : (0 : ℝ)
        < ε / 3))]
      with j h1 h2 w hw
    have hw1 : w ∈ ball v (r v) := ball_subset_ball (min_le_left _ _) hw.1
    have hw2 : C v * dist w v < ε / 3 := by
      have := (mem_ball.1 hw.1).trans_le (min_le_right _ _)
      calc C v * dist w v < C v * (ε / (3 * C v)) := by gcongr
        _ = ε / 3 := by field_simp
    have h3 := h1 w hw1
    have h4 := hgL v hvU w hw.2 hw1
    have h5 : dist (F j v) (g v) < ε / 3 := h2
    have h6 := dist_triangle4 (g w) (g v) (F j v) (F j w)
    rw [dist_comm (g v) (F j v), dist_comm (F j v) (F j w)] at h6
    linarith
  refine ⟨g, fun u hu => ?_, hloc⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU u hu
  have hmin : 0 < min ρ (r u) := lt_min hρ (hr u hu)
  have := (hloc.mono ((ball_subset_ball (min_le_left _ (r u))).trans hρU)).differentiableOn ((hB u
      hu).mono
    fun j hj => hj.1.mono (ball_subset_ball (min_le_right _ _))) isOpen_ball
  exact (this.differentiableAt (ball_mem_nhds _ hmin)).differentiableWithinAt

/-- **Hurwitz's theorem**: a locally uniform limit of zero-free holomorphic functions on a
connected open set is
zero-free or vanishes identically. -/
theorem hurwitz {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) (hUc :
    IsPreconnected U)
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F g l U) (hg : DifferentiableOn ℂ
        g U)
    (h0 : ∀ x ∈ U, ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r,
        F j w ≠ 0) :
    (∀ x ∈ U, g x ≠ 0) ∨ ∀ x ∈ U, g x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := hcon
  have hga := hg.analyticOnNhd hU
  rcases (hga x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hgy (hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx h hy)
  obtain ⟨r, hr, hrF⟩ := h0 x hx
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨τ, hτ, hτg⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  set δ := min r (min ρ τ) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < r := by have := min_le_left r (min ρ τ); linarith
  have hδ2 : δ < ρ := by have := (min_le_right r (min ρ τ)).trans (min_le_left _ _); linarith
  have hδ3 : δ < τ := by have := (min_le_right r (min ρ τ)).trans (min_le_right _ _); linarith
  have hsU : closedBall x δ ⊆ U := (closedBall_subset_ball hδ2).trans hρU
  have hsc : IsCompact (sphere x δ) := isCompact_sphere x δ
  have hsn : (sphere x δ).Nonempty := NormedSpace.sphere_nonempty.2 hδ0.le
  obtain ⟨z, hz, hzm⟩ := hsc.exists_isMinOn hsn ((hg.continuousOn.mono
      (sphere_subset_closedBall.trans hsU)).norm)
  have hm : 0 < ‖g z‖ := norm_pos_iff.2 (hτg (by rw [mem_sphere.1 hz]; exact hδ3) (by
    rintro rfl; rw [mem_sphere, dist_self] at hz; exact hδ0.ne hz))
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hF (closedBall x δ)
      hsU (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨j, h1, h2, h3⟩ := ((hu (‖g z‖ / 2) (by positivity)).and (hrF.and (hu (‖g z‖ / 3)
      (by positivity)))).exists
  have h4 : ∀ w ∈ sphere x δ, ‖(F j w)⁻¹‖ ≤ 2 / ‖g z‖ := fun w hw => by
    have h5 := h1 w (sphere_subset_closedBall hw)
    have h6 : ‖g z‖ ≤ ‖g w‖ := hzm hw
    rw [dist_eq_norm] at h5
    have h7 := norm_sub_norm_le (g w) (F j w)
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hm]; linarith
  have h5 : DiffContOnCl ℂ (fun w => (F j w)⁻¹) (ball x δ) := by
    refine ⟨((h2.1.mono (ball_subset_ball hδ1.le)).fun_inv fun w hw => h2.2 w (ball_subset_ball
        hδ1.le hw)), ?_⟩
    rw [closure_ball x hδ0.ne']
    exact (h2.1.continuousOn.mono (closedBall_subset_ball hδ1)).inv₀ fun w hw => h2.2 w
        (closedBall_subset_ball hδ1 hw)
  have h6 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball h5 (C := 2 / ‖g z‖) (by
    rw [frontier_ball x hδ0.ne']; exact h4) (subset_closure (mem_ball_self hδ0))
  have h7 := h3 x (mem_closedBall_self hδ0.le)
  rw [hgx, dist_zero_left] at h7
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 (h2.2 x (mem_ball_self hr))) hm]
      at h6
  linarith

/-- Hurwitz's theorem for moving omitted values. -/
theorem hurwitz_ne {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U)
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hF : TendstoLocallyUniformlyOn F g l U) (hg : DifferentiableOn ℂ
        g U)
    {a : ι → ℂ} {b : ℂ} (ha : Tendsto a l (𝓝 b))
    (h0 : ∀ x ∈ U, ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r) ∧ ∀ w ∈ ball x r,
        F j w ≠ a j) :
    (∀ x ∈ U, g x ≠ b) ∨ ∀ x ∈ U, g x = b := by
  have h1 : TendstoLocallyUniformlyOn (fun j w => F j w - a j) (fun w => g w - b) l U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hF ⊢
    intro ε hε x hx
    obtain ⟨t, ht, h⟩ := hF (ε / 2) (by positivity) x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [h, ha.eventually (ball_mem_nhds _ (half_pos hε))] with j hj h2 y hy
    have h3 := hj y hy
    have h4 : dist (a j) b < ε / 2 := h2
    have := dist_sub_sub_le (g y) b (F j y) (a j)
    rw [dist_comm b] at this; linarith
  have := hurwitz hU hUc h1 (hg.sub_const b) fun x hx => by
    obtain ⟨r, hr, h⟩ := h0 x hx
    exact ⟨r, hr, h.mono fun j hj => ⟨hj.1.sub_const _, fun w hw => sub_ne_zero.2 (hj.2 w hw)⟩⟩
  simpa [sub_ne_zero, sub_eq_zero] using this

/-! ## 2. Convergence to the identity -/

/-- `F j → id` uniformly near the point `x`. -/
def IdAt {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∀ ε > 0, ∀ᶠ j in l, ∀ w ∈ ball x r, ‖F j w - w‖ ≤ ε

lemma IdAt.isOpen {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) : IsOpen {x | IdAt l F x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, hr, h⟩
  refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, fun ε hε => ?_⟩⟩
  filter_upwards [h ε hε] with j hj w hw
  refine hj w ?_
  rw [mem_ball] at *
  linarith [dist_triangle w y x]

lemma IdAt.compact {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ x ∈ K, IdAt l F x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in l, ∀ w ∈ K, ‖F j w - w‖ ≤ ε := by
  choose! r hr hF using h
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds _
      (hr x hx)
  have : ∀ᶠ j in l, ∀ x ∈ t, ∀ w ∈ ball x (r x), ‖F j w - w‖ ≤ ε :=
    (Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx) ε hε
  filter_upwards [this] with j hj w hw
  obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (htK hw)
  exact hj x hx w hwx

/-- The maximum principle: convergence on a circle gives convergence inside. -/
lemma IdAt.of_sphere {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (closedBall x r)) (h : ∀ w ∈ sphere x r, IdAt l F w) :
    IdAt l F x := by
  refine ⟨r, hr, fun ε hε => ?_⟩
  filter_upwards [hd, IdAt.compact (isCompact_sphere x r) h hε] with j h1 h2 w hw
  refine norm_le_of_forall_mem_frontier_norm_le (f := fun w => F j w - w) isBounded_ball (C := ε)
      ?_ ?_ (subset_closure hw)
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball x hr.ne']; exact h1.sub differentiableOn_id
  · rw [frontier_ball x hr.ne']; exact h2

lemma IdAt.deriv_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} (h : IdAt l F x)
    (hd : ∃ r > 0, ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r)) :
    Tendsto (fun j => deriv (F j) x) l (𝓝 1) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨ρ, hρ, hd⟩ := hd
  set s := min r ρ / 2
  have hs : 0 < s := by positivity
  have hs1 : s < r := by have := min_le_left r ρ; simp only [s]; linarith
  have hs2 : s < ρ := by have := min_le_right r ρ; simp only [s]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε * s / 2) (by positivity), hd] with j h1 h2
  have h3 : DifferentiableAt ℂ (F j) x := h2.differentiableAt (ball_mem_nhds _ hρ)
  have h4 : DifferentiableOn ℂ (fun w => F j w - w) (closedBall x s) :=
    (h2.mono (closedBall_subset_ball hs2)).sub differentiableOn_id
  have h5 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun w => F j w - w) hs
    (by refine h4.diffContOnCl_ball subset_rfl) (fun w hw => h1 w (sphere_subset_closedBall.trans
        (closedBall_subset_ball hs1) hw))
  rw [(h3.hasDerivAt.fun_sub (hasDerivAt_id' x)).deriv] at h5
  rw [dist_eq_norm]
  refine h5.trans_lt ?_
  rw [div_lt_iff₀ hs]; nlinarith

/-- Injective maps that converge to the identity near the center of a disk of fixed size do so on
the concentric disk
of half the radius. (This replaces the continuation of inverse branches in the paper.) -/
theorem IdAt.spread {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ j in l, DifferentiableOn ℂ (F j) (ball x r)) (hi : ∀ᶠ j in l, InjOn (F j) (ball x r))
    (h : IdAt l F x) : ∀ y ∈ ball x (r / 2), IdAt l F y := by
  intro y hy
  have hy' := mem_ball.1 hy
  have hρ : 0 < (r / 2 - dist y x) / 2 := by linarith
  refine ⟨(r / 2 - dist y x) / 2, hρ, fun ε hε => ?_⟩
  have hK : closedBall y ((r / 2 - dist y x) / 2) ⊆ ball x (r / 2) := fun w hw => by
    rw [mem_closedBall] at hw
    rw [mem_ball]; linarith [dist_triangle w y x]
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have hx0 : Tendsto (fun j => F j x) l (𝓝 x) := by
    obtain ⟨s, hs, h⟩ := h
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h (ε / 2) (by positivity)] with j hj
    rw [dist_eq_norm]; exact (hj x (mem_ball_self hs)).trans_lt (by linarith)
  have hx1 := h.deriv_tendsto ⟨r, hr, hd⟩
  have hb : ∀ᶠ j in l, ∀ w ∈ ball x (r / 2), ‖F j w‖ ≤ ‖x‖ + 1 + 6 * r := by
    filter_upwards [hd, hi, hx0.eventually (ball_mem_nhds _ one_pos), hx1.eventually
        (ball_mem_nhds _ one_pos)]
      with j h1 h2 h3 h4 w hw
    have h3' : dist (F j x) x < 1 := h3
    have h4' : dist (deriv (F j) x) 1 < 1 := h4
    rw [dist_eq_norm] at h3' h4'
    have hm : ∀ u ∈ ball (0 : ℂ) r, x + u ∈ ball x r := fun u hu => by simpa [mem_ball_iff_norm]
        using hu
    have hD : HasDerivAt (fun u => F j (x + u) - F j x) (deriv (F j) x) 0 := by
      have h5 : HasDerivAt (F j) (deriv (F j) x) (x + 0) := by
        rw [add_zero]; exact (h1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
      simpa using (h5.comp_const_add x 0).sub_const (F j x)
    have h5 := Near.near_affine (F := fun u => F j (x + u) - F j x) hr
      ((h1.comp (by fun_prop) hm).sub_const _) (fun a ha b hb hab => add_left_cancel (h2 (hm a ha)
          (hm b hb) (by
        simpa using hab))) (by simp) (x := w - x) (by rw [← mem_ball_iff_norm]; exact hw)
    rw [hD.deriv, add_sub_cancel] at h5
    have hw' : ‖w - x‖ < r / 2 := by rw [← mem_ball_iff_norm]; exact hw
    have h6 : ‖deriv (F j) x‖ ≤ 2 := by
      have := norm_add_le (deriv (F j) x - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have h7 : 10 * ‖deriv (F j) x‖ * ‖w - x‖ ^ 2 / r ≤ 5 * r := by
      rw [div_le_iff₀ hr]
      have : ‖w - x‖ ^ 2 ≤ (r / 2) ^ 2 := by gcongr
      nlinarith [norm_nonneg (deriv (F j) x), sq_nonneg ‖w - x‖]
    have h8 : ‖deriv (F j) x * (w - x)‖ ≤ r := by
      rw [norm_mul]; nlinarith [norm_nonneg (deriv (F j) x), norm_nonneg (w - x)]
    calc ‖F j w‖ = ‖(F j w - F j x - deriv (F j) x * (w - x)) + deriv (F j) x * (w - x)
        + (F j x - x) + x‖ := by ring_nf
      _ ≤ ‖F j w - F j x - deriv (F j) x * (w - x)‖ + ‖deriv (F j) x * (w - x)‖ + ‖F j x - x‖ +
          ‖x‖ :=
          norm_add₄_le
      _ ≤ _ := by linarith
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  obtain ⟨g, hg, hFg⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := x) (ε := r / 2)) (F := F) fun z hz => by
    obtain ⟨s, hs, hsz⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨s, hs, _, h𝒰 (by
      filter_upwards [hb, hd] with j h1 h2 using ⟨h2.mono (hsz.trans hsub), fun w hw => h1 w (hsz
          hw)⟩)⟩
  have hgid : EqOn g (fun w => w) (ball x (r / 2)) := by
    refine (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
          (mem_ball_self (by positivity)) ?_
    obtain ⟨s, hs, h⟩ := h
    filter_upwards [ball_mem_nhds x hs, ball_mem_nhds x (show 0 < r / 2 by positivity)]
        with w hw hw2
    refine tendsto_nhds_unique (hFg.tendsto_at hw2) ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h𝒰 (h (ε / 2) (by positivity))] with j hj
    rw [dist_eq_norm]; exact (hj w hw).trans_lt (by linarith)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hFg _ hK
      (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu ε hε] with j hj w hw
  have h1 := hj w (ball_subset_closedBall hw)
  rw [hgid (hK (ball_subset_closedBall hw)), dist_comm, dist_eq_norm] at h1
  exact h1.le

/-! ## 3. Local convergence of sets -/

/-- `A i` converges locally to `S`: for every `R` and `ε > 0`, eventually every point of `A i` in
the disk of radius
`R` is within `ε` of `S`, and conversely. -/
def LocConv {ι : Type*} (l : Filter ι) (A : ι → Set ℂ) (S : Set ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, (∀ x ∈ A i, ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε) ∧
    ∀ y ∈ S, ‖y‖ ≤ R → ∃ x ∈ A i, ‖x - y‖ ≤ ε

/-- Every sequence of sets that contain `0` has a locally convergent subsequence. -/
theorem exists_locConv {A : ℕ → Set ℂ} (h0 : ∀ n, (0 : ℂ) ∈ A n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : Set ℂ, IsClosed S ∧ LocConv atTop (fun n => A (φ n)) S := by
  let q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let d : ℕ → ℂ → ℝ := fun n x => infDist x (A n)
  have hd : ∀ n i, d n (q i) ∈ Icc 0 ‖q i‖ := fun n i =>
    ⟨infDist_nonneg, by simpa using infDist_le_dist_of_mem (x := q i) (h0 n)⟩
  have hK : IsCompact (Set.pi univ fun i => Icc (0 : ℝ) ‖q i‖) := isCompact_univ_pi fun i =>
      isCompact_Icc
  obtain ⟨D, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n i => d n (q i)) fun n i _ => hd n i
  rw [tendsto_pi_nhds] at hl
  have hlip : ∀ n x y, |d n x - d n y| ≤ dist x y := fun n x y => by
    rw [← Real.dist_eq]; exact (lipschitz_infDist_pt (A n)).dist_le_mul x y |>.trans (by simp)
  have hcv : ∀ x, ∃ a, Tendsto (fun n => d (φ n) x) atTop (𝓝 a) := fun x => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x (show 0 < ε / 4 by
        positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hl i).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hlip (φ n) x (q i)
    have h3 := hlip (φ N) x (q i)
    simp only [Function.comp_apply, Real.dist_eq] at h1 ⊢
    have h4 : dist x (q i) < ε / 4 := hi
    rw [abs_le] at h2 h3
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨φ, hφ, {x | Tendsto (fun n => d (φ n) x) atTop (𝓝 0)}, ?_, ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro x y hx hxy
    rw [mem_ofPred_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨i, hi⟩ := (hxy.eventually (ball_mem_nhds _ (half_pos hε))).exists
    have hxi : Tendsto (fun n => d (φ n) (x i)) atTop (𝓝 0) := hx i
    filter_upwards [hxi.eventually (ball_mem_nhds _ (half_pos hε))] with n hn
    have h1 := hlip (φ n) y (x i)
    have h2 : dist (x i) y < ε / 2 := hi
    have h3 : dist (d (φ n) (x i)) 0 < ε / 2 := hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h3 ⊢
    rw [dist_comm] at h2
    rw [abs_le] at h1; linarith [h1.2]
  · intro R ε hε
    refine Filter.Eventually.and ?_ ?_ <;> refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    · by_contra hcon
      rw [← Ultrafilter.compl_mem_iff_notMem] at hcon
      have hcon : ∀ᶠ n in 𝒰, ∃ x, x ∈ A (φ n) ∧ ‖x‖ ≤ R ∧
          ∀ y, Tendsto (fun n => d (φ n) y) atTop (𝓝 0) → ε < ‖x - y‖ := by
        filter_upwards [hcon] with n hn
        simpa using hn
      obtain ⟨x, hx⟩ := hcon.choice
      obtain ⟨z, hz, -⟩ := exists_lim (𝒰 := 𝒰) (u := x) (B := R) (hx.mono fun n hn => hn.2.1)
      obtain ⟨a, ha⟩ := hcv z
      have h1 : Tendsto (fun n => d (φ n) z) 𝒰 (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n => infDist_nonneg) (g :=
            fun n => dist z (x n)) ?_ ?_
        · filter_upwards [hx] with n hn using infDist_le_dist_of_mem hn.1
        · simpa using (tendsto_const_nhds (x := z)).dist hz
      rw [tendsto_nhds_unique (ha.mono_left h𝒰) h1] at ha
      obtain ⟨n, hn, hn'⟩ := (hx.and (hz.eventually (ball_mem_nhds _ hε))).exists
      have h2 := hn.2.2 z ha
      rw [← dist_eq_norm] at h2
      exact absurd hn' (not_lt.2 h2.le)
    · by_contra hcon
      rw [← Ultrafilter.compl_mem_iff_notMem] at hcon
      have hcon : ∀ᶠ n in 𝒰, ∃ y, Tendsto (fun n => d (φ n) y) atTop (𝓝 0) ∧ ‖y‖ ≤ R ∧
          ∀ x ∈ A (φ n), ε < ‖x - y‖ := by
        filter_upwards [hcon] with n hn
        simpa using hn
      obtain ⟨x, hx⟩ := hcon.choice
      obtain ⟨z, hz, -⟩ := exists_lim (𝒰 := 𝒰) (u := x) (B := R) (hx.mono fun n hn => hn.2.1)
      have h1 : Tendsto (fun n => d (φ n) z) 𝒰 (𝓝 0) := by
        obtain ⟨a, ha⟩ := hcv z
        suffices a = 0 by rw [← this]; exact ha.mono_left h𝒰
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
          (ge_of_tendsto' ha fun n => infDist_nonneg)
        obtain ⟨n, hn, hn'⟩ := (hx.and (hz.eventually (ball_mem_nhds _ hε))).exists
        have h5 : Tendsto (fun m => d (φ m) (x n) + dist z (x n)) atTop (𝓝 (0 + dist z (x n))) :=
          hn.1.add_const _
        have h6 := le_of_tendsto_of_tendsto' ha h5 fun m => by
          have := hlip (φ m) z (x n); rw [abs_le] at this; linarith [this.2]
        have h7 : dist (x n) z < ε := hn'
        rw [dist_comm] at h7; linarith
      obtain ⟨n, hn, hn1, hn2⟩ := (hx.and ((h1.eventually (ball_mem_nhds _ (half_pos hε))).and
        (hz.eventually (ball_mem_nhds _ (half_pos hε))))).exists
      have h3 : dist (d (φ n) z) 0 < ε / 2 := hn1
      have h4 : dist (x n) z < ε / 2 := hn2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h3
      obtain ⟨w, hw, hw'⟩ := (infDist_lt_iff ⟨_, h0 _⟩).1 h3
      have h5 := hn.2.2 w hw
      rw [← dist_eq_norm] at h5
      have := dist_triangle w z (x n)
      rw [dist_comm w z, dist_comm z (x n)] at this
      linarith

/-! ## 4. A cycle in the coordinates of its points -/

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- The points `b_m` of the cycle, `m ∈ ℕ` read modulo `p`. -/
def pt (m : ℕ) : ℂ := B.b (m : ZMod p)

/-- The cycle as a set. -/
def pts : Set ℂ := range B.b

/-- The spacing `s_m = dist(b_m, B \ {b_m})`. -/
noncomputable def sp (m : ℕ) : ℝ := infDist (pt B m) (pts B \ {pt B m})

/-- `(f^m)'(b_0)`. -/
noncomputable def Dm (m : ℕ) : ℂ := deriv (f c)^[m] (pt B 0)

/-- `ℓ = b_j - b_0`. -/
def ell (j : ℕ) : ℂ := pt B j - pt B 0

/-- `ℓ_m = ℓ (f^m)'(b_0)`. -/
noncomputable def lm (j m : ℕ) : ℂ := ell B j * Dm B m

/-- `Ψ_m(x) = b_m + ℓ_m x`; `Ψ = Ψ_0`. -/
noncomputable def Psi (j m : ℕ) (x : ℂ) : ℂ := pt B m + lm B j m * x

/-- `Ψ_m⁻¹`. -/
noncomputable def PsiI (j m : ℕ) (z : ℂ) : ℂ := (z - pt B m) / lm B j m

/-- `T_m = Ψ_m⁻¹ ∘ f^m ∘ Ψ`. -/
noncomputable def TT (j m : ℕ) (x : ℂ) : ℂ := PsiI B j m ((f c)^[m] (Psi B j 0 x))

/-- The return in the coordinate of `b_0`, `G = Ψ⁻¹ ∘ f^p ∘ Ψ`. -/
noncomputable def GG (j : ℕ) (x : ℂ) : ℂ := PsiI B j 0 ((f c)^[p] (Psi B j 0 x))

lemma pt_mem (m : ℕ) : pt B m ∈ pts B := mem_range_self _

lemma exists_pt {z : ℂ} (hz : z ∈ pts B) : ∃ m < p, pt B m = z := by
  obtain ⟨i, rfl⟩ := hz
  exact ⟨i.val, ZMod.val_lt i, by rw [pt, ZMod.natCast_zmod_val]⟩

lemma iter_pt (m k : ℕ) : (f c)^[k] (pt B m) = pt B (m + k) := by
  rw [pt, B.iterate_b, pt, Nat.cast_add]

lemma pt_add_p (m : ℕ) : pt B (m + p) = pt B m := by simp [pt]

lemma pt_p : pt B p = pt B 0 := by simp [pt]

lemma pt_inj {m k : ℕ} (hm : m < p) (hk : k < p) (h : pt B m = pt B k) : m = k := by
  have := B.inj h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at this
  exact this

lemma pt_eq_iff {m k : ℕ} : pt B m = pt B k ↔ m % p = k % p := by
  rw [← ZMod.natCast_eq_natCast_iff']; exact B.inj.eq_iff

lemma pt_step (m : ℕ) : pt B (m + 1) = f c (pt B m) := by
  have := iter_pt B m 1; rw [← this]; rfl

lemma pts_finite : (pts B).Finite := finite_range _

lemma diff_iter (m : ℕ) : Differentiable ℂ (f c)^[m] := (Quad.differentiable_f c).iterate m

lemma Dm_eq (m : ℕ) : Dm B m = ∏ k ∈ Finset.range m, 2 * pt B k := by
  rw [Dm, (Quad.hasDerivAt_iterate c _ m).deriv]
  exact Finset.prod_congr rfl fun k _ => by rw [iter_pt, zero_add]

lemma Dm_zero : Dm B 0 = 1 := by simp [Dm_eq]

lemma Dm_p : Dm B p = B.mult := (B.hasDerivAt_return _).deriv

lemma Dm_ne (h : B.mult ≠ 0) (m : ℕ) : Dm B m ≠ 0 := by
  rw [Dm_eq]
  exact Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero two_ne_zero (B.b_ne h _)

lemma lm_zero (j : ℕ) : lm B j 0 = ell B j := by rw [lm, Dm_zero, mul_one]

variable {j : ℕ}

lemma lm_ne (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) : lm B j m ≠ 0 := mul_ne_zero hj (Dm_ne B
    h m)

lemma Psi_PsiI (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (z : ℂ) : Psi B j m (PsiI B j m z) =
    z := by
  rw [Psi, PsiI, mul_div_cancel₀ _ (lm_ne B h hj m)]; ring

lemma PsiI_Psi (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) : PsiI B j m (Psi B j m x) =
    x := by
  rw [PsiI, Psi, add_sub_cancel_left, mul_div_cancel_left₀ _ (lm_ne B h hj m)]

lemma PsiI_pt (m : ℕ) : PsiI B j m (pt B m) = 0 := by simp [PsiI]

lemma Psi_zero (m : ℕ) : Psi B j m 0 = pt B m := by simp [Psi]

lemma Psi_one : Psi B j 0 1 = pt B j := by rw [Psi, lm_zero, ell]; ring

lemma PsiI_sub (m : ℕ) (z w : ℂ) : PsiI B j m z - PsiI B j m w = (z - w) / lm B j m := by
  rw [PsiI, PsiI, ← sub_div]; congr 1; ring

lemma Psi_TT (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) :
    Psi B j m (TT B j m x) = (f c)^[m] (Psi B j 0 x) := Psi_PsiI B h hj m _

lemma Psi_GG (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (x : ℂ) :
    Psi B j 0 (GG B j x) = (f c)^[p] (Psi B j 0 x) := Psi_PsiI B h hj 0 _

lemma differentiable_Psi (m : ℕ) : Differentiable ℂ (Psi B j m) := by unfold Psi; fun_prop

lemma differentiable_PsiI (m : ℕ) : Differentiable ℂ (PsiI B j m) := by
  unfold PsiI; exact (differentiable_id.sub_const _).div_const _

lemma differentiable_TT (m : ℕ) : Differentiable ℂ (TT B j m) :=
  (differentiable_PsiI B m).comp ((diff_iter m).comp (differentiable_Psi B 0))

lemma differentiable_GG : Differentiable ℂ (GG B j) :=
  (differentiable_PsiI B 0).comp ((diff_iter p).comp (differentiable_Psi B 0))

lemma TT_zero (m : ℕ) : TT B j m 0 = 0 := by
  rw [TT, Psi_zero, iter_pt, zero_add, PsiI_pt]

lemma deriv_TT (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) : deriv (TT B j m) 0 = 1 := by
  have h1 : HasDerivAt (Psi B j 0) (ell B j) 0 := by
    have : HasDerivAt (Psi B j 0) (lm B j 0 * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_mul (lm B j 0)).const_add (pt B 0)
    rwa [mul_one, lm_zero] at this
  have h2 : HasDerivAt (f c)^[m] (Dm B m) (Psi B j 0 0) := by
    rw [Psi_zero]; exact ((diff_iter m) _).hasDerivAt
  have h3 := ((h2.comp 0 h1).sub_const (pt B m)).div_const (lm B j m)
  have h4 : HasDerivAt (TT B j m) (Dm B m * ell B j / lm B j m) 0 := h3
  rw [h4.deriv, lm, mul_comm (Dm B m)]
  exact div_self (lm_ne B h hj m)

/-- `T_m` is injective where `G` is. -/
lemma TT_inj (h : B.mult ≠ 0) (hj : ell B j ≠ 0) {m : ℕ} (hm : m ≤ p) {S : Set ℂ}
    (hG : InjOn (GG B j) S) :
    InjOn (TT B j m) S := by
  intro x hx y hy hxy
  refine hG hx hy ?_
  have h1 : (f c)^[m] (Psi B j 0 x) = (f c)^[m] (Psi B j 0 y) := by
    rw [← Psi_TT B h hj, ← Psi_TT B h hj, hxy]
  have h2 : ∀ z, (f c)^[p] z = (f c)^[p - m] ((f c)^[m] z) := fun z => by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  rw [GG, GG, h2, h2, h1]

/-- **The bound behind (A.9)**: Koebe's growth theorem. -/
lemma TT_near (h : B.mult ≠ 0) (hj : ell B j ≠ 0) {m : ℕ} (hm : m ≤ p) {L : ℝ} (hL : 0 < L)
    (hG : InjOn (GG B j) (ball 0 L)) {x : ℂ} (hx : ‖x‖ < L / 2) : ‖TT B j m x - x‖ ≤ 10 * ‖x‖ ^ 2
        / L := by
  have := Near.near_affine hL (differentiable_TT B m).differentiableOn (TT_inj B h hj hm hG)
      (TT_zero B m) hx
  rwa [deriv_TT B h hj, one_mul, norm_one, mul_one] at this

/-- One member of the sequence is `(L, ε)`-good: on the disk of radius `L`, `G` is injective, and
`G` and all `T_m`,
`m ≤ p`, are within `ε` of the identity. -/
structure Good (j : ℕ) (L ε : ℝ) : Prop where
  mult_ne : B.mult ≠ 0
  ell_ne : ell B j ≠ 0
  inj : InjOn (GG B j) (ball 0 L)
  G_near : ∀ x : ℂ, ‖x‖ ≤ L → ‖GG B j x - x‖ ≤ ε
  T_near : ∀ m ≤ p, ∀ x : ℂ, ‖x‖ ≤ L → ‖TT B j m x - x‖ ≤ ε

/-- A holomorphic function within `1/2` of the identity on a larger disk is injective. -/
lemma inj_of_near {F : ℂ → ℂ} (hF : Differentiable ℂ F) {L : ℝ} (h : ∀ x : ℂ, ‖x‖ ≤ L + 1 → ‖F x -
    x‖ ≤ 1 / 2) :
    InjOn F (ball 0 L) := by
  have h1 : ∀ x ∈ ball (0 : ℂ) L, ‖deriv (fun x => F x - x) x‖ ≤ 1 / 2 := fun x hx => by
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun x => F x - x) (c := x) (R := 1)
        one_pos
      ((hF.sub differentiable_id).diffContOnCl) (C := 1 / 2) fun w hw => h w (by
        rw [mem_ball_zero_iff] at hx
        rw [mem_sphere_iff_norm] at hw
        have := norm_add_le (w - x) x
        rw [sub_add_cancel] at this; linarith)
    simpa using this
  intro x hx y hy hxy
  have h2 := (convex_ball (0 : ℂ) L).norm_image_sub_le_of_norm_deriv_le (f := fun x => F x - x)
    (fun x _ => (hF x).sub differentiableAt_id) h1 hx hy
  have h3 : F y - y - (F x - x) = -(y - x) := by rw [hxy]; ring
  simp only [h3, norm_neg] at h2
  have h4 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

end one

/-- `F i → id` locally uniformly on the plane. -/
def ToId {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℂ, ‖x‖ ≤ R → ‖F i x - x‖ ≤ ε

lemma toId_of_idAt {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} (h : ∀ x, IdAt l F x) : ToId l F :=
  fun R ε hε => (IdAt.compact (isCompact_closedBall (0 : ℂ) R) (fun x _ => h x) hε).mono
    fun i hi x hx => hi x (by simpa using hx)

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n,
    Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- **(A.9)** and its consequence: if `G → id` locally uniformly, the members of the sequence are
eventually good. -/
theorem eventually_good (h0 : ∀ᶠ n in l, (B n).mult ≠ 0 ∧ ell (B n) (j n) ≠ 0)
    (hG : ToId l fun n => GG (B n) (j n)) (L : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, Good (B n)
        (j n) L ε := by
  set L₁ := max L 1
  have hL₁ : 1 ≤ L₁ := le_max_right _ _
  set L₂ := max (2 * L₁ + 1) (10 * L₁ ^ 2 / ε)
  have hL₂ : 2 * L₁ + 1 ≤ L₂ := le_max_left _ _
  have hL₃ : 10 * L₁ ^ 2 / ε ≤ L₂ := le_max_right _ _
  filter_upwards [h0, hG (L₂ + 1) (1 / 2) (by norm_num), hG L ε hε] with n ⟨h1, h2⟩ h3 h4
  have h5 := inj_of_near (differentiable_GG (B n)) h3
  have hLL : L ≤ L₁ := le_max_left _ _
  refine ⟨h1, h2, h5.mono (ball_subset_ball (by linarith)), h4, fun m hm x hx => ?_⟩
  refine (TT_near (B n) h1 h2 hm (by linarith) h5 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hε] at hL₃
  have : ‖x‖ ^ 2 ≤ L₁ ^ 2 := by gcongr; linarith
  linarith

end seq

section good
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε : ℝ}

lemma Good.mono (g : Good B j L ε) {L' ε' : ℝ} (hL : L' ≤ L) (hε : ε ≤ ε') : Good B j L' ε' :=
  ⟨g.mult_ne, g.ell_ne, g.inj.mono (ball_subset_ball hL), fun x hx => (g.G_near x (hx.trans
      hL)).trans hε,
    fun m hm x hx => (g.T_near m hm x (hx.trans hL)).trans hε⟩

/-- `T_m` covers a slightly smaller disk. -/
lemma Good.surj (g : Good B j L ε) (hε : 0 < ε) {m : ℕ} (hm : m ≤ p) {y : ℂ} (hy : 2 * ‖y‖ + 3 * ε
    ≤ L) :
    ∃ x, TT B j m x = y ∧ ‖x - y‖ ≤ ε := by
  have hy0 := norm_nonneg y
  have hL : 0 < 2 * ‖y‖ + 3 * ε := by linarith
  have h1 : ball (TT B j m 0) ((2 * ‖y‖ + 2 * ε) / 2) ⊆ TT B j m '' closedBall 0 (2 * ‖y‖ + 3 * ε)
      := by
    refine (differentiable_TT B m).diffContOnCl.ball_subset_image_closedBall hL (fun z hz => ?_) ?_
    · rw [TT_zero, sub_zero]
      rw [mem_sphere_zero_iff_norm] at hz
      have h2 := g.T_near m hm z (by linarith)
      have h3 := norm_sub_norm_le z (TT B j m z)
      rw [norm_sub_rev] at h3; linarith
    · refine Eventually.frequently (f := 𝓝[≠] (0 : ℂ)) ?_ |>.filter_mono nhdsWithin_le_nhds
      have h2 : HasDerivAt (TT B j m) 1 0 := by
        have := (differentiable_TT B (j := j) m 0).hasDerivAt
        rwa [deriv_TT B g.mult_ne g.ell_ne] at this
      exact h2.eventually_ne one_ne_zero
  obtain ⟨x, hx, hxy⟩ := h1 (show y ∈ _ by rw [TT_zero, mem_ball_zero_iff]; linarith)
  refine ⟨x, hxy, ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  rw [norm_sub_rev, ← hxy]
  exact g.T_near m hm x (by linarith)

/-- A point near `b_0` that `f^m` maps into the cycle belongs to the cycle. -/
lemma Good.mem_pts (g : Good B j L ε) {m : ℕ} (hm : m ≤ p) {x : ℂ} (hx : ‖x‖ < L)
    (hx' : ‖x‖ + ε < L)
    (h : (f c)^[m] (Psi B j 0 x) ∈ pts B) : Psi B j 0 x ∈ pts B ∧ GG B j x = x := by
  obtain ⟨k, -, hk⟩ := exists_pt B h
  have h1 : Psi B j 0 (GG B j x) = pt B (k + (p - m)) := by
    rw [Psi_GG B g.mult_ne g.ell_ne, ← iter_pt, hk, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hm]
  have h2 : (f c)^[m] (Psi B j 0 (GG B j x)) = (f c)^[m] (Psi B j 0 x) := by
    rw [h1, iter_pt, show k + (p - m) + m = k + p by omega, pt_add_p, hk]
  have h3 : GG B j x = x := by
    refine TT_inj B g.mult_ne g.ell_ne hm g.inj ?_ (by simpa using hx) (by rw [TT, TT, h2])
    have := g.G_near x hx.le
    have h4 := norm_add_le (GG B j x - x) x
    rw [sub_add_cancel] at h4
    rw [mem_ball_zero_iff]; linarith
  rw [h3] at h1
  exact ⟨h1 ▸ pt_mem B _, h3⟩

end good

/-! ## 5. Lemma A.2(b) for one good member -/

section good
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε R : ℝ}

/-- `b_0, b_j` is a closest pair of `B`. -/
def Closest (B : Cycle c p) (j : ℕ) : Prop := ∀ i k, i ≠ k → ‖ell B j‖ ≤ ‖B.b i - B.b k‖

lemma Closest.sep (hcl : Closest B j) {z w : ℂ} (hz : z ∈ pts B) (hw : w ∈ pts B) (h : z ≠ w) :
    ‖ell B j‖ ≤ ‖z - w‖ := by
  obtain ⟨i, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := hw
  exact hcl i k fun hik => h (by rw [hik])

/-- Distinct marks have distance at least `1`. -/
lemma Closest.marks (hcl : Closest B j) (hj : ell B j ≠ 0) {z w : ℂ} (hz : z ∈ pts B)
    (hw : w ∈ pts B)
    (h : z ≠ w) : 1 ≤ ‖PsiI B j 0 z - PsiI B j 0 w‖ := by
  rw [PsiI_sub, lm_zero, norm_div, one_le_div (norm_pos_iff.2 hj)]
  exact hcl.sep hz hw h

lemma TT_mark (g : Good B j L ε) (m : ℕ) (w : ℂ) : TT B j m (PsiI B j 0 w) = PsiI B j m ((f c)^[m]
    w) := by
  rw [TT, Psi_PsiI B g.mult_ne g.ell_ne]

lemma iter_mem {w : ℂ} (hw : w ∈ pts B) (m : ℕ) : (f c)^[m] w ∈ pts B := by
  obtain ⟨k, -, rfl⟩ := exists_pt B hw
  rw [iter_pt]; exact pt_mem B _

/-- The points of `Ψ_m⁻¹(B)` in a disk are images under `T_m` of marks. -/
lemma Good.exists_mark (g : Good B j L ε) (hε : 0 < ε) {m : ℕ} (hm : m ≤ p) {z : ℂ} (hz : z ∈ pts B)
    (hR : 2 * ‖PsiI B j m z‖ + 3 * ε ≤ L) :
    ∃ w ∈ pts B, (f c)^[m] w = z ∧ GG B j (PsiI B j 0 w) = PsiI B j 0 w ∧ ‖PsiI B j 0 w - PsiI B j
        m z‖ ≤ ε := by
  obtain ⟨x, hx, hx'⟩ := g.surj hε hm hR
  have h1 : (f c)^[m] (Psi B j 0 x) = z := by
    rw [← Psi_TT B g.mult_ne g.ell_ne, hx, Psi_PsiI B g.mult_ne g.ell_ne]
  have h2 : ‖x‖ ≤ ‖PsiI B j m z‖ + ε := by
    have := norm_add_le (x - PsiI B j m z) (PsiI B j m z)
    rw [sub_add_cancel] at this; linarith
  have h0 := norm_nonneg (PsiI B j m z)
  obtain ⟨h3, h4⟩ := g.mem_pts hm (x := x) (by linarith) (by linarith) (h1 ▸ hz)
  refine ⟨_, h3, h1, ?_, ?_⟩ <;> rw [PsiI_Psi B g.mult_ne g.ell_ne]
  · exact h4
  · exact hx'

/-- Distinct points of `Ψ_m⁻¹(B)` in a disk have distance at least `1 - 2ε`. -/
lemma Good.sep (g : Good B j L ε) (hε : 0 < ε) (hcl : Closest B j) {m : ℕ} (hm : m ≤ p) {z w : ℂ}
    (hz : z ∈ pts B) (hw : w ∈ pts B) (hzw : z ≠ w)
    (hzR : 2 * ‖PsiI B j m z‖ + 3 * ε ≤ L) (hwR : 2 * ‖PsiI B j m w‖ + 3 * ε ≤ L) :
    1 - 2 * ε ≤ ‖PsiI B j m z - PsiI B j m w‖ := by
  obtain ⟨z', hz', rfl, -, h1⟩ := g.exists_mark hε hm hz hzR
  obtain ⟨w', hw', rfl, -, h2⟩ := g.exists_mark hε hm hw hwR
  have h3 := hcl.marks g.ell_ne hz' hw' fun h => hzw (by rw [h])
  set a := PsiI B j 0 z'
  set b := PsiI B j 0 w'
  set a' := PsiI B j m ((f c)^[m] z')
  set b' := PsiI B j m ((f c)^[m] w')
  have h4 : a - b = (a - a') + (a' - b') - (b - b') := by ring
  have h5 := norm_sub_le ((a - a') + (a' - b')) (b - b')
  have h6 := norm_add_le (a - a') (a' - b')
  rw [← h4] at h5; linarith

lemma norm_PsiI (m : ℕ) (z : ℂ) : ‖PsiI B j m z‖ = ‖z - pt B m‖ / ‖lm B j m‖ := norm_div _ _

lemma pt_add_ne (hj : ell B j ≠ 0) (m : ℕ) : pt B (m + j) ≠ pt B m := by
  intro h
  rw [pt, pt, Nat.cast_add] at h
  have h1 := B.inj h
  apply hj
  have h2 : (j : ZMod p) = 0 := by simpa using h1
  rw [ell, pt, pt, h2]; simp

/-- **Lemma A.2(b), first assertion** for one good member: `s_m / |ℓ_m|` is within `2ε` of `1`. -/
lemma Good.spacing (g : Good B j L ε) (hε : 0 < ε) (hcl : Closest B j) {m : ℕ} (hm : m ≤ p)
    (hL : 2 + 3 * ε ≤ L) :
    |sp B m / ‖lm B j m‖ - 1| ≤ 2 * ε := by
  have hl : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne g.ell_ne m)
  have hmem : pt B (m + j) ∈ pts B \ {pt B m} := ⟨pt_mem B _, pt_add_ne g.ell_ne m⟩
  have h1 : sp B m ≤ (1 + ε) * ‖lm B j m‖ := by
    refine (infDist_le_dist_of_mem hmem).trans ?_
    have h2 : TT B j m 1 = PsiI B j m (pt B (m + j)) := by
      rw [TT, Psi_one, iter_pt, add_comm]
    have h3 := g.T_near m hm 1 (by rw [norm_one]; linarith)
    have h4 := norm_add_le (TT B j m 1 - 1) 1
    rw [sub_add_cancel, norm_one, h2, norm_PsiI, ← h2, div_le_iff₀ hl] at h4
    rw [dist_comm, dist_eq_norm]
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  have h2 : (1 - 2 * ε) * ‖lm B j m‖ ≤ sp B m := by
    refine (le_infDist ⟨_, hmem⟩).2 fun z ⟨hz, hz'⟩ => ?_
    rw [dist_comm, dist_eq_norm, ← le_div_iff₀ hl, ← norm_PsiI (B := B) (j := j)]
    rcases le_total ‖PsiI B j m z‖ 1 with h | h
    · have := g.sep hε hcl hm hz (pt_mem B m) hz' (by linarith)
        (by rw [PsiI_pt, norm_zero]; linarith)
      rwa [PsiI_pt, sub_zero] at this
    · linarith
  rw [abs_le]
  constructor
  · have := (le_div_iff₀ hl).2 h2; linarith
  · have := (div_le_iff₀ hl).2 h1; linarith

/-- **Lemma A.2(b), second assertion** for one good member. The index `m + m'` is reduced modulo
`p`. -/
lemma Good.step (g : Good B j L ε) (hε : 0 < ε) {m m' : ℕ} (hm : m < p) (hm' : m' ≤ p) {y : ℂ}
    (hy : 2 * ‖y‖ + 3 * ε ≤ L) : ‖PsiI B j ((m + m') % p) ((f c)^[m'] (Psi B j m y))
        - y‖ ≤ 3 * ε := by
  obtain ⟨x, rfl, hx⟩ := g.surj hε hm.le hy
  set y := TT B j m x
  have hy0 := norm_nonneg y
  have hx1 : ‖x‖ ≤ ‖y‖ + ε := by
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this; linarith
  have h1 : (f c)^[m'] (Psi B j m y) = (f c)^[m' + m] (Psi B j 0 x) := by
    rw [Psi_TT B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]
  rw [h1]
  rcases lt_or_ge (m + m') p with h | h
  · rw [Nat.mod_eq_of_lt h, add_comm m' m]
    have h2 := g.T_near (m + m') h.le x (by linarith)
    have h3 := norm_add_le (TT B j (m + m') x - x) (x - y)
    rw [sub_add_sub_cancel] at h3
    exact h3.trans (by linarith)
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
    have hq' : q < p := by omega
    have h2 : (m + m') % p = q := by rw [hq, Nat.add_mod_left, Nat.mod_eq_of_lt hq']
    have h3 : (f c)^[m' + m] (Psi B j 0 x) = (f c)^[q] (Psi B j 0 (GG B j x)) := by
      rw [Psi_GG B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]; congr 1; omega
    rw [h2, h3]
    have h4 := g.G_near x (by linarith)
    have h5 : ‖GG B j x‖ ≤ ‖x‖ + ε := by
      have := norm_add_le (GG B j x - x) x
      rw [sub_add_cancel] at this; linarith
    have h6 := g.T_near q hq'.le (GG B j x) (by linarith)
    have h7 : TT B j q (GG B j x) - y = (TT B j q (GG B j x) - GG B j x) + (GG B j x - x)
        + (x - y) := by ring
    change ‖TT B j q (GG B j x) - y‖ ≤ _
    rw [h7]
    exact norm_add₃_le.trans (by linarith)

/-- **Lemma A.2(b), last assertion** for one good member: `f^{m'}` is univalent on `D(b_m, R
s_m)`. -/
lemma Good.univalent (g : Good B j L ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hcl : Closest B j)
    {m m' : ℕ} (hm : m < p)
    (hm' : m' ≤ p) (hR : 0 ≤ R) (hL : 4 * R + 4 * ε + 2 ≤ L) :
    InjOn (f c)^[m'] (ball (pt B m) (R * sp B m)) := by
  have hl : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne g.ell_ne m)
  have hs : sp B m ≤ 2 * ‖lm B j m‖ := by
    have := (abs_le.1 (g.spacing hε hcl hm.le (by linarith))).2
    have h2 : sp B m / ‖lm B j m‖ ≤ 2 := by linarith
    exact (div_le_iff₀ hl).1 h2
  have key : ∀ z ∈ ball (pt B m) (R * sp B m), ∃ x, (f c)^[m] (Psi B j 0 x) = z ∧ ‖x‖ + ε < L :=
      fun z hz => by
    have h1 : ‖PsiI B j m z‖ ≤ 2 * R := by
      rw [norm_PsiI, div_le_iff₀ hl]
      rw [mem_ball_iff_norm] at hz
      nlinarith
    obtain ⟨x, hx, hx'⟩ := g.surj hε hm.le (y := PsiI B j m z) (by linarith)
    refine ⟨x, by rw [← Psi_TT B g.mult_ne g.ell_ne, hx, Psi_PsiI B g.mult_ne g.ell_ne], ?_⟩
    have := norm_add_le (x - PsiI B j m z) (PsiI B j m z)
    rw [sub_add_cancel] at this; linarith
  intro z hz w hw hzw
  obtain ⟨x, rfl, hx⟩ := key z hz
  obtain ⟨y, rfl, hy⟩ := key w hw
  suffices x = y by rw [this]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hzw
  have hxL : x ∈ ball (0 : ℂ) L := by rw [mem_ball_zero_iff]; linarith
  have hyL : y ∈ ball (0 : ℂ) L := by rw [mem_ball_zero_iff]; linarith
  have hGm : ∀ u : ℂ, ‖u‖ + ε < L → GG B j u ∈ ball (0 : ℂ) L := fun u hu => by
    have h1 := g.G_near u (by linarith)
    have := norm_add_le (GG B j u - u) u
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith
  rcases le_total (m' + m) p with h | h
  · exact TT_inj B g.mult_ne g.ell_ne h g.inj hxL hyL (by rw [TT, TT, hzw])
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
    have h3 : ∀ u, (f c)^[m' + m] (Psi B j 0 u) = (f c)^[q] (Psi B j 0 (GG B j u)) := fun u => by
      rw [Psi_GG B g.mult_ne g.ell_ne, ← Function.iterate_add_apply]; congr 1; omega
    rw [h3, h3] at hzw
    exact g.inj hxL hyL (TT_inj B g.mult_ne g.ell_ne (show q ≤ p by omega) g.inj (hGm x hx)
        (hGm y hy)
      (by rw [TT, TT, hzw]))

end good

/-! ## 6. Lemma A.2(c): symmetric sets of marks -/

lemma LocConv.mem {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ}
    (h : LocConv l A S)
    (hS : IsClosed S) {x : ι → ℂ} {a : ℂ} (hx : ∀ᶠ n in l, x n ∈ A n) (hxa : Tendsto x l (𝓝 a))
        : a ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, h1, h2, h3⟩ := (hx.and ((hxa.eventually (ball_mem_nhds a (show 0 < min (ε / 2)
      1 by positivity))).and
    (h (‖a‖ + 1) (ε / 3) (by positivity)))).exists
  have h2' : dist (x n) a < min (ε / 2) 1 := h2
  have h4 : ‖x n‖ ≤ ‖a‖ + 1 := by
    have := norm_add_le (x n - a) a
    rw [sub_add_cancel, ← dist_eq_norm] at this
    linarith [h2'.trans_le (min_le_right _ _)]
  obtain ⟨y, hy, hxy⟩ := h3.1 _ h1 h4
  rw [← dist_eq_norm] at hxy
  refine ⟨y, hy, ?_⟩
  have := dist_triangle a (x n) y
  rw [dist_comm a (x n)] at this
  linarith [h2'.trans_le (min_le_left _ _)]

lemma LocConv.exists_tendsto {ι : Type*} {l : Filter ι} {A : ι → Set ℂ} {S : Set ℂ}
    (h : LocConv l A S)
    (hf : ∀ n, (A n).Finite) (hne : ∀ n, (A n).Nonempty) {a : ℂ} (ha : a ∈ S) :
    ∃ x : ι → ℂ, (∀ n, x n ∈ A n) ∧ Tendsto x l (𝓝 a) := by
  have := fun n => (hf n).isCompact.exists_isMinOn (hne n) (f := fun x => ‖x - a‖) (by fun_prop)
  choose x hx hm using this
  refine ⟨x, hx, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ‖a‖ (ε / 2) (by positivity)] with n hn
  obtain ⟨y, hy, hya⟩ := hn.2 a ha le_rfl
  rw [dist_eq_norm]
  exact ((hm n hy).trans hya).trans_lt (by linarith)

/-- The number `η_a` with `g_a(x) = a + η_a x`, read off from the limit set `S`: `1` if `S` is
infinite, and
`1 - N a / Σ` if `S` is finite with `N` points of sum `Σ` (so that `g_a` is the rotation about the
mean of `S`). -/
noncomputable def etaOf (S : Set ℂ) (a : ℂ) : ℂ := by
  classical
  exact if h : S.Finite then 1 - h.toFinset.card * a / ∑ b ∈ h.toFinset, b else 1

/-- The algebra of Lemma A.2(c). `S` is a set with mutual distances at least `1` that contains `0`
and `1`, and the
maps `g_a(x) = a + η_a x`, `a ∈ S`, commute at `0` and map `S` onto itself. -/
structure Sym (S : Set ℂ) (η : ℂ → ℂ) : Prop where
  zero : (0 : ℂ) ∈ S
  one : (1 : ℂ) ∈ S
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖
  norm : ∀ a ∈ S, ‖η a‖ = 1
  comm : ∀ a ∈ S, ∀ b ∈ S, a + η a * b = b + η b * a
  maps : ∀ a ∈ S, ∀ b ∈ S, a + η a * b ∈ S
  surj : ∀ a ∈ S, ∀ b ∈ S, (b - a) / η a ∈ S

lemma finite_of_sep {S : Set ℂ} (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖) {R : ℝ}
    (hR : ∀ a ∈ S, ‖a‖ ≤ R) :
    S.Finite := by
  have h1 : TotallyBounded S := (isCompact_closedBall (0 : ℂ) R).totallyBounded.subset fun a ha =>
      by
    simpa using hR a ha
  obtain ⟨t, -, htf, ht⟩ := Metric.finite_approx_of_totallyBounded h1 (1 / 2) (by norm_num)
  have h2 : ∀ a ∈ S, ∃ y ∈ t, dist a y < 1 / 2 := fun a ha => by simpa using ht ha
  choose! y hy hy' using h2
  refine Set.Finite.of_injOn (f := y) (fun a ha => hy a ha) (fun a ha b hb hab => ?_) htf
  by_contra hne
  have h3 := hs a ha b hb hne
  rw [← dist_eq_norm] at h3
  have h4 := dist_triangle_right a b (y a)
  have h5 := hy' a ha
  have h6 := hy' b hb
  rw [← hab] at h6; linarith

namespace Sym
variable {S : Set ℂ} {η : ℂ → ℂ} (s : Sym S η)
include s

lemma ne {a : ℂ} (ha : a ∈ S) : η a ≠ 0 := norm_pos_iff.1 (by rw [s.norm a ha]; exact one_pos)

lemma center {b : ℂ} (hb : b ∈ S) (h : η b ≠ 1) {a : ℂ} (ha : a ∈ S) : a = b / (1 - η b)
    * (1 - η a) := by
  have h1 : 1 - η b ≠ 0 := sub_ne_zero.2 h.symm
  have := s.comm a ha b hb
  field_simp
  linear_combination this

lemma finite_of_rotation {b : ℂ} (hb : b ∈ S) (h : η b ≠ 1) : S.Finite :=
  finite_of_sep s.sep (R := ‖b / (1 - η b)‖ * 2) fun a ha => by
    rw [s.center hb h ha, norm_mul]
    gcongr
    have := norm_sub_le 1 (η a)
    rw [norm_one, s.norm a ha] at this; linarith

/-- If `S` is infinite, every `g_a` is a translation. -/
theorem translation (h : S.Infinite) {a : ℂ} (ha : a ∈ S) : η a = 1 := by
  by_contra h1
  exact h (s.finite_of_rotation ha h1)

lemma not_all (h : S.Finite) : ∃ b ∈ S, η b ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, (n : ℂ) ∈ S := fun n => by
    induction n with
    | zero => simpa using s.zero
    | succ n ih =>
      have := s.maps 1 s.one n ih
      rw [hcon 1 s.one, one_mul, add_comm] at this
      simpa using this
  exact (Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective)
    (h.subset (by rintro _ ⟨n, rfl⟩; exact this n))

/-- `η` is determined by `S`. -/
theorem eta_eq {a : ℂ} (ha : a ∈ S) : η a = etaOf S a := by
  classical
  unfold etaOf
  split_ifs with h
  swap; · exact s.translation h ha
  set T := h.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ S := fun x => h.mem_toFinset
  have key : ∀ a ∈ S, ∑ b ∈ T, b = T.card * a + η a * ∑ b ∈ T, b := fun a ha => by
    have h1 : ∑ b ∈ T, b = ∑ b ∈ T, (a + η a * b) := by
      refine Finset.sum_bij' (fun b _ => (b - a) / η a) (fun b _ => a + η a * b) ?_ ?_ ?_ ?_ ?_
      · exact fun b hb => (hT _).2 (s.surj a ha b ((hT _).1 hb))
      · exact fun b hb => (hT _).2 (s.maps a ha b ((hT _).1 hb))
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  have hN : (T.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, (hT 0).2 s.zero⟩).ne'
  have h0 : ∑ b ∈ T, b ≠ 0 := fun h0 => by
    have := key 1 s.one
    rw [h0, mul_zero, mul_one, add_zero] at this
    exact hN this.symm
  have := key a ha
  field_simp
  linear_combination -this

/-- **The finite case**: `S` is a regular polygon with center `x₀` (the points `x₀ - ω x₀` with
`ω^N = 1`,
`N = #S`), and every `g_a` is a rotation about `x₀`; it takes `0` to `a`. -/
theorem polygon (h : S.Finite) : ∃ x₀ : ℂ, x₀ ≠ 0 ∧ (∀ a ∈ S, a + η a * x₀ = x₀) ∧
    S = {z | ∃ ω : ℂ, ω ^ S.ncard = 1 ∧ z = x₀ - ω * x₀} := by
  classical
  obtain ⟨b, hb, hb1⟩ := s.not_all h
  have h1 : 1 - η b ≠ 0 := sub_ne_zero.2 hb1.symm
  set x₀ := b / (1 - η b)
  have hc : ∀ a ∈ S, a = x₀ * (1 - η a) := fun a ha => s.center hb hb1 ha
  have hx₀ : x₀ ≠ 0 := fun h0 => by
    have := hc 1 s.one; rw [h0, zero_mul] at this; exact one_ne_zero this
  refine ⟨x₀, hx₀, fun a ha => by linear_combination hc a ha, ?_⟩
  set T := h.toFinset
  have hT : ∀ x, x ∈ T ↔ x ∈ S := fun x => h.mem_toFinset
  have hcard : S.ncard = T.card := Set.ncard_eq_toFinset_card S h
  have hinj : InjOn η S := fun a ha a' ha' he => by rw [hc a ha, hc a' ha', he]
  have hmul : ∀ a ∈ S, ∀ d ∈ S, η (a + η a * d) = η a * η d := fun a ha d hd => by
    have h2 := hc _ (s.maps a ha d hd)
    have h3 : x₀ * (η (a + η a * d) - η a * η d) = 0 := by
      linear_combination h2 - hc a ha - η a * hc d hd
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hx₀)
  have hpow : ∀ a ∈ S, η a ^ S.ncard = 1 := fun a ha => by
    have h2 : ∏ d ∈ T, η d = ∏ d ∈ T, (η a * η d) := by
      refine Finset.prod_bij' (fun d _ => (d - a) / η a) (fun d _ => a + η a * d) ?_ ?_ ?_ ?_ ?_
      · exact fun b hb => (hT _).2 (s.surj a ha b ((hT _).1 hb))
      · exact fun b hb => (hT _).2 (s.maps a ha b ((hT _).1 hb))
      · intro b _; have := s.ne ha; field_simp; ring
      · intro b _; have := s.ne ha; field_simp; ring
      · intro d hd
        rw [← hmul a ha _ (s.surj a ha d ((hT _).1 hd))]
        congr 1; have := s.ne ha; field_simp; ring
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h2
    have h3 : ∏ d ∈ T, η d ≠ 0 := Finset.prod_ne_zero_iff.2 fun d hd => s.ne ((hT d).1 hd)
    rw [hcard]
    exact mul_right_cancel₀ h3 (by rw [one_mul]; exact h2.symm)
  have hpos : 0 < S.ncard := by rw [hcard]; exact Finset.card_pos.2 ⟨0, (hT 0).2 s.zero⟩
  have hsub : T.image η ⊆ Polynomial.nthRootsFinset S.ncard (1 : ℂ) := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    exact (Polynomial.mem_nthRootsFinset hpos 1).2 (hpow a ((hT a).1 ha))
  have heq : T.image η = Polynomial.nthRootsFinset S.ncard (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj ((hT a).1 ha) ((hT b).1 hb) hab),
        ← hcard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  ext z
  constructor
  · intro hz
    exact ⟨η z, hpow z hz, by linear_combination hc z hz⟩
  · rintro ⟨ω, hω, rfl⟩
    have h2 : ω ∈ T.image η := heq ▸ (Polynomial.mem_nthRootsFinset hpos 1).2 hω
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
    have := hc a ((hT a).1 ha)
    rw [show x₀ - η a * x₀ = a by linear_combination -this]
    exact (hT a).1 ha

end Sym

/-! ## 7. Lemma A.2(c) along a sequence -/

/-- `F i → g` locally uniformly on the plane. -/
def ToFun {ι : Type*} (l : Filter ι) (F : ι → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℂ, ‖x‖ ≤ R → ‖F i x - g x‖ ≤ ε

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε R : ℝ}

/-- `Ψ⁻¹ ∘ f^m ∘ Ψ = Ψ⁻¹(b_m) + (ℓ_m/ℓ) T_m`. -/
lemma partial_eq (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) :
    PsiI B j 0 ((f c)^[m] (Psi B j 0 x)) = PsiI B j 0 (pt B m) + Dm B m * TT B j m x := by
  rw [← Psi_TT B hμ hj m x, Psi, PsiI, PsiI, lm_zero, lm]
  field_simp; ring

/-- If the mark of `b_m` is bounded, `|ℓ_m/ℓ|` is close to `1`. -/
lemma Good.ratio (g : Good B j L ε) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hcl : Closest B j) {m : ℕ}
    (hm : m ≤ p)
    (hR : ‖PsiI B j 0 (pt B m)‖ ≤ R) (hL : 4 * R + 10 ≤ L) :
    1 - 2 * ε ≤ ‖Dm B m‖⁻¹ ∧ ‖Dm B m‖⁻¹ ≤ 1 + 2 * ε := by
  have hR0 := (norm_nonneg _).trans hR
  have hl : 0 < ‖ell B j‖ := norm_pos_iff.2 g.ell_ne
  have hD : 0 < ‖Dm B m‖ := norm_pos_iff.2 (Dm_ne B g.mult_ne m)
  have hlm : ‖lm B j m‖ = ‖ell B j‖ * ‖Dm B m‖ := norm_mul _ _
  have hlm0 : 0 < ‖lm B j m‖ := by rw [hlm]; positivity
  have hinv : ‖Dm B m‖⁻¹ = ‖ell B j‖ / ‖lm B j m‖ := by rw [hlm]; field_simp
  have h1 : ‖ell B j‖ ≤ sp B m := by
    have hmem : pt B (m + j) ∈ pts B \ {pt B m} := ⟨pt_mem B _, pt_add_ne g.ell_ne m⟩
    refine (le_infDist ⟨_, hmem⟩).2 fun z ⟨hz, hz'⟩ => ?_
    rw [dist_comm, dist_eq_norm]
    exact hcl.sep hz (pt_mem B m) hz'
  have h2 : ‖Dm B m‖⁻¹ ≤ 1 + 2 * ε := by
    have h3 := (abs_le.1 (g.spacing hε hcl hm (by linarith))).2
    rw [hinv]
    have : ‖ell B j‖ / ‖lm B j m‖ ≤ sp B m / ‖lm B j m‖ := by gcongr
    linarith
  refine ⟨?_, h2⟩
  have h4 : ‖PsiI B j m (pt B 0)‖ ≤ 2 * R := by
    have : ‖PsiI B j m (pt B 0)‖ = ‖PsiI B j 0 (pt B m)‖ * ‖Dm B m‖⁻¹ := by
      rw [norm_PsiI, norm_PsiI, lm_zero, hlm, norm_sub_rev]; field_simp
    rw [this]
    have : ‖Dm B m‖⁻¹ ≤ 2 := by linarith
    calc _ ≤ R * 2 := by gcongr
      _ = _ := by ring
  have h5 : PsiI B j m (pt B 0) - PsiI B j m (pt B j) = -(ell B j / lm B j m) := by
    rw [PsiI_sub, ell]; ring
  have h6 : ‖PsiI B j m (pt B 0) - PsiI B j m (pt B j)‖ = ‖Dm B m‖⁻¹ := by
    rw [h5, norm_neg, norm_div, hinv]
  have h7 : ‖PsiI B j m (pt B j)‖ ≤ 2 * R + 2 := by
    have := norm_sub_le (PsiI B j m (pt B 0)) (PsiI B j m (pt B 0) - PsiI B j m (pt B j))
    rw [sub_sub_cancel, h6] at this; linarith
  rw [← h6]
  exact g.sep hε hcl hm (pt_mem B 0) (pt_mem B j) (fun h => g.ell_ne (by rw [ell, h, sub_self]))
    (by linarith) (by linarith)

end one

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n,
    Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- The marks `Ψ⁻¹(B)`. -/
noncomputable def marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m : ℕ) : Set ℂ :=
    PsiI B j m '' pts B

/-- The hypotheses under which (c) is proved: all disks are eventually good, `b_0, b_j` is a
closest pair, and the
marks converge to `S`. -/
structure Lim (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) (S : Set ℂ) : Prop where
  good : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in l, Good (B n) (j n) L ε
  closest : ∀ n, Closest (B n) (j n)
  closed : IsClosed S
  conv : LocConv l (fun n => marks (B n) (j n) 0) S

lemma Lim.mono {S : Set ℂ} (h : Lim l B j S) {l' : Filter ι} (hl : l' ≤ l) : Lim l' B j S :=
  ⟨fun L ε hε => hl (h.good L ε hε), h.closest, h.closed, fun R ε hε => hl (h.conv R ε hε)⟩

lemma marks_finite {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m : ℕ) : (marks B j m).Finite :=
  (pts_finite B).image _

lemma pt_mem_marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j m k : ℕ) : PsiI B j m (pt B k)
    ∈ marks B j m :=
  mem_image_of_mem _ (pt_mem B k)

/-- For every `a` in the limit set there are indices `m(a)`. -/
lemma Lim.exists_index {S : Set ℂ} (h : Lim l B j S) {a : ℂ} (ha : a ∈ S) :
    ∃ m : ι → ℕ, (∀ n, m n < p n) ∧ Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a)
        := by
  obtain ⟨x, hx, hxa⟩ := h.conv.exists_tendsto (fun _ => marks_finite _ _ _) (fun _ => ⟨_,
      pt_mem_marks _ _ _ 0⟩) ha
  have : ∀ n, ∃ m < p n, PsiI (B n) (j n) 0 (pt (B n) m) = x n := fun n => by
    obtain ⟨z, hz, hzx⟩ := hx n
    obtain ⟨m, hm, rfl⟩ := exists_pt (B n) hz
    exact ⟨m, hm, hzx⟩
  choose m hm hmx using this
  exact ⟨m, hm, by simpa only [hmx] using hxa⟩

lemma Lim.sep [l.NeBot] {S : Set ℂ} (h : Lim l B j S) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) :
    1 ≤ ‖a - b‖ := by
  obtain ⟨m, hm, hma⟩ := h.exists_index ha
  obtain ⟨k, hk, hkb⟩ := h.exists_index hb
  refine ge_of_tendsto (hma.sub hkb).norm ?_
  have h1 := (hma.sub hkb).eventually_ne (sub_ne_zero.2 hab)
  filter_upwards [h1, h.good 1 1 one_pos] with n hn g
  exact (h.closest n).marks g.ell_ne (pt_mem _ _) (pt_mem _ _) fun he => hn (by rw [he, sub_self])

lemma Lim.zero_mem [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : (0 : ℂ) ∈ S :=
  h.conv.mem h.closed (x := fun n => PsiI (B n) (j n) 0 (pt (B n) 0)) (Eventually.of_forall fun _
      => pt_mem_marks _ _ _ 0)
    (by simp only [PsiI_pt]; exact tendsto_const_nhds)

lemma PsiI_ptj {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} (hj : ell B j ≠ 0)
    : PsiI B j 0 (pt B j) = 1 := by
  rw [PsiI, lm_zero, ell]; exact div_self hj

lemma Lim.one_mem [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : (1 : ℂ) ∈ S :=
  h.conv.mem h.closed (x := fun n => PsiI (B n) (j n) 0 (pt (B n) (j n)))
    (Eventually.of_forall fun _ => pt_mem_marks _ _ _ _)
    (tendsto_const_nhds.congr' ((h.good 1 1 one_pos).mono fun _n g => (PsiI_ptj g.ell_ne).symm))

/-- `|(f^m)'(b_0)| → 1` if the marks of `b_m` stay bounded. -/
lemma Lim.norm_Dm {S : Set ℂ} (h : Lim l B j S) {m : ι → ℕ} (hm : ∀ᶠ n in l, m n ≤ p n) {R : ℝ}
    (hR : ∀ᶠ n in l, ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ R) : Tendsto (fun n => ‖Dm (B n)
        (m n)‖) l (𝓝 1) := by
  suffices H : Tendsto (fun n => ‖Dm (B n) (m n)‖⁻¹) l (𝓝 1) by simpa using H.inv₀ one_ne_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := min (ε / 4) (1 / 4)
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ ε / 4 := min_le_left _ _
  filter_upwards [h.good (4 * R + 10) ε' h0, hm, hR] with n g hn hRn
  have := g.ratio h0 (min_le_right _ _) (h.closest n) hn hRn le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [this.1, this.2]

/-- The partial returns converge once their derivatives at `0` do. -/
lemma Lim.toFun {S : Set ℂ} (h : Lim l B j S) {m : ι → ℕ} (hm : ∀ᶠ n in l, m n ≤ p n) {a η : ℂ}
    (ha : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a))
    (hη : Tendsto (fun n => Dm (B n) (m n)) l (𝓝 η)) :
    ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)))
        (fun x => a + η * x) := by
  intro R ε hε
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hq : 0 < ε / (3 * (R' + 1)) := by positivity
  have hq2 : 0 < ε / (3 * (‖η‖ + 1)) := by positivity
  filter_upwards [h.good R' _ hq2, hm, ha.eventually (ball_mem_nhds _ (show 0 < ε / 3 by
      positivity)),
    hη.eventually (ball_mem_nhds _ hq), hη.eventually (ball_mem_nhds _ one_pos)] with n g hn h1 h2
        h3 x hx
  have h1 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < ε / 3 := by rw [← dist_eq_norm]; exact h1
  have h2 : ‖Dm (B n) (m n) - η‖ < ε / (3 * (R' + 1)) := by rw [← dist_eq_norm]; exact h2
  have h3 : ‖Dm (B n) (m n) - η‖ < 1 := by rw [← dist_eq_norm]; exact h3
  have hxR : ‖x‖ ≤ R' := hx.trans (le_max_left _ _)
  have h4 := g.T_near (m n) hn x hxR
  have h5 : ‖Dm (B n) (m n)‖ ≤ ‖η‖ + 1 := by
    have := norm_add_le (Dm (B n) (m n) - η) η
    rw [sub_add_cancel] at this; linarith
  rw [partial_eq g.mult_ne g.ell_ne]
  have h6 : PsiI (B n) (j n) 0 (pt (B n) (m n)) + Dm (B n) (m n) * TT (B n) (j n) (m n)
      x - (a + η * x) =
      (PsiI (B n) (j n) 0 (pt (B n) (m n)) - a) + Dm (B n) (m n) * (TT (B n) (j n) (m n) x - x) +
        (Dm (B n) (m n) - η) * x := by ring
  rw [h6]
  have h7 : ‖Dm (B n) (m n) * (TT (B n) (j n) (m n) x - x)‖ ≤ ε / 3 := by
    rw [norm_mul]
    calc _ ≤ (‖η‖ + 1) * (ε / (3 * (‖η‖ + 1))) := by gcongr
      _ = ε / 3 := by field_simp
  have h8 : ‖(Dm (B n) (m n) - η) * x‖ ≤ ε / 3 := by
    rw [norm_mul]
    calc _ ≤ ε / (3 * (R' + 1)) * (R' + 1) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  exact norm_add₃_le.trans (by linarith)

lemma ToFun.tendsto {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ToFun l F g) (hg : Continuous g) {x : ι → ℂ}
    {a : ℂ}
    (hx : Tendsto x l (𝓝 a)) : Tendsto (fun n => F n (x n)) l (𝓝 (g a)) := by
  have h1 : Tendsto (fun n => g (x n)) l (𝓝 (g a)) := (hg.tendsto a).comp hx
  have h2 : Tendsto (fun n => F n (x n) - g (x n)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h (‖a‖ + 1) (ε / 2) (by positivity), hx.eventually (ball_mem_nhds a one_pos)]
        with n h3 h4
    have h4 : dist (x n) a < 1 := h4
    rw [dist_zero_right]
    refine (h3 _ ?_).trans_lt (by linarith)
    have := norm_add_le (x n - a) a
    rw [sub_add_cancel, ← dist_eq_norm] at this; linarith
  simpa using h2.add h1

/-- Along an ultrafilter the derivatives converge, and the limits have the algebraic structure
`Sym`. -/
theorem Lim.sym {𝒰 : Ultrafilter ι} {S : Set ℂ} (h : Lim (𝒰 : Filter ι) B j S) :
    ∃ η : ℂ → ℂ, Sym S η ∧ ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in 𝒰, m n < p n) →
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) → Tendsto (fun n => Dm (B n)
          (m n)) 𝒰 (𝓝 (η a)) := by
  have h1 : ∀ a ∈ S, ∃ m : ι → ℕ, (∀ n, m n < p n) ∧
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := fun a ha => h.exists_index
          ha
  choose! m hm hma using h1
  have hb : ∀ a, ∀ k : ι → ℕ, Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (k n))) 𝒰 (𝓝 a) →
      ∀ᶠ n in 𝒰, ‖PsiI (B n) (j n) 0 (pt (B n) (k n))‖ ≤ ‖a‖ + 1 := fun a k hk =>
    (hk.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hn.le
  have h2 : ∀ a ∈ S, ∃ η, Tendsto (fun n => Dm (B n) (m a n)) 𝒰 (𝓝 η) ∧ ‖η‖ = 1 := fun a ha => by
    have h3 := h.norm_Dm (m := m a) (Eventually.of_forall fun n => (hm a ha n).le)
        (hb a _ (hma a ha))
    obtain ⟨η, hη, -⟩ := exists_lim (𝒰 := 𝒰) (B := 2) (h3.eventually_le_const one_lt_two)
    exact ⟨η, hη, tendsto_nhds_unique hη.norm h3⟩
  choose! η hη hη1 using h2
  have hW : ∀ a ∈ S, ToFun 𝒰 (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m a n] (Psi (B n) (j n)
      0 x)))
      (fun x => a + η a * x) := fun a ha =>
    h.toFun (Eventually.of_forall fun n => (hm a ha n).le) (hma a ha) (hη a ha)
  have hsum : ∀ a ∈ S, ∀ b ∈ S, Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m b n + m a n)))
      𝒰 (𝓝 (a + η a * b)) :=
    fun a ha b hb => by
      refine ((hW a ha).tendsto (by fun_prop) (hma b hb)).congr' ?_
      filter_upwards [h.good 1 1 one_pos] with n g
      rw [Psi_PsiI _ g.mult_ne g.ell_ne, iter_pt]
  have hne : ∀ a ∈ S, η a ≠ 0 := fun a ha => norm_pos_iff.1 (by rw [hη1 a ha]; exact one_pos)
  refine ⟨η, ⟨h.zero_mem, h.one_mem, fun a ha b hb => h.sep ha hb, hη1, fun a ha b hb => ?_,
      fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩, fun a ha k hk hka => ?_⟩
  · have := hsum b hb a ha
    simp only [add_comm (m a _)] at this
    exact tendsto_nhds_unique (hsum a ha b hb) this
  · exact h.conv.mem h.closed (Eventually.of_forall fun n => pt_mem_marks _ _ _ _) (hsum a ha b hb)
  · -- the point of the cycle that `f^{m(a)}` maps to `b_{m(b)}`
    have h3 : Tendsto (fun n => PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) 𝒰 (𝓝 ((b - a) / η a))
        := by
      refine (((hma b hb).sub (hma a ha)).div (hη a ha) (hne a ha)).congr' ?_
      filter_upwards [h.good 1 1 one_pos] with n g
      have h4 := Dm_ne (B n) g.mult_ne (m a n)
      have h5 := g.ell_ne
      rw [Pi.div_apply, PsiI_sub, lm_zero, PsiI, lm]; field_simp
    have h4 : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x ∈ marks (B n) (j n) 0,
        ‖x - PsiI (B n) (j n) (m a n) (pt (B n) (m b n))‖ ≤ ε := fun ε hε => by
      filter_upwards [h.good (2 * (‖(b - a) / η a‖ + 1) + 3 * ε) ε hε,
        h3.norm.eventually_lt_const (lt_add_one _)] with n g h5
      obtain ⟨w, hw, -, -, h6⟩ := g.exists_mark hε (hm a ha n).le (pt_mem (B n) (m b n))
          (by linarith)
      exact ⟨_, mem_image_of_mem _ hw, h6⟩
    rw [← h.closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, ⟨x, hx, h5⟩, h6, h7⟩ := ((h4 (min (ε / 4) 1) (by positivity)).and ((h3.eventually
        (ball_mem_nhds _
      (show 0 < min (ε / 4) 1 by positivity))).and (h.conv (‖(b - a) / η a‖ + 2) (ε / 4)
          (by positivity)))).exists
    have h6 : dist (PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) ((b - a) / η a) < min (ε / 4)
        1 := h6
    rw [← dist_eq_norm] at h5
    have h8 := dist_triangle x (PsiI (B n) (j n) (m a n) (pt (B n) (m b n))) ((b - a) / η a)
    have h9 := min_le_left (ε / 4) 1
    have h10 := min_le_right (ε / 4) 1
    obtain ⟨y, hy, hxy⟩ := h7.1 x hx (by
      have := norm_add_le (x - (b - a) / η a) ((b - a) / η a)
      rw [sub_add_cancel, ← dist_eq_norm] at this; linarith)
    rw [← dist_eq_norm] at hxy
    refine ⟨y, hy, ?_⟩
    have := dist_triangle_left ((b - a) / η a) y x
    linarith
  · refine (hη a ha).congr' ?_
    have h3 := ((hma a ha).sub hka).norm
    rw [sub_self, norm_zero] at h3
    filter_upwards [h3.eventually_lt_const one_pos, hk, h.good 1 1 one_pos] with n h4 h5 g
    by_cases he : pt (B n) (m a n) = pt (B n) (k n)
    · rw [pt_inj (B n) (hm a ha n) h5 he]
    · exact absurd h4 (not_lt.2 ((h.closest n).marks g.ell_ne (pt_mem _ _) (pt_mem _ _) he))

end seq

/-! ## 8. The conclusions of Lemma A.2 -/

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)] {B : ∀ n,
    Cycle (c n) (p n)}
  {j : ι → ℕ}

/-- **Lemma A.2(b)**, as a property of the sequence. The index `m + m'` is reduced modulo `p`. -/
structure PartB (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) : Prop where
  /-- `|ℓ_m| / s_m → 1` uniformly in `m`. -/
  spacing : ∀ ε > 0, ∀ᶠ n in l, ∀ m < p n, |‖lm (B n) (j n) m‖ / sp (B n) m - 1| ≤ ε
  /-- `Ψ_{m+m'}⁻¹ ∘ f^{m'} ∘ Ψ_m → id` locally uniformly on the plane, uniformly in `m` and `m'`. -/
  toId : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ m < p n, ∀ m', 1 ≤ m' → m' ≤ p n → ∀ x : ℂ, ‖x‖ ≤ R →
    ‖PsiI (B n) (j n) ((m + m') % p n) ((f (c n))^[m'] (Psi (B n) (j n) m x)) - x‖ ≤ ε
  /-- `f^{m'}` is univalent on `D(b_m, R s_m)`. -/
  univalent : ∀ R : ℝ, ∀ᶠ n in l, ∀ m < p n, ∀ m', 1 ≤ m' → m' ≤ p n →
    InjOn (f (c n))^[m'] (ball (pt (B n) m) (R * sp (B n) m))

theorem partB (hg : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in l, Good (B n) (j n) L ε) (hcl : ∀ n, Closest (B n)
    (j n)) :
    PartB l B j where
  spacing ε hε := by
    set ε' := min (ε / 4) (1 / 4)
    have h0 : 0 < ε' := by positivity
    have h1 : ε' ≤ ε / 4 := min_le_left _ _
    have h2 : ε' ≤ 1 / 4 := min_le_right _ _
    filter_upwards [hg 3 ε' h0] with n g m hm
    have h3 := abs_le.1 (g.spacing h0 (hcl n) hm.le (by linarith))
    have hl : 0 < ‖lm (B n) (j n) m‖ := norm_pos_iff.2 (lm_ne _ g.mult_ne g.ell_ne m)
    set q := sp (B n) m / ‖lm (B n) (j n) m‖ with hq
    have hq0 : 1 / 2 ≤ q := by linarith [h3.1]
    have h4 : ‖lm (B n) (j n) m‖ / sp (B n) m = q⁻¹ := by rw [hq, inv_div]
    have hq1 : 0 < q := by linarith
    have h5 : q⁻¹ - 1 = (1 - q) / q := by field_simp
    rw [h4, h5, abs_div, abs_of_pos hq1, div_le_iff₀ hq1, abs_sub_comm]
    have := abs_le.2 h3
    nlinarith
  toId R ε hε := by
    filter_upwards [hg (2 * R + 3 * (ε / 3)) (ε / 3) (by positivity)] with n g m hm m' _ hm' x hx
    exact (g.step (by positivity) hm hm' (by linarith)).trans (by linarith)
  univalent R := by
    filter_upwards [hg (4 * max R 0 + 4 * (1 / 4) + 2) (1 / 4) (by norm_num)] with n g m hm m' _ hm'
    exact (g.univalent (by norm_num) le_rfl (hcl n) hm hm' (le_max_right R 0) le_rfl).mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right (le_max_left _ _) infDist_nonneg))

/-- **Lemma A.2(c)**, as a property of a (sub)sequence and the limit set `S = B_*`, with `g_a(x) =
a + η_a x`. -/
structure PartC (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) (j : ι → ℕ) (S : Set ℂ) (η : ℂ → ℂ)
    : Prop where
  closed : IsClosed S
  zero : (0 : ℂ) ∈ S
  one : (1 : ℂ) ∈ S
  /-- mutual distances at least `1`; in particular `S` is discrete -/
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a - b‖
  /-- `Ψ_m⁻¹(B) → S` locally, uniformly in `m` -/
  conv : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ m < p n,
    (∀ x ∈ PsiI (B n) (j n) m '' pts (B n), ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε) ∧
      ∀ y ∈ S, ‖y‖ ≤ R → ∃ x ∈ PsiI (B n) (j n) m '' pts (B n), ‖x - y‖ ≤ ε
  /-- the index `m(a)` -/
  index : ∀ a ∈ S, ∀ᶠ n in l, ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2
  norm : ∀ a ∈ S, ‖η a‖ = 1
  /-- `Ψ⁻¹ ∘ f^{m(a)} ∘ Ψ → g_a` -/
  limit : ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in l, m n < p n) →
    Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a) →
    ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)))
        (fun x => a + η a * x)
  comm : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a + η a * (b + η b * x) = b + η b * (a + η a * x)
  onto : ∀ a ∈ S, (fun x => a + η a * x) '' S = S
  /-- if `S` is infinite, `g_a` is the translation by `a` -/
  infinite : S.Infinite → ∀ a ∈ S, η a = 1
  /-- if `S` is finite, it is a regular polygon, and `g_a` fixes its center (and takes `0` to `a`)
  -/
  finite : S.Finite → ∃ x₀ : ℂ, x₀ ≠ 0 ∧ (∀ a ∈ S, a + η a * x₀ = x₀) ∧
    S = {z | ∃ ω : ℂ, ω ^ S.ncard = 1 ∧ z = x₀ - ω * x₀}
  /-- the last statement of (c) -/
  general : ∀ a ∈ S, ∀ m m' : ι → ℕ, (∀ᶠ n in l, m n < p n) → (∀ᶠ n in l, m' n < p n) →
    Tendsto (fun n => PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))) l (𝓝 a) →
    Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n))) l (𝓝 a) ∧
    ToFun l (fun n x => PsiI (B n) (j n) (m n) ((f (c n))^[m' n] (Psi (B n) (j n) (m n) x)))
        (fun x => a + η a * x)

lemma toFun_iff_ultrafilter {F : ι → ℂ → ℂ} {g : ℂ → ℂ} :
    ToFun l F g ↔ ∀ 𝒰 : Ultrafilter ι, ↑𝒰 ≤ l → ToFun (𝒰 : Filter ι) F g :=
  ⟨fun h _ h𝒰 R ε hε => h𝒰 (h R ε hε), fun h R ε hε => mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => h 𝒰 h𝒰 R
      ε hε⟩

/-- Lemma A.2(c), once the marks converge. No further subsequence is needed: `η` is `etaOf S`. -/
theorem partC [l.NeBot] {S : Set ℂ} (h : Lim l B j S) : PartC l B j S (etaOf S) := by
  obtain ⟨𝒰₀, h𝒰₀⟩ := Ultrafilter.exists_le l
  obtain ⟨η₀, s₀, -⟩ := (h.mono h𝒰₀).sym
  have hs : Sym S (etaOf S) :=
    ⟨s₀.zero, s₀.one, s₀.sep, fun a ha => by rw [← s₀.eta_eq ha]; exact s₀.norm a ha,
      fun a ha b hb => by rw [← s₀.eta_eq ha, ← s₀.eta_eq hb]; exact s₀.comm a ha b hb,
      fun a ha b hb => by rw [← s₀.eta_eq ha]; exact s₀.maps a ha b hb,
      fun a ha b hb => by rw [← s₀.eta_eq ha]; exact s₀.surj a ha b hb⟩
  have hlim : ∀ a ∈ S, ∀ m : ι → ℕ, (∀ᶠ n in l, m n < p n) →
      Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) l (𝓝 a) →
      ToFun l (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)))
        (fun x => a + etaOf S a * x) := fun a ha m hm hma => by
    refine toFun_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    obtain ⟨η, s, hη⟩ := (h.mono h𝒰).sym
    rw [← s.eta_eq ha]
    exact (h.mono h𝒰).toFun (h𝒰 (hm.mono fun n hn => hn.le)) (hma.mono_left h𝒰)
      (hη a ha m (h𝒰 hm) (hma.mono_left h𝒰))
  refine ⟨h.closed, s₀.zero, s₀.one, s₀.sep, fun R ε hε => ?_, fun a ha => ?_, hs.norm, hlim,
      fun a ha b hb x => ?_,
    fun a ha => ?_, fun hi a ha => hs.translation hi ha, fun hf => hs.polygon hf,
        fun a ha m m' hm hm' hma => ?_⟩
  · filter_upwards [h.conv (R + ε) (ε / 2) (by positivity), h.good (2 * |R| + 3 * ε) (ε / 2)
      (by positivity)]
      with n h1 g m hm
    refine ⟨?_, fun y hy hyR => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzR
      obtain ⟨w, hw, -, -, h2⟩ := g.exists_mark (by positivity) hm.le hz (by
          linarith [le_abs_self R])
      obtain ⟨y, hy, h3⟩ := h1.1 _ (mem_image_of_mem _ hw) (by
        have := norm_add_le (PsiI (B n) (j n) 0 w - PsiI (B n) (j n) m z) (PsiI (B n) (j n) m z)
        rw [sub_add_cancel] at this; linarith)
      refine ⟨y, hy, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) m z) (PsiI (B n) (j n) 0 w) y
      rw [norm_sub_rev (PsiI (B n) (j n) m z) (PsiI (B n) (j n) 0 w)] at this; linarith
    · obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := h1.2 y hy (by linarith)
      refine ⟨_, mem_image_of_mem _ (iter_mem hw m), ?_⟩
      rw [← TT_mark g]
      have h4 := g.T_near m hm.le (PsiI (B n) (j n) 0 w) (by
        have := norm_add_le (PsiI (B n) (j n) 0 w - y) y
        rw [sub_add_cancel] at this; linarith [le_abs_self R, abs_nonneg R])
      have := norm_sub_le_norm_sub_add_norm_sub (TT (B n) (j n) m (PsiI (B n) (j n) 0 w))
          (PsiI (B n) (j n) 0 w) y
      linarith
  · obtain ⟨m, hm, hma⟩ := h.exists_index ha
    filter_upwards [hma.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num)),
        h.good 1 1 one_pos] with n h1 g
    have h1 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n)) - a‖ < 1 / 2 := by rw [← dist_eq_norm]; exact h1
    refine ⟨m n, ⟨hm n, h1⟩, fun k ⟨hk, h2⟩ => ?_⟩
    by_contra hne
    have h3 := (h.closest n).marks g.ell_ne (pt_mem _ k) (pt_mem _ (m n)) fun he => hne (pt_inj _
        hk (hm n) he)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 (pt (B n) k)) a (PsiI (B n)
        (j n) 0 (pt (B n) (m n)))
    rw [norm_sub_rev a] at h4; linarith
  · linear_combination hs.comm a ha b hb
  · ext y
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hs.maps a ha b hb
    · intro hy
      refine ⟨_, hs.surj a ha y hy, ?_⟩
      have := hs.ne ha
      field_simp; ring
  · have key : ∀ ε > 0, ∀ᶠ n in l, ‖PsiI (B n) (j n) 0 (pt (B n) (m' n)) -
        PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))‖ ≤ ε := fun ε hε => by
      filter_upwards [h.good (2 * (‖a‖ + 1) + 3 * ε) ε hε, hm, hm', hma.norm.eventually_lt_const
          (lt_add_one _)]
        with n g h1 h2 h3
      obtain ⟨w, hw, hwm, -, h4⟩ := g.exists_mark hε h1.le (pt_mem (B n) (m n + m' n)) (by linarith)
      obtain ⟨k, hk, rfl⟩ := exists_pt _ hw
      rw [iter_pt, pt_eq_iff, Nat.ModEq.symm (Nat.ModEq.refl _)] at hwm
      have h5 : k = m' n := by
        have h6 : m n + k ≡ m n + m' n [MOD p n] := by rw [Nat.ModEq, ← hwm, add_comm]
        have h7 := Nat.ModEq.add_left_cancel' _ h6
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h2] at h7
      rwa [h5] at h4
    have h0 : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n))) l (𝓝 a) := by
      have h1 : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m' n)) -
          PsiI (B n) (j n) (m n) (pt (B n) (m n + m' n))) l (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [key (ε / 2) (by positivity)] with n hn
        rw [dist_zero_right]; linarith
      simpa using h1.add hma
    refine ⟨h0, fun R ε hε => ?_⟩
    set R' := max R 0
    set η := etaOf S a
    have hη : ‖η‖ = 1 := hs.norm a ha
    have h1 := hlim a ha m' hm' h0
    filter_upwards [h1 (R' + 1) (min (ε / 3) 1) (by positivity), h.good (2 * R' + ‖a‖ + 5)
        (min (ε / 3) 1) (by positivity),
      hm] with n h2 g h3 y hy
    have e1 := min_le_left (ε / 3) 1
    have e2 := min_le_right (ε / 3) 1
    have e3 : 0 < min (ε / 3) 1 := by positivity
    have hyR : ‖y‖ ≤ R' := hy.trans (le_max_left _ _)
    have ha0 := norm_nonneg a
    obtain ⟨x, hx, hxy⟩ := g.surj e3 h3.le (y := y) (by linarith)
    have hx1 : ‖x‖ ≤ R' + 1 := by
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this; linarith
    set W := PsiI (B n) (j n) 0 ((f (c n))^[m' n] (Psi (B n) (j n) 0 x)) with hW
    have h4 : (f (c n))^[m' n] (Psi (B n) (j n) (m n) y) = (f (c n))^[m n] (Psi (B n) (j n) 0 W)
        := by
      rw [← hx, Psi_TT _ g.mult_ne g.ell_ne, hW, Psi_PsiI _ g.mult_ne g.ell_ne, ←
          Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm]
    have h5 := h2 x hx1
    have h6 : ‖a + η * x‖ ≤ ‖a‖ + (R' + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hη, one_mul]; gcongr
    have h7 : ‖W‖ ≤ 2 * R' + ‖a‖ + 5 := by
      have := norm_add_le (W - (a + η * x)) (a + η * x)
      rw [sub_add_cancel] at this
      linarith [le_max_right R 0]
    have h8 := g.T_near (m n) h3.le W h7
    rw [h4]
    change ‖TT (B n) (j n) (m n) W - _‖ ≤ ε
    have h9 : TT (B n) (j n) (m n) W - (a + η * y) = (TT (B n) (j n) (m n) W - W)
        + (W - (a + η * x)) + η * (x - y) := by
      ring
    rw [h9]
    have h10 : ‖η * (x - y)‖ ≤ ε / 3 := by rw [norm_mul, hη, one_mul]; linarith
    exact norm_add₃_le.trans (by linarith)

end seq

/-! ## 9. Cusp charts: what is taken from Sections 2 and 3 of the nearly-neutral paper -/

/-- The spacing of `e` in the finite set `E`. -/
noncomputable def esp (E : Finset ℂ) (e : ℂ) : ℝ := infDist e ((E : Set ℂ) \ {e})

/-- **Hyperbolic geometry of the planes `ℂ \ E`**, `E` finite with at least two points (Appendix
A.1;
[Jas26d, 2.1]). `χ E e` is the cusp chart at `e ∈ E` on the unit disk and `lam E` the density of
the hyperbolic
metric. A structure of this kind is constructed in `cuspTheory` from `Cusp.Uniformization`. -/
structure CuspTheory where
  /-- The cusp chart for each marked puncture of the finitely punctured plane. -/
  χ : Finset ℂ → ℂ → ℂ → ℂ
  /-- The hyperbolic metric density of the complement of the punctures. -/
  lam : Finset ℂ → ℂ → ℝ
  /-- the cusp chart is holomorphic on the unit disk and takes the value `e` at `0` -/
  diff : ∀ E e, 2 ≤ E.card → e ∈ E → DifferentiableOn ℂ (χ E e) (ball 0 1)
  zero : ∀ E e, 2 ≤ E.card → e ∈ E → χ E e 0 = e
  /-- it maps the punctured disk into `ℂ \ E` ... -/
  omits : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → χ E e t ∉ E
  /-- ... and is a covering there: inverse branches exist on every disk in `ℂ \ E` (monodromy
  theorem) -/
  lift : ∀ (E : Finset ℂ) (e : ℂ), 2 ≤ E.card → e ∈ E → ∀ (x : ℂ) (r : ℝ), Disjoint (ball x r)
      (E : Set ℂ) →
    ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → χ E e t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x
        r) ∧
      MapsTo σ (ball x r) (ball 0 1) ∧ σ (χ E e t) = t ∧ ∀ y ∈ ball x r, χ E e (σ y) = y
  deriv_ne : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, deriv (χ E e) t ≠ 0
  /-- the inclusion of `ℂ \ E'` into `ℂ \ E` lifts, so the cusp radius decreases (Schwarz's lemma)
  -/
  mono : ∀ E E' e, 2 ≤ E.card → e ∈ E → E ⊆ E' → ‖deriv (χ E' e) 0‖ ≤ ‖deriv (χ E e) 0‖
  lam_nonneg : ∀ E z, 0 ≤ lam E z
  lam_cont : ∀ E, 2 ≤ E.card → ContinuousOn (lam E) (E : Set ℂ)ᶜ
  /-- the cusp chart is a local isometry from the metric `|dt| / (|t| log(1/|t|))` -/
  isometry : ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
    lam E (χ E e t) * ‖deriv (χ E e) t‖ = 1 / (‖t‖ * Real.log (1 / ‖t‖))
  /-- Gauss-Bonnet: the area is `2π(#E - 1)` -/
  area : ∀ E : Finset ℂ, 2 ≤ E.card →
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam E z ^ 2) = ENNReal.ofReal (2 * π * (E.card - 1))

namespace CuspTheory
variable (T : CuspTheory)

/-- The cusp radius `R_e^E`. -/
noncomputable def R (E : Finset ℂ) (e : ℂ) : ℝ := ‖deriv (T.χ E e) 0‖

/-- The cost `C_e(V) = log(R_e^E / R_e^{E ∪ V})`; here `E' = E ∪ V`. -/
noncomputable def cost (E E' : Finset ℂ) (e : ℂ) : ℝ := Real.log (T.R E e / T.R E' e)

variable {T}
lemma R_pos {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : 0 < T.R E e :=
  norm_pos_iff.2 (T.deriv_ne E e hE he 0 (mem_ball_self one_pos))

lemma R_mono {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E')
    : T.R E' e ≤ T.R E e :=
  T.mono E E' e hE he h

lemma cost_nonneg {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E')
    : 0 ≤ T.cost E E' e :=
  Real.log_nonneg ((one_le_div (R_pos (hE.trans (Finset.card_le_card h)) (h he))).2 (R_mono hE he
      h))

lemma R_eq_cost {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (h : E ⊆ E') :
    T.R E e = T.R E' e * Real.exp (T.cost E E' e) := by
  have h1 : 0 < T.R E' e := R_pos (hE.trans (Finset.card_le_card h)) (h he)
  rw [cost, Real.exp_log (div_pos (R_pos hE he) h1), mul_div_cancel₀ _ h1.ne']

end CuspTheory

open Classical in
/-- The full preimage `f⁻¹(E)`. -/
noncomputable def preim (c : ℂ) (E : Finset ℂ) : Finset ℂ :=
  E.image (Quad.rt c) ∪ E.image fun z => -Quad.rt c z

lemma mem_preim {c : ℂ} {E : Finset ℂ} {z : ℂ} : z ∈ preim c E ↔ f c z ∈ E := by
  classical
  simp only [preim, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rwa [Quad.f_eq, Quad.rt_sq, sub_add_cancel]
    · rwa [Quad.f_eq, neg_sq, Quad.rt_sq, sub_add_cancel]
  · intro h
    rcases Quad.rt_cases (rfl : f c z = f c z) with h1 | h1
    · exact Or.inl ⟨_, h, h1⟩
    · exact Or.inr ⟨_, h, by rw [h1, neg_neg]⟩

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

open Classical in
/-- The cycle as a finite set. -/
noncomputable def bfin : Finset ℂ := Finset.univ.image B.b

lemma mem_bfin {z : ℂ} : z ∈ bfin B ↔ z ∈ pts B := by simp [bfin, pts]

lemma coe_bfin : (bfin B : Set ℂ) = pts B := by ext; exact mem_bfin B

lemma card_bfin : (bfin B).card = p := by
  classical
  rw [bfin, Finset.card_image_of_injective _ B.inj, Finset.card_univ, ZMod.card]

lemma esp_bfin (m : ℕ) : esp (bfin B) (pt B m) = sp B m := by rw [esp, sp, coe_bfin]

/-- `L ≤ K`, where `L` is the ratio of the two smallest moduli of points of `B`, counted with
multiplicity. -/
def RatioLe (K : ℝ) : Prop := ∃ i k, i ≠ k ∧ (∀ m, ‖B.b i‖ ≤ ‖B.b m‖) ∧ ‖B.b k‖ ≤ K * ‖B.b i‖

/-- **Transport along `B`** with constants `ρ₀`, `C` (Appendix A.1). -/
structure Transport (ρ₀ C : ℝ) : Prop where
  inj : ∀ m l, 1 ≤ l → l ≤ p → InjOn (f c)^[l] (ball (pt B m) (ρ₀ * sp B m))
  bound : ∀ m l, 1 ≤ l → l ≤ p → ∀ z ∈ ball (pt B m) (ρ₀ * sp B m),
    (f c)^[l] z ∈ ball (pt B (m + l)) (sp B (m + l) / 3) ∧
    C⁻¹ * (‖z - pt B m‖ / sp B m) ≤ ‖(f c)^[l] z - pt B (m + l)‖ / sp B (m + l) ∧
    ‖(f c)^[l] z - pt B (m + l)‖ / sp B (m + l) ≤ C * (‖z - pt B m‖ / sp B m)
  back : ∀ m l, 1 ≤ l → l ≤ p → ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball (pt B (m + l))
      (ρ₀ * sp B (m + l))) ∧
    InjOn J (ball (pt B (m + l)) (ρ₀ * sp B (m + l))) ∧ J (pt B (m + l)) = pt B m ∧
    ∀ w ∈ ball (pt B (m + l)) (ρ₀ * sp B (m + l)), (f c)^[l] (J w) = w ∧ J w ∈ ball (pt B m)
        (sp B m / 3) ∧
      C⁻¹ * (‖w - pt B (m + l)‖ / sp B (m + l)) ≤ ‖J w - pt B m‖ / sp B m ∧
      ‖J w - pt B m‖ / sp B m ≤ C * (‖w - pt B (m + l)‖ / sp B (m + l))

/-- Condition (A.4), with the size bound on `Y`: `Y ⊇ B`, `#Y ≤ 2p` and `f(Y) ∪ {c} ⊆ Y ∪ {v}`. -/
structure Adds (Y : Finset ℂ) (v : ℂ) : Prop where
  sub : bfin B ⊆ Y
  card : Y.card ≤ 2 * p
  inv : ∀ y ∈ Y, f c y = v ∨ f c y ∈ Y
  crit : c = v ∨ c ∈ Y

/-- `dist(b_m, Y \ B) ≥ ε s_m` for at least one `m`. -/
def Apart (Y : Finset ℂ) (ε : ℝ) : Prop := ∃ m, ∀ y ∈ Y, y ∉ pts B → ε * sp B m ≤ ‖y - pt B m‖

end one

open Classical in
/-- **The results of [Jas26d, Sections 2 and 3] that are used**, for `d = 2`, stated for the cusp
charts of `T`. The
statements of 3.2 and 3.4 are given there for sequences; here they are in the equivalent form with
`ε`. This is not a
hypothesis of the main theorems: it is proved in `cuspLemmas` from `MLC/Cusps.lean`. -/
structure CuspLemmas (T : CuspTheory) : Prop where
  /-- Lemma 2.1(a), (b) -/
  l21 : ∃ C₀ u : ℝ, 1 ≤ C₀ ∧ 0 < u ∧ u < 1 ∧ ∀ E e, 2 ≤ E.card → e ∈ E →
    esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e ∧ InjOn (T.χ E e) (ball 0 u) ∧
      MapsTo (T.χ E e) (ball 0 u) (ball e (esp E e / 3))
  /-- Lemma 2.2, (2.2): the cost of one point `v`; `e'` is a point of `E` nearest to `v` -/
  l22 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (E : Finset ℂ) (v e' : ℂ), 2 ≤ E.card → v ∉ E → e' ∈ E → (∀ e ∈ E,
      ‖v - e'‖ ≤ ‖v - e‖) →
    ∑ e ∈ E.erase e', T.cost E (insert v E) e ≤ C₁ ∧
    T.cost E (insert v E) e' ≤ max 0 (Real.log (esp E e' / ‖v - e'‖)) + C₁
  /-- Lemma 2.3 -/
  l23 : ∀ a : ℝ, 0 < a → a < 1 → ∃ C k : ℝ, 1 ≤ C ∧ 0 < k ∧ ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t : ℂ,
      ‖t‖ ≤ a →
    ‖T.χ E e t - e‖ ≤ C * esp E e ∧ ∀ e' ∈ E, e' ≠ e → k * ‖e - e'‖ ≤ ‖T.χ E e t - e'‖
  /-- the first identity of (2.3), at any point `z ≠ 0` with `f(z) ∈ E`, `c ∈ E` ((2.3) has it at
  the points of the
  cycle; the proof of Proposition 4.4 uses it along the critical orbit) -/
  cover : ∀ (c : ℂ) (E : Finset ℂ), 2 ≤ E.card → c ∈ E → ∀ z, z ≠ 0 → f c z ∈ E →
    ‖2 * z‖ * T.R (preim c E) z = T.R E (f c z)
  /-- the same at the critical point, where the local degree is `2` (proof of Proposition 4.4) -/
  cover_zero : ∀ (c : ℂ) (E : Finset ℂ), 2 ≤ E.card → c ∈ E → T.R (preim c E) 0 ^ 2 = T.R E c
  /-- Lemma 2.4(b) with (2.3): the bound (A.3) for the costs of `c` and of the full preimage,
  relative to `B` -/
  l24 : ∃ C₂ : ℝ, ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p) (K : ℝ), 2 ≤ p → B.mult ≠ 0 → 1 ≤ K
      → RatioLe B K →
    ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 4 * Real.log K
          + 2 * C₂
  /-- Lemma 2.5 with (2.4): transport along `B` -/
  l25 : ∀ K : ℝ, 1 ≤ K → ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 3 ∧ 1 ≤ C ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p]
      (B : Cycle c p),
    2 ≤ p → B.mult ≠ 0 → ‖B.mult‖ ≤ 2 → RatioLe B K → Transport B ρ₀ C
  /-- Proposition 3.2: a point that is unseen from `S` has small total cost at `S` -/
  p32 : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (E S : Finset ℂ) (v : ℂ), 2 ≤ E.card → S ⊆ E →
      v ∉ E →
    (∀ e ∈ S, ∀ t : ℂ, ‖t‖ < a → T.χ E e t ≠ v) → ∑ e ∈ S, T.cost E (insert v E) e ≤ ε
  /-- Proposition 3.4: if the costs vanish, the iterates are close to rotations in the cusp charts
  -/
  p34 : ∀ h ε : ℝ, 0 < h → h < 1 → 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p]
      (B : Cycle c p)
    (E E' : Finset ℂ), 2 ≤ p → |‖B.mult‖ - 1| < τ → bfin B ⊆ E → E ⊆ E' → c ∈ E' → (∀ e ∈ E,
        f c e ∈ E') →
    ∑ i, T.cost E E' (B.b i) ≤ τ → ∀ m l, 1 ≤ l → l ≤ p → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (f c)^[l] (T.χ E (pt B m) t) = T.χ E (pt B (m + l)) (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = p → ζ = B.mult / ‖B.mult‖)

/-! ## 10. The two cases -/

/-- The conclusion of the first case for one member. -/
def FirstAt (T : CuspTheory) {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (ε ε' : ℝ) : Prop :=
  ∀ (Y : Finset ℂ) (v : ℂ), Adds B Y v → Apart B Y ε → v ∉ Y ∧ ∃ m, ∃ t : ℂ, ‖t‖ ≤ 1 - ε' ∧ T.χ Y
      (pt B m) t = v

section seq
variable {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → ℕ} [∀ n, NeZero (p n)]

/-- **First case.** -/
def FirstCase (T : CuspTheory) (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) : Prop :=
  ∀ ε > 0, ∃ ε' > 0, ε' < 1 ∧ ∀ᶠ n in l, FirstAt T (B n) ε ε'

/-- **Second case.** -/
def SecondCase (T : CuspTheory) (l : Filter ι) (B : ∀ n, Cycle (c n) (p n)) : Prop :=
  ∃ ε > 0, ∃ (Y : ι → Finset ℂ) (v : ι → ℂ), (∀ᶠ n in l, Adds (B n) (Y n) (v n) ∧ Apart (B n)
      (Y n) ε) ∧
    ((∀ᶠ n in l, v n ∈ Y n) ∨ (∀ᶠ n in l, v n ∉ Y n) ∧
      ∀ a < 1, ∀ᶠ n in l, ∀ m, ∀ t : ℂ, ‖t‖ < a → T.χ (Y n) (pt (B n) m) t ≠ v n)

end seq

/-- **The case distinction, with the diagonal choice.** Along every ultrafilter on `ℕ` that
contains the tails, one
of the two cases holds. -/
theorem first_or_second (T : CuspTheory) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {c : ℕ → ℂ} {p : ℕ → ℕ}
    [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n)) : FirstCase T 𝒰 B ∨ SecondCase T 𝒰 B := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold FirstCase at h1
  push Not at h1
  obtain ⟨ε, hε, h1⟩ := h1
  -- the members for which the conclusion fails with `ε' = 1/(q+2)`
  let bad : ℕ → ℕ → Finset ℂ → ℂ → Prop := fun q n Y v => Adds (B n) Y v ∧ Apart (B n) Y ε ∧
    (v ∈ Y ∨ ∀ m, ∀ t : ℂ, ‖t‖ ≤ 1 - 1 / ((q : ℝ) + 2) → T.χ Y (pt (B n) m) t ≠ v)
  have hA : ∀ q : ℕ, ∀ᶠ n in 𝒰, ∃ Y v, bad q n Y v := fun q => by
    have hq : (0 : ℝ) < 1 / ((q : ℝ) + 2) := by positivity
    have hq1 : 1 / ((q : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    have h3 := h1 _ hq hq1
    filter_upwards [h3] with n hn
    unfold FirstAt at hn
    push Not at hn
    obtain ⟨Y, v, h4, h5, h6⟩ := hn
    refine ⟨Y, v, h4, h5, ?_⟩
    by_cases hv : v ∈ Y
    · exact Or.inl hv
    · exact Or.inr (h6 hv)
  have hanti : ∀ q q' n Y v, q ≤ q' → bad q' n Y v → bad q n Y v := fun q q' n Y v hq ⟨h3, h4, h5⟩
      => by
    refine ⟨h3, h4, h5.imp_right fun h6 m t ht => h6 m t (ht.trans ?_)⟩
    have : (q : ℝ) ≤ q' := by exact_mod_cast hq
    gcongr
  -- the diagonal choice
  let Q : ℕ → ℕ := fun n => Nat.findGreatest (fun q => ∃ Y v, bad q n Y v) n
  have hQ : ∀ q : ℕ, ∀ᶠ n in 𝒰, q ≤ Q n ∧ ∃ Y v, bad (Q n) n Y v := fun q => by
    filter_upwards [hA q, h𝒰 (eventually_ge_atTop q)] with n h3 h4
    exact ⟨Nat.le_findGreatest h4 h3, Nat.findGreatest_spec (P := fun q => ∃ Y v, bad q n Y v)
        h4 h3⟩
  have h3 : ∀ᶠ n in 𝒰, ∃ Yv : Finset ℂ × ℂ, bad (Q n) n Yv.1 Yv.2 := (hQ 0).mono fun n ⟨_, Y, v,
      h⟩ => ⟨(Y, v), h⟩
  obtain ⟨Yv, hYv⟩ := h3.choice
  refine h2 ⟨ε, hε, fun n => (Yv n).1, fun n => (Yv n).2, hYv.mono fun n h => ⟨h.1, h.2.1⟩, ?_⟩
  rcases 𝒰.em fun n => (Yv n).2 ∈ (Yv n).1 with h4 | h4
  · exact Or.inl h4
  · refine Or.inr ⟨h4, fun a ha => ?_⟩
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / (1 - a))
    filter_upwards [hYv, h4, hQ q] with n h5 h6 h7 m t ht
    refine (h5.2.2.resolve_left h6) m t (ht.le.trans ?_)
    have h8 : (q : ℝ) ≤ Q n := by exact_mod_cast h7.1
    have h9 : 0 < 1 - a := by linarith
    have : 1 / ((Q n : ℝ) + 2) ≤ 1 - a := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h9] at hq
      nlinarith
    linarith

/-! ## 11. The first case, Steps 1 to 4, for one member of the sequence -/

/-- A holomorphic function on the unit disk that omits `0` and `1` and is small at `0` is small
near `0`
(from Schottky's theorem, by compactness and Hurwitz's theorem). -/
lemma small_of_omit (hS : Near.Schottky) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ δ → ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have h1 := fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hg h01 hg0 z hz hgz using h1
  obtain ⟨S, hS⟩ := hS 1
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hb : ∀ n, ∀ w ∈ ball (0 : ℂ) (1 / 2), ‖g n w‖ ≤ S := fun n w hw => by
    refine hS (g n) (hg n) (h01 n) ((hg0 n).trans ?_) w (by simpa using (mem_ball_zero_iff.1 hw).le)
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hloc : ∀ x ∈ ball (0 : ℂ) (1 / 2), ∃ r > 0, ball x r ⊆ ball 0 (1 / 2) := fun x hx =>
    Metric.isOpen_iff.1 isOpen_ball x hx
  obtain ⟨G, hG, hgG⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2)) (F := g)
      fun x hx => by
    obtain ⟨r, hr, hrs⟩ := hloc x hx
    exact ⟨r, hr, S, Eventually.of_forall fun n => ⟨(hg n).mono (hrs.trans hsub),
        fun w hw => hb n w (hrs hw)⟩⟩
  have hG0 : G 0 = 0 := by
    refine tendsto_nhds_unique (hgG.tendsto_at (mem_ball_self (by norm_num))) ?_
    exact squeeze_zero_norm hg0 (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰)
  have hz0 : ∀ x ∈ ball (0 : ℂ) (1 / 2), G x = 0 := by
    refine (hurwitz isOpen_ball (convex_ball _ _).isPreconnected hgG hG fun x hx => ?_).resolve_left
      fun h => h 0 (mem_ball_self (by norm_num)) hG0
    obtain ⟨r, hr, hrs⟩ := hloc x hx
    exact ⟨r, hr, Eventually.of_forall fun n => ⟨(hg n).mono (hrs.trans hsub), fun w hw => (h01 n
        w (hsub (hrs hw))).1⟩⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hgG (closedBall 0 (1 /
      4))
    (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu ε hε).exists
  have h2 := hn (z n) (by simpa using hz n)
  rw [hz0 _ (by rw [mem_ball_zero_iff]; linarith [hz n]), dist_zero_left] at h2
  exact absurd h2 (not_lt.2 (hgz n).le)

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K : ℝ}

lemma pt_ne {m k : ℕ} (hm : m < p) (hk : k < p) (h : m ≠ k) : pt B m ≠ pt B k := fun he => h
    (pt_inj B hm hk he)

lemma exists_other (hp : 2 ≤ p) (m : ℕ) : ∃ z ∈ pts B, z ≠ pt B m := by
  refine ⟨pt B (m + 1), pt_mem B _, fun h => ?_⟩
  rw [pt_eq_iff] at h
  have : (m + 1) ≡ m + 0 [MOD p] := h
  have h2 := Nat.ModEq.add_left_cancel' m this
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h2
  exact one_ne_zero h2

lemma sp_pos (hp : 2 ≤ p) (m : ℕ) : 0 < sp B m := by
  obtain ⟨z, hz, hzm⟩ := exists_other (B := B) hp m
  have hf : (pts B \ {pt B m}).Finite := (pts_finite B).subset sdiff_subset
  exact (hf.isClosed.notMem_iff_infDist_pos ⟨z, hz, hzm⟩).1 fun h => h.2 rfl

lemma sp_le {m : ℕ} {z : ℂ} (hz : z ∈ pts B) (hzm : z ≠ pt B m) : sp B m ≤ ‖z - pt B m‖ := by
  rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem ⟨hz, hzm⟩

/-- **(A.1)**: `s_m ≤ (1 + K)|b_m|`. -/
lemma sp_le_norm (hK : 0 ≤ K) (h : RatioLe B K) (m : ℕ) : sp B m ≤ (1 + K) * ‖pt B m‖ := by
  obtain ⟨i, k, hik, hi, hk⟩ := h
  have key : ∀ i', B.b i' ≠ pt B m → ‖B.b i'‖ ≤ K * ‖pt B m‖ ∨ ‖B.b i'‖ ≤ ‖pt B m‖ → sp B m ≤ (1 +
      K) * ‖pt B m‖ ∨
      sp B m ≤ 2 * ‖pt B m‖ := fun i' h1 h2 => by
    have h3 := (sp_le (mem_range_self i') h1).trans (norm_sub_le _ _)
    rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
  have h0 := norm_nonneg (pt B m)
  by_cases h1 : B.b i = pt B m
  · -- `b_m` has the smallest modulus: compare with `b_k`
    have h2 : B.b k ≠ pt B m := fun h => hik (B.inj (h1.trans h.symm))
    have h3 := (sp_le (mem_range_self k) h2).trans (norm_sub_le _ _)
    rw [h1] at hk; linarith
  · have h3 := (sp_le (mem_range_self i) h1).trans (norm_sub_le _ _)
    have h4 : ‖B.b i‖ ≤ ‖pt B m‖ := hi _
    have h5 : ‖B.b i‖ ≤ ‖B.b k‖ := hi _
    rcases le_total 1 K with h | h
    · nlinarith
    · -- `K < 1` forces `B.b i = 0`
      have h6 : (1 - K) * ‖B.b i‖ ≤ 0 := by linarith
      rcases h.lt_or_eq with h7 | h7
      · have : ‖B.b i‖ ≤ 0 := by
          by_contra h8; push Not at h8; nlinarith
        nlinarith
      · rw [h7]; linarith

end one

section one
variable {T : CuspTheory} {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K ρ₀ C r : ℝ}

/-- One member of the sequence with its constants; `r` is the smallest modulus on `B`. -/
structure Frame (B : Cycle c p) (K ρ₀ C r : ℝ) : Prop where
  hp : 2 ≤ p
  mult_ne : B.mult ≠ 0
  hK : 1 ≤ K
  ratio : RatioLe B K
  tr : Transport B ρ₀ C
  hρ : 0 < ρ₀
  hρ3 : ρ₀ < 1 / 3
  hC : 1 ≤ C
  r_pos : 0 < r
  r_le : ∀ m, r ≤ ‖pt B m‖
  r_eq : ∃ m, ‖pt B m‖ = r

lemma exists_r (B : Cycle c p) (h : B.mult ≠ 0) : ∃ r : ℝ, 0 < r ∧ (∀ m, r ≤ ‖pt B m‖) ∧ ∃ m,
    ‖pt B m‖ = r := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => ‖B.b i‖
  refine ⟨‖B.b i‖, norm_pos_iff.2 (B.b_ne h i), fun m => hi _, i.val, ?_⟩
  rw [pt, ZMod.natCast_zmod_val]

/-- Lemma 2.3 with fixed constants, for `|t| ≤ a`. -/
def Seen (T : CuspTheory) (a C' k : ℝ) : Prop := ∀ E e, 2 ≤ E.card → e ∈ E → ∀ t : ℂ, ‖t‖ ≤ a →
  ‖T.χ E e t - e‖ ≤ C' * esp E e ∧ ∀ e' ∈ E, e' ≠ e → k * ‖e - e'‖ ≤ ‖T.χ E e t - e'‖

lemma esp_le {E : Finset ℂ} {e z : ℂ} (hz : z ∈ E) (h : z ≠ e) : esp E e ≤ ‖e - z‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem ⟨hz, h⟩

lemma exists_ne_of_card {E : Finset ℂ} (hE : 2 ≤ E.card) (e : ℂ) : ∃ z ∈ E, z ≠ e :=
  Finset.exists_mem_ne (by omega) e

lemma le_esp {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) {d : ℝ} (h : ∀ z ∈ E, z ≠ e → d ≤ ‖e - z‖)
    : d ≤ esp E e := by
  obtain ⟨z, hz, hze⟩ := exists_ne_of_card hE e
  have hne : ((E : Set ℂ) \ {e}).Nonempty := ⟨z, hz, hze⟩
  exact (le_infDist hne).2 fun w hw => by rw [dist_eq_norm]; exact h w hw.1 hw.2

lemma esp_pos {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) : 0 < esp E e := by
  obtain ⟨z, hz, hze⟩ := exists_ne_of_card hE e
  have hf : ((E : Set ℂ) \ {e}).Finite := E.finite_toSet.subset sdiff_subset
  exact (hf.isClosed.notMem_iff_infDist_pos ⟨z, hz, hze⟩).1 fun h => h.2 rfl

variable (F : Frame B K ρ₀ C r)
include F

lemma Frame.C_pos : 0 < C := zero_lt_one.trans_le F.hC

lemma Frame.sp_pos (m : ℕ) : 0 < sp B m := Ident.sp_pos F.hp m

/-- `|c - b| ≥ r²` for `b ∈ B`, because `b` is the image of a point of `B`. -/
lemma Frame.dist_c (m : ℕ) : r ^ 2 ≤ ‖c - pt B m‖ := by
  have h1 : pt B m = f c (pt B (m + p - 1)) := by
    rw [← pt_step, ← pt_add_p B m]; congr 1; have := F.hp; omega
  rw [h1, Quad.f_eq, show c - (pt B (m + p - 1) ^ 2 + c) = -pt B (m + p - 1) ^ 2 by ring,
      norm_neg, norm_pow]
  exact pow_le_pow_left₀ F.r_pos.le (F.r_le _) 2

/-- If an iterate `f^l(y)`, `1 ≤ l ≤ p`, is at relative distance at least `h` from all points of
the cycle, then so
is `y`, up to a constant. -/
lemma Frame.apart_back {y : ℂ} {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) {h : ℝ}
    (hy : ∀ m, h * sp B m ≤ ‖(f c)^[l] y - pt B m‖) (m : ℕ) : min ρ₀ (h / C) * sp B m ≤ ‖y - pt B
        m‖ := by
  by_contra hcon
  push Not at hcon
  have hs := F.sp_pos m
  have hs' := F.sp_pos (m + l)
  have h1 : y ∈ ball (pt B m) (ρ₀ * sp B m) := by
    rw [mem_ball_iff_norm]; exact hcon.trans_le (by gcongr; exact min_le_left _ _)
  have h2 := (F.tr.bound m l hl hlp y h1).2.2
  have h3 : ‖y - pt B m‖ / sp B m < h / C := by
    rw [div_lt_iff₀ hs]; exact hcon.trans_le (by gcongr; exact min_le_right _ _)
  have h4 : C * (‖y - pt B m‖ / sp B m) < h := by
    calc _ < C * (h / C) := by gcongr; exact F.C_pos
      _ = h := mul_div_cancel₀ _ F.C_pos.ne'
  have h5 := (div_le_iff₀ hs').1 (h2.trans h4.le)
  have h6 := hy (m + l)
  have h7 := (le_div_iff₀ hs').2 h6
  linarith

/-- A point outside `B` whose image `f^l(y)` belongs to `B`, `l ≤ p`, keeps its distance from `B`.
-/
lemma Frame.apart_of_hit {y : ℂ} (hy : y ∉ pts B) {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p)
    (h : (f c)^[l] y ∈ pts B)
    (m : ℕ) : min ρ₀ C⁻¹ * sp B m ≤ ‖y - pt B m‖ := by
  by_contra hcon
  push Not at hcon
  have hs := F.sp_pos m
  have hs' := F.sp_pos (m + l)
  have h1 : y ∈ ball (pt B m) (ρ₀ * sp B m) := by
    rw [mem_ball_iff_norm]; exact hcon.trans_le (by gcongr; exact min_le_left _ _)
  have h2 := (F.tr.bound m l hl hlp y h1).2.2
  have h3 : ‖y - pt B m‖ / sp B m < C⁻¹ := by
    rw [div_lt_iff₀ hs]; exact hcon.trans_le (by gcongr; exact min_le_right _ _)
  have h4 : ‖(f c)^[l] y - pt B (m + l)‖ < sp B (m + l) := by
    have : ‖(f c)^[l] y - pt B (m + l)‖ / sp B (m + l) < 1 := by
      calc _ ≤ _ := h2
        _ < C * C⁻¹ := by gcongr; exact F.C_pos
        _ = 1 := mul_inv_cancel₀ F.C_pos.ne'
    rwa [div_lt_one hs'] at this
  have h5 : (f c)^[l] y = pt B (m + l) := by
    by_contra hne
    exact absurd (sp_le h hne) (not_le.2 h4)
  have h6 := F.tr.inj m l hl hlp h1 (mem_ball_self (mul_pos F.hρ hs)) (by rw [h5, iter_pt])
  exact hy (h6 ▸ pt_mem B m)

open Classical in
/-- **Step 1: preimages of `B` near `0`.** -/
theorem Frame.step1 {ε' C' k α : ℝ} (hF : FirstAt T B (min ρ₀ C⁻¹) ε') (hS : Seen T (1 - ε') C' k)
    (hC' : 1 ≤ C') (hα : 0 < α) (hα1 : α < 1) (hαk : C' * α ^ 2 < k) {x : ℂ} (hx : ‖x‖ < α * r) :
    ∀ l ≤ p, (f c)^[l] x ∉ pts B := by
  intro l hl hlB
  have hex : ∃ l, (f c)^[l] x ∈ pts B := ⟨l, hlB⟩
  set l₁ := Nat.find hex
  have h1 : (f c)^[l₁] x ∈ pts B := Nat.find_spec hex
  have h2 : ∀ k < l₁, (f c)^[k] x ∉ pts B := fun k hk => Nat.find_min hex hk
  have h3 : l₁ ≤ p := (Nat.find_min' hex hlB).trans hl
  have hr := F.r_pos
  have hxr : ‖x‖ < r := hx.trans (by nlinarith)
  have h4 : l₁ ≠ 0 := fun h0 => by
    rw [h0] at h1
    obtain ⟨m, -, hm⟩ := exists_pt B h1
    have := F.r_le m
    rw [hm] at this; exact absurd hxr (not_lt.2 this)
  have hfx : ‖f c x - c‖ = ‖x‖ ^ 2 := by rw [Quad.f_eq, add_sub_cancel_right, norm_pow]
  have h5 : l₁ ≠ 1 := fun h0 => by
    rw [h0] at h1
    obtain ⟨m, -, hm⟩ := exists_pt B h1
    have := F.dist_c m
    rw [hm, Function.iterate_one, norm_sub_rev, hfx] at this
    nlinarith [norm_nonneg x]
  set Tx : Finset ℂ := (Finset.range l₁).image fun k => (f c)^[k] x
  set Y := bfin B ∪ Tx
  have hTx : ∀ y ∈ Tx, ∃ k < l₁, (f c)^[k] x = y := fun y hy => by simpa [Tx] using hy
  have hYT : ∀ y ∈ Y, y ∉ pts B → y ∈ Tx := fun y hy hyB =>
    (Finset.mem_union.1 hy).resolve_left fun h => hyB ((mem_bfin B).1 h)
  have hadd : Adds B Y c := by
    refine ⟨Finset.subset_union_left, ?_, fun y hy => Or.inr ?_, Or.inl rfl⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have : Tx.card ≤ l₁ := Finset.card_image_le.trans (Finset.card_range _).le
      rw [card_bfin]; omega
    · by_cases hyB : y ∈ pts B
      · exact Finset.mem_union_left _ ((mem_bfin B).2 (iter_mem hyB 1))
      · obtain ⟨k, hk, rfl⟩ := hTx y (hYT y hy hyB)
        rw [← Function.iterate_succ_apply' (f c)]
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 h, rfl⟩)
        · rw [h]; exact Finset.mem_union_left _ ((mem_bfin B).2 h1)
  have hap : Apart B Y (min ρ₀ C⁻¹) := ⟨0, fun y hy hyB => by
    obtain ⟨k, hk, rfl⟩ := hTx y (hYT y hy hyB)
    refine F.apart_of_hit hyB (l := l₁ - k) (by omega) (by omega) ?_ 0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]; exact h1⟩
  obtain ⟨hcY, m, t, ht, htc⟩ := hF Y c hadd hap
  have hYc : 2 ≤ Y.card := F.hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card hadd.sub))
  have hbY : pt B m ∈ Y := hadd.sub ((mem_bfin B).2 (pt_mem B m))
  obtain ⟨h6, h7⟩ := hS Y _ hYc hbY t ht
  rw [htc] at h6 h7
  have hfxT : f c x ∈ Y := Finset.mem_union_right _ (Finset.mem_image.2 ⟨1, Finset.mem_range.2 (by
      omega), rfl⟩)
  have hfxm : f c x ≠ pt B m := fun h => h2 1 (by omega)
    (by rw [Function.iterate_one, h]; exact pt_mem B m)
  have h8 := h7 _ hfxT hfxm
  have h9 := esp_le hfxT hfxm
  have h10 := F.dist_c m
  rw [norm_sub_rev c, hfx] at h8
  have hk0 : 0 < k := lt_of_le_of_lt (by positivity) hαk
  have h11 : ‖x‖ ^ 2 ≤ α ^ 2 * r ^ 2 := by rw [← mul_pow]; gcongr
  have h12 : r ^ 2 ≤ C' * ‖pt B m - f c x‖ := h10.trans (h6.trans (by gcongr))
  have h13 : k * r ^ 2 ≤ C' * α ^ 2 * r ^ 2 := by
    calc k * r ^ 2 ≤ k * (C' * ‖pt B m - f c x‖) := by gcongr
      _ = C' * (k * ‖pt B m - f c x‖) := by ring
      _ ≤ C' * (α ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left (h8.trans h11) (by linarith)
      _ = _ := by ring
  have := le_of_mul_le_mul_right h13 (by positivity)
  linarith

/-- The critical orbit `z_l = f^l(0)`. -/
lemma Frame.zero_apart (m : ℕ) : (1 + K)⁻¹ * sp B m ≤ ‖0 - pt B m‖ := by
  rw [zero_sub, norm_neg, inv_mul_le_iff₀ (by linarith [F.hK])]
  exact sp_le_norm (by linarith [F.hK]) F.ratio m

/-- Fewer than `p` points leave some point of the cycle alone. -/
lemma Frame.exists_free {l : ℕ} (hl : l ≤ p) (z : ℕ → ℂ) :
    ∃ m, ∀ k, 1 ≤ k → k < l → 1 / 3 * sp B m ≤ ‖z k - pt B m‖ := by
  by_contra hcon
  push Not at hcon
  choose k hk1 hkl hk using hcon
  have hinj : InjOn k (Finset.range p : Set ℕ) := fun m hm m' hm' he => by
    by_contra hne
    have hm := Finset.mem_range.1 (Finset.mem_coe.1 hm)
    have hm' := Finset.mem_range.1 (Finset.mem_coe.1 hm')
    have h1 := sp_le (B := B) (m := m) (pt_mem B m') (pt_ne hm' hm (Ne.symm hne))
    have h2 := sp_le (B := B) (m := m') (pt_mem B m) (pt_ne hm hm' hne)
    have h3 := hk m
    have h4 := hk m'
    rw [← he] at h4
    have h5 := norm_sub_le_norm_sub_add_norm_sub (pt B m') (z (k m)) (pt B m)
    rw [norm_sub_rev (pt B m') (z (k m))] at h5
    rw [norm_sub_rev (pt B m) (pt B m')] at h2
    have := F.sp_pos m
    linarith
  have h1 := Finset.card_le_card_of_injOn (s := Finset.range p) (t := Finset.Ico 1 l) k
    (fun m _ => Finset.mem_Ico.2 ⟨hk1 m, hkl m⟩) hinj
  rw [Finset.card_range, Nat.card_Ico] at h1
  have := F.hp
  omega

open Classical in
/-- The set `Y = B ∪ {z_0, …, z_{l-1}}` with the point `v = z_l`. -/
noncomputable def Frame.Yl (_ : Frame B K ρ₀ C r) (l : ℕ) : Finset ℂ :=
  bfin B ∪ (Finset.range l).image fun k => (f c)^[k] 0

lemma Frame.mem_Yl {l : ℕ} {y : ℂ} : y ∈ F.Yl l ↔ y ∈ pts B ∨ ∃ k < l, (f c)^[k] 0 = y := by
  classical
  simp [Frame.Yl, mem_bfin]

lemma Frame.adds {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) : Adds B (F.Yl l) ((f c)^[l] 0) := by
  classical
  have hstep : ∀ k < l, (f c)^[k + 1] 0 = (f c)^[l] 0 ∨ (f c)^[k + 1] 0 ∈ F.Yl l := fun k hk => by
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
    · exact Or.inr (F.mem_Yl.2 (Or.inr ⟨k + 1, h, rfl⟩))
    · exact Or.inl (by rw [← h])
  refine ⟨fun y hy => F.mem_Yl.2 (Or.inl ((mem_bfin B).1 hy)), ?_, fun y hy => ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((Finset.range l).image fun k => (f c)^[k] 0).card ≤ l := Finset.card_image_le.trans
        (Finset.card_range _).le
    rw [card_bfin]; omega
  · rcases F.mem_Yl.1 hy with h | ⟨k, hk, rfl⟩
    · exact Or.inr (F.mem_Yl.2 (Or.inl (iter_mem h 1)))
    · rw [← Function.iterate_succ_apply' (f c)]; exact hstep k hk
  · have := hstep 0 (by omega)
    have h0 : (f c)^[0 + 1] 0 = c := by simp [Quad.f_eq]
    rwa [h0] at this

/-- **Step 2: no early repetition.** -/
theorem Frame.step2 {ε' : ℝ} (hF : FirstAt T B (min (1 / 3) (1 + K)⁻¹) ε')
    {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) {k : ℕ} (hk : k < l) : (f c)^[l] 0 ≠ (f c)^[k] 0 := by
  obtain ⟨m, hm⟩ := F.exists_free hlp fun k => (f c)^[k] 0
  have hap : Apart B (F.Yl l) (min (1 / 3) (1 + K)⁻¹) := ⟨m, fun y hy hyB => by
    obtain ⟨k, hk, rfl⟩ := (F.mem_Yl.1 hy).resolve_left hyB
    have hs := F.sp_pos m
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans (F.zero_apart m)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans (hm k hk0 hk)⟩
  exact fun h => (hF _ _ (F.adds hl hlp) hap).1 (F.mem_Yl.2 (Or.inr ⟨k, hk, h.symm⟩))

/-- `Π_l = (f^{l-1})'(c)`, so that `f^l(z) = z_l + Π_l z² + O(z⁴)`. -/
noncomputable def Pil (c : ℂ) (l : ℕ) : ℂ := ∏ i ∈ Finset.range (l - 1), 2 * (f c)^[i + 1] 0

omit [NeZero p] F in
lemma Pil_eq (c : ℂ) (l : ℕ) : HasDerivAt (f c)^[l - 1] (Pil c l) c := by
  have h := Quad.hasDerivAt_iterate c c (l - 1)
  have h0 : ∀ i, (f c)^[i] c = (f c)^[i + 1] 0 := fun i => by
    rw [Function.iterate_succ_apply]; congr 1; simp [Quad.f_eq]
  simp_rw [h0] at h
  exact h

open Classical in
/-- **Step 3: separation gives the scales.** If `z_l` keeps the relative distance `h₁` from the
cycle, it has a
definite distance from the earlier points of the critical orbit, and `|Π_l| r²` is at least a
constant times the
distance from `z_l` to `B`. The constants are `h₂` and `c'`. -/
theorem Frame.step3 (N : CuspLemmas T) {ε' C' k h₁ : ℝ} (hh₁ : 0 < h₁)
    (hF : FirstAt T B (min (min ρ₀ (h₁ / C)) (1 + K)⁻¹) ε') (hF2 : FirstAt T B (min (1 / 3)
        (1 + K)⁻¹) ε')
    (hS : Seen T (1 - ε') C' k) (hC' : 1 ≤ C') (hk : 0 < k)
    {C₀ C₁ : ℝ} (hC₀ : 1 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (h21 : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e)
    (h22 : ∀ (E : Finset ℂ) (v e' : ℂ), 2 ≤ E.card → v ∉ E → e' ∈ E → (∀ e ∈ E, ‖v - e'‖ ≤ ‖v -
        e‖) →
      ∑ e ∈ E.erase e', T.cost E (insert v E) e ≤ C₁ ∧
      T.cost E (insert v E) e' ≤ max 0 (Real.log (esp E e' / ‖v - e'‖)) + C₁)
    {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) (hz : ∀ m, h₁ * sp B m ≤ ‖(f c)^[l] 0 - pt B m‖) :
    (∀ i < l, ∃ m, k * (min (min ρ₀ (h₁ / C)) (1 + K)⁻¹ * sp B m) ≤ ‖(f c)^[l] 0 - (f c)^[i] 0‖) ∧
    ∀ D, (∀ m, D ≤ ‖(f c)^[l] 0 - pt B m‖) →
      min k h₁ / C' / (C₀ ^ 2 * Real.exp (Real.log (2 * C' / min k h₁) + 2 * C₁))
          * D ≤ ‖Pil c l‖ * r ^ 2 := by
  set z : ℕ → ℂ := fun i => (f c)^[i] 0 with hzdef
  set ε := min (min ρ₀ (h₁ / C)) (1 + K)⁻¹
  set Y := F.Yl l
  have hK := F.hK
  have hε : 0 < ε := lt_min (lt_min F.hρ (div_pos hh₁ F.C_pos)) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [F.hρ3]))
  -- all points of `Y` outside `B` keep their distance
  have hfar : ∀ i < l, ∀ m, ε * sp B m ≤ ‖z i - pt B m‖ := fun i hi m => by
    have hs := (F.sp_pos m).le
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans (F.zero_apart m)
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans
        (F.apart_back (l := l - i) (by omega) (by omega) (fun m => ?_) m)
      simp only [z]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]; exact hz m
  have hadd := F.adds hl hlp
  have hap : Apart B Y ε := ⟨0, fun y hy hyB => by
    obtain ⟨i, hi, rfl⟩ := (F.mem_Yl.1 hy).resolve_left hyB
    exact hfar i hi 0⟩
  obtain ⟨hzY, m, t, ht, htz⟩ := hF Y _ hadd hap
  have hY2 : 2 ≤ Y.card := F.hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card hadd.sub))
  have hbY : pt B m ∈ Y := F.mem_Yl.2 (Or.inl (pt_mem B m))
  obtain ⟨h6, h7⟩ := hS Y _ hY2 hbY t ht
  rw [htz] at h6 h7
  -- the spacing `s'` of `b_m` in `Y`
  set s' := esp Y (pt B m)
  have hs'pos : 0 < s' := esp_pos hY2
  have hs'1 : ε * sp B m ≤ s' := le_esp hY2 fun y hy hyb => by
    rw [norm_sub_rev]
    by_cases hyB : y ∈ pts B
    · exact (mul_le_of_le_one_left (F.sp_pos m).le hε1).trans (sp_le hyB hyb)
    · obtain ⟨i, hi, rfl⟩ := (F.mem_Yl.1 hy).resolve_left hyB
      exact hfar i hi m
  have hs'2 : s' ≤ sp B m := by
    obtain ⟨w, hw, hwb⟩ := exists_other (B := B) F.hp m
    refine (le_infDist (show (pts B \ {pt B m}).Nonempty from ⟨w, hw, hwb⟩)).2 fun w hw => ?_
    rw [dist_eq_norm]; exact esp_le (F.mem_Yl.2 (Or.inl hw.1)) hw.2
  set κ := min k h₁
  have hκ : 0 < κ := lt_min hk hh₁
  have hzdist : ∀ y ∈ Y, κ * s' ≤ ‖z l - y‖ := fun y hy => by
    by_cases hyb : y = pt B m
    · rw [hyb]
      calc κ * s' ≤ h₁ * sp B m := by gcongr; exact min_le_right _ _
        _ ≤ _ := hz m
    · calc κ * s' ≤ k * ‖pt B m - y‖ := by gcongr; exacts [min_le_left _ _, esp_le hy hyb]
        _ ≤ _ := h7 y hy hyb
  refine ⟨fun i hi => ⟨m, ?_⟩, fun D hD => ?_⟩
  · have hib : z i ≠ pt B m := fun h => by
      have := hfar i hi m
      rw [h, sub_self, norm_zero] at this
      exact absurd this (not_le.2 (mul_pos hε (F.sp_pos m)))
    have h8 := h7 (z i) (F.mem_Yl.2 (Or.inr ⟨i, hi, rfl⟩)) hib
    refine le_trans ?_ h8
    rw [norm_sub_rev]; gcongr; exact hfar i hi m
  -- the covering argument
  set E' := insert (z l) Y with hE'
  have hYE' : Y ⊆ E' := Finset.subset_insert _ _
  have hE'2 : 2 ≤ E'.card := hY2.trans (Finset.card_le_card hYE')
  have hcE' : c ∈ E' := by
    rcases hadd.crit with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact hYE' h
  have hpre : Y ⊆ preim c E' := fun y hy => mem_preim.2 (by
    rcases hadd.inv y hy with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact hYE' h)
  have hzi : ∀ i < l, z i ∈ Y := fun i hi => F.mem_Yl.2 (Or.inr ⟨i, hi, rfl⟩)
  have hzE : ∀ i ≤ l, z i ∈ E' := fun i hi => by
    rcases hi.lt_or_eq with h | h
    · exact hYE' (hzi i h)
    · rw [h]; exact Finset.mem_insert_self _ _
  have hz0 : z 0 = 0 := rfl
  have hzs : ∀ i, z (i + 1) = f c (z i) := fun i => Function.iterate_succ_apply' _ _ _
  have hz1 : z 1 = c := by rw [show (1 : ℕ) = 0 + 1 from rfl, hzs, hz0, Quad.f_eq]; ring
  have hstep2 : ∀ i ≤ l, ∀ k < i, z i ≠ z k := fun i hi k hk =>
    F.step2 hF2 (l := i) (by omega) (hi.trans hlp) hk
  -- `V_{i+1} ≤ U_0² ∏ |2 z_i| exp(costs)`
  have hind : ∀ i, i + 1 ≤ l → T.R E' (z (i + 1)) ≤ T.R Y 0 ^ 2 * (∏ q ∈ Finset.range i,
      ‖2 * z (q + 1)‖) *
      Real.exp (∑ q ∈ Finset.range i, T.cost Y E' (z (q + 1))) := fun i => by
    induction i with
    | zero =>
      intro h
      rw [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, Real.exp_zero, mul_one, mul_one,
          zero_add, hz1,
        ← N.cover_zero c E' hE'2 hcE']
      have h1 : T.R (preim c E') 0 ≤ T.R Y 0 := CuspTheory.R_mono hY2 (hzi 0 (by omega)) hpre
      have h2 : 0 ≤ T.R (preim c E') 0 := norm_nonneg _
      gcongr
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : z (i + 1) ≠ 0 := hstep2 (i + 1) (by omega) 0 (by omega)
      have h3 := N.cover c E' hE'2 hcE' (z (i + 1)) h2 (by rw [← hzs]; exact hzE _ h)
      rw [← hzs] at h3
      have h4 : T.R (preim c E') (z (i + 1)) ≤ T.R Y (z (i + 1)) := CuspTheory.R_mono hY2 (hzi _
          (by omega)) hpre
      rw [CuspTheory.R_eq_cost hY2 (hzi _ (by omega)) hYE'] at h4
      rw [← h3, Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      calc ‖2 * z (i + 1)‖ * T.R (preim c E') (z (i + 1))
          ≤ ‖2 * z (i + 1)‖ * (T.R E' (z (i + 1)) * Real.exp (T.cost Y E' (z (i + 1)))) := by gcongr
        _ ≤ ‖2 * z (i + 1)‖ * ((T.R Y 0 ^ 2 * (∏ q ∈ Finset.range i, ‖2 * z (q + 1)‖) *
              Real.exp (∑ q ∈ Finset.range i, T.cost Y E' (z (q + 1)))) * Real.exp (T.cost Y E' (z
                  (i + 1)))) := by
            gcongr
        _ = _ := by ring
  have hfin := hind (l - 1) (by omega)
  rw [Nat.sub_add_cancel hl] at hfin
  have hPi : ∏ q ∈ Finset.range (l - 1), ‖2 * z (q + 1)‖ = ‖Pil c l‖ := by rw [Pil, norm_prod]
  rw [hPi] at hfin
  -- the costs are bounded
  obtain ⟨e', he', hmin⟩ := Finset.exists_min_image Y (fun e => ‖z l - e‖) ⟨_, hbY⟩
  have hcost0 : ∀ e ∈ Y, 0 ≤ T.cost Y E' e := fun e he => CuspTheory.cost_nonneg hY2 he hYE'
  obtain ⟨h8, h9⟩ := h22 Y (z l) e' hY2 hzY he' hmin
  have hsum : ∑ q ∈ Finset.range (l - 1), T.cost Y E' (z (q + 1)) ≤ ∑ e ∈ Y, T.cost Y E' e := by
    have hinj : InjOn (fun q => z (q + 1)) (Finset.range (l - 1) : Set ℕ) := fun a ha b hb hab => by
      have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
      have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hstep2 (b + 1) (by omega) (a + 1) (by omega) hab.symm
      · exact hstep2 (a + 1) (by omega) (b + 1) (by omega) hab
    rw [← Finset.sum_image (f := fun e => T.cost Y E' e) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => hcost0 e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    exact hzi _ (by have := Finset.mem_range.1 hq; omega)
  have hpos : 0 < ‖z l - e'‖ := lt_of_lt_of_le (by positivity) (hzdist e' he')
  have hesp : esp Y e' ≤ 2 * C' * s' := by
    by_cases he : e' = pt B m
    · rw [he]; nlinarith
    · refine (esp_le hbY (Ne.symm he)).trans ?_
      have h10 := norm_sub_le_norm_sub_add_norm_sub e' (z l) (pt B m)
      rw [norm_sub_rev e' (z l)] at h10
      have := hmin _ hbY
      linarith
  have hlog : max 0 (Real.log (esp Y e' / ‖z l - e'‖)) ≤ Real.log (2 * C' / κ) := by
    have hκ1 : κ ≤ 2 * C' := by
      -- `k ≤ C'` follows from comparing the two bounds at a point of `Y`
      obtain ⟨y, hy, hyb⟩ := exists_ne_of_card hY2 (pt B m)
      have h10 := hzdist _ hbY
      have := h10.trans h6
      have := le_of_mul_le_mul_right this hs'pos
      linarith
    have h11 : 1 ≤ 2 * C' / κ := (one_le_div hκ).2 hκ1
    refine max_le (Real.log_nonneg h11) (Real.log_le_log (div_pos (esp_pos hY2) hpos) ?_)
    rw [div_le_div_iff₀ hpos hκ]
    calc esp Y e' * κ ≤ 2 * C' * s' * κ := by gcongr
      _ = 2 * C' * (κ * s') := by ring
      _ ≤ 2 * C' * ‖z l - e'‖ := by gcongr; exact hzdist e' he'
  have hS2 : ∑ q ∈ Finset.range (l - 1), T.cost Y E' (z (q + 1)) ≤ Real.log (2 * C' / κ)
      + 2 * C₁ := by
    refine hsum.trans ?_
    rw [← Finset.sum_erase_add _ _ he']
    linarith
  have hU0 : T.R Y 0 ≤ C₀ * r := by
    refine (h21 Y 0 hY2 (hzi 0 (by omega))).2.trans ?_
    obtain ⟨m', hm'⟩ := F.r_eq
    have h10 : pt B m' ≠ 0 := fun h => by rw [h, norm_zero] at hm'; exact F.r_pos.ne hm'
    have := esp_le (E := Y) (e := 0) (F.mem_Yl.2 (Or.inl (pt_mem B m'))) h10
    rw [zero_sub, norm_neg, hm'] at this
    gcongr
  have hVl : κ * s' ≤ T.R E' (z l) := by
    refine le_trans ?_ (h21 E' (z l) hE'2 (hzE l le_rfl)).1
    refine le_esp hE'2 fun y hy hyz => hzdist y ((Finset.mem_insert.1 hy).resolve_left hyz)
  have hDs : D ≤ C' * s' := (hD m).trans h6
  set M := Real.exp (Real.log (2 * C' / κ) + 2 * C₁)
  have hM : 0 < M := Real.exp_pos _
  have hU00 : 0 ≤ T.R Y 0 := norm_nonneg _
  have h12 : κ * s' ≤ (C₀ * r) ^ 2 * ‖Pil c l‖ * M := by
    refine hVl.trans (hfin.trans ?_)
    gcongr
    exact Real.exp_le_exp.2 hS2
  have h13 : κ / C' * D ≤ κ * s' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc κ * D ≤ κ * (C' * s') := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h13.trans h12
    _ = _ := by ring

end one

/-- Cauchy's estimate for the coefficient `Π_i` of `z²` in `f^i`. -/
lemma coeff_bound {c : ℂ} {i : ℕ} (hi : 1 ≤ i) {a : ℝ} (ha : 0 < a) {b w : ℂ} (hw : w ≠ 0) {ε₀ : ℝ}
    (h : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → ‖((f c)^[i] ((a : ℂ) * u) + b) / w‖ ≤ ε₀) : ‖Pil c i‖ * a ^ 2 ≤ 16
        * ε₀ * ‖w‖ := by
  set H : ℂ → ℂ := fun v => ((f c)^[i - 1] ((a : ℂ) ^ 2 * v + c) + b) / w with hH
  have hHd : Differentiable ℂ H :=
    (((diff_iter (i - 1)).comp ((differentiable_id.const_mul _).add_const _)).add_const
        _).div_const _
  have hHb : ∀ v ∈ sphere (0 : ℂ) (1 / 16), ‖H v‖ ≤ ε₀ := fun v hv => by
    rw [mem_sphere_zero_iff_norm] at hv
    obtain ⟨u, hu⟩ := IsSquare.exists_sq v (IsAlgClosed.isSquare v)
    have hun : ‖u‖ ≤ 1 / 4 := by
      have : ‖u‖ ^ 2 = 1 / 16 := by rw [← norm_pow, ← hu, hv]
      nlinarith [norm_nonneg u]
    have h9 : (f c)^[i] ((a : ℂ) * u) = (f c)^[i - 1] ((a : ℂ) ^ 2 * v + c) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply]
      congr 1; rw [Quad.f_eq, hu]; ring
    have := h u hun
    rwa [h9] at this
  have hHD : HasDerivAt H (Pil c i * (a : ℂ) ^ 2 / w) 0 := by
    have h8 : HasDerivAt (fun v : ℂ => (a : ℂ) ^ 2 * v + c) ((a : ℂ) ^ 2 * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_mul ((a : ℂ) ^ 2)).add_const c
    rw [mul_one] at h8
    have h10 : HasDerivAt (f c)^[i - 1] (Pil c i) ((a : ℂ) ^ 2 * 0 + c) := by
      rw [mul_zero, zero_add]; exact Pil_eq c i
    have h11 : HasDerivAt (fun v => (f c)^[i - 1] ((a : ℂ) ^ 2 * v + c)) (Pil c i * (a : ℂ) ^ 2)
        0 :=
      HasDerivAt.comp (h₂ := (f c)^[i - 1]) 0 h10 h8
    exact (h11.add_const b).div_const w
  have h7 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := H) (c := 0) (R := 1 / 16)
      (by norm_num)
    hHd.diffContOnCl hHb
  rw [hHD.deriv, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ha.le,
    div_le_iff₀ (norm_pos_iff.2 hw)] at h7
  linarith

section one
variable {T : CuspTheory} {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K ρ₀ C r : ℝ}

lemma FirstAt.mono {ε ε₁ ε₂ : ℝ} (h : FirstAt T B ε ε₁) (h2 : ε₂ ≤ ε₁) : FirstAt T B ε ε₂ :=
    fun Y v ha hb => by
  obtain ⟨h3, m, t, ht, h4⟩ := h Y v ha hb
  exact ⟨h3, m, t, by linarith, h4⟩

lemma exists_nearest (hp : 2 ≤ p) (m : ℕ) : ∃ z ∈ pts B, z ≠ pt B m ∧ ‖z - pt B m‖ = sp B m := by
  obtain ⟨w, hw, hwm⟩ := exists_other (B := B) hp m
  have hf : (pts B \ {pt B m}).Finite := (pts_finite B).subset sdiff_subset
  obtain ⟨z, hz, hz'⟩ := hf.isCompact.exists_infDist_eq_dist ⟨w, hw, hwm⟩ (pt B m)
  exact ⟨z, hz.1, hz.2, by rw [sp, hz', dist_comm, dist_eq_norm]⟩

variable (F : Frame B K ρ₀ C r)
include F

open Classical in
/-- `dist(b_m, -B) ≥ c₁₂ s_m`, from the bound (A.3) for the costs of the full preimage. -/
lemma Frame.neg_apart (hμ : ‖B.mult‖ ≤ 2) {C₀ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (h21 : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e)
    (h24 : ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 4 * Real.log K
          + 2 * C₂) (m m' : ℕ) :
    Real.exp (-(Real.log 2 + 4 * Real.log K + 2 * C₂)) / C₀ * sp B m ≤ ‖pt B m + pt B m'‖ := by
  set E := bfin B
  set E' := preim c (insert c E)
  have hE : 2 ≤ E.card := by rw [card_bfin]; exact F.hp
  have hmem : ∀ i, B.b i ∈ E := fun i => (mem_bfin B).2 (mem_range_self i)
  have hsub : E ⊆ E' := fun y hy => mem_preim.2 (Finset.mem_insert_of_mem ((mem_bfin B).2
      (iter_mem ((mem_bfin B).1 hy) 1)))
  have h1 : T.cost E E' (pt B m) ≤ Real.log 2 + 4 * Real.log K + 2 * C₂ := by
    have h2 : T.cost E (insert c E) (pt B m) + T.cost E E' (pt B m) ≤ _ :=
      (Finset.single_le_sum (f := fun i => T.cost E (insert c E) (B.b i) + T.cost E E' (B.b i))
          (fun i _ =>
        add_nonneg (CuspTheory.cost_nonneg hE (hmem i) (Finset.subset_insert _ _))
            (CuspTheory.cost_nonneg hE (hmem i) hsub))
        (Finset.mem_univ (m : ZMod p))).trans h24
    have h3 := CuspTheory.cost_nonneg (T := T) hE (hmem (m : ZMod p)) (Finset.subset_insert c E)
    have h4 : Real.log ‖B.mult‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 F.mult_ne) hμ
    change T.cost E (insert c E) (B.b m) + T.cost E E' (B.b m) ≤ _ at h2
    change T.cost E E' (B.b m) ≤ _
    linarith
  have hE' : 2 ≤ E'.card := hE.trans (Finset.card_le_card hsub)
  have hpE : pt B m ∈ E := hmem _
  have h2 := (h21 E _ hE hpE).1
  rw [esp_bfin, CuspTheory.R_eq_cost hE hpE hsub] at h2
  have h3 := (h21 E' _ hE' (hsub hpE)).2
  have h4 : -pt B m' ∈ E' := mem_preim.2 (Finset.mem_insert_of_mem ((mem_bfin B).2 (by
    rw [show f c (-pt B m') = f c (pt B m') by rw [Quad.f_eq, Quad.f_eq, neg_sq]]; exact iter_mem
        (pt_mem B m') 1)))
  have h5 : -pt B m' ≠ pt B m := fun h => by
    have h6 : f c (pt B m') = f c (pt B m) := by rw [← h, Quad.f_eq, Quad.f_eq, neg_sq]
    rw [← pt_step, ← pt_step, pt_eq_iff] at h6
    have h7 : m' + 1 ≡ m + 1 [MOD p] := h6
    have h8 : pt B m' = pt B m := pt_eq_iff B |>.2 (Nat.ModEq.add_right_cancel' 1 h7)
    rw [h8] at h
    have h9 : pt B m = 0 := by linear_combination (-1 / 2 : ℂ) * h
    exact B.b_ne F.mult_ne _ h9
  have h6 := esp_le h4 h5
  rw [sub_neg_eq_add] at h6
  set S := Real.log 2 + 4 * Real.log K + 2 * C₂
  have h7 : sp B m ≤ C₀ * ‖pt B m + pt B m'‖ * Real.exp S := by
    refine h2.trans ?_
    have : 0 ≤ T.R E' (pt B m) := norm_nonneg _
    have h8 : T.R E' (pt B m) ≤ C₀ * ‖pt B m + pt B m'‖ := h3.trans (by gcongr)
    gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **Step 4: separation holds.** -/
theorem Frame.step4 {c₁₂ c' α δ ε₀ h : ℝ} (_hc₁₂ : 0 < c₁₂) (hneg : ∀ m m', c₁₂ * sp B m ≤ ‖pt B m
    + pt B m'‖)
    (hα : 0 < α) (hhit : ∀ x : ℂ, ‖x‖ < α * r → ∀ l ≤ p, (f c)^[l] x ∉ pts B)
    (h3 : ∀ l, 1 ≤ l → l ≤ p → (∀ m, c₁₂ / 2 * sp B m ≤ ‖(f c)^[l] 0 - pt B m‖) →
      ∀ D, (∀ m, D ≤ ‖(f c)^[l] 0 - pt B m‖) → c' * D ≤ ‖Pil c l‖ * r ^ 2)
    (hε₀ : 32 * ε₀ < α ^ 2 * (c' * c₁₂))
    (hsmall : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1,
        g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ δ →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ ε₀)
    (hh : 0 < h) (hh1 : C * (C * h) < ρ₀) (hh2 : C * h ≤ c₁₂ / 2) (hh3 : C * h ≤ δ)
        (hh4 : C * h < (1 + K)⁻¹) :
    ∀ l, 1 ≤ l → l ≤ p → ∀ m, h * sp B m ≤ ‖(f c)^[l] 0 - pt B m‖ := by
  intro l₁ hl₁ hl₁p m₁
  by_contra hcon
  push Not at hcon
  have hC := F.C_pos
  have hCh : 0 < C * h := by positivity
  have hhC : h ≤ C * h := le_mul_of_one_le_left hh.le F.hC
  have hChρ : C * h < ρ₀ := lt_of_le_of_lt (le_mul_of_one_le_left hCh.le F.hC) hh1
  set z : ℕ → ℂ := fun i => (f c)^[i] 0 with hz
  set M := m₁ + p
  have hM : pt B M = pt B m₁ := pt_add_p B m₁
  have hsM : sp B M = sp B m₁ := by rw [sp, sp, hM]
  -- follow `z_{l₁}` backwards along the cycle, for `d` steps
  let Q : ℕ → Prop := fun d => ‖z (l₁ - d) - pt B (M - d)‖ ≤ C * h * sp B (M - d)
  have hQ0 : Q 0 := by
    simp only [Q, Nat.sub_zero]
    rw [hM, hsM]
    exact hcon.le.trans (mul_le_mul_of_nonneg_right hhC (F.sp_pos _).le)
  have hQl : ∃ d, d ≤ l₁ ∧ ¬ Q d := ⟨l₁, le_rfl, fun h0 => by
    simp only [Q, Nat.sub_self] at h0
    have h1 := (F.zero_apart (M - l₁)).trans h0
    exact absurd (le_of_mul_le_mul_right h1 (F.sp_pos _)) (not_le.2 hh4)⟩
  classical
  obtain ⟨d, ⟨hdl, hd⟩, hmin⟩ : ∃ d, (d ≤ l₁ ∧ ¬ Q d) ∧ ∀ e < d, Q e := by
    refine ⟨Nat.find hQl, Nat.find_spec hQl, fun e he => ?_⟩
    have := Nat.find_min hQl he
    rw [not_and_not_right] at this
    exact this (he.le.trans (Nat.find_spec hQl).1)
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ hQ0)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
  have hQe := hmin e (Nat.lt_succ_self e)
  have hMe : M - (e + 1) + (e + 1) = M := by omega
  set n := M - (e + 1)
  have hne : M - e = n + 1 := by omega
  have hie : l₁ - e = l₁ - (e + 1) + 1 := by omega
  set i := l₁ - (e + 1)
  simp only [Q, hne, hie] at hQe
  -- the point `y` on the backward orbit along the cycle
  obtain ⟨J, -, -, -, hJ⟩ := F.tr.back n (e + 1) (by omega) (by omega)
  rw [hMe] at hJ
  have hzball : z l₁ ∈ ball (pt B M) (ρ₀ * sp B M) := by
    rw [mem_ball_iff_norm, hM, hsM]
    exact hcon.trans_le (mul_le_mul_of_nonneg_right (hhC.trans hChρ.le) (F.sp_pos _).le)
  obtain ⟨hJ1, -, -, hJ2⟩ := hJ _ hzball
  set y := J (z l₁)
  have hsn := F.sp_pos n
  have hyn : ‖y - pt B n‖ ≤ C * h * sp B n := by
    rw [← div_le_iff₀ hsn]
    refine hJ2.trans ?_
    gcongr
    rw [div_le_iff₀ (F.sp_pos _), hM, hsM]; exact hcon.le
  have hyball : y ∈ ball (pt B n) (ρ₀ * sp B n) := by
    rw [mem_ball_iff_norm]; exact hyn.trans_lt (by gcongr)
  have hfy : f c y = z (i + 1) := by
    rcases Nat.eq_zero_or_pos e with he | he
    · have : i + 1 = l₁ := by omega
      rw [this, ← hJ1, he]; rfl
    · refine F.tr.inj (n + 1) e he (by omega) ?_ ?_ ?_
      · have h1 := (F.tr.bound n 1 le_rfl (by have := F.hp; omega) y hyball).2.2
        rw [Function.iterate_one] at h1
        rw [mem_ball_iff_norm, ← div_lt_iff₀ (F.sp_pos _)]
        refine h1.trans_lt (lt_of_le_of_lt ?_ hh1)
        gcongr; exact (div_le_iff₀ hsn).2 hyn
      · rw [mem_ball_iff_norm]
        exact hQe.trans_lt (mul_lt_mul_of_pos_right hChρ (F.sp_pos _))
      · have h1 : (f c)^[e] (f c y) = z l₁ := by rw [← Function.iterate_succ_apply]; exact hJ1
        rw [h1]; simp only [z]
        rw [← Function.iterate_add_apply]; congr 1; omega
  have hzi : z (i + 1) = f c (z i) := Function.iterate_succ_apply' _ _ _
  have hzy : z i = -y := by
    have h1 : z i ^ 2 = y ^ 2 := by
      have h2 := hfy.trans hzi
      rw [Quad.f_eq, Quad.f_eq] at h2; linear_combination -h2
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left fun h2 => hd ?_
    simp only [Q]
    rw [h2]; exact hyn
  have hi0 : 1 ≤ i := by
    by_contra h0
    have hi : i = 0 := by omega
    rw [hi] at hzy
    have hz0 : z 0 = 0 := rfl
    rw [hz0] at hzy
    have hy0 : y = 0 := by linear_combination hzy
    rw [hy0] at hyn
    exact absurd (le_of_mul_le_mul_right ((F.zero_apart n).trans hyn) hsn) (not_le.2 hh4)
  have hip : i + 1 ≤ p := by omega
  -- `z_i` is far from the cycle
  have hsum : ∀ m, 1 / 2 * ‖pt B n + pt B m‖ ≤ ‖z i - pt B m‖ := fun m => by
    have h1 := hneg n m
    have h2 : ‖pt B n + pt B m‖ ≤ ‖z i - pt B m‖ + ‖y - pt B n‖ := by
      have : pt B n + pt B m = -(z i - pt B m) - (y - pt B n) := by rw [hzy]; ring
      rw [this]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
    have h3 : C * h * sp B n ≤ c₁₂ / 2 * sp B n := mul_le_mul_of_nonneg_right hh2 hsn.le
    linarith
  have h5 := h3 i hi0 (by omega) (fun m => by
    have h1 := hneg m n
    rw [add_comm] at h1
    have := hsum m; linarith) (c₁₂ / 2 * sp B n)
      fun m => by have h1 := hneg n m; have := hsum m; linarith
  -- the functions that omit `0` and `1`
  obtain ⟨b', hb', hb'n, hb's⟩ := exists_nearest (B := B) F.hp n
  set w := -(b' - pt B n) with hw
  have hwn : ‖w‖ = sp B n := by rw [hw, norm_neg, hb's]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact hsn)
  have hr := F.r_pos
  set g : ℂ → ℂ := fun u => ((f c)^[i] ((α * r : ℝ) * u) + pt B n) / w with hg
  have h6 := hsmall g (by
      refine Differentiable.differentiableOn ?_
      exact (((diff_iter i).comp (differentiable_id.const_mul _)).add_const _).div_const _)
          (fun u hu => by
      have hx : ‖((α * r : ℝ) : ℂ) * u‖ < α * r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.1 hu)
      have h7 := hhit _ hx (i + 1) hip
      rw [Function.iterate_succ_apply'] at h7
      constructor
      · intro h8
        have h9 : (f c)^[i] ((α * r : ℝ) * u) = -pt B n := by
          have := (div_eq_zero_iff.1 h8).resolve_right hw0; linear_combination this
        rw [h9, show f c (-pt B n) = f c (pt B n) by rw [Quad.f_eq, Quad.f_eq, neg_sq]] at h7
        exact h7 (iter_mem (pt_mem B n) 1)
      · intro h8
        have h9 : (f c)^[i] ((α * r : ℝ) * u) = -b' := by
          have := (div_eq_one_iff_eq hw0).1 h8; linear_combination this + hw
        rw [h9, show f c (-b') = f c b' by rw [Quad.f_eq, Quad.f_eq, neg_sq]] at h7
        exact h7 (iter_mem hb' 1)) (by
      simp only [hg, mul_zero]
      change ‖(z i + pt B n) / w‖ ≤ δ
      rw [hzy, norm_div, hwn, show -y + pt B n = -(y - pt B n) by ring, norm_neg]
      exact ((div_le_iff₀ hsn).2 hyn).trans hh3)
  -- the coefficient of `u²`
  have h7 := coeff_bound (c := c) hi0 (a := α * r) (by positivity) (b := pt B n) hw0 h6
  rw [hwn] at h7
  have h8 : α ^ 2 * (c' * (c₁₂ / 2 * sp B n)) ≤ α ^ 2 * (‖Pil c i‖ * r ^ 2) := by gcongr
  have h9 : α ^ 2 * (c' * c₁₂) * sp B n ≤ 32 * ε₀ * sp B n := by
    have : ‖Pil c i‖ * (α * r) ^ 2 = α ^ 2 * (‖Pil c i‖ * r ^ 2) := by ring
    rw [this] at h7
    linarith
  exact absurd (le_of_mul_le_mul_right h9 hsn) (not_le.2 hε₀)

end one

/-! ## 12. The first case, Step 5 -/

lemma finite_of_sep' {S : Set ℂ} {d : ℝ} (hd : 0 < d) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ ‖a - b‖)
    {R : ℝ}
    (hR : ∀ a ∈ S, ‖a‖ ≤ R) : S.Finite := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : ((fun z : ℂ => z / d) '' S).Finite := by
    refine finite_of_sep (R := R / d) ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [← sub_div, norm_div, norm_real, Real.norm_of_nonneg hd.le, one_le_div hd]
      exact hs a ha b hb fun h => hab (by rw [h])
    · rintro _ ⟨a, ha, rfl⟩
      rw [norm_div, norm_real, Real.norm_of_nonneg hd.le]; have := hR a ha; gcongr
  exact h1.of_finite_image fun a _ b _ hab => by
    simpa [div_left_inj₀ hd'] using hab

/-- **Step 5: continuation.** Polynomials that converge to the identity near `0`, and whose
critical values keep a
fixed distance from `0` and from each other, converge to the identity locally uniformly on the
plane. -/
theorem spread_plane {ι : Type*} {𝒰 : Ultrafilter ι} {P : ι → Polynomial ℂ} {V : ι → Set ℂ}
    {h d : ℝ} (hh : 0 < h)
    (hd : 0 < d) (h0 : IdAt 𝒰 (fun n => (P n).eval) 0)
    (hcrit : ∀ᶠ n in 𝒰, ∀ x, (P n).derivative.eval x = 0 → (P n).eval x ∈ V n)
    (hfar : ∀ᶠ n in 𝒰, ∀ v ∈ V n, h ≤ ‖v‖) (hsep : ∀ᶠ n in 𝒰, ∀ v ∈ V n, ∀ w ∈ V n,
        v ≠ w → d ≤ ‖v - w‖) :
    ∀ x, IdAt 𝒰 (fun n => (P n).eval) x := by
  -- the limit set of the critical values
  set S : Set ℂ := {x | ∀ r > 0, ∀ᶠ n in 𝒰, ∃ v ∈ V n, ‖v - x‖ < r}
  have hSsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ ‖a - b‖ := fun a ha b hb hab => by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    set r := min (‖a - b‖ / 3) ((d - ‖a - b‖) / 3)
    have hr : 0 < r := lt_min (by positivity) (by linarith)
    have hr1 : r ≤ ‖a - b‖ / 3 := min_le_left _ _
    have hr2 : r ≤ (d - ‖a - b‖) / 3 := min_le_right _ _
    obtain ⟨n, ⟨v, hv, hva⟩, ⟨w, hw, hwb⟩, hn⟩ := ((ha r hr).and ((hb r hr).and hsep)).exists
    by_cases hvw : v = w
    · rw [hvw] at hva
      have := norm_sub_le_norm_sub_add_norm_sub a w b
      rw [norm_sub_rev a w] at this; linarith
    · have h1 := hn v hv w hw hvw
      have h2 := norm_sub_le_norm_sub_add_norm_sub v a w
      have h3 := norm_sub_le_norm_sub_add_norm_sub a b w
      rw [norm_sub_rev b w] at h3; linarith
  have hScount : S.Countable := by
    have : S = ⋃ N : ℕ, S ∩ closedBall 0 N := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun hx => (exists_nat_ge ‖x‖).imp fun N hN => ⟨hx, hN⟩, fun ⟨_, hx, _⟩ => hx⟩
    rw [this]
    refine countable_iUnion fun N => Set.Finite.countable ?_
    refine finite_of_sep' hd (R := N) ?_ ?_
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab; exact hSsep a ha b hb hab
    · rintro a ⟨-, ha⟩; simpa using ha
  have hconn : IsPreconnected Sᶜ := (hScount.isConnected_compl_of_one_lt_rank (by
      simp)).isPreconnected
  have hW : IsOpen {x | IdAt 𝒰 (fun n => (P n).eval) x} := IdAt.isOpen _ _
  have hmain : Sᶜ ⊆ {x | IdAt 𝒰 (fun n => (P n).eval) x} := by
    refine hconn.subset_of_closure_inter_subset hW ⟨0, fun h1 => ?_, h0⟩ ?_
    · obtain ⟨n, ⟨v, hv, hv'⟩, h2⟩ := ((h1 h hh).and hfar).exists
      rw [sub_zero] at hv'; exact absurd (h2 v hv) (not_le.2 hv')
    · rintro x ⟨hxc, hxS⟩
      have hx : ∃ r > 0, ∀ᶠ n in 𝒰, ∀ v ∈ V n, r ≤ ‖v - x‖ := by
        simp only [S, mem_compl_iff, mem_ofPred_eq] at hxS
        push Not at hxS
        obtain ⟨r, hr, h1⟩ := hxS
        exact ⟨r, hr, h1⟩
      obtain ⟨r, hr, hrV⟩ := hx
      obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 20) (by positivity)
      have hx' : IdAt 𝒰 (fun n => (P n).eval) x' := hx'
      refine IdAt.spread (r := r / 10) (by positivity)
        (Eventually.of_forall fun n => (P n).differentiable.differentiableOn)
            ?_ hx' x (by rw [mem_ball]; linarith)
      have h1 := hx'.deriv_tendsto ⟨1, one_pos, Eventually.of_forall fun n => (P
          n).differentiable.differentiableOn⟩
      obtain ⟨s, hs, h2⟩ := hx'
      filter_upwards [h1.eventually (ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num)),
          h2 (r / 10) (by positivity),
        hrV, hcrit] with n h3 h4 h5 h6
      have h3 : dist (deriv (fun x => (P n).eval x) x') 1 < 1 / 4 := h3
      rw [Polynomial.deriv, dist_eq_norm] at h3
      have h7 := h4 x' (mem_ball_self hs)
      have h8 := Near.exists_branch (P n) (a := x') (R := r / 2) (by positivity) fun y hy hyb => by
        have h9 := h5 _ (h6 y hy)
        rw [mem_ball_iff_norm] at hyb
        rw [dist_comm, dist_eq_norm] at hxx'
        have h10 : (P n).eval y - x = ((P n).eval y - (P n).eval x') + ((P n).eval x' - x')
            + (x' - x) := by ring
        rw [h10] at h9
        have := h9.trans norm_add₃_le
        linarith
      refine h8.mono (ball_subset_ball ?_)
      have h9 : ‖(P n).derivative.eval x'‖ ≤ 5 / 4 := by
        have := norm_add_le ((P n).derivative.eval x' - 1) 1
        rw [sub_add_cancel, norm_one] at this; linarith
      have h10 : 3 / 4 ≤ ‖(P n).derivative.eval x'‖ := by
        have := norm_sub_norm_le 1 ((P n).derivative.eval x')
        rw [norm_one, norm_sub_rev] at this; linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  intro x
  by_cases hx : x ∈ S
  · refine IdAt.of_sphere (r := d / 2) (by positivity)
      (Eventually.of_forall fun n => (P n).differentiable.differentiableOn) fun w hw => hmain
          fun hwS => ?_
    rw [mem_sphere_iff_norm] at hw
    have := hSsep w hwS x hx fun h => by rw [h, sub_self, norm_zero] at hw; linarith
    linarith
  · exact hmain hx

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ}

/-- The return in the coordinate `x` is a polynomial. -/
lemma exists_poly_iter (c : ℂ) (m : ℕ) : ∃ P : Polynomial ℂ, ∀ z, P.eval z = (f c)^[m] z := by
  induction m with
  | zero => exact ⟨Polynomial.X, fun z => by simp⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P ^ 2 + Polynomial.C c, fun z => ?_⟩
    rw [Function.iterate_succ_apply', ← hP]; simp [Quad.f_eq]

lemma exists_poly_GG (j : ℕ) : ∃ P : Polynomial ℂ, P.eval = GG B j := by
  obtain ⟨P, hP⟩ := exists_poly_iter c p
  refine ⟨Polynomial.C (lm B j 0)⁻¹ * (P.comp (Polynomial.C (pt B 0) + Polynomial.C (lm B j 0)
      * Polynomial.X) -
    Polynomial.C (pt B 0)), funext fun x => ?_⟩
  simp [hP, GG, PsiI, Psi, Polynomial.eval_comp]; ring

/-- The critical values of `G` are the points `Ψ⁻¹(z_l)`, `1 ≤ l ≤ p`. -/
lemma GG_crit (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) {x : ℂ} (hx : deriv (GG B j) x = 0) :
    ∃ l, 1 ≤ l ∧ l ≤ p ∧ GG B j x = PsiI B j 0 ((f c)^[l] 0) := by
  have h1 : HasDerivAt (Psi B j 0) (lm B j 0) x := by
    have : HasDerivAt (Psi B j 0) (lm B j 0 * 1) x := ((hasDerivAt_id' x).const_mul (lm B j
        0)).const_add (pt B 0)
    rwa [mul_one] at this
  have h2 := Quad.hasDerivAt_iterate c (Psi B j 0 x) p
  have h3 : HasDerivAt (fun x => (f c)^[p] (Psi B j 0 x))
      ((∏ k ∈ Finset.range p, 2 * (f c)^[k] (Psi B j 0 x)) * lm B j 0) x := HasDerivAt.comp (h₂ :=
          (f c)^[p]) x h2 h1
  have h4 : HasDerivAt (GG B j)
      ((∏ k ∈ Finset.range p, 2 * (f c)^[k] (Psi B j 0 x)) * lm B j 0 / lm B j 0) x :=
          (h3.sub_const _).div_const _
  rw [h4.deriv, mul_div_cancel_right₀ _ (lm_ne B hμ hj 0), Finset.prod_eq_zero_iff] at hx
  obtain ⟨k, hk, hk0⟩ := hx
  have hk := Finset.mem_range.1 hk
  have hk0 : (f c)^[k] (Psi B j 0 x) = 0 := (mul_eq_zero.1 hk0).resolve_left two_ne_zero
  refine ⟨p - k, by omega, by omega, ?_⟩
  rw [GG]; congr 1
  have : (f c)^[p] (Psi B j 0 x) = (f c)^[p - k] ((f c)^[k] (Psi B j 0 x)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
  rw [this, hk0]

end one

/-- **Lemma A.2(a) in the first case.** -/
theorem first_case {T : CuspTheory} (N : CuspLemmas T) (hS : Near.Schottky) {𝒰 : Ultrafilter ℕ}
    {c : ℕ → ℂ} {p : ℕ → ℕ}
    [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ} (hp : ∀ n, 2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n))
    (hG : IdAt 𝒰 (fun n => GG (B n) (j n)) 0) (hF : FirstCase T 𝒰 B) : ∀ x, IdAt 𝒰 (fun n => GG (B
        n) (j n)) x := by
  obtain ⟨ρ₀, C, hρ, hρ3, hC, h25⟩ := N.l25 K hK
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₁, hC₁, h22⟩ := N.l22
  obtain ⟨C₂, h24⟩ := N.l24
  have h21' : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e :=
      fun E e h1 h2 =>
    ⟨(h21 E e h1 h2).1, (h21 E e h1 h2).2.1⟩
  have hC0 : 0 < C := by linarith
  -- a statement of the first case with the constants of Lemma 2.3
  have hFS : ∀ ε > 0, ∃ ε' C' k : ℝ, 0 < ε' ∧ ε' < 1 ∧ 1 ≤ C' ∧ 0 < k ∧ Seen T (1 - ε') C' k ∧
      ∀ᶠ n in 𝒰, FirstAt T (B n) ε ε' := fun ε hε => by
    obtain ⟨ε', h1, h2, h3⟩ := hF ε hε
    obtain ⟨C', k, h4, h5, h6⟩ := N.l23 (1 - ε') (by linarith) (by linarith)
    exact ⟨ε', C', k, h1, h2, h4, h5, h6, h3⟩
  have hK1 : (0 : ℝ) < (1 + K)⁻¹ := by positivity
  -- Step 3, for a given `h₁`
  have hstep3 : ∀ h₁ > 0, ∃ d c' : ℝ, 0 < d ∧ 0 < c' ∧ ∀ᶠ n in 𝒰, ∀ r, Frame (B n) K ρ₀ C r → ∀ l,
      1 ≤ l → l ≤ p n →
      (∀ m, h₁ * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) →
      (∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖) ∧
      ∀ D, (∀ m, D ≤ ‖(f (c n))^[l] 0 - pt (B n) m‖) → c' * D ≤ ‖Pil (c n) l‖ * r ^ 2 :=
          fun h₁ hh₁ => by
    have hε₂ : 0 < min (min ρ₀ (h₁ / C)) (1 + K)⁻¹ := by positivity
    have hε₃ : 0 < min (1 / 3) (1 + K)⁻¹ := by positivity
    obtain ⟨e2, e2p, e2l, hf2⟩ := hF _ hε₂
    obtain ⟨e3, e3p, e3l, hf3⟩ := hF _ hε₃
    have hm : 0 < min e2 e3 := lt_min e2p e3p
    have hm1 : min e2 e3 < 1 := (min_le_left _ _).trans_lt e2l
    obtain ⟨C', k, hC', hk, hseen⟩ := N.l23 (1 - min e2 e3) (by linarith) (by linarith)
    refine ⟨k * min (min ρ₀ (h₁ / C)) (1 + K)⁻¹,
      min k h₁ / C' / (C₀ ^ 2 * Real.exp (Real.log (2 * C' / min k h₁) + 2 * C₁)), by positivity,
          ?_, ?_⟩
    rotate_left 1
    · filter_upwards [hf2, hf3] with n g2 g3 r Fr l hl hlp hz
      obtain ⟨a1, a2⟩ := Fr.step3 N hh₁ (g2.mono (min_le_left _ _)) (g3.mono (min_le_right _ _))
          hseen hC' hk hC₀ hC₁
        h21' h22 hl hlp hz
      exact ⟨fun i hi => (a1 i hi).imp fun m hm => by rw [mul_assoc]; exact hm, a2⟩
    · have : 0 < min k h₁ := lt_min hk hh₁
      positivity
  -- Step 1
  obtain ⟨ε₁, C'₁, k₁, e1, e2, hC'₁, hk₁, hseen₁, hf₁⟩ := hFS (min ρ₀ C⁻¹) (lt_min hρ (inv_pos.2
      hC0))
  obtain ⟨α, hα, hα1, hαk⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ C'₁ * α ^ 2 < k₁ := by
    have hC'p : 0 < C'₁ := by linarith
    refine ⟨min (1 / 2) (k₁ / (2 * C'₁)), by positivity, (min_le_left _ _).trans_lt (by norm_num),
        ?_⟩
    set a := min (1 / 2) (k₁ / (2 * C'₁))
    have ha : 0 < a := by positivity
    have h1 : a ≤ 1 / 2 := min_le_left _ _
    have h2 : a ≤ k₁ / (2 * C'₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  -- Step 4
  set c₁₂ := Real.exp (-(Real.log 2 + 4 * Real.log K + 2 * C₂)) / C₀
  have hc₁₂ : 0 < c₁₂ := by positivity
  obtain ⟨_, c', _, hc', h3⟩ := hstep3 (c₁₂ / 2) (by positivity)
  set ε₀ := α ^ 2 * (c' * c₁₂) / 64
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀' : 32 * ε₀ < α ^ 2 * (c' * c₁₂) := by
    have : 0 < α ^ 2 * (c' * c₁₂) := by positivity
    simp only [ε₀]; linarith
  obtain ⟨δ, hδ, hsmall⟩ := small_of_omit hS hε₀
  obtain ⟨h, hh, hh1, hh2, hh3, hh4⟩ : ∃ h > 0, C * (C * h) < ρ₀ ∧ C * h ≤ c₁₂ / 2 ∧ C * h ≤ δ ∧ C
      * h < (1 + K)⁻¹ := by
    set q := min (min (ρ₀ / (2 * C)) (c₁₂ / 2)) (min δ ((1 + K)⁻¹ / 2))
    have hq : 0 < q := by positivity
    have q1 : q ≤ ρ₀ / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have q2 : q ≤ c₁₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have q3 : q ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have q4 : q ≤ (1 + K)⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨q / C, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ hC0.ne']
    refine ⟨?_, q2, q3, by linarith⟩
    rw [le_div_iff₀ (by positivity)] at q1; linarith
  obtain ⟨d, _, hd, _, h5⟩ := hstep3 h hh
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 := hμ.eventually_ne one_ne_zero
  have hμ2 : ∀ᶠ n in 𝒰, ‖(B n).mult‖ ≤ 2 := by
    have := hμ.norm
    rw [norm_one] at this
    exact this.eventually_le_const one_lt_two
  -- the critical values are separated
  have key : ∀ᶠ n in 𝒰, (∀ l, 1 ≤ l → l ≤ p n → ∀ m, h * sp (B n) m ≤ ‖(f (c n))^[l] 0 - pt (B n)
      m‖) ∧
      ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, ∃ m, d * sp (B n) m ≤ ‖(f (c n))^[l] 0 - (f (c n))^[i] 0‖ :=
          by
    filter_upwards [hμ0, hμ2, hf₁, h3, h5] with n g0 g2 g3 g4 g5
    obtain ⟨r, hr, hr1, hr2⟩ := exists_r (B n) g0
    have Fr : Frame (B n) K ρ₀ C r := ⟨hp n, g0, hK, hL n, h25 _ _ (B n) (hp n) g0 g2 (hL n), hρ,
        hρ3, hC, hr, hr1, hr2⟩
    have hneg := Fr.neg_apart g2 hC₀ h21' (h24 _ _ (B n) K (hp n) g0 hK (hL n))
    have hall := Fr.step4 hc₁₂ hneg hα (fun x hx => Fr.step1 g3 hseen₁ hC'₁ hα hα1 hαk hx)
      (fun l hl hlp hz => (g4 r Fr l hl hlp hz).2) hε₀' hsmall hh hh1 hh2 hh3 hh4
    exact ⟨hall, fun l hl hlp => (g5 r Fr l hl hlp (hall l hl hlp)).1⟩
  have hsℓ : ∀ n m, ‖ell (B n) (j n)‖ ≤ sp (B n) m := fun n m => by
    obtain ⟨w, hw, hwm⟩ := exists_other (B := B n) (hp n) m
    refine (le_infDist (show (pts (B n) \ {pt (B n) m}).Nonempty from ⟨w, hw, hwm⟩)).2 fun z hz =>
        ?_
    rw [dist_comm, dist_eq_norm]; exact (hcl n).sep hz.1 (pt_mem _ _) hz.2
  choose P hP using fun n => exists_poly_GG (B n) (j n)
  have hPG : (fun n => (P n).eval) = fun n => GG (B n) (j n) := funext hP
  have := spread_plane (𝒰 := 𝒰) (P := P) (V := fun n => {v | ∃ l, 1 ≤ l ∧ l ≤ p n ∧ v = PsiI (B n)
      (j n) 0 ((f (c n))^[l] 0)})
    hh hd (by rw [hPG]; exact hG) ?_ ?_ ?_
  · rw [hPG] at this; exact this
  · filter_upwards [hμ0] with n g0 x hx
    have h1 : deriv (GG (B n) (j n)) x = 0 := by rw [← hP n, ← hx]; exact Polynomial.deriv _
    have h2 := GG_crit (B n) g0 (hj n) h1
    rw [← hP n] at h2; exact h2
  · filter_upwards [key] with n g
    obtain ⟨g1, -⟩ := g
    rintro v ⟨l, hl, hlp, rfl⟩
    rw [norm_PsiI, lm_zero, le_div_iff₀ (norm_pos_iff.2 (hj n))]
    exact (mul_le_mul_of_nonneg_left (hsℓ n 0) hh.le).trans (g1 l hl hlp 0)
  · filter_upwards [key] with n g
    obtain ⟨-, g2⟩ := g
    have : ∀ l, 1 ≤ l → l ≤ p n → ∀ i < l, d ≤ ‖PsiI (B n) (j n) 0 ((f (c n))^[l] 0) - PsiI (B n)
        (j n) 0 ((f (c n))^[i] 0)‖ :=
      fun l hl hlp i hi => by
        obtain ⟨m, hm⟩ := g2 l hl hlp i hi
        rw [PsiI_sub, norm_div, lm_zero, le_div_iff₀ (norm_pos_iff.2 (hj n))]
        exact (mul_le_mul_of_nonneg_left (hsℓ n m) hd.le).trans hm
    rintro v ⟨l, hl, hlp, rfl⟩ w ⟨i, hi, hip, rfl⟩ hvw
    rcases lt_trichotomy l i with h1 | h1 | h1
    · rw [norm_sub_rev]; exact this i hi hip l h1
    · exact absurd (by rw [h1]) hvw
    · exact this l hl hlp i h1

/-! ## 13. The second case, Steps 1 and 2: the costs vanish, and separation at every point of `B` -/

section one
variable {T : CuspTheory} {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {K ε : ℝ}

lemma window {g : ZMod p → ℝ} (hg : ∀ i, 0 ≤ g i) (i₀ : ZMod p) {k : ℕ} (hk : k ≤ p) :
    ∑ j ∈ Finset.range k, g (i₀ + j) ≤ ∑ i, g i := by
  have hinj : InjOn (fun j : ℕ => i₀ + (j : ZMod p)) (Finset.range k : Set ℕ) := fun a ha b hb hab
      => by
    have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have h1 := add_left_cancel hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h1
    exact h1
  rw [← Finset.sum_image (f := g) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

open Classical in
/-- `E ⊇ B` and `E' ⊇ E ∪ f(E) ∪ {c}`: the situation of (2.3) and (A.2). -/
structure Step (B : Cycle c p) (E E' : Finset ℂ) : Prop where
  sub : bfin B ⊆ E
  le : E ⊆ E'
  crit : c ∈ E'
  inv : ∀ e ∈ E, f c e ∈ E'

lemma Step.mem {E E' : Finset ℂ} (h : Step B E E') (i : ZMod p) : B.b i ∈ E := h.sub ((mem_bfin
    B).2 (mem_range_self i))

lemma Step.two {E E' : Finset ℂ} (h : Step B E E') (hp : 2 ≤ p) : 2 ≤ E.card :=
  hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card h.sub))

lemma Step.pre {E E' : Finset ℂ} (h : Step B E E') : E ⊆ preim c E' := fun e he => mem_preim.2
    (h.inv e he)

/-- One step along the cycle for the cusp radii (the second identity of (A.2)). -/
lemma Step.log_R (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) {E E' : Finset ℂ}
    (h : Step B E E') (i : ZMod p) :
    Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1)) =
      Real.log ‖2 * B.b i‖ + Real.log (T.R E (B.b i)) - T.cost E (preim c E') (B.b i) := by
  have hE := h.two hp
  have hE' : 2 ≤ E'.card := hE.trans (Finset.card_le_card h.le)
  have hP : 2 ≤ (preim c E').card := hE.trans (Finset.card_le_card h.pre)
  have h0 : B.b i ≠ 0 := B.b_ne hμ i
  have h1 : f c (B.b i) = B.b (i + 1) := (B.step i).symm
  have h2 := N.cover c E' hE' h.crit _ h0 (h.inv _ (h.mem i))
  rw [h1] at h2
  have r1 := CuspTheory.R_pos (T := T) hE (h.mem (i + 1))
  have r2 := CuspTheory.R_pos (T := T) hE' (h.le (h.mem (i + 1)))
  have r3 := CuspTheory.R_pos (T := T) hE (h.mem i)
  have r4 := CuspTheory.R_pos (T := T) hP (h.pre (h.mem i))
  have h3 : 0 < ‖2 * B.b i‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero h0)
  rw [CuspTheory.cost, CuspTheory.cost, Real.log_div r1.ne' r2.ne', Real.log_div r3.ne' r4.ne',
      ← h2,
    Real.log_mul h3.ne' r4.ne']
  ring

lemma sum_log (hμ : B.mult ≠ 0) : ∑ i, Real.log ‖2 * B.b i‖ = Real.log ‖B.mult‖ := by
  rw [Cycle.mult, norm_prod, Real.log_prod]
  exact fun i _ => (norm_pos_iff.2 (mul_ne_zero two_ne_zero (B.b_ne hμ i))).ne'

/-- The costs of the full preimage add up to `log |μ|` plus the costs of `E'`. -/
lemma Step.sum_pre (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) {E E' : Finset ℂ}
    (h : Step B E E') :
    ∑ i, T.cost E (preim c E') (B.b i) = Real.log ‖B.mult‖ + ∑ i, T.cost E E' (B.b i) := by
  have h1 : ∑ i : ZMod p, (Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1))) =
      ∑ i, (Real.log ‖2 * B.b i‖ + Real.log (T.R E (B.b i)) - T.cost E (preim c E') (B.b i)) :=
    Finset.sum_congr rfl fun i _ => h.log_R N hp hμ i
  have h2 : ∑ i : ZMod p, (Real.log (T.R E (B.b (i + 1))) - T.cost E E' (B.b (i + 1))) =
      ∑ i, (Real.log (T.R E (B.b i)) - T.cost E E' (B.b i)) :=
    _root_.Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun i => Real.log (T.R E (B.b i))
        - T.cost E E' (B.b i)
  rw [h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_log hμ] at h1
  linarith

/-- **Step 2**, for one member: (A.7) with an explicit constant. -/
theorem separation (N : CuspLemmas T) (hp : 2 ≤ p) (hμ : B.mult ≠ 0) (hμ2 : ‖B.mult‖ ≤ 2)
    (_hK : 1 ≤ K)
    (_hL : RatioLe B K) {C₀ C₂ : ℝ} (hC₀ : 1 ≤ C₀)
    (h21 : ∀ E e, 2 ≤ E.card → e ∈ E → esp E e ≤ T.R E e ∧ T.R E e ≤ C₀ * esp E e)
    (h24 : ∑ i, (T.cost (bfin B) (insert c (bfin B)) (B.b i) +
      T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) ≤ Real.log ‖B.mult‖ + 4 * Real.log K
          + 2 * C₂)
    {Y Y' : Finset ℂ} (h : Step B Y Y') (hcost : ∑ i, T.cost Y Y' (B.b i) ≤ 1) (hε : 0 < ε)
        (hap : Apart B Y ε) (m : ℕ) :
    min 1 ε / C₀ ^ 2 * Real.exp (-(2 * Real.log 2 + 1 + 4 * Real.log K + 2 * C₂))
        * sp B m ≤ esp Y (pt B m) := by
  classical
  have h0 : Step B (bfin B) (insert c (bfin B)) := ⟨subset_rfl, Finset.subset_insert _ _,
      Finset.mem_insert_self _ _,
    fun e he => Finset.mem_insert_of_mem ((mem_bfin B).2 (iter_mem ((mem_bfin B).1 he) 1))⟩
  have hE := h.two hp
  have hE0 := h0.two hp
  have hC : 0 < C₀ := by linarith
  have hlog : Real.log ‖B.mult‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 hμ) hμ2
  set d : ZMod p → ℝ := fun i => Real.log (T.R Y (B.b i)) - Real.log (T.R (bfin B) (B.b i))
  set C' : ZMod p → ℝ := fun i => T.cost Y (preim c Y') (B.b i)
  set κ : ZMod p → ℝ := fun i => T.cost (bfin B) (insert c (bfin B)) (B.b i)
  have p1 : ∀ i, 0 ≤ C' i := fun i => CuspTheory.cost_nonneg hE (h.mem i) h.pre
  have p2 : ∀ i, 0 ≤ κ i := fun i => CuspTheory.cost_nonneg hE0 (h0.mem i) h0.le
  have p3 : ∀ i, 0 ≤ T.cost (bfin B) (preim c (insert c (bfin B))) (B.b i) := fun i =>
    CuspTheory.cost_nonneg hE0 (h0.mem i) h0.pre
  have p4 : ∀ i, 0 ≤ T.cost Y Y' (B.b i) := fun i => CuspTheory.cost_nonneg hE (h.mem i) h.le
  have hstep : ∀ i, d i - C' i - κ (i + 1) ≤ d (i + 1) := fun i => by
    have a1 := h.log_R N hp hμ i
    have a2 := h0.log_R N hp hμ i
    have := p3 i
    have := p4 (i + 1)
    simp only [d, C', κ]; linarith
  obtain ⟨m₀, hm₀⟩ := hap
  have hchain : ∀ k : ℕ, d m₀ - ∑ j ∈ Finset.range k, C' (m₀ + j) - ∑ j ∈ Finset.range k,
      κ (m₀ + 1 + j) ≤ d (m₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (m₀ + k)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [show (m₀ : ZMod p) + ((k + 1 : ℕ) : ZMod p) = m₀ + k + 1 by push_cast; ring,
        show (m₀ : ZMod p) + 1 + k = m₀ + k + 1 by ring]
      linarith
  obtain ⟨k, hk, hkm⟩ : ∃ k ≤ p, (m₀ : ZMod p) + k = m := by
    refine ⟨((m : ZMod p) - m₀).val, (ZMod.val_lt _).le, ?_⟩
    rw [ZMod.natCast_zmod_val]; ring
  have h1 := hchain k
  rw [hkm] at h1
  have h2 := window p1 (m₀ : ZMod p) hk
  have h3 := window p2 ((m₀ : ZMod p) + 1) hk
  have h4 : ∑ i, C' i ≤ Real.log 2 + 1 := by
    have := h.sum_pre N hp hμ
    simp only [C']; linarith
  have h5 : ∑ i, κ i ≤ Real.log 2 + 4 * Real.log K + 2 * C₂ := by
    rw [Finset.sum_add_distrib] at h24
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p3 i
    simp only [κ]; linarith
  -- the start
  have hs := sp_pos (B := B) hp m₀
  have hmem : ∀ m : ℕ, pt B m ∈ Y := fun m => h.mem _
  have h6 : min 1 ε * sp B m₀ ≤ esp Y (pt B m₀) := le_esp hE fun y hy hyb => by
    rw [norm_sub_rev]
    by_cases hyB : y ∈ pts B
    · exact (mul_le_of_le_one_left hs.le (min_le_left _ _)).trans (sp_le hyB hyb)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans (hm₀ y hy hyB)
  have hm1 : 0 < min 1 ε := lt_min one_pos hε
  have b1 := (h21 Y _ hE (hmem m₀)).1
  have b2 := (h21 (bfin B) _ hE0 (h0.mem (m₀ : ZMod p))).2
  have b3 := (h21 Y _ hE (hmem m)).2
  have b4 := (h21 (bfin B) _ hE0 (h0.mem (m : ZMod p))).1
  change T.R (bfin B) (pt B m₀) ≤ C₀ * esp (bfin B) (pt B m₀) at b2
  change esp (bfin B) (pt B m) ≤ T.R (bfin B) (pt B m) at b4
  rw [esp_bfin] at b2 b4
  have r1 : 0 < T.R Y (pt B m₀) := CuspTheory.R_pos hE (hmem m₀)
  have r2 : 0 < T.R (bfin B) (pt B m₀) := CuspTheory.R_pos hE0 (h0.mem (m₀ : ZMod p))
  have r3 : 0 < T.R Y (pt B m) := CuspTheory.R_pos hE (hmem m)
  have r4 : 0 < T.R (bfin B) (pt B m) := CuspTheory.R_pos hE0 (h0.mem (m : ZMod p))
  set A := 2 * Real.log 2 + 1 + 4 * Real.log K + 2 * C₂
  have h7 : Real.log (min 1 ε / C₀) ≤ d m₀ := by
    change _ ≤ Real.log (T.R Y (pt B m₀)) - Real.log (T.R (bfin B) (pt B m₀))
    rw [← Real.log_div r1.ne' r2.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hC r2]
    calc min 1 ε * T.R (bfin B) (pt B m₀) ≤ min 1 ε * (C₀ * sp B m₀) := by gcongr
      _ = C₀ * (min 1 ε * sp B m₀) := by ring
      _ ≤ C₀ * T.R Y (pt B m₀) := by gcongr; exact h6.trans b1
      _ = _ := by ring
  have h8 : Real.log (min 1 ε / C₀) + -A ≤ Real.log (T.R Y (pt B m) / T.R (bfin B) (pt B m)) := by
    rw [Real.log_div r3.ne' r4.ne']
    change _ ≤ d m
    simp only [A]; linarith
  have h9 := Real.exp_le_exp.2 h8
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity), le_div_iff₀ r4]
      at h9
  have hsm := sp_pos (B := B) hp m
  have h10 : min 1 ε / C₀ * Real.exp (-A) * sp B m ≤ C₀ * esp Y (pt B m) :=
    (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (h9.trans b3)
  rw [show min 1 ε / C₀ ^ 2 * Real.exp (-A) * sp B m = min 1 ε / C₀ * Real.exp (-A) * sp B m / C₀ by
    field_simp, div_le_iff₀ hC]
  linarith

end one

section seq
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)}

open Classical in
/-- What Steps 1 and 2 give: sets `Y ⊇ B` in which the points of `B` keep a definite share of
their spacing, and for
which the iterates of `f` are close to rotations in the cusp charts, (A.6). -/
structure Second (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n))
    (Y : ℕ → Finset ℂ) (c₃ : ℝ) : Prop where
  pos : 0 < c₃
  sub : ∀ᶠ n in 𝒰, bfin (B n) ⊆ Y n ∧ (Y n).card ≤ 2 * p n
  sep : ∀ᶠ n in 𝒰, ∀ m, c₃ * sp (B n) m ≤ esp (Y n) (pt (B n) m)
  rot : ∀ h ε : ℝ, 0 < h → h < 1 → 0 < ε → ∀ᶠ n in 𝒰, ∀ m l, 1 ≤ l → l ≤ p n → ∃ (Φ : ℂ → ℂ)
      (ζ : ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (f (c n))^[l] (T.χ (Y n) (pt (B n) m) t) = T.χ (Y n) (pt (B n)
          (m + l)) (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = p n → ζ = (B n).mult / ‖(B n).mult‖)

theorem second_of_case {T : CuspTheory} (N : CuspLemmas T) (hp : ∀ n, 2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (h : SecondCase T 𝒰 B) : ∃ Y c₃, Second T 𝒰 B Y c₃ := by
  classical
  obtain ⟨ε, hε, Y, v, h1, h2⟩ := h
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₂, h24⟩ := N.l24
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 := hμ.eventually_ne one_ne_zero
  have hμn : Tendsto (fun n => ‖(B n).mult‖) 𝒰 (𝓝 1) := by simpa using hμ.norm
  have hstep : ∀ᶠ n in 𝒰, Step (B n) (Y n) (insert (v n) (Y n)) := h1.mono fun n ⟨g, _⟩ =>
    ⟨g.sub, Finset.subset_insert _ _, by rcases g.crit with h | h <;> simp [h], fun e he => by
      rcases g.inv e he with h | h <;> simp [h]⟩
  -- Step 1: the costs vanish
  have hcost : ∀ τ > 0, ∀ᶠ n in 𝒰, ∑ i, T.cost (Y n) (insert (v n) (Y n)) ((B n).b i) ≤ τ :=
      fun τ hτ => by
    rcases h2 with h2 | ⟨h2, h3⟩
    · filter_upwards [h2, hstep] with n h4 h5
      rw [Finset.insert_eq_of_mem h4]
      refine (Finset.sum_eq_zero fun i _ => ?_).le.trans hτ.le
      rw [CuspTheory.cost, div_self (CuspTheory.R_pos (h5.two (hp n)) (h5.mem i)).ne', Real.log_one]
    · obtain ⟨a, ha0, ha1, h4⟩ := N.p32 τ hτ
      filter_upwards [h2, h3 a ha1, hstep] with n h5 h6 h7
      have h8 := h4 (Y n) (bfin (B n)) (v n) (h7.two (hp n)) h7.sub h5 fun e he t ht => by
        obtain ⟨m, -, rfl⟩ := exists_pt (B n) ((mem_bfin (B n)).1 he)
        exact h6 m t ht
      rw [bfin, Finset.sum_image fun i _ k _ hik => (B n).inj hik] at h8
      exact h8
  refine ⟨Y, min 1 ε / C₀ ^ 2 * Real.exp (-(2 * Real.log 2 + 1 + 4 * Real.log K + 2 * C₂)), ?_,
      ?_, ?_, ?_⟩
  · have : 0 < min 1 ε := lt_min one_pos hε
    have : 0 < C₀ := by linarith
    positivity
  · exact h1.mono fun n h => ⟨h.1.sub, h.1.card⟩
  · filter_upwards [hμ0, hμn.eventually_le_const one_lt_two, hstep, hcost 1 one_pos, h1]
      with n g0 g2 g3 g4 g5 m
    exact separation N (hp n) g0 g2 hK (hL n) hC₀ (fun E e a b => ⟨(h21 E e a b).1,
        (h21 E e a b).2.1⟩)
      (h24 _ _ (B n) K (hp n) g0 hK (hL n)) g3 g4 hε g5.2 m
  · intro h e hh hh1 he
    obtain ⟨τ, hτ, h34⟩ := N.p34 h e hh hh1 he
    filter_upwards [hstep, hcost τ hτ, hμn.eventually (ball_mem_nhds _ hτ)] with n g1 g2 g3 m l hl
        hlp
    exact h34 _ _ (B n) (Y n) _ (hp n) (by rw [← Real.dist_eq]; exact g3) g1.sub g1.le g1.crit
        g1.inv g2 m l hl hlp

end seq

/-! ## 14. The second case, Steps 3 and 4: the limit domain and the return on it -/

/-- A holomorphic map between disks that is not close to the boundary at one point is not close to
it nearby
(Schwarz-Pick). -/
lemma away {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : ∃ a' : ℝ, 0 < a' ∧ a' < 1 ∧ ∀ (σ : ℂ → ℂ) (x : ℂ)
    (r : ℝ), 0 < r →
    DifferentiableOn ℂ σ (ball x r) → MapsTo σ (ball x r) (ball 0 1) → ∀ x' ∈ ball x (r / 4),
        ‖σ x'‖ ≤ a →
    ∀ y ∈ ball x (r / 4), ‖σ y‖ ≤ a' := by
  have h00 : 0 < 1 - a := by linarith
  have h0 : 0 < (1 - a) ^ 2 := by positivity
  have hs : 0 < 1 - 16 / 25 * (1 - a) ^ 2 := by nlinarith
  refine ⟨√(1 - 16 / 25 * (1 - a) ^ 2), Real.sqrt_pos.2 hs, ?_, fun σ x r hr hd hm x' hx' hσ y hy
      => ?_⟩
  · rw [Real.sqrt_lt' one_pos]; linarith
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmem : ∀ w : ℂ, ‖w‖ < 1 → x + r * w ∈ ball x r := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  have hsc : ∀ z ∈ ball x (r / 4), ‖(z - x) / r‖ < 1 / 4 ∧ x + r * ((z - x) / r) = z :=
      fun z hz => by
    rw [mem_ball_iff_norm] at hz
    constructor
    · rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]; linarith
    · field_simp; ring
  obtain ⟨hu, hu'⟩ := hsc y hy
  obtain ⟨hv, hv'⟩ := hsc x' hx'
  set u := (y - x) / r
  set v := (x' - x) / r
  have h1 := Pick.φ_le (f := fun w => σ (x + r * w)) (hd.comp (by fun_prop) fun w hw => hmem w (by
      simpa using hw))
    (fun z hz => by simpa using hm (hmem z hz)) (u := u) (v := v) (by linarith) (by linarith)
  simp only [hu', hv'] at h1
  have h2 : ‖Pick.φ v u‖ ≤ 3 / 5 := by
    have h3 : 1 - ‖v‖ * ‖u‖ ≤ ‖1 - (starRingEnd ℂ) v * u‖ := by
      have := norm_sub_norm_le 1 ((starRingEnd ℂ) v * u)
      rwa [norm_one, norm_mul, RCLike.norm_conj] at this
    have h4 : ‖v‖ * ‖u‖ ≤ 1 / 16 := by nlinarith [norm_nonneg v, norm_nonneg u]
    have h5 := norm_sub_le u v
    rw [Pick.φ, norm_div, div_le_iff₀ (by linarith)]
    linarith
  have hσ1 : ‖σ x'‖ < 1 := by linarith
  have hσy : ‖σ y‖ < 1 := by simpa using hm (ball_subset_ball (by linarith) hy)
  have h6 := Pick.φ_sq hσ1 hσy
  have h7 := norm_pos_iff.2 (Pick.den_ne hσ1 hσy)
  have h8 : 1 - a ≤ ‖1 - (starRingEnd ℂ) (σ x') * σ y‖ := by
    have := norm_sub_norm_le 1 ((starRingEnd ℂ) (σ x') * σ y)
    rw [norm_one, norm_mul, RCLike.norm_conj] at this
    have : ‖σ x'‖ * ‖σ y‖ ≤ ‖σ x'‖ := mul_le_of_le_one_right (norm_nonneg _) hσy.le
    linarith
  have h9 := h1.trans h2
  have h10 : 16 / 25 ≤ (1 - ‖σ y‖ ^ 2) * (1 - ‖σ x'‖ ^ 2) / ‖1 - (starRingEnd ℂ) (σ x')
      * σ y‖ ^ 2 := by
    rw [← h6]; nlinarith [norm_nonneg (Pick.φ (σ x') (σ y))]
  rw [le_div_iff₀ (by positivity)] at h10
  have h11 : (1 - a) ^ 2 ≤ ‖1 - (starRingEnd ℂ) (σ x') * σ y‖ ^ 2 := by
    have : 0 ≤ 1 - a := by linarith
    gcongr
  refine Real.le_sqrt_of_sq_le ?_
  have h12 := Pick.pos hσy
  nlinarith [sq_nonneg ‖σ x'‖, mul_nonneg h12.le (sq_nonneg ‖σ x'‖)]

/-- A punctured disk is connected. -/
lemma punct_connected {r : ℝ} (hr : 0 < r) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h1 : ball (0 : ℂ) r \ {0} = Complex.exp '' {z | z.re < Real.log r} := by
    ext z
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Complex.log z, by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.2 h2) h1,
          Complex.exp_log h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]; exact hw, Complex.exp_ne_zero _⟩
  rw [h1]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ Complex.continuous_exp.continuousOn

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- The data of the second case. -/
structure Setting (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (Y : ℕ → Finset ℂ)
    (c₃ : ℝ) : Prop where
  N : CuspLemmas T
  hp : ∀ n, 2 ≤ p n
  hμ : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)
  hj : ∀ n, ell (B n) (j n) ≠ 0
  hcl : ∀ n, Closest (B n) (j n)
  tr : ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 1 ≤ C ∧ ∀ᶠ n in 𝒰, Transport (B n) ρ₀ C
  hG : IdAt 𝒰 (fun n => GG (B n) (j n)) 0
  sec : Second T 𝒰 B Y c₃

/-- The normalized cusp chart at `b_0`. -/
noncomputable def Qc (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ)
    (n : ℕ) (t : ℂ) : ℂ :=
  PsiI (B n) (j n) 0 (T.χ (Y n) (pt (B n) 0) t)

/-- `Y_∞`, the limit of the sets `Ψ⁻¹(Y)` along the ultrafilter. -/
def Yinf (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ) : Set ℂ :=
  {x | ∀ r > 0, ∀ᶠ n in 𝒰, ∃ y ∈ Y n, ‖PsiI (B n) (j n) 0 y - x‖ < r}

lemma notMem_Yinf {x : ℂ} : x ∉ Yinf 𝒰 B j Y ↔ ∃ r > 0, ∀ᶠ n in 𝒰, ∀ y ∈ Y n, r ≤ ‖PsiI (B n)
    (j n) 0 y - x‖ := by
  rw [Yinf, mem_ofPred_eq]
  push Not
  rfl

lemma isClosed_Yinf : IsClosed (Yinf 𝒰 B j Y) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  obtain ⟨r, hr, h⟩ := notMem_Yinf.1 hx
  refine ⟨r / 2, by positivity, fun x' hx' => notMem_Yinf.2 ⟨r / 2, by positivity,
      h.mono fun n hn y hy => ?_⟩⟩
  have h1 := hn y hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) x' x
  rw [mem_ball_iff_norm] at hx'
  linarith

lemma compact_free {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ (Yinf 𝒰 B j Y)ᶜ) : ∃ r > 0, ∀ᶠ n in 𝒰,
    ∀ x ∈ K,
    ∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have h1 := fun x (hx : x ∈ K) => notMem_Yinf.1 (h hx)
  choose! r hr hF using h1
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x / 2)) fun x hx =>
      ball_mem_nhds _ (half_pos (hr x hx))
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (htK hx)
    exact ⟨y, hy⟩
  refine ⟨t.inf' htn fun x => r x / 2, (Finset.lt_inf'_iff _).2 fun x hx => half_pos (hr x (ht x
      hx)), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx)] with n hn x hx y hy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htK hx)
  have h1 := hn z hz y hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) x z
  rw [mem_ball_iff_norm] at hxz
  have h3 := Finset.inf'_le (fun x => r x / 2) hz
  linarith

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

lemma ev : ∀ᶠ n in 𝒰, (∀ m, pt (B n) m ∈ Y n) ∧ 2 ≤ (Y n).card ∧ (B n).mult ≠ 0 := by
  filter_upwards [S.sec.sub, S.hμ.eventually_ne one_ne_zero] with n h1 h2
  exact ⟨fun m => h1.1 ((mem_bfin _).2 (pt_mem _ _)), (S.hp n).trans ((card_bfin (B
      n)).symm.le.trans
    (Finset.card_le_card h1.1)), h2⟩

lemma ell_pos (n : ℕ) : 0 < ‖ell (B n) (j n)‖ := norm_pos_iff.2 (S.hj n)

lemma ptj_ne (n : ℕ) : pt (B n) (j n) ≠ pt (B n) 0 := fun h => S.hj n (sub_eq_zero.2 h)

lemma ell_le_sp (n m : ℕ) : ‖ell (B n) (j n)‖ ≤ sp (B n) m := by
  obtain ⟨w, hw, hwm⟩ := exists_other (B := B n) (S.hp n) m
  refine (le_infDist (show (pts (B n) \ {pt (B n) m}).Nonempty from ⟨w, hw, hwm⟩)).2 fun z hz => ?_
  rw [dist_comm, dist_eq_norm]; exact (S.hcl n).sep hz.1 (pt_mem _ _) hz.2

omit S in
lemma norm_PsiI0 (n : ℕ) (z : ℂ) : ‖PsiI (B n) (j n) 0 z‖ = ‖z - pt (B n) 0‖ / ‖ell (B n)
    (j n)‖ := by
  rw [norm_PsiI, lm_zero]

/-- `0` is isolated in the sets `Ψ⁻¹(Y)`, uniformly. -/
lemma isolated : ∀ᶠ n in 𝒰, ∀ y ∈ Y n, y ≠ pt (B n) 0 → c₃ ≤ ‖PsiI (B n) (j n) 0 y‖ := by
  filter_upwards [S.sec.sep] with n h y hy hne
  rw [norm_PsiI0, le_div_iff₀ (S.ell_pos n), norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (S.ell_le_sp n 0) S.sec.pos.le).trans ((h 0).trans (esp_le hy
      hne))

lemma zero_mem : (0 : ℂ) ∈ Yinf 𝒰 B j Y := fun r hr => S.ev.mono fun n h =>
  ⟨_, h.1 0, by rw [PsiI_pt]; simpa using hr⟩

lemma le_of_mem {x : ℂ} (hx : x ∈ Yinf 𝒰 B j Y) (h0 : x ≠ 0) : c₃ ≤ ‖x‖ := by
  by_contra hcon
  push Not at hcon
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 h0
  obtain ⟨n, ⟨y, hy, hyx⟩, h2⟩ := ((hx (min ‖x‖ (c₃ - ‖x‖)) (lt_min h1 (by linarith))).and
      S.isolated).exists
  by_cases h3 : y = pt (B n) 0
  · rw [h3, PsiI_pt, zero_sub, norm_neg] at hyx
    exact absurd (min_le_left _ _) (not_le.2 hyx)
  · have h4 := h2 y hy h3
    have h5 := norm_sub_norm_le (PsiI (B n) (j n) 0 y) x
    have := min_le_right ‖x‖ (c₃ - ‖x‖)
    linarith

lemma Qc_zero : ∀ᶠ n in 𝒰, Qc T B j Y n 0 = 0 := S.ev.mono fun n h => by
  rw [Qc, T.zero _ _ h.2.1 (h.1 0), PsiI_pt]

lemma Qc_diff : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (Qc T B j Y n) (ball 0 1) := S.ev.mono fun n h =>
  (differentiable_PsiI (B n) 0).comp_differentiableOn (T.diff _ _ h.2.1 (h.1 0))

/-- Lemma 2.3 for the normalized charts: they are uniformly bounded on smaller disks and keep away
from the other
points of `Ψ⁻¹(Y)`. -/
lemma bdd {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : ∃ C k : ℝ, 1 ≤ C ∧ 0 < k ∧ ∀ᶠ n in 𝒰, ∀ t : ℂ,
    ‖t‖ ≤ a →
    ‖Qc T B j Y n t‖ ≤ C ∧ ∀ y ∈ Y n, y ≠ pt (B n) 0 → k ≤ ‖Qc T B j Y n t - PsiI (B n) (j n)
        0 y‖ := by
  obtain ⟨C, k, hC, hk, h⟩ := S.N.l23 a ha ha1
  have hc₃ := S.sec.pos
  refine ⟨C, k * c₃, hC, by positivity, ?_⟩
  filter_upwards [S.ev, S.isolated] with n h1 h2 t ht
  obtain ⟨h3, h4⟩ := h (Y n) (pt (B n) 0) h1.2.1 (h1.1 0) t ht
  have hl := S.ell_pos n
  constructor
  · rw [Qc, norm_PsiI0, div_le_iff₀ hl]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact (esp_le (h1.1 (j n)) (S.ptj_ne n)).trans (by rw [norm_sub_rev, ell])
  · intro y hy hne
    have h5 := h4 y hy hne
    have h6 := h2 y hy hne
    rw [norm_PsiI0, norm_sub_rev] at h6
    rw [Qc, PsiI_sub, lm_zero, norm_div, le_div_iff₀ hl]
    calc k * c₃ * ‖ell (B n) (j n)‖ = k * (c₃ * ‖ell (B n) (j n)‖) := by ring
      _ ≤ k * ‖pt (B n) 0 - y‖ := by gcongr; exact (le_div_iff₀ hl).1 h6
      _ ≤ _ := h5

/-- Inverse branches of the normalized chart on disks that avoid `Ψ⁻¹(Y)`. -/
lemma lift : ∀ᶠ n in 𝒰, ∀ (x : ℂ) (r : ℝ), (∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖)
    → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
    Qc T B j Y n t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x r) ∧ MapsTo σ (ball x r)
        (ball 0 1) ∧
      σ (Qc T B j Y n t) = t ∧ ∀ y ∈ ball x r, Qc T B j Y n (σ y) = y := by
  filter_upwards [S.ev] with n h1 x r hr t ht ht0 htx
  have hl := S.ell_pos n
  have hP : ∀ z, PsiI (B n) (j n) 0 (Psi (B n) (j n) 0 z) = z := PsiI_Psi (B n) h1.2.2 (S.hj n) 0
  have hP' : ∀ z, Psi (B n) (j n) 0 (PsiI (B n) (j n) 0 z) = z := Psi_PsiI (B n) h1.2.2 (S.hj n) 0
  have key : ∀ z, z ∈ ball x r → Psi (B n) (j n) 0 z ∈ ball (Psi (B n) (j n) 0 x) (r * ‖ell (B n)
      (j n)‖) := fun z hz => by
    rw [mem_ball_iff_norm] at hz ⊢
    rw [show Psi (B n) (j n) 0 z - Psi (B n) (j n) 0 x = ell (B n) (j n) * (z - x)
        by simp only [Psi, lm_zero]; ring,
      norm_mul, mul_comm]
    gcongr
  obtain ⟨σ, h2, h3, h4, h5⟩ := T.lift (Y n) (pt (B n) 0) h1.2.1 (h1.1 0) (Psi (B n) (j n) 0 x)
      (r * ‖ell (B n) (j n)‖)
    (by
      rw [Set.disjoint_left]
      intro y hy hyY
      have h6 := hr y hyY
      rw [mem_ball_iff_norm] at hy
      have h7 : y - Psi (B n) (j n) 0 x = ell (B n) (j n) * (PsiI (B n) (j n) 0 y - x) := by
        conv_lhs => rw [← hP' y]
        simp only [Psi, lm_zero]; ring
      rw [h7, norm_mul, mul_comm] at hy
      exact absurd (lt_of_mul_lt_mul_right hy hl.le) (not_lt.2 h6)) t ht ht0 (by
      have := key _ htx
      rwa [Qc, hP'] at this)
  refine ⟨fun z => σ (Psi (B n) (j n) 0 z), h2.comp (differentiable_Psi (B n) 0).differentiableOn
      key,
    fun z hz => h3 (key z hz), ?_, fun y hy => ?_⟩
  · simp only [Qc, hP']; exact h4
  · rw [Qc, h5 _ (key y hy), hP]

/-- A disk about `0` of fixed size is covered by the charts on a smaller disk. -/
lemma small : ∃ ρ a : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ ∀ᶠ n in 𝒰, ∀ x ∈ ball (0 : ℂ) ρ, ∃ t : ℂ,
    ‖t‖ ≤ a ∧ Qc T B j Y n t = x := by
  obtain ⟨C₀, u, hC₀, hu, hu1, h21⟩ := S.N.l21
  have hc₃ := S.sec.pos
  refine ⟨c₃ * u / 80, u / 20, by positivity, by positivity, by linarith, ?_⟩
  filter_upwards [S.ev, S.sec.sep, S.Qc_zero, S.Qc_diff] with n h1 h2 h0 hd
  have hl := S.ell_pos n
  obtain ⟨h3, -, h4, -⟩ := h21 (Y n) (pt (B n) 0) h1.2.1 (h1.1 0)
  have hsub : ball (0 : ℂ) u ⊆ ball 0 1 := ball_subset_ball hu1.le
  have hinj : InjOn (Qc T B j Y n) (ball 0 u) := fun x hx y hy hxy => h4 hx hy (by
    have := congrArg (Psi (B n) (j n) 0) hxy
    simpa only [Qc, Psi_PsiI (B n) h1.2.2 (S.hj n)] using this)
  have hD : ‖deriv (Qc T B j Y n) 0‖ = T.R (Y n) (pt (B n) 0) / ‖ell (B n) (j n)‖ := by
    have h5 : HasDerivAt (T.χ (Y n) (pt (B n) 0)) (deriv (T.χ (Y n) (pt (B n) 0)) 0) 0 :=
      ((T.diff _ _ h1.2.1 (h1.1 0)).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h6 : HasDerivAt (Qc T B j Y n) (deriv (T.χ (Y n) (pt (B n) 0)) 0 / lm (B n) (j n) 0) 0 :=
      (h5.sub_const _).div_const _
    rw [h6.deriv, norm_div, lm_zero, CuspTheory.R]
  have hD3 : c₃ ≤ ‖deriv (Qc T B j Y n) 0‖ := by
    rw [hD, le_div_iff₀ hl]
    exact (mul_le_mul_of_nonneg_left (S.ell_le_sp n 0) hc₃.le).trans ((h2 0).trans h3)
  have h5 : ball (Qc T B j Y n 0) (c₃ * u / 40 / 2) ⊆ Qc T B j Y n '' closedBall 0 (u / 20) := by
    refine DiffContOnCl.ball_subset_image_closedBall ?_ (by positivity) (fun z hz => ?_) ?_
    · refine (hd.mono ?_).diffContOnCl
      rw [closure_ball _ (by positivity)]
      exact closedBall_subset_ball (by linarith)
    · rw [mem_sphere_zero_iff_norm] at hz
      have h6 := Near.near_affine hu (hd.mono hsub) hinj h0 (x := z) (by linarith)
      rw [h0, sub_zero]
      have h7 := norm_sub_norm_le (deriv (Qc T B j Y n) 0 * z) (deriv (Qc T B j Y n)
          0 * z - Qc T B j Y n z)
      rw [sub_sub_cancel, norm_sub_rev, norm_mul, hz] at h7
      have h8 : 10 * ‖deriv (Qc T B j Y n) 0‖ * ‖z‖ ^ 2 / u = ‖deriv (Qc T B j Y n) 0‖ * (u / 40)
          := by
        rw [hz]; field_simp; ring
      rw [h8] at h6
      nlinarith
    · have h6 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Qc T B j Y n z ≠ Qc T B j Y n 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hu)]
            with z hz hzu h7
        exact hz (hinj hzu (mem_ball_self hu) h7)
      exact h6.frequently.filter_mono nhdsWithin_le_nhds
  intro x hx
  obtain ⟨t, ht, htx⟩ := h5 (by rw [h0]; rwa [show c₃ * u / 40 / 2 = c₃ * u / 80 by ring])
  exact ⟨t, by simpa using ht, htx⟩

end Setting

/-- `x` has a neighborhood that is covered by the normalized charts on one smaller disk. -/
def LiftAt (T : CuspTheory) (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (Y : ℕ → Finset ℂ) (x : ℂ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ r > 0, ∀ᶠ n in 𝒰, ∀ y ∈ ball x r, ∃ t : ℂ, ‖t‖ ≤ a ∧ Qc T B j Y n t = y

lemma LiftAt.isOpen : IsOpen {x | LiftAt T 𝒰 B j Y x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨a, h1, h2, r, hr, h⟩
  exact ⟨r / 2, by positivity, fun y hy => ⟨a, h1, h2, r / 2, by positivity, h.mono fun n hn w hw
      => hn w (by
    rw [mem_ball] at *; linarith [dist_triangle w y x])⟩⟩

lemma LiftAt.compact {K : Set ℂ} (hK : IsCompact K) (h : ∀ x ∈ K, LiftAt T 𝒰 B j Y x) : ∃ a : ℝ,
    0 < a ∧ a < 1 ∧
    ∀ᶠ n in 𝒰, ∀ y ∈ K, ∃ t : ℂ, ‖t‖ ≤ a ∧ Qc T B j Y n t = y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  choose! a h1 h2 r hr hF using h
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds _
      (hr x hx)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (htK hx)
    exact ⟨y, hy⟩
  refine ⟨t.sup' htn a, ?_, (Finset.sup'_lt_iff _).2 fun x hx => h2 x (ht x hx), ?_⟩
  · obtain ⟨x, hx⟩ := htn
    exact (h1 x (ht x hx)).trans_le (Finset.le_sup' a hx)
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hF x (ht x hx)] with n hn y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htK hy)
  obtain ⟨s, hs, hsy⟩ := hn z hz y hyz
  exact ⟨s, hs.trans (Finset.le_sup' a hz), hsy⟩

/-- `Ω`, the component of `ℂ \ Y_∞` that contains a punctured neighborhood of `0`. -/
noncomputable def Om (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (Y : ℕ → Finset ℂ) (c₃ : ℝ) : Set ℂ :=
  connectedComponentIn (Yinf 𝒰 B j Y)ᶜ ((c₃ / 2 : ℝ) : ℂ)

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

omit S in
lemma isOpen_Om : IsOpen (Om 𝒰 B j Y c₃) := isClosed_Yinf.isOpen_compl.connectedComponentIn

omit S in
lemma Om_sub : Om 𝒰 B j Y c₃ ⊆ (Yinf 𝒰 B j Y)ᶜ := connectedComponentIn_subset _ _

lemma punct_sub : ball (0 : ℂ) c₃ \ {0} ⊆ Om 𝒰 B j Y c₃ := by
  have hc₃ := S.sec.pos
  refine IsPreconnected.subset_connectedComponentIn ?_ ?_ fun x hx hxY => ?_
  · exact punct_connected hc₃
  · refine ⟨?_, by simp [hc₃.ne']⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  · exact absurd (S.le_of_mem hxY hx.2) (not_le.2 (mem_ball_zero_iff.1 hx.1))

/-- Every point of `Ω` is covered by the charts, uniformly on compact sets. -/
theorem Om_lift : ∀ x ∈ Om 𝒰 B j Y c₃, LiftAt T 𝒰 B j Y x := by
  have hc₃ := S.sec.pos
  obtain ⟨ρ, a, hρ, ha, ha1, hsm⟩ := S.small
  have hpre : IsPreconnected (Om 𝒰 B j Y c₃) := isPreconnected_connectedComponentIn
  refine hpre.subset_of_closure_inter_subset (LiftAt.isOpen (T := T)) ?_ ?_
  · set s := min ρ c₃ / 2
    have hs : 0 < s := by positivity
    have hs1 : s < ρ := by have := min_le_left ρ c₃; simp only [s]; linarith
    have hs2 : s < c₃ := by have := min_le_right ρ c₃; simp only [s]; linarith
    have hns : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hs.le]
    refine ⟨(s : ℂ), S.punct_sub ⟨by rw [mem_ball_zero_iff, hns]; exact hs2, by simp [hs.ne']⟩, a,
        ha, ha1, ρ - s,
      by linarith, hsm.mono fun n hn y hy => hn y ?_⟩
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_add_le (y - s) (s : ℂ)
    rw [sub_add_cancel, hns] at this; linarith
  · rintro x ⟨hxc, hxΩ⟩
    obtain ⟨r, hr, hfree⟩ := notMem_Yinf.1 (Om_sub hxΩ)
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 4) (by positivity)
    obtain ⟨b, hb, hb1, s, hs, h1⟩ := hx'
    obtain ⟨a', ha', ha'1, h2⟩ := away hb.le hb1
    refine ⟨a', ha', ha'1, r / 4, by positivity, ?_⟩
    have hx'r : x' ∈ ball x (r / 4) := by rw [mem_ball, dist_comm]; exact hxx'
    filter_upwards [h1, hfree, S.lift, S.Qc_zero, S.ev] with n g1 g2 g3 g4 g5 y hy
    obtain ⟨t, ht, htx⟩ := g1 x' (mem_ball_self hs)
    have hsub : ball x (r / 4) ⊆ ball x r := ball_subset_ball (by linarith)
    have ht0 : t ≠ 0 := fun h => by
      have h3 := g2 _ (g5.1 0)
      rw [h, g4] at htx
      rw [PsiI_pt, htx, ← dist_eq_norm] at h3
      have := mem_ball.1 hx'r
      linarith
    obtain ⟨σ, h3, h4, h5, h6⟩ := g3 x r g2 t (by rw [mem_ball_zero_iff]; linarith)
        ht0 (by rw [htx]; exact hsub hx'r)
    rw [htx] at h5
    exact ⟨σ y, h2 σ x r hr h3 h4 x' hx'r (by rw [h5]; exact ht) y hy, h6 y (hsub hy)⟩

/-- **Step 4: the return on `Ω`.** -/
theorem Om_idAt : ∀ x ∈ Om 𝒰 B j Y c₃, IdAt 𝒰 (fun n => GG (B n) (j n)) x := by
  intro x hx
  obtain ⟨a, ha, ha1, r, hr, h1⟩ := S.Om_lift x hx
  set a₁ := (1 + a) / 2
  set a₂ := (1 + a₁) / 2
  have h01 : a < a₁ := by simp only [a₁]; linarith
  have h11 : a₁ < 1 := by simp only [a₁]; linarith
  have h12 : a₁ < a₂ := by simp only [a₂]; linarith
  have h21 : a₂ < 1 := by simp only [a₂]; linarith
  obtain ⟨C, k, hC, -, hb⟩ := S.bdd (show 0 < a₂ by linarith) h21
  refine ⟨r, hr, fun ε hε => ?_⟩
  set M := C / (a₂ - a₁)
  have hM : 0 < M := div_pos (by linarith) (by linarith)
  set ε' := min (ε / (2 * M)) ((a₁ - a) / 4)
  have hε' : 0 < ε' := lt_min (by positivity) (by linarith)
  have hζ : Tendsto (fun n => (B n).mult / ‖(B n).mult‖) 𝒰 (𝓝 1) := by
    have h3 : Tendsto (fun n => ((‖(B n).mult‖ : ℝ) : ℂ)) 𝒰 (𝓝 1) := by
      have := (continuous_ofReal.tendsto _).comp S.hμ.norm
      rw [norm_one, ofReal_one] at this
      exact this
    have := S.hμ.div h3 one_ne_zero
    rw [div_one] at this
    exact this
  filter_upwards [h1, hb, S.sec.rot a₁ ε' (by linarith) h11 hε', S.ev, S.Qc_diff,
    hζ.eventually (ball_mem_nhds _ hε')] with n g1 g2 g3 g4 g5 g6 w hw
  obtain ⟨t, ht, rfl⟩ := g1 w hw
  obtain ⟨Φ, ζ, -, -, -, -, e1, e2, e3⟩ := g3 0 (p n) (by have := S.hp n; omega) le_rfl
  have hta : t ∈ ball (0 : ℂ) a₁ := by rw [mem_ball_zero_iff]; linarith
  have h2 : GG (B n) (j n) (Qc T B j Y n t) = Qc T B j Y n (Φ t) := by
    rw [GG, Qc, Psi_PsiI (B n) g4.2.2 (S.hj n), e1 t hta, zero_add, pt_p, Qc]
  have h3 : ‖Φ t - t‖ ≤ 2 * ε' := by
    have h4 := (le_add_of_nonneg_right (norm_nonneg _)).trans (e2 t hta)
    rw [e3 rfl] at h4
    have g6 : dist ((B n).mult / ‖(B n).mult‖) 1 < ε' := g6
    rw [dist_eq_norm] at g6
    have h5 : Φ t - t = (Φ t - (B n).mult / ‖(B n).mult‖ * t) + ((B n).mult / ‖(B n).mult‖ - 1)
        * t := by ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have : ‖(B n).mult / ‖(B n).mult‖ - 1‖ * ‖t‖ ≤ ε' * 1 := by gcongr; linarith
    linarith
  have h4 : ‖Φ t‖ < a₁ := by
    have := norm_add_le (Φ t - t) t
    rw [sub_add_cancel] at this
    have := min_le_right (ε / (2 * M)) ((a₁ - a) / 4)
    simp only [ε'] at h3
    linarith
  -- the charts are Lipschitz on the disk of radius `a₁`
  have h5 : ∀ s ∈ ball (0 : ℂ) a₁, ‖deriv (Qc T B j Y n) s‖ ≤ M := fun s hs => by
    have hs := mem_ball_zero_iff.1 hs
    have hsub : closedBall s (a₂ - a₁) ⊆ closedBall 0 a₂ := closedBall_subset_closedBall' (by
        rw [dist_zero_right]; linarith)
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun z hz =>
      (g2 z (by simpa using hsub (sphere_subset_closedBall hz))).1
    refine (g5.mono ?_).diffContOnCl
    rw [closure_ball _ (by linarith)]
    exact hsub.trans (closedBall_subset_ball h21)
  have h6 := (convex_ball (0 : ℂ) a₁).norm_image_sub_le_of_norm_deriv_le (f := Qc T B j Y n) (C :=
      M)
    (fun s hs => g5.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball h11.le hs)))
        h5 hta (mem_ball_zero_iff.2 h4)
  rw [h2]
  refine h6.trans ?_
  calc M * ‖Φ t - t‖ ≤ M * (2 * (ε / (2 * M))) := by gcongr; exact h3.trans (by
      gcongr; exact min_le_left _ _)
    _ = ε := by field_simp

end Setting

end seq

/-! ## 15. The second case, Step 5: symmetries of the domain of convergence -/

lemma inj_near {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F i))
    {x : ℂ} (h : IdAt l F x) :
    ∃ r > 0, ∀ᶠ i in l, InjOn (F i) (ball x r) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [h (r / 8) (by positivity)] with i hi
  have h1 : ∀ y ∈ ball x (r / 2), ‖deriv (fun x => F i x - x) y‖ ≤ 1 / 2 := fun y hy => by
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun x => F i x - x) (c := y) (R :=
        r / 4) (by positivity)
      (((hF i).sub differentiable_id).diffContOnCl) (C := r / 8) fun w hw => hi w (by
        rw [mem_ball] at hy ⊢
        rw [mem_sphere] at hw
        linarith [dist_triangle w y x])
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  intro y hy w hw hyw
  have h2 := (convex_ball x (r / 2)).norm_image_sub_le_of_norm_deriv_le (f := fun x => F i x - x)
    (fun s _ => ((hF i).sub differentiable_id) s) h1 hw hy
  rw [hyw, show F i w - y - (F i w - w) = -(y - w) by ring, norm_neg] at h2
  have := norm_nonneg (y - w)
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

lemma idAt_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {x : ℂ} (h : IdAt l F x) {u : ι → ℂ}
    (hu : Tendsto u l (𝓝 x)) : Tendsto (fun i => F i (u i)) l (𝓝 x) := by
  obtain ⟨r, hr, h⟩ := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), hu.eventually (ball_mem_nhds x hr),
    hu.eventually (ball_mem_nhds x (half_pos hε))] with i h1 h2 h3
  have h3 : dist (u i) x < ε / 2 := h3
  have := h1 _ h2
  rw [← dist_eq_norm] at this
  linarith [dist_triangle (F i (u i)) (u i) x]

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ}

/-- The partial return `Ψ⁻¹ ∘ f^m ∘ Ψ`. -/
noncomputable def FF (B : Cycle c p) (j m : ℕ) (x : ℂ) : ℂ := PsiI B j 0 ((f c)^[m] (Psi B j 0 x))

lemma FF_diff (m : ℕ) : Differentiable ℂ (FF B j m) :=
  (differentiable_PsiI B 0).comp ((diff_iter m).comp (differentiable_Psi B 0))

lemma FF_comp (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) (m k : ℕ) (x : ℂ) : FF B j m (FF B j k x) =
    FF B j (m + k) x := by
  rw [FF, FF, Psi_PsiI B hμ hj, ← Function.iterate_add_apply, FF]

lemma FF_p (x : ℂ) : FF B j p x = GG B j x := rfl

lemma FF_inj (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) {m : ℕ} (hm : m ≤ p) {A : Set ℂ}
    (h : InjOn (GG B j) A) :
    InjOn (FF B j m) A := fun x hx y hy hxy => h hx hy (by
  have h1 : ∀ z, FF B j (p - m) (FF B j m z) = GG B j z := fun z => by
    rw [FF_comp hμ hj, ← FF_p, Nat.sub_add_cancel hm]
  rw [← h1, ← h1, hxy])

lemma FF_zero (m : ℕ) : FF B j m 0 = PsiI B j 0 (pt B m) := by rw [FF, Psi_zero, iter_pt, zero_add]

lemma FF_mark (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) (m k : ℕ) :
    FF B j m (PsiI B j 0 (pt B k)) = PsiI B j 0 (pt B (k + m)) := by rw [FF, Psi_PsiI B hμ hj,
        iter_pt]

lemma FF_eq (hμ : B.mult ≠ 0) (hj : ell B j ≠ 0) (m : ℕ) (x : ℂ) :
    FF B j m x = PsiI B j 0 (pt B m) + Dm B m * TT B j m x := partial_eq hμ hj m x

/-- The derivatives of the partial returns, from transport along `B`. -/
lemma Dm_bounds (hp : 2 ≤ p) {ρ₀ C : ℝ} (hρ : 0 < ρ₀) (hC : 1 ≤ C) (tr : Transport B ρ₀ C) {m : ℕ}
    (hm : m ≤ p) :
    C⁻¹ * (sp B m / sp B 0) ≤ ‖Dm B m‖ ∧ ‖Dm B m‖ ≤ C * (sp B m / sp B 0) := by
  have h0 := sp_pos (B := B) hp 0
  have hs := sp_pos (B := B) hp m
  have hC0 : 0 < C := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Dm_zero, norm_one, div_self h0.ne', mul_one, mul_one]
    exact ⟨inv_le_one_of_one_le₀ hC, hC⟩
  have hd : HasDerivAt (f c)^[m] (Dm B m) (pt B 0) := ((diff_iter m) _).hasDerivAt
  have hl := hd.tendsto_slope.norm
  have hev : ∀ᶠ z in 𝓝[≠] pt B 0, C⁻¹ * (sp B m / sp B 0) ≤ ‖slope (f c)^[m] (pt B 0) z‖ ∧
      ‖slope (f c)^[m] (pt B 0) z‖ ≤ C * (sp B m / sp B 0) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (pt B 0)
        (mul_pos hρ h0))] with z hz hzb
    obtain ⟨-, h1, h2⟩ := tr.bound 0 m hm0 hm z hzb
    have h3 : 0 < ‖z - pt B 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    rw [zero_add] at h1 h2
    have h4 : ‖slope (f c)^[m] (pt B 0) z‖ = ‖(f c)^[m] z - pt B m‖ / ‖z - pt B 0‖ := by
      rw [slope_def_field, norm_div, iter_pt, zero_add]
    rw [h4]
    constructor
    · rw [le_div_iff₀ h3]
      calc C⁻¹ * (sp B m / sp B 0) * ‖z - pt B 0‖ = C⁻¹ * (‖z - pt B 0‖ / sp B 0) * sp B m :=
          by ring
        _ ≤ ‖(f c)^[m] z - pt B m‖ / sp B m * sp B m := by gcongr
        _ = _ := div_mul_cancel₀ _ hs.ne'
    · rw [div_le_iff₀ h3]
      calc ‖(f c)^[m] z - pt B m‖ = ‖(f c)^[m] z - pt B m‖ / sp B m * sp B m := (div_mul_cancel₀ _
          hs.ne').symm
        _ ≤ C * (‖z - pt B 0‖ / sp B 0) * sp B m := by gcongr
        _ = _ := by ring
  exact ⟨ge_of_tendsto hl (hev.mono fun _ h => h.1), le_of_tendsto hl (hev.mono fun _ h => h.2)⟩

end one

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- `W`: the component of `0` of the set where `G → id`. It contains `Ω`, and it takes the place
of the paper's `Ω̂`. -/
noncomputable def W0 (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) : Set ℂ :=
  connectedComponentIn {x | IdAt 𝒰 (fun n => GG (B n) (j n)) x} 0

lemma isOpen_W0 : IsOpen (W0 𝒰 B j) := (IdAt.isOpen _ _).connectedComponentIn
lemma W0_pre : IsPreconnected (W0 𝒰 B j) := isPreconnected_connectedComponentIn
lemma W0_sub {x : ℂ} (hx : x ∈ W0 𝒰 B j) : IdAt 𝒰 (fun n => GG (B n) (j n)) x :=
    connectedComponentIn_subset _ _ hx

/-- Filled hulls of compact subsets of `W` lie in `W` (the maximum principle). -/
lemma W0_hull {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W0 𝒰 B j) {x : ℂ} (hx : x ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x)) : x ∈ W0 𝒰 B j := by
  set V := connectedComponentIn Kᶜ x
  have hVo : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hfr : frontier V ⊆ K := fun y hy => by
    by_contra hyK
    have h1 : IsOpen (connectedComponentIn Kᶜ y) := hK.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ h1
        (mem_connectedComponentIn hyK)
    have h2 : V = connectedComponentIn Kᶜ y := (connectedComponentIn_eq hz2).trans
        (connectedComponentIn_eq hz1).symm
    have h3 : y ∈ V := by rw [h2]; exact mem_connectedComponentIn hyK
    rw [hVo.frontier_eq] at hy
    exact hy.2 h3
  have hVI : V ⊆ {x | IdAt 𝒰 (fun n => GG (B n) (j n)) x} := fun y hy => by
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo y hy
    refine ⟨r, hr, fun ε hε => ?_⟩
    filter_upwards [IdAt.compact hK (fun x hx => W0_sub (hKW hx)) hε] with n hn w hw
    refine norm_le_of_forall_mem_frontier_norm_le (f := fun w => GG (B n) (j n) w - w) hb (C := ε)
        ?_
      (fun z hz => hn z (hfr hz)) (subset_closure (hrV hw))
    exact ((differentiable_GG (B n)).sub differentiable_id).diffContOnCl
  have hne : (frontier V).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h
    rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h) with h1 | h1
    · rw [h1] at hxV; exact hxV
    · rw [h1] at hb; exact NormedSpace.unbounded_univ ℝ ℂ hb
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ isOpen_W0 (hKW (hfr hy))
  have h0 : W0 𝒰 B j = connectedComponentIn {x | IdAt 𝒰 (fun n => GG (B n) (j n)) x} z :=
      connectedComponentIn_eq hz1
  rw [h0]
  exact hVc.subset_connectedComponentIn hz2 hVI hxV

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

lemma zero_mem_W0 : (0 : ℂ) ∈ W0 𝒰 B j := mem_connectedComponentIn S.hG

lemma Om_sub_W0 : Om 𝒰 B j Y c₃ ⊆ W0 𝒰 B j := by
  have hc₃ := S.sec.pos
  have h1 : IsPreconnected (ball (0 : ℂ) c₃ ∪ Om 𝒰 B j Y c₃) := by
    refine IsPreconnected.union ((c₃ / 2 : ℝ) : ℂ) ?_ ?_ (convex_ball _ _).isPreconnected
        isPreconnected_connectedComponentIn
    · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · refine S.punct_sub ⟨?_, by simp [hc₃.ne']⟩
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine subset_union_right.trans (h1.subset_connectedComponentIn (Or.inl (mem_ball_self hc₃)) ?_)
  rintro x (hx | hx)
  · by_cases h0 : x = 0
    · rw [h0]; exact S.hG
    · exact S.Om_idAt x (S.punct_sub ⟨hx, h0⟩)
  · exact S.Om_idAt x hx

/-- The maps `T_m` are locally bounded on `W`, uniformly in `m`. -/
theorem TT_bdd : ∀ x ∈ W0 𝒰 B j, ∃ r > 0, ∃ C : ℝ, ∀ᶠ n in 𝒰, ∀ m ≤ p n, ∀ y ∈ ball x r, ‖TT (B n)
    (j n) m y‖ ≤ C := by
  have hinj : ∀ x, IdAt 𝒰 (fun n => GG (B n) (j n)) x → ∃ r > 0, ∀ᶠ n in 𝒰, ∀ m ≤ p n,
      InjOn (TT (B n) (j n) m) (ball x r) :=
    fun x hx => by
      obtain ⟨r, hr, h⟩ := inj_near (fun n => differentiable_GG (B n)) hx
      refine ⟨r, hr, ?_⟩
      filter_upwards [h, S.ev] with n h1 h2 m hm using TT_inj (B n) h2.2.2 (S.hj n) hm h1
  refine W0_pre.subset_of_closure_inter_subset (u := {x | ∃ r > 0, ∃ C : ℝ, ∀ᶠ n in 𝒰, ∀ m ≤ p n,
      ∀ y ∈ ball x r,
    ‖TT (B n) (j n) m y‖ ≤ C}) ?_ ⟨0, S.zero_mem_W0, ?_⟩ ?_
  · rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, C, h⟩
    exact ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, C, h.mono fun n hn m hm w hw
        => hn m hm w (by
      rw [mem_ball] at *; linarith [dist_triangle w y x])⟩⟩
  · obtain ⟨r, hr, h⟩ := inj_near (fun n => differentiable_GG (B n)) S.hG
    refine ⟨r / 2, by positivity, 3 * r, ?_⟩
    filter_upwards [h, S.ev] with n h1 h2 m hm y hy
    rw [mem_ball_zero_iff] at hy
    have h3 := TT_near (B n) h2.2.2 (S.hj n) hm hr h1 hy
    have h4 : 10 * ‖y‖ ^ 2 / r ≤ 5 / 2 * r := by
      rw [div_le_iff₀ hr]
      have : ‖y‖ ^ 2 ≤ (r / 2) ^ 2 := by gcongr
      nlinarith
    have h5 := norm_add_le (TT (B n) (j n) m y - y) y
    rw [sub_add_cancel] at h5
    linarith
  · rintro x ⟨hxc, hxW⟩
    obtain ⟨r, hr, h1⟩ := hinj x (W0_sub hxW)
    obtain ⟨x', ⟨s, hs, C, h2⟩, hxx'⟩ := Metric.mem_closure_iff.1 hxc (r / 8) (by positivity)
    set s' := s / 2
    have hs' : 0 < s' := by positivity
    refine ⟨r / 8, by positivity, C + C / s' * r + 10 * (C / s') * r, ?_⟩
    filter_upwards [h1, h2] with n h3 h4 m hm y hy
    have hb : ∀ w ∈ closedBall x' s', ‖TT (B n) (j n) m w‖ ≤ C := fun w hw =>
      h4 m hm w (closedBall_subset_ball (by simp only [s']; linarith) hw)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb x' (mem_closedBall_self hs'.le))
    have hD : ‖deriv (TT (B n) (j n) m) x'‖ ≤ C / s' := norm_deriv_le_of_forall_mem_sphere_norm_le
        hs'
      (differentiable_TT (B n) m).diffContOnCl fun w hw => hb w (sphere_subset_closedBall hw)
    have hsub : ∀ u ∈ ball (0 : ℂ) (r / 2), x' + u ∈ ball x r := fun u hu => by
      rw [mem_ball_zero_iff] at hu
      rw [mem_ball_iff_norm]
      rw [dist_comm, dist_eq_norm] at hxx'
      have := norm_add_le (x' - x) u
      rw [show x' - x + u = x' + u - x by ring] at this; linarith
    have hy' : ‖y - x'‖ < r / 2 / 2 := by
      rw [mem_ball_iff_norm] at hy
      rw [dist_eq_norm] at hxx'
      have := norm_sub_le_norm_sub_add_norm_sub y x x'
      linarith
    have hder : HasDerivAt (fun u => TT (B n) (j n) m (x' + u) - TT (B n) (j n) m x')
        (deriv (TT (B n) (j n) m) x') 0 := by
      have h5 : HasDerivAt (TT (B n) (j n) m) (deriv (TT (B n) (j n) m) x') (x' + 0) := by
        rw [add_zero]; exact ((differentiable_TT (B n) m) x').hasDerivAt
      simpa using (h5.comp_const_add x' 0).sub_const (TT (B n) (j n) m x')
    have h5 := Near.near_affine (F := fun u => TT (B n) (j n) m (x' + u) - TT (B n) (j n) m x')
        (L := r / 2) (by positivity)
      (((differentiable_TT (B n) m).comp (by fun_prop)).sub_const _).differentiableOn
      (fun a ha b hb hab => add_left_cancel (h3 m hm (hsub a ha) (hsub b hb) (by simpa using
          hab))) (by simp) hy'
    rw [hder.deriv, add_sub_cancel] at h5
    set D := deriv (TT (B n) (j n) m) x'
    have h6 : 10 * ‖D‖ * ‖y - x'‖ ^ 2 / (r / 2) ≤ 10 * (C / s') * r := by
      have h7 : ‖y - x'‖ ^ 2 ≤ r * (r / 2) := by nlinarith [norm_nonneg (y - x')]
      calc 10 * ‖D‖ * ‖y - x'‖ ^ 2 / (r / 2) ≤ 10 * ‖D‖ * (r * (r / 2)) / (r / 2) := by gcongr
        _ = 10 * ‖D‖ * r := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr.le
    have h8 : ‖D * (y - x')‖ ≤ C / s' * r := by rw [norm_mul]; gcongr; linarith
    have h9 := hb x' (mem_closedBall_self hs'.le)
    calc ‖TT (B n) (j n) m y‖ = ‖(TT (B n) (j n) m y - TT (B n) (j n) m x' - D * (y - x'))
        + D * (y - x') +
          TT (B n) (j n) m x'‖ := by ring_nf
      _ ≤ _ := norm_add₃_le
      _ ≤ _ := by linarith

/-- The derivatives `(f^m)'(b_0)` are bounded below, and above if the mark of `b_m` is bounded. -/
lemma Dm_bdd : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ m ≤ p n, C⁻¹ ≤ ‖Dm (B n) m‖ ∧
    ‖Dm (B n) m‖ ≤ C * (1 + ‖PsiI (B n) (j n) 0 (pt (B n) m)‖) := by
  obtain ⟨ρ₀, C, hρ, hC, h⟩ := S.tr
  refine ⟨C, hC, h.mono fun n tr m hm => ?_⟩
  obtain ⟨h1, h2⟩ := Dm_bounds (S.hp n) hρ hC tr hm
  have hl := S.ell_pos n
  have hs0 : sp (B n) 0 = ‖ell (B n) (j n)‖ := le_antisymm (sp_le (pt_mem _ _) (S.ptj_ne n))
      (S.ell_le_sp n 0)
  have hC0 : 0 < C := by linarith
  rw [hs0] at h1 h2
  constructor
  · refine le_trans ?_ h1
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hl).2 (S.ell_le_sp n m))
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [norm_PsiI0]
    by_cases h3 : pt (B n) m = pt (B n) 0
    · have : sp (B n) m = sp (B n) 0 := by rw [sp, sp, h3]
      rw [this, hs0, div_self hl.ne', h3]; simp
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      gcongr
      rw [norm_sub_rev]; exact sp_le (pt_mem _ _) (Ne.symm h3)

end Setting

/-- A family of partial returns, given by indices `m`, that converges to a map `g` of `W` into
itself. -/
structure IsSym (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j m : ℕ → ℕ) (a : ℂ) (g : ℂ → ℂ)
    : Prop where
  le : ∀ᶠ n in 𝒰, m n ≤ p n
  lim : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a)
  conv : TendstoLocallyUniformlyOn (fun n => FF (B n) (j n) (m n)) g 𝒰 (W0 𝒰 B j)
  diff : DifferentiableOn ℂ g (W0 𝒰 B j)
  maps : MapsTo g (W0 𝒰 B j) (W0 𝒰 B j)
  zero : g 0 = a

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

/-- The limits of the partial returns whose marks converge. If one limit value lies in `W`, all
do. -/
theorem exists_sym {m : ℕ → ℕ} (hm : ∀ᶠ n in 𝒰, m n ≤ p n) {a : ℂ}
    (ha : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a)) {y : ℕ → ℂ} {y₀ x₀ : ℂ}
        (hy₀ : y₀ ∈ W0 𝒰 B j)
    (hy : Tendsto y 𝒰 (𝓝 y₀)) (hx₀ : x₀ ∈ W0 𝒰 B j) (hx : Tendsto (fun n => FF (B n) (j n) (m n)
        (y n)) 𝒰 (𝓝 x₀)) :
    ∃ g, IsSym 𝒰 B j m a g := by
  obtain ⟨C, hC, hD⟩ := S.Dm_bdd
  have hC0 : 0 < C := by linarith
  have hW := isOpen_W0 (𝒰 := 𝒰) (B := B) (j := j)
  -- the limit of the derivatives
  have hDb : ∀ᶠ n in 𝒰, ‖Dm (B n) (m n)‖ ≤ C * (2 + ‖a‖) := by
    filter_upwards [hD, hm, ha.norm.eventually_le_const (show ‖a‖ < ‖a‖ + 1 by linarith)]
        with n h1 h2 h3
    exact (h1 _ h2).2.trans (mul_le_mul_of_nonneg_left (by linarith) hC0.le)
  obtain ⟨η, hη, -⟩ := exists_lim hDb
  have hη0 : η ≠ 0 := by
    have h1 : C⁻¹ ≤ ‖η‖ := ge_of_tendsto hη.norm (by filter_upwards [hD, hm] with n h1 h2 using
        (h1 _ h2).1)
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1)
  -- the limit of the maps `T_m`
  obtain ⟨τ, hτ, hTτ⟩ := montel (𝒰 := 𝒰) hW (F := fun n => TT (B n) (j n) (m n)) fun x hx => by
    obtain ⟨r, hr, M, h⟩ := S.TT_bdd x hx
    refine ⟨r, hr, M, ?_⟩
    filter_upwards [h, hm] with n h1 h2 using ⟨(differentiable_TT (B n) _).differentiableOn,
        h1 _ h2⟩
  have hτ' : ∀ x ∈ W0 𝒰 B j, deriv τ x ≠ 0 := by
    have h1 := hTτ.deriv (Eventually.of_forall fun n => (differentiable_TT (B n) (m
        n)).differentiableOn) hW
    refine (hurwitz hW W0_pre h1 (hτ.deriv hW) fun x hx => ?_).resolve_right fun h => ?_
    · obtain ⟨r, hr, h⟩ := inj_near (fun n => differentiable_GG (B n)) (W0_sub hx)
      refine ⟨r, hr, ?_⟩
      filter_upwards [h, S.ev, hm] with n h1 h2 h3
      refine ⟨((differentiable_TT (B n) (m n)).differentiableOn.deriv isOpen_univ).mono
          (subset_univ _), fun w hw => ?_⟩
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball (differentiable_TT (B n) (m
          n)).differentiableOn
        (TT_inj (B n) h2.2.2 (S.hj n) h3 h1) hw
    · have h2 := h1.tendsto_at S.zero_mem_W0
      rw [h 0 S.zero_mem_W0] at h2
      have h3 : Tendsto (fun n => deriv (TT (B n) (j n) (m n)) 0) 𝒰 (𝓝 1) :=
        tendsto_const_nhds.congr' (S.ev.mono fun n h => (deriv_TT (B n) h.2.2 (S.hj n) _).symm)
      exact zero_ne_one (tendsto_nhds_unique h2 h3)
  set g : ℂ → ℂ := fun x => a + η * τ x
  have hg : DifferentiableOn ℂ g (W0 𝒰 B j) := (hτ.const_mul η).const_add a
  have hτ0 : τ 0 = 0 := tendsto_nhds_unique (hTτ.tendsto_at S.zero_mem_W0)
      (by simp only [TT_zero]; exact tendsto_const_nhds)
  have hconv : TendstoLocallyUniformlyOn (fun n => FF (B n) (j n) (m n)) g 𝒰 (W0 𝒰 B j) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hTτ ⊢
    intro ε hε x hx
    obtain ⟨r, hr, M, hM⟩ := S.TT_bdd x hx
    set M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨t, ht, h⟩ := hTτ (ε / (3 * ‖η‖)) (by have := norm_pos_iff.2 hη0; positivity) x hx
    refine ⟨t ∩ ball x r, inter_mem ht (nhdsWithin_le_nhds (ball_mem_nhds _ hr)), ?_⟩
    filter_upwards [h, hM, hm, S.ev, ha.eventually (ball_mem_nhds a (show 0 < ε / 3 by positivity)),
      hη.eventually (ball_mem_nhds η (show 0 < ε / (3 * M') by positivity))] with n h1 h2 h3 h4 h5
          h6 y hy
    have h5 : dist (PsiI (B n) (j n) 0 (pt (B n) (m n))) a < ε / 3 := h5
    have h6 : dist (Dm (B n) (m n)) η < ε / (3 * M') := h6
    have h7 := h1 y hy.1
    have h8 := (h2 _ h3 y hy.2).trans (le_max_left _ (1 : ℝ))
    rw [dist_comm, dist_eq_norm] at h7 ⊢
    rw [dist_eq_norm] at h5 h6
    rw [FF_eq h4.2.2 (S.hj n)]
    set u := PsiI (B n) (j n) 0 (pt (B n) (m n))
    set D := Dm (B n) (m n)
    set t := TT (B n) (j n) (m n) y
    have e1 : ‖(D - η) * t‖ ≤ ε / 3 := by
      rw [norm_mul]
      calc ‖D - η‖ * ‖t‖ ≤ ε / (3 * M') * M' := by gcongr
        _ = ε / 3 := by field_simp
    have e2 : ‖η * (t - τ y)‖ < ε / 3 := by
      rw [norm_mul]
      have := norm_pos_iff.2 hη0
      calc ‖η‖ * ‖t - τ y‖ < ‖η‖ * (ε / (3 * ‖η‖)) := by gcongr
        _ = ε / 3 := by field_simp
    calc ‖u + D * t - (a + η * τ y)‖ = ‖(u - a) + (D - η) * t + η * (t - τ y)‖ := by ring_nf
      _ ≤ _ := norm_add₃_le
      _ < ε := by linarith
  have hg' : ∀ x ∈ W0 𝒰 B j, deriv g x ≠ 0 := fun x hx => by
    have h1 := (hτ.differentiableAt (hW.mem_nhds hx)).hasDerivAt
    rw [((h1.const_mul η).const_add a).deriv]
    exact mul_ne_zero hη0 (hτ' x hx)
  -- the limit values are points where `G → id`
  have hgI : ∀ x ∈ W0 𝒰 B j, IdAt 𝒰 (fun n => GG (B n) (j n)) (g x) := fun x hx => by
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x hx
    have hgx : HasDerivAt g (deriv g x) x := (hg.differentiableAt (hW.mem_nhds hx)).hasDerivAt
    obtain ⟨s, hs, hsne⟩ : ∃ s > 0, ∀ y ∈ ball x s, y ≠ x → g y ≠ g x := by
      have h1 := hgx.eventually_ne (hg' x hx) (c := g x)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h1
      exact h1
    set q := min r s / 3
    have hq : 0 < q := by positivity
    have hqr : 2 * q < r := by have := min_le_left r s; simp only [q]; linarith
    have hqs : q < s := by have := min_le_right r s; simp only [q]; linarith
    have hqW : closedBall x (2 * q) ⊆ W0 𝒰 B j := (closedBall_subset_ball hqr).trans hrW
    have hq1 : closedBall x q ⊆ closedBall x (2 * q) := closedBall_subset_closedBall (by linarith)
    have hgc : ContinuousOn g (closedBall x (2 * q)) := hg.continuousOn.mono hqW
    -- the maps are far from the center value on the circle
    obtain ⟨e, he, hemin⟩ : ∃ e > 0, ∀ y ∈ sphere x q, e ≤ ‖g y - g x‖ := by
      obtain ⟨y, hy, hmin⟩ := (isCompact_sphere x q).exists_isMinOn (NormedSpace.sphere_nonempty.2
          hq.le)
        (f := fun y => ‖g y - g x‖) ((hgc.mono (sphere_subset_closedBall.trans hq1)).sub
            continuousOn_const).norm
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hsne y ?_ ?_)), fun z hz => hmin hz⟩
      · rw [mem_ball, mem_sphere.1 hy]; exact hqs
      · rintro rfl
        rw [mem_sphere, dist_self] at hy; exact hq.ne hy
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 hconv _ hqW
        (isCompact_closedBall _ _)
    rw [Metric.tendstoUniformlyOn_iff] at hu
    have huc := (isCompact_closedBall x (2 * q)).uniformContinuousOn_of_continuous hgc
    rw [Metric.uniformContinuousOn_iff] at huc
    refine ⟨e / 8, by positivity, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 3) (by positivity)
    obtain ⟨r₁, hr₁, hinj⟩ := inj_near (fun n => differentiable_GG (B n)) (W0_sub hx)
    filter_upwards [hu (e / 8) (by positivity), hu (ε / 3) (by positivity), hinj, hm, S.ev,
      IdAt.compact (isCompact_closedBall x q) (fun z hz => W0_sub (hqW (hq1 hz)))
          (show 0 < min (δ / 2) q by positivity)]
      with n h1 h2 h3 h4 h5 h6 w hw
    set P := FF (B n) (j n) (m n)
    have hx0 : x ∈ closedBall x (2 * q) := mem_closedBall_self (by positivity)
    have e1 := h1 x hx0
    rw [dist_eq_norm] at e1
    have h7 : ball (P x) (e / 2 / 2) ⊆ P '' closedBall x q := by
      refine (FF_diff (m n)).diffContOnCl.ball_subset_image_closedBall hq (fun z hz => ?_) ?_
      · have e2 := h1 z (hq1 (sphere_subset_closedBall hz))
        rw [dist_eq_norm] at e2
        have e3 := hemin z hz
        have e4 : g z - g x = (g z - P z) + (P z - P x) - (g x - P x) := by ring
        rw [e4] at e3
        have e5 := e3.trans (norm_sub_le _ _)
        have e6 := norm_add_le (g z - P z) (P z - P x)
        change _ ≤ ‖P z - P x‖
        linarith
      · have h8 : ∀ᶠ z in 𝓝[≠] x, P z ≠ P x := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hr₁)]
              with z hz hzu h9
          exact hz (FF_inj h5.2.2 (S.hj n) h4 h3 hzu (mem_ball_self hr₁) h9)
        exact h8.frequently.filter_mono nhdsWithin_le_nhds
    rw [mem_ball_iff_norm] at hw
    have hw' : w ∈ ball (P x) (e / 2 / 2) := by
      rw [mem_ball_iff_norm]
      have := norm_sub_le_norm_sub_add_norm_sub w (g x) (P x)
      linarith
    obtain ⟨z, hz, rfl⟩ := h7 hw'
    have h8 := h6 z hz
    have hcomm : GG (B n) (j n) (P z) = P (GG (B n) (j n) z) := by
      change FF (B n) (j n) (p n) (FF (B n) (j n) (m n) z) = FF (B n) (j n) (m n) (FF (B n) (j n)
          (p n) z)
      rw [FF_comp h5.2.2 (S.hj n), FF_comp h5.2.2 (S.hj n), add_comm]
    rw [hcomm]
    set z' := GG (B n) (j n) z
    have hz2 : z' ∈ closedBall x (2 * q) := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z' z x
      have := h8.trans (min_le_right _ _)
      linarith
    have a1 := h2 z' hz2
    have a2 := h2 z (hq1 hz)
    have a3 := hδ' z' hz2 z (hq1 hz) (by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (h8.trans (min_le_left _ _)) (by linarith))
    rw [dist_eq_norm] at a1 a2 a3
    have a4 : P z' - P z = (g z' - g z) - (g z' - P z') + (g z - P z) := by ring
    rw [a4]
    have a5 := norm_add_le (g z' - g z - (g z' - P z')) (g z - P z)
    have a6 := norm_sub_le (g z' - g z) (g z' - P z')
    linarith
  have hgW : MapsTo g (W0 𝒰 B j) (W0 𝒰 B j) := by
    have h1 : IsPreconnected (g '' W0 𝒰 B j) := W0_pre.image _ hg.continuousOn
    have h2 : g y₀ = x₀ := by
      refine tendsto_nhds_unique (hconv.tendsto_comp (hg.continuousOn y₀ hy₀) hy₀ ?_) hx
      rw [hW.nhdsWithin_eq hy₀]; exact hy
    have h3 : W0 𝒰 B j = connectedComponentIn {x | IdAt 𝒰 (fun n => GG (B n) (j n)) x} x₀ :=
        connectedComponentIn_eq hx₀
    intro x hx
    rw [h3]
    refine h1.subset_connectedComponentIn ⟨y₀, hy₀, h2⟩ ?_ (mem_image_of_mem _ hx)
    rintro _ ⟨z, hz, rfl⟩
    exact hgI z hz
  exact ⟨g, hm, ha, hconv, hg, hgW, by simp only [g, hτ0]; ring⟩

omit S in
lemma _root_.MLC.Ident.IsSym.tendsto {m : ℕ → ℕ} {a : ℂ} {g : ℂ → ℂ} (h : IsSym 𝒰 B j m a g)
    {u : ℕ → ℂ} {x : ℂ}
    (hx : x ∈ W0 𝒰 B j) (hu : Tendsto u 𝒰 (𝓝 x)) : Tendsto (fun n => FF (B n) (j n) (m n) (u n))
        𝒰 (𝓝 (g x)) :=
  h.conv.tendsto_comp (h.diff.continuousOn x hx) hx (by rw [isOpen_W0.nhdsWithin_eq hx]; exact hu)

omit S in
lemma _root_.MLC.Ident.IsSym.mem {m : ℕ → ℕ} {a : ℂ} {g : ℂ → ℂ} (h : IsSym 𝒰 B j m a g)
    (h0 : (0 : ℂ) ∈ W0 𝒰 B j) :
    a ∈ W0 𝒰 B j := by rw [← h.zero]; exact h.maps h0

/-- Symmetries commute. -/
lemma sym_comm {m k : ℕ → ℕ} {a b : ℂ} {g h : ℂ → ℂ} (hg : IsSym 𝒰 B j m a g) (hh : IsSym 𝒰 B j k
    b h) :
    ∀ x ∈ W0 𝒰 B j, g (h x) = h (g x) := fun x hx => by
  have h1 := hg.tendsto (hh.maps hx) (hh.tendsto hx tendsto_const_nhds)
  have h2 := hh.tendsto (hg.maps hx) (hg.tendsto hx tendsto_const_nhds)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [S.ev] with n h3
  rw [FF_comp h3.2.2 (S.hj n), FF_comp h3.2.2 (S.hj n), add_comm]

/-- The inverse of a symmetry is a symmetry. -/
theorem sym_inv {m : ℕ → ℕ} {a : ℂ} {g : ℂ → ℂ} (hg : IsSym 𝒰 B j m a g) : ∃ (k : ℕ → ℕ) (b : ℂ)
    (h : ℂ → ℂ),
    IsSym 𝒰 B j k b h ∧ (∀ x ∈ W0 𝒰 B j, h (g x) = x) ∧ ∀ x ∈ W0 𝒰 B j, g (h x) = x := by
  obtain ⟨C, hC, hD⟩ := S.Dm_bdd
  have hC0 : 0 < C := by linarith
  have hW := isOpen_W0 (𝒰 := 𝒰) (B := B) (j := j)
  have haW := hg.mem S.zero_mem_W0
  set k : ℕ → ℕ := fun n => p n - m n with hk
  have hkp : ∀ᶠ n in 𝒰, k n ≤ p n := Eventually.of_forall fun n => Nat.sub_le _ _
  set u : ℕ → ℂ := fun n => PsiI (B n) (j n) 0 (pt (B n) (m n)) with hu
  have hu0 : ∀ᶠ n in 𝒰, FF (B n) (j n) (k n) (u n) = 0 := by
    filter_upwards [S.ev, hg.le] with n h1 h2
    rw [hu, FF_mark h1.2.2 (S.hj n), hk, Nat.add_sub_cancel' h2, pt_p, PsiI_pt]
  -- `D_k` is bounded, because `(T_k)'` does not degenerate at the mark
  obtain ⟨τ, hτ, hTτ⟩ := montel (𝒰 := 𝒰) hW (F := fun n => TT (B n) (j n) (k n)) fun x hx => by
    obtain ⟨r, hr, M, h⟩ := S.TT_bdd x hx
    refine ⟨r, hr, M, ?_⟩
    filter_upwards [h] with n h1 using ⟨(differentiable_TT (B n) _).differentiableOn,
        h1 _ (Nat.sub_le _ _)⟩
  have h1 := hTτ.deriv (Eventually.of_forall fun n => (differentiable_TT (B n) (k
      n)).differentiableOn) hW
  have hτ' : ∀ x ∈ W0 𝒰 B j, deriv τ x ≠ 0 := by
    refine (hurwitz hW W0_pre h1 (hτ.deriv hW) fun x hx => ?_).resolve_right fun h => ?_
    · obtain ⟨r, hr, h⟩ := inj_near (fun n => differentiable_GG (B n)) (W0_sub hx)
      refine ⟨r, hr, ?_⟩
      filter_upwards [h, S.ev] with n h1 h2
      refine ⟨((differentiable_TT (B n) (k n)).differentiableOn.deriv isOpen_univ).mono
          (subset_univ _), fun w hw => ?_⟩
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball (differentiable_TT (B n) (k
          n)).differentiableOn
        (TT_inj (B n) h2.2.2 (S.hj n) (Nat.sub_le _ _) h1) hw
    · have h2 := h1.tendsto_at S.zero_mem_W0
      rw [h 0 S.zero_mem_W0] at h2
      have h3 : Tendsto (fun n => deriv (TT (B n) (j n) (k n)) 0) 𝒰 (𝓝 1) :=
        tendsto_const_nhds.congr' (S.ev.mono fun n h => (deriv_TT (B n) h.2.2 (S.hj n) _).symm)
      exact zero_ne_one (tendsto_nhds_unique h2 h3)
  have h2 : Tendsto (fun n => deriv (TT (B n) (j n) (k n)) (u n)) 𝒰 (𝓝 (deriv τ a)) :=
    h1.tendsto_comp ((hτ.deriv hW).continuousOn a haW) haW (by rw [hW.nhdsWithin_eq haW]; exact
        hg.lim)
  -- the product of the two derivatives is the multiplier
  have h3 : ∀ᶠ n in 𝒰, Dm (B n) (k n) * deriv (TT (B n) (j n) (k n)) (u n) * Dm (B n) (m n) =
      (B n).mult := by
    filter_upwards [S.ev, hg.le] with n g1 g2
    have e1 : HasDerivAt (FF (B n) (j n) (k n)) (Dm (B n) (k n) * deriv (TT (B n) (j n) (k n))
        (u n)) (u n) := by
      rw [show FF (B n) (j n) (k n) = fun x => PsiI (B n) (j n) 0 (pt (B n) (k n)) + Dm (B n)
          (k n) * TT (B n) (j n) (k n) x
        from funext (FF_eq g1.2.2 (S.hj n) _)]
      exact (((differentiable_TT (B n) (k n)) (u n)).hasDerivAt.const_mul _).const_add _
    have e2 : HasDerivAt (FF (B n) (j n) (m n)) (Dm (B n) (m n) * 1) 0 := by
      rw [show FF (B n) (j n) (m n) = fun x => PsiI (B n) (j n) 0 (pt (B n) (m n)) + Dm (B n)
          (m n) * TT (B n) (j n) (m n) x
        from funext (FF_eq g1.2.2 (S.hj n) _), ← deriv_TT (B n) g1.2.2 (S.hj n) (m n)]
      exact (((differentiable_TT (B n) (m n)) 0).hasDerivAt.const_mul _).const_add _
    have e3 : HasDerivAt (GG (B n) (j n)) (Dm (B n) (p n) * 1) 0 := by
      rw [show GG (B n) (j n) = fun x => PsiI (B n) (j n) 0 (pt (B n) (p n)) + Dm (B n) (p n)
          * TT (B n) (j n) (p n) x
        from funext (FF_eq g1.2.2 (S.hj n) _), ← deriv_TT (B n) g1.2.2 (S.hj n) (p n)]
      exact (((differentiable_TT (B n) (p n)) 0).hasDerivAt.const_mul _).const_add _
    have e4 : HasDerivAt (fun x => FF (B n) (j n) (k n) (FF (B n) (j n) (m n) x))
        (Dm (B n) (k n) * deriv (TT (B n) (j n) (k n)) (u n) * (Dm (B n) (m n) * 1)) 0 := by
      refine HasDerivAt.comp (h₂ := FF (B n) (j n) (k n)) 0 ?_ e2
      rw [FF_zero]; exact e1
    have e5 : (fun x => FF (B n) (j n) (k n) (FF (B n) (j n) (m n) x)) = GG (B n) (j n) :=
        funext fun x => by
      rw [FF_comp g1.2.2 (S.hj n), hk, Nat.sub_add_cancel g2]; rfl
    rw [e5] at e4
    have e6 := e4.unique e3
    rw [mul_one, mul_one, Dm_p] at e6
    exact e6
  have hc : 0 < ‖deriv τ a‖ := norm_pos_iff.2 (hτ' a haW)
  have hDk : ∀ᶠ n in 𝒰, ‖Dm (B n) (k n)‖ ≤ 4 * C / ‖deriv τ a‖ := by
    have g3 : ∀ᶠ n in 𝒰, ‖(B n).mult‖ ≤ 2 := by
      have := S.hμ.norm
      rw [norm_one] at this
      exact this.eventually_le_const one_lt_two
    filter_upwards [h3, h2.norm.eventually_const_le (half_lt_self hc), g3, hD, hg.le]
        with n g1 g2 g3 g4 g5
    have g6 := (g4 _ g5).1
    have g7 := congrArg norm g1
    rw [norm_mul, norm_mul] at g7
    rw [le_div_iff₀ hc]
    have g8 : ‖Dm (B n) (k n)‖ * (‖deriv τ a‖ / 2) * C⁻¹ ≤ 2 := by
      refine le_trans ?_ (g7.le.trans g3)
      gcongr
    have g9 : ‖Dm (B n) (k n)‖ * (‖deriv τ a‖ / 2) * C⁻¹ * C ≤ 2 * C := by gcongr
    rw [inv_mul_cancel_right₀ hC0.ne'] at g9
    linarith
  -- so the marks of `b_k` are bounded
  obtain ⟨r, hr, M, hM⟩ := S.TT_bdd a haW
  have hvb : ∀ᶠ n in 𝒰, ‖PsiI (B n) (j n) 0 (pt (B n) (k n))‖ ≤ 4 * C / ‖deriv τ a‖ * M := by
    filter_upwards [hu0, hDk, hM, hg.lim.eventually (ball_mem_nhds a hr), S.ev] with n g1 g2 g3 g4
        g5
    rw [FF_eq g5.2.2 (S.hj n)] at g1
    rw [eq_neg_of_add_eq_zero_left g1, norm_neg, norm_mul]
    have := g3 (k n) (Nat.sub_le _ _) (u n) g4
    gcongr
  obtain ⟨b, hb, -⟩ := exists_lim hvb
  obtain ⟨h, hh⟩ := S.exists_sym hkp hb haW hg.lim S.zero_mem_W0 (tendsto_const_nhds.congr'
      (hu0.mono fun n h => h.symm))
  refine ⟨k, b, h, hh, fun x hx => ?_, fun x hx => ?_⟩
  · refine tendsto_nhds_unique (hh.tendsto (hg.maps hx) (hg.tendsto hx tendsto_const_nhds))
      ((idAt_tendsto (W0_sub hx) tendsto_const_nhds).congr' ?_)
    filter_upwards [S.ev, hg.le] with n h3 h4
    rw [FF_comp h3.2.2 (S.hj n), hk, Nat.sub_add_cancel h4]; rfl
  · refine tendsto_nhds_unique (hg.tendsto (hh.maps hx) (hh.tendsto hx tendsto_const_nhds))
      ((idAt_tendsto (W0_sub hx) tendsto_const_nhds).congr' ?_)
    filter_upwards [S.ev, hg.le] with n h3 h4
    rw [FF_comp h3.2.2 (S.hj n), hk, Nat.add_sub_cancel' h4]; rfl

/-- Marks of different symmetries have distance at least `1`. -/
lemma sym_sep {m k : ℕ → ℕ} {a b : ℂ} {g h : ℂ → ℂ} (hg : IsSym 𝒰 B j m a g) (hh : IsSym 𝒰 B j k b
    h) (hab : a ≠ b) :
    1 ≤ ‖a - b‖ := by
  refine ge_of_tendsto (hg.lim.sub hh.lim).norm ?_
  filter_upwards [(hg.lim.sub hh.lim).eventually_ne (sub_ne_zero.2 hab)] with n hn
  exact (S.hcl n).marks (S.hj n) (pt_mem _ _) (pt_mem _ _) fun he => hn (by rw [he, sub_self])

end Setting

end seq

/-! ## 16. Commuting automorphisms of the disk -/

/-- **The Riemann mapping theorem** (PROVED (`ParaJ.riemann`), textbook: Rudin, Real and Complex
Analysis, 14.8 with 13.11) for a plane
domain that contains the filled hulls of its compact subsets; this is the form in which simple
connectivity is
established in the proof of Lemma A.2, Step 3. Mathlib has the first two steps of the proof only. -/
def RiemannMapping : Prop := ∀ U : Set ℂ, IsOpen U → IsPreconnected U → U ≠ univ →
  (∀ K ⊆ U, IsCompact K → ∀ x ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ x) → x ∈ U)
      → ∀ a ∈ U,
  ∃ ψ χ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) U ∧ DifferentiableOn ℂ χ U ∧
    MapsTo χ U (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) ∧ (∀ x ∈ U, ψ (χ x) = x) ∧ ψ 0 = a

/-- `φ` is an automorphism of the unit disk with inverse `φ'`. -/
structure Aut (φ φ' : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ (ball 0 1)
  maps : MapsTo φ (ball 0 1) (ball 0 1)
  diff' : DifferentiableOn ℂ φ' (ball 0 1)
  maps' : MapsTo φ' (ball 0 1) (ball 0 1)
  left : ∀ z ∈ ball (0 : ℂ) 1, φ' (φ z) = z
  right : ∀ z ∈ ball (0 : ℂ) 1, φ (φ' z) = z

lemma Pick_φ_self (w : ℂ) : Pick.φ w w = 0 := by simp [Pick.φ]
lemma Pick_φ_zero (w : ℂ) : Pick.φ w 0 = -w := by simp [Pick.φ]

/-- Automorphisms of the disk are Möbius maps. -/
lemma Aut.formula {φ φ' : ℂ → ℂ} (h : Aut φ φ') : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
    φ z * (1 + (starRingEnd ℂ) (φ 0) * (ω * z)) = ω * z + φ 0 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set w := φ 0 with hw
  have hw1 : ‖w‖ < 1 := by simpa using h.maps h00
  have hw1' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hφ : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz => by simpa using h.maps hz
  set F : ℂ → ℂ := fun z => Pick.φ w (φ z) with hF
  have hF0 : F 0 = 0 := Pick_φ_self w
  have hFd : DifferentiableOn ℂ F (ball 0 1) := (Pick.φ_diff hw1).comp h.diff h.maps
  have hFm : MapsTo F (ball 0 1) (ball 0 1) := fun z hz => by simpa using Pick.φ_lt hw1 (hφ z hz)
  set F' : ℂ → ℂ := fun z => φ' (Pick.φ (-w) z) with hF'
  have hm1 : MapsTo (Pick.φ (-w)) (ball 0 1) (ball 0 1) := fun z hz => by
      simpa using Pick.φ_lt hw1' (by simpa using hz)
  have hF'0 : F' 0 = 0 := by simp only [hF', Pick_φ_zero, neg_neg]; rw [hw]; exact h.left 0 h00
  have hF'd : DifferentiableOn ℂ F' (ball 0 1) := h.diff'.comp (Pick.φ_diff hw1') hm1
  have hF'm : MapsTo F' (ball 0 1) (ball 0 1) := fun z hz => h.maps' (hm1 hz)
  have hFF : ∀ z ∈ ball (0 : ℂ) 1, F' (F z) = z := fun z hz => by
    simp only [hF, hF']; rw [Pick.φ_neg hw1 (hφ z hz)]; exact h.left z hz
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ = ‖z‖ := fun z hz => by
    refine le_antisymm (norm_le_norm_of_mapsTo_ball hFd (hFm.mono_right ball_subset_closedBall)
        hF0 (by simpa using hz)) ?_
    have := norm_le_norm_of_mapsTo_ball hF'd (hF'm.mono_right ball_subset_closedBall) hF'0 (z :=
        F z) (by simpa using hFm hz)
    rwa [hFF z hz] at this
  have hz₀ : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  obtain ⟨ω, hω, hE⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hFd
    (by rw [hF0]; exact hFm.mono_right ball_subset_closedBall) ⟨_, hz₀, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hF0, sub_zero, sub_zero, norm_div,
          hnorm _ hz₀, div_self (by norm_num),
        div_one]⟩
  refine ⟨ω, by rw [hω]; norm_num, fun z hz => ?_⟩
  have h1 : F z = ω * z := by have := hE hz; simp only [hF0] at this; rw [this]; simp [mul_comm]
  have h2 : φ z = Pick.φ (-w) (ω * z) := by rw [← h1]; exact (Pick.φ_neg hw1 (hφ z hz)).symm
  have h3 : ‖ω * z‖ < 1 := by rw [norm_mul, hω]; simpa using hz
  have h4 := Pick.den_ne hw1' h3
  rw [h2, Pick.φ, show 1 + (starRingEnd ℂ) w * (ω * z) = 1 - (starRingEnd ℂ) (-w) * (ω * z)
      by rw [map_neg]; ring,
    div_mul_cancel₀ _ h4]
  ring

/-- The closed sector `{r e^{iθ} : 0 ≤ r ≤ 1, θ₁ ≤ θ ≤ θ₂}`. -/
noncomputable def sector (θ₁ θ₂ : ℝ) : Set ℂ := (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp (x.2 *
    I)) '' (Icc 0 1 ×ˢ Icc θ₁ θ₂)

lemma isCompact_sector (θ₁ θ₂ : ℝ) : IsCompact (sector θ₁ θ₂) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

lemma norm_expI (θ : ℝ) : ‖Complex.exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- **Finite overlap.** For a commuting family of automorphisms of the disk with a discrete orbit
of `0` there is a
sector that meets its image under only finitely many members of the family. -/
theorem finite_overlap {ι : Type*} {φ φ' : ι → ℂ → ℂ} (ha : ∀ i, Aut (φ i) (φ' i))
    (hc : ∀ i k, ∀ z ∈ ball (0 : ℂ) 1, φ i (φ k z) = φ k (φ i z)) (hd : ∀ r < 1, {i | ‖φ i 0‖ ≤
        r}.Finite) :
    ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 1 ∧ {i | ∃ z ∈ ball (0 : ℂ) 1 ∩ sector θ₁ θ₂,
        φ i z ∈ sector θ₁ θ₂}.Finite := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hid : ∀ i, φ i 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ i z = z
  · refine ⟨0, 1 / 2, by norm_num, by norm_num, (hd 0 one_pos).subset fun i _ => ?_⟩
    simp [(hid i).1]
  push Not at hid
  obtain ⟨i₀, hi₀⟩ := hid
  choose ω hω hform using fun i => (ha i).formula
  set W := φ i₀ 0
  set O := ω i₀
  -- the fixed points
  set P : Polynomial ℂ := Polynomial.C ((starRingEnd ℂ) W * O) * Polynomial.X ^ 2 + Polynomial.C
      (1 - O) * Polynomial.X
    - Polynomial.C W with hP
  have hPe : ∀ z, P.eval z = z * (1 + (starRingEnd ℂ) W * (O * z)) - (O * z + W) :=
      fun z => by simp [hP]; ring
  have hP0 : P ≠ 0 := fun h => by
    have e0 : W = 0 := by
      have eq := hPe 0
      rw [h, Polynomial.eval_zero, zero_mul, mul_zero, zero_add, zero_sub] at eq
      exact neg_eq_zero.mp eq.symm
    have e1 : O = 1 := by have := hPe 1; rw [h, e0] at this; simp at this; linear_combination this
    obtain ⟨z, hz, hz'⟩ := hi₀ e0
    refine hz' ?_
    have := hform i₀ z hz
    change φ i₀ z * (1 + (starRingEnd ℂ) W * (O * z)) = O * z + W at this
    rw [e0, e1] at this; simpa using this
  -- a sector that avoids the fixed points
  obtain ⟨θ₁, θ₂, h12, h12', hav⟩ : ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ < θ₁ + 1 ∧ ∀ z ∈ sector θ₁ θ₂, ‖z‖ =
      1 → P.eval z ≠ 0 := by
    have hbad : {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ P.eval (Complex.exp (θ * I)) = 0}.Finite := by
      refine Set.Finite.of_finite_image (f := fun θ : ℝ => Complex.exp (θ * I)) ((P.rootSet_finite
          ℂ).subset ?_) ?_
      · rintro _ ⟨θ, ⟨-, hθ⟩, rfl⟩
        rw [Polynomial.mem_rootSet]; exact ⟨hP0, by simpa using hθ⟩
      · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
        have h1 := congrArg Complex.arg hab
        have hpi := Real.pi_gt_three
        simp only at h1
        rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith
            [ha.1], by linarith [ha.2]⟩,
          (toIocMod_eq_self _).2 ⟨by linarith [hb.1], by linarith [hb.2]⟩] at h1
    have hop : IsOpen (Ioo (0 : ℝ) 1 \ {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ P.eval (Complex.exp (θ * I)) =
        0}) :=
      isOpen_Ioo.sdiff hbad.isClosed
    obtain ⟨t, ht⟩ : (Ioo (0 : ℝ) 1 \ {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ P.eval (Complex.exp (θ * I)) =
        0}).Nonempty :=
      ((Ioo_infinite one_pos).sdiff hbad).nonempty
    obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.1 hop t ht
    refine ⟨t, t + min (e / 2) (1 / 2), by have : 0 < min (e / 2) (1 / 2) := by positivity
                                           linarith, by have :=
                                               min_le_right (e / 2) (1 / 2 : ℝ); linarith, ?_⟩
    rintro _ ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩ h1 h2
    simp only [norm_mul, norm_expI, mul_one, norm_real, Real.norm_of_nonneg hs.1] at h1
    simp only [h1, ofReal_one, one_mul] at h2
    have h3 : θ ∈ ball t e := by
      have := min_le_left (e / 2) (1 / 2 : ℝ)
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
    exact (heb h3).2 ⟨(heb h3).1, h2⟩
  refine ⟨θ₁, θ₂, h12, h12', ?_⟩
  by_contra hinf
  have hinf : {i | ∃ z ∈ ball (0 : ℂ) 1 ∩ sector θ₁ θ₂, φ i z ∈ sector θ₁ θ₂}.Infinite := hinf
  set i := hinf.natEmbedding
  have hi : ∀ k, ∃ z ∈ ball (0 : ℂ) 1 ∩ sector θ₁ θ₂, φ (i k).val z ∈ sector θ₁ θ₂ :=
      fun k => (i k).property
  choose z hz hz' using hi
  let 𝒱 : Ultrafilter ℕ := hyperfilter ℕ
  have hlt : ∀ i, ‖φ i 0‖ < 1 := fun i => by simpa using (ha i).maps h00
  -- limits
  obtain ⟨ξ, hξ, -⟩ := exists_lim (𝒰 := 𝒱) (u := fun k => φ (i k).val 0) (B := 1)
      (Eventually.of_forall fun k => (hlt _).le)
  obtain ⟨o, ho, -⟩ := exists_lim (𝒰 := 𝒱) (u := fun k => ω (i k).val) (B := 1)
      (Eventually.of_forall fun k => (hω _).le)
  have ho1 : ‖o‖ = 1 := tendsto_nhds_unique ho.norm (by simp only [hω]; exact tendsto_const_nhds)
  have hξ1 : ‖ξ‖ = 1 := by
    refine le_antisymm (le_of_tendsto hξ.norm (Eventually.of_forall fun k => (hlt _).le))
        (le_of_forall_lt fun r hr => ?_)
    obtain ⟨r', h1, h2⟩ := exists_between hr
    refine h1.trans_le (ge_of_tendsto hξ.norm ?_)
    have h3 : {k | ‖φ (i k).val 0‖ ≤ r'}.Finite := (hd r' h2).preimage fun a _ b _ hab =>
        i.injective (Subtype.ext hab)
    have h4 : ∀ᶠ k in (𝒱 : Filter ℕ), k ∉ {k | ‖φ (i k).val 0‖ ≤ r'} := by
      exact hyperfilter_le_cofinite h3.compl_mem_cofinite
    filter_upwards [h4] with k hk
    exact (not_le.1 hk).le
  have hξξ : (starRingEnd ℂ) ξ * ξ = 1 := by rw [mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ1]; norm_num
  have hξ' : Tendsto (fun k => (starRingEnd ℂ) (φ (i k).val 0)) 𝒱 (𝓝 ((starRingEnd ℂ) ξ)) :=
    (Complex.continuous_conj.tendsto ξ).comp hξ
  -- the limit of the relation `φ_k(x_k) = y_k`
  have key : ∀ (x y : ℕ → ℂ) (x₀ y₀ : ℂ), (∀ k, x k ∈ ball (0 : ℂ) 1) → (∀ k, φ (i k).val (x k) =
      y k) →
      Tendsto x 𝒱 (𝓝 x₀) → Tendsto y 𝒱 (𝓝 y₀) → y₀ = ξ ∨ o * x₀ = -ξ := fun x y x₀ y₀ hx hxy h1 h2
          => by
    have h3 : Tendsto (fun k => y k * (1 + (starRingEnd ℂ) (φ (i k).val 0) * (ω (i k).val * x k))) 𝒱
        (𝓝 (y₀ * (1 + (starRingEnd ℂ) ξ * (o * x₀)))) := h2.mul (tendsto_const_nhds.add (hξ'.mul
            (ho.mul h1)))
    have h4 : Tendsto (fun k => ω (i k).val * x k + φ (i k).val 0) 𝒱 (𝓝 (o * x₀ + ξ)) :=
        (ho.mul h1).add hξ
    have h5 : y₀ * (1 + (starRingEnd ℂ) ξ * (o * x₀)) = o * x₀ + ξ := by
      refine tendsto_nhds_unique h3 (h4.congr fun k => ?_)
      rw [← hform _ _ (hx k), hxy]
    have h6 : (y₀ - ξ) * (ξ + o * x₀) = 0 := by
      linear_combination ξ * h5 - y₀ * o * x₀ * hξξ
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact Or.inl (sub_eq_zero.1 h7)
    · exact Or.inr (by linear_combination h7)
  set v := φ i₀ 0
  have hv : v ∈ ball (0 : ℂ) 1 := (ha i₀).maps h00
  -- fixed points of the member `i₀`
  have hfix : ∀ (x : ℕ → ℂ) (x₀ : ℂ), (∀ k, x k ∈ ball (0 : ℂ) 1) → Tendsto x 𝒱 (𝓝 x₀) →
      Tendsto (fun k => φ i₀ (x k)) 𝒱 (𝓝 x₀) → P.eval x₀ = 0 := fun x x₀ hx h1 h2 => by
    rw [hPe, sub_eq_zero]
    have h3 : Tendsto (fun k => φ i₀ (x k) * (1 + (starRingEnd ℂ) W * (O * x k))) 𝒱
        (𝓝 (x₀ * (1 + (starRingEnd ℂ) W * (O * x₀)))) :=
      h2.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)))
    refine tendsto_nhds_unique h3 (((tendsto_const_nhds.mul h1).add tendsto_const_nhds).congr fun
        k => ?_)
    exact (hform i₀ _ (hx k)).symm
  have lim_of : ∀ x : ℕ → ℂ, (∀ k, x k ∈ ball (0 : ℂ) 1) → ∃ x₀, Tendsto x 𝒱 (𝓝 x₀) :=
      fun x hx => by
    obtain ⟨x₀, h, -⟩ := exists_lim (𝒰 := 𝒱) (u := x) (B := 1) (Eventually.of_forall fun k => by
      have := hx k; rw [mem_ball_zero_iff] at this; exact this.le)
    exact ⟨x₀, h⟩
  have hξΛ : P.eval ξ = 0 := by
    refine hfix (fun k => φ (i k).val 0) ξ (fun k => (ha _).maps h00) hξ ?_
    obtain ⟨y₀, hy₀⟩ := lim_of (fun k => φ i₀ (φ (i k).val 0)) fun k => (ha _).maps
        ((ha _).maps h00)
    rcases key (fun _ => v) (fun k => φ i₀ (φ (i k).val 0)) v y₀ (fun _ => hv) (fun k => hc _ _ 0
        h00) tendsto_const_nhds hy₀
      with h1 | h1
    · rwa [h1] at hy₀
    · have := congrArg norm h1
      rw [norm_mul, ho1, one_mul, norm_neg, hξ1] at this
      rw [mem_ball_zero_iff] at hv; exact absurd this hv.ne
  have hη : ∀ x₀, o * x₀ = -ξ → ‖x₀‖ = 1 ∧ P.eval x₀ = 0 := fun x₀ hx₀ => by
    refine ⟨by have := congrArg norm hx₀; rwa [norm_mul, ho1, one_mul, norm_neg, hξ1] at this, ?_⟩
    have ho0 : o ≠ 0 := norm_pos_iff.1 (by rw [ho1]; exact one_pos)
    have hu : ∀ k, φ' (i k).val 0 ∈ ball (0 : ℂ) 1 := fun k => (ha _).maps' h00
    obtain ⟨u₀, hu₀⟩ := lim_of _ hu
    have e1 : u₀ = x₀ := by
      rcases key _ (fun _ => 0) u₀ 0 hu (fun k => (ha _).right 0 h00) hu₀ tendsto_const_nhds with
          h1 | h1
      · rw [← h1, norm_zero] at hξ1; exact absurd hξ1 zero_ne_one
      · exact mul_left_cancel₀ ho0 (h1.trans hx₀.symm)
    rw [e1] at hu₀
    refine hfix _ x₀ hu hu₀ ?_
    have hu' : ∀ k, φ i₀ (φ' (i k).val 0) ∈ ball (0 : ℂ) 1 := fun k => (ha _).maps (hu k)
    obtain ⟨y₀, hy₀⟩ := lim_of _ hu'
    rcases key _ (fun _ => v) y₀ v hu' (fun k => by rw [hc _ _ _ (hu k), (ha _).right 0 h00])
        hy₀ tendsto_const_nhds
      with h1 | h1
    · rw [mem_ball_zero_iff, h1, hξ1] at hv; exact absurd hv (lt_irrefl _)
    · rwa [mul_left_cancel₀ ho0 (h1.trans hx₀.symm)] at hy₀
  -- the contradiction
  have hcl := (isCompact_sector θ₁ θ₂).isClosed
  obtain ⟨x₀, hx₀⟩ := lim_of z fun k => (hz k).1
  obtain ⟨y₀, hy₀⟩ := lim_of (fun k => φ (i k).val (z k)) fun k => (ha _).maps (hz k).1
  have hx₀S := hcl.mem_of_tendsto hx₀ (Eventually.of_forall fun k => (hz k).2)
  have hy₀S := hcl.mem_of_tendsto hy₀ (Eventually.of_forall hz')
  rcases key z _ x₀ y₀ (fun k => (hz k).1) (fun k => rfl) hx₀ hy₀ with h1 | h1
  · exact hav y₀ hy₀S (by rw [h1, hξ1]) (by rw [h1]; exact hξΛ)
  · exact hav x₀ hx₀S (hη x₀ h1).1 (hη x₀ h1).2

/-! ## 17. The second case, Steps 6 and 7: overlaps of the images, and the area -/

lemma inj_compact {ι : Type*} {𝒰 : Ultrafilter ι} {F : ι → ℂ → ℂ} (hF : ∀ i, Differentiable ℂ (F
    i)) {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ x ∈ K, IdAt 𝒰 F x) : ∀ᶠ i in 𝒰, InjOn (F i) K := by
  by_contra hcon
  have h1 : ∀ᶠ i in (𝒰 : Filter ι), ∃ z : ℂ × ℂ, z.1 ∈ K ∧ z.2 ∈ K ∧ F i z.1 = F i z.2 ∧ z.1 ≠ z.2
      := by
    refine (Ultrafilter.eventually_not.2 hcon).mono fun i hi => ?_
    unfold InjOn at hi
    push Not at hi
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hi
    exact ⟨(x, y), hx, hy, hxy, hne⟩
  obtain ⟨z, hz⟩ := h1.choice
  have lim : ∀ u : ι → ℂ, (∀ᶠ i in 𝒰, u i ∈ K) → ∃ x ∈ K, Tendsto u 𝒰 (𝓝 x) := fun u hu =>
    hK.ultrafilter_le_nhds (𝒰.map u) (le_principal_iff.2 (Ultrafilter.mem_map.2 hu))
  obtain ⟨x, hx, hx'⟩ := lim (fun i => (z i).1) (hz.mono fun i h => h.1)
  obtain ⟨y, hy, hy'⟩ := lim (fun i => (z i).2) (hz.mono fun i h => h.2.1)
  have h2 : x = y := tendsto_nhds_unique (idAt_tendsto (h x hx) hx')
    ((idAt_tendsto (h y hy) hy').congr' (hz.mono fun i h => h.2.2.1.symm))
  rw [← h2] at hy'
  obtain ⟨r, hr, h3⟩ := inj_near hF (h x hx)
  obtain ⟨i, h4, h5, h6, h7⟩ := (h3.and ((hx'.eventually (ball_mem_nhds x hr)).and
      ((hy'.eventually (ball_mem_nhds x hr)).and hz))).exists
  exact h7.2.2.2 (h4 h5 h6 h7.2.2.1)

lemma compact_lim {ι : Type*} {𝒰 : Ultrafilter ι} {K : Set ℂ} (hK : IsCompact K) {u : ι → ℂ}
    (hu : ∀ᶠ i in 𝒰, u i ∈ K) :
    ∃ x ∈ K, Tendsto u 𝒰 (𝓝 x) :=
  hK.ultrafilter_le_nhds (𝒰.map u) (le_principal_iff.2 (Ultrafilter.mem_map.2 hu))

/-- `s log(1/s)` is nearly constant under small changes of `s`. -/
lemma slog {δ a : ℝ} (hδ : 0 < δ) (ha : a < 1) : ∃ ε > 0, ∀ s ∈ Icc δ a, ∀ s' : ℝ,
    |s' - s| ≤ ε → 0 < s' ∧ s' < 1 ∧
    s' * Real.log (1 / s') ≤ 3 / 2 * (s * Real.log (1 / s)) := by
  set b := (1 + a) / 2
  have hb : b < 1 := by simp only [b]; linarith
  set q : ℝ → ℝ := fun s => s * Real.log (1 / s)
  have hq : ContinuousOn q (Icc (δ / 2) b) := by
    refine continuousOn_id.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id fun s hs
        => ?_) fun s hs => ?_)
    · have : 0 < s := by linarith [hs.1]
      exact this.ne'
    · have : 0 < s := by linarith [hs.1]
      exact (one_div_pos.2 this).ne'
  have hpos : ∀ s ∈ Icc (δ / 2) b, 0 < q s := fun s hs => by
    have h1 : 0 < s := by linarith [hs.1]
    exact mul_pos h1 (Real.log_pos (by rw [lt_div_iff₀ h1]; linarith [hs.2]))
  by_cases hne : δ ≤ a
  swap
  · exact ⟨1, one_pos, fun s hs => absurd (hs.1.trans hs.2) hne⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (δ / 2) b) ⟨δ, by linarith,
      by simp only [b]; linarith⟩ hq
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hq
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨e, he, h1⟩ := huc (q s₀ / 2) (half_pos (hpos s₀ hs₀))
  refine ⟨min (e / 2) (min (δ / 2) ((1 - a) / 2)), by have : 0 < 1 - a := by linarith
                                                      positivity, fun s hs s' hs' => ?_⟩
  have h2 := hs'.trans (min_le_left _ _)
  have h3 := abs_le.1 (hs'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 := abs_le.1 (hs'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsm : s ∈ Icc (δ / 2) b := ⟨by linarith [hs.1], by simp only [b]; linarith [hs.2]⟩
  have hsm' : s' ∈ Icc (δ / 2) b := ⟨by linarith [hs.1], by simp only [b]; linarith [hs.2]⟩
  refine ⟨by linarith [hsm'.1], by linarith [hsm'.2], ?_⟩
  have h5 := h1 s' hsm' s hsm (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h5
  have h6 := (abs_lt.1 h5).2
  have h7 : q s₀ ≤ q s := hmin hsm
  change q s' ≤ 3 / 2 * q s
  linarith

lemma abs_det_smul (a : ℂ) : |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| =
    ‖a‖ ^ 2 := by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, coe_basisOneI, Complex.sq_norm, Complex.normSq_apply]
  rw [this, abs_of_nonneg (by positivity)]

open MeasureTheory ENNReal in
/-- Change of variables for an injective holomorphic map. -/
lemma lintegral_image {h : ℂ → ℂ} {K : Set ℂ} (hK : MeasurableSet K) (hd : ∀ z ∈ K,
    DifferentiableAt ℂ h z) (hi : InjOn h K)
    (g : ℂ → ℝ≥0∞) : ∫⁻ w in h '' K, g w = ∫⁻ z in K, ENNReal.ofReal (‖deriv h z‖ ^ 2) * g (h z)
        := by
  have h1 : ∀ z ∈ K, HasFDerivWithinAt h ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h
      z)).restrictScalars ℝ) K z := fun z hz =>
    ((hd z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK h1 hi]
  exact lintegral_congr fun z => by rw [abs_det_smul]

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- The marks `a` whose symmetry moves some point of `K` into `K`. -/
def Over (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (K : Set ℂ) : Set ℂ :=
  {a | ∃ m g, IsSym 𝒰 B j m a g ∧ ∃ y ∈ K, g y ∈ K}

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

/-- **Step 6**: if `f^m` maps a point of `Ψ(G(K))` into `Ψ(G(K))`, the mark of `b_m` is close to a
mark in `Over K`. -/
lemma overlap_mark {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Om 𝒰 B j Y c₃) : ∀ᶠ n in 𝒰,
    ∀ m < p n, ∀ x ∈ K, ∀ y ∈ K,
    FF (B n) (j n) m (GG (B n) (j n) y) = GG (B n) (j n) x →
    ∃ a ∈ Over 𝒰 B j K, ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 3 := by
  by_contra hcon
  have h1 : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ z : ℕ × ℂ × ℂ, z.1 < p n ∧ z.2.1 ∈ K ∧ z.2.2 ∈ K ∧
      FF (B n) (j n) z.1 (GG (B n) (j n) z.2.2) = GG (B n) (j n) z.2.1 ∧
      ∀ a ∈ Over 𝒰 B j K, 1 / 3 ≤ ‖PsiI (B n) (j n) 0 (pt (B n) z.1) - a‖ := by
    refine (Ultrafilter.eventually_not.2 hcon).mono fun n hn => ?_
    push Not at hn
    obtain ⟨m, hm, x, hx, y, hy, h1, h2⟩ := hn
    exact ⟨(m, x, y), hm, hx, hy, h1, h2⟩
  obtain ⟨z, hz⟩ := h1.choice
  obtain ⟨x₀, hx₀, hx⟩ := compact_lim hK (u := fun n => (z n).2.1) (hz.mono fun n h => h.2.1)
  obtain ⟨y₀, hy₀, hy⟩ := compact_lim hK (u := fun n => (z n).2.2) (hz.mono fun n h => h.2.2.1)
  have hKW := hKΩ.trans S.Om_sub_W0
  have hGx := idAt_tendsto (W0_sub (hKW hx₀)) hx
  have hGy := idAt_tendsto (W0_sub (hKW hy₀)) hy
  -- the marks are bounded
  obtain ⟨a, ha, ha1, r, hr, hlift⟩ := S.Om_lift y₀ (hKΩ hy₀)
  set a₁ := (1 + a) / 2 with ha₁
  have h01 : a < a₁ := by simp only [a₁]; linarith
  have h11 : a₁ < 1 := by simp only [a₁]; linarith
  obtain ⟨C, k, -, hk, h23⟩ := S.N.l23 a₁ (by linarith) h11
  have hb : ∀ᶠ n in 𝒰, ‖PsiI (B n) (j n) 0 (pt (B n) (z n).1)‖ ≤ (‖x₀‖ + 1) / k := by
    filter_upwards [hz, hlift, hGy.eventually (ball_mem_nhds y₀ hr), S.sec.rot a₁ ((1 - a) / 2)
        (by linarith) h11 (by linarith),
      S.ev, hGx.norm.eventually_le_const (show ‖x₀‖ < ‖x₀‖ + 1 by linarith)] with n g1 g2 g3 g4 g5
          g6
    rcases Nat.eq_zero_or_pos (z n).1 with h0 | h0
    · rw [h0, PsiI_pt, norm_zero]; positivity
    obtain ⟨t, ht, htG⟩ := g2 _ g3
    obtain ⟨Φ, ζ, hζ, -, -, -, e1, e2, -⟩ := g4 0 (z n).1 h0 g1.1.le
    have hta : t ∈ ball (0 : ℂ) a₁ := by rw [mem_ball_zero_iff]; linarith
    have h3 : ‖Φ t‖ ≤ a₁ := by
      have h4 := (le_add_of_nonneg_right (norm_nonneg _)).trans (e2 t hta)
      have h5 := norm_add_le (Φ t - ζ * t) (ζ * t)
      rw [sub_add_cancel, norm_mul, hζ, one_mul] at h5
      simp only [a₁]; linarith
    have h4 : (f (c n))^[(z n).1] (Psi (B n) (j n) 0 (GG (B n) (j n) (z n).2.2)) =
        T.χ (Y n) (pt (B n) (z n).1) (Φ t) := by
      rw [← htG, Qc, Psi_PsiI (B n) g5.2.2 (S.hj n), e1 t hta, zero_add]
    have hne : pt (B n) 0 ≠ pt (B n) (z n).1 := pt_ne (by omega) g1.1 (by omega)
    have h5 := (h23 (Y n) (pt (B n) (z n).1) g5.2.1 (g5.1 _) (Φ t) h3).2 _ (g5.1 0) hne
    rw [← h4] at h5
    have h6 : GG (B n) (j n) (z n).2.1 = PsiI (B n) (j n) 0 ((f (c n))^[(z n).1] (Psi (B n) (j n)
        0 (GG (B n) (j n) (z n).2.2))) :=
      g1.2.2.2.1.symm
    rw [h6, norm_PsiI0] at g6
    have hl := S.ell_pos n
    rw [div_le_iff₀ hl] at g6
    rw [norm_PsiI0, div_le_div_iff₀ hl hk]
    linarith
  obtain ⟨b, hb', -⟩ := exists_lim hb
  obtain ⟨g, hg⟩ := S.exists_sym (hz.mono fun n h => h.1.le) hb' (hKW hy₀) hGy (hKW hx₀)
    (hGx.congr' (hz.mono fun n h => h.2.2.2.1.symm))
  have h2 : g y₀ = x₀ := tendsto_nhds_unique (hg.tendsto (hKW hy₀) hGy) (hGx.congr' (hz.mono fun n
      h => h.2.2.2.1.symm))
  have h3 : b ∈ Over 𝒰 B j K := ⟨_, g, hg, y₀, hy₀, by rw [h2]; exact hx₀⟩
  obtain ⟨n, h4, h5⟩ := (hz.and (hb'.eventually (ball_mem_nhds b (show (0 : ℝ) < 1 / 3 by
      norm_num)))).exists
  have h6 := h4.2.2.2.2 b h3
  rw [← dist_eq_norm] at h6
  exact absurd (mem_ball.1 h5) (not_lt.2 h6)

open Classical in
/-- **Step 6**, multiplicity form: every point lies in at most `N` of the `p` images of `Ψ(K)`. -/
lemma multiplicity {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Om 𝒰 B j Y c₃) (hfin : (Over 𝒰 B j
    K).Finite) :
    ∀ᶠ n in 𝒰, ∀ w : ℂ, ((Finset.range (p n)).filter fun l => w ∈ (fun x => (f (c n))^[l]
        (Psi (B n) (j n) 0 x)) '' K).card ≤
      hfin.toFinset.card := by
  filter_upwards [S.overlap_mark hK hKΩ, S.ev] with n h1 h2 w
  set L := (Finset.range (p n)).filter fun l => w ∈ (fun x => (f (c n))^[l] (Psi (B n) (j n) 0 x))
      '' K
  rcases L.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty]; exact Nat.zero_le _
  have hL : ∀ l ∈ L, l < p n ∧ ∃ x ∈ K, (f (c n))^[l] (Psi (B n) (j n) 0 x) = w := fun l hl => by
    obtain ⟨h3, x, hx, h4⟩ := Finset.mem_filter.1 hl
    exact ⟨Finset.mem_range.1 h3, x, hx, h4⟩
  set l₀ := L.min' hne
  obtain ⟨hl₀, x₀, hx₀, hx₀w⟩ := hL l₀ (L.min'_mem hne)
  have h3 : ∀ l ∈ L, ∃ a ∈ Over 𝒰 B j K, ‖PsiI (B n) (j n) 0 (pt (B n) (l - l₀)) - a‖ < 1 / 3 :=
      fun l hl => by
    obtain ⟨hlp, x, hx, hxw⟩ := hL l hl
    have hle : l₀ ≤ l := L.min'_le l hl
    refine h1 (l - l₀) (by omega) x₀ hx₀ x hx ?_
    have h4 : (f (c n))^[l - l₀] ((f (c n))^[p n] (Psi (B n) (j n) 0 x)) = (f (c n))^[p n]
        (Psi (B n) (j n) 0 x₀) := by
      calc _ = (f (c n))^[p n - l₀] ((f (c n))^[l] (Psi (B n) (j n) 0 x)) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
        _ = (f (c n))^[p n - l₀] ((f (c n))^[l₀] (Psi (B n) (j n) 0 x₀)) := by rw [hxw, hx₀w]
        _ = _ := by rw [← Function.iterate_add_apply]; congr 1; omega
    rw [FF, Psi_GG (B n) h2.2.2 (S.hj n), h4]; rfl
  choose! a ha hla using h3
  refine Finset.card_le_card_of_injOn a (fun l hl => by simpa using ha l hl) fun l hl k hk hlk => ?_
  have hl := Finset.mem_coe.1 hl
  have hk := Finset.mem_coe.1 hk
  have e1 := hla l hl
  have e2 := hla k hk
  rw [← hlk, norm_sub_rev] at e2
  have e3 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 (pt (B n) (l - l₀))) (a l)
      (PsiI (B n) (j n) 0 (pt (B n) (k - l₀)))
  have e4 : pt (B n) (l - l₀) = pt (B n) (k - l₀) := by
    by_contra hne'
    have := (S.hcl n).marks (S.hj n) (pt_mem _ _) (pt_mem _ _) hne'
    linarith
  have e5 := pt_inj (B n) (by have := (hL l hl).1; omega) (by have := (hL k hk).1; omega) e4
  have := L.min'_le l hl
  have := L.min'_le k hk
  omega

/-- The density of the hyperbolic metric of `ℂ \ Ψ⁻¹(Y)`. -/
noncomputable def _root_.MLC.Ident.dens (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (Y : ℕ → Finset ℂ) (n : ℕ)
    (x : ℂ) : ℝ := ‖ell (B n) (j n)‖ * T.lam (Y n) (Psi (B n) (j n) 0 x)

/-- The iterates are almost isometric on compact subsets of `Ω`, by (A.6). -/
lemma near_isometry {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Om 𝒰 B j Y c₃) : ∀ᶠ n in 𝒰,
    ∀ l < p n, ∀ x ∈ K,
    1 / 2 * dens T B j Y n x ≤ ‖deriv (fun x => (f (c n))^[l] (Psi (B n) (j n) 0 x)) x‖ *
      T.lam (Y n) ((f (c n))^[l] (Psi (B n) (j n) 0 x)) := by
  obtain ⟨a, ha, ha1, hlift⟩ := LiftAt.compact hK fun x hx => S.Om_lift x (hKΩ hx)
  obtain ⟨C, _, hC, _, hbdd⟩ := S.bdd (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  -- `K` keeps away from `0`
  obtain ⟨d, hd, hd'⟩ : ∃ d > 0, ∀ x ∈ K, d ≤ ‖x‖ := by
    have h0 : (0 : ℂ) ∈ Kᶜ := fun h => Om_sub (hKΩ h) S.zero_mem
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0
    exact ⟨d, hd, fun x hx => by by_contra hcon; exact h (by simpa using hcon) hx⟩
  set δ := min (1 / 4) (d / (4 * C))
  have hC0 : 0 < C := by linarith
  have hδ : 0 < δ := by positivity
  obtain ⟨ε, hε, hslog⟩ := slog hδ ha1
  set a₁ := (1 + a) / 2 with ha₁
  have h01 : a < a₁ := by simp only [a₁]; linarith
  have h11 : a₁ < 1 := by simp only [a₁]; linarith
  filter_upwards [hlift, hbdd, S.sec.rot a₁ (min ε (1 / 4)) (by linarith) h11 (by positivity),
      S.ev, S.Qc_zero, S.Qc_diff]
    with n g1 g2 g3 g4 g5 g6 l hl x hx
  have hell := S.ell_pos n
  have hΨ : ∀ x, HasDerivAt (Psi (B n) (j n) 0) (ell (B n) (j n)) x := fun x => by
    have : HasDerivAt (Psi (B n) (j n) 0) (lm (B n) (j n) 0 * 1) x :=
      ((hasDerivAt_id' x).const_mul (lm (B n) (j n) 0)).const_add (pt (B n) 0)
    rwa [mul_one, lm_zero] at this
  have hd0 : 0 ≤ dens T B j Y n x := mul_nonneg (norm_nonneg _) (T.lam_nonneg _ _)
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp only [Function.iterate_zero, id_eq]
    have h1 : deriv (fun x => Psi (B n) (j n) 0 x) x = ell (B n) (j n) := (hΨ x).deriv
    rw [h1]
    change 1 / 2 * dens T B j Y n x ≤ dens T B j Y n x
    linarith
  obtain ⟨t, ht, htx⟩ := g1 x hx
  obtain ⟨Φ, ζ, hζ, hΦd, -, hΦm, e1, e2, -⟩ := g3 0 l hl0 hl.le
  have hta : t ∈ ball (0 : ℂ) a₁ := by rw [mem_ball_zero_iff]; linarith
  have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball h11.le hta
  have htδ : δ ≤ ‖t‖ := by
    by_contra hcon
    push Not at hcon
    have h1 : ‖t‖ < 1 / 2 := by
      have := min_le_left (1 / 4 : ℝ) (d / (4 * C))
      simp only [δ] at hcon
      linarith
    have h2 := dist_le_div_mul_dist_of_mapsTo_ball (f := Qc T B j Y n) (c := 0) (R₁ := 1 / 2)
        (R₂ := C) (z := t)
      (g6.mono (ball_subset_ball (by norm_num))) (fun s hs => by
        rw [g5, mem_closedBall_zero_iff]; exact (g2 s (mem_ball_zero_iff.1 hs).le).1)
            (by simpa using h1)
    rw [g5, dist_zero_right, dist_zero_right, htx] at h2
    have h3 := hd' x hx
    have h4 : ‖t‖ < d / (4 * C) := hcon.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    have h5 : C / (1 / 2) * ‖t‖ = ‖t‖ * (4 * C) / 2 := by ring
    linarith
  have ht0 : t ≠ 0 := norm_pos_iff.1 (hδ.trans_le htδ)
  have h1 := e2 t hta
  have h2 : |‖Φ t‖ - ‖t‖| ≤ ε := by
    have h3 := abs_norm_sub_norm_le (Φ t) (ζ * t)
    rw [norm_mul, hζ, one_mul] at h3
    have := min_le_left ε (1 / 4)
    linarith [norm_nonneg (deriv Φ t - ζ)]
  have h3 : 3 / 4 ≤ ‖deriv Φ t‖ := by
    have h4 := norm_sub_norm_le ζ (deriv Φ t)
    rw [hζ, norm_sub_rev] at h4
    have := min_le_right ε (1 / 4)
    linarith [norm_nonneg (Φ t - ζ * t)]
  obtain ⟨h4, h5, h6⟩ := hslog ‖t‖ ⟨htδ, ht⟩ _ h2
  have hΦ0 : Φ t ≠ 0 := norm_pos_iff.1 h4
  have i1 := T.isometry (Y n) (pt (B n) 0) g4.2.1 (g4.1 0) t ht1 ht0
  have i2 := T.isometry (Y n) (pt (B n) (0 + l)) g4.2.1 (g4.1 _) (Φ t) (by simpa using h5) hΦ0
  -- the chain rule
  have hχ0 : HasDerivAt (T.χ (Y n) (pt (B n) 0)) (deriv (T.χ (Y n) (pt (B n) 0)) t) t :=
    ((T.diff _ _ g4.2.1 (g4.1 0)).differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
  have hχl : HasDerivAt (T.χ (Y n) (pt (B n) (0 + l))) (deriv (T.χ (Y n) (pt (B n) (0 + l)))
      (Φ t)) (Φ t) :=
    ((T.diff _ _ g4.2.1 (g4.1 _)).differentiableAt (isOpen_ball.mem_nhds (by simpa using
        h5))).hasDerivAt
  have hΦ' : HasDerivAt Φ (deriv Φ t) t := (hΦd.differentiableAt (isOpen_ball.mem_nhds
      hta)).hasDerivAt
  have hΨx : Psi (B n) (j n) 0 x = T.χ (Y n) (pt (B n) 0) t := by rw [← htx, Qc, Psi_PsiI (B n)
      g4.2.2 (S.hj n)]
  have hfl : HasDerivAt (f (c n))^[l] (deriv (f (c n))^[l] (T.χ (Y n) (pt (B n) 0) t)) (T.χ (Y n)
      (pt (B n) 0) t) :=
    ((diff_iter l) _).hasDerivAt
  have hcomp := hfl.comp t hχ0
  have hcomp' : HasDerivAt ((f (c n))^[l] ∘ T.χ (Y n) (pt (B n) 0)) (deriv (T.χ (Y n) (pt (B n)
      (0 + l))) (Φ t) * deriv Φ t) t := by
    refine (hχl.comp t hΦ').congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hta] with s hs using e1 s hs
  have hch := congrArg norm (hcomp.unique hcomp')
  rw [norm_mul, norm_mul] at hch
  have hD : HasDerivAt (fun x => (f (c n))^[l] (Psi (B n) (j n) 0 x))
      (deriv (f (c n))^[l] (T.χ (Y n) (pt (B n) 0) t) * ell (B n) (j n)) x :=
    HasDerivAt.comp (h₂ := (f (c n))^[l]) x (by rw [hΨx]; exact hfl) (hΨ x)
  rw [hD.deriv, norm_mul, dens, hΨx, e1 t hta]
  set A := ‖deriv (T.χ (Y n) (pt (B n) 0)) t‖
  set A' := ‖deriv (T.χ (Y n) (pt (B n) (0 + l))) (Φ t)‖
  set F := ‖deriv (f (c n))^[l] (T.χ (Y n) (pt (B n) 0) t)‖
  set l0 := T.lam (Y n) (T.χ (Y n) (pt (B n) 0) t)
  set l1 := T.lam (Y n) (T.χ (Y n) (pt (B n) (0 + l)) (Φ t))
  have hA : 0 < A := norm_pos_iff.2 (T.deriv_ne _ _ g4.2.1 (g4.1 0) t ht1)
  have hs1 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have q1 : 0 < ‖t‖ * Real.log (1 / ‖t‖) := mul_pos hs1 (Real.log_pos
    (by rw [lt_div_iff₀ hs1]; linarith))
  have q2 : 0 < ‖Φ t‖ * Real.log (1 / ‖Φ t‖) := mul_pos h4 (Real.log_pos (by
      rw [lt_div_iff₀ h4]; linarith))
  have h7 : 1 / 2 * (l0 * A) ≤ F * l1 * A := by
    rw [i1, show F * l1 * A = l1 * (F * A) by ring, hch, ← mul_assoc, i2, mul_one_div,
        div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ q1 q2]
    nlinarith
  have h8 : 1 / 2 * l0 ≤ F * l1 := le_of_mul_le_mul_right (by linarith) hA
  calc 1 / 2 * (‖ell (B n) (j n)‖ * l0) = ‖ell (B n) (j n)‖ * (1 / 2 * l0) := by ring
    _ ≤ ‖ell (B n) (j n)‖ * (F * l1) := by gcongr
    _ = _ := by ring

open MeasureTheory ENNReal in
/-- **Step 7: area.** -/
theorem area_bound {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Om 𝒰 B j Y c₃) (hfin : (Over 𝒰 B j
    K).Finite) :
    ∀ᶠ n in 𝒰, ∫⁻ x in K, ENNReal.ofReal (dens T B j Y n x ^ 2) ≤ ENNReal.ofReal (16 * π *
        hfin.toFinset.card) := by
  classical
  set N := hfin.toFinset.card
  filter_upwards [S.multiplicity hK hKΩ hfin, S.near_isometry hK hKΩ, S.ev, S.sec.sub,
    inj_compact (fun n => differentiable_GG (B n)) hK fun x hx => W0_sub (S.Om_sub_W0 (hKΩ hx))]
        with n g1 g2 g3 g4 g5
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (T.lam (Y n) z ^ 2)
  set h : ℕ → ℂ → ℂ := fun l x => (f (c n))^[l] (Psi (B n) (j n) 0 x)
  have hhd : ∀ l, Differentiable ℂ (h l) := fun l => (diff_iter l).comp (differentiable_Psi (B n) 0)
  have hhi : ∀ l < p n, InjOn (h l) K := fun l hl x hx y hy hxy => FF_inj g3.2.2 (S.hj n)
      hl.le g5 hx hy (by
    simp only [FF]; exact congrArg _ hxy)
  have hKm := hK.measurableSet
  have him : ∀ l, MeasurableSet (h l '' K) := fun l => (hK.image (hhd l).continuous).measurableSet
  -- the total area
  have hYm : (volume : Measure ℂ) (Y n : Set ℂ) = 0 := (Y n).finite_toSet.measure_zero _
  have htot : ∫⁻ z, g z ≤ ENNReal.ofReal (4 * π * p n) := by
    have h1 : ∫⁻ z, g z = ∫⁻ z in (Y n : Set ℂ)ᶜ, g z := by
      rw [← lintegral_add_compl g (Y n).finite_toSet.measurableSet, setLIntegral_measure_zero _ _
          hYm, zero_add]
    rw [h1, T.area (Y n) g3.2.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ((Y n).card : ℝ) ≤ 2 * p n := by exact_mod_cast g4.2
    have := Real.pi_pos
    nlinarith
  have hsum : ∑ l ∈ Finset.range (p n), ∫⁻ z in h l '' K, g z ≤ N * ENNReal.ofReal (4 * π * p n)
      := by
    calc ∑ l ∈ Finset.range (p n), ∫⁻ z in h l '' K, g z
        = ∑ l ∈ Finset.range (p n), ∫⁻ z, (h l '' K).indicator g z :=
          Finset.sum_congr rfl fun l _ => (lintegral_indicator (him l) g).symm
      _ ≤ ∫⁻ z, ∑ l ∈ Finset.range (p n), (h l '' K).indicator g z := by
          have key : ∀ s : Finset ℕ, ∑ l ∈ s, ∫⁻ z, (h l '' K).indicator g z ≤ ∫⁻ z, ∑ l ∈ s,
              (h l '' K).indicator g z := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              simp only [Finset.sum_insert hi]
              exact (add_le_add_right ih _).trans (le_lintegral_add _ _)
          exact key _
      _ ≤ ∫⁻ z, N * g z := by
          refine lintegral_mono fun z => ?_
          have h1 : ∑ l ∈ Finset.range (p n), (h l '' K).indicator g z =
              ((Finset.range (p n)).filter fun l => z ∈ h l '' K).card * g z := by
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            exact Finset.sum_congr rfl fun l _ => by rw [Set.indicator_apply]
          rw [h1]
          gcongr
          exact g1 z
      _ = N * ∫⁻ z, g z := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)
      _ ≤ _ := by gcongr
  have hlow : ∀ l ∈ Finset.range (p n), ENNReal.ofReal (1 / 4) * ∫⁻ x in K, ENNReal.ofReal (dens T
      B j Y n x ^ 2) ≤
      ∫⁻ z in h l '' K, g z := fun l hl => by
    have hl := Finset.mem_range.1 hl
    rw [lintegral_image hKm (fun z _ => hhd l z) (hhi l hl), ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm fun x hx => ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := g2 l hl x hx
    have h2 : 0 ≤ 1 / 2 * dens T B j Y n x :=
      mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (T.lam_nonneg _ _))
    calc 1 / 4 * dens T B j Y n x ^ 2 = (1 / 2 * dens T B j Y n x) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h1 := (Finset.sum_le_sum hlow).trans hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hp0 : (0 : ℝ) < p n := by exact_mod_cast (show 0 < p n by have := S.hp n; omega)
  -- divide by `p/4`
  have h2 : ENNReal.ofReal (p n / 4) * ∫⁻ x in K, ENNReal.ofReal (dens T B j Y n x ^ 2) ≤
      ENNReal.ofReal (p n / 4) * ENNReal.ofReal (16 * π * N) := by
    calc _ = (p n : ℝ≥0∞) * (ENNReal.ofReal (1 / 4) * ∫⁻ x in K, ENNReal.ofReal (dens T B j Y n x
        ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp0.le]; congr 2; ring
      _ ≤ _ := h1
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
              (by positivity)]
          congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hp0) ENNReal.ofReal_ne_top).1 h2

end Setting

end seq

/-! ## 18. The second case, Step 8: rays that leave `Ω` are long -/

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

/-- What is needed of one member of the sequence for lifting paths. -/
structure _root_.MLC.Ident.LiftOK (T : CuspTheory) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ)
    (Y : ℕ → Finset ℂ) (n : ℕ) : Prop where
  zero : Qc T B j Y n 0 = 0
  mem : pt (B n) 0 ∈ Y n
  diff : DifferentiableOn ℂ (Qc T B j Y n) (ball 0 1)
  dens : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → dens T B j Y n (Qc T B j Y n t) * ‖deriv (Qc T B j Y n)
      t‖ = 1 / (‖t‖ * Real.log (1 / ‖t‖))
  lift : ∀ (x : ℂ) (r : ℝ), (∀ y ∈ Y n, r ≤ ‖PsiI (B n) (j n) 0 y - x‖) → ∀ t ∈ ball (0 : ℂ) 1,
      t ≠ 0 →
    Qc T B j Y n t ∈ ball x r → ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ (ball x r) ∧ MapsTo σ (ball x r)
        (ball 0 1) ∧
      σ (Qc T B j Y n t) = t ∧ ∀ y ∈ ball x r, Qc T B j Y n (σ y) = y

lemma liftOK : ∀ᶠ n in 𝒰, LiftOK T B j Y n := by
  filter_upwards [S.Qc_zero, S.ev, S.Qc_diff, S.lift] with n h1 h2 h3 h4
  refine ⟨h1, h2.1 0, h3, fun t ht ht0 => ?_, h4⟩
  have h5 : HasDerivAt (Qc T B j Y n) (deriv (T.χ (Y n) (pt (B n) 0)) t / lm (B n) (j n) 0) t :=
    ((((T.diff _ _ h2.2.1 (h2.1 0)).differentiableAt (isOpen_ball.mem_nhds
        ht)).hasDerivAt).sub_const _).div_const _
  have hl := S.ell_pos n
  rw [h5.deriv, dens, Qc, Psi_PsiI (B n) h2.2.2 (S.hj n), norm_div, lm_zero, ← T.isometry _ _
      h2.2.1 (h2.1 0) t ht ht0]
  field_simp

end Setting

/-- One step of the lifting of a path: over a disk that avoids `Ψ⁻¹(Y)`. -/
lemma lift_step {n : ℕ} (h : LiftOK T B j Y n) {γ γ' : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hγ : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s) (hfree : ∀ y ∈ Y n, κ ≤ ‖PsiI (B n) (j n)
      0 y - γ a‖)
    (hκ : ∀ s ∈ Icc a b, γ s ∈ ball (γ a) κ)
    (hint : MeasureTheory.IntegrableOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc a b)) {t : ℂ}
      (ht : t ∈ ball (0 : ℂ) 1)
    (ht0 : t ≠ 0) (hta : Qc T B j Y n t = γ a) : ∃ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 ∧ Qc T B j Y n t' =
      γ b ∧
      Real.log (1 / ‖t‖) * Real.exp (-∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖) ≤ Real.log (1 /
        ‖t'‖) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  obtain ⟨σ, h1, h2, h3, h4⟩ := h.lift (γ a) κ hfree t ht ht0 (by rw [hta]; exact hκ a ha)
  rw [hta] at h3
  set w : ℝ → ℂ := fun s => σ (γ s)
  have hw1 : ∀ s ∈ Icc a b, w s ∈ ball (0 : ℂ) 1 := fun s hs => h2 (hκ s hs)
  have hQw : ∀ s ∈ Icc a b, Qc T B j Y n (w s) = γ s := fun s hs => h4 _ (hκ s hs)
  have hw0 : ∀ s ∈ Icc a b, w s ≠ 0 := fun s hs h0 => by
    have h5 := hQw s hs
    rw [h0, h.zero] at h5
    have h6 := hfree _ h.mem
    have h7 := hκ s hs
    rw [PsiI_pt] at h6
    rw [← h5, mem_ball_iff_norm] at h7
    exact absurd h7 (not_lt.2 h6)
  have hwd : ∀ s ∈ Icc a b, HasDerivAt w (deriv σ (γ s) * γ' s) s := fun s hs =>
    HasDerivAt.comp_of_eq (h₂ := σ) s (h1.differentiableAt (isOpen_ball.mem_nhds (hκ s
      hs))).hasDerivAt (hγ s hs) rfl
  have hspeed : ∀ s ∈ Icc a b, ‖deriv σ (γ s) * γ' s‖ / (‖w s‖ * Real.log (1 / ‖w s‖)) =
    dens T B j Y n (γ s) * ‖γ' s‖ :=
    fun s hs => by
      have h5 : HasDerivAt (fun y => Qc T B j Y n (σ y)) (deriv (Qc T B j Y n) (w s)
        * deriv σ (γ s)) (γ s) :=
        HasDerivAt.comp (h₂ := Qc T B j Y n) (γ s) (h.diff.differentiableAt (isOpen_ball.mem_nhds
          (hw1 s hs))).hasDerivAt
          (h1.differentiableAt (isOpen_ball.mem_nhds (hκ s hs))).hasDerivAt
      have h6 : HasDerivAt (fun y => Qc T B j Y n (σ y)) 1 (γ s) :=
        (hasDerivAt_id' (γ s)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds (hκ s hs)] with y hy using h4 y hy)
      have h7 := congrArg norm (h5.unique h6)
      rw [norm_mul, norm_one] at h7
      have h8 := h.dens (w s) (hw1 s hs) (hw0 s hs)
      rw [hQw s hs] at h8
      rw [div_eq_mul_one_div, ← h8, norm_mul]
      calc _ = (‖deriv (Qc T B j Y n) (w s)‖ * ‖deriv σ (γ s)‖) * (dens T B j Y n (γ s) * ‖γ' s‖)
        := by ring
        _ = _ := by rw [h7, one_mul]
  -- the function `log log (1/|w|)`
  set N : ℝ → ℝ := fun s => ‖w s‖ ^ 2
  have hN0 : ∀ s ∈ Icc a b, 0 < N s := fun s hs => by have := norm_pos_iff.2 (hw0 s hs); positivity
  have hN1 : ∀ s ∈ Icc a b, N s < 1 := fun s hs => by
    have h5 := mem_ball_zero_iff.1 (hw1 s hs)
    have := norm_nonneg (w s)
    simp only [N]; nlinarith
  have hlogN : ∀ s ∈ Icc a b, Real.log (N s) < 0 := fun s hs => Real.log_neg (hN0 s hs) (hN1 s hs)
  have hlN : ∀ s, Real.log (N s) = -(2 * Real.log (1 / ‖w s‖)) := fun s => by
    simp only [N, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have hNd : ∀ s ∈ Icc a b, HasDerivAt N (2 * inner ℝ (w s) (deriv σ (γ s) * γ' s)) s :=
    fun s hs => (hwd s hs).norm_sq
  have hUd : ∀ s ∈ Icc a b, HasDerivAt (fun s => -Real.log (-Real.log (N s)))
      (-(2 * inner ℝ (w s) (deriv σ (γ s) * γ' s) / N s / Real.log (N s))) s := fun s hs => by
    have h5 := (((hNd s hs).log (hN0 s hs).ne').fun_neg.log (neg_pos.2 (hlogN s hs)).ne').fun_neg
    convert h5 using 1
    rw [neg_div_neg_eq]
  have h5 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun s hs => (hUd s hs).continuousAt.continuousWithinAt) (fun s hs => (hUd s
      (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    hint (fun s hs => by
      have hs := Ioo_subset_Icc_self hs
      rw [← hspeed s hs]
      have h6 := abs_real_inner_le_norm (w s) (deriv σ (γ s) * γ' s)
      have h7 := norm_pos_iff.2 (hw0 s hs)
      have h8 : 0 < Real.log (1 / ‖w s‖) := by have := hlogN s hs; rw [hlN] at this; linarith
      rw [hlN]
      set I₀ := inner ℝ (w s) (deriv σ (γ s) * γ' s)
      set d := ‖deriv σ (γ s) * γ' s‖
      have h9 : -(2 * I₀ / N s / -(2 * Real.log (1 / ‖w s‖))) = I₀ / (‖w s‖ ^ 2 * Real.log (1 / ‖w
        s‖)) := by
        simp only [N]; field_simp
      rw [h9, div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : I₀ ≤ ‖w s‖ * d := (le_abs_self _).trans h6
      calc I₀ * (‖w s‖ * Real.log (1 / ‖w s‖)) ≤ ‖w s‖ * d * (‖w s‖ * Real.log (1 / ‖w s‖))
        := by gcongr
        _ = _ := by ring)
  have hwa : w a = t := h3
  refine ⟨w b, hw1 b hb, hw0 b hb, hQw b hb, ?_⟩
  have e1 : 0 < -Real.log (N a) := neg_pos.2 (hlogN a ha)
  have e2 : 0 < -Real.log (N b) := neg_pos.2 (hlogN b hb)
  have h6 : Real.log (-Real.log (N a)) + -(∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖)
    ≤ Real.log (-Real.log (N b)) := by
    linarith
  have h7 := Real.exp_le_exp.2 h6
  rw [Real.exp_add, Real.exp_log e1, Real.exp_log e2, hlN, hlN, hwa] at h7
  linarith

/-- **Lifting of a path, with control of the end point** (Step 3 of the paper, "Lifting").
-/
theorem ray_lift {n : ℕ} (h : LiftOK T B j Y n) {γ γ' : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hκ : 0 < κ) (hγ : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s)
    (hfree : ∀ s ∈ Icc a b, ∀ y ∈ Y n, κ ≤ ‖PsiI (B n) (j n) 0 y - γ s‖)
    (hcont : ContinuousOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc a b)) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) (hta : Qc T B j Y n t = γ a) :
    ∃ t' ∈ ball (0 : ℂ) 1,
      t' ≠ 0 ∧
        Qc T B j Y n t' = γ b ∧
          Real.log (1 / ‖t‖) * Real.exp (-∫ s in a..b, dens T B j Y n (γ s) * ‖γ' s‖) ≤
            Real.log (1 / ‖t'‖) :=
  by
  have huc :=
    isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) (f := γ) fun s hs =>
      (hγ s hs).continuousAt.continuousWithinAt
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, huc⟩ := huc κ hκ
  suffices H :
    ∀ k : ℕ,
      ∀ s ∈ Icc a b,
        s ≤ a + k * (η / 2) →
          ∃ t' ∈ ball (0 : ℂ) 1,
            t' ≠ 0 ∧
              Qc T B j Y n t' = γ s ∧
                Real.log (1 / ‖t‖) *
                    Real.exp (-∫ s in a..s, dens T B j Y n (γ s) * ‖γ' s‖) ≤
                  Real.log (1 / ‖t'‖)
    by
    obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / (η / 2))
    exact H k b (right_mem_Icc.2 hab) (by rw [div_le_iff₀ (by positivity)] at hk; linarith)
  intro k
  induction k with
  | zero =>
    intro s hs hsa
    have : s = a := le_antisymm (by simpa using hsa) hs.1
    rw [this]
    exact ⟨t, ht, ht0, hta, by simp⟩
  | succ k ih =>
    intro s hs hsk
    set s' := max a (s - η / 2)
    have h1 : s' ≤ s := max_le hs.1 (by linarith)
    have hs' : s' ∈ Icc a b := ⟨le_max_left _ _, h1.trans hs.2⟩
    obtain ⟨t₁, g1, g2, g3, g4⟩ :=
      ih s' hs'
        (max_le (le_add_of_nonneg_right (by positivity)) (by push_cast at hsk; linarith))
    have hsub : Icc s' s ⊆ Icc a b := Icc_subset_Icc hs'.1 hs.2
    have hic : ContinuousOn (fun s => dens T B j Y n (γ s) * ‖γ' s‖) (Icc s' s) :=
      hcont.mono hsub
    obtain ⟨t₂, e1, e2, e3, e4⟩ :=
      lift_step h h1 (fun v hv => hγ v (hsub hv)) (hfree s' hs')
        (fun v hv => by
          refine huc v (hsub hv) s' hs' ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
          have := le_max_right a (s - η / 2)
          have := hv.2
          simp only [s'] at *; linarith)
        (hic.integrableOn_compact isCompact_Icc) g1 g2 g3
    refine ⟨t₂, e1, e2, e3, le_trans ?_ e4⟩
    have i1 :
      IntervalIntegrable (fun s => dens T B j Y n (γ s) * ‖γ' s‖) MeasureTheory.volume a
        s' :=
      (hcont.mono
          (by rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc le_rfl hs'.2)).intervalIntegrable
    have i2 :
      IntervalIntegrable (fun s => dens T B j Y n (γ s) * ‖γ' s‖) MeasureTheory.volume s'
        s :=
      (by rw [uIcc_of_le h1]; exact hic : ContinuousOn _ (uIcc s' s)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, neg_add, Real.exp_add, ←
      mul_assoc]
    gcongr

/-- Eventually the sets `Ψ⁻¹(Y)` have points near all points of `Y_∞` in a given disk. -/
lemma Yinf_approx (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in 𝒰, ∀ x ∈ Yinf 𝒰 B j Y, ‖x‖ ≤ R →
    ∃ y ∈ Y n, ‖PsiI (B n) (j n) 0 y - x‖ < ε := by
  have hK : IsCompact (Yinf 𝒰 B j Y ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left
      isClosed_Yinf
  obtain ⟨t, ht, htK⟩ := hK.elim_nhds_subcover (fun x => ball x (ε / 2)) fun x _ => ball_mem_nhds
      _ (half_pos hε)
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => (ht x hx).1 (ε / 2)
      (half_pos hε)] with n hn x hx hxR
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htK ⟨hx, by simpa using hxR⟩)
  obtain ⟨y, hy, hyz⟩ := hn z hz
  refine ⟨y, hy, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 y) z x
  rw [mem_ball, dist_comm, dist_eq_norm] at hxz
  linarith

end seq

/-! ## 19. The second case: conclusion -/

/-- The closed rectangle `[u₀, u₂] × [θ₁, θ₂]`. -/
def rect (u₀ u₂ θ₁ θ₂ : ℝ) : Set ℂ := {ζ | ζ.re ∈ Icc u₀ u₂ ∧ ζ.im ∈ Icc θ₁ θ₂}

lemma isCompact_rect (u₀ u₂ θ₁ θ₂ : ℝ) : IsCompact (rect u₀ u₂ θ₁ θ₂) := by
  have : rect u₀ u₂ θ₁ θ₂ = Icc u₀ u₂ ×ℂ Icc θ₁ θ₂ := rfl
  rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc

open MeasureTheory ENNReal in
/-- **Length and area**: if all horizontal segments have a part in `A` of length at least `D` for
the density `h`, the
integral of `h²` over `A` is large. -/
lemma length_area {A : Set ℂ} (hA : IsCompact A) {h : ℂ → ℝ} (hh : ContinuousOn h A) (_h0 : ∀ ζ,
    0 ≤ h ζ)
    {u₀ θ₁ θ₂ D : ℝ} (hu₀ : u₀ < 0) (_h12 : θ₁ ≤ θ₂) (hD : 0 ≤ D)
    (hl : ∀ θ ∈ Icc θ₁ θ₂, ∃ u₁, u₀ ≤ u₁ ∧ u₁ < 0 ∧ (∀ u ∈ Icc u₀ u₁, (u : ℂ) + θ * I ∈ A) ∧
      D ≤ ∫ u in u₀..u₁, h ((u : ℂ) + θ * I)) :
    ENNReal.ofReal (D ^ 2 / -u₀ * (θ₂ - θ₁)) ≤ ∫⁻ ζ in A, ENNReal.ofReal (h ζ ^ 2) := by
  classical
  have hAm := hA.measurableSet
  set F : ℂ → ℝ≥0∞ := A.indicator fun ζ => ENNReal.ofReal (h ζ ^ 2)
  have hFm : Measurable F := by
    have h1 : Measurable (A.piecewise h 0) := hh.measurable_piecewise continuousOn_const hAm
    have h2 : F = fun ζ => ENNReal.ofReal ((A.piecewise h 0) ζ ^ 2) := by
      funext ζ
      by_cases hζ : ζ ∈ A
      · simp [F, hζ]
      · simp [F, hζ]
    rw [h2]; exact (h1.pow_const 2).ennreal_ofReal
  rw [← lintegral_indicator hAm]
  change _ ≤ ∫⁻ ζ, F ζ
  have hmp := (Complex.volume_preserving_equiv_real_prod).symm
  rw [← hmp.lintegral_comp hFm]
  have hFm' : Measurable fun x : ℝ × ℝ => F (Complex.measurableEquivRealProd.symm x) :=
      hFm.comp hmp.measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hFm']
  have hpos : 0 < -u₀ := by linarith
  have key : ∀ θ ∈ Icc θ₁ θ₂, ENNReal.ofReal (D ^ 2 / -u₀) ≤ ∫⁻ u : ℝ, F
      (Complex.measurableEquivRealProd.symm (u, θ)) :=
    fun θ hθ => by
      obtain ⟨u₁, h1, h2, h3, h4⟩ := hl θ hθ
      have he : ∀ u : ℝ, Complex.measurableEquivRealProd.symm (u, θ) = (u : ℂ) + θ * I :=
          fun u => by
        apply Complex.ext <;> simp
      simp only [he]
      set q : ℝ → ℝ := fun u => h ((u : ℂ) + θ * I)
      have hq : ContinuousOn q (Icc u₀ u₁) := hh.comp (by fun_prop) h3
      have hqi : IntervalIntegrable q volume u₀ u₁ := (by rw [uIcc_of_le h1]; exact hq :
          ContinuousOn q (uIcc u₀ u₁)).intervalIntegrable
      have hq2 : IntervalIntegrable (fun u => q u ^ 2) volume u₀ u₁ :=
        (by rw [uIcc_of_le h1]; exact hq.pow 2 : ContinuousOn (fun u => q u ^ 2) (uIcc u₀
            u₁)).intervalIntegrable
      set m := D / -u₀
      have hm : 0 ≤ m := by positivity
      have h5 : ∫ u in u₀..u₁, (2 * m * q u - m ^ 2) ≤ ∫ u in u₀..u₁, q u ^ 2 :=
        intervalIntegral.integral_mono_on h1 ((hqi.const_mul _).sub intervalIntegrable_const)
            hq2 fun u _ => by
          nlinarith [sq_nonneg (q u - m)]
      rw [intervalIntegral.integral_sub (hqi.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at h5
      have h6 : D ^ 2 / -u₀ ≤ ∫ u in u₀..u₁, q u ^ 2 := by
        refine le_trans ?_ h5
        have e1 : D ^ 2 / -u₀ = 2 * m * D - -u₀ * m ^ 2 := by simp only [m]; field_simp; ring
        rw [e1]
        have e2 : 2 * m * D ≤ 2 * m * ∫ u in u₀..u₁, q u := by gcongr
        have e3 : (u₁ - u₀) * m ^ 2 ≤ -u₀ * m ^ 2 := by gcongr; linarith
        linarith
      refine (ENNReal.ofReal_le_ofReal h6).trans ?_
      rw [intervalIntegral.integral_of_le h1, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hq2)
        (Eventually.of_forall fun u => sq_nonneg _), ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun u => ?_
      by_cases hu : u ∈ Ioc u₀ u₁
      · rw [indicator_of_mem hu]
        simp only [F]
        rw [indicator_of_mem (h3 u (Ioc_subset_Icc_self hu))]
      · rw [indicator_of_notMem hu]; exact zero_le
  calc ENNReal.ofReal (D ^ 2 / -u₀ * (θ₂ - θ₁)) = ∫⁻ _ in Icc θ₁ θ₂, ENNReal.ofReal (D ^ 2 / -u₀)
      := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ θ in Icc θ₁ θ₂, ∫⁻ u : ℝ, F (Complex.measurableEquivRealProd.symm (u, θ)) :=
        setLIntegral_mono' measurableSet_Icc key
    _ ≤ _ := setLIntegral_le_lintegral _ _

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- `Ω` is closed in `ℂ \ Y_∞`. -/
lemma Om_closed {x : ℂ} (hx : x ∈ closure (Om 𝒰 B j Y c₃)) (hxY : x ∉ Yinf 𝒰 B j Y)
    : x ∈ Om 𝒰 B j Y c₃ := by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (isClosed_Yinf.isOpen_compl.connectedComponentIn
      (x := x))
    (mem_connectedComponentIn hxY)
  have h1 : Om 𝒰 B j Y c₃ = connectedComponentIn (Yinf 𝒰 B j Y)ᶜ x :=
    (connectedComponentIn_eq hy2).trans (connectedComponentIn_eq hy1).symm
  rw [h1]; exact mem_connectedComponentIn hxY

/-- The part of `Ω` in a disk and away from `Y_∞`. -/
def Kc (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (Y : ℕ → Finset ℂ)
    (c₃ R κ : ℝ) : Set ℂ :=
  {x | x ∈ Om 𝒰 B j Y c₃ ∧ ‖x‖ ≤ R ∧ κ ≤ infDist x (Yinf 𝒰 B j Y)}

lemma isCompact_Kc {R κ : ℝ} (hκ : 0 < κ) : IsCompact (Kc 𝒰 B j Y c₃ R κ) := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ fun x hx => by
    obtain ⟨-, h, -⟩ := hx; simpa using h
  refine isClosed_of_closure_subset fun x hx => ?_
  have h1 : x ∈ {x : ℂ | ‖x‖ ≤ R ∧ κ ≤ infDist x (Yinf 𝒰 B j Y)} := by
    refine closure_minimal (t := {x : ℂ | ‖x‖ ≤ R ∧ κ ≤ infDist x (Yinf 𝒰 B j Y)})
        (fun x hx => by obtain ⟨-, h⟩ := hx; exact h) ?_ hx
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const
        (continuous_infDist_pt _))
  refine ⟨Om_closed (closure_mono (fun x hx => by obtain ⟨h, -⟩ := hx; exact h) hx) fun h => ?_,
      h1.1, h1.2⟩
  have := h1.2
  rw [infDist_zero_of_mem h] at this; linarith

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S

lemma sym_unique {m k : ℕ → ℕ} {a : ℂ} {g h : ℂ → ℂ} (hg : IsSym 𝒰 B j m a g) (hh : IsSym 𝒰 B j k
    a h) :
    ∀ x ∈ W0 𝒰 B j, g x = h x := fun x hx => by
  have h1 : ∀ᶠ n in 𝒰, pt (B n) (m n) = pt (B n) (k n) := by
    filter_upwards [hg.lim.eventually (ball_mem_nhds a (show (0 : ℝ) < 1 / 2 by norm_num)),
      hh.lim.eventually (ball_mem_nhds a (show (0 : ℝ) < 1 / 2 by norm_num))] with n h1 h2
    by_contra hne
    have h3 := (S.hcl n).marks (S.hj n) (pt_mem _ _) (pt_mem _ _) hne
    rw [← dist_eq_norm] at h3
    linarith [dist_triangle_right (PsiI (B n) (j n) 0 (pt (B n) (m n))) (PsiI (B n) (j n)
        0 (pt (B n) (k n))) a]
  have t1 := hg.tendsto hx tendsto_const_nhds
  have t2 := hh.tendsto hx tendsto_const_nhds
  have t0 := idAt_tendsto (W0_sub hx) tendsto_const_nhds
  have h2 : ∀ᶠ n in 𝒰, m n = k n ∨ (m n = 0 ∧ k n = p n) ∨ (m n = p n ∧ k n = 0) := by
    filter_upwards [h1, hg.le, hh.le] with n g1 g2 g3
    rw [pt_eq_iff] at g1
    rcases g2.lt_or_eq with g4 | g4 <;> rcases g3.lt_or_eq with g5 | g5
    · rw [Nat.mod_eq_of_lt g4, Nat.mod_eq_of_lt g5] at g1; exact Or.inl g1
    · rw [Nat.mod_eq_of_lt g4, g5, Nat.mod_self] at g1; exact Or.inr (Or.inl ⟨g1, g5⟩)
    · rw [g4, Nat.mod_self, Nat.mod_eq_of_lt g5] at g1; exact Or.inr (Or.inr ⟨g4, g1.symm⟩)
    · exact Or.inl (g4.trans g5.symm)
  have hF0 : ∀ᶠ n in 𝒰, ∀ x, FF (B n) (j n) 0 x = x := S.ev.mono fun n h x => PsiI_Psi (B n)
      h.2.2 (S.hj n) 0 x
  rcases Ultrafilter.eventually_or.1 h2 with h3 | h3
  · exact tendsto_nhds_unique t1 (t2.congr' (h3.mono fun n h => by simp only [h]))
  rcases Ultrafilter.eventually_or.1 h3 with h4 | h4
  · have e1 : g x = x := tendsto_nhds_unique t1 (tendsto_const_nhds.congr' (by
      filter_upwards [h4, hF0] with n h5 h6; rw [h5.1, h6]))
    have e2 : h x = x := tendsto_nhds_unique t2 (t0.congr' (by
      filter_upwards [h4] with n h5; rw [h5.2]; rfl))
    rw [e1, e2]
  · have e1 : g x = x := tendsto_nhds_unique t1 (t0.congr' (by
    filter_upwards [h4] with n h5; rw [h5.1]; rfl))
    have e2 : h x = x := tendsto_nhds_unique t2 (tendsto_const_nhds.congr' (by
        filter_upwards [h4, hF0] with n h5 h6; rw [h5.2, h6]))
    rw [e1, e2]

/-- In the Riemann map of `W` there is a sector that meets its images under only finitely many
symmetries. -/
lemma exists_sector {ψ χ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hψm : MapsTo ψ (ball 0
    1) (W0 𝒰 B j))
    (hχ : DifferentiableOn ℂ χ (W0 𝒰 B j)) (hχm : MapsTo χ (W0 𝒰 B j) (ball 0 1))
        (h1 : ∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z)
    (h2 : ∀ x ∈ W0 𝒰 B j, ψ (χ x) = x) (h0 : ψ 0 = 0) : ∃ (θ₁ θ₂ : ℝ) (N : ℕ), θ₁ < θ₂ ∧ θ₂ < θ₁ +
        1 ∧
    ∀ K ⊆ ψ '' (ball 0 1 ∩ sector θ₁ θ₂), ∃ hfin : (Over 𝒰 B j K).Finite, hfin.toFinset.card ≤ N
        := by
  classical
  let ι := {a : ℂ // ∃ m g, IsSym 𝒰 B j m a g}
  choose m g hg using fun i : ι => i.property
  choose k b h hh hl hr using fun i : ι => S.sym_inv (hg i)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have haut : ∀ i : ι, Aut (fun z => χ (g i (ψ z))) (fun z => χ (h i (ψ z))) := fun i =>
    ⟨hχ.comp ((hg i).diff.comp hψ hψm) ((hg i).maps.comp hψm), fun z hz => hχm ((hg i).maps (hψm
        hz)),
      hχ.comp ((hh i).diff.comp hψ hψm) ((hh i).maps.comp hψm), fun z hz => hχm ((hh i).maps (hψm
          hz)),
      fun z hz => by rw [h2 _ ((hg i).maps (hψm hz)), hl i _ (hψm hz), h1 z hz],
      fun z hz => by rw [h2 _ ((hh i).maps (hψm hz)), hr i _ (hψm hz), h1 z hz]⟩
  obtain ⟨θ₁, θ₂, h12, h12', hfin⟩ := finite_overlap haut (fun i i' z hz => by
      rw [h2 _ ((hg i').maps (hψm hz)), h2 _ ((hg i).maps (hψm hz)), S.sym_comm (hg i) (hg i')
          _ (hψm hz)]) fun r hr => by
    have hK : IsCompact (ψ '' closedBall 0 r) := (isCompact_closedBall _ _).image_of_continuousOn
      (hψ.continuousOn.mono (closedBall_subset_ball hr))
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine Set.Finite.of_finite_image (f := Subtype.val) (finite_of_sep (R := R) ?_ ?_)
        Subtype.val_injective.injOn
    · rintro _ ⟨i, -, rfl⟩ _ ⟨i', -, rfl⟩ hne
      exact S.sym_sep (hg i) (hg i') hne
    · rintro _ ⟨i, hi, rfl⟩
      have hi : ‖χ (g i (ψ 0))‖ ≤ r := hi
      rw [h0, (hg i).zero] at hi
      refine hR _ ⟨χ i.val, by simpa using hi, h2 _ ((hg i).mem S.zero_mem_W0)⟩
  refine ⟨θ₁, θ₂, (hfin.image Subtype.val).toFinset.card, h12, h12', fun K hK => ?_⟩
  have hsub : Over 𝒰 B j K ⊆ Subtype.val '' {i : ι | ∃ z ∈ ball (0 : ℂ) 1 ∩ sector θ₁ θ₂,
      χ (g i (ψ z)) ∈ sector θ₁ θ₂} := by
    rintro a ⟨m', g', hg', y, hy, hy'⟩
    refine ⟨⟨a, m', g', hg'⟩, ?_, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hK hy
    refine ⟨z, hz, ?_⟩
    rw [S.sym_unique (hg ⟨a, m', g', hg'⟩) hg' _ (hψm hz.1)]
    obtain ⟨z', hz', hz''⟩ := hK hy'
    rw [← hz'', h1 z' hz'.1]; exact hz'.2
  exact ⟨(hfin.image Subtype.val).subset hsub, Finset.card_le_card
      (Set.Finite.toFinset_subset_toFinset.2 hsub)⟩

end Setting

end seq

section seq
variable {T : CuspTheory} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)}
  {j : ℕ → ℕ} {Y : ℕ → Finset ℂ} {c₃ : ℝ}

/-- A path in `Ω` that starts in `K` and ends outside the interior of `K` is long, if `K` contains
what the charts
reach within the length `D`. One member of the sequence, one path. -/
lemma long_exit {n : ℕ} (hOK : LiftOK T B j Y n) {K U : Set ℂ} (hKc : IsClosed K)
    (hU : IsOpen U) (hUK : U ⊆ K)
    {γ γ' : ℝ → ℂ} {a b κ D : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hγ : ∀ s ∈ Icc a b,
        HasDerivAt γ (γ' s) s)
    (hγ' : ContinuousOn γ' (Icc a b)) (hfree : ∀ x ∈ K, ∀ y ∈ Y n, κ ≤ ‖PsiI (B n) (j n) 0 y - x‖)
    (hdc : ContinuousOn (dens T B j Y n) K) (ha : γ a ∈ K) (hb : γ b ∉ U) {t : ℂ}
        (ht : t ∈ ball (0 : ℂ) 1)
    (ht0 : t ≠ 0) (hta : Qc T B j Y n t = γ a)
    (hreach : ∀ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 → Real.log (1 / ‖t‖) * Real.exp (-D)
        ≤ Real.log (1 / ‖t'‖) →
      Qc T B j Y n t' ∈ K → Qc T B j Y n t' ∈ γ '' Icc a b → Qc T B j Y n t' ∈ U) :
    ∃ u₁ ∈ Icc a b, (∀ u ∈ Icc a u₁, γ u ∈ K) ∧ D ≤ ∫ u in a..u₁, dens T B j Y n (γ u)
        * ‖γ' u‖ := by
  have hγc : ContinuousOn γ (Icc a b) := fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  set A := Icc a b ∩ γ ⁻¹' Uᶜ
  have hAc : IsClosed A := hγc.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hAne : A.Nonempty := ⟨b, right_mem_Icc.2 hab, hb⟩
  have hAb : BddBelow A := ⟨a, fun x hx => hx.1.1⟩
  have hm := hAc.csInf_mem hAne hAb
  set u₁ := sInf A
  have hlt : ∀ u ∈ Ico a u₁, γ u ∈ U := fun u hu => by
    by_contra h
    exact absurd (csInf_le hAb ⟨⟨hu.1, hu.2.le.trans hm.1.2⟩, h⟩) (not_le.2 hu.2)
  have hu₁K : γ u₁ ∈ K := by
    rcases hm.1.1.eq_or_lt with h | h
    · rw [← h]; exact ha
    · have h1 : u₁ ∈ closure (Ico a u₁) := by rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
      have h2 : MapsTo γ (Ico a u₁) K := fun u hu => hUK (hlt u hu)
      have h3 := (hγc u₁ hm.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hm.1.2))
          |>.mem_closure h1 h2
      rwa [hKc.closure_eq] at h3
  have hK : ∀ u ∈ Icc a u₁, γ u ∈ K := fun u hu => by
    rcases hu.2.lt_or_eq with h | h
    · exact hUK (hlt u ⟨hu.1, h⟩)
    · rw [h]; exact hu₁K
  refine ⟨u₁, hm.1, hK, ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : Icc a u₁ ⊆ Icc a b := Icc_subset_Icc_right hm.1.2
  obtain ⟨t', h1, h2, h3, h4⟩ := ray_lift hOK hm.1.1 hκ (fun s hs => hγ s (hsub hs))
      (fun s hs => hfree _ (hK s hs))
    ((hdc.comp (hγc.mono hsub) hK).mul (hγ'.mono hsub).norm) ht ht0 hta
  have h5 : 0 ≤ Real.log (1 / ‖t‖) := Real.log_nonneg (by
    rw [le_div_iff₀ (norm_pos_iff.2 ht0), one_mul]; exact (mem_ball_zero_iff.1 ht).le)
  have h6 := hreach t' h1 h2 (le_trans (by gcongr) h4) (by rw [h3]; exact hu₁K)
      (by rw [h3]; exact mem_image_of_mem γ hm.1)
  rw [h3] at h6
  exact hm.2 h6

private lemma starting_circle {ψ : ℂ → ℂ} {c₃ : ℝ} (h3 : ContinuousAt ψ 0)
    (h0 : ψ 0 = 0) (hc₃ : 0 < c₃) :
    ∃ ρ > 0, ρ < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ‖ψ z‖ < c₃ := by
  have h4 := h3.eventually (ball_mem_nhds (ψ 0) hc₃)
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  refine ⟨min (r / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun z hz => ?_⟩
  have := h5 z (by rw [mem_ball_zero_iff]; have := hz.trans (min_le_left _ _); linarith)
  rwa [h0, dist_zero_right] at this

private lemma image_norm_bounded_below {ψ χ : ℂ → ℂ} {ρ : ℝ} (h3 : ContinuousAt χ 0)
    (hχ0 : χ 0 = 0) (h1 : ∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) (hρ : 0 < ρ) :
    ∃ d > 0, ∀ z ∈ ball (0 : ℂ) 1, ρ ≤ ‖z‖ → d ≤ ‖ψ z‖ := by
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h3.eventually (ball_mem_nhds (χ 0) hρ))
  refine ⟨r, hr, fun z hz hzρ => ?_⟩
  by_contra hcon
  have := h5 (ψ z) (by simpa using hcon)
  rw [h1 z hz, hχ0, dist_zero_right] at this; linarith

private lemma exists_log_radius_of_compact_image {K : Set ℂ} {χ : ℂ → ℂ} {ρ : ℝ}
    (hKc : IsCompact K) (hχ : ContinuousOn χ K) (hχm : MapsTo χ K (ball 0 1))
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u₂, Real.log ρ ≤ u₂ ∧ u₂ < 0 ∧ ∀ x ∈ K, ‖χ x‖ < Real.exp u₂ := by
  have h3 : IsCompact (χ '' K) := hKc.image_of_continuousOn hχ
  have h4 : χ '' K ⊆ ball 0 1 := hχm.image_subset
  obtain ⟨r, hr, hr'⟩ : ∃ r < 1, ∀ x ∈ K, ‖χ x‖ ≤ r := by
    rcases (χ '' K).eq_empty_or_nonempty with h5 | h5
    · exact ⟨0, one_pos, fun x hx => absurd (mem_image_of_mem χ hx) (by rw [h5]; simp)⟩
    · obtain ⟨y, hy, hmax⟩ := h3.exists_isMaxOn h5 continuous_norm.continuousOn
      exact ⟨‖y‖, by simpa using h4 hy, fun x hx => hmax (mem_image_of_mem χ hx)⟩
  set s := (1 + max r ρ) / 2
  have hs : max r ρ < 1 := max_lt hr hρ1
  have hs0 : 0 < s := by have := le_max_right r ρ; simp only [s]; linarith
  refine ⟨Real.log s, Real.log_le_log hρ (by have := le_max_right r ρ; simp only [s]; linarith),
    Real.log_neg hs0 (by simp only [s]; linarith), fun x hx => ?_⟩
  rw [Real.exp_log hs0]
  have := le_max_left r ρ
  refine (hr' x hx).trans_lt ?_
  simp only [s]; linarith

private lemma exp_inj_on_strip {θ₁ θ₂ : ℝ} (h12' : θ₂ < θ₁ + 1)
    {ζ ξ : ℂ} (hζ : ζ.im ∈ Icc θ₁ θ₂) (hξ : ξ.im ∈ Icc θ₁ θ₂)
    (h3 : Complex.exp ζ = Complex.exp ξ) : ζ = ξ := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  have h4 := congrArg Complex.im hm
  have h5 : ζ.im = ξ.im + m * (2 * π) := by simpa using h4
  have h6 := hζ
  have h7 := hξ
  have h8 : m = 0 := by
    have hpi3 := Real.pi_gt_three
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with h9 | h9
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [h6.1, h6.2, h7.1, h7.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [h6.1, h6.2, h7.1, h7.2]
  rw [hm, h8]; simp

namespace Setting
variable (S : Setting T 𝒰 B j Y c₃)
include S
/-- **Lemma A.2(a) in the second case**: the domain `W` is the whole plane. -/
theorem W0_univ (RM : RiemannMapping) : W0 𝒰 B j = univ := by
  by_contra hne
  obtain ⟨ψ, χ, hψ, hψm, hχ, hχm, h1, h2, h0⟩ := RM (W0 𝒰 B j) isOpen_W0 W0_pre hne
    (fun K hK hKc x hx hb => W0_hull hKc hK hx hb) 0 S.zero_mem_W0
  obtain ⟨θ₁, θ₂, N, h12, h12', hsec⟩ := S.exists_sector hψ hψm hχ hχm h1 h2 h0
  have hc₃ := S.sec.pos
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hχ0 : χ 0 = 0 := by have := h1 0 h00; rwa [h0] at this
  have hWo := isOpen_W0 (𝒰 := 𝒰) (B := B) (j := j)
  obtain ⟨ρ, hρ, hρ1, hρΩ⟩ := starting_circle
    (hψ.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)) h0 hc₃
  set u₀ := Real.log ρ
  have hu₀ : u₀ < 0 := Real.log_neg hρ hρ1
  have heu₀ : Real.exp u₀ = ρ := Real.exp_log hρ
  obtain ⟨d, hd, hd'⟩ := image_norm_bounded_below
    (hχ.continuousOn.continuousAt (hWo.mem_nhds S.zero_mem_W0)) hχ0 h1 hρ
  set K₀ := ψ '' sphere 0 ρ
  have hsb : sphere (0 : ℂ) ρ ⊆ ball 0 1 := sphere_subset_closedBall.trans (closedBall_subset_ball
    hρ1)
  have hK₀ : IsCompact K₀ := (isCompact_sphere _ _).image_of_continuousOn (hψ.continuousOn.mono hsb)
  have hK₀Ω : K₀ ⊆ Om 𝒰 B j Y c₃ := by
    rintro _ ⟨z, hz, rfl⟩
    refine S.punct_sub ⟨by rw [mem_ball_zero_iff]; exact hρΩ z (by simpa using
      (mem_sphere_zero_iff_norm.1 hz).le), fun h => ?_⟩
    have := hd' z (hsb hz) (mem_sphere_zero_iff_norm.1 hz).ge
    rw [mem_singleton_iff.1 h, norm_zero] at this; linarith
  obtain ⟨a₀, ha₀, ha₀1, hlift₀⟩ := LiftAt.compact hK₀ fun x hx => S.Om_lift x (hK₀Ω hx)
  -- the length
  set D := 1 + 16 * π * N * -u₀ / (θ₂ - θ₁)
  have hπ := Real.pi_pos
  have hθ : 0 < θ₂ - θ₁ := by linarith
  have hu₀' : 0 < -u₀ := by linarith
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hDbig : 16 * π * N < D ^ 2 / -u₀ * (θ₂ - θ₁) := by
    have h3 : 16 * π * N * -u₀ / (θ₂ - θ₁) < D ^ 2 := by
      calc _ < D := by simp only [D]; linarith
        _ ≤ D ^ 2 := by nlinarith
    rw [div_lt_iff₀ hθ] at h3
    rw [div_mul_eq_mul_div, lt_div_iff₀ hu₀']; exact h3
  -- what the charts reach within this length
  set L₀ := Real.log (1 / a₀) * Real.exp (-D)
  have hL₀ : 0 < L₀ := mul_pos (Real.log_pos (by rw [lt_div_iff₀ ha₀]; linarith)) (Real.exp_pos _)
  obtain ⟨C, k, hC, hk, hbdd⟩ := S.bdd (Real.exp_pos (-L₀)) (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨e₀, he₀, he₀'⟩ : ∃ e > 0, ∀ x ∈ K₀, e ≤ infDist x (Yinf 𝒰 B j Y) := by
    obtain ⟨x, hx, hmin⟩ := hK₀.exists_isMinOn ((NormedSpace.sphere_nonempty.2 hρ.le).image _)
      (continuous_infDist_pt (Yinf 𝒰 B j Y)).continuousOn
    exact ⟨_, (isClosed_Yinf.notMem_iff_infDist_pos ⟨0, S.zero_mem⟩).1 (Om_sub (hK₀Ω hx)),
      fun y hy => hmin hy⟩
  set κ := min (min (k / 4) (d / 4)) (min (min (c₃ / 2) 1) e₀)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ k / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ d / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ c₃ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ4 : κ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ5 : κ ≤ e₀ := (min_le_right _ _).trans (min_le_right _ _)
  set R := max C c₃ + 1
  have hRC : C < R := by have := le_max_left C c₃; simp only [R]; linarith
  have hRc : c₃ < R := by have := le_max_right C c₃; simp only [R]; linarith
  set K := Kc 𝒰 B j Y c₃ R κ
  have hKc : IsCompact K := isCompact_Kc hκ
  have hKΩ : K ⊆ Om 𝒰 B j Y c₃ := fun x hx => hx.1
  have hKW : K ⊆ W0 𝒰 B j := hKΩ.trans S.Om_sub_W0
  set U := {x | x ∈ Om 𝒰 B j Y c₃ ∧ ‖x‖ < R ∧ κ < infDist x (Yinf 𝒰 B j Y)}
  have hUo : IsOpen U := isOpen_Om.inter ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_infDist_pt _)))
  have hUK : U ⊆ K := fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨u₂, hu₂, hu₂0, hu₂K⟩ :=
    exists_log_radius_of_compact_image hKc (hχ.continuousOn.mono hKW) (hχm.mono_left hKW) hρ hρ1
  -- the domain in the coordinate `ζ = log z`
  set E : ℂ → ℂ := fun ζ => ψ (Complex.exp ζ)
  have hexp : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]; exact hζ
  have hHo : IsOpen {ζ : ℂ | ζ.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hEd : DifferentiableOn ℂ E {ζ | ζ.re < 0} := hψ.comp
    Complex.differentiable_exp.differentiableOn hexp
  have hE'c : ContinuousOn (deriv E) {ζ | ζ.re < 0} := (hEd.deriv hHo).continuousOn
  have hrect : rect u₀ u₂ θ₁ θ₂ ⊆ {ζ | ζ.re < 0} := fun ζ hζ => lt_of_le_of_lt hζ.1.2 hu₂0
  set A := rect u₀ u₂ θ₁ θ₂ ∩ E ⁻¹' K
  have hAc : IsCompact A := (isCompact_rect u₀ u₂ θ₁ θ₂).of_isClosed_subset
    ((hEd.continuousOn.mono hrect).preimage_isClosed_of_isClosed (isCompact_rect _ _ _ _).isClosed
      hKc.isClosed)
    inter_subset_left
  have hEAc : IsCompact (E '' A) := hAc.image_of_continuousOn (hEd.continuousOn.mono
    (inter_subset_left.trans hrect))
  have hEAK : E '' A ⊆ K := by rintro _ ⟨ζ, hζ, rfl⟩; exact hζ.2
  have hEinj : InjOn E A := fun ζ hζ ξ hξ h => by
    have h3 : Complex.exp ζ = Complex.exp ξ := by
      rw [← h1 _ (hexp ζ (hrect hζ.1)), ← h1 _ (hexp ξ (hrect hξ.1))]; exact congrArg χ h
    exact exp_inj_on_strip h12' hζ.1.2 hξ.1.2 h3
  obtain ⟨hfin, hcard⟩ := hsec (E '' A) (by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨Complex.exp ζ, ⟨hexp ζ (hrect hζ.1), ⟨(Real.exp ζ.re, ζ.im), ⟨⟨(Real.exp_pos _).le, ?_⟩,
      hζ.1.2⟩, ?_⟩⟩, rfl⟩
    · exact (Real.exp_lt_one_iff.2 (hrect hζ.1)).le
    · simp only; rw [ofReal_exp, ← Complex.exp_add, Complex.re_add_im])
  obtain ⟨κ', hκ', hfree⟩ := compact_free hKc (hKΩ.trans Om_sub)
  obtain ⟨n, g1, g2, g3, g4, g5, g6, g7, g8⟩ := (S.liftOK.and (hlift₀.and (hbdd.and ((Yinf_approx (𝒰
    := 𝒰) (p := p) (B := B) (j := j) (Y := Y) (R + 1) hκ).and (hfree.and
    ((S.area_bound hEAc (hEAK.trans hKΩ) hfin).and (S.isolated.and S.ev))))))).exists
  have hdc : ContinuousOn (dens T B j Y n) K := by
    refine continuousOn_const.mul ((T.lam_cont (Y n) g8.2.1).comp (differentiable_Psi (B n)
      0).continuous.continuousOn fun x hx hY => ?_)
    have := g5 x hx _ hY
    rw [PsiI_Psi (B n) g8.2.2 (S.hj n), sub_self, norm_zero] at this; linarith
  have hdens0 : ∀ x, 0 ≤ dens T B j Y n x := fun x => mul_nonneg (norm_nonneg _) (T.lam_nonneg _ _)
  -- all rays in the sector are long before they leave `K`
  have hrays : ∀ θ ∈ Icc θ₁ θ₂, ∃ u₁, u₀ ≤ u₁ ∧ u₁ < 0 ∧ (∀ u ∈ Icc u₀ u₁, (u : ℂ) + θ * I ∈ A) ∧
      D ≤ ∫ u in u₀..u₁, dens T B j Y n (E ((u : ℂ) + θ * I)) * ‖deriv E ((u : ℂ) + θ * I)‖ :=
        fun θ hθ => by
    have hre : ∀ u : ℝ, ((u : ℂ) + θ * I).re = u := fun u => by simp
    have him : ∀ u : ℝ, ((u : ℂ) + θ * I).im = θ := fun u => by simp
    have hneg : ∀ u ∈ Icc u₀ u₂, ((u : ℂ) + θ * I).re < 0 :=
      fun u hu => by rw [hre]; exact lt_of_le_of_lt hu.2 hu₂0
    have hnexp : ∀ u : ℝ, ‖Complex.exp ((u : ℂ) + θ * I)‖ = Real.exp u := fun u => by rw
      [Complex.norm_exp, hre]
    have hstart : E ((u₀ : ℂ) + θ * I) ∈ K₀ := ⟨_, by rw [mem_sphere_zero_iff_norm, hnexp, heu₀],
      rfl⟩
    obtain ⟨t, ht, htE⟩ := g2 _ hstart
    have hfar : ∀ u ∈ Icc u₀ u₂, d ≤ ‖E ((u : ℂ) + θ * I)‖ := fun u hu =>
      hd' _ (hexp _ (hneg u hu)) (by rw [hnexp, ← heu₀]; exact Real.exp_le_exp.2 hu.1)
    have ht0 : t ≠ 0 := fun h => by
      have := hfar u₀ (left_mem_Icc.2 hu₂)
      rw [← htE, h, g1.zero, norm_zero] at this; linarith
    have hstartK : E ((u₀ : ℂ) + θ * I) ∈ K := by
      refine ⟨hK₀Ω hstart, ?_, hκ5.trans (he₀' _ hstart)⟩
      obtain ⟨z, hz, hz'⟩ := hstart
      rw [← hz']
      exact ((hρΩ z (mem_sphere_zero_iff_norm.1 hz).le).trans hRc).le
    have hline : ∀ u ∈ Icc u₀ u₂, HasDerivAt (fun u : ℝ => E ((u : ℂ) + θ * I)) (deriv E ((u : ℂ)
      + θ * I)) u := fun u hu => by
      have e1 : HasDerivAt (fun u : ℝ => (u : ℂ) + θ * I) 1 u := (hasDerivAt_id'
        u).ofReal_comp.add_const _
      have e2 := (hEd.differentiableAt (hHo.mem_nhds (show (u : ℂ) + θ * I ∈ {ζ : ℂ | ζ.re < 0}
        from hneg u hu))).hasDerivAt
      have e3 := HasDerivAt.comp_of_eq (h₂ := E) u e2 e1 rfl
      rwa [mul_one] at e3
    have hlinec : ContinuousOn (fun u : ℝ => deriv E ((u : ℂ) + θ * I)) (Icc u₀ u₂) :=
      hE'c.comp (by fun_prop) hneg
    have hend : E ((u₂ : ℂ) + θ * I) ∉ U := fun h => by
      have e1 := hu₂K _ (hUK h)
      have e2 : χ (E ((u₂ : ℂ) + θ * I)) = Complex.exp ((u₂ : ℂ) + θ * I) := h1 _ (hexp _ (hneg u₂
        (right_mem_Icc.2 hu₂)))
      rw [e2, hnexp] at e1; exact lt_irrefl _ e1
    have hreach : ∀ t' ∈ ball (0 : ℂ) 1, t' ≠ 0 → Real.log (1 / ‖t‖) * Real.exp (-D)
      ≤ Real.log (1 / ‖t'‖) →
        Qc T B j Y n t' ∈ K → Qc T B j Y n t' ∈ (fun u : ℝ => E ((u : ℂ) + θ * I)) '' Icc u₀ u₂ → Qc
          T B j Y n t' ∈ U := by
      intro t' ht' ht'0 hle hxK hxγ
      have p1 := norm_pos_iff.2 ht0
      have p2 := norm_pos_iff.2 ht'0
      have e1 : L₀ ≤ Real.log (1 / ‖t'‖) := by
        refine le_trans ?_ hle
        have : Real.log (1 / a₀) ≤ Real.log (1 / ‖t‖) := Real.log_le_log (by positivity) (by gcongr)
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      have e2 : ‖t'‖ ≤ Real.exp (-L₀) := by
        rw [← Real.log_le_iff_le_exp p2]
        rw [one_div, Real.log_inv] at e1; linarith
      obtain ⟨e3, e4⟩ := g3 t' e2
      have e5 : d ≤ ‖Qc T B j Y n t'‖ := by
        obtain ⟨u, hu, h⟩ := hxγ
        rw [← h]; exact hfar u hu
      refine ⟨hKΩ hxK, e3.trans_lt hRC, lt_of_lt_of_le (show κ < 2 * κ by linarith) ?_⟩
      refine (le_infDist ⟨0, S.zero_mem⟩).2 fun y hy => ?_
      rw [dist_eq_norm]
      have e6 : ‖y‖ ≤ ‖Qc T B j Y n t'‖ + ‖Qc T B j Y n t' - y‖ := norm_le_insert _ _
      by_cases hyR : ‖y‖ ≤ R + 1
      · obtain ⟨y', hy', h7⟩ := g4 y hy hyR
        have e8 := norm_sub_le_norm_sub_add_norm_sub (Qc T B j Y n t') y (PsiI (B n) (j n) 0 y')
        rw [norm_sub_rev y] at e8
        by_cases hy0 : y' = pt (B n) 0
        · rw [hy0, PsiI_pt] at e8 h7
          rw [sub_zero] at e8
          linarith
        · have := e4 y' hy' hy0
          linarith
      · push Not at hyR
        have : C + 1 ≤ R := by have := le_max_left C c₃; simp only [R]; linarith
        linarith
    obtain ⟨u₁, hu₁, h3, h4⟩ := long_exit g1 hKc.isClosed hUo hUK hu₂ hκ' hline hlinec g5 hdc
      hstartK hend
      (by rw [mem_ball_zero_iff]; exact ht.trans_lt ha₀1) ht0 htE hreach
    refine ⟨u₁, hu₁.1, hu₁.2.trans_lt hu₂0, fun u hu => ⟨⟨?_, ?_⟩, h3 u hu⟩, h4⟩
    · rw [hre]; exact ⟨hu.1, hu.2.trans hu₁.2⟩
    · rw [him]; exact hθ
  have h3 := length_area hAc (h := fun ζ => dens T B j Y n (E ζ) * ‖deriv E ζ‖)
    ((hdc.comp (hEd.continuousOn.mono (inter_subset_left.trans hrect)) fun ζ hζ => hζ.2).mul
      (hE'c.mono (inter_subset_left.trans hrect)).norm) (fun ζ => mul_nonneg (hdens0 _)
        (norm_nonneg _)) hu₀ h12.le
    (by linarith) hrays
  have h4 : ∫⁻ ζ in A, ENNReal.ofReal ((dens T B j Y n (E ζ) * ‖deriv E ζ‖) ^ 2) =
      ∫⁻ x in E '' A, ENNReal.ofReal (dens T B j Y n x ^ 2) := by
    rw [lintegral_image hAc.measurableSet (fun ζ hζ => hEd.differentiableAt (hHo.mem_nhds (hrect
      hζ.1))) hEinj]
    refine MeasureTheory.lintegral_congr fun ζ => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  rw [h4] at h3
  have h5 := h3.trans g6
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have h6 : 16 * π * (hfin.toFinset.card : ℝ) ≤ 16 * π * N := by gcongr
  linarith

end Setting

end seq

/-! ## 20. Lemma A.2 -/

section
variable {T : CuspTheory} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
    {j : ℕ → ℕ}

/-- Lemma A.2(a) along an ultrafilter that contains the tails. -/
lemma idAt_ultrafilter (N : CuspLemmas T) (hS : Near.Schottky) (RM : RiemannMapping) (hp : ∀ n,
    2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n)
        K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n)) (hG : IdAt atTop (fun n => GG
        (B n) (j n)) 0)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : ∀ x, IdAt 𝒰 (fun n => GG (B n) (j n)) x :=
        by
  have hG' : IdAt 𝒰 (fun n => GG (B n) (j n)) 0 := by
    obtain ⟨r, hr, h⟩ := hG
    exact ⟨r, hr, fun ε hε => h𝒰 (h ε hε)⟩
  have hμ' := hμ.mono_left h𝒰
  rcases first_or_second T h𝒰 B with h | h
  · exact first_case N hS hp hμ' hK hL hj hcl hG' h
  · obtain ⟨Y, c₃, hsec⟩ := second_of_case N hp hμ' hK hL h
    obtain ⟨ρ₀, C, h1, -, h2, h3⟩ := N.l25 K hK
    have hμn : Tendsto (fun n => ‖(B n).mult‖) 𝒰 (𝓝 1) := by simpa using hμ'.norm
    have S : Setting T 𝒰 B j Y c₃ := ⟨N, hp, hμ', hj, hcl, ⟨ρ₀, C, h1, h2, by
      filter_upwards [hμ'.eventually_ne one_ne_zero, hμn.eventually_le_const (show (1 : ℝ)
          < 2 by norm_num)] with n g1 g2
      exact h3 _ _ (B n) (hp n) g1 g2 (hL n)⟩, hG', hsec⟩
    exact fun x => W0_sub (by rw [S.W0_univ RM]; trivial)

/-- **Lemma A.2 (identity lemma)**, all of (a), (b), (c), for a sequence of cycles. The theory of
cusp charts enters
through `T` (textbook facts) and `N` (Sections 2 and 3 of [Jas26d], proved in `MLC.Cusps`). -/
theorem identity_lemma (N : CuspLemmas T) (hS : Near.Schottky) (RM : RiemannMapping) (hp : ∀ n,
    2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 1)) {K : ℝ} (hL : ∀ n, RatioLe (B n) K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n))
    (hG : ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ ball (0 : ℂ) r, ‖GG (B n) (j n) x - x‖ ≤ ε) :
    ToId atTop (fun n => GG (B n) (j n)) ∧ PartB atTop B j ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (S : Set ℂ) (η : ℂ → ℂ), PartC atTop (fun n => B (φ n))
          (fun n => j (φ n)) S η := by
  have hL' : ∀ n, RatioLe (B n) (max K 1) := fun n => by
    obtain ⟨i, k, h1, h2, h3⟩ := hL n
    exact ⟨i, k, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have ha : ToId atTop (fun n => GG (B n) (j n)) := fun R ε hε => mem_iff_ultrafilter.2 fun 𝒰 h𝒰 =>
    toId_of_idAt (idAt_ultrafilter N hS RM hp hμ (le_max_right _ _) hL' hj hcl hG h𝒰) R ε hε
  have hg : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Good (B n) (j n) L ε := fun L ε hε =>
    eventually_good (by filter_upwards [hμ.eventually_ne one_ne_zero] with n h using ⟨h, hj n⟩)
        ha L hε
  refine ⟨ha, partB hg hcl, ?_⟩
  obtain ⟨φ, hφ, S, hScl, hSc⟩ := exists_locConv (A := fun n => marks (B n) (j n) 0) fun n =>
    ⟨pt (B n) 0, pt_mem _ _, PsiI_pt _ _⟩
  exact ⟨φ, hφ, S, etaOf S, partC (l := atTop) (B := fun n => B (φ n)) (j := fun n => j (φ n))
    ⟨fun L ε hε => hφ.tendsto_atTop.eventually (hg L ε hε), fun n => hcl _, hScl, hSc⟩⟩

end

/-! ## 21. The theory of cusp charts, from `MLC/Cusps.lean`

`cuspTheory` and `cuspLemmas` construct `CuspTheory` and prove `CuspLemmas` from
`Cusp.Uniformization`. -/

section bridge
open Cusp (Uniformization CuspChart)
variable (hU : Uniformization)

lemma nontriv {E : Finset ℂ} (h : 2 ≤ E.card) : (E : Set ℂ).Nontrivial := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < E.card by omega)
  exact ⟨a, ha, b, hb, hab⟩

open Classical in
/-- A choice of cusp charts. -/
noncomputable def chi (E : Finset ℂ) (e : ℂ) : ℂ → ℂ := if h : ∃ q, CuspChart (E : Set ℂ)
    e q then h.choose else id

include hU in
lemma chi_chart {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : CuspChart (E : Set ℂ)
    e (chi E e) := by
  have h := hU.chart E E.finite_toSet (nontriv hE) e he
  rw [chi, dite_eq_left h]; exact h.choose_spec

/-- The hyperbolic geometry of `ℂ \ E`, from the uniformization theorem. -/
noncomputable def cuspTheory : CuspTheory where
  χ := chi
  lam E := Cusp.lam (E : Set ℂ)ᶜ
  diff E e hE he := (chi_chart hU hE he).diff
  zero E e hE he := (chi_chart hU hE he).zero
  omits E e hE he t ht ht0 := (chi_chart hU hE he).maps t ht ht0
  lift E e hE he x r hd t ht ht0 hx := by
    obtain ⟨F, h1, h2, h3, h4⟩ := (chi_chart hU hE he).cov.lift isOpen_ball (convex_ball x r)
        differentiableOn_id
      (fun y hy => disjoint_left.1 hd hy) hx ⟨ht, ht0⟩ rfl
    exact ⟨F, h1, fun y hy => (h2 hy).1, h4, h3⟩
  deriv_ne E e hE he t ht := by
    have h := chi_chart hU hE he
    by_cases h0 : t = 0
    · rw [h0]; exact h.deriv_ne
    · exact h.cov.deriv_ne ⟨ht, h0⟩ (h.maps t ht h0)
  mono E E' e hE he hEE := (chi_chart hU hE he).norm_deriv_le (chi_chart hU (hE.trans
      (Finset.card_le_card hEE)) (hEE he))
    (Finset.coe_subset.2 hEE) he
  lam_nonneg _ _ := Cusp.lam_nonneg _ _
  lam_cont E hE v hv := by
    obtain ⟨e, he⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨P, hP, hPv⟩ := (chi_chart hU hE he).exists_univ (Cusp.isPathConnected_compl
        E.finite_toSet) hv
    have := (hP.lam_cont E.finite_toSet.isClosed.isOpen_compl (mem_ball_self one_pos)).1
    rw [hPv] at this; exact this.continuousWithinAt
  isometry E e hE he t ht ht0 := by
    rw [(chi_chart hU hE he).lam_mul E.finite_toSet.isClosed ht ht0, one_div ‖t‖, Real.log_inv]
  area E hE := hU.area E (nontriv hE)

lemma cuspTheory_R {E : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) : (cuspTheory hU).R E e =
    Cusp.rad E e :=
  ((chi_chart hU hE he).rad_eq he).symm

lemma cuspTheory_cost {E E' : Finset ℂ} {e : ℂ} (hE : 2 ≤ E.card) (he : e ∈ E) (hEE : E ⊆ E') :
    (cuspTheory hU).cost E E' e = Cusp.cost E E' e := by
  rw [CuspTheory.cost, Cusp.cost, cuspTheory_R hU hE he, cuspTheory_R hU (hE.trans
      (Finset.card_le_card hEE)) (hEE he)]

lemma coe_preim (c : ℂ) (E : Finset ℂ) : (preim c E : Set ℂ) = Cusp.pre c E := by
  ext z; rw [Finset.mem_coe, mem_preim]; rfl

lemma card_preim {c : ℂ} {E : Finset ℂ} (hE : 2 ≤ E.card) : 2 ≤ (preim c E).card := by
  classical
  refine hE.trans ?_
  rw [preim]
  refine le_trans (le_of_eq ?_) (Finset.card_le_card Finset.subset_union_left)
  refine (Finset.card_image_of_injOn fun z _ w _ h => ?_).symm
  have h1 := Quad.rt_sq c z
  have h2 := Quad.rt_sq c w
  have h : Quad.rt c z = Quad.rt c w := h
  rw [h, h2] at h1; exact (sub_left_injective h1).symm

/-- A nonvanishing holomorphic function on the unit disk has a logarithm. -/
lemma exists_log {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1,
    u z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (g z) =
        u z := by
  have hd : DifferentiableOn ℂ (fun z => deriv u z / u z) (ball 0 1) := (hu.deriv isOpen_ball).div
      hu h0
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => Complex.exp (-g z) * u z) 0 z :=
      fun z hz => by
    have e1 := (hg z hz).fun_neg.cexp.fun_mul (hu.differentiableAt (isOpen_ball.mem_nhds
        hz)).hasDerivAt
    convert e1 using 1
    have := h0 z hz
    field_simp; ring
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-g z) * u z = Complex.exp (-g 0) * u 0 := fun z hz =>
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (fun w hw => (h1 w
        hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        ext; simp [(h1 w hw).hasFDerivAt.fderiv]) hz h00
  refine ⟨fun z => g z + (Complex.log (u 0) - g 0), fun z hz => ((hg z hz).add_const
      _).differentiableAt.differentiableWithinAt,
    fun z hz => ?_⟩
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (h0 0 h00)]
  have h3 := h2 z hz
  rw [Complex.exp_neg, Complex.exp_neg] at h3
  have e1 := Complex.exp_ne_zero (g z)
  have e2 := Complex.exp_ne_zero (g 0)
  field_simp at h3 ⊢
  rw [← h3]

/-- The covering step at the critical point: `f` has local degree `2` there. -/
lemma rad_critical {c : ℂ} {F : Set ℂ} (hc : c ∈ F) {p q : ℂ → ℂ} (h : CuspChart (Cusp.pre c F)
    0 p) (h' : CuspChart F c q) :
    Cusp.rad (Cusp.pre c F) 0 ^ 2 = Cusp.rad F c := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcp : (0 : ℂ) ∈ Cusp.pre c F := by simpa [Cusp.pre] using hc
  rw [h.rad_eq hcp, h'.rad_eq hc]
  -- `q x = c + x u(x)`, `p x = x v(x)`
  set u := dslope q 0
  set v := dslope p 0
  have hu : DifferentiableOn ℂ u (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
      h00)).2 h'.diff
  have hv : DifferentiableOn ℂ v (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
      h00)).2 h.diff
  have hqu : ∀ x, q x = c + x * u x := fun x => by
    have := sub_smul_dslope q 0 x
    rw [h'.zero, sub_zero, smul_eq_mul] at this; rw [this]; ring
  have hpv : ∀ x, p x = x * v x := fun x => by
    have := sub_smul_dslope p 0 x
    rw [h.zero, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have hu0 : u 0 = deriv q 0 := dslope_same _ _
  have hv0 : v 0 = deriv p 0 := dslope_same _ _
  refine le_antisymm ?_ ?_
  · obtain ⟨F₀, h1, h2, h3, h4, h5, h6, -, h8⟩ := h'.compare hc (f := fun t => p t ^ 2 + c)
      ((h.diff.pow 2).add_const _)
      (by simp [h.zero]) fun z hz hne hm => h.maps z hz hne hm
    set G := dslope F₀ 0
    have hG : DifferentiableOn ℂ G (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
        h00)).2 h1
    have hFG : ∀ x, F₀ x = x * G x := fun x => by
      have := sub_smul_dslope F₀ 0 x
      rw [h5, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
    have hd0 : deriv (fun t => p t ^ 2 + c) 0 = 0 := by
      have := ((h.hasDerivAt).fun_pow 2).add_const c
      rw [this.deriv, h.zero]; simp
    have hG0 : G 0 = 0 := by
      have e1 : G 0 = deriv F₀ 0 := dslope_same _ _
      rw [hd0] at h8
      rw [e1]; exact (mul_eq_zero.1 h8.symm).resolve_left h'.deriv_ne
    have hG1 : MapsTo G (ball 0 1) (closedBall 0 1) := fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_cases hx0 : x = 0
      · rw [hx0, hG0]; simp
      · have e1 := h6 x hx
        rw [hFG, norm_mul] at e1
        exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.2 hx0)
    have hG2 : ∀ x ∈ ball (0 : ℂ) 1, ‖G x‖ ≤ ‖x‖ := fun x hx =>
      Complex.norm_le_norm_of_mapsTo_ball hG hG1 hG0 (mem_ball_zero_iff.1 hx)
    have key : ∀ x ∈ ball (0 : ℂ) 1, x ≠ 0 → ‖v x‖ ^ 2 ≤ ‖u (F₀ x)‖ := fun x hx hx0 => by
      have e1 := h4 x hx
      simp only [hqu, hpv] at e1
      have e2 : F₀ x * u (F₀ x) = x ^ 2 * v x ^ 2 := by linear_combination e1
      rw [hFG x] at e2
      have e3 := congrArg norm e2
      rw [← hFG x] at e3
      simp only [norm_mul, norm_pow] at e3
      have e4 := norm_pos_iff.2 hx0
      have e5 := hG2 x hx
      have e6 : ‖x‖ ^ 2 * ‖v x‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖u (F₀ x)‖ := by
        rw [← e3, sq]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hFG x, norm_mul]
        exact mul_le_mul_of_nonneg_left e5 e4.le
      exact le_of_mul_le_mul_left e6 (by positivity)
    have c1 : ContinuousAt v 0 := (hv.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
    have c2 : ContinuousAt F₀ 0 := (h1.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
    have c3 : ContinuousAt u (F₀ 0) := by rw [h5]; exact (hu.differentiableAt
        (isOpen_ball.mem_nhds h00)).continuousAt
    have c4 := ContinuousAt.comp (f := F₀) (g := u) (x := (0 : ℂ)) c3 c2
    have l1 : Tendsto (fun x => ‖v x‖ ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (‖v 0‖ ^ 2)) := (c1.norm.pow
        2).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun x => ‖u (F₀ x)‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖u (F₀ 0)‖) :=
        c4.norm.tendsto.mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto l1 l2 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00)]
          with x hx hx' using key x hx' hx)
    rwa [h5, hu0, hv0] at this
  · have hune : ∀ x ∈ ball (0 : ℂ) 1, u x ≠ 0 := fun x hx h0 => by
      by_cases hx0 : x = 0
      · rw [hx0, hu0] at h0; exact h'.deriv_ne h0
      · exact h'.maps x hx hx0 (by rw [hqu, h0]; simpa using hc)
    obtain ⟨g, hg, hgu⟩ := exists_log hu hune
    have hsq : ∀ s ∈ ball (0 : ℂ) 1, s ^ 2 ∈ ball (0 : ℂ) 1 := fun s hs => by
      rw [mem_ball_zero_iff] at *; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero
    set k : ℂ → ℂ := fun s => s * Complex.exp (g (s ^ 2) / 2)
    have hk : ∀ s ∈ ball (0 : ℂ) 1, k s ^ 2 + c = q (s ^ 2) := fun s hs => by
      simp only [k]
      rw [hqu, ← hgu _ (hsq s hs), mul_pow, ← Complex.exp_natCast_mul]
      push_cast; ring_nf
    have hkd : DifferentiableOn ℂ k (ball 0 1) :=
      differentiableOn_id.mul ((hg.comp (differentiableOn_id.pow 2) hsq).div_const 2).cexp
    obtain ⟨H, -, -, -, -, -, -, h7, h8⟩ := h.compare hcp hkd (by simp [k]) fun z hz hne hm => by
      have : k z ^ 2 + c ∈ F := hm
      rw [hk z hz] at this
      exact h'.maps _ (hsq z hz) (pow_ne_zero 2 hne) this
    have hk0 : ‖deriv k 0‖ ^ 2 = ‖deriv q 0‖ := by
      have e1 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (g (s ^ 2) / 2)) 0 :=
        ((hg.comp (differentiableOn_id.pow 2) hsq).div_const 2).cexp.differentiableAt
            (isOpen_ball.mem_nhds h00)
      have e2 := (hasDerivAt_id' (0 : ℂ)).fun_mul e1.hasDerivAt
      have e3 : deriv k 0 = Complex.exp (g 0 / 2) := by
        have : HasDerivAt k _ 0 := e2
        rw [this.deriv]; simp
      rw [e3, ← norm_pow, ← Complex.exp_natCast_mul, ← hu0, ← hgu 0 h00]
      push_cast; ring_nf
    rw [← hk0, h8, norm_mul]
    have := norm_nonneg (deriv p 0)
    have := norm_nonneg (deriv H 0)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h7) 2

end bridge

section bridge
open Cusp (Uniformization CuspChart)

lemma sum_range_zmod {p : ℕ} [NeZero p] (F : ZMod p → ℝ) : ∑ i ∈ Finset.range p, F (i : ZMod p) =
    ∑ i, F i := by
  rw [Finset.sum_range fun k : ℕ => F (k : ZMod p)]
  refine Fintype.sum_bijective (fun k : Fin p => ((k : ℕ) : ZMod p)) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, by simp [ZMod.card]⟩
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  exact Fin.ext h

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

lemma coe_orb : (Cusp.orb p (fun i => B.b i) : Set ℂ) = pts B := by
  ext z
  simp only [Cusp.orb, Finset.coe_image, Finset.coe_range, pts]
  constructor
  · rintro ⟨i, -, rfl⟩; exact mem_range_self _
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, ZMod.val_lt i, by simp⟩

/-- The hypotheses of [Jas26d, Section 3] for the cycle and the one added point `V = {c}`. -/
lemma added_c (hp : 2 ≤ p) (_h0 : B.mult ≠ 0) (hc : c ∉ pts B) : Cusp.Added c (fun i => B.b i)
    (pts B) {c} where
  fin := pts_finite B
  nontriv := by rw [← coe_bfin]; exact nontriv (by rw [card_bfin]; exact hp)
  finV := finite_singleton c
  disj := disjoint_singleton_right.2 hc
  cycle i := mem_range_self _
  image := by
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨i + 1, B.step i⟩
  crit := Or.inr rfl

/-- (2.3) and (2.4): the sum of the costs of `c` and of the full preimage. -/
lemma cost_sum (hU : Uniformization) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p]
    (B : Cycle c p) (K : ℝ), 2 ≤ p →
    B.mult ≠ 0 → 1 ≤ K → RatioLe B K → c ∉ pts B ∧
    ∑ i, (Cusp.cost (pts B) (pts B ∪ {c}) (B.b i) + Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c}))
        (B.b i)) ≤
      Real.log ‖B.mult‖ + 4 * Real.log K + 2 * C₂ := by
  obtain ⟨C₂, hC₂, h24⟩ := Cusp.lemma_2_4_b hU
  refine ⟨C₂, hC₂, fun c p _ B K hp h0 hK ⟨i₀, k₀, hne, hlow, hk⟩ => ?_⟩
  have hb0 := B.b_ne h0
  set B' := B.shift i₀
  have hB' : ∀ i, B'.b i = B.b (i + i₀) := fun i => rfl
  have hpts : pts B' = pts B := B.shift_range i₀
  have hm' : B'.mult = B.mult := B.shift_mult i₀
  have hC := Quad.seq_cycle B'
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Ico 1 p) (fun j : ℕ => ‖B'.b j‖) ⟨1,
      by simp; omega⟩
  rw [Finset.mem_Ico] at hj
  have h00 : B'.b ((0 : ℕ) : ZMod p) = B.b i₀ := by rw [hB']; simp
  have hmod : Cusp.Moduli p (fun i => B'.b i) ‖B'.b j‖ :=
    ⟨by simp only [h00]; exact hb0 _, fun i => by simp only [h00]; exact hlow _, ⟨j, by omega,
        hj.2, rfl⟩,
      fun i h1 h2 => hmin i (by rw [Finset.mem_Ico]; omega)⟩
  have hr : ‖B'.b j‖ ≤ K * ‖B.b i₀‖ := by
    refine le_trans ?_ hk
    have e1 : (k₀ - i₀).val < p := ZMod.val_lt _
    have e2 : (k₀ - i₀).val ≠ 0 := fun h => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
    have := hmin (k₀ - i₀).val (by rw [Finset.mem_Ico]; omega)
    simpa [hB'] using this
  have hr0 : 0 < ‖B.b i₀‖ := norm_pos_iff.2 (hb0 _)
  have hlog : Real.log (‖B'.b j‖ / ‖B.b i₀‖) ≤ Real.log K := by
    refine Real.log_le_log (div_pos (norm_pos_iff.2 (B'.b_ne (by rwa [hm']) _)) hr0) ?_
    rwa [div_le_iff₀ hr0]
  have hcB : c ∉ pts B := by
    have := (Cusp.lemma_2_4_b_sets hC hmod).1
    rwa [← Finset.mem_coe, coe_orb, hpts] at this
  refine ⟨hcB, ?_⟩
  have h1 := (h24 c p _ _ hC hp hmod).1
  have h2 := (Cusp.lemma_2_4_a hU hC (fun i => B'.b_ne (by rwa [hm']) _) (added_c B' hp (by rwa
      [hm']) (by rwa [hpts]))).2.2.2
  rw [Quad.seq_mult, hm', hpts] at h2
  rw [coe_orb, hpts] at h1
  simp only [h00] at h1
  have s1 := sum_range_zmod (p := p) fun i => Cusp.cost (pts B) (pts B ∪ {c}) (B'.b i)
  have s2 := sum_range_zmod (p := p) fun i => Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c})) (B'.b i)
  rw [s1] at h1 h2
  rw [s2] at h2
  have t1 : ∑ i, Cusp.cost (pts B) (pts B ∪ {c}) (B'.b i) = ∑ i, Cusp.cost (pts B) (pts B ∪ {c})
      (B.b i) :=
    _root_.Equiv.sum_comp (_root_.Equiv.addRight i₀) fun i => Cusp.cost (pts B) (pts B ∪ {c})
        (B.b i)
  have t2 : ∑ i, Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c})) (B'.b i) =
      ∑ i, Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c})) (B.b i) :=
    _root_.Equiv.sum_comp (_root_.Equiv.addRight i₀) fun i => Cusp.cost (pts B) (Cusp.pre c (pts B
        ∪ {c})) (B.b i)
  rw [t1] at h1 h2
  rw [t2] at h2
  rw [Finset.sum_add_distrib, h2]
  linarith

end one

lemma abs_log_le {x : ℝ} (h : |x - 1| ≤ 1 / 2) : |Real.log x| ≤ 2 * |x - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hx : 0 < x := by linarith
  have h3 := Real.log_le_sub_one_of_pos hx
  have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h4
  have h5 : x⁻¹ - 1 ≤ 2 * |x - 1| := by
    have e1 : x⁻¹ - 1 = (1 - x) / x := by field_simp
    rw [e1, div_le_iff₀ hx]
    have e2 : 1 - x ≤ |x - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    have e3 := abs_nonneg (x - 1)
    nlinarith
  have h6 := le_abs_self (x - 1)
  exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg (x - 1)]⟩

/-- **Sections 2 and 3 of [Jas26d], in the form used here**, from `Cusp.Uniformization`. -/
theorem cuspLemmas (hU : Uniformization) : CuspLemmas (cuspTheory hU) := by
  classical
  have hsum1 : ∀ {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p), 2 ≤ p →
      ∑ i, ((cuspTheory hU).cost (bfin B) (insert c (bfin B)) (B.b i) +
        (cuspTheory hU).cost (bfin B) (preim c (insert c (bfin B))) (B.b i)) =
      ∑ i, (Cusp.cost (pts B) (pts B ∪ {c}) (B.b i) + Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c}))
          (B.b i)) :=
    fun {c p} _ B hp => Finset.sum_congr rfl fun i _ => by
      have h1 : 2 ≤ (bfin B).card := by rw [card_bfin]; exact hp
      have h2 : B.b i ∈ bfin B := (mem_bfin B).2 (mem_range_self i)
      have h3 : bfin B ⊆ preim c (insert c (bfin B)) := fun z hz => by
        rw [mem_preim]
        obtain ⟨k, rfl⟩ := (mem_bfin B).1 hz
        exact Finset.mem_insert_of_mem ((mem_bfin B).2 ⟨k + 1, B.step k⟩)
      rw [cuspTheory_cost hU h1 h2 (Finset.subset_insert _ _), cuspTheory_cost hU h1 h2 h3,
          coe_preim, Finset.coe_insert,
        coe_bfin, union_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨max Cusp.C₀ 1, Cusp.u₀, le_max_right _ _, ?_, ?_, fun E e hE he => ?_⟩
    · exact Cusp.u₀_pos hU
    · exact (Cusp.u₀_le hU).trans_lt (by norm_num)
    · have h := chi_chart hU hE he
      obtain ⟨h1, h2⟩ := Cusp.lemma_2_1_a hU E.finite_toSet (nontriv hE) he
      obtain ⟨h3, h4⟩ := h.lemma_2_1_b hU E.finite_toSet (nontriv hE) he
      rw [cuspTheory_R hU hE he]
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Cusp.spacing_nonneg _
          _)), h3, h4⟩
  · obtain ⟨C₁, hC₁, h⟩ := Cusp.lemma_2_2_b hU
    refine ⟨max C₁ (Real.log Cusp.C₀), hC₁.trans (le_max_left _ _), fun E v e' hE hv he' hmin =>
        ⟨?_, ?_⟩⟩
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) ((h E (nontriv hE)
        v hv e' he' hmin).trans (le_max_left _ _))
      rw [cuspTheory_cost hU hE (Finset.mem_of_mem_erase he) (Finset.subset_insert _ _),
          Finset.coe_insert]
    · rw [cuspTheory_cost hU hE he' (Finset.subset_insert _ _), Finset.coe_insert]
      refine (Cusp.lemma_2_2_c hU E.finite_toSet (nontriv hE) he' (by exact_mod_cast hv)).trans ?_
      exact add_le_add (le_of_eq rfl) (le_max_right _ _)
  · intro a ha ha1
    obtain ⟨C, k, h1, h2, h3⟩ := Cusp.lemma_2_3 hU ha ha1
    exact ⟨C, k, h1, h2, fun E e hE he t ht => h3 E E.finite_toSet (nontriv hE) e he _ (chi_chart
        hU hE he) t ht⟩
  · intro c E hE hc z hz hzE
    have h1 : z ∈ preim c E := mem_preim.2 hzE
    rw [cuspTheory_R hU (card_preim hE) h1, cuspTheory_R hU hE hzE, coe_preim]
    obtain ⟨ζ, -, -, h2⟩ := Cusp.covering_step (F := (E : Set ℂ)) (by exact_mod_cast hc)
        hz (by exact_mod_cast hzE)
      (by rw [← coe_preim]; exact chi_chart hU (card_preim hE) h1) (chi_chart hU hE hzE)
    exact h2
  · intro c E hE hc
    have h1 : (0 : ℂ) ∈ preim c E := mem_preim.2 (by simpa [Quad.f_eq] using hc)
    rw [cuspTheory_R hU (card_preim hE) h1, cuspTheory_R hU hE hc, coe_preim]
    exact rad_critical (by exact_mod_cast hc)
      (by rw [← coe_preim]; exact chi_chart hU (card_preim hE) h1) (chi_chart hU hE hc)
  · obtain ⟨C₂, -, h⟩ := cost_sum hU
    exact ⟨C₂, fun c p _ B K hp h0 hK hL => by rw [hsum1 B hp]; exact (h c p B K hp h0 hK hL).2⟩
  · intro K hK
    obtain ⟨C₂, hC₂, h⟩ := cost_sum hU
    obtain ⟨ρ₀, C, h1, h2, h3, h25⟩ := Cusp.lemma_2_5 hU (S := Real.log 2 + 4 * Real.log K + 2 *
        C₂) (by
      have := Real.log_nonneg hK
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity)
    refine ⟨ρ₀, C, h1, h2, h3, fun c p _ B hp h0 hm hL => ?_⟩
    obtain ⟨hcB, hS⟩ := h c p B K hp h0 hK hL
    have hS' := hS.trans (show _ ≤ Real.log 2 + 4 * Real.log K + 2 * C₂ by
      have := Real.log_le_log (norm_pos_iff.2 h0) hm; linarith)
    rw [← sum_range_zmod fun i => Cusp.cost (pts B) (pts B ∪ {c}) (B.b i) +
      Cusp.cost (pts B) (Cusp.pre c (pts B ∪ {c})) (B.b i)] at hS'
    have hcard : 2 ≤ (bfin B).card := by rw [card_bfin]; exact hp
    have key := h25 c p (fun i => B.b i) (pts B) {c} (chi (bfin B)) (Quad.seq_cycle B)
        (fun i => B.b_ne h0 _)
      (added_c B hp h0 hcB) (fun i => by rw [← coe_bfin]; exact chi_chart hU hcard ((mem_bfin B).2
          (mem_range_self _))) hS'
    have hcast : ∀ m l : ℕ, B.b ((m + l : ℕ) : ZMod p) = pt B (m + l) := fun m l => rfl
    refine ⟨fun m l hl1 hl2 => (key m l hl1 hl2).1.inj, fun m l hl1 hl2 z hz => ⟨(key m l hl1
        hl2).1.maps' hz,
      (key m l hl1 hl2).1.bound z hz⟩, fun m l hl1 hl2 => ?_⟩
    obtain ⟨J, hJ, hJb, hJi⟩ := (key m l hl1 hl2).2
    exact ⟨J, hJ.diff, hJ.inj, hJb, fun w hw => ⟨hJi w hw, hJ.maps' hw, hJ.bound w hw⟩⟩
  · intro ε hε
    obtain ⟨a, h1, h2, h3⟩ := Cusp.prop_3_2_quant hU hε
    refine ⟨a, h1, h2, fun E S v hE hS hv hun => ?_⟩
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e he => ?_)) (h3 E S (nontriv hE)
        hS v hv fun e he q hq t ht hqt => ?_)
    · rw [cuspTheory_cost hU hE (hS he) (Finset.subset_insert _ _), Finset.coe_insert]
    · -- charts agree up to a rotation
      have hc := chi_chart hU hE (hS he)
      obtain ⟨F, -, -, -, hF, -, hF1, -⟩ := hc.compare (by exact_mod_cast hS he) hq.diff hq.zero
          hq.maps
      have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball h2.le ht
      exact hun e he (F t) ((hF1 t ht1).trans_lt (mem_ball_zero_iff.1 ht)) ((hF t ht1).trans hqt)
  · intro h ε hh hh1 hε
    obtain ⟨δ, hδ, key⟩ := Cusp.prop_3_4_quant hU hh hh1 hε
    refine ⟨min (1 / 2) (δ / 2), by positivity, fun c p _ B E E' hp hm hBE hEE hc hE' hcost => ?_⟩
    have m1 : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    have m2 : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have h0 : B.mult ≠ 0 := fun h => by rw [h] at hm; norm_num at hm
    have hE2 : 2 ≤ E.card := hp.trans ((card_bfin B).symm.le.trans (Finset.card_le_card hBE))
    have hun : (E : Set ℂ) ∪ ((E' : Set ℂ) \ E) = E' := union_sdiff_cancel (by exact_mod_cast hEE)
    have hbE : ∀ i, B.b i ∈ E := fun i => hBE ((mem_bfin B).2 (mem_range_self i))
    have hadd : Cusp.Added c (fun i => B.b i) (E : Set ℂ) ((E' : Set ℂ) \ E) :=
      ⟨E.finite_toSet, nontriv hE2, E'.finite_toSet.sdiff, disjoint_sdiff_right, fun i => hbE _,
        fun z hz => by rw [hun]; exact hE' z hz, by rw [hun]; exact hc⟩
    have hk := (key c p (fun i => B.b i) E ((E' : Set ℂ) \ E) (chi E) (Quad.seq_cycle B)
        (fun i => B.b_ne h0 _) hadd
      (fun i => chi_chart hU hE2 (hbE _)) (by
        rw [hun, sum_range_zmod fun i => Cusp.cost (E : Set ℂ) E' (B.b i)]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (cuspTheory_cost hU hE2 (hbE i)
            hEE).symm)) ?_
        linarith) (by
        rw [Quad.seq_mult]
        have := abs_log_le (hm.le.trans m1)
        linarith)).2
    intro m l hl1 hl2
    have := hk m l hl1 hl2
    rwa [Quad.seq_mult] at this

/-- **Lemma A.2 (identity lemma)** from textbook facts only: uniformization with Gauss-Bonnet,
Schottky's theorem, and
the Riemann mapping theorem. -/
theorem lemma_A_2 (hU : Uniformization) (hS : Near.Schottky) (RM : RiemannMapping)
    {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
        (hp : ∀ n, 2 ≤ p n)
    (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 1)) {K : ℝ} (hL : ∀ n, RatioLe (B n) K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n))
    (hG : ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ ball (0 : ℂ) r, ‖GG (B n) (j n) x - x‖ ≤ ε) :
    ToId atTop (fun n => GG (B n) (j n)) ∧ PartB atTop B j ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (S : Set ℂ) (η : ℂ → ℂ), PartC atTop (fun n => B (φ n))
          (fun n => j (φ n)) S η :=
  identity_lemma (cuspLemmas hU) hS RM hp hμ hL hj hcl hG

end bridge

end MLC.Ident
