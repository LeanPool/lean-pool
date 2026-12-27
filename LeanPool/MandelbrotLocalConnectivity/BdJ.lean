/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdI
public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf
public import LeanPool.MandelbrotLocalConnectivity.FirstStep

/-! # The gluing of vector fields at the filled Julia set: `Ly.LinGlue`

`g : V' → V` quadratic-like, `0 ∈ K(g)`, `v` continuous off `K(g)` with `v(g z) = g'(z) v(z)` near
`K(g)`.
* `branch`: if `z, g z, …, gⁿ z = w` and the disk `D(w, r)` is in `V \ K`, there is a univalent
  inverse branch `S` of `gⁿ` on this disk, with `S(w) = z` and values off `K`: the critical value
  `g 0` is in `K`, so the square roots exist. And `v(z) r = v(w) S'(0)`, with `S` in the
  coordinate of the unit disk.
* `lin_bound`: `|v(z)| ≤ A dist(z, K)` near `K`. The first point `w` of the orbit outside a
  neighborhood of `K` is in a fixed compact set in `V \ K`, so `r` does not depend on `z`, and by
  Koebe's theorem `dist(z, K) ≥ |S'(0)| / 4`. The disk is away from `K`, so it does no harm that
  the critical orbit is in `K`.
* `linGlue`: with `v = Cω - α` and `glue`, `α` extends to an entire function of linear growth.
Only `0 ∈ K(g)` is used of the hypothesis `Cls y g V'`. -/

public section

open Set Filter Topology Metric MeasureTheory

noncomputable section
namespace MLC.Ly
open MLC.HC NoWanderingDomains

section
variable {g v : ℂ → ℂ} {V' V N : Set ℂ}

lemma notMem_Kf {z : ℂ} (hz : z ∈ V') (h : z ∉ Kf g V') : g z ∉ Kf g V' := fun h1 => h fun n => by
  rcases n with _ | n
  · exact hz
  · rw [Function.iterate_succ_apply]; exact h1 n

/-- inverse branches along an orbit off the filled Julia set, with the change of an invariant
vector field -/
lemma branch (hq : QL g V' V) (h0 : 0 ∈ Kf g V') (hNV : N ⊆ V') (hv : ∀ z ∈ N \ Kf g V', v (g z) =
    deriv g z * v z) {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : ball w r ⊆ V \ Kf g V') (n : ℕ) :
    ∀ z, z ∉ Kf g V' → (∀ k < n, g^[k] z ∈ N) → g^[n] z = w → ∃ S : ℂ → ℂ, DifferentiableOn ℂ S
        (ball 0 1) ∧ InjOn S (ball 0 1) ∧ S 0 = z ∧ (∀ t ∈ ball (0 : ℂ) 1, S t ∈ V \ Kf g V')
        ∧ v z * r = v w * deriv S 0 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  induction n with
  | zero =>
    rintro z - - rfl
    refine ⟨fun t => z + r * t, by fun_prop, fun a _ b _ h => mul_left_cancel₀ hr'
        (add_left_cancel h), by simp, fun t ht => hw ?_, ?_⟩
    · rw [mem_ball_iff_norm, Function.iterate_zero, id, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
    · have : HasDerivAt (fun t : ℂ => z + r * t) r 0 := by simpa using
        ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z
      rw [this.deriv]; rfl
  | succ n ih =>
    intro z hz hN hn
    have hzN : z ∈ N := hN 0 (Nat.succ_pos n)
    have hzV := hNV hzN
    obtain ⟨S, s1, s2, s3, s4, s5⟩ := ih (g z) (notMem_Kf hzV hz) (fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hN _ (Nat.succ_lt_succ hk))
        (by rw [← Function.iterate_succ_apply]; exact hn)
    obtain ⟨⟨ψ, φ, hψ, hφ, hψφ⟩, -, -⟩ := id hq
    obtain ⟨Φ, hΦd, hΦm, hΦl, hΦr⟩ := hφ.exists_inv
    -- the square root
    have q1 : DifferentiableOn ℂ (fun t => Φ (S t)) (ball 0 1) := hΦd.comp s1 fun t ht => (s4 t
        ht).1
    obtain ⟨σ, σ1, σ2⟩ := exists_sqrt' q1 fun t ht h => (s4 t ht).2 (by
      rw [← hΦr _ (s4 t ht).1, show Φ (S t) = 0 from h, hφ.zero]; exact Kf_maps h0)
    obtain ⟨t₀, ht₀, rfl⟩ : ∃ t ∈ ball (0 : ℂ) 1, ψ t = z := by rw [← hψ.image] at hzV; exact hzV
    have hsq : σ 0 ^ 2 = t₀ ^ 2 := by rw [σ2 0 h00, s3, hψφ t₀ ht₀, hΦl _ (sq_mem_ball ht₀)]
    obtain ⟨τ, τ1, τ2, τ3⟩ : ∃ τ : ℂ → ℂ, DifferentiableOn ℂ τ (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
        τ t ^ 2 = Φ (S t)) ∧ τ 0 = t₀ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact ⟨σ, σ1, σ2, h⟩
      · exact ⟨fun t => -σ t, σ1.neg, fun t ht => by rw [neg_sq, σ2 t ht],
          by change -σ 0 = t₀; rw [h, neg_neg]⟩
    have τm : ∀ t ∈ ball (0 : ℂ) 1, τ t ∈ ball (0 : ℂ) 1 := fun t ht => by
      have h1 := mem_ball_zero_iff.1 (hΦm (s4 t ht).1)
      rw [← τ2 t ht, norm_pow] at h1
      rw [mem_ball_zero_iff]; exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have hψV : ∀ t ∈ ball (0 : ℂ) 1, ψ (τ t) ∈ V' :=
      fun t ht => by rw [← hψ.image]; exact mem_image_of_mem _ (τm t ht)
    have hg : ∀ t ∈ ball (0 : ℂ) 1, g (ψ (τ t)) = S t := fun t ht => by rw [hψφ _ (τm t ht),
        τ2 t ht, hΦr _ (s4 t ht).1]
    have hd : DifferentiableOn ℂ (fun t => ψ (τ t)) (ball 0 1) := hψ.diff.comp τ1 τm
    refine ⟨fun t => ψ (τ t), hd, fun a ha b hb h => s2 ha hb ?_, by simp only [τ3],
        fun t ht => ⟨hq.subset (hψV t ht), fun h => (s4 t ht).2 ?_⟩, ?_⟩
    · rw [← hg a ha, ← hg b hb]; exact congrArg g h
    · rw [← hg t ht]; exact Kf_maps h
    · have e1 : HasDerivAt (fun t => ψ (τ t)) (deriv (fun t => ψ (τ t)) 0) 0 :=
        (hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have e2 : HasDerivAt g (deriv g (ψ t₀)) (ψ (τ 0)) := by rw [τ3]; exact
          (hq.diff.differentiableAt (hq.isOpen.mem_nhds hzV)).hasDerivAt
      have e3 : deriv S 0 = deriv g (ψ t₀) * deriv (fun t => ψ (τ t)) 0 := by
        rw [← (HasDerivAt.comp (h₂ := g) (h := fun t => ψ (τ t)) 0 e2 e1).deriv]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds h00] with t ht using (hg t ht).symm
      have e4 : deriv S 0 ≠ 0 := MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball s1 s2 h00
      rw [hv _ ⟨hzN, hz⟩, e3] at s5
      have e5 : deriv g (ψ t₀) ≠ 0 := fun h => e4 (by rw [e3, h, zero_mul])
      exact mul_left_cancel₀ e5 (by linear_combination s5)

/-- **An invariant vector field is `O(dist(z, K))` near the filled Julia set.** -/
theorem lin_bound (hq : QL g V' V) (h0 : 0 ∈ Kf g V') (hN : IsOpen N) (hKN : Kf g V' ⊆ N)
    (hNV : N ⊆ V') (hvc : ContinuousOn v (Kf g V')ᶜ) (hv : ∀ z ∈ N \ Kf g V', v (g z) =
    deriv g z * v z) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ z ∉ Kf g V', infDist z (Kf g V') < δ → ‖v z‖ ≤ A * infDist z (Kf
        g V') := by
  set K := Kf g V' with hK
  have hKc : IsCompact K := hq.isCompact_Kf
  have hne : K.Nonempty := ⟨0, h0⟩
  have hVo : IsOpen V := by obtain ⟨⟨ψ, φ, -, hφ, -⟩, -⟩ := id hq; exact isOpen_unif hφ
  obtain ⟨N₁, n1, n2, n3, n4⟩ := exists_open_between_and_isCompact_closure hKc hN hKN
  -- the first points outside `N₁`
  set E := g '' closure N₁ \ N₁ with hE
  have hEc : IsCompact E := (n4.image_of_continuousOn (hq.diff.continuousOn.mono (n3.trans
      hNV))).diff n1
  have hEV : E ⊆ V \ K := fun z hz => ⟨by obtain ⟨x, hx, rfl⟩ := hz.1; exact hq.mapsTo (hNV (n3
      hx)), fun h => hz.2 (n2 h)⟩
  obtain ⟨r, hr, hrE⟩ := hEc.exists_thickening_subset_open (hVo.sdiff hKc.isClosed) hEV
  obtain ⟨B, hB⟩ := hEc.exists_bound_of_continuousOn (hvc.mono fun z hz => (hEV hz).2)
  obtain ⟨δ, hδ, hδN⟩ := hKc.exists_thickening_subset_open n1 n2
  refine ⟨4 * |B| / r, δ, by positivity, hδ, fun z hz hzδ => ?_⟩
  have hzN : z ∈ N₁ := hδN ((mem_thickening_iff_infDist_lt hne).2 hzδ)
  have hex : ∃ n, g^[n] z ∉ N₁ := by
    by_contra h; push Not at h
    exact hz fun n => hNV (n3 (subset_closure (h n)))
  classical
  set n := Nat.find hex with hn
  have a1 : g^[n] z ∉ N₁ := Nat.find_spec hex
  have a2 : ∀ k < n, g^[k] z ∈ N₁ := fun k hk => not_not.1 (Nat.find_min hex hk)
  have a3 : g^[n] z ∈ E := by
    refine ⟨?_, a1⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => a1 (by rw [h]; exact
        hzN)
    rw [hm, Function.iterate_succ_apply']
    exact mem_image_of_mem _ (subset_closure (a2 m (by omega)))
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := branch hq h0 hNV hv hr ((ball_subset_thickening a3 r).trans
      hrE) n z hz (fun k hk => n3 (subset_closure (a2 k hk))) rfl
  have hk := MLC.Chart.Koebe.quarter_unit MLC.koebe s1 s2
  rw [s3] at hk
  have b1 : ‖deriv S 0‖ / 4 ≤ infDist z K := by
    refine (le_infDist hne).2 fun x hx => ?_
    by_contra h
    obtain ⟨t, ht, rfl⟩ := hk (mem_ball'.2 (not_le.1 h))
    exact (s4 t ht).2 hx
  have b2 : ‖v z‖ * r = ‖v (g^[n] z)‖ * ‖deriv S 0‖ := by
    rw [← norm_mul, ← s5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have b3 : ‖v (g^[n] z)‖ ≤ |B| := (hB _ a3).trans (le_abs_self B)
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, b2]
  calc ‖v (g^[n] z)‖ * ‖deriv S 0‖ ≤ |B| * (4 * infDist z K) := mul_le_mul b3 (by
      linarith) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by ring

end

/-- an entire function of linear growth is affine -/
lemma affine_of_growth {F : ℂ → ℂ} (hF : Differentiable ℂ F) {C : ℝ}
    (h : ∀ᶠ z in cocompact ℂ, ‖F z‖ ≤ C * ‖z‖) : ∃ a b : ℂ, ∀ z, F z = a * z + b :=
  by
  have hd : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.1
      ((Complex.differentiableOn_dslope univ_mem).2 hF.differentiableOn)
  have h1 : ∀ᶠ z in cocompact ℂ, ‖dslope F 0 z‖ ≤ C + ‖F 0‖ :=
    by
    filter_upwards [h, tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz hz1
    have hz0 : 0 < ‖z‖ := by linarith
    have hne : z ≠ 0 := norm_pos_iff.1 hz0
    rw [dslope_of_ne _ hne, slope_def_field, sub_zero, norm_div, div_le_iff₀ hz0]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_nonneg (F 0)]
  obtain ⟨t, ht, ht'⟩ := mem_cocompact.1 h1
  obtain ⟨B, hB⟩ := ht.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hb : Bornology.IsBounded (range (dslope F 0)) :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := max B (C + ‖F 0‖))).subset
      (by
        rintro _ ⟨z, rfl⟩
        rw [mem_closedBall_zero_iff]
        by_cases hz : z ∈ t
        · exact (hB z hz).trans (le_max_left _ _)
        · exact (ht' hz : _).trans (le_max_right _ _))
  refine ⟨dslope F 0 0, F 0, fun z => ?_⟩
  have h2 := sub_smul_dslope F 0 z
  rw [hd.apply_eq_apply_of_bounded hb z 0, smul_eq_mul, sub_zero] at h2
  linear_combination -h2

/-- **`LinGlue`** -/
theorem linGlue : LinGlue :=
  by
  intro y g α ω V' V N C R hq hc hN hKN hNV h1 h2 h3 h4 ha hg hv
  have hvc : ContinuousOn (fun z => cauchyTransform ω z - α z) (Kf g V')ᶜ :=
    (cau_cont h1 h2 h3).continuousOn.sub ha.continuousOn
  obtain ⟨A, δ, hA, hδ, hb⟩ := lin_bound hq hc.1 hN hKN hNV hvc hv
  obtain ⟨F, hF, he⟩ := glue hq.isCompact_Kf ⟨0, hc.1⟩ h1 h2 h3 h4 ha hA hδ hb
  obtain ⟨a, b, hab⟩ :=
    affine_of_growth hF (C := C)
      (by
        filter_upwards [hg, hq.isCompact_Kf.compl_mem_cocompact] with z hz hzK
        rwa [he z hzK])
  exact ⟨a, b, fun z hz => by rw [← he z hz, hab]⟩

end MLC.Ly
