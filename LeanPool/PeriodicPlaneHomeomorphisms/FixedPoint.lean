/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import LeanPool.PeriodicPlaneHomeomorphisms.Newman

/-!
# Homeomorphisms of finite order of the plane have a fixed point

An orientation preserving homeomorphism `g ≠ 1` of finite order of `ℂ` has exactly one fixed point:
`existsUnique_fixed`. The uniqueness is `eq_one_of_two_fixed`.

For the existence, suppose that `g`, of prime order `p`, has no fixed point, and let `ζ` be a
primitive `p`-th root of `1`. There is a continuous function `f` with `f(g z) = ζ f(z)` and with
finitely many zeros in a large disc, at which the winding numbers are constant along the orbits
of `g`. A logarithm of `f` away from the zeros, summed on an orbit of `g`, shows that `ζ = 1`.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Complex Set Filter Topology Metric
open scoped Real

/-- A disc without a finite set of points is connected. -/
theorem isPreconnected_ball_sdiff (r : ℝ) (Z : Finset ℂ) :
    IsPreconnected (ball (0 : ℂ) r \ Z) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_sdiff]
    exact isPreconnected_empty
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have ht : e.target = ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  have hi : InjOn e univ := hs ▸ e.injOn
  have h1 : (e ⁻¹' Z).Finite := Z.finite_toSet.preimage (hi.mono (subset_univ _))
  have h2 : IsPreconnected (e ⁻¹' Z)ᶜ :=
    (h1.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
  have h3 : ball (0 : ℂ) r \ Z = e '' (e ⁻¹' Z)ᶜ := by
    ext w
    constructor
    · rintro ⟨hw, hw'⟩
      have h4 : e (e.symm w) = w := e.right_inv (ht.symm ▸ hw)
      exact ⟨e.symm w, fun h5 => hw' (by rwa [mem_preimage, h4] at h5), h4⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ht ▸ e.map_source (hs.symm ▸ mem_univ v), hv⟩
  rw [h3]
  refine h2.image _ (ContinuousOn.mono ?_ (subset_univ _))
  rw [← hs]
  exact e.continuousOn

/-- A continuous function whose zeros in a disc are in a finite set `Z` is
`∏_{z ∈ Z} (w - z)^{n_z} exp(l(w))` on the disc without `Z`, `n_z` being the winding number at `z`.
The set `Z` may have points outside of the disc. -/
theorem exists_prod_zpow_mul_exp_ball {R : ℝ} {f : ℂ → ℂ} (hf : Continuous f) {Z : Finset ℂ}
    (h0 : ∀ w ∈ ball (0 : ℂ) R, f w = 0 → w ∈ Z) {n : ℂ → ℤ}
    (hn : ∀ z ∈ Z, HasWindingNumber (𝓝[≠] z) z f (n z)) :
    ∃ l : ℂ → ℂ, ContinuousOn l (ball (0 : ℂ) R \ Z) ∧
      ∀ w ∈ ball (0 : ℂ) R \ (Z : Set ℂ), f w = (∏ z ∈ Z, (w - z) ^ n z) * exp (l w) := by
  classical
  let Z₁ := Z.filter (· ∈ ball (0 : ℂ) R)
  let Z₂ := Z.filter (· ∉ ball (0 : ℂ) R)
  have hUZ : ball (0 : ℂ) R \ (Z₁ : Set ℂ) = ball (0 : ℂ) R \ Z := by
    ext w
    simp only [Z₁, Finset.coe_filter, Set.mem_sdiff, mem_ofPred_eq, Finset.mem_coe]
    tauto
  obtain ⟨l₁, m1, m2⟩ := exists_prod_zpow_mul_exp isOpen_ball (convex_ball 0 R) n Z₁ f
    (fun z hz => (Finset.mem_filter.1 hz).2) hf.continuousOn
    (fun w hw h => by
      rw [hUZ] at hw
      exact hw.2 (h0 w hw.1 h)) fun z hz => hn z (Finset.mem_filter.1 hz).1
  have h2 : ∀ w ∈ ball (0 : ℂ) R, ∀ z ∈ Z₂, w - z ≠ 0 := fun w hw z hz h =>
    (Finset.mem_filter.1 hz).2 (sub_eq_zero.1 h ▸ hw)
  obtain ⟨l₂, m3, m4⟩ := exists_continuousOn_log isOpen_ball (convex_ball 0 R)
    (f := fun w => ∏ z ∈ Z₂, (w - z) ^ n z)
    (continuousOn_finsetProd _ fun z hz => ContinuousOn.zpow₀ (by fun_prop) _
      fun w hw => Or.inl (h2 w hw z hz))
    fun w hw => Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (h2 w hw z hz)
  rw [hUZ] at m1 m2
  refine ⟨fun w => l₁ w - l₂ w, m1.sub (m3.mono sdiff_subset), fun w hw => ?_⟩
  rw [m2 w hw, exp_sub, ← m4 w hw.1,
    ← Finset.prod_filter_mul_prod_filter_not Z (· ∈ ball (0 : ℂ) R), mul_assoc,
    mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (h2 w hw.1 z hz))]

/-- Let `g` be a homeomorphism with `g^p = 1`, and `μ z` a logarithm of
`w ↦ (g(w) - g(z)) / (w - z)`. The sum of the `μ (gᵏ z) (gᵏ w₀)`, for `k < p`, is an integral
multiple of `2πi`, which is the same for `z` and for `g(z)`. -/
theorem exists_int_orbit_sum {g : ℂ ≃ₜ ℂ} {p : ℕ} (hg : ∀ z, g^[p] z = z) {μ : ℂ → ℂ → ℂ}
    (hμ : ∀ z, ContinuousOn (μ z) {z}ᶜ)
    (hμ' : ∀ z, ∀ w ≠ z, g w - g z = (w - z) * exp (μ z w)) {Z : Finset ℂ}
    (hZg : ∀ z, g z ∈ Z ↔ z ∈ Z) {w₀ : ℂ} (hw₀Z : w₀ ∉ (Z : Set ℂ)) :
    ∃ C : ℂ → ℤ, (∀ z ∈ Z, ∑ k ∈ Finset.range p, μ (g^[k] z) (g^[k] w₀) = C z * (2 * π * I)) ∧
      ∀ z ∈ Z, C (g z) = C z := by
  let T (z w : ℂ) : ℂ := ∑ k ∈ Finset.range p, μ (g^[k] z) (g^[k] w)
  have hT1 : ∀ z w, w ≠ z → exp (T z w) = 1 := fun z w hw => by
    have h3 : ∀ k : ℕ, g^[k] w - g^[k] z =
        (w - z) * exp (∑ j ∈ Finset.range k, μ (g^[j] z) (g^[j] w)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hμ' _ _ ((g.injective.iterate k).ne hw), ih, Finset.sum_range_succ, exp_add, mul_assoc]
    have h4 := h3 p
    rw [hg, hg] at h4
    exact (mul_eq_left₀ (sub_ne_zero.2 hw)).1 h4.symm
  have hTc : ∀ z, ContinuousOn (T z) {z}ᶜ := fun z => continuousOn_finsetSum _ fun k _ =>
    (hμ _).comp (g.continuous.iterate k).continuousOn fun w hw => (g.injective.iterate k).ne hw
  have hTg : ∀ z w, T (g z) (g w) = T z w := fun z w => by
    have h3 := Finset.sum_range_succ (fun k => μ (g^[k] z) (g^[k] w)) p
    rw [Finset.sum_range_succ', hg, hg] at h3
    exact add_right_cancel h3
  have hTi : ∀ z ∈ Z, T (g z) w₀ = T z w₀ := fun z hz => by
    rw [← hTg z w₀]
    have hc : IsPreconnected ({g z}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (g z)).isPreconnected
    refine eq_of_exp_eq_const hc (hTc _) (hT1 _) (fun h => hw₀Z ?_)
      (g.injective.ne fun h => hw₀Z ?_)
    · rw [show w₀ = g z from h]
      exact (hZg z).2 hz
    · rwa [h]
  have h3 : ∀ z, ∃ m : ℤ, z ∈ Z → T z w₀ = m * (2 * π * I) := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (hT1 z w₀ fun h => hw₀Z (h ▸ hz))
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose C hC using h3
  refine ⟨C, hC, fun z hz => ?_⟩
  have h4 := hTi z hz
  rw [hC _ ((hZg z).2 hz), hC z hz] at h4
  exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero h4

/-- An orientation preserving homeomorphism of prime order has a fixed point. -/
theorem exists_fixed_of_prime {g : ℂ ≃ₜ ℂ} {p : ℕ} (hp : p.Prime) (hg : ∀ z, g^[p] z = z)
    (hd : degree g = 1) : ∃ z, g z = z := by
  by_contra! hfix
  have hp0 := hp.pos
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  have hprime : ∀ z k, 0 < k → k < p → g^[k] z ≠ z := fun z k hk hk' h => by
    have h1 := Function.IsPeriodicPt.gcd (f := g) (m := k) (n := p) h (hg z)
    rw [((Nat.coprime_of_lt_prime hk.ne' hk' hp).symm).gcd_eq_one] at h1
    exact hfix z h1
  let ζ : ℂ := exp (2 * π * I / p)
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_exp p hp0.ne'
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  -- the discs
  obtain ⟨r, hr⟩ :=
    (isCompact_orbitSet hp0 hg (isCompact_closedBall (0 : ℂ) 1)).isBounded.subset_ball 0
  obtain ⟨R', hR'⟩ := ((isCompact_closedBall (0 : ℂ) r).image g.continuous).isBounded.subset_ball 0
  let R := max r R'
  let U := ball (0 : ℂ) R
  have hrU : ball (0 : ℂ) r ⊆ U := ball_subset_ball (le_max_left _ _)
  have hgU : ∀ w ∈ ball (0 : ℂ) r, g w ∈ U := fun w hw =>
    ball_subset_ball (le_max_right _ _) (hR' ⟨w, ball_subset_closedBall hw, rfl⟩)
  let B := orbitSet g (closedBall 0 R)
  have hBc : IsCompact B := isCompact_orbitSet hp0 hg (isCompact_closedBall _ _)
  obtain ⟨f, k1, k2, k3, -, -⟩ := exists_finite_zeros (f := fun _ => 0) hp0 hg hprim.pow_eq_one hζ0
    continuous_const (fun _ => by simp) hBc.isClosed (fun z hz => (mem_orbitSet_iff hp0 hg).2 hz)
    (by simpa using hBc) fun z _ _ k hk hk' => hprime z k hk hk'
  -- the zeros
  let O := orbitSet g U
  have hOo : IsOpen O := isOpen_orbitSet isOpen_ball
  have hUO : U ⊆ O := subset_orbitSet _
  have hOB : O ⊆ B := fun z ⟨k, hk⟩ => ⟨k, ball_subset_closedBall hk⟩
  have hfin : {z ∈ O | f z = 0}.Finite := k3.subset fun z hz => ⟨hOB hz.1, hz.2⟩
  let Z := hfin.toFinset
  have hZ : ∀ z, z ∈ Z ↔ z ∈ O ∧ f z = 0 := fun z => by simp [Z]
  have hZg : ∀ z, g z ∈ Z ↔ z ∈ Z := fun z => by
    rw [hZ, hZ, mem_orbitSet_iff hp0 hg, k2, mul_eq_zero, or_iff_right hζ0]
  have hZgk : ∀ (k : ℕ) z, g^[k] z ∈ Z ↔ z ∈ Z := fun k => by
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih => exact fun z => (ih _).trans (hZg z)
  -- the winding numbers
  have h1 : ∀ z, ∃ n, z ∈ Z → HasWindingNumber (𝓝[≠] z) z f n := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨n, hn⟩ := exists_hasWindingNumber_nhdsNE (a := z) (f := f) (by
        have h2 : ∀ᶠ w in 𝓝[≠] z, w ∉ (Z : Set ℂ) \ {z} := by
          refine Eventually.filter_mono nhdsWithin_le_nhds ?_
          exact (Z.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
        have h3 : ∀ᶠ w in 𝓝[≠] z, w ∈ O :=
          Eventually.filter_mono nhdsWithin_le_nhds (hOo.mem_nhds ((hZ z).1 hz).1)
        filter_upwards [h2, h3, (isCircularFilter_nhdsNE z).ne] with w hw hw' hw''
        exact ⟨k1.continuousAt, fun h3 => hw ⟨(hZ w).2 ⟨hw', h3⟩, hw''⟩⟩)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose n hn using h1
  have hng : ∀ z ∈ Z, n (g z) = n z := fun z hz => by
    have h2 := (hn _ ((hZg z).2 hz)).comp_homeomorph hd
    have h3 := (hasWindingNumber_const hζ0).mul (isCircularFilter_nhdsNE z) (hn z hz)
    rw [zero_add] at h3
    exact h2.unique (isCircularFilter_nhdsNE z) (h3.congr (.of_forall fun w => (k2 w).symm))
  have hngk : ∀ (k : ℕ), ∀ z ∈ Z, n (g^[k] z) = n z := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => exact fun z hz => (ih _ ((hZg z).2 hz)).trans (hng z hz)
  -- the logarithm of `f`
  obtain ⟨l, hl, hl'⟩ := exists_prod_zpow_mul_exp_ball (R := R) k1
    (fun w hw h => (hZ w).2 ⟨hUO hw, h⟩) hn
  -- the logarithms of `g`
  have h2 := exists_mul_exp hd
  choose μ hμ hμ' using h2
  let S (w : ℂ) : ℂ := ∑ z ∈ Z, n z * μ z w
  have hS : ∀ w, w ∉ Z → ∏ z ∈ Z, (g w - z) ^ n z =
      (∏ z ∈ Z, (w - z) ^ n z) * exp (S w) := fun w hw => by
    have h3 : ∏ z ∈ Z, (g w - z) ^ n z = ∏ z ∈ Z, (g w - g z) ^ n z := by
      refine Finset.prod_nbij' g.symm g (fun z hz => (hZg _).1 (by simpa using hz))
        (fun z hz => (hZg z).2 hz) (fun z _ => by simp) (fun z _ => by simp) fun z hz => ?_
      have h4 := hng (g.symm z) ((hZg _).1 (by simpa using hz))
      rw [g.apply_symm_apply] at h4 ⊢
      rw [h4]
    rw [h3, exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [hμ' z w fun h => hw (h ▸ hz), mul_zpow, exp_intCast_mul]
  -- the constant `κ`
  let κ (w : ℂ) : ℂ := l (g w) - l w + S w
  have hκc : ContinuousOn κ (ball 0 r \ Z) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · exact hl.comp g.continuous.continuousOn fun w hw => ⟨hgU w hw.1, fun h => hw.2 ((hZg w).1 h)⟩
    · exact hl.mono (sdiff_subset_sdiff_left hrU)
    · refine continuousOn_finsetSum _ fun z hz => continuousOn_const.mul ((hμ z).mono ?_)
      intro w hw h
      have h3 : w = z := h
      exact hw.2 (by rw [h3]; exact hz)
  have hκ : ∀ w ∈ ball 0 r \ (Z : Set ℂ), exp (κ w) = ζ := fun w hw => by
    have h3 := hl' w ⟨hrU hw.1, hw.2⟩
    have h4 := hl' (g w) ⟨hgU w hw.1, fun h => hw.2 ((hZg w).1 h)⟩
    rw [k2, h3, hS w hw.2] at h4
    have h5 : ∏ z ∈ Z, (w - z) ^ n z ≠ 0 := Finset.prod_ne_zero_iff.2 fun z hz =>
      zpow_ne_zero _ (sub_ne_zero.2 fun h => hw.2 (h ▸ hz))
    rw [exp_add, exp_sub, div_mul_eq_mul_div, div_eq_iff (exp_ne_zero _)]
    exact mul_left_cancel₀ h5 (by linear_combination -h4)
  -- an orbit
  obtain ⟨w₀, hw₀, hw₀Z⟩ : ∃ w ∈ ball (0 : ℂ) 1, w ∉ (Z : Set ℂ) :=
    ((infinite_of_mem_nhds 0 (ball_mem_nhds 0 one_pos)).exists_notMem_finset Z)
  have horb : ∀ k : ℕ, g^[k] w₀ ∈ ball 0 r \ (Z : Set ℂ) := fun k => by
    refine ⟨hr ⟨p * k - k, ?_⟩, fun h => hw₀Z ((hZgk k w₀).1 h)⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp0),
      Function.iterate_mul, Function.iterate_fixed (hg w₀)]
    exact ball_subset_closedBall hw₀
  have hκ₀ : ∀ k : ℕ, κ (g^[k] w₀) = κ w₀ := fun k =>
    eq_of_exp_eq_const (isPreconnected_ball_sdiff r Z) hκc hκ (horb k) (horb 0)
  -- the sums on the orbits of the zeros
  obtain ⟨C, hC, hCg⟩ := exists_int_orbit_sum hg hμ hμ' hZg hw₀Z
  -- the sum of `κ` on the orbit
  have hsum : (p : ℂ) * κ w₀ = ∑ z ∈ Z, (n z * C z : ℂ) * (2 * π * I) := by
    have h4 : ∑ k ∈ Finset.range p, κ (g^[k] w₀) = p * κ w₀ := by
      rw [Finset.sum_congr rfl fun k _ => hκ₀ k]
      simp
    have h5 : ∑ k ∈ Finset.range p, (l (g (g^[k] w₀)) - l (g^[k] w₀)) = 0 := by
      have h6 := Finset.sum_range_sub (fun k => l (g^[k] w₀)) p
      simp only [Function.iterate_succ_apply', hg] at h6
      simpa using h6
    have h6 : ∀ k : ℕ, S (g^[k] w₀) = ∑ z ∈ Z, n z * μ (g^[k] z) (g^[k] w₀) := fun k => by
      obtain ⟨G, hG⟩ : ∃ G : ℂ ≃ₜ ℂ, ⇑G = g^[k] := ⟨g ^ k, coe_pow g k⟩
      simp only [S, ← hG]
      symm
      refine Finset.sum_nbij' G G.symm (fun z hz => by rw [hG]; exact (hZgk k z).2 hz)
        (fun z hz => (hZgk k _).1 (by rw [← hG]; simpa using hz)) (fun z _ => by simp)
        (fun z _ => by simp) fun z hz => ?_
      rw [hG, hngk k z hz]
    rw [← h4]
    simp only [κ]
    rw [Finset.sum_add_distrib, h5, zero_add, Finset.sum_congr rfl fun k _ => h6 k,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Finset.mul_sum, mul_assoc, ← hC z hz]
  obtain ⟨m, hm⟩ := dvd_sum_of_forall_ne hp Z (fun z hz => (hZg z).2 hz) (fun z _ => hg z)
    (fun z _ => hfix z) (fun z => n z * C z) fun z hz => by rw [hng z hz, hCg z hz]
  have h4 : κ w₀ = m * (2 * π * I) := by
    refine mul_left_cancel₀ hpc ?_
    rw [hsum, ← Finset.sum_mul]
    have h5 : ∑ z ∈ Z, (n z * C z : ℂ) = p * m := by exact_mod_cast hm
    rw [h5, mul_assoc]
  have h5 := hκ w₀ (horb 0)
  rw [h4, exp_int_mul_two_pi_mul_I] at h5
  exact hprim.ne_one hp.one_lt h5.symm

/-- An orientation preserving homeomorphism `g ≠ 1` of finite order of `ℂ` has exactly one fixed
point. -/
theorem existsUnique_fixed {g : ℂ ≃ₜ ℂ} (hg : IsOfFinOrder g) (hd : degree g = 1) (h1 : g ≠ 1) :
    ∃! z, g z = z := by
  refine existsUnique_of_exists_of_unique ?_ fun a x ha hx => by_contra fun hax =>
    h1 (eq_one_of_two_fixed hg hd (Ne.symm hax) ha hx)
  have hN := hg.orderOf_pos
  have hp := Nat.minFac_prime (orderOf_eq_one_iff.not.2 h1)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd (orderOf g)
  have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hN.ne' hq
  have hqN : q < orderOf g := by
    conv_rhs => rw [hq]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
  -- a power of `g` of prime order
  have hG : (g ^ q) ^ (orderOf g).minFac = 1 := by
    rw [← pow_mul, mul_comm, ← hq, pow_orderOf_eq_one]
  have hGd : degree (g ^ q) = 1 := by rw [map_pow, hd, one_pow]
  obtain ⟨x, hx⟩ := exists_fixed_of_prime hp (fun z => by rw [← coe_pow, hG]; rfl) hGd
  refine ⟨x, by_contra fun hgx => pow_ne_one_of_lt_orderOf hq0 hqN (eq_one_of_two_fixed
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hp.pos, hG⟩) hGd hgx hx ?_)⟩
  change (g ^ q * g) x = g x
  rw [← pow_succ, pow_succ']
  exact congrArg g hx

end LeanPool.PeriodicPlaneHomeomorphisms
