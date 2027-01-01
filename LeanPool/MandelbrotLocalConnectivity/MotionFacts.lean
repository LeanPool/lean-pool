/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.MovingC
public import LeanPool.MandelbrotLocalConnectivity.Transport33

/-!
# Lifts of holomorphic motions to the disk: moduli and coarse geometry

See [Jas26b, Lemma 7.1(a) and the proof of Lemma 7.2(a)].

* `motionModulus : Moving.MotionModulus`, from `Centers.MotionExt` and `Annul.RingQc`;
* `motionQI : Moving.MotionQI`, from the same two, `CoverFacts.PlaneUnif` and
  `Ident.RiemannMapping`.

All four hypotheses are ACCEPTED: `MotionExt` (dilatation at most `3` of a holomorphic motion at
half of the radius, Bers-Royden), `RingQc`
(quasi-invariance of the moduli of rings), `PlaneUnif` (uniformization of plane domains),
`RiemannMapping`. Everything else is proved here.

`HL H p p' h k` says that `h` is a homeomorphism of the disk that lifts `H`. For `motionModulus`
the round ring `{ρ < |u| < 1}` goes into a round ring
(`mod_out`). For `motionQI` the ring `𝔻 \ h {|u| ≤ 1 / 2}` has modulus bounded below (`ring_big`),
so its core curve is short in the hyperbolic metric
of the disk (`core_short`), and it winds around the continuum `h {|u| ≤ 1 / 2}`, which is
therefore small (`wind_ball`, `half`); the general bound follows
along a chain (`chain`, `coarse`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.MotionFacts
open MLC.CoverFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack MLC.Moving MLC.Pick

/-! ## 1. Lifts of homeomorphisms to the disk -/

/--
`h` is a homeomorphism of the disk, with inverse `k`, that lifts the homeomorphism `H` of the
plane through the locally injective holomorphic maps `p` and `p'`
-/
structure HL (H : ℂ ≃ₜ ℂ) (p p' h k : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ p (ball 0 1)
  d' : DifferentiableOn ℂ p' (ball 0 1)
  ne : ∀ u ∈ ball (0 : ℂ) 1, deriv p u ≠ 0
  ne' : ∀ u ∈ ball (0 : ℂ) 1, deriv p' u ≠ 0
  hc : ContinuousOn h (ball 0 1)
  hm : MapsTo h (ball 0 1) (ball 0 1)
  kc : ContinuousOn k (ball 0 1)
  km : MapsTo k (ball 0 1) (ball 0 1)
  kh : ∀ u ∈ ball (0 : ℂ) 1, k (h u) = u
  hk : ∀ u ∈ ball (0 : ℂ) 1, h (k u) = u
  eq : ∀ u ∈ ball (0 : ℂ) 1, p' (h u) = H (p u)

lemma phi_mem {a w : ℂ} (ha : ‖a‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) : φ a w ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (φ_lt ha (mem_ball_zero_iff.1 hw))

lemma phi_neg' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : φ a (φ (-a) z) = z := by
  have := φ_neg (a := -a) (by rwa [norm_neg]) hz; rwa [neg_neg] at this

lemma phi_self0 (a : ℂ) : φ (-a) 0 = a := by simp [φ]

lemma phi_d {a w : ℂ} (ha : ‖a‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) : deriv (φ a) w ≠ 0 :=
  MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (φ_diff ha) (fun u hu v hv h => by
    rw [← φ_neg ha (mem_ball_zero_iff.1 hu), h, φ_neg ha (mem_ball_zero_iff.1 hv)]) hw

lemma comp_d {g ψ : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (hg : DifferentiableOn ℂ g B) (hg' : ∀ w ∈ B, deriv g w ≠ 0)
    (hψ : DifferentiableOn ℂ ψ A) (hψ' : ∀ w ∈ A, deriv ψ w ≠ 0) (hm : MapsTo ψ A B) :
    ∀ w ∈ A, deriv (fun w => g (ψ w)) w ≠ 0 := fun w hw =>
  by
  have h1 :=
    (hg.differentiableAt (hB.mem_nhds (hm hw))).hasDerivAt.comp w
      (hψ.differentiableAt (hA.mem_nhds hw)).hasDerivAt
  have h2 : deriv (fun w => g (ψ w)) w = _ := h1.deriv
  rw [h2]; exact mul_ne_zero (hg' _ (hm hw)) (hψ' w hw)

namespace HL
variable {H : ℂ ≃ₜ ℂ} {p p' h k : ℂ → ℂ} (L : HL H p p' h k)
include L

lemma symm : HL H.symm p' p k h :=
  ⟨L.d', L.d, L.ne', L.ne, L.kc, L.km, L.hc, L.hm, L.hk, L.kh, fun v hv => by
    rw [← L.hk v hv, L.eq _ (L.km hv), L.hk v hv, H.symm_apply_apply]⟩

lemma inj : InjOn h (ball 0 1) := fun u hu v hv e => by rw [← L.kh u hu, e, L.kh v hv]

/-- change of the base points -/
lemma rebase {a : ℂ} (ha : ‖a‖ < 1) :
    HL H (fun w => p (φ (-a) w)) (fun w => p' (φ (-(h a)) w))
      (fun w => φ (h a) (h (φ (-a) w))) (fun w => φ a (k (φ (-(h a)) w))) :=
  by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hb : ‖h a‖ < 1 := mem_ball_zero_iff.1 (L.hm (mem_ball_zero_iff.2 ha))
  have hb' : ‖-h a‖ < 1 := by rwa [norm_neg]
  have m1 : MapsTo (φ (-a)) (ball 0 1) (ball 0 1) := fun w hw => phi_mem ha' hw
  have m2 : MapsTo (φ (-h a)) (ball 0 1) (ball 0 1) := fun w hw => phi_mem hb' hw
  refine
    ⟨L.d.comp (φ_diff ha') m1, L.d'.comp (φ_diff hb') m2,
      comp_d isOpen_ball isOpen_ball L.d L.ne (φ_diff ha') (fun w hw => phi_d ha' hw) m1,
      comp_d isOpen_ball isOpen_ball L.d' L.ne' (φ_diff hb') (fun w hw => phi_d hb' hw) m2,
      (φ_diff hb).continuousOn.comp (L.hc.comp (φ_diff ha').continuousOn m1) (L.hm.comp m1),
      fun w hw => phi_mem hb (L.hm (m1 hw)),
      (φ_diff ha).continuousOn.comp (L.kc.comp (φ_diff hb').continuousOn m2) (L.km.comp m2),
      fun w hw => phi_mem ha (L.km (m2 hw)), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have := mem_ball_zero_iff.1 (L.hm (m1 hw))
    rw [φ_neg hb this, L.kh _ (m1 hw), phi_neg' ha (mem_ball_zero_iff.1 hw)]
  · have := mem_ball_zero_iff.1 (L.km (m2 hw))
    rw [φ_neg ha this, L.hk _ (m2 hw), phi_neg' hb (mem_ball_zero_iff.1 hw)]
  · have := mem_ball_zero_iff.1 (L.hm (m1 hw))
    rw [φ_neg hb this, L.eq _ (m1 hw)]

end HL

/-! ## 2. `RingQc` in the coordinate of `Funnel.S` -/

lemma ringS (hRQ : RingQc) {κ : ℝ} {H : ℂ ≃ₜ ℂ} (hκ : 1 ≤ κ) (hH : Centers.Qc κ H) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {q q' G : ℂ → ℂ} (h1 : DifferentiableOn ℂ q (S a))
    (h2 : ∀ z ∈ S a, deriv q z ≠ 0) (h3 : ∀ z ∈ S a, q (z + 1) = q z)
    (h1' : DifferentiableOn ℂ q' (S b)) (h2' : ∀ z ∈ S b, deriv q' z ≠ 0)
    (h3' : ∀ z ∈ S b, q' (z + 1) = q' z) (hG : ContinuousOn G (S a)) (hGi : InjOn G (S a))
    (hGm : MapsTo G (S a) (S b)) (he : ∀ z ∈ S a, q' (G z) = H (q z)) {N : ℤ}
    (hN : N = 1 ∨ N = -1) (hGp : ∀ z ∈ S a, G (z + 1) = G z + N) : a ≤ κ * b :=
  by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set l : ℂ → ℂ := fun s => I * s / (2 * π) with hl
  have l1 : ∀ s, (l s).im = s.re / (2 * π) := fun s => by
    simp only [hl]
    rw [show I * s / (2 * π) = I * s / ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im];
    simp
  have l2 : ∀ m : ℝ, MapsTo l (vstrip (2 * π * m)) (S m) := fun m s hs =>
    by
    refine ⟨?_, ?_⟩ <;> rw [l1]
    · exact div_pos hs.1 (by positivity)
    · rw [div_lt_iff₀ (by positivity)]; linarith [hs.2]
  have l3 : ∀ s, l (s + 2 * π * I) + 1 = l s := fun s => by
    simp only [hl]
    field_simp
    linear_combination I_sq * (2 * π)
  have l4 : Differentiable ℂ l := by simp only [hl]; fun_prop
  have l5 : ∀ s, deriv l s ≠ 0 := fun s =>
    by
    have : HasDerivAt l (I * 1 / (2 * π)) s := ((hasDerivAt_id s).const_mul I).div_const _
    rw [this.deriv]; simp [hpc]
  have l6 : ∀ m : ℝ, ∀ s ∈ vstrip (2 * π * m), s + 2 * π * I ∈ vstrip (2 * π * m) :=
    fun m s hs => by
    change (s + 2 * π * I).re ∈ Ioo _ _
    have : (s + 2 * π * I).re = s.re := by simp
    rw [this]; exact hs
  have l7 : ∀ z, l (-(2 * π * I) * z) = z := fun z => by
    simp only [hl]
    field_simp
    linear_combination (-z) * I_sq
  have l8 : ∀ z ∈ S b, -(2 * π * I) * z ∈ vstrip (2 * π * b) := fun z hz =>
    by
    change (-(2 * π * I) * z).re ∈ Ioo _ _
    have : (-(2 * π * I) * z).re = 2 * π * z.im := by simp
    rw [this];
    exact ⟨mul_pos (by positivity) hz.1, mul_lt_mul_of_pos_left hz.2 (by positivity)⟩
  have hv : ∀ m, IsOpen (vstrip m) := fun m => isOpen_vstrip
  have hGs : ∀ s ∈ vstrip (2 * π * a), G (l (s + 2 * π * I)) = G (l s) - N := fun s hs =>
    by
    have := hGp _ (l2 a (l6 a s hs))
    rw [l3] at this; rw [this]; ring
  have :=
    hRQ κ H (2 * π * a) (2 * π * b) (fun s => q (l s)) (fun s => q' (l s))
      (fun s => -(2 * π * I) * G (l s)) hκ hH (by positivity) (by positivity)
      (h1.comp l4.differentiableOn (l2 a))
      (comp_d (hv _) (isOpen_S a) h1 h2 l4.differentiableOn (fun s _ => l5 s) (l2 a))
      (fun s hs => by rw [← l3 s, h3 _ (l2 a (l6 a s hs))])
      (h1'.comp l4.differentiableOn (l2 b))
      (comp_d (hv _) (isOpen_S b) h1' h2' l4.differentiableOn (fun s _ => l5 s) (l2 b))
      (fun s hs => by rw [← l3 s, h3' _ (l2 b (l6 b s hs))])
      (continuousOn_const.mul (hG.comp l4.continuous.continuousOn (l2 a)))
      (fun s hs s' hs' h =>
        by
        have h4 := hGi (l2 a hs) (l2 a hs') (mul_left_cancel₀ (neg_ne_zero.2 tpi) h)
        simp only [hl] at h4; field_simp at h4; exact h4)
      (fun s hs => l8 _ (hGm (l2 a hs))) (fun s hs => by rw [l7, he _ (l2 a hs)])
      (by
        rcases hN with rfl | rfl
        · left; intro s hs; rw [hGs s hs]; push_cast; ring
        · right; intro s hs; rw [hGs s hs]; push_cast; ring)
  have h5 : 2 * π * a ≤ 2 * π * (κ * b) := by linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

/-! ## 3. `MotionModulus` -/

lemma int_unit {m n : ℤ} (h : m * n = 1) : m = 1 ∨ m = -1 :=
  Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n h)

lemma exn (z : ℂ) : ‖ex (-z)‖ = Real.exp (-(2 * π * z.im)) := by rw [ex_norm]; congr 1; simp

lemma exn_mem {ρ : ℝ} (h0 : 0 < ρ) {z : ℂ} :
    (ρ < ‖ex (-z)‖ ∧ ‖ex (-z)‖ < 1) ↔ z ∈ S (Real.log (1 / ρ) / (2 * π)) :=
  by
  have hp : 0 < 2 * π := by positivity
  change _ ↔ 0 < z.im ∧ z.im < _
  rw [exn, Real.exp_lt_one_iff, ← Real.log_lt_iff_lt_exp h0, lt_div_iff₀ hp, one_div,
    Real.log_inv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨pos_of_mul_pos_right (by linarith) hp.le, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by have := mul_pos hp h1; linarith⟩

/-- the comparison of the rings `{ρ < |u| < 1}` and `{t < |v| < 1}` -/
theorem mod_out (hRQ : RingQc) {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k)
    (hQ : Centers.Qc 3 H) (h0 : h 0 = 0) {ρ t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t)
    (ht1 : t < 1)
    (hle : ∀ u : ℂ, ‖u‖ = ρ → t ≤ ‖h u‖) : Real.log (1 / ρ) ≤ 3 * Real.log (1 / t) := by
  have hp : 0 < 2 * π := by positivity
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  have hlog : ∀ r : ℝ, 0 < r → r < 1 → 0 < Real.log (1 / r) / (2 * π) := fun r h1 h2 => div_pos
      (Real.log_pos (by rw [lt_div_iff₀ h1]; linarith)) hp
  set a := Real.log (1 / ρ) / (2 * π) with ha
  set b := Real.log (1 / t) / (2 * π) with hb
  -- the ring goes into the ring
  have hin : ∀ u : ℂ, ρ < ‖u‖ → ‖u‖ < 1 → t < ‖h u‖ ∧ ‖h u‖ < 1 := fun u h1 h2 => by
    have hu : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
    have hv := mem_ball_zero_iff.1 (L.hm hu)
    refine ⟨?_, hv⟩
    by_contra! hc
    have hsm : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * h u ∈ ball (0 : ℂ) 1 := fun s hs => by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1]; nlinarith
          [norm_nonneg (h u), hs.2]
    have hc1 : ContinuousOn (fun s : ℝ => ‖k (s * h u)‖) (Icc 0 1) := (L.kc.comp (by fun_prop)
        hsm).norm
    obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc zero_le_one hc1 (show ρ ∈ Icc _ _ from
        ⟨by simp only [ofReal_zero, zero_mul, hk0, norm_zero]; exact hρ.le,
        by simp only [ofReal_one, one_mul]; rw [L.kh u hu]; exact h1.le⟩)
    have h3 := hle _ hsρ
    rw [L.hk _ (hsm s hs), norm_mul, norm_real, Real.norm_of_nonneg hs.1] at h3
    have h4 : s ≠ 1 := by rintro rfl; simp only [ofReal_one,
          one_mul] at hsρ; rw [L.kh u hu] at hsρ; linarith
    have h5 : s < 1 := lt_of_le_of_ne hs.2 h4
    nlinarith [mul_le_mul_of_nonneg_left hc hs.1, mul_lt_mul_of_pos_right h5 ht]
  have hin' : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 ∧ h (ex (-z)) ≠ 0 ∧ t < ‖h (ex (-z))‖ ∧ ‖h (ex
      (-z))‖ < 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := (exn_mem hρ).2 hz
    have h3 := hin _ h1 h2
    exact ⟨mem_ball_zero_iff.2 h2, norm_pos_iff.1 (ht.trans h3.1), h3⟩
  have hexc : Continuous fun z : ℂ => ex (-z) := ex_diff.continuous.comp continuous_neg
  -- the lift
  have hz₀ := mid_mem (hlog ρ hρ hρ1)
  have hhc : ContinuousOn (fun z => h (ex (-z))) (S a) := L.hc.comp hexc.continuousOn fun z hz =>
      (hin' z hz).1
  obtain ⟨G₀, g1, g2, -⟩ := ex_lift (convex_S a) hhc (fun z hz => (hin' z hz).2.1)
      hz₀ (ex_lo (hin' _ hz₀).2.1)
  set G : ℂ → ℂ := fun z => -G₀ z with hG
  have G1 : ContinuousOn G (S a) := g1.neg
  have G2 : ∀ z ∈ S a, ex (-G z) = h (ex (-z)) :=
    fun z hz => by simp only [hG, neg_neg]; exact g2 z hz
  have G3 : MapsTo G (S a) (S b) := fun z hz => (exn_mem ht).1 (by rw [G2 z hz]; exact (hin' z
      hz).2.2)
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by
    rw [← ex_add_one (-(z + 1))]
    congr 1
    ring
  -- a general remark on lifts
  have per : ∀ (c : ℝ), 0 < c → ∀ F : ℂ → ℂ, ContinuousOn F (S c) → (∀ z ∈ S c, ex (-F (z + 1)) =
      ex (-F z)) → ∃ N : ℤ, ∀ z ∈ S c, F (z + 1) = F z + N := fun c hc F hF h1 => by
    obtain ⟨N, hN⟩ := int_diff (convex_S c).isPreconnected (f := fun z => -F (z + 1)) (g :=
        fun z => -F z) (hF.comp (by fun_prop) fun z hz => add_one_mem hz).neg hF.neg h1 ⟨_,
        mid_mem hc⟩
    exact ⟨-N, fun z hz => by
      have := hN z hz
      beta_reduce at this
      push_cast
      linear_combination -this⟩
  obtain ⟨N, hN⟩ := per a (hlog ρ hρ hρ1) G G1 fun z hz => by rw [G2 _ (add_one_mem hz), G2 z hz,
      exn1]
  -- the inverse near the outer circle
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r := by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0,
        mem_closedBall_self hρ.le⟩ (L.hc.mono hsub).norm
    exact ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (mem_ball_zero_iff.1 (L.hm
        (hsub hu₀))) (by norm_num), fun u hu => le_max_of_le_left (hmax (mem_closedBall_zero_iff.2
        hu))⟩
  set c := Real.log (1 / r) / (2 * π) with hc
  have hkin : ∀ z ∈ S c, ex (-z) ∈ ball (0 : ℂ) 1 ∧ ρ < ‖k (ex (-z))‖ ∧ ‖k (ex (-z))‖ < 1 :=
      fun z hz => by
    obtain ⟨h1, h2⟩ := (exn_mem hr0).2 hz
    have h3 := mem_ball_zero_iff.2 h2
    refine ⟨h3, ?_, mem_ball_zero_iff.1 (L.km h3)⟩
    by_contra! h4
    have := hr _ h4
    rw [L.hk _ h3] at this; linarith
  have hz₁ := mid_mem (hlog r hr0 hr1)
  have hkne : ∀ z ∈ S c, k (ex (-z)) ≠ 0 := fun z hz => norm_pos_iff.1 (hρ.trans (hkin z hz).2.1)
  obtain ⟨B₀, b1, b2, -⟩ := ex_lift (convex_S c) (L.kc.comp hexc.continuousOn fun z hz => (hkin z
      hz).1) hkne hz₁ (ex_lo (hkne _ hz₁))
  set B : ℂ → ℂ := fun z => -B₀ z with hB
  have B1 : ContinuousOn B (S c) := b1.neg
  have B2 : ∀ z ∈ S c, ex (-B z) = k (ex (-z)) :=
    fun z hz => by simp only [hB, neg_neg]; exact b2 z hz
  have B3 : MapsTo B (S c) (S a) := fun z hz => (exn_mem hρ).1 (by rw [B2 z hz]; exact (hkin z
      hz).2)
  obtain ⟨N', hN'⟩ := per c (hlog r hr0 hr1) B B1 fun z hz => by rw [B2 _ (add_one_mem hz),
      B2 z hz, exn1]
  have hGn : ∀ z ∈ S a, ∀ n : ℤ, G (z + n) = G z + n * N := fun z hz n => per_int (f := G) (c :=
      N) hN hz n
  have hNN : N * N' = 1 := by
    obtain ⟨M, hM⟩ := int_diff (convex_S c).isPreconnected (f := fun z => -G (B z)) (g :=
        fun z => -z) (G1.comp B1 B3).neg continuousOn_neg (fun z hz => by
      rw [G2 _ (B3 hz), B2 z hz, L.hk _ (hkin z hz).1]) ⟨_, hz₁⟩
    have h1 := hM _ hz₁
    have h2 := hM _ (add_one_mem hz₁)
    beta_reduce at h1 h2
    rw [hN' _ hz₁, hGn _ (B3 hz₁)] at h2
    have h3 : ((N * N' : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast h3
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNN
  have Gi : InjOn G (S a) := fun z hz z' hz' h1 => by
    have h2 := congrArg (fun w => ex (-w)) h1
    beta_reduce at h2
    rw [G2 z hz, G2 z' hz'] at h2
    obtain ⟨n, hn⟩ := ex_eq.1 (L.inj (hin' z hz).1 (hin' z' hz').1 h2)
    have h3 : z' = z + (-n : ℤ) := by push_cast; linear_combination -hn
    rw [h3, hGn z hz] at h1
    have h4 : (((-n) * N : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast at h1 ⊢; linear_combination -h1
    have h5 : (-n) * N = 0 := by exact_mod_cast h4
    have h6 : -n = 0 := (mul_eq_zero.1 h5).resolve_right hN0
    rw [h3, h6]; simp
  have hexd : Differentiable ℂ fun z : ℂ => ex (-z) := ex_diff.comp differentiable_neg
  have hexd' : ∀ z, deriv (fun z : ℂ => ex (-z)) z ≠ 0 := fun z => by
    have := (ex_strict (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have h2 : deriv (fun z : ℂ => ex (-z)) z = _ := this.deriv
    rw [h2]; exact mul_ne_zero (ex_d _) (by norm_num)
  have mb : ∀ z ∈ S b, ex (-z) ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 ((exn_mem ht).2
      hz).2
  have ma : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 := fun z hz => (hin' z hz).1
  have key := ringS hRQ (by norm_num) hQ (hlog ρ hρ hρ1) (hlog t ht ht1) (q := fun z => π₁ (ex
      (-z))) (q' := fun z => π₂ (ex (-z))) (G := G)
    (L.d.comp hexd.differentiableOn ma) (comp_d (isOpen_S a) isOpen_ball L.d L.ne
        hexd.differentiableOn (fun z _ => hexd' z) ma) (fun z _ => by rw [exn1])
    (L.d'.comp hexd.differentiableOn mb) (comp_d (isOpen_S b) isOpen_ball L.d' L.ne'
        hexd.differentiableOn (fun z _ => hexd' z) mb) (fun z _ => by rw [exn1])
    G1 Gi G3 (fun z hz => by rw [G2 z hz, L.eq _ (ma z hz)]) (int_unit hNN) hN
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp] at key
  exact key

/-- the lift of a holomorphic motion is such a homeomorphism -/
lemma lifted (hE : Centers.MotionExt) {h : ℂ → ℂ} (hh : LiftedMotion h) :
    ∃ H π₁ π₂ k, HL H π₁ π₂ h k ∧ Centers.Qc 3 H ∧ h 0 = 0 :=
  by
  obtain ⟨M, W, s, α, α', π₁, π₂, -, hs, B, B', L⟩ := hh
  have hα : M.H s α = α' := by have := L.eq 0 zero_D; rw [L.zero, B.zero, B'.zero] at this; exact
    this.symm
  obtain ⟨k, K, e1, e2⟩ :=
    L.inverse B B'
      (fun z => by rw [mem_compl_iff, mem_compl_iff, (M.H s).injective.mem_set_image]) hα
  refine
    ⟨M.H s, π₁, π₂, k,
      ⟨B.diff, B'.diff, fun u hu => B.deriv_ne hu, fun u hu => B'.deriv_ne hu, L.cont,
        L.maps, K.cont, K.maps, e1, e2, L.eq⟩,
      ?_, L.zero⟩
  obtain ⟨F, f1, -, -, -, f2⟩ :=
    hE univ 0 1 (fun μ z => M.H μ z) one_pos (fun z _ => M.hol z)
      (fun μ _ => (M.H μ).injective.injOn) (fun z _ => M.start z)
  have h1 : F s = M.H s :=
    Homeomorph.ext fun z => f1 z trivial s (mem_ball_zero_iff.2 (by linarith))
  rw [← h1]; exact f2 s (by rw [sub_zero]; exact hs)

/--
**`Moving.MotionModulus`** from the dilatation of holomorphic motions [BR86] and the
quasi-invariance of moduli
-/
theorem motionModulus (hE : Centers.MotionExt) (hRQ : RingQc) : MotionModulus :=
  by
  intro h hh ρ t hρ hρ1 ht ht1
  obtain ⟨H, π₁, π₂, k, L, hQ, h0⟩ := lifted hE hh
  refine ⟨mod_out hRQ L hQ h0 hρ hρ1 ht ht1, fun hle => ?_⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  refine mod_out hRQ L.symm hQ.symm hk0 ht ht1 hρ hρ1 fun v hv => ?_
  by_contra! hc
  have hvb : v ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2
      (by linarith)
        -- the segment from `v` outwards leaves `h (ball ρ)` at a point of modulus more than `t`
  obtain ⟨r, hr1, hr2, hr⟩ : ∃ r : ℝ, t < r ∧ r < 1 ∧ ρ ≤ ‖k ((r / t : ℝ) * v)‖ :=
    by
    obtain ⟨r₀, h1, h2, h3⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r₀ :=
      by
      have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
      obtain ⟨u₀, hu₀, hmax⟩ :=
        (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩
          (L.hc.mono hsub).norm
      exact
        ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num),
          max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu =>
          le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
    have hm : max t r₀ < 1 := max_lt ht1 h2
    refine ⟨(max t r₀ + 1) / 2, by linarith [le_max_left t r₀], by linarith, ?_⟩
    set r := (max t r₀ + 1) / 2 with hr
    have hr0 : 0 < r := by linarith [le_max_left t r₀]
    have hn : ‖((r / t : ℝ) : ℂ) * v‖ = r := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hv]; field_simp
    by_contra! h4
    have h5 := h3 _ h4.le
    rw [L.hk _ (mem_ball_zero_iff.2 (by rw [hn, hr]; linarith)), hn] at h5
    linarith [le_max_right t r₀]
  have hsm : ∀ s ∈ Icc 1 (r / t), (s : ℂ) * v ∈ ball (0 : ℂ) 1 := fun s hs =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.1]),
      hv]
    have := hs.2
    rw [le_div_iff₀ ht] at this; linarith
  have h1rt : 1 ≤ r / t := by rw [le_div_iff₀ ht]; linarith
  obtain ⟨s, hs, hsρ⟩ :=
    intermediate_value_Icc h1rt (f := fun s : ℝ => ‖k (s * v)‖)
      (L.kc.comp (by fun_prop) hsm).norm
      (show ρ ∈ Icc _ _ from ⟨by simp only [ofReal_one, one_mul]; exact hc.le, hr⟩)
  have h3 := hle _ hsρ
  rw [L.hk _ (hsm s hs), norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.1]),
    hv] at h3
  have h4 : s ≠ 1 := by rintro rfl; simp only [ofReal_one, one_mul] at hsρ; linarith
  have h5 : 1 < s := lt_of_le_of_ne hs.1 h4.symm
  nlinarith


/-! ## 4. `MotionQI`

The image `K` of a closed disk `|u| ≤ ρ` is a continuum in the disk. The modulus of `𝔻 \ K` is at
least a third of that of the round annulus,
so the core curve of `𝔻 \ K` is short in the hyperbolic metric of the disk, by Schwarz-Pick; it
winds around all of `K`, so `K` has bounded diameter.
-/

lemma out_conn (r : ℝ) (hr : 0 < r) : IsPreconnected {v : ℂ | r < ‖v‖} :=
  by
  have hp : 0 < 2 * π := by positivity
  have h1 : {v : ℂ | r < ‖v‖} = ex '' {z : ℂ | Real.log r / (2 * π) < z.im} :=
    by
    ext v
    have h2 : ∀ z, r < ‖ex z‖ ↔ Real.log r / (2 * π) < z.im := fun z => by
      rw [ex_norm, ← Real.log_lt_iff_lt_exp hr, div_lt_iff₀ hp, mul_comm]
    constructor
    · intro hv
      have h0 : v ≠ 0 := norm_pos_iff.1 (hr.trans hv)
      exact ⟨lo v, (h2 _).1 (by rw [ex_lo h0]; exact hv), ex_lo h0⟩
    · rintro ⟨z, hz, rfl⟩; exact (h2 z).2 hz
  rw [h1]
  exact ((convex_halfSpace_im_gt _).isPreconnected).image _ ex_diff.continuous.continuousOn

/-- the punctured disk has degree `±1` over the punctured disk -/
lemma degree {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) (h0 : h 0 = 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (G₀ : ℂ → ℂ) (N : ℤ),
      ContinuousOn G₀ (S (Real.log (1 / ρ) / (2 * π))) ∧
        (∀ z ∈ S (Real.log (1 / ρ) / (2 * π)), ex (G₀ z) = h (ex (-z))) ∧
          (N = 1 ∨ N = -1) ∧ ∀ z ∈ S (Real.log (1 / ρ) / (2 * π)), G₀ (z + 1) = G₀ z + N :=
  by
  have hp : 0 < 2 * π := by positivity
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  have hlog : ∀ r : ℝ, 0 < r → r < 1 → 0 < Real.log (1 / r) / (2 * π) := fun r h1 h2 =>
    div_pos (Real.log_pos (by rw [lt_div_iff₀ h1]; linarith)) hp
  set a := Real.log (1 / ρ) / (2 * π) with ha
  have hin' : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 ∧ h (ex (-z)) ≠ 0 := fun z hz =>
    by
    have h2 := mem_ball_zero_iff.2 ((exn_mem hρ).2 hz).2
    exact ⟨h2, fun h3 => ex_ne (-z) (by rw [← L.kh _ h2, h3, hk0])⟩
  have hexc : Continuous fun z : ℂ => ex (-z) := ex_diff.continuous.comp continuous_neg
  have hz₀ := mid_mem (hlog ρ hρ hρ1)
  have hhc : ContinuousOn (fun z => h (ex (-z))) (S a) :=
    L.hc.comp hexc.continuousOn fun z hz => (hin' z hz).1
  obtain ⟨G₀, g1, g2, -⟩ :=
    ex_lift (convex_S a) hhc (fun z hz => (hin' z hz).2) hz₀ (ex_lo (hin' _ hz₀).2)
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by
    rw [← ex_add_one (-(z + 1))]
    congr 1
    ring
  have per :
    ∀ (c : ℝ),
      0 < c →
        ∀ F : ℂ → ℂ,
          ContinuousOn F (S c) →
            (∀ z ∈ S c, ex (F (z + 1)) = ex (F z)) →
              ∃ N : ℤ, ∀ z ∈ S c, F (z + 1) = F z + N :=
    fun c hc F hF h1 =>
    by
    obtain ⟨N, hN⟩ :=
      int_diff (convex_S c).isPreconnected (f := fun z => F (z + 1)) (g := fun z => F z)
        (hF.comp (by fun_prop) fun z hz => add_one_mem hz) hF h1 ⟨_, mid_mem hc⟩
    exact ⟨N, fun z hz => hN z hz⟩
  obtain ⟨N, hN⟩ :=
    per a (hlog ρ hρ hρ1) G₀ g1 fun z hz => by rw [g2 _ (add_one_mem hz), g2 z hz, exn1]
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r :=
    by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    obtain ⟨u₀, hu₀, hmax⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩
        (L.hc.mono hsub).norm
    exact
      ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num),
        max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu =>
        le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
  set c := Real.log (1 / r) / (2 * π) with hc
  have hkin : ∀ z ∈ S c, ex (-z) ∈ ball (0 : ℂ) 1 ∧ ρ < ‖k (ex (-z))‖ ∧ ‖k (ex (-z))‖ < 1 :=
    fun z hz => by
    obtain ⟨h1, h2⟩ := (exn_mem hr0).2 hz
    have h3 := mem_ball_zero_iff.2 h2
    refine ⟨h3, ?_, mem_ball_zero_iff.1 (L.km h3)⟩
    by_contra! h4
    have := hr _ h4
    rw [L.hk _ h3] at this; linarith
  have hz₁ := mid_mem (hlog r hr0 hr1)
  have hkne : ∀ z ∈ S c, k (ex (-z)) ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hρ.trans (hkin z hz).2.1)
  obtain ⟨B₀, b1, b2, -⟩ :=
    ex_lift (convex_S c) (L.kc.comp hexc.continuousOn fun z hz => (hkin z hz).1) hkne hz₁
      (ex_lo (hkne _ hz₁))
  set B : ℂ → ℂ := fun z => -B₀ z with hB
  have B1 : ContinuousOn B (S c) := b1.neg
  have B2 : ∀ z ∈ S c, ex (-B z) = k (ex (-z)) := fun z hz => by
    simp only [hB, neg_neg]
    exact b2 z hz
  have B3 : MapsTo B (S c) (S a) := fun z hz =>
    (exn_mem hρ).1 (by rw [B2 z hz]; exact (hkin z hz).2)
  obtain ⟨N', hN'⟩ :=
    per c (hlog r hr0 hr1) B₀ b1 fun z hz => by
      rw [b2 _ (add_one_mem hz), b2 z hz]
      change k (ex (-(z + 1))) = k (ex (-z))
      rw [exn1]
  have hNB : ∀ z ∈ S c, B (z + 1) = B z + (-N' : ℤ) := fun z hz => by
    simp only [hB]
    rw [hN' z hz]; push_cast; ring
  have hNN : N * N' = 1 :=
    by
    obtain ⟨M, hM⟩ :=
      int_diff (convex_S c).isPreconnected (f := fun z => G₀ (B z)) (g := fun z => -z)
        (g1.comp B1 B3) continuousOn_neg
        (fun z hz => by rw [g2 _ (B3 hz), B2 z hz, L.hk _ (hkin z hz).1]) ⟨_, hz₁⟩
    have h1 := hM _ hz₁
    have h2 := hM _ (add_one_mem hz₁)
    beta_reduce  at h1 h2
    rw [hNB _ hz₁, per_int (f := G₀) (c := N) hN (B3 hz₁), Int.cast_neg] at h2
    have h3 : ((N * N' : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast h3
  exact ⟨G₀, N, g1, g2, int_unit hNN, hN⟩

section Image
variable {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
include L hρ hρ1

omit hρ in
lemma img_sub : h '' closedBall 0 ρ ⊆ ball 0 1 := by
  rintro - ⟨u, hu, rfl⟩; exact L.hm (closedBall_subset_ball hρ1 hu)

omit hρ in
lemma img_compact : IsCompact (h '' closedBall 0 ρ) :=
  (isCompact_closedBall _ _).image_of_continuousOn (L.hc.mono (closedBall_subset_ball hρ1))

lemma img_conn : IsConnected (h '' closedBall 0 ρ) :=
  (((convex_closedBall (0 : ℂ) ρ).isConnected ⟨0, mem_closedBall_self hρ.le⟩)).image _
    (L.hc.mono (closedBall_subset_ball hρ1))

lemma img_nontrivial : (h '' closedBall 0 ρ).Nontrivial :=
  by
  have h1 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  have h2 : (ρ : ℂ) ∈ closedBall (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨h 0, ⟨0, h1, rfl⟩, h ρ, ⟨_, h2, rfl⟩, fun e => ?_⟩
  have := L.inj (closedBall_subset_ball hρ1 h1) (closedBall_subset_ball hρ1 h2) e
  exact hρ.ne (by exact_mod_cast this)

/-- the ring around the image -/
lemma ring_eq :
    (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ =
      (fun z => h (ex (-z))) '' S (Real.log (1 / ρ) / (2 * π)) :=
  by
  ext v
  constructor
  · intro hv
    rw [mem_compl_iff, mem_union, not_or] at hv
    have h1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (not_le.1 hv.2)
    have h2 := L.km h1
    have h3 : ρ < ‖k v‖ := by
      by_contra! hc; exact hv.1 ⟨k v, mem_closedBall_zero_iff.2 hc, L.hk v h1⟩
    have h4 : ex (-(-lo (k v))) = k v := by
      rw [neg_neg]
      exact ex_lo (norm_pos_iff.1 (hρ.trans h3))
    exact
      ⟨-lo (k v), (exn_mem hρ).1 (by rw [h4]; exact ⟨h3, mem_ball_zero_iff.1 h2⟩), by
        beta_reduce; rw [h4, L.hk v h1]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (exn_mem hρ).2 hz
    have h3 := mem_ball_zero_iff.2 h2
    rw [mem_compl_iff, mem_union, not_or]
    refine ⟨?_, not_le.2 (mem_ball_zero_iff.1 (L.hm h3))⟩
    rintro ⟨u, hu, e⟩
    have := L.inj (closedBall_subset_ball hρ1 hu) h3 e
    rw [mem_closedBall_zero_iff, this] at hu; linarith

omit L hρ1 in
lemma exn_ball {z : ℂ} (hz : z ∈ S (Real.log (1 / ρ) / (2 * π))) :
    ex (-z) ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 ((exn_mem hρ).2 hz).2

omit hρ1 in
lemma gc : ContinuousOn (fun z => h (ex (-z))) (S (Real.log (1 / ρ) / (2 * π))) :=
  L.hc.comp (ex_diff.continuous.comp continuous_neg).continuousOn fun _ hz => exn_ball hρ hz

omit L in
lemma apos : 0 < Real.log (1 / ρ) / (2 * π) :=
  div_pos (Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)) (by positivity)

lemma ring_conn : IsConnected (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ := by
  rw [ring_eq L hρ hρ1]
  exact ((convex_S _).isConnected ⟨_, mid_mem (apos hρ hρ1)⟩).image _ (gc L hρ)

lemma img_full : IsPreconnected (h '' closedBall 0 ρ)ᶜ :=
  by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r :=
    by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    obtain ⟨u₀, hu₀, hmax⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩
        (L.hc.mono hsub).norm
    exact
      ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num),
        max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu =>
        le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
  have hnr : ∀ v : ℂ, r < ‖v‖ → v ∉ h '' closedBall 0 ρ := by
    rintro - hv ⟨u, hu, rfl⟩; exact absurd (hr u (mem_closedBall_zero_iff.1 hu)) (not_le.2 hv)
  have h1 :
    (h '' closedBall 0 ρ)ᶜ =
      (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ ∪ {v : ℂ | r < ‖v‖} :=
    by
    ext v
    constructor
    · intro hv
      by_cases h2 : 1 ≤ ‖v‖
      · exact Or.inr (hr1.trans_le h2)
      · exact Or.inl (by rw [mem_compl_iff, mem_union, not_or]; exact ⟨hv, h2⟩)
    · rintro (hv | hv)
      · rw [mem_compl_iff, mem_union, not_or] at hv; exact hv.1
      · exact hnr v hv
  have h2 :
    (((1 + r) / 2 : ℝ) : ℂ) ∈
      (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ ∩ {v : ℂ | r < ‖v‖} :=
    by
    have hn : ‖(((1 + r) / 2 : ℝ) : ℂ)‖ = (1 + r) / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 : r < ‖(((1 + r) / 2 : ℝ) : ℂ)‖ := by rw [hn]; linarith
    refine ⟨?_, h3⟩
    rw [mem_compl_iff, mem_union, not_or]
    exact ⟨hnr _ h3, by rw [Set.mem_ofPred_eq, hn]; linarith⟩
  rw [h1]
  exact (ring_conn L hρ hρ1).isPreconnected.union _ h2.1 h2.2 (out_conn r hr0)

end Image

/-- a closed curve in a hyperbolic disk does not wind around the points outside the disk -/
lemma wind_ball {Γ : ℝ → ℂ} (hΓ : ContinuousOn Γ (Icc 0 1)) (h01 : Γ 0 = Γ 1) {c : ℂ}
    {r : ℝ} (hc : ‖c‖ < 1) (hr1 : r ≤ 1) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ t‖ < 1)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ c (Γ t)‖ < r) {q : ℂ} (hw : ArmLoop.wind Γ q ≠ 0) :
    ‖φ c q‖ < r := by
  by_contra! hq
  have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr0 : 0 < r := (norm_nonneg _).trans_lt (h2 0 h00)
  have hne : ∀ u ∈ ball (0 : ℂ) r, φ (-c) u - q ≠ 0 := fun u hu h =>
    by
    rw [← sub_eq_zero.1 h, phi_neg' hc (mem_ball_zero_iff.1 (hsub hu))] at hq
    exact absurd (mem_ball_zero_iff.1 hu) (not_lt.2 hq)
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  obtain ⟨F, f1, f2, -⟩ :=
    ex_lift (convex_ball (0 : ℂ) r)
      (((φ_diff hc').continuousOn.mono hsub).sub continuousOn_const) hne h0m
      (ex_lo (hne 0 h0m))
  have hm : MapsTo (fun t => φ c (Γ t)) (Icc 0 1) (ball 0 r) := fun t ht =>
    mem_ball_zero_iff.2 (h2 t ht)
  have h3 :=
    ArmLoop.wind_eq (J := Γ) (q := q) (L := fun t => -(2 * π * I) * F (φ c (Γ t)))
      (continuousOn_const.mul
        (f1.comp
          ((φ_diff hc).continuousOn.comp hΓ fun t ht => mem_ball_zero_iff.2 (h1 t ht)) hm))
      (fun t ht => by
        have := f2 _ (hm ht)
        change ex (F (φ c (Γ t))) = φ (-c) (φ c (Γ t)) - q at this
        rw [φ_neg hc (h1 t ht)] at this; exact this)
  beta_reduce  at h3
  rw [h01, sub_self] at h3
  exact hw ((mul_eq_zero.1 h3.symm).resolve_left tpi)

/-- the core curve of a thick strip in the disk is short -/
lemma core_short' {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hf : DifferentiableOn ℂ f (S m))
    (hfm : MapsTo f (S m) (ball 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ (f ((m / 2 : ℝ) * I)) (f ((m / 2 : ℝ) * I + t))‖ ≤
      (Real.exp (π / m) - 1) / (Real.exp (π / m) + 1) :=
  by
  have hz := mid_mem hm
  have hz' : ((m / 2 : ℝ) : ℂ) * I + t ∈ S m := by
    refine ⟨?_, ?_⟩ <;> simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;>
      linarith
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 :=
    φ_le (f := fun u => f (ds m u)) (hf.comp (ds_diff m) fun u hu => ds_mem hm hu)
      (fun z hz => mem_ball_zero_iff.1 (hfm (ds_mem hm (mem_ball_zero_iff.2 hz))))
      (mem_ball_zero_iff.1 (cs_mem hm hz')) (mem_ball_zero_iff.1 (cs_mem hm hz))
  beta_reduce  at h1
  rw [ds_cs hm hz', ds_cs hm hz] at h1
  have hI : exp (π * (((m / 2 : ℝ) : ℂ) * I) / m) = I := by
    rw [show (π * (((m / 2 : ℝ) : ℂ) * I) / m : ℂ) = π / 2 * I by push_cast; field_simp,
      exp_pi_div_two_mul_I]
  have e0 : cs m (((m / 2 : ℝ) : ℂ) * I) = 0 := by rw [cs, hI]; simp
  set x := Real.exp (π * t / m) with hx
  have hx1 : 1 ≤ x := Real.one_le_exp (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hm.le)
  have hx2 : x ≤ Real.exp (π / m) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, ht.2]) hm.le)
  have hIt : exp (π * (((m / 2 : ℝ) : ℂ) * I + t) / m) = x * I := by
    rw [show
        (π * (((m / 2 : ℝ) : ℂ) * I + t) / m : ℂ) =
          π * (((m / 2 : ℝ) : ℂ) * I) / m + ((π * t / m : ℝ) : ℂ)
        by push_cast; ring,
      exp_add, hI, ← ofReal_exp, mul_comm]
  have e1 : ‖cs m (((m / 2 : ℝ) : ℂ) * I + t)‖ = (x - 1) / (x + 1) := by
    rw [cs, hIt,
      show I * (x * I - I) / (x * I + I) = I * (((x - 1) / (x + 1) : ℝ) : ℂ)
        by
        have : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : x + 1 ≠ 0)
        have h3 : (x * I + I : ℂ) ≠ 0 := by rw [show (x * I + I
                : ℂ) = (x + 1) * I by ring]; exact mul_ne_zero this I_ne_zero
        push_cast; field_simp,
      norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  rw [e0, show ∀ w, φ 0 w = w by intro w; simp [φ], e1] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [Real.exp_pos (π / m)]

/-- the core curve of a strip in the disk is short -/
lemma core_short {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hf : DifferentiableOn ℂ f (S m))
    (hfm : MapsTo f (S m) (ball 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ (f ((m / 2 : ℝ) * I)) (f ((m / 2 : ℝ) * I + t))‖ <
      Real.exp (π / m) / (Real.exp (π / m) + 1) :=
  (core_short' hm hf hfm ht).trans_lt
    (div_lt_div_of_pos_right (sub_one_lt _) (by positivity))

/-- the ring around the image has at least a third of the modulus -/
theorem ring_big (hRQ : RingQc) {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k)
    (hQ : Centers.Qc 3 H) (h0 : h 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {P : ℂ → ℂ} {m : ℝ}
    (A : AC (h '' closedBall 0 ρ) (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ P m) :
    Real.log (1 / ρ) / (2 * π) ≤ 3 * m ∧ ∃ (F : ℂ → ℂ) (n : ℤ), n ≠ 0 ∧ ContinuousOn F (S m)
        ∧ (∀ z ∈ S m, ex (F z) = P z) ∧ ∀ z ∈ S m, F (z + 1) = F z + n := by
  obtain ⟨G₀, N, g1, g2, hN, g3⟩ := degree L h0 hρ hρ1
  have ha0 := apos hρ hρ1
  have hreq := ring_eq L hρ hρ1
  have hcont := gc L hρ
  have hball := fun z hz => exn_ball hρ (z := z) hz
  set a := Real.log (1 / ρ) / (2 * π) with ha
  set K := h '' closedBall 0 ρ with hK
  set Y := (K ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ with hY
  have hYb : ∀ v ∈ Y, v ∈ ball (0 : ℂ) 1 ∧ v ∉ K := fun v hv => by
    rw [hY, mem_compl_iff, mem_union, not_or] at hv
    exact ⟨mem_ball_zero_iff.2 (not_le.1 hv.2), hv.1⟩
  have h0K : (0 : ℂ) ∈ K := ⟨0, mem_closedBall_self hρ.le, h0⟩
  have hYne : ∀ v ∈ Y, v ≠ 0 := fun v hv h => (hYb v hv).2 (h ▸ h0K)
  have hgY : MapsTo (fun z => h (ex (-z))) (S a) Y := fun z hz => by rw [hreq]; exact ⟨z, hz, rfl⟩
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by
    rw [← ex_add_one (-(z + 1))]
    congr 1
    ring
  -- the logarithm of the covering
  have hz₁ := mid_mem A.h_pos
  obtain ⟨F, f1, f2, -⟩ := ex_lift (convex_S m) A.diff.continuousOn (fun z hz => hYne _ (A.maps
      hz)) hz₁ (ex_lo (hYne _ (A.maps hz₁)))
  obtain ⟨n, hn⟩ := int_diff (convex_S m).isPreconnected (f := fun z => F (z + 1)) (g := F)
      (f1.comp (by fun_prop) fun z hz => add_one_mem hz) f1
    (fun z hz => by rw [f2 _ (add_one_mem hz), f2 z hz, A.period z hz]) ⟨_, hz₁⟩
  -- a circle whose image is close to `K`
  obtain ⟨ε, hε, hinj⟩ := A.inj
  obtain ⟨O, hO, hKO, honto⟩ := A.onto (ε / 2) (by positivity)
  obtain ⟨w, hw, hwO⟩ : ∃ w ∈ S a, ∀ t : ℝ, h (ex (-(w + t))) ∈ O := by
    have h1 : IsOpen (ball (0 : ℂ) 1 ∩ h ⁻¹' O) := L.hc.isOpen_inter_preimage isOpen_ball hO
    obtain ⟨δ, hδ, h2⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_thickening_subset_open h1 fun u
        hu => ⟨closedBall_subset_ball hρ1 hu, hKO ⟨u, hu, rfl⟩⟩
    rw [thickening_closedBall hδ hρ.le] at h2
    set r := min (ρ + δ / 2) ((1 + ρ) / 2) with hr
    have hr1 : ρ < r := lt_min (by linarith) (by linarith)
    have hr2 : r < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hr3 : r < δ + ρ := (min_le_left _ _).trans_lt (by linarith)
    have hr0 : 0 < r := hρ.trans hr1
    have h3 : ex (-(-lo r)) = r := by rw [neg_neg]; exact ex_lo (by exact_mod_cast hr0.ne')
    have h4 : ∀ t : ℝ, ‖ex (-(-lo r + t))‖ = r := fun t => by
      have : (-lo r + (t : ℂ)).im = (-lo r).im := by simp
      rw [exn, this, ← exn, h3, norm_real, Real.norm_of_nonneg hr0.le]
    refine ⟨-lo r, (exn_mem hρ).1 ?_, fun t => (h2 (mem_ball_zero_iff.2 ?_)).2⟩
    · have := h4 0; rw [ofReal_zero, add_zero] at this; rw [this]; exact ⟨hr1, hr2⟩
    · rw [h4]; exact hr3
  have hwt : ∀ t : ℝ, w + t ∈ S a := fun t => ⟨by rw [show (w + (t : ℂ)).im = w.im by simp]; exact
      hw.1, by rw [show (w + (t : ℂ)).im = w.im by simp]; exact hw.2⟩
  have hw0 : h (ex (-w)) ∈ O := by have := hwO 0; rwa [ofReal_zero, add_zero] at this
  obtain ⟨z₀, hz₀, hz₀t, hz₀e⟩ := honto _ hw0 (hYb _ (hgY hw)).2
  obtain ⟨G, G1, G2, G3, G4⟩ := A.lift (S a) (convex_S a) _ hcont hgY w hw z₀ hz₀ hz₀e
  -- the lift of the circle stays low
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, (G (w + t)).im < ε / 2 := by
    by_contra! hcon
    obtain ⟨t, ht, hte⟩ := hcon
    have hc1 : ContinuousOn (fun t : ℝ => (G (w + t)).im) (Icc 0 1) :=
        continuous_im.comp_continuousOn (G1.comp (by fun_prop) fun t _ => hwt t)
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht.1 (hc1.mono hsub) (show ε / 2 ∈ Icc _ _ from
        ⟨by simp only [ofReal_zero, add_zero]; rw [G4]; exact hz₀t.le, hte⟩)
    beta_reduce at hse
    obtain ⟨z, hz, hzt, hze⟩ := honto _ (hwO s) (hYb _ (hgY (hwt s))).2
    obtain ⟨j, hj⟩ := hinj z hz _ (G2 (hwt s)) (by linarith) (by rw [hse]; linarith) (by rw [hze,
        G3 _ (hwt s)])
    have h5 := congrArg im hj
    rw [hse, add_im, intCast_im, add_zero] at h5; linarith
  obtain ⟨j, hj⟩ := hinj _ (G2 hw) _ (G2 (add_one_mem hw)) (by rw [G4]; linarith)
      (by have := hlow 1 (right_mem_Icc.2 zero_le_one); rw [ofReal_one] at this; linarith)
    (by rw [G3 _ hw, G3 _ (add_one_mem hw), exn1])
  have hGj : ∀ z ∈ S a, G (z + 1) = G z + j := by
    refine A.uniq (convex_S a).isPreconnected (f := fun z => G (z + 1)) (g := fun z => G z + j)
        (G1.comp (by fun_prop) fun z hz => add_one_mem hz) (G1.add continuousOn_const)
      (fun z hz => G2 (add_one_mem hz)) (fun z hz => ?_) hw hj
    rw [G3 _ (add_one_mem hz), exn1, ← G3 _ hz]
    have hper : P (G z + j) = P (G z) := by
      simpa using per_int (f := P) (c := 0) (fun z hz => by rw [add_zero]; exact A.period z hz)
        (G2 hz) j
    exact hper.symm
  -- degrees
  have hjn : j * n = N := by
    obtain ⟨M, hM⟩ := int_diff (convex_S a).isPreconnected (f := fun z => F (G z)) (g := G₀)
        (f1.comp G1 G2) g1 (fun z hz => by rw [f2 _ (G2 hz), G3 z hz, g2 z hz]) ⟨w, hw⟩
    have h1 := hM _ hw
    have h2 := hM _ (add_one_mem hw)
    beta_reduce at h1 h2
    rw [hGj _ hw, per_int (f := F) (c := n) hn (G2 hw), g3 _ hw] at h2
    have h3 : ((j * n : ℤ) : ℂ) = (N : ℂ) := by push_cast; linear_combination h2 - h1
    exact_mod_cast h3
  have hj1 : j = 1 ∨ j = -1 := by
    rcases hN with h | h
    · exact int_unit (hjn.trans h)
    · exact int_unit (n := -n) (by rw [mul_neg, hjn, h]; rfl)
  have hj0 : j ≠ 0 := by rcases hj1 with rfl | rfl <;> norm_num
  have hn0 : n ≠ 0 := by rintro rfl; rw [mul_zero] at hjn; rcases hN with h | h <;> omega
  refine ⟨?_, F, n, hn0, f1, f2, hn⟩
  have Gi : InjOn G (S a) := fun z hz z' hz' h1 => by
    have h2 := congrArg P h1
    rw [G3 z hz, G3 z' hz'] at h2
    obtain ⟨n, hn⟩ := ex_eq.1 (L.inj (hball z hz) (hball z' hz') h2)
    have h3 : z' = z + (-n : ℤ) := by push_cast; linear_combination -hn
    rw [h3, per_int (f := G) (c := j) hGj hz] at h1
    have h4 : (((-n) * j : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast at h1 ⊢; linear_combination -h1
    have h5 : (-n) * j = 0 := by exact_mod_cast h4
    have h6 : -n = 0 := (mul_eq_zero.1 h5).resolve_right hj0
    rw [h3, h6]; simp
  have hexd : Differentiable ℂ fun z : ℂ => ex (-z) := ex_diff.comp differentiable_neg
  have hexd' : ∀ z, deriv (fun z : ℂ => ex (-z)) z ≠ 0 := fun z => by
    have := (ex_strict (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have h2 : deriv (fun z : ℂ => ex (-z)) z = _ := this.deriv
    rw [h2]; exact mul_ne_zero (ex_d _) (by norm_num)
  have hPb : MapsTo P (S m) (ball 0 1) := fun z hz => (hYb _ (A.maps hz)).1
  exact ringS hRQ (by norm_num) hQ ha0 A.h_pos (q := fun z => π₁ (ex (-z))) (q' :=
      fun z => π₂ (P z)) (G := G)
    (L.d.comp hexd.differentiableOn hball) (comp_d (isOpen_S a) isOpen_ball L.d L.ne
        hexd.differentiableOn (fun z _ => hexd' z) hball) (fun z _ => by rw [exn1])
    (L.d'.comp A.diff hPb) (comp_d (isOpen_S m) isOpen_ball L.d' L.ne' A.diff A.deriv_ne hPb)
        (fun z hz => by rw [A.period z hz])
    G1 Gi G2 (fun z hz => by rw [G3 z hz, L.eq _ (hball z hz)]) hj1 hGj

/-- the radius of the hyperbolic disk that contains the image of `|u| ≤ 1 / 2` -/
noncomputable def R₀ : ℝ :=
  Real.exp (6 * π ^ 2 / Real.log 2) / (Real.exp (6 * π ^ 2 / Real.log 2) + 1)

lemma R₀_lt : R₀ < 1 := by rw [R₀, div_lt_one (by positivity)]; linarith
lemma R₀_pos : 0 < R₀ := by rw [R₀]; positivity

/-- the constant -/
noncomputable def C₀ : ℝ := 2 * Real.log ((1 + R₀) / (1 - R₀))

lemma C₀_nonneg : 0 ≤ C₀ := by
  have h1 := R₀_lt; have h2 := R₀_pos
  exact mul_nonneg zero_le_two (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))

/-- the image of the disk of radius `1 / 2` has bounded hyperbolic diameter -/
theorem half (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) {H : ℂ ≃ₜ ℂ}
    {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) (hQ : Centers.Qc 3 H) (h0 : h 0 = 0) {v : ℂ}
    (hv : ‖v‖ ≤ 1 / 2) : dD (h v) 0 ≤ C₀ :=
  by
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hKs := img_sub L hρ1
  obtain ⟨Φ, Θ, X⟩ :=
    extRiemann hRM _ (img_compact L hρ1) (img_conn L hρ hρ1) (img_full L hρ hρ1)
      (img_nontrivial L hρ hρ1)
  have hdis : Disjoint (h '' closedBall 0 (1 / 2)) {v : ℂ | 1 ≤ ‖v‖} :=
    Set.disjoint_left.2 fun v h1 h2 => absurd (mem_ball_zero_iff.1 (hKs h1)) (not_lt.2 h2)
  have hYb :
    ∀ v ∈ (h '' closedBall 0 (1 / 2) ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ,
      v ∈ ball (0 : ℂ) 1 ∧ v ∉ h '' closedBall 0 (1 / 2) :=
    fun v hv => by
    rw [mem_compl_iff, mem_union, not_or] at hv
    exact ⟨mem_ball_zero_iff.2 (not_le.1 hv.2), hv.1⟩
  obtain ⟨P, m, A⟩ :=
    exists_AC hU X (img_compact L hρ1) (img_nontrivial L hρ hρ1)
      (isClosed_le continuous_const continuous_norm) hdis (ring_conn L hρ hρ1)
      (isBounded_ball.subset fun v hv => (hYb v hv).1)
  obtain ⟨hm, F, n, hn, f1, f2, f3⟩ := ring_big hRQ L hQ h0 hρ hρ1 A
  have hm0 := A.h_pos
  have hPb : MapsTo P (S m) (ball 0 1) := fun z hz => (hYb _ (A.maps hz)).1
  have hr : Real.exp (π / m) / (Real.exp (π / m) + 1) ≤ R₀ :=
    by
    have h1 : π / m ≤ 6 * π ^ 2 / Real.log 2 :=
      by
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [show (1 / (1 / 2) : ℝ) = 2 by norm_num, div_le_iff₀ (by positivity)] at hm
      rw [div_le_div_iff₀ hm0 hl]; nlinarith [Real.pi_pos]
    have h2 := Real.exp_le_exp.2 h1
    rw [R₀, div_le_div_iff₀ (by positivity) (by positivity)];
    linarith
      -- the core curve
  set z₁ : ℂ := ((m / 2 : ℝ) : ℂ) * I with hz₁
  have hz : ∀ t : ℝ, z₁ + t ∈ S m := fun t => by
    refine ⟨?_, ?_⟩ <;>
        simp only [hz₁, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;>
      linarith
  have hz0 : z₁ ∈ S m := mid_mem hm0
  set Γ : ℝ → ℂ := fun t => P (z₁ + t) with hΓ
  have hΓc : ContinuousOn Γ (Icc 0 1) :=
    A.diff.continuousOn.comp (by fun_prop) fun t _ => hz t
  have hΓ1 : Γ 0 = Γ 1 := by simp only [hΓ, ofReal_zero, add_zero, ofReal_one]; exact (A.period _
      hz0).symm
  have hw0 : ArmLoop.wind Γ 0 ≠ 0 := fun h =>
    by
    have h3 :=
      ArmLoop.wind_eq (J := Γ) (q := 0) (L := fun t => -(2 * π * I) * F (z₁ + t))
        (continuousOn_const.mul (f1.comp (by fun_prop) fun t _ => hz t))
        (fun t _ => by rw [sub_zero]; exact f2 _ (hz t))
    beta_reduce  at h3
    rw [h, mul_zero, ofReal_one, ofReal_zero, add_zero, f3 _ hz0,
      show -(2 * π * I) * (F z₁ + n) - -(2 * π * I) * F z₁ = -(2 * π * I) * (n : ℂ) by
        ring] at h3
    exact hn (by exact_mod_cast (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 tpi))
  have hin : ∀ q ∈ h '' closedBall 0 (1 / 2), ‖φ (P z₁) q‖ < R₀ := fun q hq =>
    by
    refine
      wind_ball hΓc hΓ1 (mem_ball_zero_iff.1 (hPb hz0)) R₀_lt.le
        (fun t _ => mem_ball_zero_iff.1 (hPb (hz t)))
        (fun t ht => (core_short hm0 A.diff hPb ht).trans_le hr) ?_
    rw [ArmLoop.wind_const hΓc hΓ1 (img_conn L hρ hρ1).isPreconnected
        (fun q hq t _ e =>
          (hYb _ (A.maps (hz t))).2 (by rw [show P (z₁ + t) = q from e]; exact hq))
        hq
        (show (0 : ℂ) ∈ h '' closedBall 0 (1 / 2) from ⟨0, mem_closedBall_self hρ.le, h0⟩)]
    exact hw0
  have hvK : h v ∈ h '' closedBall 0 (1 / 2) := ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
  have h0K : (0 : ℂ) ∈ h '' closedBall 0 (1 / 2) := ⟨0, mem_closedBall_self hρ.le, h0⟩
  have hc := mem_ball_zero_iff.1 (hPb hz0)
  have hd : ∀ q ∈ h '' closedBall 0 (1 / 2), dD q (P z₁) ≤ Real.log ((1 + R₀) / (1 - R₀)) :=
    fun q hq => log_mono (norm_nonneg _) (hin q hq).le R₀_lt
  have h5 := dD_tri (mem_ball_zero_iff.1 (hKs hvK)) hc (by rw [norm_zero]; exact one_pos)
  have h6 := hd _ hvK
  have h7 := hd _ h0K
  rw [dD_comm] at h7
  rw [C₀]; linarith

/-- the bound along a chain -/
theorem chain (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) {H : ℂ ≃ₜ ℂ}
    {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) (hQ : Centers.Qc 3 H) :
    ∀ (n : ℕ) (u v : ℂ), ‖u‖ < 1 → ‖v‖ < 1 → E (φ u v) ≤ 3 ^ n → dD (h v) (h u) ≤ n * C₀ :=
  by
  -- one step
  have one : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → ‖φ u v‖ ≤ 1 / 2 → dD (h v) (h u) ≤ C₀ :=
    fun u v hu hv h1 =>
    by
    have h2 :=
      half hU hRM hRQ (L.rebase hu) hQ (by rw [phi_self0]; simp [φ]) h1
    beta_reduce  at h2
    rw [φ_neg hu hv] at h2
    have h3 : dD (φ (h u) (h v)) 0 = dD (h v) (h u) := dD_zero _
    rwa [h3] at h2
  intro n
  induction n with
  | zero =>
    intro u v hu hv h1
    have h2 := φ_lt hu hv
    rw [pow_zero, E, div_le_one (by linarith)] at h1
    have h3 : φ u v = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    have h4 : v = u := by have := φ_neg hu hv; rw [h3, phi_self0] at this; exact this.symm
    rw [h4]; simp [dD, φ]
  | succ n ih =>
    intro u v hu hv h1
    have hu' : ‖-u‖ < 1 := by rwa [norm_neg]
    set w := φ u v with hw
    have hw1 : ‖w‖ < 1 := φ_lt hu hv
    have hC := C₀_nonneg
    by_cases hs : ‖w‖ ≤ 1 / 2
    · have := one u v hu hv hs
      push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    push Not at hs
    set s := ‖w‖ with hsd
    set s' := (s - 1 / 2) / (1 - s / 2) with hs'
    have hd : 0 < 1 - s / 2 := by linarith
    have hs0 : 0 < s' := div_pos (by linarith) hd
    have hs1 : s' < s := by rw [hs', div_lt_iff₀ hd]; nlinarith
    set w' : ℂ := ((s' / s : ℝ) : ℂ) * w with hw'
    have hspos : 0 < s := by linarith
    have hwn : ‖w'‖ = s' := by
      rw [hw', norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← hsd]; field_simp
    have hw'1 : ‖w'‖ < 1 := by rw [hwn]; linarith
    have e1 : φ u (φ (-u) w') = w' := phi_neg' hu hw'1
    have h2 :=
      ih u (φ (-u) w') hu (φ_lt hu' hw'1)
        (by
          rw [e1, E, hwn]
          rw [E, div_le_iff₀ (by linarith)] at h1
          have e2 : (1 + s') / (1 - s') = (1 + s) / (1 - s) / 3 :=
            by
            have h9 : s' * (1 - s / 2) = s - 1 / 2 := by rw [hs']; exact div_mul_cancel₀ _ hd.ne'
            rw [div_div, div_eq_div_iff (by linarith) (by nlinarith)]
            linear_combination 4 * h9
          rw [e2, div_div, div_le_iff₀ (by linarith)]
          rw [pow_succ] at h1; linarith)
    have h3 : ‖φ (φ (-u) w') v‖ ≤ 1 / 2 :=
      by
      have e3 := φ_inv (a := u) hu hv (φ_lt hu' hw'1)
      rw [e1, ← hw] at e3
      have e4 : w = φ u v := hw
      rw [← e3, φ, norm_div]
      have h4 : conj w' * w = ((s' * s : ℝ) : ℂ) := by
        rw [hw', map_mul, conj_ofReal, mul_assoc, conj_mul', ← hsd]; push_cast; field_simp
      have h5 : ‖w - w'‖ = s - s' := by
        rw [hw',
          show w - ((s' / s : ℝ) : ℂ) * w = ((1 - s' / s : ℝ) : ℂ) * w by push_cast; ring,
          norm_mul, norm_real,
          Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hspos]; exact hs1.le), ← hsd,
          sub_mul, one_mul, div_mul_cancel₀ _ hspos.ne']
      have h6 : ‖1 - conj w' * w‖ = 1 - s' * s := by
        rw [h4,
          show (1 : ℂ) - ((s' * s : ℝ) : ℂ) = ((1 - s' * s : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_of_nonneg (by nlinarith)]
      rw [h5, h6, div_le_div_iff₀ (by nlinarith) (by norm_num)]
      have h7 : s' * (1 - s / 2) = s - 1 / 2 := by rw [hs']; exact div_mul_cancel₀ _ hd.ne'
      nlinarith
    have h4 := one _ v (φ_lt hu' hw'1) hv h3
    have m1 : ∀ x : ℂ, ‖x‖ < 1 → ‖h x‖ < 1 := fun x hx =>
      mem_ball_zero_iff.1 (L.hm (mem_ball_zero_iff.2 hx))
    have h5 := dD_tri (m1 v hv) (m1 _ (φ_lt hu' hw'1)) (m1 u hu)
    push_cast; linarith

theorem coarse (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) {H : ℂ ≃ₜ ℂ}
    {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) (hQ : Centers.Qc 3 H) {u v : ℂ} (hu : ‖u‖ < 1)
    (hv : ‖v‖ < 1) : dD (h u) (h v) ≤ C₀ * (1 + dD u v) :=
  by
  have h0 := dD_nonneg hu hv
  have h1 : dD u v = Real.log (E (φ v u)) := rfl
  have hE := E_pos (φ_lt hv hu)
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 :=
    chain hU hRM hRQ L hQ ⌈dD u v⌉₊ v u hv hu
      (by
        rw [← Real.log_le_log_iff hE (by positivity), ← h1, Real.log_pow]
        have := Nat.le_ceil (dD u v)
        nlinarith)
  refine h2.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one h0]) C₀_nonneg

/-- **`Moving.MotionQI`** -/
theorem motionQI (hE : Centers.MotionExt) (hRQ : RingQc) (hU : PlaneUnif)
    (hRM : Ident.RiemannMapping) : MotionQI :=
  by
  refine ⟨max 1 C₀, le_max_left _ _, fun h hh u hu v hv => ?_⟩
  obtain ⟨H, π₁, π₂, k, L, hQ, -⟩ := lifted hE hh
  have up : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → C₀ * (1 + dD x y) ≤ max 1 C₀ * (1 + dD x y) :=
    fun x y hx hy =>
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [dD_nonneg hx hy])
  have hu' := mem_ball_zero_iff.1 hu
  have hv' := mem_ball_zero_iff.1 hv
  have mu := mem_ball_zero_iff.1 (L.hm hu)
  have mv := mem_ball_zero_iff.1 (L.hm hv)
  refine ⟨(coarse hU hRM hRQ L hQ hu' hv').trans (up _ _ hu' hv'), ?_⟩
  have := coarse hU hRM hRQ L.symm hQ.symm mu mv
  rw [L.kh u hu, L.kh v hv] at this
  exact this.trans (up _ _ mu mv)

end MLC.MotionFacts
