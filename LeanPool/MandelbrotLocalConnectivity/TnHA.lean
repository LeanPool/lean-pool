/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnCB
public import LeanPool.MandelbrotLocalConnectivity.TnEE

/-! # The tuning data, package H, I: conjugacies that are tangent to the identity at infinity

Let `k` be a homeomorphism of the plane that conjugates `f_c` to `f_b`, holomorphic outside
`K(f_c)`, with `k z / z → 1` at infinity.
* `boett_uniq`: the Böttcher map of `f_c` is unique;
* `Cq.ray`: `k` maps the external ray of angle `θ` to the external ray of angle `θ`, with the same
  potential;
* `Cq.s4`: it maps the region `S_c` of a portrait to `S_b`;
* `Cq.co`: so `b` is in the copy if `c` is, and `Cq.kn`: `k` maps the little filled Julia set to
  the little filled Julia set. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnH
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.Tn
open MLC.Tun (Po Kn)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open MLC.FinOrb (Gr)
open MLC.Thurston (z)

variable {n : ℕ} {t t' : ℝ} {r c b : ℂ}

/-- **Uniqueness of the Böttcher map** -/
theorem boett_uniq {A B : ℂ → ℂ} (hA : DifferentiableOn ℂ A {w | 1 < ‖w‖})
    (hB : DifferentiableOn ℂ B {w | 1 < ‖w‖})
    (sA : ∀ w : ℂ, 1 < ‖w‖ → f c (A w) = A (w ^ 2))
    (sB : ∀ w : ℂ, 1 < ‖w‖ → f c (B w) = B (w ^ 2))
    (nA : Tendsto (fun w => A w / w) (Bornology.cobounded ℂ) (𝓝 1))
    (nB : Tendsto (fun w => B w / w) (Bornology.cobounded ℂ) (𝓝 1)) :
    EqOn A B {w | 1 < ‖w‖} :=
  by
  have e1 : ∀ᶠ w in Bornology.cobounded ℂ, ‖A w / w - 1‖ < 1 / 4 :=
    (nA.eventually (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).mono fun w hw => by
      rwa [dist_eq_norm] at hw
  have e2 : ∀ᶠ w in Bornology.cobounded ℂ, ‖B w / w - 1‖ < 1 / 4 :=
    (nB.eventually (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).mono fun w hw => by
      rwa [dist_eq_norm] at hw
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (e1.and e2)
  set S := max R 2 with hS
  have key : ∀ w : ℂ, S < ‖w‖ → ‖A w - w‖ ≤ ‖w‖ / 4 ∧ ‖B w - w‖ ≤ ‖w‖ / 4 := fun w hw =>
    by
    have h0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith [le_max_right R 2]
    obtain ⟨h1, h2⟩ := hR (x := w) (show R ≤ ‖w‖ from (le_max_left R 2).trans hw.le)
    have h3 : ∀ C : ℂ → ℂ, C w - w = (C w / w - 1) * w := fun C => by field_simp
    rw [h3 A, h3 B, norm_mul, norm_mul]
    constructor <;> nlinarith [norm_nonneg w]
  have hsq : ∀ w : ℂ, S < ‖w‖ → S < ‖w ^ 2‖ := fun w hw => by
    rw [norm_pow]
    nlinarith [le_max_right R 2]
  have ind : ∀ (m : ℕ) (w : ℂ), S < ‖w‖ → ‖A w - B w‖ ≤ (2 / 3) ^ m * ‖w‖ := fun m => by
    induction m with
    | zero =>
      intro w hw
      obtain ⟨h1, h2⟩ := key w hw
      have := norm_sub_le (A w - w) (B w - w)
      rw [sub_sub_sub_cancel_right] at this
      rw [pow_zero, one_mul]; linarith [norm_nonneg w]
    | succ m ih =>
      intro w hw
      have h1w : 1 < ‖w‖ := by linarith [le_max_right R 2]
      obtain ⟨h1, h2⟩ := key w hw
      have h3 := ih (w ^ 2) (hsq w hw)
      rw [← sA w h1w, ← sB w h1w,
        show f c (A w) - f c (B w) = (A w - B w) * (A w + B w) by simp only [f]; ring,
        norm_mul, norm_pow] at h3
      have h4 : 3 / 2 * ‖w‖ ≤ ‖A w + B w‖ :=
        by
        have h5 := norm_add_le (A w + B w) (-(A w - w) + -(B w - w))
        rw [show A w + B w + (-(A w - w) + -(B w - w)) = 2 * w by ring, norm_mul] at h5
        have h6 := norm_add_le (-(A w - w)) (-(B w - w))
        rw [norm_neg, norm_neg] at h6
        have h7 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h7] at h5; linarith
      have h8 : ‖A w - B w‖ * (3 / 2 * ‖w‖) ≤ (2 / 3) ^ m * ‖w‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans h3
      have hw0 : 0 < ‖w‖ := by linarith
      have h9 : ‖A w - B w‖ * (3 / 2) ≤ (2 / 3) ^ m * ‖w‖ :=
        le_of_mul_le_mul_right
          (by
            calc
              _ = ‖A w - B w‖ * (3 / 2 * ‖w‖) := by ring
              _ ≤ _ := h8
              _ = _ := by ring)
          hw0
      rw [pow_succ]; linarith
  have far : ∀ w : ℂ, S < ‖w‖ → A w = B w := fun w hw =>
    by
    have h1 : Tendsto (fun m : ℕ => ((2 : ℝ) / 3) ^ m * ‖w‖) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (2 : ℝ) / 3 < 1)).mul_const
          ‖w‖
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' h1 fun m => ind m w hw))
  have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hS2 : 2 ≤ S := le_max_right R 2
  have hp : ‖((S + 1 : ℝ) : ℂ)‖ = S + 1 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  refine
    (hA.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hB.analyticOnNhd ho)
      ArmWire.ext_preconn (z₀ := ((S + 1 : ℝ) : ℂ)) (by rw [mem_ofPred_eq, hp]; linarith) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show S < ‖((S + 1 : ℝ) : ℂ)‖ by rw [hp]; linarith)] with
    w hw using far w hw

/--
a conjugacy of `f_c` to `f_b`, holomorphic outside `K(f_c)` and tangent to the identity at infinity
-/
structure Cq (c b : ℂ) (k : ℂ ≃ₜ ℂ) : Prop where
  mem : c ∈ M
  mem' : b ∈ M
  zero : k 0 = 0
  dyn : ∀ z, k (f c z) = f b (k z)
  hol : DifferentiableOn ℂ k (FJ c)ᶜ
  inf : Tendsto (fun z => k z / z) (cocompact ℂ) (𝓝 1)

variable {k : ℂ ≃ₜ ℂ}

lemma Cq.yb (H : Cq c b k) {w : ℂ} (hw : 1 < ‖w‖) : k (Yb w c) = Yb w b :=
  by
  have B := Btt.boett H.mem; have B' := Btt.boett H.mem'
  have hoff : ∀ w : ℂ, 1 < ‖w‖ → Yb w c ∈ (FJ c)ᶜ := fun w hw h =>
    by
    have h1 := Str.Yb_pos H.mem hw
    rw [Str.FJ_eq] at h; exact h1.ne' h
  have hinf : Tendsto (fun w => Yb w c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    by
    have h1 : Tendsto (fun w => ‖Yb w c / w‖ * ‖w‖) (Bornology.cobounded ℂ) atTop :=
      Tendsto.pos_mul_atTop (C := 1) one_pos (by simpa using B.norm.norm)
        tendsto_norm_cobounded_atTop
    refine tendsto_norm_atTop_iff_cobounded.1 (h1.congr' ?_)
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with w hw
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  refine
    boett_uniq (c := b) (A := fun w => k (Yb w c)) (B := fun w => Yb w b)
      (H.hol.comp B.diff fun w hw => hoff w hw) B'.diff (fun w hw => ?_) B'.step ?_ B'.norm
      hw
  · show f b (k (Yb w c)) = k (Yb (w ^ 2) c)
    rw [← H.dyn, B.step w hw]
  · have h2 : Tendsto (fun w => k (Yb w c) / Yb w c) (Bornology.cobounded ℂ) (𝓝 1) :=
      (Metric.cobounded_eq_cocompact (α := ℂ) ▸ H.inf :
            Tendsto (fun z => k z / z) (Bornology.cobounded ℂ) (𝓝 1)).comp
        hinf
    have h3 := h2.mul B.norm
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hinf.eventually (Bornology.eventually_ne_cobounded (0 : ℂ))] with w hw
    exact div_mul_div_cancel₀ hw

/-- **rays go to rays** -/
lemma Cq.ray (H : Cq c b k) (θ : ℝ) {s : ℝ} (hs : 0 < s) : k (Rb c θ s) = Rb b θ s :=
  H.yb (Btt.ray_arg θ hs).1

lemma Cq.lands (H : Cq c b k) {θ : ℝ} {w : ℂ} (h : Lands Rb c θ w) : Lands Rb b θ (k w) :=
  ((k.continuous.tendsto w).comp h).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s hs using H.ray θ hs)

lemma Cq.ry (H : Cq c b k) {θ : ℝ} {w : ℂ} (h : Lands Rb c θ w) :
    k '' ry (Rb c) (ld c θ) θ = ry (Rb b) (ld b θ) θ :=
  by
  rw [ld_eq h, ld_eq (H.lands h), StarRot.ry, StarRot.ry, image_union, image_singleton,
    image_image]
  congr 1
  exact image_congr fun s hs => H.ray θ hs

/-- **the region `S_c` goes to `S_b`** -/
lemma Cq.s4 (H : Cq c b k) (P : Po n t t' r) (hw : c ∈ WP Phi t t' r)
    (hne : (S4 n t t' c).Nonempty) : k '' S4 n t t' c = S4 n t t' b :=
  by
  obtain ⟨y, y', α, U', U, e, D, -⟩ := data4 P H.mem hw
  have hE : k '' E4 n t t' c = E4 n t t' b := by
    rw [E4, E4, image_union, image_union, image_union, H.ry D.crit.land, H.ry D.crit.land',
      H.ry D.pull.land, H.ry D.pull.land']
  have hx : Rb c (t + (t' - t) / 2 ^ (n + 1)) 1 ∈ (E4 n t t' c)ᶜ :=
    connectedComponentIn_nonempty_iff.1 hne
  rw [S4, S4, ← hE, ← image_compl_eq k.bijective, ← H.ray _ one_pos]
  exact k.image_connectedComponentIn hx

lemma Cq.iter (H : Cq c b k) (m : ℕ) (x : ℂ) : k ((f c)^[m] x) = (f b)^[m] (k x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, H.dyn, Function.iterate_succ_apply]

lemma Cq.z (H : Cq c b k) (m : ℕ) : Thurston.z b m = k (Thurston.z c m) := by
  rw [Thurston.z, Thurston.z, H.iter, H.zero]

lemma s4_ne (P : Po n t t' r) (hc : c ∈ Tun.Co n t t' r) (hr : c ≠ r) : (S4 n t t' c).Nonempty :=
  closure_nonempty_iff.1 ⟨_, ((co_iff P hc.1 hr).1 hc).2 0⟩

/-- **the parameter of the image is in the copy** -/
theorem Cq.co (H : Cq c b k) (P : Po n t t' r) (hc : c ∈ Tun.Co n t t' r) (hr : c ≠ r)
    (hr' : b ≠ r) (hw : b ∈ WP Phi t t' r) : b ∈ Tun.Co n t t' r :=
  by
  obtain ⟨h1, h2⟩ := (co_iff P H.mem hr).1 hc
  refine (co_iff P H.mem' hr').2 ⟨hw, fun m => ?_⟩
  rw [H.z, ← H.s4 P h1 (s4_ne P hc hr), ← k.image_closure]
  exact mem_image_of_mem _ (h2 m)

/-- **the little filled Julia set goes to the little filled Julia set** -/
theorem Cq.kn (H : Cq c b k) (P : Po n t t' r) (hc : c ∈ Tun.Co n t t' r) (hr : c ≠ r)
    (hr' : b ≠ r) (hw : b ∈ WP Phi t t' r) : k '' Kn c n = Kn b n :=
  by
  have hs := H.s4 P (copy_wake P hc hr) (s4_ne P hc hr)
  have hF : k '' FJ c = FJ b := TnE.glob_img H.dyn
  have key : ∀ x, k x ∈ Kn b n ↔ x ∈ Kn c n := fun x =>
    by
    rw [kn_iff P (H.co P hc hr hr' hw) hr', kn_iff P hc hr]
    refine and_congr ?_ (forall_congr' fun m => ?_)
    · rw [← H.dyn]; change _ ∈ FJ b ↔ _ ∈ FJ c
      rw [← hF]; exact k.injective.mem_set_image
    · rw [← Function.iterate_mul, ← Function.iterate_mul, ← H.dyn, ← H.iter, ← hs, ←
        k.image_closure];
      exact k.injective.mem_set_image
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩; exact (key x).2 hx
  · exact fun hw =>
      ⟨k.symm w, (key _).1 (by rwa [k.apply_symm_apply]), k.apply_symm_apply w⟩

end MLC.TnH
