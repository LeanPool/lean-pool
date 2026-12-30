/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRA
public import LeanPool.MandelbrotLocalConnectivity.RayLA

/-!
# Dynamic rays for all parameters, II: existence

The ray of angle `θ` is continued below the critical point by pullback, together with a sector
`{|Im ζ| < κ Re ζ}` around it in the logarithm of the Böttcher coordinate.

* `SRay Y c θ κ s Ψ`: `Ψ` is the inverse of the logarithm of the Böttcher coordinate, continued to
  the part `Re ζ > s` of the sector around the ray of angle `θ`;
* `SRay.pull`: one step of the pullback, by a holomorphic square root on a convex set;
* `exists_sector`: it exists down to the potential `0`, if the sectors around the rays of angles
  `2^(k+1) θ` do not contain `c`;
* `def_of_ne`: **the ray of angle `θ` exists down to the potential `0`, if no angle `2^(k+1) θ` is
  the angle of `c`**; `def_iff`: and only then; `def_conn`: for a connected Julia set all rays
  exist;
* `sector_of_ne`: with a sector, if the angle `θ` is preperiodic.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.ParamRays
open MLC.Crossing (rayG)

/-! ## 1. Sectors -/

/-- the part `Re ζ > s` of the sector `|Im ζ| < κ Re ζ` -/
def Sec (κ s : ℝ) : Set ℂ := {ζ | s < ζ.re ∧ |ζ.im| < κ * ζ.re}

lemma sec_open (κ s : ℝ) : IsOpen (Sec κ s) := by
  have h1 : IsOpen {ζ : ℂ | s < ζ.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {ζ : ℂ | |ζ.im| < κ * ζ.re} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma sec_convex (κ s : ℝ) : Convex ℝ (Sec κ s) :=
  by
  intro x hx y hy a b ha hb hab
  have h1 := abs_lt.1 hx.2; have h2 := abs_lt.1 hy.2
  have hr : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have hi : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have key : ∀ u v u' v' : ℝ, u < u' → v < v' → a * u + b * v < a * u' + b * v' :=
    fun u v u' v' h h' => by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      rw [this]; linarith
    · have := mul_lt_mul_of_pos_left h ha'; have := mul_le_mul_of_nonneg_left h'.le hb;
      linarith
  refine ⟨?_, abs_lt.2 ⟨?_, ?_⟩⟩
  · rw [hr]; have h3 := key _ _ _ _ hx.1 hy.1
    rwa [← add_mul, hab, one_mul] at h3
  · rw [hr, hi]; have := key _ _ _ _ h1.1 h2.1; linarith
  · rw [hr, hi]; have := key _ _ _ _ h1.2 h2.2; linarith

lemma real_sec {κ s t : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (ht : s < t) : (t : ℂ) ∈ Sec κ s :=
  ⟨by rwa [ofReal_re], by rw [ofReal_im, ofReal_re, abs_zero]; exact mul_pos hκ (hs.trans_lt ht)⟩

lemma sec_mono {κ s s' : ℝ} (h : s ≤ s') : Sec κ s' ⊆ Sec κ s := fun _ hζ => ⟨h.trans_lt hζ.1, hζ.2⟩

lemma sec_two {κ s : ℝ} {ζ : ℂ} (h : ζ ∈ Sec κ (s / 2)) : 2 * ζ ∈ Sec κ s := by
  have hr : (2 * ζ).re = 2 * ζ.re := by simp
  have hi : (2 * ζ).im = 2 * ζ.im := by simp
  refine ⟨by rw [hr]; linarith [h.1], ?_⟩
  rw [hr, hi, abs_mul, abs_two]; linarith [h.2]

/-! ## 2. The Böttcher coordinate on a sector -/

variable {Y : ℂ → ℂ → ℂ} {c : ℂ} {θ κ s : ℝ} {Ψ : ℂ → ℂ}

/-- the inverse of the logarithm of the Böttcher coordinate, at the ray of angle `θ` -/
noncomputable def E (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ : ℝ) (ζ : ℂ) : ℂ := Y (exp (ζ + 2 * π * I * θ)) c

lemma E_re (θ : ℝ) (ζ : ℂ) : (ζ + 2 * π * I * θ : ℂ).re = ζ.re := by simp

lemma E_real (θ t : ℝ) : E Y c θ t = top Y c θ t := rfl

section
variable (hY : Boe Y)
include hY

lemma E_diff : DifferentiableOn ℂ (E Y c θ) {ζ | Gr c 0 < ζ.re} :=
  (hY.bot c).diff.comp (f := fun ζ : ℂ => ζ + 2 * π * I * θ) (by fun_prop) fun ζ hζ => by
    change Gr c 0 < (ζ + 2 * π * I * θ).re; rwa [E_re]

lemma E_gr {ζ : ℂ} (h : Gr c 0 < ζ.re) : Gr c (E Y c θ ζ) = ζ.re := by
  have := (hY.bot c).green (ζ + 2 * π * I * θ) (by rwa [E_re]); rwa [E_re] at this

lemma E_iter {ζ : ℂ} (h : Gr c 0 < ζ.re) (k : ℕ) :
    (f c)^[k] (E Y c θ ζ) = E Y c (2 ^ k * θ) (2 ^ k * ζ) :=
  by
  have h1 := (hY.bot c).iter (ζ := ζ + 2 * π * I * θ) (by rwa [E_re]) k
  rw [E, h1, E]; congr 2; push_cast; ring

lemma E_ne {ζ : ℂ} (h : Gr c 0 < ζ.re) (k : ℕ) : (f c)^[k] (E Y c θ ζ) ≠ 0 := fun e => by
  have h1 := Gr_iter c (E Y c θ ζ) k
  have h2 := Gr_nonneg c 0
  rw [e, E_gr hY h] at h1
  have h3 : ζ.re ≤ 2 ^ k * ζ.re := le_mul_of_one_le_left (h2.trans h.le) (one_le_pow₀ one_le_two)
  linarith

end

/--
**The Böttcher coordinate continued to a sector around the ray of angle `θ`**, on the potentials
above `s`.
-/
structure SRay (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ κ s : ℝ) (Ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Ψ (Sec κ s)
  dyn :
    ∀ ζ ∈ Sec κ s,
      ∀ k : ℕ, Gr c 0 < 2 ^ k * ζ.re → (f c)^[k] (Ψ ζ) = E Y c (2 ^ k * θ) (2 ^ k * ζ)
  ne : ∀ ζ ∈ Sec κ s, ∀ k : ℕ, (f c)^[k] (Ψ ζ) ≠ 0

lemma pow_re (k : ℕ) (ζ : ℂ) : ((2 : ℂ) ^ k * ζ).re = 2 ^ k * ζ.re := by
  have : ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [this, re_ofReal_mul]

namespace SRay

lemma top (h : SRay Y c θ κ s Ψ) {ζ : ℂ} (hζ : ζ ∈ Sec κ s) (h0 : Gr c 0 < ζ.re) :
    Ψ ζ = E Y c θ ζ := by
  have := h.dyn ζ hζ 0 (by simpa using h0)
  simpa using this

lemma mono (h : SRay Y c θ κ s Ψ) {s' : ℝ} (hs : s ≤ s') : SRay Y c θ κ s' Ψ :=
  ⟨h.diff.mono (sec_mono hs), fun ζ hζ => h.dyn ζ (sec_mono hs hζ), fun ζ hζ =>
    h.ne ζ (sec_mono hs hζ)⟩

lemma congr {Ψ' : ℂ → ℂ} (h : SRay Y c θ κ s Ψ) (e : EqOn Ψ' Ψ (Sec κ s)) :
    SRay Y c θ κ s Ψ' :=
  ⟨h.diff.congr e, fun ζ hζ => by rw [e hζ]; exact h.dyn ζ hζ, fun ζ hζ => by
    rw [e hζ]
    exact h.ne ζ hζ⟩

/-- the ray in the middle of the sector -/
lemma ray (h : SRay Y c θ κ s Ψ) (hκ : 0 < κ) (hs : 0 ≤ s) : DRay Y c θ s fun t => Ψ t where
  cont := h.diff.continuousOn.comp continuous_ofReal.continuousOn fun t ht => real_sec hκ hs ht
  dyn t ht k hk := by
    have h1 := h.dyn t (real_sec hκ hs ht) k (by rwa [ofReal_re])
    rw [h1, ← E_real]; push_cast; rfl
  ne t ht k := h.ne t (real_sec hκ hs ht) k

theorem uniq {Ψ' : ℂ → ℂ} (h : SRay Y c θ κ s Ψ) (h' : SRay Y c θ κ s Ψ') (hκ : 0 < κ)
    (hs : 0 ≤ s) : EqOn Ψ Ψ' (Sec κ s) :=
  by
  have hx : s < max s (Gr c 0) + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hx' : Gr c 0 < max s (Gr c 0) + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  have hm := real_sec hκ hs hx
  refine
    lift_unique (c := c) (sec_convex κ s).isPreconnected h.diff.continuousOn
      h'.diff.continuousOn (fun ζ hζ => ?_) hm
      (by rw [h.top hm (by rwa [ofReal_re]), h'.top hm (by rwa [ofReal_re])])
  obtain ⟨k, hk⟩ := exists_pow (hs.trans_lt hζ.1) (Gr c 0)
  refine ⟨k, fun i _ => h.ne ζ hζ i, ?_⟩
  have h1 : ∀ᶠ u : ℂ in 𝓝 ζ, Gr c 0 < 2 ^ k * u.re :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hk
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u h2 h3
  rw [h.dyn u h3 k h2, h'.dyn u h3 k h2]

variable (hY : Boe Y)
include hY

lemma above (θ κ : ℝ) : SRay Y c θ κ (Gr c 0) (E Y c θ) where
  diff := (E_diff hY).mono fun _ h => h.1
  dyn _ hζ k _ := E_iter hY hζ.1 k
  ne _ hζ k := E_ne hY hζ.1 k

/-- **One step of the pullback.** -/
theorem pull (h : SRay Y c (2 * θ) κ s Ψ) (hκ : 0 < κ) (hs : 0 ≤ s)
    (hc : ∀ ζ ∈ Sec κ (s / 2), Ψ (2 * ζ) ≠ c) : ∃ Ψ', SRay Y c θ κ (s / 2) Ψ' :=
  by
  have hd : DifferentiableOn ℂ (fun ζ => Ψ (2 * ζ) - c) (Sec κ (s / 2)) :=
    (h.diff.comp (by fun_prop) fun ζ hζ => sec_two hζ).sub_const c
  set t₀ : ℝ := max (s / 2) (Gr c 0) + 1 with ht₀
  have hx : s / 2 < t₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hx' : Gr c 0 < t₀ := (le_max_right _ _).trans_lt (lt_add_one _)
  have hm : (t₀ : ℂ) ∈ Sec κ (s / 2) := real_sec hκ (by linarith) hx
  have hscn : IsSimplyConnected (Sec κ (s / 2)) :=
    by
    have : ContractibleSpace (Sec κ (s / 2)) :=
      (sec_convex κ (s / 2)).contractibleSpace ⟨_, hm⟩
    exact inferInstanceAs (SimplyConnectedSpace (Sec κ (s / 2)))
  obtain ⟨L, hL, hLe⟩ :=
    RayL.exists_log (sec_open κ (s / 2)) hscn hd fun ζ hζ => sub_ne_zero.2 (hc ζ hζ)
  have hsq : ∀ ζ ∈ Sec κ (s / 2), exp (L ζ / 2) ^ 2 = Ψ (2 * ζ) - c := fun ζ hζ => by
    rw [← exp_natCast_mul, ← hLe ζ hζ]; congr 1; push_cast; ring
  have hEsq : ∀ ζ ∈ Sec κ (s / 2), Gr c 0 < ζ.re → E Y c θ ζ ^ 2 = Ψ (2 * ζ) - c :=
    fun ζ hζ h0 =>
    by
    have h1 : E Y c θ ζ ^ 2 + c = E Y c (2 ^ 1 * θ) (2 ^ 1 * ζ) := E_iter hY h0 1
    rw [pow_one, pow_one] at h1
    have h2 : (2 * ζ).re = 2 * ζ.re := by simp
    rw [h.top (sec_two hζ) (by rw [h2]; linarith [Gr_nonneg c 0]), ← h1]; ring
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ σ * exp (L t₀ / 2) = E Y c θ t₀ :=
    by
    have h1 : exp (L t₀ / 2) ^ 2 = E Y c θ t₀ ^ 2 := by
      rw [hsq _ hm, hEsq _ hm (by rwa [ofReal_re])]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact ⟨1, one_pow 2, by rw [h2, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h2]; ring⟩
  have hs1 : σ ≠ 0 := fun e => by rw [e] at hσ; norm_num at hσ
  let Ψ' : ℂ → ℂ := fun ζ => σ * exp (L ζ / 2)
  have hf : ∀ ζ ∈ Sec κ (s / 2), f c (Ψ' ζ) = Ψ (2 * ζ) := fun ζ hζ =>
    by
    change (σ * exp (L ζ / 2)) ^ 2 + c = _
    rw [mul_pow, hσ, hsq ζ hζ]; ring
  have hΨd : DifferentiableOn ℂ Ψ' (Sec κ (s / 2)) := ((hL.div_const 2).cexp).const_mul σ
  have hΨ0 : ∀ ζ, Ψ' ζ ≠ 0 := fun ζ => mul_ne_zero hs1 (exp_ne_zero _)
  have hsub : Sec κ (max (s / 2) (Gr c 0)) ⊆ Sec κ (s / 2) := sec_mono (le_max_left _ _)
  have htop : EqOn Ψ' (E Y c θ) (Sec κ (max (s / 2) (Gr c 0))) :=
    by
    refine
      lift_unique (c := c) (sec_convex _ _).isPreconnected (hΨd.continuousOn.mono hsub)
        ((E_diff hY).continuousOn.mono fun ζ hζ => (le_max_right _ _).trans_lt hζ.1)
        (fun ζ hζ => ⟨1, fun i hi => ?_, ?_⟩) (x₀ := (t₀ : ℂ))
        (real_sec hκ (le_max_of_le_left (by linarith)) (lt_add_one _)) hσ0
    · obtain rfl : i = 0 := by omega
      exact hΨ0 ζ
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : Gr c 0 < u.re := (le_max_right _ _).trans_lt hu.1
      change f c (Ψ' u) = E Y c θ u ^ 2 + c
      rw [hf u (hsub hu), hEsq u (hsub hu) hu0]; ring
  refine ⟨Ψ', hΨd, fun ζ hζ k hk => ?_, fun ζ hζ k => ?_⟩
  · cases k with
    | zero =>
      have h0 : Gr c 0 < ζ.re := by simpa using hk
      have := htop (⟨max_lt hζ.1 h0, hζ.2⟩ : ζ ∈ Sec κ _)
      simpa using this
    | succ k =>
      have h2 : (2 * ζ).re = 2 * ζ.re := by simp
      rw [Function.iterate_succ_apply, hf ζ hζ,
        h.dyn _ (sec_two hζ) k (by rw [h2, ← mul_assoc, ← pow_succ]; exact hk)]
      congr 1 <;> (rw [pow_succ]; ring)
  · cases k with
    | zero => exact hΨ0 ζ
    | succ k => rw [Function.iterate_succ_apply, hf ζ hζ]; exact h.ne _ (sec_two hζ) k

end SRay

/-! ## 3. Existence -/

/-- the sectors around the first `N` images of the ray of angle `θ` do not contain `c` -/
def Av (Y : ℂ → ℂ → ℂ) (c : ℂ) (κ θ : ℝ) (N : ℕ) : Prop :=
  ∀ k < N, ∀ ζ ∈ Sec κ 0, Gr c 0 < ζ.re → E Y c (2 ^ (k + 1) * θ) ζ ≠ c

lemma Av.two {N : ℕ} (h : Av Y c κ θ (N + 1)) : Av Y c κ (2 * θ) N := fun k hk ζ hζ h0 => by
  have := h (k + 1) (by omega) ζ hζ h0
  rwa [pow_succ, mul_assoc] at this

section
variable (hY : Boe Y)
include hY

lemma exists_level (hκ : 0 < κ) (N : ℕ) :
    ∀ θ : ℝ, Av Y c κ θ N → ∃ Ψ, SRay Y c θ κ (Gr c 0 / 2 ^ N) Ψ :=
  by
  have h0 := Gr_nonneg c 0
  induction N with
  | zero => exact fun θ _ => ⟨_, by rw [pow_zero, div_one]; exact SRay.above hY θ κ⟩
  | succ N ih =>
    intro θ h
    obtain ⟨Ψ, hΨ⟩ := ih (2 * θ) h.two
    rw [pow_succ, ← div_div]
    refine
      hΨ.pull hY hκ (by positivity) fun ζ hζ e =>
        ?_
          -- the point `c` has twice the potential of `0`
    have hz : 2 * ζ ∈ Sec κ (Gr c 0 / 2 ^ N) := sec_two hζ
    have hpos : 0 < (2 * ζ).re := lt_of_le_of_lt (by positivity) hz.1
    have h1 : Gr c c = 2 * Gr c 0 := by
      have := Gr_iter c 0 1
      rwa [pow_one, Function.iterate_one, show f c 0 = c by simp [f]] at this
    have h2 : Gr c (Ψ (2 * ζ)) = (2 * ζ).re :=
      by
      obtain ⟨k, hk⟩ := exists_pow hpos (Gr c 0)
      have h3 := Gr_iter c (Ψ (2 * ζ)) k
      rw [hΨ.dyn _ hz k hk, E_gr hY (by rwa [pow_re]), pow_re] at h3
      exact (mul_left_cancel₀ (by positivity) h3).symm
    have h3 : Gr c 0 < (2 * ζ).re := by
      rw [e, h1] at h2
      rcases h0.eq_or_lt with h4 | h4 <;> linarith
    refine h 0 (Nat.succ_pos _) (2 * ζ) (sec_mono (by positivity) hz) h3 ?_
    have h4 := hΨ.top hz h3
    rw [e] at h4
    rw [zero_add, pow_one]; exact h4.symm

/--
**Existence of the ray with a sector around it**, if the sectors around its images do not contain
`c`.
-/
theorem exists_sector (hκ : 0 < κ) (h : ∀ N, Av Y c κ θ N) : ∃ Ψ, SRay Y c θ κ 0 Ψ :=
  by
  have h0 := Gr_nonneg c 0
  choose P hP using fun N => exists_level hY hκ N θ (h N)
  have hlev : ∀ ζ : ℂ, 0 < ζ.re → ∃ N : ℕ, Gr c 0 / 2 ^ N < ζ.re := fun ζ hζ =>
    by
    obtain ⟨N, hN⟩ := exists_pow hζ (Gr c 0)
    exact ⟨N, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  have key :
    ∀ N N' : ℕ,
      ∀ ζ ∈ Sec κ (Gr c 0 / 2 ^ N), ζ ∈ Sec κ (Gr c 0 / 2 ^ N') → P N ζ = P N' ζ :=
    fun N N' ζ h1 h2 =>
    ((hP N).mono (le_max_left _ (Gr c 0 / 2 ^ N'))).uniq ((hP N').mono (le_max_right _ _))
      hκ (le_max_of_le_left (by positivity)) ⟨max_lt h1.1 h2.1, h1.2⟩
  classical
  let Ψ : ℂ → ℂ := fun ζ => if h : 0 < ζ.re then P (hlev ζ h).choose ζ else 0
  have hΨ : ∀ N : ℕ, EqOn Ψ (P N) (Sec κ (Gr c 0 / 2 ^ N)) := fun N ζ hζ =>
    by
    have hz : 0 < ζ.re := lt_of_le_of_lt (by positivity) hζ.1
    change (if h : 0 < ζ.re then P (hlev ζ h).choose ζ else 0) = _
    rw [dite_eq_left hz]
    exact key _ _ ζ ⟨(hlev ζ hz).choose_spec, hζ.2⟩ hζ
  have hS : ∀ N, SRay Y c θ κ (Gr c 0 / 2 ^ N) Ψ := fun N => (hP N).congr (hΨ N)
  refine ⟨Ψ, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩ <;>
    obtain ⟨N, hN⟩ := hlev ζ hζ.1
  · exact
      ((hS N).diff.differentiableAt
          ((sec_open _ _).mem_nhds ⟨hN, hζ.2⟩)).differentiableWithinAt
  · exact (hS N).dyn ζ ⟨hN, hζ.2⟩
  · exact (hS N).ne ζ ⟨hN, hζ.2⟩

/-- for a connected Julia set the whole half-plane is a sector -/
theorem sector_conn (h0 : Gr c 0 = 0) (θ κ : ℝ) : SRay Y c θ κ 0 (E Y c θ) := h0 ▸ SRay.above hY θ κ

/-- for a connected Julia set all rays exist -/
theorem def_conn (h0 : Gr c 0 = 0) (θ : ℝ) : Def Y c θ 0 := Def.above hY h0.le

/--
a small sector around the ray of angle `φ` does not contain `c`, if `φ` is not the angle of `c`
-/
lemma sec_avoid {g τ φ : ℝ} (hg : Gr c 0 < g) (hc : top Y c τ g = c)
    (h : ∀ m : ℤ, φ ≠ τ + m) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ ζ ∈ Sec κ 0, Gr c 0 < ζ.re → E Y c φ ζ ≠ c :=
  by
  have hd : 0 < |φ - τ - round (φ - τ)| :=
    abs_pos.2 fun e => h (round (φ - τ)) (by linarith)
  have h1 : ∀ᶠ κ in 𝓝 (0 : ℝ), κ * g < 2 * π * |φ - τ - round (φ - τ)| := (isOpen_lt (by fun_prop)
      continuous_const).mem_nhds (by
    change (0 : ℝ) * g < _; rw [zero_mul];
        exact mul_pos (by positivity : (0 : ℝ) < 2 * π) hd)
  filter_upwards [nhdsWithin_le_nhds h1] with κ hκ ζ hζ h0 e
  obtain ⟨m, hm⟩ :=
    (hY.bot c).inj (ζ + 2 * π * I * φ) (g + 2 * π * I * τ) (by rwa [E_re])
      (by rwa [E_re, ofReal_re]) (e.trans hc.symm)
  have h2 := congrArg re hm; have h3 := congrArg im hm
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat, intCast_re, intCast_im] at h2 h3
  have h4 : ζ.re = g := by linarith
  have h5 : ζ.im = -(2 * π * (φ - τ + m)) := by linarith
  have h6 := hζ.2
  rw [h4, h5, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h6
  have h7 := round_le (φ - τ) (-m)
  push_cast at h7
  rw [sub_neg_eq_add] at h7
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

/--
**Existence of rays for a disconnected Julia set.** If no angle `2^(k+1) θ` is the angle `τ` of
`c`, the ray of angle `θ` exists down to the potential `0`.
-/
theorem def_of_ne {g τ : ℝ} (hg : Gr c 0 < g) (hc : top Y c τ g = c)
    (h : ∀ (k : ℕ) (m : ℤ), 2 ^ (k + 1) * θ ≠ τ + m) : Def Y c θ 0 :=
  by
  have h0 := Gr_nonneg c 0
  refine Def.of_forall le_rfl fun s hs => ?_
  obtain ⟨N, hN⟩ := exists_pow hs (Gr c 0)
  have h1 :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      ∀ k ∈ Finset.range N, ∀ ζ ∈ Sec κ 0, Gr c 0 < ζ.re → E Y c (2 ^ (k + 1) * θ) ζ ≠ c :=
    (Filter.eventually_all_finset _).2 fun k _ => sec_avoid hY hg hc (h k)
  obtain ⟨κ, h2, hκ⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨Ψ, hΨ⟩ := exists_level hY hκ N θ fun k hk => h2 k (Finset.mem_range.2 hk)
  exact
    Def.mono ⟨_, hΨ.ray hκ (by positivity)⟩ (by rw [div_le_iff₀ (by positivity)]; linarith)

/-- **The rays that exist down to the potential `0`.** -/
theorem def_iff {g τ : ℝ} (hg : Gr c 0 < g) (hc : top Y c τ g = c) :
    Def Y c θ 0 ↔ ∀ (k : ℕ) (m : ℤ), 2 ^ (k + 1) * θ ≠ τ + m :=
  ⟨fun h k m e =>
    absurd (h.hit hg hc e) (by rw [mul_zero, not_le]; exact (Gr_nonneg c 0).trans_lt hg),
    def_of_ne hY hg hc⟩

/-- a ray with a preperiodic angle has a sector around it -/
theorem sector_of_ne {g τ : ℝ} (hg : Gr c 0 < g) (hc : top Y c τ g = c) {l n : ℕ}
    (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ (l + n) * θ = 2 ^ l * θ + m)
    (h : ∀ (k : ℕ) (m : ℤ), 2 ^ (k + 1) * θ ≠ τ + m) : ∃ κ > 0, ∃ Ψ, SRay Y c θ κ 0 Ψ :=
  by
  have h1 :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      ∀ k ∈ Finset.range (l + n),
        ∀ ζ ∈ Sec κ 0, Gr c 0 < ζ.re → E Y c (2 ^ (k + 1) * θ) ζ ≠ c :=
    (Filter.eventually_all_finset _).2 fun k _ => sec_avoid hY hg hc (h k)
  obtain ⟨κ, h2, hκ⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨m, hm⟩ := hθ
  have key : ∀ k : ℕ, ∀ ζ ∈ Sec κ 0, Gr c 0 < ζ.re → E Y c (2 ^ (k + 1) * θ) ζ ≠ c :=
    fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < l + n
      · exact h2 k (Finset.mem_range.2 hk)
      · intro ζ hζ h0
        have h3 := ih (k - n) (by omega) ζ hζ h0
        have e :
          (2 : ℝ) ^ (k + 1) * θ =
            2 ^ (k - n + 1) * θ + ((2 ^ (k - n + 1 - l) * m : ℤ) : ℝ) :=
          by
          have e1 : (2 : ℝ) ^ (k + 1) = 2 ^ (k - n + 1 - l) * 2 ^ (l + n) := by
            rw [← pow_add]; congr 1; omega
          have e2 : (2 : ℝ) ^ (k - n + 1) = 2 ^ (k - n + 1 - l) * 2 ^ l := by
            rw [← pow_add]; congr 1; omega
          rw [e1, e2, mul_assoc, hm]; push_cast; ring
        have e3 : E Y c (2 ^ (k + 1) * θ) ζ = E Y c (2 ^ (k - n + 1) * θ) ζ := by
          rw [e, E, E]; congr 1;
          exact exp_eq_exp_iff_exists_int.2 ⟨2 ^ (k - n + 1 - l) * m, by push_cast; ring⟩
        rwa [e3]
  exact ⟨κ, hκ, exists_sector hY hκ fun _ k _ => key k⟩

end

end MLC.DynR
