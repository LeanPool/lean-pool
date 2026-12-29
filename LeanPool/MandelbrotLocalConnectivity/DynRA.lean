/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverF
public import LeanPool.MandelbrotLocalConnectivity.RecordWire

/-!
# Dynamic rays for all parameters, I: definition and uniqueness

`Y` is a Böttcher family (`RecordWire.Boe Y`): `Y w c` is defined for `log |w| > Gr c 0`. For `c ∉
M` the external ray of angle `θ` is given by `Y` only above the potential `Gr c 0` of the critical
point. Below it is continued by
pullback, as long as the ray does not meet a preimage of `0`.

* `lift_unique`: two lifts of a curve under iterates of `f_c` that do not meet precritical points
  and agree at one point are equal;
* `DRay Y c θ s r`: `r` is the ray of angle `θ` of `f_c` on the potentials `t > s`;
* `DRay.gr`, `DRay.uniq`, `DRay.map`, `DRay.per`: potential, uniqueness, dynamics;
* `Def Y c θ s`, `dyr Y c θ t`: **the ray of angle `θ` exists down to the potential `s`**; the
  ray, as a function of `c`, `θ`, `t`;
* `Def.hit`: if `c` is on the ray of angle `τ`, a ray whose angle is a preimage of `τ` stops at a
  precritical point;
* `Def.above`: every ray exists down to `Gr c 0`, where it is given by `Y`.
Here nothing is assumed on `c`. No hypothesis other than `Boe Y`. The paper proof is in
`notes-review/WakeRoot-proof.md`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.ParamRays
open MLC.Crossing (rayG)

/-! ## 1. Uniqueness of lifts -/

lemma f_deriv (c z : ℂ) : HasDerivAt (f c) (2 * z) z := by
  have h := (hasDerivAt_pow 2 z).add_const c
  change HasDerivAt (fun z => z ^ 2 + c) (2 * z) z
  simpa using h

lemma iter_deriv_ne {c z : ℂ} :
    ∀ {k : ℕ}, (∀ i < k, (f c)^[i] z ≠ 0) → ∃ l : ℂ, l ≠ 0 ∧ HasDerivAt (f c)^[k] l z
  | 0, _ => ⟨1, one_ne_zero, hasDerivAt_id z⟩
  | k + 1, h =>
    by
    obtain ⟨l, hl, h1⟩ := iter_deriv_ne fun i hi => h i (Nat.lt_succ_of_lt hi)
    refine
      ⟨2 * (f c)^[k] z * l,
        mul_ne_zero (mul_ne_zero two_ne_zero (h k (Nat.lt_succ_self k))) hl, ?_⟩
    rw [Function.iterate_succ']
    exact (f_deriv c _).comp z h1

/-- `f_c^k` is injective near a point whose orbit does not meet `0` before the time `k` -/
lemma inj_near {c z : ℂ} {k : ℕ} (h : ∀ i < k, (f c)^[i] z ≠ 0) : ∃ U ∈ 𝓝 z, InjOn (f c)^[k] U := by
  obtain ⟨l, hl, h1⟩ := iter_deriv_ne h
  have h2 : HasStrictDerivAt (f c)^[k] l z := by
    have h3 := ((iter_diff c k).analyticAt z).hasStrictDerivAt
    rwa [h1.deriv] at h3
  obtain ⟨U, hU, h3⟩ : ∃ U ∈ 𝓝 z, ∀ x ∈ U, h2.localInverse (f c)^[k] l z hl ((f c)^[k] x) = x :=
    ⟨_, (h2.hasStrictFDerivAt_equiv hl).eventually_left_inverse, fun _ hx => hx⟩
  exact ⟨U, hU, fun x hx y hy e => by rw [← h3 x hx, ← h3 y hy, e]⟩

/--
**Uniqueness of lifts under iterates of `f_c`**, away from precritical points. The number of
iterates may depend on the point.
-/
theorem lift_unique {X : Type*} [TopologicalSpace X] {c : ℂ} {S : Set X}
    (hS : IsPreconnected S) {p q : X → ℂ} (hp : ContinuousOn p S) (hq : ContinuousOn q S)
    (h :
      ∀ x ∈ S,
        ∃ k : ℕ,
          (∀ i < k, (f c)^[i] (p x) ≠ 0) ∧
            ∀ᶠ y in 𝓝[S] x, (f c)^[k] (p y) = (f c)^[k] (q y))
    {x₀ : X} (hx₀ : x₀ ∈ S) (e : p x₀ = q x₀) : EqOn p q S :=
  by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hp' : Continuous fun x : S => p x := continuousOn_iff_continuous_domRestrict.1 hp
  have hq' : Continuous fun x : S => q x := continuousOn_iff_continuous_domRestrict.1 hq
  have hc : IsClosed {x : S | p x = q x} := isClosed_eq hp' hq'
  have ho : IsOpen {x : S | p x = q x} :=
    isOpen_iff_mem_nhds.2 fun x (hx : p x = q x) =>
      by
      obtain ⟨k, h1, h2⟩ := h x x.property
      obtain ⟨U, hU, hi⟩ := inj_near h1
      have h3 : ∀ᶠ y : S in 𝓝 x, (f c)^[k] (p y) = (f c)^[k] (q y) := by
        rw [nhdsWithin_eq_map_subtypeVal x.property] at h2; exact h2
      have hU' : U ∈ 𝓝 (q x) := hx ▸ hU
      filter_upwards [h3, hp'.continuousAt.preimage_mem_nhds hU,
        hq'.continuousAt.preimage_mem_nhds hU'] with y a1 a2 a3 using hi a2 a3 a1
  have hu := IsClopen.eq_univ (s := {x : S | p x = q x}) ⟨hc, ho⟩ ⟨⟨x₀, hx₀⟩, e⟩
  exact fun x hx => (hu ▸ mem_univ _ : (⟨x, hx⟩ : S) ∈ {x : S | p x = q x})

/-! ## 2. The rays above the critical point -/

variable {Y : ℂ → ℂ → ℂ} {c : ℂ} {θ s t : ℝ} {r r' : ℝ → ℂ}

/-- the ray of angle `θ` above the potential of the critical point -/
noncomputable def top (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ t : ℝ) : ℂ := rayG (fun w => Y w c) θ t

lemma arg_re (θ t : ℝ) : (t + 2 * π * I * θ : ℂ).re = t := by simp

section
variable (hY : Boe Y)
include hY

lemma top_gr (ht : Gr c 0 < t) : Gr c (top Y c θ t) = t := by
  have h := (hY.bot c).green (t + 2 * π * I * θ) (by rwa [arg_re])
  rwa [arg_re] at h

lemma top_iter (ht : Gr c 0 < t) (k : ℕ) :
    (f c)^[k] (top Y c θ t) = top Y c (2 ^ k * θ) (2 ^ k * t) :=
  by
  have h := (hY.bot c).iter (ζ := t + 2 * π * I * θ) (by rwa [arg_re]) k
  rw [top, rayG, h, top, rayG]
  congr 2; push_cast; ring

lemma top_inj {θ' t' : ℝ} (ht : Gr c 0 < t) (ht' : Gr c 0 < t')
    (e : top Y c θ t = top Y c θ' t') : t = t' ∧ ∃ m : ℤ, θ' = θ + m :=
  by
  obtain ⟨m, hm⟩ :=
    (hY.bot c).inj (t + 2 * π * I * θ) (t' + 2 * π * I * θ') (by rwa [arg_re])
      (by rwa [arg_re]) e
  have h1 := congrArg re hm; have h2 := congrArg im hm
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat, intCast_re, intCast_im] at h1 h2
  refine ⟨by linarith, m, ?_⟩
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have h3 : 2 * π * θ' = 2 * π * (θ + m) := by linarith
  exact mul_left_cancel₀ hp h3

/-- the rays depend continuously on parameter, angle and potential -/
lemma top_cont {x : ℂ × ℝ × ℝ} (h : Gr x.1 0 < x.2.2) :
    ContinuousAt (fun x : ℂ × ℝ × ℝ => top Y x.1 x.2.1 x.2.2) x :=
  by
  obtain ⟨h1, h2⟩ :=
    one_lt_exp (c := x.1) (ζ := x.2.2 + 2 * π * I * x.2.1) (by rwa [arg_re])
  exact
    ContinuousAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun x : ℂ × ℝ × ℝ =>
      (exp (x.2.2 + 2 * π * I * x.2.1), x.1)) (hY.an _ _ h1 h2).continuousAt (by fun_prop)

lemma top_contOn (c : ℂ) (θ : ℝ) : ContinuousOn (top Y c θ) (Ioi (Gr c 0)) := fun t ht =>
  (ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => top Y x.1 x.2.1 x.2.2) (f := fun t : ℝ =>
      (c, θ, t)) (top_cont hY ht) (by fun_prop)).continuousWithinAt

lemma top_ne (ht : Gr c 0 < t) (k : ℕ) : (f c)^[k] (top Y c θ t) ≠ 0 := fun h => by
  have h1 := Gr_iter c (top Y c θ t) k
  have h2 := Gr_nonneg c 0
  rw [h, top_gr hY ht] at h1
  have h3 : t ≤ 2 ^ k * t := le_mul_of_one_le_left (h2.trans ht.le) (one_le_pow₀ one_le_two)
  linarith

end

lemma top_add (m : ℤ) : top Y c (θ + m) t = top Y c θ t := by
  rw [top, top, rayG, rayG]; congr 1; exact exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩

/-! ## 3. Rays down to a given potential -/

/--
**`r` is the ray of angle `θ` of `f_c` on the potentials `t > s`**: a curve from `∞` that `f_c^k`
maps to the ray of angle `2^k θ` given by the Böttcher coordinate, as soon as this ray point is
above the critical point, and that does not
meet a preimage of `0`. (With `k = 0`: `r` is given by the Böttcher coordinate above `Gr c 0`.)
-/
structure DRay (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ s : ℝ) (r : ℝ → ℂ) : Prop where
  cont : ContinuousOn r (Ioi s)
  dyn :
    ∀ t,
      s < t →
        ∀ k : ℕ, Gr c 0 < 2 ^ k * t → (f c)^[k] (r t) = top Y c (2 ^ k * θ) (2 ^ k * t)
  ne : ∀ t, s < t → ∀ k : ℕ, (f c)^[k] (r t) ≠ 0

lemma exists_pow {t : ℝ} (ht : 0 < t) (g : ℝ) : ∃ k : ℕ, g < 2 ^ k * t := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (g / t) (one_lt_two (α := ℝ))
  exact ⟨k, (div_lt_iff₀ ht).1 hk⟩

namespace DRay

lemma top (h : DRay Y c θ s r) (ht : s < t) (ht' : Gr c 0 < t) : r t = DynR.top Y c θ t := by
  have := h.dyn t ht 0 (by simpa using ht')
  simpa using this

lemma mono (h : DRay Y c θ s r) {s' : ℝ} (hs : s ≤ s') : DRay Y c θ s' r :=
  ⟨h.cont.mono (Ioi_subset_Ioi hs), fun _ ht => h.dyn _ (hs.trans_lt ht), fun _ ht =>
    h.ne _ (hs.trans_lt ht)⟩

lemma congr (h : DRay Y c θ s r) (e : EqOn r' r (Ioi s)) : DRay Y c θ s r' :=
  ⟨h.cont.congr e, fun _ ht => by rw [e ht]; exact h.dyn _ ht, fun _ ht => by
    rw [e ht]
    exact h.ne _ ht⟩

lemma add (h : DRay Y c θ s r) (m : ℤ) : DRay Y c (θ + m) s r :=
  ⟨h.cont, fun t ht k hk => by
    have e : (2 : ℝ) ^ k * (θ + m) = 2 ^ k * θ + ((2 ^ k * m : ℤ) : ℝ) := by push_cast; ring
    rw [e, top_add]; exact h.dyn t ht k hk, h.ne⟩

variable (hY : Boe Y)
include hY

/-- the parameter of the ray is the potential -/
lemma gr (h : DRay Y c θ s r) (hs : 0 ≤ s) (ht : s < t) : Gr c (r t) = t := by
  obtain ⟨k, hk⟩ := exists_pow (hs.trans_lt ht) (Gr c 0)
  have h1 := Gr_iter c (r t) k
  rw [h.dyn t ht k hk, top_gr hY hk] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

omit hY in
/-- **Uniqueness of the ray.** -/
theorem uniq (h : DRay Y c θ s r) (h' : DRay Y c θ s r') (hs : 0 ≤ s) : EqOn r r' (Ioi s) :=
  by
  have hx : s < max s (Gr c 0) + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hx' : Gr c 0 < max s (Gr c 0) + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  refine
    lift_unique (c := c) isPreconnected_Ioi h.cont h'.cont (fun t ht => ?_) (x₀ :=
      max s (Gr c 0) + 1) hx (by rw [h.top hx hx', h'.top hx hx'])
  obtain ⟨k, hk⟩ := exists_pow (hs.trans_lt ht) (Gr c 0)
  refine ⟨k, fun i _ => h.ne t ht i, ?_⟩
  have h1 : ∀ᶠ u : ℝ in 𝓝 t, Gr c 0 < 2 ^ k * u :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hk
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u h2 h3
  rw [h.dyn u h3 k h2, h'.dyn u h3 k h2]

omit hY in
/-- the image of a ray is the ray of the double angle -/
theorem map (h : DRay Y c θ s r) : DRay Y c (2 * θ) (2 * s) fun t => f c (r (t / 2)) where
  cont := (f_cont c).comp_continuousOn (h.cont.comp (by fun_prop) fun t ht => by
    have : 2 * s < t := ht
    change s < t / 2; linarith)
  dyn t ht k hk := by
    have e : (2 : ℝ) ^ (k + 1) * (t / 2) = 2 ^ k * t := by rw [pow_succ]; ring
    have h1 := h.dyn (t / 2) (by linarith) (k + 1) (by rwa [e])
    rw [e, Function.iterate_succ_apply] at h1
    rw [h1, pow_succ, mul_assoc]
  ne t ht k := by
    have h1 := h.ne (t / 2) (by linarith) (k + 1)
    rwa [Function.iterate_succ_apply] at h1

/-- every ray exists down to the potential of the critical point -/
lemma above (hs : Gr c 0 ≤ s) : DRay Y c θ s (DynR.top Y c θ) where
  cont := (top_contOn hY c θ).mono (Ioi_subset_Ioi hs)
  dyn _ ht k _ := top_iter hY (hs.trans_lt ht) k
  ne _ ht k := top_ne hY (hs.trans_lt ht) k

end DRay

/-! ## 4. The ray as a function -/

/-- **the ray of angle `θ` of `f_c` exists down to the potential `s`** -/
def Def (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ s : ℝ) : Prop := ∃ r, DRay Y c θ s r

open Classical in
/--
**The dynamic ray** `R_c(θ)`, for all parameters: `dyr Y c θ t` is its point of potential `t`, if
the ray exists down to a potential below `t`; otherwise `0`.
-/
noncomputable def dyr (Y : ℂ → ℂ → ℂ) (c : ℂ) (θ t : ℝ) : ℂ :=
  if h : ∃ s r, 0 ≤ s ∧ s < t ∧ DRay Y c θ s r then h.choose_spec.choose t else 0

lemma DRay.eq (h : DRay Y c θ s r) (hs : 0 ≤ s) (ht : s < t) : dyr Y c θ t = r t :=
  by
  have h1 : ∃ s r, 0 ≤ s ∧ s < t ∧ DRay Y c θ s r := ⟨s, r, hs, ht, h⟩
  rw [dyr, dite_eq_left h1]
  obtain ⟨h2, h3, h4⟩ := h1.choose_spec.choose_spec
  exact
    (h4.mono (le_max_left _ s)).uniq (h.mono (le_max_right _ _))
      (hs.trans (le_max_right _ _)) (max_lt h3 ht)

namespace Def

lemma ray (h : Def Y c θ s) (hs : 0 ≤ s) : DRay Y c θ s (dyr Y c θ) := by
  obtain ⟨r, hr⟩ := h
  exact hr.congr fun t ht => hr.eq hs ht

lemma mono (h : Def Y c θ s) {s' : ℝ} (hs : s ≤ s') : Def Y c θ s' := h.imp fun _ h => h.mono hs

lemma add (h : Def Y c θ s) (m : ℤ) : Def Y c (θ + m) s := h.imp fun _ h => h.add m

lemma map (h : Def Y c θ s) : Def Y c (2 * θ) (2 * s) := h.elim fun _ h => ⟨_, h.map⟩

lemma iter (h : Def Y c θ s) (k : ℕ) : Def Y c (2 ^ k * θ) (2 ^ k * s) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc, mul_assoc]; exact ih.map

/-- a ray that exists down to all potentials above `s` exists down to `s` -/
lemma of_forall (hs : 0 ≤ s) (h : ∀ s' > s, Def Y c θ s') : Def Y c θ s :=
  by
  have key : ∀ t, s < t → DRay Y c θ ((s + t) / 2) (dyr Y c θ) := fun t ht =>
    (h _ (by linarith)).ray (by linarith)
  refine
    ⟨dyr Y c θ, fun t ht => ?_, fun t ht =>
      (key t ht).dyn t (by linarith [show s < t from ht]), fun t ht =>
      (key t ht).ne t (by linarith [show s < t from ht])⟩
  have ht' : s < t := ht
  exact ((key t ht).cont.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

lemma above (hY : Boe Y) (hs : Gr c 0 ≤ s) : Def Y c θ s := ⟨_, DRay.above hY hs⟩

end Def

section
variable (hY : Boe Y)
include hY

/-- above the critical point the ray is given by `Y` -/
lemma dyr_top (ht : Gr c 0 < t) : dyr Y c θ t = top Y c θ t :=
  (DRay.above hY le_rfl).eq (Gr_nonneg c 0) ht

/-- for a connected Julia set the ray is the ray given by the Böttcher map -/
lemma dyr_conn (h0 : Gr c 0 = 0) (ht : 0 < t) : dyr Y c θ t = rayG (fun w => Y w c) θ t :=
  dyr_top hY (by rwa [h0])

lemma dyr_gr (h : Def Y c θ s) (hs : 0 ≤ s) (ht : s < t) : Gr c (dyr Y c θ t) = t :=
  (h.ray hs).gr hY hs ht

end

lemma dyr_add (h : Def Y c θ s) (hs : 0 ≤ s) (ht : s < t) (m : ℤ) :
    dyr Y c (θ + m) t = dyr Y c θ t :=
  ((h.ray hs).add m).eq hs ht

lemma dyr_step (h : Def Y c θ s) (hs : 0 ≤ s) (ht : s < t) :
    f c (dyr Y c θ t) = dyr Y c (2 * θ) (2 * t) := by
  rw [(h.ray hs).map.eq (by linarith) (by linarith : 2 * s < 2 * t),
    mul_div_cancel_left₀ _ two_ne_zero]

lemma dyr_iter (h : Def Y c θ s) (hs : 0 ≤ s) (ht : s < t) (k : ℕ) :
    (f c)^[k] (dyr Y c θ t) = dyr Y c (2 ^ k * θ) (2 ^ k * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      dyr_step (h.iter k) (by positivity) (mul_lt_mul_of_pos_left ht (by positivity)),
      pow_succ', mul_assoc, mul_assoc]

/-- on a periodic ray `f_c^n` multiplies the potential by `2^n` -/
lemma dyr_per (h : Def Y c θ s) (hs : 0 ≤ s) (ht : s < t) {n : ℕ}
    (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) : (f c)^[n] (dyr Y c θ t) = dyr Y c θ (2 ^ n * t) :=
  by
  obtain ⟨m, hm⟩ := hθ
  rw [dyr_iter h hs ht n, hm,
    dyr_add h hs
      (ht.trans_le (le_mul_of_one_le_left (hs.trans ht.le) (one_le_pow₀ one_le_two)))]

/--
**Rays that stop.** If `c` is the point of potential `g` of the ray of angle `τ`, the ray of an
angle `θ` with `2^(k+1) θ = τ` in `ℝ/ℤ` does not exist below the potential `g / 2^(k+1)`: there
`f_c^k` maps it to `0`.
-/
theorem Def.hit (h : Def Y c θ s) {g τ : ℝ} (hg : Gr c 0 < g) (hc : top Y c τ g = c) {k : ℕ}
    {m : ℤ} (e : 2 ^ (k + 1) * θ = τ + m) : g ≤ 2 ^ (k + 1) * s :=
  by
  obtain ⟨r, hr⟩ := h
  by_contra! hlt
  have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have h1 : s < g / 2 ^ (k + 1) := by rw [lt_div_iff₀ hp]; linarith
  have e2 : (2 : ℝ) ^ (k + 1) * (g / 2 ^ (k + 1)) = g := mul_div_cancel₀ _ hp.ne'
  have h2 := hr.dyn _ h1 (k + 1) (by rwa [e2])
  rw [e2, e, top_add, hc, Function.iterate_succ_apply'] at h2
  have h3 : ((f c)^[k] (r (g / 2 ^ (k + 1)))) ^ 2 + c = c := h2
  exact hr.ne _ h1 k ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination h3))

end MLC.DynR
