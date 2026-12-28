/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeDB
public import LeanPool.MandelbrotLocalConnectivity.WakeDA

/-!
# The wake theorem for all parameters, III: the core

Paper proof: notes-review/WakeRoot-proof.md, Section 2.
`Pair n t t'`: two angles `0 < t < t' < 1` fixed by `2^n`, no angle of the two orbits is between
them, and `2^(n-1) (t' - t) ≠ (t' - t)/2` in `ℝ/ℤ`. `To Y n t t'`: the parameters, in `M` or not,
for which the rays `t`, `t'` exist and land
together at a repelling fixed point of `f_c^n`. `Pb Y n t t'`: the parameters in `M` for which one
of the two rays lands at a point of multiplier `1` (a finite set).
* `to_open`, `to_closed`: `To` is open, and relatively closed outside `Pb` and the two parameter
  rays;
* `core`: **[Mil00b, Theorem 1.2]**: if `To` is not empty, the parameter rays `t`, `t'` land at
  one point `r`; the component of a point of `To` in the complement of the two rays and `r` does
  not contain `0`, and is contained in `To ∪ Pb`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.WakeD
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.DynR
open MLC.Crossing (rayG cut)
open MLC.StarRot (Ex Ld ry)
open MLC.Pseudo (Lands)
open MLC.Fib (PLands)

/-- the combinatorial conditions on the two angles -/
structure Pair (n : ℕ) (t t' : ℝ) : Prop where
  hn : 0 < n
  pos : 0 < t
  lt : t < t'
  lt_one : t' < 1
  per : ∃ m : ℤ, 2 ^ n * t = t + m
  per' : ∃ m : ℤ, 2 ^ n * t' = t' + m
  no : ∀ (i : ℕ) (m : ℤ), 2 ^ i * t + m ∉ Ioo t t'
  no' : ∀ (i : ℕ) (m : ℤ), 2 ^ i * t' + m ∉ Ioo t t'
  half : ∀ m : ℤ, 2 ^ (n - 1) * (t' - t) ≠ (t' - t) / 2 + m

/-- the parameters for which the rays `t`, `t'` exist and land together at a repelling point
-/
def To (Y : ℂ → ℂ → ℂ) (n : ℕ) (t t' : ℝ) : Set ℂ :=
  {c |
    Def Y c t 0 ∧
      Def Y c t' 0 ∧
        ∃ y, Lands (dyr Y) c t y ∧ Lands (dyr Y) c t' y ∧ 1 < ‖deriv (f c)^[n] y‖}

/-- the parameters in `M` for which one of the two rays lands at a point of multiplier `1`
-/
def Pb (Y : ℂ → ℂ → ℂ) (n : ℕ) (t t' : ℝ) : Set ℂ :=
  {c |
    c ∈ M ∧
      ∃ w,
        (Lands (dyr Y) c t w ∨ Lands (dyr Y) c t' w) ∧
          (f c)^[n] w = w ∧ deriv (f c)^[n] w = 1}

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {c : ℂ} {τ g θ : ℝ} {n : ℕ} {t t' : ℝ}

lemma pb_finite (hn : 0 < n) : (Pb Y n t t').Finite :=
  (par_finite hn).subset fun _ h => h.2.imp fun _ h => h.2

/-- a parameter outside `M` is on a parameter ray -/
lemma exists_param (hΦ : Crossing.ExtMap Φ) (hc : c ∉ M) : ∃ τ g : ℝ, 0 < g ∧ c = rayG Φ τ g := by
  have h1 : c ∈ Φ '' {w | 1 < ‖w‖} := by rw [hΦ.image]; exact hc
  obtain ⟨w, hw, rfl⟩ := h1
  have hw : 1 < ‖w‖ := hw
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  refine ⟨arg w / (2 * π), Real.log ‖w‖, Real.log_pos hw, ?_⟩
  rw [rayG]; congr 1
  have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [show ((Real.log ‖w‖ : ℝ) : ℂ) + 2 * π * I * ((arg w / (2 * π) : ℝ) : ℂ) = Complex.log w by
    rw [Complex.log]; push_cast; field_simp, exp_log h0]

section
variable (hY : Boe Y)
include hY

/-- at `c = 0` the Böttcher coordinate is the identity -/
lemma Y_zero {w : ℂ} (hw : 1 < ‖w‖) : Y w 0 = w :=
  by
  have hE := ParamFacts.ext_of_boe hY
  have hG : Gr 0 0 = 0 := Gr_eq_zero zero_mem_M
  have h1 :=
    Centers.sq_conj (Centers.gi_diff hE hG) (Centers.gi_inj hE hG) (ite_eq_left rfl)
      fun b hb => by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [Centers.gi]
      · have g1 := Centers.one_lt_inv' hb0 (mem_ball_zero_iff.1 hb)
        have := hE.dyn b⁻¹ 0 g1 (by rw [hG]; exact Real.log_pos g1)
        rw [Centers.gi, Centers.gi, ite_eq_right hb0, ite_eq_right (pow_ne_zero 2 hb0), ←
          inv_pow, ← this, f, add_zero, inv_pow]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := h1 w⁻¹ (by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw)
  rw [Centers.gi, ite_eq_right (inv_ne_zero hw0), inv_inv] at h2
  exact inv_injective h2

/-- at `c = 0` the ray `θ` lands at `exp(2πiθ)` -/
lemma lands_zero {w : ℂ} (h : Lands (dyr Y) 0 θ w) : w = exp (2 * π * I * θ) :=
  by
  have h0 : Gr 0 0 = 0 := Gr_eq_zero zero_mem_M
  have h1 :
    Tendsto (fun u : ℝ => exp ((u : ℂ) + 2 * π * I * θ)) (𝓝[>] 0)
      (𝓝 (exp (2 * π * I * θ))) :=
    by
    have : ContinuousAt (fun u : ℝ => exp ((u : ℂ) + 2 * π * I * θ)) 0 := by fun_prop
    have h2 := this.tendsto
    rw [ofReal_zero, zero_add] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [dyr_conn hY h0 hu, rayG, Y_zero hY]
  rw [Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hu

omit hY in
/-- on the unit circle the multiplier of `z^(2^n)` is not `1` -/
lemma deriv_zero (hn : 0 < n) {w : ℂ} (hw : ‖w‖ = 1) : deriv (f 0)^[n] w ≠ 1 := fun e => by
  have h1 : ∀ i, ‖(f 0)^[i] w‖ = 1 := fun i => by
    induction i with
    | zero => exact hw
    | succ i ih => rw [Function.iterate_succ_apply', f, add_zero, norm_pow, ih, one_pow]
  have h2 := congrArg norm e
  rw [(FinOrb.iter_deriv 0 w n).deriv, norm_prod, norm_one] at h2
  simp only [norm_mul, h1, mul_one, Finset.prod_const, Finset.card_range] at h2
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  rw [show ‖(2 : ℂ)‖ = 2 by simp] at h2
  linarith

/--
`z²` is not a parameter for which the two rays land together, and has no parabolic points -/
lemma zero_not (P : Pair n t t') : (0 : ℂ) ∉ To Y n t t' ∪ Pb Y n t t' :=
  by
  have hu : ∀ θ : ℝ, ‖exp (2 * π * I * θ)‖ = 1 := fun θ => by rw [norm_exp]; simp
  rintro (⟨-, -, y, h1, h2, -⟩ | ⟨-, w, h1, -, h3⟩)
  · have e := (lands_zero hY h1).symm.trans (lands_zero hY h2)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h3 := congrArg Complex.im hm
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
      intCast_re, intCast_im] at h3
    have hp : (2 * π : ℝ) ≠ 0 := by positivity
    refine
      noint (x := t' - t) (by linarith [P.lt]) (by linarith [P.pos, P.lt_one]) (-m)
        (mul_left_cancel₀ hp ?_)
    push_cast; linarith
  · refine deriv_zero P.hn ?_ h3
    rcases h1 with h1 | h1 <;> rw [lands_zero hY h1] <;> exact hu _

/-! ## 1. `To` is open -/

theorem to_open (P : Pair n t t') : IsOpen (To Y n t t') := by
  refine isOpen_iff_mem_nhds.2 fun c₀ ⟨h1, h2, y, l1, l2, hr⟩ => ?_
  obtain ⟨v, va, v0, v1, -⟩ := stab_per hY P.hn P.per h1 l1 hr
  obtain ⟨v', va', v0', v1', -⟩ := stab_per hY P.hn P.per' h2 l2 hr
  -- the fixed point is locally unique
  obtain ⟨m, hm1, hm⟩ := exists_between hr
  obtain ⟨ρ, hρ, hlow⟩ := lower (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c₀, y))
      (iter_hd n c₀ y) hm
  filter_upwards [v1, v1', ball_mem_nhds c₀ hρ, va.continuousAt.preimage_mem_nhds
      (by rw [v0]; exact ball_mem_nhds y hρ), va'.continuousAt.preimage_mem_nhds
      (by rw [v0']; exact ball_mem_nhds y hρ)] with c a a' b d d'
  refine ⟨a.1, a'.1, v c, a.2.2.2, ?_, a.2.2.1⟩
  have e : v c = v' c := by
    by_contra hne
    have h3 := hlow c b (v c) d (v' c) d'
    simp only [a.2.1, a'.2.1] at h3
    have h4 : 0 < ‖v c - v' c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  rw [e]; exact a'.2.2.2

/-! ## 2. `To` outside `M` -/

section
variable (hΦ : Crossing.ExtMap Φ) (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (hJ : Fib.Janiszewski)
include hΦ dh hJ

/-- the angle of a parameter of `To` outside `M` is between `t` and `t'` -/
lemma to_angle (P : Pair n t t') (hg : 0 < g) (h : rayG Φ τ g ∈ To Y n t t') :
    ∃ m : ℤ, τ + m ∈ Ioo t t' :=
  by
  obtain ⟨h1, h2, y, l1, l2, -⟩ := h
  have h0 := param_gr hΦ τ hg
  exact
    angle_mem hY hJ (by rw [h0]; ring) (by rw [h0]; linarith) (param_top dh τ hg) P.hn P.pos
      P.lt P.lt_one P.per P.per' P.half h1 h2 l1 l2

/-- the parameter rays with angles on the other arc do not meet the closure of `To` -/
lemma other (P : Pair n t t') (hg : 0 < g) (hτ : τ ∈ Ioo t' (t + 1)) :
    rayG Φ τ g ∉ closure (To Y n t t') := fun h =>
  by
  obtain ⟨_, ⟨⟨τ', g'⟩, ⟨h1, h2⟩, rfl⟩, h3⟩ :=
    mem_closure_iff.1 h _
      ((param_ex hΦ).opn (Ioo t' (t + 1) ×ˢ Ioi 0) (prod_mono_left (subset_univ _))
        (isOpen_Ioo.prod isOpen_Ioi))
      ⟨(τ, g), ⟨hτ, hg⟩, rfl⟩
  obtain ⟨m, hm⟩ := to_angle hY hΦ dh hJ P h2 h3
  have h1 : τ' ∈ Ioo t' (t + 1) := h1
  have b1 : (-1 : ℝ) < m := by linarith [hm.1, hm.2, h1.1, h1.2]
  have b2 : (m : ℝ) < 0 := by linarith [hm.1, hm.2, h1.1, h1.2]
  have b1 : -1 < m := by exact_mod_cast b1
  have b2 : m < 0 := by exact_mod_cast b2
  omega

/-- **`To` is closed outside `Pb` and the parameter rays `t`, `t'`.** -/
theorem to_closed (P : Pair n t t') (hc : c ∈ closure (To Y n t t')) (hb : c ∉ Pb Y n t t')
    (h1 : ∀ g : ℝ, 0 < g → c ≠ rayG Φ t g) (h2 : ∀ g : ℝ, 0 < g → c ≠ rayG Φ t' g)
    : c ∈ To Y n t t' := by
  obtain ⟨D, D', w, w', l, l', r, r'⟩ : Def Y c t 0 ∧ Def Y c t' 0 ∧ ∃ w w', Lands (dyr Y)
      c t w ∧ Lands (dyr Y) c t' w' ∧ 1 < ‖deriv (f c)^[n] w‖ ∧ 1 < ‖deriv (f c)^[n] w'‖ := by
    by_cases hM : c ∈ M
    · have h0 : Gr c 0 = 0 := Gr_eq_zero hM
      obtain ⟨w, a1, a2, a3⟩ := lands hY (def_conn hY h0 t) P.hn P.per
      obtain ⟨w', b1, b2, b3⟩ := lands hY (def_conn hY h0 t') P.hn P.per'
      exact ⟨def_conn hY h0 t, def_conn hY h0 t', w, w', a1, b1, a3.resolve_right fun h => hb ⟨hM,
          w, Or.inl a1, a2, h⟩, b3.resolve_right fun h => hb ⟨hM, w', Or.inr b1, b2, h⟩⟩
    · obtain ⟨τ, g, hg, rfl⟩ := exists_param hΦ hM
      -- normalize the angle
      let k := ⌊τ - t⌋
      have k1 := Int.floor_le (τ - t); have k2 := Int.lt_floor_add_one (τ - t)
      have e : rayG Φ τ g = rayG Φ (τ + (-k : ℤ)) g := by rw [Fib.rayG_add]
      set φ := τ + (-k : ℤ)
      rw [e] at hc h1 h2 hM ⊢
      have f1 : t ≤ φ := by simp only [φ]; push_cast; linarith
      have f2 : φ < t + 1 := by simp only [φ]; push_cast; linarith
      have f3 : φ ≠ t := fun h => h1 g hg (by rw [h])
      have f4 : φ ≠ t' := fun h => h2 g hg (by rw [h])
      have f5 : φ < t' := by
        by_contra! h
        exact other hY hΦ dh hJ P hg ⟨lt_of_le_of_ne h f4.symm, f2⟩ hc
      have f6 : φ ∈ Ioo t t' := ⟨lt_of_le_of_ne f1 f3.symm, f5⟩
      have d1 : Def Y (rayG Φ φ g) t 0 := (param_def hΦ hY dh hg).2 fun k m h => P.no (k + 1) (-m)
          (by rw [h]; push_cast; rwa [add_neg_cancel_right])
      have d2 : Def Y (rayG Φ φ g) t' 0 := (param_def hΦ hY dh hg).2 fun k m h => P.no' (k + 1)
          (-m) (by rw [h]; push_cast; rwa [add_neg_cancel_right])
      have h0 : Gr (rayG Φ φ g) 0 ≠ 0 := by rw [param_gr hΦ φ hg]; linarith
      obtain ⟨w, a1, -, a3⟩ := lands_rep hY h0 d1 P.hn P.per
      obtain ⟨w', b1, -, b3⟩ := lands_rep hY h0 d2 P.hn P.per'
      exact ⟨d1, d2, w, w', a1, b1, a3, b3⟩
  obtain ⟨v, va, v0, v1, -⟩ := stab_per hY P.hn P.per D l r
  obtain ⟨v', va', v0', v1', -⟩ := stab_per hY P.hn P.per' D' l' r'
  have hne : (𝓝[To Y n t t'] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have e : v c = v' c := by
    refine tendsto_nhds_unique (f := v) (l := 𝓝[To Y n t t'] c) (va.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) ((va'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds v1, nhdsWithin_le_nhds v1'] with x ⟨_,
        _, y, a1, a2, _⟩ b b'
    rw [tendsto_nhds_unique b'.2.2.2 a2, tendsto_nhds_unique b.2.2.2 a1]
  rw [v0, v0'] at e
  exact ⟨D, D', w, l, by rw [e]; exact l', r⟩

/-! ## 3. The core -/

/-- **[Mil00b, Theorem 1.2]**, for every parameter `c₁ ∈ ℂ` for which the rays `t`, `t'` land
together at a repelling point. -/
theorem core (P : Pair n t t') {c₁ : ℂ} (h : c₁ ∈ To Y n t t') : ∃ r ∈ M, PLands Φ t r ∧ PLands Φ
    t' r ∧ (∃ w, Lands (dyr Y) r t w ∧ (f r)^[n] w = w ∧ deriv (f r)^[n] w = 1) ∧
    c₁ ∉ cut Φ t t' r ∧ c₁ ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0 ∧ connectedComponentIn (cut Φ
        t t' r)ᶜ c₁ ⊆ To Y n t t' ∪ Pb Y n t t' := by
  obtain ⟨r, hrM, hr, w, w1, w2, w3⟩ := param_lands hΦ hY dh P.hn P.per
  obtain ⟨r', hrM', hr', w', w1', w2', w3'⟩ := param_lands hΦ hY dh P.hn P.per'
  have rb : r ∈ Pb Y n t t' := ⟨hrM, w, Or.inl w1, w2, w3⟩
  have rb' : r' ∈ Pb Y n t t' := ⟨hrM', w', Or.inr w1', w2', w3'⟩
  have X := param_ex hΦ
  -- points of `To` are not on the two parameter rays, and not in `Pb`
  have off : ∀ c ∈ To Y n t t', (∀ g : ℝ, 0 < g → c ≠ rayG Φ t g) ∧ (∀ g : ℝ, 0 < g → c ≠ rayG Φ
      t' g) ∧ c ∉ Pb Y n t t' := fun c ⟨D, D', y, l, l', hy⟩ => by
    obtain ⟨m, hm⟩ := P.per; obtain ⟨m', hm'⟩ := P.per'
    have hn := P.hn
    refine ⟨fun g hg e => ?_, fun g hg e => ?_, ?_⟩
    · rw [e] at D; exact (param_def hΦ hY dh hg).1 D (n - 1) m (by rw [Nat.sub_add_cancel hn, hm])
    · rw [e] at D'; exact (param_def hΦ hY dh hg).1 D' (n - 1) m' (by rw [Nat.sub_add_cancel hn,
        hm'])
    · rintro ⟨-, w, h1 | h1, -, h2⟩
      · rw [tendsto_nhds_unique l h1, h2, norm_one] at hy; exact lt_irrefl _ hy
      · rw [tendsto_nhds_unique l' h1, h2, norm_one] at hy; exact lt_irrefl _ hy
  let C : Set ℂ := ry (rayG Φ) r t ∪ ry (rayG Φ) r' t'
  have hC : IsClosed C := (X.ry_closed hr).union (X.ry_closed hr')
  have hB := pb_finite (Y := Y) (t := t) (t' := t') P.hn
  have offC : ∀ c ∈ To Y n t t', c ∉ C := fun c hc => by
    obtain ⟨a, b, d⟩ := off c hc
    rintro ((h1 | ⟨g, hg, h1⟩) | (h1 | ⟨g, hg, h1⟩))
    · exact d (by rw [mem_singleton_iff.1 h1]; exact rb)
    · exact a g hg h1.symm
    · exact d (by rw [mem_singleton_iff.1 h1]; exact rb')
    · exact b g hg h1.symm
  let W : Set ℂ := connectedComponentIn Cᶜ c₁
  have hWo : IsOpen W := hC.isOpen_compl.connectedComponentIn
  have hWC : W ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hc₁W : c₁ ∈ W := mem_connectedComponentIn (offC c₁ h)
  -- `W` without the finite set is connected, and contained in `To`
  have hV : IsPreconnected (W \ Pb Y n t t') := Surf.isPreconnected_sdiff_finite hWo
      isPreconnected_connectedComponentIn hB
  have hVT : W \ Pb Y n t t' ⊆ To Y n t t' := by
    refine hV.subset_of_closure_inter_subset (to_open hY P) ⟨c₁, ⟨hc₁W, (off c₁ h).2.2⟩, h⟩ ?_
    rintro x ⟨h1, h2, h3⟩
    refine to_closed hY hΦ dh hJ P h1 h3 (fun g hg e => hWC h2 (Or.inl (Or.inr ⟨g, hg, e.symm⟩)))
        fun g hg e => hWC h2 (Or.inr (Or.inr ⟨g, hg, e.symm⟩))
  have hWT : W ⊆ To Y n t t' ∪ Pb Y n t t' := fun x hx => by
    by_cases hx' : x ∈ Pb Y n t t'
    · exact Or.inr hx'
    · exact Or.inl (hVT ⟨hx, hx'⟩)
  -- the two landing points agree
  have e : r = r' := by
    by_contra hne
    obtain ⟨θ, hθ, u, hu, h1⟩ := across X hrM hrM' hne hr hr' P.lt (by linarith [P.pos,
        P.lt_one]) (G := fun c => 2 * Gr c 0) (continuous_const.mul Btt.Gr0_cont)
        (fun θ u hu => by rw [param_gr hΦ θ hu]; ring)
      (fun z hz => by
        have hz : 0 < 2 * Gr z 0 := hz
        obtain ⟨θ, g, hg, rfl⟩ := exists_param hΦ (c := z)
          fun h => by rw [Gr_eq_zero h] at hz; linarith
        exact ⟨θ, by rw [param_gr hΦ θ hg]; congr 1; ring⟩) (offC c₁ h)
    have h2 : rayG Φ θ u ∉ Pb Y n t t' := fun h => Crossing.rayG_notMem hΦ θ hu h.1
    exact other hY hΦ dh hJ P hu hθ (subset_closure (hVT ⟨h1, h2⟩))
  subst e
  have eC : C = cut Φ t t' r := by
    ext z; simp only [C, ry, cut, mem_union, mem_singleton_iff]; tauto
  refine ⟨r, hrM, hr, hr', ⟨w, w1, w2, w3⟩, ?_⟩
  rw [← eC]
  refine ⟨offC c₁ h, fun h1 => ?_, hWT⟩
  refine zero_not hY P (hWT ?_)
  change (0 : ℂ) ∈ connectedComponentIn Cᶜ c₁
  have h0 : (0 : ℂ) ∈ Cᶜ := by
    by_contra h2
    rw [connectedComponentIn_eq_empty h2] at h1; exact h1
  rw [← connectedComponentIn_eq h1]; exact mem_connectedComponentIn h0

end
end

end MLC.WakeD
