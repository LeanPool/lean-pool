/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzItf
public import LeanPool.MandelbrotLocalConnectivity.YzB
public import LeanPool.MandelbrotLocalConnectivity.TnAA

/-! # The base of the puzzle (`base_of`)

`d ∈ Mrep` is in the wake of a root `r`, for the critical value sector at the fixed point `α` of
`f_d`. The base is the component `W` of `d` in the complement of the two closed parameter rays and
`{G ≥ 1}`; this set is closed,
connected and unbounded, so `W` is simply connected (`sc_comp`). By `WakeD.core` the two dynamic
rays land together over `W`, and the landing point is a fixed point by the identity theorem.
* `param_up`: `{G ≥ s}` in the parameter plane is connected;
* `Root`, `exists_base`: the base, and what is known about the root `r`;
* `base_of`: the hypothesis `hbase` of `core_final`, from `SchFacts` (only `clo` and `hyp` for the
  root `r`) and `RootOff`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.Tn MLC.Lit MLC.HC MLC.MilS
  MLC.WakeD MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG cut)

lemma gr_two (c : ℂ) : Gr c c = 2 * Gr c 0 := by
  have := Gr_f c 0; rwa [show f c 0 = c by simp [f]] at this

lemma gr_cont : Continuous fun c => Gr c c := by
  simp only [gr_two]
  exact continuous_const.mul Gr0_cont

/-- the level of a point of a parameter ray -/
lemma gr_ray (τ : ℝ) {g : ℝ} (hg : 0 < g) : Gr (rayG Phi τ g) (rayG Phi τ g) = g := by
  rw [gr_two, param_gr itf.ext τ hg]; ring

lemma gr_M {c : ℂ} (h : c ∈ M) : Gr c c = 0 := by rw [gr_two, Gr_eq_zero h, mul_zero]

lemma mem_M_iff {c : ℂ} : c ∈ M ↔ Gr c c = 0 :=
  ⟨gr_M, fun h => Btt.mem_M_of_Gr (by rw [gr_two] at h; linarith)⟩

theorem param_up {s : ℝ} (hs : 0 < s) : IsPreconnected {c | s ≤ Gr c c} :=
  by
  have E := param_ex itf.ext
  have e : {c | s ≤ Gr c c} = (fun q : ℝ × ℝ => rayG Phi q.1 q.2) '' (univ ×ˢ Ici s) :=
    by
    ext c; constructor
    · intro h
      have h : s ≤ Gr c c := h
      obtain ⟨τ, g, hg, rfl⟩ :=
        exists_param itf.ext (c := c) fun h1 => by rw [gr_M h1] at h; linarith
      rw [gr_ray τ hg] at h
      exact ⟨(τ, g), ⟨mem_univ _, h⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      change s ≤ Gr _ _
      rw [gr_ray _ (hs.trans_le hq)]; exact hq
  rw [e]
  exact
    E.pre (isPreconnected_univ.prod isPreconnected_Ici) fun q hq =>
      ⟨mem_univ _, hs.trans_le hq.2⟩

lemma param_unb {s : ℝ} (hs : 0 < s) : ¬ Bornology.IsBounded {c | s ≤ Gr c c} := fun h => by
  obtain ⟨T, hT⟩ := (param_ex itf.ext).inf _ h
  have h1 : 0 < max T s := lt_max_of_lt_right hs
  exact hT 0 _ (le_max_left _ _) h1 (by change s ≤ _; rw [gr_ray _ h1]; exact le_max_right _ _)

lemma not_Cb {d : ℂ} (hd : AllRep d) : d ∉ Cb := by
  rintro ⟨x, hx, rfl⟩
  have h1 := MLC.ParamFacts.cardioid_cycle x
  have h2 := hd 1 one_pos _ h1.fix
  rw [h1.mult] at h2
  exact absurd (mem_closedBall_zero_iff.1 hx) (not_le.2 h2)

/-- the fixed point near a repelling one -/
lemma near_fix {c z : ℂ} {n : ℕ} (hz : f c z = z) (hrep : 1 < ‖deriv (f c)^[n] z‖)
    {v : ℂ → ℂ} (hv : ContinuousAt v c) (hvz : v c = z)
    (hper : ∀ᶠ b in 𝓝 c, (f b)^[n] (v b) = v b) : ∀ᶠ b in 𝓝 c, f b (v b) = v b :=
  by
  obtain ⟨m', hm1, hm'⟩ := exists_between hrep
  obtain ⟨ρ, hρ, hlow⟩ :=
    lower (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c, z)) (iter_hd n c z) hm'
  have hf : ContinuousAt (fun b => f b (v b)) c :=
    by
    have : ContinuousAt (fun b => v b ^ 2 + b) c := (hv.pow 2).add continuousAt_id
    exact this
  filter_upwards [hper, ball_mem_nhds c hρ,
    hv.preimage_mem_nhds (by rw [hvz]; exact ball_mem_nhds z hρ),
    hf.preimage_mem_nhds (by rw [hvz, hz]; exact ball_mem_nhds z hρ)] with b a a1 d d'
  have d' : f b (v b) ∈ ball z ρ := d'
  by_contra hne
  have h3 := hlow b a1 (f b (v b)) d' (v b) d
  have h5 : (f b)^[n] (f b (v b)) = f b (v b) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', a]
  simp only [a, h5] at h3
  have h4 : 0 < ‖f b (v b) - v b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

/-- the angles of a periodic orbit in `[0, 1)` -/
def orbT (n : ℕ) (t : ℝ) : Finset ℝ := (Finset.range n).image fun i => Int.fract (2 ^ i * t)

lemma orbT_card {n : ℕ} {t : ℝ} (h : PerAng n t) : (orbT n t).card = n :=
  by
  rw [orbT, Finset.card_image_of_injOn, Finset.card_range]
  have key :
    ∀ i j : ℕ, i < j → j < n → Int.fract (2 ^ i * t) = Int.fract (2 ^ j * t) → False :=
    fun i j hij hj e => by
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
    obtain ⟨p, hp⟩ :=
      h.1
        -- multiply by `2 ^ (n - j)`
    have e1 : (2 : ℝ) ^ (n - j) * 2 ^ j = 2 ^ n := by rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℝ) ^ (n - j) * 2 ^ i = 2 ^ (n - j + i) := by rw [← pow_add]
    refine h.2 (n - j + i) (by omega) (by omega) (p + 2 ^ (n - j) * m) ?_
    push_cast
    rw [← e2]
    linear_combination (2 : ℝ) ^ (n - j) * hm + t * e1 + hp
  intro i hi j hj e
  simp only [Finset.coe_range, mem_Iio] at hi hj
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 hj e).elim
  · exact h1
  · exact (key j i h1 hi e.symm).elim

lemma orbT_dbl {n : ℕ} {t : ℝ} (h : ∃ m : ℤ, 2 ^ n * t = t + m) (hn : 0 < n) :
    ∀ θ ∈ orbT n t, ∃ θ' ∈ orbT n t, ∃ m : ℤ, 2 * θ = θ' + m := fun θ hθ =>
  by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hθ
  rw [Finset.mem_range] at hi
  have e : ∀ x : ℝ, 2 * Int.fract x = Int.fract (2 * x) + ((⌊2 * x⌋ - 2 * ⌊x⌋ : ℤ) : ℝ) :=
    fun x => by
    have a := Int.fract_add_floor x; have b := Int.fract_add_floor (2 * x)
    push_cast; linarith
  by_cases h1 : i + 1 < n
  · exact
      ⟨_, Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h1, rfl⟩, _, by
        rw [e, pow_succ, show (2 : ℝ) ^ i * 2 * t = 2 * (2 ^ i * t) by ring]⟩
  · obtain ⟨p, hp⟩ := h
    refine
      ⟨_, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩,
        ⌊2 * (2 ^ i * t)⌋ - 2 * ⌊2 ^ i * t⌋, ?_⟩
    rw [e]
    congr 1
    rw [Int.fract_eq_fract]
    refine ⟨p, ?_⟩
    have e1 : (2 : ℝ) * 2 ^ i = 2 ^ n := by rw [← pow_succ']; congr 1; omega
    rw [pow_zero, one_mul]; linear_combination t * e1 + hp

/--
**what is known about the root `r` of the wake**: `Θ` is one cycle of `n ≥ 2` angles, the two
angles `t < t'` around the critical value have exact period `n` and land at `α(c)` over the wake;
the parameter rays `t`, `t'` land at `r`;
the ray `t` of `f_r` lands at a point with `f_r^n(w) = w` and multiplier `1` -/
structure Root (Θ : Finset ℝ) (W : Set ℂ) (α : ℂ → ℂ) (n : ℕ) (t t' : ℝ) (r : ℂ) :
    Prop where
  po : Tun.Po n t t' r
  pair : Pair n t t'
  ang : Θ = orbT n t
  wp : W ⊆ ParamFacts.WP Phi t t' r
  sub : W ⊆ To Yb n t t'
  lan : ∀ c ∈ W, Lands (dyr Yb) c t (α c) ∧ Lands (dyr Yb) c t' (α c)
  par : ∃ w, Lands (dyr Yb) r t w ∧ (f r)^[n] w = w ∧ deriv (f r)^[n] w = 1
  clo : ∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r

/-- **the base**, with the equation for `W` -/
theorem exists_base_eq {d : ℂ} (hd : d ∈ Mrep) : ∃ Θ W α, Base Θ W α ∧ d ∈ W ∧ ∃ n t t' r,
    Root Θ W α n t t' r ∧ W = connectedComponentIn (cut Phi t t' r ∪ {c | 1 ≤ Gr c c})ᶜ d := by
  have I := MilS.itf
  have hc := hd.1
  have hb := not_Cb hd.2.1
  have X := I.dyn hc
  obtain ⟨z, n, s, hz, hn, hs, hl⟩ := I.exists_fix_ray McL.landing_per hc hb
  have hl2 : Lands Rb d (2 ^ 1 * s) z := by have := X.ld_iter hl 1; rwa
      [Function.iterate_one, hz] at this
  obtain ⟨j, t, t', C, -⟩ := sector_orb I.jan I.rays I.boe I.eq I.land hc (by omega)
      hs hl hl2 (not_fixed hn hs)
  rw [Function.iterate_fixed hz] at C
  have hT : d ∈ To Yb n t t' := ⟨def_conn I.boe (Gr_eq_zero hc) t, def_conn I.boe
      (Gr_eq_zero hc) t', z, (lands_M I.boe I.eq hc).2 C.land, (lands_M I.boe I.eq hc).2
      C.land', fix_rep hb hz (by omega)⟩
  have P := pair_of I.jan I.rays I.boe I.eq I.land hc C
  obtain ⟨r, hrM, l1, l2, ⟨w, w1, w2, w3⟩, c1, c2, -⟩ := core I.boe I.ext I.dh I.jan P hT
  have hPo : Tun.Po n t t' r := portrait_of P C.exact hrM l1 l2 ⟨w, w2, w3⟩
  have hwp : connectedComponentIn (cut Phi t t' r)ᶜ d = ParamFacts.WP Phi t t' r :=
      (connectedComponentIn_eq (mem_wake hPo c1 c2)).symm
  -- the skeleton
  set F : Set ℂ := cut Phi t t' r ∪ {c | 1 ≤ Gr c c} with hF
  have hFc : IsClosed F := (Crossing.isClosed_cut I.ext l1 l2).union (isClosed_le
      continuous_const gr_cont)
  have E := param_ex I.ext
  have hFp : IsPreconnected F := by
    have hr : ∀ φ, rayG Phi φ 1 ∈ {c | 1 ≤ Gr c c} := fun φ => (gr_ray φ one_pos).ge
    have h1 : F = ({c | 1 ≤ Gr c c} ∪ ry (rayG Phi) r t) ∪ ry (rayG Phi) r t' := by
      ext x; simp only [hF, cut, ry, mem_union]; tauto
    rw [h1]
    refine ((param_up one_pos).union _ (hr t) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
        (E.ry_conn l1)).union (rayG Phi t' 1) (Or.inl (hr t')) (Or.inr ⟨1,
        mem_Ioi.2 one_pos, rfl⟩) (E.ry_conn l2)
  have hFu : ¬ Bornology.IsBounded F := fun h => param_unb one_pos (h.subset subset_union_right)
  have hdF : d ∉ F := by
    rintro (h | h)
    · exact c1 h
    · have h : 1 ≤ Gr d d := h
      rw [gr_M hc] at h; linarith
  set W := connectedComponentIn Fᶜ d with hW
  have hWo : IsOpen W := hFc.isOpen_compl.connectedComponentIn
  have hWP : W ⊆ ParamFacts.WP Phi t t' r := hwp ▸ connectedComponentIn_mono _
      (compl_subset_compl.2 subset_union_left)
  have hWT : W ⊆ To Yb n t t' := hWP.trans (wp_sub hPo)
  obtain ⟨v, hv⟩ := land_fn I.boe P
  have hdW : d ∈ W := mem_connectedComponentIn hdF
  have hvan : AnalyticOnNhd ℂ v W := fun c h => (hv c (hWT h)).2.2.2
  have hvd : v d = z := tendsto_nhds_unique (hv d hT).1 ((lands_M I.boe I.eq hc).2 C.land)
  -- the landing point is fixed
  have hfix : EqOn (fun b => f b (v b)) v W := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun c h => ?_)
        hvan isPreconnected_connectedComponentIn hdW ?_
    · have := ((hvan c h).pow 2).add analyticAt_id; exact this
    · exact near_fix (n := n) hz (fix_rep hb hz (by omega)) (hvan d hdW).continuousAt hvd
        (by filter_upwards [hWo.mem_nhds hdW] with b h using (hv b (hWT h)).2.1)
  refine ⟨orbT n t, W, v, ⟨hWo, sc_comp hFc hFp hFu hdF, fun c h => ?_, fun c h => (hvan c
      h).differentiableAt.differentiableWithinAt, fun c h => ⟨hfix h, ?_⟩,
      by rw [orbT_card ⟨C.per, C.exact⟩]; exact hn, fun θ hθ => ?_, orbT_dbl C.per C.hn,
      fun c h θ hθ => ?_⟩, hdW, n, t, t', r, ⟨hPo, P, rfl, hWP, hWT, fun c h => ?_, ⟨w,
      w1, w2, w3⟩, fun x hx hxW => ?_⟩, rfl⟩
  · by_contra h1; exact connectedComponentIn_subset _ _ h (Or.inr (not_lt.1 h1))
  · have h1 := (hv c (hWT h)).2.2.1
    rw [(HasDerivAt.iterate _ ((FinOrb.differentiable_f c) (v c)).hasDerivAt (hfix h)
        n).deriv, norm_pow] at h1
    by_contra h2; exact absurd h1 (not_lt.2 (pow_le_one₀ (norm_nonneg _) (not_lt.1 h2)))
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hθ; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hθ
    have h1 := (hWT h).1
    have h2 : Def Yb c (2 ^ i * t) 0 := by simpa using h1.iter i
    have h3 := lands_iter h1 (hv c (hWT h)).1 i
    rw [Function.iterate_fixed (hfix h)] at h3
    have e : Int.fract (2 ^ i * t) = 2 ^ i * t + ((-⌊2 ^ i * t⌋ : ℤ) : ℝ) :=
        by push_cast; rw [← sub_eq_add_neg]; rfl
    rw [e]
    refine ⟨h2.add _, h3.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu using (dyr_add h2 le_rfl hu _).symm
  · have h1 := (hv c (hWT h)).1
    obtain ⟨-, -, y, y1, y2, -⟩ := hWT h
    exact ⟨h1, by rwa [tendsto_nhds_unique y1 h1] at y2⟩
  · by_cases h : x ∈ W
    · exact Or.inl h
    · have h1 : x ∈ F := Near.frontier_comp hFc d ⟨hxW, by rw [← hW, hWo.interior_eq]; exact h⟩
      rcases h1 with ((⟨u, hu, e⟩ | ⟨u, hu, e⟩) | e) | h1
      · exact absurd (by rw [e]; exact hx) (Crossing.rayG_notMem I.ext t hu)
      · exact absurd (by rw [e]; exact hx) (Crossing.rayG_notMem I.ext t' hu)
      · exact Or.inr e
      · have h1 : 1 ≤ Gr x x := h1
        rw [gr_M hx] at h1; linarith

/-- **the base** -/
theorem exists_base {d : ℂ} (hd : d ∈ Mrep) :
    ∃ Θ W α, Base Θ W α ∧ d ∈ W ∧ ∃ n t t' r, Root Θ W α n t t' r :=
  let ⟨Θ, W, α, B, hW, n, t, t', r, R, _⟩ := exists_base_eq hd;
  ⟨Θ, W, α, B, hW, n, t, t', r, R⟩

end MLC.Yoc
