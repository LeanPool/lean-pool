/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRF
public import LeanPool.MandelbrotLocalConnectivity.StarRotC

/-!
# The wake theorem for all parameters, I: which rays land together outside `M`

Paper proof: notes-review/WakeRoot-proof.md, Section 2, step (b).
* `polar`: the polar coordinates of an injective holomorphic function on the outside of a disc
  form a system `StarRot.Ex`; `param_ex` for the parameter rays, `dyn_ex` for the dynamic rays
  above the critical potential, for every `c`;
* `half`: for `c ∉ M` of angle `τ` the rays `τ/2`, `τ/2 + 1/2` land at the critical point `0`,
  from above;
* `same_side`: two rays that exist and land together have angles on the same side of `τ/2`, `τ/2 +
  1/2`;
* `angle_mem`: **if the rays `t < t'`, fixed by `2^n`, land together for a parameter `c ∉ M` of
  angle `τ`, and `2^(n-1) (t' - t) ≠ (t' - t)/2` in `ℝ/ℤ`, then `τ` is between `t` and `t'`.**
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.WakeD
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.DynR
open MLC.Crossing (rayG)
open MLC.StarRot (Ex Ld ry)

/-! ## 1. Polar coordinates -/

/-- the image of an open set of (angle, potential) -/
lemma polar_open {F : ℂ → ℂ} {s : ℝ} (hF : DifferentiableOn ℂ F {w | Real.exp s < ‖w‖})
    (hi : InjOn F {w | Real.exp s < ‖w‖}) {O : Set (ℝ × ℝ)} (hO : O ⊆ univ ×ˢ Ioi s)
    (hOo : IsOpen O) : IsOpen ((fun q : ℝ × ℝ => rayG F q.1 q.2) '' O) :=
  by
  let O' : Set ℂ := {ζ | (ζ.im / (2 * π), ζ.re) ∈ O}
  have hO' : IsOpen O' :=
    hOo.preimage (f := fun ζ : ℂ => (ζ.im / (2 * π), ζ.re)) (by fun_prop)
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have he :
    ∀ θ t : ℝ, (t + 2 * π * I * θ : ℂ).re = t ∧ (t + 2 * π * I * θ : ℂ).im = 2 * π * θ :=
    fun θ t => by constructor <;> simp
  have h1 : (fun q : ℝ × ℝ => rayG F q.1 q.2) '' O = (fun ζ => F (exp ζ)) '' O' :=
    by
    ext z; constructor
    · rintro ⟨⟨θ, t⟩, h, rfl⟩
      refine ⟨t + 2 * π * I * θ, ?_, rfl⟩
      change (_, _) ∈ O
      rw [(he θ t).1, (he θ t).2, mul_div_cancel_left₀ _ hp]; exact h
    · rintro ⟨ζ, h, rfl⟩
      refine ⟨_, h, ?_⟩
      simp only [rayG]
      congr 2
      apply Complex.ext
      · rw [(he _ _).1]
      · rw [(he _ _).2]; field_simp
  let U : Set ℂ := (closedBall (0 : ℂ) (Real.exp s))ᶜ
  have hU : U = {w | Real.exp s < ‖w‖} := by ext w; simp [U]
  have hw : exp '' O' ⊆ U := by
    rintro _ ⟨ζ, h, rfl⟩; rw [hU, mem_ofPred_eq, norm_exp]; exact Real.exp_lt_exp.2 (hO h).2
  have han : AnalyticOnNhd ℂ F U := (hU ▸ hF).analyticOnNhd isClosed_closedBall.isOpen_compl
  rw [h1, show (fun ζ => F (exp ζ)) '' O' = F '' (exp '' O') by rw [image_image]]
  rcases han.is_constant_or_isOpen (Pseudo.conn_ext (Real.exp_pos s)).isPreconnected with
    ⟨v, h2⟩ | h2
  · exfalso
    have m : ∀ x : ℝ, 0 < x → ((Real.exp s + x : ℝ) : ℂ) ∈ U := fun x hx => by
      rw [hU, mem_ofPred_eq, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have :=
      hi (hU ▸ m 1 one_pos) (hU ▸ m 2 two_pos)
        ((h2 _ (m 1 one_pos)).trans (h2 _ (m 2 two_pos)).symm)
    have := ofReal_injective this; linarith
  · exact h2 _ hw (isOpenMap_exp _ hO')

/-- **Polar coordinates** of an injective holomorphic function on the outside of a disc. -/
lemma polar {F : ℂ → ℂ} {s : ℝ} (hF : DifferentiableOn ℂ F {w | Real.exp s < ‖w‖})
    (hi : InjOn F {w | Real.exp s < ‖w‖}) {K : Set ℂ} (hK : ∀ θ t, s < t → rayG F θ t ∉ K)
    (hinf :
      ∀ B : Set ℂ, Bornology.IsBounded B → ∃ T : ℝ, ∀ θ t, T ≤ t → s < t → rayG F θ t ∉ B) :
    Ex (fun θ u => rayG F θ (s + u)) K
    where
  cont :=
    hF.continuousOn.comp (f := fun q : ℝ × ℝ => exp (((s + q.2 : ℝ) : ℂ) + 2 * π * I * q.1))
      (by fun_prop) fun q hq => by
        rw [mem_ofPred_eq, Crossing.norm_exp_ray]
        exact Real.exp_lt_exp.2 (by linarith [mem_Ioi.1 hq.2])
  opn O hO
    hOo :=
    by
    have h1 :=
      polar_open hF hi (O := (fun q : ℝ × ℝ => (q.1, q.2 - s)) ⁻¹' O)
        (fun q hq =>
          ⟨mem_univ _, by have := (hO hq).2; simp only [mem_Ioi] at this ⊢; linarith⟩)
        (hOo.preimage (by fun_prop))
    convert h1 using 1
    ext z; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨(q.1, s + q.2), by simpa using hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, hq, by simp⟩
  inj θ θ' t t' ht
    ht' :=
    by
    have m :
      ∀ θ t : ℝ,
        0 < t → exp (((s + t : ℝ) : ℂ) + 2 * π * I * θ) ∈ {w : ℂ | Real.exp s < ‖w‖} :=
      fun θ t ht => by
        rw [mem_ofPred_eq, Crossing.norm_exp_ray]
        exact Real.exp_lt_exp.2 (by linarith)
    constructor
    · intro e
      have h1 := hi (m θ t ht) (m θ' t' ht') e
      have h0 := congrArg norm h1
      rw [Crossing.norm_exp_ray, Crossing.norm_exp_ray, Real.exp_eq_exp] at h0
      obtain rfl : t = t' := by linarith
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨rfl, -k, ?_⟩
      have h2 := congrArg Complex.im hk
      simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
        im_ofNat, intCast_re, intCast_im] at h2
      have hp : (2 * π : ℝ) ≠ 0 := by positivity
      refine mul_left_cancel₀ hp ?_
      push_cast; linarith
    · rintro ⟨rfl, n, rfl⟩
      simp only [rayG]; congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
  inf B
    hB := by
    obtain ⟨T, hT⟩ := hinf B hB
    exact ⟨T - s, fun θ t h ht => hT θ (s + t) (by linarith) (by linarith)⟩
  esc θ t ht := hK θ _ (by linarith)

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {c : ℂ} {τ g : ℝ} {n : ℕ} {t t' : ℝ}

/-- a point outside a bounded set, from the Green function -/
lemma out_of_gr {G : ℂ → ℝ} (hG : Continuous G) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    ∃ T : ℝ, ∀ z, T < G z → z ∉ B :=
  by
  obtain ⟨C, hC⟩ := (hB.isCompact_closure.image hG).bddAbove
  exact ⟨C, fun z hz h => not_lt.2 (hC ⟨_, subset_closure h, rfl⟩) hz⟩

/-- the parameter rays -/
theorem param_ex (hΦ : Crossing.ExtMap Φ) : Ex (rayG Φ) M :=
  by
  have h :=
    polar (F := Φ) (s := 0) (by rw [Real.exp_zero]; exact hΦ.diff)
      (by rw [Real.exp_zero]; exact hΦ.inj) (K := M)
      (fun θ t ht => Crossing.rayG_notMem hΦ θ ht) fun B hB =>
      by
      obtain ⟨T, hT⟩ := out_of_gr Btt.Gr0_cont hB
      exact ⟨2 * T + 1, fun θ t h ht => hT _ (by rw [param_gr hΦ θ ht]; linarith)⟩
  simpa only [zero_add] using h

/-- the dynamic rays above the potential of the critical point -/
theorem dyn_ex (hY : Boe Y) (c : ℂ) :
    Ex (fun θ u => DynR.top Y c θ (Gr c 0 + u)) {z | Gr c z ≤ Gr c 0} :=
  by
  have h0 := Gr_nonneg c 0
  have m : ∀ w : ℂ, Real.exp (Gr c 0) < ‖w‖ → 1 < ‖w‖ ∧ Gr c 0 < Real.log ‖w‖ := fun w hw =>
    ⟨(Real.one_le_exp h0).trans_lt hw,
      (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hw)).2 hw⟩
  refine
    polar (fun w hw => ?_)
      (fun w hw w' hw' e => hY.inj w w' c (m w hw).1 (m w hw).2 (m w' hw').1 (m w' hw').2 e)
      (fun θ t ht h => ?_) fun B hB => ?_
  · exact
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, c))
          (hY.an w c (m w hw).1 (m w hw).2)
          (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · have h1 : Gr c (DynR.top Y c θ t) ≤ Gr c 0 := h
    rw [top_gr hY ht] at h1; linarith
  · obtain ⟨T, hT⟩ := out_of_gr (Delay.Gr_continuous c) hB
    refine ⟨T + 1, fun θ t h ht => hT _ ?_⟩
    change T < Gr c (DynR.top Y c θ t)
    rw [top_gr hY ht]; linarith

/-! ## 2. The rays `τ/2`, `τ/2 + 1/2` -/

section
variable (hY : Boe Y)
include hY

/--
from above, the two preimages of the ray through the critical value land at the critical point
-/
lemma half (hg : g = 2 * Gr c 0) (h0 : 0 < Gr c 0) (hc : DynR.top Y c τ g = c) {A : ℝ}
    (hA : ∃ m : ℤ, 2 * A = τ + m) : Ld (fun θ u => DynR.top Y c θ (Gr c 0 + u)) A 0 :=
  by
  obtain ⟨m, hm⟩ := hA
  have h1 : Tendsto (fun u : ℝ => DynR.top Y c τ (2 * (Gr c 0 + u))) (𝓝[>] 0) (𝓝 c) :=
    by
    have h2 : ContinuousAt (fun u : ℝ => DynR.top Y c τ (2 * (Gr c 0 + u))) 0 :=
      by
      refine
        ContinuousAt.comp (g := DynR.top Y c τ) (f := fun u : ℝ => 2 * (Gr c 0 + u))
          ((top_contOn hY c τ).continuousAt (Ioi_mem_nhds ?_)) (by fun_prop)
      linarith
    have h3 := h2.tendsto
    rw [add_zero, ← hg, hc] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => DynR.top Y c A (Gr c 0 + u) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    by
    have h3 := h1.sub_const c
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h4 :=
      top_iter hY (c := c) (θ := A) (t := Gr c 0 + u) (by linarith [mem_Ioi.1 hu]) 1
    rw [pow_one, hm, top_add, Function.iterate_one] at h4
    rw [← h4, f]; ring
  have h3 := h2.norm
  rw [norm_zero] at h3
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  refine h4.congr fun u => ?_
  rw [Function.comp, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/--
a ray that exists, with its landing point, is disjoint from the two rays that land at the critical
point
-/
lemma disj (h0 : 0 < Gr c 0) {θ A : ℝ} (hD : Def Y c θ 0) {y : ℂ} (hy : Gr c y = 0)
    (hA : ∀ m : ℤ, θ ≠ A + m) :
    Disjoint ({ y } ∪ dyr Y c θ '' Ioi 0)
      (ry (fun θ u => DynR.top Y c θ (Gr c 0 + u)) 0 A) :=
  by
  have hr := hD.ray le_rfl
  refine disjoint_left.2 ?_
  rintro z (rfl | ⟨u, hu, rfl⟩) (hz | ⟨v, hv, hz⟩)
  · rw [mem_singleton_iff.1 hz] at hy; linarith
  · have hv : (0 : ℝ) < v := hv
    have hz : DynR.top Y c A (Gr c 0 + v) = z := hz
    have := top_gr hY (c := c) (θ := A) (t := Gr c 0 + v) (by linarith)
    rw [hz, hy] at this; linarith
  · exact hr.ne u hu 0 hz
  · have hv : (0 : ℝ) < v := hv
    have hz : DynR.top Y c A (Gr c 0 + v) = dyr Y c θ u := hz
    have h1 := top_gr hY (c := c) (θ := A) (t := Gr c 0 + v) (by linarith)
    rw [hz, dyr_gr hY hD le_rfl hu] at h1
    rw [dyr_top hY (by rw [h1]; linarith), ← h1] at hz
    obtain ⟨-, m, hm⟩ := top_inj hY (by linarith) (by linarith) hz
    exact hA m hm

/-- **Two rays that land together are on the same side of the critical point.** -/
theorem same_side (hJ : Fib.Janiszewski) (hg : g = 2 * Gr c 0) (h0 : 0 < Gr c 0)
    (hc : DynR.top Y c τ g = c) {a b : ℝ} (ha : Def Y c a 0) (hb : Def Y c b 0) {y : ℂ}
    (hy : Gr c y = 0) (hla : Pseudo.Lands (dyr Y) c a y) (hlb : Pseudo.Lands (dyr Y) c b y)
    {i j : ℤ} (h1 : a + i ∈ Ioo (τ / 2) (τ / 2 + 1 / 2))
    (h2 : b + j ∈ Ioo (τ / 2 + 1 / 2) (τ / 2 + 1)) : False :=
  by
  have noint : ∀ x : ℝ, 0 < x → x < 1 → ∀ m : ℤ, x ≠ m := fun x h h' m e =>
    by
    rw [e] at h h'
    have h : (0 : ℤ) < m := by exact_mod_cast h
    have h' : m < (1 : ℤ) := by exact_mod_cast h'
    omega
  have E := dyn_ex hY c
  have hA := half hY hg h0 hc (A := τ / 2) ⟨0, by push_cast; ring⟩
  have hB := half hY hg h0 hc (A := τ / 2 + 1 / 2) ⟨1, by push_cast; ring⟩
  let C : Set ℂ := ({ y } ∪ dyr Y c a '' Ioi 0) ∪ ({ y } ∪ dyr Y c b '' Ioi 0)
  have hconn :
    ∀ {θ : ℝ},
      Def Y c θ 0 →
        Pseudo.Lands (dyr Y) c θ y → IsPreconnected ({ y } ∪ dyr Y c θ '' Ioi 0) :=
    fun {θ} hD hl =>
    by
    have h3 : IsPreconnected (dyr Y c θ '' Ioi 0) :=
      isPreconnected_Ioi.image _ (hD.ray le_rfl).cont
    refine h3.subset_closure subset_union_right ?_
    rintro z (rfl | hz)
    · exact
        mem_closure_of_tendsto hl
          (by filter_upwards [self_mem_nhdsWithin] with t ht using ⟨t, ht, rfl⟩)
    · exact subset_closure hz
  have hC : IsPreconnected C :=
    (hconn ha hla).union y (Or.inl rfl) (Or.inl rfl) (hconn hb hlb)
  have hmem :
    ∀ {θ : ℝ} {k : ℤ},
      Def Y c θ 0 → DynR.top Y c (θ + k) (Gr c 0 + 1) ∈ dyr Y c θ '' Ioi 0 :=
    fun {θ k} _ =>
    by
    refine ⟨Gr c 0 + 1, by simp only [mem_Ioi]; linarith, ?_⟩
    rw [dyr_top hY (by linarith), top_add]
  refine
    E.sep hJ hA hB (fun θ u hu => ?_) (by linarith) (by linarith) h1 (β := b + j)
      ⟨h2.1, by linarith [h2.2]⟩ one_pos one_pos hC (Or.inl (Or.inr (hmem ha)))
      (Or.inr (Or.inr (hmem hb))) ?_
  · exact top_ne hY (by linarith) 0
  · refine fun z hz hz' => ?_
    have d1 : ∀ m : ℤ, a ≠ τ / 2 + m := fun m e =>
      noint (a + i - τ / 2) (by linarith [h1.1]) (by linarith [h1.2]) (m + i)
        (by rw [e]; push_cast; ring)
    have d2 : ∀ m : ℤ, a ≠ τ / 2 + 1 / 2 + m := fun m e =>
      noint (τ / 2 + 1 / 2 - (a + i)) (by linarith [h1.2]) (by linarith [h1.1]) (-(m + i))
        (by rw [e]; push_cast; ring)
    have d3 : ∀ m : ℤ, b ≠ τ / 2 + m := fun m e =>
      noint (b + j - τ / 2) (by linarith [h2.1]) (by linarith [h2.2]) (m + j)
        (by rw [e]; push_cast; ring)
    have d4 : ∀ m : ℤ, b ≠ τ / 2 + 1 / 2 + m := fun m e =>
      noint (b + j - (τ / 2 + 1 / 2)) (by linarith [h2.1]) (by linarith [h2.2]) (m + j)
        (by rw [e]; push_cast; ring)
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    exacts [disjoint_left.1 (disj hY h0 ha hy d1) hz hz',
      disjoint_left.1 (disj hY h0 ha hy d2) hz hz',
      disjoint_left.1 (disj hY h0 hb hy d3) hz hz',
      disjoint_left.1 (disj hY h0 hb hy d4) hz hz']

/-! ## 3. The angle of the parameter -/

omit hY in
/-- an angle that is not on one of the two rays is on one of the two sides -/
lemma side {a τ : ℝ} (h : ∀ m : ℤ, 2 * a ≠ τ + m) :
    ∃ i : ℤ,
      a + i ∈ Ioo (τ / 2) (τ / 2 + 1 / 2) ∨ a + i ∈ Ioo (τ / 2 + 1 / 2) (τ / 2 + 1) :=
  by
  let k := ⌊a - τ / 2⌋
  have h1 := Int.floor_le (a - τ / 2); have h2 := Int.lt_floor_add_one (a - τ / 2)
  have e0 : a + (-k : ℤ) ≠ τ / 2 := fun e => h (2 * k) (by push_cast at e ⊢; linarith)
  have e1 : a + (-k : ℤ) ≠ τ / 2 + 1 / 2 := fun e =>
    h (2 * k + 1) (by push_cast at e ⊢; linarith)
  refine ⟨-k, ?_⟩
  have h3 : τ / 2 ≤ a + (-k : ℤ) := by push_cast; linarith
  have h4 : a + (-k : ℤ) < τ / 2 + 1 := by push_cast; linarith
  rcases lt_or_gt_of_ne e1 with h5 | h5
  · exact Or.inl ⟨lt_of_le_of_ne h3 e0.symm, h5⟩
  · exact Or.inr ⟨h5, h4⟩

/-- **The angle of a parameter outside `M` for which the rays `t`, `t'` land together is between
`t` and `t'`.** -/
theorem angle_mem (hJ : Fib.Janiszewski) (hg : g = 2 * Gr c 0) (h0 : 0 < Gr c 0) (hc : DynR.top Y
    c τ g = c) (hn : 0 < n) (ht : 0 < t) (htt : t < t') (ht' : t' < 1) (hper : ∃ m : ℤ,
    2 ^ n * t = t + m)
    (hper' : ∃ m : ℤ, 2 ^ n * t' = t' + m) (hsh : ∀ m : ℤ, 2 ^ (n - 1) * (t' - t) ≠ (t' - t)
        / 2 + m) (hD : Def Y c t 0) (hD' : Def Y c t' 0) {y : ℂ} (hl : Pseudo.Lands (dyr Y) c t y)
        (hl' : Pseudo.Lands (dyr Y) c t' y) :
    ∃ m : ℤ, τ + m ∈ Ioo t t' := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hsh
  obtain ⟨p, hp⟩ := hper; obtain ⟨p', hp'⟩ := hper'
  have hgc : Gr c 0 < g := by linarith
  have na := (def_iff hY hgc hc).1 hD N
  have nb := (def_iff hY hgc hc).1 hD' N
  rw [pow_succ', mul_assoc] at hp hp'
  simp only [pow_succ', mul_assoc] at na nb
  set a := 2 ^ N * t with ha
  set b := 2 ^ N * t' with hb
  have hyf : (f c)^[N + 1] y = y := lands_fix hD ⟨p, by rw [pow_succ', mul_assoc]; exact hp⟩ hl
  have hy : Gr c ((f c)^[N] y) = 0 := by
    have h1 : Gr c y = 0 := by
      have h2 := Gr_iter c y (N + 1)
      rw [hyf] at h2
      have h3 : (2 : ℝ) ≤ 2 ^ (N + 1) := by
        rw [pow_succ]
        linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := N)]
      nlinarith [Gr_nonneg c y]
    rw [Gr_iter, h1, mul_zero]
  have hDa : Def Y c a 0 := by have := hD.iter N; rwa [mul_zero] at this
  have hDb : Def Y c b 0 := by have := hD'.iter N; rwa [mul_zero] at this
  have la := lands_iter hD hl N
  have lb := lands_iter hD' hl' N
  obtain ⟨i, hi⟩ := side na
  obtain ⟨j, hj⟩ := side nb
  -- both on the same side, with the distance to the side
  obtain ⟨σ, s, s', hs, hs', e, e'⟩ : ∃ (σ : ℤ) (s s' : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ s' ∈ Ioo (0 : ℝ)
      1 ∧ 2 * (a + i) = τ + s + σ ∧ 2 * (b + j) = τ + s' + σ := by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact ⟨0, 2 * (a + i) - τ, 2 * (b + j) - τ, ⟨by linarith [hi.1], by linarith [hi.2]⟩,
        ⟨by linarith [hj.1], by linarith [hj.2]⟩, by push_cast; ring, by push_cast; ring⟩
    · exact (same_side hY hJ hg h0 hc hDa hDb hy la lb hi hj).elim
    · exact (same_side hY hJ hg h0 hc hDb hDa hy lb la hj hi).elim
    · exact ⟨1, 2 * (a + i) - τ - 1, 2 * (b + j) - τ - 1, ⟨by linarith [hi.1], by linarith
        [hi.2]⟩, ⟨by linarith [hj.1], by linarith [hj.2]⟩, by push_cast; ring, by push_cast; ring⟩
  have e1 : t = τ + s + (σ - 2 * i - p : ℤ) := by push_cast; linarith
  have e2 : t' = τ + s' + (σ - 2 * j - p' : ℤ) := by push_cast; linarith
  set u : ℤ := σ - 2 * i - p
  set u' : ℤ := σ - 2 * j - p'
  have h1 : (-1 : ℝ) < (u' - u : ℤ) := by push_cast; linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h2 : ((u' - u : ℤ) : ℝ) < 2 := by push_cast; linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h1 : (-1 : ℤ) < u' - u := by exact_mod_cast h1
  have h2 : u' - u < (2 : ℤ) := by exact_mod_cast h2
  rcases (by omega : u' = u ∨ u' = u + 1) with h3 | h3
  · -- the two halves differ by half of the distance
    exfalso
    refine hsh (i - j) ?_
    have h4 : 2 ^ N * (t' - t) = b - a := by rw [ha, hb]; ring
    rw [h3] at e2
    rw [h4]; push_cast; linarith
  · refine ⟨u + 1, ?_, ?_⟩
    · push_cast; linarith [hs.2]
    · rw [h3] at e2; push_cast at e2 ⊢; linarith [hs'.1]

end

end MLC.WakeD
