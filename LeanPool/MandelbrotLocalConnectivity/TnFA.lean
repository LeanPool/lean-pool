/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLC

/-!
# The rotation number of the rays at a fixed point, in the logarithmic coordinate

`x` is a fixed point of `F = f_c^l` with multiplier `μ ≠ 0`; `N` rays land at `x`, with angles `th
r` in increasing order (`th (r + N) = th r + 1`), and `F` takes the ray `r` to the ray `r + ν`.
* `exists_lifts`: the logarithmic lifts `R r` of the rays at `x`, numbered in their order
  (`Lifts`). The order near `x` is that of the angles: the two orders are compared by
  `ArcOrder.Below`, without the Jordan curve theorem.
* `Lifts.mult`: there is ONE logarithm `L` of `μ` with `R (r + ν) (s + e) - R r s → L` for all `r`.
* `Lifts.turn`: so `R r (s + N e) - R r s → N L - 2πi ν`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.RayL MLC.ArcOrder MLC.FinOrb MLC.StarRot

variable {c x μ : ℂ} {Φ F : ℂ → ℂ} {N l : ℕ} {ν : ℤ} {e : ℝ} {R : ℤ → ℝ → ℂ} {th : ℤ → ℝ}

/--
the logarithmic lifts of `N` arcs to the fixed point `x` of `F`, in their order; `F` moves them by
`ν` places
-/
structure Lifts (F : ℂ → ℂ) (x : ℂ) (N : ℕ) (ν : ℤ) (e : ℝ) (R : ℤ → ℝ → ℂ) : Prop where
  pos : 0 < N
  arc : ∀ r, Arc (R r)
  per : ∀ r s, R (r + N) s = R r s + (2 * π : ℝ) * I
  dis : ∀ r r', r ≠ r' → Dis (R r) (R r')
  succ : ∀ r, Below (R r) (R (r + 1))
  dyn : ∀ r s, F (x + exp (R r s)) = x + exp (R (r + ν) (s + e))

namespace Lifts
variable (P : Lifts F x N ν e R)
include P

lemma add (r n : ℤ) (s : ℝ) : R (r + N * n) s = R r s + (2 * π * n : ℝ) * I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show r + (N : ℤ) * (n + 1) = r + N * n + N by ring, P.per, ih]; push_cast; ring
  | pred n ih =>
    have := P.per (r + N * (-n - 1)) s
    rw [show r + (N : ℤ) * (-n - 1) + N = r + N * (-n) by ring, ih] at this
    push_cast at this ⊢; linear_combination -this

lemma lt {r r' : ℤ} (h : r < r') : Below (R r) (R r') :=
  by
  have : ∀ n : ℕ, Below (R r) (R (r + 1 + n)) := fun n => by
    induction n with
    | zero => simpa using P.succ r
    | succ n ih =>
      have h1 := P.succ (r + 1 + n)
      rw [show r + 1 + (n : ℤ) + 1 = r + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact
        ih.trans (P.arc _) (P.arc _) (P.arc _) (P.dis _ _ (by omega))
          (P.dis _ _ (by push_cast; omega)) h1
  have h1 := this (r' - r - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show r + 1 + (r' - r - 1) = r' by ring] at h1

lemma lt_of {r r' : ℤ} (h : Below (R r) (R r')) (hne : r ≠ r') : r < r' := by
  by_contra h1
  exact h.not (P.arc _) (P.arc _) (P.dis _ _ hne) (P.lt (by omega))

/-- in the logarithmic coordinate `F` moves all lifts by the same number of places -/
lemma shift {ρ : ℝ} {G : ℂ → ℂ} (hG : LogForm F x x ρ G) :
    ∃ n : ℤ,
      ∀ r, ∀ᶠ s in atBot, G (R r s) = R (r + ν) (s + e) + (2 * π * n : ℝ) * I :=
  by
  have h1 : ∀ r, ∃ n : ℤ, ∀ᶠ s in atBot, G (R r s) = R (r + ν + N * n) (s + e) :=
    fun r =>
    by
    obtain ⟨n, hn⟩ :=
      hG.adjust (P.arc r) (g' := fun s => R (r + ν) (s + e)) ((P.arc _).shift e).cont
        fun s => by rw [P.dyn, add_sub_cancel_left]
    exact ⟨n, hn.mono fun s hs => by rw [hs, P.add]⟩
  choose n hn using h1
  set p : ℤ → ℤ := fun r => r + ν + N * n r with hp
  have hmono : ∀ r r', r < r' → p r < p r' := fun r r' h =>
    by
    have hne : p r ≠ p r' := fun h2 =>
      by
      obtain ⟨T, hT⟩ :=
        eventually_atBot.1
          ((hn r).and
            ((hn r').and
              (((P.arc r).bot.eventually_lt_atBot ρ).and
                ((P.arc r').bot.eventually_lt_atBot ρ))))
      obtain ⟨c1, c2, c3, c4⟩ := hT T le_rfl
      have c5 := hG.near _ _ c3 c4
      have c6 : r + ν + N * n r = r' + ν + N * n r' := h2
      rw [c1, c2, c6, sub_self, zero_sub, norm_neg] at c5
      have c7 : 0 < ‖R r T - R r' T‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (P.dis _ _ h.ne T T))
      linarith
    refine P.lt_of (below_shift (a := e) (b := e) ?_) hne
    exact
      (P.lt h).map (P.arc _) (P.arc _) ((P.arc _).shift e) ((P.arc _).shift e)
        (P.dis _ _ h.ne) hG.near ((hn r).mono fun s hs => hs.symm)
        ((hn r').mono fun s hs => hs.symm)
  have hper : ∀ r, p (r + N) = p r + N := fun r =>
    by
    by_contra hne
    obtain ⟨s, c1, c2⟩ := ((hn r).and (hn (r + N))).exists
    have c3 := hG.add (R r s) 1
    rw [c1, ← P.add, mul_one, c2, ← P.add, mul_one] at c3
    exact P.dis _ _ hne _ _ c3
  have hge : ∀ (r : ℤ) (m : ℕ), p r + m ≤ p (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hmono (r + m) (r + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega);
      push_cast at this ⊢; omega
  have hsucc : ∀ r, p (r + 1) = p r + 1 := fun r =>
    by
    have h1 := hmono r (r + 1) (by omega)
    have hk := P.pos
    have h2 := hge (r + 1) (N - 1)
    rw [show r + 1 + ((N - 1 : ℕ) : ℤ) = r + N by omega, hper] at h2
    omega
  have hN : (N : ℤ) ≠ 0 := by have := P.pos; omega
  have hc : ∀ r, n r = n 0 := fun r =>
    by
    have h2 : p r = p 0 + r := by
      induction r using Int.induction_on with
      | zero => simp
      | succ r ih => rw [hsucc, ih]; ring
      | pred r ih => have := hsucc (-r - 1); rw [sub_add_cancel, ih] at this; linarith
    have h3 : (N : ℤ) * n r = N * n 0 := by simp only [hp] at h2; linarith
    exact mul_left_cancel₀ hN h3
  exact ⟨n 0, fun r => (hn r).mono fun s hs => by rw [hs, hc r, P.add]⟩

/-- **One logarithm of the multiplier for all rays** -/
theorem mult (hF : AnalyticAt ℂ F x) (hx : F x = x) (hd : HasDerivAt F μ x) (hμ : μ ≠ 0)
    : ∃ L : ℂ, exp L = μ ∧ ∀ r, Tendsto (fun s => R (r + ν) (s + e) - R r s) atBot (𝓝 L) := by
  obtain ⟨ρ, G, hG⟩ := exists_logForm hF hx hd hμ
  obtain ⟨n, hn⟩ := P.shift hG
  -- the quotient `(F z - x) / (z - x)` near `x`
  have h1 : Tendsto (fun z : ℂ => (F (x + exp z) - x) / exp z / μ) (comap re atBot) (𝓝 1) := by
    have h2 : Tendsto (fun h : ℂ => h⁻¹ • (F (x + h) - F x)) (𝓝[≠] 0) (𝓝 μ) :=
        hasDerivAt_iff_tendsto_slope_zero.1 hd
    have h3 : Tendsto (fun z : ℂ => exp z) (comap re atBot) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
        ⟨tendsto_exp_comap_re_atBot, Eventually.of_forall fun z => exp_ne_zero z⟩
    have h4 := (h2.comp h3).div_const μ
    rw [div_self hμ] at h4
    refine h4.congr fun z => ?_
    simp only [Function.comp_apply, smul_eq_mul, hx]; rw [div_eq_inv_mul (F (x + exp z) - x)]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ∀ z : ℂ, z.re < ρ' → (F (x + exp z) - x) / exp z / μ ∈ slitPlane := by
    have := h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    obtain ⟨S, hS, h2⟩ := Filter.mem_comap.1 this
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 hS
    exact ⟨a, fun z hz => h2 (ha _ hz.le)⟩
  set σ := min ρ ρ' with hσ
  let H : Set ℂ := {z | z.re < σ}
  have hHp : IsPreconnected H := (convex_halfSpace_re_lt σ).isPreconnected
  have hHρ : ∀ z ∈ H, z.re < ρ := fun z hz => lt_of_lt_of_le hz (min_le_left _ _)
  have he : ∀ z ∈ H, exp (G z - z) = μ * ((F (x + exp z) - x) / exp z / μ) := fun z hz => by
    rw [exp_sub, hG.eq z (hHρ z hz)]; field_simp
  have hGc : ContinuousOn (fun z => G z - z) H := (hG.cont.mono hHρ).sub continuousOn_id
  have hvc : ContinuousOn (fun z => (F (x + exp z) - x) / exp z / μ) H := by
    refine ((continuous_exp.comp_continuousOn hGc).div_const μ).congr fun z hz => ?_
    simp only [Function.comp_apply]; rw [he z hz, mul_div_cancel_left₀ _ hμ]
  have hcst : ∀ z ∈ H, ∀ w ∈ H, (G z - z) - log ((F (x + exp z) - x) / exp z / μ) = (G w - w)
      - log ((F (x + exp w) - x) / exp w / μ) := fun z hz w hw =>
    Lin.lift_sub_log hHp hGc hvc (fun z hz => hρ' z (lt_of_lt_of_le hz (min_le_right _ _))) he hz hw
  set o : ℂ := ((σ - 1 : ℝ) : ℂ) with ho
  have hoH : o ∈ H := by change ((σ - 1 : ℝ) : ℂ).re < σ; rw [ofReal_re]; linarith
  set L₀ : ℂ := (G o - o) - log ((F (x + exp o) - x) / exp o / μ) with hL₀
  have hv0 : (F (x + exp o) - x) / exp o / μ ≠ 0 := slitPlane_ne_zero (hρ' o (lt_of_lt_of_le hoH
      (min_le_right _ _)))
  have hL : exp L₀ = μ := by rw [hL₀, exp_sub, he o hoH, exp_log hv0, mul_div_cancel_right₀ _ hv0]
  refine ⟨L₀ - (2 * π * n : ℝ) * I, ?_, fun r => ?_⟩
  · rw [exp_sub, hL, show ((2 * π * n : ℝ) : ℂ) * I = n * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, div_one]
  · have h2 : Tendsto (R r) atBot (comap re atBot) := tendsto_comap_iff.2 (P.arc r).bot
    have h3 := ((h1.comp h2).clog one_mem_slitPlane).const_add (L₀ - (2 * π * n : ℝ) * I)
    rw [log_one, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hn r, (P.arc r).bot.eventually_lt_atBot σ] with s h4 h5
    have h6 := hcst (R r s) h5 o hoH
    simp only [Function.comp_apply]
    rw [h4] at h6
    linear_combination -h6

omit P in
lemma steps {L : ℂ} (h : ∀ r, Tendsto (fun s => R (r + ν) (s + e) - R r s) atBot (𝓝 L))
    (m : ℕ) (r : ℤ) :
    Tendsto (fun s => R (r + m * ν) (s + m * e) - R r s) atBot (𝓝 (m * L)) := by
  induction m with
  | zero => simp
  | succ m
    ih =>
    have h1 :=
      ((h (r + m * ν)).comp (tendsto_atBot_add_const_right _ (m * e) tendsto_id)).add ih
    rw [show L + m * L = ((m + 1 : ℕ) : ℂ) * L by push_cast; ring] at h1
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply, id]
    rw [show r + (m : ℤ) * ν + ν = r + ((m + 1 : ℕ) : ℤ) * ν by push_cast; ring,
      show s + m * e + e = s + ((m + 1 : ℕ) : ℝ) * e by push_cast; ring]
    ring

/-- **The turn of a ray** after `N` steps -/
theorem turn {L : ℂ} (h : ∀ r, Tendsto (fun s => R (r + ν) (s + e) - R r s) atBot (𝓝 L))
    (r : ℤ) :
    Tendsto (fun s => R r (s + N * e) - R r s) atBot (𝓝 (N * L - 2 * π * I * ν)) :=
  by
  refine ((steps h N r).sub_const (2 * π * I * ν)).congr fun s => ?_
  rw [P.add]; push_cast; ring

end Lifts

/-- **The lifts of the rays at `x`** -/
theorem exists_lifts (hΦ : Boettcher c Φ) (hN : 0 < N)
    (hR : VertexRays N l ν x Φ th) :
    ∃ R : ℤ → ℝ → ℂ,
      Lifts (f c)^[l] x N ν (l * Real.log 2) R ∧
        ∀ r s, exp (R r s) = psi Φ (th r) s - x :=
  by
  have hW1 : ∀ r (s : ℝ), 1 < ‖exp (exp (s : ℂ) + 2 * π * I * th r)‖ := fun r s =>
    one_lt_arg _ (real_str s)
  have hWn :
    ∀ r (s : ℝ), ‖exp (exp (s : ℂ) + 2 * π * I * th r)‖ = Real.exp (Real.exp s) :=
    fun r s => by rw [norm_arg, ← ofReal_exp, ofReal_re]
  have hld : ∀ r, Ld (Crossing.rayG Φ) (th r) x := hR.land
  have hxK := ld_mem hΦ (hld 0)
  have hne_v : ∀ r (s : ℝ), psi Φ (th r) s ≠ x := fun r s h =>
    by
    have h1 := psi_Gr hΦ (th r) (real_str s)
    rw [h, hxK] at h1;
    linarith [re_exp_pos (real_str s)]
      -- the lifts, normalized at infinity
  have h1 :
    ∀ r,
      ∃ R : ℝ → ℂ,
        IsLog x (fun s => psi Φ (th r) s) R ∧
          Tendsto (fun s : ℝ => R s - (Real.exp s + 2 * π * I * th r)) atTop (𝓝 0) :=
    fun r =>
    by
    obtain ⟨M, hM⟩ := exists_isLog (psi_cont hΦ _) (hne_v r) (ld_iff.1 (hld r))
    have hinf :
      Tendsto (fun s : ℝ => exp (exp (s : ℂ) + 2 * π * I * th r)) atTop
        (Bornology.cobounded ℂ) :=
      by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [hWn]; exact Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
    have h2 :
      Tendsto (fun s : ℝ => exp (M s - (Real.exp s + 2 * π * I * th r))) atTop
        (𝓝 1) :=
      by
      have h3 :=
        (hΦ.norm.comp hinf).sub ((tendsto_inv₀_cobounded.comp hinf).const_mul x)
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun s => ?_
      rw [exp_sub, hM.eq, sub_div, ofReal_exp]; rfl
    obtain ⟨l, hl, h4⟩ :=
      log_tendsto (by have := hM.arc.cont; fun_prop) one_ne_zero h2
    obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hl
    refine ⟨_, hM.add (-n), ?_⟩
    have h5 := h4.sub_const (n * (2 * π * I))
    rw [sub_self] at h5
    refine h5.congr fun s => ?_
    push_cast; ring
  choose R hRl hRt using h1
  have hth : ∀ r n : ℤ, th (r + N * n) = th r + n := fun r n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show r + (N : ℤ) * (n + 1) = r + N * n + N by ring, hR.per, ih]; push_cast;
      ring
    | pred n ih =>
      have := hR.per (r + N * (-n - 1))
      rw [show r + (N : ℤ) * (-n - 1) + N = r + N * (-n) by ring, ih] at this
      push_cast at this ⊢; linarith
  have hRp : ∀ r (n : ℤ) s, R (r + N * n) s = R r s + (2 * π * n : ℝ) * I :=
    fun r n =>
    by
    have e1 : (fun s : ℝ => psi Φ (th (r + N * n)) s) = fun s : ℝ => psi Φ (th r) s :=
      funext fun s => by rw [hth, psi_add]
    obtain ⟨m, hm⟩ := (hRl r).unique (by have := hRl (r + N * n); rwa [e1] at this)
    have h3 := (hRt (r + N * n)).sub (hRt r)
    rw [sub_zero, hm] at h3
    have h4 :
      Tendsto (fun _ : ℝ => ((2 * π * m : ℝ) * I - 2 * π * I * n : ℂ)) atTop (𝓝 0) :=
      h3.congr fun s => by rw [hth]; push_cast; ring
    have h5 := tendsto_nhds_unique tendsto_const_nhds h4
    have h6 : (m : ℂ) = n :=
      by
      have : (2 * π * I : ℂ) * (m - n) = 0 := by rw [← h5]; push_cast; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_pi_I_ne_zero)
    have h7 : m = n := by exact_mod_cast h6
    intro s; rw [hm, h7]
  have hRd : ∀ r r', r ≠ r' → Dis (R r) (R r') := fun r r' hne s t h =>
    by
    have h2 := congrArg exp h
    rw [(hRl r).eq, (hRl r').eq, sub_left_inj] at h2
    obtain ⟨m, hm⟩ := psi_eq hΦ (real_str s) (real_str t) h2
    have h4 : s = t :=
      Real.exp_injective
        (by have := congrArg Complex.re hm; simpa [exp_ofReal_re] using this)
    have h3 : 2 * π * th r = 2 * π * th r' + m * (2 * π) := by
      have := congrArg Complex.im hm; simpa [exp_ofReal_im] using this
    subst h4
    have h7 : th r = th r' + m :=
      by
      have := Real.pi_ne_zero
      have h5 : 2 * π * (th r - th r' - m) = 0 := by linarith
      have := (mul_eq_zero.1 h5).resolve_left (by positivity)
      linarith
    have h8 : r = r' + N * m := hR.mono.injective (by rw [h7, hth])
    rw [h8, hRp] at h
    have h9 : m = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im h
    exact hne (by rw [h8, h9]; ring)
  have hre : ∀ r, Tendsto (fun s => (R r s).re) atTop atTop := fun r =>
    by
    have h2 := (continuous_re.tendsto _).comp (hRt r)
    refine (h2.add_atTop Real.tendsto_exp_atTop).congr fun s => ?_
    have h3 : (Real.exp s + 2 * π * I * th r : ℂ).re = Real.exp s := by
      rw [add_re, ofReal_re]; simp
    rw [Function.comp_apply, sub_re, h3, sub_add_cancel]
  have him : ∀ r, Tendsto (fun s => (R r s).im) atTop (𝓝 (2 * π * th r)) := fun r =>
    by
    have h2 := ((continuous_im.tendsto _).comp (hRt r)).add_const (2 * π * th r)
    rw [zero_im, zero_add] at h2
    refine h2.congr fun s => ?_
    simp
  refine
    ⟨R, ⟨hN, fun r => (hRl r).arc, fun r s => ?_, hRd, fun r => ?_, fun r s => ?_⟩,
      fun r => (hRl r).eq⟩
  · have := hRp r 1 s
    rwa [mul_one, Int.cast_one, mul_one] at this
  · have hd := hRd r (r + 1) (by omega)
    rcases below_or (hRl r).arc (hRl (r + 1)).arc hd with h | h
    · exact h
    · have :=
        h.le_end (hRl _).arc (hRl _).arc hd.symm
          (fun s => by
            filter_upwards [(hre r).eventually_gt_atTop (R r s).re,
              (hre r).eventually_gt_atTop (R (r + 1) s).re,
              (hre (r + 1)).eventually_gt_atTop (R r s).re,
              (hre (r + 1)).eventually_gt_atTop (R (r + 1) s).re] with t a1 a2 a3
              a4 using ⟨a4, a3, a2, a1⟩)
          (him _) (him _)
      have h2 := hR.mono (lt_add_one r)
      have h3 := le_of_mul_le_mul_left this Real.two_pi_pos
      linarith
  · obtain ⟨m, hm⟩ := hR.rot r
    rw [(hRl r).eq, (hRl (r + ν)).eq, add_sub_cancel, add_sub_cancel,
      psi_step hΦ l _ (real_str s), hm, psi_add]
    push_cast; rfl

end MLC.TnF
