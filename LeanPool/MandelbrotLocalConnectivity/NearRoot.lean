/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.Return

/-! # The cycle near the root, [Jas26b, Section 15]

`Cyc C Λ` is the setting of [Jas26b, 15.1-15.4]: the cycle `W` of a satellite component as a
function of
`s = log (μ - 1)`, `Re s < Λ`. The limits "`k → ∞`, `μ → 1`, uniformly in `i`" are the filter
`Cyc.lim`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-- `P_k` of Lemma 15.1(d). -/
noncomputable def Pk (k : ℕ) (x : ℂ) : ℂ :=
  ((1 + (exp (2 * π * I / k) - 1) * x) ^ (k + 1) - (1 + (exp (2 * π * I / k) - 1) * x)) /
    (k * (exp (2 * π * I / k) - 1))

/-- The setting of [Jas26b, Section 15]. -/
structure Cyc (C Λ : ℝ) where
  /-- The period of the satellite cycle. -/
  n : ℕ
  /-- The satellite denominator. -/
  k : ℕ
  /-- The shift of order `k` in the period cycle. -/
  h : ℕ
  /-- The parameter as a function in the logarithmic root chart. -/
  c : ℂ → ℂ
  /-- The labeled satellite points in logarithmic root coordinates. -/
  w : ℤ → ℂ → ℂ
  n_pos : 0 < n
  two_le : 2 ≤ k
  /-- `h` has order `k` modulo `n` (definition of `h`) -/
  kh : (n : ℤ) ∣ k * h
  ord : ∀ r : ℕ, 0 < r → r < k → ¬(n : ℤ) ∣ r * h
  per : ∀ i, w (i + n) = w i
  /-- `c = ψ_H(1 + e^s)`; [Jas26b, Theorem 2.1] (NEW) -/
  c_diff : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ c s
  c_turn : ∀ s : ℂ, s.re < Λ → c (s + 2 * π * I) = c s
  /-- the labels continue holomorphically, Lemma 4.1(c) -/
  w_diff : ∀ i, ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ (w i) s
  /-- Lemma 15.1(b), NEW -/
  w_turn : ∀ i, ∀ s : ℂ, s.re < Λ → w i (s + 2 * π * I) = w (i + h) s
  dyn : ∀ i, ∀ s : ℂ, s.re < Λ → f (c s) (w i s) = w (i + 1) s
  mult : ∀ i, ∀ s : ℂ, s.re < Λ → HasDerivAt ((f (c s))^[n]) (1 + exp s) (w i s)
  ne : ∀ i j, ∀ s : ℂ, s.re < Λ → ¬(n : ℤ) ∣ j - i → w j s ≠ w i s
  /-- Proposition 15.3, NEW -/
  near :
    ∀ i j,
      ∀ s : ℂ, s.re < Λ → ¬(n : ℤ) ∣ j - i → ‖w (i + h) s - w i s‖ ≤ C * ‖w j s - w i s‖
  /-- Corollary 4.2(b), NEW -/
  free :
    ∀ M : ℕ,
      ∀ s : ℂ, s.re < Λ - Real.log (M + 3) → ∀ l ≤ (M + 1) * n, ∀ i, (f (c s))^[l] 0 ≠ w i s
  /-- Lemma 15.1(d), NEW -/
  root :
    ∀ i,
      ∀ x : ℂ,
        Tendsto
          (fun s =>
            (((f (c s))^[n] (w i s + (w (i + h) s - w i s) * x) - w i s) /
                  (w (i + h) s - w i s) -
                x) /
              exp s)
          (comap re atBot) (𝓝 (Pk k x))

namespace Cyc
variable {C Λ : ℝ} (Z : Cyc C Λ)

/-- the edge `δ_i` -/
def δ (i : ℤ) (s : ℂ) : ℂ := Z.w (i + Z.h) s - Z.w i s

/-- the partial return in directed coordinates -/
noncomputable def ret (i : ℤ) (l : ℕ) (s x : ℂ) : ℂ :=
  ((f (Z.c s))^[l] (Z.w i s + Z.δ i s * x) - Z.w (i + l) s) / Z.δ (i + l) s

lemma not_dvd_h : ¬ (Z.n : ℤ) ∣ Z.h := by
  have := Z.ord 1 one_pos Z.two_le; simpa using this

variable {Z} {s : ℂ}

lemma δ_ne (hs : s.re < Λ) (i : ℤ) : Z.δ i s ≠ 0 :=
  sub_ne_zero.2 (Z.ne _ _ s hs (by simpa using Z.not_dvd_h))

lemma iter_w (hs : s.re < Λ) (i : ℤ) (l : ℕ) : (f (Z.c s))^[l] (Z.w i s) = Z.w (i + l) s := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, Z.dyn _ s hs]; push_cast; ring_nf

lemma phys (hs : s.re < Λ) (i : ℤ) (l : ℕ) (x : ℂ) :
    Z.w (i + l) s + Z.δ (i + l) s * Z.ret i l s x = (f (Z.c s))^[l] (Z.w i s + Z.δ i s * x) := by
  rw [ret, mul_div_cancel₀ _ (δ_ne hs _)]; ring

lemma ret_zero (hs : s.re < Λ) (i : ℤ) (l : ℕ) : Z.ret i l s 0 = 0 := by
  rw [ret, mul_zero, add_zero, iter_w hs, sub_self, zero_div]

/-- the coordinate of `w_{i+mh}` at `w_i` -/
noncomputable def pos (Z : Cyc C Λ) (i m : ℤ) (s : ℂ) : ℂ :=
  (Z.w (i + m * Z.h) s - Z.w i s) / Z.δ i s

lemma pos_spec (hs : s.re < Λ) (i m : ℤ) :
    Z.w i s + Z.δ i s * Z.pos i m s = Z.w (i + m * Z.h) s := by
  rw [pos, mul_div_cancel₀ _ (δ_ne hs _)]; ring

lemma ret_pos (hs : s.re < Λ) (i m : ℤ) (l : ℕ) :
    Z.ret i l s (Z.pos i m s) = Z.pos (i + l) m s := by
  rw [ret, pos_spec hs, iter_w hs, pos]; congr 3; ring

lemma pos_one (hs : s.re < Λ) (i : ℤ) : Z.pos i 1 s = 1 := by
  rw [pos, one_mul]; exact div_self (δ_ne hs i)

lemma pos_two (hs : s.re < Λ) (i : ℤ) : Z.pos i 2 s = 1 + Z.δ (i + Z.h) s / Z.δ i s := by
  rw [pos, eq_comm, ← div_self (δ_ne hs i), ← add_div]; congr 1
  simp only [δ]; rw [show i + (2 : ℤ) * Z.h = i + Z.h + Z.h by ring]; ring

lemma ret_one (hs : s.re < Λ) (i : ℤ) (l : ℕ) : Z.ret i l s 1 = 1 := by
  have := ret_pos hs i 1 l (Z := Z)
  rwa [pos_one hs, pos_one hs] at this

lemma ret_comp (hs : s.re < Λ) (i : ℤ) (m l : ℕ) (x : ℂ) :
    Z.ret i (m + l) s x = Z.ret (i + m) l s (Z.ret i m s x) := by
  rw [ret, ret, phys hs, ← Function.iterate_add_apply, add_comm l m]; push_cast; ring_nf

lemma ret_diff (i : ℤ) (l : ℕ) (s : ℂ) : Differentiable ℂ (Z.ret i l s) :=
  by
  have h1 : Differentiable ℂ ((f (Z.c s))^[l]) := fun z =>
    (hasDerivAt_iterate l _ z).differentiableAt
  have h2 : Differentiable ℂ fun x => (f (Z.c s))^[l] (Z.w i s + Z.δ i s * x) :=
    h1.comp (by fun_prop)
  exact (h2.sub_const _).div_const _

lemma w_add_mul (i m : ℤ) : Z.w (i + m * Z.n) = Z.w i := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [← ih, ← Z.per (i + m * Z.n)]; ring_nf
  | pred m ih => rw [← ih, ← Z.per (i + (-(m : ℤ) - 1) * Z.n)]; ring_nf

lemma w_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.w j = Z.w i := by
  obtain ⟨m, hm⟩ := h
  rw [show j = i + m * Z.n by rw [mul_comm]; omega, w_add_mul]

lemma δ_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.δ j = Z.δ i := by
  funext s; rw [δ, δ, w_congr h, w_congr (i := i + Z.h) (j := j + Z.h) (by simpa using h)]

lemma ret_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) (l : ℕ) : Z.ret j l = Z.ret i l := by
  funext s x
  have h' : (Z.n : ℤ) ∣ (j + l) - (i + l) := by simpa using h
  rw [ret, ret, w_congr h, δ_congr h, w_congr h', δ_congr h']

lemma ret_add_n (i : ℤ) (l : ℕ) : Z.ret (i + Z.n) l = Z.ret i l := ret_congr (by simp) l

lemma δ_turn (hs : s.re < Λ) (i : ℤ) : Z.δ i (s + 2 * π * I) = Z.δ (i + Z.h) s := by
  rw [δ, δ, Z.w_turn _ _ hs, Z.w_turn _ _ hs]

lemma re_turn (s : ℂ) (t : ℂ) (ht : t.im = 0) : (s + 2 * π * I * t).re = s.re := by simp [ht]

lemma w_turns (hs : s.re < Λ) (i : ℤ) (t : ℕ) :
    Z.w i (s + 2 * π * I * t) = Z.w (i + t * Z.h) s := by
  induction t generalizing i with
  | zero => simp
  | succ t
    ih =>
    rw [show s + 2 * π * I * ((t + 1 : ℕ) : ℂ) = (s + 2 * π * I * t) + 2 * π * I by
        push_cast; ring,
      Z.w_turn _ _ (by rw [re_turn _ _ (natCast_im t)]; exact hs), ih]
    congr 1; push_cast; ring

lemma δ_turns (hs : s.re < Λ) (i : ℤ) (t : ℕ) :
    Z.δ i (s + 2 * π * I * t) = Z.δ (i + t * Z.h) s := by
  rw [δ, δ, w_turns hs, w_turns hs]; congr 2; ring

lemma c_turns (hs : s.re < Λ) (t : ℕ) : Z.c (s + 2 * π * I * t) = Z.c s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show s + 2 * π * I * ((t + 1 : ℕ) : ℂ) = (s + 2 * π * I * t) + 2 * π * I by push_cast; ring,
      Z.c_turn _ (by rw [re_turn _ _ (natCast_im t)]; exact hs), ih]

lemma δ_diff (hs : s.re < Λ) (i : ℤ) : DifferentiableAt ℂ (Z.δ i) s :=
  (Z.w_diff _ s hs).sub (Z.w_diff _ s hs)

/-! ## The branch of the inverse return -/

lemma inj_iterate {c a : ℂ} {n : ℕ} {R : ℝ} (hR : 0 < R)
    (h : ∀ l, 1 ≤ l → l ≤ n → (f c)^[l] 0 ∉ ball ((f c)^[n] a) R) :
    InjOn (f c)^[n] (ball a (R / (4 * ‖MLC.mult n c a‖))) :=
  by
  let P : Polynomial ℂ := (Polynomial.X ^ 2 + Polynomial.C c).comp^[n] Polynomial.X
  have hP : P.eval = (f c)^[n] := by
    funext x
    have h1 : (fun x => (Polynomial.X ^ 2 + Polynomial.C c).eval x) = f c := by funext x; simp [f]
    have h2 :=
      Polynomial.iterate_comp_eval (p := Polynomial.X ^ 2 + Polynomial.C c) (q :=
        Polynomial.X) n x
    rw [h1] at h2; exact h2.trans (by rw [Polynomial.eval_X])
  have hP' : ∀ x, P.derivative.eval x = MLC.mult n c x := fun x =>
    by
    have := P.hasDerivAt x
    exact (hP ▸ this : HasDerivAt (f c)^[n] _ x).unique (hasDerivAt_iterate n c x)
  have :=
    exists_branch P (a := a) hR
      (fun x hx => by
        rw [hP', MLC.mult, Finset.prod_eq_zero_iff] at hx
        obtain ⟨j, hj, hj0⟩ := hx
        rw [Finset.mem_range] at hj
        have h3 : (f c)^[j] x = 0 := by simpa using hj0
        have key : (f c)^[n] x = (f c)^[n - j] 0 := by
          rw [← h3, ← Function.iterate_add_apply, show n - j + j = n by omega]
        rw [congrFun hP x, congrFun hP a, key]
        exact h (n - j) (by omega) (by omega))
  rwa [hP', hP] at this

/-- injectivity of `F` near `w_i`, in the directed coordinate -/
lemma inj_ret (hs : s.re < Λ) (hs0 : s.re ≤ 0) {i : ℤ} {K : ℝ} (hK : 0 < K)
    (h : ∀ l, 1 ≤ l → l ≤ Z.n → K < ‖((f (Z.c s))^[l] 0 - Z.w i s) / Z.δ i s‖) :
    InjOn (Z.ret i Z.n s) (ball 0 (K / 8)) :=
  by
  have hδ : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hs i)
  have hw : (f (Z.c s))^[Z.n] (Z.w i s) = Z.w i s := by rw [iter_w hs, Z.per]
  have h1 :=
    inj_iterate (c := Z.c s) (a := Z.w i s) (n := Z.n) (R := K * ‖Z.δ i s‖) (by positivity)
      (fun l hl hl' hmem => by
        rw [hw, mem_ball_iff_norm] at hmem
        have := h l hl hl'
        rw [norm_div, lt_div_iff₀ hδ] at this; linarith)
  have hm : ‖MLC.mult Z.n (Z.c s) (Z.w i s)‖ ≤ 2 :=
    by
    rw [(hasDerivAt_iterate _ _ _).unique (Z.mult i s hs)]
    have h2 := norm_add_le (1 : ℂ) (exp s)
    rw [norm_one, norm_exp] at h2
    linarith [Real.exp_le_one_iff.2 hs0]
  have hmne : 0 < ‖MLC.mult Z.n (Z.c s) (Z.w i s)‖ :=
    by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [MLC.mult, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, hj, hj0⟩ := h0
    have h3 : (f (Z.c s))^[j] (Z.w i s) = 0 := by simpa using hj0
    rw [Finset.mem_range] at hj
    have h4 := h (Z.n - j) (by omega) (by omega)
    rw [← h3, ← Function.iterate_add_apply, show Z.n - j + j = Z.n by omega, hw, sub_self,
      zero_div, norm_zero] at h4
    linarith
  have hsub :
    ∀ x ∈ ball (0 : ℂ) (K / 8),
      Z.w i s + Z.δ i s * x ∈
        ball (Z.w i s) (K * ‖Z.δ i s‖ / (4 * ‖MLC.mult Z.n (Z.c s) (Z.w i s)‖)) :=
    fun x hx =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, lt_div_iff₀ (by positivity)]
    rw [mem_ball_zero_iff] at hx
    calc
      ‖Z.δ i s‖ * ‖x‖ * (4 * ‖MLC.mult Z.n (Z.c s) (Z.w i s)‖) ≤ ‖Z.δ i s‖ * ‖x‖ * 8 := by
        gcongr; linarith
      _ < ‖Z.δ i s‖ * (K / 8) * 8 := by gcongr
      _ = _ := by ring
  intro x hx y hy hxy
  have h5 :
    (f (Z.c s))^[Z.n] (Z.w i s + Z.δ i s * x) = (f (Z.c s))^[Z.n] (Z.w i s + Z.δ i s * y) :=
    by rw [← phys hs, ← phys hs, hxy]
  have := h1 (hsub x hx) (hsub y hy) h5
  exact mul_left_cancel₀ (δ_ne hs i) (add_left_cancel this)

lemma inj_of_le (hs : s.re < Λ) {i : ℤ} {l n : ℕ} (hl : l ≤ n) {S : Set ℂ}
    (h : InjOn (Z.ret i n s) S) : InjOn (Z.ret i l s) S := fun x hx y hy hxy =>
  h hx hy (by rw [show n = l + (n - l) by omega, ret_comp hs, ret_comp hs, hxy])

/-! ## The limit filter -/

/-- `k → ∞` and `μ → 1`, uniformly in the index `i`. -/
def lim (C Λ : ℝ) : Filter (Cyc C Λ × ℂ × ℤ) :=
  comap (fun x => x.1.k) atTop ⊓ comap (fun x => x.2.1.re) atBot

lemma lim_k (N : ℕ) : ∀ᶠ x in lim C Λ, N ≤ x.1.k :=
  (tendsto_comap.mono_left inf_le_left).eventually_ge_atTop N

lemma lim_s (r : ℝ) : ∀ᶠ x in lim C Λ, x.2.1.re < r :=
  (tendsto_comap.mono_left inf_le_right).eventually_lt_atBot r

lemma eventually_lim {p : Cyc C Λ × ℂ × ℤ → Prop} : (∀ᶠ x in lim C Λ, p x) ↔
    ∃ (N : ℕ) (r : ℝ), ∀ (Z : Cyc C Λ) (s : ℂ) (i : ℤ), N ≤ Z.k → s.re < r → p (Z, s, i) := by
  constructor
  · intro h
    rw [lim, Filter.Eventually, mem_inf_iff_superset] at h
    obtain ⟨A, ⟨A', hA', hA⟩, B, ⟨B', hB', hB⟩, hAB⟩ := h
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hA'
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 hB'
    exact ⟨N, r, fun Z s i hk hs => hAB ⟨hA (hN _ hk), hB (hr _ hs.le)⟩⟩
  · rintro ⟨N, r, h⟩
    filter_upwards [lim_k N, lim_s r] with x h1 h2 using h x.1 x.2.1 x.2.2 h1 h2

/-- statements along `lim` are uniform in the index -/
lemma all_index {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) :
    ∀ᶠ x in lim C Λ, ∀ i, p (x.1, x.2.1, i) := by
  obtain ⟨N, r, h⟩ := eventually_lim.1 h
  exact eventually_lim.2 ⟨N, r, fun Z s _ hk hs i => h Z s i hk hs⟩

/-! ## A shortest edge, Lemma 15.4 -/

lemma exists_shortest (Z : Cyc C Λ) (s : ℂ) : ∃ i₀, ∀ i, ‖Z.δ i₀ s‖ ≤ ‖Z.δ i s‖ :=
  by
  obtain ⟨i₀, -, h⟩ :=
    Finset.exists_min_image (Finset.range Z.n) (fun i => ‖Z.δ (i : ℤ) s‖)
      ⟨0, Finset.mem_range.2 Z.n_pos⟩
  refine ⟨i₀, fun i => ?_⟩
  have hn : (0 : ℤ) < Z.n := by exact_mod_cast Z.n_pos
  have h1 := Int.emod_nonneg i hn.ne'
  have h2 := Int.emod_lt_of_pos i hn
  have h3 := h (i % Z.n).toNat (Finset.mem_range.2 (by omega))
  rw [Int.toNat_of_nonneg h1] at h3
  rwa [δ_congr (Z := Z) (i := i) (j := i % Z.n)
      (by rw [← dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod)] at
    h3

lemma prod_ratio (hs : s.re < Λ) (i : ℤ) (b : ℕ) :
    ∏ t ∈ Finset.range b, Z.δ (i + Z.h) (s + 2 * π * I * t) / Z.δ i (s + 2 * π * I * t)
      = Z.δ (i + b * Z.h) s / Z.δ i s := by
  induction b with
  | zero => simp [div_self (δ_ne hs i)]
  | succ b ih =>
    rw [Finset.prod_range_succ, ih, δ_turns hs, δ_turns hs]
    have := δ_ne (Z := Z) hs (i + b * Z.h)
    have h2 := δ_ne (Z := Z) hs i
    rw [show i + Z.h + (b : ℤ) * Z.h = i + ((b + 1 : ℕ) : ℤ) * Z.h by push_cast; ring]
    field_simp

lemma sum_ratio (hs : s.re < Λ) (i : ℤ) (a : ℕ) :
    ∑ b ∈ Finset.range a,
        ∏ t ∈ Finset.range b,
          Z.δ (i + Z.h) (s + 2 * π * I * t) / Z.δ i (s + 2 * π * I * t) =
      Z.pos i a s :=
  by
  induction a with
  | zero => simp [pos]
  | succ a
    ih =>
    rw [Finset.sum_range_succ, ih, prod_ratio hs, pos, pos, ← add_div]
    congr 1; simp only [δ]
    rw [show i + (a : ℤ) * Z.h + Z.h = i + ((a + 1 : ℕ) : ℤ) * Z.h by push_cast; ring]; ring

lemma ratio_diff (hs : s.re < Λ) (i : ℤ) :
    DifferentiableAt ℂ (fun s => Z.δ (i + Z.h) s / Z.δ i s) s :=
  (δ_diff hs _).div (δ_diff hs _) (δ_ne hs _)

lemma re_lt_of_mem_ball {s z : ℂ} {r : ℝ} (h : z ∈ ball s (r - s.re)) : z.re < r := by
  rw [mem_ball_iff_norm] at h
  have := (Complex.re_le_norm (z - s)).trans_lt h
  rw [sub_re] at this; linarith

/-- Lemma 15.4(a) -/
theorem shortest_ratio (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      (∀ i, ‖x.1.δ x.2.2 x.2.1‖ ≤ ‖x.1.δ i x.2.1‖) →
        ‖x.1.δ (x.2.2 + x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1 - 1‖ ≤ ε :=
  by
  obtain ⟨ρ₀, k₀, hρ₀, H⟩ := edge_ratio hC hε
  refine eventually_lim.2 ⟨k₀, min Λ (Λ - ρ₀), fun Z s i hk hs hmin => ?_⟩
  have hsΛ : s.re < Λ := hs.trans_le (min_le_left _ _)
  have hball : ∀ z ∈ ball s (Λ - s.re), z.re < Λ := fun z hz => re_lt_of_mem_ball hz
  have hδ : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne hsΛ i)
  refine
    H (fun s => Z.δ (i + Z.h) s / Z.δ i s) s (Λ - s.re) Z.k
      (by linarith [hs.trans_le (min_le_right Λ (Λ - ρ₀))]) hk
      (fun z hz => (ratio_diff (hball z hz) i).differentiableWithinAt) (fun z hz => ?_) ?_
      ?_ (fun a ha hak => ?_)
  · have hz' := hball z hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (δ_ne hz' i))]
    have h1 :=
      Z.near (i + Z.h) i z hz'
        (by rw [show i - (i + (Z.h : ℤ)) = -Z.h by ring, dvd_neg]; exact Z.not_dvd_h)
    rw [norm_sub_rev (Z.w i z)] at h1
    exact h1
  · rw [norm_div, one_le_div hδ]; exact hmin _
  · have hs' : (s - 2 * π * I).re < Λ := by simpa using hsΛ
    have h1 := δ_turn (Z := Z) hs' (i - Z.h)
    have h2 := δ_turn (Z := Z) hs' i
    rw [sub_add_cancel, sub_add_cancel] at h1
    rw [sub_add_cancel] at h2
    rw [← h2, ← h1, norm_div]
    exact div_le_one_of_le₀ (hmin _) (norm_nonneg _)
  · rw [sum_ratio hsΛ, pos, norm_div, le_div_iff₀ hδ, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ hC, mul_comm _ C]
    exact Z.near i _ s hsΛ (by rw [add_sub_cancel_left]; exact_mod_cast Z.ord a ha hak)

lemma iter_crit_diff {l : ℕ} (hs : s.re < Λ) :
    DifferentiableAt ℂ (fun s => (f (Z.c s))^[l] 0) s :=
  by
  have h1 : (fun s => (f (Z.c s))^[l] 0) = fun s => (Zpoly l).eval (Z.c s) := by
    funext s; rw [eval_Zpoly]
  rw [h1]; exact (Zpoly l).differentiable.differentiableAt.comp s (Z.c_diff s hs)

/-- The critical orbit is far from `w_i`, given the ratio of consecutive edges there. -/
theorem far_of_ratio (hS : Schottky) {K : ℝ} (hK : 0 ≤ K) :
    ∃ ρ₀ η : ℝ,
      0 < ρ₀ ∧
        0 < η ∧
          ∀ (Z : Cyc C Λ) (s : ℂ) (i : ℤ) (M : ℕ),
            ρ₀ ≤ Λ - Real.log (M + 3) - s.re →
              ‖Z.δ (i + Z.h) s / Z.δ i s - 1‖ ≤ η →
                ∀ l ≤ (M + 1) * Z.n, K < ‖((f (Z.c s))^[l] 0 - Z.w i s) / Z.δ i s‖ :=
  by
  obtain ⟨ρ₀, η, hρ, hη, H⟩ := escape hS K hK
  refine ⟨ρ₀, η, hρ, hη, fun Z s i M h1 h2 l hl => ?_⟩
  have hlog : 0 ≤ Real.log (M + 3) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ M := M.cast_nonneg; linarith)
  have hs : s.re < Λ := by linarith
  have hball : ∀ z ∈ ball s (Λ - Real.log (M + 3) - s.re), z.re < Λ - Real.log (M + 3) :=
    fun z hz => re_lt_of_mem_ball hz
  refine
    H (fun s => ((f (Z.c s))^[l] 0 - Z.w i s) / Z.δ i s) s _ _ h1 (fun z hz => ?_)
      (fun z hz => ?_) h2 ?_
  · have hz' : z.re < Λ := by linarith [hball z hz]
    exact
      (((iter_crit_diff hz').sub (Z.w_diff i z hz')).div (δ_diff hz' i)
          (δ_ne hz' i)).differentiableWithinAt
  · have hz' : z.re < Λ := by linarith [hball z hz]
    have h0 := δ_ne (Z := Z) hz' i
    refine ⟨div_ne_zero (sub_ne_zero.2 (Z.free M z (hball z hz) l hl i)) h0, fun h3 => ?_⟩
    rw [div_eq_one_iff_eq h0, δ, sub_left_inj] at h3
    exact Z.free M z (hball z hz) l hl _ h3
  · have h0 := δ_ne (Z := Z) hs i
    have h3 := δ_ne (Z := Z) hs (i + Z.h)
    rw [Z.c_turn s hs, Z.w_turn i s hs, δ_turn hs, div_mul_div_cancel₀ h3, div_sub_one h0]
    congr 1; simp only [δ]; ring

/-- Lemma 15.4(b),(c) at a shortest edge -/
theorem shortest_inj (hC : 0 < C) (hS : Schottky) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ x in lim C Λ,
      (∀ i, ‖x.1.δ x.2.2 x.2.1‖ ≤ ‖x.1.δ i x.2.1‖) →
        InjOn (x.1.ret x.2.2 x.1.n x.2.1) (ball 0 L) :=
  by
  obtain ⟨ρ₀, η, hρ, hη, H⟩ :=
    far_of_ratio (C := C) (Λ := Λ) hS (K := 8 * L) (by positivity)
  filter_upwards [shortest_ratio hC hη, lim_s (min 0 (Λ - Real.log 3 - ρ₀)), lim_s Λ] with x
    h1 h2 h3 hmin
  have h4 :=
    H x.1 x.2.1 x.2.2 0 (by have := h2.trans_le (min_le_right _ _); norm_num; linarith)
      (h1 hmin)
  have :=
    inj_ret h3 (h2.trans_le (min_le_left _ _)).le (i := x.2.2) (K := 8 * L) (by positivity)
      (fun l _ hl => h4 l (by simpa using hl))
  rwa [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at this

/-! ## All phases, Proposition 15.5 -/

/-- Proposition 15.5(a), univalence -/
theorem inj_all (hC : 0 < C) (hS : Schottky) {B : ℝ} (hB : 1 ≤ B) : ∀ᶠ x in lim C Λ,
    InjOn (x.1.ret x.2.2 x.1.n x.2.1) (ball 0 B) := by
  obtain ⟨L, hL, HL⟩ := near_id (A := 8 * B + 1) (ε := 1 / 2) (by linarith) (by norm_num)
  have hL0 : 0 < L := by linarith
  obtain ⟨N, r, H⟩ := eventually_lim.1 (shortest_inj (C := C) (Λ := Λ) hC hS hL0)
  refine eventually_lim.2 ⟨N, min r Λ, fun Z s i hk hs => ?_⟩
  have hsΛ : s.re < Λ := hs.trans_le (min_le_right _ _)
  obtain ⟨i₀, hmin⟩ := exists_shortest Z s
  have hinj := H Z s i₀ hk (hs.trans_le (min_le_left _ _)) hmin
  simp only at hinj
  -- the phase `a`
  obtain ⟨a, han, ha⟩ : ∃ a : ℕ, a < Z.n ∧ (Z.n : ℤ) ∣ i - (i₀ + a) := by
    have hn : (0 : ℤ) < Z.n := by exact_mod_cast Z.n_pos
    have h1 := Int.emod_nonneg (i - i₀) hn.ne'
    have h2 := Int.emod_lt_of_pos (i - i₀) hn
    refine ⟨((i - i₀) % Z.n).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1, ← sub_sub]; exact Int.dvd_self_sub_emod
  simp only
  rw [ret_congr ha]
  have hF := inj_of_le hsΛ han.le hinj
  have hFd := (ret_diff (Z := Z) i₀ a s).differentiableOn (s := ball 0 L)
  have h1 := HL _ L le_rfl hFd hF (ret_zero hsΛ _ _) (ret_one hsΛ _ _)
  have h2 := HL _ L le_rfl (ret_diff (Z := Z) i₀ Z.n s).differentiableOn hinj (ret_zero hsΛ _ _)
      (ret_one hsΛ _ _)
  have hd : 1 / 2 ≤ ‖deriv (Z.ret i₀ a s) 0‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - deriv (Z.ret i₀ a s) 0)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith [h1.1]
  have hsub : ball (0 : ℂ) (8 * B) ⊆ ball 0 L := ball_subset_ball (by linarith)
  have hq := koebe.quarter (a := (0 : ℂ)) (R := 8 * B) (by linarith) (hFd.mono hsub) (hF.mono hsub)
  rw [ret_zero hsΛ] at hq
  have hq' : ball (0 : ℂ) B ⊆ Z.ret i₀ a s '' ball 0 (8 * B) := (ball_subset_ball (by
      nlinarith)).trans hq
  have hmap : ∀ x ∈ ball (0 : ℂ) (8 * B), Z.ret i₀ Z.n s x ∈ ball (0 : ℂ) L := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    have h3 := h2.2 x (by linarith)
    have h4 := norm_add_le (Z.ret i₀ Z.n s x - x) x
    rw [sub_add_cancel] at h4; linarith
  have hcomm : ∀ x, Z.ret (i₀ + a) Z.n s (Z.ret i₀ a s x) = Z.ret i₀ a s (Z.ret i₀ Z.n s x) :=
      fun x => by
    rw [← ret_comp hsΛ, add_comm, ret_comp hsΛ, ret_add_n]
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := hq' hx
  obtain ⟨y', hy', rfl⟩ := hq' hy
  rw [hcomm, hcomm] at hxy
  have h5 := hF (hmap _ hx') (hmap _ hy') hxy
  rw [hinj (hsub hx') (hsub hy') h5]

/-- **Proposition 15.5(a)** -/
theorem prop_15_5_a (hC : 0 < C) (hS : Schottky) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      ∀ l ≤ x.1.n,
        InjOn (x.1.ret x.2.2 l x.2.1) (ball 0 A) ∧
          ‖deriv (x.1.ret x.2.2 l x.2.1) 0 - 1‖ ≤ ε ∧
            ∀ y : ℂ, ‖y‖ ≤ A → ‖x.1.ret x.2.2 l x.2.1 y - y‖ ≤ ε :=
  by
  obtain ⟨L, hL, HL⟩ := near_id hA hε
  filter_upwards [inj_all hC hS (B := L) (by linarith), lim_s Λ] with x h1 h2 l hl
  have h3 := inj_of_le h2 hl h1
  exact
    ⟨h3.mono (ball_subset_ball (by linarith)),
      HL _ L le_rfl (ret_diff _ _ _).differentiableOn h3 (ret_zero h2 _ _) (ret_one h2 _ _)⟩

/-- **Proposition 15.5(b)**, consecutive edges -/
theorem ratio_tendsto (hC : 0 < C) (hS : Schottky) :
    Tendsto (fun x : Cyc C Λ × ℂ × ℤ => x.1.δ (x.2.2 + x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1)
      (lim C Λ) (𝓝 1) :=
  by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, r, H⟩ :=
    eventually_lim.1
      ((shortest_ratio (C := C) (Λ := Λ) hC (ε := min 1 (ε / 3)) (by positivity)).and
        (prop_15_5_a hC hS (A := 3) (ε := ε / 3) (by norm_num) (by positivity)))
  refine eventually_lim.2 ⟨N, min r Λ, fun Z s i hk hs => ?_⟩
  have hsΛ : s.re < Λ := hs.trans_le (min_le_right _ _)
  obtain ⟨i₀, hmin⟩ := exists_shortest Z s
  obtain ⟨h1, h2⟩ := H Z s i₀ hk (hs.trans_le (min_le_left _ _))
  have h1 := h1 hmin
  simp only at h1 h2
  obtain ⟨a, han, ha⟩ : ∃ a : ℕ, a < Z.n ∧ (Z.n : ℤ) ∣ i - (i₀ + a) :=
    by
    have hn : (0 : ℤ) < Z.n := by exact_mod_cast Z.n_pos
    have h1 := Int.emod_nonneg (i - i₀) hn.ne'
    have h2 := Int.emod_lt_of_pos (i - i₀) hn
    refine ⟨((i - i₀) % Z.n).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1, ← sub_sub]; exact Int.dvd_self_sub_emod
  have h3 := ret_pos (Z := Z) hsΛ i₀ 2 a
  have h4 : Z.δ (i + Z.h) s / Z.δ i s = Z.δ (i₀ + a + Z.h) s / Z.δ (i₀ + a) s := by
    rw [δ_congr ha, δ_congr (i := i₀ + a + Z.h) (j := i + Z.h) (by simpa using ha)]
  rw [pos_two hsΛ, pos_two hsΛ] at h3
  have hx : ‖1 + Z.δ (i₀ + Z.h) s / Z.δ i₀ s‖ ≤ 3 :=
    by
    have h5 := norm_add_le (2 : ℂ) (Z.δ (i₀ + Z.h) s / Z.δ i₀ s - 1)
    rw [show (2 : ℂ) + (Z.δ (i₀ + Z.h) s / Z.δ i₀ s - 1) = 1 + Z.δ (i₀ + Z.h) s / Z.δ i₀ s
        by ring] at h5
    have h6 := h1.trans (min_le_left _ _)
    simp only [Complex.norm_ofNat] at h5; linarith
  have h7 := (h2 a han.le).2.2 _ hx
  rw [h3] at h7
  simp only
  rw [dist_eq_norm_sub, h4]
  have h8 :=
    norm_add_le
      (1 + Z.δ (i₀ + a + Z.h) s / Z.δ (i₀ + a) s - (1 + Z.δ (i₀ + Z.h) s / Z.δ i₀ s))
      (Z.δ (i₀ + Z.h) s / Z.δ i₀ s - 1)
  rw [show
      1 + Z.δ (i₀ + a + Z.h) s / Z.δ (i₀ + a) s - (1 + Z.δ (i₀ + Z.h) s / Z.δ i₀ s) +
          (Z.δ (i₀ + Z.h) s / Z.δ i₀ s - 1) =
        Z.δ (i₀ + a + Z.h) s / Z.δ (i₀ + a) s - 1
      by ring] at h8
  linarith [h1.trans (min_le_right _ _)]

/-- **Proposition 15.5(c)** -/
theorem prop_15_5_c (hC : 0 < C) (hS : Schottky) {K : ℝ} (hK : 0 ≤ K) : ∃ η > 0, ∀ᶠ x in lim C Λ,
    ∀ M : ℕ, (M + 3) * ‖exp x.2.1‖ ≤ η → ∀ l ≤ (M + 1) * x.1.n,
      K < ‖((f (x.1.c x.2.1))^[l] 0 - x.1.w x.2.2 x.2.1) / x.1.δ x.2.2 x.2.1‖ := by
  obtain ⟨ρ₀, η, hρ, hη, H⟩ := far_of_ratio (C := C) (Λ := Λ) hS hK
  refine ⟨Real.exp (Λ - ρ₀), Real.exp_pos _, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (ratio_tendsto hC hS)) η hη] with x h1 M h2 l hl
  refine H x.1 x.2.1 x.2.2 M ?_ (by rw [← dist_eq_norm_sub]; exact h1.le) l hl
  have hM : (0 : ℝ) < M + 3 := by positivity
  rw [norm_exp, ← Real.exp_log hM, ← Real.exp_add, Real.exp_le_exp] at h2
  linarith

end Cyc
end MLC.Near
