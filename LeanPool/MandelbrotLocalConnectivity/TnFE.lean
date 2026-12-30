/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnFD
public import LeanPool.MandelbrotLocalConnectivity.TnFC

/-!
# The rays at a repelling point under a conjugacy

`x` is a repelling fixed point of `f_c^l`; the ray `θ` lands at `x` and has the exact period `q`
under `2^l`.
* `exists_chain`, `Chain.coprime`: the lifts of the rays of the cycle of `θ`; the turn in one
  period is `q L - 2πi ν`, and `ν` is prime to `q`, as `f_c^l` preserves the order of the lifts.
* `yoc_turn`: Yoccoz's inequality in terms of the turn.
* `rep_transfer`: a local conjugacy `h` with orientation takes `x` to the repelling fixed point
  `x'` of `f_d`, and points outside `K(f_c)` to points outside `K(f_d)`. Then at `x'` lands a ray
  of exact period `q`, and Yoccoz's inequality holds for `x` and `x'` with the SAME number `ν/q`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF
open MLC.RayL MLC.ArcOrder MLC.FinOrb MLC.StarRot MLC.CoverFacts MLC.HypJ

variable {c d x x' μ : ℂ} {Φ Ψ h : ℂ → ℂ} {th : ℤ → ℝ}

/-- `f^l` takes a ray at a fixed point to a ray with the same turn -/
lemma turn_push (hΨ : Boettcher d Ψ) {l : ℕ} (hx : (f d)^[l] x = x)
    (hd : HasDerivAt (f d)^[l] μ x) (hμ : μ ≠ 0) {θ T : ℝ} (hl : Ld (Crossing.rayG Ψ) θ x)
    {A A' : ℝ → ℂ} {Λ : ℂ} (hA : Continuous A) (hAe : ∀ s : ℝ, exp (A s) = psi Ψ θ s - x)
    (hA' : Continuous A') (hAe' : ∀ s : ℝ, exp (A' s) = psi Ψ (2 ^ l * θ) s - x)
    (hΛ : Tendsto (fun s => A (s + T) - A s) atBot (𝓝 Λ)) :
    Tendsto (fun s => A' (s + T) - A' s) atBot (𝓝 Λ) :=
  by
  obtain ⟨ρ, G, hG⟩ := exists_logForm ((iter_diff d l).analyticAt x) hx hd hμ
  obtain ⟨L, -, hL⟩ := log_near hG hx hd hμ
  have hArc : Arc A := arc_of hA hAe (ld_iff.1 hl)
  set e : ℝ := l * Real.log 2 with he
  obtain ⟨n, hn⟩ :=
    hG.adjust hArc (g' := fun s => A' (s + e))
      (hA'.comp (continuous_id.add continuous_const)) fun s => by
      rw [hAe', hAe, add_sub_cancel, psi_step hΨ l θ (real_str s), ofReal_add]
  have h2 : Tendsto (fun s => A' (s + e) - A s) atBot (𝓝 (L - (2 * π * n : ℝ) * I)) :=
    by
    refine
      ((hL.comp (tendsto_comap_iff.2 hArc.bot)).sub_const ((2 * π * n : ℝ) * I)).congr' ?_
    filter_upwards [hn] with s hs
    rw [Function.comp_apply, hs]; ring
  have h3 := h2.comp (tendsto_atBot_add_const_right atBot (-e) tendsto_id)
  have h4 := h2.comp (tendsto_atBot_add_const_right atBot (T - e) tendsto_id)
  have h5 := hΛ.comp (tendsto_atBot_add_const_right atBot (-e) tendsto_id)
  have h6 := (h4.sub h3).add h5
  rw [sub_self, zero_add] at h6
  refine h6.congr fun s => ?_
  simp only [Function.comp_apply, id]
  rw [show s + (T - e) + e = s + T by ring, show s + -e + e = s by ring,
    show s + -e + T = s + (T - e) by ring];
  ring

lemma ang_eq (hΦ : Boettcher c Φ) {θ θ' s t : ℝ} (h : psi Φ θ s = psi Φ θ' t) :
    ∃ k : ℤ, θ = θ' + k :=
  by
  obtain ⟨k, hk⟩ := psi_eq hΦ (real_str s) (real_str t) h
  have h2 := congrArg Complex.im hk
  rw [← ofReal_exp, ← ofReal_exp] at h2
  simp only [add_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im,
    intCast_re, intCast_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one] at h2
  have : (2 * π) * θ = (2 * π) * (θ' + k) := by linear_combination h2
  exact ⟨k, mul_left_cancel₀ (by positivity) this⟩

/-- logarithmic lifts of rays with different angles have no common point -/
lemma lift_dis (hΦ : Boettcher c Φ) {θ θ' : ℝ} (h : ∀ m : ℤ, θ ≠ θ' + m) {A A' : ℝ → ℂ}
    (hA : ∀ s : ℝ, exp (A s) = psi Φ θ s - x) (hA' : ∀ s : ℝ, exp (A' s) = psi Φ θ' s - x)
    (m : ℤ) : Dis A fun s => A' s + (2 * π * m : ℝ) * I := fun s t e =>
  by
  have e1 : exp (A s) = exp (A' t) :=
    exp_eq_exp_iff_exists_int.2 ⟨m, by rw [e]; push_cast; ring⟩
  rw [hA, hA', sub_left_inj] at e1
  obtain ⟨k, hk⟩ := ang_eq hΦ e1
  exact h k hk

/-- lifts `A j` of the rays `2^(l j) θ` at `x`, which the lift `G` of `f_c^l` takes to each other -/
structure Chain (c : ℂ) (Φ : ℂ → ℂ) (l : ℕ) (x : ℂ) (θ : ℝ) (G : ℂ → ℂ) (A : ℕ → ℝ → ℂ) : Prop where
  arc : ∀ j, Arc (A j)
  eq : ∀ j, ∀ s : ℝ, exp (A j s) = psi Φ (2 ^ (l * j) * θ) s - x
  dyn : ∀ j, ∀ᶠ s in atBot, G (A j s) = A (j + 1) (s + l * Real.log 2)

lemma ld_mul (hΦ : Boettcher c Φ) {l : ℕ} (hx : (f c)^[l] x = x) {θ : ℝ}
    (hl : Ld (Crossing.rayG Φ) θ x) : Ld (Crossing.rayG Φ) (2 ^ l * θ) x :=
  by
  have h1 := (((f_cont c).iterate l).tendsto x).comp (ld_iff.1 hl)
  rw [hx] at h1
  refine
    ld_iff.2
      ((h1.comp (tendsto_atBot_add_const_right atBot (-(l * Real.log 2)) tendsto_id)).congr
        fun s => ?_)
  simp only [Function.comp_apply, id]
  rw [psi_step hΦ l θ (real_str _), ← ofReal_add]; congr 2; ring

lemma ld_mul' (hΦ : Boettcher c Φ) {l : ℕ} (hx : (f c)^[l] x = x) {θ : ℝ}
    (hl : Ld (Crossing.rayG Φ) θ x) (j : ℕ) : Ld (Crossing.rayG Φ) (2 ^ (l * j) * θ) x := by
  induction j with
  | zero => simpa using hl
  | succ j ih =>
    have := ld_mul hΦ hx ih
    rwa [← mul_assoc, ← pow_add, show l + l * j = l * (j + 1) by ring] at this

lemma exists_chain (hΦ : Boettcher c Φ) {l : ℕ} (hx : (f c)^[l] x = x) {θ : ℝ}
    (hl : Ld (Crossing.rayG Φ) θ x) {ρ : ℝ} {G : ℂ → ℂ} (hG : LogForm (f c)^[l] x x ρ G) :
    ∃ A, Chain c Φ l x θ G A :=
  by
  have hK : Gr c x = 0 := ld_mem hΦ hl
  have hlog : ∀ j : ℕ, ∃ α : ℝ → ℂ, IsLog x (fun s : ℝ => psi Φ (2 ^ (l * j) * θ) s) α :=
    fun j =>
    exists_isLog (psi_cont hΦ _)
      (fun s h => by
        have h1 := psi_Gr hΦ (2 ^ (l * j) * θ) (real_str s)
        rw [h, hK] at h1; exact (re_exp_pos (real_str s)).ne h1)
      (ld_iff.1 (ld_mul' hΦ hx hl j))
  choose B hB using hlog
  have hstep :
    ∀ j (α : ℝ → ℂ),
      IsLog x (fun s : ℝ => psi Φ (2 ^ (l * j) * θ) s) α →
        ∃ n : ℤ,
          ∀ᶠ s in atBot, G (α s) = B (j + 1) (s + l * Real.log 2) + (2 * π * n : ℝ) * I :=
    fun j α hα =>
    by
    refine
      hG.adjust hα.arc (g' := fun s => B (j + 1) (s + l * Real.log 2))
        ((hB _).arc.shift _).cont fun s => ?_
    have h1 := psi_step hΦ l (2 ^ (l * j) * θ) (real_str s)
    rw [(hB _).eq, hα.eq, add_sub_cancel, h1, ← mul_assoc, ← pow_add,
      show l + l * j = l * (j + 1) by ring];
    push_cast; rfl
  choose! n hn using hstep
  let A : ℕ → ℝ → ℂ := fun j =>
    Nat.rec (B 0) (fun j α s => B (j + 1) s + (2 * π * n j α : ℝ) * I) j
  have hA : ∀ j, IsLog x (fun s : ℝ => psi Φ (2 ^ (l * j) * θ) s) (A j) := fun j => by
    cases j with
    | zero => exact hB 0
    | succ j => exact (hB (j + 1)).add _
  exact ⟨A, fun j => (hA j).arc, fun j => (hA j).eq, fun j => hn j _ (hA j)⟩

namespace Chain
variable {l q : ℕ} {θ ρ : ℝ} {G : ℂ → ℂ} {A : ℕ → ℝ → ℂ} (P : Chain c Φ l x θ G A)
include P

/-- after one period of the ray -/
lemma close (hθ : ∃ m : ℤ, 2 ^ (l * q) * θ = θ + m) :
    ∃ ν : ℤ, ∀ s, A q s = A 0 s + (2 * π * ν : ℝ) * I :=
  by
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨n, hn⟩ :=
    log_unique isPreconnected_univ univ_nonempty (P.arc q).cont.continuousOn
      (P.arc 0).cont.continuousOn fun s _ => by rw [P.eq, P.eq, hm, psi_add]; simp
  exact ⟨n, fun s => hn s (mem_univ _)⟩

/-- a function `H` that takes `G` to a translation by `L` -/
lemma turn {ν : ℤ} (hν : ∀ s, A q s = A 0 s + (2 * π * ν : ℝ) * I) {H : ℂ → ℂ} {L : ℂ}
    {σ : ℝ}
    (hH :
      ∀ u : ℂ, u.re < σ → ∀ n : ℤ, H (u + (2 * π * n : ℝ) * I) = H u + (2 * π * n : ℝ) * I)
    (hL : Tendsto (fun u => H (G u) - H u) (comap re atBot) (𝓝 L)) :
    Tendsto (fun s => H (A 0 (s + q * (l * Real.log 2))) - H (A 0 s)) atBot
      (𝓝 (q * L - 2 * π * I * ν)) :=
  by
  have hstep :
    ∀ j, Tendsto (fun s => H (A (j + 1) (s + l * Real.log 2)) - H (A j s)) atBot (𝓝 L) :=
    fun j => by
    refine (hL.comp (tendsto_comap_iff.2 (P.arc j).bot)).congr' ?_
    filter_upwards [P.dyn j] with s hs
    rw [Function.comp_apply, hs]
  have hsteps :
    ∀ j : ℕ,
      Tendsto (fun s => H (A j (s + j * (l * Real.log 2))) - H (A 0 s)) atBot (𝓝 (j * L)) :=
    fun j => by
    induction j with
    | zero => simp
    | succ j
      ih =>
      have h2 :=
        (hstep j).comp
          (tendsto_atBot_add_const_right atBot (j * (l * Real.log 2)) tendsto_id)
      rw [show ((j + 1 : ℕ) : ℂ) * L = L + j * L by push_cast; ring]
      refine (h2.add ih).congr fun s => ?_
      simp only [Function.comp_apply, id]
      rw [show
          s + j * (l * Real.log 2) + l * Real.log 2 =
            s + ((j + 1 : ℕ) : ℝ) * (l * Real.log 2)
          by push_cast; ring];
      ring
  refine ((hsteps q).sub_const (2 * π * I * ν)).congr' ?_
  filter_upwards [((P.arc 0).bot.comp
          (tendsto_atBot_add_const_right _ (q * (l * Real.log 2))
            tendsto_id)).eventually_lt_atBot
      σ] with
    s h5
  have h5' : (A 0 (s + q * (l * Real.log 2))).re < σ := h5
  rw [hν, hH _ h5']; push_cast; ring

/-- **`ν` is prime to the period**: `G` preserves the order of the lifts. -/
theorem coprime (hΦ : Boettcher c Φ) (hG : LogForm (f c)^[l] x x ρ G) (hq : 0 < q) (hex : ∀ j,
    0 < j → j < q → ¬ ∃ m : ℤ, 2 ^ (l * j) * θ = θ + m) {ν : ℤ} (hν : ∀ s, A q s =
    A 0 s + (2 * π * ν : ℝ) * I) : IsCoprime (q : ℤ) ν := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨a, ha⟩ : ((Int.gcd q ν : ℕ) : ℤ) ∣ q := Int.gcd_dvd_left ..
  obtain ⟨b, hb⟩ : ((Int.gcd q ν : ℕ) : ℤ) ∣ ν := Int.gcd_dvd_right ..
  set k := Int.gcd q ν with hk
  have hk0 : 0 < k := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have hk2 : 2 ≤ k := by omega
  have ha0 : 0 < a := by
    by_contra h
    have : (k : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, a = p := ⟨a.toNat, by omega⟩
  have hp0 : 0 < p := by omega
  have hqk : q = k * p := by exact_mod_cast ha
  have hpq : p < q := by rw [hqk]; nlinarith
  obtain ⟨m', hm'⟩ : ∃ m : ℤ, 2 ^ (l * q) * θ = θ + m := by
    have h2 : exp (A q (0 : ℝ)) = exp (A 0 (0 : ℝ)) := exp_eq_exp_iff_exists_int.2 ⟨ν,
        by rw [hν]; push_cast; ring⟩
    rw [P.eq, P.eq, sub_left_inj] at h2
    simpa using ang_eq hΦ h2
  -- different lifts
  have hdis : ∀ (i : ℕ) (m : ℤ), (2 : ℝ) ^ (l * i) * θ ≠ 2 ^ (l * (i + p)) * θ + m :=
      fun i m hm => by
    obtain ⟨N, hN⟩ := per_mul (N := 2) (θ := θ) (p := l * q) ⟨m', by exact_mod_cast hm'⟩ i
    have hN : (2 : ℝ) ^ (l * q * i) * θ = θ + N := by exact_mod_cast hN
    have hi : i ≤ q * i := Nat.le_mul_of_pos_left i hq
    have e1 : (2 : ℝ) ^ (l * (q * i - i)) * 2 ^ (l * i) = 2 ^ (l * q * i) := by rw [← pow_add,
        ← mul_add, Nat.sub_add_cancel hi, mul_assoc]
    refine hex p hp0 hpq ⟨N - 2 ^ (l * p) * N - 2 ^ (l * (q * i - i)) * m, ?_⟩
    rw [mul_add, pow_add] at hm
    push_cast
    linear_combination -(2 ^ (l * (q * i - i)) * hm) + (θ - 2 ^ (l * p) * θ) * e1 + (1 - 2 ^ (l *
        p)) * hN
  -- the lifts `A (i p) - 2πi b i`
  let B : ℕ → ℝ → ℂ := fun i s => A (i * p) s + (-(2 * π * (b * i)) : ℝ) * I
  have hBa : ∀ i, Arc (B i) := fun i => (P.arc _).add _
  have hBk : B k = A 0 := by
    funext s
    simp only [B]
    rw [← hqk, hν, hb]; push_cast; ring
  have hB0 : B 0 = A 0 := by funext s; simp [B]
  have hd0 : ∀ i, 0 < i → i < k → Dis (A 0) (B i) := fun i h1 h2 => by
    have h3 := lift_dis hΦ (x := x) (A := A 0) (A' := A (i * p)) (θ := 2 ^ (l * 0)
      * θ) (θ' := 2 ^ (l * (i * p)) * θ) (fun m hm => hex (i * p) (Nat.mul_pos h1
      hp0) (by rw [hqk]; exact Nat.mul_lt_mul_of_pos_right h2 hp0) ⟨-m,
      by simp at hm; push_cast; linarith⟩) (P.eq 0) (P.eq _) (-(b * i))
    intro s t e
    refine h3 s t (e.trans ?_)
    simp only [B]; push_cast; ring
  have hN : ∀ j, Dis (A j) fun s => A (j + p) s + (-(2 * π * b) : ℝ) * I := fun j => by
    have h3 := lift_dis hΦ (x := x) (hdis j) (P.eq j) (P.eq _) (-b)
    intro s t e; exact h3 s t (e.trans (by push_cast; ring))
  have hdyn2 : ∀ j, ∀ᶠ s in atBot, A (j + 1 + p) (s + l * Real.log 2) + (-(2 * π * b) : ℝ) * I =
      G (A (j + p) s + (-(2 * π * b) : ℝ) * I) := fun j => by
    filter_upwards [P.dyn (j + p)] with s hs
    have h3 := hG.add (A (j + p) s) (-b)
    rw [show ((-(2 * π * b) : ℝ) : ℂ) = ((2 * π * ((-b : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; ring, h3,
        hs, show j + p + 1 = j + 1 + p by ring]
  have hBs : ∀ i, B i = (fun s => A (i * p) s + (-(2 * π * (b * i)) : ℝ) * I) ∧ B (i + 1) =
      fun s => (A (i * p + p) s + (-(2 * π * b) : ℝ) * I) + (-(2 * π * (b * i)) : ℝ) * I := fun i =>
    ⟨rfl, by funext s; simp only [B]; rw [show (i + 1) * p = i * p + p by ring]; push_cast; ring⟩
  -- the argument for an order `S`
  have key : ∀ S : (ℝ → ℂ) → (ℝ → ℂ) → Prop, (∀ X Y X' Y' : ℝ → ℂ, Arc X → Arc Y → Arc X' → Arc Y'
      → Dis X Y → (∀ᶠ s in atBot, X' (s + l * Real.log 2) = G (X s)) → (∀ᶠ s in atBot,
      Y' (s + l * Real.log 2) = G (Y s)) → S X Y → S X' Y') →
      (∀ X Y Z : ℝ → ℂ, Arc X → Arc Y → Arc Z → Dis X Y → Dis Y Z → S X Y → S Y Z → S X Z)
          → (∀ (X Y : ℝ → ℂ) (y : ℝ), S X Y → S (fun s => X s + y * I) fun s => Y s + y * I)
          → (∀ X Y : ℝ → ℂ, Arc X → Arc Y → Dis X Y → S X Y → ¬ S Y X) → ¬ S (B 0) (B 1) := by
    intro S s1 s2 s3 s4 h0
    have h1 : ∀ j, S (A j) fun s => A (j + p) s + (-(2 * π * b) : ℝ) * I := fun j => by
      induction j with
      | zero =>
        have h2 := (hBs 0).2
        rw [hB0, h2] at h0; simpa using h0
      | succ j ih =>
        exact s1 _ _ _ _ (P.arc j) ((P.arc _).add _) (P.arc _) ((P.arc _).add _)
          (hN j) ((P.dyn j).mono fun s hs => hs.symm) (hdyn2 j) ih
    have h2 : ∀ i, S (B i) (B (i + 1)) := fun i => by rw [(hBs i).2]; exact s3 _ _ _ (h1 (i * p))
    have hd : ∀ i, Dis (B i) (B (i + 1)) := fun i s t e => by
      rw [(hBs i).2] at e
      exact hN (i * p) s t (add_right_cancel e)
    have h3 : ∀ i, i + 1 < k → S (B 0) (B (i + 1)) := fun i => by
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        exact s2 _ _ _ (hBa _) (hBa _) (hBa _)
          (by rw [hB0]; exact hd0 (i + 1) (by omega) (by omega)) (hd _) (ih (by omega)) (h2 _)
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have h4 := h2 (k' + 1)
    rw [show k' + 1 + 1 = k by omega, hBk, ← hB0] at h4
    exact s4 _ _ (hBa _) (hBa _) (by rw [hB0]; exact hd0 (k' + 1) (by omega) (by omega))
        (h3 k' (by omega)) h4
  have hd1 : Dis (B 0) (B 1) := by rw [hB0]; exact hd0 1 one_pos (by omega)
  rcases below_or (hBa 0) (hBa 1) hd1 with h | h
  · exact key Below (fun X Y X' Y' a1 a2 a3 a4 a5 a6 a7 a8 => below_shift (a := l * Real.log 2)
      (b := l * Real.log 2) (a8.map a1 a2 (a3.shift _) (a4.shift _) a5 hG.near a6 a7))
      (fun X Y Z a1 a2 a3 a4 a5 a6 a7 => a6.trans a1 a2 a3 a4 a5 a7) (fun X Y y h => h.add y)
          (fun X Y a1 a2 a3 h => h.not a1 a2 a3) h
  · exact key (fun X Y => Below Y X) (fun X Y X' Y' a1 a2 a3 a4 a5 a6 a7 a8 => below_shift (a :=
      l * Real.log 2) (b := l * Real.log 2) (a8.map a2 a1 (a4.shift _) (a3.shift _)
      a5.symm hG.near a7 a6))
      (fun X Y Z a1 a2 a3 a4 a5 a6 a7 => a7.trans a3 a2 a1 a5.symm a4.symm a6) (fun X Y y h =>
          h.add y) (fun X Y a1 a2 a3 h => h.not a2 a1 a3.symm) h

end Chain

/-- the turn in several periods -/
lemma turn_mul {A : ℝ → ℂ} {T : ℝ} {Λ : ℂ}
    (h : Tendsto (fun s => A (s + T) - A s) atBot (𝓝 Λ)) (n : ℕ) :
    Tendsto (fun s => A (s + n * T) - A s) atBot (𝓝 (n * Λ)) := by
  induction n with
  | zero => simp
  | succ n
    ih =>
    have h2 := (ih.comp (tendsto_atBot_add_const_right atBot T tendsto_id)).add h
    rw [show ((n + 1 : ℕ) : ℂ) * Λ = n * Λ + Λ by push_cast; ring]
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply, id]
    rw [show s + T + n * T = s + ((n + 1 : ℕ) : ℝ) * T by push_cast; ring]; ring

/--
a ray whose turn in `q` periods is `q L - 2πi ν`, `ν` prime to `q`, has the exact period `q`
-/
lemma exact_period (hΨ : Boettcher d Ψ) (hx : f d x = x) (hd : HasDerivAt (f d) μ x)
    (hμ : μ ≠ 0) {θ : ℝ} (hl : Ld (Crossing.rayG Ψ) θ x) {A : ℝ → ℂ} (hA : Continuous A)
    (hAe : ∀ s : ℝ, exp (A s) = psi Ψ θ s - x) {q : ℕ} {ν : ℤ} (hν : IsCoprime (q : ℤ) ν)
    {L : ℂ} (hL : exp L = μ)
    (hΛ : Tendsto (fun s => A (s + q * Real.log 2) - A s) atBot (𝓝 (q * L - 2 * π * I * ν)))
    {j : ℕ} (hj : 0 < j) (hjq : j < q) : ¬∃ m : ℤ, 2 ^ j * θ = θ + m := fun hm =>
  by
  obtain ⟨A₁, Λ₁, a1, a2, a3, a4⟩ :=
    ray_turn hΨ (Function.iterate_fixed hx j) (HasDerivAt.iterate x hd hx j)
      (pow_ne_zero j hμ) hm hl
  obtain ⟨n, hn⟩ :=
    log_unique isPreconnected_univ univ_nonempty (L := A) (M := A₁) hA.continuousOn
      a1.continuousOn fun s _ => by rw [hAe, a2]
  have h1 : Tendsto (fun s => A (s + j * Real.log 2) - A s) atBot (𝓝 Λ₁) :=
    a4.congr fun s => by rw [hn _ (mem_univ _), hn s (mem_univ _)]; ring
  have h2 := turn_mul h1 q
  have h3 := turn_mul hΛ j
  have h4 : (q : ℂ) * Λ₁ = j * (q * L - 2 * π * I * ν) :=
    by
    refine tendsto_nhds_unique h2 (h3.congr fun s => ?_)
    rw [show (j : ℝ) * (q * Real.log 2) = q * (j * Real.log 2) by ring]
  obtain ⟨m, hm⟩ :=
    exp_eq_exp_iff_exists_int.1 (show exp Λ₁ = exp (j * L) by rw [a3, exp_natCast_mul, hL])
  have h5 : ((q * m : ℤ) : ℂ) * (2 * π * I) = ((-(j * ν) : ℤ) : ℂ) * (2 * π * I) := by
    rw [hm] at h4; push_cast; linear_combination h4
  have h6 : (q : ℤ) * m = -(j * ν) := by
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero h5
  have h7 : (q : ℤ) ∣ j := hν.dvd_of_dvd_mul_right ⟨-m, by linear_combination h6⟩
  exact absurd (Nat.le_of_dvd hj (by exact_mod_cast h7)) (by omega)

/-- near the fixed point the conjugacy holds for the first iterates -/
lemma Loc.iter {F g : ℂ → ℂ} {ρ : ℝ} (Q : Loc h F g x x' ρ) (hF : Continuous F)
    (hx : F x = x) (q : ℕ) : ∀ᶠ z in 𝓝 x, F^[q] z ∈ ball x ρ ∧ g^[q] (h z) = h (F^[q] z) :=
  by
  induction q with
  | zero => filter_upwards [ball_mem_nhds x Q.pos] with z hz using ⟨hz, rfl⟩
  | succ q
    ih =>
    have h1 : Tendsto F^[q + 1] (𝓝 x) (𝓝 x) := by
      simpa only [Function.iterate_fixed hx] using (hF.iterate (q + 1)).tendsto x
    filter_upwards [ih, h1.eventually (ball_mem_nhds x Q.pos)] with z h2 h3
    refine ⟨h3, ?_⟩
    rw [Function.iterate_succ_apply'] at h3 ⊢
    rw [h2.2, ← Q.conj _ h2.1 h3, Function.iterate_succ_apply']

/-- **The image of a ray determines a ray**, with the same turn -/
theorem image_ray (hΦ : Boettcher c Φ) (hΨ : Boettcher d Ψ) {l q : ℕ} (hl : 0 < l)
    (hq : 0 < q) (hx : (f c)^[l] x = x) {ρ : ℝ} (Q : Loc h (f c)^[l] (f d) x x' ρ)
    (hout : ∀ z ∈ ball x ρ, 0 < Gr c z → 0 < Gr d (h z)) {θ : ℝ}
    (hθ : ∃ k : ℤ, 2 ^ (l * q) * θ = θ + k) (hld : Ld (Crossing.rayG Φ) θ x)
    (hx' : f d x' = x') (hμ : deriv (f d) x' ≠ 0) :
    ∃ θ' : ℝ,
      (∃ m : ℤ, 2 ^ q * θ' = θ' + m) ∧
        Ld (Crossing.rayG Ψ) θ' x' ∧
          ∃ (A : ℝ → ℂ) (Λ : ℂ),
            Continuous A ∧
              (∀ s : ℝ, exp (A s) = psi Ψ θ' s - x') ∧
                Tendsto (fun s => A (s + q * Real.log 2) - A s) atBot (𝓝 Λ) ∧
                  ∀ (D : ℝ → ℂ) (s₁ : ℝ),
                    ContinuousOn D (Iic s₁) →
                      (∀ s ≤ s₁, exp (D s) = h (psi Φ θ s) - x') →
                        Tendsto (fun s => D (s + q * (l * Real.log 2)) - D s) atBot (𝓝 Λ) :=
  by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ : 0 < (q : ℝ) * (l * Real.log 2) :=
    by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < l := by exact_mod_cast hl
    positivity
  have hd' : HasDerivAt (f d) (deriv (f d) x') x' := by
    simpa using (iter_diff d 1 x').hasDerivAt
  obtain ⟨s₀, hs₀⟩ :=
    eventually_atBot.1
      (((ld_iff.1 hld).eventually (ball_mem_nhds x Q.pos)).and
        ((ld_iff.1 hld).eventually (Q.iter ((f_cont c).iterate l) hx q)))
  let δ : ℝ → ℂ := fun s => h (psi Φ θ s)
  have key :
    ∀ s₂ ≤ s₀,
      ∃ (θ' : ℝ) (w : ℝ → ℂ) (α : ℝ),
        (∃ k : ℤ, 2 ^ q * θ' = θ' + k) ∧
          0 < α ∧
            α < π / 2 ∧
              Continuous w ∧
                (∀ s ≤ s₂, |(w s).im| ≤ α ∧ psi Ψ θ' (w s) = δ s) ∧
                  ∀ s,
                    s + q * (l * Real.log 2) ≤ s₂ →
                      w (s + q * (l * Real.log 2)) = w s + ((q * Real.log 2 : ℝ) : ℂ) :=
    fun s₂ h2 =>
    by
    refine
      arc_ray hΨ hq hτ
        (Q.cont.comp (psi_cont hΦ _).continuousOn fun s hs => (hs₀ s (le_trans hs h2)).1)
        (fun s hs => hout _ (hs₀ s (hs.trans h2)).1 ?_) fun s hs => ?_
    · rw [psi_Gr hΦ _ (real_str s)]; exact re_exp_pos (real_str s)
    · have h3 := (hs₀ s (by linarith)).2.2
      rw [← Function.iterate_mul, psi_per hΦ hθ] at h3
      rw [h3]; simp only [δ]; congr 3; push_cast; ring
  obtain ⟨θ', w, α, h1, h2, h3, h4, h5, h6⟩ := key s₀ le_rfl
  have hre := arc_re hq hτ h4 h6
  have hδ : Tendsto δ atBot (𝓝 x') :=
    by
    have := (Q.cont.continuousAt (ball_mem_nhds x Q.pos)).tendsto.comp (ld_iff.1 hld)
    rwa [Q.val] at this
  have hld' := arc_land hΨ hq h1 h3 h5 hre hδ
  obtain ⟨A, Λ, a1, a2, -, a4⟩ :=
    ray_turn hΨ (Function.iterate_fixed hx' q) (HasDerivAt.iterate x' hd' hx' q)
      (pow_ne_zero q hμ) h1 hld'
  refine ⟨θ', h1, hld', A, Λ, a1, a2, a4, fun D s₁ hD hDe => ?_⟩
  exact
    arc_turn hΨ (Function.iterate_fixed hx' q) (HasDerivAt.iterate x' hd' hx' q)
      (pow_ne_zero q hμ) h1 hld' h2 h3 h4 (s₀ := min s₀ s₁)
      (fun s hs => h5 s (hs.trans (min_le_left _ _)))
      (fun s hs => h6 s (hs.trans (min_le_left _ _))) hre a1 a2 a4
      (hD.mono (Iic_subset_Iic.2 (min_le_right _ _))) fun s hs =>
      hDe s (hs.trans (min_le_right _ _))

/--
**Yoccoz's inequality** for one cycle of rays, of exact period `q` under `f^l`, with the turn `q L
- 2πi ν`
-/
lemma yoc_turn (hΨ : Boettcher d Ψ) {l : ℕ} (hl0 : 0 < l) (hx : (f d)^[l] x = x)
    (hrep : 1 < ‖deriv (f d)^[l] x‖) {q : ℕ} (hq : 0 < q) {ν : ℤ} {L : ℂ}
    (hL : exp L = deriv (f d)^[l] x) {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ (l * q) * θ = θ + m)
    (hex : ∀ j, 0 < j → j < q → ¬∃ m : ℤ, 2 ^ (l * j) * θ = θ + m)
    (hl : Ld (Crossing.rayG Ψ) θ x) {A : ℝ → ℂ} (hA : Continuous A)
    (hAe : ∀ s : ℝ, exp (A s) = psi Ψ θ s - x)
    (hΛ :
      Tendsto (fun s => A (s + q * (l * Real.log 2)) - A s) atBot
        (𝓝 (q * L - 2 * π * I * ν))) :
    ‖L - 2 * π * I * (ν / q)‖ ^ 2 ≤ 2 * (l * Real.log 2) / q * L.re :=
  by
  have hd := (iter_diff d l x).hasDerivAt
  set μ := deriv (f d)^[l] x with hμ
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hdq : HasDerivAt (f d)^[l * q] (μ ^ q) x :=
    by rw [Function.iterate_mul]; exact HasDerivAt.iterate x hd hx q
  have hxq : (f d)^[l * q] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hx q
  have hper : ∀ j : ℕ, ∃ m : ℤ, 2 ^ (l * q) * (2 ^ (l * j) * θ) = 2 ^ (l * j) * θ + m :=
    fun j => by
      obtain ⟨m, hm⟩ := hθ
      exact ⟨2 ^ (l * j) * m, by push_cast; linear_combination 2 ^ (l * j) * hm⟩
  have hland := ld_mul' hΨ hx hl
  have hT : ∀ s : ℝ, s + ((l * q : ℕ) : ℝ) * Real.log 2 = s + q * (l * Real.log 2) :=
    fun s => by push_cast; ring
  have hturn :
    ∀ j : ℕ,
      ∃ A' : ℝ → ℂ,
        Continuous A' ∧
          (∀ s : ℝ, exp (A' s) = psi Ψ (2 ^ (l * j) * θ) s - x) ∧
            Tendsto (fun s => A' (s + ((l * q : ℕ) : ℝ) * Real.log 2) - A' s) atBot
              (𝓝 (q * L - 2 * π * I * ν)) :=
    fun j => by
    induction j with
    | zero => exact ⟨A, hA, by simpa using hAe, hΛ.congr fun s => by rw [hT]⟩
    | succ j ih =>
      obtain ⟨A₁, b1, b2, b3⟩ := ih
      obtain ⟨A₂, -, c1, c2, -, -⟩ :=
        ray_turn hΨ hxq hdq (pow_ne_zero q hμ0) (hper (j + 1)) (hland (j + 1))
      have e : (2 : ℝ) ^ (l * (j + 1)) * θ = 2 ^ l * (2 ^ (l * j) * θ) := by
        rw [← mul_assoc, ← pow_add]; congr 2; ring
      exact ⟨A₂, c1, c2, turn_push hΨ hx hd hμ0 (hland j) b1 b2 c1 (by rwa [e] at c2) b3⟩
  choose A' b1 b2 b3 using hturn
  have hdis :
    ∀ i j : ℕ, i < j → j < q → ¬∃ m : ℤ, (2 : ℝ) ^ (l * i) * θ = 2 ^ (l * j) * θ + m :=
    fun i j hij hj ⟨m, hm⟩ => by
    obtain ⟨m', hm'⟩ := hθ
    refine hex (q - j + i) (by omega) (by omega) ⟨m' + 2 ^ (l * (q - j)) * m, ?_⟩
    have e1 : (2 : ℝ) ^ (l * (q - j)) * 2 ^ (l * j) = 2 ^ (l * q) := by
      rw [← pow_add, ← mul_add]; congr 2; omega
    rw [mul_add, pow_add]; push_cast;
    linear_combination 2 ^ (l * (q - j)) * hm + θ * e1 + hm'
  have h3 :=
    spiral hΨ (Nat.mul_pos hl0 hq) hxq hdq (by rw [norm_pow]; exact one_lt_pow₀ hrep hq.ne')
      (ι := Fin q) (θ := fun i => 2 ^ (l * (i : ℕ)) * θ) (fun i => hper _)
      (fun i => hland _)
      (fun i j ⟨m, hm⟩ => by
        rcases lt_trichotomy (i : ℕ) j with h | h | h
        · exact absurd ⟨m, hm⟩ (hdis _ _ h j.isLt)
        · exact Fin.ext h
        · exact absurd ⟨-m, by push_cast; linarith⟩ (hdis _ _ h i.isLt))
      (A := fun i => A' i) (fun i => b1 _) (fun i s => b2 _ s) (Λ := fun _ =>
      q * L - 2 * π * I * ν) (fun i => b3 _)
      (fun i => by
        rw [exp_sub, exp_natCast_mul, hL, show 2 * π * I * (ν : ℂ) = ν * (2 * π * I) by ring,
          exp_int_mul_two_pi_mul_I, div_one])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_pow,
    Real.log_pow] at h3
  have hLre : L.re = Real.log ‖μ‖ := by rw [← hL, norm_exp, Real.log_exp]
  have hNc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : ‖(q * L - 2 * π * I * ν : ℂ)‖ = q * ‖L - 2 * π * I * (ν / q)‖ := by
    rw [← Complex.norm_natCast q, ← norm_mul]; congr 1; field_simp
  rw [e1] at h3
  push_cast at h3
  rw [hLre, div_mul_eq_mul_div, le_div_iff₀ hq']
  have h4 :
    (q : ℝ) * (q : ℝ) * (‖L - 2 * π * I * (ν / q)‖ ^ 2 * q) ≤
      q * q * (2 * (l * Real.log 2) * Real.log ‖μ‖) :=
    by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **The rays at a repelling point under a conjugacy with orientation**: a ray of exact period
`q` under `f_c^l` gives a ray of exact period `q` under `f_d`, with the same rotation number
`ν/q`, `ν` prime to `q`; so Yoccoz's inequality holds for both points with this number. -/
theorem rep_transfer (hΦ : Boettcher c Φ) (hΨ : Boettcher d Ψ) {l q : ℕ} (hl : 0 < l)
    (hq : 0 < q) (hx : (f c)^[l] x = x) (hrep : 1 < ‖deriv (f c)^[l] x‖) {θ : ℝ}
    (hθ : ∃ m : ℤ, 2 ^ (l * q) * θ = θ + m)
    (hex : ∀ j, 0 < j → j < q → ¬ ∃ m : ℤ, 2 ^ (l * j) * θ = θ + m)
    (hld : Ld (Crossing.rayG Φ) θ x) {ρ : ℝ} (Q : Loc h (f c)^[l] (f d) x x' ρ)
    (hout : ∀ z ∈ ball x ρ, 0 < Gr c z → 0 < Gr d (h z)) (hx' : f d x' = x')
    (hrep' : 1 < ‖deriv (f d) x'‖) :
    ∃ (ν : ℤ) (L L' : ℂ) (θ' : ℝ), IsCoprime (q : ℤ) ν ∧ exp L = deriv (f c)^[l] x ∧
      ‖L - 2 * π * I * (ν / q)‖ ^ 2 ≤ 2 * (l * Real.log 2) / q * L.re ∧
      exp L' = deriv (f d) x' ∧ ‖L' - 2 * π * I * (ν / q)‖ ^ 2 ≤ 2 * Real.log 2 / q * L'.re ∧
      (∃ m : ℤ, 2 ^ q * θ' = θ' + m) ∧ (∀ j, 0 < j → j < q → ¬ ∃ m : ℤ, 2 ^ j * θ' = θ' + m) ∧
      Ld (Crossing.rayG Ψ) θ' x' := by
  have hd := (iter_diff c l x).hasDerivAt
  have hd' : HasDerivAt (f d) (deriv (f d) x') x' := by simpa using (iter_diff d 1 x').hasDerivAt
  have hμ0 : deriv (f c)^[l] x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hμ0' : deriv (f d) x' ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨ρ₁, G, hG⟩ := exists_logForm ((iter_diff c l).analyticAt x) hx hd hμ0
  obtain ⟨A, P⟩ := exists_chain hΦ hx hld hG
  obtain ⟨ν, hν⟩ := P.close hθ
  have hcop := P.coprime hΦ hG hq hex hν
  have hA0 : ∀ s : ℝ, exp (A 0 s) = psi Φ θ s - x := by simpa using P.eq 0
  -- the turn at `x`
  obtain ⟨L, hL, hL1⟩ := log_near hG hx hd hμ0
  have ht := P.turn hν (H := id) (σ := 0) (fun u _ n => rfl) hL1
  -- the turn at `x'`
  obtain ⟨σ, H, H0, H1, H2, H3⟩ := Q.lift
  obtain ⟨L', hL', hL1'⟩ := Q.comm hx hd hμ0
    (by simpa using (iter_diff d 1).analyticAt x') hx' hd' hμ0' hG H0 H1 H2
  have ht' := P.turn hν H3 hL1'
  obtain ⟨θ', h1, h2, B, Λ, a1, a2, a3, a4⟩ := image_ray hΦ hΨ hl hq hx Q hout hθ hld hx' hμ0'
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 ((P.arc 0).bot.eventually_lt_atBot σ)
  have h3 := a4 (fun s => H (A 0 s)) s₁
    (H1.comp (P.arc 0).cont.continuousOn fun s hs => hs₁ s hs) fun s hs => by
    rw [H2 _ (hs₁ s hs), hA0, add_sub_cancel]
  rw [tendsto_nhds_unique h3 ht'] at a3
  have h5 := fun j (hj : 0 < j) (hjq : j < q) =>
    exact_period hΨ hx' hd' hμ0' h2 a1 a2 hcop hL' a3 hj hjq
  refine ⟨ν, L, L', θ', hcop, hL,
    yoc_turn hΦ hl hx hrep hq hL hθ hex hld (P.arc 0).cont hA0 ht, hL', ?_, h1, h5, h2⟩
  have := yoc_turn hΨ (l := 1) one_pos (by simpa using hx') (by simpa using hrep') hq
    (by simpa using hL') (by simpa using h1) (by simpa using h5) h2 a1 a2 (by simpa using a3)
  simpa using this

end MLC.TnF
