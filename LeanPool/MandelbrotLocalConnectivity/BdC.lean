/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdB
public import LeanPool.MandelbrotLocalConnectivity.MilSK
public import LeanPool.MandelbrotLocalConnectivity.MilSTop
public import LeanPool.MandelbrotLocalConnectivity.TnFB

/-!
# Connected sets in `M` on which a cycle repels, near an irrationally indifferent parameter

Paper proof: `notes-review/Bdry-proof.md`, sections 2.2 - 2.5.
* `Sec N n x m`: over the open set `N` the cycle of `x c` has the period `n` and the multiplier `m
  c`;
* `lands_const`: a ray with rotation denominator `q ≥ 2` that lands at `x c` for one parameter of
  a connected subset of `M`, on which the cycle repels, lands there for all;
* `num`: the numerical part;
* **`small`**: such a subset of `M` on which `m` is once near `lam` (of modulus `1`, not a root of
  unity) is small.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Bd
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.LitRen MLC.ParamFacts MLC.WakeD MLC.MilS MLC.StarRot
open MLC.Pseudo (Lands)

variable {N K : Set ℂ} {n q : ℕ} {x m : ℂ → ℂ} {c c₁ z lam : ℂ} {θ : ℝ}

/-- over `N` the cycle of `x c` has the period `n` and the multiplier `m c` -/
structure Sec (N : Set ℂ) (n : ℕ) (x m : ℂ → ℂ) : Prop where
  opn : IsOpen N
  pos : 0 < n
  cyc : ∀ c ∈ N, IsCycle c n (x c) (m c)
  cont : ∀ c ∈ N, ContinuousAt x c

/-- the period of a ray at a point of period `n` -/
lemma period_mul (hc : c ∈ M) (hz : Function.minimalPeriod (f c) z = n) {k : ℕ} (hk : 0 < k)
    (hθ : PerAng k θ) (hl : Lands Btt.Rb c θ z) : ∃ q, 0 < q ∧ k = n * q :=
  by
  have X := itf.dyn hc
  obtain ⟨a, ha⟩ := hθ.1
  have h1 := X.ld_iter hl k
  rw [ha] at h1
  have h2 : (f c)^[k] z = z := tendsto_nhds_unique h1 (X.ld_add a hl)
  obtain ⟨q, hq⟩ : n ∣ k := by rw [← hz]; exact Function.IsPeriodicPt.minimalPeriod_dvd h2
  exact ⟨q, Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega, hq⟩

/-- **The rotation number** of the rays `2^(n j) θ` at a repelling point -/
lemma rep_data (hc : c ∈ M) (hn : 0 < n) (hq : 0 < q) (hz : (f c)^[n] z = z)
    (hrep : 1 < ‖deriv (f c)^[n] z‖) (hθ : PerAng (n * q) θ) (hl : Lands Btt.Rb c θ z) :
    ∃ (a : ℕ) (s : ℕ → ℝ),
      a.Coprime q ∧
        (∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ ∃ (i : ℕ) (m : ℤ), s j = 2 ^ (n * i) * θ + m) ∧
          (∀ i j, i < j → j < q → s i < s j) ∧
            ∀ j < q, ∃ m : ℤ, 2 ^ n * s j = s ((j + a) % q) + m :=
  by
  have X := itf.dyn hc
  have hfix : ∀ j, (f c)^[n * j] z = z := fun j => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hz j
  have hlj : ∀ j, Lands Btt.Rb c (2 ^ (n * j) * θ) z := fun j => by
    have := X.ld_iter hl (n * j); rwa [hfix] at this
  have hK : z ∈ Prim.fill c := by
    by_contra h
    have h2 := Gr_iter c z n
    rw [hz] at h2
    have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
    nlinarith [Gr_pos h]
  refine
    rot_comb hq hθ.1
      (fun j hj hjq ⟨a, ha⟩ =>
        hθ.2 (n * j) (Nat.mul_pos hn hj) (Nat.mul_lt_mul_of_pos_left hjq hn) a ha)
      fun i j k h => ?_
  exact
    X.order_iter itf.jan hK (orbit_ne (norm_pos_iff.1 (one_pos.trans hrep))) (hlj i) (hlj j)
      (hlj k) h

/--
**Yoccoz's inequality** with the rotation data of the ray `θ`, which may come from another parameter
-/
lemma ineq (hc : c ∈ M) (hn : 0 < n) (hq : 0 < q) (hz : (f c)^[n] z = z)
    (hrep : 1 < ‖deriv (f c)^[n] z‖) (hl : Lands Btt.Rb c θ z) {a : ℕ} {s : ℕ → ℝ}
    (h1 : a.Coprime q)
    (h2 : ∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ ∃ (i : ℕ) (m : ℤ), s j = 2 ^ (n * i) * θ + m)
    (h3 : ∀ i j, i < j → j < q → s i < s j)
    (h4 : ∀ j < q, ∃ m : ℤ, 2 ^ n * s j = s ((j + a) % q) + m) :
    ∃ L : ℂ,
      exp L = deriv (f c)^[n] z ∧
        ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ 2 * (n * Real.log 2) / q * L.re :=
  by
  have X := itf.dyn hc
  refine
    TnF.yocIneq c z n q a hc hn hq h1 hz hrep
      ⟨s, fun j hj => ⟨(h2 j hj).1, (h2 j hj).2.1, ?_⟩, h3, h4⟩
  obtain ⟨i, m, e⟩ := (h2 j hj).2.2
  have h5 := X.ld_add m (X.ld_iter hl (n * i))
  rwa [Function.iterate_mul, Function.iterate_fixed hz i, ← e] at h5

lemma rep_mul (hz : (f c)^[n] z = z) (hrep : 1 < ‖deriv (f c)^[n] z‖) (hq : 0 < q) :
    (f c)^[n * q] z = z ∧ 1 < ‖deriv (f c)^[n * q] z‖ :=
  by
  refine ⟨by rw [Function.iterate_mul]; exact Function.iterate_fixed hz q, ?_⟩
  rw [RootP.mult_pow hz, norm_pow]; exact one_lt_pow₀ hrep hq.ne'

/-- landing at `x c` is stable -/
lemma lands_near (S : Sec N n x m) (hc : c ∈ M) (hcN : c ∈ N) (hrep : 1 < ‖m c‖) {k : ℕ}
    (hk : 0 < k) (hθ : PerAng k θ) (hl : Lands Btt.Rb c θ (x c)) :
    ∀ᶠ b in 𝓝 c, b ∈ M → Lands Btt.Rb b θ (x b) :=
  by
  have C := S.cyc c hcN
  obtain ⟨q, hq, rfl⟩ := period_mul hc C.per hk hθ hl
  obtain ⟨h1, h2⟩ := rep_mul (q := q) C.fix (by rw [C.mult]; exact hrep) hq
  obtain ⟨v, va, v0, v1, -⟩ :=
    stab_per itf.boe hk hθ.1 (def_conn itf.boe (Gr_eq_zero hc) θ)
      ((lands_M itf.boe itf.eq hc).2 hl) h2
  have h3 : x =ᶠ[𝓝 c] v :=
    loc_eq (n := n * q) (S.cont c hcN) va.continuousAt v0.symm
      (fun h => by rw [v0] at h; rw [h] at h2; simp at h2)
      (by filter_upwards [S.opn.mem_nhds hcN] with b hb; rw [Function.iterate_mul]; exact
          Function.iterate_fixed (S.cyc b hb).fix q)
      (v1.mono fun b hb => hb.2.1)
  filter_upwards [v1, h3] with b hb e hbM
  rw [e]; exact (lands_M itf.boe itf.eq hbM).1 hb.2.2.2

/-- **The ray lands at `x c` for all parameters of the connected set `K`, or for none.** -/
theorem lands_const (S : Sec N n x m) (hK : IsPreconnected K) (hKM : K ⊆ M) (hKN : K ⊆ N)
    (hrep : ∀ c ∈ K, 1 < ‖m c‖) (hq : 2 ≤ q) (hθ : PerAng (n * q) θ) (h1 : c₁ ∈ K)
    (hl : Lands Btt.Rb c₁ θ (x c₁)) : ∀ c ∈ K, Lands Btt.Rb c θ (x c) := fun c hc =>
  by
  have hnq : 0 < n * q := Nat.mul_pos S.pos (by omega)
  refine
    (hK.induction₂ (fun a b => Lands Btt.Rb a θ (x a) ↔ Lands Btt.Rb b θ (x b))
          (fun a ha => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h1
          hc).1
      hl
  have C := S.cyc a (hKN ha)
  by_cases h : Lands Btt.Rb a θ (x a)
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lands_near S (hKM ha) (hKN ha) (hrep a ha) hnq hθ h)] with b hb
      hb'
    exact ⟨fun _ => hb' (hKM hb), fun _ => h⟩
  · obtain ⟨t, ⟨p, hp, ht⟩, hlt⟩ :=
      McL.landing_per a (hKM ha) (x a) n S.pos C.fix (by rw [C.mult]; exact hrep a ha)
    obtain ⟨d, d0, -, hd⟩ := exists_perAng hp ht
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lands_near S (hKM ha) (hKN ha) (hrep a ha) d0 hd hlt)] with b hb
      hb'
    refine ⟨fun h' => absurd h' h, fun h' => absurd ?_ h⟩
    have Cb := S.cyc b (hKN hb)
    rcases
      cases_of itf.jan itf.rays itf.boe itf.eq itf.land b (hKM hb) (x b) n t S.pos Cb.per
        ⟨d, d0, hd⟩ (hb' (hKM hb)) with
      ⟨h3, -⟩ | h3
    · obtain ⟨k, hk⟩ := h3 θ h'
      exact absurd hk (hθ.2 n S.pos (by nlinarith [S.pos]) k)
    · obtain ⟨j, k, e⟩ := h3 θ h'
      have X := itf.dyn (hKM hb)
      have h4 := X.ld_add k (X.ld_iter (hb' (hKM hb)) j)
      rw [← e] at h4
      have h5 : (f b)^[j] (x b) = x b := tendsto_nhds_unique h4 h'
      obtain ⟨i, rfl⟩ : n ∣ j := by rw [← Cb.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h5
      have X' := itf.dyn (hKM ha)
      have h6 := X'.ld_add k (X'.ld_iter hlt (n * i))
      rwa [← e, Function.iterate_mul, Function.iterate_fixed C.fix i] at h6

/-- the disks of Yoccoz's inequality near a number that is not a root of unity -/
lemma num {C : ℝ} (hC : 0 < C) (h1 : ‖lam‖ = 1) (h2 : ∀ k : ℕ, 0 < k → lam ^ k ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ a q : ℕ,
        0 < q →
          (∃ L : ℂ,
              ‖exp L - lam‖ < δ ∧ ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ C / q * L.re) →
            2 ≤ q ∧
              ∀ L : ℂ,
                ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ C / q * L.re → ‖exp L - lam‖ < ε :=
  by
  have hexp : ∀ e > 0, ∃ η > 0, ∀ w : ℂ, ‖w‖ < η → ‖exp w - 1‖ < e := fun e he =>
    by
    obtain ⟨η, hη, h⟩ :=
      Metric.continuousAt_iff.1 (continuous_exp.continuousAt (x := (0 : ℂ))) e he
    exact
      ⟨η, hη, fun w hw => by
        have hd := h (x := w) (by rwa [dist_zero_right])
        rwa [exp_zero, dist_eq_norm] at hd⟩
  obtain ⟨η, hη, a1⟩ := hexp (ε / 2) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 1 (C / η))
  have hQ1 : (1 : ℝ) < Q := (le_max_left _ _).trans_lt hQ
  have hQ2 : C / η < Q := (le_max_right _ _).trans_lt hQ
  obtain ⟨κ, hκ, a2⟩ :=
    Metric.eventually_nhds_iff.1
      (((continuous_pow Q.factorial).continuousAt (x := lam)).eventually_ne
        (h2 _ Q.factorial_pos))
  set κ' := min κ (ε / 2) with hκ'
  have hκ0 : 0 < κ' := lt_min hκ (by positivity)
  obtain ⟨η₂, hη₂, a3⟩ := hexp (κ' / 2) (by positivity)
  refine ⟨min (κ' / 2) (η₂ ^ 2 / (2 * C)), lt_min (by positivity) (by positivity), ?_⟩
  rintro a q hq ⟨L, b1, b2⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set u : ℂ := 2 * Real.pi * I * (a / q) with hu
  set E : ℂ := exp u with hE
  have hure : u.re = 0 :=
    by
    have : u = ((2 * Real.pi * (a / q) : ℝ) : ℂ) * I := by rw [hu]; push_cast; ring
    rw [this]; simp
  have hE1 : ‖E‖ = 1 := by rw [hE, norm_exp, hure, Real.exp_zero]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEq : E ^ q = 1 :=
    by
    rw [hE, ← exp_natCast_mul, hu,
      show (q : ℂ) * (2 * Real.pi * I * (a / q)) = a * (2 * Real.pi * I) by field_simp]
    exact exp_nat_mul_two_pi_mul_I a
  have hd : ∀ L : ℂ, ‖exp L - E‖ = ‖exp (L - u) - 1‖ := fun L => by
    rw [show exp L - E = E * (exp (L - u) - 1) by rw [exp_sub, hE]; field_simp [exp_ne_zero],
      norm_mul, hE1, one_mul]
      -- `E` is near `lam`
  have b3 : L.re ≤ η₂ ^ 2 / (2 * C) :=
    by
    have h3 : ‖exp L‖ ≤ 1 + ‖exp L - lam‖ := by
      have := norm_add_le lam (exp L - lam)
      rwa [add_sub_cancel, h1] at this
    rw [norm_exp] at h3
    have h4 := Real.add_one_le_exp L.re
    have h5 := b1.trans_le (min_le_right _ _)
    linarith
  have b4 : ‖L - u‖ < η₂ :=
    by
    have h3 : 0 ≤ L.re := by
      by_contra! h
      have : C / q * L.re < 0 := mul_neg_of_pos_of_neg (by positivity) h
      nlinarith [sq_nonneg ‖L - u‖]
    have h4 : C / q ≤ C := div_le_self hC.le hq1
    have h5 : C * L.re ≤ η₂ ^ 2 / 2 := by
      calc
        C * L.re ≤ C * (η₂ ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left b3 hC.le
        _ = η₂ ^ 2 / 2 := by field_simp
    have h6 : ‖L - u‖ ^ 2 < η₂ ^ 2 := by
      nlinarith [sq_pos_of_pos hη₂, mul_le_mul_of_nonneg_right h4 h3]
    exact lt_of_pow_lt_pow_left₀ 2 hη₂.le h6
  have b5 : ‖E - lam‖ < κ' :=
    by
    have h3 := norm_sub_le_norm_sub_add_norm_sub E (exp L) lam
    rw [norm_sub_rev E (exp L), hd] at h3
    have := a3 _ b4; have := b1.trans_le (min_le_left _ _)
    linarith
  have b6 : Q < q := by
    by_contra! h
    refine a2 (y := E) (by rw [dist_eq_norm]; exact b5.trans_le (min_le_left _ _)) ?_
    obtain ⟨j, hj⟩ := Nat.dvd_factorial hq h
    rw [hj, pow_mul, hEq, one_pow]
  have b7 : (Q : ℝ) < q := by exact_mod_cast b6
  refine
    ⟨by
      have : (1 : ℝ) < q := by linarith
      have : 1 < q := by exact_mod_cast this
      omega, fun L' hL' => ?_⟩
  have b8 : ‖L' - u‖ < η :=
    by
    have h3 : L'.re ≤ ‖L' - u‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm (L' - u));
      rwa [sub_re, hure, sub_zero] at this
    have h4 : ‖L' - u‖ ≤ C / q := by
      by_contra! h
      have h5 : 0 < ‖L' - u‖ := lt_trans (by positivity) h
      have h6 : C / q * L'.re ≤ C / q * ‖L' - u‖ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    refine h4.trans_lt ?_
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hη] at hQ2
    nlinarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub (exp L') E lam
  rw [hd] at h3
  have := a1 _ b8; have := b5.trans_le (min_le_right _ _)
  linarith

/-- **Connected subsets of `M` on which the cycle repels are small near `lam`.** -/
theorem small (S : Sec N n x m) (h1 : ‖lam‖ = 1) (h2 : ∀ k : ℕ, 0 < k → lam ^ k ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ K : Set ℂ,
        IsPreconnected K →
          K ⊆ M →
            K ⊆ N →
              (∀ c ∈ K, 1 < ‖m c‖) →
                (∃ c ∈ K, ‖m c - lam‖ < δ) → ∀ c ∈ K, ‖m c - lam‖ < ε :=
  by
  have hC : 0 < 2 * (n * Real.log 2) :=
    by
    have := Real.log_pos one_lt_two; have : (0 : ℝ) < n := by exact_mod_cast S.pos
    positivity
  obtain ⟨δ, hδ, h⟩ := num hC h1 h2 hε
  refine ⟨δ, hδ, fun K hK hKM hKN hrep ⟨c₁, hc₁, hd⟩ c hc => ?_⟩
  have C := S.cyc c₁ (hKN hc₁)
  have hr : ∀ c ∈ K, 1 < ‖deriv (f c)^[n] (x c)‖ := fun c hc => by
    rw [(S.cyc c (hKN hc)).mult]; exact hrep c hc
  obtain ⟨t, ⟨p, hp, ht⟩, hlt⟩ :=
    McL.landing_per c₁ (hKM hc₁) (x c₁) n S.pos C.fix (hr c₁ hc₁)
  obtain ⟨d, d0, -, hdt⟩ := exists_perAng hp ht
  obtain ⟨q, hq, rfl⟩ := period_mul (hKM hc₁) C.per d0 hdt hlt
  obtain ⟨a, s, s1, s2, s3, s4⟩ := rep_data (hKM hc₁) S.pos hq C.fix (hr c₁ hc₁) hdt hlt
  obtain ⟨L, e, hL⟩ := ineq (hKM hc₁) S.pos hq C.fix (hr c₁ hc₁) hlt s1 s2 s3 s4
  obtain ⟨hq2, h3⟩ := h a q hq ⟨L, by rw [e, C.mult]; exact hd, hL⟩
  have hl := lands_const S hK hKM hKN hrep hq2 hdt hc₁ hlt c hc
  obtain ⟨L', e', hL'⟩ :=
    ineq (hKM hc) S.pos hq (S.cyc c (hKN hc)).fix (hr c hc) hl s1 s2 s3 s4
  have := h3 L' hL'
  rwa [e', (S.cyc c (hKN hc)).mult] at this

end MLC.Bd
