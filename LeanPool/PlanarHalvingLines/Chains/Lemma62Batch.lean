/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.Hall.Basic
public import LeanPool.PlanarHalvingLines.Chains.Lemma62Basic

/-! # A weighted matching estimate for batches of chains -/

@[expose] public section

namespace Halving
namespace Lemma62

open Finset Real

/-- The a0 given by `(1 + 1 / p) / 2`. -/
noncomputable def a0 (p : ℝ) : ℝ := (1 + 1 / p) / 2
/-- The xi given by `(1 - a0 p) / 2`. -/
noncomputable def xi (p : ℝ) : ℝ := (1 - a0 p) / 2
/-- The c4 given by `(p - 1) * (a0 p - 1 / p)`. -/
noncomputable def c4 (p : ℝ) : ℝ := (p - 1) * (a0 p - 1 / p)

theorem two_rpow_pos (x : ℝ) : 0 < (2:ℝ) ^ x := rpow_pos_of_pos (by norm_num) x

theorem two_rpow_le {x y : ℝ} (h : x ≤ y) : (2:ℝ) ^ x ≤ (2:ℝ) ^ y :=
  rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_rpow_mul (x y : ℝ) : (2:ℝ) ^ x * (2:ℝ) ^ y = (2:ℝ) ^ (x + y) :=
  (rpow_add (by norm_num) x y).symm
theorem two_rpow_rpow (x y : ℝ) : ((2:ℝ) ^ x) ^ y = (2:ℝ) ^ (x * y) :=
  (rpow_mul (by norm_num) x y).symm

theorem scaled_rpow (x : ℝ) {rI : ℝ} (hrI : 0 ≤ rI) (q : ℝ) :
    ((2:ℝ) ^ x * rI) ^ q = (2:ℝ) ^ (x * q) * rI ^ q := by
  rw [mul_rpow (two_rpow_pos x).le hrI, two_rpow_rpow]

theorem weighted {n : ℕ} (pr r : Fin n → ℝ) {rI q C10 C6 c : ℝ} (𝒥 : Finset (Fin n))
    (hpr0 : ∀ J, 0 ≤ pr J) (hpr1 : ∑ J, pr J = 1) (hr0 : ∀ J, 0 ≤ r J)
    (hrpos : ∀ J, 0 < pr J → 0 < r J) (hrI : 0 < rI) (hq : 0 < q) (hC10 : 0 < C10)
    (hC6 : 0 ≤ C6) (h10 : ∑ J, r J ^ q ≤ C10 * rI ^ q)
    (hJ : ∑ J ∈ 𝒥, r J ^ q ≤ C6 * (2 : ℝ) ^ (-c) * rI ^ q) :
    (1 / q) * (∑ J, pr J * (-logb 2 (pr J)) + c * ∑ J ∈ 𝒥, pr J - logb 2 (C10 + C6)) ≤
      ∑ J, pr J * logb 2 (rI / r J) := by
  have hrIq : 0 < rI ^ q := rpow_pos_of_pos hrI q
  set w : Fin n → ℝ := fun J => (r J / rI) ^ q * (if J ∈ 𝒥 then (2:ℝ) ^ c else 1) with hwdef
  have hfac : ∀ J, 0 < (if J ∈ 𝒥 then (2:ℝ) ^ c else 1) := by
    intro J; split_ifs
    · exact two_rpow_pos c
    · exact one_pos
  have hw0 : ∀ J, 0 ≤ w J := fun J =>
    mul_nonneg (rpow_nonneg (div_nonneg (hr0 J) hrI.le) _) (hfac J).le
  have hwpos : ∀ J, 0 < pr J → 0 < w J := fun J h =>
    mul_pos (rpow_pos_of_pos (div_pos (hrpos J h) hrI) _) (hfac J)
  have hwle : ∀ J, w J ≤ (r J / rI) ^ q + (if J ∈ 𝒥 then (2:ℝ) ^ c * (r J / rI) ^ q else 0) := by
    intro J
    have h0 : 0 ≤ (r J / rI) ^ q := rpow_nonneg (div_nonneg (hr0 J) hrI.le) _
    simp only [hwdef]
    split_ifs
    · nlinarith [two_rpow_pos c]
    · linarith
  have hdiv : ∀ J, (r J / rI) ^ q = r J ^ q / rI ^ q := fun J => div_rpow (hr0 J) hrI.le q
  have hsumw : ∑ J, w J ≤ C10 + C6 := by
    calc ∑ J, w J ≤ ∑ J, ((r J / rI) ^ q +
          (if J ∈ 𝒥 then (2:ℝ) ^ c * (r J / rI) ^ q else 0)) := sum_le_sum fun J _ => hwle J
      _ = (∑ J, r J ^ q) / rI ^ q + (2:ℝ) ^ c * ((∑ J ∈ 𝒥, r J ^ q) / rI ^ q) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum]
          simp only [hdiv, ← sum_div]
      _ ≤ C10 + (2:ℝ) ^ c * (C6 * (2:ℝ) ^ (-c)) := by
          gcongr
          · rw [div_le_iff₀ hrIq]; exact h10
          · rw [div_le_iff₀ hrIq]; exact hJ
      _ = C10 + C6 := by
          rw [mul_left_comm, two_rpow_mul, add_neg_cancel, rpow_zero, mul_one]
  have hW : 0 < C10 + C6 := by linarith
  have hg := gibbs pr w hpr0 hpr1 hw0 hwpos hW hsumw
  have hterm : ∀ J, pr J * logb 2 (w J) =
      -q * (pr J * logb 2 (rI / r J)) + (if J ∈ 𝒥 then c * pr J else 0) := by
    intro J
    rcases (hpr0 J).eq_or_lt with h | h
    · rw [← h]; simp
    · have hr := hrpos J h
      have hx : 0 < (r J / rI) ^ q := rpow_pos_of_pos (div_pos hr hrI) _
      simp only [hwdef]
      rw [logb_mul hx.ne' (hfac J).ne', logb_rpow_eq_mul_logb_of_pos (div_pos hr hrI),
        show r J / rI = (rI / r J)⁻¹ by rw [inv_div], logb_inv]
      split_ifs
      · rw [logb_rpow (by norm_num) (by norm_num)]; ring
      · rw [logb_one]; ring
  have hsum : ∑ J, pr J * logb 2 (w J) =
      -q * ∑ J, pr J * logb 2 (rI / r J) + c * ∑ J ∈ 𝒥, pr J := by
    rw [sum_congr rfl fun J _ => hterm J, sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter,
      ← mul_sum]
  rw [hsum] at hg
  have hH : ∑ J, pr J * (-logb 2 (pr J)) = -∑ J, pr J * logb 2 (pr J) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun J _ => by ring
  rw [hH, one_div, inv_mul_le_iff₀ hq]
  linarith

theorem removal {n : ℕ} (pr r : Fin n → ℝ) {rI q C10 ε θ c : ℝ} (hr0 : ∀ J, 0 ≤ r J)
    (hq : 0 < q) (hθ : 0 < θ) (hε0 : 0 ≤ ε)
    (h10 : ∑ J, r J ^ q ≤ C10 * rI ^ q)
    (h14 : ∑ J ∈ univ.filter (fun J => ε < pr J), pr J ≤ c) :
    ∑ J ∈ univ.filter (fun J => ¬ (pr J ≤ ε ∧ r J ≤ θ)), pr J ≤
      c + ε * (C10 * rI ^ q / θ ^ q) := by
  have hθq : 0 < θ ^ q := rpow_pos_of_pos hθ q
  have hpt : ∀ J, (if ¬ (pr J ≤ ε ∧ r J ≤ θ) then pr J else 0) ≤
      (if ε < pr J then pr J else 0) + ε * (r J ^ q / θ ^ q) := by
    intro J
    have hA : 0 ≤ ε * (r J ^ q / θ ^ q) :=
      mul_nonneg hε0 (div_nonneg (rpow_nonneg (hr0 J) _) hθq.le)
    by_cases h1 : pr J ≤ ε ∧ r J ≤ θ
    · rw [ite_eq_right (not_not.2 h1)]
      split_ifs with h2
      · linarith [h1.1]
      · linarith
    · rw [ite_eq_left h1]
      by_cases h2 : ε < pr J
      · rw [ite_eq_left h2]; linarith
      · rw [ite_eq_right h2]
        push Not at h2
        have hr : θ < r J := by
          by_contra h3
          push Not at h3
          exact h1 ⟨h2, h3⟩
        have h4 : 1 ≤ r J ^ q / θ ^ q := by
          rw [le_div_iff₀ hθq, one_mul]
          exact rpow_le_rpow hθ.le hr.le hq.le
        nlinarith
  calc ∑ J ∈ univ.filter (fun J => ¬ (pr J ≤ ε ∧ r J ≤ θ)), pr J
      = ∑ J, (if ¬ (pr J ≤ ε ∧ r J ≤ θ) then pr J else 0) := sum_filter _ _
    _ ≤ ∑ J, ((if ε < pr J then pr J else 0) + ε * (r J ^ q / θ ^ q)) :=
        sum_le_sum fun J _ => hpt J
    _ = ∑ J ∈ univ.filter (fun J => ε < pr J), pr J + ε * ((∑ J, r J ^ q) / θ ^ q) := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_div]
    _ ≤ c + ε * (C10 * rI ^ q / θ ^ q) := by
        have h5 : (∑ J, r J ^ q) / θ ^ q ≤ C10 * rI ^ q / θ ^ q :=
          div_le_div_of_nonneg_right h10 hθq.le
        have h6 := mul_le_mul_of_nonneg_left h5 hε0
        linarith

theorem sum_flags {n : ℕ} {Φ : Type} (ν : Φ → ℝ)
    (cell : Φ → Fin n) (G : Finset Φ) (P : Fin n → Prop) [DecidablePred P] :
    ∑ J ∈ univ.filter P, ∑ f ∈ G.filter (fun f => cell f = J), ν f =
      ∑ f ∈ G.filter (fun f => P (cell f)), ν f := by
  have hmaps : ∀ f ∈ G.filter (fun f => P (cell f)), cell f ∈ univ.filter P := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact hf.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun J hJ => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter, mem_univ, true_and] at hJ ⊢
  constructor
  · rintro ⟨hf, hc⟩
    exact ⟨hf, hc ▸ hJ, hc⟩
  · rintro ⟨hf, -, hc⟩
    exact ⟨hf, hc⟩

theorem sum_flags_R {n : ℕ} {Φ : Type} (ν : Φ → ℝ)
    (cell : Φ → Fin n) (G : Finset Φ) (R : Finset (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    ∑ J ∈ univ.filter P, (if J ∈ R then ∑ f ∈ G.filter (fun f => cell f = J), ν f else 0) =
      ∑ f ∈ G.filter (fun f => P (cell f) ∧ cell f ∈ R), ν f := by
  rw [← sum_filter, filter_filter]
  exact sum_flags ν cell G (fun J => P J ∧ J ∈ R)

private theorem retained_power_bound
    {p q u0 : ℝ}
    (hp : 1 < p)
    (hpq : p < q)
    (hq1 : q ≤ p + 1)
    (hu0 : 0 ≤ u0)
    {C4 C5 : ℝ}
    (hC4 : 0 ≤ C4)
    (hC5 : 0 ≤ C5)
    {n : ℕ}
    (r a b' : Fin n → ℝ)
    {rI : ℝ}
    {Φ : Type}
    (cell : Φ → Fin n)
    (act dst : Φ → Φ → ℝ)
    (hrI : 0 < rI)
    (ha0 : ∀ (J : Fin n), 0 ≤ a J)
    (hb0 : ∀ (J : Fin n), 0 ≤ b' J)
    (har : ∀ (J : Fin n), a J ≤ r J)
    (hrab : ∀ (J : Fin n), r J ≤ a J + b' J)
    (hbsum : ∑ J, b' J ≤ rI)
    (h5 : ∀ (f f' : Φ) (S : Finset (Fin n)) (u : ℝ),
    0 ≤ u →
    (∀ J ∈ S, cell f < J ∧ J < cell f' ∧ a J ≤ u) → ∑ J ∈ S, a J ^ q ≤ C5 * act f f' * max
        (dst f f') u ^ (q - 1))
    (hq0 : 0 < q)
    (hqq : 1 ≤ q)
    (hd0 : 0 < 1 / p)
    (hqd : 1 / q ≤ 1 / p)
    (ha0d : 1 / p < a0 p)
    (ha01 : a0 p < 1)
    (hqne : q ≠ 0)
    (hrIq : 0 < rI ^ q)
    (θ : ℝ)
    (hθdef : θ = 2 ^ (-(2 * u0)) * rI)
    (η : ℝ)
    (hηdef : η = 2 ^ (-(a0 p * u0)) * rI)
    (hθ : 0 < θ)
    (hη : 0 < η)
    (hθη : θ ≤ η)
    (hr0 : ∀ (J : Fin n), 0 ≤ r J)
    (R : Finset (Fin n))
    (hθR : ∀ J ∈ R, r J ≤ θ)
    (g : Fin n → ℕ)
    (M : ℕ)
    (hglt : ∀ (J J' : Fin n), g J < g J' → J < J')
    (hMhalf : (M : ℝ) ≤ (2 : ℝ) ^ u0 / 2)
    (repN : ℕ → Φ)
    (hrepC : ∀ i < M, g (cell (repN i)) = i ∧ cell (repN i) ∈ R)
    (N : ℕ) (hNdef : N = M - 2)
    (sN : ℕ → ℝ)
    (hsNdef : sN = fun j ↦ act (repN j) (repN (j + 2)))
    (wN : ℕ → ℝ)
    (hwNdef : wN = fun j ↦ dst (repN j) (repN (j + 2)))
    (hsN0 : ∀ (j : ℕ), 0 ≤ sN j)
    (hS4 : ∑ j ∈ range N, sN j ^ q ≤ 2 * C4 * rI ^ q)
    (𝒥 : Finset (Fin n))
    (h𝒥def : 𝒥 = univ.filter (fun J ↦ J ∈ R ∧ 1 ≤ g J ∧ g J + 2 ≤ M ∧ wN (g J - 1) ≤ η))
    (hmaps𝒥 : ∀ J ∈ 𝒥, g J - 1 ∈ range N) :
    ∑ J ∈ 𝒥, r J ^ q ≤ 2 ^ (p + 1) * (C5 * (2 * C4 + 1) + 1) * 2 ^ (-(c4 p * u0)) * rI ^ q := by
  classical
  have hR𝒥 : ∀ J ∈ 𝒥, J ∈ R ∧ 1 ≤ g J ∧ g J + 2 ≤ M ∧ wN (g J - 1) ≤ η := by
    intro J hJ
    simpa only [h𝒥def, mem_filter, mem_univ, true_and] using hJ
  have hcell : ∀ J ∈ 𝒥, r J ^ q ≤ 2 ^ q * (a J ^ q + min (b' J) θ ^ q) := by
    intro J hJ
    have hrθ := hθR J (hR𝒥 J hJ).1
    have h1 : r J ≤ a J + min (b' J) θ := by
      rcases le_total (b' J) θ with h | h
      · rw [min_eq_left h]; exact hrab J
      · rw [min_eq_right h]; linarith only [ha0 J, hrθ]
    calc r J ^ q ≤ (a J + min (b' J) θ) ^ q := rpow_le_rpow (hr0 J) h1 hq0.le
      _ ≤ 2 ^ q * (a J ^ q + min (b' J) θ ^ q) :=
          add_rpow_le (ha0 J) (le_min (hb0 J) hθ.le) hq0.le
  have hBpart : ∑ J ∈ 𝒥, min (b' J) θ ^ q ≤ (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q := by
    have h1 : ∑ J ∈ 𝒥, min (b' J) θ ^ q ≤ ∑ J ∈ 𝒥, θ ^ (q - 1) * b' J := by
      apply sum_le_sum
      intro J _
      calc min (b' J) θ ^ q ≤ θ ^ (q - 1) * min (b' J) θ :=
            rpow_le_of_le_thr (le_min (hb0 J) hθ.le) (min_le_right _ _) hqq
        _ ≤ θ ^ (q - 1) * b' J :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (rpow_nonneg hθ.le _)
    have h2 : ∑ J ∈ 𝒥, θ ^ (q - 1) * b' J ≤ θ ^ (q - 1) * rI := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hθ.le _)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun J _ _ => hb0 J)).trans hbsum
    have h3 : θ ^ (q - 1) * rI = (2:ℝ) ^ (-(2 * u0) * (q - 1)) * rI ^ q := by
      rw [hθdef, scaled_rpow _ hrI.le, mul_assoc, mul_comm (rI ^ (q - 1)),
        mul_rpow_sub_one hrI.le hq0.ne']
    have h4 : (2:ℝ) ^ (-(2 * u0) * (q - 1)) ≤ (2:ℝ) ^ (-(c4 p * u0)) := by
      apply two_rpow_le
      have : c4 p ≤ 2 * (q - 1) := by
        have h1 : (p - 1) * (a0 p - 1 / p) ≤ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [ha01, hd0]) (sub_nonneg.mpr hp.le)
        unfold c4
        linarith only [h1, hpq, hp]
      linarith only [mul_le_mul_of_nonneg_right this hu0]
    rw [h3] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h4 hrIq.le))
  have hA5 : ∀ j ∈ range N, ∑ J ∈ 𝒥.filter (fun J => g J - 1 = j), a J ^ q ≤
      C5 * (if wN j ≤ η then sN j * max (wN j) θ ^ (q - 1) else 0) := by
    intro j hj
    rw [mem_range] at hj
    split_ifs with hw
    · have := h5 (repN j) (repN (j + 2)) (𝒥.filter (fun J => g J - 1 = j)) θ hθ.le (by
        intro J hJ
        rw [mem_filter] at hJ
        obtain ⟨hJR, hg1, hg2, -⟩ := hR𝒥 J hJ.1
        have hgJ : g J = j + 1 := by omega
        refine ⟨?_, ?_, (har J).trans (hθR J hJR)⟩
        · apply hglt
          rw [(hrepC j (by omega)).1]
          omega
        · apply hglt
          rw [(hrepC (j + 2) (by omega)).1]
          omega)
      simpa only [hsNdef, hwNdef, mul_assoc] using this
    · rw [mul_zero]
      apply le_of_eq
      apply sum_eq_zero
      intro J hJ
      rw [mem_filter] at hJ
      obtain ⟨-, -, -, hw'⟩ := hR𝒥 J hJ.1
      rw [hJ.2] at hw'
      exact absurd hw' hw
  have hHold : ∑ j ∈ range N, sN j ≤ (1 + 2 * C4) * ((2:ℝ) ^ ((q - 1) / q * u0) * rI) := by
    have h1 : (∑ j ∈ range N, sN j) ^ q ≤ (N : ℝ) ^ (q - 1) * ∑ j ∈ range N, sN j ^ q := by
      have := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range N) hqq (fun j _ => hsN0 j)
      rwa [card_range] at this
    have hN : (N : ℝ) ≤ (2:ℝ) ^ u0 := by
      have : (N : ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
      exact this.trans (hMhalf.trans (by linarith only [two_rpow_pos u0]))
    have h2 : (N : ℝ) ^ (q - 1) ≤ ((2:ℝ) ^ u0) ^ (q - 1) :=
      rpow_le_rpow (Nat.cast_nonneg _) hN (sub_nonneg.mpr hqq)
    have h3 : ((2:ℝ) ^ ((q - 1) / q * u0) * rI) ^ q = ((2:ℝ) ^ u0) ^ (q - 1) * rI ^ q := by
      rw [scaled_rpow _ hrI.le, two_rpow_rpow]
      congr 2
      rw [mul_comm ((q - 1) / q) u0, mul_assoc, div_mul_cancel₀ _ hqne]
    have h4 : (∑ j ∈ range N, sN j) ^ q ≤ 2 * C4 * ((2:ℝ) ^ ((q - 1) / q * u0) * rI) ^ q := by
      rw [h3]
      calc (∑ j ∈ range N, sN j) ^ q ≤ (N : ℝ) ^ (q - 1) * ∑ j ∈ range N, sN j ^ q := h1
        _ ≤ ((2:ℝ) ^ u0) ^ (q - 1) * (2 * C4 * rI ^ q) :=
            mul_le_mul h2 hS4 (sum_nonneg fun j _ => rpow_nonneg (hsN0 j) _)
              (rpow_nonneg (two_rpow_pos _).le _)
        _ = 2 * C4 * (((2:ℝ) ^ u0) ^ (q - 1) * rI ^ q) := by ring
    exact le_of_rpow_le (mul_nonneg (two_rpow_pos _).le hrI.le)
      (mul_nonneg (by norm_num) hC4) hqq h4
  have hA5' : ∀ j ∈ range N, (if wN j ≤ η then sN j * max (wN j) θ ^ (q - 1) else 0) ≤
      η ^ (q - 1) * sN j := by
    intro j _
    split_ifs with hw
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (le_trans hθ.le (le_max_right _ _)) (max_le hw hθη) (sub_nonneg.mpr hqq))
        (hsN0 j)
    · exact mul_nonneg (rpow_nonneg hη.le _) (hsN0 j)
  have hExp : η ^ (q - 1) * ((2:ℝ) ^ ((q - 1) / q * u0) * rI) ≤
      (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q := by
    have e1 : η ^ (q - 1) * ((2:ℝ) ^ ((q - 1) / q * u0) * rI) =
        (2:ℝ) ^ (-(a0 p * u0) * (q - 1) + (q - 1) / q * u0) * (rI * rI ^ (q - 1)) := by
      rw [hηdef, scaled_rpow _ hrI.le, ← two_rpow_mul]
      ring
    rw [e1, mul_rpow_sub_one hrI.le hq0.ne']
    apply mul_le_mul_of_nonneg_right _ hrIq.le
    apply two_rpow_le
    have hc : c4 p ≤ (q - 1) * (a0 p - 1 / q) := by
      unfold c4
      have h1 : (p - 1) * (a0 p - 1 / p) ≤ (q - 1) * (a0 p - 1 / p) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpq]) (sub_nonneg.mpr ha0d.le)
      have h2 : (q - 1) * (a0 p - 1 / p) ≤ (q - 1) * (a0 p - 1 / q) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqd]) (sub_nonneg.mpr hqq)
      exact h1.trans h2
    have e2 : -(a0 p * u0) * (q - 1) + (q - 1) / q * u0 = -((q - 1) * (a0 p - 1 / q) * u0) := by
      ring
    rw [e2]
    have := mul_le_mul_of_nonneg_right hc hu0
    linarith only [this]
  have hApart : ∑ J ∈ 𝒥, a J ^ q ≤ C5 * (2 * C4 + 1) * (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q := by
    rw [← sum_fiberwise_of_maps_to hmaps𝒥]
    have h1 := sum_le_sum hA5
    rw [← mul_sum] at h1
    have h2 := sum_le_sum hA5'
    rw [← mul_sum] at h2
    have h3 : η ^ (q - 1) * ∑ j ∈ range N, sN j ≤
        (1 + 2 * C4) * (η ^ (q - 1) * ((2:ℝ) ^ ((q - 1) / q * u0) * rI)) := by
      have := mul_le_mul_of_nonneg_left hHold (rpow_nonneg hη.le (q - 1))
      linarith only [this]
    have h4 : (1 + 2 * C4) * (η ^ (q - 1) * ((2:ℝ) ^ ((q - 1) / q * u0) * rI)) ≤
        (1 + 2 * C4) * ((2:ℝ) ^ (-(c4 p * u0)) * rI ^ q) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hC5
    linarith only [h1, h5]
  calc ∑ J ∈ 𝒥, r J ^ q ≤ ∑ J ∈ 𝒥, 2 ^ q * (a J ^ q + min (b' J) θ ^ q) := sum_le_sum hcell
    _ = 2 ^ q * (∑ J ∈ 𝒥, a J ^ q + ∑ J ∈ 𝒥, min (b' J) θ ^ q) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 ^ q * (C5 * (2 * C4 + 1) * (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q +
          (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q) := by
        gcongr
    _ = 2 ^ q * ((C5 * (2 * C4 + 1) + 1) * ((2:ℝ) ^ (-(c4 p * u0)) * rI ^ q)) := by
        ring
    _ ≤ 2 ^ (p + 1) * ((C5 * (2 * C4 + 1) + 1) * ((2:ℝ) ^ (-(c4 p * u0)) * rI ^ q)) := by
        apply mul_le_mul_of_nonneg_right (two_rpow_le hq1)
        apply mul_nonneg
        · positivity
        · exact mul_nonneg (two_rpow_pos _).le hrIq.le
    _ = _ := by ring

private theorem retained_mass_bound
    {p α u0 : ℝ}
    {C10 C3 : ℝ}
    (hC10 : 1 ≤ C10) (hC3 : 0 ≤ C3)
    {n : ℕ}
    (pr : Fin n → ℝ)
    {rI : ℝ} (hrI : 0 < rI)
    (hxia : a0 p + 2 * xi p = 1)
    (L : ℝ)
    (hLdef : L = 2 ^ (-u0))
    (η : ℝ)
    (hηdef : η = 2 ^ (-(a0 p * u0)) * rI)
    (hL : 0 < L)
    (hη : 0 < η)
    (hL4 : L ≤ 2 ^ (-(xi p * u0)))
    (mG : Fin n → ℝ)
    (R : Finset (Fin n))
    (m : Fin n → ℝ)
    (hmdef : m = fun J ↦ if J ∈ R then mG J else 0)
    (hm0 : ∀ (J : Fin n), 0 ≤ m J)
    (hmpr : ∀ (J : Fin n), m J ≤ pr J)
    (hStot : 3 * α / 4 - C10 * L ≤ ∑ J, m J)
    (g : Fin n → ℕ)
    (M : ℕ)
    (hmassle : ∀ (k : ℕ), ∑ J with g J = k, m J ≤ 3 * L)
    (N : ℕ)
    (wN : ℕ → ℝ)
    (hwN0 : ∀ (j : ℕ), 0 ≤ wN j)
    (hS3 : ∑ j ∈ range N, wN j ≤ 4 * C3 * 2 ^ (xi p * u0) * rI)
    (mid : Finset (Fin n))
    (hmid : ∑ J, m J - 7 * L ≤ ∑ J ∈ mid, m J)
    (hmiddef : mid = univ.filter (fun J ↦ 1 ≤ g J ∧ g J + 2 ≤ M))
    (𝒥 : Finset (Fin n))
    (h𝒥def : 𝒥 = univ.filter (fun J ↦ J ∈ R ∧ 1 ≤ g J ∧ g J + 2 ≤ M ∧ wN (g J - 1) ≤ η))
    (hmapsmid : ∀ J ∈ mid, g J - 1 ∈ range N) :
    3 * α / 4 - (C10 + 7 + 12 * C3) * (2:ℝ) ^ (-(xi p * u0)) ≤ ∑ J ∈ 𝒥, pr J := by
  classical
  have hdisc : ∑ J ∈ mid, m J * (wN (g J - 1) / η) ≤ 3 * L / η * ∑ j ∈ range N, wN j := by
    rw [← sum_fiberwise_of_maps_to hmapsmid, mul_sum]
    apply sum_le_sum
    intro j hj
    have hsub : mid.filter (fun J => g J - 1 = j) ⊆ univ.filter (fun J => g J = j + 1) := by
      intro J hJ
      simp only [hmiddef, mem_filter, mem_univ, true_and] at hJ ⊢
      omega
    calc ∑ J ∈ mid.filter (fun J => g J - 1 = j), m J * (wN (g J - 1) / η)
        = ∑ J ∈ mid.filter (fun J => g J - 1 = j), m J * (wN j / η) := by
          refine sum_congr rfl fun J hJ => ?_
          rw [(mem_filter.1 hJ).2]
      _ = (∑ J ∈ mid.filter (fun J => g J - 1 = j), m J) * (wN j / η) := by rw [sum_mul]
      _ ≤ (∑ J ∈ univ.filter (fun J => g J = j + 1), m J) * (wN j / η) :=
          mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ => hm0 J))
            (div_nonneg (hwN0 j) hη.le)
      _ ≤ (3 * L) * (wN j / η) :=
          mul_le_mul_of_nonneg_right (hmassle (j + 1)) (div_nonneg (hwN0 j) hη.le)
      _ = 3 * L / η * wN j := by ring
  have hpt : ∀ J ∈ mid, m J ≤ (if J ∈ 𝒥 then pr J else 0) + m J * (wN (g J - 1) / η) := by
    intro J hJ
    simp only [hmiddef, mem_filter, mem_univ, true_and] at hJ
    have hA : 0 ≤ m J * (wN (g J - 1) / η) := mul_nonneg (hm0 J) (div_nonneg (hwN0 _) hη.le)
    by_cases hR : J ∈ R
    · by_cases hw : wN (g J - 1) ≤ η
      · have h𝒥 : J ∈ 𝒥 := by
          simp only [h𝒥def, mem_filter, mem_univ, true_and]
          exact ⟨hR, hJ.1, hJ.2, hw⟩
        rw [ite_eq_left h𝒥]
        exact (hmpr J).trans (le_add_of_nonneg_right hA)
      · push Not at hw
        have h1 : 1 ≤ wN (g J - 1) / η := by rw [le_div_iff₀ hη, one_mul]; exact hw.le
        have h2 : m J ≤ m J * (wN (g J - 1) / η) := le_mul_of_one_le_right (hm0 J) h1
        have h3 : 0 ≤ (if J ∈ 𝒥 then pr J else 0) := by
          split_ifs
          · exact (hm0 J).trans (hmpr J)
          · exact le_rfl
        exact h2.trans (le_add_of_nonneg_left h3)
    · have h0 : m J = 0 := by simp only [hmdef, ite_eq_right hR]
      have h3 : 0 ≤ (if J ∈ 𝒥 then pr J else 0) := by
        split_ifs
        · exact (hm0 J).trans (hmpr J)
        · exact le_rfl
      rw [h0, zero_mul, add_zero]
      exact h3
  have hmass𝒥 : ∑ J ∈ mid, m J ≤ ∑ J ∈ 𝒥, pr J + 3 * L / η * ∑ j ∈ range N, wN j := by
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib] at h1
    have h2 : ∑ J ∈ mid, (if J ∈ 𝒥 then pr J else 0) ≤ ∑ J ∈ 𝒥, pr J := by
      rw [sum_ite_mem]
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro J _ _
      exact (hm0 J).trans (hmpr J)
    linarith only [h1, h2, hdisc]
  have hdisc' : 3 * L / η * (4 * C3 * (2:ℝ) ^ (xi p * u0) * rI) ≤
      12 * C3 * (2:ℝ) ^ (-(xi p * u0)) := by
    have e1 : 3 * L / η * (4 * C3 * (2:ℝ) ^ (xi p * u0) * rI) =
        12 * C3 * (L * (2:ℝ) ^ (xi p * u0) / (2:ℝ) ^ (-(a0 p * u0))) := by
      rw [hηdef]
      field_simp [hrI.ne']
      ring
    rw [e1]
    gcongr
    rw [div_le_iff₀ (two_rpow_pos _), hLdef, two_rpow_mul, two_rpow_mul]
    apply two_rpow_le
    have : a0 p * u0 + 2 * (xi p * u0) = u0 := by linear_combination u0 * hxia
    linarith only [this]
  have hpart1 : 3 * α / 4 - (C10 + 7 + 12 * C3) * (2:ℝ) ^ (-(xi p * u0)) ≤ ∑ J ∈ 𝒥, pr J := by
    have h1 : 3 * L / η * ∑ j ∈ range N, wN j ≤
        3 * L / η * (4 * C3 * (2:ℝ) ^ (xi p * u0) * rI) :=
      mul_le_mul_of_nonneg_left hS3 (div_nonneg (mul_nonneg (by norm_num) hL.le) hη.le)
    have h2 : C10 * L ≤ C10 * (2:ℝ) ^ (-(xi p * u0)) :=
        mul_le_mul_of_nonneg_left hL4 (zero_le_one.trans hC10)
    have h3 : 7 * L ≤ 7 * (2:ℝ) ^ (-(xi p * u0)) := by linarith only [hL4]
    linarith only [hStot, hmid, hmass𝒥, h1, h2, h3, hdisc']
  exact hpart1

private theorem representative_sum_bounds
    {p q u0 : ℝ}
    {C4 C3 : ℝ} (hC3 : 0 ≤ C3)
    {n : ℕ}
    {rI : ℝ} (hrI : 0 < rI)
    {Φ : Type}
    (cell : Φ → Fin n)
    (z : Φ → ℝ)
    (G : Finset Φ)
    (act dst : Φ → Φ → ℝ)
    (hact : ∀ (f f' : Φ), 0 ≤ act f f')
    (hdst : ∀ (f f' : Φ), 0 ≤ dst f f')
    (h4 : ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) → ∑ i : Fin k, act
        (f i.castSucc) (f i.succ) ^ q ≤ C4 * rI ^ q)
    (h3 : ∀ (k : ℕ) (f : Fin (k + 1) → Φ),
    StrictMono (cell ∘ f) →
    (∀ (i : Fin (k + 1)), f i ∈ G) →
    (Function.Injective fun i ↦ dyadicRange (z (f i))) →
    ∑ i : Fin k, dst (f i.castSucc) (f i.succ) ≤ C3 * ((k : ℝ) + 1) ^ xi p * rI)
    (hxi0 : 0 < xi p)
    (hxi1 : xi p ≤ 1 / 4)
    (M : ℕ)
    (hM2 : (M : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ u0)
    (repN : ℕ → Φ)
    (hrepG : ∀ (i : ℕ), repN i ∈ G)
    (hrepB : ∀ (i j : ℕ), i < M → j < M → dyadicRange (z (repN i)) = dyadicRange (z (repN j)) →
        i = j)
    (hlt : ∀ (i j : ℕ), i < j → j < M → cell (repN i) < cell (repN j))
    (N : ℕ)
    (hNdef : N = M - 2)
    (sN : ℕ → ℝ)
    (hsNdef : sN = fun j ↦ act (repN j) (repN (j + 2)))
    (wN : ℕ → ℝ)
    (hwNdef : wN = fun j ↦ dst (repN j) (repN (j + 2))) :
    (∑ j ∈ range N, sN j ^ q ≤ 2 * C4 * rI ^ q) ∧
      (∑ j ∈ range N, wN j ≤ 4 * C3 * (2 : ℝ) ^ (xi p * u0) * rI) := by
  classical
  have hseq : ∀ e kk : ℕ, (kk = 0 ∨ 2 * kk + e < M) →
      StrictMono (cell ∘ fun i : Fin (kk + 1) => repN (2 * (i : ℕ) + e)) ∧
      (∀ i : Fin (kk + 1), repN (2 * (i : ℕ) + e) ∈ G) ∧
      Function.Injective (fun i : Fin (kk + 1) => dyadicRange (z (repN (2 * (i : ℕ) + e)))) := by
    intro e kk hk
    refine ⟨?_, fun i => hrepG _, ?_⟩
    · intro i i' hii'
      have h1 : (i : ℕ) < i' := hii'
      have h2 := i'.isLt
      have h3 : 2 * (i' : ℕ) + e < M := by omega
      exact hlt _ _ (by omega) h3
    · intro i i' h
      have h1 := i.isLt
      have h2 := i'.isLt
      rcases hk with hk | hk
      · exact Fin.ext (by omega)
      · have := hrepB _ _ (by omega) (by omega) h
        exact Fin.ext (by omega)
  have hconv : ∀ (e kk : ℕ) (F : Φ → Φ → ℝ),
      ∑ i : Fin kk, F ((fun i : Fin (kk + 1) => repN (2 * (i : ℕ) + e)) i.castSucc)
          ((fun i : Fin (kk + 1) => repN (2 * (i : ℕ) + e)) i.succ) =
        ∑ i ∈ range kk, F (repN (2 * i + e)) (repN (2 * i + e + 2)) := by
    intro e kk F
    rw [← Fin.sum_univ_eq_sum_range (fun i => F (repN (2 * i + e)) (repN (2 * i + e + 2))) kk]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [show 2 * ((i : ℕ) + 1) + e = 2 * (i : ℕ) + e + 2 by ring]
  have hsN0 : ∀ j, 0 ≤ sN j := fun j => hsNdef.symm ▸ hact (repN j) (repN (j + 2))
  have hwN0 : ∀ j, 0 ≤ wN j := fun j => hwNdef.symm ▸ hdst (repN j) (repN (j + 2))
  have hke : (N + 1) / 2 = 0 ∨ 2 * ((N + 1) / 2) + 0 < M := by omega
  have hko : N / 2 = 0 ∨ 2 * (N / 2) + 1 < M := by omega
  have hS4 : ∑ j ∈ range N, sN j ^ q ≤ 2 * C4 * rI ^ q := by
    rw [sum_range_even_odd (fun j => sN j ^ q) N]
    obtain ⟨he1, -, -⟩ := hseq 0 _ hke
    obtain ⟨ho1, -, -⟩ := hseq 1 _ hko
    have he := h4 _ _ he1
    have ho := h4 _ _ ho1
    rw [hconv 0 _ (fun f f' => act f f' ^ q)] at he
    rw [hconv 1 _ (fun f f' => act f f' ^ q)] at ho
    simp only [add_zero] at he
    simp only [hsNdef]
    linarith only [he, ho]
  have hxiM : ∀ kk : ℕ, kk ≤ M → ((kk : ℝ) + 1) ^ (xi p) ≤ 2 * (2:ℝ) ^ (xi p * u0) := by
    intro kk hkk
    have h1 : (kk : ℝ) + 1 ≤ 2 * (2:ℝ) ^ u0 := by
      have : (kk : ℝ) ≤ M := by exact_mod_cast hkk
      linarith only [this, hM2]
    calc ((kk : ℝ) + 1) ^ (xi p) ≤ (2 * (2:ℝ) ^ u0) ^ (xi p) :=
          rpow_le_rpow (by positivity) h1 hxi0.le
      _ = (2:ℝ) ^ (xi p) * (2:ℝ) ^ (xi p * u0) := by
          rw [mul_rpow (by norm_num) (two_rpow_pos _).le, two_rpow_rpow, mul_comm u0]
      _ ≤ 2 * (2:ℝ) ^ (xi p * u0) := by
          gcongr
          calc (2:ℝ) ^ (xi p) ≤ (2:ℝ) ^ (1:ℝ) := two_rpow_le (by linarith only [hxi1])
            _ = 2 := rpow_one 2
  have hS3 : ∑ j ∈ range N, wN j ≤ 4 * C3 * (2:ℝ) ^ (xi p * u0) * rI := by
    rw [sum_range_even_odd wN N]
    obtain ⟨he1, he2, he3⟩ := hseq 0 _ hke
    obtain ⟨ho1, ho2, ho3⟩ := hseq 1 _ hko
    have he := h3 _ _ he1 he2 he3
    have ho := h3 _ _ ho1 ho2 ho3
    rw [hconv 0 _ dst] at he
    rw [hconv 1 _ dst] at ho
    simp only [add_zero] at he
    have hxe := hxiM ((N + 1) / 2) (by omega)
    have hxo := hxiM (N / 2) (by omega)
    have hce : C3 * (((N + 1) / 2 : ℕ) + 1 : ℝ) ^ (xi p) * rI ≤
        C3 * (2 * (2:ℝ) ^ (xi p * u0)) * rI := by gcongr
    have hco : C3 * ((N / 2 : ℕ) + 1 : ℝ) ^ (xi p) * rI ≤
        C3 * (2 * (2:ℝ) ^ (xi p * u0)) * rI := by gcongr
    simp only [hwNdef]
    linarith only [he, ho, hce, hco]
  exact ⟨hS4, hS3⟩

private theorem hall_of_flag_mass
    {p : ℝ}
    {C3 : ℝ}
    {n : ℕ}
    {rI : ℝ}
    {Φ : Type}
    (ν : Φ → ℝ)
    (cell : Φ → Fin n)
    (z : Φ → ℝ)
    (G : Finset Φ)
    (dst : Φ → Φ → ℝ)
    (hν : ∀ (f : Φ), 0 ≤ ν f)
    (_ : ∀ (k : ℕ) (f : Fin (k + 1) → Φ),
    StrictMono (cell ∘ f) →
    (∀ (i : Fin (k + 1)), f i ∈ G) →
    (Function.Injective fun i ↦ dyadicRange (z (f i))) →
    ∑ i : Fin k, dst (f i.castSucc) (f i.succ) ≤ C3 * ((k : ℝ) + 1) ^ xi p * rI)
    (L : ℝ)
    (hdyadicRange : ∀ (D : Bool × ℤ), ∑ f ∈ G with dyadicRange (z f) = D, ν f ≤ L)
    (hL : 0 < L)
    (R : Finset (Fin n))
    (g : Fin n → ℕ)
    (M : ℕ)
    (Fk : Fin M → Finset Φ)
    (hFkdef : Fk = fun k : Fin M ↦ G.filter (fun f ↦ g (cell f) = (k : ℕ) ∧ cell f ∈ R))
    (tk : Fin M → Finset (Bool × ℤ))
    (htkdef : tk = fun k ↦ (Fk k).image (fun f ↦ dyadicRange (z f)))
    (hFk : ∀ (k : Fin M), L ≤ ∑ f ∈ Fk k, ν f) :
    ∀ (s : Finset (Fin M)), #s ≤ #(s.biUnion tk) := by
  classical
  intro s
  have hdisj : (s : Set (Fin M)).PairwiseDisjoint Fk := by
    intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [hFkdef, mem_filter] at hf hf'
    exact hkk' (Fin.ext (hf.2.1.symm.trans hf'.2.1))
  have h1 : (s.card : ℝ) * L ≤ ∑ f ∈ s.biUnion Fk, ν f := by
    rw [sum_biUnion hdisj]
    calc (s.card : ℝ) * L = ∑ k ∈ s, L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ s, ∑ f ∈ Fk k, ν f := sum_le_sum fun k _ => hFk k
  have himg : s.biUnion tk = (s.biUnion Fk).image (fun f => dyadicRange (z f)) := by
    rw [htkdef, biUnion_image]
  have hUG : s.biUnion Fk ⊆ G := by
    intro f hf
    rw [mem_biUnion] at hf
    obtain ⟨k, -, hf⟩ := hf
    rw [hFkdef] at hf
    exact (mem_filter.1 hf).1
  have h2 : ∑ f ∈ s.biUnion Fk, ν f ≤ ((s.biUnion tk).card : ℝ) * L := by
    rw [himg]
    calc ∑ f ∈ s.biUnion Fk, ν f
        = ∑ D ∈ (s.biUnion Fk).image (fun f => dyadicRange (z f)),
            ∑ f ∈ (s.biUnion Fk).filter (fun f => dyadicRange (z f) = D), ν f :=
          (sum_fiberwise_of_maps_to (fun f hf => mem_image_of_mem _ hf) ν).symm
      _ ≤ ∑ D ∈ (s.biUnion Fk).image (fun f => dyadicRange (z f)), L := by
          apply sum_le_sum
          intro D _
          calc ∑ f ∈ (s.biUnion Fk).filter (fun f => dyadicRange (z f) = D), ν f
              ≤ ∑ f ∈ G.filter (fun f => dyadicRange (z f) = D), ν f :=
                sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hUG)
                  (fun f _ _ => hν f)
            _ ≤ L := hdyadicRange D
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h3 : (s.card : ℝ) ≤ (s.biUnion tk).card := le_of_mul_le_mul_right (h1.trans h2) hL
  exact_mod_cast h3

theorem core {p q α u0 : ℝ} (hp : 1 < p) (hpq : p < q) (hq1 : q ≤ p + 1) (hα : 0 < α)
    (hu0 : 0 ≤ u0) {C10 C4 C5 C3 : ℝ} (hC10 : 1 ≤ C10) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5)
    (hC3 : 0 ≤ C3)
    {n : ℕ} (pr r a b' : Fin n → ℝ) (rI : ℝ) {Φ : Type} [Fintype Φ]
    (ν : Φ → ℝ) (cell : Φ → Fin n) (z : Φ → ℝ) (G : Finset Φ) (act dst : Φ → Φ → ℝ)
    (hpr1 : ∑ J, pr J = 1)
    (hprν : ∀ J, pr J = ∑ f ∈ univ.filter (fun f => cell f = J), ν f)
    (hν : ∀ f, 0 ≤ ν f) (hrI : 0 < rI)
    (ha0 : ∀ J, 0 ≤ a J) (hb0 : ∀ J, 0 ≤ b' J) (har : ∀ J, a J ≤ r J)
    (hrab : ∀ J, r J ≤ a J + b' J) (hbsum : ∑ J, b' J ≤ rI)
    (hact : ∀ f f', 0 ≤ act f f') (hdst : ∀ f f', 0 ≤ dst f f')
    (h10 : ∑ J, r J ^ q ≤ C10 * rI ^ q)
    (hG : α ≤ ∑ f ∈ G, ν f)
    (hdyadicRange : ∀ D : Bool × ℤ, ∑ f ∈ G.filter (fun f => dyadicRange (z f) = D), ν f ≤
        (2:ℝ) ^ (-u0))
    (h14 : ∑ J ∈ univ.filter (fun J => (2:ℝ) ^ (-((2 * p + 3) * u0)) < pr J), pr J ≤ α / 4)
    (h4 : ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) →
      ∑ i : Fin k, act (f i.castSucc) (f i.succ) ^ q ≤ C4 * rI ^ q)
    (h5 : ∀ (f f' : Φ) (S : Finset (Fin n)) (u : ℝ), 0 ≤ u →
      (∀ J ∈ S, cell f < J ∧ J < cell f' ∧ a J ≤ u) →
      ∑ J ∈ S, a J ^ q ≤ C5 * act f f' * max (dst f f') u ^ (q - 1))
    (h3 : ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) → (∀ i, f i ∈ G) →
      Function.Injective (fun i => dyadicRange (z (f i))) →
      ∑ i : Fin k, dst (f i.castSucc) (f i.succ) ≤ C3 * ((k : ℝ) + 1) ^ (xi p) * rI) :
    ∃ 𝒥 : Finset (Fin n),
      3 * α / 4 - (C10 + 7 + 12 * C3) * (2:ℝ) ^ (-(xi p * u0)) ≤ ∑ J ∈ 𝒥, pr J ∧
      ∑ J ∈ 𝒥, r J ^ q ≤
        2 ^ (p + 1) * (C5 * (2 * C4 + 1) + 1) * (2:ℝ) ^ (-(c4 p * u0)) * rI ^ q := by
  classical
  have hq0 : 0 < q := by linarith only [hp, hpq]
  have hqq : 1 ≤ q := (hp.trans hpq).le
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hd1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hd0 : 0 < 1 / p := by positivity
  have hqd : 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp0 hpq.le
  have ha0d : 1 / p < a0 p := by unfold a0; linarith only [hd1]
  have ha01 : a0 p < 1 := by unfold a0; linarith only [hd1]
  have hxi0 : 0 < xi p := by unfold xi; linarith only [ha01]
  have hxi1 : xi p ≤ 1 / 4 := by unfold xi a0; linarith only [hd0]
  have hxia : a0 p + 2 * xi p = 1 := by unfold xi; ring
  have hc40 : 0 ≤ c4 p := by
      unfold c4; exact mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr ha0d.le)
  have hqne : q ≠ 0 := hq0.ne'
  have hrIq : 0 < rI ^ q := rpow_pos_of_pos hrI q
  set L : ℝ := (2:ℝ) ^ (-u0) with hLdef
  set ε : ℝ := (2:ℝ) ^ (-((2 * p + 3) * u0)) with hεdef
  set θ : ℝ := (2:ℝ) ^ (-(2 * u0)) * rI with hθdef
  set η : ℝ := (2:ℝ) ^ (-(a0 p * u0)) * rI with hηdef
  have hL : 0 < L := two_rpow_pos _
  have hε0 : 0 ≤ ε := (two_rpow_pos _).le
  have hεL : ε ≤ L := two_rpow_le (by
    linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ 2 * p + 3 by linarith only [hp]) hu0])
  have hθ : 0 < θ := mul_pos (two_rpow_pos _) hrI
  have hη : 0 < η := mul_pos (two_rpow_pos _) hrI
  have hL4 : L ≤ (2:ℝ) ^ (-(xi p * u0)) :=
    two_rpow_le (by linarith only [mul_le_mul_of_nonneg_right hxi1 hu0, hu0])
  have hθη : θ ≤ η := mul_le_mul_of_nonneg_right
    (two_rpow_le (by linarith only [mul_le_mul_of_nonneg_right ha01.le hu0, hu0])) hrI.le
  have hLinv : L * (2:ℝ) ^ u0 = 1 := by
    rw [hLdef, two_rpow_mul, neg_add_cancel, rpow_zero]
  have h2u0 : 1 ≤ (2:ℝ) ^ u0 := one_le_rpow (by norm_num) hu0
  have hr0 : ∀ J, 0 ≤ r J := fun J => (ha0 J).trans (har J)
  have hsumν : ∑ f, ν f = 1 := by
    rw [← hpr1, ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := cell)
      (fun f _ => mem_univ _)]
    exact sum_congr rfl fun J _ => (hprν J).symm
  have hGle : ∑ f ∈ G, ν f ≤ 1 := by
    rw [← hsumν]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => hν f)
  set mG : Fin n → ℝ := fun J => ∑ f ∈ G.filter (fun f => cell f = J), ν f with hmGdef
  have hmG0 : ∀ J, 0 ≤ mG J := fun J => sum_nonneg fun f _ => hν f
  have hmGpr : ∀ J, mG J ≤ pr J := by
    intro J
    rw [hprν J]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun f _ _ => hν f)
  have hsummG : ∑ J, mG J = ∑ f ∈ G, ν f := by
    have := sum_flags ν cell G (fun _ => True)
    simpa using this
  set R : Finset (Fin n) := univ.filter (fun J => pr J ≤ ε ∧ r J ≤ θ) with hRdef
  set m : Fin n → ℝ := fun J => if J ∈ R then mG J else 0 with hmdef
  have hm0 : ∀ J, 0 ≤ m J := fun J => by
    simp only [hmdef]; split_ifs
    · exact hmG0 J
    · exact le_rfl
  have hmpr : ∀ J, m J ≤ pr J := fun J => by
    simp only [hmdef]; split_ifs
    · exact hmGpr J
    · rw [hprν J]; exact sum_nonneg fun f _ => hν f
  have hmε : ∀ J, m J ≤ ε := fun J => by
    simp only [hmdef]; split_ifs with h
    · exact (hmGpr J).trans (mem_filter.1 h).2.1
    · exact hε0
  have hsumm1 : ∑ J, m J ≤ 1 :=
    (sum_le_sum fun J _ => (show m J ≤ mG J by
      simp only [hmdef]; split_ifs
      · exact le_rfl
      · exact hmG0 J)).trans (hsummG.le.trans hGle)
  have hloss := removal pr r (rI := rI) (C10 := C10) (θ := θ) hr0 hq0 hθ hε0 h10 h14
  have hloss' : ε * (C10 * rI ^ q / θ ^ q) ≤ C10 * L := by
    have hθq : θ ^ q = (2:ℝ) ^ (-(2 * u0) * q) * rI ^ q := scaled_rpow _ hrI.le q
    rw [hθq, mul_div_mul_right _ _ hrIq.ne', mul_div_assoc', mul_comm ε, mul_div_assoc,
      hεdef, div_eq_mul_inv, ← rpow_neg (by norm_num), two_rpow_mul]
    exact mul_le_mul_of_nonneg_left
      (two_rpow_le (by linarith only [mul_le_mul_of_nonneg_right hq1 hu0]))
      (zero_le_one.trans hC10)
  have hStot : 3 * α / 4 - C10 * L ≤ ∑ J, m J := by
    have hsplit : ∀ J, mG J = m J + (if ¬ (pr J ≤ ε ∧ r J ≤ θ) then mG J else 0) := by
      intro J
      by_cases h : pr J ≤ ε ∧ r J ≤ θ <;> simp [hmdef, hRdef, h]
    have h1 : ∑ J, mG J = ∑ J, m J +
        ∑ J ∈ univ.filter (fun J => ¬ (pr J ≤ ε ∧ r J ≤ θ)), mG J := by
      rw [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun J _ => hsplit J
    have h2 : ∑ J ∈ univ.filter (fun J => ¬ (pr J ≤ ε ∧ r J ≤ θ)), mG J ≤
        ∑ J ∈ univ.filter (fun J => ¬ (pr J ≤ ε ∧ r J ≤ θ)), pr J :=
      sum_le_sum fun J _ => hmGpr J
    linarith only [hG, hsummG, h1, h2, hloss, hloss']
  obtain ⟨g, hgdef⟩ : ∃ g : Fin n → ℕ, g = gidx m L := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = gnum m L := ⟨_, rfl⟩
  have hMle : 2 * L * M ≤ ∑ J, m J := by rw [hMdef]; exact gnum_le m hm0 hL
  have hglt : ∀ J J', g J < g J' → J < J' := by
    rw [hgdef]; exact fun J J' => gidx_lt_of_lt m hm0 hL
  have hmassle : ∀ k : ℕ, ∑ J ∈ univ.filter (fun J => g J = k), m J ≤ 3 * L := by
    rw [hgdef]; exact mass_le m hm0 hε0 hmε hεL hL
  have hmassge : ∀ k : ℕ, k < M → L ≤ ∑ J ∈ univ.filter (fun J => g J = k), m J := by
    intro k hk
    rw [hgdef]
    rw [hMdef] at hk
    exact mass_ge m hm0 hε0 hmε hεL hL hk
  have hmid : (∑ J, m J) - 7 * L ≤
      ∑ J ∈ univ.filter (fun J => 1 ≤ g J ∧ g J + 2 ≤ M), m J := by
    rw [hgdef, hMdef]
    exact middle_ge m hm0 hε0 hmε hεL hL
  clear hMdef hgdef
  have hMhalf : (M : ℝ) ≤ (2:ℝ) ^ u0 / 2 := by
    have h1 : (M : ℝ) * (2 * L) ≤ 1 := by linarith only [hMle, hsumm1]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right h1 (two_rpow_pos u0).le
    rw [one_mul, mul_assoc, mul_assoc 2, hLinv, mul_one] at h
    exact h
  have hM2 : (M : ℝ) + 1 ≤ 2 * (2:ℝ) ^ u0 := by linarith only [hMhalf, h2u0]
  have hmflags : ∀ k : ℕ, ∑ J ∈ univ.filter (fun J => g J = k), m J =
      ∑ f ∈ G.filter (fun f => g (cell f) = k ∧ cell f ∈ R), ν f := fun k =>
    sum_flags_R ν cell G R (fun J => g J = k)
  set Fk : Fin M → Finset Φ := fun k => G.filter (fun f => g (cell f) = (k : ℕ) ∧ cell f ∈ R)
    with hFkdef
  set tk : Fin M → Finset (Bool × ℤ) := fun k => (Fk k).image (fun f => dyadicRange
      (z f)) with htkdef
  have hFk : ∀ k : Fin M, L ≤ ∑ f ∈ Fk k, ν f := by
    intro k
    have := hmassge k k.isLt
    rw [hmflags] at this
    exact this
  have hHall : ∀ s : Finset (Fin M), s.card ≤ (s.biUnion tk).card := by
    exact hall_of_flag_mass ν cell z G dst hν h3 L hdyadicRange hL R g M Fk hFkdef tk htkdef hFk
  obtain ⟨β, hβinj, hβmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tk).1 hHall
  have hrep : ∀ k : Fin M, ∃ f ∈ Fk k, dyadicRange (z f) = β k := fun k => mem_image.1 (hβmem k)
  choose rep hrepF hrepβ using hrep
  obtain ⟨f0, hf0⟩ : G.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hG
    exact hα.not_ge hG
  set repN : ℕ → Φ := fun i => if h : i < M then rep ⟨i, h⟩ else f0 with hrepNdef
  have hrepG : ∀ i, repN i ∈ G := by
    intro i
    simp only [hrepNdef]
    split_ifs with h
    · exact (mem_filter.1 (hrepF ⟨i, h⟩)).1
    · exact hf0
  have hrepC : ∀ i, i < M → g (cell (repN i)) = i ∧ cell (repN i) ∈ R := by
    intro i h
    simp only [hrepNdef, dite_eq_left h]
    exact (mem_filter.1 (hrepF ⟨i, h⟩)).2
  have hrepB : ∀ i j, i < M → j < M → dyadicRange (z (repN i)) = dyadicRange (z (repN j)) → i =
      j := by
    intro i j hi hj h
    simp only [hrepNdef, dite_eq_left hi, dite_eq_left hj, hrepβ] at h
    exact congrArg Fin.val (hβinj h)
  have hlt : ∀ i j, i < j → j < M → cell (repN i) < cell (repN j) := by
    intro i j hij hj
    apply hglt
    rw [(hrepC i (hij.trans hj)).1, (hrepC j hj).1]
    exact hij
  set N : ℕ := M - 2 with hNdef
  set sN : ℕ → ℝ := fun j => act (repN j) (repN (j + 2)) with hsNdef
  set wN : ℕ → ℝ := fun j => dst (repN j) (repN (j + 2)) with hwNdef
  have hsN0 : ∀ j, 0 ≤ sN j := fun j => hact _ _
  have hwN0 : ∀ j, 0 ≤ wN j := fun j => hdst _ _
  obtain ⟨hS4, hS3⟩ := representative_sum_bounds hC3 hrI cell z G act dst hact hdst h4 h3 hxi0
      hxi1 M hM2
    repN hrepG hrepB hlt N hNdef sN hsNdef wN hwNdef
  set mid : Finset (Fin n) := univ.filter (fun J => 1 ≤ g J ∧ g J + 2 ≤ M) with hmiddef
  set 𝒥 : Finset (Fin n) :=
    univ.filter (fun J => J ∈ R ∧ 1 ≤ g J ∧ g J + 2 ≤ M ∧ wN (g J - 1) ≤ η) with h𝒥def
  have hmapsmid : ∀ J ∈ mid, g J - 1 ∈ range N := by
    intro J hJ
    simp only [hmiddef, mem_filter, mem_univ, true_and] at hJ
    rw [mem_range]
    omega
  have hmaps𝒥 : ∀ J ∈ 𝒥, g J - 1 ∈ range N := by
    intro J hJ
    simp only [h𝒥def, mem_filter, mem_univ, true_and] at hJ
    rw [mem_range]
    omega
  have hpart1 : 3 * α / 4 - (C10 + 7 + 12 * C3) * (2:ℝ) ^ (-(xi p * u0)) ≤ ∑ J ∈ 𝒥, pr J := by
    exact retained_mass_bound hC10 hC3 pr hrI hxia L hLdef η hηdef hL hη hL4 mG R
        m hmdef
      hm0 hmpr hStot g M hmassle N wN hwN0 hS3 mid hmid hmiddef 𝒥 h𝒥def hmapsmid
  refine ⟨𝒥, hpart1, ?_⟩
  have hθR : ∀ J ∈ R, r J ≤ θ := fun J hJ => (mem_filter.1 hJ).2.2
  exact retained_power_bound hp hpq hq1 hu0 hC4 hC5 r a b' cell act dst hrI ha0 hb0 har hrab
    hbsum h5 hq0 hqq hd0 hqd ha0d ha01 hqne hrIq θ hθdef η hηdef hθ hη hθη hr0 R hθR g M
    hglt hMhalf repN hrepC N hNdef sN hsNdef wN hwNdef hsN0 hS4 𝒥 h𝒥def hmaps𝒥

end Lemma62
end Halving
