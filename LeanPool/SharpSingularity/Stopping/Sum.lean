/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Summing the first-moment bound for dense sets

For a vertex set `U` of size `u` that carries at least `k = stopK d u` internal pairs, the
first-moment bound in the pairing model is

  `stopTerm n d u = C(n, u) · (du)^{2k} / k! · (2 / (nd))^k`.

Using `C(n,u) ≤ (en/u)^u` and `y^k / k! ≤ (ey/k)^k` we get
`stopTerm n d u ≤ (2de²)^u (2deu/n)^m` with `m = stopM d u ≥ max (d-1) (u/(d+2))`. For
`u ≤ (d+2)δn/2` with `δ` small, `2deu/n ≤ θ := ε^(d+2)` where `ε = 1/(4de²)`, hence

  `stopTerm n d u ≤ K · (B/n)^(d-1) · u^(d-1) · 2^(-u)`,

and summing gives `O(n^{-(d-1)})`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

/-- Excess of internal pairs over the vertex count forced by a small stopping set. -/
def stopM (d u : ℕ) : ℕ := max (d - 1) ((d - 2) * u / (d + 2))

/-- Number of internal pairs forced on a dense set of size `u`. -/
def stopK (d u : ℕ) : ℕ := u + stopM d u

/-- First-moment bound for dense sets of size `u`. -/
noncomputable def stopTerm (n d u : ℕ) : ℝ :=
  (n.choose u : ℝ) * (((d * u : ℕ) : ℝ) ^ (2 * stopK d u) / (stopK d u).factorial) *
    (2 / ((n : ℝ) * d)) ^ stopK d u

theorem pow_div_factorial_le_exp_mul {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k) :
    y ^ k / k.factorial ≤ (Real.exp 1 * y / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  rw [← Real.exp_one_pow] at h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc y ^ k / k.factorial = (y / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ (y / k) ^ k * Real.exp 1 ^ k := by gcongr
    _ = (Real.exp 1 * y / k) ^ k := by rw [← mul_pow]; congr 1; ring

theorem stopM_ge_div {d : ℕ} (hd : 3 ≤ d) (u : ℕ) : u / (d + 2) ≤ stopM d u :=
  le_trans (Nat.div_le_div_right (Nat.le_mul_of_pos_left u (by omega : 0 < d - 2)))
    (le_max_right _ _)

/-- Pointwise bound `stopTerm n d u ≤ (2de²)^u (2deu/n)^m`. -/
theorem stopTerm_le {n d u : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hu : 1 ≤ u) :
    stopTerm n d u ≤ (2 * d * Real.exp 1 ^ 2) ^ u *
      (2 * d * Real.exp 1 * u / n) ^ stopM d u := by
  set e := Real.exp 1 with he
  set m := stopM d u with hm
  have hk : stopK d u = u + m := rfl
  have he0 : 0 < e := Real.exp_pos 1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (n.choose u : ℝ) ≤ (e * n / u) ^ u :=
    (Nat.choose_le_pow_div (α := ℝ) u n).trans (pow_div_factorial_le_exp_mul hnr.le hu)
  have hkpos : 0 < stopK d u := by rw [hk]; omega
  have h2 : ((d * u : ℕ) : ℝ) ^ (2 * stopK d u) / (stopK d u).factorial ≤
      (e * d ^ 2 * u) ^ stopK d u := by
    rw [pow_mul]
    refine (pow_div_factorial_le_exp_mul (by positivity) hkpos).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hku : (u : ℝ) ≤ stopK d u := by exact_mod_cast (by omega : u ≤ stopK d u)
    have hk0 : (0 : ℝ) < stopK d u := by exact_mod_cast hkpos
    rw [div_le_iff₀ hk0]
    push_cast
    have : e * ((d : ℝ) * u) ^ 2 = e * d ^ 2 * u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hku (by positivity)
  have h3 : stopTerm n d u ≤
      (e * n / u) ^ u * (e * d ^ 2 * u) ^ stopK d u * (2 / ((n : ℝ) * d)) ^ stopK d u := by
    unfold stopTerm
    have h0 : (0 : ℝ) ≤ ((d * u : ℕ) : ℝ) ^ (2 * stopK d u) / (stopK d u).factorial := by
      positivity
    gcongr
  refine h3.trans (le_of_eq ?_)
  rw [hk]
  have k1 : e * n / u * (e * d ^ 2 * u) * (2 / ((n : ℝ) * d)) = 2 * d * e ^ 2 := by
    field_simp
  have k2 : e * d ^ 2 * u * (2 / ((n : ℝ) * d)) = 2 * d * e * u / n := by
    field_simp
  rw [← k1, ← k2]
  ring

/-- **Summation of the dense-set first moment.** -/
theorem sum_stopTerm_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ n : ℕ, 1 ≤ n →
      ∑ u ∈ Finset.Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2), stopTerm n d u ≤ C / (n : ℝ) ^ (d - 1) := by
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * d * Real.exp 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * d * Real.exp 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ he1
    rw [hA]; nlinarith
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * A) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hAε : A * ε = 1 / 2 := by rw [hε]; field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ε ^ (d + 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 1 / (θ ^ (d - 1) * ε ^ (d + 1)) := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  set g : ℕ → ℝ := fun u => (u : ℝ) ^ (d - 1) * (1 / 2) ^ u with hg_def
  have hg : Summable g := summable_pow_mul_geometric_of_norm_lt_one (d - 1) (by norm_num)
  have hg0 : ∀ u, 0 ≤ g u := fun u => by simp only [g]; positivity
  refine ⟨2 * θ / (B * (d + 2)), by positivity, K0 * B ^ (d - 1) * ∑' u, g u,
    fun δ hδ hδ0 n hn => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoef : 0 ≤ K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) := by positivity
  have hpt : ∀ u ∈ Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2),
      stopTerm n d u ≤ K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) * g u := by
    intro u hu
    obtain ⟨hu3, huU⟩ := mem_Icc.mp hu
    set m := stopM d u with hm
    have hur : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = B * u / n := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have htθ : t ≤ θ := by
      have h2u : 2 * u ≤ (d + 2) * ⌊δ * n⌋₊ := by
        have := Nat.div_mul_le_self ((d + 2) * ⌊δ * n⌋₊) 2
        omega
      have h2u' : (2 : ℝ) * u ≤ (d + 2) * (δ * n) := by
        have hfl : (⌊δ * n⌋₊ : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
        have : ((2 * u : ℕ) : ℝ) ≤ (((d + 2) * ⌊δ * n⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2u
        push_cast at this
        nlinarith
      rw [ht, div_le_iff₀ hnr]
      calc B * u = B * (2 * u) / 2 := by ring
        _ ≤ B * ((d + 2) * (δ * n)) / 2 := by gcongr
        _ ≤ B * ((d + 2) * (2 * θ / (B * (d + 2)) * n)) / 2 := by gcongr
        _ = θ * n := by field_simp
    have hmain : stopTerm n d u ≤ A ^ u * t ^ m := by
      have := stopTerm_le (n := n) (u := u) (by omega : 1 ≤ d) hn (by omega : 1 ≤ u)
      rw [hA, ht, hB]
      exact this
    have hm1 : d - 1 ≤ m := le_max_left _ _
    have hmu : u ≤ (d + 2) * m + (d + 1) := by
      have hj : u / (d + 2) ≤ m := stopM_ge_div hd u
      have h1 := Nat.div_add_mod u (d + 2)
      have h2 := Nat.mod_lt u (by omega : 0 < d + 2)
      have h3 : (d + 2) * (u / (d + 2)) ≤ (d + 2) * m := Nat.mul_le_mul_left _ hj
      omega
    have htm : t ^ m ≤ t ^ (d - 1) * θ ^ (m - (d - 1)) := by
      have : t ^ m = t ^ (d - 1) * t ^ (m - (d - 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hm1]
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htθ _) (by positivity)
    have hθm : θ ^ (m - (d - 1)) ≤ ε ^ u * K0 := by
      have h1 : θ ^ (m - (d - 1)) * (θ ^ (d - 1) * ε ^ (d + 1)) ≤ ε ^ u := by
        calc θ ^ (m - (d - 1)) * (θ ^ (d - 1) * ε ^ (d + 1)) = ε ^ ((d + 2) * m + (d + 1)) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm1, hθ, ← pow_mul, ← pow_add]
          _ ≤ ε ^ u := pow_le_pow_of_le_one hε0.le hε1 hmu
      have hpos : 0 < θ ^ (d - 1) * ε ^ (d + 1) := by positivity
      calc θ ^ (m - (d - 1)) = θ ^ (m - (d - 1)) * (θ ^ (d - 1) * ε ^ (d + 1)) * K0 := by
            rw [hK0]; field_simp
        _ ≤ ε ^ u * K0 := mul_le_mul_of_nonneg_right h1 hK00
    have hA0 : 0 ≤ A ^ u := by positivity
    calc stopTerm n d u ≤ A ^ u * t ^ m := hmain
      _ ≤ A ^ u * (t ^ (d - 1) * (ε ^ u * K0)) := by
          refine mul_le_mul_of_nonneg_left (htm.trans ?_) hA0
          exact mul_le_mul_of_nonneg_left hθm (by positivity)
      _ = (A * ε) ^ u * K0 * t ^ (d - 1) := by ring
      _ = K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) * g u := by
          rw [hAε, ht]
          simp only [g]
          simp only [div_pow, mul_pow]
          ring
  calc ∑ u ∈ Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2), stopTerm n d u
      ≤ ∑ u ∈ Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2), K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) * g u :=
        sum_le_sum hpt
    _ = K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) * ∑ u ∈ Icc 3 ((d + 2) * ⌊δ * n⌋₊ / 2), g u := by
        rw [mul_sum]
    _ ≤ K0 * B ^ (d - 1) / (n : ℝ) ^ (d - 1) * ∑' u, g u :=
        mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun i _ => hg0 i) hcoef
    _ = K0 * B ^ (d - 1) * (∑' u, g u) / (n : ℝ) ^ (d - 1) := by ring

end SharpSingularity
