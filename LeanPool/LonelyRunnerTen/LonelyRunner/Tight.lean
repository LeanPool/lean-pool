/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion

/-!
# Tight-orbit reductions (general `K` and `K = 16`)

## Part 1: General tight-orbit reduction

Works for any `K` and any `N = K + 1` (prime or composite), and any modulus `Q` (coprime to
`K + 1` or not — resolving Finding F2 for composite `K + 1` such as `K = 17`, `N = 18`):

* `liftVec`, `WitnessFreeLift` (`W(K, Q, d)`), `DiagLift` (`D(d)`), `HypTightH` (`H(K, Q)`).
* **Lemma 0** (`witnessFreeLift_of_not_hasLR`, `witnessFreeLift_of_dvd`): reduction to the
  `1 / (d * Q)` grid and divisor monotonicity `d' ∣ d`.
* **Theorem 2** (`interval_model`, plus `floor_const_of_no_breakpoint`): reduction of
  `W(K, Q, d) ⊆ D(d)` for all `Q ≥ Q0` to a finite interval-covering problem independent of `Q`.
* **Theorem 3** (`tight_orbit_grid_of_H`, `tight_orbit_of_H`): under `HypTightH K Q`, any
  `x : Fin K → ℤ` with `x i ≡ i + 1 [ZMOD Q]` either has a witness `t` on the `1 / ((K+1)*Q)`
  grid or has a prime `p ∣ K + 1`, `¬ p ∣ Q`, dividing every `x i`.
* **Corollary 4** (`tight_lift_hasLR_of_H`): under `HypTightH K Q`, any primitive `v : Fin K → ℕ`
  satisfying `IsTightLift K Q (fun i => (v i : ℤ))` has `HasLR v` (no coprimality of `Q` and
  `K + 1` required).

## Part 2: `K = 16` Lemma 10 reduction (`lean/LRC16/Lemma10Arith.lean`)

Ports the `K = 16`, `Q ≥ 257` arithmetic reduction directly into `LonelyRunner`'s `dist1` /
`Tight 16 257` interface:

* `Lemma11ForSixteen`: the explicit `ZMod 17` polynomial-method hypothesis (Sungkawichai and
Trakulthongchai, Proposition 4.1).
* `tight16_of_lemma11 : Lemma11ForSixteen → Tight 16 257`.
-/

@[expose] public section

namespace LonelyRunner

/-! ### Helper lemmas for `dist1`, CRT, and grid monotonicity -/

/-- If `x = m + y` with `m : ℤ` and `δ ≤ y ≤ 1 - δ`, then `δ ≤ dist1 x`. -/
theorem le_dist1_of_mem {δ : ℝ} (m : ℤ) {y : ℝ} (h1 : δ ≤ y) (h2 : y ≤ 1 - δ) :
    δ ≤ dist1 ((m : ℝ) + y) := by
  rw [add_comm, dist1_add_int]
  unfold dist1
  set z : ℤ := round y
  rcases le_or_gt z 0 with hz | hz
  · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    exact le_abs.mpr (Or.inl (by linarith))
  · have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact le_abs.mpr (Or.inr (by linarith))

/-- If `N > 0` does not divide `z : ℤ`, then `1 / N ≤ dist1 ((1 / N) * z)`. -/
theorem le_dist1_div_of_not_dvd {N : ℕ} (hN : 0 < N) {z : ℤ} (hnd : ¬ (N : ℤ) ∣ z) :
    1 / (N : ℝ) ≤ dist1 (1 / (N : ℝ) * (z : ℝ)) := by
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmod0 : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z hNZ.ne'
  have hmod1 : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hNZ
  have hmodne : z % (N : ℤ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
  have hz : z = (N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ) := (Int.mul_ediv_add_emod z (N : ℤ)).symm
  have heq : 1 / (N : ℝ) * (z : ℝ) =
      ((z / (N : ℤ) : ℤ) : ℝ) + ((z % (N : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    have hzR : (z : ℝ) = (N : ℝ) * ((z / (N : ℤ) : ℤ) : ℝ) + ((z % (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [hzR]
    field_simp
  rw [heq]
  have hr1 : (1 : ℝ) ≤ ((z % (N : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ z % (N : ℤ))
  have hr2 : ((z % (N : ℤ) : ℤ) : ℝ) ≤ (N : ℝ) - 1 := by
    have : z % (N : ℤ) ≤ (N : ℤ) - 1 := by omega
    exact_mod_cast this
  refine le_dist1_of_mem (z / (N : ℤ)) ?_ ?_
  · rw [div_le_div_iff_of_pos_right hNR]; exact hr1
  · have : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by field_simp
    rw [this, div_le_div_iff_of_pos_right hNR]
    exact hr2

/-- Chinese Remainder Theorem over a `Finset ℕ` of pairwise coprime moduli. -/
private theorem crt_finset {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ → ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b))) :
    ∃ x : ℤ, ∀ a ∈ S, x ≡ r a [ZMOD (f a : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    obtain ⟨x₁, hx₁⟩ := ih hcops
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_prod
    refine ⟨r a * (v * ((∏ b ∈ s, f b : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · refine Int.modEq_iff_dvd.mpr ⟨(r b - x₁) * u, ?_⟩
      linear_combination -r b * huv
    · have hfb : (f b : ℤ) ∣ ((∏ c ∈ s, f c : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem f hbs)
      have hx_eq : r a * (v * ((∏ c ∈ s, f c : ℕ) : ℤ)) + x₁ * (u * (f a : ℤ)) ≡
          x₁ [ZMOD ((∏ c ∈ s, f c : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨(x₁ - r a) * v, ?_⟩
        linear_combination -x₁ * huv
      exact (Int.ModEq.of_dvd hfb hx_eq).trans (hx₁ b hbs)

/-- If pairwise coprime integers `f a` (`a ∈ S`) all divide `z`, then their product divides `z`. -/
private theorem prod_dvd_of_pairwise_coprime {S : Finset ℕ} (f : ℕ → ℕ) (z : ℤ)
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, (f a : ℤ) ∣ z) :
    ((∏ a ∈ S, f a : ℕ) : ℤ) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.cast_mul]
    have hcops : (s : Set ℕ).Pairwise (fun b c => Nat.Coprime (f b) (f c)) :=
      hcop.mono (by simp)
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hiscop : IsCoprime (f a : ℤ) ((∏ b ∈ s, f b : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_prod
    exact hiscop.mul_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcops fun b hb => hdvd b (Finset.mem_insert_of_mem hb))

/-- Witness-freeness is inherited by divisors of the grid size (for positive grids). -/
theorem witnessFree_of_dvd {K N₁ N₂ : ℕ} (hN₂ : 0 < N₂) (hdvd : N₁ ∣ N₂) {w : Fin K → ℤ}
    (h : WitnessFree K N₂ w) : WitnessFree K N₁ w := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp at hk; omega
    · exact hk'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  intro T
  obtain ⟨i, hi⟩ := h (T * (k : ℤ))
  refine ⟨i, ?_⟩
  unfold BadAt at hi ⊢
  have heq : ((T * (k : ℤ) * w i : ℤ) : ℝ) / (N₂ : ℝ) = ((T * w i : ℤ) : ℝ) / (N₁ : ℝ) := by
    rw [hk]
    push_cast
    rw [show (T : ℝ) * (k : ℝ) * (w i : ℝ) = ((T : ℝ) * (w i : ℝ)) * (k : ℝ) by ring]
    exact mul_div_mul_right _ _ hkR
  rw [heq] at hi
  exact hi

/-! ### Part 1: General tight-orbit reduction -/

/-- The lifted vector `x(m)_i = (i + 1) + Q * m_i` (with 1-indexed coordinates `1, …, K`). -/
def liftVec (Q : ℕ) {K : ℕ} (m : Fin K → ℤ) : Fin K → ℤ :=
  fun i => ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i

/-- `W(K, Q, d)`: `m` is witness-free at level `d` over `Q`, meaning `liftVec Q m` is
witness-free on the `d * Q` grid. -/
def WitnessFreeLift (K Q d : ℕ) (m : Fin K → ℤ) : Prop :=
  WitnessFree K (d * Q) (liftVec Q m)

/-- `D(d)`: `m` is a diagonal lift mod `d`, i.e., `m_i ≡ j * (i + 1) (mod d)` for some `j : ℤ`. -/
def DiagLift (K d : ℕ) (m : Fin K → ℤ) : Prop :=
  ∃ j : ℤ, ∀ i : Fin K, m i ≡ j * (((i : ℕ) : ℤ) + 1) [ZMOD (d : ℤ)]

/-- `H(K, Q)`: for every prime `p ∣ K + 1`, with maximal prime power
`d = p ^ (K + 1).factorization p`, every witness-free lift at level `d` over `Q` is diagonal. -/
def HypTightH (K Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ K + 1 →
    ∀ m : Fin K → ℤ, WitnessFreeLift K Q (p ^ (K + 1).factorization p) m →
      DiagLift K (p ^ (K + 1).factorization p) m

/-- `WitnessFreeLift K Q d m` depends only on `m` mod `d`. -/
theorem witnessFreeLift_congr {K Q d : ℕ} (hd : 0 < d) (hQ : 0 < Q) {m m' : Fin K → ℤ}
    (h : ∀ i, m i ≡ m' i [ZMOD (d : ℤ)]) :
    WitnessFreeLift K Q d m ↔ WitnessFreeLift K Q d m' := by
  apply witnessFree_congr (Nat.mul_pos hd hQ)
  intro i
  unfold liftVec
  have hm : (Q : ℤ) * m i ≡ (Q : ℤ) * m' i [ZMOD ((d * Q : ℕ) : ℤ)] := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h i)
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    push_cast
    linear_combination (Q : ℤ) * hk
  exact (Int.ModEq.refl _).add hm

/-- **Lemma 0 (reduction to the `1 / (d * Q)` grid).** If `x = liftVec Q m` has no witness on the
`1 / ((K + 1) * Q)` grid, then `m ∈ W(K, Q, d)` for every divisor `d ∣ K + 1`. -/
theorem witnessFreeLift_of_not_hasLR {K Q d : ℕ} (hQ : 0 < Q) (hd : d ∣ K + 1)
    {x m : Fin K → ℤ} (hx : ∀ i, x i = liftVec Q m i)
    (hno : ¬ ∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) :
    WitnessFreeLift K Q d m := by
  have hWF : WitnessFree K ((K + 1) * Q) (liftVec Q m) := by
    intro T
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨T, fun i => ?_⟩
    have hi := not_lt.mp (hcon i)
    rw [hx i]
    have heq : (T : ℝ) / (((K + 1) * Q : ℕ) : ℝ) * (liftVec Q m i : ℝ) =
        ((T * liftVec Q m i : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact hi
  exact witnessFree_of_dvd (Nat.mul_pos (Nat.succ_pos K) hQ) (Nat.mul_dvd_mul_right hd Q) hWF

/-- **Lemma 0 (divisor monotonicity).** If `d' ∣ d` and `m ∈ W(K, Q, d)`, then
`m ∈ W(K, Q, d')`. -/
theorem witnessFreeLift_of_dvd {K Q d' d : ℕ} (hd : 0 < d) (hQ : 0 < Q) (hdvd : d' ∣ d)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m) :
    WitnessFreeLift K Q d' m :=
  witnessFree_of_dvd (Nat.mul_pos hd hQ) (Nat.mul_dvd_mul_right hdvd Q) hm

/-- If an open interval `(α, β)` contains no breakpoint `k / ((K + 1) * (i + 1))`, then
`⌊(K + 1) * τ * (i + 1)⌋` is constant on `(α, β)` and strictly below `(K + 1) * τ * (i + 1)`. -/
theorem floor_const_of_no_breakpoint {K : ℕ} {α β : ℝ} {τ₀ : ℝ}
    (hτ₀ : α < τ₀ ∧ τ₀ < β)
    (hnb : ∀ τ : ℝ, α < τ → τ < β → ∀ (i : Fin K) (k : ℤ),
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ≠ (k : ℝ)) :
    ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋ : ℤ) : ℝ) <
        ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) <
        ((⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋ : ℤ) : ℝ) + 1 := by
  intro τ hα hβ i
  set c : ℝ := ((K + 1 : ℕ) : ℝ) * (((i : ℕ) : ℝ) + 1)
  have hcpos : 0 < c := by positivity
  set A : ℤ := ⌊((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1)⌋
  have hτ₀_lo : (A : ℝ) < c * τ₀ := by
    have hle : (A : ℝ) ≤ c * τ₀ := by
      have := Int.floor_le (((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1))
      linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
    have hne : c * τ₀ ≠ (A : ℝ) := by
      rw [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
      exact hnb τ₀ hτ₀.1 hτ₀.2 i A
    exact lt_of_le_of_ne hle hne.symm
  have hτ₀_hi : c * τ₀ < (A : ℝ) + 1 := by
    have := Int.lt_floor_add_one (((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1))
    linarith [show c * τ₀ = ((K + 1 : ℕ) : ℝ) * τ₀ * (((i : ℕ) : ℝ) + 1) by ring]
  have hmul : c * τ = ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) := by ring
  rw [← hmul]
  constructor
  · by_contra hle
    push Not at hle
    -- `c * τ ≤ A < c * τ₀`, so `A / c ∈ [τ, τ₀) ⊆ (α, β)`
    have hτ1 : α < (A : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; nlinarith
    have hτ2 : (A : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (((i : ℕ) : ℝ) + 1) = (A : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * ((A : ℝ) / c) * (((i : ℕ) : ℝ) + 1) = c * ((A : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb ((A : ℝ) / c) hτ1 hτ2 i A heq
  · by_contra hge
    push Not at hge
    -- `c * τ₀ < A + 1 ≤ c * τ`, so `(A + 1) / c ∈ (τ₀, τ] ⊆ (α, β)`
    have hτ1 : α < ((A + 1 : ℤ) : ℝ) / c := by
      rw [lt_div_iff₀ hcpos]; push_cast; nlinarith
    have hτ2 : ((A + 1 : ℤ) : ℝ) / c < β := by
      rw [div_lt_iff₀ hcpos]; push_cast; nlinarith
    have heq : ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (((i : ℕ) : ℝ) + 1) =
        ((A + 1 : ℤ) : ℝ) := by
      rw [show ((K + 1 : ℕ) : ℝ) * (((A + 1 : ℤ) : ℝ) / c) * (((i : ℕ) : ℝ) + 1) =
        c * (((A + 1 : ℤ) : ℝ) / c) by ring]
      exact mul_div_cancel₀ _ hcpos.ne'
    exact hnb (((A + 1 : ℤ) : ℝ) / c) hτ1 hτ2 i (A + 1) heq

/-- **Theorem 2 (interval model).** Let `N = K + 1`, `d ∣ N`, `M = N / d`, `0 < Q0 ≤ Q`, and
`m ∈ W(K, Q, d)`. If `(α, β)` has length `> 1 / Q0` and `⌊N * τ * (i + 1)⌋ = A i` is constant
with no breakpoints on `(α, β)`, then for every `s : ℤ` there exists `i : Fin K` with
`(A i + s * M * m i) % N ∈ {0, N - 1}`. -/
theorem interval_model {K Q0 Q d : ℕ} (hd : d ∣ K + 1) (hQ0 : 0 < Q0) (hQ : Q0 ≤ Q)
    {m : Fin K → ℤ} (hm : WitnessFreeLift K Q d m)
    {α β : ℝ} (hlen : 1 / (Q0 : ℝ) < β - α)
    (A : Fin K → ℤ)
    (hA : ∀ τ : ℝ, α < τ → τ < β → ∀ i : Fin K,
      (A i : ℝ) < ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) ∧
      ((K + 1 : ℕ) : ℝ) * τ * (((i : ℕ) : ℝ) + 1) < (A i : ℝ) + 1)
    (s : ℤ) :
    ∃ i : Fin K,
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = 0 ∨
      (A i + s * (((K + 1) / d : ℕ) : ℤ) * m i) % ((K + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) - 1 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos K)
  have hQpos : 0 < Q := lt_of_lt_of_le hQ0 hQ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQleR : (Q0 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hinv : 1 / (Q : ℝ) ≤ 1 / (Q0 : ℝ) := one_div_le_one_div_of_le hQ0R hQleR
  have hlenQ : 1 / (Q : ℝ) < β - α := lt_of_le_of_lt hinv hlen
  -- Construct `T = s + k * d` with `α < T / (d * Q) < β`
  set u : ℝ := (α * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  set v : ℝ := (β * ((d * Q : ℕ) : ℝ) - (s : ℝ)) / (d : ℝ)
  have huv : 1 < v - u := by
    have hvu : v - u = (β - α) * (Q : ℝ) := by
      dsimp only [u, v]
      push_cast
      field_simp
      ring
    rw [hvu]
    have := mul_lt_mul_of_pos_right hlenQ hQR
    rwa [one_div_mul_cancel hQR.ne'] at this
  set k : ℤ := ⌊u⌋ + 1
  have huk : u < (k : ℝ) := by
    push_cast [k]; exact Int.lt_floor_add_one u
  have hkv : (k : ℝ) < v := by
    have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    push_cast [k]; linarith
  set T : ℤ := s + k * (d : ℤ)
  set τ : ℝ := (T : ℝ) / ((d * Q : ℕ) : ℝ)
  have hdQR : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdpos hQpos
  have hατ : α < τ := by
    dsimp only [τ, T]
    rw [lt_div_iff₀ hdQR]
    have h1 := (div_lt_iff₀ hdR).mp huk
    push_cast at h1 ⊢
    linarith
  have hτβ : τ < β := by
    dsimp only [τ, T]
    rw [div_lt_iff₀ hdQR]
    have h1 := (lt_div_iff₀ hdR).mp hkv
    push_cast at h1 ⊢
    linarith
  -- Apply witness-freeness at `T`
  obtain ⟨i, hi⟩ := hm T
  refine ⟨i, ?_⟩
  unfold BadAt liftVec at hi
  set N : ℕ := K + 1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hdM : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hdMR : (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdM
  set x : ℝ := τ * (((i : ℕ) : ℝ) + 1) + ((s * m i : ℤ) : ℝ) / (d : ℝ)
  have hgrid : ((T * (((i : ℕ) : ℤ) + 1 + (Q : ℤ) * m i) : ℤ) : ℝ) / ((d * Q : ℕ) : ℝ) =
      x + ((k * m i : ℤ) : ℝ) := by
    dsimp only [x, τ, T]
    push_cast
    field_simp
    ring
  rw [hgrid, dist1_add_int] at hi
  have hiN : dist1 x < 1 / (N : ℝ) := by
    have hNK : ((K : ℝ) + 1) = (N : ℝ) := by push_cast [N]; ring
    rwa [hNK] at hi
  -- Multiply by `N` and compare `N * x` with `N * round x` and `B = A i + s * M * m i`
  set z : ℤ := round x
  have hdist : |((N : ℝ) * x - ((N : ℤ) * z : ℤ))| < 1 := by
    unfold dist1 at hiN
    have hmul := mul_lt_mul_of_pos_left hiN hNR
    rw [mul_one_div_cancel hNR.ne'] at hmul
    have habs : (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by
      calc (N : ℝ) * |x - (z : ℝ)| = |(N : ℝ)| * |x - (z : ℝ)| := by rw [abs_of_pos hNR]
        _ = |(N : ℝ) * (x - (z : ℝ))| := (abs_mul _ _).symm
        _ = |(N : ℝ) * x - ((N : ℤ) * z : ℤ)| := by congr 1; push_cast; ring
    rwa [habs] at hmul
  have ⟨hlo_z, hhi_z⟩ := abs_lt.mp hdist
  set B : ℤ := A i + s * ((N / d : ℕ) : ℤ) * m i
  have hNx : (N : ℝ) * x = (N : ℝ) * τ * (((i : ℕ) : ℝ) + 1) +
      ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
    dsimp only [x]
    rw [mul_add, ← mul_assoc]
    congr 1
    calc (N : ℝ) * (((s * m i : ℤ) : ℝ) / (d : ℝ))
        = (d : ℝ) * ((N / d : ℕ) : ℝ) * (((s : ℝ) * (m i : ℝ)) / (d : ℝ)) := by
          rw [← hdMR, Int.cast_mul]
      _ = (s : ℝ) * ((N / d : ℕ) : ℝ) * (m i : ℝ) := by field_simp
      _ = ((s * ((N / d : ℕ) : ℤ) * m i : ℤ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  obtain ⟨hAlo, hAhi⟩ := hA τ hατ hτβ i
  have hBlo : (B : ℝ) < (N : ℝ) * x := by
    rw [hNx]; push_cast [B]; linarith
  have hBhi : (N : ℝ) * x < (B : ℝ) + 1 := by
    rw [hNx]; push_cast [B]; linarith
  have hB_le : B ≤ (N : ℤ) * z := by
    have h1 : (B : ℝ) < ((N : ℤ) * z : ℤ) + 1 := by linarith
    have h2 : B < (N : ℤ) * z + 1 := by exact_mod_cast h1
    omega
  have hB_ge : (N : ℤ) * z - 1 ≤ B := by
    have h1 : ((N : ℤ) * z : ℤ) - 1 < (B : ℝ) + 1 := by linarith
    have h2 : (N : ℤ) * z - 1 < B + 1 := by exact_mod_cast h1
    omega
  have hcases : B = (N : ℤ) * z ∨ B = (N : ℤ) * z - 1 := by omega
  rcases hcases with h0 | h1
  · left
    rw [h0]
    exact Int.mul_emod_right (N : ℤ) z
  · right
    rw [h1]
    have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.succ_pos K
    have h1' : (N : ℤ) * z - 1 = (N : ℤ) * (z - 1) + ((N : ℤ) - 1) := by ring
    rw [h1', Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- **Theorem 3 (grid version).** If `HypTightH K Q` holds and `x i ≡ i + 1 [ZMOD Q]`, then
either there is a witness `t = T / ((K + 1) * Q)` on the `1 / ((K + 1) * Q)` grid (or `t = 1/(K+1)`
if `Q = 0`), or there is a prime `p ∣ K + 1` with `¬ p ∣ Q` dividing every `x i`. -/
theorem tight_orbit_grid_of_H {K Q : ℕ} (hH : HypTightH K Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) :
    (∃ T : ℤ, ∀ i : Fin K,
      1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))) ∨
    (Q = 0 ∧ ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 ((1 / ((K : ℝ) + 1)) * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · right; left
    refine ⟨rfl, fun i => ?_⟩
    have hxi : x i = ((i : ℕ) : ℤ) + 1 := Int.modEq_zero_iff.mp (hx i)
    have hnd : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
      rw [hxi]
      intro hdvd
      have hdvd' : K + 1 ∣ (i : ℕ) + 1 := by exact_mod_cast hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd'
      omega
    have h1 := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hcast] at h1
  · by_cases hgood : ∃ T : ℤ, ∀ i : Fin K,
        1 / ((K : ℝ) + 1) ≤ dist1 (((T : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ))
    · exact Or.inl hgood
    · right; right
      -- Express `x i = (i + 1) + Q * m i`
      have hm_ex : ∀ i : Fin K, ∃ mi : ℤ, x i = ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * mi := by
        intro i
        obtain ⟨mi, hmi⟩ := Int.modEq_iff_dvd.mp (hx i).symm
        exact ⟨mi, by linarith⟩
      choose m hm using hm_ex
      -- For every prime `p ∣ K + 1`, `m` is diagonal mod `p ^ (K + 1).factorization p`
      have hdiag : ∀ p ∈ (K + 1).primeFactors,
          DiagLift K (p ^ (K + 1).factorization p) m := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ K + 1 := Nat.dvd_of_mem_primeFactors hp
        have hd_dvd : p ^ (K + 1).factorization p ∣ K + 1 :=
          Nat.ordProj_dvd (K + 1) p
        have hWF : WitnessFreeLift K Q (p ^ (K + 1).factorization p) m :=
          witnessFreeLift_of_not_hasLR hQpos hd_dvd hm hgood
        exact hH p hp_prime hp_dvd m hWF
      choose j_p hj_p using hdiag
      -- Pairwise coprimality of maximal prime powers dividing `K + 1`
      have hcop : ((K + 1).primeFactors : Set ℕ).Pairwise
          (fun p q => Nat.Coprime (p ^ (K + 1).factorization p) (q ^ (K + 1).factorization q)) := by
        intro p hp q hq hpq
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
      -- Combine `j_p` by CRT into a single `j` mod `K + 1`
      obtain ⟨j, hj⟩ := crt_finset
        (fun p => p ^ (K + 1).factorization p)
        (fun p => if hp : p ∈ (K + 1).primeFactors then j_p p hp else 0)
        hcop
      have hprod : ∏ p ∈ (K + 1).primeFactors, p ^ (K + 1).factorization p = K + 1 := by
        rw [← Nat.support_factorization (K + 1)]
        exact Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero K)
      -- Deduce `m i ≡ j * (i + 1) [ZMOD K + 1]`
      have hm_mod : ∀ i : Fin K, m i ≡ j * (((i : ℕ) : ℤ) + 1) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd, ← hprod]
        refine prod_dvd_of_pairwise_coprime (fun p => p ^ (K + 1).factorization p) _ hcop ?_
        intro p hp
        have h1 : m i ≡ j_p p hp * (((i : ℕ) : ℤ) + 1)
            [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] :=
          hj_p p hp i
        have h2 : j ≡ j_p p hp [ZMOD ((p ^ (K + 1).factorization p : ℕ) : ℤ)] := by
          have := hj p hp
          simpa [hp] using this
        exact Int.modEq_iff_dvd.mp ((h2.mul_right _).trans h1.symm)
      -- Set `c = 1 + j * Q`; then `x i ≡ c * (i + 1) [ZMOD K + 1]`
      set c : ℤ := 1 + j * (Q : ℤ)
      have hxc : ∀ i : Fin K, x i ≡ c * (((i : ℕ) : ℤ) + 1) [ZMOD ((K + 1 : ℕ) : ℤ)] := by
        intro i
        rw [hm i]
        have h1 := (hm_mod i).mul_left (Q : ℤ)
        have h2 := (Int.ModEq.refl (((i : ℕ) : ℤ) + 1)).add h1
        have heq : ((i : ℕ) : ℤ) + 1 + (Q : ℤ) * (j * (((i : ℕ) : ℤ) + 1)) =
            c * (((i : ℕ) : ℤ) + 1) := by dsimp only [c]; ring
        rwa [heq] at h2
      -- Test `T = Q`, corresponding to time `t = 1 / (K + 1)`
      have hQ_fail : ¬ ∀ i : Fin K,
          1 / ((K : ℝ) + 1) ≤ dist1 ((((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ)) * (x i : ℝ)) :=
        fun h => hgood ⟨(Q : ℤ), h⟩
      push Not at hQ_fail
      obtain ⟨i₀, hi₀⟩ := hQ_fail
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
      have htime : ((Q : ℤ) : ℝ) / (((K + 1) * Q : ℕ) : ℝ) = 1 / ((K + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [htime] at hi₀
      have hdvd_i₀ : ((K + 1 : ℕ) : ℤ) ∣ x i₀ := by
        by_contra hnd
        have hle := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd
        have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hle hi₀
        linarith
      have hdvd_ci₀ : ((K + 1 : ℕ) : ℤ) ∣ c * (((i₀ : ℕ) : ℤ) + 1) :=
        Int.modEq_zero_iff_dvd.mp ((hxc i₀).symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_i₀))
      -- `gcd(c.natAbs, K + 1) ≠ 1`, otherwise `K + 1 ∣ i₀ + 1`, impossible
      have hnotcop : ¬ Nat.Coprime c.natAbs (K + 1) := by
        intro hcop_c
        have hiscop : IsCoprime ((K + 1 : ℕ) : ℤ) c := by
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop_c
          rcases Int.natAbs_eq c with hc | hc
          · exact ⟨v, u, by rw [hc]; linear_combination huv⟩
          · have h2 : (c.natAbs : ℤ) = -c := by omega
            exact ⟨v, -u, by rw [h2] at huv; linear_combination huv⟩
        have hdvd1 : ((K + 1 : ℕ) : ℤ) ∣ ((i₀ : ℕ) : ℤ) + 1 :=
          hiscop.dvd_of_dvd_mul_left hdvd_ci₀
        have hdvd2 : K + 1 ∣ (i₀ : ℕ) + 1 := by exact_mod_cast hdvd1
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd2
        omega
      set g : ℕ := Nat.gcd c.natAbs (K + 1)
      have hg_ne1 : g ≠ 1 := hnotcop
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c.natAbs (Nat.succ_pos K)
      set p : ℕ := g.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
      have hp_g : p ∣ g := Nat.minFac_dvd g
      have hp_c_nat : p ∣ c.natAbs := hp_g.trans (Nat.gcd_dvd_left _ _)
      have hp_c : (p : ℤ) ∣ c := Int.natCast_dvd.mpr hp_c_nat
      have hp_N : p ∣ K + 1 := hp_g.trans (Nat.gcd_dvd_right _ _)
      have hp_not_Q : ¬ p ∣ Q := by
        intro hpQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
        have hp1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = c - j * (Q : ℤ) := by dsimp only [c]; ring
          rw [this]
          exact dvd_sub hp_c (dvd_mul_of_dvd_right hpQZ j)
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
        exact hp_prime.not_dvd_one this
      refine ⟨p, hp_prime, hp_N, hp_not_Q, fun i => ?_⟩
      have hp_NZ : (p : ℤ) ∣ ((K + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hp_N
      have hmod_p : x i ≡ c * (((i : ℕ) : ℤ) + 1) [ZMOD (p : ℤ)] :=
        Int.ModEq.of_dvd hp_NZ (hxc i)
      exact Int.modEq_zero_iff_dvd.mp
        (hmod_p.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_c _)))

/-- **Theorem 3 (the tight orbit, given `H(K, Q)`).** If `HypTightH K Q` holds and
`x i ≡ i + 1 [ZMOD Q]`, then either `x` has a real witness `t` with
`1 / (K + 1) ≤ dist1 (t * x i)` for all `i`, or there is a prime `p ∣ K + 1` with `¬ p ∣ Q`
dividing every `x i`. -/
theorem tight_orbit_of_H {K Q : ℕ} (hH : HypTightH K Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) :
    (∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x i : ℝ))) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ K + 1 ∧ ¬ p ∣ Q ∧ ∀ i : Fin K, (p : ℤ) ∣ x i) := by
  rcases tight_orbit_grid_of_H hH hx with ⟨T, hT⟩ | ⟨_, h0⟩ | hdiv
  · exact Or.inl ⟨(T : ℝ) / (((K + 1) * Q : ℕ) : ℝ), hT⟩
  · exact Or.inl ⟨1 / ((K : ℝ) + 1), h0⟩
  · exact Or.inr hdiv

/-- **Corollary 4 (units, signs, permutations; no coprimality of `Q` and `K + 1` needed).**
If `HypTightH K Q` holds, `v : Fin K → ℕ` is primitive, and
`IsTightLift K Q (fun i => (v i : ℤ))` holds, then `HasLR v`. -/
theorem tight_lift_hasLR_of_H {K Q : ℕ} (hH : HypTightH K Q) {v : Fin K → ℕ}
    (hprim : IsPrimitive v) (hlift : IsTightLift K Q (fun i => (v i : ℤ))) :
    HasLR v := by
  obtain ⟨b, b', ε, σ, hbb', hε, hw⟩ := hlift
  -- Choose `k : ℤ` so that `c' = b' + k * Q` is not divisible by any prime `p ∣ K + 1`
  set S : Finset ℕ := (K + 1).primeFactors.filter (fun p => ¬ p ∣ Q)
  have hcopS : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hp' hq').mpr hpq
  obtain ⟨k, hk⟩ := crt_finset (fun p => p)
    (fun p => if (p : ℤ) ∣ b' then (1 : ℤ) else 0) hcopS
  set c' : ℤ := b' + k * (Q : ℤ)
  have hc'Q : c' ≡ b' [ZMOD (Q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-k, by dsimp only [c']; ring⟩
  have hc'_ndvd : ∀ p : ℕ, p.Prime → p ∣ K + 1 → ¬ (p : ℤ) ∣ c' := by
    intro p hp hpN hdvd_c'
    by_cases hpQ : p ∣ Q
    · have hpQZ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hpQ
      have hp_b' : (p : ℤ) ∣ b' := by
        have : b' = c' - k * (Q : ℤ) := by dsimp only [c']; ring
        rw [this]
        exact dvd_sub hdvd_c' (dvd_mul_of_dvd_right hpQZ k)
      have h1 : b * b' ≡ 1 [ZMOD (p : ℤ)] := Int.ModEq.of_dvd hpQZ hbb'
      have h2 : (p : ℤ) ∣ 1 :=
        Int.modEq_zero_iff_dvd.mp
          (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp_b' b)))
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h2)
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, Nat.succ_ne_zero K⟩, hpQ⟩
      have hkp := hk p hpS
      by_cases hpb' : (p : ℤ) ∣ b'
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ (Q : ℤ) [ZMOD (p : ℤ)] := by
          have hb'0 : b' ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpb'
          have hkQ : k * (Q : ℤ) ≡ 1 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using hb'0.add hkQ
        have hpQZ : (p : ℤ) ∣ (Q : ℤ) :=
          Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c'))
        exact hpQ (Int.natCast_dvd_natCast.mp hpQZ)
      · simp only [hpb', ↓reduceIte] at hkp
        have h1 : c' ≡ b' [ZMOD (p : ℤ)] := by
          have hkQ : k * (Q : ℤ) ≡ 0 * (Q : ℤ) [ZMOD (p : ℤ)] := hkp.mul_right (Q : ℤ)
          simpa [c'] using (Int.ModEq.refl b').add hkQ
        exact hpb' (Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_c')))
  -- Define `x j = ε (σ⁻¹ j) * (c' * v (σ⁻¹ j))`
  have hεsq : ∀ (i : Fin K) (z : ℤ), ε i * (ε i * z) = z := by
    intro i z; rcases hε i with h | h <;> rw [h] <;> ring
  set x : Fin K → ℤ := fun j => ε (σ.symm j) * (c' * (v (σ.symm j) : ℤ))
  have hxσ : ∀ i : Fin K, x (σ i) = ε i * (c' * (v i : ℤ)) := by
    intro i; simp [x]
  have hxmod : ∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)] := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rw [hxσ i]
    have h1 : c' * (v i : ℤ) ≡ b' * (v i : ℤ) [ZMOD (Q : ℤ)] := hc'Q.mul_right _
    have h2 : b' * (v i : ℤ) ≡ b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) [ZMOD (Q : ℤ)] :=
      (hw i).mul_left b'
    have h3 : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) ≡
        ε i * (((σ i : ℕ) : ℤ) + 1) [ZMOD (Q : ℤ)] := by
      have h := hbb'.mul_right (ε i * (((σ i : ℕ) : ℤ) + 1))
      rw [one_mul] at h
      have he : b' * (b * (ε i * (((σ i : ℕ) : ℤ) + 1))) =
          b * b' * (ε i * (((σ i : ℕ) : ℤ) + 1)) := by ring
      rwa [he]
    have h4 := ((h1.trans h2).trans h3).mul_left (ε i)
    rwa [hεsq] at h4
  -- Apply Theorem 3
  rcases tight_orbit_of_H hH hxmod with ⟨t, ht⟩ | ⟨p, hp, hpN, _, hpx⟩
  · refine ⟨t * (c' : ℝ), fun i => ?_⟩
    have hi := ht (σ i)
    rw [hxσ i] at hi
    rcases hε i with h1 | h1
    · rw [h1] at hi
      have he : t * ((1 * (c' * (v i : ℤ)) : ℤ) : ℝ) = t * (c' : ℝ) * (v i : ℝ) := by
        push_cast; ring
      rwa [he] at hi
    · rw [h1] at hi
      have he : t * ((-1 * (c' * (v i : ℤ)) : ℤ) : ℝ) = -(t * (c' : ℝ) * (v i : ℝ)) := by
        push_cast; ring
      rwa [he, dist1_neg] at hi
  · exfalso
    have hall : ∀ i : Fin K, p ∣ v i := by
      intro i
      have h1 : (p : ℤ) ∣ ε i * (c' * (v i : ℤ)) := by
        have h := hpx (σ i); rwa [hxσ i] at h
      have h2 : (p : ℤ) ∣ c' * (v i : ℤ) := by
        have h := dvd_mul_of_dvd_right h1 (ε i); rwa [hεsq] at h
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd h2 with hpc | hpv
      · exact (hc'_ndvd p hp hpN hpc).elim
      · exact Int.natCast_dvd_natCast.mp hpv
    exact hp.ne_one (hprim p hall)

/-! ### Part 2: `K = 16` Lemma 10 reduction (`Tight 16 257` from `Lemma11ForSixteen`) -/

/-- Explicit `ZMod 17` statement of Lemma 11 (Sungkawichai and Trakulthongchai, Proposition 4.1, https://arxiv.org/abs/2604.23906v3):
if `u : Fin 16 → ZMod 17` has both a zero coordinate and a nonzero coordinate, then there exist
integers `s, n` such that `s * u i + n * (i + 1) ∉ {0, -1}` in `ZMod 17` for all `i : Fin 16`. -/
def Lemma11ForSixteen : Prop :=
  ∀ u : Fin 16 → ZMod 17, (∃ i, u i = 0) → (∃ i, u i ≠ 0) →
    ∃ s n : ℤ, ∀ i : Fin 16,
      (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ 0 ∧
      (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ -1

/-- Arithmetic core of Lemma 10 (`Q ≥ 257`, `r = ⌈n Q / 17⌉ = (n Q + 16) / 17`):
`0 ≤ 272 r - 16 n Q ≤ 256 < Q`. -/
theorem lemma10_core (Q n : ℤ) (hQ : 257 ≤ Q) :
    0 ≤ 272 * ((n * Q + 16) / 17) - 16 * n * Q ∧
      272 * ((n * Q + 16) / 17) - 16 * n * Q ≤ 256 ∧ 256 < Q := by
  have e : 16 * n * Q = 16 * (n * Q) := by ring
  rw [e]
  generalize n * Q = m
  omega

/-- Helper: `(z : ZMod 17) ≠ 0` and `(z : ZMod 17) ≠ -1` implies `1 ≤ z % 17 ≤ 15`. -/
private theorem emod17_bounds_of_zmod_ne {z : ℤ}
    (h0 : (z : ZMod 17) ≠ 0) (hm1 : (z : ZMod 17) ≠ -1) :
    1 ≤ z % 17 ∧ z % 17 ≤ 15 := by
  have hge0 : 0 ≤ z % 17 := Int.emod_nonneg z (by norm_num)
  have hlt17 : z % 17 < 17 := Int.emod_lt_of_pos z (by norm_num)
  have hne0 : z % 17 ≠ 0 := by
    intro h
    apply h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 17).mpr (Int.dvd_of_emod_eq_zero h)
  have hne16 : z % 17 ≠ 16 := by
    intro h
    apply hm1
    have hdvd : (17 : ℤ) ∣ z + 1 := by omega
    have hzero : ((z + 1 : ℤ) : ZMod 17) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z + 1) 17).mpr hdvd
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  omega

/-- **Lemma 10, second case**, in `LonelyRunner`'s `dist1` interface. -/
theorem lemma10_of_residues {Q : ℕ} (hQ : 257 ≤ Q) {x : Fin 16 → ℤ}
    (hx : ∀ i : Fin 16, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) (s n : ℤ)
    (hC : ∀ i : Fin 16,
      1 ≤ (s * x i + n * (((i : ℕ) : ℤ) + 1)) % 17 ∧
      (s * x i + n * (((i : ℕ) : ℤ) + 1)) % 17 ≤ 15) :
    ∃ t : ℝ, ∀ i : Fin 16, 1 / ((16 : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) := by
  have hQZ : (257 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
  set r : ℤ := (n * (Q : ℤ) + 16) / 17
  obtain ⟨hρ0, hρ1, -⟩ := lemma10_core (Q : ℤ) n hQZ
  set ρ : ℤ := 272 * r - 16 * n * (Q : ℤ)
  have hρ0' : 0 ≤ ρ := hρ0
  have hρ1' : ρ ≤ 256 := hρ1
  refine ⟨((s * (Q : ℤ) + 17 * r : ℤ) : ℝ) / (17 * (Q : ℝ)), fun i => ?_⟩
  set ii : ℤ := ((i : ℕ) : ℤ) + 1
  have hii1 : (1 : ℤ) ≤ ii := by dsimp only [ii]; omega
  have hii16 : ii ≤ 16 := by dsimp only [ii]; omega
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp (hx i).symm
  have hxi : x i = ii + (Q : ℤ) * a := by linarith
  obtain ⟨hc1, hc15⟩ := hC i
  set c : ℤ := (s * x i + n * ii) % 17
  set q : ℤ := (s * x i + n * ii) / 17
  have hdiv : s * x i + n * ii = 17 * q + c := (Int.mul_ediv_add_emod _ 17).symm
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hiρ0 : 0 ≤ ii * ρ := mul_nonneg (by omega) hρ0'
  have hiρ1 : ii * ρ ≤ 16 * (Q : ℤ) := by nlinarith
  have hiρ0R : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) := by exact_mod_cast hiρ0
  have hiρ1R : (ii : ℝ) * (ρ : ℝ) ≤ 16 * (Q : ℝ) := by exact_mod_cast hiρ1
  have hf0 : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) / (272 * (Q : ℝ)) := by positivity
  have hf1 : (ii : ℝ) * (ρ : ℝ) / (272 * (Q : ℝ)) ≤ 1 / 17 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hcR : (c : ℝ) =
      (s : ℝ) * ((ii : ℝ) + (Q : ℝ) * (a : ℝ)) + (n : ℝ) * (ii : ℝ) - 17 * (q : ℝ) := by
    have : ((s * x i + n * ii : ℤ) : ℝ) = ((17 * q + c : ℤ) : ℝ) := by rw [hdiv]
    rw [hxi] at this; push_cast at this; linarith
  have hρR : (ρ : ℝ) = 272 * (r : ℝ) - 16 * (n : ℝ) * (Q : ℝ) := by
    dsimp only [ρ]; push_cast; ring
  have he : ((s * (Q : ℤ) + 17 * r : ℤ) : ℝ) / (17 * (Q : ℝ)) * (x i : ℝ) =
      ((q + r * a : ℤ) : ℝ) + ((c : ℝ) / 17 + (ii : ℝ) * (ρ : ℝ) / (272 * (Q : ℝ))) := by
    rw [hcR, hρR, hxi]; push_cast; field_simp; ring
  rw [he]
  have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hc15R : (c : ℝ) ≤ 15 := by exact_mod_cast hc15
  apply le_dist1_of_mem (q + r * a) <;> linarith

/-- **Lemma 10 for `K = 16` (`Tight 16 257`) assuming `Lemma11ForSixteen`.** -/
theorem tight16_of_lemma11 (h11 : Lemma11ForSixteen) : Tight 16 257 := by
  intro Q hQ _ x hx hnd
  by_cases hz : ∃ i : Fin 16, (17 : ℤ) ∣ x i
  · set u : Fin 16 → ZMod 17 := fun i => (x i : ZMod 17)
    have hu0 : ∃ i : Fin 16, u i = 0 := by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 17).mpr hi⟩
    have hunz : ∃ i : Fin 16, u i ≠ 0 := by
      have : ∃ i : Fin 16, ¬ (17 : ℤ) ∣ x i := by
        by_contra h; push Not at h; exact hnd (by simpa using h)
      obtain ⟨i, hi⟩ := this
      exact ⟨i, fun h => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 17).mp h)⟩
    obtain ⟨s, n, hsn⟩ := h11 u hu0 hunz
    refine lemma10_of_residues hQ hx s n fun i => ?_
    obtain ⟨h0, hm1⟩ := hsn i
    have hcast : ((s * x i + n * (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod 17) =
        (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) := by
      dsimp only [u]; push_cast; ring
    exact emod17_bounds_of_zmod_ne (by rwa [hcast]) (by rwa [hcast])
  · refine ⟨1 / ((16 : ℝ) + 1), fun i => ?_⟩
    have hnd_i : ¬ ((17 : ℕ) : ℤ) ∣ x i := fun h => hz ⟨i, by simpa using h⟩
    have h1 := le_dist1_div_of_not_dvd (by norm_num : 0 < 17) hnd_i
    have h17 : ((17 : ℕ) : ℝ) = (16 : ℝ) + 1 := by norm_num
    rwa [h17] at h1

end LonelyRunner
