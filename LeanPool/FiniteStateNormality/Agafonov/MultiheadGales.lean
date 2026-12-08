/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadFiniteWord
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

/-!
# Multi-head finite-state gales and success

Huang, Li, Lutz, and Lutz, Multi-Head Finite-State Dimension,
arXiv:2509.22912v2, Definition 2.2 and Definition 4.2.

The s-gale rescales the finite-word capital of Definition 4.1 by
|Sigma|^((s-1)|w|). All wagers use pre-read betting states.
Success means unbounded prefix values (limsup infinity);
strong success means eventual divergence (liminf infinity).
The order-theoretic tail descriptions below avoid division by
possibly zero capital. The machine has k trailing heads, thus k+1
total heads in the paper's convention.
-/

@[expose] public section



namespace Agafonov

namespace MultiheadGambler

open scoped BigOperators

variable {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]

/-- The alphabet cardinality is positive as a real number. -/
private theorem galeBase_pos (G : MultiheadGambler α T Q k) :
    (0 : ℝ) < (Fintype.card α : ℝ) := by
  have h : 0 < Fintype.card α := by have := G.alphabet_card; omega
  exact_mod_cast h

/-- The alphabet cardinality is at least one. -/
private theorem galeBase_one_le (G : MultiheadGambler α T Q k) :
    (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
  have h : 1 ≤ Fintype.card α := by have := G.alphabet_card; omega
  exact_mod_cast h

/-- Definition 4.2: the s-gale of a multi-head gambler with an
explicit initial capital. This formula is meaningful for every real s;
paper predimensions later restrict to s >= 0. -/
noncomputable def gale (G : MultiheadGambler α T Q k)
    (c0 s : ℝ) (w : List α) : ℝ :=
  (Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) *
    G.finiteCapital c0 w

/-- A gale starts at the supplied initial capital. -/
theorem gale_nil (G : MultiheadGambler α T Q k) (c0 s : ℝ) :
    G.gale c0 s [] = c0 := by
  simp [gale, G.finiteCapital_nil]

/-- The next-letter gale factor has exponent s-1 and uses the
betting state before reading the new letter. -/
theorem gale_snoc (G : MultiheadGambler α T Q k)
    (c0 s : ℝ) (w : List α) (a : α) :
    G.gale c0 s (w ++ [a]) =
      (Fintype.card α : ℝ) ^ (s - 1) *
        G.gale c0 s w * G.factor (G.finiteBetState w) a := by
  have hlength :
      ((w ++ [a]).length : ℝ) = (w.length : ℝ) + 1 := by simp
  have hexp :
      (s - 1) * ((w ++ [a]).length : ℝ) =
        (s - 1) * (w.length : ℝ) + (s - 1) := by
    rw [hlength]
    ring
  unfold gale
  rw [G.finiteCapital_snoc, hexp, Real.rpow_add G.galeBase_pos]
  ring

/-- Summing child gale values multiplies the parent by |Sigma|^s. -/
theorem gale_sum_snoc (G : MultiheadGambler α T Q k)
    (c0 s : ℝ) (w : List α) :
    (∑ a : α, G.gale c0 s (w ++ [a])) =
      (Fintype.card α : ℝ) ^ s * G.gale c0 s w := by
  have hpow :
      (Fintype.card α : ℝ) ^ (s - 1) *
        (Fintype.card α : ℝ) =
        (Fintype.card α : ℝ) ^ s := by
    calc
      (Fintype.card α : ℝ) ^ (s - 1) *
          (Fintype.card α : ℝ) =
          (Fintype.card α : ℝ) ^ (s - 1) *
            (Fintype.card α : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
      _ = (Fintype.card α : ℝ) ^ ((s - 1) + 1) :=
        (Real.rpow_add G.galeBase_pos (s - 1) 1).symm
      _ = (Fintype.card α : ℝ) ^ s := by
        congr 1
        ring
  calc
    (∑ a : α, G.gale c0 s (w ++ [a])) =
        ∑ a : α, ((Fintype.card α : ℝ) ^ (s - 1) *
          G.gale c0 s w) * G.factor (G.finiteBetState w) a := by
      apply Finset.sum_congr rfl
      intro a _
      exact G.gale_snoc c0 s w a
    _ = ((Fintype.card α : ℝ) ^ (s - 1) *
          G.gale c0 s w) *
          ∑ a : α, G.factor (G.finiteBetState w) a := by
      rw [Finset.mul_sum]
    _ = (Fintype.card α : ℝ) ^ s * G.gale c0 s w := by
      rw [G.factor_fair]
      calc
        ((Fintype.card α : ℝ) ^ (s - 1) *
          G.gale c0 s w) * (Fintype.card α : ℝ) =
          ((Fintype.card α : ℝ) ^ (s - 1) *
            (Fintype.card α : ℝ)) * G.gale c0 s w := by ring
        _ = _ := by rw [hpow]

/-- Definition 4.2's s-gale equation in its inverse-cardinality form.
There is no zero-base difficulty because the alphabet has at least
two symbols. -/
theorem gale_equation (G : MultiheadGambler α T Q k)
    (c0 s : ℝ) (w : List α) :
    G.gale c0 s w =
      (Fintype.card α : ℝ) ^ (-s) *
        ∑ a : α, G.gale c0 s (w ++ [a]) := by
  have hpow :
      (Fintype.card α : ℝ) ^ (-s) *
        (Fintype.card α : ℝ) ^ s = 1 := by
    rw [← Real.rpow_add G.galeBase_pos (-s) s]
    simp
  calc
    G.gale c0 s w =
        ((Fintype.card α : ℝ) ^ (-s) *
          (Fintype.card α : ℝ) ^ s) * G.gale c0 s w := by
      rw [hpow]
      ring
    _ = (Fintype.card α : ℝ) ^ (-s) *
          ∑ a : α, G.gale c0 s (w ++ [a]) := by
      rw [G.gale_sum_snoc]
      ring

/-- A gale is nonnegative when its supplied initial capital is
nonnegative, regardless of the sign of the real parameter s. -/
theorem gale_nonneg (G : MultiheadGambler α T Q k)
    (c0 s : ℝ) (hc0 : 0 ≤ c0) (w : List α) :
    0 ≤ G.gale c0 s w := by
  unfold gale
  exact mul_nonneg
    (le_of_lt (Real.rpow_pos_of_pos G.galeBase_pos _))
    (G.finiteCapital_nonneg c0 hc0 w)

/-- A zero initial capital gives the zero gale at every finite word. -/
theorem gale_zero (G : MultiheadGambler α T Q k)
    (s : ℝ) (w : List α) : G.gale 0 s w = 0 := by
  simp [gale, G.finiteCapital_zero]

/-- Changing the initial capital by a scalar changes every gale
value by that scalar, without requiring an inverse. -/
theorem gale_scale (G : MultiheadGambler α T Q k)
    (c c0 s : ℝ) (w : List α) :
    G.gale (c * c0) s w = c * G.gale c0 s w := by
  unfold gale
  rw [G.finiteCapital_scale]
  ring

/-- For the same gambler and nonnegative initial capital, increasing
s increases each finite-word gale value. -/
theorem gale_mono (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (hc0 : 0 ≤ c0) {s t : ℝ} (hst : s ≤ t)
    (w : List α) :
    G.gale c0 s w ≤ G.gale c0 t w := by
  have hexp :
      (s - 1) * (w.length : ℝ) ≤
        (t - 1) * (w.length : ℝ) :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_right hst 1) (Nat.cast_nonneg _)
  unfold gale
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le G.galeBase_one_le hexp)
    (G.finiteCapital_nonneg c0 hc0 w)

end MultiheadGambler

namespace Multihead

open Filter

/-- Definition 2.2: success means arbitrarily large finite-prefix gale
values, including the possibility of a bounded initial segment. -/
def Success {α : Type*} (d : List α → ℝ) (x : ℕ → α) : Prop :=
  ∀ B : ℝ, ∃ n : ℕ, B ≤ d (prefixList x n)

/-- Definition 2.2: strong success is divergence to positive infinity
along the full sequence of prefixes. -/
def StrongSuccess {α : Type*} (d : List α → ℝ)
    (x : ℕ → α) : Prop :=
  Tendsto (fun n : ℕ => d (prefixList x n)) atTop atTop

/-- An order-theoretic version of limsup = +infinity: every suffix
has values above any real threshold. -/
def LimsupInfinite {α : Type*} (d : List α → ℝ)
    (x : ℕ → α) : Prop :=
  ∀ (B : ℝ) (N : ℕ), ∃ n : ℕ,
    N ≤ n ∧ B ≤ d (prefixList x n)

/-- An order-theoretic version of liminf = +infinity: every real
threshold is eventually surpassed. -/
def LiminfInfinite {α : Type*} (d : List α → ℝ)
    (x : ℕ → α) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ,
    N ≤ n → B ≤ d (prefixList x n)

/-- Any finite initial segment of a real sequence has a strict
upper bound. This is the finite-prefix step in the limsup criterion. -/
private theorem finiteInitialSegment_bdd (f : ℕ → ℝ) :
    ∀ N : ℕ, ∃ C : ℝ, ∀ n : ℕ, n < N → f n < C := by
  intro N
  induction N with
  | zero =>
      exact ⟨0, by intro n hn; omega⟩
  | succ N ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (f N) + 1, ?_⟩
      intro n hn
      by_cases hlt : n < N
      · have hval := hC n hlt
        have hmax : C ≤ max C (f N) := le_max_left _ _
        linarith
      · have heq : n = N := by omega
        subst n
        have hmax : f N ≤ max C (f N) := le_max_right _ _
        linarith

/-- For real sequences, unboundedness above is equivalent to being
unbounded above in every tail. Thus the unbounded-success definition
agrees with the limsup-infinity condition of Definition 2.2. -/
theorem success_iff_limsupInfinite {α : Type*}
    (d : List α → ℝ) (x : ℕ → α) :
    Success d x ↔ LimsupInfinite d x := by
  constructor
  · intro h B N
    let f : ℕ → ℝ := fun n => d (prefixList x n)
    obtain ⟨C, hC⟩ := finiteInitialSegment_bdd f N
    obtain ⟨n, hn⟩ := h (max B C)
    have hnN : N ≤ n := by
      by_contra hnot
      have hnlt : n < N := Nat.lt_of_not_ge hnot
      have hlt : f n < C := hC n hnlt
      have hge : C ≤ f n := (le_max_right _ _).trans hn
      exact not_lt_of_ge hge hlt
    exact ⟨n, hnN, (le_max_left _ _).trans hn⟩
  · intro h B
    obtain ⟨n, _hn, hB⟩ := h B 0
    exact ⟨n, hB⟩

/-- The order-theoretic liminf-infinity condition is exactly
convergence of prefix values to the atTop filter. -/
theorem strongSuccess_iff_liminfInfinite {α : Type*}
    (d : List α → ℝ) (x : ℕ → α) :
    StrongSuccess d x ↔ LiminfInfinite d x := by
  unfold StrongSuccess LiminfInfinite
  exact Filter.tendsto_atTop_atTop

/-- Strong success implies ordinary success, also at zero capital
(which of course cannot satisfy the hypothesis). -/
theorem strongSuccess_implies_success {α : Type*}
    (d : List α → ℝ) (x : ℕ → α)
    (h : StrongSuccess d x) : Success d x := by
  intro B
  obtain ⟨N, hN⟩ :=
    (Filter.tendsto_atTop_atTop.mp h) B
  exact ⟨N, hN N le_rfl⟩

/-- Multiplication by a strictly positive constant preserves success.
No sign assumption on the underlying values is required. -/
theorem success_scale_iff {α : Type*}
    (d : List α → ℝ) (x : ℕ → α)
    (c : ℝ) (hc : 0 < c) :
    Success (fun w => c * d w) x ↔ Success d x := by
  constructor
  · intro h B
    obtain ⟨n, hn⟩ := h (c * B)
    exact ⟨n, le_of_mul_le_mul_left hn hc⟩
  · intro h B
    obtain ⟨n, hn⟩ := h (c⁻¹ * B)
    refine ⟨n, ?_⟩
    calc
      B = c * (c⁻¹ * B) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
      _ ≤ c * d (prefixList x n) :=
        mul_le_mul_of_nonneg_left hn hc.le

/-- Multiplication by a strictly positive constant also preserves
strong success; apply the atTop threshold criterion in both directions. -/
theorem strongSuccess_scale_iff {α : Type*}
    (d : List α → ℝ) (x : ℕ → α)
    (c : ℝ) (hc : 0 < c) :
    StrongSuccess (fun w => c * d w) x ↔ StrongSuccess d x := by
  constructor
  · intro h
    apply Filter.tendsto_atTop_atTop.mpr
    intro B
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h) (c * B)
    exact ⟨N, fun n hn => le_of_mul_le_mul_left (hN n hn) hc⟩
  · intro h
    apply Filter.tendsto_atTop_atTop.mpr
    intro B
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h) (c⁻¹ * B)
    refine ⟨N, fun n hn => ?_⟩
    calc
      B = c * (c⁻¹ * B) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
      _ ≤ c * d (prefixList x n) :=
        mul_le_mul_of_nonneg_left (hN n hn) hc.le

/-- Increasing the gale parameter preserves ordinary success for
one fixed gambler with nonnegative initial capital. -/
theorem success_gale_mono {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
    [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c0 : ℝ) (hc0 : 0 ≤ c0)
    {s t : ℝ} (hst : s ≤ t) (x : ℕ → α)
    (h : Success (G.gale c0 s) x) :
    Success (G.gale c0 t) x := by
  intro B
  obtain ⟨n, hn⟩ := h B
  exact ⟨n, le_trans hn (G.gale_mono c0 hc0 hst (prefixList x n))⟩

/-- Increasing the gale parameter also preserves strong success
for the same gambler. -/
theorem strongSuccess_gale_mono {α : Type u} {T : Type v} {Q : Type w}
    {k : ℕ} [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c0 : ℝ) (hc0 : 0 ≤ c0)
    {s t : ℝ} (hst : s ≤ t) (x : ℕ → α)
    (h : StrongSuccess (G.gale c0 s) x) :
    StrongSuccess (G.gale c0 t) x := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h) B
  exact ⟨N, fun n hn =>
    le_trans (hN n hn) (G.gale_mono c0 hc0 hst (prefixList x n))⟩

/-- Positive-scalar normalization of the initial capital preserves
success for every gale parameter. -/
theorem success_initial_scale_iff {α : Type u} {T : Type v} {Q : Type w}
    {k : ℕ} [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c c0 s : ℝ) (hc : 0 < c)
    (x : ℕ → α) :
    Success (G.gale (c * c0) s) x ↔ Success (G.gale c0 s) x := by
  have heq : G.gale (c * c0) s = fun w => c * G.gale c0 s w := by
    funext w
    exact G.gale_scale c c0 s w
  rw [heq]
  exact success_scale_iff (G.gale c0 s) x c hc

/-- The same initial-capital normalization preserves strong success. -/
theorem strongSuccess_initial_scale_iff {α : Type u} {T : Type v}
    {Q : Type w} {k : ℕ}
    [Fintype α] [Fintype T] [Fintype Q]
    (G : MultiheadGambler α T Q k) (c c0 s : ℝ) (hc : 0 < c)
    (x : ℕ → α) :
    StrongSuccess (G.gale (c * c0) s) x ↔
      StrongSuccess (G.gale c0 s) x := by
  have heq : G.gale (c * c0) s = fun w => c * G.gale c0 s w := by
    funext w
    exact G.gale_scale c c0 s w
  rw [heq]
  exact strongSuccess_scale_iff (G.gale c0 s) x c hc

end Multihead
end Agafonov
