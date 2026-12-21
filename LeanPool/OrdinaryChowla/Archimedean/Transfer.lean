/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Archimedean.Estimate
public import LeanPool.OrdinaryChowla.Mellin.Basic
public import LeanPool.OrdinaryChowla.Mellin.Target
public import LeanPool.OrdinaryChowla.Terminal.Limits
public import LeanPool.OrdinaryChowla.Terminal.Rate

/-! # Application of the periodic Mellin estimate -/

@[expose] public section
noncomputable section

/-! ## The logarithmic factors in the terminal Mellin estimate -/

section

open Real Filter

namespace Chowla.Terminal
open Ladder

/-- Every fixed power of log x is eventually below x, in logarithms. -/
theorem log_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * R x ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C, R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 1 at hu
  rwa [pow_one, le_div_iff₀ hr, show exp (R x) = log x from exp_log (log_pos hx)] at hu

/-- The polynomial moment loss in the Mellin estimate. -/
theorem moment_room (j : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    3 * ((R x) ^ 5 * (2 + 2 * ((j : ℝ) + 1))) ^ (j + 1) ≤ exp ((1 / 400) * R x) := by
  let c : ℝ := 3 * (2 + 2 * ((j : ℝ) + 1)) ^ (j + 1)
  let d : ℕ := 5 * (j + 1)
  filter_upwards [R_tendsto.eventually_ge_atTop c, R_tendsto.eventually_gt_atTop 0,
    tendsto_log_R.eventually_ge_atTop ((d + 1 : ℕ) : ℝ), rate_lt_exp 2
      (by norm_num : (0 : ℝ)<1 / 400)] with x h₁ hr h₂ h₃
  have h₄ : 0 ≤ log (R x) := (Nat.cast_nonneg _).trans h₂
  calc
    _ = c * R x ^ d := by unfold c d; rw [pow_mul, mul_pow]; ring
    _ ≤ R x ^ (d + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ rate x 2 := by
      rw [← rate_one hr]
      exact rate_nat_pow h₂ h₄ 1
    _ ≤ _ := h₃.le

/-- Two factors of K in the periodic reduction and another K for the
desired final saving. -/
theorem period_room (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    10 ^ 20 * rate x k ^ 3 ≤ exp ((1 / 400) * R x) := by
  filter_upwards [R_tendsto.eventually_ge_atTop (10 ^ 20), tendsto_log_R.eventually_ge_atTop 3,
    rate_lt_exp (max 1 (k + 1) + 1) (by norm_num : (0 : ℝ)<1 / 400)] with x h₁ h₂ h₃
  have hr : 0 < R x := lt_of_lt_of_le (by norm_num) h₁
  calc
    _ ≤ rate x 1 * rate x (k + 1) := mul_le_mul
      (h₁.trans_eq (rate_one hr).symm)
      (rate_nat_pow (by
        simpa using h₂) (by linarith) k) (pow_nonneg (rate_pos _ _).le _) (rate_pos ..).le
    _ ≤ _ := (rate_max_mul (by linarith) _ _).trans h₃.le

/-- Scale inequalities needed to absorb the losses in the archimedean twist estimate. -/
structure ArchSpace (x : ℝ) (j k : ℕ) (a B C : ℝ) : Prop where
  start : 2 ≤ x
  scale : 1 ≤ R x
  power : 20 * (j : ℝ) * R x ≤ log x
  upper : 10 * B * R x ≤ log x
  length : C * R x ≤ log x
  period : rate x k < exp (a * R x)
  coeff : 3 * ((R x) ^ 5 * (2 + 2 * ((j : ℝ) + 1))) ^ (j + 1) ≤ exp ((1 / 400) * R x)
  saving : 10 ^ 20 * rate x k ^ 3 ≤ exp ((1 / 400) * R x)

theorem arch_space {a : ℝ} (ha : 0 < a) (B C : ℝ) (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ArchSpace x j k a B C := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), R_tendsto.eventually_ge_atTop 1,
    log_room (20 * j), log_room (10 * B), log_room C, rate_lt_exp k ha,
    moment_room j, period_room k] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

end Chowla.Terminal

end

/-! ## The input ranges after moving to the integer center -/

section

open Real

namespace Chowla.Terminal.ArchSpace
open Scene Ladder

variable {D : Scene} {a b B C : ℝ} {k : ℕ}
  (h : ArchSpace D.x D.j k a B C)
include h

theorem positive : 1 < (D.X : ℝ) :=
  lt_of_lt_of_le (by linarith [h.start] : 1 < D.x) (Nat.le_ceil _)

theorem log_lower : log D.x ≤ log (D.X : ℝ) :=
  log_le_log (by linarith [h.start]) (Nat.le_ceil _)

theorem r_lower : R D.x ≤ R D.X :=
  log_le_log (log_pos (by linarith [h.start])) h.log_lower

theorem r_upper : R D.X ≤ 2 * R D.x := by
  have hx : 1 < D.x := by linarith [h.start]
  have h₁ : (D.X : ℝ) ≤ 2 * D.x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have h₂ := log_le_log (zero_lt_one.trans h.positive) h₁
  rw [log_mul (by norm_num) (by linarith)] at h₂
  have h₃ : log (D.X : ℝ) ≤ 2 * log D.x := by
    linarith [log_le_log (by norm_num) h.start]
  have h₄ := log_le_log (log_pos h.positive) h₃
  rw [log_mul (by norm_num) (log_pos hx).ne'] at h₄
  change R D.X ≤ log 2 + R D.x at h₄
  linarith [h.scale, log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]

theorem save :
    exp ((1 / 400) * R D.x) ≤ Mellin.saving D.X := by
  unfold Mellin.saving
  rw [Real.rpow_def_of_pos (log_pos h.positive)]
  exact exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.r_lower (by norm_num))

theorem period_le : rate D.x k ≤ Mellin.saving D.X := by
  have he := rate_ge_one h.scale k
  exact (le_self_pow₀ he (by decide : 3 ≠ 0)).trans
    ((le_mul_of_one_le_left (pow_nonneg (rate_pos _ _).le _) (by norm_num)).trans
     (h.saving.trans h.save))

theorem budget :
    (D.X : ℝ) * (10 ^ 20 / Mellin.saving D.X) * rate D.x k ^ 2 ≤ D.X / rate D.x k := by
  have he : 0 < Mellin.saving D.X := (exp_pos _).trans_le h.save
  have ht := rate_pos D.x k
  field_simp
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.saving.trans h.save) (Nat.cast_nonneg _)

variable (hw : D.Window a b B C)
include hw

omit h in
theorem posP : 0 < (D.P : ℝ) := by exact_mod_cast (show 0 < D.P by have := hw.posP; omega)
omit h in
theorem posQ : 0 < (D.Q : ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.posQ; omega)

theorem small : D.h ≤ D.X := by
  have hh : 0 < D.h := lt_of_lt_of_le
    (by have : 0 < D.Q := Nat.cast_pos.mp (posQ hw); positivity) hw.length
  have ht : log (D.h : ℝ) ≤ log (D.X : ℝ) :=
    hw.upper.trans (h.length.trans h.log_lower)
  exact_mod_cast (log_le_log_iff (by positivity) (zero_lt_one.trans h.positive)).mp ht

theorem period_lt : rate D.x k < D.P :=
  h.period.trans_le ((exp_le_exp.mpr hw.lowerP).trans_eq (exp_log (posP hw)))

theorem q_upper : (D.Q : ℝ) ≤ (D.X : ℝ) ^ ((1 : ℝ) / 10) := by
  have hp := zero_lt_one.trans h.positive
  apply (log_le_log_iff (posQ hw) (by positivity)).mp
  rw [log_rpow hp]
  linarith [hw.upperQ, h.upper, h.log_lower]

theorem p_upper : (2 * (⌈(D.P : ℝ)⌉₊:ℝ)) ^ D.j ≤ (D.X : ℝ) ^ ((1 : ℝ) / 10) := by
  have hp := zero_lt_one.trans h.positive
  have hp' := posP hw
  rw [Nat.ceil_natCast]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp, log_pow, log_mul (by positivity) hp'.ne']
  have hl : log 2 + log D.P ≤ 2 * R D.x := by
    linarith [h.scale, hw.upperP, log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D.j), h.power, h.log_lower]

theorem q_lower (hb : 100 ≤ b) : (log (D.X : ℝ)) ^ 44 ≤ D.Q := by
  have hl := log_pos h.positive
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_pow]
  norm_num
  change 44 * R D.X ≤ log D.Q
  linarith [h.r_upper, hw.lowerQ, mul_le_mul_of_nonneg_right hb
    (show 0 ≤ R D.x by linarith [h.scale]), h.scale]

theorem gap (hb : 100 ≤ b) : 2 * (D.P : ℝ) ≤ D.Q := by
  have hp := posP hw
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2), h.scale,
    hw.upperP, hw.lowerQ, mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x by linarith [h.scale])]

end Chowla.Terminal.ArchSpace

end

/-! ## Separation and the Mellin interval budget -/

section

open Finset

namespace Chowla.MarkedGraph.Blocks

variable {X h : ℕ} {V : Finset ℕ} {l r : ℕ → ℕ} {Q K : ℝ}
  (b : Blocks X h (fun x : V => x.val))
include b

theorem endpoints {i : ℕ} (hi : i ∈ V) : X ≤ i ∧ i < 2 * X :=
  b.extent ⟨i, hi⟩

theorem separate_windows {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    Disjoint (Ico i (i + h)) (Ico j (j + h)) := by
  have hs : i + 100 * h ≤ j ∨ j + 100 * h ≤ i :=
    b.sep ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Subtype.val e))
  intro t ht ht' n hn
  have h₁ := mem_Ico.mp (ht hn)
  have h₂ := mem_Ico.mp (ht' hn)
  omega

theorem volume (hh : h ≤ X) : V.card * h ≤ 2 * X := by
  have hd : Set.PairwiseDisjoint (↑V) (fun i => Ico i (i + h)) :=
    fun _ hi _ hj hij => b.separate_windows hi hj hij
  have hu : V.biUnion (fun i => Ico i (i + h)) ⊆ Ico X (3 * X) := by
    intro n hn
    obtain ⟨i, hi, hni⟩ := mem_biUnion.mp hn
    obtain ⟨hi₁, hi₂⟩ := b.endpoints hi
    rw [mem_Ico] at hni ⊢
    omega
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa [Nat.card_Ico, show 3 * X - X = 2 * X by omega] using hcard

theorem windows (hh : h ≤ X) (hr : ∀ i ∈ V, i ≤ l i ∧ r i ≤ i + h) :
    Mellin.Windows V (fun i => Ico (l i) (r i)) X := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (b.separate_windows hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    have h₁ := b.endpoints hi
    have h₂ := hr i hi
    rw [mem_Ico] at hn
    exact ⟨by exact_mod_cast (show X ≤ n by omega), by exact_mod_cast (show n ≤ 3 * X by omega)⟩

theorem volume_mul (hh : h ≤ X) (hq : 2 ≤ Q) (hk : K ≤ Q) (hl : Q ^ 20 ≤ h) :
    V.card * Q ^ 5 * K ≤ (X : ℝ) := by
  have h₁ : 2 * (Q ^ 5 * K) ≤ (h : ℝ) := by
    have h₀ : 1 ≤ Q := by linarith
    have h₂ : Q ^ 5 * K ≤ Q ^ 6 := by rw [pow_succ Q 5]; gcongr
    calc
      _ ≤ 2 * Q ^ 6 := by gcongr
      _ ≤ Q * Q ^ 6 := by gcongr
      _ = Q ^ 7 := (pow_succ' Q 6).symm
      _ ≤ Q ^ 20 := pow_le_pow_right₀ h₀ (by decide)
      _ ≤ _ := hl
  have h₂ : (V.card : ℝ) * h ≤ 2 * X := by exact_mod_cast b.volume hh
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg V.card)]

end Chowla.MarkedGraph.Blocks

end

open Filter Finset

namespace Chowla.Terminal
open Ladder Levels.Band PrimeTwist MarkedArithmetic

variable {a b B C : ℝ} {D : Scene} {j k : ℕ}

theorem outer_band (D : Scene) : D.U = dyadicPrimes D.Q := by
  ext p
  rw [Scene.U, Law.mem_primes, mem_dyadicPrimes]
  exact ⟨fun ⟨⟨hl, hu⟩, hp⟩ => ⟨by exact_mod_cast hl, by exact_mod_cast hu, hp⟩,
    fun ⟨hl, hu, hp⟩ => ⟨⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, hp⟩⟩

theorem dyadic_bounds {P Q : ℕ} {H : ℝ} {S : Finset ℕ}
    (hp : 2 ≤ P) (hpq : (P : ℝ) ≤ Q) (hh : 1 ≤ H)
    (hs : S ⊆ Law.primes Q) (hm : 1 / H ≤ mass S) :
    BandBounds S P Q H := by
  refine ⟨fun _ hv => (Law.mem_primes.mp (hs hv)).2, ?_, hm,
    by exact_mod_cast (show 1 ≤ P by omega), hpq, hh⟩
  intro p hv
  obtain ⟨hl, hu⟩ := (Law.mem_primes.mp (hs hv)).1
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem tagged_eq (D : Scene) :
    Mellin.tagged D.S (dyadicPrimes D.Q) D.j =
    fun n => (F D.S (mark D.U) D.j n : ℂ) := by
  ext1 n
  rw [← outer_band, Mellin.tagged, F, mul_right_comm]

theorem terminal_archimedean (hw : D.Window a b B C)
    (h : ArchSpace D.x D.j k a B C) (hb : 100 ≤ b)
    (ht : Mellin.Target ℕ D.X k) :
    D.Archimedean k := by
  have hpg := ArchSpace.posP hw
  have hgap := h.gap hw hb
  have hpq : (D.P : ℝ) ≤ D.Q := by linarith
  have hH : 1 ≤ (R D.x) ^ 5 := one_le_pow₀ hw.scale
  have h₁ := dyadic_bounds hw.posP le_rfl hH hw.primes hw.massP
  have h₂ : BandBounds (dyadicPrimes D.Q) D.P D.Q ((R D.x) ^ 5) := by
    rw [← outer_band]
    exact dyadic_bounds hw.posP hpq hH (Finset.Subset.refl _) hw.massQ
  have hd : Disjoint D.S (dyadicPrimes D.Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := (Law.mem_primes.mp (hw.primes hp)).1.2
    have hu := (mem_dyadicPrimes.mp hq).1
    exact (show (p : ℝ) < 2 * D.P by exact_mod_cast hl).not_ge (hgap.trans hu)
  intro V hv t ht' l r q ψ hl hq hψ hf
  have hht := h.small hw
  have ht'' : |t| ≤ (D.X : ℝ) ^ (k : ℝ) := by rwa [Real.rpow_natCast]
  have hm := hv.volume_mul hht (by exact_mod_cast hw.posQ)
    ((h.period_lt hw).le.trans hpq) (by exact_mod_cast hw.length)
  have hi := ht h₁ h₂ hpq hd (h.q_lower hw hb) (h.q_upper hw)
    (h.p_upper hw) (h.coeff.trans h.save) (rate_ge_one h.scale k)
    (h.period_lt hw) h.period_le ht'' (hv.windows hht hl) hm q ψ hq hψ hf
  rw [tagged_eq D] at hi
  exact hi.trans h.budget

/-- Uniform in the two dyadic prime ranges and lengths at each fixed
depth and rate exponent. -/
theorem archimedean_of_target (ha : 0 < a) (hb : 100 ≤ b)
    (ht : ∀ᶠ X : ℝ in atTop, Mellin.Target ℕ X k) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k := by
  have hc : Tendsto (fun D => (D.X : ℝ)) (scenes a b B C j) atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x
  filter_upwards [window, large_x.eventually (arch_space ha B C j k),
    hc.eventually ht] with D hw h hu
  exact terminal_archimedean hw.1 (hw.2.symm ▸ h) hb (@hu)

end Chowla.Terminal
