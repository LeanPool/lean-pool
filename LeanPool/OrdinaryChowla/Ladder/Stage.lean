/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Spacing
public import LeanPool.OrdinaryChowla.Ladder.Start
public import LeanPool.OrdinaryChowla.Ladder.Step
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

/-! # Applying the single-step estimate to two fixed exterior marks -/

@[expose] public section
noncomputable section

/-! ## Selecting the integer block lengths

In the backward construction we take the integer target
(log₂ T rounded down)^15. The actual aligned lengths, constructed
forwards, lie in the upper half of each target interval.
-/

section

open Filter

namespace Chowla.Ladder

/-- Integer spacing inequalities for an actual change H → 2^ℓ H. -/
structure Gap (H ℓ : ℕ) : Prop where
  lower : H ≤ (2 * ℓ) ^ 15
  upper : ℓ ^ 15 ≤ 2 * H

theorem Gap.bounds {H ℓ : ℕ} (g : Gap H ℓ) :
    (H : ℝ) ^ (1 / 15 : ℝ) / 2 ≤ ℓ ∧ (ℓ : ℝ) ≤ 3 * (H : ℝ) ^ (1 / 15 : ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ 15) ^ (1 / 15 : ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  constructor
  · have hh : (H : ℝ) ≤ (2 * (ℓ : ℝ)) ^ 15 := by exact_mod_cast g.lower
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hh (by norm_num : (0 : ℝ) ≤ 1 / 15)
    rw [hpow _ (by positivity)] at hle
    linarith
  · have hh : (ℓ : ℝ) ^ 15 ≤ 2 * (H : ℝ) := by exact_mod_cast g.upper
    have hle := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0 : ℝ) ≤ 1 / 15)
    rw [hpow _ (by positivity), Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)] at hle
    have ht : (2 : ℝ) ^ (1 / 15 : ℝ) ≤ 3 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 15 : ℝ) ≤ 1)) ?_
      norm_num
    exact hle.trans (mul_le_mul_of_nonneg_right ht (by positivity))

/-- Reachability from `H₀` by successive admissible dyadic increases. -/
inductive Route (H₀ : ℕ) : ℕ → Prop
  | start : Route H₀ H₀
  | extend {H ℓ : ℕ} (before : Route H₀ H) (gap : Gap H ℓ) : Route H₀ (2 ^ ℓ * H)

theorem Route.mono {H₀ H : ℕ} (r : Route H₀ H) : H₀ ≤ H := by
  induction r with
  | start => exact le_rfl
  | extend r g ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem large_log_power :
    ∀ᶠ q : ℕ in atTop, 4 * q ^ 30 ≤ 2 ^ q := by
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 30
    (by norm_num : (1 : ℝ) < 2)).def (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [ho] with q h
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q : 0 ≤ (q : ℝ)) 30),
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at h
  have hh : (4 : ℝ) * q ^ 30 ≤ 2 ^ q := by linarith
  exact_mod_cast hh

private theorem last_step {q H T : ℕ} (hq : q = Nat.log 2 T)
    (hT : 0 < T) (hH : 0 < H)
    (hsmall : 4 * q ^ 30 ≤ 2 ^ q) (hh : H ≤ q ^ 15) (hh' : q ^ 15 < 2 * H) :
    ∃ ℓ : ℕ, Gap H ℓ ∧ 2 ^ ℓ * H ≤ T ∧ T < 2 * (2 ^ ℓ * H) := by
  have hp : 2 ^ q ≤ T := by rw [hq]; exact Nat.pow_log_le_self 2 hT.ne'
  have hm : 4 * H ^ 2 ≤ T := by
    have hq' : H ^ 2 ≤ q ^ 30 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hh 2
    exact (Nat.mul_le_mul_left 4 hq').trans (hsmall.trans hp)
  have hle : H ≤ T := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) H]
  let ℓ := Nat.log 2 (T / H)
  have hpos := Nat.div_pos hle hH
  have hu : 2 ^ ℓ * H ≤ T :=
    (Nat.le_div_iff_mul_le hH).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hl : T < 2 * (2 ^ ℓ * H) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T / H)
    convert (Nat.div_lt_iff_lt_mul hH).mp ht using 1
    dsimp [ℓ]
    ring
  have hℓ : ℓ ≤ q := by
    rw [hq]
    exact Nat.log_mono_right (Nat.div_le_self T H)
  have hqℓ : q < 2 * ℓ := by
    have hpow : T < 2 ^ (2 * ℓ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le T)
      calc
        _ = T ^ 2 := by ring
        _ < (2 * (2 ^ ℓ * H)) ^ 2 := Nat.pow_lt_pow_left hl (by decide)
        _ = 2 ^ (2 * ℓ) * (4 * H ^ 2) := by rw [mul_comm 2 ℓ, pow_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    rw [hq]
    exact Nat.log_lt_of_lt_pow hT.ne' hpow
  exact ⟨ℓ, ⟨hh.trans (Nat.pow_le_pow_left hqℓ.le 15),
    (Nat.pow_le_pow_left hℓ 15).trans hh'.le⟩, hu, hl⟩

/-- Every sufficiently large target admits an actual finite sequence
starting below the original input length. The lower cutoff A is arbitrary
and stays independent of the number of steps. -/
theorem route_to_target {A h : ℕ} (ha : 1 ≤ A) (hh : 2 ^ A ≤ h)
    (hg : ∀ q ≥ A, 4 * q ^ 30 ≤ 2 ^ q) (T : ℕ) (ht : A ≤ T) :
    ∃ H₀ H : ℕ, A ≤ H₀ ∧ H₀ ≤ h ∧ Route H₀ H ∧ H ≤ T ∧ T < 2 * H := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hle : T ≤ h
    · exact ⟨T, T, ht, hle, .start, le_rfl, by omega⟩
    let q := Nat.log 2 T
    have hq : A ≤ q := Nat.le_log_of_pow_le (by decide) (hh.trans (by omega))
    have hq' : 0 < q := by omega
    have hsmall := hg q hq
    have hT : 0 < T := by omega
    have ht' : A ≤ q ^ 15 := hq.trans (Nat.le_self_pow (by decide) _)
    have hprev : q ^ 15 < T := by
      have hp : 2 ^ q ≤ T := Nat.pow_log_le_self 2 hT.ne'
      have hval : q ^ 15 ≤ q ^ 30 := Nat.pow_le_pow_right hq' (by decide)
      omega
    obtain ⟨H₀, H, h₁, h₂, r, h₃, h₄⟩ := ih _ hprev ht'
    have hH := ha.trans (h₁.trans r.mono)
    obtain ⟨ℓ, g, hu, hl⟩ := last_step rfl hT hH hsmall h₃ h₄
    exact ⟨H₀, 2 ^ ℓ * H, h₁, h₂, .extend r g, hu, hl⟩

end Chowla.Ladder

end

/-! ## The powers of two for a simultaneous pair of bands -/

section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The index lies between the two prescribed powers of the stage length. -/
def Index (H k : ℕ) : Prop :=
  (H : ℝ) ^ (29 / 400 : ℝ) ≤ k ∧ (k : ℝ) ≤ (H : ℝ) ^ (19 / 240 : ℝ)

/-- Upper bound for an admissible index with one unit of slack. -/
def fence (H : ℕ) : ℝ := (H : ℝ) ^ (19 / 240 : ℝ) + 1

/-- Prime bands with half-open endpoints. -/
structure Narrow (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  range : ∀ p ∈ P, (2 : ℝ) ^ k ≤ p ∧ (p : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ ξ

variable {H k ℓ T : ℕ} {X Y ξ : ℝ} {P Q : Finset ℕ}

theorem Narrow.edge (hp : Narrow P k ξ) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P X ((2 : ℝ) ^ k * X) H (2 ^ k * H) ξ := by
  refine Edge.of_band (B := 2 ^ k) hp.prime hp.nonempty hx hh (by positivity)
    (by push_cast; rfl) rfl hξ hξ' ?_
  intro p hm
  push_cast
  exact ⟨(hp.range p hm).1, (hp.range p hm).2.le⟩

theorem Narrow.shifted_edge (hp : Narrow P (k - ℓ) ξ) (hl : ℓ ≤ k) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P ((2 : ℝ) ^ ℓ * X) ((2 : ℝ) ^ k * X) (2 ^ ℓ * H) (2 ^ k * H) ξ := by
  have h := hp.edge (X := (2 : ℝ) ^ ℓ * X) (H := 2 ^ ℓ * H) (by positivity) (by positivity) hξ hξ'
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hl] at h
  exact h

theorem Narrow.upper (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    (p : ℝ) < 2 ^ (k + 1) := by
  rw [pow_succ]
  refine (hp.range _ hm).2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ

theorem Narrow.disjoint (hp : Narrow P k ξ) (hq : Narrow Q (k - ℓ) ξ)
    (hl : ℓ ≤ k) (hl' : 0 < ℓ) (hξ : ξ ≤ 1) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k - ℓ + 1 ≤ k)
  exact (hq.upper hξ h₂).not_ge (hh.trans (hp.range p h₁).1)

theorem Narrow.log_lt (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    Real.log p < (k : ℝ) + 1 := by
  have hp' := (hp.prime p hm).pos
  have h := Real.log_lt_log (by positivity) (hp.upper hξ hm)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  exact h.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))

theorem Index.fence_bound (hi : Index H k) (ht : H ≤ T) :
    (k : ℝ) + 1 ≤ fence T := by
  exact add_le_add_left (hi.2.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast ht : (H : ℝ) ≤ T) (by norm_num))) 1

theorem Index.log_upper (hi : Index H k) (hh : 0 < H) :
    Real.log ((2 : ℝ) ^ k) ≤ (H : ℝ) ^ (1 / 10 : ℝ) := by
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) <
      2)])).trans
    (hi.2.trans <| Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by norm_num))

/-- Sufficiently large H separates the two bands and puts the first
dyadic endpoint in the interval of §A.5. -/
theorem index_eventually :
    ∀ᶠ H : ℕ in atTop, ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
      ℓ < k ∧ (H : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log ((2 : ℝ) ^ k) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 29 / 400 - 1 / 15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hs.eventually_gt_atTop 3] with H hh h
  intro k ℓ hi g
  change 3 < (H : ℝ) ^ (29 / 400 - 1 / 15 : ℝ) at h
  have hlarge : 3 * (H : ℝ) ^ (1 / 15 : ℝ) < (k : ℝ) := by
    apply lt_of_lt_of_le _ hi.1
    have hb := mul_lt_mul_of_pos_right h (by positivity : 0 < (H : ℝ) ^ (1 / 15 : ℝ))
    rw [← Real.rpow_add (by positivity), sub_add_cancel] at hb
    exact hb
  constructor
  · exact_mod_cast (g.bounds.2.trans_lt hlarge)
  · have hlog : 1 / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh : (1 : ℝ) ≤ H)
      (by norm_num : (1 / 20 : ℝ) ≤ 1 / 15)
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

/-- The small dyadic bands lie below every fixed positive power of
log X when the target length is at most 2R^12, R = log log X. -/
theorem fence_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ T : ℕ, (T : ℝ) ≤ 2 * R ^ 12 → fence T < a * R := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
    (gt_mem_nhds (by positivity : 0 < a / 3))
  filter_upwards [ht, eventually_ge_atTop 1] with R hR hpos
  intro T hT
  have hp : 0 < R := by linarith
  have h₁ : (T : ℝ) ^ (19 / 240 : ℝ) ≤ 2 * R ^ (19 / 20 : ℝ) := by
    refine le_trans (Real.rpow_le_rpow (by positivity) hT (by norm_num : (0 : ℝ) ≤ 19 / 240)) ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hp.le]
    have he : ((12 : ℕ) : ℝ) * (19 / 240 : ℝ) = 19 / 20 := by norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (19 / 240 : ℝ) ≤ 1)
  have h₂ : R ^ (19 / 20 : ℝ) < a / 3 * R := by
    have hb := mul_lt_mul_of_pos_right hR hp
    rw [← Real.rpow_add_one hp.ne', show -(1 / 20 : ℝ) + 1 = 19 / 20 by norm_num] at hb
    exact hb
  have h₃ := Real.one_le_rpow hpos (by norm_num : (0 : ℝ) ≤ 19 / 20)
  unfold fence
  linarith

end Chowla.Ladder

end

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The selected band exhausts the prescribed half-open range. -/
def Full (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (2 : ℝ) ^ k ≤ p → (p : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ ξ → p ∈ P

/-- The estimate of §A.3 at a prescribed pair of lower lengths. -/
def Selector (W : Waves) (Z : ℝ) (H ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Word, NormBound f →
    ∃ (k : ℕ) (P Q : Finset ℕ) (ε : ℝ), Index H k ∧
      Narrow P k (width δ) ∧ Full P k (width δ) ∧ Narrow Q (k - ℓ) (width δ) ∧
      ε ≤ goal δ ∧ Removes W f P Z H ε ∧ Removes W f Q Z H ε ∧
      Removes W f P ((2 : ℝ) ^ ℓ * Z) (2 ^ ℓ * H) ε

/-- The estimate of §A.5 for the first dyadic endpoint. -/
def RaiseAt (W : Waves) (Z : ℝ) (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), Index H k → Narrow P k (width δ) → Full P k (width δ) →
    (H : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log ((2 : ℝ) ^ k) →
    Real.log ((2 : ℝ) ^ k) ≤ (H : ℝ) ^ (1 / 10 : ℝ) →
    (2 : ℝ) ^ k ≤ Real.sqrt (Real.log Z) → goal δ ≤ width δ → width δ ≤ 1 →
    Raised W P Z ((2 : ℝ) ^ k * Z) H (2 ^ k * H) (width δ) (z δ)

/-- The size assumptions keep both sets disjoint from every dyadic
prime used below the target T. -/
structure Exterior (A B : Finset ℕ) (T : ℕ) : Prop where
  first : ∀ p ∈ A, Nat.Prime p
  second : ∀ q ∈ B, Nat.Prime q
  separate : Disjoint A B
  mass₁ : 2 ≤ mass A
  mass₂ : 2 ≤ mass B
  large₁ : ∀ p ∈ A, fence T ≤ Real.log p
  large₂ : ∀ p ∈ B, fence T ≤ Real.log p

variable {W : Waves} {A B P : Finset ℕ} {Z c δ s : ℝ} {H T ℓ k : ℕ}

theorem Exterior.norm (e : Exterior A B T) :
    NormBound (fixed A B) := fixed_norm e.first e.second e.separate e.mass₁ e.mass₂

theorem Exterior.sign (e : Exterior A B T) (hn : Narrow P k (width δ))
    (hδ : Small δ) (hk : (k : ℝ) + 1 ≤ fence T) :
    ∀ p ∈ P, ∀ n, fixed A B (p * n) = -fixed A B n := by
  intro p hp n
  have hlt := (hn.log_lt hδ.width_one hp).trans_le hk
  exact fixed_sign (hn.prime p hp) e.first e.second
    (fun h => hlt.not_ge (e.large₁ p h)) (fun h => hlt.not_ge (e.large₂ p h)) n

/-- Conditions that depend on H alone, supplied uniformly on a tail. -/
structure Usable (c : ℝ) (H : ℕ) : Prop where
  ready : Ready c H
  pos : 0 < H
  index : ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
    ℓ < k ∧ (H : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log ((2 : ℝ) ^ k)

theorem usable_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Usable c H := by
  filter_upwards [always_ready hc hc', eventually_gt_atTop 0, index_eventually] with H h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

theorem band_below_sqrt (hi : Index H k) (ht : H ≤ T)
    (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2) :
    (2 : ℝ) ^ k ≤ Real.sqrt (Real.log Z) := by
  have hp := Real.log_pos hz
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hp.le, Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [hi.fence_bound ht, mul_le_of_le_one_right (Nat.cast_nonneg k) h₂]

/-- The actual length and center both multiply by 2^ℓ. The same marked
function survives this move without any additional error. -/
theorem one_change (e : Exterior A B T) (hu : Usable c H) (ht : H ≤ T)
    (g : Gap H ℓ) (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2)
    (sel : Selector W Z H ℓ (threshold c H)) (raise : RaiseAt W Z H (threshold c H))
    (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : threshold c H ≤ best W (fixed A B) Z H s) :
    threshold c (2 ^ ℓ * H) ≤
      best W (fixed A B) ((2 : ℝ) ^ ℓ * Z) (2 ^ ℓ * H) (target s (threshold c H)) := by
  obtain ⟨k, P, Q, ε, hi, hp, hfull, hq, he, h₁, h₂, h₃⟩ := sel (fixed A B) e.norm
  have hd := hu.ready.small
  have hh := hu.pos
  have hx : 0 < Z := by linarith
  have hℓ : 0 < ℓ := by
    by_contra! hz
    have h := g.lower
    simp [show ℓ = 0 by omega] at h
    omega
  obtain ⟨hl, hlow⟩ := hu.index k ℓ hi g
  have hk := hi.fence_bound ht
  have hk' : (↑(k - ℓ) : ℝ) + 1 ≤ fence T :=
    le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k ℓ)) 1) hk
  have D : Inputs W (fixed A B) P Q Z ((2 : ℝ) ^ ℓ * Z) ((2 : ℝ) ^ k * Z)
      H (2 ^ ℓ * H) (2 ^ k * H) (threshold c H) ε :=
    ⟨hp.edge hx hh (width_nonneg _) hd.width_one,
      hq.shifted_edge hl.le hx hh (width_nonneg _) hd.width_one,
      hp.disjoint hq hl.le hℓ hd.width_one, e.sign hp hd hk, e.sign hq hd hk',
      hd, hh, by positivity, he, e.norm.local hd.pos W P Z H, h₁, h₂, h₃,
      raise k P hi hp hfull hlow (hi.log_upper hh) (band_below_sqrt hi ht hz hf)
        hd.goal_le_width hd.width_one⟩
  exact (hu.ready.next ℓ g.lower).trans (D.change hs hs' hstart)

end Chowla.Ladder
