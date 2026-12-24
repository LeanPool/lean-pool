/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Budget
public import LeanPool.OrdinaryChowla.Gram.Schedule
public import LeanPool.OrdinaryChowla.Waves.Plain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniformity over the auxiliary bands -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Real

variable {W : Waves} {D H B C L : ℕ} {P Q : Finset ℕ} {κ X δ : ℝ}

theorem Strip.all_lt (s : Strip D H P δ κ) (h : 1 ≤ root H) (hd : Small δ)
    (p : ℕ) (hp : p ∈ P) : p < H := by
  have h₂ : (2 : ℝ) ^ width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd.width_one
  have h₁ := (s.range p hp).2.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg D))
  have h₃ : p < 2 * D := by rw [mul_comm] at h₁; exact_mod_cast h₁
  exact h₃.trans_le (s.twice h)

theorem strips_eventually (hd : Small δ) (κ : ℝ) (hH : 0 < H) (h : 1 ≤ root H) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, ∀ P : Finset ℕ, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D ^ 2 ≤ exp (-z δ) := by
  classical
  let s := Iic H
  have haux : ∀ᶠ X : ℝ in atTop, ∀ D ∈ s, ∀ P ∈ s.powerset, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D ^ 2 ≤ exp (-z δ) := by
    refine (eventually_all_finset s).mpr fun D _ =>
      (eventually_all_finset s.powerset).mpr fun P _ => ?_
    by_cases hy : Strip D H P δ κ
    · exact (strip_drift hy hd hH _ (exp_pos _)).mono fun X hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hy h').elim
  filter_upwards [haux] with X hx
  intro D P hs
  have ht := hs.twice h
  exact hx D (mem_Iic.mpr (by omega)) P
    (mem_powerset.mpr fun p hp => mem_Iic.mpr (hs.all_lt h hd p hp).le) hs

theorem raised_eventually (hnet : Gram.PolyNet W) (happ : SmallApprox W)
    (hd : Small δ) (hk : 0 < κ) :
    ∃ M : ℕ, ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∀ D : ℕ, log H ^ M ≤ (D : ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
        Raised W P X (D * X) H (D * H) (width δ) (z δ) := by
  obtain ⟨L, hL⟩ := happ δ hd κ hk
  obtain ⟨A, hA⟩ := hnet.cover (exp (-z δ)) (exp_pos _)
  refine ⟨max L (degree A), ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hlog.atTop_mul_const (by positivity : 0 < exp (-z δ) ^ 2)
  filter_upwards [hA, hL, root_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 4,
    hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (8 * κ), he.eventually_ge_atTop 9]
    with H ha hl hr hH h₁ h₂ h₃
  filter_upwards [strips_eventually hd κ (by omega : 0 < H) hr] with X hx
  intro D hD P s
  obtain ⟨hv, hg⟩ := hx D P s
  have hc := strip_budget s hd hr hH h₁ h₂
    ((pow_le_pow_right₀ h₁ (le_max_right L (degree A))).trans hD) h₃ hg
  have hf : Approximation W P (D * H) (exp (-z δ)) := hl D
    ((pow_le_pow_right₀ h₁ (le_max_left L (degree A))).trans hD) P s
  intro r k a
  exact hv.raised hnet.relative hc ha hf

theorem strip_of_choice (ch : Gram.Choice W B H X δ L κ C P Q) (hb : 2 ≤ B) :
    Strip (C * B) H P δ κ := by
  have := ch.base
  exact ⟨Nat.mul_pos (by omega) (by omega), ch.prime, ch.nonempty, ch.range, ch.coprime,
    ch.small, ch.count, ch.dense, ch.cap⟩

theorem change_one (ch : Gram.Choice W B H X δ L κ C P Q)
    (hd : Small δ) (hb : 2 ≤ B) (hH : 0 < H) (hX : 0 < X) (h : 4 ≤ root H)
    {ρ Y : ℝ} (hs : ShortData W H (short H) δ (root H) ρ)
    (hY : 64 * (short H : ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H) : ℝ) ≤ Y)
    (hxy : (H : ℝ) * Y ≤ X)
    (hr : Raised W P X ((C * B : ℕ) * X) H ((C * B) * H) (width δ) (z δ)) :
    δ ≤ best W (weighted H) X H 1 →
      goal δ ≤ best W (weighted H) (B * X) (B * H) (target 1 δ) := by
  have hc := ch.base
  have hB : 0 < B := by omega
  have hC : 0 < C := by omega
  have st := strip_of_choice ch hb
  have hroot : 1 ≤ root H := by linarith
  have h₁ := Edge.of_band ch.prime ch.nonempty hX hH st.pos rfl rfl
    (width_nonneg δ) hd.width_one (fun p hp =>
      ⟨by exact_mod_cast (ch.range p hp).1.le, (ch.range p hp).2.le⟩)
  have h₂ := Edge.of_band ch.prime' ch.nonempty' (by positivity : 0 < (B : ℝ) * X)
    (by positivity : 0 < B * H) hC
    (show (↑(C * B) : ℝ) * X = C * (B * X) by push_cast; ring)
    (show (C * B) * H = C * (B * H) by ring) (width_nonneg δ) hd.width_one
    (fun p hp => ⟨by exact_mod_cast (ch.range' p hp).1.le, (ch.range' p hp).2.le⟩)
  have htw : (2 : ℝ) ^ width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd.width_one
  have hup (p : ℕ) (hp : p ∈ P) : p * short H ≤ H := by
    have h₃ := (ch.range p hp).2.le.trans
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : (p : ℝ) ≤ root H := h₃.trans
      (by rw [mul_comm]; simpa only [root, Nat.cast_mul, Nat.cast_ofNat] using ch.small)
    exact_mod_cast (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)).trans (short_le h)
  have hq' (q : ℕ) (hq : q ∈ Q) : q < H := by
    have h₃ := (ch.range' q hq).2.trans_le
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : q < 2 * C := by rw [mul_comm] at h₃; exact_mod_cast h₃
    exact h₄.trans_le ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right C hB)).trans
      (st.twice hroot))
  have hD : Ladder.Inputs W (weighted H) P Q X (B * X) ((C * B : ℕ) * X) H (B * H)
      ((C * B) * H) δ (goal δ) :=
    ⟨h₁, h₂, ch.separate, fun p hp => weighted_sign (ch.prime p hp) (st.all_lt hroot hd p hp),
     fun q hq => weighted_sign (ch.prime' q hq) (hq' q hq), hd, hH, by positivity, le_rfl,
     hs.bound ch.prime ch.nonempty hup hxy hY hq, ch.remove, ch.cross₁, ch.cross₂, hr⟩
  exact hD.change le_rfl (by norm_num)

theorem change (hθ : Theta) {A : Source} (hnet : Gram.PolyNet A.system)
    (happ : SmallApprox A.system) : Change A := by
  intro δ hd B hb
  have hB : 0 < B := by omega
  have hk : 0 < 512 / width δ := div_pos (by norm_num) (pow_pos hd.pos _)
  obtain ⟨M, hM⟩ := raised_eventually hnet happ hd hk
  filter_upwards [hM, Gram.schedule_explicit hθ hnet hb hd M,
    root_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0, short_eventually hnet hd.pos]
    with H hm hs hr hH hu
  obtain ⟨ρ, hρ⟩ := hu
  refine ⟨hρ.nonempty, ?_⟩
  let Y := max (64 * (short H : ℝ)) (32 * (Erase.modulus (primes H) : ℝ))
  filter_upwards [hs, hm, eventually_ge_atTop (H * Y), eventually_gt_atTop 0] with X hx h₁ h₂ h₃
  obtain ⟨C, P, Q, ch⟩ := hx
  have h₄ : log H ^ M ≤ (↑(C * B) : ℝ) := ch.large.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right C hB)
  refine change_one ch hd hb hH h₃ hr hρ (le_max_left ..) (le_max_right ..) h₂ ?_
  intro s k a
  exact h₁ (C * B) h₄ P (strip_of_choice ch hb)

end Chowla.Wave
