/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Pigeonhole.Schedule
public import LeanPool.OrdinaryChowla.Waves.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From unweighted decay to marked decay without a prescribed ratio

After fixing an unweighted length n, every B ≥ 2n is usable in the
exit bound. Choosing B after H therefore preserves the limit in X.
-/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Paper.Pigeonhole
open Wave Levels Levels.Harmonic Raise Law Ladder Band Real

theorem marked {A : Source} (h : PlainDecay A) (hnet : Gram.PolyNet A.system)
    (happ : SmallApprox A.system) : MarkedDecay A := by
  intro ε hε
  let δ : ℝ := min ε (1 / 1000)
  have hd : Small δ := ⟨by unfold δ; positivity, min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n, hn, hn'⟩ := h (goal δ / 4) (by positivity)
  have hk : 0 < 512 / width δ := div_pos (by norm_num) (pow_pos hd.pos _)
  obtain ⟨M, hM⟩ := raised_eventually hnet happ hd hk
  filter_upwards [hM, schedule hnet (by omega : 2 ≤ 2 * n) hd M,
    root_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0, short_eventually hnet hd.pos]
    with H hm hs hr hH hu
  obtain ⟨B, hbn, hs⟩ := hs
  have hb : 2 ≤ B := by omega
  have hB : 0 < B := by omega
  have hb' : (0 : ℝ) < B := by exact_mod_cast hB
  have ht : Tendsto (fun X : ℝ => B * X / H) atTop atTop :=
    (tendsto_id.const_mul_atTop hb').atTop_div_const (by positivity)
  obtain ⟨ρ, hρ⟩ := hu
  let Y := max (64 * (short H : ℝ)) (32 * (Erase.modulus (primes H) : ℝ))
  filter_upwards [hs, hm, eventually_ge_atTop (H * Y), eventually_gt_atTop 0,
    ht.eventually hn'] with X hx h₁ h₂ h₃ hplain
  obtain ⟨C, P, Q, ch⟩ := hx
  have h₄ : log H ^ M ≤ (↑(C * B) : ℝ) := ch.large.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right C hB)
  by_contra! hf
  have hin := change_one ch hd hb hH h₃ hr hρ (le_max_left ..) (le_max_right ..) h₂
    (fun {_ _ _} => h₁ (C * B) h₄ P (strip_of_choice ch hb)) ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hH hn hbn
    (show 0 < (B : ℝ) * X by positivity) hρ.nonempty
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  change best A.system plain (B * X / H) n 3 ≤ _ at hplain
  linarith only [hin, hle, hplain, hg]

end Chowla.Paper.Pigeonhole
