/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonQuadraticRankSeparation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteMelonJumpRank
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpInverseBracket
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathCode
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-! # Airy sheet finite rank separation -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- DOV E:close to E:mono-mono: the selected source time tends to the remote past. -/
theorem airy_sheet_source_time_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => -Real.sqrt ((k : ℝ) / (2 * x))) atTop atBot := by
  -- A positive rescaling and square root preserve divergence; negation reverses it.
  have hdiv : Tendsto (fun k : ℕ => (k : ℝ) / (2 * x)) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by positivity)).2 tendsto_natCast_atTop_atTop
  exact tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hdiv)

/-- DOV E:close to E:mono-mono: the selected time has quadratic rank `k`. -/
theorem airy_sheet_source_time_square {x : ℝ} (hx : 0 < x) (k : ℕ) :
    2 * x * (-Real.sqrt ((k : ℝ) / (2 * x))) ^ 2 = k := by
  -- Square the root and cancel the positive scale.
  rw [neg_sq, Real.sq_sqrt (by positivity)]
  have h : 2 * x ≠ 0 := by positivity
  field_simp

/-- DOV E:close, specialized at the source time from E:mono-mono. The
inverse ranks here are the indices of the supplied jump sequences. -/
theorem eventually_airy_sheet_source_inverse_separation
    (Z₁ Z Z₂ : ℕ → ℝ) {x₁ x x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx : 0 < x) (hx₂ : 0 < x₂)
    (h₁x : x₁ < x) (hxx₂ : x < x₂)
    (hmono₁ : Antitone Z₁) (hmono : Antitone Z) (hmono₂ : Antitone Z₂)
    (hZ₁ : Tendsto (fun k => Z₁ k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x₁))))
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x))))
    (hZ₂ : Tendsto (fun k => Z₂ k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x₂)))) :
    ∀ᶠ (k : ℕ) in atTop,
      strictJumpInverse Z₁ (jump_times_tendsto_atBot hx₁ hZ₁)
          (-Real.sqrt ((k : ℝ) / (2 * x))) <
        weakJumpInverse Z (jump_times_tendsto_atBot hx hZ)
          (-Real.sqrt ((k : ℝ) / (2 * x))) ∧
      strictJumpInverse Z₁ (jump_times_tendsto_atBot hx₁ hZ₁)
          (-Real.sqrt ((k : ℝ) / (2 * x))) < k ∧
      k < weakJumpInverse Z₂ (jump_times_tendsto_atBot hx₂ hZ₂)
          (-Real.sqrt ((k : ℝ) / (2 * x))) := by
  -- Pull the common remote-past tail back along the selected source times.
  have hsep := (airy_sheet_source_time_tendsto hx).eventually
    (melon_rank_separation_from_jump_asymptotics Z₁ Z Z₂ hx₁ hx hx₂
      h₁x hxx₂ hmono₁ hmono hmono₂ hZ₁ hZ hZ₂)
  filter_upwards [hsep] with k hk
  -- Replace the quadratic expression by the source rank and cast back to naturals.
  rw [airy_sheet_source_time_square hx k] at hk
  exact ⟨hk.1, by exact_mod_cast hk.2.1, by exact_mod_cast hk.2.2⟩

/-- DOV E:close to E:mono-mono: the earlier inverse rank has a full unit
of slack below the source rank. -/
theorem eventually_airy_sheet_source_inverse_unit_margin
    (Z₁ : ℕ → ℝ) {x₁ x : ℝ}
    (hx₁ : 0 < x₁) (hx : 0 < x) (h₁x : x₁ < x)
    (hmono₁ : Antitone Z₁)
    (hZ₁ : Tendsto (fun k => Z₁ k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x₁)))) :
    ∀ᶠ (k : ℕ) in atTop,
      strictJumpInverse Z₁ (jump_times_tendsto_atBot hx₁ hZ₁)
          (-Real.sqrt ((k : ℝ) / (2 * x))) + 1 < k := by
  -- The source-time square tends to infinity, so one normalized unit vanishes.
  have hsq : Tendsto (fun k : ℕ => (-Real.sqrt ((k : ℝ) / (2*x)))^2)
      atTop atTop := by
    have heq : (fun k : ℕ => (-Real.sqrt ((k : ℝ) / (2*x)))^2) =
        (fun k : ℕ => (k : ℝ) / (2*x)) := by
      funext k
      rw [neg_sq, Real.sq_sqrt (by positivity)]
    rw [heq]
    exact (tendsto_div_const_atTop_of_pos (by positivity)).2 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun k : ℕ => 1 / (-Real.sqrt ((k : ℝ) / (2*x)))^2)
      atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
  -- Add that vanishing term to the earlier normalized inverse limit.
  have hleft := (strictJumpInverse_asymptotic hx₁ hmono₁ hZ₁).comp
    (airy_sheet_source_time_tendsto hx)
  have hplus := hleft.add hinv
  have horder : 2*x₁ + 0 < 2*x := by linarith
  have hc : Tendsto (fun _ : ℕ => 2*x) atTop (𝓝 (2*x)) := tendsto_const_nhds
  filter_upwards [hplus.eventually_lt hc horder, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
  -- Multiply by the positive square and use the source-time identity.
  have ht : 0 < (-Real.sqrt ((k : ℝ) / (2*x)))^2 := by
    rw [neg_sq, Real.sq_sqrt (by positivity)]
    positivity
  dsimp only [Function.comp_def] at hk
  rw [← add_div] at hk
  have hsrc := (div_lt_iff₀ ht).mp hk
  rw [airy_sheet_source_time_square hx k] at hsrc
  exact_mod_cast hsrc

/-- DOV E:pi-tt: finite physical ranks are bracketed by the limiting jump
thresholds, using `bottomRow_path_cut_iff_jump_time` on each valid tail. -/
theorem eventually_bottomRow_path_rank_bracket
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (xy : ℕ → TimeInterval) (π : ∀ n, Path (d n) (d n + 1) (xy n))
    (t : ∀ n, jumpSimplex (d n) (xy n)) (hπ : ∀ n, HasJumpTimes (π n) (t n))
    (s : ∀ n, Set.Icc (xy n).val.1 (xy n).val.2)
    (e : ℕ → ℝ → ℝ) (he : ∀ n, StrictMono (e n))
    (z : ℕ → ℕ → ℝ) (Z : ℕ → ℝ) (u : ℝ)
    (hs : ∀ᶠ n in atTop, e n (s n).val = u)
    (hz : ∀ n j (hj : j < d n), z n j = e n ((t n).val (⟨j, hj⟩ : Fin (d n)).rev))
    (hconv : ∀ j, Tendsto (fun n => z n j) atTop (𝓝 (Z j)))
    (hZ : Tendsto Z atTop atBot) :
    ∀ᶠ n in atTop,
      (weakJumpInverse Z hZ u : ℤ) + 1 ≤ (π n).val (s n) ∧
      (π n).val (s n) ≤ (strictJumpInverse Z hZ u : ℤ) + 1 := by
  -- The endpoint bounds put every physical rank above the bottom row.
  have hbottom : ∀ n, 1 ≤ (π n).val (s n) := by
    intro n
    have h := path_value_bounds (π n) (s n)
    omega
  -- The finite cut identifies the zero-based rank on the tail where the index exists.
  have hr : ∀ j, ∀ᶠ n in atTop,
      (Int.toNat ((π n).val (s n)) - 1) ≤ j ↔ z n j ≤ u := by
    intro j
    filter_upwards [hd.eventually (eventually_gt_atTop j), hs] with n hn hsn
    have hc := bottomRow_path_cut_iff_jump_time (π n) (t n) (hπ n) ⟨j, hn⟩ (s n)
    rw [hz n j hn, ← hsn, (he n).le_iff_le]
    rw [← hc]
    change Int.toNat ((π n).val (s n)) - 1 ≤ j ↔
      (π n).val (s n) ≤ (j : ℤ) + 1
    have hnrank : (Int.toNat ((π n).val (s n)) : ℤ) = (π n).val (s n) :=
      Int.toNat_of_nonneg (by have := hbottom n; omega)
    omega
  -- Apply the abstract weak/strict threshold bracket and restore the unit shift.
  have hw : ∃ j, Z j ≤ u := by
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hZ.eventually_le_atBot u)
    exact ⟨j, hj j le_rfl⟩
  have ht : ∃ j, Z j < u := by
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hZ.eventually_lt_atBot u)
    exact ⟨j, hj j le_rfl⟩
  have hb := eventually_inverse_jump_bracket z Z
    (fun n => Int.toNat ((π n).val (s n)) - 1) u hconv hr hw ht
  filter_upwards [hb] with n hn
  have hnrank : (Int.toNat ((π n).val (s n)) : ℤ) = (π n).val (s n) :=
    Int.toNat_of_nonneg (by have := hbottom n; omega)
  change Nat.find hw ≤ _ ∧ _ ≤ Nat.find ht at hn
  change (Nat.find hw : ℤ) + 1 ≤ _ ∧ _ ≤ (Nat.find ht : ℤ) + 1
  have hl : (Nat.find hw : ℤ) ≤ (Int.toNat ((π n).val (s n)) - 1 : ℕ) := by
    exact_mod_cast hn.1
  have hu : ((Int.toNat ((π n).val (s n)) - 1 : ℕ) : ℤ) ≤ Nat.find ht := by
    exact_mod_cast hn.2
  have := hbottom n
  omega

/-- DOV E:mono-mono: three finite paths inherit the strict rank separation
from E:close at the selected source time, under convergence of their actual
clock-rescaled jump times. -/
theorem eventually_airy_sheet_finite_rank_separation
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (xy : Fin 3 → ℕ → TimeInterval)
    (π : ∀ i n, Path (d n) (d n + 1) (xy i n))
    (t : ∀ i n, jumpSimplex (d n) (xy i n))
    (hπ : ∀ i n, HasJumpTimes (π i n) (t i n))
    (e : Fin 3 → ℕ → ℝ → ℝ) (he : ∀ i n, StrictMono (e i n))
    (z : Fin 3 → ℕ → ℕ → ℝ) (Z : Fin 3 → ℕ → ℝ) (x : Fin 3 → ℝ)
    (hx : ∀ i, 0 < x i) (h01 : x 0 < x 1) (h12 : x 1 < x 2)
    (hmono : ∀ i, Antitone (Z i))
    (hasym : ∀ i, Tendsto (fun k => Z i k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x i))))
    (hs : ∀ᶠ (k : ℕ) in atTop, ∀ᶠ n in atTop,
      ∃ s : ∀ i, Set.Icc (xy i n).val.1 (xy i n).val.2,
        ∀ i, e i n (s i).val = -Real.sqrt ((k : ℝ) / (2 * x 1)))
    (hz : ∀ i n j (hj : j < d n),
      z i n j = e i n ((t i n).val (⟨j, hj⟩ : Fin (d n)).rev))
    (hconv : ∀ i j, Tendsto (fun n => z i n j) atTop (𝓝 (Z i j))) :
    ∀ᶠ (k : ℕ) in atTop, ∀ᶠ n in atTop,
      ∃ s : ∀ i, Set.Icc (xy i n).val.1 (xy i n).val.2,
        (∀ i, e i n (s i).val = -Real.sqrt ((k : ℝ) / (2 * x 1))) ∧
        (π 0 n).val (s 0) < (π 1 n).val (s 1) ∧
        (π 0 n).val (s 0) < (k : ℤ) ∧
        (k : ℤ) < (π 2 n).val (s 2) := by
  classical
  -- The inverse asymptotics supply a unit margin and the quadratic separation.
  have hm := eventually_airy_sheet_source_inverse_unit_margin (Z 0)
    (hx 0) (hx 1) h01 (hmono 0) (hasym 0)
  have hsep := eventually_airy_sheet_source_inverse_separation (Z 0) (Z 1) (Z 2)
    (hx 0) (hx 1) (hx 2) h01 h12 (hmono 0) (hmono 1) (hmono 2)
    (hasym 0) (hasym 1) (hasym 2)
  filter_upwards [hm, hsep, hs] with k hmargin hseparation hexists
  -- Select actual observations where they exist; elsewhere use the interval endpoint.
  let s : ∀ n i, Set.Icc (xy i n).val.1 (xy i n).val.2 := fun n =>
    if h : ∃ s : ∀ i, Set.Icc (xy i n).val.1 (xy i n).val.2,
        ∀ i, e i n (s i).val = -Real.sqrt ((k : ℝ) / (2 * x 1)) then
      Classical.choose h
    else fun i => ⟨(xy i n).val.1, le_rfl, (xy i n).property⟩
  have hstime : ∀ᶠ n in atTop, ∀ i,
      e i n (s n i).val = -Real.sqrt ((k : ℝ) / (2 * x 1)) := by
    filter_upwards [hexists] with n hn
    simp only [s, dite_eq_left hn]
    exact Classical.choose_spec hn
  -- Intersect the three finite tails at this common observation time.
  have hb : ∀ i, ∀ᶠ n in atTop,
      (weakJumpInverse (Z i) (jump_times_tendsto_atBot (hx i) (hasym i))
        (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) + 1 ≤ (π i n).val (s n i) ∧
      (π i n).val (s n i) ≤
        (strictJumpInverse (Z i) (jump_times_tendsto_atBot (hx i) (hasym i))
          (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) + 1 := by
    intro i
    exact eventually_bottomRow_path_rank_bracket d hd (xy i) (π i) (t i) (hπ i)
      (fun n => s n i) (e i) (he i) (z i) (Z i) _
      (hstime.mono fun _ hn => hn i) (hz i) (hconv i)
      (jump_times_tendsto_atBot (hx i) (hasym i))
  filter_upwards [hb 0, hb 1, hb 2, hstime] with n hleft hmid hright hsn
  refine ⟨s n, hsn, ?_⟩
  -- Restore physical row numbers and shift the accepted central comparison.
  have hma : (strictJumpInverse (Z 0) (jump_times_tendsto_atBot (hx 0) (hasym 0))
      (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) + 1 <
      (weakJumpInverse (Z 1) (jump_times_tendsto_atBot (hx 1) (hasym 1))
        (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) + 1 := by
    have hbase : (strictJumpInverse (Z 0)
        (jump_times_tendsto_atBot (hx 0) (hasym 0))
        (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) <
      (weakJumpInverse (Z 1) (jump_times_tendsto_atBot (hx 1) (hasym 1))
        (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) := by
      exact_mod_cast hseparation.1
    omega
  have hmb : (strictJumpInverse (Z 0) (jump_times_tendsto_atBot (hx 0) (hasym 0))
      (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) + 1 < (k : ℤ) := by
    exact_mod_cast hmargin
  have hmc : (k : ℤ) < (weakJumpInverse (Z 2)
      (jump_times_tendsto_atBot (hx 2) (hasym 2))
      (-Real.sqrt ((k : ℝ) / (2 * x 1))) : ℤ) := by
    exact_mod_cast hseparation.2.2
  omega

end PathLaws.DL
