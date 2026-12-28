/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Injection
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The squared signal-to-noise failure interval

Along the affine beam evolution, flux and total area each interpolate
linearly between any two steps. With positive total area, the squared
signal-to-noise failure criterion reduces to a convex quadratic inequality
along that interpolation. Its sublevel set is an interval of time steps.
-/

namespace LeanPool

namespace AgcBeamEvolution

public section

private theorem affine_step_weights {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i < k) :
    ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧ (j : Rat) = (1 - u) * (i : Rat) + u * (k : Rat) := by
  have hij' : (i : Rat) ≤ j := by exact_mod_cast hij
  have hjk' : (j : Rat) ≤ k := by exact_mod_cast hjk
  have hik' : (i : Rat) < k := by exact_mod_cast hik
  have hd : 0 < (k : Rat) - i := sub_pos.mpr hik'
  let u : Rat := ((j : Rat) - i) / ((k : Rat) - i)
  refine ⟨u, div_nonneg (sub_nonneg.mpr hij') (le_of_lt hd), ?_, ?_⟩
  · exact (div_le_iff₀ hd).2 (by linarith)
  · dsimp [u]
    field_simp [ne_of_gt hd]
    ring

/-- If the squared-SNR test fails at two steps of the specified evolution,
it fails at every intervening step. Positive total areas at the two
endpoints imply positivity throughout the window. -/
theorem snr_failure_between {sigma cut : Rat} (hSigma : sigma ≠ 0)
    (p : BeamParams) (s : BeamState) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (hAi : 0 < totalArea (evolve p s i)) (hAk : 0 < totalArea (evolve p s k))
    (hi : snrSq sigma (evolve p s i) < cut)
    (hk : snrSq sigma (evolve p s k) < cut) :
    snrSq sigma (evolve p s j) < cut := by
  by_cases he : i = k
  · have : j = i := by omega
    simpa only [this] using hi
  have hik : i < k := lt_of_le_of_ne (hij.trans hjk) he
  obtain ⟨u, hu, hu1, ht⟩ := affine_step_weights hij hjk hik
  have hArea : totalArea (evolve p s j) =
      (1 - u) * totalArea (evolve p s i) + u * totalArea (evolve p s k) := by
    simp only [evolve_totalArea]
    rw [ht]
    ring
  have hFlux : (evolve p s j).flux =
      (1 - u) * (evolve p s i).flux + u * (evolve p s k).flux := by
    simp only [evolve_flux]
    rw [ht]
    ring
  have hAreaPos : 0 < totalArea (evolve p s j) := by
    rw [hArea]
    by_cases hz : u = 0
    · simpa [hz] using hAi
    · have h1 := mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt hAi)
      have h2 := mul_pos (lt_of_le_of_ne hu (Ne.symm hz)) hAk
      linarith
  rw [snrSq_lt_iff hSigma hAi] at hi
  rw [snrSq_lt_iff hSigma hAk] at hk
  rw [snrSq_lt_iff hSigma hAreaPos, hFlux, hArea]
  have squareConvex : ConvexOn Rat Set.univ (fun x : Rat => x ^ 2) :=
    Even.convexOn_pow ⟨1, rfl⟩
  have first : ((evolve p s i).flux, cut * (sigma ^ 2 * totalArea (evolve p s i))) ∈
      {q : Rat × Rat | q.1 ∈ Set.univ ∧ q.1 ^ 2 < q.2} := ⟨Set.mem_univ _, hi⟩
  have last : ((evolve p s k).flux, cut * (sigma ^ 2 * totalArea (evolve p s k))) ∈
      {q : Rat × Rat | q.1 ∈ Set.univ ∧ q.1 ^ 2 < q.2} := ⟨Set.mem_univ _, hk⟩
  have mixed := squareConvex.convex_strict_epigraph first last
    (a := 1 - u) (b := u) (sub_nonneg.mpr hu1) hu (by ring)
  change _ ∧ ((1 - u) * (evolve p s i).flux + u * (evolve p s k).flux) ^ 2 <
    (1 - u) * (cut * (sigma ^ 2 * totalArea (evolve p s i))) +
      u * (cut * (sigma ^ 2 * totalArea (evolve p s k))) at mixed
  convert mixed.2 using 1
  ring

/-- With unit total area and noise, flux two passes the linear margin at
coefficient one and fails the squared-SNR cut at threshold five. -/
theorem margin_and_snr_disagree :
    let s : BeamState := ⟨1 / 2, 1 / 2, 2⟩
    0 ≤ margin 1 s ∧ snrSq 1 s < snrThreshold ^ 2 := by
  norm_num [margin, snrSq, totalArea, snrThreshold]

/-- Cleared strict-SNR margin at the affine upper bound on noise variance times area. -/
@[expose] def worstCaseMargin (cut upperBase upperStep : Rat)
    (p : BeamParams) (s : BeamState) (t : Nat) : Rat :=
  (evolve p s t).flux ^ 2 - cut * (upperBase + (t : Rat) * upperStep)

private theorem worstCaseMargin_sub (cut upperBase upperStep : Rat)
    (p : BeamParams) (s : BeamState) (i j : Nat) :
    worstCaseMargin cut upperBase upperStep p s j -
        worstCaseMargin cut upperBase upperStep p s i =
      ((j : Rat) - i) * (p.fluxStep ^ 2 * ((j : Rat) + i) +
        (2 * s.flux * p.fluxStep - cut * upperStep)) := by
  unfold worstCaseMargin
  rw [evolve_flux, evolve_flux]
  ring

private theorem worstCaseMargin_min {cut upperBase upperStep : Rat} {p : BeamParams}
    {s : BeamState} {first candidate last : Nat} (firstLe : first ≤ candidate)
    (lastLe : candidate ≤ last)
    (left : first < candidate →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate - 1))
    (right : candidate < last →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate + 1))
    {t : Nat} (htFirst : first ≤ t) (htLast : t ≤ last) :
    worstCaseMargin cut upperBase upperStep p s candidate ≤
      worstCaseMargin cut upperBase upperStep p s t := by
  let curvature := p.fluxStep ^ 2
  let bias := 2 * s.flux * p.fluxStep - cut * upperStep
  let slope (k : Nat) : Rat := curvature * ((k : Rat) + candidate) + bias
  have diff (k : Nat) : worstCaseMargin cut upperBase upperStep p s k -
        worstCaseMargin cut upperBase upperStep p s candidate =
      ((k : Rat) - candidate) * slope k :=
    worstCaseMargin_sub cut upperBase upperStep p s candidate k
  have slopeMono : Monotone slope := by
    intro x y hxy
    dsimp only [slope]
    have castOrder : (x : Rat) ≤ y := by exact_mod_cast hxy
    have scaled := mul_le_mul_of_nonneg_left
      (add_le_add_right castOrder (candidate : Rat)) (_root_.sq_nonneg p.fluxStep)
    simpa only [curvature, add_comm] using add_le_add_right scaled bias
  rcases lt_trichotomy t candidate with before | same | after
  · have prevCast : ((candidate - 1 : Nat) : Rat) - candidate = -1 := by
      rw [Nat.cast_sub (show 1 ≤ candidate by omega), Nat.cast_one]
      ring
    have leftChange := sub_nonneg.mpr (left (by omega))
    rw [diff, prevCast, neg_one_mul] at leftChange
    have slopeNonpos : slope t ≤ 0 :=
      (slopeMono (show t ≤ candidate - 1 by omega)).trans (neg_nonneg.mp leftChange)
    have delta : (t : Rat) - candidate ≤ 0 :=
      sub_nonpos.mpr (by exact_mod_cast before.le)
    exact sub_nonneg.mp (by rw [diff]; exact mul_nonneg_of_nonpos_of_nonpos delta slopeNonpos)
  · subst t
    exact le_rfl
  · have nextCast : ((candidate + 1 : Nat) : Rat) - candidate = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have rightChange := sub_nonneg.mpr (right (by omega))
    rw [diff, nextCast, one_mul] at rightChange
    have slopeNonneg : 0 ≤ slope t :=
      rightChange.trans (slopeMono (show candidate + 1 ≤ t by omega))
    have delta : 0 ≤ (t : Rat) - candidate :=
      sub_nonneg.mpr (by exact_mod_cast after.le)
    exact sub_nonneg.mp (by rw [diff]; exact mul_nonneg delta slopeNonneg)

/-- Every nonempty finite window contains a candidate satisfying the two local
margin comparisons in the robust detection criterion. -/
theorem exists_worstCaseMargin_candidate (cut upperBase upperStep : Rat)
    (p : BeamParams) (s : BeamState) {first last : Nat} (ordered : first ≤ last) :
    ∃ candidate : Nat, first ≤ candidate ∧ candidate ≤ last ∧
      (first < candidate → worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate - 1)) ∧
      (candidate < last → worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate + 1)) := by
  obtain ⟨candidate, inWindow, minimum⟩ :=
    Set.exists_min_image (Set.Icc first last) (worstCaseMargin cut upperBase upperStep p s)
      (Set.finite_Icc first last) ⟨first, le_rfl, ordered⟩
  obtain ⟨firstLe, lastLe⟩ := Set.mem_Icc.mp inWindow
  exact ⟨candidate, firstLe, lastLe, fun before => minimum _ ⟨by omega, by omega⟩,
    fun after => minimum _ ⟨by omega, by omega⟩⟩

/-- A finite window passes the strict squared-SNR cut for every eligible noise and area
at every step if and only if it passes at one candidate under the worst effective noise.
The candidate can be certified by comparing the cleared margin with each of its in-window
neighbors. The effective upper bound is affine and is attained at the candidate. -/
theorem robust_snr_window_iff {cut upperBase upperStep : Rat} {p : BeamParams} {s : BeamState}
    {first candidate last : Nat} (cutNonneg : 0 ≤ cut)
    (firstLe : first ≤ candidate) (lastLe : candidate ≤ last)
    (boundPositive : 0 < upperBase + (candidate : Rat) * upperStep)
    (left : first < candidate →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate - 1))
    (right : candidate < last →
      worstCaseMargin cut upperBase upperStep p s candidate ≤
        worstCaseMargin cut upperBase upperStep p s (candidate + 1)) :
    (∀ t : Nat, first ≤ t → t ≤ last → ∀ (noise : Rat) (actual : BeamState),
      noise ≠ 0 → 0 < totalArea actual → actual.flux = (evolve p s t).flux →
      noise ^ 2 * totalArea actual ≤ upperBase + (t : Rat) * upperStep →
      cut < snrSq noise actual) ↔
    0 < worstCaseMargin cut upperBase upperStep p s candidate := by
  constructor
  · intro uniform
    let bound := upperBase + (candidate : Rat) * upperStep
    let state : BeamState := ⟨bound / 2, bound / 2, (evolve p s candidate).flux⟩
    have area : totalArea state = bound := by
      dsimp [totalArea, state]
      ring
    have areaPositive : 0 < totalArea state := area.symm ▸ boundPositive
    have reaches : (1 : Rat) ^ 2 * totalArea state ≤ bound := by rw [area, one_pow, one_mul]
    have detected := uniform candidate firstLe lastLe 1 state one_ne_zero areaPositive rfl reaches
    have strict := (lt_snrSq_iff one_ne_zero areaPositive).mp detected
    rw [area, one_pow, one_mul] at strict
    exact sub_pos.mpr strict
  · intro positive t htFirst htLast noise actual noiseNonzero areaPositive fluxEq areaBound
    have worst := positive.trans_le (worstCaseMargin_min firstLe lastLe left right htFirst htLast)
    have strict := sub_pos.mp worst
    apply (lt_snrSq_iff noiseNonzero areaPositive).mpr
    rw [fluxEq]
    exact (mul_le_mul_of_nonneg_left areaBound cutNonneg).trans_lt strict


end

end AgcBeamEvolution

end LeanPool
