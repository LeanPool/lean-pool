/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedEnergyPattern

/-! Exact three-cycle seed from (B4), in the path-oriented edge convention. -/

@[expose] public section

open Matrix

namespace C109AnchorSeed

open C109CycleReduction C109IsolatedRates C109IsolatedIncidence
open C109IsolatedKernel C109IsolatedStationary C109IsolatedEnergyPattern

/-- Order of the three anchor channels and two path channels in the five-channel seed. -/
def labels : Fin 5 → Control 0 := ![a,b,c,path 0,path 1]

/-- The saved normalized entries for the literal three-cycle seed. -/
def seedEntries : Matrix (Fin 5) (Fin 5) ℚ :=
  !![-30476/1305,-7619/435,-7619/290,-15238/435,-7619/435;
     4411/1305,27268/435,-7619/290,-15238/435,-7619/435;
     14837/3132,-5614/261,12431/696,12431/522,12431/1044;
     2807/2088,-2005/174,3609/464,26867/348,-42907/696;
     2807/2088,-2005/174,3609/464,-42907/348,96641/696]

private theorem first_cycle_matrix :
    kernelRows 0 * cycleColumns 0 = !![-107/76,-1;-27/152,3/2] := by
  rw [kernel_cycle_product]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Astar, Bstar, tauTotal, tau, chordForward, returnA, returnB, d, eps]
  change (∑ i : Fin 2, (1 / 2 : ℝ) ^ i.val) = _
  rw [Fin.sum_univ_two]
  norm_num

private theorem first_inverse :
    K 0 = !![-19/29,-38/87;-9/116,107/174] := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![-19/29,-38/87;-9/116,107/174]
  let M : Matrix (Fin 2) (Fin 2) ℝ := kernelRows 0 * cycleColumns 0
  have hR : R * M = 1 := by
    dsimp only [M,R]
    rw [first_cycle_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  change M⁻¹ = R
  calc
    M⁻¹ = (R * M) * M⁻¹ := by rw [hR, Matrix.one_mul]
    _ = R := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        (ne_of_lt (cycle_product_det_neg 0))), Matrix.mul_one]

private theorem first_mass : totalMass 0 = 401 / 192 := by
  change 1 + (∑ i : Fin 3, mass 0 i.val) = _
  rw [Fin.sum_univ_three]
  norm_num [mass, d, eps, pathCurrent]

private theorem first_currents (i : Fin 5) :
    current 0 (labels i) = ![-5/401,5/401,-3/401,-2/401,-2/401] i := by
  obtain ⟨hA,hB,hC,hP⟩ := current_values 0
  have hm := first_mass
  fin_cases i <;>
    norm_num [current, labels, hm, hA, hB, hC, hP, chordCurrent, pathCurrent, d]

private theorem first_potentials (i : Fin 5) :
    edgePotential 0 (labels i) = ![3,1,-2,-1,-1] i := by
  fin_cases i <;> norm_num [labels, edgePotential]

private theorem first_transfer (i j : Fin 5) :
    transfer 0 (labels i) (labels j) =
      !![76/87,19/87,-19/29,-38/87,-19/87;
         11/87,68/87,19/29,38/87,19/87;
         -37/348,14/87,31/116,31/174,31/348;
         -7/348,5/87,9/116,67/174,-107/348;
         -7/348,5/87,9/116,-107/174,241/348] i j := by
  have hproj := (isolated_projection 0).2
  change 1 - transfer 0 = cycleColumns 0 * K 0 * kernelRows 0 at hproj
  have hT : transfer 0 = 1 - cycleColumns 0 * K 0 * kernelRows 0 := by
    rw [← hproj, sub_sub_cancel]
  rw [hT, first_inverse]
  fin_cases i <;> fin_cases j <;>
    norm_num [labels, cycleColumns, cycle, kernelRows, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Astar, Bstar, d, eps, chordForward, returnA, returnB, tau]

/-- The literal seed, normalized by its actual currents and potentials, gives
the saved exact table. -/
theorem normalized_seed_entries (i j : Fin 5) :
    normalized 0 (labels i) (labels j) = (seedEntries i j : ℝ) := by
  unfold normalized CXS61.SharedRankOneCycles.normalizedEntries
  rw [first_transfer, first_currents, first_potentials]
  fin_cases i <;> fin_cases j <;> norm_num [seedEntries]


/-- The actual seed row signals. -/
def seedSignals : Fin 5 → ℚ := ![-15/401,5/401,6/401,2/401,2/401]

theorem seed_signals_exact (i : Fin 5) :
    current 0 (labels i) * edgePotential 0 (labels i) = (seedSignals i : ℝ) := by
  rw [first_currents, first_potentials]
  fin_cases i <;> norm_num [seedSignals]

/-- Embedding of the anchor positions in the length-three control table. -/
def toFive (i : Fin 3) : Fin 5 := i.castLE (by decide)

/-- A choice of flips for the three unordered anchor pairs. -/
def hasSwap (ab ac bc : Bool) (i j : Fin 3) : Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ab
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ac
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then bc
  else false

/-- The eight possible orientations of the three anchor pairs in (B1). -/
def anchorAlt (ab ac bc : Bool) (i j : Fin 3) : ℚ :=
  if hasSwap ab ac bc i j then seedEntries (toFive j) (toFive i)
  else seedEntries (toFive i) (toFive j)

/-- Coefficient of the normalized second-port potential in (B1). -/
def coefficient (Z : Fin 3 → Fin 3 → ℚ) (i : Fin 3) : ℚ := Z i 1 - Z i 2
/-- Right side of the normalized anchor equation. -/
def rhs (Z : Fin 3 → Fin 3 → ℚ) (i : Fin 3) : ℚ := Z i 0 - Z i 2

/-- Each pivot is nonzero. At least one cleared pivot residual excludes each
of the seven wrong anchor assignments in the literal seed. -/
theorem seed_anchor_guards :
    ∀ ab ac bc : Bool,
      let Z := anchorAlt ab ac bc
      coefficient Z 0 ≠ 0 ∧
        ((ab || ac || bc) = true →
          (coefficient Z 0 * rhs Z 1 - coefficient Z 1 * rhs Z 0) ^ 2 +
          (coefficient Z 0 * rhs Z 2 - coefficient Z 2 * rhs Z 0) ^ 2 ≠ 0) := by
  intro ab ac bc
  cases ab <;> cases ac <;> cases bc <;>
    norm_num [anchorAlt, hasSwap, toFive, seedEntries, coefficient, rhs]

/-- Control position of a complementary path edge in the literal table. -/
def pathLabel (i : Fin 2) : Fin 5 := ⟨i.val + 3, by omega⟩

/-- Either orientation of one anchor–path pair. -/
def mixedEntry (i : Fin 2) (j : Fin 3) (flip : Bool) : ℚ :=
  if flip then seedEntries (toFive j) (pathLabel i) else seedEntries (pathLabel i) (toFive j)

/-- The exact row-(B1) residual, at the surviving anchor ratio `1/3`. -/
def mixedResidual (i : Fin 2) (aFlip bFlip cFlip : Bool) : ℚ :=
  -mixedEntry i 0 aFlip + (1/3) * mixedEntry i 1 bFlip + (2/3) * mixedEntry i 2 cFlip

theorem seed_mixed_guards :
    ∀ (i : Fin 2) (aFlip bFlip cFlip : Bool),
      mixedResidual i aFlip bFlip cFlip = 0 ↔ (aFlip || bFlip || cFlip) = false := by
  intro i af bf cf
  fin_cases i <;> cases af <;> cases bf <;> cases cf <;>
    norm_num [mixedResidual, mixedEntry, toFive, pathLabel, seedEntries]

theorem seed_root_separation : ∀ i j : Fin 5, i ≠ j → seedEntries i j ≠ seedEntries j i := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
  | exact (h rfl).elim
  | norm_num [seedEntries]

/-- Canonical numerator entry of the response pencil. -/
def beta (i j : Fin 5) : ℚ := seedSignals i * seedEntries i j
/-- Canonical denominator entry of the response pencil. -/
def alpha (i j : Fin 5) : ℚ := seedSignals i * (seedEntries i j + 1)
/-- The determinant of a two-control restriction of the pencil. -/
def twoPencil (M : Fin 5 → Fin 5 → ℚ) (i j : Fin 5) (d₀ : ℚ) : ℚ :=
  1 + d₀ * (M i i + M j j) + d₀ ^ 2 * (M i i * M j j - M i j * M j i)

/-- The two prescribed observations have different ratios for each of the
singleton and unordered pair supports. The ratios are written in the
canonical determinant coordinates of (6)–(11). -/
theorem seed_two_level_gaps :
    (∀ i : Fin 5, (1 + beta i i) / (1 + alpha i i) ≠
      (1 + 2 * beta i i) / (1 + 2 * alpha i i)) ∧
    ∀ i j : Fin 5, i < j →
      twoPencil beta i j 1 / twoPencil alpha i j 1 ≠
        twoPencil beta i j 2 / twoPencil alpha i j 2 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [beta, alpha, seedSignals, seedEntries]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
    | exact (not_lt_of_ge (by decide) h).elim
    | norm_num [twoPencil, beta, alpha, seedSignals, seedEntries]

end C109AnchorSeed

end
