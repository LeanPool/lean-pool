/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalData

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowPhysical

/-! # Actual bounded-d₂ coordinates with just the fast column divided by d₁ -/

@[expose] public section

noncomputable section
open Matrix Filter Set Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedLostMass
open C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- Printed off-phase exit a₁ for the original fast phase. -/
def fastExit (m : PhysicalThree) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0, unsignedRate m i 0

/-- The normalization of the fast column, leaving the slow columns unchanged. -/
def columnScale (m : PhysicalThree) (j : Fin 3) : ℝ :=
  if j = 0 then diagonalRate m 0 else 1

/-- The slow source columns are unchanged; only the fast source column
is divided by its own printed diagonal rate. Preparation is unchanged. -/
def mixedCoordinates (m : PhysicalThree) : Parameters
  | .inl (i,j,r) => (coordinates m (.inl (i,j,r))) / columnScale m j
  | .inr j => m.preparation j

theorem erased_rate_le_own_diagonal (m : PhysicalThree) (i j : Fin 3)
    (r : Mark) : (eraseSilent m).rates i j r ≤ diagonalRate m j := by
  obtain ⟨hrl,hru⟩ := Finset.mem_Icc.mp r.property
  have hmark : (r : ℤ) = -1 ∨ (r : ℤ) = 0 ∨ (r : ℤ) = 1 := by omega
  by_cases hij : i = j
  · subst j
    have hself : selfOddTwice m i ≤ diagonalRate m i :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => unsignedRate_nonneg m a i)
    apply le_trans _ hself
    rcases hmark with hh|hh|hh <;> simp [eraseSilent, hh, selfOddTwice] <;>
      linarith [m.rates_nonneg i i (-1), m.rates_nonneg i i 1]
  · apply le_trans _ (unsignedRate_le_diagonal m hij)
    rcases hmark with hh|hh|hh <;> simp [eraseSilent, hij, hh, unsignedRate] <;>
      linarith [m.rates_nonneg i j (-1), m.rates_nonneg i j 0, m.rates_nonneg i j 1]

theorem mixedCoordinates_in_domain (B : ℝ) (hB : 1 ≤ B) (m : PhysicalThree)
    (hslow : ∀ j : Fin 3, j ≠ 0 → diagonalRate m j ≤ B) :
    mixedCoordinates m ∈ domain B := by
  constructor
  · intro c _
    rcases c with ⟨i,j,r⟩ | j
    · change 0 ≤ (eraseSilent m).rates i j r / columnScale m j ∧
        (eraseSilent m).rates i j r / columnScale m j ≤ B
      by_cases hj : j = 0
      · subst j
        change 0 ≤ (eraseSilent m).rates i 0 r / diagonalRate m 0 ∧
          (eraseSilent m).rates i 0 r / diagonalRate m 0 ≤ B
        have hd := diagonalRate_nonneg m 0
        refine ⟨div_nonneg ((eraseSilent m).rates_nonneg i 0 r) hd, ?_⟩
        by_cases hzero : diagonalRate m 0 = 0
        · simp [hzero]; linarith
        have hle : (eraseSilent m).rates i 0 r / diagonalRate m 0 ≤ 1 :=
          (div_le_iff₀ (lt_of_le_of_ne hd (Ne.symm hzero))).2
            (by simpa only [one_mul] using erased_rate_le_own_diagonal m i 0 r)
        exact hle.trans hB
      · simp only [columnScale, ite_eq_right hj, div_one]
        exact ⟨(eraseSilent m).rates_nonneg i j r,
          (erased_rate_le_own_diagonal m i j r).trans (hslow j hj)⟩
    · change 0 ≤ m.preparation j ∧ m.preparation j ≤ 1
      refine ⟨m.preparation_nonneg j, ?_⟩
      rw [← m.preparation_sum]
      exact Finset.single_le_sum (fun i _ => m.preparation_nonneg i) (Finset.mem_univ j)
  · exact m.preparation_sum

theorem rateAt_mixedCoordinates (m : PhysicalThree) (i j : Fin 3) (r : ℤ) :
    rateAt (mixedCoordinates m) i j r = rateAt (coordinates m) i j r / columnScale m j := by
  unfold rateAt
  split
  · rfl
  · rw [zero_div]

theorem rawGenerator_mixedCoordinates (m : PhysicalThree) (z : ℂ) (i j : Fin 3) :
    rawGenerator (mixedCoordinates m) z i j = m.tilted z i j / (columnScale m j : ℂ) := by
  rw [← rawGenerator_coordinates m z]
  simp only [rawGenerator, rateAt_mixedCoordinates, Complex.ofReal_div]
  have hmark :
      (∑ r ∈ Finset.Icc (-1 : ℤ) 1, ((rateAt (coordinates m) i j r : ℂ) /
        (columnScale m j : ℂ)) * z^r) =
      (∑ r ∈ Finset.Icc (-1 : ℤ) 1, (rateAt (coordinates m) i j r : ℂ) * z^r) /
        (columnScale m j : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hexit :
      (↑(∑ a : Fin 3, ∑ r ∈ Finset.Icc (-1 : ℤ) 1,
          rateAt (coordinates m) a j r / columnScale m j) : ℂ) =
      (↑(∑ a : Fin 3, ∑ r ∈ Finset.Icc (-1 : ℤ) 1, rateAt (coordinates m) a j r) : ℂ) /
        (columnScale m j : ℂ) := by
    norm_cast
    simp only [Finset.sum_div]
  rw [hmark, hexit, sub_div]
  by_cases h : i = j <;> simp [h]

/-- One common subsequence gives actual divided-fast and unscaled-slow
Fourier column limits at every z, and the actual preparation limit.
This does not assume convergence of generator blocks independently. -/
theorem mixed_physical_subsequence (B : ℝ) (hB : 1 ≤ B) (m : ℕ → PhysicalThree)
    (hslow : ∀ k (j : Fin 3), j ≠ 0 → diagonalRate (m k) j ≤ B) :
    ∃ (M : PhysicalThree) (f : ℕ → ℕ), StrictMono f ∧
      (∀ z i j, Tendsto (fun k => (m (f k)).tilted z i j / (columnScale (m (f k)) j : ℂ))
        atTop (𝓝 (M.tilted z i j))) ∧
      (∀ j, Tendsto (fun k => ((m (f k)).preparation j : ℂ)) atTop (𝓝 (M.preparation j : ℂ))) := by
  obtain ⟨x,hx,f,hf,hlim⟩ := (domain_compact B).tendsto_subseq
    (x := fun k => mixedCoordinates (m k))
      (fun k => mixedCoordinates_in_domain B hB (m k) (hslow k))
  let M := fromCoordinates B x hx
  refine ⟨M,f,hf,?_,?_⟩
  · intro z i j
    have h : Tendsto (fun k => rawGenerator (mixedCoordinates (m (f k))) z i j) atTop
        (𝓝 (rawGenerator x z i j)) :=
      (((continuous_apply_apply i j).comp (continuous_rawGenerator z)).tendsto x).comp hlim
    simpa only [rawGenerator_mixedCoordinates, M, fromCoordinates_tilted] using h
  · intro j
    have h : Continuous (fun x : Parameters => (x (.inr j) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_apply _)
    exact (h.tendsto x).comp hlim

theorem actualD_at_one (m : PhysicalThree) : actualD m 1 = (fastExit m : ℂ) := by
  simp [actual_D_formula, fastExit]

theorem actualD_at_parity (m : PhysicalThree) : actualD m (-1) = (diagonalRate m 0 : ℂ) := by
  change -(parityGenerator m 0 0) = _
  rw [parityGenerator_diag_rates, neg_neg]

theorem actual_trace_split (m : PhysicalThree) (z : ℂ) :
    (m.tilted z).trace = -actualD m z + (actualE m z).trace := by
  simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, actualD, actualE, add_assoc]

theorem normalized_fastExit_bound (m : PhysicalThree) (i : Fin 2) :
    unsignedRate m i.succ 0 ≤ fastExit m := by
  apply Finset.single_le_sum (fun j _ => unsignedRate_nonneg m j 0)
  exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩

/-- Literal normalized limiting D has positive real part at every unit
character except 1 in the a=0 branch; the coefficient 1/2 is exact. -/
theorem normalizedD_real_part (M : PhysicalThree) (ha : fastExit M = 0)
    (hd : diagonalRate M 0 = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    (actualD M z).re = (1-z.re)/2 := by
  have hh : (z⁻¹).re = z.re := by
    rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hself : (M.rates 0 0 (-1) + M.rates 0 0 1) = 1/2 := by
    change fastExit M + 2*(M.rates 0 0 (-1) + M.rates 0 0 1) = 1 at hd
    linarith
  have hA : (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0, (unsignedRate M i 0 : ℂ)) = 0 := by
    unfold fastExit at ha
    exact_mod_cast ha
  rw [actual_D_formula]
  rw [hA]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, zero_mul, sub_zero, zero_add, hh]
  nlinarith [congrArg (fun v : ℝ => v*(1-z.re)) hself]

end C153.BoundedLostMass
