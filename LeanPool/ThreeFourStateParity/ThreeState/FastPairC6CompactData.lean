/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Bounds

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Laurent

/-! # Common compact subsequence of the literal fast-pair matrix and numerator -/

@[expose] public section

noncomputable section
open Matrix Set Finset Filter
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

theorem tilted_hasL1 (m : PhysicalThree) (i j : Fin 3) : HasL1 (fun z => m.tilted z i j) := by
  refine ⟨![ (m.rates i j (-1) : ℂ),
      (m.rates i j 0 : ℂ) - (if i = j then (m.exitRate j : ℂ) else 0),
      (m.rates i j 1 : ℂ)], ?_⟩
  intro z _
  have hmarks : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  norm_num [Model.tilted, evalL1, hmarks, Finset.sum_insert, _root_.zpow_neg]
  ring

theorem hasL1_div_const {f : ℂ → ℂ} (hf : HasL1 f) (a : ℂ) :
    HasL1 (fun z => f z/a) := by
  have h := hasL1_const_mul hf a⁻¹
  have he : (fun z => f z/a) = (fun z => a⁻¹*f z) := by
    funext z
    rw [div_eq_mul_inv,mul_comm]
  rwa [he]

theorem centerNumerator_hasL2 (m : PhysicalThree) (i j : Fin 2) :
    HasL2 (fun z => centerNumerator m z i j) := by
  have hD : HasL1 (fun z => actualD m z) := by
    simpa only [actualD, neg_one_mul] using hasL1_const_mul (tilted_hasL1 m 0 0) (-1)
  have he : HasL1 (fun z => actualE m z i j) := tilted_hasL1 m i.succ j.succ
  have hu : HasL1 (fun z => actualU m z i) := tilted_hasL1 m i.succ 0
  have hv : HasL1 (fun z => actualV m z j) := tilted_hasL1 m 0 j.succ
  have hd := hasL1_mul_hasL1 he (hasL1_div_const hD (fastExit m : ℂ))
  have hh := hasL1_mul_hasL1 hu (hasL1_div_const hv (fastExit m : ℂ))
  have h := hasL2_add hd hh
  have hEq : (fun z => centerNumerator m z i j) =
      fun z => actualE m z i j*(actualD m z/(fastExit m : ℂ)) +
        actualU m z i*(actualV m z j/(fastExit m : ℂ)) := by
    funext z
    rw [centerNumerator,mul_div_assoc]
  rwa [hEq]

/-- Indexes for the normalized matrix, Schur center and preparation. -/
abbrev ChartCoordinate := (Fin 3 × Fin 3) ⊕ ((Fin 2 × Fin 2) ⊕ Fin 3)
/-- The five complex Laurent coefficients for each compactified chart entry. -/
abbrev ChartCoeffs := ChartCoordinate → Fin 5 → ℂ

/-- Only the exact original preparation and literal Laurent numerators
are compactified; C is not postulated to have a limit. -/
def chartInput (m : PhysicalThree) (p : ChartCoordinate) (z : ℂ) : ℂ :=
  match p with
  | .inl (i,j) => m.tilted z i j / (d₁ m : ℂ)
  | .inr (.inl (i,j)) => centerNumerator m z i j
  | .inr (.inr i) => (m.preparation i : ℂ)

/-- Evaluate the extracted normalized generator entry at the Fourier point. -/
def normalizedLimit (a : ChartCoeffs) (z : ℂ) (i j : Fin 3) : ℂ :=
  evalL2 (a (.inl (i,j))) z

/-- The matrix of limiting Schur-center Laurent polynomials. -/
def centerLimit (a : ChartCoeffs) (z : ℂ) : Mat :=
  fun i j => evalL2 (a (.inr (.inl (i,j)))) z

/-- The fixed preparation limit read at the unmarked point. -/
def preparationLimit (a : ChartCoeffs) (i : Fin 3) : ℂ :=
  evalL2 (a (.inr (.inr i))) 1

/-- The limiting normalized fast-to-slow column of the generator. -/
def liftedU (a : ChartCoeffs) (z : ℂ) : Vec := fun i => normalizedLimit a z i.succ 0
/-- The limiting normalized slow-to-fast row of the generator. -/
def liftedV (a : ChartCoeffs) (z : ℂ) : Vec := fun j => normalizedLimit a z 0 j.succ

theorem chartInput_hasL2 (m : PhysicalThree) (p : ChartCoordinate) :
    HasL2 (chartInput m p) := by
  rcases p with ⟨i,j⟩ | ⟨i,j⟩ | i
  · exact hasL1_to_hasL2 (hasL1_div_const (tilted_hasL1 m i j) _)
  · exact centerNumerator_hasL2 m i j
  · exact const_hasL2 (m.preparation i : ℂ)

theorem chartInput_bound (m : PhysicalThree) (K H : ℝ)
    (h : PairHypotheses m K) (hH : 0 ≤ H)
    (hlarge : 2 * (1 + (2 : ℝ)) * K ≤ d₂ m) (hh : harmonicMass m ≤ H)
    (z : ℂ) (hz : z ∈ band 2) (p : ChartCoordinate) :
    ‖chartInput m p z‖ ≤ 3+2*Cbound K 2 H := by
  have hC : 0 ≤ Cbound K 2 H := by
    unfold Cbound
    norm_num
    linarith [h.nonneg,hH]
  rcases p with ⟨i,j⟩ | ⟨i,j⟩ | i
  · have h1 : 0 < d₁ m := h.positive₂.trans_le h.order12
    have hj : diagonalRate m j ≤ d₁ m := by
      fin_cases j
      · exact le_rfl
      · exact h.order12
      · exact h.order23.trans h.order12
    change ‖m.tilted z i j / (d₁ m : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
    have hn : ‖m.tilted z i j‖ ≤ (1+2)*d₁ m :=
      (tilted_column_bound m i j 2 (by norm_num) z hz).trans
        (mul_le_mul_of_nonneg_left hj (by norm_num))
    apply ((div_le_iff₀ h1).2 (by linarith : ‖m.tilted z i j‖ ≤ 3*d₁ m)).trans
    linarith
  · exact (bounded_h_numerator_norm m K 2 H h hH (by norm_num) hlarge hh z hz i j).trans
      (by linarith)
  · change ‖(m.preparation i : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (m.preparation_nonneg i)]
    have hi : m.preparation i ≤ 1 := by
      rw [← m.preparation_sum]
      exact Finset.single_le_sum (fun k _ => m.preparation_nonneg k) (Finset.mem_univ i)
    linarith

/-- Joint convergence of normalized matrix, Schur center and preparation along one subsequence. -/
structure ExtractedLimits (m : ℕ → PhysicalThree) (a : ChartCoeffs) : Prop where
  matrix : ∀ z ≠ 0, ∀ i j, Tendsto (fun k => (m k).tilted z i j / (d₁ (m k) : ℂ))
    atTop (𝓝 (normalizedLimit a z i j))
  numerator : ∀ z ≠ 0, ∀ i j, Tendsto (fun k => centerNumerator (m k) z i j)
    atTop (𝓝 (centerLimit a z i j))
  prep : ∀ i, Tendsto (fun k => ((m k).preparation i : ℂ)) atTop (𝓝 (preparationLimit a i))

theorem common_bounded_h_subsequence (m : ℕ → PhysicalThree) (K H : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hH : 0 ≤ H)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (hh : ∀ᶠ k in atTop, harmonicMass (m k) ≤ H) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ a : ChartCoeffs, ExtractedLimits (m ∘ f) a := by
  have hb : ∀ᶠ k in atTop, ∀ i j, ‖chartInput (m k) i (samplePoint j)‖ ≤ 3+2*Cbound K 2 H := by
    filter_upwards [h,hh,tendsto_atTop.1 hd₂ (2*(1+(2:ℝ))*K)] with k hk hhk hlarge i j
    exact chartInput_bound (m k) K H hk hH hlarge hhk _ (samplePoint_in_band j) i
  obtain ⟨f,hf,a,ha⟩ := fixed_Laurent_family_subsequence
    (fun k => chartInput (m k)) _ (fun k => chartInput_hasL2 (m k)) hb
  exact ⟨f,hf,a,
    ⟨fun z hz i j => ha (.inl (i,j)) z hz,
     fun z hz i j => ha (.inr (.inl (i,j))) z hz,
     fun i => ha (.inr (.inr i)) 1 one_ne_zero⟩⟩

end C153.FastPairC6
