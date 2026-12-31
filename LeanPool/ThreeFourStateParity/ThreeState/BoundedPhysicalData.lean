/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedPhysicalAnalytic

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateMinorCoefficient

public import Mathlib.Topology.Sequences

/-! # The original bounded weighted-rate branch and physical one-time entrance -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Topology Matrix.Norms.Operator BigOperators

namespace C153.BoundedPhysical
open C153.FiniteSampleCH C153.ThreeStateC1

private theorem allowedMarks : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide

/-- Silent same-state, zero-mark events have no visible generator term.
Erasing them is a gauge on the coordinates, not a new model assumption. -/
def eraseSilent (m : PhysicalThree) : PhysicalThree where
  rates := fun i j r => if i = j ∧ r = 0 then 0 else m.rates i j r
  rates_nonneg := by
    intro i j r
    split
    · exact le_rfl
    · exact m.rates_nonneg i j r
  rates_support := by
    intro i j r hr
    split
    · rfl
    · exact m.rates_support i j r hr
  preparation := m.preparation
  preparation_nonneg := m.preparation_nonneg
  preparation_sum := m.preparation_sum

/-- Equality at every Fourier point, not just parity. -/
theorem eraseSilent_tilted (m : PhysicalThree) (z : ℂ) :
    (eraseSilent m).tilted z = m.tilted z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eraseSilent, Model.tilted, Model.exitRate, allowedMarks,
      Finset.sum_insert, Fin.sum_univ_three, Complex.ofReal_add] <;> ring

theorem eraseSilent_endpoint (m : PhysicalThree) (z : ℂ) (n : ℕ) :
    (eraseSilent m).endpoint z n = m.endpoint z n := by
  unfold Model.endpoint
  rw [eraseSilent_tilted]
  rfl

theorem diagonalRate_nonneg (m : PhysicalThree) (j : Fin 3) : 0 ≤ diagonalRate m j := by
  have h : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, unsignedRate m i j :=
    Finset.sum_nonneg fun i _ => unsignedRate_nonneg m i j
  have hself : 0 ≤ selfOddTwice m j := by
    unfold selfOddTwice
    exact mul_nonneg (by norm_num) (add_nonneg (m.rates_nonneg j j (-1)) (m.rates_nonneg j j 1))
  exact add_nonneg h hself

theorem diagonalRate_le_total (m : PhysicalThree) (j : Fin 3) :
    diagonalRate m j ≤ diagonalTotal m := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
    (f := diagonalRate m) (fun k _ => diagonalRate_nonneg m k) (Finset.mem_univ j)
  simpa only [Fin.sum_univ_three, diagonalTotal] using h

/-- The printed total S=d₀+d₁+d₂ controls every non-silent marked
coordinate without any comparability or stationarity assumption. -/
theorem erased_rate_le_diagonalTotal (m : PhysicalThree) (i j : Fin 3)
    (r : ℤ) (hr : r ∈ Finset.Icc (-1 : ℤ) 1) :
    (eraseSilent m).rates i j r ≤ diagonalTotal m := by
  obtain ⟨hrl, hru⟩ := Finset.mem_Icc.mp hr
  have hmark : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  by_cases hij : i = j
  · subst j
    have hself : selfOddTwice m i ≤ diagonalRate m i :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => unsignedRate_nonneg m a i)
    apply le_trans _ (hself.trans (diagonalRate_le_total m i))
    rcases hmark with rfl | rfl | rfl <;> simp [eraseSilent, selfOddTwice] <;>
      linarith [m.rates_nonneg i i (-1), m.rates_nonneg i i 1]
  · apply le_trans _ ((unsignedRate_le_diagonal m hij).trans (diagonalRate_le_total m j))
    rcases hmark with rfl | rfl | rfl <;> simp [eraseSilent, hij, unsignedRate] <;>
      linarith [m.rates_nonneg i j (-1), m.rates_nonneg i j 0, m.rates_nonneg i j 1]

/-- The three admissible increments of a range-one model. -/
abbrev Mark := {r : ℤ // r ∈ Finset.Icc (-1 : ℤ) 1}
/-- An index for a marked rate or an initial mass of the three-state model. -/
abbrev Coordinate := (Fin 3 × Fin 3 × Mark) ⊕ Fin 3
/-- The real vector of marked rates and preparation entries. -/
abbrev Parameters := Coordinate → ℝ

/-- The bounding box cap for rate entries and initial probabilities. -/
def cap (B : ℝ) : Coordinate → ℝ
  | .inl _ => B
  | .inr _ => 1

/-- Closed rate box and the actual one-time entrance simplex. -/
def domain (B : ℝ) : Set Parameters :=
  Set.pi Set.univ (fun c => Set.Icc 0 (cap B c)) ∩
    {x | ∑ j : Fin 3, x (.inr j) = 1}

theorem domain_compact (B : ℝ) : IsCompact (domain B) := by
  apply (isCompact_univ_pi (fun _ : Coordinate => isCompact_Icc)).inter_right
  exact isClosed_eq
    (continuous_finsetSum _ (fun j _ => continuous_apply (Sum.inr (α := Fin 3 × Fin 3 × Mark) j)))
    continuous_const

/-- Extract the finite rates and preparation after erasing silent self-events. -/
def coordinates (m : PhysicalThree) : Parameters
  | .inl (i, j, r) => (eraseSilent m).rates i j r
  | .inr j => m.preparation j

private theorem preparation_le_one (m : PhysicalThree) (j : Fin 3) : m.preparation j ≤ 1 := by
  rw [← m.preparation_sum]
  exact Finset.single_le_sum (fun k _ => m.preparation_nonneg k) (Finset.mem_univ j)

theorem coordinates_in_domain (B : ℝ) (m : PhysicalThree) (hS : diagonalTotal m ≤ B) :
    coordinates m ∈ domain B := by
  constructor
  · intro c _
    rcases c with ⟨i,j,r⟩ | j
    · exact ⟨(eraseSilent m).rates_nonneg i j r,
      (erased_rate_le_diagonalTotal m i j r r.property).trans hS⟩
    · exact ⟨m.preparation_nonneg j, preparation_le_one m j⟩
  · exact m.preparation_sum

/-- Read a marked rate, assigning zero outside the admitted support. -/
def rateAt (x : Parameters) (i j : Fin 3) (r : ℤ) : ℝ :=
  if hr : r ∈ Finset.Icc (-1 : ℤ) 1 then x (.inl (i,j,⟨r,hr⟩)) else 0

/-- Reconstruct the physical rate model from admissible compact-box data. -/
def fromCoordinates (B : ℝ) (x : Parameters) (hx : x ∈ domain B) : PhysicalThree where
  rates := rateAt x
  rates_nonneg := by
    intro i j r
    unfold rateAt
    split
    · rename_i hr
      exact (hx.1 _ (mem_univ (.inl (i,j,⟨r,hr⟩)))).1
    · exact le_rfl
  rates_support := by
    intro i j r hr
    have h : r ∉ Finset.Icc (-1 : ℤ) 1 := by
      intro he
      have hh := Finset.mem_Icc.mp he
      norm_num at hr
      omega
    simp [rateAt, h]
  preparation := fun j => x (.inr j)
  preparation_nonneg := by
    intro j
    exact (hx.1 _ (mem_univ (.inr j))).1
  preparation_sum := hx.2

theorem rateAt_coordinates (m : PhysicalThree) (i j : Fin 3) (r : ℤ) :
    rateAt (coordinates m) i j r = (eraseSilent m).rates i j r := by
  unfold rateAt
  split
  · rfl
  · rename_i hr
    symm
    apply (eraseSilent m).rates_support i j r
    have hh : ¬ (-1 ≤ r ∧ r ≤ 1) := fun h => hr (Finset.mem_Icc.mpr h)
    norm_num
    omega

/-- The unrestricted parameter formula is continuous even before imposing
nonnegativity and the simplex equations; it restricts to the original model. -/
def rawGenerator (x : Parameters) (z : ℂ) : MatThree :=
  fun i j =>
    (∑ r ∈ Finset.Icc (-1 : ℤ) 1, (rateAt x i j r : ℂ) * z ^ r) -
      if i = j then (↑(∑ a : Fin 3, ∑ r ∈ Finset.Icc (-1 : ℤ) 1, rateAt x a j r) : ℂ) else 0

/-- Evaluate the observed exponential directly from finite model coordinates. -/
def rawSample (x : Parameters) (z : ℂ) (n : ℕ) : ℂ :=
  visible (NormedSpace.exp (n • rawGenerator x z)) (fun j => (x (.inr j) : ℂ))

theorem fromCoordinates_tilted (B : ℝ) (x : Parameters) (hx : x ∈ domain B) (z : ℂ) :
    (fromCoordinates B x hx).tilted z = rawGenerator x z := rfl

theorem fromCoordinates_endpoint (B : ℝ) (x : Parameters) (hx : x ∈ domain B)
    (z : ℂ) (n : ℕ) : (fromCoordinates B x hx).endpoint z n = rawSample x z n := rfl

theorem rawGenerator_coordinates (m : PhysicalThree) (z : ℂ) :
    rawGenerator (coordinates m) z = m.tilted z := by
  rw [← eraseSilent_tilted m z]
  ext i j
  simp only [rawGenerator, Model.tilted, Model.exitRate, Nat.cast_one, rateAt_coordinates]

theorem rawSample_coordinates (m : PhysicalThree) (z : ℂ) (n : ℕ) :
    rawSample (coordinates m) z n = m.endpoint z n := by
  unfold rawSample Model.endpoint
  rw [rawGenerator_coordinates]
  rfl

theorem continuous_rateAt (i j : Fin 3) (r : ℤ) :
    Continuous (fun x : Parameters => rateAt x i j r) := by
  unfold rateAt
  split
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_rawGenerator (z : ℂ) :
    Continuous (fun x : Parameters => rawGenerator x z) := by
  apply continuous_of_entries
  intro i j
  have h₁ : Continuous (fun x : Parameters =>
      ∑ r ∈ Finset.Icc (-1 : ℤ) 1, (rateAt x i j r : ℂ) * z ^ r) :=
    continuous_finsetSum _ (fun r _ =>
      (Complex.continuous_ofReal.comp (continuous_rateAt i j r)).mul continuous_const)
  have h₂ : Continuous (fun x : Parameters =>
      (↑(∑ a : Fin 3, ∑ r ∈ Finset.Icc (-1 : ℤ) 1, rateAt x a j r) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ (fun a _ =>
      continuous_finsetSum _ (fun r _ => continuous_rateAt a j r)))
  by_cases h : i = j
  · subst i
    simpa only [rawGenerator, ite_true] using h₁.fun_sub h₂
  · simpa only [rawGenerator, ite_eq_right h, sub_zero] using h₁

theorem continuous_rawSample (z : ℂ) (n : ℕ) :
    Continuous (fun x : Parameters => rawSample x z n) := by
  have hscaled : Continuous (fun x : Parameters => n • rawGenerator x z) := by
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    exact continuous_const.fun_smul (continuous_rawGenerator z)
  have hE : Continuous (fun x : Parameters => NormedSpace.exp (n • rawGenerator x z)) :=
    NormedSpace.exp_continuous.comp hscaled
  unfold rawSample visible
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun x : Parameters => matrixEntry i j
    (NormedSpace.exp (n • rawGenerator x z))) :=
    (matrixEntry i j).continuous.comp hE
  have hp : Continuous (fun x : Parameters => (x (Sum.inr j : Coordinate) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_apply (Sum.inr j : Coordinate))
  simpa only [matrixEntry_apply] using hc.fun_mul hp

private def generatorTotal (A : MatThree) : ℝ :=
  -(∑ j : Fin 3, (A j j).re)

private theorem generatorTotal_parity (m : PhysicalThree) :
    generatorTotal (m.tilted (-1)) = diagonalTotal m := by
  change generatorTotal (parityGenerator m) = diagonalTotal m
  simp only [generatorTotal, parityGenerator_diag_rates, Complex.neg_re,
    Complex.ofReal_re, Finset.sum_neg_distrib, neg_neg, Fin.sum_univ_three, diagonalTotal]

private theorem continuous_generatorTotal : Continuous generatorTotal := by
  unfold generatorTotal
  apply Continuous.fun_neg
  apply continuous_finsetSum
  intro j _
  simpa only [Function.comp_def, matrixEntry_apply] using
    Complex.continuous_re.comp (matrixEntry j j).continuous

/-- A bounded-S sequence has a single physical limit model with the original
one-time entrance and pointwise convergence at every Fourier point and time. -/
theorem physical_boundedSequence_subsequence (B : ℝ) (m : ℕ → PhysicalThree)
    (hB : ∀ n, diagonalTotal (m n) ≤ B) :
    ∃ (M : PhysicalThree) (f : ℕ → ℕ), StrictMono f ∧ diagonalTotal M ≤ B ∧
      ∀ (z : ℂ) (n : ℕ), Tendsto (fun k => (m (f k)).endpoint z n) atTop (𝓝 (M.endpoint z n)) := by
  obtain ⟨x, hx, f, hf, hlim⟩ := (domain_compact B).tendsto_subseq
    (x := fun n => coordinates (m n)) (fun n => coordinates_in_domain B (m n) (hB n))
  refine ⟨fromCoordinates B x hx, f, hf, ?_, ?_⟩
  · have hg : generatorTotal (rawGenerator x (-1)) = diagonalTotal (fromCoordinates B x hx) := by
      rw [← fromCoordinates_tilted B x hx]
      exact generatorTotal_parity _
    have ht := ((continuous_generatorTotal.comp (continuous_rawGenerator (-1))).tendsto x).comp hlim
    have htc : Tendsto (fun n => diagonalTotal (m (f n))) atTop
        (𝓝 (diagonalTotal (fromCoordinates B x hx))) := by
      simpa only [Function.comp_def, rawGenerator_coordinates, generatorTotal_parity, hg] using ht
    exact le_of_tendsto' htc (fun n => hB (f n))
  · intro z n
    have h := ((continuous_rawSample z n).tendsto x).comp hlim
    simpa only [Function.comp_def, rawSample_coordinates, fromCoordinates_endpoint] using h

end C153.BoundedPhysical
