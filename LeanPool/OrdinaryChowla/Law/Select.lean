/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Basic
public import LeanPool.OrdinaryChowla.Law.Cylinders
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose

/-! # Selection from finite observations

All the coordinates have finite ranges. Any function of their joint values
can therefore be written as a finite sum of products of level-set indicators.
In particular a maximizing wave and its optimizing phase can be chosen
from observed coordinates without using any of the forbidden sites.
-/

@[expose] public section

noncomputable section
namespace Chowla.Law

variable {ι D : Type*} {J E : Finset ℚ}

/-- An arbitrary function of finitely many readings uses the same sites.
This includes an empty family and functions with discontinuities or ties. -/
theorem Reads.apply_fin [Finite ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℝ) : Reads J (fun X n => G (fun i => F i X n)) := by
  let _ := Fintype.ofFinite ι
  classical
  let S : Finset (ι → ℝ) := Fintype.piFinset fun i => (hF i).finite_range.toFinset
  let eqTest : (ι → ℝ) → ι → Obs := fun r i X n => if F i X n = r i then 1 else 0
  let term : (ι → ℝ) → Obs := fun r X n => G r * ∏ i, eqTest r i X n
  have hsum : (fun X n => G (fun i => F i X n)) =
      (fun X n => ∑ r ∈ S, term r X n) := by
    funext X n
    let x := fun i => F i X n
    have hx : x ∈ S := Fintype.mem_piFinset.mpr fun i =>
      (hF i).finite_range.mem_toFinset.mpr ⟨(X, n), rfl⟩
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [term, eqTest, x]
    · intro r _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.symm
      have hz : eqTest r i X n = 0 := ite_eq_right hi
      unfold term
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  rw [hsum]
  refine Reads.sum S (F := term) fun r _ => ?_
  have ht : Reads J (fun X n => ∏ i, eqTest r i X n) :=
    Reads.prod Finset.univ (F := eqTest r) fun i _ =>
      (hF i).map (fun z => if z = r i then 1 else 0)
  exact (Reads.const (G r)).mul ht

/-- A finite family of exterior observations admits a common finite reading set. -/
theorem Exterior.common_reads [Finite ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) :
    ∃ J : Finset ℚ, Disjoint J E ∧ ∀ i, Reads J (F i) := by
  let _ := Fintype.ofFinite ι
  unfold Exterior at hF
  choose T hdis hread using hF
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · exact (Finset.disjoint_biUnion_left _ _ _).mpr fun i _ => hdis i
  · exact fun i => (hread i).mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ i))

/-- Exterior observations are closed under arbitrary finite selection. -/
theorem Exterior.apply_fin [Finite ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℝ) : Exterior E (fun X n => G (fun i => F i X n)) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨J, hd, hJ⟩ := Exterior.common_reads hF
  exact (Reads.apply_fin hJ G).exterior hd

/-- The two coordinates of a complex-valued rule use only the given sites. -/
theorem Reads.apply_fin_complex [Finite ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℂ) :
    Reads J (fun X n => (G (fun i => F i X n)).re) ∧
    Reads J (fun X n => (G (fun i => F i X n)).im) :=
  let _ := Fintype.ofFinite ι
  ⟨Reads.apply_fin hF (fun x => (G x).re), Reads.apply_fin hF (fun x => (G x).im)⟩

/-- Both parts of an arbitrary complex function of a finite exterior tuple are exterior. -/
theorem Exterior.apply_fin_complex [Finite ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) :=
  let _ := Fintype.ofFinite ι
  ⟨Exterior.apply_fin hF (fun x => (G x).re), Exterior.apply_fin hF (fun x => (G x).im)⟩

/-- Complex input coordinates may themselves be supplied as two exterior readings. -/
theorem Exterior.apply_complex_fin [Finite ι] {F : ι → ℕ → ℕ → ℂ}
    (hF : ∀ i, Exterior E (fun X n => (F i X n).re) ∧
      Exterior E (fun X n => (F i X n).im)) (G : (ι → ℂ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) := by
  let _ := Fintype.ofFinite ι
  let A : ι ⊕ ι → Obs := Sum.elim
    (fun i X n => (F i X n).re) (fun i X n => (F i X n).im)
  have hA : ∀ i, Exterior E (A i) := by
    rintro (i | i)
    · exact (hF i).1
    · exact (hF i).2
  exact Exterior.apply_fin_complex hA
    (fun x => G (fun i => ⟨x (.inl i), x (.inr i)⟩))

/-- A deterministic choice of a maximizing index, including ties. -/
def maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) : D :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose

theorem le_maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) (d : D) :
    score d ≤ score (maxIndex score) :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose_spec.2 d (Finset.mem_univ d)

/-- Choose the largest entry in absolute value. -/
def maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) : D :=
  maxIndex fun d => ‖v d‖

theorem norm_le_maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) (d : D) :
    ‖v d‖ ≤ ‖v (maxNormIndex v)‖ :=
  le_maxIndex (fun e => ‖v e‖) d

/-- A norm-one multiplier taking the input to its magnitude, also defined at zero. -/
def alignPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖ : ℂ) / z

@[simp] theorem norm_alignPhase (z : ℂ) : ‖alignPhase z‖ = 1 := by
  by_cases hz : z = 0
  · rw [alignPhase, ite_eq_left hz, ← Complex.ofReal_one, Complex.norm_of_nonneg zero_le_one]
  · rw [alignPhase, ite_eq_right hz, Complex.norm_div, Complex.norm_of_nonneg (norm_nonneg z),
       div_self (norm_ne_zero_iff.mpr hz)]

theorem alignPhase_mul (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [alignPhase, hz]
  · rw [alignPhase, ite_eq_right hz, div_mul_cancel₀ _ hz]

variable [Fintype ι]

/-- Pair a wave with a real word. Any real weights can be put into the word. -/
def waveSum (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, (x i : ℂ) * w i

variable [Fintype D] [Nonempty D]

/-- A wave index chosen to maximize the magnitude of the pairing. -/
def waveIndex (W : D → ι → ℂ) (x : ι → ℝ) : D :=
  maxNormIndex fun d => waveSum (W d) x

theorem norm_le_waveIndex (W : D → ι → ℂ) (x : ι → ℝ) (d : D) :
    ‖waveSum (W d) x‖ ≤ ‖waveSum (W (waveIndex W x)) x‖ :=
  norm_le_maxNormIndex (fun e => waveSum (W e) x) d

theorem Exterior.select_wave {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) :
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).re) ∧
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).im) :=
  Exterior.apply_fin_complex hF (fun x => W (waveIndex W x) i)

/-- Rotate the maximizing wave by its optimal phase and retain its real part. -/
def selectedWave (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) : ℝ :=
  (alignPhase (waveSum (W (waveIndex W x)) x) * W (waveIndex W x) i).re

theorem abs_selectedWave_le (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) :
    |selectedWave W x i| ≤ ‖W (waveIndex W x) i‖ := by
  unfold selectedWave
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem sum_mul_selectedWave (W : D → ι → ℂ) (x y : ι → ℝ) :
    ∑ i, y i * selectedWave W x i =
      (alignPhase (waveSum (W (waveIndex W x)) x) * waveSum (W (waveIndex W x)) y).re := by
  let z := waveSum (W (waveIndex W x)) x
  change _ = (alignPhase z * waveSum _ y).re
  rw [waveSum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (alignPhase z), Complex.re_ofReal_mul]
  rfl

/-- The chosen real coefficients attain the maximum on the input. -/
theorem sum_mul_selectedWave_self (W : D → ι → ℂ) (x : ι → ℝ) :
    ∑ i, x i * selectedWave W x i = ‖waveSum (W (waveIndex W x)) x‖ := by
  rw [sum_mul_selectedWave, alignPhase_mul, Complex.ofReal_re]

/-- The same real coefficients can be tested on any other word. -/
theorem abs_sum_mul_selectedWave_le (W : D → ι → ℂ) (x y : ι → ℝ) :
    |∑ i, y i * selectedWave W x i| ≤ ‖waveSum (W (waveIndex W x)) y‖ := by
  rw [sum_mul_selectedWave]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem Exterior.selected_wave_real {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) : Exterior E (fun X n => selectedWave W (fun j => F j X n) i) :=
  Exterior.apply_fin hF (fun x => selectedWave W x i)

theorem Exterior.wave_maximum {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ) :
    Exterior E (fun X n => ‖waveSum (W (waveIndex W (fun j => F j X n))) (fun i => F i X n)‖) :=
  Exterior.apply_fin hF (fun x => ‖waveSum (W (waveIndex W x)) x‖)

omit [Fintype D] in
/-- Exterior linearization of a finite maximum. A single maximizing wave at a
given sample works simultaneously for all comparison words. -/
theorem Exterior.exists_wave_maximizer [Finite D] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (W : D → ι → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1) :
    ∃ U : ι → Obs, (∀ i, Exterior E (U i) ∧ UnitBound (U i)) ∧
    (∀ X n d, ‖waveSum (W d) (fun i => F i X n)‖ ≤ ∑ i, F i X n * U i X n) ∧
    ∀ X n, ∃ d, ∀ y : ι → ℝ, |∑ i, y i * U i X n| ≤ ‖waveSum (W d) y‖ := by
  let _ := Fintype.ofFinite D
  refine ⟨fun i X n => selectedWave W (fun j => F j X n) i, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Exterior.selected_wave_real hF W i,
      fun X n => (abs_selectedWave_le W (fun j => F j X n) i).trans (hW _ i)⟩
  · intro X n d
    exact (norm_le_waveIndex W (fun i => F i X n) d).trans_eq
      (sum_mul_selectedWave_self W (fun i => F i X n)).symm
  · intro X n
    exact ⟨waveIndex W (fun i => F i X n), abs_sum_mul_selectedWave_le W (fun i => F i X n)⟩

end Chowla.Law
