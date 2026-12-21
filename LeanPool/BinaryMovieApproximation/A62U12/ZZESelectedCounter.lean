/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZDDyadicAccuracy

/-! In the clean-start hard-gate reference construction the ACTUAL chosen
threshold error is bounded by the sum of the marginal crossing errors. For
each physical age, independent levels are sampled only as needed. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open MeasureTheory Set Filter Real
open scoped NNReal
open A62U12.Physical
/-- Real-valued indicator equal to one when the supplied proposition holds. -/
def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
theorem bit_range (p : Prop) [Decidable p] : 0≤bit p ∧ bit p≤1 := by unfold bit; split <;> norm_num
/-- Mean over forward and backward Poisson counts with parameters `2nt` and `nt`. -/
def E (n : ℕ) (t : ℝ≥0) (f : ℕ → ℕ → ℝ) := pairMean (2*(n*t)) (n*t) f
theorem bounded_E (n : ℕ) (t : ℝ≥0) {f : ℕ → ℕ → ℝ} (h : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    0≤E n t f ∧ E n t f≤1 := by
  refine ⟨tsum_nonneg fun x => mul_nonneg (pm_nonneg _ _) (tsum_nonneg fun y => mul_nonneg
    (pm_nonneg _ _) (h x y).1),?_⟩
  exact pair_bound (g:=fun _ _ => 1) ⟨fun _ => 1,fun _ => poisson_zero _,poisson_zero _⟩
    (fun x y => (h x y).1) (fun x y => (h x y).2)
/-- Signed ring reading from the difference of two counts, rescaled to time units. -/
def readR (B i x y : ℕ) := (signed (B*4^i) ((x:ℤ)-y):ℝ)/((4^i:ℕ):ℝ)
/-- At least one threshold in `D` is within distance `a` of the reading. -/
def gate (D : Finset ℝ) (a r : ℝ) := ∃ z∈D, |r-z|≤a
instance (D : Finset ℝ) (a r : ℝ) : Decidable (gate D a r) := Classical.propDecidable _
/-- Probability that the level’s ring reading passes the threshold-neighborhood test. -/
def pass (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (i : ℕ) :=
  E (4^i) t (fun x y => bit (gate D (width J i) (readR B i x y)))
/-- Probability of missing the gate while crossing the specified threshold incorrectly. -/
def missed (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (z : ℝ) (i : ℕ) :=
  E (4^i) t fun x y => bit (¬gate D (width J i) (readR B i x y) ∧ bad t z 0 (readR B i x y))
/-- Product of the pass probabilities at all earlier levels. -/
def survive (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (i : ℕ) :=
  ∏ j ∈ Finset.range i, pass B J D t j
theorem live_range (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (i : ℕ) :
    0≤survive B J D t i ∧ survive B J D t i ≤ 1 := by
  have h j : 0≤pass B J D t j ∧ pass B J D t j≤1 := bounded_E _ _ fun _ _ => bit_range _
  exact ⟨Finset.prod_nonneg fun j _ => (h j).1,
      by simpa [survive] using (Finset.prod_le_prod₀ (s:=Finset.range i) (fun j _ =>
      (h j).1) (fun j _ => (h j).2))⟩
private theorem monotone_E (n : ℕ) (t : ℝ≥0) {f g : ℕ → ℕ → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) (le : ∀ x y, f x y ≤ g x y) (hg : ∀ x y, g x y ≤ 1) :
    E n t f ≤ E n t g := by
  let u : ℝ≥0 := n*t
  have summ {w : ℝ≥0} {F : ℕ → ℝ} (l : ∀ x, 0≤F x) (h : ∀ x, F x≤1) :
      Summable (fun x => pm w x*F x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (pm_nonneg _ _) (l x))
      (fun x => mul_le_mul_of_nonneg_left (h x) (pm_nonneg w x)) (poisson_zero w).summable
  have hi (x : ℕ) := summ (w:=u) (fun y => (hf x y).trans (le x y)) (hg x)
  let G := fun x => ∑' y, pm u y*g x y
  have g0 x : 0≤G x := tsum_nonneg fun y => mul_nonneg (pm_nonneg _ _) ((hf x y).trans (le x y))
  have g1 x : G x≤1 := by
    change (∑' y, pm u y*g x y)≤1
    exact ((hi x).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hg x i) (pm_nonneg u i))
      (poisson_zero u).summable).trans_eq (poisson_zero u).tsum_eq
  exact pair_bound ⟨G,fun x => (hi x).hasSum,(summ g0 g1).hasSum⟩ hf le
theorem missed_le (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (z : ℝ) (hz : z ∈ D) (i : ℕ) :
    missed B J D t z i ≤ crossing (B*4^i) (4^i) t z (width J i) := by
  unfold missed crossing
  change E (4^i) t _ ≤ E (4^i) t (fun x y => bit (bad t z (width J i) (readR B i x y)))
  apply monotone_E _ _ (fun _ _ => (bit_range _).1) _ (fun _ _ => (bit_range _).2)
  intro x y
  by_cases e : ¬gate D (width J i) (readR B i x y) ∧ bad t z 0 (readR B i x y)
  · have gap : width J i < |readR B i x y-z| := lt_of_not_ge (fun h => e.1 ⟨z,hz,h⟩)
    have inBad : bad t z (width J i) (readR B i x y) := by
      rcases e.2 with ⟨l,r⟩|⟨l,r⟩
      · left; refine ⟨l,?_⟩; rw [abs_of_nonneg (by linarith : 0≤readR B i x y-z)] at gap; linarith
      · right; refine ⟨l,?_⟩; rw [abs_of_nonpos (by linarith : readR B i x y-z≤0)] at gap; linarith
    simp [bit,e,inBad]
  · simpa [bit,e] using (bit_range (bad t z (width J i) (readR B i x y))).1

/-- Disjoint stopping alternatives: reach only multiplies the conditional
current-level error. Dropping that factor produces a union bound, not an
assumption about independence of the event of stopping and its own reading. -/
def chosen (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (z : ℝ) :=
  (∑ i ∈ Finset.range J, survive B J D t i * missed B J D t z i) +
  survive B J D t J * crossing (B*4^J) (4^J) t z 0
theorem chosen_bound (B J : ℕ) (D : Finset ℝ) (t : ℝ≥0) (z : ℝ) (hz : z ∈ D) :
    chosen B J D t z ≤ (∑ i ∈ Finset.range J, crossing (B*4^i) (4^i) t z (width J i))+
      crossing (B*4^J) (4^J) t z 0 := by
  apply add_le_add (Finset.sum_le_sum (fun i _ => ?_))
    (mul_le_of_le_one_left (crossing_range ..).1 (live_range ..).2)
  exact (mul_le_of_le_one_left (bounded_E _ _ (fun _ _ => (bit_range _))).1 (live_range ..).2).trans
    (missed_le B J D t z hz i)
end A62U12.Accuracy
