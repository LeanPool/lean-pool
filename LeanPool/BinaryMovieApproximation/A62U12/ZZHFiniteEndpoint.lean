/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZFSelectedTolerance

/-! Finite endpoint weights of the Poisson construction, not supplied
marginals. Random contaminated starts are averaged over all cyclic shifts. -/

@[expose] public section
noncomputable section
namespace A62U12.Mark
open A62U12.Accuracy MeasureTheory
open scoped NNReal
private theorem pseries (u : ℝ≥0) : HasSum (pm u) 1 := by simpa [Eval] using poisson_zero u
private theorem dominated (u : ℝ≥0) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Summable (fun i => pm u i*f i) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (pm_nonneg ..) (h i).1)
    (fun i => mul_le_of_le_one_right (pm_nonneg ..) (h i).2) (pseries u).summable
private theorem inner_range (u : ℝ≥0) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0≤∑' i, pm u i*f i ∧ ∑' i,pm u i*f i≤1 := by
  exact ⟨tsum_nonneg (fun i => mul_nonneg (pm_nonneg ..) (h i).1),
    ((dominated u f h).tsum_le_tsum (fun i => mul_le_of_le_one_right (pm_nonneg ..) (h i).2)
      (pseries u).summable).trans_eq (pseries u).tsum_eq⟩
private theorem one_sum {X : Type*} [Fintype X] (u : ℝ≥0) (f : X → ℕ → ℝ)
    (h : ∀ x i, 0 ≤ f x i ∧ f x i ≤ 1) :
    (∑ j,∑' i,pm u i*f j i) = ∑' i,pm u i*∑ j,f j i := by
  simp_rw [Finset.mul_sum]
  exact (Summable.tsum_finsetSum (fun j _ => dominated u _ (h j))).symm
theorem finite_scores {X : Type*} [Fintype X] (n : ℕ) (t : ℝ≥0) (f : X → ℕ → ℕ → ℝ)
    (h : ∀ j x y, 0 ≤ f j x y ∧ f j x y ≤ 1) :
    (∑ j,E n t (f j))=E n t (fun x y => ∑ j,f j x y) := by
  unfold E pairMean
  rw [one_sum (2*(n*t)) _ (fun j x => inner_range _ _ (h j x))]
  simp_rw [one_sum (n*t) _ (fun j y => h j _ y)]
/-- Indices of the finite ring of size `2B·4ⁱ+1`. -/
abbrev Site (B i : ℕ) := Fin (2*(B*4^i)+1)
/-- Ring index of the centered difference of forward and backward Poisson counts. -/
def site (B i x y : ℕ) : Site B i :=
  let R := B*4^i
  let u := ((x:ℤ)-y+R) % (2*(R:ℤ)+1)
  ⟨u.toNat, by
    have p : 0<2*(R:ℤ)+1 := by positivity
    have a := Int.emod_nonneg ((x:ℤ)-y+R) p.ne'
    have b := Int.emod_lt_of_pos ((x:ℤ)-y+R) p
    dsimp only [u]; omega⟩
/-- Signed reading of a ring site in level-`i` time units. -/
def value (B i : ℕ) (s : Site B i) : ℝ := ((s.val:ℝ)-(B*4^i:ℕ))/(4^i:ℕ)
theorem endpoint_reading (B i x y : ℕ) : value B i (site B i x y)=readR B i x y := by
  let R := B*4^i
  have a := Int.emod_nonneg ((x:ℤ)-y+R) (by positivity : 2*(R:ℤ)+1≠0)
  let k := ((x:ℤ)-y+R) % (2*(R:ℤ)+1)
  have h : (k.toNat:ℝ)=(k:ℝ) := by
    calc
      _ = ((k.toNat:ℤ):ℝ) := (Int.cast_natCast _).symm
      _ = _ := by rw [Int.toNat_of_nonneg a]
  change ((k.toNat:ℝ)-(R:ℝ))/(4^i:ℕ) = ((k-(R:ℤ):ℤ):ℝ)/(4^i:ℕ)
  rw [h,Int.cast_sub,Int.cast_natCast]
/-- Poisson probability of the unshifted count difference landing at a prescribed site. -/
def atom (B i : ℕ) (t : ℝ≥0) (s : Site B i) :=
  E (4^i) t (fun x y => bit (site B i x y=s))
theorem atom_law (B i : ℕ) (t : ℝ≥0) : (∀ s,0≤atom B i t s) ∧ ∑ s,atom B i t s=1 := by
  refine ⟨fun s => (bounded_E _ _ (fun x y => bit_range _)).1,?_⟩
  unfold atom; rw [finite_scores _ _ _ (fun _ _ _ => bit_range _)]
  simp [bit,E,pairMean,(pseries _).tsum_eq]
theorem atom_event (B i : ℕ) (t : ℝ≥0) (P : Site B i → Prop) [DecidablePred P] :
    (∑ s, atom B i t s*bit (P s))=E (4^i) t (fun x y => bit (P (site B i x y))) := by
  have eq (s : Site B i) : atom B i t s*bit (P s)=
      E (4^i) t (fun x y => bit (site B i x y=s ∧ P s)) := by
    by_cases h : P s <;> simp [h,atom,bit,E,pairMean]
  simp_rw [eq]; rw [finite_scores _ _ _ (fun _ _ _ => bit_range _)]
  congr 1; funext x y; simp [bit,ite_and]
theorem atom_meas (B i : ℕ) (s : Site B i) : Measurable (fun t : ℝ => atom B i t.toNNReal s) := by
  unfold atom E pairMean
  apply Measurable.tsum; intro x; apply Measurable.mul
  · unfold pm; fun_prop
  · apply Measurable.tsum; intro y; apply Measurable.mul
    · unfold pm; fun_prop
    · exact measurable_const
/-- Average over a uniform initial cyclic offset, applied to this very
endpoint. Fin addition wraps; no bound on visits to a seam is assumed. -/
def offset (B i : ℕ) (t : ℝ≥0) (s : Site B i) :=
  (∑ k : Site B i, ∑ v : Site B i, if v+k=s then atom B i t v else 0) / (2*(B*4^i)+1:ℕ)
theorem offset_law (B i : ℕ) (t : ℝ≥0) : (∀ s,0≤offset B i t s) ∧ ∑ s,offset B i t s=1 := by
  have h := atom_law B i t
  constructor
  · intro s; apply div_nonneg _ (by positivity); apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro v _; split <;> simp [h.1]
  · unfold offset; rw [←Finset.sum_div,Finset.sum_comm]
    simp only [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s v : Site B i => ite (v+_
      = s) _ _)]
    have hden : (2 * ((B : ℝ) * 4 ^ i) + 1) ≠ 0 := by positivity
    simpa [h.2] using hden
/-- Convex interpolation putting weight `w` on the second argument. -/
def mix (w a b : ℝ) := (1-w)*a+w*b
/-- Level-site law mixing the ordinary and offset position probabilities. -/
def law (B J i : ℕ) (t : ℝ≥0) (s : Site B i) := mix (Physical.d (4*J)) (atom B i t s)
    (offset B i t s)
theorem mixed_law (B J i : ℕ) (t : ℝ≥0) : (∀ s,0≤law B J i t s) ∧ ∑ s,law B J i t s=1 := by
  have h := atom_law B i t; have u := offset_law B i t
  constructor
  · intro s; exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Physical.d_one _)) (h.1 s))
      (mul_nonneg (Physical.d_pos _).le (u.1 s))
  · simp [law,mix,Finset.sum_add_distrib,←Finset.mul_sum,h.2,u.2]
theorem law_meas (B J i : ℕ) (s : Site B i) : Measurable (fun t : ℝ => law B J i t.toNNReal s) := by
  unfold law mix offset; apply Measurable.add (measurable_const.mul (atom_meas ..))
  apply measurable_const.mul; apply Measurable.div_const
  apply Finset.measurable_fun_sum; intro k _
  apply Finset.measurable_fun_sum; intro v _
  split <;> first | exact atom_meas .. | exact measurable_const
end A62U12.Mark
