/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZAPhysicalProduct
public import LeanPool.BinaryMovieApproximation.A62U12.ZZMEmissionJoin

/-! Disintegrate the actual corrected adaptive sampler over prefix levels.
Only the last factor of each product uses its own stop and mark together. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open A62U12.Mark A62U12.Accuracy A62U12.Physical
open scoped NNReal
variable (B J : ℕ) (D : Finset ℝ)
/-- Randomized probability of passing the threshold gate at this particular ring site. -/
def pass (i : ℕ) (last : Bool) (z : Cycle B i) :=
  passProb last D (width J i) (d (4*J)) (value B i z)
/-- Local emission reward, discounted by the probability of continuing past the current gate. -/
def reward (i : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) (z : Cycle B i) :=
  (1-pass B J D i last z)*mix (d (4*J)) (g (value B i z)) p
/-- Expected emission at a single level, weighted by passage through all earlier gates. -/
def atLevel (t : ℝ≥0) (i : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) :=
  (∏ j ∈ Finset.range i,mean (law B J j t) (pass B J D j false))*
    mean (law B J i t) (reward B J D i last p g)
theorem step_affine (t : ℝ≥0) (i : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    Mark.step B J i t D last p g v =
      mean (law B J i t) (reward B J D i last p g) +
        mean (law B J i t) (pass B J D i last) * v := by
  simp only [Mark.step, mean, Mark.test, reward, pass, mix, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]
theorem chain_expand (t : ℝ≥0) (p : ℝ) (g : ℝ → ℝ) (k : ℕ) (v : ℝ) :
    chain B J t D p g k v=(∑ i ∈ Finset.range k,atLevel B J D t i false p g)+
      (∏ i ∈ Finset.range k,mean (law B J i t) (pass B J D i false))*v := by
  induction k generalizing v with
  | zero => simp [chain]
  | succ k ih => rw [chain,ih,step_affine,Finset.sum_range_succ,
      Finset.prod_range_succ];unfold atLevel;ring
theorem raw_levels (t : ℝ≥0) (p : ℝ) (g : ℝ → ℝ) :
    Mark.raw B J t D p g=∑ l : Fin (J+1),atLevel B J D t l (decide (l.val=J)) p g := by
  rw [Fin.sum_univ_eq_sum_range (fun l => atLevel B J D t l (decide
    (l=J)) p g),Finset.sum_range_succ,Mark.raw,chain_expand]
  have eq : (∑ i ∈ Finset.range J,atLevel B J D t i (decide
    (i=J)) p g)=∑ i ∈ Finset.range J,atLevel B J D t i false p g := by
    apply Finset.sum_congr rfl;intro i hi;simp [(Finset.mem_range.mp hi).ne]
  rw [eq,step_affine];simp [pass,passProb,mean,atLevel]
/-- Contribution of one coordinate: the local reward at the final index and passage probability
otherwise. -/
def rawFactor (l : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) (i : Fin (l + 1)) (z : Cycle B i) :=
  if i.val=l then reward B J D i last p g z else pass B J D i false z
/-- Product of all gate factors contributing to a single stopping level and state. -/
def score (l : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) (x : states B l) :=
  ∏ i : Fin (l+1),rawFactor B J D l last p g i (x i)
theorem prefix_mean (t : ℝ≥0) (l : ℕ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) :
    (∑ x : states B l,(∏ i : Fin (l+1),law B J i t
      (x i))*score B J D l last p g x)=atLevel B J D t l last p g := by
  simp only [score,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin (l+1)) (z :
    Cycle B i) => law B J i t z*rawFactor B J D l last p g i z)]
  rw [Fin.prod_univ_castSucc,atLevel,←Fin.prod_univ_eq_prod_range _ l]
  congr 1
  · apply Finset.prod_congr rfl;intro i _
    simp [rawFactor,i.isLt.ne,mean];rfl
  · simp [rawFactor,mean];rfl
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- Mark weight for a stopping level after applying the marginal-correction kernel. -/
def correctedScore (g : ℝ → M → ℝ) (m : M) (l : Fin (J + 1)) (x : states B l) :=
  recolor (fun j => score B J D l (decide (l.val = J)) (target g j) (fun r => g r j) x)
    (fixed B J D g) m
theorem endpoint_readout (t : ℝ≥0) (g : ℝ → M → ℝ) (m : M) :
    (∑ l : Fin (J + 1),
        ∑ x : states B l,
          (∏ i : Fin (l.val + 1), law B J i t (x i)) * correctedScore B J D g m l x) =
      finalRow B J D g t m := by
  simp only [correctedScore, finalRow, recolor, mean, sampler, Real.toNNReal_coe, raw_levels,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j l => _ * fixed B J D g j m)]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  simp only [← mul_assoc, ← Finset.sum_mul, prefix_mean]
end A62U12.Flow
