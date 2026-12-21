/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZHFiniteEndpoint

/-! The decision and the mark at a level use the SAME wrapped reading.
Future coordinates are independent conditional on the common current age. -/

@[expose] public section
noncomputable section
namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical MeasureTheory
open scoped NNReal
/-- Nonnegative weights summing to one on a finite carrier. -/
abbrev Prob {X : Type*} [Fintype X] (r : X → ℝ) := (∀ x,0≤r x) ∧ ∑ x,r x=1
/-- The supplied real number lies in the closed unit interval. -/
abbrev UnitI (x : ℝ) := 0≤x ∧ x≤1
theorem prob_unit {X : Type*} [Fintype X] {r : X → ℝ} (h : Prob r) (x : X) : UnitI (r x) :=
  ⟨h.1 x,(Finset.single_le_sum (s:=Finset.univ) (fun j _ => h.1 j)
    (Finset.mem_univ x)).trans_eq h.2⟩
theorem mix_unit {w a b : ℝ} (hw : UnitI w) (ha : UnitI a) (hb : UnitI b) : UnitI (mix w a b) := by
  unfold mix
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) ha.1) (mul_nonneg hw.1 hb.1)
  · have leftBound := mul_le_of_le_one_right (sub_nonneg.mpr hw.2) ha.2
    have rightBound := mul_le_of_le_one_right hw.1 hb.2
    linarith only [leftBound, rightBound]
theorem mix_error {w a b : ℝ} (hw : UnitI w) (ha : UnitI a) (hb : UnitI b) : |mix w a b-a|≤w := by
  rw [show mix w a b-a=w*(b-a) by unfold mix;ring,abs_mul,abs_of_nonneg hw.1]
  exact mul_le_of_le_one_right hw.1 (abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩)
/-- Finite weighted mean of a real-valued observable. -/
def mean {X : Type*} [Fintype X] (r f : X → ℝ) := ∑ x,r x*f x
theorem mean_unit {X : Type*} [Fintype X] {r f : X → ℝ} (hr : Prob r) (hf : ∀ x, UnitI (f x)) :
    UnitI (mean r f) := by
  refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (hr.1 _) (hf x).1),?_⟩
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_of_le_one_right (hr.1 x)
    (hf x).2)).trans_eq hr.2
theorem mean_fluct {X : Type*} [Fintype X] {r f : X → ℝ} (hr : Prob r) (u : ℝ) :
    |mean r f-u|≤mean r (fun x => |f x-u|) := by
  rw [show mean r f-u=∑ x,r x*(f x-u) by
    simp only [mean,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hr.2,one_mul]]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq; apply Finset.sum_congr rfl; intro x _
  rw [abs_mul,abs_of_nonneg (hr.1 x)]
/-- Deterministic continuation decision: near a threshold and not yet at the final level. -/
def hard (last : Bool) (D : Finset ℝ) (a r : ℝ) := !last && decide (gate D a r)
/-- Randomized continuation probability, forced to zero at the final level. -/
def passProb (last : Bool) (D : Finset ℝ) (a w r : ℝ) :=
  if last then 0 else mix w (bit (gate D a r)) (1/2)
/-- Interpolate between a local emission and the continuation value using the randomized gate. -/
def test (last : Bool) (D : Finset ℝ) (a w p : ℝ) (g : ℝ → ℝ) (tail r : ℝ) :=
  mix (passProb last D a w r) (mix w (g r) p) tail
/-- Deterministic comparison test: continue near a threshold, otherwise emit the current value. -/
def plain (last : Bool) (D : Finset ℝ) (a : ℝ) (g : ℝ → ℝ) (tail r : ℝ) :=
  if hard last D a r then tail else g r
theorem pass_unit {w : ℝ} (hw : UnitI w) (last D a r) : UnitI (passProb last D a w r) := by
  cases last
  · exact mix_unit hw (bit_range _) ⟨by norm_num,by norm_num⟩
  · exact (show UnitI (0:ℝ) from ⟨le_rfl,by norm_num⟩)
theorem test_near {w p tail : ℝ} {g : ℝ → ℝ} (hw : UnitI w) (hp : UnitI p) (ht : UnitI tail) (hg :
    ∀ r, UnitI (g r))
    (last D a r) : |test last D a w p g tail r - plain last D a g tail r| ≤ 2*w := by
  let m := mix w (g r) p
  have h : |m-g r|≤w := mix_error hw (hg r) hp
  have hu : UnitI m := mix_unit hw (hg r) hp
  have hw2 : UnitI (w/2) := ⟨by linarith [hw.1],by linarith [hw.2]⟩
  cases last
  · by_cases b : gate D a r
    · change |mix (passProb false D a w r) m tail - plain false D a g tail r|≤2*w
      have eq : mix (passProb false D a w
        r) m tail=mix (w/2) tail m := by simp [passProb,b,bit,mix];ring
      rw [eq,show plain false D a g tail r=tail by simp [plain,hard,b]]
      linarith only [mix_error hw2 ht hu,hw.1]
    · change |mix (passProb false D a w r) m tail - plain false D a g tail r|≤2*w
      rw [show passProb false D a w r=w/2 by simp [passProb,b,bit,mix];ring,
        show plain false D a g tail r=g r by simp [plain,hard,b]]
      linarith only [abs_sub_le (mix (w/2) m tail) m (g r),mix_error hw2 hu ht,h,hw.1]
  · change |mix 0 m tail-g r|≤2*w
    rw [show mix 0 m tail=m by simp [mix]]; linarith only [h,hw.1]
/-- Average one randomized test over the distribution of ring sites. -/
def step (B J i : ℕ) (t : ℝ≥0) (D : Finset ℝ) (last : Bool) (p : ℝ) (g : ℝ → ℝ) (v : ℝ) :=
  mean (law B J i t) (fun s => test last D (width J i) (d (4*J)) p g v (value B i s))
/-- Compose the first `k` level tests around the supplied continuation value. -/
def chain (B J : ℕ) (t : ℝ≥0) (D : Finset ℝ) (p : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0,v => v
  | k+1,v => chain B J t D p g k (step B J k t D false p g v)
/-- Output of the full adaptive sampler including its terminal test. -/
def raw (B J : ℕ) (t : ℝ≥0) (D : Finset ℝ) (p : ℝ) (g : ℝ → ℝ) :=
  chain B J t D p g J (step B J J t D true p g p)
variable {M : Type*} [Fintype M]
theorem step_prob (B J i : ℕ) (t : ℝ≥0) (D last) {p v : M → ℝ} {g : ℝ → M → ℝ} (hp : Prob p)
    (hg : ∀ r, Prob (g r)) (hv : Prob v) :
    Prob (fun m => step B J i t D last (p m) (fun r => g r m) (v m)) := by
  have hw : UnitI (d (4 * J)) := ⟨(d_pos _).le, d_one _⟩
  constructor
  · intro m; apply (mean_unit (mixed_law ..) _).1
    intro s;
    exact
      mix_unit (pass_unit hw ..) (mix_unit hw (prob_unit (hg _) _) (prob_unit hp _))
        (prob_unit hv _)
  · unfold step mean; rw [Finset.sum_comm];
    simp only [← Finset.mul_sum, test, mix, Finset.sum_add_distrib, hv.2, hp.2, (hg _).2]
    simpa [← Finset.mul_sum, hv.2, hp.2, (hg _).2] using (mixed_law B J i t).2
theorem raw_prob (B J : ℕ) (t : ℝ≥0) (D) {p : M → ℝ} {g : ℝ → M → ℝ} (hp : Prob p)
    (hg : ∀ r, Prob (g r)) : Prob (fun m => raw B J t D (p m) (fun r => g r m)) := by
  have h (k : ℕ) (v : M → ℝ) (hv : Prob v) :
    Prob (fun m => chain B J t D (p m) (fun r => g r m) k (v m)) := by
    induction k generalizing v with
    | zero => exact hv
    | succ k ih => exact ih _ (step_prob B J k t D false hp hg hv)
  exact h J _ (step_prob B J J t D true hp hg hp)
end A62U12.Mark
