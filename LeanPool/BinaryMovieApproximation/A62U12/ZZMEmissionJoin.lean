/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZLWeightedRecolor

/-! Precise one-visit theorem: correction is ON the stopping mark row;
pooling, target marginal, retained diagonal, weighted error and positive
restart scores refer to the same finite S6 virtual endpoint sampler. -/

@[expose] public section
noncomputable section

namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical MeasureTheory Set Real
open scoped NNReal
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M] in
private theorem push_mix (w : ℝ) (a b : M → ℝ) (K : M → M → ℝ) (j : M) :
    recolor (fun i => mix w (a i) (b i)) K j = mix w (recolor a K j) (recolor b K j) := by
  simp only [recolor, mean, mix, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
omit [DecidableEq M] in
private theorem push_step (B J i : ℕ) (t : ℝ≥0) (D last) (p : M → ℝ) (g : ℝ → M → ℝ)
    (v : M → ℝ) (K : M → M → ℝ) (j : M) :
    recolor (fun m => step B J i t D last (p m) (fun r => g r m) (v m)) K j =
      step B J i t D last (recolor p K j) (fun r => recolor (g r) K j) (recolor v K j) := by
  unfold step; change (∑ m, (∑ s, law B J i t s * _) * K m j) = _
  simp only [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; congr 1
  change recolor (fun m => mix _ (mix _ (g _ m) (p m)) (v m)) K j = _
  rw [push_mix, push_mix]; rfl
omit [DecidableEq M] in
theorem edit_at_readout (B J : ℕ) (t : ℝ≥0) (D : Finset ℝ) (p : M → ℝ) (g : ℝ → M → ℝ)
    (K : M → M → ℝ) (j : M) :
    recolor (fun m => raw B J t D (p m) (fun r => g r m)) K j =
      raw B J t D (recolor p K j) (fun r => recolor (g r) K j) := by
  classical
  have h (k : ℕ) (v : M → ℝ) :
    recolor (fun m => chain B J t D (p m) (fun r => g r m) k (v m)) K j =
      chain B J t D (recolor p K j) (fun r => recolor (g r) K j) k (recolor v K j) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => simp only [chain]; rw [ih, push_step]
  unfold raw; rw [h, push_step]
/-- Target marginal probability of a mark after integrating out age. -/
def target (g : ℝ → M → ℝ) (m : M) :=
  marginal (fun t => g t m)
/-- Adaptive raw emission weight for the indicated age and mark. -/
def sampler (B J : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) (t : ℝ) (m : M) :=
  raw B J t.toNNReal D (target g m) (fun r => g r m)
/-- Recoloring kernel that adjusts the sampler marginal to the target marginal. -/
def fixed (B J : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) :=
  edit (target (sampler B J D g)) (target g)
/-- Conditional emission row after applying the marginal-correction kernel. -/
def finalRow (B J : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) (t : ℝ) :=
  recolor (sampler B J D g t) (fixed B J D g)
/-- Stochasticity, target marginal and approximation guarantees for the corrected sampled marks. -/
structure Guarantees (B J : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) (a : ℝ) : Prop where
  stochastic : ∀ i,Prob (fixed B J D g i)
  normalized : ∀ t,Prob (finalRow B J D g t)
  marginal_eq : ∀ j,target (finalRow B J D g) j=target g j
  retention : ∀ i,1/2≤fixed B J D g i i
  editRisk : ∀ i,1-fixed B J D g i i≤markAccuracyConstant D*d J/a
  localFloor : ∀ r m,d (4*J)*a/2 ≤
    recolor (fun i => mix (d (4*J)) (g r i) (target g i)) (fixed B J D g) m
  integrated : ∀ m, loss (fun t => finalRow B J D g t m) (fun t => g t m)
    ≤ (markAccuracyConstant D*d J)*(1+2/a)
theorem marked_emission (B J : ℕ) (hB : 2 ^ (4 * J) ≤ B) (D : Finset ℝ) (g : ℝ → M → ℝ)
    (hg : ∀ t, Prob (g t)) (mg : ∀ m, Measurable (fun t => g t m))
    (cg : ∀ m, Cells D (fun r => g r m)) {a : ℝ} (ha : 0 < a) (low : ∀ m, a ≤ target g m)
    (fine : markAccuracyConstant D * d J ≤ a / 2) : Guarantees B J D g a := by
  let p := target g; let r := sampler B J D g; let q := target r
  let K := fixed B J D g; let e := markAccuracyConstant D*d J
  have hp : Prob p := marginal_prob hg mg
  have hr t : Prob (r t) := raw_prob B J t.toNNReal D hp hg
  have mr m : Measurable (fun t => r t m) := raw_meas B J D (p m) (fun t => g t m)
  have hq : Prob q := marginal_prob hr mr
  have eq : ∑ i,q i=∑ i,p i := hq.2.trans hp.2.symm
  have err m : loss (fun t => r t m) (fun t => g t m)≤e :=
    raw_loss B J hB (prob_unit hp m) (fun t => prob_unit (hg t) m) (mg m) (cg m)
  have diff m : |q m-p m|≤e := (marginal_gap (mr m) (mg m) (fun t => prob_unit (hr t) m)
    (fun t => prob_unit (hg t) m)).trans (err m)
  have st := edit_stochastic hq.1 hp.1 eq
  have hK i : Prob (K i) := ⟨st.1 i,st.2 i⟩
  have risk i : 1-K i i≤e/a := edit_budget ha low diff i
  have diag i : 1/2≤K i i := retained_half ha low diff fine i
  refine ⟨hK,fun t => recolor_prob (hr t) hK,?_,diag,risk,?_,?_⟩
  · intro j; exact (project_marginal (K:=K) hr mr j).trans (exactly_balanced hq.1 hp.1 eq j)
  · intro y m; let b i := mix (d (4*J)) (g y i) (p i)
    have hw : UnitI (d (4*J)) := ⟨(d_pos _).le,d_one _⟩
    have b0 i : 0≤b i := (mix_unit hw (prob_unit (hg y) i) (prob_unit hp i)).1
    have lb : d (4*J)*a≤b m := by
      unfold b mix
      linarith only [mul_le_mul_of_nonneg_left (low m) hw.1,mul_nonneg (sub_nonneg.mpr hw.2)
        ((hg y).1 m)]
    have l := Finset.single_le_sum (s:=Finset.univ) (fun i _ => mul_nonneg (b0 i)
      ((hK i).1 m)) (Finset.mem_univ m)
    exact (by linarith only [mul_le_mul lb (diag m) (by norm_num : (0:ℝ)≤1/2) (b0 m)] :
      d (4*J)*a/2≤b m*K m m).trans l
  · intro m; change loss _ _ ≤ e*(1+2/a)
    have h := corrected_loss hr hg mr mg hK risk m
    calc
      _ ≤ _ := h
      _ ≤ e+2*(e/a) := add_le_add (err m) le_rfl
      _ = _ := by ring
end A62U12.Mark
