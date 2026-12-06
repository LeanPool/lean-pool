/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Cells

/-!
# Collision in general
-/

@[expose] public section
noncomputable section
open C185Grade C185Physical MeasureTheory Polynomial
namespace C185General
/-- Population data, not an assumption on finite-width laws or tests: by
word_counts and length_bound this compares 15 (k=3) or 32 (k=4) coefficients. -/
def MatchTo (k : ℕ) (μ ν : Measure ℝ) (c b : ℝ) :=
  ∀ (m : ℕ), 0 < m → ∀ w : Word m, e w≤k → alpha w μ c=alpha w ν b

theorem match_symm {k μ ν c b} (M : MatchTo k μ ν c b) : MatchTo k ν μ b c :=
  fun m hm w h => (M m hm w h).symm

private theorem empty_alpha (w : Word 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    alpha w μ c=1 := by
  have z : ∀ i : Fin 1,d w i=0 := by intro i;fin_cases i;rfl
  have t : orderCone (rel w) (d w)=Set.univ := Set.eq_univ_of_forall fun x i j ⟨k,_⟩ => Fin.elim0 k
  simp [alpha,C185Grade.coeff,t,amplitude,z,weight]
theorem run_match {k μ ν c b} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : 3 ≤ k) (M : MatchTo k μ ν c b) : RunsMatch μ ν c b := by
  intro m a ha d' D he
  obtain ⟨w,rfl⟩ := represents a ha
  have eq := profile_unique D (profile w);subst d'
  change alpha w μ c=alpha w ν b
  by_cases h : m=0
  · subst m;rw [empty_alpha,empty_alpha]
  · exact M _ (by omega) _ (by change (∑ i,d w i)≤k;omega)

theorem same_run_poly {μ ν c b} (M : MatchTo 4 μ ν c b) {m} (w : Word m) :
    runPoly w μ c=runPoly w ν b := by
  by_cases h : m=0
  · simp [runPoly,h]
  by_cases z : e w≤4
  · simp [runPoly,h,z,M m (by omega) w z,M 3 (by decide) mate known_costs.2.2.1.le]
  · simp [runPoly,h,z]
theorem same_test_poly {μ ν c b} (M : MatchTo 4 μ ν c b) :
    ∀ m (a : Cell m), testPoly μ c a=testPoly ν b a := by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a;rw [testPoly,testPoly];split
    next h =>
      rw [ih _ h.choose.isLt,ih _ (by have := h.choose.isLt;omega : m-h.choose.val-1<m)]
    next => exact same_run_poly M _
theorem same_cell_poly {μ ν c b} (M : MatchTo 4 μ ν c b) {m} (y : Cell m) :
    cellPoly μ c y=cellPoly ν b y := by simp only [cellPoly,same_test_poly M]
theorem path_fifth {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ} (H : LinearTail μ c r) (K :
      LinearTail ν b t)
    (M : MatchTo 4 μ ν c b) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ s, 0<s → s≤1 → s≤r → s≤t →
      C185Poisson.tv (C185Square.cellMass m μ s) (C185Square.cellMass m ν s) ≤ C*s^5 := by
  choose A ha fa using (cell_fits H (m:=m));choose B hb fb using (cell_fits K (m:=m))
  refine ⟨(∑ y,(A y+B y))/2,div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (ha i) (hb i))
    (by norm_num),?_⟩
  intro s hs h1 hr ht
  have g (y : Cell m) : |C185Square.cellMass m μ s y - C185Square.cellMass m ν s y| ≤ (A y+B
    y)*s^5 := by
    have p := fa y s hs h1 hr;have q := fb y s hs h1 ht
    rw [same_cell_poly M] at p
    rw [add_mul]
    exact (abs_sub_le ..).trans (add_le_add p (by rw [abs_sub_comm];exact q))
  have summ := Finset.sum_le_sum (s:=Finset.univ) fun y _ => g y
  rw [←Finset.sum_mul] at summ
  rw [C185Poisson.tv,tsum_fintype];linarith
end C185General
