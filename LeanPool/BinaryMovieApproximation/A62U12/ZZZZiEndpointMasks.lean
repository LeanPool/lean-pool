/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZhPositiveDyson

/-! Compare the actual painted endpoints (right-continuous convention) with
the microscopic initial/final binary masks on every admissible route. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical Matrix
  NormedSpace Filter
open scoped ENNReal NNReal Matrix.Norms.Operator Topology
variable {W : Type*} [Fintype W]
/-- Each listed positive duration fits within the remaining time horizon. -/
def fits : ℝ→List (ℝ×W)→Prop
  | t,[] => 0≤t
  | t,(d,_)::ls => 0<d ∧ d≤t ∧ fits (t-d) ls
theorem simplex_support (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (F H : List (ℝ × W) → ℝ → ℝ≥0∞)
    (h : ∀ ls r, fits t ls → F ls r = H ls r) :
    positiveSimplex n t F = positiveSimplex n t H := by
  induction n generalizing t F H with
  | zero => exact h [] t ht
  | succ n ih =>
    rw [positiveSimplex, positiveSimplex, h [] t ht]; congr 1
    apply setLIntegral_congr_fun measurableSet_Ioc; intro d hd; dsimp only
    apply Finset.sum_congr rfl; intro w _
    exact
      ih (t - d) (sub_nonneg.mpr hd.2) _ _
        (fun ls r hh => h ((d, w) :: ls) r ⟨hd.1, hd.2, hh⟩)
/-- Terminal register of the route, defaulting to the initial register for an empty route. -/
def lastReg (u : W) : List (ℝ×W)→W
  | [] => u
  | (_,w)::ls => lastReg w ls
omit [Fintype W] in
theorem endpoint_paint (c : W → Bool) (T s : ℝ) (hs : 0 ≤ s) (ls : List (ℝ × W))
    (ok : fits (T - s) ls) (u : W) (m : ℝ → Bool) (h : m T = c u) :
    painted c s m ls 0 = m 0 ∧ painted c s m ls T = c (lastReg u ls) := by
  induction ls generalizing s u m with
  | nil => exact ⟨rfl, h⟩
  | cons a ls ih =>
    rcases a with ⟨d, w⟩
    obtain ⟨pos, le, rest⟩ := ok
    have ne : ¬s + d ≤ 0 := by linarith
    have st : s + d ≤ T := by linarith
    have ht : fits (T - (s + d)) ls := by rwa [show T - (s + d) = T - s - d by ring]
    simpa [painted, paint, ne, st, lastReg] using
      ih (s + d) (by linarith) ht w (paint (s + d) (c w) m) (by simp [paint, st])
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem silent_positive (s : ℝ) (hs : 0 ≤ s) : positiveM (propM (Sblock A) s) := by
  intro x y
  let v (j : Site A) : ℝ := if j=y then 1 else 0
  have hv (j : Site A) : 0≤v j := by simp [v];split <;> norm_num
  have h : 0≤silent A s v x := by
    rcases x with ⟨⟨u,l⟩,i⟩;rw [silent_on];apply Finset.sum_nonneg;intro j _
    rw [killed_transition]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((transition_prob _ ⟨s,hs⟩ i).1 j)) ((A.D _ _).pos _).le) ((A.D _ _).pos _).le) (hv _)
  simpa [silent,propM,testM,v,mul_ite] using h
omit [DecidableEq L] [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem gate_positive (w : W) : positiveM (gate A w) := by
  intro x y
  simp only [gate,Eblock,Matrix.of_apply,cross]
  split
  · exact mul_nonneg (mul_nonneg (div_nonneg ((A.D _ _).exitNonneg _) ((A.D _ _).pos _).le)
    (A.reg0 _ _))
      (div_nonneg (mul_nonneg ((A.D _ _).startNonneg _) ((A.D _ _).pos _).le) (A.ppos _).le)
  · exact le_rfl
theorem terminal_register_action (q : W → ℝ) (ls : List (ℝ × W)) (r : ℝ) (x : Site A) :
    testM (stratumM (Sblock A) (gate A) r ls) (fun j => q j.1.1) x =
      micro A r ls x*q (lastReg x.1.1 ls) := by
  induction ls generalizing x with
  | nil =>
    rcases x with ⟨⟨u,l⟩,i⟩
    change silent A r _ _=silent A r (fun _ => 1) _*q u
    simp [silent_on,testM,Finset.sum_mul]
  | cons a ls ih =>
    rcases a with ⟨d,w⟩
    simp only [stratumM,test_mul]
    change silent A d (testM (gate A w) (testM _ _)) x=_
    simp only [step_gate,micro,lastReg,enter,ih,Finset.sum_mul,mul_assoc]
/-- Linear functional evaluating a propagated register observable against stationary origin
weights. -/
def originFunctional (u : W) (q : W → ℝ) : Mat (Site A)→L[ℝ]ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun K => atOrigin A u (testM K (fun x => q x.1.1))
    map_add' := by intro K H;simp [atOrigin,testM,add_mul,mul_add,Finset.sum_add_distrib]
    map_smul' := by intro b K;simp [atOrigin,testM,Finset.mul_sum,mul_assoc,mul_left_comm] }
theorem functional_stratum (u : W) (q : W → ℝ) (ls : List (ℝ × W)) (r : ℝ) :
    originFunctional A u q (stratumM (Sblock A) (gate A) r ls)=
      atOrigin A u (micro A r ls)*q (lastReg u ls) := by
  change atOrigin A u _=_;simp [atOrigin,terminal_register_action,Finset.sum_mul,mul_assoc]
omit [DecidableEq L] [DecidableEq W] [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem functional_positive (u : W) (q : W → ℝ) (hq : ∀ w,
    0 ≤ q w) (K : Mat (Site A)) (hK : positiveM K) :
    0≤originFunctional A u q K := by
  apply Finset.sum_nonneg;intro l _;apply Finset.sum_nonneg;intro i _
  apply mul_nonneg (A.pi_nonneg ..);
  apply Finset.sum_nonneg;
  intro y _;
  exact mul_nonneg (hK _ _) (hq _)
end A62U12.Path
