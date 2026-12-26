/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZjTwoTimePhysical

/-! Absolute boundary times remove the obstruction to cutting a time simplex
at a deterministic observation. A global cap and binwise caps form a
two-sided sandwich, without rearranging a conditional or signed integral. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow
open scoped ENNReal NNReal
variable {W : Type*} [Fintype W]
/-- List of time and register pairs encoding a marked route. -/
abbrev Route (W : Type*) := List (ℝ×W)
/-- Integrate marked routes with strictly increasing times in `(a,b]` up to a length cap. -/
def absInt : ℕ→ℝ→ℝ→(Route W→ℝ≥0∞)→ℝ≥0∞
  | 0,_,_,F => F []
  | n+1,a,b,F => F []+∫⁻ x in Ioc a b,∑ w,absInt n x b (fun ls => F ((x,w)::ls))
/-- Convert absolute event times into increments from the previous event. -/
def gaps (a : ℝ) : Route W→Route W
  | [] => []
  | (x,w)::ls => (x-a,w)::gaps x ls
/-- Return the last route time or the given starting time if the route is empty. -/
def endTime (a : ℝ) : Route W→ℝ
  | [] => a
  | (x,_)::ls => endTime x ls
theorem shift_lintegral (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioc 0 (b-a),g (x+a))=∫⁻ x in Ioc a b,g x := by
  let e : MeasurableEmbedding (fun x : ℝ => x+a) :=
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have pre : (fun x : ℝ => x+a) ⁻¹' Ioc a b=Ioc 0 (b-a) := by ext x;simp
  conv_rhs => rw [←map_add_right_eq_self volume a,e.restrict_map,e.lintegral_map,pre]
theorem simplex_absolute (n : ℕ) (a b : ℝ) (F : Route W → ℝ → ℝ≥0∞) :
    positiveSimplex n (b-a) F=absInt n a b (fun ls => F (gaps a ls) (b-endTime a ls)) := by
  induction n generalizing a F with
  | zero => rfl
  | succ n ih =>
    rw [positiveSimplex,absInt];apply congrArg₂ (·+·) rfl
    rw [←shift_lintegral a b];apply setLIntegral_congr_fun measurableSet_Ioc;intro d _;dsimp only
    apply Finset.sum_congr rfl;intro w _
    rw [show b-a-d=b-(d+a) by ring,ih]
    simp [gaps,endTime]
theorem abs_mono_test (n : ℕ) (a b : ℝ) {F G : Route W → ℝ≥0∞} (h : ∀ ls,
    F ls ≤ G ls) : absInt n a b F≤absInt n a b G := by
  induction n generalizing a F G with
  | zero => exact h []
  | succ n ih =>
    rw [absInt,absInt];apply add_le_add (h [])
    apply lintegral_mono;intro d;exact Finset.sum_le_sum (fun w _ => ih d (fun ls => h ((d,w)::ls)))
theorem abs_mono_cap (a b : ℝ) (F : Route W → ℝ≥0∞) : Monotone (fun n => absInt n a b F) := by
  apply monotone_nat_of_le_succ;intro n
  induction n generalizing a F with
  | zero => exact le_add_right le_rfl
  | succ n ih =>
    rw [absInt,absInt];apply add_le_add_right
    apply lintegral_mono;intro d;exact Finset.sum_le_sum (fun w _ => ih d _)
theorem abs_cut (n : ℕ) (a h b : ℝ) (lo : a ≤ h) (hi : h ≤ b) (F : Route W → ℝ≥0∞) :
    absInt (n+1) a b F=absInt (n+1) h b F+
      ∫⁻ x in Ioc a h,∑ w,absInt n x b (fun ls => F ((x,w)::ls)) := by
  have ed : Disjoint (Ioc h b) (Ioc a h) := Set.disjoint_left.mpr (fun _ hx hy => hx.1.not_ge hy.2)
  have un : Ioc h b ∪ Ioc a h=Ioc a b := by
    ext x;simp only [mem_union, mem_Ioc];constructor
    · rintro (p | p)
      · exact ⟨lo.trans_lt p.1, p.2⟩
      · exact ⟨p.1, p.2.trans hi⟩
    · intro p
      by_cases hx : x ≤ h
      · exact Or.inr ⟨p.1, hx⟩
      · exact Or.inl ⟨lt_of_not_ge hx, p.2⟩
  rw [absInt,absInt,←un,lintegral_union measurableSet_Ioc ed,add_assoc]
/-- m is the second-bin cap. Lower compares a common global cap (n≤m);
upper accounts for a possible n+m crossings across the cut. -/
theorem two_cap_bounds (n m : ℕ) (a h b : ℝ) (lo : a ≤ h) (hi : h ≤ b) (F : Route W → ℝ≥0∞) :
    let B := absInt n a h (fun l => absInt m h b (fun r => F (l++r)))
    (n≤m→absInt n a b F≤B) ∧ B≤absInt (n+m) a b F := by
  induction n generalizing a F with
  | zero =>
    simp only [absInt,List.nil_append,Nat.zero_add]
    refine ⟨fun _ => abs_mono_cap h b F (Nat.zero_le m),?_⟩
    cases m with
    | zero => exact le_rfl
    | succ m => rw [abs_cut m a h b lo hi F];exact le_add_right le_rfl
  | succ n ih =>
    dsimp only
    let G x w := fun ls => F ((x,w)::ls)
    have low (hcap : n+1≤m) : absInt (n+1) a b F≤absInt (n+1) a h (fun l => absInt m h b (fun r => F
      (l++r))) := by
      rw [abs_cut n a h b lo hi F];conv_rhs => rw [absInt]
      apply add_le_add (abs_mono_cap h b F hcap)
      apply setLIntegral_mono' measurableSet_Ioc;intro x hx
      apply Finset.sum_le_sum;
      intro w _;
      exact (ih x hx.2 (G x w)).1 (Nat.le_trans (Nat.le_succ n) hcap)
    refine ⟨low,?_⟩
    rw [Nat.succ_add,abs_cut (n+m) a h b lo hi];conv_lhs => rw [absInt]
    apply add_le_add (abs_mono_cap h b F (by omega))
    apply setLIntegral_mono' measurableSet_Ioc;intro x hx
    apply Finset.sum_le_sum;intro w _;exact (ih x hx.2 (G x w)).2
/-- Endpoint obtained by summing observation-mesh increments from the specified origin. -/
def meshStop (a : ℝ) : List (ℝ≥0×Bool)→ℝ
  | [] => a
  | (d,_)::ls => meshStop (a+d) ls
theorem mesh_forward (a : ℝ) (ls : List (ℝ≥0 × Bool)) : a≤meshStop a ls := by
  induction ls generalizing a with
  | nil => rfl
  | cons d ls ih => exact (le_add_of_nonneg_right d.1.val_nonneg).trans (ih _)
/-- Integrate over successive mesh intervals and concatenate the resulting routes. -/
def partitionInt (n : ℕ) (a : ℝ) : List (ℝ≥0×Bool)→(Route W→ℝ≥0∞)→ℝ≥0∞
  | [],F => F []
  | (d,_)::ls,F => absInt n a (a+d) (fun l => partitionInt n (a+d) ls (fun r => F (l++r)))
theorem partitions_sandwich (n : ℕ) (a : ℝ) (ls : List (ℝ≥0 × Bool)) (F : Route W → ℝ≥0∞) :
    absInt n a (meshStop a ls) F≤partitionInt n a ls F ∧
    partitionInt n a ls F≤absInt ((ls.length+1)*n) a (meshStop a ls) F := by
  induction ls generalizing a F with
  | nil =>
    have e (i : ℕ) : absInt i a a F=F [] := by cases i <;> simp [absInt]
    simp [meshStop,partitionInt,e]
  | cons d ls ih =>
    let h := a+d.1
    let b := meshStop h ls
    have lo : a≤h := le_add_of_nonneg_right d.1.val_nonneg
    have hi : h≤b := mesh_forward ..
    constructor
    · exact ((two_cap_bounds n n a h b lo hi F).1 le_rfl).trans
        (abs_mono_test _ _ _ (fun l => (ih h (fun r => F (l++r))).1))
    · have up := (abs_mono_test n a h (fun l => (ih h (fun r => F (l++r))).2)).trans
        (two_cap_bounds n ((ls.length+1)*n) a h b lo hi F).2
      simpa [partitionInt,meshStop,h,b,two_mul,Nat.add_mul,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm] using up
theorem partition_sup (a : ℝ) (ls : List (ℝ≥0 × Bool)) (F : Route W → ℝ≥0∞) :
    (⨆ n,partitionInt n a ls F)=⨆ n,absInt n a (meshStop a ls) F := by
  apply le_antisymm
  · exact iSup_le fun n => (partitions_sandwich n a ls F).2.trans (le_iSup (fun k => absInt k a
    (meshStop a ls) F) _)
  · exact iSup_le fun n => (partitions_sandwich n a ls F).1.trans (le_iSup
    (fun k => partitionInt k a ls F) n)
end A62U12.Path
