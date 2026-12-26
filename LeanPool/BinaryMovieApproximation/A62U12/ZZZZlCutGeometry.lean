/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZkAbsoluteCuts

/-! Geometric and readout bookkeeping at deterministic observation cuts.
Knots at a cut belong to the preceding bin, and are read after the jump. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow
open scoped ENNReal NNReal
variable {W : Type*} [Fintype W]
/-- Route times increase strictly, starting after `a` and ending no later than `b`. -/
def ordered (a b : ℝ) : Route W→Prop
  | [] => True
  | (x,_)::ls => x∈Ioc a b ∧ ordered x b ls
omit [Fintype W] in
theorem ordered_lower {a h b : ℝ} {l : Route W} (ah : a ≤ h) (ok : ordered h b l) :
    ordered a b l := by
  cases l with
  | nil => trivial
  | cons p ls => exact ⟨⟨ah.trans_lt ok.1.1,ok.1.2⟩,ok.2⟩
omit [Fintype W] in
theorem ordered_append {a h b : ℝ} (ah : a ≤ h) (hb : h ≤ b) (l r : Route W) (ol : ordered a h l)
    (orr : ordered h b r) :
    ordered a b (l++r) := by
  induction l generalizing a with
  | nil => exact ordered_lower ah orr
  | cons x l ih => exact ⟨⟨ol.1.1,ol.1.2.trans hb⟩,ih ol.1.2 ol.2⟩
theorem abs_congr (n : ℕ) (a b : ℝ) (F H : Route W → ℝ≥0∞) (eq : ∀ l,
    ordered a b l → F l = H l) : absInt n a b F=absInt n a b H := by
  induction n generalizing a F H with
  | zero => exact eq [] trivial
  | succ n ih =>
    rw [absInt,absInt,eq [] trivial];congr 1
    apply setLIntegral_congr_fun measurableSet_Ioc;intro x hx;dsimp only
    apply Finset.sum_congr rfl;intro w _
    exact ih _ _ _ (fun l h => eq ((x,w)::l) ⟨hx,h⟩)
theorem partition_congr (n : ℕ) (a : ℝ) (ls : List (ℝ≥0 × Bool)) (F H : Route W → ℝ≥0∞)
    (eq : ∀ l, ordered a (meshStop a ls) l → F l = H l) :
    partitionInt n a ls F = partitionInt n a ls H := by
  induction ls generalizing a F H with
  | nil => exact eq [] trivial
  | cons d ls ih =>
    apply abs_congr; intro l hl
    exact
      ih _ _ _
        (fun r hr =>
          eq (l ++ r)
            (ordered_append (le_add_of_nonneg_right d.1.val_nonneg) (mesh_forward ..) l r hl hr))
/-- Read the register by applying updates at or before the specified time. -/
def readReg (u : W) (t : ℝ) : Route W→W
  | [] => u
  | (x,w)::ls => readReg (if x≤t then w else u) t ls
omit [Fintype W] in
theorem read_append (u : W) (t : ℝ) (l r : Route W) :
    readReg u t (l++r)=readReg (readReg u t l) t r := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => exact ih _
omit [Fintype W] in
theorem read_before {a b t : ℝ} (ht : t ≤ a) (l : Route W) (hl : ordered a b l) (u : W) :
    readReg u t l=u := by
  induction l generalizing a u with
  | nil => rfl
  | cons x l ih =>
    have h := ht.trans_lt hl.1.1
    simp [readReg,h.not_ge,ih h.le hl.2]
omit [Fintype W] in
theorem read_after {a b t : ℝ} (ht : b ≤ t) (l : Route W) (hl : ordered a b l) (u : W) :
    readReg u t l=lastReg u l := by
  induction l generalizing a u with
  | nil => rfl
  | cons x l ih => simp [readReg,lastReg,hl.1.2.trans ht,ih hl.2]
/-- Test the route’s color at each prescribed cumulative mesh time. -/
def passes (c : W → Bool) (a : ℝ) : List (ℝ≥0×Bool)→W→Route W→Prop
  | [],_,_ => True
  | (d,b)::ls,u,l => c (readReg u (a+d) l)=b ∧ passes c (a+d) ls u l
omit [Fintype W] in
theorem pass_suffix (c : W → Bool) (ls : List (ℝ≥0 × Bool)) (a h z : ℝ) (hz : h ≤ z) (u : W)
    (l r : Route W) (hl : ordered a h l) :
    passes c z ls u (l++r) ↔ passes c z ls (lastReg u l) r := by
  induction ls generalizing z with
  | nil => rfl
  | cons d ls ih =>
    have le : h≤z+d.1 := hz.trans (le_add_of_nonneg_right d.1.val_nonneg)
    simp [passes,read_append,read_after le l hl,ih _ le]
omit [Fintype W] in
theorem pass_cut [Finite W] (c : W → Bool) (a : ℝ) (d : ℝ≥0 × Bool) (ls : List (ℝ≥0 × Bool)) (u : W)
    (l r : Route W) (hl : ordered a (a + d.1) l) (hr : ordered (a + d.1) (meshStop (a +
        d.1) ls) r) :
    passes c a (d::ls) u (l++r) ↔ c (lastReg u l)=d.2 ∧ passes c (a+d.1) ls (lastReg u l) r := by
  let : Fintype W := Fintype.ofFinite W
  simp only [passes,read_append,read_after le_rfl l hl,read_before le_rfl r hr,
    pass_suffix c ls a (a+d.1) _ le_rfl u l r hl]
omit [Fintype W] in
theorem paint_read (c : W → Bool) (t a : ℝ) (l : Route W) (m : ℝ → Bool) (u : W) (hm : m t = c u) :
    painted c a m (gaps a l) t=c (readReg u t l) := by
  induction l generalizing a u m with
  | nil => exact hm
  | cons x l ih =>
    simp only [gaps,painted,readReg,add_sub_cancel]
    exact ih x.1 (paint x.1 (c x.2) m) _ (by by_cases h : x.1≤t <;> simp [paint,h,hm])
end A62U12.Path
