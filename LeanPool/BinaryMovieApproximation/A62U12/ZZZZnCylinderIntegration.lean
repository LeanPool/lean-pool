/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZmStitchedPhases

/-! On any irregular mesh, integrate the binned microscopic history with
the physical hidden row carried across each cut. The result at finite
bin cap is exactly the masked matrix product. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Flow A62U12.Palm A62U12.Physical Matrix NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W]
omit [DecidableEq Y] in
theorem rowTotal_nonneg {p : Y → ℝ} (hp : ∀ x,
    0 ≤ p x) {K : Mat Y} (hK : positiveM K) : 0≤rowTotal p K := by
  apply Finset.sum_nonneg;
  intro x _;
  apply Finset.sum_nonneg;
  intro y _;
  exact mul_nonneg (hp x) (hK x y)
omit [Fintype Y] in
theorem mask_nonneg (c : Y → Bool) (e : Bool) : positiveM (colorMask c e) := by
  intro i j;simp only [colorMask,Matrix.diagonal_apply];split_ifs <;> norm_num
theorem marked_nonneg (K : ℝ≥0 → Mat Y) (hK : ∀ t,
    positiveM (K t)) (c : Y → Bool) (ls : List (ℝ≥0 × Bool)) :
    positiveM (markedProduct K c ls) := by
  induction ls with
  | nil => intro i j;simp [markedProduct,Matrix.one_apply];split <;> norm_num
  | cons d ls ih => exact nonneg_compose (nonneg_compose (hK d.1) (mask_nonneg c d.2)) ih
theorem abs_zero (n : ℕ) (a b : ℝ) : absInt (W:=W) n a b (fun _ => 0)=0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [absInt,ih]
theorem partition_zero (n : ℕ) (a : ℝ) (ls : List (ℝ≥0 × Bool)) : partitionInt (W:=W) n a ls
    (fun _ => 0)=0 := by
  induction ls generalizing a with
  | nil => rfl
  | cons d ls ih => simp [partitionInt,ih,abs_zero]
variable {M L : Type*} [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Physical transition expansion truncated at the given number of register crossings. -/
def cappedK (n : ℕ) (t : ℝ≥0) := partialP (Sblock A) (∑ w,gate A w) (n+1) t
/-- Route weight from the propagated starting row; zero when any color test fails. -/
def scored (p : Site A → ℝ) (c : W → Bool) (a : ℝ) (ls : List (ℝ≥0 × Bool)) (u : W) (l : Route W) :
    ℝ≥0∞ := by
  classical
  exact if passes c a ls u l then ENNReal.ofReal (rowTotal p (absMatrix (Sblock A) (gate A) a
    (meshStop a ls) l)) else 0
theorem bin_integral (n : ℕ) (c : W → Bool) (a : ℝ) (ls : List (ℝ≥0 × Bool)) (u : W) (p : Site A →
    ℝ)
    (hp : ∀ x, 0 ≤ p x) (supp : ∀ x, x.1.1 ≠ u → p x = 0) :
    partitionInt n a ls (scored A p c a ls u)=ENNReal.ofReal (rowTotal p (markedProduct
      (cappedK A n) (fun x => c x.1.1) ls)) := by
  classical
  induction ls generalizing a u p with
  | nil => simp [partitionInt,scored,passes,meshStop,absMatrix,propM,markedProduct]
  | cons d ls ih =>
    let h : ℝ := a+d.1
    let b := meshStop h ls
    let C := fun x : Site A => c x.1.1
    let D := colorMask C d.2
    let B := markedProduct (cappedK A n) C ls
    let Φ := (rowTotal p).comp ((ContinuousLinearMap.mul ℝ (Mat (Site A))).flip (D*B))
    have pk (t : ℝ≥0) : positiveM (cappedK A n t) := partial_positive _ _ (silent_positive
      A) (gate_positive A) n t
    have pb : positiveM B := marked_nonneg _ pk _ _
    have φpos (V : Mat (Site A)) (pv : positiveM V) : 0≤Φ V :=
      rowTotal_nonneg hp (nonneg_compose pv (nonneg_compose (mask_nonneg _ _) pb))
    let mat (s t : ℝ) := absMatrix (Sblock A) (gate A) s t
    have ah : a≤h := le_add_of_nonneg_right d.1.val_nonneg
    change absInt n a h _=_
    calc
      _ = absInt n a h (fun l => ENNReal.ofReal (Φ (mat a h l))) := by
        apply abs_congr; intro l ol
        let v := lastReg u l
        let q := pushRow p (mat a h l)
        have qq : ∀ x,0≤q x := fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (hp i)
          (absolute_positive _ _ (silent_positive A) (gate_positive A) a h ah l ol i x))
        have qs : ∀ x,x.1.1≠v→q x=0 := pushed_support A u p supp a h l
        have eq (r : Route W) (orr : ordered h b r) :
            scored A p c a (d::ls) u (l++r)=(if c v=d.2 then scored A q c h ls v r else 0) := by
          unfold scored;simp only [pass_cut c a d ls u l r ol orr,meshStop,
              absolute_stitch (Sblock A) (gate A) a h _ l r,pushed_total]
          by_cases e : c v=d.2 <;> simp [v,h,e,q,mat] at e ⊢
        have maskrow : pushRow q D = if c v=d.2 then q else (fun _ => 0) := by
          funext y;rw [pushed_mask]
          by_cases ey : y.1.1=v
          · simp [C,ey];split <;> rfl
          · by_cases m : c v=d.2 <;> by_cases t : C y=d.2 <;> simp [m,t,qs y ey]
        have total : Φ (mat a h l)=rowTotal (pushRow q D) B := by
          change rowTotal p (_*(D*B))=_;rw [pushed_total,pushed_total]
        rw [total,maskrow]
        by_cases yes : c v=d.2
        · simp only [yes,ite_true]
          calc
            _ = partitionInt n h ls (scored A q c h ls v) := partition_congr n h ls _ _ (fun r hr
              => by simpa [yes] using eq r hr)
            _ = _ := ih h v q qq qs
        · simp only [yes,ite_false]
          calc
            _ = partitionInt n h ls (fun _ :
              Route W => 0) := partition_congr n h ls _ _ (fun r hr => by simpa [yes] using eq r hr)
            _ = _ := by rw [partition_zero];change 0=ENNReal.ofReal (∑ x,∑ y,0*B x y);simp
      _ = ENNReal.ofReal (Φ (partialP (Sblock A) (∑ w,gate A w) (n+1) (h-a))) :=
        abs_matrix_integral _ _ (silent_positive A) (gate_positive A) n a h ah Φ φpos
      _ = _ := by
        change ENNReal.ofReal (rowTotal p (_*(D*B)))=ENNReal.ofReal (rowTotal p (_*D*B))
        simp [h,cappedK,mul_assoc]
end A62U12.Path
