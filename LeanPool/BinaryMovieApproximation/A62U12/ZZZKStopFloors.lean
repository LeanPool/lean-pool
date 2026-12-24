/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZJRingFloors

/-! All mark, gate, stop and score bounds are read off the corrected
physical machine before conditioning, also at the last forced stop. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Accuracy A62U12.Mark A62U12.Work A62U12.Physical
variable {M : Type*} [Fintype M] [DecidableEq M]
theorem score_split (B J : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) (m : M) (l : Fin (J + 1)) (x :
    states B l) :
    correctedScore B J D g m l x =
      (∏ i : Fin l.val,pass B J D i false (x i.castSucc)) *
      (1-pass B J D l (decide (l.val=J)) (x (Fin.last l.val))) *
      recolor (fun j => mix (d (4*J)) (g (value B l (x (Fin.last l.val))) j)
        (target g j)) (fixed B J D g) m := by
  have e (j : M) : Flow.score B J D l (decide (l.val=J)) (target g j) (fun r => g r j) x =
      (∏ i : Fin l.val,pass B J D i false (x i.castSucc)) *
      (1-pass B J D l (decide (l.val=J)) (x (Fin.last l.val))) *
      mix (d (4*J)) (g (value B l (x (Fin.last l.val))) j) (target g j) := by
    rw [Flow.score, Fin.prod_univ_castSucc]
    have hprod :
        (∏ i : Fin l.val, rawFactor B J D l (decide (l.val = J))
          (target g j) (fun r => g r j) i.castSucc (x i.castSucc)) =
        ∏ i : Fin l.val, pass B J D i false (x i.castSucc) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [rawFactor, i.isLt.ne]
    rw [hprod, rawFactor, ite_eq_left (Fin.val_last l.val), reward, mul_assoc]
    simp only [Fin.val_last]
  simp only [correctedScore,recolor,mean,e,mul_assoc,Finset.mul_sum]
theorem decision_bounds (B J : ℕ) (D : Finset ℝ) (i : ℕ) (x : Cycle B i) :
    d (4*J+1)≤pass B J D i false x ∧ d (4*J+1)≤1-pass B J D i false x := by
  have a := d_one (4*J);rw [d_add];simp only [d,pow_one] at a ⊢
  simp only [Flow.pass,passProb,Bool.false_eq_true,ite_false,mix,bit,d];
  split <;> constructor <;> linarith
theorem scaled_score_bounds (B J k : ℕ) (D : Finset ℝ) (g : ℝ → M → ℝ) {a w : ℝ}
    (G : Guarantees B J D g a) (hg : ∀ t, Prob (g t)) (mg : ∀ m, Measurable (fun t => g t m))
    (hw : 0 < w) (hw1 : w ≤ 1) (hmin : d k ≤ w * a) (m : M) (l : Fin (J + 1)) (x : states B l) :
    d ((4*J+1)*(J+2)+k)≤w*correctedScore B J D g m l x ∧ w*correctedScore B J D g m l x≤1 := by
  let p := ∏ i : Fin l.val,pass B J D i false (x i.castSucc)
  let s := 1-pass B J D l (decide (l.val=J)) (x (Fin.last l.val))
  let v := value B l (x (Fin.last l.val))
  let r := recolor (fun j => mix (d (4*J)) (g v j) (target g j)) (fixed B J D g)
  have r1 : Prob r := by
    apply recolor_prob _ G.stochastic
    constructor
    · exact fun j => (mix_unit ⟨(d_pos _).le,d_one _⟩ (prob_unit (hg _) _) (prob_unit
      (marginal_prob hg mg) _)).1
    · simp [mix,Finset.sum_add_distrib,←Finset.mul_sum,(hg _).2,(marginal_prob hg mg).2,target]
  have hp : d ((4*J+1)*J)≤p :=
      product_floor (by omega : l.val≤J) _ (fun i => (decision_bounds ..).1)
  have hp1 : p≤1 := Finset.prod_le_one₀ (fun i _ => (pass_strict B J D i _).1.le) (fun i _ =>
    (pass_strict B J D i _).2.le)
  have hs : d (4*J+1)≤s ∧ s≤1 := by
    by_cases e : l.val=J
    · simpa [s,e,Flow.pass,passProb] using d_one (4*J+1)
    · simp only [s,decide_eq_false e];exact ⟨(decision_bounds ..).2,
        sub_le_self _ (pass_strict ..).1.le⟩
  have hr : d (4*J+1)*d k≤w*r m := by
    calc
      _ ≤ d (4*J+1)*(w*a) := mul_le_mul_of_nonneg_left hmin (d_pos _).le
      _ = w*(d (4*J)*a/2) := by rw [d_add (4*J) 1];rw [show d 1=(1/2:ℝ) by norm_num [d]];ring
      _ ≤ w*r m := mul_le_mul_of_nonneg_left (G.localFloor v m) hw.le
  rw [score_split]
  change _≤w*(p*s*r m) ∧ w*(p*s*r m)≤1
  constructor
  · rw [show (4*J+1)*(J+2)+k=((4*J+1)*J+(4*J+1))+((4*J+1)+k) by ring,
      d_add ((4*J+1)*J+(4*J+1)) ((4*J+1)+k),d_add ((4*J+1)*J) (4*J+1),d_add (4*J+1) k]
    calc
      _ ≤ (p*s)*(w*r m) := mul_le_mul (mul_le_mul hp hs.1 (d_pos _).le ((d_pos _).le.trans hp)) hr
        (mul_nonneg (d_pos _).le (d_pos _).le) (mul_nonneg ((d_pos _).le.trans hp)
          ((d_pos _).le.trans hs.1))
      _ = _ := by ring
  · exact (mul_le_of_le_one_right hw.le ((mul_le_of_le_one_right
      (mul_nonneg ((d_pos _).le.trans hp) ((d_pos _).le.trans hs.1)) (prob_unit r1 m).2).trans
      ((mul_le_of_le_one_right ((d_pos _).le.trans hp) hs.2).trans hp1))).trans hw1
end A62U12.Family
