/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZPWordCertificate
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The ideal A word is the binary quantile of its exponential holding
time (ties at cuts go to the lower cell). Every word has exactly its
uniform marginal; the value outside nonnegative times is extended. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Mark A62U12.Accuracy Real MeasureTheory Set
/-- Strict-threshold indicator, one exactly when `t > s`. -/
def above (s t : ℝ) : ℝ := if s<t then 1 else 0
theorem above_meas (s : ℝ) : Measurable (above s) :=
  measurable_const.ite measurableSet_Ioi measurable_const
theorem above_weight (s : ℝ) : IntegrableOn (fun t => age t*above s t) (Ioi 0) := by
  apply bounded_int age_int (fun _ _ => (exp_pos _).le) (by unfold age;fun_prop) (above_meas _)
  intro t;unfold above;split <;> constructor <;> norm_num
theorem above_marginal (s : ℝ) (hs : 0 ≤ s) : marginal (above s)=exp (-s) := by
  have eq : (fun t => age t*above s t)=(Ioi s).indicator age := by
    funext t;by_cases h : s<t <;> simp [above,Set.indicator,h]
  rw [marginal,eq,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hs)]
  exact integral_exp_neg_Ioi s
theorem above_same {t z r : ℝ} (h : ¬bad t z 0 r) : above z r=above z t := by
  have e : z<r ↔ z<t := by
    constructor
    · intro hr;by_contra! ht;exact h (Or.inl ⟨ht,by linarith⟩)
    · intro ht;by_contra! hr;exact h (Or.inr ⟨ht.le,by linarith⟩)
  simp only [above,e]
/-- Unit-exponential quantile boundary at probability fraction `i/N`. -/
def threshold (N i : ℕ) := -log (1-(i:ℝ)/N)
/-- Quantile survival indicator with endpoint values fixed to one and zero. -/
def survive (N i : ℕ) (t : ℝ) : ℝ := if i=0 then 1 else if N ≤ i then 0 else above (threshold N i) t
/-- Mass of a quantile cell, obtained by differencing consecutive survival indicators. -/
def quantRow (N : ℕ) (t : ℝ) (i : Fin N) := survive N i t-survive N (i+1) t
/-- Finite set of exponential quantile thresholds for the emission row. -/
def cuts (N : ℕ) := (Finset.range N).image (threshold N)
theorem survive_mass (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) : marginal (survive N i)=1-(i:ℝ)/N := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  by_cases h : i=0
  · subst i;simpa [marginal,survive] using age_areas.1
  by_cases e : N ≤ i
  · obtain rfl := le_antisymm hi e;simp [survive,h,marginal,hp.ne']
  have p : 0<1-(i:ℝ)/N := sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast lt_of_not_ge e))
  have le : 1-(i:ℝ)/N ≤ 1 := sub_le_self _ (by positivity)
  rw [show survive N i=above (threshold N i) by funext t;simp [survive,h,e]]
  rw [above_marginal (threshold N i) (neg_nonneg.mpr
    (log_nonpos p.le le))];simp [threshold,exp_log p]
theorem survive_int (N i : ℕ) : IntegrableOn (fun t => age t*survive N i t) (Ioi 0) := by
  unfold survive;split_ifs
  · simpa only [mul_one] using age_int
  · simp
  · exact above_weight ..
theorem quant_calibration (N : ℕ) (i : Fin N) : target (quantRow N) i=1/(N:ℝ) := by
  have hN : 0<N := i.pos
  unfold target quantRow marginal; simp only [mul_sub]
  rw [integral_sub (survive_int N i) (survive_int N (i+1))]
  change marginal (survive N i)-marginal (survive N (i+1))=_
  rw [survive_mass _ _ hN i.isLt.le,survive_mass _ _ hN i.isLt]
  push_cast;ring
theorem quant_prob (N : ℕ) (hN : 0 < N) (t : ℝ) : Prob (quantRow N t) := by
  constructor
  · intro i; unfold quantRow; apply sub_nonneg.mpr
    have ne : ¬N ≤ i.val := Nat.not_le.mpr i.isLt
    have nxt : i.val + 1 ≠ 0 := by omega
    simp only [survive, ne, nxt, ite_false]
    by_cases z : i.val = 0
    · simp [z, above]; split_ifs <;> norm_num
    by_cases e : N ≤ i.val + 1
    · simp [e, z, above]; split_ifs <;> norm_num
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    have p : 0 < 1 - ((i.val + 1 : ℕ) : ℝ) / N :=
      sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast lt_of_not_ge e))
    have hle : threshold N i.val ≤ threshold N (i.val + 1) := by
      unfold threshold; apply neg_le_neg; apply log_le_log p
      gcongr; exact_mod_cast Nat.le_succ i.val
    simp only [e, z, ite_false, above]; split_ifs <;> norm_num; linarith
  · unfold quantRow;
    rw [Fin.sum_univ_eq_sum_range (fun i => survive N i t - survive N (i + 1) t),
      Finset.sum_range_sub']
    simp [survive, hN.ne']
theorem quant_meas (N : ℕ) (i : Fin N) : Measurable (fun t => quantRow N t i) := by
  have hm j : Measurable (survive N j) := by
    unfold survive;split_ifs <;> first | exact measurable_const | exact above_meas _
  exact (hm _).sub (hm _)
theorem quant_cells (N : ℕ) (i : Fin N) : Cells (cuts N) (fun t => quantRow N t i) := by
  intro t r e
  have h j : survive N j r=survive N j t := by
    unfold survive;split_ifs with z d
    · rfl
    · rfl
    · exact above_same (e _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (lt_of_not_ge d),rfl⟩))
  exact congrArg₂ (·-·) (h _) (h _)
/-- Encode a binary word as a finite index with the coordinate order reversed before
enumeration. -/
def wordIndex (k : ℕ) : Word k ≃ Fin (2^(k+1)) :=
  ((Fin.revPerm (n:=k+1)).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv
theorem word_index_msb (k : ℕ) (x : Word k) :
    ((wordIndex k x):ℕ)=∑ i : Fin (k+1),((x i.rev).val)*2^i.val := by
  exact finFunctionFinEquiv_apply (m:=2) (fun i : Fin (k+1) => x i.rev)
/-- Read the exponential quantile cell assigned to the given binary word. -/
def wordRow (k : ℕ) (t : ℝ) (x : Word k) := quantRow (2^(k+1)) t (wordIndex k x)
theorem word_row_prob (k : ℕ) (t : ℝ) : Prob (wordRow k t) := by
  have h := quant_prob (2^(k+1)) (by positivity) t
  exact ⟨fun x => h.1 _,((wordIndex k).sum_comp _).trans h.2⟩
theorem word_calibration (k : ℕ) (x : Word k) : target (wordRow k) x=unif (Word k) := by
  simpa [unif,target,wordRow] using quant_calibration (2^(k+1)) (wordIndex k x)
end A62U12.Family
