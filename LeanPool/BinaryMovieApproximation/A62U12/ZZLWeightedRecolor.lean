/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZGCategorical
public import LeanPool.BinaryMovieApproximation.A62U12.ZZKMarkedAccuracy

/-! A single time-independent maximal edit corrects the true integrated
mark marginal, including when rare raw marks have zero mass. Its conditional
edit bound controls the length-biased origin too. -/

@[expose] public section
noncomputable section

namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical MeasureTheory Set Filter Real
variable {M : Type*} [Fintype M] [DecidableEq M]
private theorem wmeas : Measurable wt := by unfold wt; fun_prop
private theorem ameas : Measurable age := by unfold age; fun_prop
private theorem ai {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ t, UnitI (f t)) :
    IntegrableOn (fun t => age t*f t) (Ioi 0) :=
  bounded_int age_int (fun _ _ => (exp_pos _).le) ameas hm hf
private theorem li {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g) (hf : ∀ t,
    UnitI (f t)) (hg : ∀ t, UnitI (g t)) :
    IntegrableOn (fun t => wt t*|f t-g t|) (Ioi 0) :=
  bounded_int weight_int (fun _ h => (wt_bounds h.le).1) wmeas (continuous_abs.measurable.comp
    (mf.sub mg)) (fun _ => unit_diff (hf _) (hg _))
theorem marginal_gap {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g) (hf : ∀ t,
    UnitI (f t)) (hg : ∀ t, UnitI (g t)) :
    |marginal f-marginal g|≤loss f g := by
  rw [marginal,marginal,←integral_sub (ai mf hf) (ai mg hg)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((ai mf hf).sub (ai mg hg)).abs (li mf mg hf hg)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change |age t*f t-age t*g t|≤wt t*|f t-g t|
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤age t from (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  dsimp [age,wt]; nlinarith only [mul_nonneg ht.out.le (exp_pos (-t)).le]
omit [DecidableEq M] in
theorem marginal_prob {f : ℝ → M → ℝ} (hf : ∀ t, Prob (f t))
    (mf : ∀ m, Measurable (fun t => f t m)) : Prob (fun m => marginal (fun t => f t m)) := by
  constructor
  · intro m; exact integral_nonneg (fun t => mul_nonneg (exp_pos _).le ((hf t).1 m))
  · unfold marginal;
    rw [← integral_finsetSum _ (fun m _ => ai (mf m) (fun t => prob_unit (hf t) m))]
    simp only [← Finset.mul_sum, (hf _).2, mul_one, age_areas.1]
/-- Push the mark row through the recoloring kernel. -/
def recolor (r : M → ℝ) (K : M → M → ℝ) (m : M) :=
  mean r (fun j => K j m)
omit [DecidableEq M] in
theorem recolor_prob {r : M → ℝ} {K : M → M → ℝ} (hr : Prob r) (hK : ∀ i, Prob (K i)) :
    Prob (recolor r K) := by
  constructor
  · intro m; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr.1 i) ((hK i).1 m))
  · exact (recolor_level r K (fun i => (hK i).2)).trans hr.2
omit [DecidableEq M] in
theorem project_marginal {r : ℝ → M → ℝ} {K : M → M → ℝ} (hr : ∀ t, Prob (r t))
    (mr : ∀ m, Measurable (fun t => r t m)) (m : M) :
    marginal (fun t => recolor (r t) K m) = ∑ i, marginal (fun t => r t i) * K i m := by
  unfold marginal recolor mean
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _
      (fun i _ => (ai (mr i) (fun t => prob_unit (hr t) i)).mul_const (K i m))]
  simp only [integral_mul_const]
omit [DecidableEq M] in
theorem recolor_displacement {r : M → ℝ} {K : M → M → ℝ} {u : ℝ}
    (hr : Prob r) (hK : ∀ i, Prob (K i)) (hu : ∀ i, 1 - K i i ≤ u) (m : M) :
    |recolor r K m-r m|≤u := by
  classical
  have err (i : M) : |K i m-bit (i=m)|≤u := by
    by_cases e : i=m
    · subst m; simp only [bit,ite_true,abs_of_nonpos (sub_nonpos.mpr (prob_unit (hK i) i).2)]
      linarith only [hu i]
    · have a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,m} : Finset M))
        (fun j _ _ => (hK i).1 j)
      rw [Finset.sum_pair e,(hK i).2] at a
      simp [bit,e,abs_of_nonneg ((hK i).1 m)]
      linarith only [a,hu i]
  have eq : recolor r K m-r m=∑ i,r i*(K i m-bit
    (i=m)) := by simp [recolor,mean,bit,mul_sub,Finset.sum_sub_distrib,mul_ite]
  rw [eq]; apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ = ∑ i,r i*|K i m-bit (i=m)| := Finset.sum_congr rfl (fun i _
      => by rw [abs_mul,abs_of_nonneg (hr.1 i)])
    _ ≤ ∑ i,r i*u := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (err i) (hr.1 i))
    _ = _ := by rw [←Finset.sum_mul,hr.2,one_mul]
omit [DecidableEq M] in
theorem corrected_loss {r g : ℝ → M → ℝ} (hr : ∀ t, Prob (r t)) (hg : ∀ t, Prob (g t))
    (mr : ∀ m, Measurable (fun t => r t m)) (mg : ∀ m, Measurable (fun t => g t m))
    {K : M → M → ℝ} (hK : ∀ i, Prob (K i)) {u : ℝ} (hu : ∀ i, 1 - K i i ≤ u) (m : M) :
    loss (fun t => recolor (r t) K m) (fun t => g t m) ≤
      loss (fun t => r t m) (fun t => g t m) + 2 * u := by
  classical
  have m' : Measurable (fun t => recolor (r t) K m) :=
    Finset.measurable_fun_sum _ (fun i _ => (mr i).mul_const _)
  have h' :=
    li m' (mg m) (fun t => prob_unit (recolor_prob (hr t) hK) m) (fun t => prob_unit (hg t) m)
  have h := li (mr m) (mg m) (fun t => prob_unit (hr t) m) (fun t => prob_unit (hg t) m)
  have b :=
    integral_mono_ae h' (h.add (weight_int.mul_const u))
      (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ))
            measurableSet_Ioi] with
          t ht
        have e := abs_sub_le (recolor (r t) K m) (r t m) (g t m)
        have k := recolor_displacement (hr t) hK hu m
        simpa only [Pi.add_apply, mul_add] using
          mul_le_mul_of_nonneg_left
            (by linarith only [e, k] : |recolor (r t) K m - g t m| ≤ |r t m - g t m| + u)
            (wt_bounds ht.out.le).1)
  simpa [Pi.add_apply, loss, integral_add h (weight_int.mul_const u), integral_mul_const,
    age_areas.2] using b
end A62U12.Mark
