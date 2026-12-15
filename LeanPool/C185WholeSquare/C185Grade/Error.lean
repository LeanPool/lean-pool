/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Cylinder

/-!
# Error in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace C185Grade
variable {I : Type*} [Fintype I] {R : I → I → Prop} {d : I → ℕ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r s : ℝ}

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private theorem base_small (H : C185Physical.LinearTail μ c r) (hs : 0 < s) (h1 : s ≤ 1) (hr :
  s ≤ r) (k : ℕ) :
    (base μ k).real (Iic s) ≤ max c 1 * s := by
  by_cases h : k=0
  · simp only [base,h,ite_true,measureReal_def,H.cdf hs.le hr,
    ENNReal.toReal_ofReal (mul_nonneg H.slope.le hs.le)]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hs.le
  · simp only [base,h,ite_false,unitLaw,measureReal_def,Measure.restrict_apply measurableSet_Iic,
      inter_comm (Iic s),Ioc_inter_Iic,min_eq_right h1,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal hs.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right c 1) hs.le

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private theorem supported_base (H : C185Physical.LinearTail μ c r) (k : ℕ) :
    ∀ᵐ x ∂(base μ k), x ∈ Ioc (0:ℝ) 1 := by
  unfold base; split
  · exact H.supported
  · exact ae_restrict_mem measurableSet_Ioc

private theorem amp_nonneg (d : I → ℕ) (c : ℝ) (hc : 0 ≤ c) : 0≤amplitude d c :=
  Finset.prod_nonneg fun i _ => by unfold weight; split <;> linarith

/-- Every oriented finite cylinder has its material-dependent order-polytope
moment as leading coefficient. The one-sided slack error loses a whole extra power. -/
theorem physical_expansion (D : Profile R d) (H : C185Physical.LinearTail μ c r)
    (hs : 0 < s) (h1 : s ≤ 1) (hr : s ≤ r) :
    let e := ∑ i, d i
    let Δ := coeff R d μ c*s^e - raw R μ s
    0≤Δ ∧ Δ≤ (amplitude d c * Fintype.card I * max c 1) * s^(e+1) ∧
      (e<3 → Δ=0) ∧ raw R μ s ≤ amplitude d c*s^e := by
  classical
  intro e Δ
  let A := stretch d s ⁻¹' cone R s
  let T := orderCone R d
  let P := Measure.pi fun i => base μ (d i)
  let F : I → Set (I → ℝ) := fun i => Function.eval i ⁻¹' Iic s
  have all : ∀ᵐ x ∂P, ∀ i, x i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun i => base μ (d i)) i).quasiMeasurePreserving.ae
      (supported_base H _)
  have leAE (U V : Set (I → ℝ)) (h : U ≤ᵐ[P] V) : P.real U ≤ P.real V :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  have small : P.real A ≤ P.real T := leAE _ _ (by filter_upwards [all] with x hx; exact
    (scaled_order D hs h1 (fun i => (hx i).2)).1)
  have upper : P.real T ≤ P.real A + (Fintype.card I : ℝ)*(max c 1*s) := by
    calc
      _ ≤ P.real (A ∪ ⋃ i, F i) := leAE _ _ (by
        filter_upwards [all] with x hx
        intro ht; by_cases h : x ∈ ⋃ i, F i
        · exact Or.inr h
        · refine Or.inl ((scaled_order D hs h1 (fun i => (hx i).2)).2 ?_ ht)
          intro i j _ _; by_contra! b; exact h (mem_iUnion.mpr ⟨j,b⟩))
      _ ≤ P.real A + ∑ i, P.real (F i) :=
        (measureReal_union_le ..).trans (add_le_add_right (measureReal_iUnion_fintype_le _) _)
      _ ≤ _ := by
        apply add_le_add_right
        calc
          _ ≤ ∑ _ : I, max c 1 * s := Finset.sum_le_sum fun i _ => by
            change P.real (Function.eval i ⁻¹' Iic s) ≤ _
            rw [(measurePreserving_eval (fun i => base μ (d i)) i).measureReal_preimage
              measurableSet_Iic.nullMeasurableSet]
            exact base_small H hs h1 hr _
          _ = _ := by simp
  have noSlack (he : e<3) : P.real T ≤ P.real A := leAE _ _ (by
    filter_upwards [all] with x hx
    intro ht; apply (scaled_order D hs h1 (fun i => (hx i).2)).2 _ ht
    intro i j _ g; exact False.elim ((not_le_of_gt he) (slack_cost D g)))
  have pos := mul_nonneg (amp_nonneg d c H.slope.le) (pow_nonneg hs.le e)
  have ident := coefficient_identity D H hs h1 hr
  change raw R μ s = (amplitude d c*s^e) * P.real A at ident
  have eq : Δ = (amplitude d c*s^e)*(P.real T-P.real A) := by
    dsimp [Δ,coeff]; rw [ident]; dsimp [T,P]; ring
  rw [eq]
  refine ⟨mul_nonneg pos (sub_nonneg.mpr small),?_,?_,?_⟩
  · calc
      _ ≤ (amplitude d c*s^e)*((Fintype.card I : ℝ)*(max c 1*s)) :=
        mul_le_mul_of_nonneg_left (by linarith) pos
      _ = _ := by ring
  · intro he; rw [le_antisymm (noSlack he) small,sub_self,mul_zero]
  · rw [ident]; apply mul_le_of_le_one_right pos
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
end C185Grade
