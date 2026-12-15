/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149OneFreeRateCell
public import LeanPool.C149.C149GeneralRateHomogeneity
public import LeanPool.C149.C149GeneralActiveRates

/-! Actual-source join for the one-additional-rate reduction. The fixed cell
keeps original zero modes zero, so weighted compatibility is derived from the
original active frames. The objective is the accepted finite native-Y layer. Its equality to the
physical integral is proved below. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.OneFreeRateNative
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.DRE41.OutputLog C149.OrderedTriangular C149.DRE41.SortedOutputLog
open C149.DRE41.TwoLabelFixedModel
open C149.DRE44.RateLayerContinuity C149.GeneralNativeYContinuity
open C149.GeneralRateHomogeneity C149.GeneralActiveRates C149.OneFreeRateCell

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
theorem rateMatrix_add (F : Matrix.unitaryGroup H ℂ) (g h : H → ℝ) :
    rateMatrix F (g+h)=rateMatrix F g+rateMatrix F h := by
  have hd : Matrix.diagonal (fun i => ((g i+h i:ℝ):ℂ)) =
      Matrix.diagonal (fun i => (g i:ℂ))+Matrix.diagonal (fun i => (h i:ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  simp only [rateMatrix,Pi.add_apply,hd,Matrix.mul_add,Matrix.add_mul]

/-- Sum the real-trace pairings of each comparison block with its frame rate matrix. -/
def inputLinear (C0 C1 : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ) :
    ((H ⊕ H) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := rTr (C0*rateMatrix F0 (fun i => g (.inl i)))+
    rTr (C1*rateMatrix F1 (fun i => g (.inr i)))
  map_add' g h := by
    change rTr (C0*rateMatrix F0 ((fun i => g (.inl i))+(fun i => h (.inl i))))+
      rTr (C1*rateMatrix F1 ((fun i => g (.inr i))+(fun i => h (.inr i)))) = _
    simp only [rateMatrix_add,Matrix.mul_add,rTr_add]
    ring
  map_smul' s g := by
    change rTr (C0*rateMatrix F0 (fun i => s*g (.inl i)))+
      rTr (C1*rateMatrix F1 (fun i => s*g (.inr i))) = _
    rw [rateMatrix_scale F0 (fun i => g (.inl i)) s,
      rateMatrix_scale F1 (fun i => g (.inr i)) s]
    simp only [Matrix.mul_smul,rTr_smul,smul_eq_mul,RingHom.id_apply]
    ring

variable {n : ℕ}

/-- Linear extension of the fixed-prefix native output. Projectors and the
physical comparison matrix are the actual accepted source operators. -/
def outputLinear (e : (H ⊕ H) ≃ Fin (n + 1))
    (C0 C1 : Matrix H H ℂ) (c : ℝ) (F0 F1 : Matrix.unitaryGroup H ℂ) :
    ((H ⊕ H) → ℝ) →ₗ[ℝ] ℝ := by
  let V := C149.PhysicalHS.cqVectors (k:=H) c
  let R := Matrix.reindex e e (V*C149.PhysicalHS.reference C0 C1*Vᴴ)
  let E := reindexUnitary e (blockUnitary F0 F1)
  let W := Matrix.reindex e e V
  refine {
    toFun := fun g => diagonalSequence (g ∘ e.symm) n*rTr R+
      ∑ j ∈ Finset.range n, rateGap (g ∘ e.symm) j*rTr (R*prefixDualProjection E W j)
    map_add' := ?_
    map_smul' := ?_ }
  · intro g h
    simp only [rateGap,diagonalSequence,Function.comp_apply,Pi.add_apply,
      add_sub_add_comm,add_mul,Finset.sum_add_distrib]
    ring
  · intro s g
    simp only [rateGap,diagonalSequence,Function.comp_apply,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply,← mul_sub,mul_assoc,← Finset.mul_sum]
    ring

omit [Nonempty H] in
theorem outputLinear_eq_native
    (e : (H ⊕ H) ≃ Fin (n + 1)) (C0 C1 : Matrix H H ℂ)
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hlo0 : ∀ i, 0 ≤ g0 i) (hlo1 : ∀ i, 0 ≤ g1 i)
    (hhi0 : ∀ i, g0 i ≤ beta) (hhi1 : ∀ i, g1 i ≤ beta)
    (hsort : Antitone (Sum.elim g0 g1 ∘ e.symm)) :
    outputLinear e C0 C1 c F0 F1 (Sum.elim g0 g1) =
      physicalRateOutput C0 C1 c beta F0 F1 g0 g1 := by
  rw [← sortedLayer_trace_eq_nativeY e C0 C1 c beta hc hc1 F0 F1
    g0 g1 hlo0 hlo1 hhi0 hhi1 hsort,
    rateLayerOperator_eq_prefix _ hsort]
  simp only [outputLinear,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_sum,rTr_add,rTr_smul]
  congr 1
  have hsum (s : Finset ℕ) (A : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
      rTr (∑ j ∈ s, A j)=∑ j ∈ s, rTr (A j) := by
    simp only [rTr,Matrix.trace_sum,Complex.re_sum]
  rw [hsum]
  simp only [rTr_smul]

omit [Nonempty H] in
theorem compatible_of_preserved_zeros
    (tau : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
    (g0 g1 u0 u1 : H → ℝ)
    (hlo0 : ∀ i, 0 ≤ g0 i) (hlo1 : ∀ i, 0 ≤ g1 i)
    (hzero0 : ∀ i, g0 i = 0 → u0 i = 0) (hzero1 : ∀ i, g1 i = 0 → u1 i = 0)
    (hcompat : rateMatrix F0 g0 * tau * rateMatrix F1 g1 = 0) :
    rateMatrix F0 u0*tau*rateMatrix F1 u1=0 := by
  have hext (g u : H → ℝ) (hlo : ∀ i, 0 ≤ g i)
      (hzero : ∀ i, g i=0 → u i=0) :
      extendRates (rateCut g 0) (fun i => u i.val)=u := by
    funext i
    simp only [extendRates]
    split_ifs with hi
    · rfl
    · have hg : g i=0 := le_antisymm (not_lt.mp (by simpa [rateCut] using hi)) (hlo i)
      exact (hzero i hg).symm
  rw [← hext g0 u0 hlo0 hzero0,← hext g1 u1 hlo1 hzero1,
    ← rawExponent_cutFrame,← rawExponent_cutFrame]
  exact rawExponent_compatible tau _ _ _ _ (active_compatible tau F0 F1 g0 g1 hcompat)

omit [Nonempty H] in
theorem feasible_of_cell
    (tau C0 : Matrix H H ℂ) (alpha beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C0 F0 F1 g0 g1)
    (u : (H ⊕ H) → ℝ)
    (hu : u ∈ BudgetCell (Sum.elim g0 g1) alpha beta xi (inputLinear C0 (tau - C0) F0 F1)) :
    Feasible tau alpha beta xi C0 F0 F1 (fun i => u (.inl i)) (fun i => u (.inr i)) := by
  refine ⟨hF.c0_pos,hF.c1_pos,fun i => hu.1.1 (.inl i),fun i => hu.1.1 (.inr i),
    fun i => hu.1.2.1 (.inl i),?_,?_,hu.2⟩
  · exact fun i => hu.1.2.2.2.2.1 (.inr i) (hF.gamma1_cap i)
  · exact compatible_of_preserved_zeros tau F0 F1 g0 g1 _ _
      hF.gamma0_nonneg hF.gamma1_nonneg
      (fun i hi => hu.1.2.2.2.1 (.inl i) hi)
      (fun i hi => hu.1.2.2.2.1 (.inr i) hi) hF.compatible


/-- Every actual feasible tuple can be improved, with its same comparison
and full complex frames, to one with at most one non-cap rate value. -/
theorem exists_one_free_improvement
    (tau C0 : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hab : alpha ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C0 F0 F1 g0 g1) :
    ∃ (u0 u1 : H → ℝ) (tstar : ℝ),
      Feasible tau alpha beta xi C0 F0 F1 u0 u1 ∧
      physicalRateOutput C0 (tau-C0) c beta F0 F1 g0 g1 ≤
        physicalRateOutput C0 (tau-C0) c beta F0 F1 u0 u1 ∧
      (∀ i, u0 i=0 ∨ u0 i=alpha ∨ u0 i=beta ∨ u0 i=tstar) ∧
      (∀ i, u1 i=0 ∨ u1 i=alpha ∨ u1 i=beta ∨ u1 i=tstar) := by
  let r := Sum.elim g0 g1
  let e0 := fullCoordinateEquiv (H:=H)
  let e := sortedIndexEquiv e0 r
  let cost := inputLinear C0 (tau-C0) F0 F1
  let output := outputLinear e C0 (tau-C0) c F0 F1
  have hlo : ∀ i, 0 ≤ r i := by intro i; cases i <;> simp [r,hF.gamma0_nonneg,hF.gamma1_nonneg]
  have hhi : ∀ i, r i ≤ beta := by
    intro i; cases i with
    | inl i => exact hF.gamma0_cap i
    | inr i => exact (hF.gamma1_cap i).trans hab
  have hr : r ∈ BudgetCell r alpha beta xi cost :=
    ⟨self_mem_cell r alpha beta hlo hhi,hF.budget⟩
  obtain ⟨u,hu,hmax,tstar,htstar⟩ := exists_one_free_maximizer r alpha beta xi cost output hr
  let u0 : H → ℝ := fun i => u (.inl i)
  let u1 : H → ℝ := fun i => u (.inr i)
  have hU : Feasible tau alpha beta xi C0 F0 F1 u0 u1 :=
    feasible_of_cell tau C0 alpha beta xi F0 F1 g0 g1 hF u hu
  have hur : Sum.elim u0 u1=u := by funext i; cases i <;> rfl
  have hsort : Antitone (r ∘ e.symm) := sortedRates_antitone e0 r
  have hsortU : Antitone (Sum.elim u0 u1 ∘ e.symm) := by
    rw [hur]
    intro i j hij
    exact hu.1.2.2.1 _ _ (hsort hij)
  have hyR := outputLinear_eq_native e C0 (tau-C0) c beta hc hc1 F0 F1
    g0 g1 hF.gamma0_nonneg hF.gamma1_nonneg hF.gamma0_cap
    (fun i => (hF.gamma1_cap i).trans hab) hsort
  have hyU := outputLinear_eq_native e C0 (tau-C0) c beta hc hc1 F0 F1
    u0 u1 hU.gamma0_nonneg hU.gamma1_nonneg hU.gamma0_cap
    (fun i => (hU.gamma1_cap i).trans hab) hsortU
  refine ⟨u0,u1,tstar,hU,?_,fun i => htstar (.inl i),fun i => htstar (.inr i)⟩
  have hm := hmax r hr
  change outputLinear e C0 (tau-C0) c F0 F1 (Sum.elim g0 g1) ≤
    outputLinear e C0 (tau-C0) c F0 F1 u at hm
  rw [hyR,← hur,hyU] at hm
  exact hm

/-- The arbitrary finite-helper source profile has an actual maximizing tuple
whose two spectral lists together use only 0, alpha, beta and one further value.
This is existential; other maximizers may have more rates. -/
theorem exists_one_free_profile_maximizer
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosSemidef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C0 : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (u0 u1 : H → ℝ) (tstar : ℝ),
      Feasible tau alpha beta xi C0 F0 F1 u0 u1 ∧
      profile tau c alpha beta xi=physicalRateOutput C0 (tau-C0) c beta F0 F1 u0 u1 ∧
      (∀ i, u0 i=0 ∨ u0 i=alpha ∨ u0 i=beta ∨ u0 i=tstar) ∧
      (∀ i, u1 i=0 ∨ u1 i=alpha ∨ u1 i=beta ∨ u1 i=tstar) := by
  obtain ⟨C0,F0,F1,g0,g1,hF,hmax⟩ := C149.GeneralProfileAttainment.exists_profile_maximizer
    tau c alpha beta xi htau hc hc1 ha hab hxi
  obtain ⟨u0,u1,tstar,hU,himp,h0,h1⟩ :=
    exists_one_free_improvement tau C0 c alpha beta xi hc hc1 hab F0 F1 g0 g1 hF
  refine ⟨C0,F0,F1,u0,u1,tstar,hU,?_,h0,h1⟩
  exact le_antisymm (by simpa only [hmax] using himp)
    (output_le_profile tau C0 c alpha beta xi hc hc1 (ha.trans hab) F0 F1 u0 u1 hU)

end C149.OneFreeRateNative
