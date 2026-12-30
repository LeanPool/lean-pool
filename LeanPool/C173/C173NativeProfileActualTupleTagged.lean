/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileTaggedWick
public import LeanPool.C173.C173StaticEq30NativeInitialPower
public import LeanPool.C173.C173HierarchyNativeTuple
import Mathlib.Tactic.Ring

/-! # Actual native flagged conditional tuple contrast by the literal K4 graph rows -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Matrix
open scoped NNReal BigOperators
namespace C173.Call47

open Call38 (PairGraph Site pairStiffness)
open Call35 Call40 C173.Pathwise C173.Hierarchy
open StaticEq30 (natSite)

private theorem cast_nat_site_identity (i : Site) : natSite i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem tagged_list_sum_flatMap {A B : Type} (f : A → ℝ)
    (xs : List B) (F : B → List A) :
    sumRows f (xs.flatMap F) = sumRows (fun b ↦ sumRows f (F b)) xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, sumRows, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih]

private theorem native_site_finset_sum (n : ℕ) (f : (Fin n → Site) → ℝ) :
    ∑ s : Fin n → Site, f s = sumRows (fun a ↦ f (natSite ∘ a)) (nativeSites n) := by
  classical
  induction n with
  | zero =>
    rw [Call41.nativeSites_eq_boxes, Call41.boxes]
    simp only [sumRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Fintype.sum_unique (fun s : Fin 0 → Site ↦ f s)]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Call41.nativeSites_eq_boxes, Call41.boxes, tagged_list_sum_flatMap]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Site)).sum_comp f, Fintype.sum_prod_type]
    have he (i : Site) : (∑ s : Fin n → Site, f (Fin.cons i s)) =
        sumRows (fun a : Fin n → Nat ↦ f (natSite ∘ Call41.consSite i.val a))
          (Call41.boxes n (fun _ ↦ Call05.verts)) := by
      rw [ih (fun s ↦ f (Fin.cons i s)), Call41.nativeSites_eq_boxes]
      unfold sumRows
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      apply congrArg f
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa only [Fin.cons_zero, Function.comp_apply, Call41.consSite, Fin.cases_zero] using
          (cast_nat_site_identity i).symm
      · rfl
    simp_rw [Fin.consEquiv_apply, he]
    have hVerts : (List.ofFn fun i : Site ↦ i.val) = Call05.verts := rfl
    rw [← hVerts, sumRows, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    unfold sumRows
    simp only [Function.comp_apply, List.map_map]
    rfl

/-- Flag-retaining modal covariance scalar attached to each original
tagged pair in a physical four-action date tuple. -/
def nativeProfilePhysicalColor {n : ℕ} {H : ℝ} (α κ T : ℝ) (t : Fin n → Horizon H)
    (c : Color) (l q : Fin n × Bool) : ℝ :=
  let a : Fin 2 := if l.2 then 1 else 0
  let b : Fin 2 := if q.2 then 1 else 0
  let p := Call38.temporal T (Call38.darkRate α κ true) (t l.1).val (t q.1).val a b
  let m := Call38.temporal T (Call38.darkRate α κ false) (t l.1).val (t q.1).val a b
  match c with
  | .identity => (p + m)/2
  | .adjacency => (p-m)/4
  | .free => (m-2 * p)/16

/-- Original observed conditional leg mean, with no standardized or
shifted units for the scalar path. -/
def nativeProfilePhysicalMean {n : ℕ} {H : ℝ} (α : ℝ) (y : Call34.BrightPath H)
    (t : Fin n → Horizon H) (l : Fin n × Bool) : ℝ :=
  α ^ ((if l.2 then 1 else 0) : Nat) * (y (t l.1)/16)

private theorem conditional_cov_IAJ (G : PairGraph) {n : ℕ} {H : ℝ} (α κ T : ℝ)
    (t : Fin n → Horizon H) (f : Fin n → Nat) (hf : f ∈ nativeSites n)
    (l q : Fin n × Bool) :
    Call38.darkCovEntry G α κ T (t l.1).val (t q.1).val (if l.2 then 1 else 0)
      (if q.2 then 1 else 0) (natSite (f l.1)) (natSite (f q.1)) =
      nativeProfileTaggedCov (StaticEq30.adjacency G) f (nativeProfilePhysicalColor α κ T t)
        .identity l q +
      nativeProfileTaggedCov (StaticEq30.adjacency G) f (nativeProfilePhysicalColor α κ T t)
        .adjacency l q +
      nativeProfileTaggedCov (StaticEq30.adjacency G) f (nativeProfilePhysicalColor α κ T t)
        .free l q := by
  have hVal (i : Fin n) : (natSite (f i)).val = f i :=
    Nat.mod_eq_of_lt (StaticEq30.native_site_mem hf i)
  have he : natSite (f l.1) = natSite (f q.1) ↔ f l.1 = f q.1 := by
    constructor
    · intro h
      simpa only [hVal] using congrArg (fun q : Site ↦ q.val) h
    · exact congrArg natSite
  have ha (i j : Site) : Call38.adj G i j = StaticEq30.adjacency G i.val j.val := by cases G <;> rfl
  rw [Call43.real_dark_covariance_IAJ]
  by_cases hI : f l.1 = f q.1 <;>
    cases hA : StaticEq30.adjacency G (f l.1) (f q.1) <;>
    simp [Call38.diag, Call38.A, he, ha, hVal, hI, hA, nativeProfileTaggedCov,
      nativeProfilePhysicalColor]

/-- The original conditional action tuple, at its literal kind and
physical time for each center, is the verified native tagged Wick
site sum. No uniformity of temporal covariance or scalar means is
assumed and no original leg is removed. -/
theorem nativeProfile_actual_tuple_eq_tagged {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) {n : ℕ} (kind : Fin n → VertexKind) (t : Fin n → Horizon (H : ℝ)) :
    let K := pairStiffness G α κ
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    hierarchyTupleIntegrand K T μ kind t =
      (∏ a, hierarchyVertexWeight T (kind a)) *
        nativeProfileTaggedWick (StaticEq30.adjacency G) (nativeProfilePhysicalMean α y t)
          (nativeProfilePhysicalColor α κ T t) (tupleLegs kind) := by
  let K := pairStiffness G α κ
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  dsimp only
  unfold hierarchyTupleIntegrand nativeProfileTaggedWick
  congr 1
  rw [native_site_finset_sum]
  unfold sumRows
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  let a (l : Fin n × Bool) : Fin 2 := if l.2 then 1 else 0
  have hR := Call43.native_pair_conditional_occurrence G hK hα hκ hT R hiR hH y
    a (fun l ↦ natSite (f l.1)) (fun l ↦ t l.1) (tupleLegs kind)
  have hRow :
      hierarchyLegRow K (natSite ∘ f) = fun l ↦ Call43.pairLegRow G α κ (a l) (natSite (f
        l.1)) := by
    funext l j
    rcases l with ⟨i, b⟩
    cases b <;> simp [a, Call43.pairLegRow, hierarchyLegRow, Call40.legRow, Matrix.one_apply, K]
  have hLeg : hierarchyLegs K (natSite ∘ f) t =
      Call43.pairLabels G α κ a (fun l ↦ natSite (f l.1)) (fun l ↦ t l.1) := by
    unfold hierarchyLegs Call43.pairLabels
    rw [hRow]
  have hMean (l : Fin n × Bool) : α ^ (a l).val * (y (t l.1)/16) = nativeProfilePhysicalMean
    α y t l := by
    rcases l with ⟨i, b⟩
    cases b <;> rfl
  change (∫ x, Call29.occurrenceProduct (hierarchyLegs K (natSite ∘ f) t x)
      (tupleLegs kind) ∂μ) = _
  rw [hLeg, hR, funext hMean]
  have hCov := funext (fun l : Fin n × Bool ↦ funext fun q : Fin n × Bool ↦
    conditional_cov_IAJ G α κ T t f hf l q)
  change Call17.wickFuel (nativeProfilePhysicalMean α y t)
    (fun l q ↦ Call38.darkCovEntry G α κ T (t l.1).val (t q.1).val
      (if l.2 then 1 else 0) (if q.2 then 1 else 0) (natSite (f l.1)) (natSite (f q.1)))
    (tupleLegs kind).length (tupleLegs kind) = _
  rw [hCov]

/-- Pointwise in the original observation and all four physical clocks,
the actual Rook-minus-Shrikhande tuple contrast is precisely the
literal K4 selected sum. The scalar row retains the true two temporal
rates, flag powers, endpoints and observed means. -/
theorem nativeProfile_actual_four_tuple_K4 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {α κ T : ℝ} (hKR : (pairStiffness .rook α κ).PosDef)
    (hKS : (pairStiffness .shrikhande α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    (kind : Fin 4 → VertexKind) (t : Fin 4 → Horizon (H : ℝ)) :
    let μR := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let μS := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y
    let M := nativeProfilePhysicalMean α y t
    let C := nativeProfilePhysicalColor α κ T t
    let xs := tupleLegs kind
    hierarchyTupleIntegrand (pairStiffness .rook α κ) T μR kind t -
      hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T μS kind t =
        (∏ a, hierarchyVertexWeight T (kind a)) * 192 *
          (((coloredRows xs.length xs).filter (fun r ↦
            @decide (Call41.literalK4 (r.map nativeProfileCenterAtom))
              (Classical.propDecidable _))).map
              (rowValue M C)).sum := by
  dsimp only
  rw [nativeProfile_actual_tuple_eq_tagged .rook hKR hα hκ hT R hiR hH y kind t,
    nativeProfile_actual_tuple_eq_tagged .shrikhande hKS hα hκ hT S hiS hH y kind t, ← mul_sub]
  change (∏ a, hierarchyVertexWeight T (kind a)) *
    (nativeProfileTaggedWick Call05.rookAdj _ _ _ - nativeProfileTaggedWick
      Call05.shrikhandeAdj _ _ _) = _
  rw [nativeProfile_tagged_literal_K4, mul_assoc]

end C173.Call47
