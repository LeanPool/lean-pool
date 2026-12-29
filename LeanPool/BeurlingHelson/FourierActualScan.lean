/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCanonicalSquare
public import LeanPool.BeurlingHelson.GroupCount

/-! # Greedy scan of mask indices by mass drop -/

@[expose] public section
namespace FourierBank
noncomputable section
open MeasureTheory FourierMeasureGates FourierMeasureTransfer FourierConcreteGates FourierMaskList
open FourierGrouped FourierSmoothGate FourierSmoothEdges FourierCanonicalEdge
open scoped BigOperators
namespace FourierActualScan

variable {α : Type*} [DecidableEq α]

theorem scan_skipped_false (test : Finset α → α → Bool)
    (L : List α) (A K J : Finset α) (i : α)
    (hi : i ∈ L) (hA : i ∈ A) (hskip : i ∉ scan test L A K)
    (hj : scan test L A K ⊆ J)
    (hanti : ∀ B C, B ⊆ C → test B i = false → test C i = false) :
    test J i=false := by
  induction L generalizing K with
  | nil => simp at hi
  | cons j L ih =>
    rw [scan] at hskip hj
    rcases List.mem_cons.mp hi with hij | hi
    · subst j
      by_cases ht : test K i=true
      · rw [ite_eq_left ⟨hA,ht⟩] at hskip
        exact False.elim (hskip (scan_monotone_start test L A (insert i K) (by simp)))
      · have hf : test K i=false := by cases h : test K i <;> simp_all
        simp only [hf,Bool.false_eq_true,and_false,ite_false] at hj
        exact hanti K J ((scan_monotone_start test L A K).trans hj) hf
    · exact ih _ hi hskip hj

theorem scan_subset_input (test : Finset α → α → Bool)
    (L : List α) (A K : Finset α) : scan test L A K ⊆ A ∪ K := by
  induction L generalizing K with
  | nil => simp [scan]
  | cons i L ih =>
    simp only [scan]
    split
    · rename_i hi
      have h := ih (insert i K)
      apply h.trans
      intro x hx
      rcases Finset.mem_union.mp hx with hA | hK
      · exact Finset.mem_union_left _ hA
      · rcases Finset.mem_insert.mp hK with he | hK
        · subst x
          exact Finset.mem_union_left _ hi.1
        · exact Finset.mem_union_right _ hK
    · exact ih K

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The mass lost on multiplying the raw mask over `K` by mask `i`, namely `∫ rawMask * (1 - mask
i)`. -/
def actualDrop (base : ℝ → ℝ) (L : List MaskRow) (K : Finset (Fin L.length))
    (i : Fin L.length) : ℝ := ∫ x,rawMask base L K x*(1-(L.get i).mask x) ∂ν

/-- The total mass of the raw mask over the index set `K`. -/
def actualMass (base : ℝ → ℝ) (L : List MaskRow) (K : Finset (Fin L.length)) : ℝ :=
  ∫ x,rawMask base L K x ∂ν

/-- The Boolean test accepting index `i` if `K` is empty or the mass drop of `i` over `K` exceeds
`γ`. -/
def actualTest (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (K : Finset (Fin L.length)) (i : Fin L.length) : Bool :=
  decide (K=∅ ∨ γ<actualDrop ν base L K i)

theorem rawMask_empty (base : ℝ → ℝ) (L : List MaskRow) :
    rawMask base L ∅=base := by funext x; simp [rawMask]

theorem rawMask_insert (base : ℝ → ℝ) (L : List MaskRow) (K : Finset (Fin L.length))
    (i : Fin L.length) (hi : i ∉ K) :
    rawMask base L (insert i K)=fun x=>rawMask base L K x*(L.get i).mask x := by
  funext x
  simp only [rawMask,Finset.prod_insert hi]
  ring

theorem rawMask_antitone (base : ℝ → ℝ) (L : List MaskRow)
    (K J : Finset (Fin L.length)) (hK : K ⊆ J)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) (x : ℝ) :
    rawMask base L J x≤rawMask base L K x := by
  unfold rawMask
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod_of_subset_of_le_one₀ hK
      (fun i _=>(hw i x).1) (fun i _ _=>(hw i x).2)) (hb x).1

theorem unitIntegrable (g : ℝ → ℝ) (hm : Measurable g) (hb : unitBound g) :
    Integrable g ν := by
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall
      (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem dropIntegrable (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i : Fin L.length)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) :
    Integrable (fun x=>rawMask base L K x*(1-(L.get i).mask x)) ν := by
  apply unitIntegrable ν _
      ((rawMask_measurable base L K hbm hwm).mul (measurable_const.sub (hwm i)))
  apply unitBound_mul _ _ (rawMask_bounds base L K hb hw)
  intro x
  change 0≤1-(L.get i).mask x ∧ 1-(L.get i).mask x≤1
  exact ⟨by linarith [(hw i x).2],by linarith [(hw i x).1]⟩

theorem actualDrop_antitone (base : ℝ → ℝ) (L : List MaskRow)
    (K J : Finset (Fin L.length)) (i : Fin L.length) (hK : K ⊆ J)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) :
    actualDrop ν base L J i≤actualDrop ν base L K i := by
  unfold actualDrop
  apply integral_mono (dropIntegrable ν base L J i hbm hwm hb hw)
    (dropIntegrable ν base L K i hbm hwm hb hw)
  intro x
  exact mul_le_mul_of_nonneg_right (rawMask_antitone base L K J hK hb hw x)
      (by linarith [(hw i x).2])

theorem actualTest_false_antitone (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (K J : Finset (Fin L.length)) (i : Fin L.length) (hK : K ⊆ J)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask)
    (hf : actualTest ν base L γ K i = false) :
    actualTest ν base L γ J i=false := by
  simp only [actualTest,decide_eq_false_iff_not,not_or,not_lt] at hf ⊢
  refine ⟨?_, le_trans (actualDrop_antitone ν base L K J i hK hbm hwm hb hw) hf.2⟩
  intro he
  exact hf.1 (Finset.subset_empty.mp (he ▸ hK))

theorem actualMass_drop_eq (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i : Fin L.length) (hi : i ∉ K)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) :
    actualMass ν base L K - actualMass ν base L (insert i K)=actualDrop ν base L K i := by
  unfold actualMass actualDrop
  rw [← integral_sub (unitIntegrable ν _ (rawMask_measurable base L K hbm hwm)
    (rawMask_bounds base L K hb hw))
        (unitIntegrable ν _ (rawMask_measurable base L (insert i K) hbm hwm)
    (rawMask_bounds base L (insert i K) hb hw))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [rawMask_insert base L K i hi]
  ring

theorem actualMass_antitone (base : ℝ → ℝ) (L : List MaskRow)
    (K J : Finset (Fin L.length)) (hK : K ⊆ J)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) :
    actualMass ν base L J≤actualMass ν base L K := by
  unfold actualMass
  exact integral_mono (unitIntegrable ν _ (rawMask_measurable base L J hbm hwm)
    (rawMask_bounds base L J hb hw)) (unitIntegrable ν _ (rawMask_measurable base L K hbm hwm)
    (rawMask_bounds base L K hb hw)) (rawMask_antitone base L K J hK hb hw)

/-- The subset of `A` kept by scanning all indices in order from the empty set with the mass-drop
test. -/
def accepted (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (A : Finset (Fin L.length)) : Finset (Fin L.length) :=
  scan (actualTest ν base L γ) (List.finRange L.length) A ∅

omit [IsFiniteMeasure ν] in
theorem accepted_subset (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (A : Finset (Fin L.length)) : accepted ν base L γ A⊆A := by
  unfold accepted
  simpa using scan_subset_input (actualTest ν base L γ) (List.finRange L.length) A ∅

omit [IsFiniteMeasure ν] in
theorem accepted_empty_iff (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (A : Finset (Fin L.length)) : accepted ν base L γ A=∅ ↔ A=∅ := by
  unfold accepted
  apply scan_empty_exact
  · intro i hi
    simp
  · intro i
    simp [actualTest]

theorem actualSkipped_drop (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (A K : Finset (Fin L.length)) (i : Fin L.length)
    (hK : accepted ν base L γ A ⊆ K) (hi : i ∈ A) (hnot : i ∉ K)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask) :
    actualDrop ν base L K i≤γ := by
  have hf := scan_skipped_false (actualTest ν base L γ) (List.finRange L.length) A ∅ K i
    (by simp) hi (fun h=>hnot (hK h)) hK
    (fun B C hBC hf=>actualTest_false_antitone ν base L γ B C i hBC hbm hwm hb hw hf)
  simpa [actualTest,not_or] using (show (K≠∅ ∧ actualDrop ν base L K i≤γ) by
      simpa [actualTest,not_or] using hf).2

theorem accepted_mass_rank (base : ℝ → ℝ) (L : List MaskRow) (γ M : ℝ)
    (A : Finset (Fin L.length)) (hγ : 0 < γ)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask)
    (hm : actualMass ν base L ∅ ≤ M) (hdrop : ∀ i, γ ≤ actualDrop ν base L ∅ i) :
    ((accepted ν base L γ A).card:ℝ)≤M/γ := by
  unfold accepted
  apply scan_card_bound _ _ (List.nodup_finRange _) A (actualMass ν base L) γ M hγ
  · intro K
    exact integral_nonneg (fun x=>(rawMask_bounds base L K hb hw x).1)
  · exact hm
  · intro K i hi ht
    have hd : γ≤actualDrop ν base L K i := by
      simp only [actualTest,decide_eq_true_eq] at ht
      rcases ht with hK|ht
      · simpa [hK] using hdrop i
      · exact ht.le
    linarith [actualMass_drop_eq ν base L K i hi hbm hwm hb hw]

theorem actualChild_mass (base : ℝ → ℝ) (L : List MaskRow) (γ : ℝ)
    (K : Finset (Fin L.length)) (hne : K.Nonempty)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask)
    (hdrop : ∀ i, γ ≤ actualDrop ν base L ∅ i) :
    actualMass ν base L K≤actualMass ν base L ∅-γ := by
  obtain ⟨i,hi⟩:=hne
  have hmono:=actualMass_antitone ν base L (insert i ∅) K (by simp [hi]) hbm hwm hb hw
  have hd:=actualMass_drop_eq ν base L ∅ i (by simp) hbm hwm hb hw
  linarith [hdrop i]

/-- The edge angle of the edge signal of mask `i` over the raw mask indexed by `K`. -/
def actualAngle (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i : Fin L.length) (δ x : ℝ) : ℝ :=
  edgeAngle (edgeSignal ν θ (rawMask base L K) (L.get i).mask δ x)

theorem actualSkipped_path_good (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i : Fin L.length) (δ γ x t : ℝ)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hbm : Measurable base) (hwm : ∀ i, Measurable (L.get i).mask)
    (hb : unitBound base) (hw : ∀ i, unitBound (L.get i).mask)
    (hd : 0 < δ) (hγ : γ ≤ 1 / 20)
    (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hdrop : actualDrop ν base L K i ≤ γ)
    (hgood : 3 / 4 ≤ ‖maskedFourier ν θ (fun y => (rawMask base L K y : ℂ)) x‖) :
    1/2≤‖edgeSignal ν θ (rawMask base L K) (L.get i).mask δ x t‖ := by
  have H := smoothSkipped_difference ν θ x (rawMask base L K) (fun _=>1)
    (L.get i).mask δ t γ hθm hθ (rawMask_measurable base L K hbm hwm)
    measurable_const (hwm i) (rawMask_bounds base L K hb hw) (fun _=>by norm_num)
    (hw i) hd ht.1 ht.2 hdrop
  simp only [mul_one] at H
  have htri := norm_sub_norm_le
    (maskedFourier ν θ (fun y=>(rawMask base L K y:ℂ)) x)
    (edgeSignal ν θ (rawMask base L K) (L.get i).mask δ x t)
  rw [norm_sub_rev] at htri
  unfold edgeSignal at htri ⊢
  linarith

theorem actualSquare_angles (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i j : Fin L.length) (δ x : ℝ)
    (hi : i ∉ K) (hj : j ∉ K)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hbm : Measurable base) (hwm : ∀ k, Measurable (L.get k).mask)
    (hb : unitBound base) (hw : ∀ k, unitBound (L.get k).mask) (hd : 0 < δ)
    (hn : ∀ r ∈ Set.Icc (0 : ℝ) 2, ∀ s ∈ Set.Icc (0 : ℝ) 2,
      maskedFourier ν θ (fun y => (rawMask base L K y * smoothPath (L.get i).mask δ r y *
        smoothPath (L.get j).mask δ s y : ℝ)) x ≠ 0) :
    actualAngle ν θ base L K i δ x + actualAngle ν θ base L (insert i K) j δ x=
      actualAngle ν θ base L K j δ x + actualAngle ν θ base L (insert j K) i δ x := by
  unfold actualAngle
  rw [rawMask_insert base L K i hi,rawMask_insert base L K j hj]
  exact actualEdge_square_coherence ν θ (rawMask base L K) (L.get i).mask (L.get j).mask δ x
    hθm hθ (rawMask_measurable base L K hbm hwm) (hwm i) (hwm j)
    (rawMask_bounds base L K hb hw) (hw i) (hw j) hd hn

theorem actualSkipped_double_coherence (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i j : Fin L.length) (δ γ x : ℝ)
    (hi : i ∉ K) (hj : j ∉ K)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hbm : Measurable base) (hwm : ∀ k, Measurable (L.get k).mask)
    (hb : unitBound base) (hw : ∀ k, unitBound (L.get k).mask)
    (hd : 0 < δ) (hγ : γ ≤ 1 / 20)
    (hdi : actualDrop ν base L K i ≤ γ) (hdj : actualDrop ν base L K j ≤ γ)
    (hgood : 3 / 4 ≤ ‖maskedFourier ν θ (fun y => (rawMask base L K y : ℂ)) x‖) :
    actualAngle ν θ base L K i δ x + actualAngle ν θ base L (insert i K) j δ x=
      actualAngle ν θ base L K j δ x + actualAngle ν θ base L (insert j K) i δ x := by
  apply actualSquare_angles ν θ base L K i j δ x hi hj hθm hθ hbm hwm hb hw hd
  intro r hr s hs
  exact norm_pos_iff.mp (lt_trans (by norm_num) (smoothSkipped_double_square ν θ x
    (rawMask base L K) (L.get i).mask (L.get j).mask δ r s γ
    hθm hθ (rawMask_measurable base L K hbm hwm) (hwm i) (hwm j)
    (rawMask_bounds base L K hb hw) (hw i) (hw j) hd hr.1 hr.2 hs.1 hs.2 hγ hdi hdj hgood))

theorem actualSkipped_mixed_coherence (θ : ℝ → ℂ) (base : ℝ → ℝ) (L : List MaskRow)
    (K : Finset (Fin L.length)) (i j : Fin L.length) (δ γ x : ℝ)
    (hi : i ∉ K) (hj : j ∉ K)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hbm : Measurable base) (hwm : ∀ k, Measurable (L.get k).mask)
    (hb : unitBound base) (hw : ∀ k, unitBound (L.get k).mask)
    (hd : 0 < δ) (hγ : γ ≤ 1 / 20)
    (hdi : actualDrop ν base L K i ≤ γ)
    (hgate : ∀ s ∈ Set.Icc (0 : ℝ) 2, 9 / 10 < ‖edgeSignal ν θ (rawMask base L K) (L.get j).mask δ
        x s‖) :
    actualAngle ν θ base L K i δ x + actualAngle ν θ base L (insert i K) j δ x=
      actualAngle ν θ base L K j δ x + actualAngle ν θ base L (insert j K) i δ x := by
  apply actualSquare_angles ν θ base L K i j δ x hi hj hθm hθ hbm hwm hb hw hd
  intro r hr s hs
  exact norm_pos_iff.mp (lt_trans (by norm_num) (smoothSkipped_mixed_square ν θ x
    (rawMask base L K) (L.get i).mask (L.get j).mask δ r s γ
    hθm hθ (rawMask_measurable base L K hbm hwm) (hwm i) (hwm j)
    (rawMask_bounds base L K hb hw) (hw i) (hw j) hd hr.1 hr.2 hs.1 hs.2 hγ hdi (hgate s hs)))

end FourierActualScan

end
end FourierBank
