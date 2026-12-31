/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierListCompression

/-! # Padding witness weights over disjoint index types -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierWitnessPadding
open MeasureTheory WeakVarianceCore WeakSelectionCore WeakMeasureCore FourierActualM10
    FourierMeasureTransfer StrongEntropySelector
open RelativeSelector RelativeMeasureEntropy FourierMaskList FourierListCompression
open scoped BigOperators

/-- The weights on `α ⊕ β` extending `p` by zero on the right summand. -/
def padL {α β : Type*} (p : α → ℝ) : α⊕β→ℝ:=Sum.elim p (fun _=>0)
/-- The weights on `α ⊕ β` extending `q` by zero on the left summand. -/
def padR {α β : Type*} (q : β → ℝ) : α⊕β→ℝ:=Sum.elim (fun _=>0) q

section Sum
variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
theorem padL_nonneg (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) : ∀ t : α⊕β,0≤padL p t := by
  intro t
  cases t <;> simp [padL,hp]

omit [Fintype α] [Fintype β] in
theorem padR_nonneg (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) : ∀ t : α⊕β,0≤padR p t := by
  intro t
  cases t <;> simp [padR,hp]

theorem padL_sum (p : α → ℝ) (hp1 : ∑ a, p a = 1) : ∑ t : α⊕β,padL p t=1 := by
  simp [Fintype.sum_sum_type,padL,hp1]

theorem padR_sum (p : β → ℝ) (hp1 : ∑ b, p b = 1) : ∑ t : α⊕β,padR p t=1 := by
  simp [Fintype.sum_sum_type,padR,hp1]

variable {X : Type*}

theorem padL_rmean (p : α → ℝ) (w : α ⊕ β → X → ℝ) (x : X) :
    rmean (padL p) w x=rmean p (fun a=>w (Sum.inl a)) x := by
  simp [rmean,weightedMaskMean,padL,Fintype.sum_sum_type]

theorem padR_rmean (p : β → ℝ) (w : α ⊕ β → X → ℝ) (x : X) :
    rmean (padR p) w x=rmean p (fun b=>w (Sum.inr b)) x := by
  simp [rmean,weightedMaskMean,padR,Fintype.sum_sum_type]

theorem padL_vecMean (p : α → ℝ) (w : α ⊕ β → X → ℂ) (x : X) :
    vecMean (padL p) w x=vecMean p (fun a=>w (Sum.inl a)) x := by
  simp [vecMean,cmean,padL,Fintype.sum_sum_type]

theorem padR_vecMean (p : β → ℝ) (w : α ⊕ β → X → ℂ) (x : X) :
    vecMean (padR p) w x=vecMean p (fun b=>w (Sum.inr b)) x := by
  simp [vecMean,cmean,padR,Fintype.sum_sum_type]

variable [MeasurableSpace X] (μ : Measure X)

theorem padL_relative (p : α → ℝ) (w : α ⊕ β → X → ℝ) (M V : ℝ)
    (h : relWeakComplex μ p (fun a => w (Sum.inl a)) M V) :
    relWeakComplex μ (padL p) w M V := by
  intro f hfm hb he
  have hh (a : α) (x : X):vdev (padL p) w (Sum.inl a) x=
      vdev p (fun a=>w (Sum.inl a)) a x := by
    unfold vdev
    rw [show padL p (Sum.inl a)=p a from rfl,padL_rmean]
  rw [Fintype.sum_sum_type]
  simp_rw [hh]
  simp only [padL,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
  exact h f hfm hb he

theorem padR_relative (p : β → ℝ) (w : α ⊕ β → X → ℝ) (M V : ℝ)
    (h : relWeakComplex μ p (fun b => w (Sum.inr b)) M V) :
    relWeakComplex μ (padR p) w M V := by
  intro f hfm hb he
  have hh (b : β) (x : X):vdev (padR p) w (Sum.inr b) x=
      vdev p (fun b=>w (Sum.inr b)) b x := by
    unfold vdev
    rw [show padR p (Sum.inr b)=p b from rfl,padR_rmean]
  rw [Fintype.sum_sum_type]
  simp_rw [hh]
  simp only [padR,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add]
  exact h f hfm hb he

theorem padL_strong (p : α → ℝ) (w : α ⊕ β → X → ℂ) (M V : ℝ)
    (h : strongWeak μ p (fun a => w (Sum.inl a)) M V) :
    strongWeak μ (padL p) w M V := by
  intro f hfm hb he
  rw [Fintype.sum_sum_type]
  simp_rw [padL_vecMean]
  simp only [padL,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
  exact h f hfm hb he

theorem padR_strong (p : β → ℝ) (w : α ⊕ β → X → ℂ) (M V : ℝ)
    (h : strongWeak μ p (fun b => w (Sum.inr b)) M V) :
    strongWeak μ (padR p) w M V := by
  intro f hfm hb he
  rw [Fintype.sum_sum_type]
  simp_rw [padR_vecMean]
  simp only [padR,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add]
  exact h f hfm hb he

end Sum

/-- Witness data for a row: two-level finite laws with strong and relative bounds whose primitive
mask is the row mask. -/
structure RowWitness {α β : Type*} [Fintype α] [Fintype β]
    (ν : Measure ℝ) (M c : ℝ) (e : MaskRow)
    (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ) : Prop where
  pnon : ∀ t,0≤p t
  psum : ∑ t,p t=1
  qnon : ∀ t i,0≤q t i
  qsum : ∀ t,∑ i,q t i=1
  strong : ∀ t,strongWeak ν (q t) (fun i=>χ (s t i)) M ((c/M)^2)
  rel : relWeakComplex ν p (fun t x=>‖witnessMean (q t) (s t) x‖^2) M
      (m8theta M c*(e.level:ℝ)*m8eta M)
  mask : primitiveMask p q s=e.mask

theorem probability_nonempty {α : Type*} [Fintype α] (p : α → ℝ) (h : ∑ t, p t = 1) : Nonempty α :=
    by
  classical
  by_contra hh
  let _ : IsEmpty α:=not_nonempty_iff.mp hh
  simp at h

section PadRow
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem rowWitness_padL (ν : Measure ℝ) (M c : ℝ) (e : MaskRow)
    (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ) (h : RowWitness ν M c e p q s) :
    ∃ P : α⊕γ→ℝ,∃ Q : (α⊕γ)→(β⊕δ)→ℝ,∃ Z : (α⊕γ)→(β⊕δ)→ℝ,
      RowWitness ν M c e P Q Z := by
  classical
  let a0 : α:=Classical.choice (probability_nonempty p h.psum)
  let A : α⊕γ→α:=Sum.elim id (fun _=>a0)
  let P : α⊕γ→ℝ:=padL p
  let Q : α⊕γ→β⊕δ→ℝ:=fun t=>padL (q (A t))
  let Z : α⊕γ→β⊕δ→ℝ:=fun t=>Sum.elim (s (A t)) (fun _=>0)
  have hm (t : α⊕γ) (x : ℝ):witnessMean (Q t) (Z t) x=witnessMean (q (A t)) (s (A t)) x:=by
    exact padL_vecMean (q (A t)) (fun i=>χ (Z t i)) x
  have hinl (t : α) (x : ℝ):witnessMean (Q (Sum.inl t)) (Z (Sum.inl t)) x=witnessMean (q t) (s t)
      x:=hm _ _
  refine ⟨P,Q,Z,⟨padL_nonneg p h.pnon,padL_sum p h.psum,(fun t=>padL_nonneg _ (h.qnon (A t))),
    (fun t=>padL_sum _ (h.qsum (A t))),?_,?_,?_⟩⟩
  · intro t
    exact padL_strong ν (q (A t)) (fun i=>χ (Z t i)) M _ (h.strong (A t))
  · apply padL_relative ν p (fun t x=>‖witnessMean (Q t) (Z t) x‖^2) M _
    simp_rw [hinl]
    exact h.rel
  · funext x
    unfold primitiveMask P
    rw [padL_rmean]
    have hh : (fun t x=>‖witnessMean (Q (Sum.inl t)) (Z (Sum.inl t)) x‖^2)=fun t x=>‖witnessMean
        (q t) (s t) x‖^2:=by
      funext t x
      rw [hinl]
    rw [hh,←show primitiveMask p q s=rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
        from rfl,h.mask]

theorem rowWitness_padR (ν : Measure ℝ) (M c : ℝ) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ) (h : RowWitness ν M c e p q s) :
    ∃ P : α⊕γ→ℝ,∃ Q : (α⊕γ)→(β⊕δ)→ℝ,∃ Z : (α⊕γ)→(β⊕δ)→ℝ,
      RowWitness ν M c e P Q Z := by
  classical
  let a0 : γ:=Classical.choice (probability_nonempty p h.psum)
  let A : α⊕γ→γ:=Sum.elim (fun _=>a0) id
  let P : α⊕γ→ℝ:=padR p
  let Q : α⊕γ→β⊕δ→ℝ:=fun t=>padR (q (A t))
  let Z : α⊕γ→β⊕δ→ℝ:=fun t=>Sum.elim (fun _=>0) (s (A t))
  have hm (t : α⊕γ) (x : ℝ):witnessMean (Q t) (Z t) x=witnessMean (q (A t)) (s (A t)) x:=by
    exact padR_vecMean (q (A t)) (fun i=>χ (Z t i)) x
  have hinr (t : γ) (x : ℝ):witnessMean (Q (Sum.inr t)) (Z (Sum.inr t)) x=witnessMean (q t) (s t)
      x:=hm _ _
  refine ⟨P,Q,Z,⟨padR_nonneg p h.pnon,padR_sum p h.psum,(fun t=>padR_nonneg _ (h.qnon (A t))),
    (fun t=>padR_sum _ (h.qsum (A t))),?_,?_,?_⟩⟩
  · intro t
    exact padR_strong ν (q (A t)) (fun i=>χ (Z t i)) M _ (h.strong (A t))
  · apply padR_relative ν p (fun t x=>‖witnessMean (Q t) (Z t) x‖^2) M _
    simp_rw [hinr]
    exact h.rel
  · funext x
    unfold primitiveMask P
    rw [padR_rmean]
    have hh : (fun t x=>‖witnessMean (Q (Sum.inr t)) (Z (Sum.inr t)) x‖^2)=fun t x=>‖witnessMean
        (q t) (s t) x‖^2:=by
      funext t x
      rw [hinr]
    rw [hh,←show primitiveMask p q s=rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
        from rfl,h.mask]

end PadRow

/-- Every row of `L` has a row witness, all over the same pair of finite index types. -/
def CommonWitnessed (ν : Measure ℝ) (M c : ℝ) (L : List MaskRow) : Prop :=
  ∃ (α β : Type) (fα : Fintype α) (fβ : Fintype β),
    ∀ e∈L,∃ (p : α→ℝ) (q : α→β→ℝ) (s : α→β→ℝ), @RowWitness α β fα fβ ν M c e p q s

theorem common_witness_empty (ν : Measure ℝ) (M c : ℝ):CommonWitnessed ν M c [] :=
  ⟨Unit,Unit,inferInstance,inferInstance,by simp⟩

theorem common_witness_extend {γ δ : Type} [Fintype γ] [Fintype δ]
    (ν : Measure ℝ) (M c : ℝ) (L L' : List MaskRow) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ)
    (hOld : CommonWitnessed ν M c L) (hNew : RowWitness ν M c e p q s)
    (hMem : ∀ a ∈ L', a ∈ L ∨ a = e) :
    CommonWitnessed ν M c L' := by
  obtain ⟨α,β,fα,fβ,hRows⟩:=hOld
  let _ : Fintype α:=fα
  let _ : Fintype β:=fβ
  refine ⟨α⊕γ,β⊕δ,inferInstance,inferInstance,?_⟩
  intro a ha
  rcases hMem a ha with hOldMem|rfl
  · obtain ⟨P,Q,Z,hRow⟩:=hRows a hOldMem
    exact rowWitness_padL (γ:=γ) (δ:=δ) ν M c a P Q Z hRow
  · exact rowWitness_padR (α:=α) (β:=β) ν M c _ p q s hNew

theorem common_witness_append {γ δ : Type} [Fintype γ] [Fintype δ]
    (ν : Measure ℝ) (M c : ℝ) (L : List MaskRow) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ) (hOld : CommonWitnessed ν M c L)
    (hNew : RowWitness ν M c e p q s) :
    CommonWitnessed ν M c (L++[e]) :=
  common_witness_extend ν M c L (L++[e]) e p q s hOld hNew (fun a ha=>by simpa using ha)

theorem common_witness_compress {γ δ : Type} [Fintype γ] [Fintype δ]
    (ν : Measure ℝ) (M c : ℝ) (L : List MaskRow) (e : MaskRow)
    (p : γ → ℝ) (q : γ → δ → ℝ) (s : γ → δ → ℝ) (hOld : CommonWitnessed ν M c L)
    (hNew : RowWitness ν M c e p q s) :
    CommonWitnessed ν M c (compressAt L e) :=
  common_witness_extend ν M c L (compressAt L e) e p q s hOld hNew (fun a ha=>by
    unfold compressAt at ha
    rw [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|ha
    · exact Or.inl ((retainAt_mem _ _ _).mp ha).1
    · exact Or.inr ha)

theorem complete_compression_step (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M c γ : ℝ) (L : List MaskRow) (R : ℕ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hL : MaskListGood ν U M γ (m8eta M) L)
    (hWitness : CommonWitnessed ν M c L)
    (hR : compressionCapacity M c ≤ R)
    (hFull : ∃ j < ⌊M / m8eta M⌋₊ + 1, R ≤ levelCount L j)
    (hCount : ∀ j < ⌊M / m8eta M⌋₊ + 1, levelCount L j ≤ R) :
    ∃ e : MaskRow,
      MaskGood ν U M γ (m8eta M) e ∧
      MaskListGood ν U M γ (m8eta M) (compressAt L e) ∧
      CommonWitnessed ν M c (compressAt L e) ∧
      (∀ j<⌊M/m8eta M⌋₊+1,levelCount (compressAt L e) j≤R) ∧
      AdaptivePromotion.encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount L)<
        AdaptivePromotion.encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount (compressAt L e)) := by
  classical
  obtain ⟨old,hold,holdFull,hsize,hRoom⟩:=safe_compression_level M c L R hR hFull hCount
  obtain ⟨α,β,fα,fβ,hRows⟩:=hWitness
  let _ : Fintype α:=fα
  let _ : Fintype β:=fβ
  let A:=LevelIndex L old
  have hall (j : A):∃ (p : α→ℝ) (q : α→β→ℝ) (s : α→β→ℝ), RowWitness ν M c (L.get j.val) p q s :=
    hRows _ (List.get_mem _ _)
  choose p q s hRow using hall
  have hr (j : A) : relWeakComplex ν (p j) (fun t x=>‖witnessMean (q j t) (s j t) x‖^2) M
      (m8theta M c*(old:ℝ)*m8eta M):=by
    have h:=(hRow j).rel
    rw [j.property] at h
    exact h
  obtain ⟨T,hT,hT20,hfrac,hjump,heG,hLG,hCounts,hmono,hMean,hRel,hStrong⟩:=
    actual_list_compression ν U M c γ L old R p q s hM hν hc hc1 hUm hUb hL hsize hCount hRoom
      (fun j=>(hRow j).pnon) (fun j=>(hRow j).psum)
      (fun j=>(hRow j).qnon) (fun j=>(hRow j).qsum)
      (fun j=>(hRow j).strong) hr (fun j=>(hRow j).mask)
  let e:=selectedRow L old T ν M
  let P:=joint (uniformOn T) p
  let Q:=fun jt:A×α=>q jt.1 jt.2
  let Z:=fun jt:A×α=>s jt.1 jt.2
  have hP : ∀ jt,0≤P jt:=fun jt=>mul_nonneg (WeakSelectionCore.uniformOn_nonneg _ _)
      ((hRow jt.1).pnon jt.2)
  have hP1 : ∑ jt,P jt=1:=by
    simp [P,joint,Fintype.sum_prod_type,←Finset.mul_sum,fun j=>(hRow
        j).psum,WeakSelectionCore.uniformOn_sum _ hT]
  have hNew : RowWitness ν M c e P Q Z:=
    ⟨hP,hP1,(fun jt=>(hRow jt.1).qnon jt.2),(fun jt=>(hRow jt.1).qsum jt.2),
      (fun jt=>(hRow jt.1).strong jt.2),hRel,hMean⟩
  have hOldWitness : CommonWitnessed ν M c L:=⟨α,β,fα,fβ,hRows⟩
  have hNewWitness:=common_witness_compress ν M c L e P Q Z hOldWitness hNew
  exact ⟨e,heG,hLG,hNewWitness,hCounts,hmono⟩

end FourierWitnessPadding

end
end FourierBank
