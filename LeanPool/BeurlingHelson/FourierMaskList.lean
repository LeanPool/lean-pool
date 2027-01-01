/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothSelfCharge
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Pairwise

/-! # Mask rows and good mask lists -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMaskList
open MeasureTheory FourierSmoothSelfCharge FourierAdaptiveCompression FourierMeasureSelfCharge
    RelativeSelector RelativeMeasureEntropy
open scoped BigOperators

/-- A row of a mask list: a natural-number level together with a real mask function. -/
structure MaskRow where
  /-- The level of the row. -/
  level : ℕ
  /-- The real-valued mask function of the row. -/
  mask : ℝ→ℝ

/-- The smooth residual of the row's mask at `x`, `y` and `x - y`, as a function of the pair. -/
def rowResidual (M : ℝ) (e : MaskRow) : ℝ×ℝ→ℝ :=
  fun xy=>smoothResidual (m8delta M) (e.mask xy.1) (e.mask xy.2) (e.mask (xy.1-xy.2))

/-- The novelty of the square root of the mask of `b` with respect to the residual kernel of `a`. -/
def rowNovelty (ν : Measure ℝ) (M : ℝ) (a b : MaskRow) : ℝ :=
  rootNovelty ν (rowResidual M a) (fun x=>Real.sqrt (b.mask x))

/-- Conditions on a row: a continuous unit mask with value one at zero, enough potential and drop,
small self-novelty. -/
structure MaskGood (ν : Measure ℝ) (U : ℝ → ℝ) (M γ η : ℝ) (e : MaskRow) : Prop where
  cont : Continuous e.mask
  bounds : ∀ x,0≤e.mask x ∧ e.mask x≤1
  atzero : e.mask 0=1
  potential : (e.level:ℝ)*η≤rootPotential ν e.mask
  self : rowNovelty ν M e e≤1/10000
  drop : γ≤massDrop ν U e.mask
  cap : e.level≤⌊M/η⌋₊

/-- Every row is good, levels are non-increasing, and each earlier row has novelty at least `1/1000`
against later ones. -/
structure MaskListGood (ν : Measure ℝ) (U : ℝ → ℝ) (M γ η : ℝ) (L : List MaskRow) : Prop where
  each : ∀ e∈L,MaskGood ν U M γ η e
  order : L.Pairwise (fun a b=>b.level≤a.level)
  novelty : L.Pairwise (fun a b=>1/1000≤rowNovelty ν M a b)

/-- The rows of `L` whose level is at least `target`. -/
def retainAt (L : List MaskRow) (target : ℕ) : List MaskRow :=
    L.filter (fun e=>decide (target≤e.level))

/-- The rows of level at least that of `newRow`, followed by `newRow`. -/
def compressAt (L : List MaskRow) (newRow : MaskRow) : List MaskRow :=
    retainAt L newRow.level ++ [newRow]

/-- The number of rows of `L` at level `j`. -/
def levelCount (L : List MaskRow) (j : ℕ) : ℕ := L.countP (fun e=>decide (e.level=j))

/-- The indices of the rows of `L` at level `j`. -/
abbrev LevelIndex (L : List MaskRow) (j : ℕ) := {i : Fin L.length // (L.get i).level=j}

theorem maskList_empty (ν : Measure ℝ) (U : ℝ → ℝ) (M γ η : ℝ) : MaskListGood ν U M γ η [] := by
  exact ⟨by simp,by simp,by simp⟩

theorem maskResidual_properties (M : ℝ) (e : MaskRow) (hM : 0 < M)
    (hc : Continuous e.mask) (hb : ∀ x, 0 ≤ e.mask x ∧ e.mask x ≤ 1) :
    Continuous (rowResidual M e) ∧ (∀ xy,0≤rowResidual M e xy ∧ rowResidual M e xy≤1) := by
  have hδ : 0<m8delta M:=by unfold m8delta;positivity
  refine ⟨smoothResidual_continuous _ _ _ _ hδ (hc.comp continuous_fst) (hc.comp continuous_snd)
    (hc.comp (continuous_fst.sub continuous_snd)) (fun xy=>(hb xy.1).1) (fun xy=>(hb xy.2).1)
        (fun xy=>(hb _).1),?_⟩
  intro xy
  exact smoothResidual_bounds _ _ _ _ hδ (hb _).1 (hb _).2 (hb _).1 (hb _).2 (hb _).1 (hb _).2

theorem maskList_append_zero (ν : Measure ℝ) (U : ℝ → ℝ) (M γ η : ℝ) (L : List MaskRow)
    (e : MaskRow)
    (hL : MaskListGood ν U M γ η L) (he : MaskGood ν U M γ η e) (hzero : e.level = 0)
    (hnovel : ∀ a ∈ L, 1 / 1000 ≤ rowNovelty ν M a e) :
    MaskListGood ν U M γ η (L++[e]) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|rfl
    · exact hL.each a ha
    · exact he
  · rw [List.pairwise_append]
    refine ⟨hL.order,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    simp [hzero]
  · rw [List.pairwise_append]
    refine ⟨hL.novelty,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact hnovel a ha

theorem levelIndex_card (L : List MaskRow) (j : ℕ) : Fintype.card (LevelIndex L j)=levelCount L
    j := by
  unfold LevelIndex levelCount
  rw [Fintype.card_subtype]
  conv_rhs => rw [←List.ofFn_get L,List.countP_ofFn]
  simp

theorem retainAt_mem (L : List MaskRow) (target : ℕ) (e : MaskRow) :
    e∈retainAt L target ↔ e∈L ∧ target≤e.level := by simp [retainAt,List.mem_filter]

theorem retained_precedes_lower {L : List MaskRow}
    (horder : L.Pairwise (fun a b => b.level ≤ a.level))
    (i j : Fin L.length) (hij : (L.get j).level < (L.get i).level) : i<j := by
  by_contra! h
  rcases lt_or_eq_of_le h with hr|hr
  · exact (not_lt_of_ge (horder.rel_get_of_lt hr)) hij
  · subst j
    exact (lt_irrefl _ hij)

theorem compressAt_count (L : List MaskRow) (e : MaskRow) (j : ℕ) :
    levelCount (compressAt L e) j = if j<e.level then 0 else levelCount L j + if j=e.level then 1
        else 0 := by
  unfold levelCount compressAt retainAt
  rw [List.countP_append,List.countP_filter]
  by_cases hj:j<e.level
  · have hzero : List.countP (fun a : MaskRow=>decide (a.level=j) && decide (e.level≤a.level))
        L=0 := by
      apply List.countP_eq_zero.mpr
      intro a _
      simp
      omega
    rw [hzero]
    simp [hj,ne_of_gt hj]
  · have hge : e.level≤j:=le_of_not_gt hj
    have he : List.countP (fun a : MaskRow=>decide (a.level=j) && decide (e.level≤a.level)) L=
      List.countP (fun a : MaskRow=>decide (a.level=j)) L := by
      apply List.countP_congr
      intro a _
      simp
      omega
    rw [he]
    simp [hj,eq_comm]

theorem compressAt_count_mono (L : List MaskRow) (e : MaskRow) (R Lmax : ℕ)
    (hlevel : e.level < Lmax) (hBound : ∀ j < Lmax, levelCount L j ≤ R)
    (hroom : levelCount L e.level < R) :
    (∀ j<Lmax,levelCount (compressAt L e) j≤R) ∧
    AdaptivePromotion.encodedCount R Lmax (levelCount L)<
      AdaptivePromotion.encodedCount R Lmax (levelCount (compressAt L e)) := by
  constructor
  · intro j hj
    rw [compressAt_count]
    by_cases hlt:j<e.level
    · simp [hlt]
    · by_cases heq:j=e.level
      · simp [heq]
        omega
      · simp [hlt,heq,hBound j hj]
  · apply AdaptivePromotion.encodedCount_promotion R Lmax e.level _ _ hlevel hBound
    · rw [compressAt_count];simp
    · intro j hj hLj
      rw [compressAt_count]
      simp [not_lt_of_ge hj.le,ne_of_gt hj]

section Compression
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem compressAt_preserves (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M γ η : ℝ) (hM : 0 < M) (L : List MaskRow) (hL : MaskListGood ν U M γ η L)
    (e : MaskRow) (he : MaskGood ν U M γ η e) (old : ℕ) (hjump : old < e.level)
    (T : Finset σ) (hT : T.Nonempty) (idx : σ → Fin L.length)
    (hidx : ∀ t ∈ T, (L.get (idx t)).level = old)
    (hmean : e.mask = rmean (WeakSelectionCore.uniformOn T) (fun t => (L.get (idx t)).mask)) :
    MaskListGood ν U M γ η (compressAt L e) := by
  have hkeep (a : MaskRow) (ha : a∈retainAt L e.level):a∈L ∧
      e.level≤a.level:=(retainAt_mem _ _ _).mp ha
  have hnovel (a : MaskRow) (ha : a∈retainAt L e.level):1/1000≤rowNovelty ν M a e:=by
    have haG:=hL.each a (hkeep a ha).1
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp (hkeep a ha).1
    have hnew (t : σ) (ht : t∈T):1/1000≤rowNovelty ν M a (L.get (idx t)):=by
      have hgt : (L.get (idx t)).level<(L.get i).level:=by
        rw [hi,hidx t ht]
        exact hjump.trans_le (hkeep a ha).2
      have hlt:=retained_precedes_lower hL.order i (idx t) hgt
      have hh:=hL.novelty.rel_get_of_lt hlt
      rwa [hi] at hh
    obtain ⟨hRC,hRb⟩:=maskResidual_properties M a hM haG.cont haG.bounds
    unfold rowNovelty
    rw [hmean]
    exact retained_root_novelty ν (rowResidual M a) T hT (fun t=>(L.get (idx t)).mask) (1/1000)
      hRC.measurable (fun xy=>(hRb xy).1) (fun xy=>(hRb xy).2)
      (fun t=>(hL.each _ (List.get_mem _ _)).cont.measurable)
      (fun t=>(hL.each _ (List.get_mem _ _)).bounds) hnew
  refine ⟨?_,?_,?_⟩
  · intro a ha
    unfold compressAt at ha
    rw [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|rfl
    · exact hL.each a (hkeep a ha).1
    · exact he
  · unfold compressAt
    rw [List.pairwise_append]
    refine ⟨hL.order.filter _,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact (hkeep a ha).2
  · unfold compressAt
    rw [List.pairwise_append]
    refine ⟨hL.novelty.filter _,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact hnovel a ha

theorem compressed_row_drop (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M γ η : ℝ) (L : List MaskRow) (hL : MaskListGood ν U M γ η L)
    (T : Finset σ) (hT : T.Nonempty) (idx : σ → Fin L.length)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1) :
    γ≤massDrop ν U (rmean (WeakSelectionCore.uniformOn T) (fun t=>(L.get (idx t)).mask)) :=
  retained_massDrop ν T hT U (fun t=>(L.get (idx t)).mask) γ hUm hUb
    (fun _t=>(hL.each _ (List.get_mem _ _)).cont.measurable)
    (fun _t=>(hL.each _ (List.get_mem _ _)).bounds)
    (fun _t _=>(hL.each _ (List.get_mem _ _)).drop)

end Compression
end FourierMaskList

end
end FourierBank
