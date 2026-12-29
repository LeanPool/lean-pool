/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.PastBurke
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteComposition.LastPassageCompAdjacentRows
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity

/-! # Dynamic programming for last passage with an initial path (memo SH7, deterministic half)

`queueIter n W f` feeds the path `f` successively through the recentered one-row queues
`pastQueue` of the rows `W 0, …, W (n - 1)`. If every step is stable (`QueueOK`), then
`T ↦ sup_{x ≤ T} f x + W[(x, 0) → (T, n)]` equals `queueIter (n + 1) W f` up to an additive
constant (`isLUB_queueIter`). This is the dynamic-programming identity of BSS24 Lemma C.2. -/

public section

open Set PathLaws.DL

namespace KPZIdentification.StationaryHorizon

/-- The output of `n` successive recentered queues with input `f`. -/
@[expose] noncomputable def queueIter : (n : ℕ) → (Fin n → C(ℝ, ℝ)) → C(ℝ, ℝ) → C(ℝ, ℝ)
  | 0, _, f => f
  | n + 1, W, f => pastQueue (W (Fin.last n)) (queueIter n (fun j => W j.castSucc) f)

/-- Stability of all the successive queues. -/
@[expose] def QueueOK : (n : ℕ) → (Fin n → C(ℝ, ℝ)) → C(ℝ, ℝ) → Prop
  | 0, _, _ => True
  | n + 1, W, f => QueueOK n (fun j => W j.castSucc) f ∧
      FutureDecay (reflectPath (W (Fin.last n)) -
        reflectPath (queueIter n (fun j => W j.castSucc) f))

/-- One queue as a least upper bound. -/
theorem pastQueue_isLUB {W g : C(ℝ, ℝ)} (hd : FutureDecay (reflectPath W - reflectPath g)) :
    ∃ c : ℝ, ∀ T, IsLUB {r | ∃ u ≤ T, r = g u + (W T - W u)} (pastQueue W g T + c) := by
  refine ⟨W 0 + sSup ((g - W) '' Iic 0), fun T => ?_⟩
  rw [pastQueue_apply hd, sub_add_cancel]
  have hb : BddAbove ((g - W) '' Iic T) := by
    obtain ⟨b, hb⟩ := bddAbove_image hd (-T)
    refine ⟨b, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine (le_of_eq ?_).trans (hb ⟨-u, neg_le_neg (mem_Iic.1 hu), rfl⟩)
    simp only [sub_apply, reflectPath_apply, neg_neg]
    ring
  have hL := isLUB_csSup (⟨_, T, le_rfl, rfl⟩ : ((g - W) '' Iic T).Nonempty) hb
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    have : g u - W u ≤ sSup ((g - W) '' Iic T) := hL.1 ⟨u, hu, rfl⟩
    linarith
  · intro B hB
    have : sSup ((g - W) '' Iic T) ≤ B - W T := by
      refine hL.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      have := hB ⟨u, hu, rfl⟩
      simp only [sub_apply]
      linarith
    linarith

/-- Last passage through one row. -/
theorem lastPassage_oneRow (W : RowProfiles 0) (xy : TimeInterval) :
    lastPassage W xy = W 0 xy.val.2 - W 0 xy.val.1 := by
  obtain ⟨t, ht, -⟩ := lastPassage_attained_ordinary W xy
  rw [← ht]
  exact Fin.sum_univ_one _

/-- Splitting off the last row. -/
theorem lastPassage_isLUB_lastRow (n : ℕ) (W : RowProfiles (n + 1)) {x T : ℝ} (h : x ≤ T) :
    IsGreatest {r | ∃ (u : ℝ) (h₁ : x ≤ u) (_ : u ≤ T),
      r = lastPassage (fun j : Fin (n + 1) => W j.castSucc) ⟨(x, u), h₁⟩ +
        (W (Fin.last (n + 1)) T - W (Fin.last (n + 1)) u)} (lastPassage W ⟨(x, T), h⟩) := by
  have hc := lastPassage_comp_adjacent_rows_provider n 0 W ⟨(x, T), h⟩
  set F : Set.Icc x T → ℝ := fun z =>
    lastPassage (fun j : Fin (n + 1) => W j.castSucc) ⟨(x, z.val), z.property.1⟩ +
      (W (Fin.last (n + 1)) T - W (Fin.last (n + 1)) z.val) with hF
  have hc' : lastPassage W ⟨(x, T), h⟩ = sSup (range F) := by
    rw [hc]
    congr 1
    refine congrArg range (funext fun z => ?_)
    rw [lastPassage_oneRow]
    rfl
  have hcont : Continuous F := by
    have h0 : Continuous fun z : Set.Icc x T => (⟨(x, z.val), z.property.1⟩ : TimeInterval) :=
      (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
    have h1 := (continuous_lastPassage_endpoints (fun j : Fin (n + 1) => W j.castSucc)).comp h0
    exact h1.add (by fun_prop)
  have : Nonempty (Set.Icc x T) := ⟨⟨x, le_rfl, h⟩⟩
  have hg := (isCompact_range hcont).isGreatest_sSup (range_nonempty F)
  rw [hc']
  convert hg using 1
  ext r
  constructor
  · rintro ⟨u, h₁, h₂, rfl⟩
    exact ⟨⟨u, h₁, h₂⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, z.property.1, z.property.2, rfl⟩

/-- **Dynamic programming.** -/
theorem isLUB_queueIter : ∀ (n : ℕ) (W : RowProfiles n) (f : C(ℝ, ℝ)), QueueOK (n + 1) W f →
    ∃ c : ℝ, ∀ T, IsLUB {r | ∃ (x : ℝ) (h : x ≤ T), r = f x + lastPassage W ⟨(x, T), h⟩}
      (queueIter (n + 1) W f T + c)
  | 0, W, f, hW => by
    obtain ⟨c, hc⟩ := pastQueue_isLUB hW.2
    refine ⟨c, fun T => ?_⟩
    have he : {r | ∃ (x : ℝ) (h : x ≤ T), r = f x + lastPassage W ⟨(x, T), h⟩} =
        {r | ∃ u ≤ T, r = f u + (W 0 T - W 0 u)} := by
      ext r
      simp only [lastPassage_oneRow, exists_prop]
    rw [he]
    exact hc T
  | n + 1, W, f, hW => by
    obtain ⟨c₁, h₁⟩ := isLUB_queueIter n (fun j => W j.castSucc) f hW.1
    obtain ⟨c₂, h₂⟩ := pastQueue_isLUB hW.2
    refine ⟨c₂ + c₁, fun T => ?_⟩
    set w := W (Fin.last (n + 1))
    set g := queueIter (n + 1) (fun j => W j.castSucc) f
    have hT := h₂ T
    change IsLUB _ (pastQueue w g T + (c₂ + c₁))
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu₁, hu₂, he⟩ := (lastPassage_isLUB_lastRow n W hx).1
      have a₁ := (h₁ u).1 ⟨x, hu₁, rfl⟩
      have a₂ := hT.1 ⟨u, hu₂, rfl⟩
      rw [he]
      linarith
    · intro B hB
      have : pastQueue w g T + c₂ ≤ B - c₁ := by
        refine hT.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        have : g u + c₁ ≤ B - (w T - w u) := by
          refine (h₁ u).2 ?_
          rintro _ ⟨x, hx, rfl⟩
          have b₁ := (lastPassage_isLUB_lastRow n W (hx.trans hu)).2 ⟨u, hx, hu, rfl⟩
          have b₂ := hB ⟨x, hx.trans hu, rfl⟩
          linarith
        linarith
      linarith

end KPZIdentification.StationaryHorizon
