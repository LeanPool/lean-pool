/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbMatrix

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 1 at every stage of cofinality > λ, from the successor bookkeeping
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was
  contained at an earlier stage. ... The same cofinality argument places every small-hull request
  in an earlier closure. This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of
  `infra_78_bookkeeping_req1_high_cof` (Bookkeeping.lean). Planned proof: by continuity of `R_i,
  S_i` and `|A0|, |B0| ≤ λ < cf(i)` the requested sets come from `R_j, S_j` for one `j < i`; the
  successor pair at `j + 1 < i` (`BkSucc1`) moved along the chain to `i`. Proved (Dec 8) along this
  plan (`infra_78s_eb_req1_bound`: fewer than cf(i) stages below i are bounded below i). Stages of
  cofinality > λ are limits (cf of 0 is 0, of a successor 1; when λ = 0 the requested sets are
  empty and the successor pair serves). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Fewer than `cf(i)` stages below `i` are bounded below `i`. -/
theorem infra_78s_eb_req1_bound {o : Ordinal.{u}} {ι : Type u} (i : o.ToType) (f : ι → o.ToType)
    (hf : ∀ x, f x < i) (hc : #ι < (Ordinal.ToType.toOrd i).val.cof) :
    ∃ j, j < i ∧ ∀ x, f x ≤ j := by
  have hlt : ∀ a b : o.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).val < (Ordinal.ToType.toOrd b).val :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio o,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).val = z.val := fun z => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).val = z.val
    rw [OrderIso.symm_apply_apply]
  have hs := Ordinal.iSup_lt_of_lt_cof (f := fun x => (Ordinal.ToType.toOrd (f x)).val) hc
    (fun x => (hlt _ _).1 (hf x))
  refine ⟨Ordinal.ToType.mk ⟨_, hs.trans (Ordinal.ToType.toOrd i).property⟩, ?_, fun x => ?_⟩
  · rw [hlt, hval]; exact hs
  · rw [← not_lt, hlt, hval, not_lt]
    exact le_ciSup (f := fun x => (Ordinal.ToType.toOrd (f x)).val)
      (Ordinal.bddAbove_of_small (s := Set.range _)) x

/-- **Closure requirement 1 at the indicated limits.** -/
theorem infra_78s_eb_req1 {W : WorkingScheme K S} {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} {X : W.Object μ hμ}
    {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) (hbk : ∀ i, M.BkSucc1 i)
    (i : (Order.succ ρ).ord.ToType) (hi : μ < General.stageCof78 i) : M.Req1 i := by
  classical
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).val < (Ordinal.ToType.toOrd b).val :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).val = z.val := fun z => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).val = z.val
    rw [OrderIso.symm_apply_apply]
  have hmvX : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stX a c (h1.trans h2)).mapOcc y =
      (M.stX b c h2).mapOcc ((M.stX a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stX_comp a b c h1 h2]; rfl
  have hmvY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stY a c (h1.trans h2)).mapOcc y =
      (M.stY b c h2).mapOcc ((M.stY a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stY_comp a b c h1 h2]; rfl
  -- the successor pair at `k ≤ i`, moved along the chain to `i`
  have hlift : ∀ j k (hjk : j ⋖ k) (hki : k ≤ i) (A1 : Set (Occurrence K S (W.asSystem hκ (M.Xs
    j))))
      (B1 : Set (Occurrence K S (W.asSystem hκ (M.Ys j)))),
      A1 ⊆ M.R j → B1 ⊆ M.Sb j → #A1 ≤ μ → #B1 ≤ μ →
      ∃ (A V : W.Object μ hμ)
        (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
        (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ (M.Ys i)))
        (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
        W.permitted (X := A) (Y := M.Xs i) fa ∧ W.permitted (X := V) (Y := M.Ys i) fv ∧
        W.permitted (X := A) (Y := V) incl ∧
        SystemArrow.comp incl fv = SystemArrow.comp fa (M.j i) ∧
        (M.stX j i (hjk.le.trans hki)).mapOcc '' A1 ⊆ Set.range fa.mapOcc ∧
        (M.stY j i (hjk.le.trans hki)).mapOcc '' B1 ⊆ Set.range fv.mapOcc ∧
        Set.range fa.mapOcc ⊆ M.R i ∧ Set.range fv.mapOcc ⊆ M.Sb i := by
    intro j k hjk hki A1 B1 hA1 hB1 hcA1 hcB1
    obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, hA', hB', hrA, hrV⟩ :=
      hbk j k hjk A1 B1 hA1 hB1 hcA1 hcB1
    refine ⟨A, V, SystemArrow.comp fa (M.stX k i hki), SystemArrow.comp fv (M.stY k i hki), incl,
      W.comp _ _ hfa (M.stX_arrow k i hki), W.comp _ _ hfv (M.stY_arrow k i hki), hincl,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← SystemArrow.comp_assoc, hsq, SystemArrow.comp_assoc, ← M.j_sq k i hki,
        ← SystemArrow.comp_assoc]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hA' ⟨y, hy, rfl⟩
      exact ⟨w, by rw [SystemArrow.mapOcc_comp, hw, ← hmvX]⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hB' ⟨y, hy, rfl⟩
      exact ⟨w, by rw [SystemArrow.mapOcc_comp, hw, ← hmvY]⟩
    · rintro _ ⟨w, rfl⟩
      exact M.R_mono k i hki ⟨fa.mapOcc w, hrA ⟨w, rfl⟩, rfl⟩
    · rintro _ ⟨w, rfl⟩
      exact M.S_mono k i hki ⟨fv.mapOcc w, hrV ⟨w, rfl⟩, rfl⟩
  intro A0 B0 hA hB hcA hcB
  by_cases hlim : Order.IsSuccLimit i
  · have hRA : ∀ x : A0, ∃ k, ∃ hk : k < i, ∃ y ∈ M.R k, (M.stX k i hk.le).mapOcc y = x.val :=
      fun x => M.R_cont i hlim x.val (hA x.property)
    have hSB : ∀ x : B0, ∃ k, ∃ hk : k < i, ∃ y ∈ M.Sb k, (M.stY k i hk.le).mapOcc y = x.val :=
      fun x => M.S_cont i hlim x.val (hB x.property)
    choose kA hkA yA hyA hyA' using hRA
    choose kB hkB yB hyB hyB' using hSB
    obtain ⟨jA, hjA, hjA'⟩ := infra_78s_eb_req1_bound i kA hkA (hcA.trans_lt hi)
    obtain ⟨jB, hjB, hjB'⟩ := infra_78s_eb_req1_bound i kB hkB (hcB.trans_lt hi)
    have hj : max jA jB < i := max_lt hjA hjB
    obtain ⟨k, hk1, hk2⟩ := wellFounded_lt.has_min (Set.Ioi (max jA jB)) ⟨i, hj⟩
    have hcov : max jA jB ⋖ k := ⟨hk1, fun c hjc hck => hk2 c hjc hck⟩
    have hki : k ≤ i := not_lt.1 (hk2 i hj)
    obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, h1, h2, h3, h4⟩ := hlift _ k hcov hki
      (Set.range (fun x : A0 =>
        (M.stX (kA x) (max jA jB) ((hjA' x).trans (le_max_left _ _))).mapOcc (yA x)))
      (Set.range (fun x : B0 =>
        (M.stY (kB x) (max jA jB) ((hjB' x).trans (le_max_right _ _))).mapOcc (yB x)))
      (by rintro _ ⟨x, rfl⟩; exact M.R_mono _ _ _ ⟨_, hyA x, rfl⟩)
      (by rintro _ ⟨x, rfl⟩; exact M.S_mono _ _ _ ⟨_, hyB x, rfl⟩)
      (Cardinal.mk_range_le.trans hcA) (Cardinal.mk_range_le.trans hcB)
    refine ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, fun x hx => h1 ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩,
      fun x hx => h2 ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩, h3, h4⟩
    · rw [← hmvX]; exact hyA' ⟨x, hx⟩
    · rw [← hmvY]; exact hyB' ⟨x, hx⟩
  · rcases Order.not_isSuccLimit_iff.1 hlim with hmin | hpre
    · exfalso
      have h0 : (Ordinal.ToType.toOrd i).val = 0 := by
        by_contra hne
        have hpos : (0 : Ordinal) < (Ordinal.ToType.toOrd i).val := pos_iff_ne_zero.2 hne
        have hc : Ordinal.ToType.mk ⟨0, hpos.trans (Ordinal.ToType.toOrd i).property⟩ < i := by
          rw [hlt, hval]; exact hpos
        exact hmin.not_lt hc
      have hc0 : General.stageCof78 i = 0 := by
        unfold General.stageCof78; rw [h0, Ordinal.cof_zero]
      rw [hc0] at hi
      simp at hi
    · obtain ⟨i', hi'⟩ : ∃ i', i' ⋖ i := by
        by_contra hne
        push Not at hne
        exact hpre (fun b hb => hne b hb)
      have hs : (Ordinal.ToType.toOrd i).val = Order.succ (Ordinal.ToType.toOrd i').val := by
        have h1 : (Ordinal.ToType.toOrd i').val < (Ordinal.ToType.toOrd i).val := (hlt _ _).1 hi'.lt
        refine le_antisymm ?_ (Order.succ_le_of_lt h1)
        by_contra hne
        push Not at hne
        have hc1 : i' < Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).property⟩ := by
          rw [hlt, hval]; exact Order.lt_succ _
        have hc2 : Ordinal.ToType.mk ⟨_, hne.trans (Ordinal.ToType.toOrd i).property⟩ < i := by
          rw [hlt, hval]; exact hne
        exact hi'.2 hc1 hc2
      have hμ0 : μ = 0 := by
        have hc1 : General.stageCof78 i = 1 := by
          unfold General.stageCof78; rw [hs, Order.succ_eq_add_one, Ordinal.cof_add_one]
        rw [hc1] at hi
        by_contra hne
        exact absurd hi (not_lt.2 (Cardinal.one_le_iff_ne_zero.2 hne))
      have hA0 : A0 = ∅ := Set.isEmpty_coe_sort.1 <| Cardinal.mk_eq_zero_iff.1 <|
        (nonpos_iff_eq_zero.1 (by rw [← hμ0]; exact hcA))
      have hB0 : B0 = ∅ := Set.isEmpty_coe_sort.1 <| Cardinal.mk_eq_zero_iff.1 <|
        (nonpos_iff_eq_zero.1 (by rw [← hμ0]; exact hcB))
      obtain ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, -, -, h3, h4⟩ :=
        hlift i' i hi' le_rfl ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) (by simp) (by simp)
      subst hA0 hB0
      exact ⟨A, V, fa, fv, incl, hfa, hfv, hincl, hsq, Set.empty_subset _, Set.empty_subset _,
        h3, h4⟩

end
end AEC
