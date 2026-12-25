/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbReq1
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sErLocal
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sErTransfer

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: closure requirement 2 at every stage of cofinality > λ, from the successor bookkeeping,
  local character and the free-extension theorem
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was
  contained at an earlier stage. Local character applied to that list, whose length is at most λ <
  cf(i), says that its actual type over X_i is free from some earlier stage. Approximations placed
  in a later intervening successor base still compute it over X_i by the free-extension theorem.
  Their copies lie in R_i. ... This proves both requirements at the indicated limits."
- note: piece of `infra_78s_en_build`; general-scheme counterpart of
  `infra_78_bookkeeping_req2_high_cof` / `infra_78_bookkeeping_req2_list_high_cof`
  (Bookkeeping.lean). The level κ is drawn from an eligible subclass (local character, Proposition
  6.13, and the free-extension theorem at κ). Planned proof: continuity puts the list in `S_j`, `j
  < i`; local character (`infra_613s_local`) gives freeness from some `X_{j'}`, `j' < i`; the
  copies at the successor of `max j j'` (`BkSucc2`) moved to `X_i` compute the type over `X_i`
  (free-extension / majority characterization), and lie in `R_i` by `R_mono`. Pre-decomposed (Dec
  8) into `infra_78s_er_local` (local character at stage i) and `infra_78s_er_transfer`
  (free-extension transfer of the copies); assembled sorry-free: continuity and
  `infra_78s_eb_req1_bound` put the list in `S_{j0}`, local character gives `j1`, the copies at the
  cover of `j1` (`BkSucc2`) are moved to `X_i` (in `R_i` by `R_mono`). For λ = 0 the list is empty
  and no copies are needed. REPAIR OF STUB DECOMPOSITION: `[CategoricalUnbounded K]` added (a
  standing assumption of `infra_78s_en_build`, needed by Proposition 6.13).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Closure requirement 2 at the indicated limits.** -/
theorem infra_78s_eb_req2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ), (∀ i, M.BkSucc2 i) →
          ∀ i, μ < General.stageCof78 i → M.Req2 i := by
  obtain ⟨T, hT, Hloc⟩ := infra_78s_er_local W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p seq M hbk i hi J d hJ hd
  have hκ0 : (0 : Cardinal) < κ := pos_of_gt hρκ
  rcases eq_or_ne μ 0 with hμ0 | hμ0
  · subst hμ0
    refine ⟨PEmpty, fun l => PEmpty.elim l, by simp, by simpa using hκ0,
      fun l => PEmpty.elim l, fun Z _ => by simp⟩
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).val < (Ordinal.ToType.toOrd b).val :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).val = z.val := fun z => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).val = z.val
    rw [OrderIso.symm_apply_apply]
  have hmvY : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c) y, (M.stY a c (h1.trans h2)).mapOcc y =
      (M.stY b c h2).mapOcc ((M.stY a b h1).mapOcc y) := fun a b c h1 h2 y => by
    rw [← M.stY_comp a b c h1 h2]; rfl
  -- a stage of cofinality `> λ > 0` is a limit
  have hlim : Order.IsSuccLimit i := by
    by_contra hnl
    rcases Order.not_isSuccLimit_iff.1 hnl with hmin | hpre
    · have h0 : (Ordinal.ToType.toOrd i).val = 0 := by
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
      have hc1 : General.stageCof78 i = 1 := by
        unfold General.stageCof78; rw [hs, Order.succ_eq_add_one, Ordinal.cof_add_one]
      rw [hc1] at hi
      exact hμ0 (by by_contra hne; exact absurd hi (not_lt.2 (Cardinal.one_le_iff_ne_zero.2 hne)))
  -- the list comes from one earlier top `S_{j0}`
  have hSB : ∀ a : J, ∃ k, ∃ hk : k < i, ∃ y ∈ M.Sb k, (M.stY k i hk.le).mapOcc y = d a :=
    fun a => M.S_cont i hlim (d a) (hd a)
  choose kd hkd yd hyd hyd' using hSB
  obtain ⟨j0, hj0, hj0'⟩ := infra_78s_eb_req1_bound i kd hkd (hJ.trans_lt hi)
  let d' : J → Occurrence K S (W.asSystem hκ (M.Ys j0)) :=
    fun a => (M.stY (kd a) j0 (hj0' a)).mapOcc (yd a)
  have hdd : d = (M.stY j0 i hj0.le).mapOcc ∘ d' := by
    funext a
    change d a = (M.stY j0 i hj0.le).mapOcc ((M.stY (kd a) j0 (hj0' a)).mapOcc (yd a))
    rw [← hmvY]; exact (hyd' a).symm
  -- local character, then the copies at the cover of `j1`
  obtain ⟨j1, hj01, hj1, hfree⟩ := Hloc μ κ ρ hκT hμ hκ hμρ hρκ M i hi j0 hj0 d' hJ
  obtain ⟨kc, hk1, hk2⟩ := wellFounded_lt.has_min (Set.Ioi j1) ⟨i, hj1⟩
  have hcov : j1 ⋖ kc := ⟨hk1, fun c hjc hck => hk2 c hjc hck⟩
  have hki' : kc ≤ i := not_lt.1 (hk2 i hj1)
  have hkci : kc < i := lt_of_le_of_ne hki' (fun h => hlim.isSuccPrelimit j1 (h ▸ hcov))
  have hki : kc ≤ i := hkci.le
  obtain ⟨κI, fam, hκI, hcb, hR, hexc⟩ := hbk j1 kc hcov ((M.stY j0 j1 hj01).mapOcc ∘ d') hJ
    (fun a => M.S_mono j0 j1 hj01 ⟨d' a, M.S_mono _ _ _ ⟨yd a, hyd a, rfl⟩, rfl⟩)
  have hfun : (M.stY kc i hki).mapOcc ∘ ((M.stY j1 kc hcov.le).mapOcc ∘
      ((M.stY j0 j1 hj01).mapOcc ∘ d')) = (M.stY j0 i hj0.le).mapOcc ∘ d' := by
    funext a
    change (M.stY kc i hki).mapOcc ((M.stY j1 kc hcov.le).mapOcc ((M.stY j0 j1 hj01).mapOcc (d' a)))
      = (M.stY j0 i hj0.le).mapOcc (d' a)
    rw [← hmvY, ← hmvY]
  have hfr := hfree kc (hcov.le) hkci
  rw [← hfun] at hfr
  have hμκ : μ ≤ κ := (hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)).le
  refine ⟨κI, fun l a => (M.stX kc i hki).mapOcc (fam l a), hκI, hcb,
    fun l a => M.R_mono kc i hki ⟨fam l a, hR l a, rfl⟩, fun Z hZ => ?_⟩
  rw [hdd, ← hfun]
  exact infra_78s_er_transfer hW hμκ (M.stX kc i hki) (M.stX_arrow kc i hki) (M.j kc) (M.j_arrow kc)
    (M.j i) (M.j_arrow i) (M.stY kc i hki) (M.stY_arrow kc i hki) (M.j_sq kc i hki) _ hfr fam hcb
    hexc Z hZ

end
end AEC
