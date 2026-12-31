/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sStFree

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: local character at a matrix stage of cofinality > λ: a list of length at most λ from an
  earlier top has its actual type over X_i free from some earlier stage, and from every later stage
  up to i
- excerpt: aec.tex 2969 "At a limit i of cofinality greater than λ, every requested list was
  contained at an earlier stage. Local character applied to that list, whose length is at most λ <
  cf(i), says that its actual type over X_i is free from some earlier stage."
- note: piece of `infra_78s_eb_req2`; the stage-`i` counterpart of `infra_78s_st_free` (which works
  over the final union): Proposition 6.13 (`infra_613s_local`) on the chain below `i` (continuous
  by `contX`), then base monotonicity (`infra_78s_tied_base_mono`). The level κ is drawn from an
  eligible subclass (local character at κ). Proved (Dec 8): the bases below `i` form a
  `SameLevelChain` with union `X_i` (`contX`), Proposition 6.13 gives `j_o`, and
  `infra_78s_tied_base_mono` moves freeness up to every `k < i`. REPAIR OF STUB DECOMPOSITION: the
  conclusion is stated for `k < i` (the stub had `k ≤ i`); the only use (`infra_78s_eb_req2`) takes
  `k` the cover of `j1 < i`, which is `< i` since `i` is a limit.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Local character at a stage of cofinality `> λ`.** -/
theorem infra_78s_er_local {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
          (M : General.Matrix78 W hμ hκ X p seq ρ) (i : (Order.succ ρ).ord.ToType),
          μ < General.stageCof78 i → ∀ (j0 : (Order.succ ρ).ord.ToType) (hj0 : j0 < i)
          {J : Type u} (v : J → Occurrence K S (W.asSystem hκ (M.Ys j0))), #J ≤ μ →
          ∃ j1, j0 ≤ j1 ∧ j1 < i ∧ ∀ k (_h1 : j1 ≤ k) (h2 : k < i),
            General.IsTiedFree (M.stX k i h2.le)
              ((asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)).restrict
                (M.stX k i h2.le) (M.stX_arrow k i h2.le))
              (asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ κ ρ ⟨hκ1, hκ2⟩ hμ hκ hμρ hρκ X p seq M i hi j0 hj0 J v hJ
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hlt : ∀ a b : (Order.succ ρ).ord.ToType,
      a < b ↔ (Ordinal.ToType.toOrd a).val < (Ordinal.ToType.toOrd b).val :=
    fun a b => by rw [← Ordinal.ToType.mk.symm.lt_iff_lt]; rfl
  have hval : ∀ z : Set.Iio (Order.succ ρ).ord,
      (Ordinal.ToType.toOrd (Ordinal.ToType.mk z)).val = z.val := fun z => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk z)).val = z.val
    rw [OrderIso.symm_apply_apply]
  let oi := (Ordinal.ToType.toOrd i).val
  have hoi : oi < (Order.succ ρ).ord := (Ordinal.ToType.toOrd i).property
  have hcof : μ < oi.cof := hi
  have hL : Order.IsSuccLimit oi :=
    Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans_le (hμ0.trans hcof.le))
  -- `i` is a limit stage
  have hlim : Order.IsSuccLimit i := by
    by_contra hnl
    rcases Order.not_isSuccLimit_iff.1 hnl with hmin | hpre
    · have hpos : (0 : Ordinal) < oi := pos_iff_ne_zero.2 (Ordinal.isSuccLimit_iff.1 hL).1
      have hc : Ordinal.ToType.mk ⟨0, hpos.trans hoi⟩ < i := by
        rw [hlt, hval]; exact hpos
      exact hmin.not_lt hc
    · obtain ⟨i', hi'⟩ : ∃ i', i' ⋖ i := by
        by_contra hne
        push Not at hne
        exact hpre (fun b hb => hne b hb)
      have h1' : (Ordinal.ToType.toOrd i').val < oi := (hlt _ _).1 hi'.lt
      have hs : Order.succ (Ordinal.ToType.toOrd i').val < oi := hL.succ_lt h1'
      have hc1 : i' < Ordinal.ToType.mk ⟨_, hs.trans hoi⟩ := by
        rw [hlt, hval]; exact Order.lt_succ _
      have hc2 : Ordinal.ToType.mk ⟨_, hs.trans hoi⟩ < i := by
        rw [hlt, hval]; exact hs
      exact hi'.2 hc1 hc2
  have hmk : ∀ α (hα : α < oi), Ordinal.ToType.mk ⟨α, hα.trans hoi⟩ < i := fun α hα => by
    rw [hlt, hval]; exact hα
  -- the bases below `i`, with union `X_i`
  let C : General.SameLevelChain W hκ :=
    { δ := oi
      hlim := ⟨pos_iff_ne_zero.2 (Ordinal.isSuccLimit_iff.1 hL).1, hL⟩
      obj := fun α hα => M.Xs (Ordinal.ToType.mk ⟨α, hα.trans hoi⟩)
      le := fun hα hβ h => M.stX _ _ (Ordinal.ToType.mk.le_iff_le.2
        (show (⟨_, hα.trans hoi⟩ : Set.Iio (Order.succ ρ).ord) ≤ ⟨_, hβ.trans hoi⟩ from h))
      le_arrow := fun _ _ _ => M.stX_arrow _ _ _
      le_comp := fun _ _ _ _ _ => M.stX_comp _ _ _ _ _
      unionObj := M.Xs i
      toUnion := fun α hα => M.stX _ i (hmk α hα).le
      toUnion_arrow := fun _ _ => M.stX_arrow _ _ _
      toUnion_comp := fun _ _ _ => M.stX_comp _ _ _ _ _
      joint := fun x => by
        obtain ⟨k, hk, y, hy⟩ := M.contX i hlim x
        obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
        have hαi : α < oi := by
          have := (hlt _ _).1 hk
          rwa [hval] at this
        exact ⟨α, hαi, y, hy⟩ }
  let q : TupleOver K S W hκ C.unionObj :=
    asTuple (M.j i) (M.j_arrow i) ((M.stY j0 i hj0.le).mapOcc ∘ v)
  have hqκ : #q.idx < κ := hJ.trans_lt hμκ
  have hqc : #q.idx < C.δ.cof := hJ.trans_lt hcof
  -- "Local character ... says that its actual type over X_i is free from some earlier stage."
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκ1 hκ C q rfl hqκ hqc
  have hS : ∀ {A : W.Object κ hκ} (q' : TupleOver K S W hκ A),
      q'.ν = κ → #q'.idx < κ → ∀ lam, lam < κ →
      ∃ seq : ApproximationSequence q',
        lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < κ ∧ seq.τ = max lam ℵ₀ :=
    fun q' => Hseq κ hκ2 hκ q'
  refine ⟨max j0 (Ordinal.ToType.mk ⟨jo, hjo.trans hoi⟩), le_max_left _ _,
    max_lt hj0 (hmk jo hjo), ?_⟩
  intro k hk1 hk2
  obtain ⟨⟨ko, hko'⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
  have hko : ko < oi := by
    have := (hlt _ _).1 hk2
    rwa [hval] at this
  have hjoko : jo ≤ ko := Ordinal.ToType.mk.le_iff_le.1 ((le_max_right _ _).trans hk1)
  have e1 := infra_78s_tied_arrow_congr (C.toUnion_arrow jo hjo)
    (W.comp _ _ (C.le_arrow hjo hko hjoko) (C.toUnion_arrow ko hko)) q
    (C.toUnion_comp hjo hko hjoko).symm hF
  exact infra_78s_tied_base_mono hW hS (C.le hjo hko hjoko) (C.le_arrow hjo hko hjoko)
    (C.toUnion ko hko) (C.toUnion_arrow ko hko) q rfl hqκ e1

end
end AEC
