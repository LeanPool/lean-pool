/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSbChain
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSbUnion
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSbSelect
public import LeanPool.AbstractElementaryCategoricity.Section5.Lim

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the θ⁺-chain of level-λ pairs A_α ≤ U_α inside R_i, S_i and its union A ≤ U, with bounded
  copies of every (b, c) inside A
- excerpt: aec.tex 2987-2995 "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects
  inside R_i, S_i. Keep I_p in every base and b in every top. At successor stage α + 1, take a
  tuple enumerating U_α. By the second closure requirement it has λ approximation copies in R_i.
  Include every coordinate of these copies in A_{α+1}, and include A_α, U_α in the next pair, using
  the first closure requirement. The requests have cardinality λ. At proper limits take unions; the
  upper bound clause into X_i, Y_i keeps them strong there. ... Both unions are level-λ objects,
  and the common upper bound clause gives A ≤ U. Let c have length at most θ in U. Regularity of
  θ^+ puts (b, c) inside some U_α. The next base contains λ copies of its type over X_i, with the
  exception estimates above. For any fixed sufficient testing arity below λ, select a bounded
  subsequence longer than that arity's exception bound."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of the single-model
  ThetaShrink.lean. Assembled (Dec 8) from `infra_78s_sb_chain` (the θ⁺-chain with copies of every
  bounded list from the chain), `infra_78s_sb_union` (the union pair, Definition 5.2(1)) and
  `infra_78s_sb_select` (the bounded subsequence). The levels λ are taken in `T5 ∩ Lim T5`
  (Convention 5.3 `EligibleSubclass.lim`), so that λ is a limit cardinal and the bounded
  subsequence (τ + θ + ℵ₀)⁺ stays below λ. Interpretation (not a repair).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The θ⁺-chain of pairs and its union.** -/
theorem infra_78s_sh_build {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        #p.idx ≤ θ →
        ∀ (seq : ApproximationSequence p) (M : General.Matrix78 W hμ hκ X p seq ρ) i,
          μ < General.stageCof78 i → M.Req1 i → M.Req2 i →
          ∃ (A U : W.Object μ hμ)
            (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
            (_hincl : W.permitted (X := A) (Y := U) incl)
            (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ (M.Xs i)))
            (_hfa : W.permitted (X := A) (Y := M.Xs i) fa)
            (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ (M.Ys i)))
            (_hfu : W.permitted (X := U) (Y := M.Ys i) fu)
            (b : p.idx → Occurrence K S (W.asSystem hμ U)),
            SystemArrow.comp incl fu = SystemArrow.comp fa (M.j i) ∧
            (∀ a k, ∃ y, fa.mapOcc y = (M.ι i).mapOcc (seq.family a k)) ∧
            (∀ a, fu.mapOcc (b a) = M.b i a) ∧
            Set.range fu.mapOcc ⊆ M.Sb i ∧
            ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
              ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → p.idx ⊕ J →
                Occurrence K S (W.asSystem hμ A)),
                τ + ℵ₀ < #κI ∧ #(κI × (p.idx ⊕ J)) < μ ∧
                ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ (M.Xs i))), #ι ≤ τ →
                  #{k : κI // ¬ W.DiagramEq (X := M.Ys i) (Y := M.Xs i)
                    (typeJoint (p := asTuple (M.j i) (M.j_arrow i) (fu.mapOcc ∘ seqJoint b c)) Z)
                    (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀ := by
  classical
  have hT5' : EligibleSubclass T5 T5 := ⟨subset_rfl, hT5.2.1, hT5.2.2⟩
  refine ⟨T5 ∩ Lim T5, hT5'.lim, ?_⟩
  rintro μ ⟨-, hμL⟩ κ ρ hμ hκ hμρ hpow hρκ X p θ hθ hθμ hidx seq M i hcof h1 h2
  have hμ0 := W.eligible_infinite μ hμ
  -- λ is a limit cardinal (Convention 5.3: λ = sup (T ∩ λ))
  have hlim : ∀ x, x < μ → Order.succ x < μ := by
    intro x hx
    have hne : (T5 ∩ Set.Iio μ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' := hμL.1
      rw [h, sSup_empty] at h'
      exact hμL.2.ne' (h'.symm.trans bot_eq_zero)
    obtain ⟨y, ⟨-, hyμ⟩, hxy⟩ := exists_lt_of_lt_csSup hne (by rw [hμL.1]; exact hx)
    exact (Order.succ_le_of_lt hxy).trans_lt hyμ
  have hμκ : μ ≤ κ :=
    (hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)).le
  -- "Construct increasing pairs A_α ≤ U_α (α < θ^+) of level-λ subobjects inside R_i, S_i"
  obtain ⟨A, U, fa, fu, incl, hfa, hfu, hincl, hsq, hmA, hmU, hUS, hanc, hb, hcop⟩ :=
    infra_78s_sb_chain hW θ hθ hθμ hidx seq M i h1 h2
  have hcard : #(Order.succ θ).ord.ToType = Order.succ θ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hι : #(Order.succ θ).ord.ToType ≤ μ := hcard.trans_le (Order.succ_le_of_lt hθμ)
  have : Nonempty (Order.succ θ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [hcard]; exact ne_of_gt ((zero_le (a :=
      θ)).trans_lt (Order.lt_succ_of_not_isMax (not_isMax θ))))
  -- "Both unions are level-λ objects, and the common upper bound clause gives A ≤ U."
  obtain ⟨A', U', incl', fa', fu', hincl', hfa', hfu', hsq', hrA, hrU⟩ :=
    infra_78s_sb_union hW hμκ (M.j i) (M.j_arrow i) hι A U fa fu incl hfa hfu hincl hsq hmA hmU
  have memA : ∀ α y, ∃ z, fa'.mapOcc z = (fa α).mapOcc y := fun α y => by
    have : (fa α).mapOcc y ∈ Set.range fa'.mapOcc := hrA ▸ Set.mem_iUnion.2 ⟨α, y, rfl⟩
    exact this
  have memU : ∀ α y, ∃ z, fu'.mapOcc z = (fu α).mapOcc y := fun α y => by
    have : (fu α).mapOcc y ∈ Set.range fu'.mapOcc := hrU ▸ Set.mem_iUnion.2 ⟨α, y, rfl⟩
    exact this
  let α0 : (Order.succ θ).ord.ToType := Classical.arbitrary _
  -- "Keep I_p in every base and b in every top."
  have hbU : ∀ a, ∃ z, fu'.mapOcc z = M.b i a := by
    intro a
    obtain ⟨y, hy⟩ := hb α0 a
    obtain ⟨z, hz⟩ := memU α0 y
    exact ⟨z, hz.trans hy⟩
  choose bU hbU using hbU
  refine ⟨A', U', incl', hincl', fa', hfa', fu', hfu', bU, hsq', ?_, hbU, ?_, ?_⟩
  · intro a k
    obtain ⟨y, hy⟩ := hanc α0 a k
    obtain ⟨z, hz⟩ := memA α0 y
    exact ⟨z, hz.trans hy⟩
  · rw [hrU]
    exact Set.iUnion_subset hUS
  · intro J c hJ τ hτ
    -- "Let c have length at most θ in U. Regularity of θ^+ puts (b, c) inside some U_α."
    have hdJ : #(p.idx ⊕ J) ≤ θ := by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add hidx hJ).trans (add_eq_self hθ).le
    have hdin : ∀ a, ∃ α y, (fu α).mapOcc y = (fu'.mapOcc ∘ seqJoint bU c) a := by
      intro a
      have : (fu'.mapOcc ∘ seqJoint bU c) a ∈ ⋃ α, Set.range (fu α).mapOcc :=
        hrU ▸ ⟨_, rfl⟩
      obtain ⟨α, y, hy⟩ := Set.mem_iUnion.1 this
      exact ⟨α, y, hy⟩
    -- "The next base contains λ copies of its type over X_i, with the exception estimates above."
    obtain ⟨κI, fam, hκI, hfamA, hexc⟩ := hcop (fu'.mapOcc ∘ seqJoint bU c) hdJ hdin
    -- "select a bounded subsequence longer than that arity's exception bound"
    obtain ⟨s, hs1, hs2⟩ := infra_78s_sb_select hlim (hθ.trans_lt hθμ) hτ (hdJ.trans_lt hθμ) hκI
    have hfamA' : ∀ k a, ∃ z, fa'.mapOcc z = fam k a := by
      intro k a
      obtain ⟨α, y, hy⟩ := hfamA k a
      obtain ⟨z, hz⟩ := memA α y
      exact ⟨z, hz.trans hy⟩
    choose g hg using hfamA'
    have hfun : ∀ k, (fa'.mapOcc ∘ fun a => g k a) = fam k := fun k => funext fun a => hg k a
    refine ⟨s, fun k a => g k.val a, hs1, hs2, ?_⟩
    intro ι Z hιτ
    refine le_trans ?_ (hexc Z (hιτ.trans_lt hτ))
    refine Cardinal.mk_le_of_injective
      (f := fun k => ⟨k.val.val, by rw [← hfun k.val.val]; exact k.property⟩) ?_
    intro a b h
    have h' : a.val.val = b.val.val := Subtype.mk.inj h
    exact Subtype.ext (Subtype.ext h')

end
end AEC
