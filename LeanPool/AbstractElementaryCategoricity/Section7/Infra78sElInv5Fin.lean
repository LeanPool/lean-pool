/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.Bookkeeping
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sLocal
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage for a finite mark — local character in the union, then
  transitivity
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the
  marginal invariant." For a finite mark (Proposition 7.8 proper) this is local character
  (Proposition 6.13) and transitivity, cf. 3077 "Each finite sublist of the fixed mark is a finite
  tuple. Its actual free evaluations at the proper stages persist at the union by local character
  and transitivity."
- note: piece of `infra_78s_el_inv5`; general-scheme counterpart of
  `infra_78_limit_invariant5_finite` (LimitStep.lean). Proved (Dec 8): the stages below the limit
  as a `SameLevelChain` over X_∞ (ordinal indexing by the Bookkeeping lemmas `infra78Stg`, `_lt`,
  `_mono`, `_surj`, `_ord_limit`), Proposition 6.13 (`infra_613s_local`, a finite mark is shorter
  than the cofinality), the stage's invariant (5) read in Y_∞
  (`infra_79s_tiedFreeMixed_right_congr`), and transitivity (`infra_79s_tied_trans`). Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union, finite mark.** -/
theorem infra_78s_el_inv5_fin (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        Finite p.idx → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) (Xu Yu : W.Object κ hκ)
          (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
          (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
          (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
          (_hlX : ∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a))
          (_hlY : ∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a))
          (hju : W.permitted (X := Xu) (Y := Yu) ju),
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) →
          (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) →
          (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) →
          (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) →
          ∀ a0, General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p
            (asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)) (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  refine ⟨T1, h1, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju hlX hlY hju
    hlXc hlYc hsq hcX a0
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hpfin : #p.idx < ℵ₀ := Cardinal.mk_lt_aleph0 _
  have eY : ∀ a b (h : a ≤ b) y, (lY a).mapOcc y = (lY b).mapOcc ((C.arr a b h).fY.mapOcc y) :=
    fun a b h y => by rw [← hlYc a b h]; rfl
  have hιc : ∀ a, SystemArrow.comp (C.st a).ι (lX a) = SystemArrow.comp (C.st a0).ι (lX a0) := by
    intro a
    have h1 : ∀ c (h : c ≤ max a a0), SystemArrow.comp (C.st c).ι (lX c) =
        SystemArrow.comp (C.st (max a a0)).ι (lX (max a a0)) := by
      intro c h
      rw [← hlXc c _ h, ← SystemArrow.comp_assoc, (C.arr c _ h).ι_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  have hbc : ∀ a x, (lY a).mapOcc ((C.st a).b x) = (lY a0).mapOcc ((C.st a0).b x) := by
    intro a x
    have h1 : ∀ c (h : c ≤ max a a0), (lY c).mapOcc ((C.st c).b x) =
        (lY (max a a0)).mapOcc ((C.st (max a a0)).b x) := by
      intro c h
      rw [eY c _ h, ← (C.arr c _ h).b_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  -- the stages below the limit, indexed by ordinals, as one chain over `X_∞`
  obtain ⟨hδ0, hδlim⟩ := infra_78_stg_ord_limit (ρ := ρ) k hk
  let st : ∀ α, α < (Ordinal.ToType.toOrd k).val → {a // a < k} := fun α hα =>
    ⟨infra78Stg (ρ := ρ) k α hα, infra_78_stg_lt k α hα⟩
  let C' : General.SameLevelChain W hκ :=
    { δ := (Ordinal.ToType.toOrd k).val
      hlim := ⟨hδ0, hδlim⟩
      obj := fun α hα => (C.st (st α hα)).Xo
      le := fun hα hβ h => (C.arr _ _ (infra_78_stg_mono k hα hβ h)).fX
      le_arrow := fun _ _ _ => (C.arr _ _ _).hfX
      le_comp := fun _ _ _ _ _ => C.compX _ _ _ _ _
      unionObj := Xu
      toUnion := fun α hα => lX (st α hα)
      toUnion_arrow := fun _ _ => hlX _
      toUnion_comp := fun _ _ _ => hlXc _ _ _
      joint := fun x => by
        obtain ⟨a, y, hy⟩ := hcX x
        obtain ⟨α, hα, he⟩ := infra_78_stg_surj k a.val a.property
        have ha : st α hα = a := Subtype.ext he
        subst ha
        exact ⟨α, hα, y, hy⟩ }
  let q : TupleOver K S W hκ C'.unionObj := asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)
  have hqκ : #q.idx < κ := (hpfin.trans_le hκ0 : #p.idx < κ)
  have hcof : #q.idx < C'.δ.cof :=
    (hpfin.trans_le (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 hδlim)) : #p.idx < _)
  -- Proposition 6.13: the (finite) mark is free over `X_∞` from some stage
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκT hκ C' q rfl hqκ hcof
  have hF' : General.IsTiedFreeMixed (lX (st jo hjo)) (q.restrict (lX (st jo hjo)) (hlX _)) q
      (Equiv.refl _) := hF
  -- the stage's invariant (5), read in `Y_∞`
  have hS : SameGaloisType (asTuple (C.st (st jo hjo)).j (C.st (st jo hjo)).j_arrow
      (C.st (st jo hjo)).b) (q.restrict (lX (st jo hjo)) (hlX _)) (Equiv.refl _)
        (Equiv.refl _) := by
    refine ⟨κ, hκ, Yu, lY (st jo hjo), SystemArrow.refl _, hlY _,
      W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), fun v => ?_, fun t => hbc _ t⟩
    ext x
    exact DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (hsq (st jo hjo))) x
  have hR := infra_79s_tiedFreeMixed_right_congr (q := p)
    (qB := asTuple (C.st (st jo hjo)).j (C.st (st jo hjo)).j_arrow (C.st (st jo hjo)).b)
    (qB' := q.restrict (lX (st jo hjo)) (hlX _)) (C.st (st jo hjo)).ι (Equiv.refl _) (Equiv.refl _)
    (C.st (st jo hjo)).inv5 hS (hpfin.trans_le hμ0) hμκ.le hμκ.le
  -- transitivity
  have hT := infra_79s_tied_trans hW (C.st (st jo hjo)).ι (C.st (st jo hjo)).ι_arrow
    (lX (st jo hjo)) (hlX _) p _ q _ (Equiv.refl _) hμκ.le le_rfl hR hF'
  rw [hιc] at hT
  have key : ∀ e' : p.idx ≃ q.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q e' →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ (by ext t; rfl) hT

end
end AEC
