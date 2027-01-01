/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sUnique
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: invariant (5) at a limit stage for a bounded mark satisfying Definition 7.7
- excerpt: aec.tex 2973 "At limits use the working scheme's unions; Definition 7.7 preserves the
  marginal invariant."; 2928 "A bounded marginal type p satisfies the continuity condition used
  here if the following holds at every sufficiently closed eligible level to which p is freely
  lifted."
- note: piece of `infra_78s_el_inv5`; general-scheme counterpart of
  `infra_78_matrix_limit_step_def77` (Prop78General.lean). Proved (Dec 8): Definition 7.7 at κ,
  with stage-wise freeness over X_0 by cancellation through the Theorem 6.10 free lift (existence,
  transitivity, uniqueness).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Invariant (5) at a union, bounded mark with Definition 7.7.** -/
theorem infra_78s_el_inv5_tied (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ) → p.ν = μ →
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
  obtain ⟨Te, he, Hex⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨Tu, hu, Hun⟩ := infra_610s_unique W hW T5 hT5
  refine ⟨Te ∩ Tu, he.inter hu, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju hlX hlY hju
    hlXc hlYc hsq hcX a0
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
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
  let q : TupleOver K S W hκ C'.unionObj := asTuple ju hju ((lY a0).mapOcc ∘ (C.st a0).b)
  have hpμ : #p.idx < μ := hp.1.trans_lt hθμ
  have hpκ : #p.idx < κ := hpμ.trans hμκ
  -- each stage's invariant (5), read in `Y_∞`
  have hR : ∀ a, General.IsTiedFreeMixed (C.st a).ι p (q.restrict (lX a) (hlX a))
      (Equiv.refl _) := by
    intro a
    have hS : SameGaloisType (asTuple (C.st a).j (C.st a).j_arrow (C.st a).b)
        (q.restrict (lX a) (hlX _)) (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨κ, hκ, Yu, lY a, SystemArrow.refl _, hlY _,
        W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), fun v => ?_, fun t => hbc _ t⟩
      ext x
      exact DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (hsq a)) x
    have h := infra_79s_tiedFreeMixed_right_congr (q := p)
      (qB := asTuple (C.st a).j (C.st a).j_arrow (C.st a).b)
      (qB' := q.restrict (lX a) (hlX _)) (C.st a).ι (Equiv.refl _) (Equiv.refl _)
      (C.st a).inv5 hS (hpμ.trans_le le_rfl) hμκ.le hμκ.le
    exact h
  let s0 := st 0 hδ0
  -- stage-wise tied freeness over `X_0`: cancellation through the free lift (Theorem 6.10)
  have hst : ∀ (i : Ordinal.{u}) (hi : i < C'.δ),
      General.IsTiedFree (C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
        (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
    intro i hi
    let f := C'.le C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)
    have hf := C'.le_arrow C'.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i)
    obtain ⟨r, eB, hrν, -, hr⟩ := Hex κ κ hκT.1 hκT.1 hκ hκ le_rfl f hf
      (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)) rfl hpκ
    have ht := infra_79s_tied_trans hW (C.st s0).ι (C.st s0).ι_arrow f hf p _ r
      (Equiv.refl _) eB hμκ.le le_rfl (hR s0) hr
    have hιf : SystemArrow.comp (C.st s0).ι f = (C.st (st i hi)).ι :=
      (C.arr _ _ (infra_78_stg_mono k C'.hlim.1 hi bot_le)).ι_comp
    rw [hιf] at ht
    have hU := Hun μ κ hμT.2 hκT.2 hμ hκ hμκ.le (C.st (st i hi)).ι (C.st (st i hi)).ι_arrow p
      (q.restrict (lX (st i hi)) (hlX _)) r (Equiv.refl _) ((Equiv.refl _).trans eB) hν hpμ rfl hrν
      (hR _) ht
    have hc := infra_79s_tiedFreeMixed_right_congr (qB := r)
      (qB' := q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) f eB
      ((Equiv.refl _).trans eB).symm hr hU.symm hpκ (by rw [hrν]) le_rfl
    have key : ∀ e' : (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1)).idx ≃
        (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)).idx, e' = Equiv.refl _ →
        General.IsTiedFreeMixed f _ _ e' → General.IsTiedFree f
          (q.restrict (C'.toUnion 0 C'.hlim.1) (C'.toUnion_arrow 0 C'.hlim.1))
          (q.restrict (C'.toUnion i hi) (C'.toUnion_arrow i hi)) (Equiv.refl _) := by
      rintro e' rfl h; exact h
    exact key _ (by ext t; exact eB.symm_apply_apply t) hc
  -- Definition 7.7 at the chosen level κ
  have hU := hp.2 C' (C.st s0).ι (C.st s0).ι_arrow q (Equiv.refl _) rfl (hR s0) hst
  have hU' : General.IsTiedFreeMixed (lX s0) (q.restrict (lX s0) (hlX _)) q (Equiv.refl _) := hU
  have hT := infra_79s_tied_trans hW (C.st s0).ι (C.st s0).ι_arrow
    (lX s0) (hlX _) p _ q _ (Equiv.refl _) hμκ.le le_rfl (hR s0) hU'
  rw [hιc] at hT
  have key : ∀ e' : p.idx ≃ q.idx, e' = Equiv.refl _ →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q e' →
      General.IsTiedFreeMixed (SystemArrow.comp (C.st a0).ι (lX a0)) p q (Equiv.refl _) := by
    rintro e' rfl h; exact h
  exact key _ (by ext t; rfl) hT

end
end AEC
