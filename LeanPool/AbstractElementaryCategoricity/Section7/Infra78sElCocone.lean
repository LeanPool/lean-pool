/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union pair at a limit stage — working-scheme unions of the chains X_a and Y_a (a below
  the limit) with compatible, jointly covering legs and the union arrow X_∞ → Y_∞
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions ... All these unions have
  size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_limit`; general-scheme counterpart of the single-model
  `infra_78_limit_pair` (LimitStep.lean). Proved (Dec 8): `general_54_directed_union` on the chains
  of the X_a and of the Y_a (identity law from idempotence of the injective self-steps), the union
  arrow by the universal property, as in `infra_78s_st_union`. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The union pair at a limit stage.** -/
theorem infra_78s_el_cocone (hW : IsWorkingPackage W) (_hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {k : (Order.succ ρ).ord.ToType} (hk : Order.IsSuccLimit k)
    (C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k}) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Xo) (W.asSystem hκ Xu))
      (lY : ∀ a, SystemArrow K S (W.asSystem hκ (C.st a).Yo) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ a, W.permitted (X := (C.st a).Xo) (Y := Xu) (lX a)) ∧
      (∀ a, W.permitted (X := (C.st a).Yo) (Y := Yu) (lY a)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fX (lX b) = lX a) ∧
      (∀ a b (h : a ≤ b), SystemArrow.comp (C.arr a b h).fY (lY b) = lY a) ∧
      (∀ a, SystemArrow.comp (C.st a).j (lY a) = SystemArrow.comp (lX a) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ a y, (lX a).mapOcc y = x) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Yu), ∃ a y, (lY a).mapOcc y = x) := by
  classical
  have : Nonempty {a // a < k} := by
    obtain ⟨a, ha⟩ := not_isMin_iff.1 hk.not_isMin
    exact ⟨⟨a, ha⟩⟩
  have hkc : #{a // a < k} ≤ ρ := by
    have h := Cardinal.mk_Iio_lt k (by rw [mk_ord_toType, Ordinal.type_toType])
    rw [mk_ord_toType] at h
    exact Order.lt_succ_iff.1 h
  have hι : #{a // a < k} < κ := hkc.trans_lt ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  -- the self-steps are idempotent injective arrows, hence identities
  have hidX : ∀ a, (C.arr a a le_rfl).fX = SystemArrow.refl _ := fun a => by
    apply SystemArrow.ext; intro v; ext x
    have h := DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (C.compX a a a le_rfl le_rfl)) x
    have h' : ((C.arr a a le_rfl).fX.onVertex v) ((C.arr a a le_rfl).fX.onVertex v x) =
        ((C.arr a a le_rfl).fX.onVertex v) x := h
    exact ((C.arr a a le_rfl).fX.onVertex v).injective h'
  have hidY : ∀ a, (C.arr a a le_rfl).fY = SystemArrow.refl _ := fun a => by
    apply SystemArrow.ext; intro v; ext x
    have h := DFunLike.congr_fun (congrArg (fun e => e.onVertex v) (C.compY a a a le_rfl le_rfl)) x
    have h' : ((C.arr a a le_rfl).fY.onVertex v) ((C.arr a a le_rfl).fY.onVertex v x) =
        ((C.arr a a le_rfl).fY.onVertex v) x := h
    exact ((C.arr a a le_rfl).fY.onVertex v).injective h'
  -- "All these unions have size κ, since ρ^+ < κ."
  have hcov : ∀ (Obj : {a // a < k} → W.Object κ hκ)
      (le : ∀ i k : {a // a < k}, i ≤ k →
        SystemArrow K S (W.asSystem hκ (Obj i)) (W.asSystem hκ (Obj k))) v,
      ∃ A : Set (Σ i, ((W.asSystem hκ (Obj i)).obj v).carrier), #A ≤ κ ∧
        ∀ i (x : ((W.asSystem hκ (Obj i)).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : {a // a < k}) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro Obj le v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    rw [Cardinal.mk_univ, Cardinal.mk_sigma]
    have hc : ∀ i, #((W.asSystem hκ (Obj i)).obj v).carrier = κ := fun i =>
      W.vertex_card hκ (Obj i) v
    simp only [hc, Cardinal.sum_const, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ0 hι.le le_rfl
  obtain ⟨Xu, lX, hlX, hlXc, hcovX, univX⟩ := General.general_54_directed_union W hW hκ _
    (fun a => (C.st a).Xo) (fun a b h => (C.arr a b h).fX) (fun a b h => (C.arr a b h).hfX) hidX
    (fun a b c h1 h2 => C.compX a b c h1 h2) (hcov _ _)
  obtain ⟨Yu, lY, hlY, hlYc, hcovY, -⟩ := General.general_54_directed_union W hW hκ _
    (fun a => (C.st a).Yo) (fun a b h => (C.arr a b h).fY) (fun a b h => (C.arr a b h).hfY) hidY
    (fun a b c h1 h2 => C.compY a b c h1 h2) (hcov _ _)
  obtain ⟨ju, hju, hjuc⟩ := univX hκ Yu (fun a => SystemArrow.comp (C.st a).j (lY a))
    (fun a => W.comp _ _ (C.st a).j_arrow (hlY a))
    (fun a b h => by
      rw [← SystemArrow.comp_assoc, (C.arr a b h).sq, SystemArrow.comp_assoc, hlYc]) le_rfl
  refine ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, fun a => (hjuc a).symm, ?_, ?_⟩
  · rintro ⟨v, x⟩
    obtain ⟨i, y, hy⟩ := hcovX v x
    exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩
  · rintro ⟨v, x⟩
    obtain ⟨i, y, hy⟩ := hcovY v x
    exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩

end
end AEC
