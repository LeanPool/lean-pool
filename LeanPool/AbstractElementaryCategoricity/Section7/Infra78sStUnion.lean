/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section6.LocalCharacter

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the final union of the matrix ("In the final union, the tuple (b, d) has length at most λ <
  ρ^+")
- excerpt: aec.tex 2973-2983 "At limits use the working scheme's unions ... All these unions have
  size κ, since ρ^+ < κ. ... In the final union, the tuple (b, d) has length at most λ < ρ^+. Local
  character makes its type free from some X_j."
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_limit_pair_gen` over
  the whole ρ⁺-chain (`infra_78_matrix_eventually_free`). Proved (Dec 8) with the working-scheme
  unions `general_54_directed_union` (Lemma 5.4) on both chains; `X_∞ → Y_∞` from the union
  property. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The final union of the matrix.** The `ρ⁺`-chains `X_i`, `Y_i` have unions `X_∞ ≤ Y_∞` at
level `κ` (working-scheme unions, `ρ⁺ < κ`), with the squares commuting and `X_∞` covered by the
stages. -/
theorem infra_78s_st_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hρ : ℵ₀ ≤ ρ) (hρκ : Order.succ ρ < κ)
    {X : W.Object μ hμ} {p : TupleOver K S W hμ X} {seq : ApproximationSequence p}
    (M : General.Matrix78 W hμ hκ X p seq ρ) :
    ∃ (Xu Yu : W.Object κ hκ)
      (lX : ∀ i, SystemArrow K S (W.asSystem hκ (M.Xs i)) (W.asSystem hκ Xu))
      (lY : ∀ i, SystemArrow K S (W.asSystem hκ (M.Ys i)) (W.asSystem hκ Yu))
      (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu)),
      (∀ i, W.permitted (X := M.Xs i) (Y := Xu) (lX i)) ∧
      (∀ i, W.permitted (X := M.Ys i) (Y := Yu) (lY i)) ∧
      W.permitted (X := Xu) (Y := Yu) ju ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stX i k h) (lX k) = lX i) ∧
      (∀ i k (h : i ≤ k), SystemArrow.comp (M.stY i k h) (lY k) = lY i) ∧
      (∀ i, SystemArrow.comp (M.j i) (lY i) = SystemArrow.comp (lX i) ju) ∧
      (∀ x : Occurrence K S (W.asSystem hκ Xu), ∃ i y, (lX i).mapOcc y = x) := by
  classical
  have : Nonempty (Order.succ ρ).ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le (hρ.trans (Order.le_succ ρ))).ne'
  have hι : #(Order.succ ρ).ord.ToType < κ := by rw [Cardinal.mk_ord_toType]; exact hρκ
  have hκ0 : ℵ₀ ≤ κ := W.eligible_infinite κ hκ
  -- "All these unions have size κ, since ρ^+ < κ."
  have hcov : ∀ (Obj : (Order.succ ρ).ord.ToType → W.Object κ hκ)
      (le : ∀ i k : (Order.succ ρ).ord.ToType, i ≤ k →
        SystemArrow K S (W.asSystem hκ (Obj i)) (W.asSystem hκ (Obj k))) v,
      ∃ A : Set (Σ i, ((W.asSystem hκ (Obj i)).obj v).carrier), #A ≤ κ ∧
        ∀ i (x : ((W.asSystem hκ (Obj i)).obj v).carrier), ∃ p, p ∈ A ∧
          ∃ (k : (Order.succ ρ).ord.ToType) (hik : i ≤ k) (hpk : p.1 ≤ k),
            (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro Obj le v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    rw [Cardinal.mk_univ, Cardinal.mk_sigma]
    have hc : ∀ i, #((W.asSystem hκ (Obj i)).obj v).carrier = κ := fun i =>
      W.vertex_card hκ (Obj i) v
    simp only [hc, Cardinal.sum_const, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hκ0 hι.le le_rfl
  obtain ⟨Xu, lX, hlX, hlXc, hcovX, univX⟩ := General.general_54_directed_union W hW hκ _ M.Xs M.stX
    M.stX_arrow M.stX_id M.stX_comp (hcov M.Xs M.stX)
  obtain ⟨Yu, lY, hlY, hlYc, -, -⟩ := General.general_54_directed_union W hW hκ _ M.Ys M.stY
    M.stY_arrow M.stY_id M.stY_comp (hcov M.Ys M.stY)
  obtain ⟨ju, hju, hjuc⟩ := univX hκ Yu (fun i => SystemArrow.comp (M.j i) (lY i))
    (fun i => W.comp _ _ (M.j_arrow i) (hlY i))
    (fun i k h => by
      rw [← SystemArrow.comp_assoc, M.j_sq, SystemArrow.comp_assoc, hlYc]) le_rfl
  refine ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, fun i => (hjuc i).symm, ?_⟩
  rintro ⟨v, x⟩
  obtain ⟨i, y, hy⟩ := hcovX v x
  exact ⟨i, ⟨v, y⟩, by rw [SystemArrow.mapOcc_mk, hy]⟩

end
end AEC
