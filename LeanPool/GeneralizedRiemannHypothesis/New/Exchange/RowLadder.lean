/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.OneSquare
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.CostOfSquares
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.GridMove

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: general results applied to the objects of this proof.

Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: The one-square lemma applied to a grid square, constant costing one square. -/

@[expose] public section

namespace GRH

variable {P} {D : Data P} {a b}

/-- For a, b < m, lift-then-descent and descent-then-lift from node (a, b+1) to (a+1, b) of grid
z, as functions of the point data under any functional, satisfy `SquareLaw` with constant
κ/c(ϑ): κ is free of ϑ, and c ≠ 0 costs one square (`Data.CostsSquares`). -/
lemma Data.exists_squareLaw_grid z (h : a < D.m) (m : b < D.m) : ∃ κ σ, ∃ c : _ → ℂˣ, D.CostsSquares
  1 (c ·) ∧ ∀ ϑ (l : _ × (GridForm z (a + 1) b →ₗ[ℂ] ℂ)), SquareLaw (edgeChar ϑ (verticalEdge z a
  b) * edgeChar ϑ (rowEdge z a b))⁻¹ σ (κ / c ϑ) (fun x ↦ l.2 (descentMove x.toCols₂
  (liftMove x.toCols₁ l.1))) fun y ↦ l.2 (liftMove y.toRows₂ (descentMove y.toRows₁ l.1)) := by
  obtain ⟨x, T⟩ := exists_isTameFor_costsSquares_one ⟨_, D.w _ + D.w _, _, D.t, by
    simpa [← zpow_add] using! (D.mu₀_hasWeight a.succ).mul
      (D.mu₀_hasWeight b.succ), by simp_all, by grind, by simp; grind, by simp; grind
    [w_le_two_mul_b]⟩ (D.omega_zpow_ne_one _) D.b₁ ⟨ite z a b + 1, by grind⟩
  have := one_square (D.gridSpace 0 z a b) (gridSpace ..) (gridSpace ..) (gridSpace ..)
    (isEdgeFamily_grid id false rfl) (isEdgeFamily_grid id _ rfl) (isEdgeFamily_grid _ _ rfl)
    (isEdgeFamily_grid _ _ rfl) (Fintype.equivOfCardEq ?_) ?_ D.t ?_ ?_ (by
      simp only [Fintype.card_sum, Nat.cast_add, Pi.add_apply, negCount_sumElim]
      grw [card_gridIndex_le, card_gridIndex_le,
        (D.nat_le_of_hasLogBound : D.n _ ≤ D.h₂)] <;> grind) x ?_
  on_goal 1 =>
    choose C κ c n hc H using this
    use κ, ?_, (.mk0 _ <| n ·), T hc, fun ϑ l ↦ ?_
    swap
    convert! ← H ..
    rw [(?_ : _ * _ = _ * _)]
    on_goal 1 =>
      ext
      apply finprod_mul_distrib <;> toFinite_tac
  all_goals
    clear * -
    cases z <;> intros <;> (try apply_fun Additive.ofMul) <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte, ofMul_mul, ofMul_zpow, ofMul_pow,
        Bool.decide_iff_dist, decide_false, ne_eq, not_true_eq_false, BEq.rfl, liftTamePart,
        Nat.cast_add, Nat.cast_one, TameChar.pow, cond_eq_ite, Nat.left_eq_add, one_ne_zero,
        not_false_eq_true, decide_true, beq_true, show (1 : D.Twist).ψ = 1 by rfl,
        mul_one, beq_false, Bool.not_true, Fintype.card_sum, card_gridIndex, Bool.toNat_false,
        add_zero, tsub_zero, EmbeddingLike.apply_eq_iff_eq, Bool.toNat_true, negCount_sumElim,
        card_neg_gridSigns, gridChar, liftChar, id_eq, twist_one_spec, Bool.not_false,
        rankTwist, mul_inv_rev, inv_inv] <;> first | match_scalars <;> grind | grind

/-- A descent moves past a lifts. For a ≤ b < m there are κ and c(ϑ) ≠ 0 costing a squares such
that, if each edge of w avoids grid z or is (i, b) → (i+1, b) with i ≥ a, every tidy Λ of
order n has a tidy Φ of order n + 2a with Λ(path to (a, b)) = (κ/c(ϑ))·Φ(path to (a, b+1),
then descent), under linear functionals reading only w. -/
lemma Data.descent_past_gridPathMap {P} {D : Data P} {a b} (h : b < D.m) z (h' : a ≤ b) : ∃ κ, ∃ c :
    _ → ℂˣ, D.CostsSquares a (c ·) ∧ ∀ ϑ n w Λ,
  (∀ e ∈ w, z ∉ [e.1.1, e.2.1] ∨ ∃ i ≥ a, e = rowEdge z i b) → IsTidy n (w ∪ D.gridPath z a b) Λ →
  ∃ Φ, IsTidy (n + 2 * a) (insert (verticalEdge z a b) (D.gridPath z a (b + 1)) ∪ w) Φ ∧ ∀ F
  (l : EdgeTuple ϑ → _ →ₗ[ℂ] ℂ), DependsOn l w → Λ (fun S ↦ l S (gridPathMap S z a b F)) =
  κ / c ϑ * Φ fun S ↦ l S (descentMove (S (verticalEdge z a b)) (gridPathMap S z a _ F)) := by
  induction a with
  | zero =>
    use 1, 1, .one, fun _ _ w Λ _ C ↦ ⟨Λ, by
        convert! C using 1; simp [gridPath, legEdges]; grind, by simp [gridPathMap,
        legDescents.eq_1 _ z b, h]⟩
  | succ a i =>
    choose κ' c' g' H' using i (by lia)
    choose κ σ c g Q using exists_squareLaw_grid z (h.trans' h') h
    use κ' * κ, c' * c, g'.mul g .refl, fun ϑ n w Λ _ C ↦ ?_
    simp only [gridPath, Finset.range_add_one, Finset.image_insert, Finset.insert_union,
      Finset.union_insert, Finset.union_assoc, Pi.mul_apply, Units.val_mul] at C ⊢
    obtain ⟨Φ, C, M⟩ := H' ϑ _ _ Λ (by grind) (w.insert_union .. ▸ C)
    simp [↓Finset.insert_union, gridPath] at C
    refine (C.exists_square_move _ (.refl _) (.sumEmpty ..) (.sumEmpty _ Empty) 1 (Q ϑ) (by
      simp [IsAdmissibleFamily, Units.ext_iff, ← Matrix.ext_iff]; grind)
      (by simp [-Prod.forall]; grind [legEdges])).imp
      fun Φ' ↦ .imp_right fun M' F l hl ↦ (M F (l · ∘ₗ _) (by grind [DependsOn])).trans ?_
    simpa [Fintype.card_congr Matrix.of.symm, ← mul_assoc, div_mul_div_comm] using! congr(κ' / _ *
      $(M' (fun S _ ↦ (gridPathMap S z a _ F, l S)) (by clear * - hl; grind [DependsOn,
      gridPathMap_congr, gridPath])))

end GRH
