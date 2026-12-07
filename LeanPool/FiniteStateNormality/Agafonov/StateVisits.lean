/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler
public import LeanPool.FiniteStateNormality.Agafonov.Stream

/-!
# State Visits
-/

@[expose] public section

namespace Agafonov.PositiveGambler
open scoped BigOperators
variable {α : Type u} {Q : Type v} [Fintype α]
noncomputable section

/-- Select exactly the symbols read while the gambler is in a given state. -/
def visitSelector (G : PositiveGambler α Q) (t : Q) : Selector α Q := by
  classical
  exact { step := G.step, keep := fun q => decide (q = t), start := G.start }

theorem visitSelector_run (G : PositiveGambler α Q) (t p : Q) (u : List α) :
    (G.visitSelector t).run p u = G.run p u := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    change (G.visitSelector t).run (G.step p a) u = G.run (G.step p a) u
    exact ih _

open Classical in
theorem visitSelector_select_cons (G : PositiveGambler α Q) (t p : Q) (a : α) (u : List α) :
    (G.visitSelector t).select p (a :: u) =
      if p = t then a :: (G.visitSelector t).select (G.step p a) u
      else (G.visitSelector t).select (G.step p a) u := by
  classical
  simp [Selector.select, visitSelector]

/-- A one-state gambler using the fixed weight vector of one state of G. -/
def frozen (G : PositiveGambler α Q) (q : Q) : PositiveGambler α Unit where
  step _ _ := ()
  start := ()
  factor _ a := G.factor q a
  factor_pos _ a := G.factor_pos q a
  fair _ := G.fair q

theorem frozen_capital_cons (G : PositiveGambler α Q) (q : Q) (a : α) (u : List α) :
    (G.frozen q).capital () (a :: u) = G.factor q a * (G.frozen q).capital () u := rfl

/-- Split a finite log-capital total into the contributions from its visited states. -/
theorem log_capital_eq_sum_state_contributions [Fintype Q] (G : PositiveGambler α Q)
    (p : Q) (u : List α) :
    Real.log (G.capital p u) =
      ∑ q, Real.log ((G.frozen q).capital () ((G.visitSelector q).select p u)) := by
  classical
  induction u generalizing p with
  | nil => simp [capital, Selector.select]
  | cons a u ih =>
    rw [capital, Real.log_mul (ne_of_gt (G.factor_pos p a))
      (ne_of_gt (G.capital_pos (G.step p a) u)), ih (G.step p a)]
    have hq (q : Q) :
        Real.log ((G.frozen q).capital () ((G.visitSelector q).select p (a :: u))) =
          (if p = q then Real.log (G.factor p a) else 0) +
            Real.log ((G.frozen q).capital () ((G.visitSelector q).select (G.step p a) u)) := by
      rw [visitSelector_select_cons]
      by_cases hp : p = q
      · subst q
        rw [ite_eq_left rfl, ite_eq_left rfl, frozen_capital_cons,
          Real.log_mul (ne_of_gt (G.factor_pos p a))
            (ne_of_gt ((G.frozen p).capital_pos () _))]
      · rw [ite_eq_right hp, ite_eq_right hp, zero_add]
    calc
      Real.log (G.factor p a) +
          ∑ q, Real.log ((G.frozen q).capital () ((G.visitSelector q).select (G.step p a) u)) =
          ∑ q, ((if p = q then Real.log (G.factor p a) else 0) +
            Real.log ((G.frozen q).capital () ((G.visitSelector q).select (G.step p a) u))) := by
        simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun q _ => (hq q).symm)

end
end Agafonov.PositiveGambler
