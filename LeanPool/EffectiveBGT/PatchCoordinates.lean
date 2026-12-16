/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ChartCount
public import LeanPool.EffectiveBGT.Tails
public import LeanPool.EffectiveBGT.Expansion
public import LeanPool.EffectiveBGT.Halving

/-! From the constant-power project, Coordinates.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Chart.Tower
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ} {δ : ℝ}
  {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

open Classical in
theorem bottom (T : Tower δ C g m S) (x : G) : S r x ↔ x = L.e := by
  cases T with
  | stop => rfl
  | @step _ _ _ U _ n _ _ _ _ => simp [Direction.pull]

open Classical in
/-- Each layer has a locally additive integer coordinate with the next layer
as kernel. Descend to the chart where this generator was removed. -/
theorem coordinate (T : Tower δ C g m S) (i : Fin r) :
    ∃ χ : G → ℤ, S i (g i) ∧ χ (g i) = 1 ∧
      (∀ x, growth r * C.d x ≤ 1 / 1000000 →
        (S (i.val + 1) x ↔ S i x ∧ χ x = 0) ∧
        (S i x → |(χ x : ℝ)| * m i ≤ 3 * (growth r * C.d x))) ∧
      ∀ x y z, S i x → S i y → growth r * C.d x ≤ 1 / 1000000 →
        growth r * C.d y ≤ 1 / 1000000 → growth r * C.d z ≤ 1 / 1000000 →
        L.total x y = z → S i z ∧ χ z = χ x + χ y := by
  induction T with
  | stop => exact Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    have sm {x} (hx : growth (r + 1) * C.d x ≤ 1 / 1000000) : C.d x ≤ 1 / 10000 :=
      ((le_mul_of_one_le_left (C.nn x) (growth_one _)).trans hx).trans (by norm_num)
    have down {x} (hx : growth (r + 1) * C.d x ≤ 1 / 1000000) :=
      U.small_pi (r := r) (x := x) (hx.trans (by norm_num))
    induction i using Fin.lastCases with
    | cast i =>
      obtain ⟨f, mg, fg, data, add⟩ := ih i
      refine ⟨fun x => f (U.pi x),?_,?_,?_,?_⟩
      · simpa [Direction.pull, U.pi_rep, i.isLt.le]
      · simpa [U.pi_rep]
      · intro x hx
        have a := data _ ((down hx).trans hx)
        simp only [Fin.val_castSucc, Direction.pull, ite_eq_left (show i.val + 1 ≤ r from i.isLt),
          ite_eq_left i.isLt.le, snoc, Fin.snoc_castSucc]
        exact ⟨a.1, fun v => (a.2 v).trans (by linarith only [down hx])⟩
      intro x y z sx sy hx hy hz e
      simp only [Fin.val_castSucc, Direction.pull, ite_eq_left i.isLt.le] at sx sy ⊢
      subst z
      exact add _ _ _ sx sy ((down hx).trans hx) ((down hy).trans hy)
        ((down hz).trans hz) (U.pi_mul (sm hx) (sm hy) (sm hz))
    | last =>
      have data (x : G) (hx : C.d x ≤ 1 / 10000) (s : U.pi x = U.quotient.e) :
          C.bill U.u (U.offset x) ≤ 3 * C.d x ∧ L.zpower U.u (U.offset x) = x := by
        have e := (U.rep_related hx).choose_spec
        have eq : U.rep (U.pi x) = L.e := by rw [s]; exact U.rep_e
        rw [Direction.offset, dite_eq_left hx]
        generalize (U.rep_related hx).choose = j at e ⊢
        rw [eq, L.total_eq (L.left _)] at e
        have le := C.power_ge (e.1.trans (by norm_num))
        rw [e.2] at le
        exact ⟨by linarith [C.nn x], e.2⟩
      refine ⟨U.offset,?_,?_,?_,?_⟩
      · simp [Direction.pull, prev.bottom, U.pi_unit]
      · rw [U.lift_last]
        have e := data _ U.small U.pi_unit
        exact U.unique_power (e.1.trans (by linarith [U.small]))
          (by rw [bill_one]; linarith [U.small]) (by rw [e.2, zpower_one])
      · intro x hx
        simp only [Fin.val_last, Direction.pull, ite_eq_left le_rfl, ite_eq_right
            (Nat.not_succ_le_self r),
          prev.bottom, snoc, Fin.snoc_last]
        constructor
        · constructor
          · rintro rfl
            have d := data L.e (by rw [C.unit]; norm_num) rfl
            exact ⟨rfl, U.unique_power (d.1.trans (by rw [C.unit]; norm_num))
              (by rw [bill_zero]; norm_num) d.2⟩
          rintro ⟨s, e⟩
          exact (data _ (sm hx) s).2.symm.trans (by rw [e, zpower_zero])
        exact fun s => (data _ (sm hx) s).1.trans
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (C.nn _) (growth_one _)) (by norm_num))
      intro x y z sx sy hx hy hz e
      simp only [Fin.val_last, Direction.pull, ite_eq_left le_rfl, prev.bottom] at sx sy ⊢
      subst z
      have sz : U.pi (L.total x y) = U.quotient.e := by
        rw [← U.pi_mul (sm hx) (sm hy) (sm hz), sx, sy, U.quotient.total_eq (U.quotient.left _)]
      obtain ⟨a, ex⟩ := data _ (sm hx) sx
      obtain ⟨b, ey⟩ := data _ (sm hy) sy
      obtain ⟨d, ez⟩ := data _ (sm hz) sz
      have w : C.bill U.u (U.offset x) + C.bill U.u (U.offset y) ≤ 1 / 10 := by
        linarith [sm hx, sm hy]
      exact ⟨sz, U.unique_power (d.trans (by linarith [sm hz])) ((C.bill_add ..).trans w)
        (by rw [ez, ← C.power_add (w.trans (by norm_num)), ex, ey])⟩

end BGT.Local.Chart.Tower
