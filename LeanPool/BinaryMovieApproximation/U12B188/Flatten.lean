/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.ChronologicalDensity
public import LeanPool.BinaryMovieApproximation.U12B172.GapRoutes

/-! Flatten the chronological microscopic Lebesgue integrals onto the common
state/counting and positive-gap product reference. -/

@[expose] public section

namespace U12B188

open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184
open MeasureTheory Set Filter
open scoped ENNReal Topology Function

noncomputable section

variable {X : Type*} [Fintype X]

/-- The nonnegative extended-real weight of a microscopic race. -/
def raceWeight (C : Rival X) (x e : X) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (nativeRace C x e t)

private theorem measurable_comp_of_rows
    {W Y : Type*} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] (k : W → W → ℝ → ℝ≥0∞)
    (rows : ∀ x e, Measurable (k x e)) {l r : Y → W} {t : Y → ℝ}
    (ml : Measurable l) (mr : Measurable r) (mt : Measurable t) :
    Measurable (fun y => k (l y) (r y) (t y)) := by
  have onProduct : Measurable (fun z : W × (W × ℝ) => k z.1 z.2.1 z.2.2) := by
    apply measurable_from_prod_countable_right
    intro x
    apply measurable_from_prod_countable_right
    exact rows x
  exact onProduct.comp (ml.prodMk (mr.prodMk mt))

/-- The product of the race weights along the successive observed states. -/
def interior (C : Rival X) {n : ℕ} (z : Trace X n) : ℝ≥0∞ :=
  ∏ i : Fin n, raceWeight C (z i.castSucc).1 (z i.succ).1 (z i.castSucc).2

/-- The terminal race weight from the last observed state to the exit label. -/
def terminal (C : Rival X) {n : ℕ} (z : Trace X n) (e : X) : ℝ≥0∞ :=
  raceWeight C (z (Fin.last n)).1 e (z (Fin.last n)).2

theorem interior_cons (C : Rival X) {n : ℕ} (x : X) (t : ℝ) (z : Trace X n) :
    interior C (Fin.cons (x, t) z) = raceWeight C x (z 0).1 t * interior C z := by
  unfold interior
  rw [Fin.prod_univ_succ]
  simp [Fin.castSucc_succ]

theorem terminal_cons (C : Rival X) {n : ℕ} (x : X) (t : ℝ) (z : Trace X n) (e : X) :
    terminal C (Fin.cons (x, t) z) e = terminal C z e := by
  have h : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
  unfold terminal
  rw [h]
  rfl

section Measurability

variable [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem raceWeight_meas (C : Rival X) (x e : X) : Measurable (raceWeight C x e) := by
  classical
  exact (micro_race_cont C x e).measurable.ennreal_ofReal

theorem raceWeight_coord (C : Rival X) {Y : Type*} [MeasurableSpace Y]
    {l r : Y → X} {t : Y → ℝ} (ml : Measurable l) (mr : Measurable r) (mt : Measurable t) :
    Measurable (fun y => raceWeight C (l y) (r y) (t y)) := by
  classical
  exact measurable_comp_of_rows (raceWeight C) (raceWeight_meas C) ml mr mt

theorem interior_meas (C : Rival X) (n : ℕ) : Measurable (interior C (n := n)) := by
  apply Finset.measurable_prod
  intro i _
  exact raceWeight_coord C (measurable_pi_apply i.castSucc).fst (measurable_pi_apply i.succ).fst
    (measurable_pi_apply i.castSucc).snd

theorem terminal_meas (C : Rival X) (n : ℕ) (e : X) :
    Measurable (fun z : Trace X n => terminal C z e) :=
  raceWeight_coord C (measurable_pi_apply (Fin.last n)).fst measurable_const
    (measurable_pi_apply (Fin.last n)).snd

omit [Fintype X] [MeasurableSingletonClass X] in
theorem consTerminal_joint_meas (x : X) (n : ℕ) :
    Measurable (fun p : ℝ × TerminalPrefix X n => consTerminal x p.1 p.2) := by
  unfold consTerminal
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_snd.snd
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const.prodMk measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd.fst

omit [Fintype X] [MeasurableSingletonClass X] in
theorem consTerminal_meas (x : X) (t : ℝ) (n : ℕ) : Measurable (consTerminal (n := n) x t) :=
  (consTerminal_joint_meas x n).comp (measurable_const.prodMk measurable_id)

theorem prior_empty (X : Type*) [MeasurableSpace X] :
    priorRef (W := X) 0 = Measure.dirac Fin.elim0 :=
  Measure.pi_of_empty _ Fin.elim0

end Measurability

variable [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The flattened payoff density for traces starting at the given state. -/
def flatPay (C : Rival X) {n : ℕ} (x : X) (F : TerminalPrefix X (n + 1) → ℝ≥0∞)
    (z : Trace X n) : ℝ≥0∞ :=
  if (z 0).1 = x then interior C z * ∑ e, terminal C z e * F (z, e) else 0

theorem flatPay_meas (C : Rival X) {n : ℕ} (x : X)
    {F : TerminalPrefix X (n + 1) → ℝ≥0∞} (mF : Measurable F) :
    Measurable (flatPay C x F) := by
  unfold flatPay
  have initial : Measurable (fun z : Trace X n => (z 0).1) :=
    (measurable_pi_apply (0 : Fin (n + 1))).fst
  apply Measurable.ite (measurableSet_eq_fun initial measurable_const)
  · exact (interior_meas C n).mul
      (Finset.measurable_sum _ fun e _ =>
        (terminal_meas C n e).mul (mF.comp measurable_prodMk_right))
  · exact measurable_const

theorem split_first_label (C : Rival X) (n : ℕ) (x : X)
    {F : TerminalPrefix X (n + 1) → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z, flatPay C x F z ∂ref n) =
      ∫⁻ t in Ioi 0, ∫⁻ z, flatPay C x F (Fin.cons (x, t) z) ∂priorRef n := by
  rw [show ref n = priorRef (n + 1) from rfl, split_prior (flatPay_meas C x mF),
    lintegral_count, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rfl
  · intro e _ ne
    simp [addHead, flatPay, ne]
  · simp

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem flat_cons_sum (C : Rival X) {n : ℕ} (x : X) (t : ℝ)
    (F : TerminalPrefix X (n + 2) → ℝ≥0∞) (z : Trace X n) :
    flatPay C x F (Fin.cons (x, t) z) =
      ∑ j, raceWeight C x j t * flatPay C j (F ∘ consTerminal x t) z := by
  rw [Finset.sum_eq_single (z 0).1]
  · simp [flatPay, interior_cons, terminal_cons, consTerminal, mul_assoc]
  · intro j _ ne
    simp [flatPay, ne.symm]
  · simp

theorem ratePay_flat (C : Rival X) (n : ℕ) (x : X)
    {F : TerminalPrefix X (n + 1) → ℝ≥0∞} (mF : Measurable F) :
    ratePay C (n + 1) x F = ∫⁻ z, flatPay C x F z ∂ref n := by
  induction n generalizing x with
  | zero =>
    rw [split_first_label C 0 x mF, ratePay]
    rw [prior_empty]
    have point (t : ℝ) :
        (∫⁻ z, flatPay C x F (Fin.cons (x, t) z) ∂Measure.dirac Fin.elim0) =
          ∑ e, raceWeight C x e t * F (Fin.cons (x, t) Fin.elim0, e) := by
      rw [lintegral_dirac']
      · simp [flatPay, interior, terminal]
      · exact (flatPay_meas C x mF).comp
          (cons_measurable.comp (measurable_const.prodMk measurable_id))
    simp_rw [point, ratePay, consTerminal]
    have m (e : X) :
        Measurable (fun t => raceWeight C x e t * F (Fin.cons (x, t) Fin.elim0, e)) := by
      have h : Measurable (fun t : ℝ => consTerminal x t (Fin.elim0, e)) :=
        (consTerminal_joint_meas x 0).comp (measurable_id.prodMk measurable_const)
      exact (raceWeight_meas C x e).mul (mF.comp h)
    rw [lintegral_finsetSum (Finset.univ : Finset X) (fun e _ => m e)]
    rfl
  | succ n ih =>
    rw [split_first_label C (n + 1) x mF, ratePay]
    simp_rw [flat_cons_sum C x _ F]
    have m (t : ℝ) (e : X) : Measurable (flatPay C e (F ∘ consTerminal (n := n + 1) x t)) :=
      flatPay_meas C e (mF.comp (consTerminal_meas x t (n + 1)))
    have eq (t : ℝ) :
        (∫⁻ z, ∑ j, raceWeight C x j t * flatPay C j (F ∘ consTerminal x t) z
            ∂priorRef (W := X) (n + 1)) =
          ∑ j, raceWeight C x j t * ratePay C (n + 1) j (F ∘ consTerminal x t) := by
      let g (e : X) (z : Trace X n) := raceWeight C x e t * flatPay C e (F ∘ consTerminal x t) z
      have mg (e : X) : Measurable (g e) := measurable_const.mul (m t e)
      change (∫⁻ z, ∑ e, g e z ∂ref n) = _
      rw [lintegral_finsetSum (Finset.univ : Finset X) (fun e _ => mg e)]
      apply Finset.sum_congr rfl
      intro e _
      unfold g
      rw [lintegral_const_mul _ (m t e), ih e (mF.comp (consTerminal_meas x t (n + 1)))]
    simp_rw [eq]
    have each (e : X) :
        Measurable (fun t => raceWeight C x e t * ratePay C (n + 1) e (F ∘ consTerminal x t)) := by
      have h :
          Measurable (fun p : ℝ × Trace X n => flatPay C e (F ∘ consTerminal x p.1) p.2) := by
        unfold flatPay
        apply Measurable.ite
        · have j0 : Measurable (fun z : Trace X n => (z 0).1) :=
            (measurable_pi_apply (0 : Fin (n + 1))).fst
          exact measurableSet_eq_fun (j0.comp measurable_snd) measurable_const
        · apply ((interior_meas C n).comp measurable_snd).mul
          apply Finset.measurable_sum
          intro j _
          exact ((terminal_meas C n j).comp measurable_snd).mul
            (mF.comp ((consTerminal_joint_meas x (n + 1)).comp
              (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
        · exact measurable_const
      have h' : Measurable (fun t => ratePay C (n + 1) e (F ∘ consTerminal x t)) := by
        have w : (fun t => ratePay C (n + 1) e (F ∘ consTerminal x t)) =
            (fun t => ∫⁻ z, flatPay C e (F ∘ consTerminal x t) z ∂ref n) :=
          funext (fun t => ih e (mF.comp (consTerminal_meas x t (n + 1))))
        rw [w]
        exact h.lintegral_prod_right'
      exact (raceWeight_meas C x e).mul h'
    rw [lintegral_finsetSum (Finset.univ : Finset X) (fun e _ => each e)]
    rfl

end
end U12B188
