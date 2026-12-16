/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.MixedSolver

/-! A continuous choice of symmetric probabilities within a prescribed
additive error of the largest inverse-pair score. All atoms stay positive. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Walks Gap

variable {G X : Type} [Group G] {T : Finset G}
  (t : Alphabet T) {ε : ℝ} (f : G → ℝ)

/-- The average of a score at an element and at its inverse. -/
def pairScore (s : G) := (f s + f s⁻¹) / 2

/-- The largest paired score attained by a letter of the alphabet. -/
def topScore := T.sup' (show T.Nonempty from ⟨_, t.unit⟩) (pairScore f)

/-- The regularized reciprocal gap from the highest paired score. -/
def weight (ε : ℝ) (s : G) := (ε / T.card + (topScore t f - pairScore f s))⁻¹

/-- The total mass of the regularized reciprocal weights. -/
def weightSum (ε : ℝ) := ∑ s ∈ T, weight t f ε s

theorem weight_pos (ep : 0 < ε) {s : G} (hs : s ∈ T) : 0 < weight t f ε s := by
  have p := card_pos.mpr (show T.Nonempty from ⟨s, hs⟩)
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by positivity)
    (sub_nonneg.mpr (le_sup' (pairScore f) hs)))

theorem weightSum_lower (ep : 0 < ε) : (T.card : ℝ) ≤ weightSum t f ε * ε := by
  obtain ⟨s, hs, h⟩ := exists_mem_eq_sup' (show T.Nonempty from ⟨_, t.unit⟩) (pairScore f)
  have p := single_le_sum (f := weight t f ε) (fun _ hx => (weight_pos t f ep hx).le) hs
  apply le_trans _ (mul_le_mul_of_nonneg_right p ep.le)
  rw [weight, topScore, h, sub_self, add_zero, inv_div, div_mul_cancel₀ _ ep.ne']

theorem weightSum_pos (ep : 0 < ε) : 0 < weightSum t f ε :=
  sum_pos (fun _ h => weight_pos t f ep h) ⟨_, t.unit⟩


/-- The law obtained by normalizing the score-response weights. -/
def respond (ep : 0 < ε) : Choice T where
  law := {
    dom := T
    avg := fun g => (∑ s ∈ T, weight t f ε s * pairScore g s) / weightSum t f ε
    const := by
      intro c
      have e : pairScore (fun _ : G => c) = fun _ => c := by funext; unfold pairScore; ring
      rw [e, ← sum_mul]
      exact mul_div_cancel_left₀ _ (weightSum_pos t f ep).ne'
    add := by
      intro g h
      have e : pairScore (fun s => g s + h s) = fun s => pairScore g s + pairScore h s := by
        funext; unfold pairScore; ring
      simp only [e, mul_add, sum_add_distrib, add_div]
    mul := by
      intro c g
      have e : pairScore (fun s => c * g s) = fun s => c * pairScore g s := by
        funext; unfold pairScore; ring
      simp only [e, mul_left_comm (weight _ _ _ _) c, ← mul_sum, mul_div_assoc]
    mono := by
      intro g h le
      apply div_le_div_of_nonneg_right _ (weightSum_pos t f ep).le
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add (le _ hs) (le _ (t.inv _ hs))) (by norm_num))
        (weight_pos t f ep hs).le
    strict := by
      rintro g nn ⟨s, hs, p⟩
      apply div_pos _ (weightSum_pos t f ep)
      refine sum_pos' (fun y hy => mul_nonneg (weight_pos t f ep hy).le
        (div_nonneg (add_nonneg (nn _ hy) (nn _ (t.inv _ hy))) (by norm_num))) ?_
      exact ⟨s, hs, mul_pos (weight_pos t f ep hs)
        (div_pos (add_pos_of_pos_of_nonneg p (nn _ (t.inv _ hs))) (by norm_num))⟩
  }
  dom := rfl
  sym := by
    intro g
    simp only [pairScore, inv_inv, add_comm (g _ : ℝ) (g _)]

theorem respond_bound (ep : 0 < ε) {s : G} (hs : s ∈ T) :
    pairScore f s ≤ (respond t f ep).law.avg f + ε := by
  have p := weightSum_pos t f ep
  have c := card_pos.mpr (show T.Nonempty from ⟨_, t.unit⟩)
  have b (x) (hx : x ∈ T) :
      weight t f ε x * topScore t f - weight t f ε x * pairScore f x ≤ 1 := by
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (show 0 ≤ ε / T.card by positivity)) (weight_pos t f ep hx).le).trans
    exact (inv_mul_cancel₀ (ne_of_gt (inv_pos.mp (weight_pos t f ep hx)))).le
  have d := sum_le_sum b
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one] at d
  change weightSum t f ε * topScore t f - _ ≤ _ at d
  apply le_trans (le_sup' (pairScore f) hs)
  change topScore t f ≤ (∑ x ∈ T, weight t f ε x * pairScore f x) / weightSum t f ε + ε
  rw [← sub_le_iff_le_add, le_div_iff₀ p]
  linarith only [d, weightSum_lower t f ep]

variable [TopologicalSpace X] {g : X → G → ℝ}
theorem pairScore_cont (c : ∀ s, Continuous fun x => g x s) (s : G) :
    Continuous (fun x => pairScore (g x) s) :=
  ((c _).add (c _)).div_const _

theorem respond_cont (ep : 0 < ε) (c : ∀ s, Continuous fun x => g x s) :
    Law.Family (fun x => (respond t (g x) ep).law) := by
  have m : Continuous (fun x => topScore t (g x)) := by
    have e := Continuous.finset_sup' (show T.Nonempty from ⟨_, t.unit⟩)
      (f := fun s x => pairScore (g x) s) (fun i _ => pairScore_cont c i)
    have h : (T.sup' (show T.Nonempty from ⟨_, t.unit⟩)
      (fun s x => pairScore (g x) s)) = (fun x => topScore t (g x)) := by
        funext; rw [Finset.sup'_apply]; rfl
    rwa [h] at e
  have w (s) (hs : s ∈ T) : Continuous (fun x => weight t (g x) ε s) :=
    (continuous_const.add (m.sub (pairScore_cont c s))).inv₀
      (fun x => (inv_pos.mp (weight_pos t (g x) ep hs)).ne')
  intro k ck
  exact (continuous_finsetSum _ (fun s hs => (w s hs).mul (pairScore_cont ck s))).div
    (continuous_finsetSum _ w) (fun _ => (weightSum_pos t _ ep).ne')

end BGT.Root
