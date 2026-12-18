/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Problem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Descent in the kernel dimension

At one node there is a single list of children, independent of the prime,
residue, test and local lift. A child may be chosen after seeing all four.
The size of the list is fixed before choosing the next inverse tolerance.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift
open Minimax (Exceptions fraction)

universe u
namespace Problem
variable {D D' : Problem.{u}} {N p : ℕ} {b : Fin p} {Q : Finset ℕ}
  {F : ℕ → D.X → ℂ} {h : ℕ → D.X} {η ε δ gap loss : ℝ}
  {M : ℕ} {A : Problem.{u} → Prop}

/-- A comparison of one local mean with another. Every global upper
bound for the input is also an upper bound for the child test. -/
def Transfer (D D' : Problem.{u}) (N : ℕ) {p : ℕ} (b : Fin p)
    (F : ℕ → D.X → ℂ) (h : ℕ → D.X) (η : ℝ) : Prop :=
  ∃ F', D'.allowed F' ∧ ∃ h' ∈ D'.localLifts p b,
    along N b F h ≤ along N b F' h' + η ∧
    ∀ a : ℝ, (∀ g ∈ D.globalLifts, overall N F g ≤ a) →
      ∀ g' ∈ D'.globalLifts, overall N F' g' ≤ a

lemma Transfer.le (htr : D.Transfer D' N b F h η) (hc : D'.Good N b ε)
    {a : ℝ} (ha : ∀ g ∈ D.globalLifts, overall N F g ≤ a) :
    along N b F h ≤ a + (ε + η) := by
  obtain ⟨F', hF', h', hh', hl, hg⟩ := htr
  exact hl.trans ((add_le_add (hc F' hF' h' hh' a (hg a ha)) le_rfl).trans_eq (add_assoc ..))

/-- A single descent. The first exceptional set pays for recurrence at
this node. The list is quantified before any local data. -/
def Step (D : Problem.{u}) (Q : Finset ℕ) (N : ℕ) (gap loss : ℝ)
    (M : ℕ) (A : Problem.{u} → Prop) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ loss ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p : Q, ∀ b, b ∉ E p → ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b,
        ∃ D' ∈ S, D.Transfer D' N b F h gap

lemma fraction_add (E E' : Exceptions Q) :
    fraction Q.card (fun p => E p ∪ E' p) ≤ fraction Q.card E + fraction Q.card E' := by
  unfold fraction
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg _)

lemma Step.holds (hstep : D.Step Q N gap loss M A)
    (ih : ∀ D', A D' → D'.Holds Q N ε δ) (hδ : 0 ≤ δ) :
    D.Holds Q N (ε + gap) (loss + M * δ) := by
  classical
  obtain ⟨E, hE, S, hS, hA, htr⟩ := hstep
  choose Es hEs hgood using fun i : S => ih i.val (hA i.val i.property)
  refine ⟨fun p => E p ∪ Minimax.union Es p, ?_, ?_⟩
  · refine (fraction_add ..).trans (add_le_add hE ((Minimax.fraction_union _ _).trans ?_))
    calc
      _ ≤ ∑ _ : S, δ := sum_le_sum fun i _ => hEs i
      _ = S.card * δ := by simp [nsmul_eq_mul]
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hδ
  · intro p b hb F hF h hh a ha
    obtain ⟨D', hD', hc⟩ := htr p b (fun he => hb (mem_union_left _ he)) F hF h hh
    refine hc.le (hgood ⟨D', hD'⟩ p b ?_) ha
    exact fun he => hb (mem_union_right _ (mem_biUnion.mpr ⟨⟨D', hD'⟩, mem_univ _, he⟩))

lemma Step.quota {t t' : ℕ} (ht : 0 < t)
    (hstep : D.Step Q N (1 / (2 * (t : ℝ))) (1 / (2 * (t : ℝ))) M A)
    (hnext : 2 * t * (M + 1) ≤ t')
    (ih : ∀ D', A D' → D'.Holds Q N (1 / (t' : ℝ)) (1 / (t' : ℝ))) :
    D.Holds Q N (1 / (t : ℝ)) (1 / (t : ℝ)) := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht' : 2 * (t : ℝ) * (M + 1) ≤ t' := by exact_mod_cast hnext
  have ht'₀ : 0 < (t' : ℝ) := lt_of_lt_of_le (by positivity) ht'
  have haux : 1 / (2 * (t : ℝ)) + 1 / (2 * (t : ℝ)) = 1 / (t : ℝ) := by field_simp; ring
  have ha : ((M : ℝ) + 1) * (1 / (t' : ℝ)) ≤ 1 / (2 * (t : ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ht'₀ (by positivity), one_mul, mul_comm]
    exact ht'
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← haux]
    refine add_le_add (le_trans ?_ ha) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg M) : (1 : ℝ) ≤ M + 1)
      (by positivity : 0 ≤ 1 / (t' : ℝ))
  · rw [← haux]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / (t' : ℝ))).trans ha)

end Problem

/-- The admissible class at remaining dimension `k` and complexity
scale `t` may include all smaller dimensions. `Ready` contains the
analytic and size hypotheses. Their use is confined to the finitely
many scales actually reached by descent. -/
structure Scheme (Q : Finset ℕ) (N : ℕ) where
  /-- Class of problems at a given induction level and precision. -/
  cls : ℕ → ℕ → Problem.{u} → Prop
  /-- Admissibility condition for a precision parameter. -/
  ready : ℕ → Prop
  /-- Upper bound on the number of problems created in one reduction. -/
  count : ℕ → ℕ
  /-- Precision required of the problems one level lower. -/
  enlarge : ℕ → ℕ
  budget : ∀ t, 0 < t → ready t → 2 * t * (count t + 1) ≤ enlarge t
  terminal : ∀ t, 0 < t → ready t → ∀ D, cls 0 t D →
    D.Holds Q N (1 / (t : ℝ)) (1 / (t : ℝ))
  reduce : ∀ k t, 0 < t → ready t → ∀ D, cls (k + 1) t D →
    D.Holds Q N (1 / (t : ℝ)) (1 / (t : ℝ)) ∨
    D.Step Q N (1 / (2 * (t : ℝ))) (1 / (2 * (t : ℝ))) (count t) (cls k (enlarge t))

theorem Scheme.induct {Q : Finset ℕ} {N : ℕ} (s : Scheme Q N) {k t : ℕ}
    (ht : 0 < t) (hr : ∀ j ≤ k, s.ready (s.enlarge^[j] t))
    {D : Problem} (hD : s.cls k t D) :
    D.Holds Q N (1 / (t : ℝ)) (1 / (t : ℝ)) := by
  induction k generalizing t D with
  | zero => exact s.terminal t ht (hr 0 le_rfl) D hD
  | succ k ih =>
    have h : s.ready t := hr 0 (Nat.zero_le _)
    rcases s.reduce k t ht h D hD with done | step
    · exact done
    have he := s.budget t ht h
    refine step.quota ht he (fun D' hD' => ih (lt_of_lt_of_le (by positivity) he) ?_ hD')
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact hr (j + 1) (Nat.succ_le_succ hj)

end Chowla.LocalLift
