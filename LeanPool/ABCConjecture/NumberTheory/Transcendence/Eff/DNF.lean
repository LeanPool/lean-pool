/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.DNFCore
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.QE
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Nonuniform
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.QuantifierBasic

/-! # Ordinary quantifier elimination from effective quantifier elimination -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
namespace DNF


theorem eliminate {V : Type} (f : DNF (V ⊕ Unit)) :
    ∃ g : DNF V, ∀ x, g.eval x ↔ ∃ y, f.eval (Sum.elim x (fun _ => y)) := by
  -- Apply with the trivial representation (no data about variables needed).
  let : ERep V := ⟨fun _ => idleE⟩
  have truth : Eff (∃ _ : V, True) := by
    by_cases h : ∃ _ : V, True
    · eff_true; exact h
    · eff_false; exact h
  have : Can (enumerate V) := by
    eff_use fun _ _ => True
    eff_split
    · eff_split
      · eff
      · eff_intro _ _ _
        eff_change idleE
        eff
    · simp
  have hf : Eff f := Can.of_enumerate (by eff) f
  obtain ⟨g, h,-⟩ := can_eFind_iff.mp ((((EffQE.elim).spec V).spec inferInstance).input hf)
  exact ⟨g, h⟩


variable {V : Type}

open Geo Geo.SA MvPolynomial

variable {k : Set ℝ} {T : Type*} [SACoord T]

/-- Write a first-order formula as a DNF, using variables for parameters
and coordinates. -/
theorem of_raw {p : T → Prop} (hp : Raw k p)
    (x : T → V → ℝ)
    (coord : ∀ a, SACoord.isCoord a → ∃ i, ∀ t, x t i = a t)
    (param : ∀ r ∈ k, ∃ i, ∀ t, x t i = r) :
    ∃ f : DNF V, ∀ t, f.eval (x t) ↔ p t := by
  induction hp generalizing V with
  | atom hr ha hb hc =>
    obtain ⟨i, hi⟩ := coord _ ha
    obtain ⟨j, hj⟩ := coord _ hb
    obtain ⟨l, hl⟩ := coord _ hc
    cases hr with
    | eq => exact ⟨litEq (X i) (X j), by simp [hi, hj]⟩
    | lt => exact ⟨lit (X j - X i) true, by simp [hi, hj]⟩
    | add => exact ⟨litEq (X i + X j) (X l), by simp [hi, hj, hl]⟩
    | mul => exact ⟨litEq (X i * X j) (X l), by simp [hi, hj, hl]⟩
    | zero => exact ⟨litEq (X i) 0, by simp [hi]⟩
    | one => exact ⟨litEq (X i) 1, by simp [hi]⟩
    | param r h =>
      obtain ⟨m, hm⟩ := param r h
      exact ⟨litEq (X i) (X m), by simp [hi, hm]⟩
  | and _ _ ih jh =>
    obtain ⟨f, hf⟩ := ih x coord param
    obtain ⟨g, hg⟩ := jh x coord param
    exact ⟨f.conj g, by simp [hf, hg]⟩
  | not _ ih =>
    obtain ⟨f, hf⟩ := ih x coord param
    exact ⟨f.neg, by simp [hf]⟩
  | ex _ ih =>
    obtain ⟨f, hf⟩ := ih (fun z => Sum.elim (x z.1) (fun _ : Unit => z.2))
      (by
        rintro _ (⟨a, h, rfl⟩|⟨a, h, rfl⟩)
        · obtain ⟨i, hi⟩ := coord a h
          exact ⟨Sum.inl i, fun z => hi z.1⟩
        · change a = id at h
          exact ⟨Sum.inr (), by simp [h]⟩)
      (by
        intro r h
        obtain ⟨i, hi⟩ := param r h
        exact ⟨Sum.inl i, fun z => hi z.1⟩)
    obtain ⟨g, hg⟩ := eliminate f
    exact ⟨g, fun t => (hg _).trans (exists_congr fun y => hf (t, y))⟩

theorem to_qf {ι R : Type*} [CommRing R] (d : DNF V)
    (e : R →+* ℝ) (p : V → MvPolynomial ι R) :
    QF e (fun x => d.eval (eval₂Hom e x ∘ p)) := by
  have pos (f : MvPolynomial V ℤ) :
      QF e (fun x => 0 < f.eval₂ (Int.castRingHom ℝ) (eval₂Hom e x ∘ p)) := by
    refine (QF.pos (eval₂ (Int.castRingHom _) p f)).congr (fun x => ?_)
    rw [← show ∀ g, eval₂Hom e x g = eval₂ e x g from fun _ => rfl, eval₂_comp_left]
    rw [Subsingleton.elim ((eval₂Hom e x).comp _) (Int.castRingHom ℝ)]
  have literal (i : Literal V) : QF e (fun x => Test i (eval₂Hom e x ∘ p)) := by
    rcases i with ⟨f, _|_⟩
    · exact (pos f).not.congr (by simp [Test])
    · exact (pos f).congr (by simp [Test])
  have bot : QF e (fun _ : ι → ℝ => False) := (QF.pos 0).congr (by simp)
  have clause (c : Clause V) : QF e (fun x => Sat c (eval₂Hom e x ∘ p)) := by
    induction c with
    | nil => exact bot.not.congr (by simp [Sat])
    | cons i c ih => exact ((literal i).and ih).congr (by simp [Sat, -Prod.forall])
  induction d with
  | nil => exact bot.congr (by simp [eval])
  | cons c d ih =>
    exact ((clause c).not.and ih.not).not.congr (by
      intro x
      rw [not_and_or]
      simp [eval_iff])

theorem raw_qf {ι : Type} {p : (ι → ℝ) → Prop} (hp : Raw k p) :
    QF (Subring.closure k).subtype p := by
  let R := Subring.closure k
  let f : ι ⊕ R → MvPolynomial ι R := Sum.elim X C
  obtain ⟨d, hd⟩ := of_raw hp (fun x => eval₂Hom R.subtype x ∘ f)
    (by
      rintro _ ⟨i, g, h, rfl⟩
      change g = id at h
      exact ⟨Sum.inl i, by simp [h, f]⟩)
    (by
      intro r hr
      exact ⟨Sum.inr ⟨r, Subring.subset_closure hr⟩, by simp [f]⟩)
  exact (d.to_qf R.subtype f).congr hd

instance assemblyStepQE : Geo.SA.QE := ⟨fun hp => raw_qf hp⟩

end DNF
end OAI.NumberTheory.Transcendence.Effective
