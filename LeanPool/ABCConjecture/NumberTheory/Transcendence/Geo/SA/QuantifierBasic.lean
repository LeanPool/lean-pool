/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Shared.MvPolynomial.Coefficient

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.QE
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Quantifier elimination

Equivalence between the `SA` API and finite Boolean combinations of
polynomial sign conditions, for arbitrary variable types and coefficients
in any ring mapping to the reals. Uses the `QE` node.
-/

public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

variable {k : Set ℝ} {X : Type*} [SACoord X] {ι : Type*}

section Polynomial

variable {Y : Type*} [SACoord Y] [CommSemiring Y] [SAAdd k Y] [SAMul k Y]
variable {R : Type*} [CommSemiring R]

@[sadef] lemma mv_eval₂ (p : MvPolynomial ι R) {e : X → R →+* Y} {f : X → ι → Y}
    (hf : SA k f) (he : ∀ d, SA k (fun x => e x (MvPolynomial.coeff d p))) :
    SA k (fun x => MvPolynomial.eval₂ (e x) (f x) p) := by
  simp only [MvPolynomial.eval₂_eq]
  sadef

lemma mv_aeval [Algebra R Y] (p : MvPolynomial ι R) {f : X → ι → Y} (hf : SA k f)
    (he : ∀ d, Const k (algebraMap R Y (MvPolynomial.coeff d p))) :
    SA k (fun x => MvPolynomial.aeval (f x) p) :=
  mv_eval₂ p hf fun d => const (he d)

lemma mv_eval (p : MvPolynomial ι Y) {f : X → ι → Y} (hf : SA k f)
    (he : ∀ d, Const k (MvPolynomial.coeff d p)) :
    SA k (fun x => MvPolynomial.eval (f x) p) :=
  mv_eval₂ p hf fun d => const (he d)

@[sadef] protected lemma eval₂ (p : Polynomial R) {e : X → R →+* Y} {f : X → Y}
    (hf : SA k f) (he : ∀ d, SA k (fun x => e x (p.coeff d))) :
    SA k (fun x => p.eval₂ (e x) (f x)) := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  sadef

protected lemma aeval [Algebra R Y] (p : Polynomial R) {f : X → Y} (hf : SA k f)
    (he : ∀ d, Const k (algebraMap R Y (p.coeff d))) :
    SA k (fun x => Polynomial.aeval (f x) p) :=
  SA.eval₂ p hf fun d => const (he d)

@[sadef] protected lemma eval (p : Polynomial Y) {f : X → Y} (hf : SA k f)
    (he : ∀ d, Const k (p.coeff d)) :
    SA k (fun x => p.eval (f x)) :=
  SA.eval₂ p hf fun d => const (he d)

end Polynomial

lemma const_closure {x : ℝ} (hx : x ∈ Subring.closure k) : Const k x := by
  induction hx using Subring.closure_induction with
  | mem _ h => exact of_mem h
  | zero => exact zero
  | one => exact one
  | add _ _ _ _ hx hy => exact hx.add hy
  | neg _ _ h => exact h.neg
  | mul _ _ _ _ hx hy => exact hx.mul hy

variable {R S : Type*} [CommRing R] [CommRing S] {e : R →+* ℝ} {e' : S →+* ℝ}
variable {p q : (ι → ℝ) → Prop}

lemma QF.congr (hp : QF e p) (h : ∀ x, p x ↔ q x) : QF e q := by
  rwa [← show p = q from funext fun x => propext (h x)]

lemma QF.rename {κ : Type*} (hp : QF e p) (f : ι → κ) :
    QF e (fun x => p (x ∘ f)) := by
  induction hp with
  | pos g =>
    simpa only [MvPolynomial.eval₂_rename] using (QF.pos (e := e) (MvPolynomial.rename f g))
  | and _ _ ih ij => exact ih.and ij
  | not _ ih => exact ih.not

lemma QF.mono (hp : QF e p) (h : ∀ r, e r ∈ e'.range) : QF e' p := by
  induction hp with
  | pos f =>
    let a := e.codRestrict e'.range h
    obtain ⟨g,hg⟩ := MvPolynomial.map_surjective _ e'.rangeRestrict_surjective
      (MvPolynomial.map a f)
    refine (QF.pos g).congr fun x => ?_
    change 0 < MvPolynomial.eval₂ (e'.range.subtype.comp e'.rangeRestrict) x g ↔ _
    rw [← MvPolynomial.eval₂_map, hg, MvPolynomial.eval₂_map]
    rfl
  | and _ _ ih ij => exact ih.and ij
  | not _ ih => exact ih.not

lemma QF.sa (hp : QF e p) (he : ∀ r, Const k (e r)) : SA k p := by
  induction hp with
  | pos => sadef
  | and _ _ ih ij => exact ih.and ij
  | not _ ih => exact ih.not

open SACoord

/-- Every formula uses only finitely many designated coordinates. -/
lemma Raw.factors {p : X → Prop} (hp : Raw k p) :
    ∃ (ν : Type) (_ : Finite ν) (c : ν → X → ℝ) (q : (ν → ℝ) → Prop),
      (∀ i, isCoord (c i)) ∧ SA k q ∧ ∀ x, p x ↔ q (fun i => c i x) := by
  classical
  induction hp with
  | @atom X _ r a b c h ha hb hc =>
    refine ⟨Fin 3, inferInstance, ![a,b,c], fun x => r (x 0) (x 1) (x 2), ?_,
      (h.raw (self.app 0) (self.app 1) (self.app 2)).sa, fun _ => Iff.rfl⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  | and _ _ ih ij =>
    obtain ⟨ν,_,a,q,ha,hq,eq⟩ := ih
    obtain ⟨μ,_,b,r,hb,hr,er⟩ := ij
    refine ⟨ν ⊕ μ, inferInstance, Sum.elim a b,
      fun x => q (fun i => x (.inl i)) ∧ r (fun i => x (.inr i)), ?_,
      by sadef, fun x => and_congr (eq x) (er x)⟩
    rintro (i|i)
    · exact ha i
    · exact hb i
  | not _ ih =>
    obtain ⟨ν,_,a,q,ha,hq,eq⟩ := ih
    exact ⟨ν, ‹_›, a, _, ha, hq.not, fun x => (eq x).not⟩
  | @ex X _ p _ ih =>
    obtain ⟨ν,_,a,q,ha,hq,eq⟩ := ih
    let s := fun i => ∃ c, isCoord c ∧ a i = c ∘ Prod.fst
    choose c hc e using fun i : Subtype s => i.property
    refine ⟨Subtype s, inferInstance, c,
      fun x => ∃ y : ℝ, q (fun i => if h : s i then x ⟨i,h⟩ else y),
      hc, ?_, fun x => exists_congr fun y => ?_⟩
    · apply real_exists
      refine hq.comp (pi fun i => ?_)
      by_cases h : s i
      · simp only [dite_eq_left h]; sadef
      · simp only [dite_eq_right h]; sadef
    refine (eq (x,y)).trans (iff_of_eq (congrArg q (funext fun i => ?_)))
    split
    next h => exact congrFun (e ⟨i,h⟩) _
    next h =>
      rcases ha i with hi|⟨d,hd,ed⟩
      · exact (h hi).elim
      · change d = id at hd
        subst d; exact congrFun ed _

/-- Finite-coordinate factorization, with coordinates indexed by `Fin n`. -/
lemma factors {p : X → Prop} (hp : SA k p) :
    ∃ (n : ℕ) (c : Fin n → X → ℝ) (q : (Fin n → ℝ) → Prop),
      (∀ i, isCoord (c i)) ∧ SA k q ∧ ∀ x, p x ↔ q (fun i => c i x) := by
  obtain ⟨ν,_,c,q,hc,hq,h⟩ := hp.raw.factors
  let e := Finite.equivFin ν
  refine ⟨_, fun i => c (e.symm i), fun x => q (fun i => x (e i)),
    fun _ => hc _, by sadef, fun x => ?_⟩
  simp [h]

end OAI.NumberTheory.Transcendence.Geo.SA
