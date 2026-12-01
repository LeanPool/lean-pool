/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.RealAlgebra.OneTranscendental
public import TauCeti.FieldTheory.RealClosure.Basic
public import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Tarski's transfer principle

A real closed field is existentially closed in every ordered field extension
(`IsRealClosed.exists_eval_of_exists_eval₂`): a finite system of polynomial inequalities `p ≥ 0`
and equations `q = 0` with coefficients in a real closed field `F`, with a solution in an ordered
field `M` containing `F`, has a solution in `F`.

**Proof.** Replace `M` by a real closure (TauCeti's `TauCeti.RealClosure.exists_realClosure`) and
`F` by its image, a real closed subfield `S`. Induct on the number of variables
(`Subfield.exists_eval_of_exists_aeval`), over all real closed subfields of `M` at once. Given a
solution `ξ ∈ Mⁿ⁺¹`, let `t = ξ₀`. If `t` is algebraic over `S`, it lies in `S`
(`IsRealClosed.exists_algebraMap_eq_of_isAlgebraic`); substitute it and use the induction
hypothesis over `S`. Otherwise let `S₁` be the relative algebraic closure of `S⟮t⟯` in `M`, real
closed (`IsRealClosed.isRealClosed_algebraicClosure`); substituting `t` and using the induction
hypothesis over `S₁` gives a solution whose coordinates are algebraic over `S⟮t⟯`, and
`Subfield.exists_eval_of_isAlgebraic_adjoin` brings it down to `S`. No first-order logic is
needed: the step from a real closure of `S⟮t⟯` to `S` goes through an ultrapower of `S`.
-/

@[expose] public section

open MvPolynomial

namespace Subfield

/-- Substituting `c` for the first variable (after mapping the coefficients along `φ`) and then
evaluating at `x` along `f` is evaluating at `Fin.cons (f c) x` along `f.comp φ`. -/
private theorem eval₂_eval₂_cons {R S A : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] {n : ℕ} (φ : R →+* S) (f : S →+* A) (c : S) (x : Fin n → A)
    (p : MvPolynomial (Fin (n + 1)) R) :
    eval₂ f x (eval₂ (C.comp φ) (Fin.cons (C c) X : Fin (n + 1) → MvPolynomial (Fin n) S) p) =
      eval₂ (f.comp φ) (Fin.cons (f c) x : Fin (n + 1) → A) p := by
  rw [← coe_eval₂Hom f x, eval₂_comp_left]
  congr 1
  · ext r
    simp
  · funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The inductive step through a subfield `S'` containing the first coordinate `ξ 0` of a solution:
substituting `ξ 0` and applying the induction hypothesis over `S'` gives a solution in `S'`. -/
private theorem exists_eval₂_cons {M : Type*} [Field M] [LinearOrder M]
    {n : ℕ} {S S' : Subfield M}
    (ih : ∀ {P Q : Finset (MvPolynomial (Fin n) S')},
      (∃ ξ : Fin n → M, (∀ p ∈ P, 0 ≤ aeval ξ p) ∧ ∀ q ∈ Q, aeval ξ q = 0) →
      ∃ y : Fin n → S', (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0)
    (φ : S →+* S') (hφ : (algebraMap S' M).comp φ = algebraMap S M) (c : S')
    {P Q : Finset (MvPolynomial (Fin (n + 1)) S)} {ξ : Fin (n + 1) → M} (hc : (c : M) = ξ 0)
    (hP : ∀ p ∈ P, 0 ≤ aeval ξ p) (hQ : ∀ q ∈ Q, aeval ξ q = 0) :
    ∃ y : Fin (n + 1) → S', (∀ p ∈ P, 0 ≤ eval₂ φ y p) ∧ ∀ q ∈ Q, eval₂ φ y q = 0 := by
  classical
  let sub : MvPolynomial (Fin (n + 1)) S → MvPolynomial (Fin n) S' :=
    eval₂ (C.comp φ) (Fin.cons (C c) X : Fin (n + 1) → MvPolynomial (Fin n) S')
  have hξ (p : MvPolynomial (Fin (n + 1)) S) : aeval (Fin.tail ξ) (sub p) = aeval ξ p := by
    rw [aeval_def, eval₂_eval₂_cons, hφ, aeval_def]
    congr 1
    exact (congrArg (Fin.cons · (Fin.tail ξ)) hc).trans (Fin.cons_self_tail ξ)
  obtain ⟨y, hyP, hyQ⟩ := ih (P := P.image sub) (Q := Q.image sub)
    ⟨Fin.tail ξ, by simpa [Finset.forall_mem_image, hξ] using hP,
      by simpa [Finset.forall_mem_image, hξ] using hQ⟩
  have hy (p : MvPolynomial (Fin (n + 1)) S) : eval₂ φ (Fin.cons c y) p = eval y (sub p) := by
    rw [← eval₂_id, eval₂_eval₂_cons, RingHom.id_comp, RingHom.id_apply]
  refine ⟨Fin.cons c y, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hy]
    exact hyP _ (Finset.mem_image_of_mem sub hp)
  · rw [hy]
    exact hyQ _ (Finset.mem_image_of_mem sub hq)

/-- Polynomials in no variables are constants: the case `n = 0`. -/
private theorem exists_eval_fin_zero {M : Type*} [Field M] [LinearOrder M]
    (S : Subfield M) {P Q : Finset (MvPolynomial (Fin 0) S)}
    (h : ∃ ξ : Fin 0 → M, (∀ p ∈ P, 0 ≤ aeval ξ p) ∧ ∀ q ∈ Q, aeval ξ q = 0) :
    ∃ y : Fin 0 → S, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  obtain ⟨ξ, hP, hQ⟩ := h
  have hξ (p : MvPolynomial (Fin 0) S) :
      aeval ξ p = ((eval (Fin.elim0 : Fin 0 → S) p : S) : M) := by
    rw [aeval_def, Subsingleton.elim ξ (algebraMap S M ∘ Fin.elim0)]
    exact (eval₂_comp (algebraMap S M) Fin.elim0 p).symm
  refine ⟨Fin.elim0, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · have := hP p hp
    rw [hξ] at this
    exact_mod_cast this
  · have := hQ q hq
    rw [hξ] at this
    exact_mod_cast this

/-- The transcendental case of the inductive step: the first coordinate `ξ 0` of the solution is
transcendental over `S`. Pass to the relative algebraic closure `S₁` of `S⟮ξ 0⟯` in `M`, solve
there by the induction hypothesis, and come back down to `S` along
`Subfield.exists_eval_of_isAlgebraic_adjoin`. -/
private theorem exists_eval_of_transcendental {M : Type*} [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [IsRealClosed M] {n : ℕ}
    (ih : ∀ (S : Subfield M) [IsRealClosed S] {P Q : Finset (MvPolynomial (Fin n) S)},
      (∃ ξ : Fin n → M, (∀ p ∈ P, 0 ≤ aeval ξ p) ∧ ∀ q ∈ Q, aeval ξ q = 0) →
      ∃ y : Fin n → S, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0)
    (S : Subfield M) [IsRealClosed S] {P Q : Finset (MvPolynomial (Fin (n + 1)) S)}
    {ξ : Fin (n + 1) → M} (ht : Transcendental S (ξ 0)) (hP : ∀ p ∈ P, 0 ≤ aeval ξ p)
    (hQ : ∀ q ∈ Q, aeval ξ q = 0) :
    ∃ y : Fin (n + 1) → S, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  let E := (IntermediateField.adjoin S {ξ 0}).toSubfield
  let S₁ := (algebraicClosure E M).toSubfield
  have : IsRealClosed S₁ := IsRealClosed.isRealClosed_algebraicClosure
  have hE (x : M) (hx : x ∈ E) : x ∈ S₁ :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  have hle : S ≤ S₁ := fun x hx ↦ hE x (IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : S))
  have hφ : (algebraMap S₁ M).comp (Subfield.inclusion hle) = algebraMap S M := rfl
  obtain ⟨y, hyP, hyQ⟩ := exists_eval₂_cons (ih S₁) (Subfield.inclusion hle) hφ
    ⟨ξ 0, hE _ (IntermediateField.mem_adjoin_simple_self S (ξ 0))⟩ rfl hP hQ
  have hy (p : MvPolynomial (Fin (n + 1)) S) :
      aeval (fun i ↦ (y i : M)) p = ((eval₂ (Subfield.inclusion hle) y p : S₁) : M) := by
    rw [aeval_def, ← hφ]
    exact (eval₂_comp_left (algebraMap S₁ M) _ y p).symm
  refine Subfield.exists_eval_of_isAlgebraic_adjoin S ht (fun i ↦ (y i : M))
    (fun i ↦ mem_algebraicClosure_iff.mp (y i).property) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · rw [hy]
    exact_mod_cast hyP p hp
  · rw [hy, hyQ q hq]
    rfl

/-- Tarski's transfer principle over a real closed subfield of a real closed ordered field, in
`n` variables. -/
theorem exists_eval_of_exists_aeval {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [IsRealClosed M] (S : Subfield M) [IsRealClosed S] {n : ℕ}
    {P Q : Finset (MvPolynomial (Fin n) S)}
    (h : ∃ ξ : Fin n → M, (∀ p ∈ P, 0 ≤ aeval ξ p) ∧ ∀ q ∈ Q, aeval ξ q = 0) :
    ∃ y : Fin n → S, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  induction n generalizing S with
  | zero => exact exists_eval_fin_zero S h
  | succ n ih =>
    obtain ⟨ξ, hP, hQ⟩ := h
    by_cases ht : IsAlgebraic S (ξ 0)
    · obtain ⟨c, hc⟩ := IsRealClosed.exists_algebraMap_eq_of_isAlgebraic ht
      exact exists_eval₂_cons (ih S) (RingHom.id S) rfl c hc hP hQ
    · exact exists_eval_of_transcendental (fun S _ _ _ ↦ ih S) S ht hP hQ

end Subfield

/-- A linearly ordered field ring-isomorphic to a real closed field is real closed. -/
private theorem isRealClosed_of_ringEquiv {F K : Type*} [Field F] [IsRealClosed F] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (e : F ≃+* K) : IsRealClosed K where
  toIsSemireal := inferInstance
  isSquare_or_isSquare_neg x := by
    rcases IsRealClosed.isSquare_or_isSquare_neg (e.symm x) with h | h
    · exact .inl (by simpa using h.map e)
    · exact .inr (by simpa using h.map e)
  exists_isRoot_of_odd_natDegree {f} hf := by
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map e.symm.toRingHom)
      (by rwa [Polynomial.natDegree_map_eq_of_injective e.symm.injective])
    refine ⟨e r, ?_⟩
    simpa [Polynomial.map_map] using hr.map e.toRingHom

/-- **Tarski's transfer principle**, existential form: a real closed field is existentially closed
in every ordered field extension. -/
theorem IsRealClosed.exists_eval_of_exists_eval₂ {F M : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    (f : F →+* M) {σ : Type*} [Finite σ] {P Q : Finset (MvPolynomial σ F)}
    (h : ∃ ξ : σ → M, (∀ p ∈ P, 0 ≤ eval₂ f ξ p) ∧ ∀ q ∈ Q, eval₂ f ξ q = 0) :
    ∃ y : σ → F, (∀ p ∈ P, 0 ≤ eval y p) ∧ ∀ q ∈ Q, eval y q = 0 := by
  classical
  obtain ⟨ξ, hP, hQ⟩ := h
  obtain ⟨R, _, _, _, _, ι, hι, -⟩ := TauCeti.RealClosure.exists_realClosure M
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let g : F →+* R := ι.comp f
  let φ : F ≃+* g.fieldRange := g.rangeRestrictFieldEquiv
  have : IsRealClosed g.fieldRange := isRealClosed_of_ringEquiv φ
  let tr (p : MvPolynomial σ F) : MvPolynomial (Fin n) g.fieldRange :=
    rename e (map (φ : F →+* g.fieldRange) p)
  have hR (p : MvPolynomial σ F) : aeval (fun i ↦ ι (ξ (e.symm i))) (tr p) = ι (eval₂ f ξ p) := by
    have hg : (algebraMap g.fieldRange R).comp (φ : F →+* g.fieldRange) = g := rfl
    rw [aeval_rename, aeval_def, eval₂_map, hg, eval₂_comp_left]
    congr 1
    funext i
    simp
  have hF (x : σ → F) (p : MvPolynomial σ F) :
      eval (fun i ↦ φ (x (e.symm i))) (tr p) = φ (eval x p) := by
    rw [eval_rename, eval_map]
    refine Eq.trans ?_ (eval₂_comp (φ : F →+* g.fieldRange) x p).symm
    congr 1
    funext i
    simp
  have hg : StrictMono g := RingHom.strictMono_of_isRealClosed g
  have hRP (p : MvPolynomial σ F) (hp : p ∈ P) :
      0 ≤ aeval (fun i ↦ ι (ξ (e.symm i))) (tr p) := by
    rw [hR, ← map_zero ι]
    exact hι.monotone (hP p hp)
  have hRQ (q : MvPolynomial σ F) (hq : q ∈ Q) : aeval (fun i ↦ ι (ξ (e.symm i))) (tr q) = 0 := by
    simp only [hR, hQ q hq, map_zero]
  obtain ⟨y, hyP, hyQ⟩ := Subfield.exists_eval_of_exists_aeval g.fieldRange
    (P := P.image tr) (Q := Q.image tr)
    ⟨_, Finset.forall_mem_image.mpr hRP, Finset.forall_mem_image.mpr hRQ⟩
  have hy (p : MvPolynomial σ F) : eval y (tr p) = φ (eval (fun i ↦ φ.symm (y (e i))) p) := by
    rw [← hF]
    congr 2
    funext i
    simp
  refine ⟨fun i ↦ φ.symm (y (e i)), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · have := hyP _ (Finset.mem_image_of_mem tr hp)
    rw [hy] at this
    rw [← hg.le_iff_le, map_zero]
    exact_mod_cast this
  · have := hyQ _ (Finset.mem_image_of_mem tr hq)
    rwa [hy, map_eq_zero_iff _ φ.injective] at this
