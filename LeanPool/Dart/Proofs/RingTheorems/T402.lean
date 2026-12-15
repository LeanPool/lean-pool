/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P152.Def

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000402 -/

@[expose] public section

namespace DartLean

/-- Helper for `T402`, stated directly over `[CommRing R]` (rather than deriving commutativity
mid-proof) so every `Ideal`/quotient construction below resolves against a single ring instance —
mixing an ambient `[Ring R]` with a `let`-bound `CommRing R` inside one proof causes instance
diamonds (two unifiable-but-not-syntactically-equal paths to the same `Semiring`/`Mul` structure)
as soon as generic (non-commutative-only) notions like `Ideal`/`Ideal.Quotient` are involved. -/
private theorem finite_of_isNoetherianRing_of_forall_mul_self_eq {R : Type*} [CommRing R]
    [IsNoetherianRing R] (hidem : ∀ a : R, a * a = a) : Finite R := by
  -- Every prime ideal's quotient is a two-element (hence finite) field.
  have hres : ∀ I : Ideal R, I.IsPrime → IsField (R ⧸ I) ∧ Finite (R ⧸ I) := by
    intro I hp
    have hdomain : IsDomain (R ⧸ I) := inferInstance
    have hqidem : ∀ a : R ⧸ I, a * a = a := by
      intro a
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (Ideal.Quotient.mk I) r * (Ideal.Quotient.mk I) r = Ideal.Quotient.mk I r
      rw [← map_mul, hidem r]
    have hzo : ∀ a : R ⧸ I, a = 0 ∨ a = 1 := by
      intro a
      have h1 : a * (a - 1) = 0 := by rw [mul_sub, mul_one, hqidem a, sub_self]
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hfield : IsField (R ⧸ I) := {
      exists_pair_ne := exists_pair_ne (R ⧸ I)
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha => by
        rcases hzo a with h | h
        · exact absurd h ha
        · exact ⟨1, by rw [h, mul_one]⟩ }
    refine ⟨hfield, ?_⟩
    have hsub : (Set.univ : Set (R ⧸ I)) ⊆ {0, 1} := fun a _ => by
      rcases hzo a with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hfin01 : ({0, 1} : Set (R ⧸ I)).Finite := (Set.finite_singleton 1).insert 0
    exact Finite.of_finite_univ (hfin01.subset hsub)
  have hdim0 : Ring.KrullDimLE 0 R :=
    Ring.KrullDimLE.mk₀ fun I hI => Ideal.Quotient.maximal_of_isField I (hres I hI).1
  have hart : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hred : IsReduced R := ⟨by
    rintro x ⟨n, hn⟩
    cases n with
    | zero =>
        have h10 : (1 : R) = 0 := by simpa using hn
        exact (subsingleton_of_zero_eq_one h10.symm).elim x 0
    | succ m =>
        rwa [IsIdempotentElem.pow_succ_eq m (hidem x)] at hn⟩
  have hnil : nilradical R = ⊥ := nilradical_eq_bot_iff.mpr hred
  have hequiv : R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal :=
    (RingEquiv.quotientBot R).symm.trans
      ((Ideal.quotEquivOfEq hnil.symm).trans (IsArtinianRing.quotNilradicalEquivPi R))
  have hfinRes : ∀ I : MaximalSpectrum R, Finite (R ⧸ I.asIdeal) :=
    fun I => (hres I.asIdeal I.isMaximal.isPrime).2
  have hfinPi : Finite (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) := inferInstance
  exact Finite.of_equiv _ hequiv.toEquiv.symm

variable {R : Type*} [Ring R]

/-- `P64 ∧ P152` (Noetherian ∧ Boolean) `⟹ P43` (finite). Proved
via `finite_of_isNoetherianRing_of_forall_mul_self_eq` above. Commutativity of a
Boolean ring (`∀ a, a * a = a`) is derived by hand (`(a+b)*(a+b)=a+b` expands, using `a*a=a`, to
`a*b+b*a=0`; separately `x+x=0` for every `x`, so `b*a=-(a*b)=a*b`), reusing the ambient `Ring R`
data via `IsMulCommutative.instCommRing` so the helper lemma above sees a single
consistent `CommRing R` instance. -/
private theorem T402_aux : P64.left R ∧ P152 R → P43 R := by
  dsimp [P64, P152, P43]
  rintro ⟨hnoeth, hidem⟩
  have hcomm : ∀ a b : R, a * b = b * a := by
    have h2 : ∀ x : R, x + x = 0 := by
      intro x
      have e1 : (x + x) * (x + x) = x + x := hidem (x + x)
      have e2 : (x + x) * (x + x) = x * x + x * x + x * x + x * x := by noncomm_ring
      rw [hidem x] at e2
      rw [e2] at e1
      have e4 : (x + x + x + x) - (x + x) = (x + x) - (x + x) := by rw [e1]
      rw [sub_self] at e4
      have e5 : (x + x + x + x) - (x + x) = x + x := by abel
      rwa [e5] at e4
    intro a b
    have hab : (a + b) * (a + b) = a + b := hidem (a + b)
    have hexp : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by noncomm_ring
    rw [hexp, hidem a, hidem b] at hab
    have hab2 : a + (a * b + b * a) + b = a + b := by
      have heq : a + (a * b + b * a) + b = a + a * b + (b * a + b) := by abel
      rw [heq]; exact hab
    have hab3 : a + ((a * b + b * a) + b) = a + (0 + b) := by
      rw [zero_add]
      have heq : a + ((a * b + b * a) + b) = a + (a * b + b * a) + b := by abel
      rw [heq]; exact hab2
    have hab4 : (a * b + b * a) + b = 0 + b := add_left_cancel hab3
    have hcancel : a * b + b * a = 0 := add_right_cancel hab4
    have hba_eq : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hcancel
    have hself : -(a * b) = a * b := by
      have hz := h2 (a * b)
      have := eq_neg_of_add_eq_zero_right hz
      rw [← this]
    rw [hba_eq, hself]
  have hMulComm : IsMulCommutative R := ⟨⟨hcomm⟩⟩
  let hcr : CommRing R := IsMulCommutative.instCommRing
  exact @finite_of_isNoetherianRing_of_forall_mul_self_eq R hcr hnoeth hidem

@[dart_ring_theorem]
theorem T402 : P152 R ∧ (P64.left R ∨ P64.right R) → P43 R := by
  rintro ⟨hidem, hnoeth | hnoeth⟩
  · exact T402_aux ⟨hnoeth, hidem⟩
  · exact (P43.symmetric_iff R).mpr (T402_aux (R := Rᵐᵒᵖ) ⟨hnoeth, P152.symmetric hidem⟩)

end DartLean
