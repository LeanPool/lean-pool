/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P7.Def
public import LeanPool.Dart.Proofs.RingProperties.P110.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Chatters–Khuri: Baer + cononsingular ⟹ CS

A ring is **left cononsingular** if every left ideal with zero right annihilator is essential.
**Theorem** (A. W. Chatters and S. M. Khuri, *Endomorphism rings of modules over non-singular CS
rings*, J. London Math. Soc. (2) **21** (1980) 434–444; G. F. Birkenmeier, J. K. Park and
S. T. Rizvi, *Extensions of Rings and Modules*, Birkhäuser (2013), Theorem 3.3.1 (ii)⟹(i), here
in its left-handed form): a Baer, left cononsingular ring is left CS.

Main declarations:
* `ChattersKhuri.IsLeftCononsingular`;
* `ChattersKhuri.isLeftNonsingular_of_P7` — a Baer ring is left nonsingular (BPR Prop. 3.1.18);
* `ChattersKhuri.rightAnnihilator_eq_of_P7` — Baer: `r(X) = f R` for an idempotent `f`;
* `ChattersKhuri.isCSRing_of_P7_of_isLeftCononsingular` — the theorem;
* `ChattersKhuri.P110_left_of_P7_of_isLeftCononsingular` — the same, as `P110.left`.
-/

@[expose] public section

universe u

namespace DartLean



namespace ChattersKhuri

variable {R : Type u} [Ring R]

/-- `R` is **left cononsingular**: a left ideal whose right annihilator is `0` is essential. -/
def IsLeftCononsingular (R : Type*) [Ring R] : Prop :=
  ∀ L : Ideal R, (∀ a : R, (∀ x ∈ L, x * a = 0) → a = 0) → IsEssential L

/-- A Baer ring is left nonsingular: `l(x) = R e` essential forces `e = 1`. -/
theorem isLeftNonsingular_of_P7 (h7 : P7 R) : IsLeftNonsingular R := by
  intro x hx
  obtain ⟨e, he, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 {x})
  have hc := isCompl_span_singleton_idempotent he
  rw [← hL] at hc
  have h1 : (1 : R) - e = 0 := by
    by_contra hne
    exact hx (Ideal.span {1 - e}) (by simpa [Ideal.span_singleton_eq_bot] using hne)
      (disjoint_iff.mp hc.disjoint)
  have hxL : (1 : R) ∈ leftAnnihilator {x} := by
    rw [hL, ← (sub_eq_zero.mp h1).symm]
    exact Ideal.mem_span_singleton_self _
  simpa using hxL x rfl

/-- Baer: every right annihilator is `f R` for an idempotent `f`, i.e. `y ∈ r(X) ↔ f y = y`. -/
theorem rightAnnihilator_eq_of_P7 (h7 : P7 R) (X : Set R) :
    ∃ f : R, IsIdempotentElem f ∧ ∀ y, y ∈ rightAnnihilator X ↔ f * y = y := by
  obtain ⟨f', hf', hL⟩ :=
    (P7.isCompl_iff_eq_span _).mp ((P7.symmetric h7 : P7 Rᵐᵒᵖ) (MulOpposite.op '' X))
  refine ⟨f'.unop, by simpa [IsIdempotentElem] using congrArg MulOpposite.unop hf'.eq,
    fun y => ?_⟩
  rw [← op_mem_leftAnnihilator_op_image, hL, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    have h := congrArg MulOpposite.unop ha
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at h
    rw [← h, ← mul_assoc]
    simpa [IsIdempotentElem] using congrArg (· * a.unop) (congrArg MulOpposite.unop hf'.eq)
  · intro h
    exact ⟨MulOpposite.op y, by rw [← MulOpposite.op_unop f', ← MulOpposite.op_mul, h]⟩

/-- **Chatters–Khuri** (BPR Thm 3.3.1 (ii)⟹(i), left-handed): a Baer, left cononsingular ring
is left CS.  For a left ideal `V`, `r(V) = f R`; then `V ≤ R(1-f)`, and if some `0 ≠ W ≤ R(1-f)`
missed `V`, a complement `K ⊇ V` of `W` would have `r(K) ∋ s ≠ 0`; but `s ∈ f R` kills `W` too,
so the essential left ideal `K ⊕ W` lies in `l(s)`, contradicting left nonsingularity. -/
theorem isCSRing_of_P7_of_isLeftCononsingular (h7 : P7 R) (hcon : IsLeftCononsingular R) :
    IsCSRing R := by
  intro V
  have hns := isLeftNonsingular_of_P7 h7
  obtain ⟨f, hf, hr⟩ := rightAnnihilator_eq_of_P7 h7 (V : Set R)
  have hf1 : IsIdempotentElem (1 - f) := hf.one_sub
  have hfV : ∀ v ∈ V, v * f = 0 := fun v hv => (hr f).mpr hf.eq v hv
  refine ⟨Ideal.span {1 - f}, ⟨Ideal.span {f}, by
    simpa using isCompl_span_singleton_idempotent hf1⟩, fun v hv => ?_, ?_⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨v, by rw [mul_sub, mul_one, hfV v hv, sub_zero]⟩
  intro W hWD hW0 hVW
  obtain ⟨K, hVK, hKmax⟩ := exists_maximal_disjoint_of_le (a := V) (b := W)
    (by rw [disjoint_iff, inf_comm]; exact hVW)
  have hess := isEssential_sup_of_maximal_disjoint hKmax
  -- `K` is not essential, so it has a nonzero right annihilator
  obtain ⟨s, hsK, hs0⟩ : ∃ s : R, (∀ x ∈ K, x * s = 0) ∧ s ≠ 0 := by
    by_contra hcon'
    push Not at hcon'
    exact (hcon K fun a ha => by_contra fun h => h (hcon' a ha)) W hW0
      (by rw [inf_comm]; exact disjoint_iff.mp hKmax.1)
  have hsf : f * s = s := (hr s).mp fun v hv => hsK v (hVK hv)
  have hWs : ∀ w ∈ W, w * s = 0 := by
    intro w hw
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hWD hw)
    rw [mul_assoc, sub_mul, one_mul, hsf, sub_self, mul_zero]
  refine hs0 (hns s (hess.mono (sup_le ?_ ?_)))
  · exact fun w hw => (mem_leftAnnihilator_singleton).mpr (hWs w hw)
  · exact fun x hx => (mem_leftAnnihilator_singleton).mpr (hsK x hx)

/-- `isCSRing_of_P7_of_isLeftCononsingular`, as `P110.left`. -/
theorem P110_left_of_P7_of_isLeftCononsingular (h7 : P7 R) (hcon : IsLeftCononsingular R) :
    P110.left R := fun I _ => isCSRing_of_P7_of_isLeftCononsingular h7 hcon I

end ChattersKhuri

end DartLean
