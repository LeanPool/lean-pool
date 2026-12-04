/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.RingProperties.P156.Def
public import LeanPool.Dart.Proofs.Radicals.SimpleRing

/-! # Database of Ring Theory logic entry 000569 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

open Polynomial

/-- The one-sided core of DART `LOG_000569`: a simple ring with a nontrivial idempotent is not
left McCoy (the sentence `P156.left` records).

**The construction.** Let `e` be an idempotent with `e ≠ 0, 1`.  Simplicity gives
`1 = ∑ᵢ sᵢ e tᵢ` (`SimpleRing.exists_sum_mul_mul_eq_one`); squeezing that identity between
`1 - e` on both sides and using `e * e = e` produces the Peirce data

```
vᵢ := (1 - e) sᵢ e ∈ (1-e)Se,   uᵢ := e tᵢ (1 - e) ∈ eS(1-e),   ∑ᵢ vᵢ uᵢ = 1 - e.
```

Put `M := ∑ᵢ vᵢ Xⁱ⁺¹`.  Because `e vᵢ = 0` and `vᵢ e = vᵢ`, the polynomial `M` satisfies
`C (1-e) * M = M`, `M * C e = M`, hence `C e * M = 0`, `M * C (1-e) = 0` and `M * M = 0`, so

```
f := C (1 - e) - M,   g := C e + M,   f * g = (0 + M) - (M + 0) = 0,
```

with `f ≠ 0` and `g ≠ 0` (their constant terms are `1 - e ≠ 0` and `e ≠ 0`).  If `r` satisfies
`C r * g = 0` then comparing coefficients gives `r e = 0` and `r vᵢ = 0` for every `i`, whence
`r = r e + r (1 - e) = ∑ᵢ (r vᵢ) uᵢ = 0`.  So no nonzero `r` exists and `S` is not left McCoy.

`IsSimpleRing` already supplies `Nontrivial` (and in
fact `¬ P37` alone does, since in the zero ring the idempotent `0` equals `1`), and the whole
argument is elementary — no Peirce/Morita machinery, no corner-ring simplicity.

This is the idempotent form of the matrix-ring examples in P. P. Nielsen, *Semi-commutativity and
the McCoy condition*, J. Algebra **298** (2006) 134–141 (Mₙ(R) is never right McCoy for `n ≥ 2`).
For `S = Mₙ(k)` and `e = E₁₁` the construction takes `1 = ∑ᵢ Eᵢ₁ E₁₁ E₁ᵢ`, so `vᵢ = Eᵢ₁`
(`i ≥ 2`) and

```
g = E₁₁ + E₂₁X² + ⋯ + Eₙ₁Xⁿ,     f = (1 - E₁₁) - (E₂₁X² + ⋯ + Eₙ₁Xⁿ),
```

whose coefficients of `g` span the first column of `Mₙ(k)`, i.e. generate it as a *right* ideal,
so they have zero common left annihilator. -/
theorem T569_core {S : Type u} [Ring S] (hsimple : P3 S) (hidem : ¬ P37 S) :
    ¬ P156.left S := by
  dsimp [P3, P37, P156] at hsimple hidem ⊢
  push Not at hidem
  obtain ⟨e, he, he0, he1⟩ := hidem
  have : IsSimpleRing S := hsimple
  intro hMc
  obtain ⟨n, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one he0
  have hee : e * e = e := he
  have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hz' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hidem' : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, one_mul, hz, sub_zero]
  obtain ⟨v, hv⟩ : ∃ v : Fin n → S, v = fun i => (1 - e) * s i * e := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin n → S, u = fun i => e * t i * (1 - e) := ⟨_, rfl⟩
  have hvu : ∑ i, v i * u i = 1 - e := by
    have key : ∀ i, v i * u i = (1 - e) * (s i * e * t i) * (1 - e) := by
      intro i
      simp only [hv, hu]
      rw [show ((1 - e) * s i * e) * (e * t i * (1 - e))
            = (1 - e) * s i * (e * e) * t i * (1 - e) by simp [mul_assoc], hee]
      simp [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul, ← Finset.mul_sum, hst,
      mul_one, hidem']
  have h1v : ∀ i, (1 - e) * v i = v i := by
    intro i; simp only [hv]; rw [← mul_assoc, ← mul_assoc, hidem']
  have hve : ∀ i, v i * e = v i := by
    intro i; simp only [hv]; rw [mul_assoc, hee]
  obtain ⟨M, hM⟩ : ∃ M : S[X], M = ∑ i, monomial (i.val + 1) (v i) := ⟨_, rfl⟩
  have hCM : ∀ c : S, C c * M = ∑ i, monomial (i.val + 1) (c * v i) := by
    intro c
    rw [hM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => C_mul_monomial
  have hMC : ∀ c : S, M * C c = ∑ i, monomial (i.val + 1) (v i * c) := by
    intro c
    rw [hM, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => monomial_mul_C
  have hMl : C (1 - e) * M = M := by
    rw [hCM, hM]; exact Finset.sum_congr rfl fun i _ => by rw [h1v]
  have hMr : M * C e = M := by
    rw [hMC, hM]; exact Finset.sum_congr rfl fun i _ => by rw [hve]
  have heM : C e * M = 0 := by
    rw [← hMl, ← mul_assoc, ← C_mul, hz, C_0, zero_mul]
  have hMz : M * C (1 - e) = 0 := by
    rw [← hMr, mul_assoc, ← C_mul, hz, C_0, mul_zero]
  have hMM : M * M = 0 := by
    calc M * M = (M * C e) * (C (1 - e) * M) := by rw [hMr, hMl]
      _ = M * (C (e * (1 - e)) * M) := by rw [C_mul]; simp [mul_assoc]
      _ = 0 := by rw [hz, C_0, zero_mul, mul_zero]
  have hfg : (C (1 - e) - M) * (C e + M) = 0 := by
    have hce : C (1 - e) * C e = 0 := by rw [← C_mul, hz', C_0]
    rw [sub_mul, mul_add, mul_add, hce, hMl, hMr, hMM, zero_add, add_zero, sub_self]
  have hMcoeff0 : M.coeff 0 = 0 := by
    rw [hM, finsetSum_coeff]
    simp [coeff_monomial]
  have hMcoeff : ∀ j : Fin n, M.coeff (j.val + 1) = v j := by
    intro j
    rw [hM, finsetSum_coeff]
    simp [coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  have hfne : C (1 - e) - M ≠ 0 := by
    intro hc
    have h0 : (C (1 - e) - M).coeff 0 = 0 := by rw [hc]; simp
    rw [coeff_sub, coeff_C_zero, hMcoeff0, sub_zero] at h0
    exact he1 (sub_eq_zero.mp h0).symm
  have hgne : C e + M ≠ 0 := by
    intro hc
    have h0 : (C e + M).coeff 0 = 0 := by rw [hc]; simp
    rw [coeff_add, coeff_C_zero, hMcoeff0, add_zero] at h0
    exact he0 h0
  obtain ⟨r, hr0, hrg⟩ := hMc _ _ hfne hgne hfg
  apply hr0
  have hre : r * e = 0 := by
    have h0 := congrArg (fun p : S[X] => p.coeff 0) hrg
    simpa [coeff_C_mul, hMcoeff0] using h0
  have hrv : ∀ j : Fin n, r * v j = 0 := by
    intro j
    have h0 := congrArg (fun p : S[X] => p.coeff (j.val + 1)) hrg
    simpa [coeff_C_mul, hMcoeff j, coeff_C] using h0
  calc r = r * (e + (1 - e)) := by rw [add_sub_cancel]; rw [mul_one]
    _ = r * e + r * ∑ i, v i * u i := by rw [mul_add, hvu]
    _ = ∑ i, r * v i * u i := by
        rw [hre, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = 0 := by simp [hrv]
/-- DART `LOG_000569`: "ring is simple AND ring is not strongly connected ===> ring is not McCoy
on the left or right".

**Reading the sides.** The conclusion carries DART's side code `4` ("on the left or right")
*under* a `lacks`, so it negates the disjunction: `¬ (McCoy.left ∨ McCoy.right)`. By De Morgan
this is `¬ McCoy.left ∧ ¬ McCoy.right` — "McCoy on neither side" — and the two readings are
literally equivalent, so nothing is lost or added by stating it as the disjunction (matching
DART's own encoding one-for-one); `T569_and` below repackages it as the conjunction, which is
the form that is directly usable at a call site (each conjunct is a `lacks` fact about one side of
`PROP_000156`). Contrast a side-4 term in a *hypothesis*, which stays a genuine disjunction (see
`T112`).

**Handedness.** `P156`'s `Def.lean` now carries the genuine **left** McCoy sentence in its
`.left` slot (it previously held DART's right-handed one; that was corrected). The point is moot
here: DART tags the conclusion with side code `4` under `lacks`, and `¬(left ∨ right)` is
`¬left ∧ ¬right` by De Morgan, so the statement negates *both* slots and is invariant under
which slot denotes which side. That is why this file needed no change when `P156` was fixed. -/
@[dart_ring_theorem]
theorem T569 : P3 R ∧ ¬ P37 R → ¬ (P156.left R ∨ P156.right R) := by
  rintro ⟨h3, h37⟩
  rw [not_or]
  refine ⟨T569_core h3 h37, T569_core (S := Rᵐᵒᵖ) ((P3.symmetric_iff R).mp h3) ?_⟩
  exact fun h ↦ h37 ((P37.symmetric_iff R).mpr h)

/-- `T569`, repackaged as a conjunction (De Morgan) — the form that is directly usable at a call
site, since each conjunct is a `lacks` fact about a single side of `PROP_000156`. -/
theorem T569_and : P3 R ∧ ¬ P37 R → ¬ P156.left R ∧ ¬ P156.right R := fun h => not_or.mp
    (T569 h)

end DartLean
