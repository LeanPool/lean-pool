/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Lagrange
public import LeanPool.OQP34.Triple

/-!
# Families of operators with three-point spectra

A *family* with weights `(a x, b x)` and sum `γ` on a Hilbert space `K` is a complete
projection-valued measure `E` with three outcomes per setting such that, with
`A x = a x E_{x,1} + b x E_{x,2}`, `Σ_x A x = γ`. Here `0 < a x < b x`. A γ-triple is a family
with all weights `(1, 2)`.

* `OQP34.IsFamily.reflect` (the functor `T`): `b - A` is a family with weights `(b - a, b)`
  and sum `Σ b - γ`.
* `OQP34.IsFamily.rescale`: `c A` is a family with weights `(c a, c b)` and sum `c γ`.
* `OQP34.isFamily_of_isGammaTriple`: a γ-triple is a family with weights `(1, 2)`.

`OQP34.IsFamily.proj_two_eq_zero` (in `OQP34.Rationality`): if `γ < b x`, then `E_{x,2} = 0`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `A x = a x E_{x,1} + b x E_{x,2}`. -/
def famOp (E : Setting → Outcome → K →L[ℂ] K) (a b : Setting → ℝ) (x : Setting) : K →L[ℂ] K :=
  (a x : ℂ) • E x 1 + (b x : ℂ) • E x 2

/-- A family with weights `(a, b)` and sum `γ`. -/
structure IsFamily (E : Setting → Outcome → K →L[ℂ] K) (a b : Setting → ℝ) (γ : ℝ) : Prop where
  pvm : IsCompletePVMSystem K E
  pos : ∀ x, 0 < a x
  lt : ∀ x, a x < b x
  sum : ∑ x, famOp E a b x = (γ : ℂ) • (1 : K →L[ℂ] K)

/-- Some nonzero complex Hilbert space carries a family with weights `(a, b)` and sum `γ`. -/
def FamilyExists (a b : Setting → ℝ) (γ : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : Nontrivial K) (E : Setting → Outcome → K →L[ℂ] K), IsFamily E a b γ

/-- As `FamilyExists`, on a finite-dimensional space. -/
def FinFamilyExists (a b : Setting → ℝ) (γ : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (_ : Nontrivial K) (_ : FiniteDimensional ℂ K) (E : Setting → Outcome → K →L[ℂ] K),
    IsFamily E a b γ

theorem FamilyExists.congr {a b a' b' : Setting → ℝ} {γ γ' : ℝ} (h : FamilyExists a b γ)
    (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) (hγ : γ = γ') : FamilyExists a' b' γ' := by
  obtain rfl : a = a' := funext ha
  obtain rfl : b = b' := funext hb
  subst hγ; exact h

theorem FinFamilyExists.congr {a b a' b' : Setting → ℝ} {γ γ' : ℝ} (h : FinFamilyExists a b γ)
    (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) (hγ : γ = γ') : FinFamilyExists a' b' γ' := by
  obtain rfl : a = a' := funext ha
  obtain rfl : b = b' := funext hb
  subst hγ; exact h

theorem FinFamilyExists.familyExists {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ) :
    FamilyExists a b γ := by
  obtain ⟨K, i1, i2, i3, i4, _, E, hE⟩ := h
  exact ⟨K, i1, i2, i3, i4, E, hE⟩

/-! ### Projection-valued measures with three outcomes -/

section PVM

variable {E : Setting → Outcome → K →L[ℂ] K}

theorem pvm_mul_self (hE : IsCompletePVMSystem K E) (x : Setting) (i : Outcome) :
    E x i * E x i = E x i := (hE.1 x i).isIdempotentElem.eq

theorem pvm_mul_ne (hE : IsCompletePVMSystem K E) (x : Setting) {i j : Outcome} (h : i ≠ j) :
    E x i * E x j = 0 := hE.2.1 x i j h

theorem pvm_zero_eq (hE : IsCompletePVMSystem K E) (x : Setting) :
    E x 0 = 1 - E x 1 - E x 2 := by
  have h := hE.2.2 x
  rw [Fin.sum_univ_three] at h
  rw [← h]; abel

/-- `(p E₁ + q E₂) E₁ = p E₁`. -/
theorem comb_mul_one (hE : IsCompletePVMSystem K E) (x : Setting) (p q : ℂ) :
    (p • E x 1 + q • E x 2) * E x 1 = p • E x 1 := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, pvm_mul_self hE, pvm_mul_ne hE x (by decide),
    smul_zero, add_zero]

/-- `(p E₁ + q E₂) E₂ = q E₂`. -/
theorem comb_mul_two (hE : IsCompletePVMSystem K E) (x : Setting) (p q : ℂ) :
    (p • E x 1 + q • E x 2) * E x 2 = q • E x 2 := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, pvm_mul_self hE, pvm_mul_ne hE x (by decide),
    smul_zero, zero_add]

/-- `(p E₁ + q E₂) E₀ = 0`. -/
theorem comb_mul_zero (hE : IsCompletePVMSystem K E) (x : Setting) (p q : ℂ) :
    (p • E x 1 + q • E x 2) * E x 0 = 0 := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, pvm_mul_ne hE x (by decide),
    pvm_mul_ne hE x (by decide), smul_zero, smul_zero, add_zero]

/-- `(p E₁ + q E₂)(r E₁ + s E₂) = (p r) E₁ + (q s) E₂`. -/
theorem comb_mul_comb (hE : IsCompletePVMSystem K E) (x : Setting) (p q r s : ℂ) :
    (p • E x 1 + q • E x 2) * (r • E x 1 + s • E x 2) = (p * r) • E x 1 + (q * s) • E x 2 := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, comb_mul_one hE, comb_mul_two hE, smul_smul,
    smul_smul, mul_comm r p, mul_comm s q]

/-- `p E₁ + q E₂` satisfies its cubic: `C (C - p)(C - q) = 0`. -/
theorem comb_cubic (hE : IsCompletePVMSystem K E) (x : Setting) (p q : ℂ) :
    (p • E x 1 + q • E x 2) * ((p • E x 1 + q • E x 2) - p • 1) *
      ((p • E x 1 + q • E x 2) - q • 1) = 0 := by
  set C := p • E x 1 + q • E x 2
  have hterm : ∀ i, C * (C - p • 1) * (C - q • 1) * E x i = 0 := by
    intro i
    have hsub : ∀ c : ℂ, ∀ Z : K →L[ℂ] K, ∀ l : ℂ, C * Z = l • Z →
        (C - c • 1) * Z = (l - c) • Z := fun c Z l h => by
      rw [sub_mul, h, smul_mul_assoc, one_mul, sub_smul]
    have hC : C * E x i = (![0, p, q] i) • E x i := by
      fin_cases i
      · simpa using comb_mul_zero hE x p q
      · simpa using comb_mul_one hE x p q
      · simpa using comb_mul_two hE x p q
    set l := ![0, p, q] i
    have hl : (l - q) * (l - p) * l = 0 := by
      fin_cases i <;> simp [l]
    calc C * (C - p • 1) * (C - q • 1) * E x i
        = C * ((C - p • 1) * ((C - q • 1) * E x i)) := by simp only [mul_assoc]
      _ = C * ((C - p • 1) * ((l - q) • E x i)) := by rw [hsub q _ _ hC]
      _ = (l - q) • (C * ((C - p • 1) * E x i)) := by rw [mul_smul_comm, mul_smul_comm]
      _ = (l - q) • (C * ((l - p) • E x i)) := by rw [hsub p _ _ hC]
      _ = (l - q) • ((l - p) • (l • E x i)) := by rw [mul_smul_comm, hC]
      _ = 0 := by rw [smul_smul, smul_smul, hl, zero_smul]
  calc C * (C - p • 1) * (C - q • 1)
      = C * (C - p • 1) * (C - q • 1) * ∑ i, E x i := by rw [hE.2.2 x, mul_one]
    _ = ∑ i, C * (C - p • 1) * (C - q • 1) * E x i := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => hterm i

theorem isSelfAdjoint_comb (hE : IsCompletePVMSystem K E) (x : Setting) (p q : ℝ) :
    IsSelfAdjoint ((p : ℂ) • E x 1 + (q : ℂ) • E x 2) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact ((hr p).smul (hE.1 x 1).isSelfAdjoint).add ((hr q).smul (hE.1 x 2).isSelfAdjoint)

end PVM

/-! ### The functor `T` and rescaling -/

/-- `E_{x,a} ↦ E_{x, 2 - a}`: swaps outcomes `0` and `2`. -/
def revPVM (E : Setting → Outcome → K →L[ℂ] K) : Setting → Outcome → K →L[ℂ] K :=
  fun x i => E x i.rev

theorem isCompletePVMSystem_revPVM {E : Setting → Outcome → K →L[ℂ] K}
    (hE : IsCompletePVMSystem K E) : IsCompletePVMSystem K (revPVM E) := by
  refine ⟨fun x i => hE.1 x i.rev, fun x i j h => hE.2.1 x i.rev j.rev ?_, fun x => ?_⟩
  · exact fun h' => h (Fin.rev_injective h')
  · rw [← hE.2.2 x]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

/-- The functor `T`: `A ↦ b - A`. -/
theorem IsFamily.reflect {E : Setting → Outcome → K →L[ℂ] K} {a b : Setting → ℝ} {γ : ℝ}
    (h : IsFamily E a b γ) :
    IsFamily (revPVM E) (fun x => b x - a x) b ((∑ x, b x) - γ) := by
  refine ⟨isCompletePVMSystem_revPVM h.pvm, fun x => sub_pos.mpr (h.lt x),
    fun x => by linarith [h.pos x], ?_⟩
  have hx : ∀ x, famOp (revPVM E) (fun x => b x - a x) b x =
      (b x : ℂ) • (1 : K →L[ℂ] K) - famOp E a b x := by
    intro x
    simp only [famOp, revPVM]
    have h1 : (1 : Outcome).rev = 1 := rfl
    have h2 : (2 : Outcome).rev = 0 := rfl
    rw [h1, h2, pvm_zero_eq h.pvm x]
    push_cast
    simp only [smul_sub, sub_smul]
    abel
  simp only [hx, Finset.sum_sub_distrib, h.sum, ← Finset.sum_smul]
  push_cast
  rw [sub_smul]

/-- Rescaling: `A ↦ c A` for `c > 0`. -/
theorem IsFamily.rescale {E : Setting → Outcome → K →L[ℂ] K} {a b : Setting → ℝ} {γ : ℝ}
    (h : IsFamily E a b γ) {c : ℝ} (hc : 0 < c) :
    IsFamily E (fun x => c * a x) (fun x => c * b x) (c * γ) := by
  refine ⟨h.pvm, fun x => mul_pos hc (h.pos x), fun x => mul_lt_mul_of_pos_left (h.lt x) hc, ?_⟩
  have hx : ∀ x, famOp E (fun x => c * a x) (fun x => c * b x) x = (c : ℂ) • famOp E a b x := by
    intro x; simp only [famOp]; push_cast; rw [smul_add, smul_smul, smul_smul]
  simp only [hx, ← Finset.smul_sum, h.sum, smul_smul]
  push_cast; rfl

theorem FamilyExists.reflect {a b : Setting → ℝ} {γ : ℝ} (h : FamilyExists a b γ) :
    FamilyExists (fun x => b x - a x) b ((∑ x, b x) - γ) := by
  obtain ⟨K, i1, i2, i3, i4, E, hE⟩ := h
  exact ⟨K, i1, i2, i3, i4, revPVM E, hE.reflect⟩

theorem FinFamilyExists.reflect {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ) :
    FinFamilyExists (fun x => b x - a x) b ((∑ x, b x) - γ) := by
  obtain ⟨K, i1, i2, i3, i4, i5, E, hE⟩ := h
  exact ⟨K, i1, i2, i3, i4, i5, revPVM E, hE.reflect⟩

theorem FamilyExists.rescale {a b : Setting → ℝ} {γ : ℝ} (h : FamilyExists a b γ) {c : ℝ}
    (hc : 0 < c) : FamilyExists (fun x => c * a x) (fun x => c * b x) (c * γ) := by
  obtain ⟨K, i1, i2, i3, i4, E, hE⟩ := h
  exact ⟨K, i1, i2, i3, i4, E, hE.rescale hc⟩

theorem FinFamilyExists.rescale {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ) {c : ℝ}
    (hc : 0 < c) : FinFamilyExists (fun x => c * a x) (fun x => c * b x) (c * γ) := by
  obtain ⟨K, i1, i2, i3, i4, i5, E, hE⟩ := h
  exact ⟨K, i1, i2, i3, i4, i5, E, hE.rescale hc⟩

/-! ### γ-triples are families -/

theorem isFamily_of_isGammaTriple {A : Setting → K →L[ℂ] K} {γ : ℝ} (h : IsGammaTriple A γ) :
    ∃ E : Setting → Outcome → K →L[ℂ] K, IsFamily E (fun _ => 1) (fun _ => 2) γ := by
  have hcub : ∀ x, A x * (A x - ((1 : ℝ) : ℂ) • 1) * (A x - ((2 : ℝ) : ℂ) • 1) = 0 := by
    intro x
    have e1 : ((1 : ℝ) : ℂ) • (1 : K →L[ℂ] K) = 1 := by rw [Complex.ofReal_one, one_smul]
    have e2 : ((2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) = 2 := by
      rw [Complex.ofReal_ofNat, two_smul, one_add_one_eq_two]
    rw [e1, e2]; exact h.2.1 x
  obtain ⟨E, hE, hA⟩ := exists_pvm_of_cubic A (fun _ => 1) (fun _ => 2) h.1 hcub
    (fun _ => one_ne_zero) (fun _ => two_ne_zero) (fun _ => by norm_num)
  refine ⟨E, hE, fun _ => one_pos, fun _ => one_lt_two, ?_⟩
  rw [← h.2.2]
  exact Finset.sum_congr rfl fun x _ => (hA x).symm

theorem FamilyExists.of_isGammaTriple {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] {A : Setting → K →L[ℂ] K} {γ : ℝ} (h : IsGammaTriple A γ) :
    FamilyExists (fun _ => 1) (fun _ => 2) γ := by
  obtain ⟨E, hE⟩ := isFamily_of_isGammaTriple h
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, E, hE⟩

end OQP34
