/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Coxeter
public import LeanPool.OQP34.ThreeProjections
public import LeanPool.OQP34.Extraction

/-!
# γ-triples have rational sum

* `OQP34.IsFamily.proj_two_eq_zero`: in a family with sum `γ < b x`, `E_{x,2} = 0`.
* `OQP34.FamilyExists.ginv`: the step `g⁻¹ = (rescale) ∘ T ∘ S ∘ T ∘ S` takes a γ-triple with
  sum `y > 2` to one with sum `(4y - 9)/(y - 2)`.
* `OQP34.FamilyExists.rational`: a γ-triple on a nonzero space has `γ` rational (Lemma 5 of the
  written proof).
* `OQP34.gammaSet_cqc_rational`: `Γ(C_qc) ⊆ ℚ` (Lemma 6).

Suppose `γ` is irrational. If `γ > 3`, first reflect to `6 - γ < 3`. Below `3`, descend on
`t = 1/(3 - γ)`: while `2 < γ < 3`, each `g⁻¹` lowers `t` by `1` and keeps `γ` irrational. Once
`γ < 2` the family is three projections, and Lemma 4 makes `γ` rational. No positivity bound on
`γ` is needed, since Lemma 4 covers every real `γ`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

section Bound

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem re_inner_proj_self {P : K →L[ℂ] K} (hP : IsStarProjection P) (v : K) :
    (⟪P v, v⟫_ℂ).re = ‖P v‖ ^ 2 := by
  have h : ⟪P v, v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
    calc ⟪P v, v⟫_ℂ = ⟪P (P v), v⟫_ℂ := by
            rw [show P (P v) = (P * P) v from rfl, hP.isIdempotentElem.eq]
      _ = ⟪P.adjoint (P v), v⟫_ℂ := by rw [hP.isSelfAdjoint.adjoint_eq]
      _ = ⟪P v, P v⟫_ℂ := P.adjoint_inner_left v (P v)
  rw [h, inner_self_eq_norm_sq_to_K]; simp [sq]

theorem re_inner_famOp {E : Setting → Outcome → K →L[ℂ] K} (hE : IsCompletePVMSystem K E)
    (a b : Setting → ℝ) (x : Setting) (v : K) :
    (⟪famOp E a b x v, v⟫_ℂ).re = a x * ‖E x 1 v‖ ^ 2 + b x * ‖E x 2 v‖ ^ 2 := by
  simp only [famOp, add_apply, smul_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul, re_inner_proj_self (hE.1 x 1),
    re_inner_proj_self (hE.1 x 2)]

/-- In a family with sum `γ < b x`, the projection `E_{x,2}` vanishes. -/
theorem IsFamily.proj_two_eq_zero {E : Setting → Outcome → K →L[ℂ] K} {a b : Setting → ℝ}
    {γ : ℝ} (h : IsFamily E a b γ) (x : Setting) (hγ : γ < b x) : E x 2 = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  set v := E x 2 w with hvdef
  have hv2 : E x 2 v = v := by
    rw [hvdef, show E x 2 (E x 2 w) = (E x 2 * E x 2) w from rfl, pvm_mul_self h.pvm]
  have hv1 : E x 1 v = 0 := by
    rw [hvdef, show E x 1 (E x 2 w) = (E x 1 * E x 2) w from rfl,
      pvm_mul_ne h.pvm x (by decide)]
    rfl
  have hnn : ∀ y, 0 ≤ (⟪famOp E a b y v, v⟫_ℂ).re := by
    intro y
    rw [re_inner_famOp h.pvm]
    have ha := (h.pos y).le
    have hb := (h.pos y).le.trans (h.lt y).le
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  have hx : (⟪famOp E a b x v, v⟫_ℂ).re = b x * ‖v‖ ^ 2 := by
    rw [re_inner_famOp h.pvm, hv1, hv2]; simp
  have hsum : (⟪(∑ y, famOp E a b y) v, v⟫_ℂ).re = γ * ‖v‖ ^ 2 := by
    rw [h.sum, smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul, re_inner_self_eq_norm_sq' v]
  have hge : b x * ‖v‖ ^ 2 ≤ γ * ‖v‖ ^ 2 := by
    rw [← hx, ← hsum, sum_apply, sum_inner, Complex.re_sum]
    exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
  have hsq : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  simpa using norm_eq_zero.mp this

end Bound

/-! ### The base case and the step `g⁻¹` -/

/-- A γ-triple with `γ < 2` is three projections, so `γ ∈ {0, 1, 3/2, 2, 3}`. -/
theorem FamilyExists.mem_of_lt_two {γ : ℝ} (h : FamilyExists (fun _ => 1) (fun _ => 2) γ)
    (hγ : γ < 2) : γ = 0 ∨ γ = 1 ∨ γ = 3 / 2 ∨ γ = 2 ∨ γ = 3 := by
  obtain ⟨K, _, _, _, _, E, hE⟩ := h
  have h2 : ∀ x, E x 2 = 0 := fun x => hE.proj_two_eq_zero x hγ
  refine three_projections_sum (P := fun x => E x 1) (fun x => hE.pvm.1 x 1) ?_
  rw [← hE.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [famOp, h2]

/-- The step `g⁻¹`: apply `S`, `T`, `S`, `T`, then rescale by `1/(y - 2)`. -/
theorem FamilyExists.ginv {y : ℝ} (h : FamilyExists (fun _ => 1) (fun _ => 2) y) (hy : 2 < y) :
    FamilyExists (fun _ => 1) (fun _ => 2) ((4 * y - 9) / (y - 2)) := by
  have hy2 : y - 2 ≠ 0 := by linarith
  have h1 := h.coxeter (fun _ => hy)
  have h2 : FamilyExists (fun _ => 1) (fun _ => y - 1) (2 * y - 3) :=
    h1.reflect.congr (fun _ => by ring) (fun _ => rfl) (by rw [Fin.sum_univ_three]; ring)
  have h3 : FamilyExists (fun _ => y - 2) (fun _ => 2 * y - 4) (2 * y - 3) :=
    (h2.coxeter (fun _ => by linarith)).congr (fun _ => by ring) (fun _ => by ring) rfl
  have h4 : FamilyExists (fun _ => y - 2) (fun _ => 2 * y - 4) (4 * y - 9) :=
    h3.reflect.congr (fun _ => by ring) (fun _ => rfl) (by rw [Fin.sum_univ_three]; ring)
  refine (h4.rescale (c := (y - 2)⁻¹) (inv_pos.mpr (by linarith))).congr
    (fun _ => inv_mul_cancel₀ hy2) (fun _ => ?_) (inv_mul_eq_div _ _)
  field_simp; ring

/-! ### Rationality -/

theorem FamilyExists.not_irrational_aux (n : ℕ) :
    ∀ γ : ℝ, γ < 3 → (3 - γ)⁻¹ < n → Irrational γ →
      ¬FamilyExists (fun _ => 1) (fun _ => 2) γ := by
  induction n with
  | zero =>
    intro γ h3 hn _ _
    have : 0 < (3 - γ)⁻¹ := inv_pos.mpr (by linarith)
    simp only [Nat.cast_zero] at hn
    linarith
  | succ n ih =>
    intro γ h3 hn hirr h
    rcases lt_trichotomy γ 2 with h2 | h2 | h2
    · rcases h.mem_of_lt_two h2 with e | e | e | e | e <;> subst e
      · exact hirr ⟨0, by norm_num⟩
      · exact hirr ⟨1, by norm_num⟩
      · exact hirr ⟨3 / 2, by norm_num⟩
      · exact hirr ⟨2, by norm_num⟩
      · exact hirr ⟨3, by norm_num⟩
    · exact hirr ⟨2, by rw [h2]; norm_num⟩
    · have hpos : 0 < γ - 2 := by linarith
      have hne : γ - 2 ≠ 0 := hpos.ne'
      have h3pos : 0 < 3 - γ := by linarith
      have h3ne : 3 - γ ≠ 0 := h3pos.ne'
      have e3 : 3 - (4 * γ - 9) / (γ - 2) = (3 - γ) / (γ - 2) := by field_simp; ring
      refine ih ((4 * γ - 9) / (γ - 2)) ?_ ?_ ?_ (h.ginv h2)
      · have : 0 < 3 - (4 * γ - 9) / (γ - 2) := by rw [e3]; exact div_pos h3pos hpos
        linarith
      · rw [e3, inv_div]
        have e : (γ - 2) / (3 - γ) = (3 - γ)⁻¹ - 1 := by field_simp; ring
        rw [e]; push_cast at hn; linarith
      · have e : (4 * γ - 9) / (γ - 2) = ((4 : ℕ) : ℝ) - (γ - ((2 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        rw [e]; exact ((hirr.sub_natCast 2).inv).natCast_sub 4

/-- Lemma 5: if a γ-triple exists on a nonzero Hilbert space, `γ` is rational. -/
theorem FamilyExists.rational {γ : ℝ} (h : FamilyExists (fun _ => 1) (fun _ => 2) γ) :
    ∃ q : ℚ, γ = q := by
  by_contra hq
  have hirr : Irrational γ := fun ⟨q, hq'⟩ => hq ⟨q, hq'.symm⟩
  have key : ∀ γ : ℝ, γ < 3 → Irrational γ → ¬FamilyExists (fun _ => 1) (fun _ => 2) γ :=
    fun γ h3 hi => FamilyExists.not_irrational_aux (⌊(3 - γ)⁻¹⌋₊ + 1) γ h3
      (by push_cast; exact Nat.lt_floor_add_one _) hi
  rcases lt_trichotomy γ 3 with h3 | h3 | h3
  · exact key γ h3 hirr h
  · exact hirr ⟨3, by rw [h3]; norm_num⟩
  · have h' : FamilyExists (fun _ => 1) (fun _ => 2) (6 - γ) :=
      h.reflect.congr (fun _ => by norm_num) (fun _ => rfl) (by rw [Fin.sum_univ_three]; ring)
    have hi : Irrational (6 - γ) := by
      have := hirr.natCast_sub 6
      push_cast at this
      exact this
    exact key (6 - γ) (by linarith) hi h'

theorem IsGammaTriple.rational {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] {A : Setting → K →L[ℂ] K} {γ : ℝ}
    (h : IsGammaTriple A γ) : ∃ q : ℚ, γ = q :=
  (FamilyExists.of_isGammaTriple h).rational

/-- Lemma 6: `Γ(C_qc) ⊆ ℚ`. -/
theorem gammaSet_cqc_rational {γ : ℝ}
    (hγ : γ ∈ gammaSet (CommutingOperatorCorrelations Setting Setting Outcome Outcome)) :
    ∃ q : ℚ, γ = q := by
  obtain ⟨K, _, _, _, _, A, hA⟩ := exists_gammaTriple_of_mem_gammaSet_cqc hγ
  exact hA.rational

end OQP34
