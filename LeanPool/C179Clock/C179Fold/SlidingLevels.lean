/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.SlidingBoundary
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! DRE8 §4. From the common matrix-line recurrence deduce a single positive
complex level on the entire real middle pencil, in original matrix coordinates. -/

@[expose] public section

namespace A62U5.Verify
noncomputable section
open Submodule
open scoped ComplexConjugate

/-- Entrywise complexification of real two-by-two matrices as a real-linear map. -/
def complexify : Mat2 ℝ →ₗ[ℝ] Mat2 ℂ where
  toFun G i j := (G i j : ℂ)
  map_add' G H := by ext i j; exact Complex.ofReal_add _ _
  map_smul' r G := by ext i j; exact Complex.ofReal_mul _ _

@[simp] theorem complexify_apply (G : Mat2 ℝ) (i j : Fin 2) : complexify G i j = (G i j : ℂ) := rfl

theorem real_span_descent (U V W : Mat2 ℝ)
    (h : complexify W ∈ span ℂ {complexify U, complexify V}) :
    ∃ a b : ℝ, a • U + b • V = W := by
  obtain ⟨a,b,he⟩ := mem_span_pair.mp h
  refine ⟨a.re,b.re,?_⟩; ext i j
  have hh := congrArg (fun m : Mat2 ℂ => (m i j).re) he
  simpa [Complex.mul_re] using hh

/-- Finite chain of arbitrary length, with first two independent; M is the
same matrix for all steps, but the phases and the scale of its multiple vary.
The output functional is ambient and real-linear as needed for real pencils. -/
theorem phase_chain_level (G : ℕ → Mat2 ℝ) {M : Mat2 ℂ} {L K : ℕ}
    (hL : 0 < L) (hK : 0 < K) (h0 : G 0 ≠ 0)
    (hnp : ∀ a : ℝ, G 1 ≠ a • G 0)
    (h : ∀ k, k<L → ∃ z t : ℂ, z^K=1 ∧ t ≠ 0 ∧
          complexify (G (k+1))-z • complexify (G k)=t • M) :
    ∃ (f : Mat2 ℝ →ₗ[ℝ] ℂ) (T : ℝ), 0<T ∧ ∀ k, k≤L →
      Complex.normSq (f (G k))=T ∧ ∃ a b : ℝ, a • G 0 + b • G 1 = G k := by
  let U := complexify (G 0)
  let V := complexify (G 1)
  obtain ⟨z,t,_,ht,hd⟩ := h 0 hL
  have hU0 : U ≠ 0 := by
    intro hz; apply h0; ext i j
    have he := congrArg (fun m : Mat2 ℂ => (m i j).re) hz
    simpa [U] using he
  have hsep : U ∉ span ℂ {M} := by
    intro hm; obtain ⟨a,ha⟩ := mem_span_singleton.mp hm
    have hane : a ≠ 0 := by intro hz; exact hU0 (by simpa [hz] using ha.symm)
    have hM : M = a⁻¹ • U := by rw [←ha,inv_smul_smul₀ hane]
    have hV : V = (t*a⁻¹+z) • U := by
      change V-z • U=t • M at hd
      rw [hM,smul_smul] at hd
      rw [add_smul,←hd,sub_add_cancel]
    apply hnp (t*a⁻¹+z).re
    ext i j
    have hh := congrArg (fun m : Mat2 ℂ => (m i j).re) hV
    simpa [U,V,Complex.mul_re] using hh
  obtain ⟨φ,hφ,hmker⟩ := exists_le_ker_of_notMem hsep
  have hMφ : φ M = 0 := hmker (mem_span_singleton_self M)
  let P := span ℂ ({U,V} : Set (Mat2 ℂ))
  have hUP : U ∈ P := subset_span (by simp)
  have hVP : V ∈ P := subset_span (by simp)
  have hMP : M ∈ P := by
    have htm : t • M ∈ P := hd ▸ P.sub_mem hVP (P.smul_mem z hUP)
    simpa [ht] using P.smul_mem t⁻¹ htm
  let f := (φ.restrictScalars ℝ).comp complexify
  have htpos : 0 < Complex.normSq (φ U) := Complex.normSq_pos.mpr hφ
  refine ⟨f,Complex.normSq (φ U),htpos,?_⟩
  have claim (k : ℕ) (hk : k ≤ L) :
      Complex.normSq (φ (complexify (G k)))=Complex.normSq (φ U) ∧ complexify (G k) ∈ P := by
    induction k with
    | zero => exact ⟨rfl,hUP⟩
    | succ k ih =>
      obtain ⟨ih₁,ih₂⟩ := ih (by omega)
      obtain ⟨w,s,hw,_,hl⟩ := h k (by omega)
      have he := sub_eq_iff_eq_add.mp hl
      rw [he]
      have hn : Complex.normSq w=1 := by rw
        [Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hw hK.ne']; norm_num
      exact ⟨by simp [map_add,hMφ,Complex.normSq_mul,hn,ih₁],P.add_mem (P.smul_mem _ hMP)
        (P.smul_mem _ ih₂)⟩
  intro k hk
  obtain ⟨hlev,hmem⟩ := claim k hk
  exact ⟨hlev,real_span_descent _ _ _ hmem⟩

end


end A62U5.Verify
