/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.FourierCoefficientDuality
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Minors -/

@[expose] public section
noncomputable section

open Function Polynomial Finset
open scoped Matrix
namespace C182Aperture

open U22V

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Cards (I : Type*) [Fintype I] (k : ℕ) :=
  ↥((Finset.univ : Finset I).powersetCard k)

private def toTuple {k : ℕ} (z : Σ s : Cards I k, Fin k ≃ (s.val : Finset I)) :
    Fin k ↪ I :=
  z.2.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private def orderedSubsets (I : Type*) [Fintype I] (k : ℕ) :
    (Σ s : Cards I k, Fin k ≃ (s.val : Finset I)) ≃ (Fin k ↪ I) := by
  refine Equiv.ofBijective toTuple ⟨?_,?_⟩
  · rintro ⟨s,e⟩ ⟨t,f⟩ h
    have he (i : Fin k) : (e i : I) = (f i : I) :=
      congrArg (fun u : Fin k ↪ I => u i) h
    have same : s = t := by
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        have h' : (f i : I) = x := (he i).symm.trans (congrArg Subtype.val hi)
        rw [← h']
        exact (f i).property
      · intro hx
        obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
        have h' : (e i : I) = x := (he i).trans (congrArg Subtype.val hi)
        rw [← h']
        exact (e i).property
    subst t
    congr 1
    ext i
    exact he i
  · intro u
    let s := (Finset.univ : Finset (Fin k)).map u
    have hs : s ∈ (Finset.univ : Finset I).powersetCard k := by
      rw [Finset.mem_powersetCard, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact ⟨subset_univ _,rfl⟩
    let f (i : Fin k) : s := ⟨u i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _,rfl⟩⟩
    have hf : Bijective f := by
      constructor
      · exact fun _ _ h => u.injective (congrArg Subtype.val h)
      · intro i
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp i.property
        exact ⟨j,Subtype.ext hj⟩
    exact ⟨⟨⟨s,hs⟩, Equiv.ofBijective f hf⟩, Embedding.ext fun _ => rfl⟩

private def embeddingEquivInjective {k : ℕ} :
    (Fin k ↪ I) ≃ { f : Fin k → I // Injective f } where
  toFun u := ⟨u,u.injective⟩
  invFun u := ⟨u.val,u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] in
private theorem tuple_det_zero {k : ℕ} (M : Matrix I I ℂ) (u : Fin k → I)
    (hu : ¬ Injective u) : sampleDet M u = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hu
  obtain ⟨i,j,h,hn⟩ := hu
  apply Matrix.det_zero_of_row_eq hn
  funext l
  exact congrArg (fun z => M z (u l)) h

theorem tuple_sum_minor {k : ℕ} (M : Matrix I I ℂ) :
    (∑ u : Fin k → I, (sampleDet M u).re) =
      (k.factorial : ℝ) * ∑ s ∈ (Finset.univ : Finset I).powersetCard k,
        (M.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det.re := by
  classical
  let f (u : Fin k → I) := (sampleDet M u).re
  have hf : (∑ u : Fin k → I, f u) = ∑ u : {g : Fin k → I // Injective g}, f u.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Fin k → I => Injective u) f]
    have hn : (∑ u : {g : Fin k → I // ¬ Injective g}, f u.val) = 0 :=
      Finset.sum_eq_zero fun u _ => by simp [f, tuple_det_zero M u.val u.property]
    rw [hn,add_zero]
  rw [show (∑ u : Fin k → I, (sampleDet M u).re) = ∑ u : Fin k → I, f u from rfl, hf,
    ← (embeddingEquivInjective (I := I) (k := k)).sum_comp (fun u => f u.val)]
  change (∑ u : Fin k ↪ I, f u) = _
  rw [← (orderedSubsets I k).sum_comp (fun u : Fin k ↪ I => f u),
    Fintype.sum_sigma, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro s _
  have hc : Fintype.card (s.val : Type _) = k := by
    simpa using (Finset.mem_powersetCard.mp s.property).2
  let e : Fin k ≃ (s.val : Type _) := Fintype.equivOfCardEq (by simp [hc])
  have count : Fintype.card (Fin k ≃ (s.val : Type _)) = k.factorial := by
    simp [Fintype.card_equiv e]
  have hterm (u : Fin k ≃ (s.val : Type _)) :
      f ((orderedSubsets I k) ⟨s,u⟩ : Fin k ↪ I) =
          (M.submatrix (Subtype.val : s.val → I) (Subtype.val : s.val → I)).det.re := by
    exact congrArg Complex.re
      (Matrix.det_submatrix_equiv_self u (M.submatrix Subtype.val Subtype.val))
  simp_rw [hterm]
  simp [count, nsmul_eq_mul]

/-- Exact finite eigenvalue-independent determinant evaluation: no need for a
general Fredholm determinant or infinite principal-minor theorem. -/
theorem alternating_minor_sum_eval (M : Matrix I I ℂ) :
    (∑' k : ℕ, (-1 : ℝ)^k * ((∑ u : Fin k → I, (sampleDet M u).re) / k.factorial)) =
      ((1 - M).det).re := by
  classical
  let P : ℂ[X] := Matrix.det (1 + (Polynomial.X : ℂ[X]) • M.map Polynomial.C)
  let c (k : ℕ) := ∑ s ∈ (Finset.univ : Finset I).powersetCard k,
    (M.submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det
  have hcoeff (k : ℕ) : P.coeff k = c k := Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
  have hdeg : P.natDegree < Fintype.card I + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [hcoeff]
    unfold c
    rw [Finset.powersetCard_eq_empty.mpr]
    · exact Finset.sum_empty
    · simpa using hm
  have heval : P.eval (-1) = ((1 - M).det) := by
    unfold P
    rw [← Polynomial.coe_evalRingHom,RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, map_add]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij,sub_eq_add_neg]
  simp_rw [tuple_sum_minor]
  simp_rw [← Complex.re_sum]
  simp_rw [show ∀ k, (∑ s ∈ (Finset.univ : Finset I).powersetCard k,
      (M.submatrix (Subtype.val : s → I) (Subtype.val : s →
      I)).det) = P.coeff k from fun k => (hcoeff k).symm]
  have hcancel (k : ℕ) : (k.factorial : ℝ) * (P.coeff k).re / k.factorial = (P.coeff k).re :=
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)
  simp_rw [hcancel]
  rw [tsum_eq_sum (s := Finset.range (Fintype.card I + 1))]
  · rw [← heval, Polynomial.eval_eq_sum_range' hdeg]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  · intro k hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Nat.lt_succ_iff.mp hdeg).trans_lt
      (Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))))),
      Complex.zero_re, mul_zero]

end C182Aperture
