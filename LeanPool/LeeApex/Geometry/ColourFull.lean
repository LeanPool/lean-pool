/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.CoordDim
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Independence of polynomial evaluation functionals and colour-constraint ranks. -/

@[expose] public section

noncomputable section
namespace Thresholds.Colour

open Module Thresholds.Clean

variable {K X H : Type*} {d S L B w R : ℕ}

/-- Evaluation functionals at any sufficiently small distinct sample are independent. -/
def strong (K : Type*) [Field K] [AddCommGroup H] [Module K H]
    (v : X → Dual K H) (S : ℕ) (Y : Set X) : Prop :=
  ∀ n : ℕ, n ≤ S → ∀ t : Fin n → X, Function.Injective t → (∀ i, t i ∈ Y) →
    LinearIndependent K (fun i => v (t i))

/-- Evaluation at a point as a linear functional on the polynomial subspace. -/
def evaluation (K : Type*) [Field K] (U : Submodule K (Poly K L B))
    (x : Point K L B) : Dual K U :=
  (LinearMap.proj x).comp ((polyEval K L B).toLinearMap.comp U.subtype)

end Thresholds.Colour
end

noncomputable section
namespace Thresholds.Colour

open MvPolynomial Thresholds.Clean

variable {K : Type*} {S T : ℕ}

private def pointFn (x : Point K S 0) : Fin S ⊕ Fin 0 → K := Sum.elim x.1 x.2

private theorem pointFn_injective : Function.Injective (pointFn (K := K) (S := S)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun i => congrFun h (.inr i))

variable [Field K]

private theorem eval_full (x : Point K S 0) (f : polyT K S 0 T) :
    evaluation K (polyT K S 0 T) x f = eval (pointFn x) f.val :=
  polyEval_apply f.val x

theorem full_one (K : Type*) [Field K] (S T : ℕ) :
    ∃ a : ↥(polyT K S 0 T), ∀ x, evaluation K (polyT K S 0 T) x a = 1 := by
  refine ⟨⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, fun x => ?_⟩
  exact (eval_full x _).trans (map_one _)

private theorem separator {n : ℕ} (t : Fin n → Point K S 0) (ht : Function.Injective t)
    (hn : n ≤ T) (i : Fin n) :
    ∃ a : ↥(polyT K S 0 T), evaluation K (polyT K S 0 T) (t i) a ≠ 0 ∧
      ∀ j, j ≠ i → evaluation K (polyT K S 0 T) (t j) a = 0 := by
  have hex (j : Fin n) : ∃ f : Poly K S 0, f.totalDegree ≤ 1 ∧
      eval (pointFn (t i)) f ≠ 0 ∧ (j ≠ i → eval (pointFn (t j)) f = 0) := by
    by_cases h : j = i
    · exact ⟨1, by simp, by simp, fun h' => False.elim (h' h)⟩
    have hne : pointFn (t i) ≠ pointFn (t j) := fun he => h (ht (pointFn_injective he)).symm
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    refine ⟨X r - C (pointFn (t j) r), (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _),
      ?_, ?_⟩
    · simpa only [map_sub, eval_X, eval_C, sub_ne_zero] using hr
    · intro _
      rw [map_sub, eval_X, eval_C, sub_self]
  choose f hd hne hz using hex
  have hdeg : (∏ j, f j).totalDegree ≤ T := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h := Finset.sum_le_card_nsmul Finset.univ (fun j => (f j).totalDegree) 1 (fun j _ => hd j)
    exact h.trans (by simpa using hn)
  let a : ↥(polyT K S 0 T) := ⟨∏ j, f j, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have he (j) : evaluation K (polyT K S 0 T) (t j) a = ∏ r, eval (pointFn (t j)) (f r) :=
    (eval_full (t j) a).trans (map_prod (eval (pointFn (t j))) f Finset.univ)
  refine ⟨a, ?_, ?_⟩
  · rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  · intro j hj
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j hj)

theorem full_strong_degree (K : Type*) [Field K] {J : ℕ} (hT : J ≤ T) :
    strong K (evaluation K (polyT K S 0 T)) J Set.univ := by
  intro n hn t ht _
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨a, hi, hj⟩ := separator t ht (hn.trans hT) i
  have h := LinearMap.congr_fun hc a
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, mul_zero])
    (fun h => (h (Finset.mem_univ i)).elim)] at h
  exact (mul_eq_zero.mp h).resolve_right hi

end Thresholds.Colour
end
