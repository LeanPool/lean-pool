/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40TermWalk
public import LeanPool.C173.C173HierarchyWalkCounts
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Literal decorated Wick term weights and quotient numbering, for the
arbitrary finite same-parameter hierarchy, not the special static pair. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace C173.Hierarchy
open Call04 Call40

attribute [local instance] Classical.propDecidable

/-- A Wick row on the paired center/leg flag labels. Clock values and
transformed flags are not subjected to the identity quotient. -/
abbrev Row (c : ℕ) := List (Factor (Fin c × Bool) CovBasis)

private theorem quotientSurj {c : ℕ} (t : Row c) :
    Function.Surjective (Quot.mk (identityRel t)) := by
  intro q
  induction q using Quot.ind
  exact ⟨_,rfl⟩

noncomputable instance quotientFintype {c : ℕ} (t : Row c) : Fintype (Quot (identityRel t)) := by
  classical
  exact Fintype.ofSurjective (Quot.mk _) (by
    intro q
    induction q using Quot.ind
    exact ⟨_,rfl⟩)

/-- Exact number of surviving original-center classes, including centers
untouched by a retained positive walk. -/
def quotientCenterCount {c : ℕ} (t : Row c) : ℕ := Fintype.card (Quot (identityRel t))

/-- Numbering derived from the row's generating identity relation. -/
def quotientCenterEquiv {c : ℕ} (t : Row c) :
    Quot (identityRel t) ≃ Fin (quotientCenterCount t) := Fintype.equivFin _

/-- Quotient class number of an original center. -/
def quotientCenter {c : ℕ} (t : Row c) (i : Fin c) : Fin (quotientCenterCount t) :=
  quotientCenterEquiv t (Quot.mk _ i)

/-- Constructed pattern for the literal row. The number of arms counts
positive occurrences with multiplicity, never distinct pairs of labels. -/
def quotientDiagram {c : ℕ} (t : Row c) :
    Diagram (quotientCenterCount t) (positiveArms t).length :=
  termDiagram (quotientCenter t) t

/-- No width hypothesis is delegated to the caller per row. -/
theorem quotient_center_count_le {c : ℕ} (t : Row c) : quotientCenterCount t ≤ c := by
  unfold quotientCenterCount
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_surjective (Quot.mk (identityRel t)) (quotientSurj t)

private def siteEquiv {c : ℕ} (t : Row c) (U : Type) :
    (Fin (quotientCenterCount t) → U) ≃
      { f : Fin c → U // ∀ i j, identityRel t i j → f i = f j } :=
  let n := quotientCenterEquiv t
  let m : Matching _ _ := ⟨n,n.symm,n.left_inv,n.right_inv⟩
  let h := termCenterMatching (U := U) t m
  ⟨h.toFun,h.invFun,h.left,h.right⟩

private theorem siteEquiv_apply {c : ℕ} (t : Row c) (U : Type)
    (f : Fin (quotientCenterCount t) → U) (i : Fin c) :
    (siteEquiv t U f).val i = f (quotientCenter t i) := rfl

/-- Exact graph-only evaluation of a chosen covariance basis term, before
multiplication by its graph-independent interpolant coefficient. -/
def basisNat {c : ℕ} {U : Type} [Fintype U] (G : SimpleGraph U) [DecidableEq U]
    (site : Fin c → U) (a b : Fin c × Bool) : CovBasis → ℕ
  | .identity => if site a.1 = site b.1 then 1 else 0
  | .allOnes => 1
  | .walk k => armCard G k (site a.1) (site b.1)

/-- Product of the unweighted graph-basis entries of the given row. -/
def naturalValue {c : ℕ} {U : Type} [Fintype U] (G : SimpleGraph U)
    [DecidableEq U] (site : Fin c → U) : Row c → ℕ
  | [] => 1
  | .mean _ :: t => naturalValue G site t
  | .pair a b d :: t => basisNat G site a b d * naturalValue G site t

private def armsProduct {c : ℕ} {U : Type} [Fintype U] (G : SimpleGraph U)
    (site : Fin c → U) (t : Row c) : ℕ :=
  ((positiveArms t).map fun x ↦ armCard G x.2.2 (site x.1) (site x.2.1)).prod

private theorem idRel_walk_cons {c : ℕ} {a b : Fin c × Bool} {k : ℕ} {t : Row c} :
    identityRel (.pair a b (.walk k) :: t) = identityRel t := rfl

private theorem idRel_allOnes_cons {c : ℕ} {a b : Fin c × Bool} {t : Row c} :
    identityRel (.pair a b .allOnes :: t) = identityRel t := rfl

private theorem idRel_mean_cons {c : ℕ} {a : Fin c × Bool} {t : Row c} :
    identityRel (.mean a :: t) = identityRel t := rfl

private theorem idRel_identity_cons {c : ℕ} (a b : Fin c × Bool) (t : Row c)
    (i j : Fin c) :
    identityRel (.pair a b .identity :: t) i j ↔
      (i,j) = (a.1,b.1) ∨ identityRel t i j := by
  simp only [identityRel, identityPairs, List.filterMap_cons, List.mem_cons]

private theorem idRel_identity_cons_all {c : ℕ} {U : Type}
    (site : Fin c → U) (a b : Fin c × Bool) (t : Row c) :
    (∀ i j, identityRel (.pair a b .identity :: t) i j → site i = site j) ↔
      site a.1 = site b.1 ∧ (∀ i j, identityRel t i j → site i = site j) := by
  constructor
  · exact fun h ↦ ⟨h _ _ ((idRel_identity_cons a b t _ _).2 (Or.inl rfl)),
      fun i j hij ↦ h i j ((idRel_identity_cons a b t _ _).2 (Or.inr hij))⟩
  · rintro ⟨h₁,h₂⟩ i j hij
    rcases (idRel_identity_cons a b t i j).1 hij with h | h
    · have hi : i = a.1 := congrArg Prod.fst h
      have hj : j = b.1 := congrArg Prod.snd h
      rw [hi,hj]
      exact h₁
    · exact h₂ i j h

private theorem naturalValue_eq_conditional_arms {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) [DecidableEq U] (site : Fin c → U) (t : Row c) :
    naturalValue G site t =
      if ∀ i j, identityRel t i j → site i = site j then armsProduct G site t else 0 := by
  classical
  induction t with
  | nil =>
    have h : ∀ i j, identityRel ([] : Row c) i j → site i = site j := by
      simp only [identityRel, identityPairs, List.filterMap_nil, List.not_mem_nil,
        false_implies, implies_true]
    rw [naturalValue, ite_eq_left h]
    rfl
  | cons a t ih =>
    cases a with
    | mean a =>
      rw [naturalValue, ih, idRel_mean_cons]
      rfl
    | pair a b d =>
      cases d with
      | allOnes =>
        rw [naturalValue, basisNat, one_mul, ih, idRel_allOnes_cons]
        rfl
      | walk k =>
        rw [naturalValue,basisNat,ih,idRel_walk_cons]
        by_cases h : ∀ i j, identityRel t i j → site i = site j
        · simp only [ite_eq_left h, armsProduct, positiveArms, List.filterMap_cons,
            List.map_cons, List.prod_cons]
        · simp only [ite_eq_right h, mul_zero]
      | identity =>
        rw [naturalValue,basisNat,ih]
        by_cases ha : site a.1 = site b.1 <;>
          by_cases ht : ∀ i j, identityRel t i j → site i = site j <;>
          simp [idRel_identity_cons_all,ha,ht,armsProduct,positiveArms]

private theorem armsProduct_eq_fin_prod {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) (site : Fin c → U) (t : Row c) :
    armsProduct G site t =
      ∏ e : Fin (positiveArms t).length,
        armCard G ((positiveArms t).get e).2.2
          (site ((positiveArms t).get e).1) (site ((positiveArms t).get e).2.1) := by
  rw [← List.prod_ofFn]
  let g (a : Fin c × Fin c × ℕ) := armCard G a.2.2 (site a.1) (site a.2.1)
  change ((positiveArms t).map g).prod = (List.ofFn (g ∘ (positiveArms t).get)).prod
  rw [← List.map_ofFn, List.ofFn_get]

/-- No term-by-term site count is assumed: summing the literal graph factors
for an arbitrary generated row gives its actual quotient walk diagram count. -/
theorem naturalValue_site_sum_eq_walkCount {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) [DecidableEq U] (t : Row c) :
    (∑ site : Fin c → U, naturalValue G site t) = walkCount (quotientDiagram t) G.Adj := by
  classical
  simp only [naturalValue_eq_conditional_arms]
  rw [← Finset.sum_filter]
  let p (site : Fin c → U) := ∀ i j, identityRel t i j → site i = site j
  rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun _ ↦ by simp) (armsProduct G · t)]
  focus
    rw [walkCount_eq_site_arm_sum]
    symm
  apply Fintype.sum_equiv (siteEquiv t U)
  intro site
  rw [armsProduct_eq_fin_prod]
  apply Finset.prod_congr rfl
  intro e _
  simp only [quotientDiagram, termDiagram, siteEquiv_apply]

/-- The literal graph-independent coefficient of a generated decorated row. -/
def commonRowWeight {c : ℕ} (m : Fin c × Bool → ℝ)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) (t : Row c) : ℝ :=
  termValue m w t

/-- A decorated summand's physical covariance basis: a common coefficient
multiplying its actual graph basis entry. -/
def selectedRowCov {c : ℕ} {U : Type} [Fintype U] (G : SimpleGraph U)
    [DecidableEq U] (site : Fin c → U)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) (a b : Fin c × Bool)
    (d : CovBasis) : ℝ := w a b d * basisNat G site a b d

private theorem termValue_eq_commonWeight {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) [DecidableEq U] (site : Fin c → U)
    (m : Fin c × Bool → ℝ) (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ)
    (t : Row c) :
    termValue m (selectedRowCov G site w) t =
      commonRowWeight m w t * naturalValue G site t := by
  induction t with
  | nil => norm_num [termValue,commonRowWeight,naturalValue]
  | cons a t ih =>
    cases a <;> simp only [termValue,ih,commonRowWeight,naturalValue,selectedRowCov,Nat.cast_mul]
    all_goals ring

/-- The exact literal site's colored Wick summand, in original site and
occurrence order, equals its derived common weight times actual walk count. -/
theorem weighted_row_site_sum {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) [DecidableEq U] (m : Fin c × Bool → ℝ)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) (t : Row c) :
    (∑ site : Fin c → U, termValue m (selectedRowCov G site w) t) =
      commonRowWeight m w t * walkCount (quotientDiagram t) G.Adj := by
  simp only [termValue_eq_commonWeight, ← Finset.mul_sum, ← Nat.cast_sum,
    naturalValue_site_sum_eq_walkCount]

/-- The exact common polynomial covariance, in the linear basis I, J, and
positive matrix powers; list multiplicities are retained. -/
def polynomialCov {c : ℕ} {U : Type} [Fintype U] (G : SimpleGraph U)
    [DecidableEq U] [DecidableRel G.Adj] (site : Fin c → U)
    (terms : (Fin c × Bool) → (Fin c × Bool) → List CovBasis)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) (a b : Fin c × Bool) : ℝ :=
  ((terms a b).map fun
    | .identity => w a b .identity * (if site a.1 = site b.1 then 1 else 0)
    | .allOnes => w a b .allOnes
    | .walk k => w a b (.walk k) * (G.adjMatrix ℕ ^ (k+1)) (site a.1) (site b.1)).sum

private theorem polynomialCov_eq_selected_sum {c : ℕ} {U : Type} [Fintype U]
    (G : SimpleGraph U) [DecidableEq U] [DecidableRel G.Adj] (site : Fin c → U)
    (terms : (Fin c × Bool) → (Fin c × Bool) → List CovBasis)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ) (a b : Fin c × Bool) :
    polynomialCov G site terms w a b = ((terms a b).map (selectedRowCov G site w a b)).sum := by
  unfold polynomialCov
  congr 1
  apply List.map_congr_left
  intro d _
  cases d with
  | identity =>
    by_cases h : site a.1 = site b.1 <;> simp [selectedRowCov,basisNat,h]
  | allOnes => simp [selectedRowCov,basisNat]
  | walk k => simp [selectedRowCov,basisNat,armCard_eq_adjMatrix_pow]

private theorem sum_site_row_interchange {U : Type} [Fintype U] {c : ℕ}
    (l : List (Row c)) (f : (Fin c → U) → Row c → ℝ) :
    (∑ site : Fin c → U, (l.map (f site)).sum) =
      (l.map fun t ↦ ∑ site : Fin c → U, f site t).sum := by
  induction l with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Complete finite Wick cancellation for literal ordered occurrences at
arbitrary independent time/flag labels, after the common polynomial
covariance has been seated. The row coefficient and quotient numbering
are computed, not hypotheses. -/
theorem literal_polynomial_wick_cancel {c w0 : ℕ} {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (G : SimpleGraph U) (H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ha : Agree G.Adj H.Adj w0) (hw : 2 ≤ w0) (hc : c ≤ w0 + 1)
    (m : Fin c × Bool → ℝ)
    (terms : (Fin c × Bool) → (Fin c × Bool) → List CovBasis)
    (w : (Fin c × Bool) → (Fin c × Bool) → CovBasis → ℝ)
    (xs : List (Fin c × Bool)) :
    (∑ site : Fin c → U, Call17.wickFuel m (polynomialCov G site terms w) xs.length xs) =
      ∑ site : Fin c → V, Call17.wickFuel m (polynomialCov H site terms w) xs.length xs := by
  classical
  have g : Simple G.Adj := ⟨fun _ _ h ↦ G.symm.symm _ _ h, fun x ↦ G.loopless.irrefl x⟩
  have h : Simple H.Adj := ⟨fun _ _ h ↦ H.symm.symm _ _ h, fun x ↦ H.loopless.irrefl x⟩
  have hwG (site : Fin c → U) :
      Call17.wickFuel m (polynomialCov G site terms w) xs.length xs =
        ((wickTerms terms xs.length xs).map (termValue m (selectedRowCov G site w))).sum := by
    have he : polynomialCov G site terms w =
        fun a b ↦ ((terms a b).map (selectedRowCov G site w a b)).sum :=
      funext fun a ↦ funext fun b ↦ polynomialCov_eq_selected_sum G site terms w a b
    rw [he]
    exact (wickTerms_value terms m (selectedRowCov G site w) xs.length xs).symm
  have hwH (site : Fin c → V) :
      Call17.wickFuel m (polynomialCov H site terms w) xs.length xs =
        ((wickTerms terms xs.length xs).map (termValue m (selectedRowCov H site w))).sum := by
    have he : polynomialCov H site terms w =
        fun a b ↦ ((terms a b).map (selectedRowCov H site w a b)).sum :=
      funext fun a ↦ funext fun b ↦ polynomialCov_eq_selected_sum H site terms w a b
    rw [he]
    exact (wickTerms_value terms m (selectedRowCov H site w) xs.length xs).symm
  simp_rw [hwG, hwH, sum_site_row_interchange, weighted_row_site_sum]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [walk_contraction_cancel (quotientDiagram t) G.Adj H.Adj g h ha hw
    ((quotient_center_count_le t).trans hc)]

end C173.Hierarchy
