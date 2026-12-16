/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec112bFiniteBaseDataPairs.Setup

/-!
# Restriction of low lists to subtrees

Inherited chart labels and the behavior of their coefficients and birth cells.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-- Two dyadic cells containing a common cell are nested. -/
theorem dyadicGridCell_nested_of_common (G : RealDyadicGrid) {I A B : ℤ × ℤ}
    (hA : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G A.1 A.2)
    (hB : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G B.1 B.2) :
    dyadicGridCell G A.1 A.2 ⊆ dyadicGridCell G B.1 B.2 ∨
      dyadicGridCell G B.1 B.2 ⊆ dyadicGridCell G A.1 A.2 := by
  have hx := dyadicGridCell_left_mem G I.1 I.2
  rcases le_total A.1 B.1 with h | h
  · rcases dyadicGridCell_nested_or_disjoint_of_le G h A.2 B.2 with hd | hs
    · exact absurd (Set.disjoint_left.mp hd (hA hx)) (not_not.mpr (hB hx))
    · exact Or.inr hs
  · rcases dyadicGridCell_nested_or_disjoint_of_le G h B.2 A.2 with hd | hs
    · exact absurd (Set.disjoint_left.mp hd (hB hx)) (not_not.mpr (hA hx))
    · exact Or.inl hs

namespace LowList
variable {G : RealDyadicGrid} {J : ℤ × ℤ} {N : ℕ} {R : ℤ × ℤ} {c₀ : ℕ} {H : ℝ}
  (X : LowList G J N R c₀ H)

/-- A label is inherited by the subroot `K` when it is available below `K` but born strictly
above. -/
def Inh (K : ℤ × ℤ) (l : X.Λ) : Prop :=
  ∃ I, X.avail I l ∧ dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2 ∧
    ¬ dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2

open scoped Classical in
/-- The original birth of an inherited label. -/
noncomputable def inhBirth (K : ℤ × ℤ) (l : X.Λ) : ℤ × ℤ :=
  if h : X.Inh K l then X.birth (Classical.choose h) l else K

open scoped Classical in
/-- The chart of the restriction: inherited labels keep the chart of their original birth. -/
noncomputable def restrictChart (K c : ℤ × ℤ) (l : X.Λ) : Σ d, QuadraticChartData d :=
  if c = K ∧ X.Inh K l then ⟨_, X.chart (X.inhBirth K l) l⟩ else ⟨_, X.chart c l⟩

theorem restrictChart_good (K c : ℤ × ℤ) (l : X.Λ) :
    1 ≤ (X.restrictChart K c l).1 ∧ QuadraticChartComplexity c₀ H (X.restrictChart K c l).2 ∧
      IsBoundedQuadraticChart (X.restrictChart K c l).2 := by
  by_cases h : c = K ∧ X.Inh K l
  · have e : X.restrictChart K c l = ⟨_, X.chart (X.inhBirth K l) l⟩ := by
      unfold restrictChart; simp only [h, and_self, ↓reduceIte]
    rw [e]; exact ⟨X.one_le_dim _ l, X.complexity _ l, X.bounded _ l⟩
  · have e : X.restrictChart K c l = ⟨_, X.chart c l⟩ := by
      unfold restrictChart; simp only [h, ↓reduceIte]
    rw [e]; exact ⟨X.one_le_dim _ l, X.complexity _ l, X.bounded _ l⟩

/-- Every available cell lies below the subroot or its birth contains it. -/
theorem birth_of_inh {K I : ℤ × ℤ} {l : X.Λ} (hav : X.avail I l)
    (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2)
    (hb : ¬ dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2) :
    dyadicGridCell G K.1 K.2 ⊆ dyadicGridCell G (X.birth I l).1 (X.birth I l).2 :=
  ((dyadicGridCell_nested_of_common G hIK (X.birth_spec I l hav).1).resolve_right hb)

theorem inhBirth_eq {K I : ℤ × ℤ} {l : X.Λ} (hav : X.avail I l)
    (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2)
    (hb : ¬ dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2) :
    X.inhBirth K l = X.birth I l := by
  have hinh : X.Inh K l := ⟨I, hav, hIK, hb⟩
  unfold inhBirth
  simp only [hinh, ↓reduceDIte]
  obtain ⟨hav', hI'K, hb'⟩ := Classical.choose_spec hinh
  have h1 := X.birth_of_inh hav' hI'K hb'
  have h2 := X.birth_of_inh hav hIK hb
  refine X.birth_canon' _ _ l hav' hav fun hd => ?_
  have hx := dyadicGridCell_left_mem G K.1 K.2
  exact Set.disjoint_left.mp hd (h1 hx) (h2 hx)

open scoped Classical in
/-- Restriction of a low list to a subroot `K`: coefficients below `K`, and labels inherited from
above `K` are treated as born at `K` (blueprint prop:base, line 1628). -/
noncomputable def restrict (K : ℤ × ℤ) (hK : K ∈ dyadicFiniteTree G J N) :
    LowList G J N K c₀ H where
  Λ := X.Λ
  coef := fun I l => if dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2 then X.coef I l else 0
  coef_le := fun I l => by
    split_ifs
    · exact X.coef_le I l
    · simp
  avail := fun I l => X.avail I l ∧ dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2
  coef_avail := fun I l h => by
    split_ifs at h with hI
    · exact ⟨X.coef_avail I l h, hI⟩
    · exact absurd rfl h
  avail_mono := fun c d l hc hd hcd h => ⟨X.avail_mono c d l hc hd hcd h.1, hcd.trans h.2⟩
  birth := fun I l => if dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆
    dyadicGridCell G K.1 K.2 then X.birth I l else K
  dim := fun c l => (X.restrictChart K c l).1
  chart := fun c l => (X.restrictChart K c l).2
  birth_spec := fun I l h => by
    split_ifs with hb
    · exact ⟨(X.birth_spec I l h.1).1, (X.birth_spec I l h.1).2.1, hb⟩
    · exact ⟨h.2, hK, subset_rfl⟩
  avail_birth := fun I l h => by
    split_ifs with hb
    · exact ⟨X.avail_birth I l h.1, hb⟩
    · refine ⟨?_, subset_rfl⟩
      have hsub := X.birth_of_inh h.1 h.2 hb
      exact X.avail_mono K _ l hK (X.birth_spec I l h.1).2.1 hsub (X.avail_birth I l h.1)
  birth_canon' := fun I₁ I₂ l h₁ h₂ hnd => by
    have hx := dyadicGridCell_left_mem G K.1 K.2
    split_ifs at hnd ⊢ with hb₁ hb₂ hb₂
    · exact X.birth_canon' I₁ I₂ l h₁.1 h₂.1 hnd
    · exfalso
      have hK2 := X.birth_of_inh h₂.1 h₂.2 hb₂
      have := X.birth_canon' I₁ I₂ l h₁.1 h₂.1 fun hd =>
        Set.disjoint_left.mp hd ((X.birth_spec I₁ l h₁.1).1 (dyadicGridCell_left_mem G _ _))
          (hK2 (h₁.2 (dyadicGridCell_left_mem G _ _)))
      exact hb₂ (this ▸ hb₁)
    · exfalso
      have hK1 := X.birth_of_inh h₁.1 h₁.2 hb₁
      have := X.birth_canon' I₁ I₂ l h₁.1 h₂.1 fun hd =>
        Set.disjoint_left.mp hd (hK1 (h₂.2 (dyadicGridCell_left_mem G _ _)))
          ((X.birth_spec I₂ l h₂.1).1 (dyadicGridCell_left_mem G _ _))
      exact hb₁ (this ▸ hb₂)
    · rfl
  one_le_dim := fun c l => (X.restrictChart_good K c l).1
  complexity := fun c l => (X.restrictChart_good K c l).2.1
  bounded := fun c l => (X.restrictChart_good K c l).2.2

theorem restrict_atom (K : ℤ × ℤ) (hK : K ∈ dyadicFiniteTree G J N) {I : ℤ × ℤ} {l : X.Λ}
    (hav : X.avail I l) (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2) :
    (X.restrict K hK).atom I l = X.atom I l := by
  unfold atom
  by_cases hb : dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2
  · have hbirth : (X.restrict K hK).birth I l = X.birth I l := by
      simp only [restrict, hb, ↓reduceIte]
    have hn : ¬ (X.birth I l = K ∧ X.Inh K l) := by
      rintro ⟨hbK, I', hav', hI'K, hb'⟩
      have h1 := X.birth_of_inh hav' hI'K hb'
      have := X.birth_canon' I I' l hav hav' fun hd => by
        have hx := dyadicGridCell_left_mem G K.1 K.2
        rw [hbK] at hd
        exact Set.disjoint_left.mp hd hx (h1 hx)
      exact hb' (this ▸ hb)
    have hchart : X.restrictChart K (X.birth I l) l = ⟨_, X.chart (X.birth I l) l⟩ := by
      unfold restrictChart; simp only [hn, ↓reduceIte]
    rw [hbirth]
    change quadraticChartAtom (X.restrictChart K (X.birth I l) l).2 = _
    rw [hchart]
  · have hinh : X.Inh K l := ⟨I, hav, hIK, hb⟩
    have hbirth : (X.restrict K hK).birth I l = K := by
      simp only [restrict, hb, ↓reduceIte]
    have hchart : X.restrictChart K K l = ⟨_, X.chart (X.inhBirth K l) l⟩ := by
      unfold restrictChart; simp only [hinh, and_self, ↓reduceIte]
    rw [hbirth]
    change quadraticChartAtom (X.restrictChart K K l).2 = _
    rw [hchart, X.inhBirth_eq hav hIK hb]

theorem restrict_val (K : ℤ × ℤ) (hK : K ∈ dyadicFiniteTree G J N) {I : ℤ × ℤ}
    (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2) (y : ℝ) :
    (X.restrict K hK).val I y = X.val I y := by
  unfold val
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc' : (X.restrict K hK).coef I l = X.coef I l := by simp only [restrict, hIK, ↓reduceIte]
  rw [hc']
  by_cases hc : X.coef I l = 0
  · rw [hc, zero_mul, zero_mul]
  · rw [X.restrict_atom K hK (X.coef_avail I l hc) hIK]

theorem restrict_birth_sub (K : ℤ × ℤ) (hK : K ∈ dyadicFiniteTree G J N) {I : ℤ × ℤ} {l : X.Λ}
    (hav : X.avail I l) (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2) :
    dyadicGridCell G ((X.restrict K hK).birth I l).1 ((X.restrict K hK).birth I l).2 ⊆
      dyadicGridCell G (X.birth I l).1 (X.birth I l).2 := by
  by_cases hb : dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2
  · have hbirth : (X.restrict K hK).birth I l = X.birth I l := by
      simp only [restrict, hb, ↓reduceIte]
    rw [hbirth]
  · have hbirth : (X.restrict K hK).birth I l = K := by
      simp only [restrict, hb, ↓reduceIte]
    rw [hbirth]
    exact X.birth_of_inh hav hIK hb

theorem restrict_chart_sigma (K : ℤ × ℤ) (hK : K ∈ dyadicFiniteTree G J N) {I : ℤ × ℤ}
    {l : X.Λ} (hav : X.avail I l) (hIK : dyadicGridCell G I.1 I.2 ⊆ dyadicGridCell G K.1 K.2) :
    (⟨_, (X.restrict K hK).chart ((X.restrict K hK).birth I l) l⟩ : Σ d, QuadraticChartData d) =
      ⟨_, X.chart (X.birth I l) l⟩ := by
  by_cases hb : dyadicGridCell G (X.birth I l).1 (X.birth I l).2 ⊆ dyadicGridCell G K.1 K.2
  · have hbirth : (X.restrict K hK).birth I l = X.birth I l := by
      simp only [restrict, hb, ↓reduceIte]
    have hn : ¬ (X.birth I l = K ∧ X.Inh K l) := by
      rintro ⟨hbK, I', hav', hI'K, hb'⟩
      have h1 := X.birth_of_inh hav' hI'K hb'
      have := X.birth_canon' I I' l hav hav' fun hd => by
        have hx := dyadicGridCell_left_mem G K.1 K.2
        rw [hbK] at hd
        exact Set.disjoint_left.mp hd hx (h1 hx)
      exact hb' (this ▸ hb)
    have hchart : X.restrictChart K (X.birth I l) l = ⟨_, X.chart (X.birth I l) l⟩ := by
      unfold restrictChart; simp only [hn, ↓reduceIte]
    rw [hbirth]
    exact hchart
  · have hinh : X.Inh K l := ⟨I, hav, hIK, hb⟩
    have hbirth : (X.restrict K hK).birth I l = K := by
      simp only [restrict, hb, ↓reduceIte]
    have hchart : X.restrictChart K K l = ⟨_, X.chart (X.inhBirth K l) l⟩ := by
      unfold restrictChart; simp only [hinh, and_self, ↓reduceIte]
    rw [hbirth]
    change X.restrictChart K K l = _
    rw [hchart, X.inhBirth_eq hav hIK hb]

end LowList

theorem PredictorCover.congr_chart {κ : LocalKernelClass} {G : RealDyadicGrid} {J : ℤ × ℤ}
    {N : ℕ} {V : Type} [Fintype V] {P : PathColumnSystem G J N V} {a i k b : Fin 4}
    {B Dl ε : ℝ} {d d' e e' : ℕ} {A : QuadraticChartData d} {A₁ : QuadraticChartData d'}
    {A' : QuadraticChartData e} {A₁' : QuadraticChartData e'} {J' : ℤ × ℤ}
    (h1 : (⟨d, A⟩ : Σ d, QuadraticChartData d) = ⟨d', A₁⟩)
    (h2 : (⟨e, A'⟩ : Σ d, QuadraticChartData d) = ⟨e', A₁'⟩)
    (hc : PredictorCover κ P a i k b B Dl ε A A' J') : PredictorCover κ P a i k b B Dl ε A₁ A₁'
        J' := by
  cases h1; cases h2; exact hc

end TrilinearHT.Auto

end
