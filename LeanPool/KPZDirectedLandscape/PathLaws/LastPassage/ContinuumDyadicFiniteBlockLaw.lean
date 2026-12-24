/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicBlockRegrouping
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # Continuum dyadic finite block law -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The recursive whole-sheet composition used in the finite-block argument of DOV
`L:landscape-S`. -/
def continuumFiniteBlockFold
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ)) :
    (n : ℕ) → (Fin (n + 1) → C(ℝ × ℝ, ℝ)) → C(ℝ × ℝ, ℝ)
  | 0, f => f 0
  | n + 1, f => comp (f 0, continuumFiniteBlockFold comp n (fun i => f i.succ))

/-- The finite-block fold in DOV `L:landscape-S` is measurable whenever the
supplied binary composer is measurable. -/
theorem measurable_continuumFiniteBlockFold
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (n : ℕ) : Measurable (continuumFiniteBlockFold comp n) := by
  -- Induct on the number of seams, retaining the whole-field statement.
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    exact hc.comp ((measurable_pi_apply 0).prodMk
      (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

/-- Conditional on the binary composition laws, the recursive fold has the
whole-sheet block law. This supplies the independence deduction in DOV
`L:landscape-S`. -/
theorem continuumFiniteBlockFold_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℕ → Measure C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((ν 0).prod (ν n)).map comp = ν (n + 1))
    (n : ℕ) (F : Fin (n + 1) → Ω → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hlaw : ∀ i, HasLaw (F i) (ν 0) P) :
    HasLaw (fun ω => continuumFiniteBlockFold comp n (fun i => F i ω)) (ν n) P := by
  -- Induct on the number of seams, retaining the whole-field statement.
  induction n with
  | zero => simpa [continuumFiniteBlockFold] using hlaw 0
  | succ n ih =>
    -- Separate the first field from all tail fields.
    let T : Finset (Fin (n + 2)) := Finset.univ.erase 0
    let ip : Fin (n + 1) → T := fun i => ⟨i.succ, by simp [T]⟩
    let G : (T → C(ℝ × ℝ, ℝ)) → C(ℝ × ℝ, ℝ) :=
      fun v => continuumFiniteBlockFold comp n (fun i => v (ip i))
    have hG : Measurable G := (measurable_continuumFiniteBlockFold comp hc n).comp
      (Measurable.of_eval fun i => measurable_pi_apply (ip i))
    have hdis : Disjoint ({0} : Finset (Fin (n + 2))) T := by
      simp [T]
    have hindpair : IndepFun (F 0)
        (fun ω => continuumFiniteBlockFold comp n (fun i => F i.succ ω)) P := by
      have h := (iIndepFun.indepFun_finset₀ {0} T hdis hind
        (fun i => (hF i).aemeasurable)).comp
        (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin (n + 2))))) hG
      exact h
    -- Reindex the tail by successor and transfer its law inductively.
    have htail := ih (fun i => F i.succ) (fun i => hF i.succ)
      (hind.precomp (Fin.succ_injective _)) (fun i => hlaw i.succ)
    have hm : Measurable (fun ω => continuumFiniteBlockFold comp n (fun i => F i.succ ω)) :=
      (measurable_continuumFiniteBlockFold comp hc n).comp
        (Measurable.of_eval fun i => hF i.succ)
    refine ⟨(hc.comp ((hF 0).prodMk hm)).aemeasurable, ?_⟩
    change P.map (comp ∘ fun ω => (F 0 ω, continuumFiniteBlockFold comp n (fun i => F i.succ ω)))
      = _
    rw [← Measure.map_map hc ((hF 0).prodMk hm),
      hindpair.map_prod_eq_prod_map_map (hF 0).aemeasurable hm.aemeasurable,
      (hlaw 0).map_eq, htail.map_eq, hcomp]

/-- Given the binary real-seam maximum almost surely under each product law,
the fold attains the finite real-tuple maximum simultaneously at all endpoints.
This is the conditional finite-block deduction in DOV `L:landscape-S`. -/
theorem continuumFiniteBlockFold_attains
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℕ → Measure C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((ν 0).prod (ν n)).map comp = ν (n + 1))
    (hmax : ∀ n, ∀ᵐ p ∂(ν 0).prod (ν n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (n : ℕ) (F : Fin (n + 1) → Ω → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hlaw : ∀ i, HasLaw (F i) (ν 0) P) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ, ∃ z : Fin n → ℝ,
      continuumFinitePathSum x y (fun i => F i ω) z =
        continuumFiniteBlockFold comp n (fun i => F i ω) (x, y) ∧
      ∀ w, continuumFinitePathSum x y (fun i => F i ω) w ≤
        continuumFiniteBlockFold comp n (fun i => F i ω) (x, y) := by
  -- Induct on the number of seams, retaining the whole-field statement.
  induction n with
  | zero =>
    filter_upwards with ω
    intro x y
    refine ⟨Fin.elim0, ?_, ?_⟩
    · simp [continuumFinitePathSum, continuumFiniteBlockFold, Fin.snoc_zero]
    · intro w
      simp [continuumFinitePathSum, continuumFiniteBlockFold, Fin.snoc_zero]
  | succ n ih =>
    -- Separate the first field from all tail fields.
    let T : Finset (Fin (n + 2)) := Finset.univ.erase 0
    let ip : Fin (n + 1) → T := fun i => ⟨i.succ, by simp [T]⟩
    let G : (T → C(ℝ × ℝ, ℝ)) → C(ℝ × ℝ, ℝ) :=
      fun v => continuumFiniteBlockFold comp n (fun i => v (ip i))
    have hG : Measurable G := (measurable_continuumFiniteBlockFold comp hc n).comp
      (Measurable.of_eval fun i => measurable_pi_apply (ip i))
    have hdis : Disjoint ({0} : Finset (Fin (n + 2))) T := by simp [T]
    have hindpair : IndepFun (F 0)
        (fun ω => continuumFiniteBlockFold comp n (fun i => F i.succ ω)) P := by
      exact (iIndepFun.indepFun_finset₀ {0} T hdis hind
        (fun i => (hF i).aemeasurable)).comp
        (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin (n + 2))))) hG
    -- Reindex the tail by successor and transfer its law inductively.
    have htail := continuumFiniteBlockFold_hasLaw P ν comp hc hcomp n
      (fun i => F i.succ) (fun i => hF i.succ)
      (hind.precomp (Fin.succ_injective _)) (fun i => hlaw i.succ)
    have hm : Measurable (fun ω => continuumFiniteBlockFold comp n (fun i => F i.succ ω)) :=
      (measurable_continuumFiniteBlockFold comp hc n).comp
        (Measurable.of_eval fun i => hF i.succ)
    -- Independence identifies the joint law with the supplied product law.
    have hpair : P.map (fun ω => (F 0 ω,
        continuumFiniteBlockFold comp n (fun i => F i.succ ω))) = (ν 0).prod (ν n) := by
      rw [hindpair.map_prod_eq_prod_map_map (hF 0).aemeasurable hm.aemeasurable,
        (hlaw 0).map_eq, htail.map_eq]
    -- Pull the simultaneous binary maximum back along the joint law.
    have hb := hmax n
    rw [← hpair] at hb
    have hb' := MeasureTheory.ae_of_ae_map ((hF 0).prodMk hm).aemeasurable hb
    filter_upwards [ih (fun i => F i.succ) (fun i => hF i.succ)
      (hind.precomp (Fin.succ_injective _)) (fun i => hlaw i.succ), hb'] with ω ht hb
    intro x y
    -- Glue the attaining seam to an attaining tail tuple, then bound every tuple.
    obtain ⟨s, hs⟩ := (hb x y).2
    obtain ⟨z, hz, _⟩ := ht s y
    refine ⟨Fin.cons s z, ?_, ?_⟩
    · rw [continuumFinitePathSum_succ, Fin.cons_zero, Fin.tail_cons, hz, hs]
      rfl
    · intro w
      rw [continuumFinitePathSum_succ]
      exact le_trans (add_le_add le_rfl ((ht (w 0) y).choose_spec.2 (Fin.tail w))) ((hb x y).1 (w
        0))

/-- Under the binary maximum and composition laws, the rational-seam
reconstruction agrees simultaneously with the finite-block fold. This is a
conditional deduction from DOV `L:landscape-S` and
`continuumFiniteReconstruction_eq_of_max`. -/
theorem continuumFiniteBlockFold_reconstruction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : ℕ → Measure C(ℝ × ℝ, ℝ))
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((ν 0).prod (ν n)).map comp = ν (n + 1))
    (hmax : ∀ n, ∀ᵐ p ∂(ν 0).prod (ν n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y))
    (n : ℕ) (F : Fin (n + 1) → Ω → C(ℝ × ℝ, ℝ))
    (hF : ∀ i, Measurable (F i)) (hind : iIndepFun F P)
    (hlaw : ∀ i, HasLaw (F i) (ν 0) P) :
    ∀ᵐ ω ∂P, ∀ x y : ℝ,
      continuumFiniteReconstruction x y (fun i => F i ω) =
        continuumFiniteBlockFold comp n (fun i => F i ω) (x, y) := by
  -- Density identifies the rational reconstruction with the attained real maximum.
  filter_upwards [continuumFiniteBlockFold_attains P ν comp hc hcomp hmax n F hF hind hlaw] with ω h
  intro x y
  obtain ⟨z, hz, hbound⟩ := h x y
  rw [continuumFiniteReconstruction_eq_of_max x y (fun i => F i ω) z
    (fun w => by rw [hz]; exact hbound w), hz]

end PathLaws.DL
