/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/ClarkOcone/PointRemoval.lean
-/

public import LeanPool.PoissonClarkOcone.Volterra

import LeanPool.PoissonClarkOcone.JumpTimes
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Measurable Point Removal and Time-Ordered Telescoping on Finite Rectangles

Provides the measurable single-point removal map `removePointOn` on configuration space, the
early-atom counting bound `lintegral_early_atoms_le`, and the time-ordered telescoping reduction
`eq_zero_of_mecke_step_zero` used in Step 2 of the atomless-time `L¹` Poisson Clark–Ocone theorem.

## Main declarations

* `TauCeti.Probability.ClarkOcone.removePointOn`:
  measurable removal of an isolated point at time `t ∈ (0, q₁)` over mark set `A`.
* `TauCeti.Probability.ClarkOcone.measurable_removePointOn`:
  joint measurability of `(t, ν) ↦ removePointOn q₁ A t ν`.
* `TauCeti.Probability.ClarkOcone.removePointOn_restrict_Iio`:
  past-restriction equivariance of `removePointOn`.
* `TauCeti.Probability.ClarkOcone.removePointOn_add_dirac`:
  exact cancellation `removePointOn q₁ A p.1 (μ + Measure.dirac p) = μ` for simple configurations.
* `TauCeti.Probability.ClarkOcone.lintegral_early_atoms_le`:
  bound `∫⁻ p in Ioc 0 S ×ˢ A, 1_{μ((0, p₁) × A) ≤ M} ∂μ ≤ M + 1` for simple point measures.
* `TauCeti.Probability.ClarkOcone.measurable_restrict_Ioo_param`:
  joint measurability of `(p, μ) ↦ μ.restrict (Ioo 0 p.1 ×ˢ A)`.
* `TauCeti.Probability.ClarkOcone.eq_zero_of_mecke_step_zero`:
  time-ordered telescoping implying `F =ᵐ[Π_Λ] 0` when all sequential increments vanish.
* `TauCeti.Probability.ClarkOcone.condSliceZero_productLeftHistory`:
  product-space Fubini / π-system vanishing criterion for conditional expectations onto
  `productLeftHistory Y r`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- Pushing `Λ.poissonLaw` forward along restriction to a measurable window `W` of finite `Λ`-mass
yields the normalized finite Poisson sampling law `(Λ.restrict W).finitePoissonLawOf`. -/
theorem map_restrict_poissonLaw_eq_finitePoissonLawOf (Λ : Measure X) [SigmaFinite Λ] {W : Set X}
    (hW : MeasurableSet W) (hfin : Λ W ≠ ∞) :
    Λ.poissonLaw.map (fun ν ↦ ν.restrict W) = (Λ.restrict W).finitePoissonLawOf := by
  let : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.mpr hfin
  let : IsProbabilityMeasure (Λ.poissonLaw.map fun ν ↦ ν.restrict W) :=
    (isProbabilityMeasure_map_iff (measurable_restrict hW).aemeasurable).mpr inferInstance
  have heq := map_eq_of_laplaceFunctional_eq (P := Λ.poissonLaw.map fun ν ↦ ν.restrict W)
    (Q := (Λ.restrict W).finitePoissonLawOf) measurable_id.aemeasurable
    measurable_id.aemeasurable fun f hf ↦ by
      rw [laplaceFunctional_map _ (measurable_restrict hW) measurable_id hf,
        show (id ∘ fun ν : Measure X ↦ ν.restrict W) = fun ν ↦ ν.restrict W from rfl,
        laplaceFunctional_restrict _ _ hW]
      change Λ.poissonLaw.laplaceFunctional id (W.indicator f) = _
      rw [laplaceFunctional_poissonLaw Λ (hf.indicator hW),
        laplaceFunctional_finitePoissonLawOf _ hf]
      congr 2; rw [← lintegral_indicator hW]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ W <;> simp [hx]
  simpa only [map_id] using heq

end MeasureTheory.Measure

namespace TauCeti.Probability.ClarkOcone

/-! ### Measurable Point Removal and Early-Atom Counting -/

section PointRemoval

/-- Auxiliary predicate checking whether rational interval `n` isolates time `x.1 < q₁` on mark set
`A` in point measure `x.2` (`x.2((r₁, r₂] × A) = 1`). -/
private def rmIntervalPred {Y : Type*} [MeasurableSpace Y] (q₁ : ℝ) (A : Set Y)
    (n : ℕ) (x : ℝ × Measure (ℝ × Y)) : Prop :=
  match n with
  | 0 => False
  | m + 1 =>
    ∃ r : ℚ × ℚ, (Encodable.decode m : Option (ℚ × ℚ)) = some r ∧
      0 ≤ (r.1 : ℝ) ∧ (r.1 : ℝ) < x.1 ∧ x.1 ≤ (r.2 : ℝ) ∧ (r.2 : ℝ) < q₁ ∧
      x.2 (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) = 1

/-- Rational time-interval cylinder `(r₁, r₂] × A` indexed by encoded rational pair `n`. -/
private def rmIntervalSet {Y : Type*} (A : Set Y) (n : ℕ) : Set (ℝ × Y) :=
  match n with
  | 0 => ∅
  | m + 1 =>
    match (Encodable.decode m : Option (ℚ × ℚ)) with
    | none => ∅
    | some r => Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A

private lemma measurableSet_rmIntervalSet {Y : Type*} [MeasurableSpace Y]
    {A : Set Y} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (rmIntervalSet A n) := by
  cases n with
  | zero => exact MeasurableSet.empty
  | succ m =>
    dsimp only [rmIntervalSet]
    cases (Encodable.decode m : Option (ℚ × ℚ)) with
    | none => exact MeasurableSet.empty
    | some r => exact measurableSet_Ioc.prod hA

/-- Measurable removal of an isolated point at time `t ∈ (0, q₁)` over mark set `A` by
restricting `ν` to the complement of the first rational interval `(r₁, r₂] × A` containing `t`
with `ν((r₁, r₂] × A) = 1`. -/
def removePointOn {Y : Type*} [MeasurableSpace Y] (q₁ : ℝ) (A : Set Y)
    (t : ℝ) (ν : Measure (ℝ × Y)) : Measure (ℝ × Y) := by
  classical
  let P : (ℝ × Measure (ℝ × Y)) → ℕ → Prop := fun x n ↦
    rmIntervalPred q₁ A n x ∨ ¬ ∃ k, rmIntervalPred q₁ A k x
  have hex : ∀ x : ℝ × Measure (ℝ × Y), ∃ n, P x n := fun x ↦
    if h : ∃ k, rmIntervalPred q₁ A k x then ⟨h.choose, Or.inl h.choose_spec⟩
    else ⟨0, Or.inr h⟩
  let n := Nat.find (hex (t, ν))
  exact if rmIntervalPred q₁ A n (t, ν) then ν.restrict (rmIntervalSet A n)ᶜ else ν

lemma measurable_removePointOn {Y : Type*} [MeasurableSpace Y]
    (q₁ : ℝ) {A : Set Y} (hA : MeasurableSet A) :
    Measurable fun x : ℝ × Measure (ℝ × Y) ↦ removePointOn q₁ A x.1 x.2 := by
  classical
  let P : (ℝ × Measure (ℝ × Y)) → ℕ → Prop := fun x n ↦
    rmIntervalPred q₁ A n x ∨ ¬ ∃ k, rmIntervalPred q₁ A k x
  have hex : ∀ x : ℝ × Measure (ℝ × Y), ∃ n, P x n := fun x ↦
    if h : ∃ k, rmIntervalPred q₁ A k x then ⟨h.choose, Or.inl h.choose_spec⟩
    else ⟨0, Or.inr h⟩
  have hm_pred (n : ℕ) : MeasurableSet {x : ℝ × Measure (ℝ × Y) | rmIntervalPred q₁ A n x} := by
    cases n with
    | zero => simp [rmIntervalPred]
    | succ m =>
      dsimp only [rmIntervalPred]
      cases h : (Encodable.decode m : Option (ℚ × ℚ)) with
      | none => simp
      | some r =>
        let S1 : Set (ℝ × Measure (ℝ × Y)) :=
          ({x | (0 : ℝ) ≤ (r.1 : ℝ)} ∩ {x | (r.1 : ℝ) < x.1}) ∩
            ({x | x.1 ≤ (r.2 : ℝ)} ∩ {x | (r.2 : ℝ) < q₁})
        let S2 : Set (ℝ × Measure (ℝ × Y)) :=
          {x | x.2 (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) = 1}
        have heq : {x : ℝ × Measure (ℝ × Y) |
            ∃ r' : ℚ × ℚ, some r = some r' ∧ 0 ≤ (r'.1 : ℝ) ∧ (r'.1 : ℝ) < x.1 ∧
              x.1 ≤ (r'.2 : ℝ) ∧ (r'.2 : ℝ) < q₁ ∧
              x.2 (Ioc (r'.1 : ℝ) (r'.2 : ℝ) ×ˢ A) = 1} = S1 ∩ S2 := by
          ext x
          simp only [S1, S2, Option.some.injEq, exists_eq_left', mem_inter_iff, mem_ofPred_eq]
          tauto
        rw [heq]
        refine MeasurableSet.inter ?_ ?_
        · exact ((MeasurableSet.const _).inter
              (measurableSet_lt measurable_const measurable_fst)).inter
            ((measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.const _))
        · exact measurableSet_eq_fun
            ((Measure.measurable_coe (measurableSet_Ioc.prod hA)).comp measurable_snd)
            measurable_const
  have hm_find : Measurable fun x : ℝ × Measure (ℝ × Y) ↦ Nat.find (hex x) := by
    refine measurable_find hex fun n ↦ ?_
    have heq : {x : ℝ × Measure (ℝ × Y) | P x n} =
        {x | rmIntervalPred q₁ A n x} ∪ (⋃ k : ℕ, {x | rmIntervalPred q₁ A k x})ᶜ := by
      ext x; simp [P]
    rw [heq]
    exact (hm_pred n).union (MeasurableSet.iUnion hm_pred).compl
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x : ℝ × Measure (ℝ × Y) ↦ removePointOn q₁ A x.1 x.2 s) =
      fun x : ℝ × Measure (ℝ × Y) ↦
        if Nat.find (hex x) = 0 then x.2 s
        else x.2 (s ∩ (rmIntervalSet A (Nat.find (hex x)))ᶜ) := by
    ext x
    dsimp only [removePointOn]
    set n := Nat.find (hex x)
    have hP : P x n := Nat.find_spec (hex x)
    by_cases hn0 : n = 0
    · have hfalse : ¬ rmIntervalPred q₁ A 0 x := id
      simp [hn0, hfalse]
    · rcases hP with hrm | hno
      · simp [hn0, hrm, Measure.restrict_apply hs]
      · exact (hno ⟨n, by
          by_contra _
          have hP0 : P x 0 := Or.inr hno
          exact hn0 (Nat.eq_zero_of_le_zero (Nat.find_min' (hex x) hP0))⟩).elim
  rw [heq]
  have hm_pos : Measurable fun x : ℝ × Measure (ℝ × Y) ↦
      x.2 (s ∩ (rmIntervalSet A (Nat.find (hex x)))ᶜ) := by
    have heq2 : (fun x : ℝ × Measure (ℝ × Y) ↦
        x.2 (s ∩ (rmIntervalSet A (Nat.find (hex x)))ᶜ)) =
        fun x ↦ ∑' n : ℕ, {y : ℝ × Measure (ℝ × Y) | Nat.find (hex y) = n}.indicator
          (fun y ↦ y.2 (s ∩ (rmIntervalSet A n)ᶜ)) x := by
      ext x
      rw [tsum_eq_single (Nat.find (hex x))]
      · simp
      · intro n hn
        simp [Ne.symm hn]
    rw [heq2]
    refine Measurable.tsum fun n ↦ ?_
    exact ((Measure.measurable_coe (hs.inter (measurableSet_rmIntervalSet hA n).compl)).comp
      measurable_snd).indicator (hm_find (measurableSet_singleton n))
  exact Measurable.ite (hm_find (measurableSet_singleton 0))
    ((Measure.measurable_coe hs).comp measurable_snd) hm_pos

lemma removePointOn_restrict_Iio {Y : Type*} [MeasurableSpace Y] {q₁ : ℝ} {A : Set Y}
    (hA : MeasurableSet A) (t : ℝ) (ν : Measure (ℝ × Y)) :
    (removePointOn q₁ A t ν).restrict (Iio q₁ ×ˢ univ) =
      removePointOn q₁ A t (ν.restrict (Iio q₁ ×ˢ univ)) := by
  classical
  have hpred_iff (n : ℕ) :
      rmIntervalPred q₁ A n (t, ν) ↔
        rmIntervalPred q₁ A n (t, ν.restrict (Iio q₁ ×ˢ univ)) := by
    cases n with
    | zero => simp [rmIntervalPred]
    | succ m =>
      dsimp only [rmIntervalPred]
      cases (Encodable.decode m : Option (ℚ × ℚ)) with
      | none => simp
      | some r =>
        by_cases hlt : (r.2 : ℝ) < q₁
        · have hsub : Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A ⊆ Iio q₁ ×ˢ univ := by
            rintro ⟨x, y⟩ ⟨⟨_, hx2⟩, _⟩
            exact ⟨hx2.trans_lt hlt, mem_univ y⟩
          have heval : (ν.restrict (Iio q₁ ×ˢ univ)) (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) =
              ν (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) := by
            rw [Measure.restrict_apply (measurableSet_Ioc.prod hA), inter_eq_left.mpr hsub]
          simp [hlt, heval]
        · simp [hlt]
  dsimp only [removePointOn]
  have hP_iff (n : ℕ) :
      (rmIntervalPred q₁ A n (t, ν) ∨ ¬ ∃ k, rmIntervalPred q₁ A k (t, ν)) ↔
        (rmIntervalPred q₁ A n (t, ν.restrict (Iio q₁ ×ˢ univ)) ∨
          ¬ ∃ k, rmIntervalPred q₁ A k (t, ν.restrict (Iio q₁ ×ˢ univ))) := by
    simp only [hpred_iff]
  let hex₁ : ∃ n, rmIntervalPred q₁ A n (t, ν) ∨ ¬ ∃ k, rmIntervalPred q₁ A k (t, ν) :=
    if h : ∃ k, rmIntervalPred q₁ A k (t, ν) then ⟨h.choose, Or.inl h.choose_spec⟩
    else ⟨0, Or.inr h⟩
  let hex₂ : ∃ n, rmIntervalPred q₁ A n (t, ν.restrict (Iio q₁ ×ˢ univ)) ∨
      ¬ ∃ k, rmIntervalPred q₁ A k (t, ν.restrict (Iio q₁ ×ˢ univ)) :=
    if h : ∃ k, rmIntervalPred q₁ A k (t, ν.restrict (Iio q₁ ×ˢ univ)) then
      ⟨h.choose, Or.inl h.choose_spec⟩
    else ⟨0, Or.inr h⟩
  have hfind : Nat.find hex₁ = Nat.find hex₂ :=
    @Nat.find_congr' _ _ _ _ hex₁ hex₂ (fun {n} ↦ hP_iff n)
  change (if rmIntervalPred q₁ A (Nat.find hex₁) (t, ν) then
      ν.restrict (rmIntervalSet A (Nat.find hex₁))ᶜ else ν).restrict (Iio q₁ ×ˢ univ) =
    if rmIntervalPred q₁ A (Nat.find hex₂) (t, ν.restrict (Iio q₁ ×ˢ univ)) then
      (ν.restrict (Iio q₁ ×ˢ univ)).restrict (rmIntervalSet A (Nat.find hex₂))ᶜ
    else ν.restrict (Iio q₁ ×ˢ univ)
  rw [← hfind, ← hpred_iff (Nat.find hex₁)]
  split_ifs with hrm
  · rw [Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ),
      Measure.restrict_restrict (measurableSet_rmIntervalSet hA _).compl, inter_comm]
  · rfl

lemma removePointOn_add_dirac {Y : Type*} [MeasurableSpace Y]
    {q₁ : ℝ} {A : Set Y} (hA : MeasurableSet A)
    {p : ℝ × Y} (hp : p ∈ Ioo 0 q₁ ×ˢ A)
    {μ : Measure (ℝ × Y)}
    (hfin : μ (Ioo 0 q₁ ×ˢ A) < ∞)
    (hint : ((μ.restrict (Ioo 0 q₁ ×ˢ A)).map Prod.fst).IsIntegerValued)
    (hpt0 : μ ({p.1} ×ˢ A) = 0) :
    removePointOn q₁ A p.1 (μ + Measure.dirac p) = μ := by
  classical
  let η : Measure ℝ := (μ.restrict (Ioo 0 q₁ ×ˢ A)).map Prod.fst
  have hex_rat : ∃ a b : ℚ,
      0 ≤ (a : ℝ) ∧ (a : ℝ) < p.1 ∧ p.1 ≤ (b : ℝ) ∧ (b : ℝ) < q₁ ∧
      μ (Ioc (a : ℝ) (b : ℝ) ×ˢ A) = 0 := by
    obtain ⟨a, ha0, hap⟩ := exists_rat_btwn hp.1.1
    obtain ⟨b, hpb, hbq⟩ := exists_rat_btwn hp.1.2
    have ha_seq (k : ℕ) : ∃ a_k : ℚ, max (a : ℝ) (p.1 - 1 / ((k : ℝ) + 1)) < a_k ∧
        (a_k : ℝ) < p.1 :=
      exists_rat_btwn (max_lt hap (sub_lt_self p.1 (by positivity)))
    have hb_seq (k : ℕ) : ∃ b_k : ℚ, p.1 < (b_k : ℝ) ∧
        (b_k : ℝ) < min (b : ℝ) (p.1 + 1 / ((k : ℝ) + 1)) :=
      exists_rat_btwn (lt_min hpb (lt_add_of_pos_right p.1 (by positivity)))
    choose a_seq ha_gt ha_lt using ha_seq
    choose b_seq hb_gt hb_lt using hb_seq
    let c_seq : ℕ → ℚ := fun k ↦ Finset.sup' (Finset.range (k + 1))
      Finset.nonempty_range_add_one a_seq
    let d_seq : ℕ → ℚ := fun k ↦ Finset.inf' (Finset.range (k + 1))
      Finset.nonempty_range_add_one b_seq
    have hc_ge (k : ℕ) : (a_seq k : ℝ) ≤ (c_seq k : ℝ) := by
      exact_mod_cast Finset.le_sup' a_seq (Finset.self_mem_range_succ k)
    have hc_lt (k : ℕ) : (c_seq k : ℝ) < p.1 := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
        (s := Finset.range (k + 1)) Finset.nonempty_range_add_one a_seq
      dsimp only [c_seq]; rw [hi]; exact ha_lt i
    have hd_ge (k : ℕ) : p.1 ≤ (d_seq k : ℝ) := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
        (s := Finset.range (k + 1)) Finset.nonempty_range_add_one b_seq
      dsimp only [d_seq]; rw [hi]; exact (hb_gt i).le
    have hd_le (k : ℕ) : (d_seq k : ℝ) ≤ (b_seq k : ℝ) := by
      exact_mod_cast Finset.inf'_le b_seq (Finset.self_mem_range_succ k)
    have hanti_S : Antitone fun k : ℕ ↦ Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A := by
      intro i j hij
      refine Set.prod_mono (Ioc_subset_Ioc ?_ ?_) Subset.rfl
      · have hle : c_seq i ≤ c_seq j :=
          Finset.sup'_le Finset.nonempty_range_add_one a_seq fun r hr ↦
            Finset.le_sup' a_seq (Finset.range_mono (Nat.add_le_add_right hij 1) hr)
        exact_mod_cast hle
      · have hle : d_seq j ≤ d_seq i :=
          Finset.le_inf' Finset.nonempty_range_add_one b_seq fun r hr ↦
            Finset.inf'_le b_seq (Finset.range_mono (Nat.add_le_add_right hij 1) hr)
        exact_mod_cast hle
    have hinter_eq : (⋂ k : ℕ, Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A) = {p.1} ×ˢ A := by
      ext ⟨t, y⟩
      simp only [mem_iInter, mem_prod, mem_Ioc, mem_singleton_iff, and_assoc]
      constructor
      · intro h
        have hy : y ∈ A := (h 0).2.2
        refine ⟨?_, hy⟩
        have hle_p : t ≤ p.1 := by
          by_contra hlt
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - p.1))
          have h1 : 1 / ((k : ℝ) + 1) < t - p.1 := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : 1 < (k : ℝ) * (t - p.1) :=
              (div_lt_iff₀ (sub_pos.mpr (not_le.mp hlt))).mp hk
            nlinarith
          have htd : t ≤ (d_seq k : ℝ) := (h k).2.1
          have hdb : (d_seq k : ℝ) < p.1 + 1 / ((k : ℝ) + 1) :=
            (hd_le k).trans_lt ((hb_lt k).trans_le (min_le_right _ _))
          linarith
        have hge_p : p.1 ≤ t := by
          by_contra hlt
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (p.1 - t))
          have h1 : 1 / ((k : ℝ) + 1) < p.1 - t := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : 1 < (k : ℝ) * (p.1 - t) :=
              (div_lt_iff₀ (sub_pos.mpr (not_le.mp hlt))).mp hk
            nlinarith
          have hct : (c_seq k : ℝ) < t := (h k).1
          have hac : p.1 - 1 / ((k : ℝ) + 1) < (c_seq k : ℝ) :=
            (le_max_right _ _).trans_lt ((ha_gt k).trans_le (hc_ge k))
          linarith
        exact le_antisymm hle_p hge_p
      · rintro ⟨rfl, hy⟩ k
        exact ⟨hc_lt k, hd_ge k, hy⟩
    have hsub0 : Ioc (c_seq 0 : ℝ) (d_seq 0 : ℝ) ×ˢ A ⊆ Ioo 0 q₁ ×ˢ A := by
      rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, hy⟩
      have ha_ge0 : (0 : ℝ) < c_seq 0 :=
        ha0.trans ((le_max_left _ _).trans_lt ((ha_gt 0).trans_le (hc_ge 0)))
      have hd_lt_q : (d_seq 0 : ℝ) < q₁ :=
        (hd_le 0).trans_lt ((hb_lt 0).trans_le ((min_le_left _ _).trans hbq.le))
      exact ⟨⟨ha_ge0.trans h1, h2.trans_lt hd_lt_q⟩, hy⟩
    have hfin0 : μ (Ioc (c_seq 0 : ℝ) (d_seq 0 : ℝ) ×ˢ A) ≠ ∞ :=
      ((measure_mono hsub0).trans_lt hfin).ne
    have htend : Tendsto (fun k : ℕ ↦ μ (Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A)) atTop
        (𝓝 (μ ({p.1} ×ˢ A))) := by
      rw [← hinter_eq]
      exact tendsto_measure_iInter_atTop (fun k ↦ (measurableSet_Ioc.prod hA).nullMeasurableSet)
        hanti_S ⟨0, hfin0⟩
    rw [hpt0] at htend
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    have hk0 : μ (Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A) = 0 := by
      have hsub : Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A ⊆ Ioo 0 q₁ ×ˢ A :=
        (hanti_S (Nat.zero_le k)).trans hsub0
      have h_eq_map : μ (Ioc (c_seq k : ℝ) (d_seq k : ℝ) ×ˢ A) =
          η (Ioc (c_seq k : ℝ) (d_seq k : ℝ)) := by
        rw [Measure.map_apply measurable_fst measurableSet_Ioc,
          Measure.restrict_apply (measurable_fst measurableSet_Ioc)]
        congr 1; ext z
        have hz := @hsub z
        simp only [mem_inter_iff, mem_preimage, mem_prod] at hz ⊢
        tauto
      rw [h_eq_map] at hk ⊢
      obtain ⟨n, hn⟩ := hint.exists_eq_natCast measurableSet_Ioc (hk.trans ENNReal.one_lt_top)
      rw [hn] at hk ⊢
      have hn0 : n < 1 := by exact_mod_cast hk
      simp [Nat.lt_one_iff.mp hn0]
    refine ⟨c_seq k, d_seq k, ?_, hc_lt k, hd_ge k, ?_, hk0⟩
    · exact (ha0.trans ((le_max_left _ _).trans_lt ((ha_gt k).trans_le (hc_ge k)))).le
    · exact (hd_le k).trans_lt ((hb_lt k).trans_le ((min_le_left _ _).trans hbq.le))
  dsimp only [removePointOn]
  have hex_rm : ∃ n, rmIntervalPred q₁ A n (p.1, μ + Measure.dirac p) := by
    rcases hex_rat with ⟨a, b, ha0, hap, hpb, hbq, hμ0⟩
    refine ⟨Encodable.encode (a, b) + 1, (a, b), Encodable.encodek (a, b), ha0, hap, hpb, hbq, ?_⟩
    have hmem_ab : p ∈ Ioc (a : ℝ) (b : ℝ) ×ˢ A := ⟨⟨hap, hpb⟩, hp.2⟩
    rw [add_apply, hμ0, zero_add, Measure.dirac_apply' _ (measurableSet_Ioc.prod hA),
      indicator_of_mem hmem_ab]
    rfl
  set n := Nat.find (show ∃ k, rmIntervalPred q₁ A k (p.1, μ + Measure.dirac p) ∨
      ¬ ∃ j, rmIntervalPred q₁ A j (p.1, μ + Measure.dirac p) from
    ⟨hex_rm.choose, Or.inl hex_rm.choose_spec⟩)
  have hrm_n : rmIntervalPred q₁ A n (p.1, μ + Measure.dirac p) := by
    rcases Nat.find_spec (show ∃ k, rmIntervalPred q₁ A k (p.1, μ + Measure.dirac p) ∨
        ¬ ∃ j, rmIntervalPred q₁ A j (p.1, μ + Measure.dirac p) from
      ⟨hex_rm.choose, Or.inl hex_rm.choose_spec⟩) with h1 | h2
    · exact h1
    · exact (h2 hex_rm).elim
  simp only [hrm_n, ↓reduceIte]
  cases hn : n with
  | zero => rw [hn] at hrm_n; exact False.elim hrm_n
  | succ m =>
    rw [hn] at hrm_n
    rcases hrm_n with ⟨r, hr_dec, _, hr1_lt, h_le_r2, _, h_mass1⟩
    have hr_mem : p ∈ Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A := ⟨⟨hr1_lt, h_le_r2⟩, hp.2⟩
    have hdir_mass : Measure.dirac p (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod hA), indicator_of_mem hr_mem]; rfl
    rw [add_apply, hdir_mass] at h_mass1
    have hμ_r0 : μ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A) = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp (h_mass1.trans (zero_add 1).symm)
    have hset_eq : rmIntervalSet A (m + 1) = Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A := by
      simp [rmIntervalSet, hr_dec]
    rw [hset_eq, Measure.restrict_add]
    have hdir_res : (Measure.dirac p).restrict (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)ᶜ = 0 := by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ (measurableSet_Ioc.prod hA).compl]
      simp [hr_mem]
    have hμ_res : μ.restrict (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)ᶜ = μ := by
      ext s hs
      rw [Measure.restrict_apply hs]
      have hsub : μ (s ∩ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans hμ_r0.le)
      have hun : s = (s ∩ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)ᶜ) ∪
          (s ∩ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)) := by
        ext x; by_cases hx : x ∈ Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A <;> simp [hx]
      have hdisj : Disjoint (s ∩ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)ᶜ)
          (s ∩ (Ioc (r.1 : ℝ) (r.2 : ℝ) ×ˢ A)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      conv_rhs => rw [hun]
      rw [measure_union hdisj (hs.inter (measurableSet_Ioc.prod hA)), hsub, add_zero]
    rw [hμ_res, hdir_res, add_zero]

lemma lintegral_early_atoms_le {Y : Type*} [MeasurableSpace Y]
    {S : ℝ} (hS : 0 ≤ S) {A : Set Y} (hA : MeasurableSet A) (M : ℕ)
    {μ : Measure (ℝ × Y)}
    (hsimp : ∀ t : ℝ, ((μ.restrict (Ioc 0 S ×ˢ A)).map Prod.fst) {t} ≤ 1)
    (hint : ((μ.restrict (Ioc 0 S ×ˢ A)).map Prod.fst).IsIntegerValued)
    (hfin : μ (Ioc 0 S ×ˢ A) < ∞) :
    ∫⁻ p in Ioc 0 S ×ˢ A,
      {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, μ) ∂μ
      ≤ (M : ℝ≥0∞) + 1 := by
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  let η : Measure ℝ := (μ.restrict B).map Prod.fst
  have hη_fin : ∀ T ≥ 0, η (Ioc 0 T) < ∞ := by
    intro T _
    rw [Measure.map_apply measurable_fst measurableSet_Ioc,
      Measure.restrict_apply (measurable_fst measurableSet_Ioc)]
    exact (measure_mono inter_subset_right).trans_lt hfin
  have hη_res_int : (η.restrict (Ioi 0)).IsIntegerValued := hint.restrict
  have hdirac := restrict_Ioi_eq_sum_dirac_countingJumpTime hη_res_int hη_fin
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc (hη_fin S hS)
  let t : Fin m → ℝ := fun j ↦ (countingJumpTime η j).toReal
  have ht_lt_top (j : Fin m) : countingJumpTime η j ≠ ∞ := by
    have hle : countingJumpTime η j ≤ ENNReal.ofReal S := by
      rw [countingJumpTime_le_ofReal_iff hη_fin j hS, hm]; exact_mod_cast j.isLt
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have ht_strict : StrictMono t := fun a b hab ↦
    (ENNReal.toReal_lt_toReal (ht_lt_top a) (ht_lt_top b)).mpr
      (countingJumpTime_strictMono_of_lt_top hη_res_int (fun x _ ↦ hsimp x) hη_fin hab
        (ht_lt_top a))
  have ht_Ioc (j : Fin m) : t j ∈ Ioc 0 S := by
    refine ⟨ENNReal.toReal_pos (countingJumpTime_pos hη_fin j).ne' (ht_lt_top j), ?_⟩
    have h1 : countingJumpTime η j ≤ ENNReal.ofReal S := by
      rw [countingJumpTime_le_ofReal_iff hη_fin j hS, hm]; exact_mod_cast j.isLt
    simpa [ENNReal.toReal_ofReal hS] using
      (ENNReal.toReal_le_toReal (ht_lt_top j) ENNReal.ofReal_ne_top).mpr h1
  have hsum_dirac : η.restrict (Ioc 0 S) = ∑ j : Fin m, Measure.dirac (t j) := by
    have h1 : η.restrict (Ioc 0 S) = (η.restrict (Ioi 0)).restrict (Ioc 0 S) := by
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [h1, hdirac]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_Ioc),
      FunLike.coe_sum, Finset.sum_apply]
    have hiff (k : ℕ) : (countingJumpTime η k ≠ ∞ ∧
        (countingJumpTime η k).toReal ∈ s ∩ Ioc 0 S) ↔
        ∃ j : Fin m, (j : ℕ) = k ∧ t j ∈ s := by
      constructor
      · rintro ⟨hk, hks, _, hkS⟩
        have hle : countingJumpTime η k ≤ ENNReal.ofReal S := by
          rw [← ENNReal.ofReal_toReal hk]; exact ENNReal.ofReal_le_ofReal hkS
        rw [countingJumpTime_le_ofReal_iff hη_fin k hS, hm] at hle
        exact ⟨⟨k, by exact_mod_cast hle⟩, rfl, hks⟩
      · rintro ⟨j, rfl, hjs⟩; exact ⟨ht_lt_top j, hjs, ht_Ioc j⟩
    rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
      split_ifs with hfin_k
      · rw [Measure.dirac_apply' _ (hs.inter measurableSet_Ioc), indicator_of_notMem]
        intro hmem; obtain ⟨j, rfl, _⟩ := (hiff k).mp ⟨hfin_k, hmem⟩
        exact hk (Finset.mem_range.mpr j.isLt)
      · simp]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if countingJumpTime η k ≠ ∞ then
      Measure.dirac (countingJumpTime η k).toReal else 0) (s ∩ Ioc 0 S))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : countingJumpTime η ↑j ≠ ∞ := ht_lt_top j
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte,
      Measure.dirac_apply' _ (hs.inter measurableSet_Ioc), Measure.dirac_apply' _ hs]
    by_cases hmem : t j ∈ s
    · have hmem_inter : t j ∈ s ∩ Ioc 0 S := ⟨hmem, ht_Ioc j⟩
      rw [indicator_of_mem hmem_inter, indicator_of_mem hmem]
    · have hnot_inter : t j ∉ s ∩ Ioc 0 S := fun hm_s ↦ hmem hm_s.1
      rw [indicator_of_notMem hnot_inter, indicator_of_notMem hmem]
  have hη_eval (s : Set ℝ) (hs : s ⊆ Ioc 0 S) (hms : MeasurableSet s) : η s = μ (s ×ˢ A) := by
    rw [Measure.map_apply measurable_fst hms, Measure.restrict_apply (measurable_fst hms)]
    congr 1; ext ⟨x, y⟩
    simp only [B, mem_inter_iff, mem_preimage, mem_prod]
    exact ⟨fun ⟨hx, _, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hs hx, hy⟩⟩
  have hη_eq : η = ∑ j : Fin m, Measure.dirac (t j) := by
    rw [← hsum_dirac]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply measurable_fst (hs.inter measurableSet_Ioc),
      Measure.map_apply measurable_fst hs,
      Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Ioc)),
      Measure.restrict_apply (measurable_fst hs)]
    congr 1; ext ⟨x, y⟩; simp only [B, mem_inter_iff, mem_preimage, mem_prod]; tauto
  have hm_cnt : Measurable fun x : ℝ ↦ η (Ioo 0 x) :=
    Monotone.measurable fun a b hab ↦ measure_mono (Ioo_subset_Ioo_right hab)
  have hm_set : MeasurableSet {x : ℝ | η (Ioo 0 x) ≤ (M : ℝ≥0∞)} :=
    measurableSet_le hm_cnt measurable_const
  let g_ind : ℝ → ℝ≥0∞ := {x : ℝ | η (Ioo 0 x) ≤ (M : ℝ≥0∞)}.indicator 1
  have hm_ind : Measurable g_ind := measurable_one.indicator hm_set
  have hle_ind : ∫⁻ p in B,
      {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, μ) ∂μ
      = ∫⁻ x, g_ind x ∂η := by
    calc ∫⁻ p in B,
          {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator
            1 (p, μ) ∂μ
        = ∫⁻ p in B, g_ind p.1 ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_Ioc.prod hA) fun p hp ↦ ?_
          have hev : η (Ioo 0 p.1) = μ (Ioo 0 p.1 ×ˢ A) :=
            hη_eval (Ioo 0 p.1) (fun x hx ↦ ⟨hx.1, hx.2.le.trans hp.1.2⟩) measurableSet_Ioo
          dsimp only [g_ind]
          by_cases hle : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)
          · have hle' : η (Ioo 0 p.1) ≤ (M : ℝ≥0∞) := by rwa [hev]
            simp [hle, hle']
          · have hle' : ¬ η (Ioo 0 p.1) ≤ (M : ℝ≥0∞) := by rwa [hev]
            simp [hle, hle']
      _ = ∫⁻ x, g_ind x ∂η := (lintegral_map hm_ind measurable_fst).symm
  rw [hle_ind]
  conv_lhs => rw [hη_eq, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hm_ind]
  have hval (j : Fin m) : η (Ioo 0 (t j)) = (j : ℝ≥0∞) := by
    rw [hη_eq, FunLike.coe_sum, Finset.sum_apply]
    have hterm (i : Fin m) : Measure.dirac (t i) (Ioo 0 (t j)) = if i < j then 1 else 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioo]
      by_cases hij : i < j
      · have hmem : t i ∈ Ioo 0 (t j) := ⟨(ht_Ioc i).1, ht_strict hij⟩
        simp [hij, hmem]
      · have hnot : t i ∉ Ioo 0 (t j) := fun h ↦ hij (ht_strict.lt_iff_lt.mp h.2)
        simp [hij, hnot]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin m ↦ i < j).card = (j : ℕ) := by
      have heq_f : (Finset.univ.filter fun i : Fin m ↦ i < j) = Finset.Iio j := by
        ext i; simp
      rw [heq_f, Fin.card_Iio]
    rw [hcard]
  have hcard_le : (∑ j : Fin m, g_ind (t j)) =
      ((Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ M).card : ℝ≥0∞) := by
    have hterm (j : Fin m) : g_ind (t j) = if (j : ℕ) ≤ M then 1 else 0 := by
      dsimp only [g_ind]
      by_cases hj : (j : ℕ) ≤ M
      · have hle : η (Ioo 0 (t j)) ≤ (M : ℝ≥0∞) := by rw [hval j]; exact_mod_cast hj
        simp [hj, hle]
      · have hle : ¬ η (Ioo 0 (t j)) ≤ (M : ℝ≥0∞) := by rw [hval j]; exact_mod_cast hj
        simp [hj, hle]
    simp_rw [hterm, Finset.sum_boole]
  rw [hcard_le]
  have hfin_card : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ M).card ≤ M + 1 := by
    have hinj : Function.Injective (fun j : Fin m ↦ (j : ℕ)) := Fin.val_injective
    have hsub : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ M).image (fun j : Fin m ↦ (j : ℕ)) ⊆
        Finset.range (M + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    calc (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ M).card
        = ((Finset.univ.filter fun j : Fin m ↦ (j : ℕ) ≤ M).image
            (fun j : Fin m ↦ (j : ℕ))).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.range (M + 1)).card := Finset.card_le_card hsub
      _ = M + 1 := Finset.card_range (M + 1)
  exact_mod_cast hfin_card

lemma measurable_restrict_Ioo_param {Y : Type*} [MeasurableSpace Y]
    {A : Set Y} (hA : MeasurableSet A) :
    Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ q.2.restrict (Ioo 0 q.1.1 ×ˢ A) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ q.2.restrict (Ioo 0 q.1.1 ×ˢ A) s) =
      fun q ↦ ⨆ r : ℚ, if (r : ℝ) < q.1.1 then q.2 (s ∩ (Ioc 0 (r : ℝ) ×ˢ A)) else 0 := by
    ext ⟨p, μ⟩
    rw [Measure.restrict_apply hs]
    have hunion : s ∩ (Ioo 0 p.1 ×ˢ A) =
        ⋃ r : ℚ, if (r : ℝ) < p.1 then s ∩ (Ioc 0 (r : ℝ) ×ˢ A) else ∅ := by
      ext ⟨t, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_iUnion]
      constructor
      · rintro ⟨hs_mem, ⟨ht0, htp⟩, hy⟩
        obtain ⟨r, htr, hrp⟩ := exists_rat_btwn htp
        exact ⟨r, by simp [hrp, hs_mem, ht0, htr.le, hy]⟩
      · rintro ⟨r, hr⟩
        by_cases hrp : (r : ℝ) < p.1
        · simp only [hrp, ↓reduceIte, mem_inter_iff, mem_prod, mem_Ioc] at hr
          exact ⟨hr.1, ⟨hr.2.1.1, hr.2.1.2.trans_lt hrp⟩, hr.2.2⟩
        · simp [hrp] at hr
    have hdir : Directed (· ⊆ ·)
        (fun r : ℚ ↦ if (r : ℝ) < p.1 then s ∩ (Ioc 0 (r : ℝ) ×ˢ A) else ∅) := by
      intro r₁ r₂
      by_cases h1 : (r₁ : ℝ) < p.1 <;> by_cases h2 : (r₂ : ℝ) < p.1
      · refine ⟨max r₁ r₂, ?_, ?_⟩
        · simp only [Rat.cast_max, max_lt_iff, h1, h2, and_self, ↓reduceIte]
          exact inter_subset_inter_right _ (Set.prod_mono
            (Ioc_subset_Ioc_right (by exact_mod_cast le_max_left r₁ r₂)) Subset.rfl)
        · simp only [Rat.cast_max, max_lt_iff, h1, h2, and_self, ↓reduceIte]
          exact inter_subset_inter_right _ (Set.prod_mono
            (Ioc_subset_Ioc_right (by exact_mod_cast le_max_right r₁ r₂)) Subset.rfl)
      · refine ⟨r₁, ?_, ?_⟩ <;> simp [h1, h2]
      · refine ⟨r₂, ?_, ?_⟩ <;> simp [h1, h2]
      · refine ⟨r₁, ?_, ?_⟩ <;> simp [h1, h2]
    rw [hunion, hdir.measure_iUnion]
    refine iSup_congr fun r ↦ ?_
    split_ifs <;> simp
  rw [heq]
  refine Measurable.iSup fun r ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
    ((Measure.measurable_coe (hs.inter (measurableSet_Ioc.prod hA))).comp measurable_snd)
    measurable_const

/-- A finite sum of Dirac masses at points of `B` is unchanged by restriction to `B`. -/
private lemma restrict_sum_dirac_eq_self {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {B : Set X} (hB : MeasurableSet B) {y : ι → X} (hyB : ∀ k, y k ∈ B) :
    (∑ k, Measure.dirac (y k)).restrict B = ∑ k, Measure.dirac (y k) := by
  ext s hs
  rw [Measure.restrict_apply hs]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ (hs.inter hB), Measure.dirac_apply' _ hs]
  by_cases hjs : y j ∈ s
  · have h_in : y j ∈ s ∩ B := ⟨hjs, hyB j⟩
    rw [indicator_of_mem h_in, indicator_of_mem hjs]
  · have h_not : y j ∉ s ∩ B := fun h ↦ hjs h.1
    rw [indicator_of_notMem h_not, indicator_of_notMem hjs]

/-- For atoms `y 0, …, y (m - 1)` listed by strictly increasing times, restricting their sum of
Dirac masses to the times strictly before `y k` keeps exactly the atoms of index less than `k`. -/
private lemma restrict_Ioo_sum_dirac_eq_prefix {Y : Type*} [MeasurableSpace Y] {S : ℝ}
    {A : Set Y} (hA : MeasurableSet A) {m : ℕ} {y : Fin m → ℝ × Y}
    (hyB : ∀ k, y k ∈ Ioc 0 S ×ˢ A) (hy_strict : StrictMono fun k ↦ (y k).1) (k : Fin m) :
    (∑ j, Measure.dirac (y j)).restrict (Ioo 0 (y k).1 ×ˢ A) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), Measure.dirac (y j) := by
  ext s hs
  rw [Measure.restrict_apply hs]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ (hs.inter (measurableSet_Ioo.prod hA))]
  by_cases hjk : (j : ℕ) < k
  · have hj_lt : j < k := hjk
    have hyj_mem : y j ∈ Ioo 0 (y k).1 ×ˢ A :=
      ⟨⟨(hyB j).1.1, hy_strict hj_lt⟩, (hyB j).2⟩
    simp only [hjk, ↓reduceIte, Measure.dirac_apply' _ hs]
    by_cases hjs : y j ∈ s
    · have h_in : y j ∈ s ∩ (Ioo 0 (y k).1 ×ˢ A) := ⟨hjs, hyj_mem⟩
      rw [indicator_of_mem h_in, indicator_of_mem hjs]
    · have h_not : y j ∉ s ∩ (Ioo 0 (y k).1 ×ˢ A) := fun h ↦ hjs h.1
      rw [indicator_of_notMem h_not, indicator_of_notMem hjs]
  · have hyj_not : y j ∉ Ioo 0 (y k).1 ×ˢ A := by
      rintro ⟨⟨_, hlt⟩, _⟩
      exact hjk (hy_strict.lt_iff_lt.mp hlt)
    have h_not : y j ∉ s ∩ (Ioo 0 (y k).1 ×ˢ A) := fun h ↦ hyj_not h.2
    simp only [hjk, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
    rw [indicator_of_notMem h_not]

/-- If adding each atom to the configuration of the strictly earlier ones does not change `F`, and
`F 0 = 0`, then `F` vanishes on the whole finite configuration. -/
private lemma eq_zero_of_sum_dirac_step {Y : Type*} [MeasurableSpace Y] {S : ℝ}
    {A : Set Y} (hA : MeasurableSet A) {F : Measure (ℝ × Y) → ℝ} (hF0 : F 0 = 0)
    {m : ℕ} {y : Fin m → ℝ × Y} (hyB : ∀ k, y k ∈ Ioc 0 S ×ˢ A)
    (hy_strict : StrictMono fun k ↦ (y k).1)
    (hstep : ∀ k, F ((∑ j, Measure.dirac (y j)).restrict (Ioo 0 (y k).1 ×ˢ A) +
      Measure.dirac (y k)) = F ((∑ j, Measure.dirac (y j)).restrict (Ioo 0 (y k).1 ×ˢ A))) :
    F (∑ j, Measure.dirac (y j)) = 0 := by
  have hprefix := restrict_Ioo_sum_dirac_eq_prefix hA hyB hy_strict
  have htele (n : ℕ) (hn : n ≤ m) :
      F (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < n), Measure.dirac (y j)) = 0 := by
    induction n with
    | zero =>
      have hemp : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, hF0]
    | succ n ih =>
      let k : Fin m := ⟨n, hn⟩
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < n + 1) =
          insert k (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < n) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k]; omega
      have hnot_mem : k ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < n) := by
        simp [k]
      rw [hfilt, Finset.sum_insert hnot_mem, add_comm, ← hprefix k, hstep k, hprefix k]
      exact ih (Nat.le_of_succ_le hn)
  have hall_m : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < m) = Finset.univ := by
    ext j; simp
  rw [← hall_m]
  exact htele m le_rfl

/-- The terms of an independent sequence of law `Q` have almost surely pairwise distinct times when
`Q` charges no single time. -/
private lemma ae_infinitePi_fst_ne {Y : Type*} [MeasurableSpace Y] {Q : Measure (ℝ × Y)}
    [IsProbabilityMeasure Q] (hQ_null_t : ∀ t : ℝ, Q {z : ℝ × Y | z.1 = t} = 0) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ i j : ℕ, i ≠ j → (x i).1 ≠ (x j).1 := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h ↦ (h hij).elim
  · have hind : IndepFun (fun x : ℕ → ℝ × Y ↦ x i) (fun x : ℕ → ℝ × Y ↦ x j)
        (Measure.infinitePi fun _ : ℕ ↦ Q) :=
      (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).indepFun hij
    have hpair : (Measure.infinitePi fun _ : ℕ ↦ Q).map
        (fun x : ℕ → ℝ × Y ↦ (x i, x j)) = Q.prod Q := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) j).map_eq]
    have hdiag_m : MeasurableSet {w : (ℝ × Y) × (ℝ × Y) | w.1.1 = w.2.1} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
    have hdiag0 : (Q.prod Q) {w : (ℝ × Y) × (ℝ × Y) | w.1.1 = w.2.1} = 0 := by
      rw [Measure.prod_apply hdiag_m]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w₁ ↦ ?_)
      change Q (Prod.mk w₁ ⁻¹' {w : (ℝ × Y) × (ℝ × Y) | w.1.1 = w.2.1}) = 0
      have hslice : Prod.mk w₁ ⁻¹' {w : (ℝ × Y) × (ℝ × Y) | w.1.1 = w.2.1} =
          {w₂ : ℝ × Y | w₂.1 = w₁.1} := by ext w₂; simp [eq_comm]
      rw [hslice]; exact hQ_null_t w₁.1
    have hne_ae : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), (x i).1 ≠ (x j).1 := by
      rw [ae_iff]
      have hpre : {x : ℕ → ℝ × Y | ¬ (x i).1 ≠ (x j).1} =
          (fun x : ℕ → ℝ × Y ↦ (x i, x j)) ⁻¹' {w | w.1.1 = w.2.1} := by
        ext x; simp
      rw [hpre, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        hdiag_m, hpair, hdiag0]
    exact hne_ae.mono fun x hx _ ↦ hx

/-- Let `ν` be a finite measure carried by `B` which charges no single time. A measurable property
which holds for every finite sum of Dirac masses at points of `B` with strictly increasing times
holds almost surely under the finite Poisson law of intensity `ν`. -/
private lemma ae_finitePoissonLawOf_of_sum_dirac {Y : Type*} [MeasurableSpace Y]
    {ν : Measure (ℝ × Y)} [IsFiniteMeasure ν] {B : Set (ℝ × Y)} (hνB : ∀ᵐ z ∂ν, z ∈ B)
    (hν_null_t : ∀ t : ℝ, ν {z : ℝ × Y | z.1 = t} = 0) {p : Measure (ℝ × Y) → Prop}
    (hp_m : MeasurableSet {ξ | p ξ})
    (hp : ∀ (m : ℕ) (y : Fin m → ℝ × Y), (∀ k, y k ∈ B) → StrictMono (fun k ↦ (y k).1) →
      p (∑ k, Measure.dirac (y k))) :
    ∀ᵐ ξ ∂ν.finitePoissonLawOf, p ξ := by
  by_cases hν0 : ν = 0
  · rw [hν0, Measure.finitePoissonLawOf_zero]
    refine (ae_dirac_iff hp_m).mpr ?_
    simpa using hp 0 Fin.elim0 (fun k ↦ k.elim0) (fun k ↦ k.elim0)
  let : NeZero ν := ⟨hν0⟩
  let r : ℝ≥0 := (ν univ).toNNReal
  let Q : Measure (ℝ × Y) := (ν univ)⁻¹ • ν
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    dsimp only [Q]
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (NeZero.ne (ν univ)) (measure_ne_top ν _)]⟩
  have hQ_B : ∀ᵐ z ∂Q, z ∈ B := Measure.ae_smul_measure hνB _
  have hQ_null_t (t : ℝ) : Q {z : ℝ × Y | z.1 = t} = 0 := by
    dsimp only [Q]
    rw [smul_apply, smul_eq_mul, hν_null_t t, mul_zero]
  let φ : ℕ × (ℕ → ℝ × Y) → Measure (ℝ × Y) :=
    fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
  have hφ_m : Measurable φ :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hlaw_eq : ν.finitePoissonLawOf =
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)).map φ := by
    rw [Measure.finitePoissonLawOf_def]
    exact finitePoissonLaw_eq_map_prod_infinitePi r Q
  have hall_B : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ i : ℕ, x i ∈ B := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae hQ_B
  have hprod_ae : ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)),
      (∀ i : ℕ, p.2 i ∈ B) ∧ ∀ i j : ℕ, i ≠ j → (p.2 i).1 ≠ (p.2 j).1 :=
    Measure.quasiMeasurePreserving_snd.ae (hall_B.and (ae_infinitePi_fst_ne hQ_null_t))
  rw [hlaw_eq]
  refine (ae_map_iff hφ_m.aemeasurable hp_m).mpr ?_
  filter_upwards [hprod_ae] with ⟨m, x⟩ ⟨hxB, hxne⟩
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m ↦ (x i).1)
  let y : Fin m → ℝ × Y := fun k ↦ x (σ k)
  have hyB (k : Fin m) : y k ∈ B := hxB (σ k)
  have hy_mono : Monotone (fun k : Fin m ↦ (y k).1) :=
    Tuple.monotone_sort (fun i : Fin m ↦ (x i).1)
  have hy_strict : StrictMono (fun k : Fin m ↦ (y k).1) := by
    intro a b hab
    refine lt_of_le_of_ne (hy_mono hab.le) ?_
    exact hxne (σ a) (σ b) (fun h ↦ hab.ne (σ.injective (Fin.ext h)))
  have hφ_eq : φ (m, x) = ∑ k : Fin m, Measure.dirac (y k) := by
    dsimp only [φ, y]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i))]
    exact (Equiv.sum_comp σ (fun i : Fin m ↦ Measure.dirac (x i))).symm
  rw [hφ_eq]
  exact hp m y hyB hy_strict

lemma eq_zero_of_mecke_step_zero {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ)
    (hF0 : F 0 = 0)
    (hstep_ae : ∀ᵐ q ∂(((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)).prod (μ_t.prod μ_y).poissonLaw),
      F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) =
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A))) :
    F =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hΛB : Λ B < ∞ := by
    dsimp only [Λ, B]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hμ_t hμ_yA
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hm_res_Ioo := measurable_restrict_Ioo_param hA
  let diff_fn : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞ := fun q ↦
    B.indicator (fun _ ↦ 1) q.1 *
      ENNReal.ofReal |F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) -
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A))|
  have hm_diff : Measurable diff_fn := by
    have hm1 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ B.indicator (1 : ℝ × Y → ℝ≥0∞) q.1 :=
      (measurable_one.indicator hB).comp measurable_fst
    have hm2 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) :=
      hFm.comp (hm_res_Ioo.add (Measure.measurable_dirac.comp measurable_fst))
    have hm3 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A)) :=
      hFm.comp hm_res_Ioo
    exact hm1.mul ((hm2.sub hm3).norm.ennreal_ofReal)
  have hmecke := hp.lintegral_mecke hm_diff
  simp only [id_eq] at hmecke
  have hrhs0 : ∫⁻ p, ∫⁻ μ, diff_fn (p, μ + Measure.dirac p) ∂P₀ ∂Λ = 0 := by
    have hshift (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
        diff_fn (p, μ + Measure.dirac p) = diff_fn (p, μ) := by
      dsimp only [diff_fn]
      have hnot : p ∉ Ioo 0 p.1 ×ˢ A := fun h ↦ lt_irrefl p.1 h.1.2
      have hdir0 : (Measure.dirac p).restrict (Ioo 0 p.1 ×ˢ A) = 0 :=
        Measure.restrict_eq_zero.mpr
          (by rw [Measure.dirac_apply' _ (measurableSet_Ioo.prod hA)]; simp [hnot])
      rw [Measure.restrict_add, hdir0, add_zero]
    simp_rw [hshift]
    have h_prod : ∫⁻ p, ∫⁻ μ, diff_fn (p, μ) ∂P₀ ∂Λ =
        ∫⁻ q, diff_fn q ∂((Λ.restrict B).prod P₀) := by
      calc ∫⁻ p, ∫⁻ μ, diff_fn (p, μ) ∂P₀ ∂Λ
          = ∫⁻ p in B, ∫⁻ μ, diff_fn (p, μ) ∂P₀ ∂Λ := by
            rw [← lintegral_indicator hB]
            refine lintegral_congr fun p ↦ ?_
            by_cases hpB : p ∈ B <;> simp [diff_fn, hpB]
        _ = ∫⁻ q, diff_fn q ∂((Λ.restrict B).prod P₀) :=
            (lintegral_prod diff_fn hm_diff.aemeasurable).symm
    rw [h_prod]
    exact lintegral_eq_zero_of_ae_eq_zero (hstep_ae.mono fun q hq ↦ by simp [diff_fn, hq])
  rw [hrhs0] at hmecke
  let ψ : Measure (ℝ × Y) → ℝ≥0∞ := fun ξ ↦
    {ξ : Measure (ℝ × Y) | ξ B < ∞}.indicator (fun ξ ↦ ∫⁻ p in B, diff_fn (p, ξ) ∂ξ) ξ
  have hψ_m : Measurable ψ :=
    Measure.measurable_indicator_lt_top_setLIntegral hB hm_diff
  have hψ_ae0 : ∀ᵐ μ ∂P₀, ψ (μ.restrict B) = 0 := by
    have hle : ∀ᵐ μ ∂P₀, ψ (μ.restrict B) ≤ ∫⁻ p, diff_fn (p, μ) ∂μ := by
      filter_upwards [hp.ae_lt_top hB hΛB] with μ hμB
      have hfin_res : (μ.restrict B) B < ∞ := by
        rw [Measure.restrict_apply hB, inter_self]; exact hμB
      dsimp only [ψ]
      rw [indicator_of_mem hfin_res, Measure.restrict_restrict hB, inter_self]
      have hcongr : ∫⁻ p in B, diff_fn (p, μ.restrict B) ∂μ = ∫⁻ p in B, diff_fn (p, μ) ∂μ := by
        refine setLIntegral_congr_fun hB fun p hpB ↦ ?_
        have hsub : Ioo 0 p.1 ×ˢ A ⊆ B :=
          Set.prod_mono (fun x hx ↦ ⟨hx.1, hx.2.le.trans hpB.1.2⟩) Subset.rfl
        have hres_eq : (μ.restrict B).restrict (Ioo 0 p.1 ×ˢ A) =
            μ.restrict (Ioo 0 p.1 ×ˢ A) :=
          Measure.restrict_restrict_of_subset hsub
        dsimp only [diff_fn]
        rw [hres_eq]
      rw [hcongr]
      exact setLIntegral_le_lintegral B _
    exact (lintegral_eq_zero_iff (hψ_m.comp (Measure.measurable_restrict hB))).mp
      (le_antisymm ((lintegral_mono_ae hle).trans (by rw [hmecke])) bot_le)
  let ν : Measure (ℝ × Y) := Λ.restrict B
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΛB.ne
  have hmap := Measure.map_restrict_poissonLaw_eq_finitePoissonLawOf Λ hB hΛB.ne
  have hψ_law0 : ∀ᵐ ξ ∂ν.finitePoissonLawOf, ψ ξ = 0 := by
    rw [← hmap]
    exact (ae_map_iff (Measure.measurable_restrict hB).aemeasurable
      (measurableSet_eq_fun hψ_m measurable_const)).mpr hψ_ae0
  have hν_B : ∀ᵐ z ∂ν, z ∈ B := ae_restrict_mem hB
  have hν_null_t (t : ℝ) : ν {z : ℝ × Y | z.1 = t} = 0 := by
    have hsub : {z : ℝ × Y | z.1 = t} ⊆ {t} ×ˢ (univ : Set Y) := fun z hz ↦ ⟨hz, mem_univ z.2⟩
    refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      (measure_mono_null hsub ?_)
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hψF_m : MeasurableSet {ξ | ψ ξ = 0 → F ξ = 0} :=
    (measurableSet_eq_fun hψ_m measurable_const).imp (measurableSet_eq_fun hFm measurable_const)
  have hψF : ∀ᵐ ξ ∂ν.finitePoissonLawOf, ψ ξ = 0 → F ξ = 0 := by
    refine ae_finitePoissonLawOf_of_sum_dirac hν_B hν_null_t hψF_m fun m y hyB hy_strict hψ_ξ ↦ ?_
    refine eq_zero_of_sum_dirac_step hA hF0 hyB hy_strict fun k ↦ ?_
    let ξ : Measure (ℝ × Y) := ∑ k : Fin m, Measure.dirac (y k)
    have hξ_fin : ξ B < ∞ := by
      dsimp only [ξ]
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ hB]
      exact (indicator_le_self _ _ _).trans_lt ENNReal.one_lt_top
    change ψ ξ = 0 at hψ_ξ
    dsimp only [ψ] at hψ_ξ
    rw [indicator_of_mem hξ_fin] at hψ_ξ
    have hres_ξ : ξ.restrict B = ξ := restrict_sum_dirac_eq_self hB hyB
    rw [hres_ξ] at hψ_ξ
    change ∫⁻ p, diff_fn (p, ξ) ∂ξ = 0 at hψ_ξ
    have hsum_eq : (∫⁻ p, diff_fn (p, ξ) ∂ξ) =
        ∑ j : Fin m, diff_fn (y j, ξ) := by
      conv_lhs => dsimp only [ξ]; rw [lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact lintegral_dirac' (f := fun p ↦ diff_fn (p, ξ)) (y j)
        (hm_diff.comp (measurable_id.prodMk measurable_const))
    rw [hsum_eq] at hψ_ξ
    have hk0 : diff_fn (y k, ξ) = 0 :=
      nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := fun j : Fin m ↦ diff_fn (y j, ξ))
        (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans hψ_ξ.le)
    dsimp only [diff_fn] at hk0
    rw [indicator_of_mem (hyB k), one_mul, ENNReal.ofReal_eq_zero] at hk0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hk0)
  have hF_law0 : ∀ᵐ ξ ∂ν.finitePoissonLawOf, F ξ = 0 := by
    filter_upwards [hψF, hψ_law0] with ξ h h0 using h h0
  rw [← hmap] at hF_law0
  have hF_res0 : ∀ᵐ μ ∂P₀, F (μ.restrict B) = 0 :=
    (ae_map_iff (Measure.measurable_restrict hB).aemeasurable
      (measurableSet_eq_fun hFm measurable_const)).mp hF_law0
  exact hF_res0.mono fun μ hμ ↦ by rwa [hF_supp μ] at hμ

lemma condSliceZero_productLeftHistory
    {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ]
    (Λ₁ Λ₂ : Measure (ℝ × Y)) [IsFiniteMeasure Λ₁] [IsFiniteMeasure Λ₂]
    (r : ℝ)
    {f : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ}
    (hf_m : Measurable f)
    (hf_int : Integrable f ((Λ₁.prod Λ₂).prod Λ.poissonLaw))
    (h_rect : ∀ (U₁ U₂ : Set (ℝ × Y)) (E : Set (Measure (ℝ × Y))),
      MeasurableSet U₁ → MeasurableSet U₂ → MeasurableSet[productLeftHistory Y r] E →
      ∫ z in (U₁ ×ˢ U₂) ×ˢ E, f z ∂((Λ₁.prod Λ₂).prod Λ.poissonLaw) = 0) :
    ∀ᵐ p ∂Λ₁, ∀ᵐ q ∂Λ₂,
      Integrable (fun μ ↦ f ((p, q), μ)) Λ.poissonLaw ∧
      Λ.poissonLaw[fun μ ↦ f ((p, q), μ) | productLeftHistory Y r] =ᵐ[Λ.poissonLaw] 0 := by
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let P_tri : Measure (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) := (Λ₁.prod Λ₂).prod P₀
  have hf_pq_int : ∀ᵐ pq ∂(Λ₁.prod Λ₂), Integrable (fun μ ↦ f (pq, μ)) P₀ :=
    hf_int.prod_right_ae
  have hIio : MeasurableSet (Iio r ×ˢ (univ : Set Y)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hIci : MeasurableSet (Ici r ×ˢ (univ : Set Y)) :=
    measurableSet_Ici.prod MeasurableSet.univ
  have hcompl : (Iio r ×ˢ (univ : Set Y))ᶜ = Ici r ×ˢ (univ : Set Y) := by
    ext ⟨t, y⟩; simp [not_lt]
  let Φ₀ : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ := fun z ↦
    ∫ ν, f (z.1, z.2 + ν.restrict (Ici r ×ˢ univ)) ∂P₀
  have hm_comp₀ : Measurable fun w : (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) × Measure (ℝ × Y) ↦
      f (w.1.1, w.1.2 + w.2.restrict (Ici r ×ˢ univ)) :=
    hf_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add
        ((Measure.measurable_restrict hIci).comp measurable_snd)))
  have hΦ₀_m : Measurable Φ₀ := hm_comp₀.stronglyMeasurable.integral_prod_right'.measurable
  let ρ : (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) →
      (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) :=
    fun z ↦ (z.1, z.2.restrict (Iio r ×ˢ univ))
  let Φ : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ := fun z ↦ Φ₀ (ρ z)
  have hρ_amb : Measurable ρ :=
    measurable_fst.prodMk ((Measure.measurable_restrict hIio).comp measurable_snd)
  have hΦ_int : Integrable Φ P_tri := by
    have h_map_mp : MeasurePreserving
        (fun w : Measure (ℝ × Y) × Measure (ℝ × Y) ↦
          w.1.restrict (Iio r ×ˢ univ) + w.2.restrict (Ici r ×ˢ univ))
        (P₀.prod P₀) P₀ := by
      have hsplit := measurePreserving_restrict_split (Λ := Λ) hIio
      simpa only [hcompl] using hsplit
    have hprod_mp : MeasurePreserving
        (fun z : ((ℝ × Y) × (ℝ × Y)) × (Measure (ℝ × Y) × Measure (ℝ × Y)) ↦
          (z.1, z.2.1.restrict (Iio r ×ˢ univ) + z.2.2.restrict (Ici r ×ˢ univ)))
        ((Λ₁.prod Λ₂).prod (P₀.prod P₀)) P_tri :=
      (MeasurePreserving.id (Λ₁.prod Λ₂)).prod h_map_mp
    have h_assoc := MeasureTheory.measurePreserving_prodAssoc (Λ₁.prod Λ₂) P₀ P₀
    have hmp := hprod_mp.comp h_assoc
    exact (hmp.integrable_comp_of_integrable hf_int).integral_prod_left
  have hΦ_ae0 : Φ =ᵐ[P_tri] 0 := by
    let Q_map : Measure (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) := P_tri.map ρ
    have hQ_fin : IsFiniteMeasure Q_map :=
      ⟨by dsimp only [Q_map]; rw [Measure.map_apply hρ_amb MeasurableSet.univ, preimage_univ]
          exact measure_lt_top P_tri univ⟩
    have hΦ₀_int_Q : Integrable Φ₀ Q_map :=
      (integrable_map_measure hΦ₀_m.aestronglyMeasurable hρ_amb.aemeasurable).mpr hΦ_int
    have h_set_Q (W : Set ((ℝ × Y) × (ℝ × Y))) (F_set : Set (Measure (ℝ × Y)))
        (hW : MeasurableSet W) (hF_set : MeasurableSet F_set) :
        ∫ z in W ×ˢ F_set, Φ₀ z ∂Q_map = 0 := by
      let E : Set (Measure (ℝ × Y)) :=
        (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio r ×ˢ univ)) ⁻¹' F_set
      have hE : MeasurableSet[productLeftHistory Y r] E := by
        rw [productLeftHistory_eq_comap_restrict_Iio r]
        exact ⟨F_set, hF_set, rfl⟩
      have hE_amb : MeasurableSet E := productLeftHistory_le r E hE
      have hs_amb : MeasurableSet (W ×ˢ E) := hW.prod hE_amb
      have hpre : ρ ⁻¹' (W ×ˢ F_set) = W ×ˢ E := rfl
      have h_map_int : ∫ z in W ×ˢ F_set, Φ₀ z ∂Q_map = ∫ z in W ×ˢ E, Φ z ∂P_tri := by
        rw [setIntegral_map (hW.prod hF_set) hΦ₀_m.aestronglyMeasurable hρ_amb.aemeasurable, hpre]
      rw [h_map_int]
      have h_eq1 : ∫ z in W ×ˢ E, Φ z ∂P_tri =
          ∫ pq in W, ∫ μ in E, Φ (pq, μ) ∂P₀ ∂(Λ₁.prod Λ₂) := by
        rw [← integral_indicator hs_amb, ← integral_indicator hW]
        have hind_eq : (fun z ↦ (W ×ˢ E).indicator Φ z) =
            fun z ↦ W.indicator (fun pq ↦ E.indicator (fun μ ↦ Φ (pq, μ)) z.2) z.1 := by
          ext ⟨pq, μ⟩; by_cases hpq : pq ∈ W <;> by_cases hμ : μ ∈ E <;> simp [hpq, hμ]
        rw [hind_eq, integral_prod _ ((hΦ_int.indicator hs_amb).congr (ae_of_all _ fun z ↦
          congrFun hind_eq z))]
        refine integral_congr_ae (ae_of_all _ fun pq ↦ ?_)
        by_cases hpq : pq ∈ W <;> simp [hpq, integral_indicator hE_amb]
      have h_eq2 (W₀ : Set ((ℝ × Y) × (ℝ × Y))) (hW₀ : MeasurableSet W₀) :
          ∫ z in W₀ ×ˢ E, f z ∂P_tri =
            ∫ pq in W₀, ∫ μ in E, f (pq, μ) ∂P₀ ∂(Λ₁.prod Λ₂) := by
        rw [← integral_indicator (hW₀.prod hE_amb), ← integral_indicator hW₀]
        have hind_eq : (fun z ↦ (W₀ ×ˢ E).indicator f z) =
            fun z ↦ W₀.indicator (fun pq ↦ E.indicator (fun μ ↦ f (pq, μ)) z.2) z.1 := by
          ext ⟨pq, μ⟩; by_cases hpq : pq ∈ W₀ <;> by_cases hμ : μ ∈ E <;> simp [hpq, hμ]
        rw [hind_eq, integral_prod _ ((hf_int.indicator (hW₀.prod hE_amb)).congr
          (ae_of_all _ fun z ↦ congrFun hind_eq z))]
        refine integral_congr_ae (ae_of_all _ fun pq ↦ ?_)
        by_cases hpq : pq ∈ W₀ <;> simp [hpq, P₀, integral_indicator hE_amb]
      have h_inner : (fun pq : (ℝ × Y) × (ℝ × Y) ↦ ∫ μ in E, Φ (pq, μ) ∂P₀) =ᵐ[Λ₁.prod Λ₂]
          fun pq ↦ ∫ μ in E, f (pq, μ) ∂P₀ := by
        filter_upwards [hf_pq_int] with pq hpq_int
        have hce := condExp_productLeftHistory_eq_integral (Λ := Λ) r
          (hf_m.comp (measurable_const.prodMk measurable_id)) hpq_int
        exact (setIntegral_congr_ae hE_amb (hce.mono fun μ hμ _ ↦ hμ.symm)).trans
          (setIntegral_condExp (productLeftHistory_le r) hpq_int hE)
      rw [h_eq1, setIntegral_congr_ae hW (h_inner.mono fun _ h _ ↦ h), ← h_eq2 W hW]
      have h_rect_W : ∀ W₀, MeasurableSet W₀ →
          ∫ z in W₀ ×ˢ E, f z ∂P_tri = 0 := by
        let S_pq : Set (Set ((ℝ × Y) × (ℝ × Y))) :=
          image2 (· ×ˢ ·) {U₁ : Set (ℝ × Y) | MeasurableSet U₁}
            {U₂ : Set (ℝ × Y) | MeasurableSet U₂}
        have hgen_pq : (inferInstance : MeasurableSpace ((ℝ × Y) × (ℝ × Y))) =
            MeasurableSpace.generateFrom S_pq := generateFrom_prod.symm
        have hpi_pq : IsPiSystem S_pq := isPiSystem_prod
        have hfE_prod : Integrable
            (fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦ E.indicator (fun μ ↦ f (z.1, μ)) z.2)
            P_tri :=
          (hf_int.indicator (MeasurableSet.univ.prod hE_amb)).congr (ae_of_all _ fun z ↦ by
            rcases z with ⟨pq, μ⟩; by_cases hμ : μ ∈ E <;> simp [hμ])
        have hfE_int : Integrable (fun pq : (ℝ × Y) × (ℝ × Y) ↦ ∫ μ in E, f (pq, μ) ∂P₀)
            (Λ₁.prod Λ₂) :=
          hfE_prod.integral_prod_left.congr (ae_of_all _ fun _ ↦ integral_indicator hE_amb)
        have huniv_pq : ∫ pq, (∫ μ in E, f (pq, μ) ∂P₀) ∂(Λ₁.prod Λ₂) = 0 := by
          rw [← setIntegral_univ, ← univ_prod_univ (α := ℝ × Y) (β := ℝ × Y),
            ← h_eq2 (univ ×ˢ univ) (MeasurableSet.univ.prod MeasurableSet.univ)]
          exact h_rect univ univ E MeasurableSet.univ MeasurableSet.univ hE
        have hS_pq : ∀ W₀ ∈ S_pq, ∫ pq in W₀, (∫ μ in E, f (pq, μ) ∂P₀) ∂(Λ₁.prod Λ₂) = 0 := by
          rintro W₀ ⟨U₁, hU₁, U₂, hU₂, rfl⟩
          rw [← h_eq2 _ (hU₁.prod hU₂)]
          exact h_rect U₁ U₂ E hU₁ hU₂ hE
        intro W₀ hW₀
        rw [h_eq2 W₀ hW₀]
        exact TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl hgen_pq hpi_pq hfE_int huniv_pq hS_pq
          W₀ hW₀
      exact h_rect_W W hW
    let S_pi : Set (Set (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y))) :=
      image2 (· ×ˢ ·) {W : Set ((ℝ × Y) × (ℝ × Y)) | MeasurableSet W}
        {F_set : Set (Measure (ℝ × Y)) | MeasurableSet F_set}
    have hgen_Q :
        (inferInstance : MeasurableSpace (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y))) =
          MeasurableSpace.generateFrom S_pi := generateFrom_prod.symm
    have hpi_Q : IsPiSystem S_pi := isPiSystem_prod
    have huniv_Q : ∫ z, Φ₀ z ∂Q_map = 0 := by
      rw [← setIntegral_univ]
      simpa only [univ_prod_univ] using h_set_Q univ univ MeasurableSet.univ MeasurableSet.univ
    have hS_Q : ∀ s ∈ S_pi, ∫ z in s, Φ₀ z ∂Q_map = 0 := by
      rintro s ⟨W, hW, F_set, hF_set, rfl⟩
      exact h_set_Q W F_set hW hF_set
    have hall_Q :=
      TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl hgen_Q hpi_Q hΦ₀_int_Q huniv_Q hS_Q
    have hΦ₀_ae0 : ∀ᵐ z ∂Q_map, Φ₀ z = 0 :=
      hΦ₀_int_Q.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall_Q s hs
    exact (ae_map_iff hρ_amb.aemeasurable
      (measurableSet_eq_fun hΦ₀_m measurable_const)).mp hΦ₀_ae0
  have h_swap := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hΦ_ae0)
  have h_swap_int := Measure.ae_ae_of_ae_prod hf_pq_int
  filter_upwards [h_swap_int, h_swap] with p hp_int hp_Φ
  filter_upwards [hp_int, hp_Φ] with q hq_int hq_Φ
  refine ⟨hq_int, ?_⟩
  exact (condExp_productLeftHistory_eq_integral (Λ := Λ) r
    (hf_m.comp (measurable_const.prodMk measurable_id)) hq_int).trans hq_Φ

end PointRemoval

end TauCeti.Probability.ClarkOcone
