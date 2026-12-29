/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedPathCouplingAux
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Data.Finset.Sort

/-! # Finite Brownian chamber entrance laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws

/-- The two-time entrance law is the entrance measure followed by the Doob kernel,
as in `brownianChamberEntranceMeasure_comp`. -/
noncomputable def brownianChamberEntrancePairLaw (n : ℕ) (s q : ℝ≥0) :
    Measure (BrownianChamber n × BrownianChamber n) :=
  brownianChamberEntranceMeasure n s ⊗ₘ brownianChamberDoobKernel q

/-- The two-time entrance law has mass one, by
`brownianChamberEntranceMeasure_isProbabilityMeasure` and `brownianChamberDoobKernel_isMarkov`. -/
theorem brownianChamberEntrancePairLaw_isProbabilityMeasure (n : ℕ) (s q : ℝ≥0)
    (hs : 0 < s) : IsProbabilityMeasure (brownianChamberEntrancePairLaw n s q) := by
  -- The entrance measure and transition kernel both have unit mass.
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov q
  constructor
  rw [brownianChamberEntrancePairLaw, Measure.compProd_apply_univ, measure_univ]

/-- The two-time law has the iterated rectangle formula, by `Measure.compProd_apply_prod`. -/
theorem brownianChamberEntrancePairLaw_rectangle (n : ℕ) (s q : ℝ≥0) (hs : 0 < s)
    {A B : Set (BrownianChamber n)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    brownianChamberEntrancePairLaw n s q (A ×ˢ B) =
      ∫⁻ x in A, brownianChamberDoobKernel q x B ∂brownianChamberEntranceMeasure n s := by
  -- Integrate the transition probability over the first coordinate.
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov q
  exact Measure.compProd_apply_prod hA hB

/-- Deleting the later time leaves the entrance law, by `Measure.fst_compProd`. -/
theorem brownianChamberEntrancePairLaw_fst (n : ℕ) (s q : ℝ≥0) (hs : 0 < s) :
    (brownianChamberEntrancePairLaw n s q).fst = brownianChamberEntranceMeasure n s := by
  -- Unit mass of the kernel removes the second coordinate.
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov q
  exact Measure.fst_compProd _ _

/-- Deleting the first time gives the entrance law at the later time, by
`brownianChamberEntranceMeasure_comp`. -/
theorem brownianChamberEntrancePairLaw_snd (n : ℕ) (s q : ℝ≥0) (hs : 0 < s) :
    (brownianChamberEntrancePairLaw n s q).snd = brownianChamberEntranceMeasure n (s + q) := by
  -- Compose the entrance law with the literal Doob transition.
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n s hs
  let : IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov q
  rw [brownianChamberEntrancePairLaw, Measure.snd_compProd]
  exact brownianChamberEntranceMeasure_comp s q hs

/-- The entrance transition at the first time and the Doob transition at each
successor time, using `brownianChamberEntranceMeasure_comp`. -/
noncomputable def brownianChamberEntranceHistoryKernel (n : ℕ) (t : ℕ → ℝ≥0) :
    (k : ℕ) → Kernel (Fin k → BrownianChamber n) (BrownianChamber n)
  | 0 => Kernel.const _ (brownianChamberEntranceMeasure n (t 0))
  | k + 1 => (brownianChamberDoobKernel (t (k + 1) - t k)).comap
      (fun x => x (Fin.last k)) (measurable_pi_apply _)

/-- The history transitions are Markov kernels by
`brownianChamberEntranceMeasure_isProbabilityMeasure` and `brownianChamberDoobKernel_isMarkov`. -/
theorem brownianChamberEntranceHistoryKernel_isMarkov (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ) :
    IsMarkovKernel (brownianChamberEntranceHistoryKernel n t k) := by
  -- The first transition is the entrance law; successors are Doob transitions.
  cases k with
  | zero =>
    let : IsProbabilityMeasure (brownianChamberEntranceMeasure n (t 0)) :=
      brownianChamberEntranceMeasure_isProbabilityMeasure n (t 0) ht
    change IsMarkovKernel (Kernel.const _ (brownianChamberEntranceMeasure n (t 0)))
    infer_instance
  | succ k =>
    let : IsMarkovKernel (brownianChamberDoobKernel (n := n) (t (k + 1) - t k)) :=
      brownianChamberDoobKernel_isMarkov _
    change IsMarkovKernel ((brownianChamberDoobKernel _).comap
      (fun x : Fin (k + 1) → BrownianChamber n => x (Fin.last k)) (measurable_pi_apply _))
    infer_instance

/-- Finite entrance histories obtained by successive kernel products, following
`brownianChamberEntranceMeasure_comp` and `brownianChamberDoobKernel_semigroup`. -/
noncomputable def brownianChamberEntranceHistoryLaw (n : ℕ) (t : ℕ → ℝ≥0) :
    (k : ℕ) → Measure (Fin k → BrownianChamber n)
  | 0 => Measure.dirac Fin.elim0
  | k + 1 => (brownianChamberEntranceHistoryLaw n t k ⊗ₘ
      brownianChamberEntranceHistoryKernel n t k).map (fun p => Fin.snoc p.1 p.2)

/-- Every finite entrance history is a probability law, by
`brownianChamberEntranceHistoryKernel_isMarkov`. -/
theorem brownianChamberEntranceHistoryLaw_isProbabilityMeasure (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ) :
    IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t k) := by
  -- Induct over the number of observations, appending a Markov kernel each time.
  let : ∀ k, IsMarkovKernel (brownianChamberEntranceHistoryKernel n t k) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht
  induction k with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac Fin.elim0)
    infer_instance
  | succ k ih =>
    let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t k) := ih
    change IsProbabilityMeasure ((brownianChamberEntranceHistoryLaw n t k ⊗ₘ
      brownianChamberEntranceHistoryKernel n t k).map _)
    infer_instance

/-- Appending a chamber coordinate is measurable, as used in
`brownianChamberEntranceHistoryLaw`. -/
theorem measurable_snoc_history (n k : ℕ) :
    Measurable (fun p : (Fin k → BrownianChamber n) × BrownianChamber n =>
      (Fin.snoc p.1 p.2 : Fin (k + 1) → BrownianChamber n)) := by
  -- Each output coordinate is either an old coordinate or the new one.
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable (fun p : (Fin k → BrownianChamber n) ×
        BrownianChamber n => p.2))
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The successor law has the iterated integral formula from `Measure.compProd_apply`. -/
theorem brownianChamberEntranceHistoryLaw_succ_apply (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ) {A : Set (Fin (k + 1) → BrownianChamber n)}
    (hA : MeasurableSet A) :
    brownianChamberEntranceHistoryLaw n t (k + 1) A =
      ∫⁻ x, brownianChamberEntranceHistoryKernel n t k x
        {y | Fin.snoc x y ∈ A} ∂brownianChamberEntranceHistoryLaw n t k := by
  -- Unpack the pushforward and then the kernel product.
  let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t k) :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht k
  let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t k) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht k
  rw [brownianChamberEntranceHistoryLaw, Measure.map_apply (measurable_snoc_history n k) hA,
    Measure.compProd_apply (hA.preimage (measurable_snoc_history n k))]
  rfl

/-- Removing the last coordinate preserves the preceding law, by `Measure.fst_compProd`. -/
theorem brownianChamberEntranceHistoryLaw_dropLast (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun x i => x i.castSucc) = brownianChamberEntranceHistoryLaw n t k := by
  -- The projection of a snoc is its first component, and the kernel has unit mass.
  let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t k) :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht k
  let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t k) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht k
  have hproj : Measurable (fun x : Fin (k + 1) → BrownianChamber n =>
      fun i : Fin k => x i.castSucc) := by
    exact Measurable.of_eval (fun i => measurable_pi_apply _)
  rw [brownianChamberEntranceHistoryLaw, Measure.map_map hproj (measurable_snoc_history n k)]
  have heq : (fun x : Fin (k + 1) → BrownianChamber n => fun i : Fin k => x i.castSucc) ∘
      (fun p : (Fin k → BrownianChamber n) × BrownianChamber n => Fin.snoc p.1 p.2) =
      Prod.fst := by
    funext p i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  rw [heq]
  exact Measure.fst_compProd _ _

/-- The last coordinate of an entrance history has the entrance law at its time,
by `brownianChamberEntranceMeasure_comp`. -/
theorem brownianChamberEntranceHistoryLaw_last (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun x => x (Fin.last k)) = brownianChamberEntranceMeasure n (t k) := by
  -- Projecting a snoc to its last coordinate gives the second marginal.
  have hstep (j : ℕ) :
      (brownianChamberEntranceHistoryLaw n t (j + 1)).map
        (fun x => x (Fin.last j)) =
      brownianChamberEntranceHistoryKernel n t j ∘ₘ
        brownianChamberEntranceHistoryLaw n t j := by
    let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t j) :=
      brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht j
    let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t j) :=
      brownianChamberEntranceHistoryKernel_isMarkov n t ht j
    rw [brownianChamberEntranceHistoryLaw,
      Measure.map_map (measurable_pi_apply _) (measurable_snoc_history n j)]
    have heq : (fun x : Fin (j + 1) → BrownianChamber n => x (Fin.last j)) ∘
        (fun p : (Fin j → BrownianChamber n) × BrownianChamber n => Fin.snoc p.1 p.2) =
        Prod.snd := by
      funext p
      simp only [Function.comp_apply, Fin.snoc_last]
    rw [heq]
    exact Measure.snd_compProd _ _
  induction k with
  | zero =>
    -- The initial kernel is constant and the empty history has unit mass.
    rw [hstep, brownianChamberEntranceHistoryKernel, Measure.const_comp]
    simp only [brownianChamberEntranceHistoryLaw, Measure.dirac_apply_of_mem
      (Set.mem_univ _), one_smul]
  | succ k ih =>
    -- Transfer the previous last-coordinate law through the literal Doob kernel.
    rw [hstep, brownianChamberEntranceHistoryKernel]
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map,
      ih (fun i j hij hj => hmono i j hij (Nat.le_succ_of_le hj))]
    rw [brownianChamberEntranceMeasure_comp (t k) (t (k + 1) - t k)
      (lt_of_lt_of_le ht (hmono 0 k (Nat.zero_le k) (Nat.le_succ k))),
      add_tsub_cancel_of_le (hmono k (k + 1) (Nat.le_succ k) le_rfl)]

/-- Restriction to an initial segment preserves the entrance history law, by
`brownianChamberEntranceHistoryLaw_dropLast`. -/
theorem brownianChamberEntranceHistoryLaw_prefix (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) {j k : ℕ} (hjk : j ≤ k) :
    (brownianChamberEntranceHistoryLaw n t k).map
      (fun x i => x (Fin.castLE hjk i)) = brownianChamberEntranceHistoryLaw n t j := by
  -- Delete final coordinates one at a time, keeping the remaining indices fixed.
  induction k, hjk using Nat.le_induction with
  | base =>
    have heq : (fun x : Fin j → BrownianChamber n =>
        fun i => x (Fin.castLE (le_refl j) i)) = id := rfl
    rw [heq, Measure.map_id]
  | succ k hjk ih =>
    have hp : Measurable (fun x : Fin k → BrownianChamber n =>
        fun i => x (Fin.castLE hjk i)) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    have hd : Measurable (fun x : Fin (k + 1) → BrownianChamber n =>
        fun i : Fin k => x i.castSucc) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    have heq : (fun x : Fin (k + 1) → BrownianChamber n =>
        fun i => x (Fin.castLE (Nat.le_succ_of_le hjk) i)) =
        (fun x : Fin k → BrownianChamber n => fun i => x (Fin.castLE hjk i)) ∘
          (fun x : Fin (k + 1) → BrownianChamber n => fun i : Fin k => x i.castSucc) := rfl
    rw [heq, ← Measure.map_map hp hd,
      brownianChamberEntranceHistoryLaw_dropLast n t ht k, ih]

/-- Transport of a retained history and its transition, by
`map_compProd_of_map_kernel_eq`. -/
theorem map_compProd_history {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    {f : α → β} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  -- Transport both the retained history and the kernel input by the same map.
  apply map_compProd_of_map_kernel_eq μ (κ.comap f hf) κ hf measurable_id
  exact Kernel.map_id _

/-- A one-time history is the entrance measure with its single coordinate,
by `brownianChamberEntranceHistoryLaw` and `brownianChamberEntranceHistoryKernel`. -/
theorem brownianChamberEntranceHistoryLaw_one (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) :
    brownianChamberEntranceHistoryLaw n t 1 =
      (brownianChamberEntranceMeasure n (t 0)).map (fun y (_ : Fin 1) => y) := by
  -- The empty history is deterministic, so its kernel product is a pushforward.
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure n (t 0)) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure n (t 0) ht
  have hd : Measure.dirac (Fin.elim0 : Fin 0 → BrownianChamber n) ⊗ₘ
      Kernel.const _ (brownianChamberEntranceMeasure n (t 0)) =
      (brownianChamberEntranceMeasure n (t 0)).map (Prod.mk Fin.elim0) := by
    ext A hA
    rw [Measure.dirac_compProd_apply₀ hA.nullMeasurableSet,
      Measure.map_apply measurable_prodMk_left hA]
    rfl
  rw [brownianChamberEntranceHistoryLaw, brownianChamberEntranceHistoryLaw,
    brownianChamberEntranceHistoryKernel, hd]
  rw [Measure.map_map (measurable_snoc_history n 0) measurable_prodMk_left]
  congr 1

/-- Deleting the first observation preserves the entrance history at shifted times,
by `brownianChamberEntranceMeasure_comp`. -/
theorem brownianChamberEntranceHistoryLaw_dropFirst (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (h01 : t 0 ≤ t 1) (k : ℕ) :
    (brownianChamberEntranceHistoryLaw n t (k + 2)).map
      (fun x i => x i.succ) =
      brownianChamberEntranceHistoryLaw n (fun j => t (j + 1)) (k + 1) := by
  have ht1 : 0 < t 1 := lt_of_lt_of_le ht h01
  induction k with
  | zero =>
    -- At two times, entrance composition gives the later one-time entrance law.
    rw [brownianChamberEntranceHistoryLaw_one n _ ht1]
    have heq : (fun x : Fin 2 → BrownianChamber n => fun i : Fin 1 => x i.succ) =
        (fun y (_ : Fin 1) => y) ∘ (fun x => x (Fin.last 1)) := by
      funext x i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [heq, ← Measure.map_map (show Measurable (fun y : BrownianChamber n => fun _ : Fin 1 => y)
      from
        Measurable.of_eval (fun _ => measurable_id))
      (show Measurable (fun x : Fin 2 → BrownianChamber n => x (Fin.last 1)) from
        measurable_pi_apply _), brownianChamberEntranceHistoryLaw_last n t ht 1]
    intro i j hij hj
    interval_cases j
    · have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      exact le_rfl
    · interval_cases i
      · exact h01
      · exact le_rfl
  | succ k ih =>
    -- Appending a transition commutes with deleting the first history coordinate.
    let f : (Fin (k + 2) → BrownianChamber n) → (Fin (k + 1) → BrownianChamber n) :=
      fun x i => x i.succ
    have hf : Measurable f := Measurable.of_eval (fun _ => measurable_pi_apply _)
    let κ := brownianChamberEntranceHistoryKernel n (fun j => t (j + 1)) (k + 1)
    let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t (k + 2)) :=
      brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht (k + 2)
    let : IsMarkovKernel κ := brownianChamberEntranceHistoryKernel_isMarkov n _ ht1 _
    have hk : brownianChamberEntranceHistoryKernel n t (k + 2) = κ.comap f hf := by
      ext x : 1
      rfl
    rw [brownianChamberEntranceHistoryLaw, hk,
      Measure.map_map (Measurable.of_eval (fun _ => measurable_pi_apply _))
        (measurable_snoc_history n (k + 2))]
    have heq : (fun x : Fin (k + 3) → BrownianChamber n =>
        fun i : Fin (k + 2) => x i.succ) ∘
          (fun p : (Fin (k + 2) → BrownianChamber n) × BrownianChamber n =>
            Fin.snoc p.1 p.2) =
        (fun p : (Fin (k + 1) → BrownianChamber n) × BrownianChamber n =>
          Fin.snoc p.1 p.2) ∘ Prod.map f id := by
      funext p i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.succ_last, Fin.snoc_last, Prod.map_snd, id_eq]
      · simp only [Function.comp_apply, Fin.succ_castSucc, Fin.snoc_castSucc, Prod.map_fst]
        rfl
    rw [heq, ← Measure.map_map (measurable_snoc_history n (k + 1))
      (hf.prodMap measurable_id), map_compProd_history _ κ hf]
    change ((brownianChamberEntranceHistoryLaw n t (k + 2)).map f ⊗ₘ κ).map _ = _
    rw [ih]
    rfl

/-- Every coordinate marginal of an increasing entrance history is its entrance
measure, by `brownianChamberEntranceHistoryLaw_last` and
`brownianChamberEntranceHistoryLaw_prefix`. -/
theorem brownianChamberEntranceHistoryLaw_coordinate (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (k : ℕ)
    (hmono : ∀ a b, a ≤ b → b < k → t a ≤ t b) (i : Fin k) :
    (brownianChamberEntranceHistoryLaw n t k).map (fun x => x i) =
      brownianChamberEntranceMeasure n (t i) := by
  -- First restrict to the prefix ending at the desired observation.
  have hi : i.val + 1 ≤ k := i.isLt
  have hp := brownianChamberEntranceHistoryLaw_prefix n t ht hi
  have hm : Measurable (fun x : Fin k → BrownianChamber n =>
      fun j => x (Fin.castLE hi j)) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have heq : (fun x : Fin k → BrownianChamber n => x i) =
      (fun x : Fin (i.val + 1) → BrownianChamber n => x (Fin.last i.val)) ∘
        (fun x : Fin k → BrownianChamber n => fun j => x (Fin.castLE hi j)) := rfl
  -- Its last-coordinate marginal follows from entrance composition.
  rw [heq, ← Measure.map_map (measurable_pi_apply _) hm, hp]
  exact brownianChamberEntranceHistoryLaw_last n t ht i.val
    (fun a b hab hb => hmono a b hab (lt_of_le_of_lt hb i.isLt))

/-- The finite law indexed by a set of positive times, ordered by `Finset.orderIsoOfFin`.
The auxiliary time sequence is extended by one beyond the finite set; those values
are not used in the finite kernel iteration. -/
noncomputable def brownianChamberEntranceFinsetLaw (n : ℕ)
    (F : Finset {t : ℝ≥0 // 0 < t}) : Measure (F → BrownianChamber n) := by
  classical
  let times : ℕ → ℝ≥0 := fun k =>
    if h : k < F.card then ((F.orderIsoOfFin rfl ⟨k, h⟩).val).val else 1
  exact (brownianChamberEntranceHistoryLaw n times F.card).map
    (fun x i => x ((F.orderIsoOfFin rfl).symm i))

/-- The law indexed by any finite set of positive times is a probability measure,
by `brownianChamberEntranceHistoryLaw_isProbabilityMeasure`. -/
theorem brownianChamberEntranceFinsetLaw_isProbabilityMeasure (n : ℕ)
    (F : Finset {t : ℝ≥0 // 0 < t}) :
    IsProbabilityMeasure (brownianChamberEntranceFinsetLaw n F) := by
  classical
  -- The first auxiliary time is positive, whether or not the set is empty.
  let times : ℕ → ℝ≥0 := fun k =>
    if h : k < F.card then ((F.orderIsoOfFin rfl ⟨k, h⟩).val).val else 1
  have ht : 0 < times 0 := by
    dsimp [times]
    split
    · rename_i h
      exact ((F.orderIsoOfFin rfl ⟨0, h⟩).val).property
    · exact zero_lt_one
  -- Reindexing the finite history preserves total mass.
  let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n times F.card) :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure n times ht F.card
  change IsProbabilityMeasure ((brownianChamberEntranceHistoryLaw n times F.card).map _)
  infer_instance

/-- The finite-set law is the increasing reindexing of the history law, as in
`Finset.orderIsoOfFin` and `brownianChamberEntranceHistoryLaw_succ_apply`. -/
theorem brownianChamberEntranceFinsetLaw_apply (n : ℕ)
    (F : Finset {t : ℝ≥0 // 0 < t}) {A : Set (F → BrownianChamber n)}
    (hA : MeasurableSet A) :
    brownianChamberEntranceFinsetLaw n F A =
      let times : ℕ → ℝ≥0 := fun k =>
        if h : k < F.card then ((F.orderIsoOfFin rfl ⟨k, h⟩).val).val else 1
      brownianChamberEntranceHistoryLaw n times F.card
        {x | (fun i => x ((F.orderIsoOfFin rfl).symm i)) ∈ A} := by
  classical
  -- Evaluate the pushforward along the inverse increasing enumeration.
  have hm : Measurable (fun x : Fin F.card → BrownianChamber n =>
      fun i : F => x ((F.orderIsoOfFin rfl).symm i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply _)
  exact Measure.map_apply hm hA

end PathLaws
