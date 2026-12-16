/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Finite
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-!
Finite-product BK for witnesses given by continuous monotone costs on finite coordinate sets.
Ported from nitromannitol/FPP-Geodesics@9e730be: AhlbergHoffman/Strict/MI/BK/Finite.lean.
The argument allows any continuous monotone cost depending on the witness coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open AhlbergHoffman.BK AhlbergHoffman.R413.WeightedBK AhlbergHoffman.Strict.BK

theorem posLem_bk_finite_quantile {ι τ : Type*} [Fintype ι]
    [Finite τ] (F : Measure ℝ≥0) [IsProbabilityMeasure F] {q : ℕ}
    (A : Fin q → Set τ) (S : τ → Finset ι) (cost : τ → (ι → ℝ≥0) → ℝ)
    (hc : ∀ p, Continuous (cost p)) (hm : ∀ p, Monotone (cost p))
    (hS : ∀ p ω ω', (∀ e ∈ S p, ω e = ω' e) → cost p ω = cost p ω')
    (β : Fin q → τ → ℝ) :
    Measure.pi (fun _ : ι => F)
        {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
          Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧
          ∀ i, cost (p i) ω < β i (p i)} ≤
      ∏ i, Measure.pi (fun _ : ι => F) {ω | ∃ p ∈ A i, cost p ω < β i p} := by
  classical
  let Q := Measure.pi (fun _ : ι => uniformLaw)
  let D : Set (ι → ℝ≥0) := {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
    Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧ ∀ i, cost (p i) ω < β i (p i)}
  let E (i : Fin q) : Set (ι → ℝ≥0) := {ω | ∃ p ∈ A i, cost p ω < β i p}
  have hD : MeasurableSet D := by
    have heq : D = ⋃ p : Fin q → τ, ⋃ (_ : ∀ i, p i ∈ A i),
      ⋃ (_ : Pairwise (fun i j => Disjoint (S (p i)) (S (p j)))),
      ⋂ i, {ω | cost (p i) ω < β i (p i)} := by
      ext ω
      simp only [D, mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact ⟨fun ⟨p, hp, hd, hc'⟩ => ⟨p, hp, hd, hc'⟩,
        fun ⟨p, hp, hd, hc'⟩ => ⟨p, hp, hd, hc'⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
        measurableSet_lt (hc _).measurable measurable_const
  have hE i : MeasurableSet (E i) := by
    have heq : E i = ⋃ p, ⋃ (_ : p ∈ A i), {ω | cost p ω < β i p} := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨p, hp, hc'⟩ => ⟨p, hp, hc'⟩, fun ⟨p, hp, hc'⟩ => ⟨p, hp, hc'⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      measurableSet_lt (hc _).measurable measurable_const
  let idx (r : ℕ) (b : ι × Fin r → Bool) (e : ι) := valB (fun j => b (e, j)) + 1
  let u (r : ℕ) (b : ι × Fin r → Bool) (e : ι) := theta uniformLaw r (idx r b e)
  let w (r : ℕ) (b : ι × Fin r → Bool) (e : ι) := quantile F (u r b e)
  let B (r : ℕ) (i : Fin q) : Set (ι × Fin r → Bool) := {b | ∃ p ∈ A i,
    (∀ e ∈ S p, idx r b e < 2 ^ r ∧ u r b e < 1) ∧ cost p (w r b) < β i p}
  have hB r i : IsLowerSet (B r i) := by
    rintro b b' hle ⟨p, hp, htop, hcost⟩
    have hi e : idx r b' e ≤ idx r b e :=
      Nat.add_le_add_right (valB_mono fun j => hle (e, j)) 1
    have hu e (he : e ∈ S p) : u r b' e ≤ u r b e :=
      theta_le_theta uniformLaw_singleton (Nat.succ_pos _) (hi e) (htop e he).1
    have hw e (he : e ∈ S p) : w r b' e ≤ w r b e :=
      monotoneOn_quantile ((hu e he).trans_lt (htop e he).2) (htop e he).2 (hu e he)
    let w' (e : ι) := if e ∈ S p then w r b' e else w r b e
    have heq : cost p (w r b') = cost p w' :=
      hS _ _ _ (fun e he => (ite_eq_left he).symm)
    have hle' : w' ≤ w r b := by
      intro e
      by_cases he : e ∈ S p
      · simpa only [w', ite_eq_left he] using hw e he
      · rw [show w' e = w r b e from ite_eq_right he]
    exact ⟨p, hp, fun e he => ⟨(hi e).trans_lt (htop e he).1,
      (hu e he).trans_lt (htop e he).2⟩, heq.symm ▸ (hm p hle').trans_lt hcost⟩
  have hidx r (ω : ι → ℝ≥0) e :
      idx r (bitsMap uniformLaw r ω) e = bin uniformLaw r (ω e) + 1 :=
    congrArg (· + 1) (valB_bitsT r (ω e))
  have hsub r i : bitsMap uniformLaw r ⁻¹' B r i ⊆ quantileConfig F ⁻¹' E i := by
    rintro ω ⟨p, hp, htop, hcost⟩
    have hw e (he : e ∈ S p) :
        quantileConfig F ω e ≤ w r (bitsMap uniformLaw r ω) e := by
      have h := htop e he
      have hu : ω e ≤ u r (bitsMap uniformLaw r ω) e := by
        simpa only [u, hidx] using le_theta_bin uniformLaw_singleton
          (by simpa only [hidx] using h.1)
      exact monotoneOn_quantile (hu.trans_lt h.2) h.2 hu
    let w' (e : ι) := if e ∈ S p then quantileConfig F ω e else w r (bitsMap uniformLaw r ω) e
    have heq : cost p (quantileConfig F ω) = cost p w' :=
      hS _ _ _ (fun e he => (ite_eq_left he).symm)
    have hle : w' ≤ w r (bitsMap uniformLaw r ω) := by
      intro e
      by_cases he : e ∈ S p
      · simpa only [w', ite_eq_left he] using hw e he
      · rw [show w' e = w r (bitsMap uniformLaw r ω) e from ite_eq_right he]
    exact ⟨p, hp, heq.symm ▸ (hm p hle).trans_lt hcost⟩
  let L r := bitsMap uniformLaw r ⁻¹' disjointOccFamily (B r)
  have hmap r (K : Set (ι × Fin r → Bool)) :
      Q (bitsMap uniformLaw r ⁻¹' K) = bernoulliPi (fun _ => half) K := by
    rw [← map_bitsMap_eq_bernoulliPi uniformLaw_singleton r,
      Measure.map_apply (measurable_bitsMap uniformLaw_singleton r) K.toFinite.measurableSet]
  have hL r : Q (L r) ≤ ∏ i, Q (quantileConfig F ⁻¹' E i) := by
    calc Q (L r) = bernoulliPi (fun _ => half) (disjointOccFamily (B r)) := hmap r _
      _ ≤ ∏ i, bernoulliPi (fun _ => half) (B r i) :=
        measure_disjointOccFamily_le_of_isLowerSet _ _ (hB r)
      _ ≤ ∏ i, Q (quantileConfig F ⁻¹' E i) :=
        Finset.prod_le_prod fun i _ => (hmap r _).symm.le.trans (measure_mono (hsub r i))
  have hgood : ∀ᵐ ω ∂Q, ∀ e, ω e ∈ goodSet uniformLaw ∧
      ω e < 1 ∧ ContinuousAt (quantile F) (ω e) := by
    apply ae_all_iff.2
    intro e
    have hg : ∀ᵐ z ∂uniformLaw, z ∈ goodSet uniformLaw :=
      ae_iff.2 (measure_compl_goodSet uniformLaw_singleton)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniformLaw) (i := e)).eventually
      (hg.and (uniformLaw_ae_lt_one.and ae_continuousAt_quantile))
  have hsub' : ∀ᵐ ω ∂Q, ω ∈ quantileConfig F ⁻¹' D → ω ∈ ⋃ R : ℕ, ⋂ r ≥ R, L r := by
    filter_upwards [hgood] with ω hg hω
    obtain ⟨p, hp, hd, hcost⟩ := hω
    have ht e : Tendsto (fun r => u r (bitsMap uniformLaw r ω) e) atTop (𝓝 (ω e)) := by
      simpa only [u, hidx] using tendsto_uniform_round (hg e).1
    have hw : Tendsto (fun r => w r (bitsMap uniformLaw r ω)) atTop
        (𝓝 (quantileConfig F ω)) :=
      tendsto_pi_nhds.2 fun e => (hg e).2.2.tendsto.comp (ht e)
    have htop : ∀ᶠ r in atTop, ∀ e, idx r (bitsMap uniformLaw r ω) e < 2 ^ r ∧
        u r (bitsMap uniformLaw r ω) e < 1 := by
      apply eventually_all.2
      intro e
      filter_upwards [eventually_theta_bin_le uniformLaw_singleton (hg e).1
        (show (0 : ℝ≥0) < 1 by norm_num), (ht e).eventually (gt_mem_nhds (hg e).2.1)]
        with r hr hru
      exact ⟨by simpa only [hidx] using hr.1, hru⟩
    have hc' : ∀ᶠ r in atTop, ∀ i, cost (p i) (w r (bitsMap uniformLaw r ω)) < β i (p i) :=
      eventually_all.2 fun i => ((hc (p i)).continuousAt.tendsto.comp hw).eventually
        (gt_mem_nhds (hcost i))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (htop.and hc')
    refine mem_iUnion.2 ⟨R, mem_iInter₂.2 fun r hr => ?_⟩
    refine ⟨fun i => S (p i) ×ˢ Finset.univ, fun i j hij =>
      Finset.disjoint_product.2 (Or.inl (hd hij)), fun i b hb => ?_⟩
    have heq e (he : e ∈ S (p i)) : (fun j => b (e, j)) =
        fun j => bitsMap uniformLaw r ω (e, j) :=
      funext fun j => hb (e, j) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
    have hi e (he : e ∈ S (p i)) : idx r b e = idx r (bitsMap uniformLaw r ω) e :=
      congrArg (fun bits => valB bits + 1) (heq e he)
    have hu e (he : e ∈ S (p i)) : u r b e = u r (bitsMap uniformLaw r ω) e :=
      congrArg (theta uniformLaw r) (hi e he)
    refine ⟨p i, hp i, fun e he => ⟨hi e he ▸ (hR r hr).1 e |>.1,
      hu e he ▸ (hR r hr).1 e |>.2⟩, ?_⟩
    rw [hS _ _ _ (fun e he => congrArg (quantile F) (hu e he))]
    exact (hR r hr).2 i
  have hmono : Monotone fun R : ℕ => ⋂ r ≥ R, L r :=
    fun _ _ h => by
      intro x hx
      exact mem_iInter₂.mpr fun r hr => mem_iInter₂.mp hx r (h.trans hr)
  change Measure.pi (fun _ : ι => F) D ≤ ∏ i, Measure.pi (fun _ : ι => F) (E i)
  calc Measure.pi (fun _ : ι => F) D = Q (quantileConfig F ⁻¹' D) := by
        rw [← map_quantileConfig F, Measure.map_apply (measurable_quantileConfig F) hD]
    _ ≤ Q (⋃ R : ℕ, ⋂ r ≥ R, L r) := measure_mono_ae hsub'
    _ = ⨆ R : ℕ, Q (⋂ r ≥ R, L r) := hmono.measure_iUnion
    _ ≤ ∏ i, Q (quantileConfig F ⁻¹' E i) := iSup_le fun R =>
      (measure_mono (s := ⋂ r ≥ R, L r)
        (fun _ hx => mem_iInter₂.mp hx R le_rfl)).trans (hL R)
    _ = ∏ i, Measure.pi (fun _ : ι => F) (E i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← map_quantileConfig F, Measure.map_apply (measurable_quantileConfig F) (hE i)]

/-- Finite witness families with closed cost thresholds, obtained by continuity from above. -/
theorem posLem_bk_finite_closed {ι τ : Type*} [Fintype ι]
    [Finite τ] (F : Measure ℝ≥0) [IsProbabilityMeasure F] {q : ℕ}
    (A : Fin q → Set τ) (S : τ → Finset ι) (cost : τ → (ι → ℝ≥0) → ℝ)
    (hc : ∀ p, Continuous (cost p)) (hm : ∀ p, Monotone (cost p))
    (hS : ∀ p ω ω', (∀ e ∈ S p, ω e = ω' e) → cost p ω = cost p ω')
    (β : Fin q → τ → ℝ) :
    Measure.pi (fun _ : ι => F)
        {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
          Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧
          ∀ i, cost (p i) ω ≤ β i (p i)} ≤
      ∏ i, Measure.pi (fun _ : ι => F) {ω | ∃ p ∈ A i, cost p ω ≤ β i p} := by
  let Q := Measure.pi (fun _ : ι => F)
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  have hε : Antitone ε := fun n m hnm => one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  let U (i : Fin q) (p : τ) (n : ℕ) : Set (ι → ℝ≥0) :=
    {ω | p ∈ A i ∧ cost p ω < β i p + ε n}
  have hU i p : Antitone (U i p) := fun _ _ hnm _ h =>
    ⟨h.1, h.2.trans_le (add_le_add_right (hε hnm) _)⟩
  let E i n := ⋃ p, U i p n
  have hE i n : NullMeasurableSet (E i n) Q := by
    refine (MeasurableSet.iUnion fun p => ?_).nullMeasurableSet
    exact (MeasurableSet.const _).inter (measurableSet_lt (hc p).measurable measurable_const)
  have heq i : (⋂ n, E i n) = {ω | ∃ p ∈ A i, cost p ω ≤ β i p} := by
    rw [iInter_iUnion_of_antitone (hU i)]
    ext ω
    simp only [mem_iUnion, mem_iInter, U, mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, (hp 0).1, le_of_not_gt fun h => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      have := (hp n).2
      dsimp [ε] at this
      linarith only [hn, this]
    · rintro ⟨p, hp, hcost⟩
      exact ⟨p, fun n => ⟨hp, hcost.trans_lt (lt_add_of_pos_right _ (by dsimp [ε]; positivity))⟩⟩
  have ht i : Tendsto (fun n => Q (E i n)) atTop
      (𝓝 (Q {ω | ∃ p ∈ A i, cost p ω ≤ β i p})) := by
    rw [← heq]
    exact tendsto_measure_iInter_atTop (hE i)
      (fun _ _ hnm => iUnion_mono fun p => hU i p hnm) ⟨0, measure_ne_top Q _⟩
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_finsetProd_of_ne_top Finset.univ (fun i _ => ht i)
      (fun _ _ => measure_ne_top Q _))
  intro n
  refine (measure_mono ?_).trans (le_trans
    (posLem_bk_finite_quantile F A S cost hc hm hS (fun i p => β i p + ε n)) ?_)
  · rintro ω ⟨p, hp, hd, hc'⟩
    exact ⟨p, hp, hd, fun i => (hc' i).trans_lt (lt_add_of_pos_right _ (by dsimp [ε]; positivity))⟩
  · apply Finset.prod_le_prod
    intro i _
    apply measure_mono
    rintro ω ⟨p, hp, hc'⟩
    exact mem_iUnion.2 ⟨p, hp, hc'⟩

end FPPCurvature
