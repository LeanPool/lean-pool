/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorActivate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorPlanar
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Tauto
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Marked contacts and their integrated count (corridors.tex, lines 461–484). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Near-optimal contact vertices admitting witnesses from both families. -/
noncomputable def corMarkSet (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h c : ℝ) (ω : Config 1) (m : ℕ) : Set (Vertex 1) :=
  {p | corInStrip k 0 N p ∧
    corArrivalMin k N (↑S) (↑T) G H c ω p + corExit k N f ω p ≤
      corBest k N (↑S) (↑T) G H f c ω + ((m : ℝ) : EReal) ∧
    ∃ x y : Vertex 1, corHasWitness k N S T G H h c ω p x true ∧
      corHasWitness k N S T G H h c ω p y false}

/-- A contact mark with the specified arrival comparison and local travel bounds. -/
noncomputable def corMarked (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h c : ℝ) (ω : Config 1) (m R : ℕ) (C₁ C₂ : ℝ) (C₃ : ℕ) (p : Vertex 1) : Prop :=
  let D := corArrivalMin k N (↑S) (↑T) G H c ω
  p ∈ corMarkSet k N S T G H f h c ω m ∧
    (∀ q ∈ corMarkSet k N S T G H f h c ω m, D q ≤ D p + ((C₁ * R : ℝ) : EReal)) ∧
    (∀ q : Vertex 1, corInStrip k 0 N q → (corTime k 0 N ω p q : EReal) ≤
      ((C₂ * R : ℝ) : EReal) → q ∈ corBox k p (C₃ * R))

theorem corContact_of_mem_corMarkSet {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ}
    {h c : ℝ} {ω : Config 1} {m : ℕ} {p : Vertex 1} (hm : h ≤ m)
    (hp : p ∈ corMarkSet k N S T G H f h c ω m) :
    corContact k N S T G H f m c ω p := by
  obtain ⟨hp, hcost, x, y, ⟨hx, hdx, hax⟩, ⟨hy, hdy, hay⟩⟩ := hp
  have he := EReal.coe_le_coe_iff.mpr hm
  exact ⟨hp, hcost, x, y, hx, hy, hdx.trans he, hdy.trans he, hax, hay⟩

theorem measurableSet_corMarked (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h : ℝ) (m R : ℕ) (C₁ C₂ : ℝ) (C₃ : ℕ) (p : Vertex 1) :
    MeasurableSet {z : ℝ × Config 1 | corMarked k N S T G H f h z.1 z.2 m R C₁ C₂ C₃ p} := by
  have hd (x y : Vertex 1) :
      Measurable (fun z : ℝ × Config 1 => (corTime k 0 N z.2 x y : EReal)) :=
    (measurable_corTimeIn (corStripEdges k 0 N) x y).coe_ereal_ennreal.comp measurable_snd
  have hA (I : Set ℤ) (g : ℤ → ℝ) (l : ℝ × Config 1 → ℝ) (hl : Measurable l)
      (x : Vertex 1) :
      Measurable (fun z => corArrival k N I g (l z) z.2 x) :=
    Measurable.iInf fun i : I =>
      (measurable_const.add hl).coe_real_ereal.add (hd (corVtx k 0 i) x)
  have h₁ := hA (↑S) G (fun _ => 0) measurable_const
  have h₂ := hA (↑T) H Prod.fst measurable_fst
  have hD (x : Vertex 1) :
      Measurable (fun z : ℝ × Config 1 => corArrivalMin k N (↑S) (↑T) G H z.1 z.2 x) :=
    (h₁ x).min (h₂ x)
  have hcost (x : Vertex 1) :
      Measurable (fun z : ℝ × Config 1 =>
        corArrivalMin k N (↑S) (↑T) G H z.1 z.2 x + corExit k N f z.2 x) :=
    (hD x).add ((measurable_corExit k N f x).comp measurable_snd)
  have hbest : Measurable (fun z : ℝ × Config 1 => corBest k N (↑S) (↑T) G H f z.1 z.2) :=
    Measurable.iInf fun x : {x : Vertex 1 // corInStrip k 0 N x} => hcost x
  have hmark (q : Vertex 1) :
      MeasurableSet {z : ℝ × Config 1 | q ∈ corMarkSet k N S T G H f h z.1 z.2 m} := by
    change MeasurableSet (Set.ofPred (fun _ : ℝ × Config 1 => corInStrip k 0 N q) ∩
      ({z | corArrivalMin k N (↑S) (↑T) G H z.1 z.2 q + corExit k N f z.2 q ≤
        corBest k N (↑S) (↑T) G H f z.1 z.2 + ((m : ℝ) : EReal)} ∩
      {z | ∃ x y, corHasWitness k N S T G H h z.1 z.2 q x true ∧
        corHasWitness k N S T G H h z.1 z.2 q y false}))
    refine (MeasurableSet.const _).inter ((measurableSet_le (hcost q)
      (hbest.add (measurable_const (a := ((m : ℝ) : EReal))))).inter ?_)
    have hw (x y : Vertex 1) : MeasurableSet {z : ℝ × Config 1 |
        corHasWitness k N S T G H h z.1 z.2 q x true ∧
          corHasWitness k N S T G H h z.1 z.2 q y false} :=
      (measurable_const.setOf.inter ((measurableSet_le (hd q x) measurable_const).inter
        (measurableSet_lt (h₁ x) (h₂ x)))).inter
        (measurable_const.setOf.inter ((measurableSet_le (hd q y) measurable_const).inter
          (measurableSet_lt (h₂ y) (h₁ y))))
    change MeasurableSet {z : ℝ × Config 1 | ∃ x y,
      corHasWitness k N S T G H h z.1 z.2 q x true ∧
        corHasWitness k N S T G H h z.1 z.2 q y false}
    simpa only [← Set.ofPred_exists] using MeasurableSet.iUnion (fun x => MeasurableSet.iUnion (hw
      x))
  have hnear (q : Vertex 1) :
      MeasurableSet {z : ℝ × Config 1 | q ∈ corMarkSet k N S T G H f h z.1 z.2 m →
        corArrivalMin k N (↑S) (↑T) G H z.1 z.2 q ≤
          corArrivalMin k N (↑S) (↑T) G H z.1 z.2 p + ((C₁ * R : ℝ) : EReal)} := by
    have hm := (hmark q).compl.union (measurableSet_le (hD q)
      ((hD p).add (measurable_const (a := ((C₁ * R : ℝ) : EReal)))))
    refine Eq.mp (congrArg MeasurableSet ?_) hm
    ext z
    change (¬ q ∈ corMarkSet k N S T G H f h z.1 z.2 m ∨ _) ↔ (_ → _)
    tauto
  have hbox (q : Vertex 1) :
      MeasurableSet {z : ℝ × Config 1 | corInStrip k 0 N q →
        (corTime k 0 N z.2 p q : EReal) ≤ ((C₂ * R : ℝ) : EReal) → q ∈ corBox k p (C₃ * R)} := by
    have hs : MeasurableSet { _z : ℝ × Config 1 | corInStrip k 0 N q } :=
      measurable_const.setOf
    have hb : MeasurableSet { _z : ℝ × Config 1 | q ∈ corBox k p (C₃ * R) } :=
      measurable_const.setOf
    have hm := hs.compl.union
      ((measurableSet_le (hd p q) (measurable_const (a := ((C₂ * R : ℝ) : EReal)))).compl.union hb)
    refine Eq.mp (congrArg MeasurableSet ?_) hm
    ext z
    change (¬ corInStrip k 0 N q ∨
      ¬ (corTime k 0 N z.2 p q : EReal) ≤ ((C₂ * R : ℝ) : EReal) ∨ q ∈ corBox k p (C₃ * R)) ↔ (_ →
        _ → _)
    tauto
  have hn := MeasurableSet.iInter hnear
  have hb := MeasurableSet.iInter hbox
  simp only [← Set.ofPred_forall] at hn hb
  exact (hmark p).inter (hn.inter hb)

/-- Exchange the lag integral with the expected number of vertices in a measurable family. -/
theorem cor_lintegral_count_swap {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (E : Vertex 1 → Set (ℝ × Config 1)) (hE : ∀ p, MeasurableSet (E p)) :
    (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ E p}) =
      ∫⁻ ω, (∫⁻ c : ℝ, ∑' p : Vertex 1, (E p).indicator (fun _ => 1) (c, ω)) ∂P := by
  have hm : Measurable (fun z => ∑' p, (E p).indicator (fun _ => (1 : ℝ≥0∞)) z) :=
    Measurable.tsum fun p => measurable_const.indicator (hE p)
  calc
    _ = ∫⁻ c, ∫⁻ ω, ∑' p, (E p).indicator (fun _ => 1) (c, ω) ∂P := by
      apply lintegral_congr
      intro c
      have hω (p : Vertex 1) : MeasurableSet {ω | (c, ω) ∈ E p} :=
        measurable_prodMk_left (hE p)
      symm
      change (∫⁻ ω, ∑' p, {ω | (c, ω) ∈ E p}.indicator (fun _ => 1) ω ∂P) = _
      rw [lintegral_tsum (fun p => (measurable_const.indicator (hω p)).aemeasurable)]
      exact tsum_congr fun p => (lintegral_indicator_const (hω p) 1).trans (one_mul _)
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- Count a family supported in a lag band whose vertex sections fit into finite boxes. -/
theorem cor_lintegral_count_le_band {E : Vertex 1 → Set (ℝ × Config 1)} {u v : ℝ}
    {ω : Config 1} {B : ℕ} (hband : ∀ c p, (c, ω) ∈ E p → c ∈ Icc u v)
    (hbound : ∀ c, ∃ A : Finset (Vertex 1), A.card ≤ B ∧ ∀ p, (c, ω) ∈ E p → p ∈ A) :
    (∫⁻ c : ℝ, ∑' p, (E p).indicator (fun _ => 1) (c, ω)) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (v - u) := by
  classical
  calc
    _ ≤ ∫⁻ c : ℝ, (Icc u v).indicator (fun _ => (B : ℝ≥0∞)) c := by
      refine lintegral_mono fun c => ?_
      by_cases hc : c ∈ Icc u v
      · obtain ⟨A, hA, hs⟩ := hbound c
        rw [indicator_of_mem hc]
        calc
          _ ≤ ∑' p : Vertex 1, (↑A : Set (Vertex 1)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
            refine tsum_le_tsum fun p => ?_
            by_cases hp : (c, ω) ∈ E p
            · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ (↑A : Set _) from hs p hp)]
            · rw [indicator_of_notMem hp]
              exact zero_le
          _ = (A.card : ℝ≥0∞) := by rw [← sum_eq_tsum_indicator, Finset.sum_const, nsmul_one]
          _ ≤ _ := Nat.cast_le.mpr hA
      · rw [indicator_of_notMem hc]
        exact le_of_eq (tsum_eq_zero_iff.mpr fun p =>
          indicator_of_notMem (fun hp => hc (hband c p hp)) _)
    _ = _ := by rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]

private theorem cor_mark_tsum_finset {ι : Type*} (A : Finset ℕ) (g : ι → ℕ → ℝ≥0∞) :
    (∑' p, ∑ m ∈ A, g p m) = ∑ m ∈ A, ∑' p, g p m := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert m A hm ih => simp only [Finset.sum_insert hm, tsum_add, ih]

theorem cor_lintegral_marked_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (C₁ C₂ C₄ : ℝ) (C₃ : ℕ)
    (_hC₁ : 0 < C₁) (hC₂ : C₁ + 10 * C₄ ≤ C₂) (_hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ (h : ℝ) (R : ℕ), 1 ≤ h → h ≤ R →
          (∫⁻ c : ℝ, ∑' p : Vertex 1, ∑ m ∈ Finset.Icc ⌈h⌉₊ ⌊C₄ * R⌋₊,
            P {ω | corMarked k N S T G H f h c ω m R C₁ C₂ C₃ p}) ≤
              ENNReal.ofReal (C * (R : ℝ) ^ 4) := by
  classical
  refine ⟨(C₄ + 1) * ((2 * (C₃ : ℝ) + 1) ^ 2 * (6 * C₄)), by positivity, ?_⟩
  intro k N hk hN S T G H f hST hf h R hh hR
  let A := Finset.Icc ⌈h⌉₊ ⌊C₄ * R⌋₊
  let B := (2 * (C₃ * R) + 1) ^ 2
  let E (m : ℕ) (p : Vertex 1) := {z : ℝ × Config 1 |
    corMarked k N S T G H f h z.1 z.2 m R C₁ C₂ C₃ p}
  have hE m p : MeasurableSet (E m p) := measurableSet_corMarked k N S T G H f h m R C₁ C₂ C₃ p
  have hkernel (m : ℕ) : Measurable (fun c : ℝ => ∑' p, P {ω | (c, ω) ∈ E m p}) :=
    Measurable.tsum fun p => measurable_measure_prodMk_left (hE m p)
  have hc : ∀ m ∈ A, h ≤ (m : ℝ) ∧ (m : ℝ) ≤ C₄ * R := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hlo),
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))⟩
  have hsingle (m : ℕ) (hm : m ∈ A) :
      (∫⁻ c : ℝ, ∑' p, P {ω | (c, ω) ∈ E m p}) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal (6 * C₄ * R) := by
    rw [cor_lintegral_count_swap (E m) (hE m)]
    have hconstant :
        (∫⁻ _ : Config 1, (B : ℝ≥0∞) * ENNReal.ofReal (6 * C₄ * R) ∂P) =
          (B : ℝ≥0∞) * ENNReal.ofReal (6 * C₄ * R) := by
      rw [lintegral_const, measure_univ, mul_one]
    refine (lintegral_mono_ae ?_).trans_eq hconstant
    filter_upwards [ae_corTime_le_arrival_diff_add_of_contact F hexp hzero P hP μ hμ κ hκ
        k N hk hN S T G H f hST hf,
      ae_corContact_band F hexp hzero P hP μ hμ κ hκ k N hk hN S T G H f hST hf]
      with ω hplan ⟨u, v, _, _, hband⟩
    have hcontact (c : ℝ) (p : Vertex 1) (hp : (c, ω) ∈ E m p) :
        corContact k N S T G H f m c ω p :=
      corContact_of_mem_corMarkSet (hc m hm).1
        (show corMarked k N S T G H f h c ω m R C₁ C₂ C₃ p from hp).1
    have hlag (c : ℝ) (p : Vertex 1) (hp : (c, ω) ∈ E m p) :
        c ∈ Icc (u - v - 3 * m) (u - v + 3 * m) := by
      obtain ⟨hl, hu⟩ := abs_le.mp (hband m c p (by positivity) (hcontact c p hp))
      exact ⟨by linarith only [hu], by linarith only [hl]⟩
    refine (cor_lintegral_count_le_band hlag ?_).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal ?_))
    · intro c
      by_cases he : ∃ p, (c, ω) ∈ E m p
      · obtain ⟨p, hp⟩ := he
        let hb := corBox_finite k p (C₃ * R)
        refine ⟨hb.toFinset, ?_, ?_⟩
        · rw [← Set.ncard_eq_toFinset_card _ hb]
          exact corBox_ncard_le k p (C₃ * R)
        · intro q hq
          have hp' : corMarked k N S T G H f h c ω m R C₁ C₂ C₃ p := hp
          have hq' : corMarked k N S T G H f h c ω m R C₁ C₂ C₃ q := hq
          obtain ⟨a, b, ha, hb', hd⟩ := hplan m c p q (hh.trans (hc m hm).1)
            (hcontact c p hp) (hcontact c q hq)
          have hab := hq'.2.1 p hp'.1
          have hba := hp'.2.1 q hq'.1
          rw [ha, hb', ← EReal.coe_add, EReal.coe_le_coe_iff] at hab hba
          have hdiff : |a - b| ≤ C₁ * R := abs_le.mpr
            ⟨by linarith only [hba], by linarith only [hab]⟩
          apply (Set.Finite.mem_toFinset hb).mpr (hp'.2.2 q (hcontact c q hq).1 _)
          exact hd.trans (EReal.coe_le_coe_iff.mpr (by
            linarith only [hdiff, (hc m hm).2, mul_le_mul_of_nonneg_right hC₂ (Nat.cast_nonneg R)]))
      · exact ⟨∅, Nat.zero_le _, fun p hp => (he ⟨p, hp⟩).elim⟩
    · linarith only [(hc m hm).2]
  have hcard : (A.card : ℝ) ≤ (C₄ + 1) * R := by
    have hn : A.card ≤ ⌊C₄ * R⌋₊ + 1 := by
      dsimp only [A]
      rw [Nat.card_Icc]
      exact Nat.sub_le _ _
    have ht : (A.card : ℝ) ≤ (⌊C₄ * R⌋₊ : ℕ) + 1 := by exact_mod_cast hn
    linarith only [ht, Nat.floor_le (show 0 ≤ C₄ * R by positivity), hh.trans hR]
  have hB : (B : ℝ) ≤ (2 * (C₃ : ℝ) + 1) ^ 2 * (R : ℝ) ^ 2 := by
    push_cast [B]
    rw [← mul_pow]
    gcongr
    linarith only [hh.trans hR]
  change (∫⁻ c : ℝ, ∑' p, ∑ m ∈ A, P {ω | (c, ω) ∈ E m p}) ≤ _
  simp_rw [cor_mark_tsum_finset]
  rw [lintegral_finsetSum A (fun m _ => hkernel m)]
  refine (Finset.sum_le_sum hsingle).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_natCast B,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg B), ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((C₄ + 1) * R) * ((2 * (C₃ : ℝ) + 1) ^ 2 * (R : ℝ) ^ 2 * (6 * C₄ * R)) := by gcongr
    _ = _ := by ring

end FPPLattice
