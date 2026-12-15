/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePathAuxBasic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Helpers for `sparse_path`: the union bound

Fix a class `r` of the partition and a travel budget `R`. A list of distinct sites of class `r`,
of length `ℓ` and travel at most `R`, is *good*; `markedEvent` is the event that some good list of
length `ℓ` is entirely marked. If a list `l` of travel at most `R` has at least `ℓ` marked sites of
class `r`, then a sublist of `l` is good and marked (`exists_sublist`, `travel_mono`), and the
number of marked sites of class `r` of such a list is at most `R + 1` (`card_toFinset_le`). Hence
the number of marked sites of class `r` is at most `K + #{ℓ ∈ (K, R + 1] : markedEvent ℓ}` for any
`K`, pointwise (`pointwise_le`). By independence inside the class, `markedEvent ℓ` has probability
at
most `(#lists) p ^ ℓ` (`measure_markedEvent_le`), and the count of lists is controlled by
`sparse_list_count` (passed as a hypothesis here).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.SparsePathAux

variable {Ω : Type*}

/-- The lists of length `ℓ` and travel at most `R` (the set counted by `sparse_list_count`). -/
def lists (R ℓ : ℕ) : Set (List (ℤ × ℤ)) :=
  {l | l.length = ℓ ∧ travel (0, 0) l ≤ (R : ℤ)}

/-- Lists of length `ℓ` and travel at most `R` made of distinct sites of the class `r`. -/
def goodLists {q : ℕ} (col : ℤ × ℤ → Fin q) (R ℓ : ℕ) (r : Fin q) : Set (List (ℤ × ℤ)) :=
  {l | l.length = ℓ ∧ travel (0, 0) l ≤ (R : ℤ) ∧ l.Nodup ∧ ∀ z ∈ l, col z = r}

/-- Some good list of length `ℓ` is entirely marked. -/
def markedEvent {q : ℕ} (A : ℤ × ℤ → Set Ω) (col : ℤ × ℤ → Fin q) (R ℓ : ℕ) (r : Fin q) :
    Set Ω :=
  ⋃ l ∈ goodLists col R ℓ r, ⋂ z ∈ l.toFinset, A z

theorem goodLists_subset {q : ℕ} (col : ℤ × ℤ → Fin q) (R ℓ : ℕ) (r : Fin q) :
    goodLists col R ℓ r ⊆ lists R ℓ := fun _ hl => ⟨hl.1, hl.2.1⟩

theorem measurableSet_markedEvent [MeasurableSpace Ω] {q : ℕ} {A : ℤ × ℤ → Set Ω} (hA : ∀ z,
  MeasurableSet (A z))
    (col : ℤ × ℤ → Fin q) (R ℓ : ℕ) (r : Fin q) : MeasurableSet (markedEvent A col R ℓ r) :=
  MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
    Finset.measurableSet_biInter _ fun z _ => hA z

/-- Independence inside a class: a list of distinct sites of one class is marked with probability
at most `p ^ length`. -/
theorem measure_biInter_le [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω) (A : ℤ × ℤ → Set Ω) (col : ℤ
× ℤ → Fin q)
    (r : Fin q) (hind : iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => A z) P) (p : ℝ≥0∞)
    (hp : ∀ z, P (A z) ≤ p) (l : List (ℤ × ℤ)) (hl : l.Nodup) (hc : ∀ z ∈ l, col z = r) :
    P (⋂ z ∈ l.toFinset, A z) ≤ p ^ l.length := by
  classical
  let t : Finset {z : ℤ × ℤ // col z = r} := l.toFinset.subtype (fun z => col z = r)
  have hset : (⋂ z ∈ l.toFinset, A z) = ⋂ i ∈ t, A i := by
    ext ω
    simp only [Set.mem_iInter, t, Finset.mem_subtype, List.mem_toFinset]
    constructor
    · intro h i hi
      exact h _ hi
    · intro h z hz
      exact h ⟨z, hc z hz⟩ hz
  have hcard : t.card = l.length := by
    rw [Finset.card_subtype,
      Finset.filter_true_of_mem (fun z hz => hc z (List.mem_toFinset.mp hz)),
      List.toFinset_card_of_nodup hl]
  rw [hset, hind.meas_biInter t]
  calc ∏ i ∈ t, P (A i) ≤ ∏ _i ∈ t, p := Finset.prod_le_prod (fun i _ => hp i)
    _ = p ^ l.length := by rw [Finset.prod_const, hcard]

open scoped Classical in
/-- From at least `ℓ` marked sites of the class `r` in `l`, extract a sublist of `l` of exactly `ℓ`
distinct marked sites of the class `r`. -/
theorem exists_sublist (S : ℤ × ℤ → Prop) {q : ℕ} (col : ℤ × ℤ → Fin q) (r : Fin q)
    (l : List (ℤ × ℤ)) (ℓ : ℕ)
    (hℓ : ℓ ≤ (l.toFinset.filter (fun z => col z = r ∧ S z)).card) :
    ∃ l' : List (ℤ × ℤ), l'.Sublist l ∧ l'.Nodup ∧ l'.length = ℓ ∧
      ∀ z ∈ l', col z = r ∧ S z := by
  classical
  let l₁ := l.dedup.filter (fun z => decide (col z = r ∧ S z))
  have hsub : l₁.Sublist l := List.filter_sublist.trans (List.dedup_sublist l)
  have hnd : l₁.Nodup := (List.nodup_dedup l).filter _
  have hmem : ∀ z ∈ l₁, col z = r ∧ S z := by
    intro z hz
    simpa [l₁] using (List.mem_filter.mp hz).2
  have hlen : l₁.length = (l.toFinset.filter (fun z => col z = r ∧ S z)).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext z
    simp [l₁]
  refine ⟨l₁.take ℓ, (List.take_sublist ℓ l₁).trans hsub, hnd.sublist (List.take_sublist ℓ l₁),
    ?_, fun z hz => hmem z (List.take_subset ℓ l₁ hz)⟩
  rw [List.length_take]
  omega

/-- The dominating function: for each class `r`, `K` plus the number of `ℓ ∈ (K, R + 1]` with a
marked good list of length `ℓ`. -/
noncomputable def dom {q : ℕ} (A : ℤ × ℤ → Set Ω) (col : ℤ × ℤ → Fin q) (R K : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ∑ r : Fin q, ((K : ℝ≥0∞) +
    ∑ ℓ ∈ Finset.Ioc K (R + 1), (markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞) ω)

/-- The number of marked sites in a list of travel at most `R` is dominated pointwise by `dom`. -/
theorem pointwise_le {q : ℕ} (A : ℤ × ℤ → Set Ω) (col : ℤ × ℤ → Fin q) (R K : ℕ) (ω : Ω)
    (l : List (ℤ × ℤ)) (hl : travel (0, 0) l ≤ (R : ℤ)) :
    ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ≤ dom A col R K ω := by
  classical
  -- number of marked sites of class `r`
  set m : Fin q → ℕ := fun r => (l.toFinset.filter (fun z => col z = r ∧ ω ∈ A z)).card with hm
  have hsum : ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω = ∑ r : Fin q, (m r : ℝ≥0∞) := by
    have h1 : ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω =
        ((l.toFinset.filter (fun z => ω ∈ A z)).card : ℝ≥0∞) := by
      simp [Set.indicator_apply, Finset.sum_boole]
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.filter_filter, hm]
    simp only
    congr 2
    ext z
    simp [and_comm]
  have hN : ∀ r, m r ≤ R + 1 := by
    intro r
    have h1 := card_toFinset_le l (0, 0)
    have h2 : m r ≤ l.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have key : ∀ r, m r ≤ K + ((Finset.Ioc K (R + 1)).filter
      (fun ℓ => ω ∈ markedEvent A col R ℓ r)).card := by
    intro r
    have hsub : Finset.Ioc K (m r) ⊆ (Finset.Ioc K (R + 1)).filter
        (fun ℓ => ω ∈ markedEvent A col R ℓ r) := by
      intro ℓ hℓ
      rw [Finset.mem_Ioc] at hℓ
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hℓ.1, hℓ.2.trans (hN r)⟩, ?_⟩
      obtain ⟨l', hsl, hnd, hlen, hmem⟩ := exists_sublist (fun z => ω ∈ A z) col r l ℓ hℓ.2
      have htr := travel_mono hsl (0, 0)
      simp only [markedEvent, Set.mem_iUnion, Set.mem_iInter, List.mem_toFinset]
      exact ⟨l', ⟨hlen, htr.trans hl, hnd, fun z hz => (hmem z hz).1⟩,
        fun z hz => (hmem z hz).2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at this
    omega
  rw [hsum, dom]
  refine Finset.sum_le_sum fun r _ => ?_
  have h1 : ∑ ℓ ∈ Finset.Ioc K (R + 1), (markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞) ω =
      (((Finset.Ioc K (R + 1)).filter (fun ℓ => ω ∈ markedEvent A col R ℓ r)).card : ℝ≥0∞) := by
    simp [Set.indicator_apply, Finset.sum_boole]
  rw [h1]
  exact_mod_cast key r

/-- The elementary tail bound `(a/ℓ)^(2ℓ) ≤ a 2^(-ℓ)` once `ℓ ≥ max 1 (2a)`. -/
theorem pow_le_mul_half_pow {a : ℝ} (ha : 0 ≤ a) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 * a ≤ ℓ) :
    (a / ℓ) ^ (2 * ℓ) ≤ a * (1 / 2) ^ ℓ := by
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
  have hy0 : 0 ≤ a / ℓ := by positivity
  have hy2 : a / ℓ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hy1 : a / ℓ ≤ 1 := hy2.trans (by norm_num)
  have h3 : (a / ℓ) ^ ℓ ≤ a / ℓ := pow_le_of_le_one hy0 hy1 (by omega)
  have h4 : (a / ℓ) ^ ℓ ≤ (1 / 2) ^ ℓ := pow_le_pow_left₀ hy0 hy2 ℓ
  calc (a / ℓ) ^ (2 * ℓ) = (a / ℓ) ^ ℓ * (a / ℓ) ^ ℓ := by rw [two_mul, pow_add]
    _ ≤ (a / ℓ) * (1 / 2) ^ ℓ := mul_le_mul h3 h4 (by positivity) hy0
    _ ≤ a * (1 / 2) ^ ℓ := by gcongr; exact div_le_self ha hℓ

/-- A geometric sum with ratio `1/2` over a range of positive exponents is at most `1`. -/
theorem sum_half_pow_le (K N : ℕ) : ∑ ℓ ∈ Finset.Ioc K N, (1 / 2 : ℝ) ^ ℓ ≤ 1 := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc]
  refine (geom_sum_Ico_le_of_lt_one (m := K + 1) (n := N + 1) (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).trans ?_
  have h : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1 / 2 : ℝ) ^ (K + 1) / (1 - 1 / 2) = (1 / 2 : ℝ) ^ K := by rw [pow_succ]; ring
    _ ≤ 1 := h

/-- The union bound over good lists: probability that some good list of length `ℓ` is entirely
marked, given the count of lists. -/
theorem measure_markedEvent_le [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω) (A : ℤ × ℤ → Set Ω)
    (col : ℤ × ℤ → Fin q)
    (hind : ∀ r : Fin q, iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => A z) P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ z, P (A z) ≤ ENNReal.ofReal p) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (R ℓ : ℕ) (r : Fin q) (hfin : (lists R ℓ).Finite)
    (hcard : (((lists R ℓ).ncard : ℕ) : ℝ) ≤ (C₀ * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ)) :
    P (markedEvent A col R ℓ r) ≤
      ENNReal.ofReal ((C₀ * ((R : ℝ) + 1) * Real.sqrt p / (ℓ : ℝ)) ^ (2 * ℓ)) := by
  have hfin' : (goodLists col R ℓ r).Finite := hfin.subset (goodLists_subset col R ℓ r)
  have h1 : markedEvent A col R ℓ r = ⋃ l ∈ hfin'.toFinset, ⋂ z ∈ l.toFinset, A z := by
    ext ω
    simp [markedEvent]
  have hcn : (hfin'.toFinset.card : ℝ) ≤ (C₀ * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin']
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard (goodLists_subset col R ℓ r) hfin)).trans hcard
  have hx : 0 ≤ (C₀ * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ) := by positivity
  calc P (markedEvent A col R ℓ r)
      = P (⋃ l ∈ hfin'.toFinset, ⋂ z ∈ l.toFinset, A z) := by rw [h1]
    _ ≤ ∑ l ∈ hfin'.toFinset, P (⋂ z ∈ l.toFinset, A z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ hfin'.toFinset, (ENNReal.ofReal p) ^ ℓ := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := hfin'.mem_toFinset.mp hl
        have := measure_biInter_le P A col r (hind r) _ hp l hl'.2.2.1 hl'.2.2.2
        rwa [hl'.1] at this
    _ = (hfin'.toFinset.card : ℝ≥0∞) * (ENNReal.ofReal p) ^ ℓ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((C₀ * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ)) *
          ENNReal.ofReal (p ^ ℓ) := by
        rw [ENNReal.ofReal_pow hp0]
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcn
    _ = ENNReal.ofReal ((C₀ * ((R : ℝ) + 1) * Real.sqrt p / (ℓ : ℝ)) ^ (2 * ℓ)) := by
        rw [← ENNReal.ofReal_mul hx]
        congr 1
        have hsq : Real.sqrt p ^ (2 * ℓ) = p ^ ℓ := by rw [pow_mul, Real.sq_sqrt hp0]
        rw [mul_div_right_comm (C₀ * ((R : ℝ) + 1)) (Real.sqrt p) (ℓ : ℝ), mul_pow, hsq]

/-- The integral of the dominating function. -/
theorem lintegral_dom_le [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℤ × ℤ → Set Ω) (hA : ∀ z, MeasurableSet (A z)) (col : ℤ × ℤ → Fin q)
    (hind : ∀ r : Fin q, iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => A z) P)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ z, P (A z) ≤ ENNReal.ofReal p) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcount : ∀ R ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ R + 1 → (lists R ℓ).Finite ∧
      (((lists R ℓ).ncard : ℕ) : ℝ) ≤ (C₀ * ((R : ℝ) + 1) / (ℓ : ℝ)) ^ (2 * ℓ))
    (R : ℕ) :
    ∫⁻ ω, dom A col R ⌊2 * (C₀ * ((R : ℝ) + 1) * Real.sqrt p)⌋₊ ω ∂P ≤
      ENNReal.ofReal (3 * q * (C₀ * ((R : ℝ) + 1) * Real.sqrt p)) := by
  set a : ℝ := C₀ * ((R : ℝ) + 1) * Real.sqrt p with ha_def
  have ha : 0 ≤ a := by positivity
  set K : ℕ := ⌊2 * a⌋₊ with hK
  have hKa : (K : ℝ) ≤ 2 * a := Nat.floor_le (by positivity)
  have hind1 : ∀ (r : Fin q) (ℓ : ℕ), Measurable
      ((markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞)) := fun r ℓ =>
    measurable_one.indicator (measurableSet_markedEvent hA col R ℓ r)
  have hmeas : ∀ r : Fin q, Measurable (fun ω => (K : ℝ≥0∞) +
      ∑ ℓ ∈ Finset.Ioc K (R + 1), (markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞) ω) :=
    fun r => measurable_const.add (Finset.measurable_sum _ fun ℓ _ => hind1 r ℓ)
  have hclass : ∀ r : Fin q, ∫⁻ ω, ((K : ℝ≥0∞) +
      ∑ ℓ ∈ Finset.Ioc K (R + 1), (markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞) ω) ∂P ≤
        ENNReal.ofReal (3 * a) := by
    intro r
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ (fun ℓ _ => hind1 r ℓ)]
    simp_rw [lintegral_indicator_one (measurableSet_markedEvent hA col R _ r)]
    have hterm : ∀ ℓ ∈ Finset.Ioc K (R + 1),
        P (markedEvent A col R ℓ r) ≤ ENNReal.ofReal (a * (1 / 2) ^ ℓ) := by
      intro ℓ hℓ
      rw [Finset.mem_Ioc] at hℓ
      have h1 : 1 ≤ ℓ := by omega
      have h3 : 2 * a ≤ ℓ := by
        have h4 : (K : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ.1
        have h5 := Nat.lt_floor_add_one (2 * a)
        linarith
      obtain ⟨hfin, hcard⟩ := hcount R ℓ h1 hℓ.2
      refine (measure_markedEvent_le P A col hind hp0 hp hC₀.le R ℓ r hfin hcard).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      exact pow_le_mul_half_pow ha h1 h3
    have hsumnn : ∀ ℓ ∈ Finset.Ioc K (R + 1), 0 ≤ a * (1 / 2 : ℝ) ^ ℓ :=
      fun ℓ _ => by positivity
    calc (K : ℝ≥0∞) + ∑ ℓ ∈ Finset.Ioc K (R + 1), P (markedEvent A col R ℓ r)
        ≤ ENNReal.ofReal (2 * a) + ∑ ℓ ∈ Finset.Ioc K (R + 1), ENNReal.ofReal (a * (1 / 2) ^ ℓ) :=
          add_le_add (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hKa)
            (Finset.sum_le_sum hterm)
      _ = ENNReal.ofReal (2 * a + ∑ ℓ ∈ Finset.Ioc K (R + 1), a * (1 / 2) ^ ℓ) := by
          rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hsumnn),
            ENNReal.ofReal_sum_of_nonneg hsumnn]
      _ ≤ ENNReal.ofReal (3 * a) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have := sum_half_pow_le K (R + 1)
          nlinarith
  calc ∫⁻ ω, dom A col R K ω ∂P
      = ∑ r : Fin q, ∫⁻ ω, ((K : ℝ≥0∞) +
          ∑ ℓ ∈ Finset.Ioc K (R + 1),
            (markedEvent A col R ℓ r).indicator (1 : Ω → ℝ≥0∞) ω) ∂P :=
        lintegral_finsetSum _ (fun r _ => hmeas r)
    _ ≤ ∑ _r : Fin q, ENNReal.ofReal (3 * a) := Finset.sum_le_sum fun r _ => hclass r
    _ = ENNReal.ofReal (3 * q * a) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end AhlbergHoffman.Strict.Improvement.SparsePathAux
