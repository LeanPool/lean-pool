/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Good
public import LeanPool.FiniteStateNormality.Agafonov.WeightedProduct
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Pi

/-!
# Finite pattern concentration
Álvarez, Becher and Carton, JCSS 103 (2019), Lemma 16.
Fully contained occurrences are separated into residue classes.
Within each class the selected coordinates are injective, so the
product law factors into independent finite blocks. The boundary
loss is explicit, and no independence between residue classes is used.
-/

@[expose] public section

namespace Agafonov.Becher.A3
open scoped BigOperators ENNReal
open Filter Topology MeasureTheory
noncomputable section
private theorem sum_cylinder_weighted {a : ℕ} (μ : LetterDistribution a)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I → J) (he : Function.Injective e) (F : (I → Fin a) → ℝ) :
    (∑ x : J → Fin a, (∏ j, μ.prob (x j)) * F (fun i => x (e i))) =
      ∑ y : I → Fin a, (∏ i, μ.prob (y i)) * F y := by
  classical
  calc
    _ = ∑ x : J → Fin a, ∑ y : I → Fin a,
        ((∏ j, μ.prob (x j)) *
          (if ∀ i, x (e i) = y i then (1 : ℝ) else 0)) * F y := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (fun i => x (e i))]
      · simp
      · intro y _ hy
        have hn : ¬ ∀ i, x (e i) = y i :=
          fun h => hy (funext fun i => (h i).symm)
        rw [ite_eq_right hn, mul_zero, zero_mul]
      · simp
    _ = ∑ y : I → Fin a, (∑ x : J → Fin a,
        (∏ j, μ.prob (x j)) *
          (if ∀ i, x (e i) = y i then (1 : ℝ) else 0)) * F y := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [μ.sum_injective_cylinder e he y]
private def phaseStarts (n r : ℕ) (s : Fin r) : Finset ℕ :=
  (Finset.range (n - (r - 1))).filter (fun j => j % r = s.val)
private theorem phase_start_spec {n r : ℕ} (s : Fin r) {i : ℕ}
    (hi : i ∈ phaseStarts n r s) :
    i + r ≤ n ∧ i % r = s.val := by
  have hr : 0 < r := Nat.zero_lt_of_lt s.isLt
  change i ∈ (Finset.range (n - (r - 1))).filter (fun j => j % r = s.val) at hi
  have h := Finset.mem_filter.mp hi
  exact ⟨by have hh := Finset.mem_range.mp h.1; omega, h.2⟩
private theorem phase_disjoint {n r : ℕ} (s : Fin r)
    {i j : ℕ} (hi : i ∈ phaseStarts n r s) (hj : j ∈ phaseStarts n r s)
    (hne : i ≠ j) : i + r ≤ j ∨ j + r ≤ i := by
  have hi' := Nat.mod_add_div i r
  have hj' := Nat.mod_add_div j r
  rw [(phase_start_spec s hi).2] at hi'
  rw [(phase_start_spec s hj).2] at hj'
  rcases lt_trichotomy (i / r) (j / r) with h | h | h
  · left
    have hm := Nat.mul_le_mul_left r (show i / r + 1 ≤ j / r by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · rw [h] at hi'
    exact (hne (by omega)).elim
  · right
    have hm := Nat.mul_le_mul_left r (show j / r + 1 ≤ i / r by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
private theorem phase_card_le (n r : ℕ) (s : Fin r) :
    (phaseStarts n r s).card ≤ n / r := by
  classical
  have hr : 0 < r := Nat.zero_lt_of_lt s.isLt
  let f : (phaseStarts n r s) → Fin (n / r) := fun i =>
    ⟨i.val / r, by
      have h : (i.val + r) / r ≤ n / r :=
        Nat.div_le_div_right (phase_start_spec s i.property).1
      rw [Nat.add_div_right _ hr] at h
      omega⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have hq : i.val / r = j.val / r := congrArg Fin.val h
    have hi := Nat.mod_add_div i.val r
    have hj := Nat.mod_add_div j.val r
    rw [(phase_start_spec s i.property).2, hq] at hi
    rw [(phase_start_spec s j.property).2] at hj
    omega
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fin] using h
private theorem sum_phases (n r : ℕ) (hr : 0 < r) (F : ℕ → ℝ) :
    (∑ s : Fin r, ∑ i ∈ phaseStarts n r s, F i) =
      ∑ i ∈ Finset.range (n - (r - 1)), F i := by
  classical
  simp only [phaseStarts, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let s : Fin r := ⟨i % r, Nat.mod_lt _ hr⟩
  rw [Finset.sum_eq_single s]
  · have h : i % r = s.val := rfl
    rw [ite_eq_left h]
  · intro j _ hj
    apply ite_eq_right
    intro he
    exact hj (Fin.ext he.symm)
  · simp
private def phaseDeviation {a n : ℕ} (μ : LetterDistribution a)
    (u : List (Fin a)) (s : Fin u.length) (v : Fin n → Fin a) : ℝ :=
  ∑ i ∈ phaseStarts n u.length s,
    ((finiteBlockIndicator u (List.ofFn v) i : ℝ) - μ.wordMass u)
private theorem sum_phaseDeviation {a n : ℕ} (μ : LetterDistribution a)
    (u : List (Fin a)) (hu : 0 < u.length) (v : Fin n → Fin a) :
    (∑ s : Fin u.length, phaseDeviation μ u s v) =
      (containedCount u (List.ofFn v) : ℝ) -
        ((n - (u.length - 1) : ℕ) : ℝ) * μ.wordMass u := by
  classical
  unfold phaseDeviation
  rw [sum_phases n u.length hu, Finset.sum_sub_distrib]
  have hn : u ≠ [] := List.ne_nil_of_length_pos hu
  simp only [containedCount, ite_eq_right hn, finiteSlidingCount, List.length_ofFn,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sum]
/-- The exponential moment of one Bernoulli indicator with mean p. -/
private theorem bernoulli_exp_bound (p t : ℝ) (hp : 0 ≤ p) (ht : |t| ≤ 1) :
    Real.exp (-t * p) * (1 + p * (Real.exp t - 1)) ≤
      Real.exp (p * t^2) := by
  have hq := Real.abs_exp_sub_one_sub_id_le ht
  have hsmall : Real.exp t - 1 - t ≤ t^2 := (le_abs_self _).trans hq
  calc
    _ ≤ Real.exp (-t * p) * Real.exp (p * (Real.exp t - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]
    _ = Real.exp (p * (Real.exp t - 1 - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsmall hp)
private theorem block_exp_bound {a : ℕ} (μ : LetterDistribution a)
    (u : List (Fin a)) (t : ℝ) (ht : |t| ≤ 1) :
    (∑ v : Fin u.length → Fin a, μ.wordMass (List.ofFn v) *
      Real.exp (t * ((if v = u.get then (1 : ℝ) else 0) - μ.wordMass u))) ≤
      Real.exp (μ.wordMass u * t^2) := by
  classical
  let p := μ.wordMass u
  have hmass : (∑ v : Fin u.length → Fin a, μ.wordMass (List.ofFn v)) = 1 :=
    μ.sum_wordMass _
  have hsingle : (∑ v : Fin u.length → Fin a,
      if v = u.get then μ.wordMass (List.ofFn v) * (Real.exp t - 1) else 0) =
        p * (Real.exp t - 1) := by
    rw [Finset.sum_eq_single u.get]
    · rw [ite_eq_left rfl, List.ofFn_get]
    · intro v _ hv
      exact ite_eq_right hv
    · simp
  calc
    _ = Real.exp (-t * p) *
        ∑ v : Fin u.length → Fin a,
          (μ.wordMass (List.ofFn v) +
            (if v = u.get then μ.wordMass (List.ofFn v) * (Real.exp t - 1) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = u.get
      · rw [ite_eq_left hv, ite_eq_left hv]
        have he : t * (1 - p) = -t * p + t := by ring
        change μ.wordMass (List.ofFn v) * Real.exp (t * (1 - p)) = _
        rw [he, Real.exp_add]
        ring
      · rw [ite_eq_right hv, ite_eq_right hv]
        have he : t * (0 - p) = -t * p := by ring
        change μ.wordMass (List.ofFn v) * Real.exp (t * (0 - p)) = _
        rw [he, add_zero, mul_comm]
    _ = Real.exp (-t * p) * (1 + p * (Real.exp t - 1)) := by
      rw [Finset.sum_add_distrib, hmass, hsingle]
    _ ≤ _ := bernoulli_exp_bound p t (μ.wordMass_nonneg u) ht
/-- The exact product-law moment bound for a residue class, with
its actual number of contained starts (possibly zero). -/
private theorem phase_exp_bound {a n : ℕ} (μ : LetterDistribution a)
    (u : List (Fin a)) (s : Fin u.length) (t : ℝ) (ht : |t| ≤ 1) :
    (∑ v : Fin n → Fin a, μ.wordMass (List.ofFn v) *
        Real.exp (t * phaseDeviation μ u s v)) ≤
      Real.exp ((n / u.length : ℕ) * μ.wordMass u * t^2) := by
  classical
  let S := phaseStarts n u.length s
  let e : S × Fin u.length → Fin n := fun ij =>
    ⟨ij.1.val + ij.2.val, by
      have h := (phase_start_spec s ij.1.property).1
      have hj := ij.2.isLt
      omega⟩
  have he : Function.Injective e := by
    intro x y h
    have hh : x.1.val + x.2.val = y.1.val + y.2.val := congrArg Fin.val h
    have hx := x.2.isLt
    have hy := y.2.isLt
    have hi : x.1.val = y.1.val := by
      by_contra hne
      rcases phase_disjoint s x.1.property y.1.property hne with hsep | hsep <;> omega
    exact Prod.ext (Subtype.ext hi) (Fin.ext (by omega))
  let G (v : Fin u.length → Fin a) : ℝ :=
    Real.exp (t * ((if v = u.get then (1 : ℝ) else 0) - μ.wordMass u))
  let F (v : S × Fin u.length → Fin a) : ℝ :=
    ∏ i : S, G (fun j => v (i,j))
  have hfactor (v : Fin n → Fin a) :
      Real.exp (t * phaseDeviation μ u s v) = F (fun i => v (e i)) := by
    unfold phaseDeviation
    change Real.exp (t * ∑ i ∈ S,
      ((finiteBlockIndicator u (List.ofFn v) i : ℝ) - μ.wordMass u)) = _
    rw [Finset.mul_sum, Real.exp_sum]
    change (∏ i ∈ S, Real.exp (t * ((finiteBlockIndicator u (List.ofFn v) i : ℝ) -
      μ.wordMass u))) = _
    rw [← Finset.prod_coe_sort S (fun i => Real.exp (t *
      ((finiteBlockIndicator u (List.ofFn v) i : ℝ) - μ.wordMass u)))]
    change (∏ i : S, Real.exp (t * ((finiteBlockIndicator u (List.ofFn v) i.val : ℝ) -
      μ.wordMass u))) = ∏ i : S, G (fun j => v (e (i,j)))
    apply Finset.prod_congr rfl
    intro i _
    have hi := (phase_start_spec s i.property).1
    rw [finiteBlockIndicator_ofFn u v i.val hi]
    unfold G
    have hc : (∀ j : Fin u.length, v ⟨i.val + j.val, by omega⟩ = u.get j) ↔
        (fun j => v (e (i,j))) = u.get := by
      constructor
      · exact fun h => funext h
      · exact fun h j => congrFun h j
    by_cases hb : (fun j => v (e (i,j))) = u.get
    · rw [ite_eq_left (hc.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb (hc.mp h)), ite_eq_right hb]
  have hcard : Fintype.card S ≤ n / u.length := by
    rw [Fintype.card_coe]
    exact phase_card_le n u.length s
  have hnonneg : 0 ≤ μ.wordMass u * t^2 := mul_nonneg (μ.wordMass_nonneg _) (sq_nonneg _)
  calc
    _ = ∑ v : Fin n → Fin a, (∏ j, μ.prob (v j)) * F (fun i => v (e i)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [LetterDistribution.wordMass_ofFn, hfactor]
    _ = ∑ z : S × Fin u.length → Fin a, (∏ i, μ.prob (z i)) * F z :=
      sum_cylinder_weighted μ e he F
    _ = ∑ z : S → Fin u.length → Fin a,
          ∏ i : S, (μ.wordMass (List.ofFn (z i)) * G (z i)) := by
      apply Fintype.sum_equiv (Equiv.curry S (Fin u.length) (Fin a))
      intro z
      change (∏ j : S × Fin u.length, μ.prob (z j)) *
        (∏ i : S, G (fun j => z (i,j))) =
          ∏ i : S, μ.wordMass (List.ofFn (fun j => z (i,j))) * G (fun j => z (i,j))
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [LetterDistribution.wordMass_ofFn]
    _ = ∏ _i : S, ∑ v : Fin u.length → Fin a, μ.wordMass (List.ofFn v) * G v :=
      (Fintype.prod_sum (fun (_i : S) v => μ.wordMass (List.ofFn v) * G v)).symm
    _ ≤ ∏ _i : S, Real.exp (μ.wordMass u * t^2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun v _ => mul_nonneg (μ.wordMass_nonneg _) (Real.exp_pos _).le)
      · intro i _
        exact block_exp_bound μ u t ht
    _ = Real.exp ((Fintype.card S : ℝ) * (μ.wordMass u * t^2)) := by
      rw [← Real.exp_sum]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right
        (show (Fintype.card S : ℝ) ≤ (n / u.length : ℕ) by exact_mod_cast hcard) hnonneg
      nlinarith only [h]
private theorem bad_has_phase {a n : ℕ} (μ : LetterDistribution a)
    (u : List (Fin a)) (hu : 0 < u.length) (hun : u.length ≤ n)
    (ε : ℝ) (v : Fin n → Fin a)
    (hbad : ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) -
      (n : ℝ) * μ.wordMass u|) :
    ∃ s : Fin u.length, (ε * (n : ℝ) -
      ((u.length - 1 : ℕ) : ℝ) * μ.wordMass u) / (u.length : ℝ) ≤
        |phaseDeviation μ u s v| := by
  classical
  let r := u.length
  let p := μ.wordMass u
  let δ := (ε * (n : ℝ) - ((r - 1 : ℕ) : ℝ) * p) / (r : ℝ)
  have hr : 0 < (r : ℝ) := by exact_mod_cast hu
  have hsplit := sum_phaseDeviation μ u hu v
  have hcast : ((n - (r - 1) : ℕ) : ℝ) = (n : ℝ) - ((r - 1 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  change (∑ s : Fin r, phaseDeviation μ u s v) =
    (containedCount u (List.ofFn v) : ℝ) - ((n - (r-1) : ℕ) : ℝ) * p at hsplit
  rw [hcast] at hsplit
  have heq : (containedCount u (List.ofFn v) : ℝ) - (n : ℝ) * p =
      (∑ s : Fin r, phaseDeviation μ u s v) - ((r-1 : ℕ) : ℝ) * p := by
    rw [hsplit]
    ring
  change ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) - (n : ℝ) * p| at hbad
  rw [heq] at hbad
  have hsum : |∑ s : Fin r, phaseDeviation μ u s v| ≤
      ∑ s : Fin r, |phaseDeviation μ u s v| := by
    exact Finset.abs_sum_le_sum_abs _ _
  have htriangle := abs_sub_le (∑ s : Fin r, phaseDeviation μ u s v)
    0 (((r-1 : ℕ) : ℝ) * p)
  have hp := μ.wordMass_nonneg u
  have hnn : 0 ≤ ((r-1 : ℕ) : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hnn] at htriangle
  by_contra hn
  have hall (s : Fin r) : |phaseDeviation μ u s v| < δ :=
    lt_of_not_ge (fun hs => hn ⟨s, hs⟩)
  have hlt : (∑ s : Fin r, |phaseDeviation μ u s v|) < ∑ _s : Fin r, δ := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hu⟩, Finset.mem_univ _⟩
    · intro s _
      exact hall s
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hδ : (r : ℝ) * δ = ε * (n : ℝ) - ((r-1 : ℕ) : ℝ) * p := by
    dsimp [δ]
    field_simp [hr.ne']
  linarith
private theorem bad_weight_bound {a n : ℕ} (ha : 0 < a)
    (u : List (Fin a)) (ε tilt δ : ℝ) (htilt : 0 < tilt) (htilt' : |tilt| ≤ 1)
    (hphase : ∀ v : Fin n → Fin a,
      ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) -
        (n : ℝ) / (a : ℝ)^u.length| →
      ∃ s : Fin u.length, δ ≤ |phaseDeviation (LetterDistribution.uniform a ha) u s v|) :
    (badWordCount u n ε : ℝ) * ((a : ℝ)^n)⁻¹ * Real.exp (tilt * δ) ≤
      2 * (u.length : ℝ) *
        Real.exp ((n / u.length : ℕ) * ((a : ℝ)^u.length)⁻¹ * tilt^2) := by
  classical
  let μ := LetterDistribution.uniform a ha
  let B : Finset (Fin n → Fin a) := Finset.univ.filter (fun v =>
    ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) -
      (n : ℝ) / (a : ℝ)^u.length|)
  let Y (s : Fin u.length) (v : Fin n → Fin a) := phaseDeviation μ u s v
  have hcard : B.card = badWordCount u n ε := rfl
  have hmoment (s : Fin u.length) (t : ℝ) (ht : |t| ≤ 1) :
      (∑ v : Fin n → Fin a, μ.wordMass (List.ofFn v) * Real.exp (t * Y s v)) ≤
        Real.exp ((n / u.length : ℕ) * ((a : ℝ)^u.length)⁻¹ * t^2) := by
    have h := phase_exp_bound (n := n) μ u s t ht
    simpa only [μ, LetterDistribution.uniform_wordMass] using h
  let T (s : Fin u.length) (v : Fin n → Fin a) :=
    Real.exp (tilt * Y s v) + Real.exp (-tilt * Y s v)
  have hT (s : Fin u.length) (v : Fin n → Fin a) : 0 ≤ T s v :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpoint (v : Fin n → Fin a) (hv : v ∈ B) :
      Real.exp (tilt * δ) ≤ ∑ s : Fin u.length, T s v := by
    obtain ⟨s, hs⟩ := hphase v (Finset.mem_filter.mp hv).2
    have hh : Real.exp (tilt * δ) ≤ T s v := by
      change δ ≤ |Y s v| at hs
      by_cases h : 0 ≤ Y s v
      · rw [abs_of_nonneg h] at hs
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs htilt.le)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg (lt_of_not_ge h)] at hs
        have hle := mul_le_mul_of_nonneg_left hs htilt.le
        have he : tilt * δ ≤ -tilt * Y s v := by linarith
        exact (Real.exp_le_exp.mpr he).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact hh.trans (Finset.single_le_sum (fun j _ => hT j v) (Finset.mem_univ s))
  calc
    _ = ∑ v ∈ B, μ.wordMass (List.ofFn v) * Real.exp (tilt * δ) := by
      simp only [μ, LetterDistribution.uniform_wordMass, List.length_ofFn, Finset.sum_const,
        nsmul_eq_mul, hcard]
      ring
    _ ≤ ∑ v ∈ B, μ.wordMass (List.ofFn v) * ∑ s : Fin u.length, T s v := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (hpoint v hv) (μ.wordMass_nonneg _)
    _ ≤ ∑ v : Fin n → Fin a, μ.wordMass (List.ofFn v) * ∑ s : Fin u.length, T s v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro v _ _
      exact mul_nonneg (μ.wordMass_nonneg _) (Finset.sum_nonneg (fun s _ => hT s v))
    _ = ∑ s : Fin u.length, ∑ v : Fin n → Fin a, μ.wordMass (List.ofFn v) * T s v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _s : Fin u.length, (2 *
        Real.exp ((n / u.length : ℕ) * ((a : ℝ)^u.length)⁻¹ * tilt^2)) := by
      apply Finset.sum_le_sum
      intro s _
      change (∑ v : Fin n → Fin a, μ.wordMass (List.ofFn v) *
        (Real.exp (tilt * Y s v) + Real.exp (-tilt * Y s v))) ≤ _
      simp only [mul_add, Finset.sum_add_distrib]
      have hneg : |-tilt| ≤ 1 := by rw [abs_neg]; exact htilt'
      have hp := hmoment s tilt htilt'
      have hm := hmoment s (-tilt) hneg
      rw [neg_sq] at hm
      linarith
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
/-- Lemma 16, including the sharper fixed-pattern bound. -/
theorem fixedPatternConcentrationStatement_holds : fixedPatternConcentrationStatement := by
  intro a n u ε hrange
  obtain ⟨ha, hr, _hn, hm, hlo, hhi⟩ := hrange
  let r := u.length
  let A : ℝ := (a : ℝ)^r
  let p : ℝ := A⁻¹
  let tilt : ℝ := ε / (2*p)
  let δ : ℝ := (ε * (n : ℝ) - ((r-1 : ℕ) : ℝ) * p) / (r : ℝ)
  have haN : 0 < a := by omega
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hp : 0 < p := inv_pos.mpr hA
  have hpA : p * A = 1 := inv_mul_cancel₀ hA.ne'
  have hpone : p ≤ 1 := by
    apply (inv_le_one₀ hA).2
    exact one_le_pow₀ haR.le
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hmR : 0 < ((n/r : ℕ) : ℝ) := by exact_mod_cast hm
  have hnr : r ≤ n := by
    by_contra h
    have hz := Nat.div_eq_of_lt (Nat.lt_of_not_ge h)
    change 0 < n / r at hm
    rw [hz] at hm
    omega
  have hmul := Nat.div_mul_le_self n r
  have hmulR : ((n/r : ℕ) : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
  have hfloor : ((n/r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hrR).mpr hmulR
  change (6 : ℝ) / ((n/r : ℕ) : ℝ) ≤ ε at hlo
  change ε ≤ p at hhi
  have hε : 0 < ε := (div_pos (by norm_num) hmR).trans_le hlo
  have hlow := (div_le_iff₀ hmR).mp hlo
  have hscale : 6 ≤ ε * (n : ℝ) / (r : ℝ) := by
    rw [mul_div_assoc]
    exact hlow.trans (mul_le_mul_of_nonneg_left hfloor hε.le)
  have htilt : 0 < tilt := div_pos hε (by positivity)
  have htilthalf : tilt ≤ 1/2 := by
    dsimp [tilt]
    apply (div_le_iff₀ (show 0 < 2*p by positivity)).mpr
    linarith
  have htiltabs : |tilt| ≤ 1 := by rw [abs_of_nonneg htilt.le]; linarith
  have hboundary : ((r-1 : ℕ) : ℝ) * p < (r : ℝ) := by
    have hh : ((r-1 : ℕ) : ℝ) < (r : ℝ) := by
      exact_mod_cast (show r-1 < r by omega)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hpone).trans_lt hh
  have hδlt : (5/6 : ℝ) * (ε * (n : ℝ) / (r : ℝ)) < δ := by
    dsimp [δ]
    have hdiv : ((r-1 : ℕ) : ℝ) * p / (r : ℝ) < 1 := (div_lt_one hrR).mpr hboundary
    rw [sub_div]
    linarith
  have hphase (v : Fin n → Fin a) (hv : ε * (n : ℝ) ≤
      |(containedCount u (List.ofFn v) : ℝ) - (n : ℝ)/(a : ℝ)^u.length|) :
      ∃ s : Fin u.length, δ ≤
        |phaseDeviation (LetterDistribution.uniform a haN) u s v| := by
    have hv' : ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) -
      (n : ℝ) * (LetterDistribution.uniform a haN).wordMass u| := by
      rwa [LetterDistribution.uniform_wordMass, ← div_eq_mul_inv]
    obtain ⟨s, hs⟩ := bad_has_phase (LetterDistribution.uniform a haN) u hr hnr ε v hv'
    exact ⟨s, by simpa only [δ, p, A, r, LetterDistribution.uniform_wordMass] using hs⟩
  have hB := bad_weight_bound haN u ε tilt δ htilt htiltabs hphase
  have hbexp : (badWordCount u n ε : ℝ) * ((a : ℝ)^n)⁻¹ ≤
      2 * (r : ℝ) * Real.exp (((n/r : ℕ) : ℝ) * p * tilt^2 - tilt * δ) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (tilt*δ))
    have he : ((n/r : ℕ) : ℝ) * p * tilt^2 - tilt * δ + tilt * δ =
        ((n/r : ℕ) : ℝ) * p * tilt^2 := by ring
    calc
      _ ≤ 2 * (r : ℝ) * Real.exp (((n/r : ℕ) : ℝ) * p * tilt^2) := hB
      _ = 2 * (r : ℝ) * Real.exp
          (((n/r : ℕ) : ℝ) * p * tilt^2 - tilt * δ + tilt * δ) := by rw [he]
      _ = _ := by rw [Real.exp_add]; ring
  have hexp : ((n/r : ℕ) : ℝ) * p * tilt^2 - tilt * δ <
      -(A * ε^2 * (n : ℝ) / (6 * (r : ℝ))) := by
    have hfloor' := mul_le_mul_of_nonneg_right hfloor
      (show 0 ≤ p * tilt^2 from mul_nonneg hp.le (sq_nonneg _))
    have hδ' := mul_lt_mul_of_pos_left hδlt htilt
    have he :
        ((n : ℝ)/(r : ℝ)) * p * tilt^2 -
          tilt * ((5/6 : ℝ) * (ε * (n : ℝ)/(r : ℝ))) =
          -(A * ε^2 * (n : ℝ)/(6 * (r : ℝ))) := by
      have htilteq : tilt = ε * A / 2 := by
        dsimp [tilt]
        apply (div_eq_iff (show 2*p ≠ 0 by positivity)).2
        calc
          ε = ε * (p*A) := by rw [hpA, mul_one]
          _ = ε*A/2 * (2*p) := by ring
      rw [htilteq]
      have hprod : p * A^2 = A := by
        rw [pow_two, ← mul_assoc, hpA, one_mul]
      calc
        _ = (n : ℝ)/(r : ℝ) * (p*A^2) * ε^2 / 4 -
            ε*A/2*((5/6 : ℝ)*(ε*(n : ℝ)/(r : ℝ))) := by ring
        _ = _ := by rw [hprod]; ring
    rw [← he]
    nlinarith only [hfloor', hδ']
  have hstrong : (badWordCount u n ε : ℝ) * ((a : ℝ)^n)⁻¹ <
      2 * (r : ℝ) * patternTailFactor a r n ε := by
    apply hbexp.trans_lt
    change 2 * (r : ℝ) * Real.exp (((n/r : ℕ) : ℝ) * p * tilt^2 - tilt * δ) <
      2 * (r : ℝ) * Real.exp (-(A * ε^2 * (n : ℝ) / (6 * (r : ℝ))))
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp)
      (mul_pos (by norm_num) hrR)
  have hpow : 0 < (a : ℝ)^n := by positivity
  have hstrong' : (badWordCount u n ε : ℝ) <
      2 * (r : ℝ) * (a : ℝ)^n * patternTailFactor a r n ε := by
    rw [← div_eq_mul_inv] at hstrong
    have h := (div_lt_iff₀ hpow).mp hstrong
    calc
      _ < 2 * (r : ℝ) * patternTailFactor a r n ε * (a : ℝ)^n := h
      _ = _ := by ring
  refine ⟨?_, hstrong'⟩
  apply hstrong'.trans_le
  have he : n + 2*u.length - 2 = n + (2*u.length - 2) := by omega
  rw [he, pow_add]
  have hle : 1 ≤ (a : ℝ)^(2*u.length-2) := one_le_pow₀ haR.le
  have hmul := mul_le_mul_of_nonneg_left hle
    (show 0 ≤ 2 * (r : ℝ) * (a : ℝ)^n by positivity)
  rw [mul_one] at hmul
  have htail : 0 ≤ patternTailFactor a r n ε := (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_right hmul htail
  simpa only [mul_assoc] using hh
end
end Agafonov.Becher.A3
