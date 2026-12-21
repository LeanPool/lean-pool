/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic

/-! # Finite count PGF limit -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws

/-- After removing coefficients below degree m and dividing by z^m, the
terms above degree m contribute at most z for a subprobability series, by
`summable_nat_add_iff` and `Summable.tsum_le_tsum`. -/
theorem count_pgf_coeff_approximation (p : ℕ → ℝ) (hn : ∀ j, 0 ≤ p j)
    (hs : Summable p) (hmass : ∑' j, p j ≤ 1) (m : ℕ)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    dist (((∑' j, p j * z^j) - ∑ j ∈ Finset.range m, p j * z^j) / z^m) (p m) ≤ z := by
  -- Split the series at the desired coefficient and bound the remaining tail.
  let f (j : ℕ) := p j * z^j
  have hf : Summable f := hs.of_nonneg_of_le (fun j => mul_nonneg (hn j) (pow_nonneg hz.le _)) (fun
    j =>
    mul_le_of_le_one_right (hn j) (pow_le_one₀ hz.le hz'))
  rw [← hf.sum_add_tsum_nat_add m, add_sub_cancel_left]
  have hm : Summable (fun j => f (j + m)) := (summable_nat_add_iff m).2 hf
  rw [← hm.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add]
  let T := ∑' j : ℕ, f (j + 1 + m)
  have hshift : Summable (fun j => p (j + (m + 1))) := (summable_nat_add_iff (m+1)).2 hs
  have hft : Summable (fun j => f (j + (m + 1))) := (summable_nat_add_iff (m+1)).2 hf
  have htail : T ≤ z^(m+1) := by
    calc
      T = ∑' j : ℕ, f (j + (m + 1)) := by simp only [T, Nat.add_right_comm, Nat.add_assoc]
      _ ≤ ∑' j : ℕ, p (j + (m + 1)) * z^(m+1) := by
        apply hft.tsum_le_tsum _ (hshift.mul_right _)
        intro j
        unfold f
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hz' (by omega)) (hn _)
      _ = (∑' j : ℕ, p (j + (m + 1))) * z^(m+1) := tsum_mul_right
      _ ≤ z^(m+1) := by
        have hb : (∑' j : ℕ, p (j + (m + 1))) ≤ 1 := by
          have hnon : 0 ≤ ∑ j ∈ Finset.range (m+1), p j := Finset.sum_nonneg fun j _ => hn j
          rw [← hs.sum_add_tsum_nat_add (m+1)] at hmass
          linarith
        exact mul_le_of_le_one_left (pow_nonneg hz.le _) hb
  have hT : 0 ≤ T := tsum_nonneg fun j => mul_nonneg (hn _) (pow_nonneg hz.le _)
  change dist ((p m * z^m + T) / z^m) (p m) ≤ z
  rw [add_div, mul_div_cancel_right₀ _ (pow_pos hz m).ne', Real.dist_eq, add_sub_cancel_left,
    abs_of_nonneg (div_nonneg hT (pow_nonneg hz.le _))]
  apply (div_le_iff₀ (pow_pos hz _)).2
  simpa only [pow_succ, mul_comm] using htail

/-- Pointwise Cauchy generating functions have Cauchy count coefficients.
The uniform coefficient approximation is combined with
`Metric.cauchySeq_iff` and `cauchySeq_tendsto_of_complete`. -/
theorem cauchySeq_count_coeff_of_pgf (p : ℕ → ℕ → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hps : ∀ n, Summable (p n)) (hpm : ∀ n, ∑' j, p n j ≤ 1)
    (hpgf : ∀ z : ℝ, 0 < z → z ≤ 1 → CauchySeq (fun n => ∑' j, p n j * z ^ j)) :
    ∀ m, CauchySeq (fun n => p n m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    apply Metric.cauchySeq_iff.2
    intro ε hε
    let z : ℝ := min (ε / 4) 1
    have hz : 0 < z := lt_min (by positivity) zero_lt_one
    have hz₁ : z ≤ 1 := min_le_right _ _
    have hzε : z ≤ ε / 4 := min_le_left _ _
    let coeff (r : ℕ → ℝ) :=
      ((∑' j, r j * z ^ j) - ∑ j ∈ Finset.range m, r j * z ^ j) / z ^ m
    -- The generating function and each lower coefficient have a limit.
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hpgf z hz hz₁)
    have hl (j : Fin m) := cauchySeq_tendsto_of_complete (ih j j.isLt)
    choose q hq using hl
    have hsum : Tendsto (fun n => ∑ j ∈ Finset.range m, p n j * z ^ j) atTop
        (𝓝 (∑ j : Fin m, q j * z ^ (j : ℕ))) := by
      simp_rw [← Fin.sum_univ_eq_sum_range]
      exact tendsto_finsetSum _ fun j _ => (hq j).mul_const _
    have hcoeff : CauchySeq (fun n => coeff (p n)) :=
      ((hv.sub hsum).div_const (z ^ m)).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcoeff (ε / 4) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hi' := count_pgf_coeff_approximation (p i) (hp i) (hps i) (hpm i) m hz hz₁
    have hj' := count_pgf_coeff_approximation (p j) (hp j) (hps j) (hpm j) m hz hz₁
    change dist (coeff (p i)) (p i m) ≤ z at hi'
    change dist (coeff (p j)) (p j m) ≤ z at hj'
    calc
      dist (p i m) (p j m) ≤ dist (p i m) (coeff (p i)) +
          dist (coeff (p i)) (coeff (p j)) + dist (coeff (p j)) (p j m) :=
        dist_triangle4 _ _ _ _
      _ < ε := by rw [dist_comm (p i m)]; linarith [hN i hi j hj]

/-- Multivariate count coefficients are Cauchy when their generating functions
are Cauchy. The dimension induction groups the sums by the first coordinate
using `Fin.consEquiv` and `Summable.tsum_prod`. -/
theorem cauchySeq_multicount_coeff_of_pgf (d : ℕ)
    (p : ℕ → (Fin d → ℕ) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hps : ∀ n, Summable (p n)) (hpm : ∀ n, ∑' j, p n j ≤ 1)
    (hpgf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      CauchySeq (fun n => ∑' j, p n j * ∏ i, z i ^ j i)) :
    ∀ m, CauchySeq (fun n => p n m) := by
  induction d with
  | zero =>
    intro m
    -- In dimension zero there is only one coefficient.
    have h := hpgf (fun _ => 1) (fun _ => zero_lt_one) (fun _ => le_rfl)
    have h₀ (r : (Fin 0 → ℕ) → ℝ) : (∑' j, r j * ∏ i, (1 : ℝ) ^ j i) = r m := by
      rw [tsum_eq_single m (fun a ha => (ha (funext fun i => Fin.elim0 i)).elim)]
      simp
    simpa only [h₀] using h
  | succ d ih =>
    -- Separate the first coordinate and bound each weighted row.
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let row (r : (Fin (d+1) → ℕ) → ℝ) (m : ℕ) (j : Fin d → ℕ) := r (Fin.cons m j)
    have hsrow (r : (Fin (d+1) → ℕ) → ℝ) (hr : Summable r) (m : ℕ) :
        Summable (row r m) :=
      ((e.summable_iff).2 hr).prod_factor m
    have hmrow (r : (Fin (d+1) → ℕ) → ℝ) (hn : ∀ j, 0 ≤ r j)
        (hr : Summable r) (hm : ∑' j, r j ≤ 1) (m : ℕ) : ∑' j, row r m j ≤ 1 := by
      have hs := ((e.summable_iff).2 hr).prod
      calc
        _ ≤ ∑' a, ∑' j, row r a j :=
          hs.le_tsum m (fun j _ => tsum_nonneg fun a => hn _)
        _ = ∑' j, r j := (((e.summable_iff).2 hr).tsum_prod).symm.trans (e.tsum_eq r)
        _ ≤ _ := hm
    intro m
    rw [← Fin.cons_self_tail m]
    apply ih (fun n => row (p n) (m 0))
      (fun _ _ => hp _ _) (fun n => hsrow (p n) (hps n) _) (fun n => hmrow (p n) (hp n) (hps n) (hpm
        n) _)
    intro z hz hz₁
    let W (j : Fin d → ℕ) := ∏ i, z i ^ j i
    have hW₀ j : 0 ≤ W j := Finset.prod_nonneg fun i _ => pow_nonneg (hz i).le _
    have hW₁ j : W j ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => pow_nonneg (hz i).le _) fun i _ =>
        pow_le_one₀ (hz i).le (hz₁ i)
    let G (r : (Fin (d+1) → ℕ) → ℝ) (a : ℕ) := ∑' j : Fin d → ℕ, row r a j * W j
    have hr (r : (Fin (d+1) → ℕ) → ℝ) (hn : ∀ j, 0 ≤ r j) (hs : Summable r) :
        Summable (fun l : ℕ × (Fin d → ℕ) => row r l.1 l.2 * W l.2) :=
      ((e.summable_iff).2 hs).of_nonneg_of_le
        (fun l => mul_nonneg (hn _) (hW₀ l.2))
        (fun l => mul_le_of_le_one_right (hn _) (hW₁ l.2))
    have hg0 r (hn : ∀ j, 0 ≤ r j) a : 0 ≤ G r a :=
      tsum_nonneg fun j => mul_nonneg (hn _) (hW₀ j)
    have hgm r (hn : ∀ j, 0 ≤ r j) (hs : Summable r) (hm : ∑' j, r j ≤ 1) :
        ∑' a, G r a ≤ 1 := by
      calc
        _ = ∑' l : ℕ × (Fin d → ℕ), row r l.1 l.2 * W l.2 := (hr r hn hs).tsum_prod.symm
        _ ≤ ∑' l, r (e l) := (hr r hn hs).tsum_le_tsum
          (fun l => mul_le_of_le_one_right (hn _) (hW₁ l.2)) ((e.summable_iff).2 hs)
        _ ≤ 1 := (e.tsum_eq r).trans_le hm
    -- Factor the joint generating function into first-coordinate row totals.
    have hfactor (r : (Fin (d+1) → ℕ) → ℝ) (hn : ∀ j, 0 ≤ r j) (hs : Summable r)
        (v : ℝ) (hv : 0 < v) (hv₁ : v ≤ 1) :
        (∑' a, G r a * v^a) = ∑' j, r j * ∏ i, Fin.cons v z i ^ j i := by
      have hh : Summable (fun l : ℕ × (Fin d → ℕ) => (row r l.1 l.2 * W l.2) * v^l.1) :=
        (hr r hn hs).of_nonneg_of_le
          (fun l => mul_nonneg (mul_nonneg (hn _) (hW₀ l.2)) (pow_nonneg hv.le _))
          (fun l => mul_le_of_le_one_right (mul_nonneg (hn _) (hW₀ l.2)) (pow_le_one₀ hv.le hv₁))
      calc
        _ = ∑' a, ∑' j, (row r a j * W j) * v^a := by simp only [G, tsum_mul_right]
        _ = ∑' l : ℕ × (Fin d → ℕ), (row r l.1 l.2 * W l.2) * v^l.1 := hh.tsum_prod.symm
        _ = ∑' l : ℕ × (Fin d → ℕ), r (e l) * ∏ i, Fin.cons v z i ^ (e l) i := by
          apply tsum_congr
          intro l
          rw [show e l = Fin.cons l.1 l.2 from rfl]
          simp only [row, W, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          ring
        _ = _ := e.tsum_eq (fun j => r j * ∏ i, Fin.cons v z i ^ j i)
    -- Extract the first-coordinate coefficient from the joint PGF.
    have hh : ∀ v : ℝ, 0 < v → v ≤ 1 →
        CauchySeq (fun n => ∑' a, G (p n) a * v^a) := by
      intro v hv hv₁
      have h := hpgf (Fin.cons v z)
        (Fin.cases hv (fun i => hz i)) (Fin.cases hv₁ (fun i => hz₁ i))
      simpa only [hfactor _ (hp _) (hps _) _ hv hv₁] using h
    exact cauchySeq_count_coeff_of_pgf (fun n => G (p n))
      (fun n => hg0 (p n) (hp n))
      (fun n => (hr (p n) (hp n) (hps n)).prod)
      (fun n => hgm (p n) (hp n) (hps n) (hpm n)) hh (m 0)

/-- Cauchy count PGFs have a coefficientwise subprobability limit, using
`cauchySeq_multicount_coeff_of_pgf` and `summable_of_sum_le`. -/
theorem exists_subprobability_of_multicount_pgf (d : ℕ)
    (p : ℕ → (Fin d → ℕ) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hps : ∀ n, Summable (p n))
    (hpm : ∀ n, ∑' j, p n j ≤ 1)
    (hpgf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      CauchySeq (fun n => ∑' j, p n j * ∏ i, z i ^ j i)) :
    ∃ q : (Fin d → ℕ) → ℝ, (∀ j, 0 ≤ q j) ∧ Summable q ∧
      (∑' j, q j ≤ 1) ∧ ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (q j)) := by
  -- Completeness gives a limit for every coefficient.
  have hc := cauchySeq_multicount_coeff_of_pgf d p hp hps hpm hpgf
  choose q hq using fun j => cauchySeq_tendsto_of_complete (hc j)
  have hq0 : ∀ j, 0 ≤ q j := fun j => ge_of_tendsto (hq j) (Eventually.of_forall fun n => hp n j)
  -- Pass each finite-sum bound to the limit, then apply the nonnegative summability criterion.
  have hbound : ∀ s : Finset (Fin d → ℕ), ∑ j ∈ s, q j ≤ 1 := by
    intro s
    apply le_of_tendsto (tendsto_finsetSum s fun j _ => hq j)
    exact Eventually.of_forall fun n => (hps n).sum_le_tsum s (fun j _ => hp n j) |>.trans (hpm n)
  exact ⟨q, hq0, summable_of_sum_le hq0 hbound, Real.tsum_le_of_sum_le hq0 hbound, hq⟩

/-- A diagonal count PGF is bounded by the box mass plus `z^M` times
the outside mass, using `Finset.prod_le_prod_of_subset_of_le_one₀`. -/
theorem multicount_pgf_le_box (d : ℕ) (p : (Fin d → ℕ) → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : Summable p) (hm : ∑' j, p j = 1)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (M : ℕ) :
    (∑' j, p j * ∏ i, z ^ j i) ≤
      (∑ j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range M), p j) +
        (1 - ∑ j ∈ Fintype.piFinset (fun _ : Fin d => Finset.range M), p j) * z ^ M := by
  classical
  let B := Fintype.piFinset (fun _ : Fin d => Finset.range M)
  let W (j : Fin d → ℕ) := ∏ i, z ^ j i
  have hw0 (j : Fin d → ℕ) : 0 ≤ W j :=
    Finset.prod_nonneg fun _ _ => pow_nonneg hz.le _
  have hw1 (j : Fin d → ℕ) : W j ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => pow_nonneg hz.le _) (fun _ _ => pow_le_one₀ hz.le hz1)
  -- An offending coordinate bounds the whole product.
  have houtside (j : Fin d → ℕ) (hj : j ∉ B) : W j ≤ z ^ M := by
    have he : ∃ i, M ≤ j i := by
      by_contra h
      apply hj
      simp only [B, Fintype.mem_piFinset, Finset.mem_range]
      push Not at h
      exact h
    obtain ⟨i, hi⟩ := he
    calc
      W j ≤ z ^ j i := by
        simpa only [W, Finset.prod_singleton] using
          (Finset.prod_le_prod_of_subset_of_le_one₀
            (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
            (fun k _ => pow_nonneg hz.le (j k))
            (fun k _ _ => pow_le_one₀ hz.le hz1))
      _ ≤ z ^ M := pow_le_pow_of_le_one hz.le hz1 hi
  let f (j : Fin d → ℕ) := p j * W j
  have hf : Summable f := hs.of_nonneg_of_le
    (fun j => mul_nonneg (hp j) (hw0 j))
    (fun j => mul_le_of_le_one_right (hp j) (hw1 j))
  -- Split the series into the box and its complement.
  rw [← hf.sum_add_tsum_subtype_compl B]
  have hin : ∑ j ∈ B, f j ≤ ∑ j ∈ B, p j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hp j) (hw1 j)
  have hout : (∑' j : {j : Fin d → ℕ // j ∉ B}, f j) ≤
      (1 - ∑ j ∈ B, p j) * z ^ M := by
    calc
      _ ≤ ∑' j : {j : Fin d → ℕ // j ∉ B}, p j * z ^ M := by
        apply (hf.subtype _).tsum_le_tsum _ ((hs.subtype _).mul_right _)
        intro j
        exact mul_le_mul_of_nonneg_left (houtside j j.property) (hp j)
      _ = (∑' j : {j : Fin d → ℕ // j ∉ B}, p j) * z ^ M := tsum_mul_right
      _ = (1 - ∑ j ∈ B, p j) * z ^ M := by
        have ht := hs.sum_add_tsum_subtype_compl B
        rw [hm] at ht
        congr 1
        linarith
  exact add_le_add hin hout


/-- The diagonal PGF tightness condition makes the coefficientwise
subprobability limit a probability. Transfer the box estimates to the limit
with `tendsto_finsetSum` and `ge_of_tendsto`. -/
theorem multicount_limit_mass_one (d : ℕ) (p : ℕ → (Fin d → ℕ) → ℝ)
    (G : (Fin d → ℝ) → ℝ) (q : (Fin d → ℕ) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hs : ∀ n, Summable (p n))
    (hm : ∀ n, ∑' j, p n j = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hqs : Summable q) (hqm : ∑' j, q j ≤ 1)
    (hq : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (q j)))
    (hpgf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      Tendsto (fun n => ∑' j, p n j * ∏ i, z i ^ j i) atTop (𝓝 (G z)))
    (hnear : ∀ ε > (0 : ℝ), ∃ z, 0 < z ∧ z < 1 ∧ 1 - ε < G (fun _ => z)) :
    ∑' j, q j = 1 := by
  apply le_antisymm hqm
  -- Choose a diagonal PGF close to one and a box with small z^M.
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z, hz, hz1, hG⟩ := hnear (ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz1).eventually_le_const (by norm_num : (0 : ℝ) <
      1 / 2))
  let B := Fintype.piFinset (fun _ : Fin d => Finset.range M)
  have hpow := hM M le_rfl
  -- The PGF deficit bounds the outside mass eventually.
  have hout : ∀ᶠ n in atTop, 1 - ∑ j ∈ B, p n j ≤ ε := by
    filter_upwards [(hpgf (fun _ => z) (fun _ => hz) (fun _ => hz1.le)).eventually_const_le hG]
      with n hn
    have hbox := multicount_pgf_le_box d (p n) (hp n) (hs n) (hm n) hz hz1.le M
    have hb : ∑ j ∈ B, p n j ≤ 1 := by
      exact ((hs n).sum_le_tsum B (fun j _ => hp n j)).trans_eq (hm n)
    have hmul := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hb)
    change (∑' j, p n j * ∏ i, z ^ j i) ≤
      (∑ j ∈ B, p n j) + (1 - ∑ j ∈ B, p n j) * z ^ M at hbox
    linarith
  -- Transfer the finite-box bound through coefficientwise convergence.
  have hlim : 1 - ε ≤ ∑ j ∈ B, q j := by
    apply ge_of_tendsto (tendsto_finsetSum B fun j _ => hq j)
    filter_upwards [hout] with n hn
    linarith
  have hsum : ∑ j ∈ B, q j ≤ ∑' j, q j := hqs.sum_le_tsum B (fun j _ => hq0 j)
  linarith


/-- Coefficientwise convergence of probability masses gives convergence of
bounded weighted sums, by finite-sum truncation and `Summable.sum_add_tsum_subtype_compl`. -/
theorem tendsto_weighted_count_sum {α : Type*} (p : ℕ → α → ℝ) (q w : α → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hs : ∀ n, Summable (p n))
    (hm : ∀ n, ∑' j, p n j = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hqs : Summable q) (hqm : ∑' j, q j = 1)
    (hq : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (q j)))
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    Tendsto (fun n => ∑' j, p n j * w j) atTop (𝓝 (∑' j, q j * w j)) := by
  classical
  have hpw n : Summable (fun j => p n j * w j) := (hs n).of_nonneg_of_le
    (fun j => mul_nonneg (hp n j) (hw0 j))
    (fun j => mul_le_of_le_one_right (hp n j) (hw1 j))
  have hqw : Summable (fun j => q j * w j) := hqs.of_nonneg_of_le
    (fun j => mul_nonneg (hq0 j) (hw0 j))
    (fun j => mul_le_of_le_one_right (hq0 j) (hw1 j))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose a finite set carrying all but a small amount of the limit mass.
  have htotal := hqs.hasSum
  rw [HasSum, Metric.tendsto_nhds] at htotal
  obtain ⟨B, hB⟩ := (htotal (ε / 6) (by positivity)).exists
  rw [hqm, Real.dist_eq] at hB
  have hB' : 1 - ∑ j ∈ B, q j < ε / 6 := by
    have := (abs_sub_lt_iff.mp hB).2
    linarith
  -- On that set, both weighted and unweighted sums converge.
  have hfinite : Tendsto (fun n => ∑ j ∈ B, p n j * w j) atTop
      (𝓝 (∑ j ∈ B, q j * w j)) :=
    tendsto_finsetSum _ fun j _ => (hq j).mul_const _
  have hmass : Tendsto (fun n => ∑ j ∈ B, p n j) atTop
      (𝓝 (∑ j ∈ B, q j)) := tendsto_finsetSum _ fun j _ => hq j
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hfinite (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hmass (ε / 6) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn₁ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn₂ := hN₂ n (le_trans (le_max_right _ _) hn)
  -- The weighted tails are bounded by their respective missing masses.
  have hpout : (∑' j : {j // j ∉ B}, p n j * w j) ≤ 1 - ∑ j ∈ B, p n j := by
    have ht := (hs n).sum_add_tsum_subtype_compl B
    rw [hm n] at ht
    have hh : (∑' j : {j // j ∉ B}, p n j * w j) ≤ ∑' j : {j // j ∉ B}, p n j :=
      ((hpw n).subtype _).tsum_le_tsum
        (fun j => mul_le_of_le_one_right (hp n j) (hw1 j)) ((hs n).subtype _)
    linarith
  have hqout : (∑' j : {j // j ∉ B}, q j * w j) ≤ 1 - ∑ j ∈ B, q j := by
    have ht := hqs.sum_add_tsum_subtype_compl B
    rw [hqm] at ht
    have hh : (∑' j : {j // j ∉ B}, q j * w j) ≤ ∑' j : {j // j ∉ B}, q j :=
      (hqw.subtype _).tsum_le_tsum
        (fun j => mul_le_of_le_one_right (hq0 j) (hw1 j)) (hqs.subtype _)
    linarith
  have hpout0 : 0 ≤ ∑' j : {j // j ∉ B}, p n j * w j :=
    tsum_nonneg fun j => mul_nonneg (hp n j) (hw0 j)
  have hqout0 : 0 ≤ ∑' j : {j // j ∉ B}, q j * w j :=
    tsum_nonneg fun j => mul_nonneg (hq0 j) (hw0 j)
  -- The two discarded tails and the finite difference are small.
  rw [← (hpw n).sum_add_tsum_subtype_compl B, ← hqw.sum_add_tsum_subtype_compl B]
  rw [Real.dist_eq] at hn₁ hn₂ ⊢
  have h₁ := abs_sub_lt_iff.mp hn₁
  have h₂ := abs_sub_lt_iff.mp hn₂
  apply abs_lt.mpr
  constructor <;> linarith


/-- Pointwise limits of finite-dimensional count PGFs determine a probability
mass function when the diagonal limits approach one. The finite-box argument
prevents loss of mass, and `tendsto_nhds_unique` identifies the resulting PGF. -/
theorem exists_probability_of_multicount_pgf (d : ℕ)
    (p : ℕ → (Fin d → ℕ) → ℝ) (G : (Fin d → ℝ) → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hs : ∀ n, Summable (p n))
    (hm : ∀ n, ∑' j, p n j = 1)
    (hpgf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      Tendsto (fun n => ∑' j, p n j * ∏ i, z i ^ j i) atTop (𝓝 (G z)))
    (hnear : ∀ ε > (0 : ℝ), ∃ z, 0 < z ∧ z < 1 ∧ 1 - ε < G (fun _ => z)) :
    ∃ q : (Fin d → ℕ) → ℝ, (∀ j, 0 ≤ q j) ∧ Summable q ∧
      (∑' j, q j = 1) ∧ (∀ j, Tendsto (fun n => p n j) atTop (𝓝 (q j))) ∧
      ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
        G z = ∑' j, q j * ∏ i, z i ^ j i := by
  -- Extract each coefficient and retain the subprobability bound.
  obtain ⟨q, hq0, hqs, hqm, hq⟩ := exists_subprobability_of_multicount_pgf d p hp hs
    (fun n => (hm n).le) (fun z hz hz1 => (hpgf z hz hz1).cauchySeq)
  -- Diagonal tightness rules out escaped mass.
  have hqmass := multicount_limit_mass_one d p G q hp hs hm hq0 hqs hqm hq hpgf hnear
  refine ⟨q, hq0, hqs, hqmass, hq, ?_⟩
  intro z hz hz1
  -- Truncate the bounded weighted sums and identify their unique limit.
  have hw0 (j : Fin d → ℕ) : 0 ≤ ∏ i, z i ^ j i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hz i).le _
  have hw1 (j : Fin d → ℕ) : (∏ i, z i ^ j i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (hz i).le _) (fun i _ => pow_le_one₀ (hz i).le (hz1
      i))
  exact tendsto_nhds_unique (hpgf z hz hz1)
    (tendsto_weighted_count_sum p q (fun j => ∏ i, z i ^ j i)
      hp hs hm hq0 hqs hqmass hq hw0 hw1)

/-- Equal multivariate PGFs on the positive unit cube determine subprobability
count laws. Apply `cauchySeq_multicount_coeff_of_pgf` to the alternating
sequence of the two laws. For each coefficient, the metric Cauchy criterion
compares sufficiently late even and odd terms. If their coefficient distance
were positive, using that distance as the tolerance would force it to be
strictly smaller than itself. This recovers Airy upper-count laws from the PGF
identities supplied by weighted Fredholm time symmetries. -/
theorem multicount_eq_of_pgf (d : ℕ)
    (p q : (Fin d → ℕ) → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hps : Summable p) (hqs : Summable q)
    (hpm : ∑' j, p j ≤ 1) (hqm : ∑' j, q j ≤ 1)
    (he : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      (∑' j, p j * ∏ i, z i ^ j i) = ∑' j, q j * ∏ i, z i ^ j i) :
    p = q := by
  -- For each fixed admissible z, the PGF of r n at z is constant in n.
  let r : ℕ → (Fin d → ℕ) → ℝ := fun n => if n % 2 = 0 then p else q
  have hr₀ : ∀ n j, 0 ≤ r n j := by
    intro n j
    simp only [r]
    split_ifs
    · exact hp j
    · exact hq j
  have hrs : ∀ n, Summable (r n) := by
    intro n
    simp only [r]
    split_ifs
    · exact hps
    · exact hqs
  have hrm : ∀ n, ∑' j, r n j ≤ 1 := by
    intro n
    simp only [r]
    split_ifs
    · exact hpm
    · exact hqm
  have hrpgf : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ 1) →
      CauchySeq (fun n => ∑' j, r n j * ∏ i, z i ^ j i) := by
    intro z hz₀ hz₁
    have hconst :
        (fun n => ∑' j, r n j * ∏ i, z i ^ j i) =
          (fun _ : ℕ => ∑' j, p j * ∏ i, z i ^ j i) := by
      funext n
      simp only [r]
      split_ifs
      · rfl
      · exact (he z hz₀ hz₁).symm
    rw [hconst]
    exact cauchySeq_const (∑' j, p j * ∏ i, z i ^ j i)
  -- The coefficient theorem makes the interleaving Cauchy. Opposite parity
  -- terms then force the distance between p and q to be zero.
  have hc := cauchySeq_multicount_coeff_of_pgf d r hr₀ hrs hrm hrpgf
  funext j
  by_contra hne
  have hdist : 0 < dist (p j) (q j) := dist_pos.mpr hne
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc j) (dist (p j) (q j)) hdist
  have hlt := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  have heven : (2 * N) % 2 = 0 := by omega
  simp [r, heven] at hlt


end PathLaws
