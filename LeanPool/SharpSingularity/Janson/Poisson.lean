/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Bound
public import LeanPool.SharpSingularity.Janson.Counting
public import LeanPool.SharpSingularity.Janson.Asymptotics
public import LeanPool.SharpSingularity.Prob.Moments

/-!
# Janson's formula: loops and double edges are asymptotically Poisson

For a stub system `f : α → V` with bounded degrees, `N = |α|` even, `N → ∞` and
`L / N → λ` (where `L` is the number of loop labels, i.e. `∑_v C(deg v, 2)`), the probability
that a uniform pairing of `α` has neither loops nor multiple edges tends to `exp (-(λ + λ²))`.

The proof is by the method of moments. `E[C(Z, k)]` is a sum over `k`-sets `T` of bad labels.
* For vertex-disjoint `T` the required pairs form a matching of `a + 2(k - a)` pairs
  (`a` = number of loops in `T`), contributing `pairRatio N (a + 2(k-a))`; summing over all
  `T` gives `∑_a C(L,a) C(D,k-a) pairRatio N (a + 2(k-a)) → (λ + λ²)^k / k!`.
* Overlapping `T` contribute `O(1/N)`, by the vertex deficit and the overlap bound.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V]

omit [LinearOrder α] in
theorem card_allPairings : (allPairings α).card = pairCount (Fintype.card α) := by
  classical
  rw [← card_fpfInv (Fintype.card α) α rfl]
  unfold allPairings
  rw [← Fintype.card_subtype]

open Classical in
/-- `E[C(Z, k)]` as a normalised sum over `k`-sets of labels. -/
noncomputable def momentSum (f : α → V) (k : ℕ) : ℝ :=
  (∑ T ∈ (badLabels f).powersetCard k,
    (((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card : ℝ)) /
    pairCount (Fintype.card α)

/-- The main term of `E[C(Z, k)]`. -/
noncomputable def mainSum (f : α → V) (k : ℕ) : ℝ :=
  ∑ a ∈ range (k + 1), ((numLoops f).choose a * (numDoubles f).choose (k - a) : ℝ) *
    pairRatio (Fintype.card α) (a + 2 * (k - a))

/-- The constant in the overlap bound. -/
noncomputable def overlapConst (Δ k : ℕ) : ℝ :=
  (2 * k + 1) * 4 ^ k * ((3 * (Δ * (2 * k)) ^ 4 : ℕ) : ℝ) ^ k

open Classical in
omit [LinearOrder α] in
theorem pattern_le_pairRatio (R : Finset (Sym2 α)) (hN : Even (Fintype.card α)) :
    (((allPairings α).filter fun σ => ContainsPairs σ R).card : ℝ) /
      pairCount (Fintype.card α) ≤ pairRatio (Fintype.card α) R.card := by
  have hpos : (0 : ℝ) < pairCount (Fintype.card α) := by exact_mod_cast pairCount_pos hN
  unfold pairRatio
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact_mod_cast card_containsPairs_le R

open Classical in
omit [LinearOrder α] in
theorem pattern_eq_pairRatio {R : Finset (Sym2 α)} (hR : IsMatching R) :
    (((allPairings α).filter fun σ => ContainsPairs σ R).card : ℝ) /
      pairCount (Fintype.card α) = pairRatio (Fintype.card α) R.card := by
  unfold pairRatio
  congr 2
  exact_mod_cast card_containsPairs hR

omit [Fintype V] in
/-- **Moment error.** `|E[C(Z,k)] - main term| ≤ 2 C_k · (2/N)`. -/
theorem abs_momentSum_sub_mainSum_le (f : α → V) (Δ : ℕ)
    (hΔ : ∀ v, (univ.filter fun x => f x = v).card ≤ Δ) (k : ℕ)
    (hN : Even (Fintype.card α)) (hk : 8 * k ≤ Fintype.card α) (hN0 : 0 < Fintype.card α) :
    |momentSum f k - mainSum f k| ≤ 2 * (overlapConst Δ k * (2 / Fintype.card α)) := by
  classical
  set N := Fintype.card α with hNdef
  set x : ℝ := 2 / N with hx
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN2 : 2 ≤ N := by obtain ⟨m, hm⟩ := hN; omega
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hNr]; exact_mod_cast hN2
  have hxN : x * N ≤ 2 := by rw [hx, div_mul_cancel₀ _ hNr.ne']
  -- rewrite both sides as sums over `T`
  set a : Finset (BadLabel α) → ℕ := fun T => (T.filter fun b => b.isLeft).card
  have hmain : mainSum f k = ∑ T ∈ (badLabels f).powersetCard k,
      pairRatio N (a T + 2 * (k - a T)) := by
    rw [mainSum, sum_powersetCard_badLabels f k (fun a => pairRatio N (a + 2 * (k - a)))]
  have hmom : momentSum f k = ∑ T ∈ (badLabels f).powersetCard k,
      (((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card : ℝ) /
        pairCount N := by
    rw [momentSum, sum_div]
  rw [hmain, hmom, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ T ∈ (badLabels f).powersetCard k,
      |(((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card : ℝ) /
          pairCount N - pairRatio N (a T + 2 * (k - a T))| ≤
        2 * x ^ ((vset f (T.biUnion req)).card + 1) := by
    intro T hT
    rw [mem_powersetCard] at hT
    obtain ⟨hTB, hTk⟩ := hT
    have ha' : a T = (T.filter fun b => b.isLeft).card := rfl
    have haT : a T ≤ k := by
      rw [← hTk]; exact card_filter_le _ _
    have hle := card_biUnion_req_add_le T hTB
    rw [hTk] at hle
    by_cases hov : Overlapping f T
    · have hdef := deficit T hTB
      rw [ite_eq_left hov] at hdef
      set m := (T.biUnion req).card
      have h1 : (((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card : ℝ) /
          pairCount N ≤ x ^ ((vset f (T.biUnion req)).card + 1) := by
        refine (pattern_le_pairRatio _ hN).trans ((pairRatio_le hN (by omega)).trans ?_)
        exact pow_le_pow_of_le_one hx0 hx1 (by omega)
      have h2 : pairRatio N (a T + 2 * (k - a T)) ≤
          x ^ ((vset f (T.biUnion req)).card + 1) := by
        refine (pairRatio_le hN (by omega)).trans ?_
        exact pow_le_pow_of_le_one hx0 hx1 (by omega)
      have h3 : 0 ≤ (((allPairings α).filter fun σ => ContainsPairs σ (T.biUnion req)).card :
          ℝ) / pairCount N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h4 := pairRatio_nonneg N (a T + 2 * (k - a T))
      rw [abs_le]
      constructor <;> linarith
    · have heq := card_biUnion_req_add_of_not_overlapping T hTB hov
      rw [hTk] at heq
      rw [pattern_eq_pairRatio (isMatching_biUnion hTB hov),
        show (T.biUnion req).card = a T + 2 * (k - a T) by omega, sub_self, abs_zero]
      positivity
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact sum_pow_vset_le Δ hΔ k hx0 hxN

/-- `(x + y)^k / k! = ∑_a x^a/a! · y^(k-a)/(k-a)!`. -/
theorem add_pow_div_factorial (x y : ℝ) (k : ℕ) :
    (x + y) ^ k / k.factorial =
      ∑ a ∈ range (k + 1), x ^ a / a.factorial * (y ^ (k - a) / (k - a).factorial) := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [Nat.cast_choose ℝ hak]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k - a).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Janson's formula** (method-of-moments form). Let `f_i : α_i → V_i` be stub systems with
degrees bounded by `Δ`, an even number `N_i` of stubs, `N_i → ∞` and `L_i / N_i → λ`. Then the
probability that a uniform pairing has no loops and no multiple edges tends to
`exp (-(λ + λ²))`. -/
theorem tendsto_prob_badCount_eq_zero {ι : Type*} {l : Filter ι} {α V : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, LinearOrder (α i)]
    [∀ i, Finite (V i)] [∀ i, DecidableEq (V i)] [∀ i, LinearOrder (V i)]
    (f : ∀ i, α i → V i) (Δ : ℕ) (hΔ : ∀ i v, (univ.filter fun x => f i x = v).card ≤ Δ)
    (hN : ∀ i, Even (Fintype.card (α i)))
    (hlim : Tendsto (fun i => Fintype.card (α i)) l atTop) (lam : ℝ)
    (hL : Tendsto (fun i => (numLoops (f i) : ℝ) / Fintype.card (α i)) l (𝓝 lam)) :
    Tendsto (fun i => (((allPairings (α i)).filter fun σ => badCount (f i) σ = 0).card : ℝ) /
      (allPairings (α i)).card) l (𝓝 (Real.exp (-(lam + lam ^ 2)))) := by
  classical
  have : ∀ i, Fintype (V i) := fun i => Fintype.ofFinite (V i)
  set N : ι → ℕ := fun i => Fintype.card (α i) with hNdef
  have hR : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hlim
  -- the double-label count
  have hD : Tendsto (fun i => (numDoubles (f i) : ℝ) / (N i : ℝ) ^ 2) l (𝓝 (lam ^ 2)) := by
    have hsv : Tendsto (fun i => (((loopLabels (f i) ×ˢ loopLabels (f i)).filter
        fun t => f i t.1.1 = f i t.2.1).card : ℝ) / (N i : ℝ) ^ 2) l (𝓝 0) := by
      have hup : Tendsto (fun i => ((Δ ^ 2 * Δ : ℕ) : ℝ) / (N i : ℝ)) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop hR
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun i => by positivity) ?_
      filter_upwards [hlim.eventually (eventually_ge_atTop 1)] with i hi
      have hNi : (0 : ℝ) < N i := by exact_mod_cast hi
      have hb : ((loopLabels (f i) ×ˢ loopLabels (f i)).filter
          fun t => f i t.1.1 = f i t.2.1).card ≤ Δ ^ 2 * Δ * N i :=
        (sameVertex_le (f i) Δ (hΔ i)).trans (by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (numLoops_le (f i) Δ (hΔ i)))
      have hb' : (((loopLabels (f i) ×ˢ loopLabels (f i)).filter
          fun t => f i t.1.1 = f i t.2.1).card : ℝ) ≤ ((Δ ^ 2 * Δ : ℕ) : ℝ) * N i := by
        exact_mod_cast hb
      rw [div_le_div_iff₀ (by positivity) hNi]
      nlinarith
    have hsq : Tendsto (fun i => ((numLoops (f i) : ℝ) / N i) ^ 2) l (𝓝 (lam ^ 2)) := hL.pow 2
    have := hsq.sub hsv
    rw [sub_zero] at this
    refine this.congr fun i => ?_
    have e := numDoubles_add_sameVertex (f i)
    have e' : (numDoubles (f i) : ℝ) = (numLoops (f i) : ℝ) ^ 2 -
        (((loopLabels (f i) ×ˢ loopLabels (f i)).filter
          fun t => f i t.1.1 = f i t.2.1).card : ℝ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast e
    rw [e', sub_div, div_pow]
  refine tendsto_prob_eq_zero_of_binomial_moments (fun i => allPairings (α i))
    (fun i => badCount (f i)) (lam + lam ^ 2) fun k => ?_
  -- the main term converges
  have hmain : Tendsto (fun i => mainSum (f i) k) l (𝓝 ((lam + lam ^ 2) ^ k / k.factorial)) := by
    rw [add_pow_div_factorial]
    unfold mainSum
    refine tendsto_finsetSum _ fun a _ => ?_
    exact tendsto_choose_mul_pairRatio N (fun i => numLoops (f i)) (fun i => numDoubles (f i))
      hN hlim lam hL hD a (k - a)
  -- the error tends to zero
  have herr : Tendsto (fun i => 2 * (overlapConst Δ k * (2 / (N i : ℝ)))) l (𝓝 0) := by
    have : Tendsto (fun i => 2 / (N i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hR
    simpa using (this.const_mul (overlapConst Δ k)).const_mul 2
  have hmom : Tendsto (fun i => momentSum (f i) k) l (𝓝 ((lam + lam ^ 2) ^ k / k.factorial)) := by
    have hdiff : Tendsto (fun i => momentSum (f i) k - mainSum (f i) k) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [hlim.eventually (eventually_ge_atTop (8 * k + 1))] with i hi
      have hi' : 8 * k + 1 ≤ Fintype.card (α i) := hi
      rw [Real.norm_eq_abs]
      exact abs_momentSum_sub_mainSum_le (f i) Δ (hΔ i) k (hN i) (by omega) (by omega)
    simpa using hdiff.add hmain
  refine hmom.congr fun i => ?_
  rw [momentSum, card_allPairings]
  congr 1
  have := sum_choose_badCount (f i) k
  exact_mod_cast this.symm

end SharpSingularity
