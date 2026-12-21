/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRankWindowIncidence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryFloorBoxWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryPassageGridReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # DV airy grid incidence -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL
open PathLaws.LastPassage
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeGridMixture
open PathLaws.BrownianBridgeGibbs

/-- The polynomial mesh factor times both local-tail error terms is summable;
each exponential term is eventually bounded above by the fifth inverse power.
Source: DOV Theorem T:airy-lp, Step 3, combined with DV Proposition 7.4. -/
theorem airy_floor_box_majorants_summable (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    Summable (fun n : ℕ =>
      let k : ℝ := (n + 2 : ℕ)
      let l : ℝ := (⌈x * k ^ ((6 : ℝ) / 7)⌉₊ : ℕ)
      l ^ 2 * (Real.exp (-d * (Real.log k) ^ 2) +
        Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5))) := by
  let f : ℕ → ℝ := fun n =>
    let k : ℝ := (n + 2 : ℕ)
    let l : ℝ := (⌈x * k ^ ((6 : ℝ) / 7)⌉₊ : ℕ)
    l ^ 2 * (Real.exp (-d * (Real.log k) ^ 2) +
      Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5))
  change Summable f
  have hexp_eq (k : ℝ) (hk : 0 < k) :
      Real.exp (-5 * Real.log k) = k ^ (-5 : ℝ) := by
    rw [Real.rpow_def_of_pos hk]
    congr 1
    ring
  have h_exp_log : ∀ᶠ k : ℝ in atTop,
      Real.exp (-d * (Real.log k) ^ 2) ≤ k ^ (-5 : ℝ) := by
    filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (5 / d)), eventually_ge_atTop (1 : ℝ)] with k hk hk1
    have hkpos : 0 < k := zero_lt_one.trans_le hk1
    have hlog0 : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hdk : 5 ≤ d * Real.log k := by
      have h := (div_le_iff₀ hd).mp hk
      nlinarith
    have hpoly : 5 * Real.log k ≤ d * (Real.log k) ^ 2 := by
      calc
        5 * Real.log k ≤ (d * Real.log k) * Real.log k :=
          mul_le_mul_of_nonneg_right hdk hlog0
        _ = d * (Real.log k) ^ 2 := by ring
    calc
      Real.exp (-d * (Real.log k) ^ 2) ≤ Real.exp (-5 * Real.log k) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = k ^ (-5 : ℝ) := hexp_eq k hkpos
  have hlog_small : ∀ᶠ k : ℝ in atTop,
      Real.log k ≤ k ^ ((1 : ℝ) / 14) / 25 := by
    have ho := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1 / 14 by norm_num)).bound
      (show (0 : ℝ) < 1 / 25 by norm_num)
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with k hk hk1
    have hkpos : 0 < k := zero_lt_one.trans_le hk1
    have hlog0 : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hr : 0 ≤ k ^ ((1 : ℝ) / 14) := (Real.rpow_pos_of_pos hkpos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hlog0, Real.norm_eq_abs,
      abs_of_nonneg hr] at hk
    linarith
  have h_exp_rpow : ∀ᶠ k : ℝ in atTop,
      Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) ≤ k ^ (-5 : ℝ) := by
    filter_upwards [hlog_small, eventually_ge_atTop (1 : ℝ)] with k hk hk1
    have hkpos : 0 < k := zero_lt_one.trans_le hk1
    calc
      Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) ≤ Real.exp (-5 * Real.log k) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = k ^ (-5 : ℝ) := hexp_eq k hkpos
  have hA : ∀ᶠ k : ℝ in atTop, 1 ≤ x * k ^ ((6 : ℝ) / 7) := by
    filter_upwards [eventually_ge_atTop (x ^ (-(7 / 6 : ℝ)))] with k hk
    have hB : 0 < x ^ (-(7 / 6 : ℝ)) := Real.rpow_pos_of_pos hx _
    have hmono :
        (x ^ (-(7 / 6 : ℝ))) ^ ((6 : ℝ) / 7) ≤ k ^ ((6 : ℝ) / 7) :=
      Real.rpow_le_rpow hB.le hk (by norm_num)
    have hcalc : x * (x ^ (-(7 / 6 : ℝ))) ^ ((6 : ℝ) / 7) = 1 := by
      rw [← Real.rpow_mul hx.le]
      have he : (-(7 / 6 : ℝ)) * ((6 : ℝ) / 7) = -1 := by norm_num
      rw [he, Real.rpow_neg_one]
      exact mul_inv_cancel₀ (ne_of_gt hx)
    calc
      1 = x * (x ^ (-(7 / 6 : ℝ))) ^ ((6 : ℝ) / 7) := hcalc.symm
      _ ≤ x * k ^ ((6 : ℝ) / 7) := mul_le_mul_of_nonneg_left hmono hx.le
  have hpow (k : ℝ) (hk : 0 < k) :
      (k ^ ((6 : ℝ) / 7)) ^ 2 * k ^ (-5 : ℝ) =
        k ^ (-(23 / 7 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
    congr 1
    norm_num
  have hk_top : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hbound : ∀ᶠ n : ℕ in atTop,
      f n ≤ (8 * x ^ 2) * (((n + 2 : ℕ) : ℝ) ^ (-(23 / 7 : ℝ))) := by
    have he : ∀ᶠ k : ℝ in atTop,
        1 ≤ k ∧ 1 ≤ x * k ^ ((6 : ℝ) / 7) ∧
          Real.exp (-d * (Real.log k) ^ 2) ≤ k ^ (-5 : ℝ) ∧
          Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) ≤ k ^ (-5 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hA, h_exp_log, h_exp_rpow]
        with k hk hka he1 he2
      exact ⟨hk, hka, he1, he2⟩
    filter_upwards [hk_top.eventually he] with n hn
    rcases hn with ⟨hk1, hAn, he1, he2⟩
    let k : ℝ := ((n + 2 : ℕ) : ℝ)
    let l : ℝ := (⌈x * k ^ ((6 : ℝ) / 7)⌉₊ : ℕ)
    change 1 ≤ k at hk1
    change 1 ≤ x * k ^ ((6 : ℝ) / 7) at hAn
    change Real.exp (-d * (Real.log k) ^ 2) ≤ k ^ (-5 : ℝ) at he1
    change Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) ≤ k ^ (-5 : ℝ) at he2
    change l ^ 2 * (Real.exp (-d * (Real.log k) ^ 2) +
      Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5)) ≤
        (8 * x ^ 2) * k ^ (-(23 / 7 : ℝ))
    have hkpos : 0 < k := zero_lt_one.trans_le hk1
    have hA0 : 0 ≤ x * k ^ ((6 : ℝ) / 7) := zero_le_one.trans hAn
    have hl0 : 0 ≤ l := by dsimp [l]; positivity
    have hceil : l ≤ x * k ^ ((6 : ℝ) / 7) + 1 :=
      (Nat.ceil_lt_add_one hA0).le
    have hl : l ≤ 2 * (x * k ^ ((6 : ℝ) / 7)) := by linarith
    have hl2 : l ^ 2 ≤ (2 * (x * k ^ ((6 : ℝ) / 7))) ^ 2 := by
      have h2A0 : 0 ≤ 2 * (x * k ^ ((6 : ℝ) / 7)) := by linarith
      have hdiff : 0 ≤ 2 * (x * k ^ ((6 : ℝ) / 7)) - l := sub_nonneg.mpr hl
      have hsum0 : 0 ≤ l + 2 * (x * k ^ ((6 : ℝ) / 7)) := add_nonneg hl0 h2A0
      nlinarith [mul_nonneg hdiff hsum0]
    have hexp_nonneg : 0 ≤ Real.exp (-d * (Real.log k) ^ 2) +
        Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) := by positivity
    have hexp_sum : Real.exp (-d * (Real.log k) ^ 2) +
        Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5) ≤ 2 * k ^ (-5 : ℝ) := by linarith
    have hstep : l ^ 2 * (Real.exp (-d * (Real.log k) ^ 2) +
        Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5)) ≤
          (2 * (x * k ^ ((6 : ℝ) / 7))) ^ 2 * (2 * k ^ (-5 : ℝ)) :=
      mul_le_mul hl2 hexp_sum hexp_nonneg (sq_nonneg _)
    calc
      l ^ 2 * (Real.exp (-d * (Real.log k) ^ 2) +
        Real.exp (-(k ^ ((1 : ℝ) / 14)) / 5)) ≤
          (2 * (x * k ^ ((6 : ℝ) / 7))) ^ 2 * (2 * k ^ (-5 : ℝ)) := hstep
      _ = (8 * x ^ 2) * ((k ^ ((6 : ℝ) / 7)) ^ 2 * k ^ (-5 : ℝ)) := by ring
      _ = (8 * x ^ 2) * k ^ (-(23 / 7 : ℝ)) := by rw [hpow k hkpos]
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(23 / 7 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ (-(23 / 7 : ℝ)))) :=
    (summable_nat_add_iff 2).mpr hbase
  have hmajor : Summable (fun n : ℕ => (8 * x ^ 2) *
      (((n + 2 : ℕ) : ℝ) ^ (-(23 / 7 : ℝ)))) := hshift.mul_left (8 * x ^ 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have htail_major : Summable (fun m : ℕ => (8 * x ^ 2) *
      (((m + N + 2 : ℕ) : ℝ) ^ (-(23 / 7 : ℝ)))) :=
    (summable_nat_add_iff N).mpr hmajor
  have htail : Summable (fun m : ℕ => f (m + N)) := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp [f]; positivity)
      (fun m => hN (m + N) (by omega)) htail_major
  exact (summable_nat_add_iff N).mp htail

private theorem ae_legal_grid_of_rectangle_limit
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))))
    (k ℓ : ℕ) (x : ℝ) :
    ∀ᵐ L ∂(P : Measure LineEnsemble), observations (2 * k) ℓ x L ∈ legalGrids k ℓ := by
  -- Identify each node's centered marginal and transfer its strict order.
  have hnode (r : Fin (ℓ + 1)) :
      ∀ᵐ L ∂(P : Measure LineEnsemble), StrictAnti (fun i : Fin (2 * k) =>
        observations (2 * k) ℓ x L i r) := by
    let s := meshTime x ℓ r
    obtain ⟨Q, hgood, _, hQ⟩ := actual_padded_clock_law_eq_characterized P hrect s
    have hpairs (i j : Fin (2 * k)) :
        ∀ᵐ L ∂(P : Measure LineEnsemble), i < j →
          observations (2 * k) ℓ x L j r < observations (2 * k) ℓ x L i r := by
      by_cases hij : i < j
      · let e : LineEnsemble → ℕ → ℝ := fun L q => L q s + s ^ 2
        have he : Measurable e := Measurable.of_eval fun q =>
          ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply q)).add measurable_const
        have hset : MeasurableSet {z : ℕ → ℝ | z j.val < z i.val} :=
          measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
        have hmass : ∀ᵐ z ∂(Q : Measure (ℕ → ℝ)), z j.val < z i.val :=
          hgood.mono fun _ hz => hz.1 hij
        rw [hQ, ProbabilityMeasure.toMeasure_map] at hmass
        filter_upwards [(ae_map_iff he.aemeasurable hset).1 hmass] with L hL _
        exact (add_lt_add_iff_right (s ^ 2)).1 hL
      · exact Eventually.of_forall fun _ h => (hij h).elim
    simpa only [StrictAnti, ae_all_iff] using (show ∀ i j, _ from hpairs)
  exact ae_all_iff.mpr hnode

/-- DOV Theorem T:airy-lp, Step 3, using `airy_floor_block_eventual_window`
and DV Proposition 7.4 via `airy_rank_window_incident_tail`. The optimized
floor box in each cell has the stated incidence tail under the same legal
observation law used by the bridge mixture. -/
theorem airy_floor_box_incident_tail (x : ℝ) (hx : 0 < x)
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1))))) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N,
      let k := n + 2
      let ℓ := ⌈x * (k : ℝ) ^ ((6 : ℝ) / 7)⌉₊
      let δ := (k : ℝ) ^ (-(8 : ℝ) / 21)
      ∀ b cell : Fin ℓ,
        (legalObservationLaw k ℓ x (P : Measure LineEnsemble)).real
          {z | (Real.log (k : ℝ)) ^ 2 <
            ((Finset.univ.filter (fun q : Fin (2 * k) =>
              b.val * k / ℓ < q.val + 1 ∧ q.val + 1 ≤ (b.val + 1) * k / ℓ ∧
                incident δ z.val (q, cell) = true)).card : ℝ)} ≤
          C * Real.exp (-d * (Real.log (k : ℝ)) ^ 2) +
            C * Real.exp (-(k : ℝ) ^ ((1 : ℝ) / 14) / 5) := by
  classical
  obtain ⟨H, hH, N, hwindow⟩ := airy_floor_block_eventual_window hx
  obtain ⟨C, d, k₀, hC, hd, htail⟩ := airy_rank_window_incident_tail H hH
  refine ⟨C, d, hC, hd, max N k₀, ?_⟩
  intro n hn k ℓ δ b cell
  have hk : 1 < k := by dsimp [k]; omega
  have hℓ : 0 < ℓ := Nat.ceil_pos.mpr (mul_pos hx (Real.rpow_pos_of_pos (by positivity) _))
  let S : Finset (Fin (2 * k)) := Finset.univ.filter fun q =>
    b.val * k / ℓ < q.val + 1 ∧ q.val + 1 ≤ (b.val + 1) * k / ℓ
  let M := (Real.log (k : ℝ)) ^ 2
  have hM : 0 < M := sq_pos_of_pos (Real.log_pos (by exact_mod_cast hk))
  -- Identify the physical floor interval with the accepted reversed box.
  let v : Fin ℓ := ⟨ℓ - 1 - b.val, by omega⟩
  have hv₁ : ℓ - 1 - v.val = b.val := by dsimp [v]; omega
  have hv₂ : ℓ - v.val = b.val + 1 := by dsimp [v]; omega
  have hreversed (q : Fin k) :
      airyFloorBlock (k := n + 1) hℓ q = v ↔
        b.val * k / ℓ < k - q.val ∧ k - q.val ≤ (b.val + 1) * k / ℓ := by
    rw [airy_floor_block_mem_iff, hv₁, hv₂]
  have hrow (q : Fin (2 * k)) (hq : q ∈ S) :
      ∃ p : Fin k, airyFloorBlock (k := n + 1) hℓ p = v ∧ k - p.val = q.val + 1 := by
    have hb : b.val + 1 ≤ ℓ := by omega
    have htop : (b.val + 1) * k / ℓ ≤ k := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right k hb
    have hq' := (Finset.mem_filter.mp hq).2
    have hqk := hq'.2.trans htop
    let p : Fin k := ⟨k - (q.val + 1), by omega⟩
    have hp : k - p.val = q.val + 1 := by dsimp [p]; omega
    exact ⟨p, hreversed p |>.2 (hp ▸ hq'), hp⟩
  -- Express the same excursion on the raw grid and on the legal subtype.
  let E : Set (Fin (2 * k) → Fin (ℓ + 1) → ℝ) := {z |
    M < ((S.filter (fun q => incident δ z (q, cell) = true)).card : ℝ)}
  have hE : MeasurableSet E := by
    let F (a : Fin (2 * k) → Bool) : ℝ := (S.filter (fun q => a q = true)).card
    have hm : Measurable (fun z (q : Fin (2 * k)) => incident δ z (q, cell)) :=
      Measurable.of_eval fun q => (measurable_pi_apply (q, cell)).comp (measurable_incident δ)
    exact measurableSet_lt measurable_const ((measurable_of_countable F).comp hm)
  have hevent :
      {z : legalGrids k ℓ | M < ((Finset.univ.filter (fun q : Fin (2 * k) =>
        b.val * k / ℓ < q.val + 1 ∧ q.val + 1 ≤ (b.val + 1) * k / ℓ ∧
          incident δ z.val (q, cell) = true)).card : ℝ)} = Subtype.val ⁻¹' E := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, S, Finset.filter_filter, and_assoc]
  change (legalObservationLaw k ℓ x (P : Measure LineEnsemble)).real _ ≤ _
  rw [hevent, ← map_measureReal_apply measurable_subtype_coe hE,
    map_legalObservationLaw k ℓ x _ (ae_legal_grid_of_rectangle_limit P hrect k ℓ x),
    map_measureReal_apply (measurable_observations (2 * k) ℓ x) hE]
  -- Empty boxes have zero count. Otherwise use the padded window at n + 1.
  by_cases hS : S.Nonempty
  · obtain ⟨q, hq⟩ := hS
    obtain ⟨p, hp, _⟩ := hrow q hq
    obtain ⟨j, i, hj, hji, hi, hscale, hwidth, hcover⟩ :=
      hwindow (n + 1) (by omega) hℓ v ⟨p, hp⟩
    have hneighbors : ∀ q ∈ S, ∀ w : Fin (2 * k),
        w.val = q.val ∨ w.val + 1 = q.val ∨ q.val + 1 = w.val →
          j ≤ w.val + 1 ∧ w.val + 1 ≤ i := by
      intro q hq w hw
      obtain ⟨p, hp, hr⟩ := hrow q hq
      obtain ⟨hl, hu, hprev, hnext⟩ := hcover p hp
      -- The successor bound covers rank k+1 even when q is the last selected rank.
      rcases hw with hw | hw | hw
      · omega
      · have := hprev (by omega)
        omega
      · omega
    exact htail P hrect k (by dsimp [k]; omega) ℓ hℓ x hx cell S j i
      hj hji hi hscale hwidth hneighbors M hM
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hz : observations (2 * k) ℓ x ⁻¹' E = ∅ := by
      ext L
      simp [E, hempty, hM.not_gt]
    rw [hz, measureReal_empty]
    positivity

/-- DOV Theorem T:airy-lp, Step 3, applying `airy_floor_box_incident_tail`
over all box and cell pairs at the optimized mesh. The incidence maximum
has summable exceedance probabilities under the bridge mixture's legal
observation marginal and its pushforward to the actual raw grid. -/
theorem airy_floor_box_incident_sum (x : ℝ) (hx : 0 < x)
    (P : ProbabilityMeasure LineEnsemble)
    (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
      ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1))))) :
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    let E (n : ℕ) : Set (Fin (2 * k n) → Fin (ℓ n + 1) → ℝ) := {z |
      (Real.log (k n : ℝ)) ^ 2 <
        (((Finset.univ : Finset (Fin (ℓ n) × Fin (ℓ n))).sup (fun p =>
          (Finset.univ.filter (fun q : Fin (2 * k n) =>
            p.1.val * k n / ℓ n < q.val + 1 ∧ q.val + 1 ≤ (p.1.val + 1) * k n / ℓ n ∧
            incident ((k n : ℝ) ^ (-(8 : ℝ) / 21)) z (q, p.2) = true)).card) : ℕ) : ℝ)}
    Summable (fun n => (legalObservationLaw (k n) (ℓ n) x (P : Measure LineEnsemble)).real
      (Subtype.val ⁻¹' E n)) ∧
    Summable (fun n => ((P : Measure LineEnsemble).map (observations (2 * k n) (ℓ n) x)).real
      (E n)) := by
  classical
  intro k ℓ E
  let δ (n : ℕ) := (k n : ℝ) ^ (-(8 : ℝ) / 21)
  let M (n : ℕ) := (Real.log (k n : ℝ)) ^ 2
  let count (n : ℕ) (p : Fin (ℓ n) × Fin (ℓ n)) (z : Fin (2 * k n) → Fin (ℓ n + 1) → ℝ) :=
    (Finset.univ.filter (fun q : Fin (2 * k n) =>
      p.1.val * k n / ℓ n < q.val + 1 ∧ q.val + 1 ≤ (p.1.val + 1) * k n / ℓ n ∧
      incident (δ n) z (q, p.2) = true)).card
  let A (n : ℕ) (p : Fin (ℓ n) × Fin (ℓ n)) := {z | M n < (count n p z : ℝ)}
  -- Exceeding the threshold at the maximum is equivalent to exceeding it in a box and cell.
  have hUnion (n : ℕ) : E n = ⋃ p, A n p := by
    ext z
    change (M n < ((Finset.univ.sup (fun p => count n p z) : ℕ) : ℝ)) ↔ z ∈ ⋃ p, A n p
    rw [← Nat.floor_lt (sq_nonneg _), Finset.lt_sup_iff, Set.mem_iUnion]
    simp only [Finset.mem_univ, true_and, A, M, Set.mem_ofPred_eq, Nat.floor_lt (sq_nonneg _)]
  have hE (n : ℕ) : MeasurableSet (E n) := by
    rw [hUnion]
    refine MeasurableSet.iUnion fun p => ?_
    let F (v : Fin (2 * k n) → Bool) : ℝ :=
      (Finset.univ.filter (fun q : Fin (2 * k n) =>
        p.1.val * k n / ℓ n < q.val + 1 ∧ q.val + 1 ≤ (p.1.val + 1) * k n / ℓ n ∧
        v q = true)).card
    have hm : Measurable (fun z (q : Fin (2 * k n)) => incident (δ n) z (q, p.2)) :=
      Measurable.of_eval fun q =>
        (measurable_pi_apply (q, p.2)).comp (measurable_incident (δ n))
    exact measurableSet_lt measurable_const ((measurable_of_countable F).comp hm)
  let μ (n : ℕ) := legalObservationLaw (k n) (ℓ n) x (P : Measure LineEnsemble)
  have hmap (n : ℕ) := map_legalObservationLaw (k n) (ℓ n) x (P : Measure LineEnsemble)
    (ae_legal_grid_of_rectangle_limit P hrect (k n) (ℓ n) x)
  have hmass (n : ℕ) : (μ n).real (Subtype.val ⁻¹' E n) =
      ((P : Measure LineEnsemble).map (observations (2 * k n) (ℓ n) x)).real (E n) := by
    rw [← hmap n, map_measureReal_apply measurable_subtype_coe (hE n)]
  obtain ⟨C, d, _, hd, N, htail⟩ := airy_floor_box_incident_tail x hx P hrect
  let B (n : ℕ) := C * Real.exp (-d * M n) +
    C * Real.exp (-(k n : ℝ) ^ ((1 : ℝ) / 14) / 5)
  have hbound (n : ℕ) (hn : N ≤ n) :
      (μ n).real (Subtype.val ⁻¹' E n) ≤ (ℓ n : ℝ) ^ 2 * B n := by
    let : IsProbabilityMeasure (μ n) :=
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
        (by change IsProbabilityMeasure ((legalObservationLaw _ _ _ _).map Subtype.val)
            rw [hmap n]
            exact (Measure.isProbabilityMeasure_map_iff
              (measurable_observations (2 * k n) (ℓ n) x).aemeasurable).2 inferInstance)
    rw [hUnion, Set.preimage_iUnion]
    -- Sum the uniform tail over exactly ℓ² box and cell pairs.
    calc
      _ ≤ ∑ p, (μ n).real (Subtype.val ⁻¹' A n p) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin (ℓ n) × Fin (ℓ n), B n :=
        Finset.sum_le_sum fun p _ => htail n hn p.1 p.2
      _ = (ℓ n : ℝ) ^ 2 * B n := by simp [pow_two, Nat.cast_mul]
  -- The common prefactor preserves summability. The shifted comparison discards a finite prefix.
  have hmajor : Summable (fun n => (ℓ n : ℝ) ^ 2 * B n) := by
    convert (airy_floor_box_majorants_summable x d hx hd).mul_left C using 1
    funext n
    dsimp [B, ℓ, k, M]
    ring
  have hlegal : Summable (fun n => (μ n).real (Subtype.val ⁻¹' E n)) :=
    (summable_nat_add_iff N).mp
      (Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
        (fun n => hbound (n + N) (Nat.le_add_left _ _))
        ((summable_nat_add_iff N).mpr hmajor))
  exact ⟨hlegal, by simpa only [hmass] using hlegal⟩

end PathLaws.DL

end
