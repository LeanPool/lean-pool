/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.FirstMoment
public import LeanPool.SharpSingularity.Twin.Count
public import LeanPool.SharpSingularity.Twin.SecondMoment

/-!
# Lemma 1.2: the twin count

For `d ≥ 3`, `n^(d-2) · P(G_{n,d} has a twin pair) → c_d = (d!/2) ((d-1)/d)^d`.

Proof. Let `X(τ)` be the number of twin patterns contained in a pairing `τ`. On simple
pairings, "has twins" is `X ≥ 1`, and `X - C(X, 2) ≤ 1[X ≥ 1] ≤ X`. The first moment
`E[X; simple] = pairRatio (nd) (2d) · ∑_D q(D)` is asymptotic to `c_d e^{-(d²-1)/4} n^{2-d}`
(pattern count and uniform residual Janson), while `E[C(X,2)] = O(n^{4-2d})`. Dividing by
`P(simple) → e^{-(d²-1)/4}` gives the claim.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

variable {n d : ℕ}

open Classical in
/-- The number of twin patterns contained in a pairing. -/
noncomputable def twinCount (τ : Equiv.Perm (Stub n d)) : ℕ :=
  ((twinData n d).filter fun D => ContainsPairs τ (twinReq D)).card

theorem containsPairs_biUnion' {β ι : Type*} {τ : Equiv.Perm β} [DecidableEq (Sym2 β)]
    {T : Finset ι} {g : ι → Finset (Sym2 β)} :
    ContainsPairs τ (T.biUnion g) ↔ ∀ D ∈ T, ContainsPairs τ (g D) := by
  simp only [ContainsPairs, mem_biUnion]
  constructor
  · intro h b hb e he; exact h e ⟨b, hb, he⟩
  · rintro h e ⟨b, hb, he⟩; exact h b hb e he

open Classical in
/-- `∑_τ C(X τ, 2) = ∑_{T ⊆ patterns, |T| = 2} #{τ ⊇ ⋃ T}`. -/
theorem sum_choose_two_twinCount :
    ∑ τ ∈ allPairings (Stub n d), (twinCount τ).choose 2 =
      ∑ T ∈ (twinData n d).powersetCard 2,
        ((allPairings (Stub n d)).filter fun τ => ContainsPairs τ (T.biUnion twinReq)).card := by
  unfold twinCount
  rw [sum_choose_card_filter]
  refine sum_congr rfl fun T _ => ?_
  congr 1
  exact filter_congr fun τ _ => containsPairs_biUnion'.symm

open Classical in
theorem sum_twinCount_simple :
    ∑ τ ∈ (allPairings (Stub n d)).filter (fun τ => badCount stubVertex τ = 0), twinCount τ =
      ∑ D ∈ twinData n d, ((allPairings (Stub n d)).filter fun τ =>
        ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card := by
  unfold twinCount
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  by_cases h1 : badCount stubVertex τ = 0 <;> by_cases h2 : ContainsPairs τ (twinReq D) <;>
    simp [h1, h2]

theorem le_ind_add_choose_two (X : ℕ) : X ≤ (if 0 < X then 1 else 0) + X.choose 2 := by
  rcases X with _ | k
  · simp
  · rw [ite_eq_left (Nat.succ_pos k), Nat.choose_succ_succ, Nat.choose_one_right]
    omega

open Classical in
/-- **Bonferroni sandwich.** -/
theorem twin_sandwich :
    ((allPairings (Stub n d)).filter fun τ => badCount stubVertex τ = 0 ∧ 0 < twinCount τ).card ≤
      ∑ D ∈ twinData n d, ((allPairings (Stub n d)).filter fun τ =>
        ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card ∧
    ∑ D ∈ twinData n d, ((allPairings (Stub n d)).filter fun τ =>
        ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card ≤
      ((allPairings (Stub n d)).filter fun τ => badCount stubVertex τ = 0 ∧ 0 < twinCount τ).card +
      ∑ T ∈ (twinData n d).powersetCard 2,
        ((allPairings (Stub n d)).filter fun τ => ContainsPairs τ (T.biUnion twinReq)).card := by
  set S := allPairings (Stub n d)
  set S' := S.filter fun τ => badCount stubVertex τ = 0
  have hP : (S.filter fun τ => badCount stubVertex τ = 0 ∧ 0 < twinCount τ).card =
      ∑ τ ∈ S', if 0 < twinCount τ then 1 else 0 := by
    rw [← card_filter, filter_filter]
  rw [← sum_twinCount_simple, ← sum_choose_two_twinCount, hP]
  constructor
  · refine sum_le_sum fun τ _ => ?_
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  · calc ∑ τ ∈ S', twinCount τ ≤ ∑ τ ∈ S', ((if 0 < twinCount τ then 1 else 0) +
          (twinCount τ).choose 2) := sum_le_sum fun τ _ => le_ind_add_choose_two _
      _ = ∑ τ ∈ S', (if 0 < twinCount τ then 1 else 0) + ∑ τ ∈ S', (twinCount τ).choose 2 :=
          sum_add_distrib
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _

/-! ### Transfer to the pairing model on `Fin n × Fin d` -/

open Classical in
theorem pairProb_eq_lex (P : Equiv.Perm (Fin n × Fin d) → Prop)
    (Q : Equiv.Perm (Stub n d) → Prop) (hPQ : ∀ σ, IsPairing σ → (P σ ↔ Q (lexPerm σ))) :
    pairProb n d P = (((allPairings (Stub n d)).filter Q).card : ℝ) /
      (allPairings (Stub n d)).card := by
  unfold pairProb
  rw [card_allPairings, card_pairings, card_stub]
  congr 2
  refine card_nbij' lexPerm (fun τ => (toLex : Fin n × Fin d ≃ Stub n d).permCongr.symm τ)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq] at hσ ⊢
    have hP := isPairing_of_mem hσ.1
    refine ⟨?_, (hPQ σ hP).mp hσ.2⟩
    unfold allPairings
    exact mem_filter.mpr ⟨mem_univ _, isFPFInv_lexPerm_iff.mpr hP⟩
  · intro τ hτ
    simp only [coe_filter, Set.mem_ofPred_eq] at hτ ⊢
    have hl : lexPerm ((toLex : Fin n × Fin d ≃ Stub n d).permCongr.symm τ) = τ :=
      Equiv.apply_symm_apply _ τ
    have hF : IsFPFInv τ := by
      unfold allPairings at hτ
      exact (mem_filter.mp hτ.1).2
    rw [← hl] at hF hτ
    have hP := isFPFInv_lexPerm_iff.mp hF
    exact ⟨mem_pairings hP, (hPQ _ hP).mpr hτ.2⟩
  · intro σ _
    exact Equiv.symm_apply_apply _ σ
  · intro τ _
    exact Equiv.apply_symm_apply _ τ

theorem simple_twins_iff {σ : Equiv.Perm (Fin n × Fin d)} (hp : IsPairing σ) :
    (IsSimplePairing σ ∧ HasTwins (pairGraph σ)) ↔
      (badCount stubVertex (lexPerm σ) = 0 ∧ 0 < twinCount (lexPerm σ)) := by
  classical
  rw [badCount_lexPerm_eq_zero_iff hp]
  constructor
  · rintro ⟨hs, u, v, huv, hN⟩
    refine ⟨hs, ?_⟩
    unfold twinCount
    rw [card_pos]
    rcases lt_or_gt_of_ne huv with h | h
    · obtain ⟨D, hD, -, -, hc⟩ := exists_twinData_of_twins hp hs h hN
      exact ⟨D, mem_filter.mpr ⟨hD, hc⟩⟩
    · obtain ⟨D, hD, -, -, hc⟩ := exists_twinData_of_twins hp hs h hN.symm
      exact ⟨D, mem_filter.mpr ⟨hD, hc⟩⟩
  · rintro ⟨hs, hX⟩
    refine ⟨hs, ?_⟩
    unfold twinCount at hX
    obtain ⟨D, hD⟩ := card_pos.mp hX
    rw [mem_filter] at hD
    exact hasTwins_of_contains (mem_twinData.mp hD.1) hp hD.2

theorem twinConst_nonneg (d : ℕ) : 0 ≤ twinConst d := by
  unfold twinConst
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity

/-- Transfer of a limit along `n → ∞` with `nd` even to the subtype index. -/
theorem tendsto_evenAtTop_iff {f : ℕ → ℝ} {L : ℝ} :
    Tendsto f (evenAtTop d) (𝓝 L) ↔
      Tendsto (fun i : {n // Even (n * d)} => f i.val) (comap Subtype.val atTop) (𝓝 L) := by
  unfold evenAtTop
  rw [show {n : ℕ | Even (n * d)} = Set.range (Subtype.val : {n // Even (n * d)} → ℕ) from
    Subtype.range_coe_subtype.symm, ← Filter.map_comap, tendsto_map'_iff]
  rfl

open Classical in
/-- `E[X; simple]`. -/
noncomputable def twinA (n d : ℕ) : ℝ :=
  (∑ D ∈ twinData n d, (((allPairings (Stub n d)).filter fun τ =>
    ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card : ℝ)) / pairCount (n * d)

open Classical in
/-- `E[C(X, 2)]`. -/
noncomputable def twinS (n d : ℕ) : ℝ :=
  (∑ T ∈ (twinData n d).powersetCard 2, (((allPairings (Stub n d)).filter fun τ =>
    ContainsPairs τ (T.biUnion twinReq)).card : ℝ)) / pairCount (n * d)

open Classical in
/-- `P(simple, X ≥ 1)`. -/
noncomputable def twinP (n d : ℕ) : ℝ :=
  (((allPairings (Stub n d)).filter fun τ =>
    badCount stubVertex τ = 0 ∧ 0 < twinCount τ).card : ℝ) / pairCount (n * d)

theorem twinS_nonneg (n d : ℕ) : 0 ≤ twinS n d :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem twinA_sub_twinS_le (n d : ℕ) (hn : Even (n * d)) : twinA n d - twinS n d ≤ twinP n d := by
  classical
  obtain ⟨-, h2⟩ := twin_sandwich (n := n) (d := d)
  have hpc : (0 : ℝ) < pairCount (n * d) := by exact_mod_cast pairCount_pos hn
  unfold twinA twinS twinP
  rw [← sub_div, div_le_div_iff_of_pos_right hpc, sub_le_iff_le_add]
  exact_mod_cast h2

theorem twinP_le_twinA (n d : ℕ) : twinP n d ≤ twinA n d := by
  classical
  obtain ⟨h1, -⟩ := twin_sandwich (n := n) (d := d)
  unfold twinA twinP
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)

theorem twinA_eq (n d : ℕ) (hn : Even (n * d)) :
    twinA n d = pairRatio (n * d) (2 * d) * ∑ D ∈ twinData n d, resSimpleProb D := by
  unfold twinA
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun D hD => prob_contains_simple_eq (mem_twinData.mp hD) hn

/-- **First moment.** `n^(d-2) · E[X; simple] → c_d e^{-(d²-1)/4}`. -/
theorem tendsto_twinA (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ) ^ (d - 2) * twinA i.val d)
      (comap Subtype.val atTop) (𝓝 (twinConst d * Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  set l := comap (Subtype.val : {n // Even (n * d)} → ℕ) atTop
  set E : ℝ := Real.exp (-(((d : ℝ) ^ 2 - 1) / 4))
  have hM := tendsto_twinData_mass d hd
  have hunif : ∀ ε > 0, ∀ᶠ i : {n // Even (n * d)} in l,
      ∀ D ∈ twinData i.val d, |resSimpleProb D - E| < ε := by
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (tendsto_resSimpleProb d (by omega)) ε hε
    rw [patFilter, eventually_comap, eventually_atTop] at h1
    obtain ⟨N0, hN0⟩ := h1
    rw [eventually_comap, eventually_atTop]
    refine ⟨N0, fun b hb i hi D hD => ?_⟩
    have := hN0 b hb ⟨i, ⟨D, mem_twinData.mp hD⟩⟩ hi
    rwa [Real.dist_eq] at this
  have hdiff : Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ) ^ (d - 2) * twinA i.val d -
      ((i.val : ℝ) ^ (d - 2) * pairRatio (i.val * d) (2 * d)) * (twinData i.val d).card * E) l
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set c := twinConst d
    have hc0 := twinConst_nonneg d
    have hε' : 0 < ε / (c + 2) := by positivity
    filter_upwards [hunif _ hε', (hM.eventually (gt_mem_nhds (by linarith : c < c + 1)))]
      with i hi hMi
    rw [Real.dist_eq, sub_zero, twinA_eq i.val d i.property]
    have hpr := pairRatio_nonneg (i.val * d) (2 * d)
    have hnp : (0 : ℝ) ≤ (i.val : ℝ) ^ (d - 2) := by positivity
    set K := (i.val : ℝ) ^ (d - 2) * pairRatio (i.val * d) (2 * d)
    have hK : 0 ≤ K := mul_nonneg hnp hpr
    have key : (i.val : ℝ) ^ (d - 2) * (pairRatio (i.val * d) (2 * d) *
        ∑ D ∈ twinData i.val d, resSimpleProb D) - K * (twinData i.val d).card * E =
        K * ∑ D ∈ twinData i.val d, (resSimpleProb D - E) := by
      simp only [K, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    rw [key, abs_mul, abs_of_nonneg hK]
    calc K * |∑ D ∈ twinData i.val d, (resSimpleProb D - E)|
        ≤ K * ∑ _D ∈ twinData i.val d, ε / (c + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hK
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => (hi D hD).le)
      _ = K * (twinData i.val d).card * (ε / (c + 2)) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (c + 1) * (ε / (c + 2)) := mul_le_mul_of_nonneg_right hMi.le hε'.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have := hdiff.add (hM.mul_const E)
  rw [zero_add] at this
  exact this.congr fun i => by ring

/-- **Second moment.** `n^(d-2) · E[C(X,2)] → 0` for `d ≥ 3`. -/
theorem tendsto_twinS (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ) ^ (d - 2) * twinS i.val d)
      (comap Subtype.val atTop) (𝓝 0) := by
  set l := comap (Subtype.val : {n // Even (n * d)} → ℕ) atTop
  have hn : Tendsto (fun i : {n // Even (n * d)} => i.val) l atTop := tendsto_comap
  have hnr : Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨C, hC⟩ := twin_second_moment_le d hd
  have h0 : Tendsto (fun i : {n // Even (n * d)} => 1 / (i.val : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnr
  have hup : Tendsto (fun i : {n // Even (n * d)} => C * (1 / (i.val : ℝ)) ^ (d - 2)) l (𝓝 0) := by
    have := (h0.pow (d - 2)).const_mul C
    rwa [zero_pow (by omega : d - 2 ≠ 0), mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with i
    exact mul_nonneg (by positivity) (twinS_nonneg _ _)
  · filter_upwards [hn.eventually (eventually_ge_atTop (8 * d + 16))] with i hi
    have h : twinS i.val d ≤ C * (1 / (i.val : ℝ)) ^ (2 * d - 4) := hC i.val i.property hi
    have hpos : (0 : ℝ) < i.val := by exact_mod_cast (by omega : 0 < i.val)
    calc (i.val : ℝ) ^ (d - 2) * twinS i.val d
        ≤ (i.val : ℝ) ^ (d - 2) * (C * (1 / (i.val : ℝ)) ^ (2 * d - 4)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (1 / (i.val : ℝ)) ^ (d - 2) := by
          rw [show 2 * d - 4 = (d - 2) + (d - 2) by omega, pow_add, one_div_pow]
          field_simp

/-- **Lemma 1.2 (the twin count).** For `d ≥ 3`, `n^(d-2) · P(twins) → c_d`. -/
theorem twinAsymptotic (d : ℕ) (hd : 3 ≤ d) : TwinAsymptotic d := by
  classical
  unfold TwinAsymptotic
  rw [tendsto_evenAtTop_iff]
  set l := comap (Subtype.val : {n // Even (n * d)} → ℕ) atTop
  set E : ℝ := Real.exp (-(((d : ℝ) ^ 2 - 1) / 4))
  have hE0 : 0 < E := Real.exp_pos _
  have hA := tendsto_twinA d (by omega)
  have hS := tendsto_twinS d hd
  have hP : Tendsto (fun i : {n // Even (n * d)} => (i.val : ℝ) ^ (d - 2) * twinP i.val d) l
      (𝓝 (twinConst d * E)) := by
    have hlow := hA.sub hS
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hA ?_ ?_
    · filter_upwards with i
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (twinA_sub_twinS_le i.val d i.property) (by positivity)
    · filter_upwards with i
      exact mul_le_mul_of_nonneg_left (twinP_le_twinA i.val d) (by positivity)
  have hsimp : Tendsto (fun i : {n // Even (n * d)} => pairProb i.val d IsSimplePairing) l
      (𝓝 E) := tendsto_evenAtTop_iff.mp (tendsto_pairProb_simple d (by omega))
  have hnum : ∀ i : {n // Even (n * d)},
      pairProb i.val d (fun σ => IsSimplePairing σ ∧ HasTwins (pairGraph σ)) = twinP i.val d := by
    intro i
    rw [pairProb_eq_lex _ (fun τ => badCount stubVertex τ = 0 ∧ 0 < twinCount τ)
      (fun σ hp => simple_twins_iff hp), card_allPairings, card_stub]
    unfold twinP
    congr!
  have := hP.div hsimp hE0.ne'
  rw [mul_div_assoc, div_self hE0.ne', mul_one] at this
  refine this.congr fun i => ?_
  simp only [Pi.div_apply]
  rw [regProb_eq_pairProb_div, hnum, mul_div_assoc]

end SharpSingularity
