/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Surplus
public import LeanPool.RareDistances.Deep
public import LeanPool.RareDistances.FewLayers
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Section 6: proof of the main theorem from Lemmas 4.1, 4.2, 4.4 and 5.1.

A band of layers with few points is found by the pigeonhole principle: define
`I_0 = 2`, `I_{t+1} = J(I_t)`, where `J(I) > I` is so large that the final inequality
fails; the bands `B_{I_{t+1}} \ B_{I_t}`, `t < M`, are disjoint, so one of them has at
most `n / M` points, and the argument runs with `I = I_t`, `J = I_{t+1}`.
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- For every `I` there is `J > I` with `2 C I² J^(2/3) + 1 < (J - K) α`. -/
theorem exists_large_J (K : ℕ) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hα1 : α ≤ 1) (I : ℕ) :
    ∃ J : ℕ, I < J ∧
      2 * C * (I : ℝ) ^ 2 * (J : ℝ) ^ ((2 : ℝ) / 3) + 1 < ((J : ℝ) - K) * α := by
  set Q : ℝ := 2 * C * (I : ℝ) ^ 2 + K + 2 with hQ
  set N : ℕ := max (I + 1) ⌈Q / α⌉₊ with hN
  have hN1 : I + 1 ≤ N := le_max_left _ _
  have hN2 : Q / α ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨N ^ 3, lt_of_lt_of_le hN1 (Nat.le_self_pow (by norm_num) N), ?_⟩
  have hpow : ((N ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have : ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  rw [hpow]
  have h3 : Q ≤ N * α := by rwa [div_le_iff₀ hα] at hN2
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h4 : (N : ℝ) ^ 2 * Q ≤ (N : ℝ) ^ 2 * (N * α) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h5 : (K : ℝ) * α ≤ K := by nlinarith
  have h6 : (K : ℝ) + 2 ≤ ((K : ℝ) + 2) * (N : ℝ) ^ 2 := by nlinarith
  have h7 : (N : ℝ) ^ 2 * Q = 2 * C * (I : ℝ) ^ 2 * (N : ℝ) ^ 2 + ((K : ℝ) + 2) * (N : ℝ) ^ 2 := by
    rw [hQ]; ring
  have h8 : (((N ^ 3 : ℕ) : ℝ) - K) * α = (N : ℝ) ^ 2 * (N * α) - K * α := by
    push_cast; ring
  rw [h8]
  linarith

open scoped Classical in
/-- Among `M` consecutive bands of layers, one has at most `n / M` points. -/
theorem exists_small_band (A : Finset ℂ) {Is : ℕ → ℕ} (hmono : StrictMono Is) {M : ℕ}
    (hM : 0 < M) : ∃ t < M, M * #(rest A (Is t) \ rest A (Is (t + 1))) ≤ #A := by
  by_contra hcon
  have hcon' : ∀ t < M, #A < M * #(rest A (Is t) \ rest A (Is (t + 1))) :=
    fun t ht => not_le.1 fun hle => hcon ⟨t, ht, hle⟩
  have hdisj : (↑(range M) : Set ℕ).PairwiseDisjoint
      fun t => rest A (Is t) \ rest A (Is (t + 1)) := by
    have key : ∀ s t : ℕ, s < t →
        Disjoint (rest A (Is s) \ rest A (Is (s + 1))) (rest A (Is t) \ rest A (Is (t + 1))) := by
      intro s t hlt
      rw [disjoint_left]
      intro x hxs hxt
      exact (mem_sdiff.1 hxs).2
        (rest_anti A (hmono.monotone (Nat.succ_le_of_lt hlt)) (mem_sdiff.1 hxt).1)
    intro s _ t _ hst
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact key s t hlt
    · exact (key t s hlt).symm
  have hsum : ∑ t ∈ range M, #(rest A (Is t) \ rest A (Is (t + 1))) ≤ #A := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.2 fun t _ => sdiff_subset.trans (rest_subset A _))
  have hlt : ∑ _t ∈ range M, #A < ∑ t ∈ range M, M * #(rest A (Is t) \ rest A (Is (t + 1))) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hM.ne') fun t ht => hcon' t (mem_range.1 ht)
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at hlt
  exact absurd (Nat.mul_le_mul_left M hsum) (not_le.2 hlt)

open scoped Classical in
/-- For a top-`J` length, the 2-core lies in `B_J`. -/
theorem core_subset_outer {A : Finset ℂ} {J : ℕ} {d : ℝ} (hd : d ∈ topSet A J) :
    core A d ⊆ outer A J := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := exists_neighbor_of_mem_core hv
  refine mem_outer_of_rank_lt (core_subset A d hv) hw ?_
  rw [hvw]
  exact (mem_topSet.1 hd).2

open scoped Classical in
/-- The edges of the 2-core of a top-`J` length that do not lie within `B_I` have an end in
`B_J \ B_I`; they are counted by degrees, which are at most `36` except at the vertices of
Lemma 4.4, where they are less than `8 J`. -/
theorem card_corePairs_le {A : Finset ℂ} {I J : ℕ} (hI : 2 ≤ I) {d : ℝ}
    (hd : d ∈ topSet A J) :
    #(pairsAt (core A d) d) ≤ #((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) +
      2 * (36 * #(rest A I \ rest A J) +
        8 * J * #((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v)) := by
  set H := core A d with hH
  set X := pairsAt H d with hX
  set O := outer A I with hO
  set U := H.filter fun v => v ∉ O with hU
  set Dp := H.filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v with hDp
  -- pairs whose first point is outside `O`
  have hfirst : #(X.filter fun e => e.1 ∉ O) ≤ ∑ v ∈ U, coreDeg A d v := by
    have hmaps : ((X.filter fun e => e.1 ∉ O : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)).MapsTo
        Prod.fst U := by
      intro e he
      have he' := mem_filter.1 (mem_coe.1 he)
      exact mem_coe.2 (mem_filter.2 ⟨(mem_pairsAt.1 he'.1).1, he'.2⟩)
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_le_sum fun v _ => ?_
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro e he
      have he' := mem_filter.1 (mem_coe.1 he)
      have he'' := mem_pairsAt.1 (mem_filter.1 he'.1).1
      refine mem_coe.2 (mem_filter.2 ⟨he''.2.1, ?_⟩)
      rw [← he'.2]
      exact he''.2.2.2
    · intro e he e' he' hsnd
      have h1 := (mem_filter.1 (mem_coe.1 he)).2
      have h2 := (mem_filter.1 (mem_coe.1 he')).2
      exact Prod.ext (h1.trans h2.symm) hsnd
  -- such first points lie in the band `B_J \ B_I`
  have hUsub : U ⊆ rest A I \ rest A J := by
    intro v hv
    have hv' := mem_filter.1 hv
    have hvA : v ∈ A := core_subset A d hv'.1
    have hvJ : v ∈ outer A J := core_subset_outer hd hv'.1
    refine mem_sdiff.2 ⟨?_, (mem_outer.1 hvJ).2⟩
    by_contra hnot
    exact hv'.2 (mem_outer.2 ⟨hvA, hnot⟩)
  -- the degree sum
  have hdeg : ∑ v ∈ U, coreDeg A d v ≤ 36 * #U + 8 * J * #Dp := by
    rw [← sum_filter_add_sum_filter_not U (fun v => coreDeg A d v ≤ 36)]
    have h1 : ∑ v ∈ U.filter (fun v => coreDeg A d v ≤ 36), coreDeg A d v ≤ 36 * #U := by
      calc ∑ v ∈ U.filter (fun v => coreDeg A d v ≤ 36), coreDeg A d v
          ≤ #(U.filter fun v => coreDeg A d v ≤ 36) • 36 :=
            sum_le_card_nsmul _ _ _ fun v hv => (mem_filter.1 hv).2
        _ ≤ 36 * #U := by
            rw [smul_eq_mul, mul_comm]
            exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    have h2 : ∑ v ∈ U.filter (fun v => ¬ coreDeg A d v ≤ 36), coreDeg A d v ≤
        8 * J * #Dp := by
      calc ∑ v ∈ U.filter (fun v => ¬ coreDeg A d v ≤ 36), coreDeg A d v
          ≤ #(U.filter fun v => ¬ coreDeg A d v ≤ 36) • (8 * J) :=
            sum_le_card_nsmul _ _ _ fun v hv =>
              (coreDeg_lt A hd (mem_filter.1 (mem_filter.1 hv).1).1).le
        _ ≤ 8 * J * #Dp := by
            rw [smul_eq_mul, mul_comm]
            refine Nat.mul_le_mul_left _ (card_le_card fun v hv => ?_)
            have hv1 := mem_filter.1 hv
            have hv2 := mem_filter.1 hv1.1
            exact mem_filter.2 ⟨hv2.1, fun h2 => hv2.2 (outer_mono A hI h2), not_le.1 hv1.2⟩
    omega
  -- every pair lies within `O`, or has its first or its second point outside `O`
  have hsplit : #X ≤ #(X.filter fun e => e.1 ∈ O ∧ e.2 ∈ O) + #(X.filter fun e => e.1 ∉ O) +
      #(X.filter fun e => e.2 ∉ O) := by
    have hsub : X ⊆ (X.filter fun e => e.1 ∈ O ∧ e.2 ∈ O) ∪ (X.filter fun e => e.1 ∉ O) ∪
        (X.filter fun e => e.2 ∉ O) := by
      intro e he
      by_cases h1 : e.1 ∈ O
      · by_cases h2 : e.2 ∈ O
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨he, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, h1⟩))
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hswap : #(X.filter fun e => e.2 ∉ O) ≤ #(X.filter fun e => e.1 ∉ O) := by
    refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
    intro e he
    have he' := mem_filter.1 (mem_coe.1 he)
    have he'' := mem_pairsAt.1 he'.1
    refine mem_coe.2 (mem_filter.2 ⟨mem_pairsAt.2 ⟨he''.2.1, he''.1, he''.2.2.1.symm, ?_⟩, he'.2⟩)
    rw [Prod.fst_swap, Prod.snd_swap, dist_comm]
    exact he''.2.2.2
  have hin : #(X.filter fun e => e.1 ∈ O ∧ e.2 ∈ O) ≤
      #(O.offDiag.filter fun e => dist e.1 e.2 = d) := by
    refine card_le_card fun e he => ?_
    have he' := mem_filter.1 he
    have he'' := mem_pairsAt.1 he'.1
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨he'.2.1, he'.2.2, he''.2.2.1⟩, he''.2.2.2⟩
  have hUcard := card_le_card hUsub
  set P := 8 * J * #Dp with hP
  omega

open scoped Classical in
/-- **Theorem 1**, in the model `ℂ` of the plane. -/
theorem rareDistancesDiverge_complex : RareDistancesDiverge ℂ := by
  intro K
  have hαpos : 0 < surplusConst K := surplusConst_pos K
  have hα1 : surplusConst K ≤ 1 := surplusConst_le_one K
  obtain ⟨C₀, hC₀, hfew⟩ := few_layers
  -- the choice of `J` for a given `I`, and the sequence `I_0 = 2`, `I_{t+1} = J(I_t)`
  choose nextJ hnext_lt hnext using exists_large_J K hC₀ hαpos hα1
  set Is : ℕ → ℕ := fun t => nextJ^[t] 2 with hIsdef
  have hIs_succ : ∀ t, Is (t + 1) = nextJ (Is t) :=
    fun t => Function.iterate_succ_apply' nextJ t 2
  have hIs_mono : StrictMono Is :=
    strictMono_nat_of_lt_succ fun t => by rw [hIs_succ]; exact hnext_lt _
  have hIs2 : ∀ t, 2 ≤ Is t := fun t => hIs_mono.monotone (Nat.zero_le t)
  -- the error allowed in Lemmas 4.2 and 4.4
  set ε : ℕ → ℝ := fun t => surplusConst K / (4 * (1 + 8 * (Is (t + 1) : ℝ))) with hεdef
  have hε : ∀ t, 0 < ε t := fun t => by
    simp only [hεdef]
    positivity
  choose N1 hN1 using fun t => surplus_core K (Is (t + 1)) (hε t)
  choose N2 hN2 using fun t => deep_vertices K (Is (t + 1)) (hε t)
  choose N3 hN3 using fun t => hfew K (Is t) (Is (t + 1)) (1 / 2) (by norm_num)
  set M : ℕ := ⌈200 / surplusConst K⌉₊ + 1 with hM
  set thr : ℕ → ℕ := fun t => max (max (N1 t) (N2 t)) (max (N3 t) (2 * Is (t + 1) ^ 2 + 3))
    with hthr
  refine ⟨max 1 ((range M).sup thr), fun A hA => ?_⟩
  by_contra hK
  rw [not_lt] at hK
  have hn0 : 0 < #A := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hA)
  -- a thin band
  obtain ⟨t, ht, hband⟩ := exists_small_band A hIs_mono (show 0 < M by omega)
  have hbig : thr t ≤ #A :=
    (le_sup (f := thr) (mem_range.2 ht)).trans ((le_max_right _ _).trans hA)
  have hA1 : N1 t ≤ #A := (le_max_left _ _).trans ((le_max_left _ _).trans hbig)
  have hA2 : N2 t ≤ #A := (le_max_right _ _).trans ((le_max_left _ _).trans hbig)
  have hA3 : N3 t ≤ #A := (le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  have hA4 : 2 * Is (t + 1) ^ 2 + 3 ≤ #A := (le_max_right _ _).trans ((le_max_right _ _).trans hbig)
  set I := Is t with hI
  set J := Is (t + 1) with hJ
  -- `A` has at least `J` distances
  have hDJ : J ≤ #(distSet A) := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := card_le_two_mul_card_distSet_sq A
    have h2 : #(distSet A) ^ 2 < J ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  have hnpos : (0 : ℝ) < #A := by exact_mod_cast hn0
  set Rich := (topSet A J).filter fun d => IsRich A d with hRich
  have hRichcard : J ≤ #Rich + K := card_rich_topSet hDJ hK
  set Y := (outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J with hY
  have hYle : (#Y : ℝ) ≤ 2 * (C₀ * (I : ℝ) ^ 2 * (J : ℝ) ^ ((2 : ℝ) / 3) + 1 / 2) * #A :=
    hN3 t A hA3 hK
  -- each rich top-`J` length has at least `α n / 2` pairs within `B_I`
  have hper : ∀ d ∈ Rich, surplusConst K * #A ≤
      (#((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) : ℝ) := by
    intro d hdR
    have hd : d ∈ topSet A J := (mem_filter.1 hdR).1
    have hrich : IsRich A d := (mem_filter.1 hdR).2
    have h1 := hN1 t A hA1 hK d hd hrich
    have h2 := hN2 t A hA2 hK d hd
    have h3 : (#(pairsAt (core A d) d) : ℝ) ≤
        #((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) +
          2 * (36 * #(rest A I \ rest A J) +
            8 * J * #((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v)) := by
      exact_mod_cast card_corePairs_le (A := A) (I := I) (J := J) (hIs2 t) hd
    have hb : (#(rest A I \ rest A J) : ℝ) ≤ surplusConst K / 200 * #A := by
      have hMge : 200 / surplusConst K ≤ (M : ℝ) := by
        rw [hM]
        push_cast
        linarith [Nat.le_ceil (200 / surplusConst K)]
      have hb1 : (M : ℝ) * #(rest A I \ rest A J) ≤ #A := by exact_mod_cast hband
      have hb0 : (0 : ℝ) ≤ #(rest A I \ rest A J) := Nat.cast_nonneg _
      have hb2 : 200 / surplusConst K * #(rest A I \ rest A J) ≤ #A :=
        (mul_le_mul_of_nonneg_right hMge hb0).trans hb1
      rw [div_mul_eq_mul_div, div_le_iff₀ hαpos] at hb2
      linarith
    have hεJ : (2 + 16 * (J : ℝ)) * ε t = surplusConst K / 2 := by
      simp only [hεdef]
      field_simp
      ring
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hcore0 : (0 : ℝ) ≤ #(core A d) := Nat.cast_nonneg _
    have hJD : 16 * (J : ℝ) *
        #((core A d).filter fun v => v ∉ outer A 2 ∧ 36 < coreDeg A d v) ≤
          16 * (J : ℝ) * (ε t * #A) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hen : (2 + 16 * (J : ℝ)) * ε t * #A = surplusConst K / 2 * #A := by rw [hεJ]
    linarith
  -- sum over the rich lengths
  have hsum : (#Rich : ℝ) * (surplusConst K * #A) ≤ #Y := by
    have h1 : #Rich • (surplusConst K * (#A : ℝ)) ≤
        ∑ d ∈ Rich, (#((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) : ℝ) :=
      card_nsmul_le_sum _ _ _ hper
    have h2 : ∑ d ∈ Rich, #((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) ≤ #Y := by
      have hmaps : (Y : Set (ℂ × ℂ)).MapsTo (fun e => dist e.1 e.2) (topSet A J) :=
        fun e he => (mem_filter.1 (mem_coe.1 he)).2
      rw [card_eq_sum_card_fiberwise hmaps]
      refine (sum_le_sum fun d hd => card_le_card fun e he => ?_).trans
        (sum_le_sum_of_subset (filter_subset _ _))
      have he' := mem_filter.1 he
      refine mem_filter.2 ⟨mem_filter.2 ⟨he'.1, ?_⟩, he'.2⟩
      rw [he'.2]
      exact (mem_filter.1 hd).1
    rw [nsmul_eq_mul] at h1
    have h2' : (∑ d ∈ Rich, (#((outer A I).offDiag.filter fun e => dist e.1 e.2 = d) : ℝ))
        ≤ #Y := by
      exact_mod_cast h2
    exact h1.trans h2'
  -- the contradiction
  have hRich' : (J : ℝ) - K ≤ #Rich := by
    have : (J : ℝ) ≤ #Rich + K := by exact_mod_cast hRichcard
    linarith
  have hfinal := hnext I
  rw [← hIs_succ t] at hfinal
  have hαn : 0 < surplusConst K * #A := mul_pos hαpos hnpos
  have h5 : ((J : ℝ) - K) * (surplusConst K * #A) ≤ #Rich * (surplusConst K * #A) :=
    mul_le_mul_of_nonneg_right hRich' hαn.le
  have h6 := mul_lt_mul_of_pos_right hfinal hnpos
  nlinarith

open scoped Classical in
/-- **Theorem 1** (Erdős problem 132, second part). For every `K` there is `n₀` such that
every set of at least `n₀` points of the Euclidean plane has more than `K` rare distances. -/
theorem rareDistancesDiverge : RareDistancesDiverge (EuclideanSpace ℝ (Fin 2)) :=
  rareDistancesDiverge_complex.of_isometryEquiv
    Complex.orthonormalBasisOneI.repr.toIsometryEquiv

end RareDistances
