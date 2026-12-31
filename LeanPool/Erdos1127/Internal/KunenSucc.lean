/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.KunenStage

/-!
# Internal Kunen Successor Stage (`exists_succStageM`) Inside `N ⊨ ZFC`

Given any valid countable Euclidean-subfield stage `⟨K, c⟩` (`IsStageM F dim U (opairM K c)`)
and any target real `r ∈ F.R`, constructs a valid extension `⟨K', c'⟩` with `K ⊆ K'`, `c ⊆ c'`,
and `r ∈ K'`:

1. `generic_sub_locusM`: if `p₀ ∈ L' ∩ Lstar` is generic in `L'` over `E ≥ K`, then `L' ⊆ Lstar`.
2. `extend_union_by_one`: covers any single point `x ∉ K^dim ∪ D` using `exists_minLocusM`,
   `exists_small_ratBallM`, Small-Ball-Richness of `(K, c)`, and `miracle_safetyM`.
3. `extend_union_by_rich_triple`: enriches any `(L', B, j)` over `E ≥ K` with 3 sequentially
   generic points `p₁, p₂, p₃ ∈ B ∩ L'` via `exists_generic_pointM`, `sub_locus_validBallM`,
   `miracle_safetyM`, and `axis_disjoint_validBallM`.
4. `exists_succStageM`: assembles the `ω`-dovetailing construction via `transfinite_rec` and
   `woLeastM` on `SuccAmb`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section KunenSucc

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-! ### 1. Locus Inclusion from Genericity (`generic_sub_locusM`) -/

lemma mem_funsM_of_subset_range {z dim K E : N} (hKE : K ⊆ₘ E)
    (hz : z ∈ₘ funsM dim K) : z ∈ₘ funsM dim E := by
  obtain ⟨hsub, hex⟩ := mem_funsM.mp hz
  refine mem_funsM.mpr ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rcases mem_prodM.mp (hsub p hp) with ⟨i, hi, y, hy, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hKE y hy⟩
  · obtain ⟨y, hy, hmem, huniq⟩ := hex i hi
    exact ⟨y, hKE y hy, hmem, huniq⟩

lemma mem_funsM_of_ran_subset {p dim R A : N} (hp : p ∈ₘ funsM dim R)
    (hsub : ranM p ⊆ₘ A) : p ∈ₘ funsM dim A := by
  have hfn := mem_funsM.mp hp
  refine mem_funsM.mpr ⟨fun z hz => ?_, fun i hi => ?_⟩
  · rcases mem_prodM.mp (hfn.1 z hz) with ⟨i, hi, y, _, rfl⟩
    exact opairM_mem_prodM.mpr ⟨hi, hsub y (mem_ranM.mpr ⟨i, hz⟩)⟩
  · obtain ⟨y, _, hiy, huniq⟩ := hfn.2 i hi
    exact ⟨y, hsub y (mem_ranM.mpr ⟨i, hiy⟩), hiy, huniq⟩

/-- If `K ⊆ E` are Euclidean subfields, `L'` is an `E`-locus, `Lstar` is a `K`-locus, and
`p₀ ∈ L' ∩ Lstar` is hyperplane- and sphere-generic in `L'` over `E`, then `L' ⊆ Lstar`! -/
lemma generic_sub_locusM (F : CompleteOrderedFieldM N) {dim K E L' Lstar p₀ : N}
    (hdim : dim ∈ₘ omegaM N) (hK : IsEuclidSubfieldM F K) (hE : IsEuclidSubfieldM F E)
    (hKE : K ⊆ₘ E) (hLstar : IsLocusM F dim K Lstar)
    (hp₀_Lstar : MemLocusM F dim p₀ Lstar)
    (hHyp : ∀ w b : N, w ∈ₘ funsM dim E → b ∈ₘ E → dotM F dim w p₀ = b →
      ∀ q : N, MemLocusM F dim q L' → dotM F dim w q = b)
    (hSph : ∀ c R : N, c ∈ₘ funsM dim E → R ∈ₘ E → sqDistM F dim p₀ c = R →
      ∀ q : N, MemLocusM F dim q L' → sqDistM F dim q c = R) :
    ∀ q : N, MemLocusM F dim q L' → MemLocusM F dim q Lstar := by
  rcases hLstar with ⟨d, base, basis, radOpt, rfl, hd1, _, hbaseK, ho, hbasisK, hrad⟩
  have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
  have hbaseR := funsM_sub_R hK.1 hbaseK
  have hliftE : ∀ z : N, z ∈ₘ funsM dim K → z ∈ₘ funsM dim E :=
    fun _ hz => mem_funsM_of_subset_range hKE hz
  have hbaseE : base ∈ₘ funsM dim E := hliftE base hbaseK
  rcases hp₀_Lstar with ⟨hp₀_mem, ⟨c₀, hc₀R, hp₀_eq⟩, hp₀_sph⟩
  simp only [fstM_opairM, sndM_opairM] at hc₀R hp₀_eq hp₀_sph
  have hp₀R := mem_funsM.mp hp₀_mem
  intro q hqL'
  have hqR := mem_funsM.mp hqL'.1
  -- Show `q = base + projM basis (q - base)` by testing `w_t = e_t - projM basis e_t ∈ K^dim` for
  -- each `t ∈ dim`!
  have hq_decomp : q = vAddM F dim base (linCombM F dim d (coeffVecM F hdim d basis (vSubM F dim q
    base)) basis) := by
    let qb := vSubM F dim q base
    have hqbR := vSubM_isFunc F hqR hbaseR
    let pq := projM F hdim d basis qb
    have hpqR := projM_isFunc F hdim hdω ho.1 hqbR
    let rem := vSubM F dim qb pq
    have hremR := vSubM_isFunc F hqbR hpqR
    have hrem0 : rem = vZeroM F dim := by
      refine funcM_ext hremR (vZeroM_isFunc F dim) fun t ht => ?_
      rw [vZeroM_app F ht]
      let et := eVecM F dim t
      have hetR := eVecM_isFunc F dim t
      have hetK : et ∈ₘ funsM dim K := mem_funsM.mpr (mkFuncM_isFunc _ fun i _ => by
        classical by_cases h : i = t <;> simp [h, hK.2.1, hK.2.2.1])
      let pet := projM F hdim d basis et
      have hpetR := projM_isFunc F hdim hdω ho.1 hetR
      have hpetK : pet ∈ₘ funsM dim K := by
        have hceK := coeffVecM_mem_K F hdim hK ho hbasisK hetK
        have hbasK_fn : IsFuncM basis d (funsM dim K) := ⟨fun p hp => by
          rcases mem_prodM.mp (ho.1.1 p hp) with ⟨i, hi, y, _, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hi, (appM_eq_of_mem ho.1 hp) ▸ hbasisK i hi⟩,
          fun i hi => by rcases ho.1.2 i hi with ⟨y, _, hiy, huniq⟩; exact ⟨y, (appM_eq_of_mem
            ho.1 hiy) ▸ hbasisK i hi, hiy, huniq⟩⟩
        exact mem_funsM.mpr (linCombM_mem_sub F hdω hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hceK
          hbasK_fn)
      let wt := vSubM F dim et pet
      have hwtR := vSubM_isFunc F hetR hpetR
      have hwtK : wt ∈ₘ funsM dim K := vSubM_mem_funsK hK hetK hpetK
      have hwtE : wt ∈ₘ funsM dim E := hliftE wt hwtK
      -- `wt ⊥ basis_i` for every `i ∈ d`!
      have hwt_orth : ∀ i : N, i ∈ₘ d → dotM F dim (basis ⬝ₘ i) wt = F.zero := fun i hi => by
        have hvi := mem_funsM.mp (appM_mem ho.1 hi)
        have h0 := dotElem_sub_proj_zero F hdim hdω ho hetR hi
        exact (congrArg ElemM.val (dotElem_comm F hdim hvi hwtR)).trans (congrArg ElemM.val h0)
      -- Therefore `⟨wt, p₀⟩ = ⟨wt, base⟩ ∈ K ⊆ E`!
      have hwt_p₀ : dotM F dim wt p₀ = dotM F dim wt base := by
        exact congrArg ElemM.val (show dotElem F hdim wt p₀ hwtR hp₀R = dotElem F hdim wt base
          hwtR hbaseR by
          have h1 : dotElem F hdim wt p₀ hwtR hp₀R =
              dotElem F hdim wt (vAddM F dim base (linCombM F dim d c₀ basis)) hwtR
                (vAddM_isFunc F hbaseR (linCombM_isFunc_self F hdω hc₀R ho.1)) := by
            apply ElemM.ext; dsimp only [dotElem]; rw [← hp₀_eq]
          rw [h1, dotElem_comm F hdim hwtR _, dotElem_add_left F hdim hbaseR (linCombM_isFunc_self
            F hdω hc₀R ho.1) hwtR,
              dotElem_linComb_orth_zero F hdim hdω hc₀R ho.1 hwtR hwt_orth, add_zero, dotElem_comm
                F hdim hbaseR hwtR])
      have hwbE : dotM F dim wt base ∈ₘ E := dotM_mem_K F hdim hE hwtE hbaseE
      have hwt_q : dotM F dim wt q = dotM F dim wt base := hHyp wt (dotM F dim wt base) hwtE hwbE
        hwt_p₀ q hqL'
      -- Now compute `rem(t) = ⟨rem, et⟩ = ⟨rem, wt⟩ + ⟨rem, pet⟩ = ⟨qb, wt⟩ - ⟨pq, wt⟩ + 0 = 0`!
      have het_split : et = vAddM F dim wt pet := (vAddM_vSubM F hetR hpetR).symm
      have hrem_et : dotElem F hdim rem et hremR hetR = 0 := by
        have h1 : dotElem F hdim rem et hremR hetR = dotElem F hdim (vAddM F dim wt pet) rem
          (vAddM_isFunc F hwtR hpetR) hremR := by
          rw [dotElem_comm F hdim hremR hetR]; apply ElemM.ext; dsimp only [dotElem]; rw [←
            het_split]
        rw [h1, dotElem_add_left F hdim hwtR hpetR hremR]
        have hrem_pet : dotElem F hdim pet rem hpetR hremR = 0 :=
          dotElem_linComb_orth_zero F hdim hdω (coeffVecM_isFunc F hdim ho.1 hetR) ho.1 hremR
            fun i hi => by
            have hvi := mem_funsM.mp (appM_mem ho.1 hi)
            exact (congrArg ElemM.val (dotElem_comm F hdim hvi hremR)).trans
              (congrArg ElemM.val (dotElem_sub_proj_zero F hdim hdω ho hqbR hi))
        have hrem_wt : dotElem F hdim wt rem hwtR hremR = 0 := by
          have hpq_wt : dotElem F hdim pq wt hpqR hwtR = 0 :=
            dotElem_linComb_orth_zero F hdim hdω (coeffVecM_isFunc F hdim ho.1 hqbR) ho.1 hwtR
              hwt_orth
          rw [dotElem_comm F hdim hwtR hremR, dotElem_sub_left F hdim hqbR hpqR hwtR, hpq_wt,
            sub_zero,
              dotElem_sub_left F hdim hqR hbaseR hwtR, dotElem_comm F hdim hqR hwtR, dotElem_comm
                F hdim hbaseR hwtR]
          have heq : dotElem F hdim wt q hwtR hqR = dotElem F hdim wt base hwtR hbaseR :=
            ElemM.ext hwt_q
          rw [heq, sub_self]
        rw [hrem_wt, hrem_pet, add_zero]
      exact (congrArg ElemM.val (dotElem_eVec F hdim hremR ht)).symm.trans (congrArg ElemM.val
        hrem_et)
    have hqb_eq : qb = pq := by
      have h1 := vAddM_vSubM F hqbR hpqR
      change vAddM F dim rem pq = qb at h1
      rw [hrem0, vAddM_comm F (vZeroM_isFunc F dim) hpqR, vAddM_vZeroM F hpqR] at h1
      exact h1.symm
    have hq_eq := vAddM_vSubM F hqR hbaseR
    change vAddM F dim qb base = q at hq_eq
    rw [hqb_eq, vAddM_comm F hpqR hbaseR] at hq_eq
    exact hq_eq.symm
  simp only [MemLocusM, fstM_opairM, sndM_opairM]
  refine ⟨hqL'.1, ⟨coeffVecM F hdim d basis (vSubM F dim q base),
    coeffVecM_isFunc F hdim ho.1 (vSubM_isFunc F hqR hbaseR), hq_decomp⟩, fun R0 hR0 => ?_⟩
  rcases hrad with rfl | ⟨R0', rfl, hR0'K, _, _, _⟩
  · exact (notMem_emptyM R0 hR0).elim
  · rw [mem_singM.mp hR0]
    exact hSph base R0' hbaseE (hKE R0' hR0'K) (hp₀_sph R0' (mem_singM.mpr rfl)) q hqL'

/-! ### 2. Single-Point Cover & Three-Point Richness Extensions Over a Prior Stage -/

/-- Helper: distinct pairwise distances on `Kdim ∪ D` for the union coloring `c ∪ g`. -/
lemma union_coloring_isFunc {Kdim D c g : N}
    (hc : IsFuncM c Kdim (omegaM N)) (hg : IsFuncM g D (omegaM N))
    (hdisj : ∀ x : N, x ∈ₘ D → ¬ (x ∈ₘ Kdim)) :
    IsFuncM (c ∪ₘ g) (Kdim ∪ₘ D) (omegaM N) ∧
    (∀ x : N, x ∈ₘ Kdim → ((c ∪ₘ g) ⬝ₘ x) = (c ⬝ₘ x)) ∧
    (∀ x : N, x ∈ₘ D → ((c ∪ₘ g) ⬝ₘ x) = (g ⬝ₘ x)) := by
  have hfn : IsFuncM (c ∪ₘ g) (Kdim ∪ₘ D) (omegaM N) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases mem_unionM.mp hp with hpc | hpg
      · rcases mem_prodM.mp (hc.1 p hpc) with ⟨a, ha, k, hk, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_unionM.mpr (Or.inl ha), hk⟩
      · rcases mem_prodM.mp (hg.1 p hpg) with ⟨a, ha, k, hk, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_unionM.mpr (Or.inr ha), hk⟩
    · rcases mem_unionM.mp hx with hxK | hxD
      · rcases hc.2 x hxK with ⟨k, hk, hxk, huniq⟩
        refine ⟨k, hk, mem_unionM.mpr (Or.inl hxk), fun k' hk' => ?_⟩
        rcases mem_unionM.mp hk' with h1 | h2
        · exact huniq k' h1
        · exact (hdisj x (opairM_mem_prodM.mp (hg.1 _ h2)).1 hxK).elim
      · rcases hg.2 x hxD with ⟨k, hk, hxk, huniq⟩
        refine ⟨k, hk, mem_unionM.mpr (Or.inr hxk), fun k' hk' => ?_⟩
        rcases mem_unionM.mp hk' with h1 | h2
        · exact (hdisj x hxD (opairM_mem_prodM.mp (hc.1 _ h1)).1).elim
        · exact huniq k' h2
  exact ⟨hfn,
    fun x hxK => appM_eq_of_mem hfn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc hxK))),
    fun x hxD => appM_eq_of_mem hfn (mem_unionM.mpr (Or.inr (opairM_appM_mem hg hxD)))⟩

/-- **Single-point extension over `(K, c)` + finite `(D, g)` (`extend_union_by_one`)**:
Given a valid stage `⟨K, c⟩`, finite `(D, g)` disjoint from `K^dim`, and `x ∈ F.R^dim \
  (K^dim ∪ D)`,
there exists a fresh color `k ∉ ranM g` such that adding `(x, k)` preserves Ball Constraint and
Distinct Pairwise Distances of `c ∪ g'` on `K^dim ∪ (D ∪ {x})`! -/
lemma extend_union_by_one (F : CompleteOrderedFieldM N) {dim U K c D g x : N}
    (hdim : dim ∈ₘ omegaM N) (hStage : IsStageM F dim U (opairM K c))
    (hDfin : IsFiniteM D) (_hDsub : D ⊆ₘ funsM dim F.R) (hDdisj : ∀ y : N, y ∈ₘ D → ¬
      (y ∈ₘ funsM dim K))
    (hg_fn : IsFuncM g D (omegaM N))
    (hDist : DistinctOnM F dim (funsM dim K ∪ₘ D) (c ∪ₘ g))
    (hxR : x ∈ₘ funsM dim F.R) (hxnotK : ¬ (x ∈ₘ funsM dim K)) (hxnotD : ¬ (x ∈ₘ D)) :
    ∃ k : N, k ∈ₘ omegaM N ∧ ¬ (k ∈ₘ ranM g) ∧ MemBallM F dim x (U ⬝ₘ k) ∧
      IsFuncM (insertM (opairM x k) g) (insertM x D) (omegaM N) ∧
      DistinctOnM F dim (funsM dim K ∪ₘ insertM x D) (c ∪ₘ insertM (opairM x k) g) := by
  have hSt := hStage
  simp only [IsStageM, fstM_opairM, sndM_opairM] at hSt
  rcases hSt with ⟨_, hK, _, hc_fn, _, hc_dist, hRich⟩
  obtain ⟨L, hL_is, hxL, hHyp, hSph⟩ := exists_minLocusM F hdim hK (mem_funsM.mp hxR) hxnotK
  -- Pick a valid rational ball `B` containing `x` (small enough if `L` is a sphere)!
  have hVB_ex : ∃ B : N, ValidBallM F dim L B ∧ MemBallM F dim x B := by
    rcases hL_is with ⟨d, base, basis, radOpt, hLeq, _, _, _, _, _, hrad⟩
    rcases hrad with rfl | ⟨R0, rfl, hR0K, hR0_nn, hR0_ne0, _⟩
    · obtain ⟨q, r, hqQ, hrP, hxB, _, _⟩ := exists_small_ratBallM F hdim (mem_funsM.mp hxR)
        (zero_lt_one (α := ElemM F))
      refine ⟨opairM q r, ⟨opairM_mem_prodM.mpr ⟨hqQ, hrP⟩, ⟨x, hxB, hxL⟩, fun R' hR' => ?_⟩, hxB⟩
      rw [hLeq] at hR'; simp only [sndM_opairM] at hR'; exact (notMem_emptyM R' hR').elim
    · let R0_el : ElemM F := ⟨R0, hK.1 R0 hR0K⟩
      have hR0_pos : 0 < R0_el := lt_of_le_of_ne hR0_nn (fun h => hR0_ne0 (congrArg ElemM.val
        h).symm)
      let r0 : ElemM F := ElemM.sqrtM R0_el
      have hr0_sq : r0 * r0 = R0_el := ElemM.mul_self_sqrtM (le_of_lt hR0_pos)
      have hr0_pos : 0 < r0 := lt_of_le_of_ne (ElemM.sqrtM_nonneg R0_el)
        fun h0 => ne_of_gt hR0_pos (by rw [← hr0_sq, ← h0, mul_zero])
      obtain ⟨q, r, hqQ, hrP, hxB, hr_le, hr_ne⟩ := exists_small_ratBallM F hdim (mem_funsM.mp
        hxR) (div_pos hr0_pos two_pos)
      refine ⟨opairM q r, ⟨opairM_mem_prodM.mpr ⟨hqQ, hrP⟩, ⟨x, hxB, hxL⟩, fun R' hR' => ?_⟩, hxB⟩
      rw [hLeq] at hR'; simp only [sndM_opairM, mem_singM] at hR'; subst hR'
      have hrR : r ∈ₘ F.R := ratSetM_sub F r (mem_ratPosSetM.mp hrP).1
      let rEl : ElemM F := ⟨r, hrR⟩
      have hr_pos : 0 < rEl := lt_of_le_of_ne (mem_ratPosSetM.mp hrP).2.1 (fun h =>
        (mem_ratPosSetM.mp hrP).2.2 (congrArg ElemM.val h).symm)
      have hr_lt : rEl < r0 / 2 := lt_of_le_of_ne hr_le (fun h => hr_ne (congrArg ElemM.val h))
      have h4lt : (rEl * rEl + rEl * rEl) + (rEl * rEl + rEl * rEl) < R0_el := by
        have h1 : 2 * rEl < r0 := by linarith
        have h2 : (2 * rEl) * (2 * rEl) < r0 * r0 := mul_lt_mul'' h1 h1 (by linarith) (by linarith)
        rw [hr0_sq] at h2; linarith
      simp only [sndM_opairM]
      exact ⟨le_of_lt h4lt, fun h => ne_of_lt h4lt (ElemM.ext h)⟩
  rcases hVB_ex with ⟨B, hVB, hxB⟩
  -- Pick `k ∉ ranM g` with `(U ⬝ₘ k) = B` and 3 distinct points `p₁, p₂, p₃ ∈ L ∩ K^dim` with
  -- `c(pᵢ) = k`!
  have hran_fin := isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hg_fn) hDfin
  obtain ⟨b, hbω, hb_bound⟩ := exists_bound_fin_omegaM hran_fin
  obtain ⟨k, hkω, hbk, hUk, p₁, p₂, p₃, hp1K, hp2K, hp3K, h12, h13, h23, hp1L, hp2L, hp3L, hc1,
    hc2, hc3⟩ :=
    hRich L B b hL_is hVB hbω
  have hknot : ¬ (k ∈ₘ ranM g) := fun hk => mem_irreflM k (hbk k (hb_bound k hk hkω))
  have ⟨hSafe1, hSafe2⟩ := miracle_safetyM F hdim hK hc_dist (mem_funsM.mp hxR) hxnotK hHyp hSph
    ⟨hp1K, hp1L, hc1⟩ ⟨hp2K, hp2L, hc2⟩ ⟨hp3K, hp3L, hc3⟩ h12 h13 h23
  -- Build `g' = insertM (opairM x k) g` on `D' = insertM x D`!
  have hD'disj : ∀ y : N, y ∈ₘ insertM x D → ¬ (y ∈ₘ funsM dim K) := fun y hy => by
    rcases mem_insertM.mp hy with rfl | hyD
    · exact hxnotK
    · exact hDdisj y hyD
  have hDist_g : DistinctOnM F dim D g := fun a b u v ha hb hu hv h1 h2 h3 hab huv hsd => by
    obtain ⟨_, _, hg_eq⟩ := union_coloring_isFunc hc_fn hg_fn hDdisj
    exact hDist a b u v (mem_unionM.mpr (Or.inr ha)) (mem_unionM.mpr (Or.inr hb))
      (mem_unionM.mpr (Or.inr hu)) (mem_unionM.mpr (Or.inr hv))
      (by rw [hg_eq a ha, hg_eq b hb]; exact h1) (by rw [hg_eq a ha, hg_eq u hu]; exact h2)
      (by rw [hg_eq a ha, hg_eq v hv]; exact h3) hab huv hsd
  obtain ⟨hg'_fn, _, hg'x, hg'y, _⟩ := extend_fin_by_one F hg_fn hDist_g hxnotD hkω hknot
  obtain ⟨hU_fn, hU_K, hU_D⟩ := union_coloring_isFunc hc_fn hg_fn hDdisj
  obtain ⟨hU'_fn, hU'_K, hU'_D'⟩ := union_coloring_isFunc hc_fn hg'_fn hD'disj
  refine ⟨k, hkω, hknot, hUk.symm ▸ hxB, hg'_fn, fun a b u v ha hb hu hv h1 h2 h3 hab huv hsd => ?_⟩
  -- Helper: if `z ∈ K^dim ∪ D'` has color `k`, then `z ∈ K^dim ∨ z = x`!
  have hcol_k : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ insertM x D → ((c ∪ₘ insertM (opairM x k) g) ⬝ₘ z) =
    k →
      (z ∈ₘ funsM dim K ∧ (c ⬝ₘ z) = k) ∨ z = x := fun z hz hzk => by
    rcases mem_unionM.mp hz with hzK | hzD'
    · rw [hU'_K z hzK] at hzk; exact Or.inl ⟨hzK, hzk⟩
    · rcases mem_insertM.mp hzD' with rfl | hzD
      · exact Or.inr rfl
      · rw [hU'_D' z hzD', hg'y z hzD] at hzk
        exact (hknot (mem_ranM.mpr ⟨z, hzk ▸ opairM_appM_mem hg_fn hzD⟩)).elim
  have hval_old : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ D → ((c ∪ₘ insertM (opairM x k) g) ⬝ₘ z) =
    ((c ∪ₘ g) ⬝ₘ z) := fun z hz => by
    rcases mem_unionM.mp hz with hzK | hzD
    · rw [hU'_K z hzK, hU_K z hzK]
    · rw [hU'_D' z (mem_insertM.mpr (Or.inr hzD)), hg'y z hzD, hU_D z hzD]
  have hcomm : ∀ p q : N, p ∈ₘ funsM dim F.R → q ∈ₘ funsM dim F.R → sqDistM F dim p q =
    sqDistM F dim q p := fun p q hp hq =>
    congrArg ElemM.val (sqDistElem_comm F hdim (mem_funsM.mp hp) (mem_funsM.mp hq))
  have hKsubR : ∀ z : N, z ∈ₘ funsM dim K → z ∈ₘ funsM dim F.R := fun z hz => mem_funsM.mpr
    (funsM_sub_R hK.1 hz)
  by_cases hk_eq : ((c ∪ₘ insertM (opairM x k) g) ⬝ₘ a) = k
  · -- All four have color `k`, so each is either in `c⁻¹(k) ⊆ K^dim` or equals `x`!
    have ha' := hcol_k a ha hk_eq
    have hb' := hcol_k b hb (h1.symm.trans hk_eq)
    have hu' := hcol_k u hu (h2.symm.trans hk_eq)
    have hv' := hcol_k v hv (h3.symm.trans hk_eq)
    rcases ha' with ⟨haK, hca⟩ | hax
    · rcases hb' with ⟨hbK, hcb⟩ | hbx
      · rcases hu' with ⟨huK, hcu⟩ | hux
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · exact hc_dist a b u v haK hbK huK hvK (hca.trans hcb.symm) (hca.trans hcu.symm)
              (hca.trans hcv.symm) hab huv hsd
          · rw [hvx] at hsd; exact (hSafe2 u a b huK haK hbK hcu hca hcb hab ((hcomm x u hxR
            (hKsubR u huK)).trans hsd.symm)).elim
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · rw [hux] at hsd; exact (hSafe2 v a b hvK haK hbK hcv hca hcb hab hsd.symm).elim
          · exact (huv (hux.trans hvx.symm)).elim
      · rcases hu' with ⟨huK, hcu⟩ | hux
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · rw [hbx] at hsd; exact (hSafe2 a u v haK huK hvK hca hcu hcv huv ((hcomm x a hxR
            (hKsubR a haK)).trans hsd)).elim
          · rw [hbx, hvx] at hsd
            by_cases hau : a = u
            · exact Or.inl ⟨hau, hbx.trans hvx.symm⟩
            · exact (hSafe1 a u haK huK hca hcu hau ((hcomm x a hxR (hKsubR a haK)).trans
              (hsd.trans (hcomm u x (hKsubR u huK) hxR)))).elim
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · rw [hbx, hux] at hsd
            by_cases hav : a = v
            · exact Or.inr ⟨hav, hbx.trans hux.symm⟩
            · exact (hSafe1 a v haK hvK hca hcv hav ((hcomm x a hxR (hKsubR a haK)).trans hsd)).elim
          · exact (huv (hux.trans hvx.symm)).elim
    · rcases hb' with ⟨hbK, hcb⟩ | hbx
      · rcases hu' with ⟨huK, hcu⟩ | hux
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · rw [hax] at hsd; exact (hSafe2 b u v hbK huK hvK hcb hcu hcv huv hsd).elim
          · rw [hax, hvx] at hsd
            by_cases hbu : b = u
            · exact Or.inr ⟨hax.trans hvx.symm, hbu⟩
            · exact (hSafe1 b u hbK huK hcb hcu hbu (hsd.trans (hcomm u x (hKsubR u huK) hxR))).elim
        · rcases hv' with ⟨hvK, hcv⟩ | hvx
          · rw [hax, hux] at hsd
            by_cases hbv : b = v
            · exact Or.inl ⟨hax.trans hux.symm, hbv⟩
            · exact (hSafe1 b v hbK hvK hcb hcv hbv hsd).elim
          · exact (huv (hux.trans hvx.symm)).elim
      · exact (hab (hax.trans hbx.symm)).elim
  -- Color is `≠ k`, so none of `a, b, u, v` can equal `x` (since `g'(x) = k`), hence all lie in
  -- `K^dim ∪ D`!
  · have hnx : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ insertM x D → ((c ∪ₘ insertM (opairM x k) g) ⬝ₘ a) =
      ((c ∪ₘ insertM (opairM x k) g) ⬝ₘ z) →
        z ∈ₘ funsM dim K ∪ₘ D := fun z hz heq => by
      rcases mem_unionM.mp hz with hzK | hzD'
      · exact mem_unionM.mpr (Or.inl hzK)
      · rcases mem_insertM.mp hzD' with hzx | hzD
        · subst hzx; rw [hU'_D' z (mem_insertM.mpr (Or.inl rfl)), hg'x] at heq; exact
          (hk_eq heq).elim
        · exact mem_unionM.mpr (Or.inr hzD)
    have ha0 := hnx a ha rfl; have hb0 := hnx b hb h1; have hu0 := hnx u hu h2; have hv0 :=
      hnx v hv h3
    rw [hval_old a ha0, hval_old b hb0] at h1
    rw [hval_old a ha0, hval_old u hu0] at h2
    rw [hval_old a ha0, hval_old v hv0] at h3
    exact hDist a b u v ha0 hb0 hu0 hv0 h1 h2 h3 hab huv hsd

private lemma generic_point_preserves_distances (F : CompleteOrderedFieldM N) {dim E L' B : N}
    (hdim : dim ∈ₘ omegaM N) (hL' : IsLocusM F dim E L') (hVB : ValidBallM F dim L' B) :
    ∀ {A : N}, IsEuclidSubfieldM F A → E ⊆ₘ A →
      ∀ (S : N → Prop), (∀ y : N, S y → y ∈ₘ funsM dim A ∧ MemBallM F dim y B) →
      (∀ x y u v : N, S x → S y → S u → S v → x ≠ y → u ≠ v → sqDistM F dim x y = sqDistM F dim u
        v →
        (x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
      ∀ p : N, MemLocusM F dim p L' → (¬ (p ∈ₘ funsM dim A)) →
      (∀ w b : N, w ∈ₘ funsM dim A → b ∈ₘ A → dotM F dim w p = b → ∀ q : N, MemLocusM F dim q L' →
        dotM F dim w q = b) →
      (∀ y R : N, y ∈ₘ funsM dim A → R ∈ₘ A → sqDistM F dim p y = R → ∀ q : N, MemLocusM F dim q
        L' → sqDistM F dim q y = R) →
      (∀ y z : N, S y → S z → y ≠ z → sqDistM F dim p y ≠ sqDistM F dim p z) →
      ∀ x y u v : N, (S x ∨ x = p) → (S y ∨ y = p) → (S u ∨ u = p) → (S v ∨ v = p) →
        x ≠ y → u ≠ v → sqDistM F dim x y = sqDistM F dim u v → (x = u ∧ y = v) ∨ (x = v ∧ y =
          u) := by
  -- Helper: `sqDist a b ∈ A` for `a, b ∈ A^dim` (Euclidean subfield `A`)!
  have hsq_in : ∀ {A : N}, IsEuclidSubfieldM F A → ∀ a b : N, a ∈ₘ funsM dim A → b ∈ₘ funsM dim A
    → sqDistM F dim a b ∈ₘ A :=
    fun hA a b ha hb => dotM_mem_K F hdim hA (vSubM_mem_funsK hA ha hb) (vSubM_mem_funsK hA ha hb)
  have hcomm : ∀ x y : N, x ∈ₘ funsM dim F.R → y ∈ₘ funsM dim F.R → sqDistM F dim x y =
    sqDistM F dim y x := fun x y hx hy =>
    congrArg ElemM.val (sqDistElem_comm F hdim (mem_funsM.mp hx) (mem_funsM.mp hy))
  intro A hA hEA S hS_prop hS_dist p hpL' hpnotA _ hpSph hpIso
  have hp_no_sph : ∀ y u v : N, S y → S u → S v → u ≠ v → sqDistM F dim p y ≠ sqDistM F dim u v
    := by
    intro y u v hSy hSu hSv huv hEq
    have hyA := (hS_prop y hSy).1; have hyB := (hS_prop y hSy).2
    have hR_A : sqDistM F dim u v ∈ₘ A := hsq_in hA u v (hS_prop u hSu).1 (hS_prop v hSv).1
    have hconst : ∀ q : N, MemLocusM F dim q L' → sqDistM F dim q y = sqDistM F dim u v :=
      hpSph y (sqDistM F dim u v) hyA hR_A hEq
    exact axis_disjoint_validBallM F hdim hA (isLocusM_mono F hEA hL') hVB hyB (hA.1 _ hR_A)
      hconst
  intro x y u v hx hy hu hv hxy huv hsd
  have hSR : ∀ z : N, S z → z ∈ₘ funsM dim F.R := fun z hSz => mem_funsM.mpr (funsM_sub_R hA.1
    (hS_prop z hSz).1)
  rcases hx with hxS | hxp
  · rcases hy with hyS | hyp
    · rcases hu with huS | hup
      · rcases hv with hvS | hvp
        · exact hS_dist x y u v hxS hyS huS hvS hxy huv hsd
        · rw [hvp] at hsd; exact (hp_no_sph u x y huS hxS hyS hxy ((hcomm p u hpL'.1
          (hSR u huS)).trans hsd.symm)).elim
      · rcases hv with hvS | hvp
        · rw [hup] at hsd; exact (hp_no_sph v x y hvS hxS hyS hxy hsd.symm).elim
        · exact (huv (hup.trans hvp.symm)).elim
    · rcases hu with huS | hup
      · rcases hv with hvS | hvp
        · rw [hyp] at hsd; exact (hp_no_sph x u v hxS huS hvS huv ((hcomm p x hpL'.1
          (hSR x hxS)).trans hsd)).elim
        · rw [hyp, hvp] at hsd
          by_cases hxu : x = u
          · exact Or.inl ⟨hxu, hyp.trans hvp.symm⟩
          · exact (hpIso x u hxS huS hxu ((hcomm p x hpL'.1 (hSR x hxS)).trans (hsd.trans
            (hcomm u p (hSR u huS) hpL'.1)))).elim
      · rcases hv with hvS | hvp
        · rw [hyp, hup] at hsd
          by_cases hxv : x = v
          · exact Or.inr ⟨hxv, hyp.trans hup.symm⟩
          · exact (hpIso x v hxS hvS hxv ((hcomm p x hpL'.1 (hSR x hxS)).trans hsd)).elim
        · exact (huv (hup.trans hvp.symm)).elim
  · rcases hy with hyS | hyp
    · rcases hu with huS | hup
      · rcases hv with hvS | hvp
        · rw [hxp] at hsd; exact (hp_no_sph y u v hyS huS hvS huv hsd).elim
        · rw [hxp, hvp] at hsd
          by_cases hyu : y = u
          · exact Or.inr ⟨hxp.trans hvp.symm, hyu⟩
          · exact (hpIso y u hyS huS hyu (hsd.trans (hcomm u p (hSR u huS) hpL'.1))).elim
      · rcases hv with hvS | hvp
        · rw [hxp, hup] at hsd
          by_cases hyv : y = v
          · exact Or.inl ⟨hxp.trans hup.symm, hyv⟩
          · exact (hpIso y v hyS hvS hyv hsd).elim
        · exact (huv (hup.trans hvp.symm)).elim
    · exact (hxy (hxp.trans hyp.symm)).elim

private lemma generic_point_reflects_isosceles (F : CompleteOrderedFieldM N) {dim L' : N}
    (hdim : dim ∈ₘ omegaM N) :
    ∀ {A : N}, IsEuclidSubfieldM F A →
      ∀ p q₀ y z : N, MemLocusM F dim p L' → MemLocusM F dim q₀ L' →
      y ∈ₘ funsM dim A → z ∈ₘ funsM dim A →
      (∀ w b : N, w ∈ₘ funsM dim A → b ∈ₘ A → dotM F dim w p = b → ∀ q : N, MemLocusM F dim q L' →
        dotM F dim w q = b) →
      sqDistM F dim p y = sqDistM F dim p z → sqDistM F dim q₀ y = sqDistM F dim q₀ z := by
  intro A hA p q₀ y z hpL' hq₀L' hyA hzA hpHyp hEq
  have hpR := mem_funsM.mp hpL'.1; have hq₀R := mem_funsM.mp hq₀L'.1
  have hyR := funsM_sub_R hA.1 hyA; have hzR := funsM_sub_R hA.1 hzA
  let w := vSubM F dim z y
  have hwR := vSubM_isFunc F hzR hyR
  have hwA := vSubM_mem_funsK hA hzA hyA
  have hsub_p := sqDistElem_sub_eq F hdim hpR hyR hzR
  have hsub_q := sqDistElem_sub_eq F hdim hq₀R hyR hzR
  have hdotA : dotM F dim w p ∈ₘ A := by
    have hEq_el : sqDistElem F hdim p y hpR hyR = sqDistElem F hdim p z hpR hzR := ElemM.ext hEq
    have hval : dotElem F hdim w p hwR hpR = (dotElem F hdim z z hzR hzR - dotElem F hdim y y
      hyR hyR) / 2 := by
      have h2ne : (2 : ElemM F) ≠ 0 := two_ne_zero
      field_simp [h2ne]; linarith
    have h2A : ((2 : ElemM F)).val ∈ₘ A := by
      have h : (2 : ElemM F) = 1 + 1 := one_add_one_eq_two.symm
      rw [h]; exact hA.2.2.2.1 _ _ hA.2.2.1 hA.2.2.1
    have hdiv := hA.div_mem (a := dotElem F hdim z z hzR hzR - dotElem F hdim y y hyR hyR) (b :=
      2)
      (hA.sub_mem (a := dotElem F hdim z z hzR hzR) (b := dotElem F hdim y y hyR hyR)
        (dotM_mem_K F hdim hA hzA hzA) (dotM_mem_K F hdim hA hyA hyA)) h2A two_ne_zero
    have heq : ((dotElem F hdim z z hzR hzR - dotElem F hdim y y hyR hyR) / 2).val =
      dotM F dim w p :=
      congrArg ElemM.val hval.symm
    rwa [← heq]
  have hdot_eq : dotM F dim w q₀ = dotM F dim w p := hpHyp w (dotM F dim w p) hwA hdotA rfl q₀
    hq₀L'
  have h1 : sqDistElem F hdim p y hpR hyR = sqDistElem F hdim p z hpR hzR := ElemM.ext hEq
  have h2 : dotElem F hdim w q₀ hwR hq₀R = dotElem F hdim w p hwR hpR := ElemM.ext hdot_eq
  exact congrArg ElemM.val (show sqDistElem F hdim q₀ y hq₀R hyR = sqDistElem F hdim q₀ z hq₀R
    hzR by linarith)

private lemma extend_color_by_safe_triple (F : CompleteOrderedFieldM N)
    {dim K c D g k p₁ p₂ p₃ : N} (hdim : dim ∈ₘ omegaM N)
    (hc_fn : IsFuncM c (funsM dim K) (omegaM N)) (hg_fn : IsFuncM g D (omegaM N))
    (hDdisj : ∀ y : N, y ∈ₘ D → ¬ (y ∈ₘ funsM dim K))
    (hDist : DistinctOnM F dim (funsM dim K ∪ₘ D) (c ∪ₘ g))
    (hkω : k ∈ₘ omegaM N) (hknot : ¬ (k ∈ₘ ranM g))
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp1R : p₁ ∈ₘ funsM dim F.R) (hp2R : p₂ ∈ₘ funsM dim F.R) (hp3R : p₃ ∈ₘ funsM dim F.R)
    (hp1_notK : ¬ (p₁ ∈ₘ funsM dim K)) (hp2_notK : ¬ (p₂ ∈ₘ funsM dim K))
    (hp3_notK : ¬ (p₃ ∈ₘ funsM dim K))
    (hp1_notD : ¬ (p₁ ∈ₘ D)) (hp2_notD : ¬ (p₂ ∈ₘ D)) (hp3_notD : ¬ (p₃ ∈ₘ D)) :
    let S₀ := fun y : N => y ∈ₘ funsM dim K ∧ (c ⬝ₘ y) = k
    let S₃ := fun y : N => ((S₀ y ∨ y = p₁) ∨ y = p₂) ∨ y = p₃
    (∀ x y u v : N, S₃ x → S₃ y → S₃ u → S₃ v → x ≠ y → u ≠ v →
      sqDistM F dim x y = sqDistM F dim u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) →
    let D' := insertM p₃ (insertM p₂ (insertM p₁ D))
    let g' := insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g))
    IsFuncM g' D' (omegaM N) ∧ DistinctOnM F dim (funsM dim K ∪ₘ D') (c ∪ₘ g') := by
  intro S₀ S₃ hS₃_dist
  let D' := insertM p₃ (insertM p₂ (insertM p₁ D))
  let g' := insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g))
  have hDist_g : DistinctOnM F dim D g := fun a b u v ha hb hu hv h1 h2 h3 hab huv hsd => by
    obtain ⟨_, _, hg_eq⟩ := union_coloring_isFunc hc_fn hg_fn hDdisj
    exact hDist a b u v (mem_unionM.mpr (Or.inr ha)) (mem_unionM.mpr (Or.inr hb))
      (mem_unionM.mpr (Or.inr hu)) (mem_unionM.mpr (Or.inr hv))
      (by rw [hg_eq a ha, hg_eq b hb]; exact h1) (by rw [hg_eq a ha, hg_eq u hu]; exact h2)
      (by rw [hg_eq a ha, hg_eq v hv]; exact h3) hab huv hsd
  have hd12_13 : sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₁ p₃ := fun h => by
    rcases hS₃_dist p₁ p₂ p₁ p₃ (Or.inl (Or.inl (Or.inr rfl))) (Or.inl (Or.inr rfl))
      (Or.inl (Or.inl (Or.inr rfl))) (Or.inr rfl) h12 h13 h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h23 h2
    · exact h13 h1
  have hd12_23 : sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₂ p₃ := fun h => by
    rcases hS₃_dist p₁ p₂ p₂ p₃ (Or.inl (Or.inl (Or.inr rfl))) (Or.inl (Or.inr rfl))
      (Or.inl (Or.inr rfl)) (Or.inr rfl) h12 h23 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h12 h1
    · exact h13 h1
  have hd13_23 : sqDistM F dim p₁ p₃ ≠ sqDistM F dim p₂ p₃ := fun h => by
    rcases hS₃_dist p₁ p₃ p₂ p₃ (Or.inl (Or.inl (Or.inr rfl))) (Or.inr rfl)
      (Or.inl (Or.inr rfl)) (Or.inr rfl) h13 h23 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h12 h1
    · exact h13 h1
  obtain ⟨hg'_fn, _, hg'p1, hg'p2, hg'p3, hg'y, _⟩ :=
    extend_fin_by_triple F hdim hg_fn hDist_g hp1R hp2R hp3R hp1_notD hp2_notD hp3_notD
      h12 h13 h23 hd12_13 hd12_23 hd13_23 hkω hknot
  have hD'disj : ∀ y : N, y ∈ₘ D' → ¬ (y ∈ₘ funsM dim K) := fun y hy => by
    rcases mem_insertM.mp hy with rfl | hy2; · exact hp3_notK
    rcases mem_insertM.mp hy2 with rfl | hy1; · exact hp2_notK
    rcases mem_insertM.mp hy1 with rfl | hyD; · exact hp1_notK
    exact hDdisj y hyD
  obtain ⟨_, hU_K, hU_D⟩ := union_coloring_isFunc hc_fn hg_fn hDdisj
  obtain ⟨_, hU'_K, hU'_D'⟩ := union_coloring_isFunc hc_fn hg'_fn hD'disj
  refine ⟨hg'_fn, ?_⟩
  intro a b u v ha hb hu hv h1 h2 h3 hab huv hsd
  have hcol_k : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ D' → ((c ∪ₘ g') ⬝ₘ z) = k → S₃ z := fun z hz hzk => by
    rcases mem_unionM.mp hz with hzK | hzD'
    · rw [hU'_K z hzK] at hzk; exact Or.inl (Or.inl (Or.inl ⟨hzK, hzk⟩))
    · rcases mem_insertM.mp hzD' with rfl | hz2
      · exact Or.inr rfl
      · rcases mem_insertM.mp hz2 with rfl | hz1
        · exact Or.inl (Or.inr rfl)
        · rcases mem_insertM.mp hz1 with rfl | hzD
          · exact Or.inl (Or.inl (Or.inr rfl))
          · rw [hU'_D' z hzD', hg'y z hzD] at hzk
            exact (hknot (mem_ranM.mpr ⟨z, hzk ▸ opairM_appM_mem hg_fn hzD⟩)).elim
  have hval_old : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ D → ((c ∪ₘ g') ⬝ₘ z) = ((c ∪ₘ g) ⬝ₘ z) :=
    fun z hz => by
    rcases mem_unionM.mp hz with hzK | hzD
    · rw [hU'_K z hzK, hU_K z hzK]
    · have hzD' : z ∈ₘ D' := mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr (mem_insertM.mpr
      (Or.inr hzD)))))
      rw [hU'_D' z hzD', hg'y z hzD, hU_D z hzD]
  by_cases hk_eq : ((c ∪ₘ g') ⬝ₘ a) = k
  · exact hS₃_dist a b u v (hcol_k a ha hk_eq) (hcol_k b hb (h1.symm.trans hk_eq))
      (hcol_k u hu (h2.symm.trans hk_eq)) (hcol_k v hv (h3.symm.trans hk_eq)) hab huv hsd
  · have hmem_old : ∀ z : N, z ∈ₘ funsM dim K ∪ₘ D' → ((c ∪ₘ g') ⬝ₘ a) = ((c ∪ₘ g') ⬝ₘ z) →
        z ∈ₘ funsM dim K ∪ₘ D := fun z hz heq => by
      rcases mem_unionM.mp hz with hzK | hzD'
      · exact mem_unionM.mpr (Or.inl hzK)
      · rcases mem_insertM.mp hzD' with hzp3 | hz2
        · subst hzp3; rw [hU'_D' z hzD', hg'p3] at heq; exact (hk_eq heq).elim
        · rcases mem_insertM.mp hz2 with hzp2 | hz1
          · subst hzp2; rw [hU'_D' z hzD', hg'p2] at heq; exact (hk_eq heq).elim
          · rcases mem_insertM.mp hz1 with hzp1 | hzD
            · subst hzp1; rw [hU'_D' z hzD', hg'p1] at heq; exact (hk_eq heq).elim
            · exact mem_unionM.mpr (Or.inr hzD)
    have ha0 := hmem_old a ha rfl; have hb0 := hmem_old b hb h1
    have hu0 := hmem_old u hu h2; have hv0 := hmem_old v hv h3
    rw [hval_old a ha0, hval_old b hb0] at h1
    rw [hval_old a ha0, hval_old u hu0] at h2
    rw [hval_old a ha0, hval_old v hv0] at h3
    exact hDist a b u v ha0 hb0 hu0 hv0 h1 h2 h3 hab huv hsd

private lemma unionM_mem_omegaM {j b : N} (hjω : j ∈ₘ omegaM N) (hbω : b ∈ₘ omegaM N) :
    j ∪ₘ b ∈ₘ omegaM N := by
  rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hjω) (isOrdinalM_mem omegaM_isOrdinal
    hbω) with hlt | heq | hgt
  · have : (j ∪ₘ b) = b := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim (fun h1 =>
    (isOrdinalM_mem omegaM_isOrdinal hbω).1 _ hlt z h1) id, Or.inr⟩
    rwa [this]
  · have : (j ∪ₘ b) = j := extM fun z => by
      rw [mem_unionM, heq]
      exact ⟨fun h => h.elim id id, Or.inl⟩
    rwa [this]
  · have : (j ∪ₘ b) = j := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h2 =>
    (isOrdinalM_mem omegaM_isOrdinal hjω).1 _ hgt z h2), Or.inl⟩
    rwa [this]

/-- **Richness 3-point extension over `(K, c)` + `(E, D, g)` (`extend_union_by_rich_triple`)**:
Given a valid stage `⟨K, c⟩`, countable Euclidean subfield `E ≥ K`, finite `(D, g)` on `E^dim \
  K^dim`,
an `E`-locus `L'`, a valid ball `B` for `L'`, and `j ∈ ω`: constructs a countable Euclidean
  extension
`E' ≥ E`, a fresh color `k ≥ j` with `(U ⬝ₘ k) = B` and `k ∉ ranM g`, and 3 distinct points
`p₁, p₂, p₃ ∈ (B ∩ L' ∩ (E')^dim) \ (K^dim ∪ D)` preserving Ball Constraint and Distinct Pairwise
  Distances! -/
lemma extend_union_by_rich_triple (F : CompleteOrderedFieldM N) {dim U K c E D g L' B j : N}
    (hdim : dim ∈ₘ omegaM N) (hStage : IsStageM F dim U (opairM K c))
    (hE : IsEuclidSubfieldM F E) (hEcnt : CardLeM E (omegaM N)) (hKE : K ⊆ₘ E)
    (hDfin : IsFiniteM D) (hDsubE : D ⊆ₘ funsM dim E) (hDdisj : ∀ y : N, y ∈ₘ D → ¬
      (y ∈ₘ funsM dim K))
    (hg_fn : IsFuncM g D (omegaM N))
    (hDist : DistinctOnM F dim (funsM dim K ∪ₘ D) (c ∪ₘ g))
    (hL' : IsLocusM F dim E L') (hVB : ValidBallM F dim L' B) (hjω : j ∈ₘ omegaM N) :
    ∃ E' k p₁ p₂ p₃ : N,
      IsEuclidSubfieldM F E' ∧ CardLeM E' (omegaM N) ∧ E ⊆ₘ E' ∧
      k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B ∧ ¬ (k ∈ₘ ranM g) ∧
      p₁ ∈ₘ funsM dim E' ∧ p₂ ∈ₘ funsM dim E' ∧ p₃ ∈ₘ funsM dim E' ∧
      ¬ (p₁ ∈ₘ funsM dim K) ∧ ¬ (p₂ ∈ₘ funsM dim K) ∧ ¬ (p₃ ∈ₘ funsM dim K) ∧
      ¬ (p₁ ∈ₘ D) ∧ ¬ (p₂ ∈ₘ D) ∧ ¬ (p₃ ∈ₘ D) ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      MemBallM F dim p₁ B ∧ MemBallM F dim p₂ B ∧ MemBallM F dim p₃ B ∧
      MemLocusM F dim p₁ L' ∧ MemLocusM F dim p₂ L' ∧ MemLocusM F dim p₃ L' ∧
      IsFuncM (insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g)))
        (insertM p₃ (insertM p₂ (insertM p₁ D))) (omegaM N) ∧
      DistinctOnM F dim (funsM dim K ∪ₘ insertM p₃ (insertM p₂ (insertM p₁ D)))
        (c ∪ₘ insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g))) := by
  have hSt := hStage
  simp only [IsStageM, fstM_opairM, sndM_opairM] at hSt
  rcases hSt with ⟨_, hK, _, hc_fn, hc_ball, hc_dist, hRich⟩
  -- 1. Find minimal `K`-locus `Lstar` containing `L'` via a generic point `p₀ ∈ B ∩ L'` over `E`!
  obtain ⟨p₀, _, hp₀L', hp₀notE, hp₀Hyp, hp₀Sph⟩ := exists_generic_pointM F hdim hE hEcnt hL'
    hVB.1 hVB.2.1
  have hliftE : ∀ z : N, z ∈ₘ funsM dim K → z ∈ₘ funsM dim E :=
    fun _ hz => mem_funsM_of_subset_range hKE hz
  have hp₀notK : ¬ (p₀ ∈ₘ funsM dim K) := fun h => hp₀notE (hliftE p₀ h)
  obtain ⟨Lstar, hLstar_is, hp₀Lstar, hLsHyp, hLsSph⟩ := exists_minLocusM F hdim hK (mem_funsM.mp
    hp₀L'.1) hp₀notK
  have hL'subLs : ∀ q : N, MemLocusM F dim q L' → MemLocusM F dim q Lstar :=
    generic_sub_locusM F hdim hK hE hKE hLstar_is hp₀Lstar hp₀Hyp hp₀Sph
  have hVBstar : ValidBallM F dim Lstar B := sub_locus_validBallM F hdim hE hK hL' hLstar_is
    hL'subLs hVB
  -- 2. Pick color `k ≥ max(j, b)` with `(U ⬝ₘ k) = B`, `k ∉ ranM g`, and 3 witnesses `q₁, q₂, q₃
  -- ∈ Lstar ∩ K^dim`!
  have hran_fin := isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hg_fn) hDfin
  obtain ⟨b, hbω, hb_bound⟩ := exists_bound_fin_omegaM hran_fin
  let j' := j ∪ₘ b
  have hj'ω : j' ∈ₘ omegaM N := unionM_mem_omegaM hjω hbω
  obtain ⟨k, hkω, hj'k, hUk, q₁, q₂, q₃, hq1K, hq2K, hq3K, hq12, hq13, hq23, hq1L, hq2L, hq3L,
    hcq1, hcq2, hcq3⟩ :=
    hRich Lstar B j' hLstar_is hVBstar hj'ω
  have hjk : j ⊆ₘ k := fun z hz => hj'k z (mem_unionM.mpr (Or.inl hz))
  have hknot : ¬ (k ∈ₘ ranM g) := fun hk => mem_irreflM k (hj'k k (mem_unionM.mpr (Or.inr
    (hb_bound k hk hkω))))
  -- 3. Sequentially pick 3 generic points `p₁, p₂, p₃ ∈ B ∩ L'` over `E ⊆ K₁ ⊆ K₂ ⊆ E'`!
  have hran_cnt : ∀ p : N, p ∈ₘ funsM dim F.R → CardLeM (ranM p) (omegaM N) ∧ ranM p ⊆ₘ F.R :=
    fun p hp => by
    have hfn := mem_funsM.mp hp
    have hle : CardLeM (ranM p) dim := cardLeM_ran_of_isFuncM hfn
    exact ⟨cardLeM_trans hle (cardLeM_of_subM (omegaM_isOrdinal.1 dim hdim)),
      fun y hy => by rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp
        (hfn.1 _ hiy)).2⟩
  have hlift : ∀ {A₁ A₂ : N}, A₁ ⊆ₘ A₂ → ∀ z : N, z ∈ₘ funsM dim A₁ → z ∈ₘ funsM dim A₂ :=
    fun hsub _ hz => mem_funsM_of_subset_range hsub hz
  -- Pick `p₁` generic over `E`:
  obtain ⟨p₁, hp1B, hp1L', hp1notE, hp1Hyp, hp1Sph⟩ := exists_generic_pointM F hdim hE hEcnt hL'
    hVB.1 hVB.2.1
  let K₁ := euclidClosureM F (E ∪ₘ ranM p₁)
  have hEK₁ : E ⊆ₘ K₁ := fun z hz => sub_euclidClosureM F _ z (mem_unionM.mpr (Or.inl hz))
  have hK₁_subR : E ∪ₘ ranM p₁ ⊆ₘ F.R := fun z hz => (mem_unionM.mp hz).elim (hE.1 z)
    ((hran_cnt p₁ hp1L'.1).2 z)
  have hK₁ : IsEuclidSubfieldM F K₁ := euclidClosureM_isEuclidSubfield F hK₁_subR
  have hK₁cnt : CardLeM K₁ (omegaM N) := cardLeM_euclidClosureM F hK₁_subR
    (cardLeM_union omega_isInfCardinal hEcnt (hran_cnt p₁ hp1L'.1).1)
  have hp1_in_K₁ : p₁ ∈ₘ funsM dim K₁ := mem_funsM_of_ran_subset hp1L'.1
    fun y hy => sub_euclidClosureM F _ y (mem_unionM.mpr (Or.inr hy))
  -- Pick `p₂` generic over `K₁`:
  obtain ⟨p₂, hp2B, hp2L', hp2notK₁, hp2Hyp, hp2Sph⟩ :=
    exists_generic_pointM F hdim hK₁ hK₁cnt (isLocusM_mono F hEK₁ hL') hVB.1 hVB.2.1
  let K₂ := euclidClosureM F (K₁ ∪ₘ ranM p₂)
  have hK₁K₂ : K₁ ⊆ₘ K₂ := fun z hz => sub_euclidClosureM F _ z (mem_unionM.mpr (Or.inl hz))
  have hK₂_subR : K₁ ∪ₘ ranM p₂ ⊆ₘ F.R := fun z hz => (mem_unionM.mp hz).elim (hK₁.1 z)
    ((hran_cnt p₂ hp2L'.1).2 z)
  have hK₂ : IsEuclidSubfieldM F K₂ := euclidClosureM_isEuclidSubfield F hK₂_subR
  have hK₂cnt : CardLeM K₂ (omegaM N) := cardLeM_euclidClosureM F hK₂_subR
    (cardLeM_union omega_isInfCardinal hK₁cnt (hran_cnt p₂ hp2L'.1).1)
  have hp2_in_K₂ : p₂ ∈ₘ funsM dim K₂ := mem_funsM_of_ran_subset hp2L'.1
    fun y hy => sub_euclidClosureM F _ y (mem_unionM.mpr (Or.inr hy))
  -- Pick `p₃` generic over `K₂`:
  obtain ⟨p₃, hp3B, hp3L', hp3notK₂, hp3Hyp, hp3Sph⟩ :=
    exists_generic_pointM F hdim hK₂ hK₂cnt (isLocusM_mono F (fun z hz => hK₁K₂ z (hEK₁ z hz))
      hL') hVB.1 hVB.2.1
  let E' := euclidClosureM F (K₂ ∪ₘ ranM p₃)
  have hK₂E' : K₂ ⊆ₘ E' := fun z hz => sub_euclidClosureM F _ z (mem_unionM.mpr (Or.inl hz))
  have hE'_subR : K₂ ∪ₘ ranM p₃ ⊆ₘ F.R := fun z hz => (mem_unionM.mp hz).elim (hK₂.1 z)
    ((hran_cnt p₃ hp3L'.1).2 z)
  have hE' : IsEuclidSubfieldM F E' := euclidClosureM_isEuclidSubfield F hE'_subR
  have hE'cnt : CardLeM E' (omegaM N) := cardLeM_euclidClosureM F hE'_subR
    (cardLeM_union omega_isInfCardinal hK₂cnt (hran_cnt p₃ hp3L'.1).1)
  have hp3_in_E' : p₃ ∈ₘ funsM dim E' := mem_funsM_of_ran_subset hp3L'.1
    fun y hy => sub_euclidClosureM F _ y (mem_unionM.mpr (Or.inr hy))
  have hEE' : E ⊆ₘ E' := fun z hz => hK₂E' z (hK₁K₂ z (hEK₁ z hz))
  have hKK₁ : K ⊆ₘ K₁ := fun z hz => hEK₁ z (hKE z hz)
  have hKK₂ : K ⊆ₘ K₂ := fun z hz => hK₁K₂ z (hKK₁ z hz)
  have hp1_notK : ¬ (p₁ ∈ₘ funsM dim K) := fun h => hp1notE (hlift hKE p₁ h)
  have hp2_notK : ¬ (p₂ ∈ₘ funsM dim K) := fun h => hp2notK₁ (hlift hKK₁ p₂ h)
  have hp3_notK : ¬ (p₃ ∈ₘ funsM dim K) := fun h => hp3notK₂ (hlift hKK₂ p₃ h)
  have hp1_notD : ¬ (p₁ ∈ₘ D) := fun h => hp1notE (hDsubE p₁ h)
  have hp2_notD : ¬ (p₂ ∈ₘ D) := fun h => hp2notK₁ (hlift hEK₁ p₂ (hDsubE p₂ h))
  have hp3_notD : ¬ (p₃ ∈ₘ D) := fun h => hp3notK₂ (hlift (fun z hz => hK₁K₂ z (hEK₁ z hz)) p₃
    (hDsubE p₃ h))
  have h12 : p₁ ≠ p₂ := fun h => hp2notK₁ (h ▸ hp1_in_K₁)
  have h13 : p₁ ≠ p₃ := fun h => hp3notK₂ (h ▸ hlift hK₁K₂ p₁ hp1_in_K₁)
  have h23 : p₂ ≠ p₃ := fun h => hp3notK₂ (h ▸ hp2_in_K₂)
  -- 4. Safety of `p₁` against `c⁻¹(k)` via `miracle_safetyM`!
  have hp1_LsHyp : ∀ w b : N, w ∈ₘ funsM dim K → b ∈ₘ K → dotM F dim w p₁ = b →
      ∀ q : N, MemLocusM F dim q Lstar → dotM F dim w q = b := fun w b hwK hbK hwp1 q hqLs =>
    hLsHyp w b hwK hbK (hp1Hyp w b (hlift hKE w hwK) (hKE b hbK) hwp1 p₀ hp₀L') q hqLs
  have hp1_LsSph : ∀ y R : N, y ∈ₘ funsM dim K → R ∈ₘ K → sqDistM F dim p₁ y = R →
      ∀ q : N, MemLocusM F dim q Lstar → sqDistM F dim q y = R := fun y R hyK hRK hsq1 q hqLs =>
    hLsSph y R hyK hRK (hp1Sph y R (hlift hKE y hyK) (hKE R hRK) hsq1 p₀ hp₀L') q hqLs
  have ⟨hS1_iso, hS1_sph⟩ := miracle_safetyM F hdim hK hc_dist (mem_funsM.mp hp1L'.1) hp1_notK
    hp1_LsHyp hp1_LsSph ⟨hq1K, hq1L, hcq1⟩ ⟨hq2K, hq2L, hcq2⟩ ⟨hq3K, hq3L, hcq3⟩ hq12 hq13 hq23
  -- 5. Prove distinct pairwise distances on `S₁ := c⁻¹(k) ∪ {p₁}`, then `S₂ := S₁ ∪ {p₂}`, then
  -- `S₃ := S₂ ∪ {p₃}`!
  have hCk_in_B : ∀ y : N, y ∈ₘ funsM dim K → (c ⬝ₘ y) = k → MemBallM F dim y B := fun y hyK hcy
    => by
    have := hc_ball y hyK; rwa [hcy, hUk] at this
  -- Step 5a: Distinct distances on `S₁ := {y | (y ∈ K^dim ∧ c y = k) ∨ y = p₁}`!
  let S₀ : N → Prop := fun y => y ∈ₘ funsM dim K ∧ (c ⬝ₘ y) = k
  let S₁ : N → Prop := fun y => S₀ y ∨ y = p₁
  have hS₀_dist : ∀ x y u v : N, S₀ x → S₀ y → S₀ u → S₀ v → x ≠ y → u ≠ v → sqDistM F dim x y =
    sqDistM F dim u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := fun x y u v hx hy hu hv hxy huv hsd =>
    hc_dist x y u v hx.1 hy.1 hu.1 hv.1 (hx.2.trans hy.2.symm) (hx.2.trans hu.2.symm)
      (hx.2.trans hv.2.symm) hxy huv hsd
  have hS₁_dist : ∀ x y u v : N, S₁ x → S₁ y → S₁ u → S₁ v → x ≠ y → u ≠ v → sqDistM F dim x y =
    sqDistM F dim u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
    generic_point_preserves_distances F hdim hL' hVB hE (subM_refl E) S₀
      (fun y hy => ⟨hlift hKE y hy.1, hCk_in_B y hy.1 hy.2⟩)
      hS₀_dist p₁ hp1L' hp1notE hp1Hyp hp1Sph (fun y z hy hz hyz => hS1_iso y z hy.1 hz.1 hy.2
        hz.2 hyz)
  -- Step 5b: Distinct distances on `S₂ := S₁ ∪ {p₂}`!
  let S₂ : N → Prop := fun y => S₁ y ∨ y = p₂
  have hS₁_in_K₁ : ∀ y : N, S₁ y → y ∈ₘ funsM dim K₁ ∧ MemBallM F dim y B := fun y hy => by
    rcases hy with h0 | rfl
    · exact ⟨hlift hKK₁ y h0.1, hCk_in_B y h0.1 h0.2⟩
    · exact ⟨hp1_in_K₁, hp1B⟩
  have hp2_iso : ∀ y z : N, S₁ y → S₁ z → y ≠ z → sqDistM F dim p₂ y ≠ sqDistM F dim p₂ z := by
    intro y z hy hz hyz hEq
    have hq := generic_point_reflects_isosceles F (L' := L') hdim hK₁ p₂ p₁ y z hp2L' hp1L'
      (hS₁_in_K₁ y hy).1 (hS₁_in_K₁ z hz).1 hp2Hyp hEq
    rcases hy with hy0 | hy1
    · rcases hz with hz0 | hz1
      · exact hS1_iso y z hy0.1 hz0.1 hy0.2 hz0.2 hyz hq
      · rw [hz1] at hq
        have h0 : sqDistElem F hdim p₁ y (mem_funsM.mp hp1L'.1) (funsM_sub_R hK.1 hy0.1) = 0 :=
          (ElemM.ext hq).trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp1L'.1)
            (mem_funsM.mp hp1L'.1)).mpr rfl)
        exact hyz (((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp1L'.1) (funsM_sub_R hK.1
          hy0.1)).mp h0).symm.trans hz1.symm)
    · rw [hy1] at hq
      have h0 : sqDistElem F hdim p₁ z (mem_funsM.mp hp1L'.1) (funsM_sub_R hK₁.1 (hS₁_in_K₁ z
        hz).1) = 0 :=
        (ElemM.ext hq).symm.trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp1L'.1)
          (mem_funsM.mp hp1L'.1)).mpr rfl)
      exact hyz (hy1.trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp1L'.1) (funsM_sub_R
        hK₁.1 (hS₁_in_K₁ z hz).1)).mp h0))
  have hS₂_dist : ∀ x y u v : N, S₂ x → S₂ y → S₂ u → S₂ v → x ≠ y → u ≠ v → sqDistM F dim x y =
    sqDistM F dim u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
    generic_point_preserves_distances F hdim hL' hVB hK₁ hEK₁ S₁ hS₁_in_K₁ hS₁_dist p₂ hp2L'
      hp2notK₁ hp2Hyp hp2Sph hp2_iso
  -- Step 5c: Distinct distances on `S₃ := S₂ ∪ {p₃}`!
  let S₃ : N → Prop := fun y => S₂ y ∨ y = p₃
  have hS₂_in_K₂ : ∀ y : N, S₂ y → y ∈ₘ funsM dim K₂ ∧ MemBallM F dim y B := fun y hy => by
    rcases hy with h1 | rfl
    · exact ⟨hlift hK₁K₂ y (hS₁_in_K₁ y h1).1, (hS₁_in_K₁ y h1).2⟩
    · exact ⟨hp2_in_K₂, hp2B⟩
  have hp3_iso : ∀ y z : N, S₂ y → S₂ z → y ≠ z → sqDistM F dim p₃ y ≠ sqDistM F dim p₃ z := by
    intro y z hy hz hyz hEq
    have hq := generic_point_reflects_isosceles F (L' := L') hdim hK₂ p₃ p₂ y z hp3L' hp2L'
      (hS₂_in_K₂ y hy).1 (hS₂_in_K₂ z hz).1 hp3Hyp hEq
    rcases hy with hy1 | hy2
    · rcases hz with hz1 | hz2
      · exact hp2_iso y z hy1 hz1 hyz hq
      · rw [hz2] at hq
        have h0 : sqDistElem F hdim p₂ y (mem_funsM.mp hp2L'.1) (funsM_sub_R hK₂.1 (hS₂_in_K₂ y
          (Or.inl hy1)).1) = 0 :=
          (ElemM.ext hq).trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp2L'.1)
            (mem_funsM.mp hp2L'.1)).mpr rfl)
        exact hyz (((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp2L'.1) (funsM_sub_R hK₂.1
          (hS₂_in_K₂ y (Or.inl hy1)).1)).mp h0).symm.trans hz2.symm)
    · rw [hy2] at hq
      have h0 : sqDistElem F hdim p₂ z (mem_funsM.mp hp2L'.1) (funsM_sub_R hK₂.1 (hS₂_in_K₂ z
        hz).1) = 0 :=
        (ElemM.ext hq).symm.trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp2L'.1)
          (mem_funsM.mp hp2L'.1)).mpr rfl)
      exact hyz (hy2.trans ((sqDistElem_eq_zero_iff F hdim (mem_funsM.mp hp2L'.1) (funsM_sub_R
        hK₂.1 (hS₂_in_K₂ z hz).1)).mp h0))
  have hS₃_dist : ∀ x y u v : N, S₃ x → S₃ y → S₃ u → S₃ v → x ≠ y → u ≠ v → sqDistM F dim x y =
    sqDistM F dim u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
    generic_point_preserves_distances F hdim hL' hVB hK₂ (fun z hz => hK₁K₂ z (hEK₁ z hz))
      S₂ hS₂_in_K₂ hS₂_dist p₃ hp3L' hp3notK₂ hp3Hyp hp3Sph hp3_iso
  obtain ⟨hg'_fn, hnew_dist⟩ :=
    extend_color_by_safe_triple F hdim hc_fn hg_fn hDdisj hDist hkω hknot h12 h13 h23
      hp1L'.1 hp2L'.1 hp3L'.1 hp1_notK hp2_notK hp3_notK hp1_notD hp2_notD hp3_notD hS₃_dist
  have hp1_in_E' : p₁ ∈ₘ funsM dim E' := hlift (fun z hz => hK₂E' z (hK₁K₂ z hz)) p₁ hp1_in_K₁
  have hp2_in_E' : p₂ ∈ₘ funsM dim E' := hlift hK₂E' p₂ hp2_in_K₂
  exact ⟨E', k, p₁, p₂, p₃, hE', hE'cnt, hEE', hkω, hjk, hUk, hknot,
    hp1_in_E', hp2_in_E', hp3_in_E', hp1_notK, hp2_notK, hp3_notK, hp1_notD, hp2_notD, hp3_notD,
    h12, h13, h23, hp1B, hp2B, hp3B, hp1L', hp2L', hp3L', hg'_fn, hnew_dist⟩

/-! ### 3. Union-of-Chain Euclidean Subfield & Successor Stage (`exists_succStageM`) -/

/-- The union of any nonempty chain of Euclidean subfields of `F.R` is a Euclidean subfield of
  `F.R`. -/
lemma isEuclidSubfieldM_sUnion_chain (F : CompleteOrderedFieldM N) {C : N}
    (hCne : ∃ A : N, A ∈ₘ C)
    (hChain : ∀ A B : N, A ∈ₘ C → B ∈ₘ C → A ⊆ₘ B ∨ B ⊆ₘ A)
    (hEuc : ∀ A : N, A ∈ₘ C → IsEuclidSubfieldM F A) :
    IsEuclidSubfieldM F (sUnionM C) := by
  rcases hCne with ⟨A₀, hA₀⟩
  refine ⟨fun x hx => ?_, mem_sUnionM.mpr ⟨A₀, hA₀, (hEuc A₀ hA₀).2.1⟩,
    mem_sUnionM.mpr ⟨A₀, hA₀, (hEuc A₀ hA₀).2.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩; exact (hEuc A hAC).1 x hxA
  · intro x y hx hy
    rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩; rcases mem_sUnionM.mp hy with ⟨B, hBC, hyB⟩
    rcases hChain A B hAC hBC with hAB | hBA
    · exact mem_sUnionM.mpr ⟨B, hBC, (hEuc B hBC).2.2.2.1 x y (hAB x hxA) hyB⟩
    · exact mem_sUnionM.mpr ⟨A, hAC, (hEuc A hAC).2.2.2.1 x y hxA (hBA y hyB)⟩
  · intro x y hx hy
    rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩; rcases mem_sUnionM.mp hy with ⟨B, hBC, hyB⟩
    rcases hChain A B hAC hBC with hAB | hBA
    · exact mem_sUnionM.mpr ⟨B, hBC, (hEuc B hBC).2.2.2.2.1 x y (hAB x hxA) hyB⟩
    · exact mem_sUnionM.mpr ⟨A, hAC, (hEuc A hAC).2.2.2.2.1 x y hxA (hBA y hyB)⟩
  · intro x hx
    rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩
    rcases (hEuc A hAC).2.2.2.2.2.1 x hxA with ⟨y, hyA, hxy⟩
    exact ⟨y, mem_sUnionM.mpr ⟨A, hAC, hyA⟩, hxy⟩
  · intro x hx hne
    rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩
    rcases (hEuc A hAC).2.2.2.2.2.2.1 x hxA hne with ⟨y, hyA, hxy⟩
    exact ⟨y, mem_sUnionM.mpr ⟨A, hAC, hyA⟩, hxy⟩
  · intro x hx hnn
    rcases mem_sUnionM.mp hx with ⟨A, hAC, hxA⟩
    rcases (hEuc A hAC).2.2.2.2.2.2.2 x hxA hnn with ⟨s, hsA, hsq⟩
    exact ⟨s, mem_sUnionM.mpr ⟨A, hAC, hsA⟩, hsq⟩

/-- Any nonempty countable set `A` admits a surjection `f : ω → A` repeating every element
for arbitrarily large indices `n ∈ ω`. -/
lemma exists_inf_surj_omegaM {A : N} (hA : CardLeM A (omegaM N)) (hAne : ∃ a : N, a ∈ₘ A) :
    ∃ f : N, IsFuncM f (omegaM N) A ∧
      ∀ a : N, a ∈ₘ A → ∀ j : N, j ∈ₘ omegaM N → ∃ n : N, n ∈ₘ omegaM N ∧ j ⊆ₘ n ∧ (f ⬝ₘ n) = a :=
        by
  obtain ⟨g, hg_fn, hg_surj⟩ := exists_surj_omegaM hA hAne
  rcases hessenberg_mul (omegaM N) omega_isInfCardinal with ⟨eInv, heInv_bij⟩
  have he_def : Def1 N (fun p => ∃ a b : N, opairM b a = p ∧ opairM a b ∈ₘ eInv) := by
    have h4 : Definable N (k := 4) (fun zs => opairM (zs 2) (zs 1) = zs 0 ∧ opairM (zs 1) (zs 2) =
      zs 3 ∧ zs 3 ∈ₘ eInv) :=
      (Definable.reindex (g := (![2, 1, 0] : Fin 3 → Fin 4)) defFn2_opairM).and
        ((Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
          (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const eInv)))
    exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨a, b, q, h1, h2, h3⟩; change opairM a b = q at h2; subst h2; exact ⟨a, b, h1, h3⟩
      · rintro ⟨a, b, h1, h3⟩; exact ⟨a, b, opairM a b, h1, rfl, h3⟩
  let e' := sepM (omegaM N ×ₘ (omegaM N ×ₘ omegaM N)) he_def
  have he'_fn : IsFuncM e' (omegaM N) (omegaM N ×ₘ omegaM N) := by
    refine ⟨fun p hp => (mem_sepM he_def).mp hp |>.1, fun k hk => ?_⟩
    rcases heInv_bij.2 k hk with ⟨ab, hab, heq⟩
    refine ⟨ab, hab, (mem_sepM he_def).mpr ⟨opairM_mem_prodM.mpr ⟨hk, hab⟩, ab, k, rfl,
      heq ▸ opairM_appM_mem heInv_bij.1.1 hab⟩,
      fun y hy => ?_⟩
    rcases ((mem_sepM he_def).mp hy).2 with ⟨a, b, hop, hmem⟩
    rcases opairM_inj hop with ⟨rfl, rfl⟩
    have ha_dom : a ∈ₘ omegaM N ×ₘ omegaM N := (opairM_mem_prodM.mp (heInv_bij.1.1.1 _ hmem)).1
    exact heInv_bij.1.2 a ha_dom ab hab ((appM_eq_of_mem heInv_bij.1.1 hmem).trans heq.symm)
  have he'_inv : ∀ ab : N, ab ∈ₘ omegaM N ×ₘ omegaM N → (e' ⬝ₘ (eInv ⬝ₘ ab)) = ab := fun ab hab =>
    appM_eq_of_mem he'_fn ((mem_sepM he_def).mpr ⟨opairM_mem_prodM.mpr ⟨appM_mem heInv_bij.1.1
      hab, hab⟩,
      ab, eInv ⬝ₘ ab, rfl, opairM_appM_mem heInv_bij.1.1 hab⟩)
  have hcomp_def : DefFn1 N (fun k => g ⬝ₘ fstM (e' ⬝ₘ k)) :=
    ((DefFn2.fix_left defFn2_appM e').comp defFn1_fstM).comp (DefFn2.fix_left defFn2_appM g)
  let f := mkFuncM (omegaM N) hcomp_def
  have hf_fn : IsFuncM f (omegaM N) A := mkFuncM_isFunc hcomp_def fun k hk =>
    appM_mem hg_fn (by
      rcases mem_prodM.mp (appM_mem he'_fn hk) with ⟨a, ha, _, _, hEq⟩
      rw [hEq, fstM_opairM]
      exact ha)
  refine ⟨f, hf_fn, fun a ha j hj => ?_⟩
  rcases hg_surj a ha with ⟨n, hn, hgn⟩
  have hex_t : ∃ t : N, t ∈ₘ omegaM N ∧ ¬ ((eInv ⬝ₘ opairM n t) ∈ₘ j) := by
    by_contra hall; push Not at hall
    have hfn_def : DefFn1 N (fun t => eInv ⬝ₘ opairM n t) :=
      (DefFn2.fix_left defFn2_opairM n).comp (DefFn2.fix_left defFn2_appM eInv)
    let h := mkFuncM (omegaM N) hfn_def
    have hh_fn : IsFuncM h (omegaM N) j := mkFuncM_isFunc hfn_def fun t ht => hall t ht
    have hh_inj : IsInjM h (omegaM N) j := ⟨hh_fn, fun t₁ ht₁ t₂ ht₂ hEq => by
      rw [mkFuncM_app' hh_fn ht₁, mkFuncM_app' hh_fn ht₂] at hEq
      have h1 := heInv_bij.1.2 (opairM n t₁) (opairM_mem_prodM.mpr ⟨hn, ht₁⟩)
        (opairM n t₂) (opairM_mem_prodM.mpr ⟨hn, ht₂⟩) hEq
      exact (opairM_inj h1).2⟩
    exact not_cardLeM_of_ord_lt omegaM_isCardinal hj ⟨h, hh_inj⟩
  rcases hex_t with ⟨t, ht, hnot⟩
  let k := eInv ⬝ₘ opairM n t
  have hk : k ∈ₘ omegaM N := appM_mem heInv_bij.1.1 (opairM_mem_prodM.mpr ⟨hn, ht⟩)
  have hjk : j ⊆ₘ k := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hj) (isOrdinalM_mem omegaM_isOrdinal
      hk) with hlt | heq | hgt
    · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 j hlt
    · rw [heq]; exact subM_refl k
    · exact (hnot hgt).elim
  refine ⟨k, hk, hjk, ?_⟩
  rw [mkFuncM_app' hf_fn hk, he'_inv (opairM n t) (opairM_mem_prodM.mpr ⟨hn, ht⟩), fstM_opairM, hgn]

/-- For any ordinal `α`, `sUnionM (succOrdM α) = α`. -/
lemma sUnionM_succOrdM {α : N} (hα : IsOrdinalM α) : sUnionM (succOrdM α) = α := extM fun z => by
  rw [mem_sUnionM]
  constructor
  · rintro ⟨x, hx, hzx⟩
    rcases mem_succOrdM.mp hx with rfl | hxα
    · exact hzx
    · exact hα.1 x hxα z hzx
  · intro hz; exact ⟨α, mem_succOrdM.mpr (Or.inl rfl), hz⟩

private noncomputable def getE (s : N) : N := fstM (fstM s)
private noncomputable def getD (s : N) : N := fstM (sndM (fstM s))
private noncomputable def getG (s : N) : N := sndM (sndM (fstM s))
private noncomputable def getPts (s : N) : N := fstM (sndM s)
private noncomputable def getLoc (s : N) : N := sndM (sndM s)

private noncomputable def successorRequests (F : CompleteOrderedFieldM N) (dim : N) : N :=
  (omegaM N ×ₘ omegaM N) ×ₘ (RatBallSetM F dim ×ₘ omegaM N)

private noncomputable def successorAmbient (F : CompleteOrderedFieldM N) (dim : N) : N :=
  (powersetM F.R ×ₘ (finSubM (funsM dim F.R) ×ₘ powersetM (funsM dim F.R ×ₘ omegaM
    N))) ×ₘ
    (powersetM (omegaM N ×ₘ funsM dim F.R) ×ₘ powersetM (omegaM N ×ₘ LocusAmbientM dim F.R))

private def IsSuccessorState (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r s : N) : Prop :=
  let Kdim := funsM dim K
  s = opairM (opairM (getE s) (opairM (getD s) (getG s))) (opairM (getPts s) (getLoc s)) ∧
  IsEuclidSubfieldM F (getE s) ∧ CardLeM (getE s) (omegaM N) ∧ K ⊆ₘ getE s ∧ r ∈ₘ getE s ∧
  IsFiniteM (getD s) ∧ getD s ⊆ₘ funsM dim (getE s) ∧ (∀ y : N, y ∈ₘ getD s → ¬ (y ∈ₘ Kdim)) ∧
  IsFuncM (getG s) (getD s) (omegaM N) ∧
  (∀ y : N, y ∈ₘ getD s → MemBallM F dim y (U ⬝ₘ (getG s ⬝ₘ y))) ∧
  DistinctOnM F dim (Kdim ∪ₘ getD s) (c ∪ₘ getG s) ∧
  IsFuncM (getPts s) (omegaM N) (funsM dim (getE s)) ∧
  (∀ y : N, y ∈ₘ funsM dim (getE s) → ∃ i : N, i ∈ₘ omegaM N ∧ (getPts s ⬝ₘ i) = y) ∧
  IsFuncM (getLoc s) (omegaM N) (LocusSetM F hdim (getE s)) ∧
  (∀ L : N, IsLocusM F dim (getE s) L → ∃ i : N, i ∈ₘ omegaM N ∧ (getLoc s ⬝ₘ i) = L)

private lemma def1_isSuccessorState (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r : N)
    (hKdim_subR : funsM dim K ⊆ₘ funsM dim F.R) :
    Def1 N (IsSuccessorState F hdim U K c r) := by
  let Kdim := funsM dim K
  have hBall := def3_mem_assigned_ball F hdim U
  have hSurj : Def2 N (fun f A => ∀ y : N, y ∈ₘ A → ∃ i : N, i ∈ₘ omegaM N ∧ (f ⬝ₘ i) = y) := by
    have h4 : Definable N (k := 4) (fun zs => zs 3 ∈ₘ omegaM N ∧ (zs 0 ⬝ₘ zs 3) = zs 2) :=
      (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM N))).and
        (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM)
    exact Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Definable.ex h4))
  have hLocFn : Def2 N (fun eLoc E => IsFuncM eLoc (omegaM N) (LocusSetM F hdim E)) := by
    have h3 : Definable N (k := 3) (fun zs =>
        -- 0=eLoc, 1=E, 2=p
        (zs 2 ∈ₘ zs 0 → ∃ i L : N, opairM i L = zs 2 ∧ i ∈ₘ omegaM N ∧ IsLocusM F dim (zs 1) L) ∧
        (zs 2 ∈ₘ omegaM N → ∃ L : N, IsLocusM F dim (zs 1) L ∧ opairM (zs 2) L ∈ₘ zs 0 ∧
          ∀ L' : N, opairM (zs 2) L' ∈ₘ zs 0 → L' = L)) := by
      have hP1 : Definable N (k := 3) (fun zs => zs 2 ∈ₘ zs 0 → ∃ i L : N, opairM i L = zs 2 ∧
        i ∈ₘ omegaM N ∧ IsLocusM F dim (zs 1) L) :=
        (Definable.reindex (g := (![2, 0] : Fin 2 → Fin 3)) Def2.mem).imp
          (Definable.ex (Definable.ex
            ((Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) defFn2_opairM).and
              ((Definable.reindex (g := (![3] : Fin 1 → Fin 5)) (Def1.mem_const (omegaM N))).and
                (Definable.reindex (g := (![1, 4] : Fin 2 → Fin 5)) (def2_isLocusM F hdim))))))
      have hMemOp : Def3 N (fun eLoc i L => opairM i L ∈ₘ eLoc) := by
        have h4 : Definable N (k := 4) (fun ws => opairM (ws 1) (ws 2) = ws 3 ∧ ws 3 ∈ₘ ws 0) :=
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) defFn2_opairM).and
            (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)
        exact (Definable.ex h4).iff_of_equiv fun xs =>
          ⟨fun ⟨p, h1, h2⟩ => by change opairM (xs 1) (xs 2) = p at h1; exact h1 ▸ h2,
           fun h => ⟨opairM (xs 1) (xs 2), rfl, h⟩⟩
      have hP2 : Definable N (k := 3) (fun zs => zs 2 ∈ₘ omegaM N → ∃ L : N, IsLocusM F dim
        (zs 1) L ∧ opairM (zs 2) L ∈ₘ zs 0 ∧
          ∀ L' : N, opairM (zs 2) L' ∈ₘ zs 0 → L' = L) :=
        (Definable.reindex (g := (![2] : Fin 1 → Fin 3)) (Def1.mem_const (omegaM N))).imp
          (Definable.ex
            ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) (def2_isLocusM F hdim)).and
              ((Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) hMemOp).and
                (Definable.all ((Definable.reindex (g := (![0, 2, 4] : Fin 3 → Fin 5)) hMemOp).imp
                  (Definable.reindex (g := (![4, 3] : Fin 2 → Fin 5)) Def2.eq))))))
      exact hP1.and hP2
    exact (Definable.all h3).iff_of_equiv fun xs => by
      constructor
      · intro h
        refine ⟨fun p hp => ?_, fun i hi => ?_⟩
        · rcases (h p).1 hp with ⟨i, L, hop, hi, hL⟩
          change opairM i L = p at hop
          rw [← hop]; exact opairM_mem_prodM.mpr ⟨hi, (mem_locusSetM F hdim).mpr hL⟩
        · rcases (h i).2 hi with ⟨L, hL, hmem, huniq⟩
          exact ⟨L, (mem_locusSetM F hdim).mpr hL, hmem, huniq⟩
      · intro hfn z
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases mem_prodM.mp (hfn.1 z hz) with ⟨i, hi, L, hL, rfl⟩
          exact ⟨i, L, rfl, hi, (mem_locusSetM F hdim).mp hL⟩
        · rcases hfn.2 z hz with ⟨L, hL, hmem, huniq⟩
          exact ⟨L, (mem_locusSetM F hdim).mp hL, hmem, huniq⟩
  have hLocSurj : Def2 N (fun eLoc E => ∀ L : N, IsLocusM F dim E L → ∃ i : N, i ∈ₘ omegaM N ∧
    (eLoc ⬝ₘ i) = L) := by
    have h4 : Definable N (k := 4) (fun zs => zs 3 ∈ₘ omegaM N ∧ (zs 0 ⬝ₘ zs 3) = zs 2) :=
      (Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.mem_const (omegaM N))).and
        (Definable.reindex (g := (![0, 3, 2] : Fin 3 → Fin 4)) defFn2_appM)
    exact Def2.all_of_def3 ((Def3.of_def2_12 (def2_isLocusM F hdim)).imp (Definable.ex h4))
  have hDisj : Def1 N (fun D => ∀ y : N, y ∈ₘ D → ¬ (y ∈ₘ Kdim)) :=
    Def1.all_of_def2 (Def2.mem.swap.imp (Def2.of_def1_right (Def1.mem_const Kdim).not))
  have hBig : Definable N (k := 9) (fun zs =>
      -- 0=s, 1=E, 2=D, 3=g, 4=ePts, 5=eLoc, 6=Edim, 7=KD, 8=cg
      (∃ p1 p2 p3 : N, opairM (zs 2) (zs 3) = p1 ∧ opairM (zs 1) p1 = p2 ∧ opairM (zs 4) (zs 5)
        = p3 ∧ opairM p2 p3 = zs 0) ∧
      funsM dim (zs 1) = zs 6 ∧ (Kdim ∪ₘ zs 2) = zs 7 ∧ (c ∪ₘ zs 3) = zs 8 ∧
      IsEuclidSubfieldM F (zs 1) ∧ CardLeM (zs 1) (omegaM N) ∧ K ⊆ₘ zs 1 ∧ r ∈ₘ zs 1 ∧
      zs 2 ∈ₘ finSubM (funsM dim F.R) ∧ zs 2 ⊆ₘ zs 6 ∧ (∀ y : N, y ∈ₘ zs 2 → ¬ (y ∈ₘ Kdim)) ∧
      IsFuncM (zs 3) (zs 2) (omegaM N) ∧
      (∀ y : N, y ∈ₘ zs 2 → MemBallM F dim y (U ⬝ₘ (zs 3 ⬝ₘ y))) ∧
      (zs 7 ⊆ₘ funsM dim F.R ∧ DistinctOnM F dim (zs 7) (zs 8)) ∧
      IsFuncM (zs 4) (omegaM N) (zs 6) ∧
      (∀ y : N, y ∈ₘ zs 6 → ∃ i : N, i ∈ₘ omegaM N ∧ (zs 4 ⬝ₘ i) = y) ∧
      IsFuncM (zs 5) (omegaM N) (LocusSetM F hdim (zs 1)) ∧
      (∀ L : N, IsLocusM F dim (zs 1) L → ∃ i : N, i ∈ₘ omegaM N ∧ (zs 5 ⬝ₘ i) = L)) := by
    have hPack : Definable N (k := 9) (fun zs =>
        ∃ p1 p2 p3 : N, opairM (zs 2) (zs 3) = p1 ∧ opairM (zs 1) p1 = p2 ∧ opairM (zs 4) (zs 5)
          = p3 ∧ opairM p2 p3 = zs 0) :=
      Definable.ex (Definable.ex (Definable.ex
        ((Definable.reindex (g := (![2, 3, 9] : Fin 3 → Fin 12)) defFn2_opairM).and
          ((Definable.reindex (g := (![1, 9, 10] : Fin 3 → Fin 12)) defFn2_opairM).and
            ((Definable.reindex (g := (![4, 5, 11] : Fin 3 → Fin 12)) defFn2_opairM).and
              (Definable.reindex (g := (![10, 11, 0] : Fin 3 → Fin 12)) defFn2_opairM))))))
    have hPtsFn : Def2 N (fun ePts Edim => IsFuncM ePts (omegaM N) Edim) :=
      Definable.fix_last (omegaM N) (Definable.reindex (g := (![0, 2, 1] : Fin 3 →
        Fin 3)) def3_isFuncM)
    exact hPack.and
      ((Definable.reindex (g := (![1, 6] : Fin 2 → Fin 9)) (DefFn2.fix_left defFn2_funsM dim)).and
        ((Definable.reindex (g := (![2, 7] : Fin 2 → Fin 9)) (DefFn2.fix_left defFn2_unionM
          Kdim)).and
          ((Definable.reindex (g := (![3, 8] : Fin 2 → Fin 9)) (DefFn2.fix_left defFn2_unionM
            c)).and
            ((Definable.reindex (g := (![1] : Fin 1 → Fin 9)) (def1_isEuclidSubfieldM F)).and
              ((Definable.reindex (g := (![1] : Fin 1 → Fin 9)) (Def1.of_def2_right
                (omegaM N) def2_cardLeM)).and
                ((Definable.reindex (g := (![1] : Fin 1 → Fin 9)) (Def1.of_def2_left K
                  def2_subM)).and
                  ((Definable.reindex (g := (![1] : Fin 1 → Fin 9)) (Def1.const_mem r)).and
                    ((Definable.reindex (g := (![2] : Fin 1 → Fin 9)) (Def1.mem_const (finSubM
                      (funsM dim F.R)))).and
                      ((Definable.reindex (g := (![2, 6] : Fin 2 → Fin 9)) def2_subM).and
                        ((Definable.reindex (g := (![2] : Fin 1 → Fin 9)) hDisj).and
                          ((Definable.reindex (g := (![3, 2] : Fin 2 → Fin 9))
                            (Def2.of_def3_third (omegaM N) def3_isFuncM)).and
                            ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 9))
                              (Def2.all_of_def3 hBall)).and
                              ((Definable.reindex (g := (![7, 8] : Fin 2 → Fin 9))
                                (def2_distinctOnM F hdim)).and
                                ((Definable.reindex (g := (![4, 6] : Fin 2 → Fin 9)) hPtsFn).and
                                  ((Definable.reindex (g := (![4, 6] : Fin 2 → Fin 9)) hSurj).and
                                    ((Definable.reindex (g := (![5, 1] : Fin 2 →
                                      Fin 9)) hLocFn).and
                                      (Definable.reindex (g := (![5, 1] : Fin 2 →
                                        Fin 9)) hLocSurj)))))))))))))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    (Definable.ex (Definable.ex hBig)))))))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨E, D, g, ePts, eLoc, Edim, KD, cg, ⟨p1, p2, p3, hp1, hp2, hp3, hp4⟩,
        hEd, hKD, hcg, hE, hEc, hKE', hrE, hDf, hDE, hDd, hg, hB, ⟨_, hDt⟩, hPf, hPs, hLf, hLs⟩
      change opairM D g = p1 at hp1; change opairM E p1 = p2 at hp2; change opairM ePts eLoc =
        p3 at hp3; change opairM p2 p3 = xs 0 at hp4
      change funsM dim E = Edim at hEd; change (Kdim ∪ₘ D) = KD at hKD; change (c ∪ₘ g) =
        cg at hcg
      subst hp1; subst hp2; subst hp3; subst hEd; subst hKD; subst hcg
      have h1 : getE (xs 0) = E := by dsimp only [getE]; rw [← hp4, fstM_opairM, fstM_opairM]
      have h2 : getD (xs 0) = D := by dsimp only [getD]; rw [← hp4, fstM_opairM, sndM_opairM,
        fstM_opairM]
      have h3 : getG (xs 0) = g := by dsimp only [getG]; rw [← hp4, fstM_opairM, sndM_opairM,
        sndM_opairM]
      have h4 : getPts (xs 0) = ePts := by dsimp only [getPts]; rw [← hp4, sndM_opairM,
        fstM_opairM]
      have h5 : getLoc (xs 0) = eLoc := by dsimp only [getLoc]; rw [← hp4, sndM_opairM,
        sndM_opairM]
      dsimp only [IsSuccessorState]; rw [h1, h2, h3, h4, h5]
      exact ⟨hp4.symm, hE, hEc, hKE', hrE, (mem_finSubM.mp hDf).2, hDE, hDd, hg, hB, hDt, hPf,
        hPs, hLf, hLs⟩
    · rintro ⟨heq, hE, hEc, hKE', hrE, hDf, hDE, hDd, hg, hB, hDt, hPf, hPs, hLf, hLs⟩
      have hDsubR : getD (xs 0) ⊆ₘ funsM dim F.R := fun z hz => mem_funsM.mpr (funsM_sub_R hE.1
        (hDE z hz))
      have hKDsubR : Kdim ∪ₘ getD (xs 0) ⊆ₘ funsM dim F.R := fun z hz => (mem_unionM.mp hz).elim
        (hKdim_subR z) (hDsubR z)
      exact ⟨getE (xs 0), getD (xs 0), getG (xs 0), getPts (xs 0), getLoc (xs 0),
        funsM dim (getE (xs 0)), Kdim ∪ₘ getD (xs 0), c ∪ₘ getG (xs 0),
        ⟨_, _, _, rfl, rfl, rfl, heq.symm⟩, rfl, rfl, rfl, hE, hEc, hKE', hrE,
        mem_finSubM.mpr ⟨hDsubR, hDf⟩, hDE, hDd, hg, hB, ⟨hKDsubR, hDt⟩, hPf, hPs, hLf, hLs⟩

private lemma successorState_mem_ambient (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) {U K c r s : N}
    (hs : IsSuccessorState F hdim U K c r s) : s ∈ₘ successorAmbient F dim := by
  rcases hs with ⟨heq, hE, _, _, _, hDf, hDE, _, hg, _, _, hPf, _, hLf, _⟩
  have hDsubR : getD s ⊆ₘ funsM dim F.R := fun z hz => mem_funsM.mpr (funsM_sub_R hE.1 (hDE z hz))
  rw [heq]
  refine opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hE.1,
    opairM_mem_prodM.mpr ⟨mem_finSubM.mpr ⟨hDsubR, hDf⟩, mem_powersetM.mpr fun p hp => by
      rcases mem_prodM.mp (hg.1 p hp) with ⟨a, ha, k, hk, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hDsubR a ha, hk⟩⟩⟩,
    opairM_mem_prodM.mpr ⟨mem_powersetM.mpr fun p hp => by
      rcases mem_prodM.mp (hPf.1 p hp) with ⟨i, hi, y, hy, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hi, mem_funsM.mpr (funsM_sub_R hE.1 hy)⟩,
      mem_powersetM.mpr fun p hp => by
        rcases mem_prodM.mp (hLf.1 p hp) with ⟨i, hi, L, hL, rfl⟩
        have hL_R : L ∈ₘ LocusSetM F hdim F.R := (mem_locusSetM F hdim).mpr (isLocusM_mono F
          hE.1 ((mem_locusSetM F hdim).mp hL))
        exact opairM_mem_prodM.mpr ⟨hi, ((mem_sepM _).mp hL_R).1⟩⟩⟩

private noncomputable def successorReferenceState (dec f : N) : N := by
  classical
  exact if fstM (fstM (dec ⬝ₘ sUnionM (domM f))) ∈ₘ domM f then
      f ⬝ₘ fstM (fstM (dec ⬝ₘ sUnionM (domM f)))
    else f ⬝ₘ sUnionM (domM f)

private def successorColoringStep (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r dec f st' : N) : Prop :=
  let IsSuccState := IsSuccessorState F hdim U K c r
  let stMOf := successorReferenceState dec
  let Kdim := funsM dim K
  let n := domM f
  let n' := sUnionM n
  let st_prev := f ⬝ₘ n'
  let req := dec ⬝ₘ n'
  let i := sndM (fstM req)
  let B := fstM (sndM req)
  let j := sndM (sndM req)
  let st_m := stMOf f
  let x := getPts st_m ⬝ₘ i
  let L' := getLoc st_m ⬝ₘ i
  IsSuccState st' ∧
  getE st_prev ⊆ₘ getE st' ∧ getD st_prev ⊆ₘ getD st' ∧ getG st_prev ⊆ₘ getG st' ∧
  x ∈ₘ Kdim ∪ₘ getD st' ∧
  ((getE st' ⊆ₘ F.R ∧ IsLocusM F dim (getE st') L' ∧ ValidBallM F dim L' B) →
    ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B ∧
      ∃ p₁ p₂ p₃ : N,
        p₁ ∈ₘ Kdim ∪ₘ getD st' ∧ p₂ ∈ₘ Kdim ∪ₘ getD st' ∧ p₃ ∈ₘ Kdim ∪ₘ getD st' ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        (getE st' ⊆ₘ F.R ∧ IsLocusM F dim (getE st') L' ∧ MemLocusM F dim p₁ L') ∧
        (getE st' ⊆ₘ F.R ∧ IsLocusM F dim (getE st') L' ∧ MemLocusM F dim p₂ L') ∧
        (getE st' ⊆ₘ F.R ∧ IsLocusM F dim (getE st') L' ∧ MemLocusM F dim p₃ L') ∧
        ((c ∪ₘ getG st') ⬝ₘ p₁) = k ∧ ((c ∪ₘ getG st') ⬝ₘ p₂) = k ∧ ((c ∪ₘ getG st') ⬝ₘ p₃) = k)

lemma defFn1_previousState :
    DefFn1 N (fun f : N => f ⬝ₘ sUnionM (domM f)) := by
  have h3 : Definable N (k := 3) (fun zs => sUnionM (domM (zs 0)) = zs 2 ∧ (zs 0 ⬝ₘ zs 2) =
    zs 1) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) (defFn1_domM.comp defFn1_sUnionM)).and
      (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)
  exact (Definable.ex h3).iff_of_equiv fun xs =>
    ⟨fun ⟨u, h1, h2⟩ => by
      dsimp only
      change sUnionM (domM (xs 0)) = u at h1
      change (xs 0 ⬝ₘ u) = xs 1 at h2
      rwa [h1],
     fun h => ⟨_, rfl, h⟩⟩

private lemma defFn1_successorReferenceState (dec : N) :
    DefFn1 N (successorReferenceState dec) := by
  have hStPrev_def := defFn1_previousState (N := N)
  have hM_def : DefFn1 N (fun f => fstM (fstM (dec ⬝ₘ sUnionM (domM f)))) :=
    (((defFn1_domM.comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_appM dec)).comp
      defFn1_fstM).comp defFn1_fstM
  have hMinDom : Def1 N (fun f => fstM (fstM (dec ⬝ₘ sUnionM (domM f))) ∈ₘ domM f) := by
    have h3 : Definable N (k := 3) (fun zs => fstM (fstM (dec ⬝ₘ sUnionM (domM (zs 0)))) = zs 1
      ∧ domM (zs 0) = zs 2 ∧ zs 1 ∈ₘ zs 2) :=
      (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 3)) hM_def).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) defFn1_domM).and
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) Def2.mem))
    exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs =>
      ⟨fun ⟨m, n, h1, h2, h3⟩ => by
        change fstM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = m at h1
        change domM (xs 0) = n at h2
        subst h1
        subst h2
        exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
  have hFm_def : DefFn1 N (fun f => f ⬝ₘ fstM (fstM (dec ⬝ₘ sUnionM (domM f)))) := by
    have h3 : Definable N (k := 3) (fun zs => fstM (fstM (dec ⬝ₘ sUnionM (domM (zs 0)))) = zs 2
      ∧ (zs 0 ⬝ₘ zs 2) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) hM_def).and
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_appM)
    exact (Definable.ex h3).iff_of_equiv fun xs =>
      ⟨fun ⟨u, h1, h2⟩ => by
        change fstM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = u at h1
        change (xs 0 ⬝ₘ u) = xs 1 at h2
        change (xs 0 ⬝ₘ fstM (fstM (dec ⬝ₘ sUnionM (domM (xs 0))))) = xs 1
        rw [h1]
        exact h2,
       fun h => ⟨_, rfl, h⟩⟩
  exact
    (((Def2.of_def1_left hMinDom).and hFm_def).or ((Def2.of_def1_left hMinDom.not).and
      hStPrev_def)).iff_of_equiv fun f y => by
      classical
      dsimp only [successorReferenceState]
      by_cases h : fstM (fstM (dec ⬝ₘ sUnionM (domM f))) ∈ₘ domM f <;> simp [h]

private lemma def2_successorColoringStep (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r dec : N)
    (hKdim_subR : funsM dim K ⊆ₘ funsM dim F.R) :
    Def2 N (successorColoringStep F hdim U K c r dec) := by
  let stMOf := successorReferenceState dec
  let Kdim := funsM dim K
  let IsSuccState := IsSuccessorState F hdim U K c r
  have hIsSuccState_def := def1_isSuccessorState F hdim U K c r hKdim_subR
  have hStPrev_def := defFn1_previousState (N := N)
  have hStM_def := defFn1_successorReferenceState dec
  have hI_def : DefFn1 N (fun f => sndM (fstM (dec ⬝ₘ sUnionM (domM f)))) :=
    (((defFn1_domM.comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_appM dec)).comp
      defFn1_fstM).comp defFn1_sndM
  have hB_def : DefFn1 N (fun f => fstM (sndM (dec ⬝ₘ sUnionM (domM f)))) :=
    (((defFn1_domM.comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_appM dec)).comp
      defFn1_sndM).comp defFn1_fstM
  have hJ_def : DefFn1 N (fun f => sndM (sndM (dec ⬝ₘ sUnionM (domM f)))) :=
    (((defFn1_domM.comp defFn1_sUnionM).comp (DefFn2.fix_left defFn2_appM dec)).comp
      defFn1_sndM).comp defFn1_sndM
  have hX_def : DefFn1 N (fun f => getPts (stMOf f) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM f)))) :=
    by
    have h4 : Definable N (k := 4) (fun zs =>
        getPts (stMOf (zs 0)) = zs 2 ∧ sndM (fstM (dec ⬝ₘ sUnionM (domM (zs 0)))) = zs 3 ∧
          (zs 2 ⬝ₘ zs 3) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) ((hStM_def.comp defFn1_sndM).comp
        defFn1_fstM)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hI_def).and
          (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_appM))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1, h2, h3⟩ => by
        dsimp only
        change getPts (stMOf (xs 0)) = a at h1
        change sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = b at h2
        change (a ⬝ₘ b) = xs 1 at h3
        rw [h1, h2]; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
  have hL'_def : DefFn1 N (fun f => getLoc (stMOf f) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM
    (domM f)))) := by
    have h4 : Definable N (k := 4) (fun zs =>
        getLoc (stMOf (zs 0)) = zs 2 ∧ sndM (fstM (dec ⬝ₘ sUnionM (domM (zs 0)))) = zs 3 ∧
          (zs 2 ⬝ₘ zs 3) = zs 1) :=
      (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) ((hStM_def.comp defFn1_sndM).comp
        defFn1_sndM)).and
        ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hI_def).and
          (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_appM))
    exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
      ⟨fun ⟨a, b, h1, h2, h3⟩ => by
        dsimp only
        change getLoc (stMOf (xs 0)) = a at h1
        change sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = b at h2
        change (a ⬝ₘ b) = xs 1 at h3
        rw [h1, h2]; exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩
  have hGetE : DefFn1 N getE := defFn1_fstM.comp defFn1_fstM
  have hGetD : DefFn1 N getD := (defFn1_fstM.comp defFn1_sndM).comp defFn1_fstM
  have hGetG : DefFn1 N getG := (defFn1_fstM.comp defFn1_sndM).comp defFn1_sndM
  have hRichPart : Definable N (k := 6) (fun zs =>
      -- 0=E', 1=KD', 2=cg', 3=L', 4=B, 5=j
      (zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 3) ∧ ValidBallM F dim (zs 3) (zs 4)) →
      ∃ k p₁ p₂ p₃ : N,
        k ∈ₘ omegaM N ∧ zs 5 ⊆ₘ k ∧ (U ⬝ₘ k) = zs 4 ∧
        p₁ ∈ₘ zs 1 ∧ p₂ ∈ₘ zs 1 ∧ p₃ ∈ₘ zs 1 ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        (zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 3) ∧ MemLocusM F dim p₁ (zs 3)) ∧
        (zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 3) ∧ MemLocusM F dim p₂ (zs 3)) ∧
        (zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 3) ∧ MemLocusM F dim p₃ (zs 3)) ∧
        (zs 2 ⬝ₘ p₁) = k ∧ (zs 2 ⬝ₘ p₂) = k ∧ (zs 2 ⬝ₘ p₃) = k) := by
    have hWit : Definable N (k := 10) (fun ws =>
        ws 6 ∈ₘ omegaM N ∧ ws 5 ⊆ₘ ws 6 ∧ (U ⬝ₘ ws 6) = ws 4 ∧
        ws 7 ∈ₘ ws 1 ∧ ws 8 ∈ₘ ws 1 ∧ ws 9 ∈ₘ ws 1 ∧
        ws 7 ≠ ws 8 ∧ ws 7 ≠ ws 9 ∧ ws 8 ≠ ws 9 ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 7) (ws 3)) ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 8) (ws 3)) ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 9) (ws 3)) ∧
        (ws 2 ⬝ₘ ws 7) = ws 6 ∧ (ws 2 ⬝ₘ ws 8) = ws 6 ∧ (ws 2 ⬝ₘ ws 9) = ws 6) :=
      (Definable.reindex (g := (![6] : Fin 1 → Fin 10)) (Def1.mem_const (omegaM N))).and
        ((Definable.reindex (g := (![5, 6] : Fin 2 → Fin 10)) def2_subM).and
          ((Definable.reindex (g := (![6, 4] : Fin 2 → Fin 10)) (DefFn2.fix_left defFn2_appM
            U)).and
            ((Definable.reindex (g := (![7, 1] : Fin 2 → Fin 10)) Def2.mem).and
              ((Definable.reindex (g := (![8, 1] : Fin 2 → Fin 10)) Def2.mem).and
                ((Definable.reindex (g := (![9, 1] : Fin 2 → Fin 10)) Def2.mem).and
                  ((Definable.reindex (g := (![7, 8] : Fin 2 → Fin 10)) Def2.eq.not).and
                    ((Definable.reindex (g := (![7, 9] : Fin 2 → Fin 10)) Def2.eq.not).and
                      ((Definable.reindex (g := (![8, 9] : Fin 2 → Fin 10)) Def2.eq.not).and
                        ((Definable.reindex (g := (![0, 7, 3] : Fin 3 → Fin 10))
                          (def3_isLocus_memLocusM F hdim)).and
                          ((Definable.reindex (g := (![0, 8, 3] : Fin 3 → Fin 10))
                            (def3_isLocus_memLocusM F hdim)).and
                            ((Definable.reindex (g := (![0, 9, 3] : Fin 3 → Fin 10))
                              (def3_isLocus_memLocusM F hdim)).and
                              ((Definable.reindex (g := (![2, 7, 6] : Fin 3 →
                                Fin 10)) defFn2_appM).and
                                ((Definable.reindex (g := (![2, 8, 6] : Fin 3 →
                                  Fin 10)) defFn2_appM).and
                                  (Definable.reindex (g := (![2, 9, 6] : Fin 3 →
                                    Fin 10)) defFn2_appM))))))))))))))
    exact (Definable.reindex (g := (![0, 3, 4] : Fin 3 → Fin 6)) (def3_isLocus_validBallM F
      hdim)).imp
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex hWit))))
  -- Combine into `k = 14`: 0=f, 1=st', 2=E_prev, 3=D_prev, 4=G_prev, 5=E', 6=D', 7=G', 8=KD',
  -- 9=cg', 10=x, 11=L', 12=B, 13=j
  have hBig : Definable N (k := 14) (fun zs =>
      getE (zs 0 ⬝ₘ sUnionM (domM (zs 0))) = zs 2 ∧ getD (zs 0 ⬝ₘ sUnionM (domM (zs 0))) = zs 3 ∧
      getG (zs 0 ⬝ₘ sUnionM (domM (zs 0))) = zs 4 ∧ getE (zs 1) = zs 5 ∧ getD (zs 1) = zs 6 ∧
        getG (zs 1) = zs 7 ∧
      (Kdim ∪ₘ zs 6) = zs 8 ∧ (c ∪ₘ zs 7) = zs 9 ∧
      (getPts (stMOf (zs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (zs 0))))) = zs 10 ∧
      (getLoc (stMOf (zs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (zs 0))))) = zs 11 ∧
      fstM (sndM (dec ⬝ₘ sUnionM (domM (zs 0)))) = zs 12 ∧ sndM (sndM (dec ⬝ₘ sUnionM (domM
        (zs 0)))) = zs 13 ∧
      IsSuccState (zs 1) ∧ zs 2 ⊆ₘ zs 5 ∧ zs 3 ⊆ₘ zs 6 ∧ zs 4 ⊆ₘ zs 7 ∧ zs 10 ∈ₘ zs 8 ∧
      ((zs 5 ⊆ₘ F.R ∧ IsLocusM F dim (zs 5) (zs 11) ∧ ValidBallM F dim (zs 11) (zs 12)) →
        ∃ k p₁ p₂ p₃ : N,
          k ∈ₘ omegaM N ∧ zs 13 ⊆ₘ k ∧ (U ⬝ₘ k) = zs 12 ∧
          p₁ ∈ₘ zs 8 ∧ p₂ ∈ₘ zs 8 ∧ p₃ ∈ₘ zs 8 ∧
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          (zs 5 ⊆ₘ F.R ∧ IsLocusM F dim (zs 5) (zs 11) ∧ MemLocusM F dim p₁ (zs 11)) ∧
          (zs 5 ⊆ₘ F.R ∧ IsLocusM F dim (zs 5) (zs 11) ∧ MemLocusM F dim p₂ (zs 11)) ∧
          (zs 5 ⊆ₘ F.R ∧ IsLocusM F dim (zs 5) (zs 11) ∧ MemLocusM F dim p₃ (zs 11)) ∧
          (zs 9 ⬝ₘ p₁) = k ∧ (zs 9 ⬝ₘ p₂) = k ∧ (zs 9 ⬝ₘ p₃) = k)) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 14)) (hStPrev_def.comp hGetE)).and
      ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 14)) (hStPrev_def.comp hGetD)).and
        ((Definable.reindex (g := (![0, 4] : Fin 2 → Fin 14)) (hStPrev_def.comp hGetG)).and
          ((Definable.reindex (g := (![1, 5] : Fin 2 → Fin 14)) hGetE).and
            ((Definable.reindex (g := (![1, 6] : Fin 2 → Fin 14)) hGetD).and
              ((Definable.reindex (g := (![1, 7] : Fin 2 → Fin 14)) hGetG).and
                ((Definable.reindex (g := (![6, 8] : Fin 2 → Fin 14)) (DefFn2.fix_left
                  defFn2_unionM Kdim)).and
                  ((Definable.reindex (g := (![7, 9] : Fin 2 → Fin 14)) (DefFn2.fix_left
                    defFn2_unionM c)).and
                    ((Definable.reindex (g := (![0, 10] : Fin 2 → Fin 14)) hX_def).and
                      ((Definable.reindex (g := (![0, 11] : Fin 2 → Fin 14)) hL'_def).and
                        ((Definable.reindex (g := (![0, 12] : Fin 2 → Fin 14)) hB_def).and
                          ((Definable.reindex (g := (![0, 13] : Fin 2 → Fin 14)) hJ_def).and
                            ((Definable.reindex (g := (![1] : Fin 1 →
                              Fin 14)) hIsSuccState_def).and
                              ((Definable.reindex (g := (![2, 5] : Fin 2 → Fin 14)) def2_subM).and
                                ((Definable.reindex (g := (![3, 6] : Fin 2 →
                                  Fin 14)) def2_subM).and
                                  ((Definable.reindex (g := (![4, 7] : Fin 2 →
                                    Fin 14)) def2_subM).and
                                    ((Definable.reindex (g := (![10, 8] : Fin 2 →
                                      Fin 14)) Def2.mem).and
                                      (Definable.reindex (g := (![5, 8, 9, 11, 12, 13] : Fin 6 →
                                        Fin 14)) hRichPart)))))))))))))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
      hBig)))))))))))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨Ep, Dp, Gp, E', D', G', KD', cg', x, L', B, j, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, hst, hsE, hsD, hsG, hxin, hrich⟩
      change getE (xs 0 ⬝ₘ sUnionM (domM (xs 0))) = Ep at h1
      change getD (xs 0 ⬝ₘ sUnionM (domM (xs 0))) = Dp at h2
      change getG (xs 0 ⬝ₘ sUnionM (domM (xs 0))) = Gp at h3
      change getE (xs 1) = E' at h4; change getD (xs 1) = D' at h5; change getG (xs 1) = G' at h6
      change (Kdim ∪ₘ D') = KD' at h7; change (c ∪ₘ G') = cg' at h8
      change getPts (stMOf (xs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = x at h9
      change getLoc (stMOf (xs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))) = L' at h10
      change fstM (sndM (dec ⬝ₘ sUnionM (domM (xs 0)))) = B at h11
      change sndM (sndM (dec ⬝ₘ sUnionM (domM (xs 0)))) = j at h12
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9;
        subst h10; subst h11; subst h12
      refine ⟨hst, hsE, hsD, hsG, hxin, fun hcond => ?_⟩
      rcases hrich hcond with ⟨k, p₁, p₂, p₃, hk, hjk, hUk, hp1, hp2, hp3, h12, h13, h23, hL1,
        hL2, hL3, hc1, hc2, hc3⟩
      exact ⟨k, hk, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2,
        hc3⟩
    · rintro ⟨hst, hsE, hsD, hsG, hxin, hrich⟩
      refine ⟨getE (xs 0 ⬝ₘ sUnionM (domM (xs 0))), getD (xs 0 ⬝ₘ sUnionM (domM (xs 0))),
        getG (xs 0 ⬝ₘ sUnionM (domM (xs 0))), getE (xs 1), getD (xs 1), getG (xs 1),
        Kdim ∪ₘ getD (xs 1), c ∪ₘ getG (xs 1),
        getPts (stMOf (xs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))),
        getLoc (stMOf (xs 0)) ⬝ₘ sndM (fstM (dec ⬝ₘ sUnionM (domM (xs 0)))),
        fstM (sndM (dec ⬝ₘ sUnionM (domM (xs 0)))), sndM (sndM (dec ⬝ₘ sUnionM (domM (xs 0)))),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hst, hsE, hsD, hsG, hxin,
          fun hcond => ?_⟩
      rcases hrich hcond with ⟨k, hk, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1,
        hL2, hL3, hc1, hc2, hc3⟩
      exact ⟨k, p₁, p₂, p₃, hk, hjk, hUk, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2,
        hc3⟩

private lemma exists_successorColoringStep (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N)
    (hdim_ne : dim ≠ emptyM N) {U K c r dec : N}
    (hSt_op : IsStageM F dim U (opairM K c))
    (hc_fn : IsFuncM c (funsM dim K) (omegaM N))
    (hdec_fn : IsFuncM dec (omegaM N) (successorRequests F dim)) :
    ∀ n' f : N, n' ∈ₘ omegaM N → IsFuncM f (succOrdM n') (successorAmbient F dim) →
      (∀ t : N, t ∈ₘ succOrdM n' → IsSuccessorState F hdim U K c r (f ⬝ₘ t)) →
      (∀ t : N, t ∈ₘ succOrdM n' → getE (f ⬝ₘ t) ⊆ₘ getE (f ⬝ₘ n')) →
      ∃ st' : N, st' ∈ₘ successorAmbient F dim ∧
        successorColoringStep F hdim U K c r dec f st' := by
  let IsSuccState := IsSuccessorState F hdim U K c r
  let SuccStepRel := successorColoringStep F hdim U K c r dec
  let Kdim := funsM dim K
  let ReqDom := successorRequests F dim
  have hState_amb : ∀ s : N, IsSuccState s → s ∈ₘ successorAmbient F dim :=
    fun _ hs => successorState_mem_ambient F hdim hs
  intro n' f hn'ω hf_fn hf_ok hf_monoE
  have hdom_eq : domM f = succOrdM n' := domM_eq_of_isFuncM hf_fn
  have hsU_eq : sUnionM (domM f) = n' := by rw [hdom_eq]; exact sUnionM_succOrdM (isOrdinalM_mem
    omegaM_isOrdinal hn'ω)
  have hn'_in : n' ∈ₘ succOrdM n' := mem_succOrdM.mpr (Or.inl rfl)
  set st_prev := f ⬝ₘ n'
  rcases hf_ok n' hn'_in with ⟨_, hEp, hEp_cnt, hKEp, hrEp, hDp_fin, hDp_sub, hDp_disj, hGp_fn,
    hGp_ball, hGp_dist, _, _, _, _⟩
  set Ep := getE st_prev; set Dp := getD st_prev; set Gp := getG st_prev
  have hreq_mem : (dec ⬝ₘ n') ∈ₘ ReqDom := appM_mem hdec_fn hn'ω
  rcases mem_prodM.mp hreq_mem with ⟨mi, hmi, Bj, hBj, hreq_eq⟩
  rcases mem_prodM.mp hmi with ⟨m, hmω, i, hiω, hmi_eq⟩
  rcases mem_prodM.mp hBj with ⟨B, hB_Rat, j, hjω, hBj_eq⟩
  have hm_eq : fstM (fstM (dec ⬝ₘ n')) = m := by rw [hreq_eq, fstM_opairM, hmi_eq, fstM_opairM]
  have hi_eq : sndM (fstM (dec ⬝ₘ n')) = i := by rw [hreq_eq, fstM_opairM, hmi_eq, sndM_opairM]
  have hB_eq : fstM (sndM (dec ⬝ₘ n')) = B := by rw [hreq_eq, sndM_opairM, hBj_eq, fstM_opairM]
  have hj_eq : sndM (sndM (dec ⬝ₘ n')) = j := by rw [hreq_eq, sndM_opairM, hBj_eq, sndM_opairM]
  let st_m := by classical exact if m ∈ₘ domM f then f ⬝ₘ m else st_prev
  have hstm_ok : IsSuccState st_m := by
    classical dsimp only [st_m]; split_ifs with hm
    · exact hf_ok m (hdom_eq ▸ hm)
    · exact hf_ok n' hn'_in
  have hEm_sub : getE st_m ⊆ₘ Ep := by
    classical dsimp only [st_m]; split_ifs with hm
    · exact hf_monoE m (hdom_eq ▸ hm)
    · exact subM_refl Ep
  let x := getPts st_m ⬝ₘ i
  let L' := getLoc st_m ⬝ₘ i
  have hx_in_Em : x ∈ₘ funsM dim (getE st_m) := appM_mem hstm_ok.2.2.2.2.2.2.2.2.2.2.2.1 hiω
  have hx_in_Ep : x ∈ₘ funsM dim Ep := mem_funsM_of_subset_range hEm_sub hx_in_Em
  have hxR : x ∈ₘ funsM dim F.R := mem_funsM.mpr (funsM_sub_R hEp.1 hx_in_Ep)
  have hL'_in_Ep : IsLocusM F dim Ep L' :=
    isLocusM_mono F hEm_sub ((mem_locusSetM F hdim).mp (appM_mem
      hstm_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hiω))
  -- Substep 1: cover `x`!
  have hSub1 : ∃ D₁ G₁ : N, IsFiniteM D₁ ∧ D₁ ⊆ₘ funsM dim Ep ∧ (∀ y : N, y ∈ₘ D₁ → ¬
    (y ∈ₘ Kdim)) ∧
      Dp ⊆ₘ D₁ ∧ Gp ⊆ₘ G₁ ∧ x ∈ₘ Kdim ∪ₘ D₁ ∧ IsFuncM G₁ D₁ (omegaM N) ∧
      (∀ y : N, y ∈ₘ D₁ → MemBallM F dim y (U ⬝ₘ (G₁ ⬝ₘ y))) ∧
      DistinctOnM F dim (Kdim ∪ₘ D₁) (c ∪ₘ G₁) := by
    by_cases hx_cov : x ∈ₘ Kdim ∪ₘ Dp
    · exact ⟨Dp, Gp, hDp_fin, hDp_sub, hDp_disj, subM_refl _, subM_refl _, hx_cov, hGp_fn,
      hGp_ball, hGp_dist⟩
    · have hxnotK : ¬ (x ∈ₘ Kdim) := fun h => hx_cov (mem_unionM.mpr (Or.inl h))
      have hxnotD : ¬ (x ∈ₘ Dp) := fun h => hx_cov (mem_unionM.mpr (Or.inr h))
      have hDpsubR : Dp ⊆ₘ funsM dim F.R := fun z hz => mem_funsM.mpr (funsM_sub_R hEp.1
        (hDp_sub z hz))
      obtain ⟨k, hkω, hknot, hxB, hG1_fn, hG1_dist⟩ :=
        extend_union_by_one F hdim hSt_op hDp_fin hDpsubR hDp_disj hGp_fn hGp_dist hxR hxnotK
          hxnotD
      have hG1x : (insertM (opairM x k) Gp ⬝ₘ x) = k := appM_eq_of_mem hG1_fn (mem_insertM.mpr
        (Or.inl rfl))
      have hG1y : ∀ y : N, y ∈ₘ Dp → (insertM (opairM x k) Gp ⬝ₘ y) = (Gp ⬝ₘ y) := fun y hy =>
        appM_eq_of_mem hG1_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hGp_fn hy)))
      refine ⟨insertM x Dp, insertM (opairM x k) Gp, isFiniteM_insert hDp_fin,
        fun z hz => by
          rcases mem_insertM.mp hz with rfl | hzD
          · exact hx_in_Ep
          · exact hDp_sub z hzD,
        fun z hz => by
          rcases mem_insertM.mp hz with rfl | hzD
          · exact hxnotK
          · exact hDp_disj z hzD,
        fun z hz => mem_insertM.mpr (Or.inr hz), fun z hz => mem_insertM.mpr (Or.inr hz),
        mem_unionM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))), hG1_fn, fun y hy => ?_, hG1_dist⟩
      rcases mem_insertM.mp hy with rfl | hyD
      · rw [hG1x]; exact hxB
      · rw [hG1y y hyD]; exact hGp_ball y hyD
  rcases hSub1 with ⟨D₁, G₁, hD₁fin, hD₁sub, hD₁disj, hDpD₁, hGpG₁, hx_cov1, hG₁fn, hG₁ball,
    hG₁dist⟩
  -- Substep 2: enrich `(L', B, j)` if `ValidBallM F dim L' B`!
  by_cases hVB : ValidBallM F dim L' B
  · obtain ⟨E', k, p₁, p₂, p₃, hE', hE'cnt, hEpE', hkω, hjk, hUk, _, hp1E', hp2E', hp3E',
        hp1nK, hp2nK, hp3nK, _, _, _, h12, h13, h23, hp1B, hp2B, hp3B, hp1L', hp2L', hp3L',
          hG2fn, hG2dist⟩ :=
      extend_union_by_rich_triple F hdim hSt_op hEp hEp_cnt hKEp hD₁fin hD₁sub hD₁disj hG₁fn
        hG₁dist hL'_in_Ep hVB hjω
    let D₂ := insertM p₃ (insertM p₂ (insertM p₁ D₁))
    let G₂ := insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) G₁))
    have hD₁D₂ : D₁ ⊆ₘ D₂ := fun z hz => mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
      (mem_insertM.mpr (Or.inr hz)))))
    have hG₁G₂ : G₁ ⊆ₘ G₂ := fun z hz => mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
      (mem_insertM.mpr (Or.inr hz)))))
    have hD₂fin : IsFiniteM D₂ := isFiniteM_insert (isFiniteM_insert (isFiniteM_insert hD₁fin))
    have hliftE' : ∀ z : N, z ∈ₘ funsM dim Ep → z ∈ₘ funsM dim E' :=
      fun _ hz => mem_funsM_of_subset_range hEpE' hz
    have hD₂sub : D₂ ⊆ₘ funsM dim E' := fun z hz => by
      rcases mem_insertM.mp hz with rfl | hz2; · exact hp3E'
      rcases mem_insertM.mp hz2 with rfl | hz1; · exact hp2E'
      rcases mem_insertM.mp hz1 with rfl | hzD; · exact hp1E'
      exact hliftE' z (hD₁sub z hzD)
    have hD₂disj : ∀ y : N, y ∈ₘ D₂ → ¬ (y ∈ₘ Kdim) := fun y hy => by
      rcases mem_insertM.mp hy with rfl | hy2; · exact hp3nK
      rcases mem_insertM.mp hy2 with rfl | hy1; · exact hp2nK
      rcases mem_insertM.mp hy1 with rfl | hyD; · exact hp1nK
      exact hD₁disj y hyD
    have hG2p3 : (G₂ ⬝ₘ p₃) = k := appM_eq_of_mem hG2fn (mem_insertM.mpr (Or.inl rfl))
    have hG2p2 : (G₂ ⬝ₘ p₂) = k := appM_eq_of_mem hG2fn (mem_insertM.mpr (Or.inr
      (mem_insertM.mpr (Or.inl rfl))))
    have hG2p1 : (G₂ ⬝ₘ p₁) = k := appM_eq_of_mem hG2fn (mem_insertM.mpr (Or.inr
      (mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))))))
    have hG2y : ∀ y : N, y ∈ₘ D₁ → (G₂ ⬝ₘ y) = (G₁ ⬝ₘ y) := fun y hy => appM_eq_of_mem hG2fn
      (hG₁G₂ _ (opairM_appM_mem hG₁fn hy))
    have hG2ball : ∀ y : N, y ∈ₘ D₂ → MemBallM F dim y (U ⬝ₘ (G₂ ⬝ₘ y)) := fun y hy => by
      rcases mem_insertM.mp hy with rfl | hy2; · rw [hG2p3, hUk]; exact hp3B
      rcases mem_insertM.mp hy2 with rfl | hy1; · rw [hG2p2, hUk]; exact hp2B
      rcases mem_insertM.mp hy1 with rfl | hyD; · rw [hG2p1, hUk]; exact hp1B
      rw [hG2y y hyD]; exact hG₁ball y hyD
    have hE'dim_ne : ∃ z : N, z ∈ₘ funsM dim E' := ⟨vZeroM F dim, mem_funsM.mpr (mkFuncM_isFunc
      _ fun _ _ => hE'.2.1)⟩
    obtain ⟨ePts', hePts'_fn, hePts'_surj⟩ := exists_surj_omegaM (cardLeM_funsM_omega hE'cnt
      hdim) hE'dim_ne
    obtain ⟨eLoc', heLoc'_fn, heLoc'_surj⟩ := exists_surj_omegaM (cardLeM_locusSetM F hdim
      hE'cnt) (locusSetM_nonempty F hdim hdim_ne hE')
    let st' := opairM (opairM E' (opairM D₂ G₂)) (opairM ePts' eLoc')
    have hst'_ok : IsSuccState st' := by
      dsimp only [IsSuccState, IsSuccessorState, getE, getD, getG, getPts, getLoc, st']
      simp only [fstM_opairM, sndM_opairM]
      exact ⟨trivial, hE', hE'cnt, fun z hz => hEpE' z (hKEp z hz), hEpE' r hrEp, hD₂fin,
        hD₂sub, hD₂disj,
        hG2fn, hG2ball, hG2dist, hePts'_fn, hePts'_surj, heLoc'_fn, fun L hL => heLoc'_surj L
          ((mem_locusSetM F hdim).mpr hL)⟩
    obtain ⟨_, _, hU2_D⟩ := union_coloring_isFunc hc_fn hG2fn hD₂disj
    refine ⟨st', hState_amb st' hst'_ok, ?_⟩
    dsimp only [SuccStepRel, successorColoringStep, successorReferenceState]
    rw [hsU_eq, hm_eq, hi_eq, hB_eq, hj_eq]
    have hE'eq : getE st' = E' := by simp [getE, st']
    have hD'eq : getD st' = D₂ := by simp [getD, st']
    have hG'eq : getG st' = G₂ := by simp [getG, st']
    rw [hE'eq, hD'eq, hG'eq]
    refine ⟨hst'_ok, hEpE', fun z hz => hD₁D₂ z (hDpD₁ z hz), fun z hz => hG₁G₂ z (hGpG₁ z hz),
      ?_, fun hcond => ?_⟩
    · rcases mem_unionM.mp hx_cov1 with h | h
      · exact mem_unionM.mpr (Or.inl h)
      · exact mem_unionM.mpr (Or.inr (hD₁D₂ x h))
    · have hp1D₂ : p₁ ∈ₘ D₂ := mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr (mem_insertM.mpr
      (Or.inl rfl)))))
      have hp2D₂ : p₂ ∈ₘ D₂ := mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl)))
      have hp3D₂ : p₃ ∈ₘ D₂ := mem_insertM.mpr (Or.inl rfl)
      exact ⟨k, hkω, hjk, hUk, p₁, p₂, p₃,
        mem_unionM.mpr (Or.inr hp1D₂), mem_unionM.mpr (Or.inr hp2D₂), mem_unionM.mpr
          (Or.inr hp3D₂),
        h12, h13, h23, ⟨hE'.1, hcond.2.1, hp1L'⟩, ⟨hE'.1, hcond.2.1, hp2L'⟩, ⟨hE'.1, hcond.2.1,
          hp3L'⟩,
        (hU2_D p₁ hp1D₂).trans hG2p1, (hU2_D p₂ hp2D₂).trans hG2p2, (hU2_D p₃ hp3D₂).trans hG2p3⟩
  · -- `¬ ValidBallM F dim L' B`: just keep `Ep, D₁, G₁`!
    have hEpdim_ne : ∃ z : N, z ∈ₘ funsM dim Ep := ⟨vZeroM F dim, mem_funsM.mpr (mkFuncM_isFunc
      _ fun _ _ => hEp.2.1)⟩
    obtain ⟨ePts', hePts'_fn, hePts'_surj⟩ := exists_surj_omegaM (cardLeM_funsM_omega hEp_cnt
      hdim) hEpdim_ne
    obtain ⟨eLoc', heLoc'_fn, heLoc'_surj⟩ := exists_surj_omegaM (cardLeM_locusSetM F hdim
      hEp_cnt) (locusSetM_nonempty F hdim hdim_ne hEp)
    let st' := opairM (opairM Ep (opairM D₁ G₁)) (opairM ePts' eLoc')
    have hst'_ok : IsSuccState st' := by
      dsimp only [IsSuccState, IsSuccessorState, getE, getD, getG, getPts, getLoc, st']
      simp only [fstM_opairM, sndM_opairM]
      exact ⟨trivial, hEp, hEp_cnt, hKEp, hrEp, hD₁fin, hD₁sub, hD₁disj,
        hG₁fn, hG₁ball, hG₁dist, hePts'_fn, hePts'_surj, heLoc'_fn, fun L hL => heLoc'_surj L
          ((mem_locusSetM F hdim).mpr hL)⟩
    refine ⟨st', hState_amb st' hst'_ok, ?_⟩
    dsimp only [SuccStepRel, successorColoringStep, successorReferenceState]
    rw [hsU_eq, hm_eq, hi_eq, hB_eq, hj_eq]
    have hE'eq : getE st' = Ep := by simp [getE, st']
    have hD'eq : getD st' = D₁ := by simp [getD, st']
    have hG'eq : getG st' = G₁ := by simp [getG, st']
    rw [hE'eq, hD'eq, hG'eq]
    exact ⟨hst'_ok, subM_refl Ep, hDpD₁, hGpG₁, hx_cov1, fun hcond => (hVB hcond.2.2).elim⟩

private def IsSuccessorPrefix (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r Fseq : N) : Prop :=
  ∀ n : N, n ∈ₘ omegaM N →
      ∀ m : N, m ∈ₘ succOrdM n →
        (Fseq ⬝ₘ m) ∈ₘ successorAmbient F dim ∧ IsSuccessorState F hdim U K c r (Fseq ⬝ₘ m) ∧
        getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
          (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n)

private def SuccessorMonotone (Fseq : N) : Prop :=
  ∀ m n : N, m ∈ₘ omegaM N → n ∈ₘ omegaM N → m ⊆ₘ n →
      getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
        (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n)

private def FollowsSuccessorSteps (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K c r dec Fseq : N) : Prop :=
  ∀ n : N, n ∈ₘ omegaM N →
    successorColoringStep F hdim U K c r dec (restrictM Fseq (succOrdM n)) (Fseq ⬝ₘ succOrdM n)

private lemma exists_successorRun (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N)
    (hdim_ne : dim ≠ emptyM N) {U K c r dec st₀ : N}
    (hSt_op : IsStageM F dim U (opairM K c))
    (hc_fn : IsFuncM c (funsM dim K) (omegaM N))
    (hKdim_subR : funsM dim K ⊆ₘ funsM dim F.R)
    (hdec_fn : IsFuncM dec (omegaM N) (successorRequests F dim))
    (hst₀_ok : IsSuccessorState F hdim U K c r st₀) :
    ∃ Fseq : N, IsFuncM Fseq (omegaM N) (ranM Fseq) ∧ IsSuccessorPrefix F hdim U K c r Fseq ∧
      FollowsSuccessorSteps F hdim U K c r dec Fseq ∧ SuccessorMonotone Fseq := by
  let IsSuccState := IsSuccessorState F hdim U K c r
  let SuccStepRel := successorColoringStep F hdim U K c r dec
  let SuccAmb := successorAmbient F dim
  have hState_amb : ∀ s : N, IsSuccState s → s ∈ₘ SuccAmb :=
    fun _ hs => successorState_mem_ambient F hdim hs
  have hIsSuccState_def := def1_isSuccessorState F hdim U K c r hKdim_subR
  have hSuccStepRel_def := def2_successorColoringStep F hdim U K c r dec hKdim_subR
  have hStep_ex := exists_successorColoringStep F hdim hdim_ne (r := r) hSt_op hc_fn hdec_fn
  obtain ⟨θ, hθ_ord, wo, hwo_bij⟩ := well_order_exists SuccAmb
  -- Run `transfinite_rec` of length `ω` with `G(f) = if domM f = ∅ then st₀ else woLeastM θ wo
  -- SuccStepRel st₀ f`!
  let G : N → N := fun f => by
    classical
    exact if domM f = emptyM N then st₀ else woLeastM θ wo SuccStepRel st₀ f
  have hG_def : DefFn1 N G := by
    have hDom0 : Def1 N (fun f => domM f = emptyM N) := (Def1.eq_const (emptyM N)).comp_fn
      defFn1_domM
    have hW := defFn1_woLeastM hθ_ord hwo_bij hSuccStepRel_def st₀
    exact (((Def2.of_def1_left hDom0).and (Def2.of_def1_right (Def1.eq_const st₀))).or
      ((Def2.of_def1_left hDom0.not).and hW)).iff_of_equiv fun f y => by
      classical
      dsimp only [G, SuccStepRel]
      by_cases h : domM f = emptyM N <;> simp [h, eq_comm]
  obtain ⟨Fseq, _, hF_fn, hF_rec⟩ := transfinite_rec hG_def (omegaM N) omegaM_isOrdinal
  -- Prove by `omegaM_ind`: for every `n ∈ ω`, every `m ∈ succOrdM n` is a valid state in
  -- `SuccAmb` below `n`!
  have hF_ok : ∀ n : N, n ∈ₘ omegaM N →
      ∀ m : N, m ∈ₘ succOrdM n →
        (Fseq ⬝ₘ m) ∈ₘ SuccAmb ∧ IsSuccState (Fseq ⬝ₘ m) ∧
        getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
          (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n) := by
    let Q : N → Prop := fun n =>
      ∀ m : N, m ∈ₘ succOrdM n →
        (Fseq ⬝ₘ m) ∈ₘ SuccAmb ∧ IsSuccState (Fseq ⬝ₘ m) ∧
        getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
          (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n)
    have hQ : Def1 N Q := by
      have hGetE : DefFn1 N (fun k => getE (Fseq ⬝ₘ k)) := ((DefFn2.fix_left defFn2_appM
        Fseq).comp defFn1_fstM).comp defFn1_fstM
      have hGetD : DefFn1 N (fun k => getD (Fseq ⬝ₘ k)) := (((DefFn2.fix_left defFn2_appM
        Fseq).comp defFn1_fstM).comp defFn1_sndM).comp defFn1_fstM
      have hGetG : DefFn1 N (fun k => getG (Fseq ⬝ₘ k)) := (((DefFn2.fix_left defFn2_appM
        Fseq).comp defFn1_fstM).comp defFn1_sndM).comp defFn1_sndM
      have hSubPair : ∀ {fn : N → N}, DefFn1 N fn → Def2 N (fun n m => fn m ⊆ₘ fn n) :=
        fun {fn} hfn =>
        (Definable.ex (Definable.ex
          ((Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) hfn).and
            ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hfn).and
              (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) def2_subM))))).iff_of_equiv
                fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by
            change fn (xs 1) = a at h1
            change fn (xs 0) = b at h2
            change fn (xs 1) ⊆ₘ fn (xs 0)
            rw [h1, h2]
            exact h3,
           fun h => ⟨_, _, rfl, rfl, h⟩⟩
      have hInSucc : Def2 N (fun n m => m ∈ₘ succOrdM n) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_succOrdM).and (Def3.of_def2_12
          Def2.mem))).iff_of_equiv fun n m =>
          ⟨fun ⟨s, h1, h2⟩ => h1 ▸ h2, fun h => ⟨succOrdM n, rfl, h⟩⟩
      have hBody : Def2 N (fun n m => m ∈ₘ succOrdM n →
          (Fseq ⬝ₘ m) ∈ₘ SuccAmb ∧ IsSuccState (Fseq ⬝ₘ m) ∧
          getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
            (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n)) :=
        hInSucc.imp
          ((Def2.of_def1_right ((Def1.mem_const SuccAmb).comp_fn (DefFn2.fix_left defFn2_appM
            Fseq))).and
            ((Def2.of_def1_right (hIsSuccState_def.comp_fn (DefFn2.fix_left defFn2_appM Fseq))).and
              ((hSubPair hGetE).and ((hSubPair hGetD).and (hSubPair hGetG)))))
      exact Def1.all_of_def2 hBody
    refine omegaM_ind hQ ?_ ?_
    · have h0 : (Fseq ⬝ₘ emptyM N) = st₀ := by
        rw [hF_rec (emptyM N) mem_omegaM_zero]
        have hdom0 : domM (restrictM Fseq (emptyM N)) = emptyM N := extM fun z => by
          rw [mem_domM]; simp only [notMem_emptyM, iff_false]; rintro ⟨y, hy⟩
          rcases (mem_restrictM.mp hy).2 with ⟨a, ha, _⟩
          exact notMem_emptyM a ha
        classical dsimp only [G]; rw [ite_eq_left_iff.mpr (fun h => (h hdom0).elim)]
      intro m hm
      rcases mem_succOrdM.mp hm with rfl | h0'
      · rw [h0]; exact ⟨hState_amb st₀ hst₀_ok, hst₀_ok, subM_refl _, subM_refl _, subM_refl _⟩
      · exact (notMem_emptyM m h0').elim
    · intro n hn ih
      have hsub_n : succOrdM n ⊆ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hn)
      have hres_fn : IsFuncM (restrictM Fseq (succOrdM n)) (succOrdM n) SuccAmb := by
        have h1 := isFuncM_restrict hF_fn hsub_n
        refine ⟨fun p hp => ?_, fun t ht => ?_⟩
        · rcases mem_prodM.mp (h1.1 p hp) with ⟨t, ht, y, _, rfl⟩
          have hy : y = (Fseq ⬝ₘ t) := (appM_eq_of_mem h1 hp).symm.trans (appM_restrict hF_fn
            hsub_n ht)
          exact opairM_mem_prodM.mpr ⟨ht, hy ▸ (ih t ht).1⟩
        · rcases h1.2 t ht with ⟨y, _, hty, huniq⟩
          have hy : y = (Fseq ⬝ₘ t) := (appM_eq_of_mem h1 hty).symm.trans (appM_restrict hF_fn
            hsub_n ht)
          exact ⟨y, hy ▸ (ih t ht).1, hty, huniq⟩
      have hdom_ne0 : domM (restrictM Fseq (succOrdM n)) ≠ emptyM N := by
        rw [domM_eq_of_isFuncM hres_fn]; intro h0
        have h1 : n ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inl rfl)
        rw [h0] at h1; exact notMem_emptyM n h1
      have hex := hStep_ex n (restrictM Fseq (succOrdM n)) hn hres_fn
        (fun t ht => by rw [appM_restrict hF_fn hsub_n ht]; exact (ih t ht).2.1)
        (fun t ht => by
          rw [appM_restrict hF_fn hsub_n ht, appM_restrict hF_fn hsub_n (mem_succOrdM.mpr
            (Or.inl rfl))]
          exact (ih t ht).2.2.1)
      have hrec_eq : (Fseq ⬝ₘ succOrdM n) = woLeastM θ wo SuccStepRel st₀ (restrictM Fseq
        (succOrdM n)) := by
        rw [hF_rec (succOrdM n) (mem_omegaM_succ hn)]
        classical dsimp only [G]; rw [ite_eq_right_iff.mpr (fun h => (hdom_ne0 h).elim)]
      have hsp := woLeastM_spec hθ_ord hwo_bij hSuccStepRel_def st₀ (restrictM Fseq (succOrdM n))
        hex
      rw [← hrec_eq] at hsp
      have hrel := hsp.2
      dsimp only [SuccStepRel, successorColoringStep] at hrel
      rw [domM_eq_of_isFuncM hres_fn, sUnionM_succOrdM (isOrdinalM_mem omegaM_isOrdinal hn),
          appM_restrict hF_fn hsub_n (mem_succOrdM.mpr (Or.inl rfl))] at hrel
      intro m hm
      rcases mem_succOrdM.mp hm with rfl | hm_in
      · exact ⟨hsp.1, hrel.1, subM_refl _, subM_refl _, subM_refl _⟩
      · rcases ih m hm_in with ⟨hm_amb, hm_ok, hmE, hmD, hmG⟩
        exact ⟨hm_amb, hm_ok, fun z hz => hrel.2.1 z (hmE z hz), fun z hz => hrel.2.2.1 z
          (hmD z hz), fun z hz => hrel.2.2.2.1 z (hmG z hz)⟩
  -- Extract step relation at every `n ∈ ω`!
  have hF_step : ∀ n : N, n ∈ₘ omegaM N → SuccStepRel (restrictM Fseq (succOrdM n))
    (Fseq ⬝ₘ succOrdM n) := fun n hn => by
    have hsub_n : succOrdM n ⊆ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hn)
    have hres_fn : IsFuncM (restrictM Fseq (succOrdM n)) (succOrdM n) SuccAmb := by
      have h1 := isFuncM_restrict hF_fn hsub_n
      refine ⟨fun p hp => ?_, fun t ht => ?_⟩
      · rcases mem_prodM.mp (h1.1 p hp) with ⟨t, ht, y, _, rfl⟩
        have hy : y = (Fseq ⬝ₘ t) := (appM_eq_of_mem h1 hp).symm.trans (appM_restrict hF_fn hsub_n
          ht)
        exact opairM_mem_prodM.mpr ⟨ht, hy ▸ (hF_ok n hn t ht).1⟩
      · rcases h1.2 t ht with ⟨y, _, hty, huniq⟩
        have hy : y = (Fseq ⬝ₘ t) := (appM_eq_of_mem h1 hty).symm.trans (appM_restrict hF_fn
          hsub_n ht)
        exact ⟨y, hy ▸ (hF_ok n hn t ht).1, hty, huniq⟩
    have hdom_ne0 : domM (restrictM Fseq (succOrdM n)) ≠ emptyM N := by
      rw [domM_eq_of_isFuncM hres_fn]; intro h0
      have h1 : n ∈ₘ succOrdM n := mem_succOrdM.mpr (Or.inl rfl)
      rw [h0] at h1; exact notMem_emptyM n h1
    have hex := hStep_ex n (restrictM Fseq (succOrdM n)) hn hres_fn
      (fun t ht => by rw [appM_restrict hF_fn hsub_n ht]; exact (hF_ok n hn t ht).2.1)
      (fun t ht => by
        rw [appM_restrict hF_fn hsub_n ht, appM_restrict hF_fn hsub_n (mem_succOrdM.mpr
          (Or.inl rfl))]
        exact (hF_ok n hn t ht).2.2.1)
    have hrec_eq : (Fseq ⬝ₘ succOrdM n) = woLeastM θ wo SuccStepRel st₀ (restrictM Fseq
      (succOrdM n)) := by
      rw [hF_rec (succOrdM n) (mem_omegaM_succ hn)]
      classical dsimp only [G]; rw [ite_eq_right_iff.mpr (fun h => (hdom_ne0 h).elim)]
    rw [hrec_eq]
    exact (woLeastM_spec hθ_ord hwo_bij hSuccStepRel_def st₀ (restrictM Fseq (succOrdM n)) hex).2
  -- Monotonicity for any `m, n ∈ ω` with `m ⊆ n`:
  have hF_mono : ∀ m n : N, m ∈ₘ omegaM N → n ∈ₘ omegaM N → m ⊆ₘ n →
      getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ n) ∧ getD (Fseq ⬝ₘ m) ⊆ₘ getD (Fseq ⬝ₘ n) ∧ getG
        (Fseq ⬝ₘ m) ⊆ₘ getG (Fseq ⬝ₘ n) := fun m n hm hn hmn => by
    have hm_in : m ∈ₘ succOrdM n := by
      rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal
        hn)).mp hmn with hlt | heq
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
    exact (hF_ok n hn m hm_in).2.2
  exact ⟨Fseq, hF_fn, hF_ok, hF_step, hF_mono⟩

private lemma successorLimit_covers (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) {U K c r dec Fseq : N}
    (hF_fn : IsFuncM Fseq (omegaM N) (ranM Fseq))
    (hF_ok : IsSuccessorPrefix F hdim U K c r Fseq)
    (hF_step : FollowsSuccessorSteps F hdim U K c r dec Fseq)
    (hdec_inf : ∀ q : N, q ∈ₘ successorRequests F dim → ∀ j : N, j ∈ₘ omegaM N →
      ∃ n : N, n ∈ₘ omegaM N ∧ j ⊆ₘ n ∧ (dec ⬝ₘ n) = q)
    (hB₀_ne : ∃ B : N, B ∈ₘ RatBallSetM F dim)
    (hEOf_def : DefFn1 N (fun n => getE (Fseq ⬝ₘ n)))
    (hEChain_ne : ∃ A : N, A ∈ₘ imageM (omegaM N) hEOf_def)
    (hEChain_chain : ∀ A B : N, A ∈ₘ imageM (omegaM N) hEOf_def →
      B ∈ₘ imageM (omegaM N) hEOf_def → A ⊆ₘ B ∨ B ⊆ₘ A)
    (x : N) (hx : x ∈ₘ funsM dim (sUnionM (imageM (omegaM N) hEOf_def))) :
    ∃ n : N, n ∈ₘ omegaM N ∧ x ∈ₘ funsM dim K ∪ₘ getD (Fseq ⬝ₘ n) := by
  let ReqDom := successorRequests F dim
  have hfn := mem_funsM.mp hx
  have hran_fin : IsFiniteM (ranM x) :=
    isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hfn) ⟨dim, hdim, cardEqM_refl dim⟩
  have hran_sub : ranM x ⊆ₘ sUnionM (imageM (omegaM N) hEOf_def) := fun y hy => by
    obtain ⟨i, hiy⟩ := mem_ranM.mp hy
    exact (opairM_mem_prodM.mp (hfn.1 _ hiy)).2
  rcases finite_sub_chain_mem hEChain_ne hEChain_chain hran_fin hran_sub with ⟨A, hA, hsubA⟩
  rcases (mem_imageM hEOf_def).mp hA with ⟨m, hmω, rfl⟩
  have hxEm := mem_funsM_of_ran_subset hx hsubA
  have hsurj := (hF_ok m hmω m (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hsurj x hxEm with ⟨i, hiω, hxi⟩
  rcases hB₀_ne with ⟨B₀, hB₀⟩
  have hq_in : opairM (opairM m i) (opairM B₀ (emptyM N)) ∈ₘ ReqDom :=
    opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hmω, hiω⟩, opairM_mem_prodM.mpr ⟨hB₀,
      mem_omegaM_zero⟩⟩
  obtain ⟨n', hn'ω, hmn', hdec_eq⟩ := hdec_inf _ hq_in (succOrdM m) (mem_omegaM_succ hmω)
  have hrel := hF_step n' hn'ω
  dsimp only [successorColoringStep] at hrel
  have hsub_n' : succOrdM n' ⊆ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hn'ω)
  have hdom_r : domM (restrictM Fseq (succOrdM n')) = succOrdM n' := domM_eq_of_isFuncM
    (isFuncM_restrict hF_fn hsub_n')
  have hm_in_sn' : m ∈ₘ succOrdM n' := mem_succOrdM.mpr (Or.inr (hmn' m (mem_succOrdM.mpr
    (Or.inl rfl))))
  rw [hdom_r, sUnionM_succOrdM (isOrdinalM_mem omegaM_isOrdinal hn'ω), hdec_eq] at hrel
  simp only [fstM_opairM, sndM_opairM] at hrel
  have hcov := hrel.2.2.2.2.1
  dsimp only [successorReferenceState] at hcov
  classical rw [hdom_r, sUnionM_succOrdM (isOrdinalM_mem omegaM_isOrdinal hn'ω), hdec_eq,
    fstM_opairM, fstM_opairM,
      ite_eq_left_iff.mpr (fun h => (h hm_in_sn').elim), appM_restrict hF_fn hsub_n' hm_in_sn',
        hxi] at hcov
  exact ⟨succOrdM n', mem_omegaM_succ hn'ω, hcov⟩

private lemma exists_successorLimit (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) {U K c r dec Fseq : N}
    (hF_fn : IsFuncM Fseq (omegaM N) (ranM Fseq))
    (hF_ok : IsSuccessorPrefix F hdim U K c r Fseq)
    (hF_step : FollowsSuccessorSteps F hdim U K c r dec Fseq)
    (hdec_inf : ∀ q : N, q ∈ₘ successorRequests F dim → ∀ j : N, j ∈ₘ omegaM N →
      ∃ n : N, n ∈ₘ omegaM N ∧ j ⊆ₘ n ∧ (dec ⬝ₘ n) = q)
    (hB₀_ne : ∃ B : N, B ∈ₘ RatBallSetM F dim)
    (hF_mono : SuccessorMonotone Fseq)
    (hc_fn : IsFuncM c (funsM dim K) (omegaM N))
    (hc_ball : ∀ x : N, x ∈ₘ funsM dim K → MemBallM F dim x (U ⬝ₘ (c ⬝ₘ x))) :
    ∃ K' c' : N, IsStageM F dim U (opairM K' c') ∧ K ⊆ₘ K' ∧ c ⊆ₘ c' ∧ r ∈ₘ K' := by
  let ReqDom := successorRequests F dim
  let Kdim := funsM dim K
  -- Define `K' := ⋃_{n ∈ ω} E_n` and `c' := c ∪ ⋃_{n ∈ ω} G_n`!
  have hEOf_def : DefFn1 N (fun n => getE (Fseq ⬝ₘ n)) := ((DefFn2.fix_left defFn2_appM Fseq).comp
    defFn1_fstM).comp defFn1_fstM
  have hGOf_def : DefFn1 N (fun n => getG (Fseq ⬝ₘ n)) := (((DefFn2.fix_left defFn2_appM
    Fseq).comp defFn1_fstM).comp defFn1_sndM).comp defFn1_sndM
  let EChain := imageM (omegaM N) hEOf_def
  let K' := sUnionM EChain
  let GUnion := sUnionM (imageM (omegaM N) hGOf_def)
  let c' := c ∪ₘ GUnion
  have hEChain_ne : ∃ A : N, A ∈ₘ EChain := ⟨getE (Fseq ⬝ₘ emptyM N), (mem_imageM hEOf_def).mpr
    ⟨emptyM N, mem_omegaM_zero, rfl⟩⟩
  have hEChain_chain : ∀ A B : N, A ∈ₘ EChain → B ∈ₘ EChain → A ⊆ₘ B ∨ B ⊆ₘ A := fun A B hA hB => by
    rcases (mem_imageM hEOf_def).mp hA with ⟨m, hm, rfl⟩
    rcases (mem_imageM hEOf_def).mp hB with ⟨n, hn, rfl⟩
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal
      hn) with hlt | heq | hgt
    · exact Or.inl (hF_mono m n hm hn ((isOrdinalM_mem omegaM_isOrdinal hn).1 m hlt)).1
    · rw [heq]; exact Or.inl (subM_refl _)
    · exact Or.inr (hF_mono n m hn hm ((isOrdinalM_mem omegaM_isOrdinal hm).1 n hgt)).1
  have hK'_euc : IsEuclidSubfieldM F K' := isEuclidSubfieldM_sUnion_chain F hEChain_ne
    hEChain_chain fun A hA => by
    rcases (mem_imageM hEOf_def).mp hA with ⟨n, hn, rfl⟩
    exact (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.1
  have hK'_cnt : CardLeM K' (omegaM N) := cardLeM_sUnion omega_isInfCardinal (cardLeM_imageM
    (omegaM N) hEOf_def) fun A hA => by
    rcases (mem_imageM hEOf_def).mp hA with ⟨n, hn, rfl⟩
    exact (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.2.1
  have hEn_sub_K' : ∀ n : N, n ∈ₘ omegaM N → getE (Fseq ⬝ₘ n) ⊆ₘ K' := fun n hn z hz =>
    mem_sUnionM.mpr ⟨getE (Fseq ⬝ₘ n), (mem_imageM hEOf_def).mpr ⟨n, hn, rfl⟩, hz⟩
  have hKK' : K ⊆ₘ K' := fun z hz => hEn_sub_K' (emptyM N) mem_omegaM_zero z
    ((hF_ok (emptyM N) mem_omegaM_zero (emptyM N) (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.2.2.1 z hz)
  have hrK' : r ∈ₘ K' := hEn_sub_K' (emptyM N) mem_omegaM_zero r
    (hF_ok (emptyM N) mem_omegaM_zero (emptyM N) (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.2.2.2.1
  -- Every `x ∈ funsM dim K'` lies in `funsM dim E_m` for some `m ∈ ω`, hence is covered in `Kdim
  -- ∪ D_{succ n'}`!
  have hx_covered := successorLimit_covers F hdim hF_fn hF_ok hF_step hdec_inf hB₀_ne
    hEOf_def hEChain_ne hEChain_chain
  -- Prove `c' : funsM dim K' → omegaM N` and agrees with `c ∪ getG (Fseq n)`!
  have hgn_sub_c' : ∀ n : N, n ∈ₘ omegaM N → getG (Fseq ⬝ₘ n) ⊆ₘ c' := fun n hn p hp =>
    mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨getG (Fseq ⬝ₘ n), (mem_imageM hGOf_def).mpr ⟨n, hn,
      rfl⟩, hp⟩))
  have hc_sub_c' : c ⊆ₘ c' := fun _ hp => mem_unionM.mpr (Or.inl hp)
  have hc'_fn : IsFuncM c' (funsM dim K') (omegaM N) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases mem_unionM.mp hp with hpc | hpg
      · rcases mem_prodM.mp (hc_fn.1 p hpc) with ⟨a, ha, k, hk, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_funsM_of_subset_range hKK' ha, hk⟩
      · rcases mem_sUnionM.mp hpg with ⟨g, hg, hp'⟩
        rcases (mem_imageM hGOf_def).mp hg with ⟨n, hn, rfl⟩
        have hst_n := (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1
        have hGn := hst_n.2.2.2.2.2.2.2.2.1
        have hDn := hst_n.2.2.2.2.2.2.1
        rcases mem_prodM.mp (hGn.1 p hp') with ⟨a, haD, k, hk, rfl⟩
        exact opairM_mem_prodM.mpr
          ⟨mem_funsM_of_subset_range (hEn_sub_K' n hn) (hDn a haD), hk⟩
    · rcases hx_covered x hx with ⟨n, hn, hxKD⟩
      have hst_n := (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1
      have hU_fn := (union_coloring_isFunc hc_fn hst_n.2.2.2.2.2.2.2.2.1 hst_n.2.2.2.2.2.2.2.1).1
      rcases hU_fn.2 x hxKD with ⟨k, hkω, hxk, huniq⟩
      have hxk_c' : opairM x k ∈ₘ c' := by
        rcases mem_unionM.mp hxk with h1 | h2
        · exact hc_sub_c' _ h1
        · exact hgn_sub_c' n hn _ h2
      refine ⟨k, hkω, hxk_c', fun k' hk' => ?_⟩
      rcases mem_unionM.mp hk' with hpc | hpg
      · exact huniq k' (mem_unionM.mpr (Or.inl hpc))
      · rcases mem_sUnionM.mp hpg with ⟨g', hg', hxk'⟩
        rcases (mem_imageM hGOf_def).mp hg' with ⟨m, hm, rfl⟩
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hn) (isOrdinalM_mem
          omegaM_isOrdinal hm) with hlt | heq | hgt
        · have hsub := (hF_mono n m hn hm ((isOrdinalM_mem omegaM_isOrdinal hm).1 n hlt)).2.2
          have hst_m := (hF_ok m hm m (mem_succOrdM.mpr (Or.inl rfl))).2.1
          have hUm_fn := (union_coloring_isFunc hc_fn hst_m.2.2.2.2.2.2.2.2.1
            hst_m.2.2.2.2.2.2.2.1).1
          have hxk_m : opairM x k ∈ₘ c ∪ₘ getG (Fseq ⬝ₘ m) := by
            rcases mem_unionM.mp hxk with h1 | h2
            · exact mem_unionM.mpr (Or.inl h1)
            · exact mem_unionM.mpr (Or.inr (hsub _ h2))
          exact (appM_eq_of_mem hUm_fn (mem_unionM.mpr (Or.inr hxk'))).symm.trans (appM_eq_of_mem
            hUm_fn hxk_m)
        · rw [← heq] at hxk'; exact huniq k' (mem_unionM.mpr (Or.inr hxk'))
        · have hsub := (hF_mono m n hm hn ((isOrdinalM_mem omegaM_isOrdinal hn).1 m hgt)).2.2
          exact huniq k' (mem_unionM.mpr (Or.inr (hsub _ hxk')))
  have hc'_eq_n : ∀ n x : N, n ∈ₘ omegaM N → x ∈ₘ Kdim ∪ₘ getD (Fseq ⬝ₘ n) →
      (c' ⬝ₘ x) = ((c ∪ₘ getG (Fseq ⬝ₘ n)) ⬝ₘ x) := fun n x hn hxKD => by
    have hst_n := (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1
    have hU_fn := (union_coloring_isFunc hc_fn hst_n.2.2.2.2.2.2.2.2.1 hst_n.2.2.2.2.2.2.2.1).1
    have hmem : opairM x ((c ∪ₘ getG (Fseq ⬝ₘ n)) ⬝ₘ x) ∈ₘ c' := by
      rcases mem_unionM.mp (opairM_appM_mem hU_fn hxKD) with h1 | h2
      · exact hc_sub_c' _ h1
      · exact hgn_sub_c' n hn _ h2
    exact appM_eq_of_mem hc'_fn hmem
  -- Assemble `st' = opairM K' c'` and verify all 3 invariants!
  refine ⟨K', c', ?_, hKK', hc_sub_c', hrK'⟩
  unfold IsStageM
  simp only [fstM_opairM, sndM_opairM]
  refine ⟨trivial, hK'_euc, hK'_cnt, hc'_fn, ?_, ?_, ?_⟩
  · -- Ball constraint!
    intro x hx
    rcases hx_covered x hx with ⟨n, hn, hxKD⟩
    rw [hc'_eq_n n x hn hxKD]
    have hst_n := (hF_ok n hn n (mem_succOrdM.mpr (Or.inl rfl))).2.1
    obtain ⟨_, hU_K, hU_D⟩ := union_coloring_isFunc hc_fn hst_n.2.2.2.2.2.2.2.2.1
      hst_n.2.2.2.2.2.2.2.1
    rcases mem_unionM.mp hxKD with hxK | hxD
    · rw [hU_K x hxK]; exact hc_ball x hxK
    · rw [hU_D x hxD]; exact hst_n.2.2.2.2.2.2.2.2.2.1 x hxD
  · -- Distinct distances: reflect any 4 points into a single stage `M ∈ ω`!
    intro x y u v hx hy hu hv h1 h2 h3 hxy huv hsd
    rcases hx_covered x hx with ⟨n₁, hn₁, hx₁⟩
    rcases hx_covered y hy with ⟨n₂, hn₂, hy₂⟩
    rcases hx_covered u hu with ⟨n₃, hn₃, hu₃⟩
    rcases hx_covered v hv with ⟨n₄, hn₄, hv₄⟩
    have hmax2 : ∀ a b : N, a ∈ₘ omegaM N → b ∈ₘ omegaM N → ∃ M : N, M ∈ₘ omegaM N ∧ a ⊆ₘ M ∧
      b ⊆ₘ M := fun a b ha hb => by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal ha) (isOrdinalM_mem
        omegaM_isOrdinal hb) with hlt | heq | hgt
      · exact ⟨b, hb, (isOrdinalM_mem omegaM_isOrdinal hb).1 a hlt, subM_refl b⟩
      · exact ⟨a, ha, subM_refl a, heq ▸ subM_refl a⟩
      · exact ⟨a, ha, subM_refl a, (isOrdinalM_mem omegaM_isOrdinal ha).1 b hgt⟩
    rcases hmax2 n₁ n₂ hn₁ hn₂ with ⟨m₁, hm₁, h1m, h2m⟩
    rcases hmax2 n₃ n₄ hn₃ hn₄ with ⟨m₂, hm₂, h3m, h4m⟩
    rcases hmax2 m₁ m₂ hm₁ hm₂ with ⟨M, hM, hm1M, hm2M⟩
    have hliftKD : ∀ {a b z : N}, a ∈ₘ omegaM N → b ∈ₘ omegaM N → a ⊆ₘ b → z ∈ₘ Kdim ∪ₘ getD
      (Fseq ⬝ₘ a) → z ∈ₘ Kdim ∪ₘ getD (Fseq ⬝ₘ b) :=
      fun ha hb hab hz => (mem_unionM.mp hz).elim (fun h => mem_unionM.mpr (Or.inl h))
        (fun h => mem_unionM.mpr (Or.inr ((hF_mono _ _ ha hb hab).2.1 _ h)))
    have hxM := hliftKD hn₁ hM (fun z hz => hm1M z (h1m z hz)) hx₁
    have hyM := hliftKD hn₂ hM (fun z hz => hm1M z (h2m z hz)) hy₂
    have huM := hliftKD hn₃ hM (fun z hz => hm2M z (h3m z hz)) hu₃
    have hvM := hliftKD hn₄ hM (fun z hz => hm2M z (h4m z hz)) hv₄
    rw [hc'_eq_n M x hM hxM, hc'_eq_n M y hM hyM] at h1
    rw [hc'_eq_n M x hM hxM, hc'_eq_n M u hM huM] at h2
    rw [hc'_eq_n M x hM hxM, hc'_eq_n M v hM hvM] at h3
    exact (hF_ok M hM M (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.2.2.2.2.2.2.2.2.2.1 x y u v hxM
      hyM huM hvM h1 h2 h3 hxy huv hsd
  -- Small-Ball-Richness: reflect any `K'`-locus `L` into some `E_m` via
  -- `isLocusM_sUnion_chain`!
  · intro L B j hL hVB hjω
    rcases isLocusM_sUnion_chain F hdim hEChain_ne hEChain_chain hL with ⟨A, hA, hLA⟩
    rcases (mem_imageM hEOf_def).mp hA with ⟨m, hmω, rfl⟩
    have hloc_surj := (hF_ok m hmω m (mem_succOrdM.mpr (Or.inl
      rfl))).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hloc_surj L hLA with ⟨i, hiω, hLi⟩
    have hq_in : opairM (opairM m i) (opairM B j) ∈ₘ ReqDom :=
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hmω, hiω⟩, opairM_mem_prodM.mpr ⟨hVB.1, hjω⟩⟩
    obtain ⟨n', hn'ω, hmn', hdec_eq⟩ := hdec_inf _ hq_in (succOrdM m) (mem_omegaM_succ hmω)
    have hrel := hF_step n' hn'ω
    dsimp only [successorColoringStep] at hrel
    have hsub_n' : succOrdM n' ⊆ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hn'ω)
    have hdom_r : domM (restrictM Fseq (succOrdM n')) = succOrdM n' := domM_eq_of_isFuncM
      (isFuncM_restrict hF_fn hsub_n')
    have hm_in_sn' : m ∈ₘ succOrdM n' := mem_succOrdM.mpr (Or.inr (hmn' m (mem_succOrdM.mpr
      (Or.inl rfl))))
    rw [hdom_r, sUnionM_succOrdM (isOrdinalM_mem omegaM_isOrdinal hn'ω), hdec_eq] at hrel
    simp only [fstM_opairM, sndM_opairM] at hrel
    have hrich := hrel.2.2.2.2.2
    dsimp only [successorReferenceState] at hrich
    classical rw [hdom_r, sUnionM_succOrdM (isOrdinalM_mem omegaM_isOrdinal hn'ω), hdec_eq,
      fstM_opairM, fstM_opairM,
        ite_eq_left_iff.mpr (fun h => (h hm_in_sn').elim), appM_restrict hF_fn hsub_n'
          hm_in_sn', hLi] at hrich
    have hm_le_sn' : m ⊆ₘ succOrdM n' := (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ
      hn'ω)).1 m hm_in_sn'
    have hEm_sub : getE (Fseq ⬝ₘ m) ⊆ₘ getE (Fseq ⬝ₘ succOrdM n') := (hF_mono m (succOrdM n')
      hmω (mem_omegaM_succ hn'ω) hm_le_sn').1
    have hEsn'_euc := (hF_ok (succOrdM n') (mem_omegaM_succ hn'ω) (succOrdM n')
      (mem_succOrdM.mpr (Or.inl rfl))).2.1.2.1
    rcases hrich ⟨hEsn'_euc.1, isLocusM_mono F hEm_sub hLA, hVB⟩ with
      ⟨k, hkω, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2, hc3⟩
    have hKD_sub_K' : ∀ z : N, z ∈ₘ Kdim ∪ₘ getD (Fseq ⬝ₘ succOrdM n') → z ∈ₘ funsM dim K' :=
      fun z hz => by
      rcases mem_unionM.mp hz with hzK | hzD
      · exact mem_funsM_of_subset_range hKK' hzK
      · have hDn := (hF_ok (succOrdM n') (mem_omegaM_succ hn'ω) (succOrdM n') (mem_succOrdM.mpr
          (Or.inl rfl))).2.1.2.2.2.2.2.2.1
        exact mem_funsM_of_subset_range (hEn_sub_K' _ (mem_omegaM_succ hn'ω)) (hDn z hzD)
    refine ⟨k, hkω, hjk, hUk, p₁, p₂, p₃, hKD_sub_K' p₁ hp1, hKD_sub_K' p₂ hp2, hKD_sub_K' p₃ hp3,
      h12, h13, h23, hL1.2.2, hL2.2.2, hL3.2.2, ?_, ?_, ?_⟩
    · rw [hc'_eq_n (succOrdM n') p₁ (mem_omegaM_succ hn'ω) hp1]; exact hc1
    · rw [hc'_eq_n (succOrdM n') p₂ (mem_omegaM_succ hn'ω) hp2]; exact hc2
    · rw [hc'_eq_n (succOrdM n') p₃ (mem_omegaM_succ hn'ω) hp3]; exact hc3

/-- **Existence of Successor Stage (`exists_succStageM`)**:
Given any valid stage `st = ⟨K, c⟩` and any real `r ∈ F.R`, there exists a valid stage
`st' = ⟨K', c'⟩` extending `st` (`K ⊆ K'` and `c ⊆ c'`) with `r ∈ K'`! -/
theorem exists_succStageM (F : CompleteOrderedFieldM N) {dim U st r : N}
    (hdim : dim ∈ₘ omegaM N) (hdim_ne : dim ≠ emptyM N)
    (hStage : IsStageM F dim U st) (hrR : r ∈ₘ F.R) :
    ∃ st' : N, IsStageM F dim U st' ∧ StageExtendsM st st' ∧ r ∈ₘ fstM st' := by
  rcases hStage with ⟨hst_eq, hK, hKcnt, hc_fn, hc_ball, hc_dist, hRich⟩
  set K := fstM st; set c := sndM st
  have hSt_op : IsStageM F dim U (opairM K c) := hst_eq ▸ ⟨hst_eq, hK, hKcnt, hc_fn, hc_ball,
    hc_dist, hRich⟩
  let Kdim := funsM dim K
  have hKdim_subR : Kdim ⊆ₘ funsM dim F.R := fun z hz => mem_funsM.mpr (funsM_sub_R hK.1 hz)
  -- Initial countable Euclidean subfield `E₀ = euclidClosureM F (insertM r K)`.
  have hIrK_subR : insertM r K ⊆ₘ F.R := fun z hz => by
    rcases mem_insertM.mp hz with rfl | hzK
    · exact hrR
    · exact hK.1 z hzK
  let E₀ := euclidClosureM F (insertM r K)
  have hE₀ : IsEuclidSubfieldM F E₀ := euclidClosureM_isEuclidSubfield F hIrK_subR
  have hE₀cnt : CardLeM E₀ (omegaM N) := by
    have hr_cnt : CardLeM (singM r) (omegaM N) :=
      cardLeM_trans (Y := pairM r r) (cardLeM_of_subM fun z hz => mem_pairM.mpr (Or.inl
        (mem_singM.mp hz)))
        (cardLeM_pair_omega r r)
    have hIrK_eq : insertM r K = singM r ∪ₘ K := extM fun z => by rw [mem_insertM, mem_unionM,
      mem_singM]
    exact cardLeM_euclidClosureM F hIrK_subR (hIrK_eq ▸ cardLeM_union omega_isInfCardinal hr_cnt
      hKcnt)
  have hKE₀ : K ⊆ₘ E₀ := fun z hz => sub_euclidClosureM F _ z (mem_insertM.mpr (Or.inr hz))
  have hrE₀ : r ∈ₘ E₀ := sub_euclidClosureM F _ r (mem_insertM.mpr (Or.inl rfl))
  -- Build dovetailing surjection `dec : ω → (ω × ω) × (RatBallSetM F dim × ω)` repeating every
  -- tuple infinitely often!
  let ReqDom := successorRequests F dim
  have hReqDom_cnt : CardLeM ReqDom (omegaM N) :=
    cardLeM_prod omega_isInfCardinal (cardLeM_prod omega_isInfCardinal (cardLeM_refl _)
      (cardLeM_refl _))
      (cardLeM_prod omega_isInfCardinal (cardLeM_ratBallSetM F hdim) (cardLeM_refl _))
  have hB₀_ne : ∃ B : N, B ∈ₘ RatBallSetM F dim := by
    have h0q : F.zero ∈ₘ ratSetM F := mem_ratSetM.mpr
      ⟨F.zero_mem, emptyM N, emptyM N, succOrdM (emptyM N), mem_omegaM_zero, mem_omegaM_zero,
        mem_omegaM_succ mem_omegaM_zero, fun h0 => by
          have h1 : emptyM N ∈ₘ succOrdM (emptyM N) := mem_succOrdM.mpr (Or.inl rfl)
          rw [h0] at h1; exact notMem_emptyM _ h1,
        by rw [natToF_zero, sub_self, zero_div]; rfl⟩
    exact ⟨opairM (vZeroM F dim) F.one, opairM_mem_prodM.mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _
      fun _ _ => h0q), one_mem_ratPosSetM F⟩⟩
  have hReqDom_ne : ∃ q : N, q ∈ₘ ReqDom := by
    rcases hB₀_ne with ⟨B₀, hB₀⟩
    exact ⟨opairM (opairM (emptyM N) (emptyM N)) (opairM B₀ (emptyM N)),
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨mem_omegaM_zero, mem_omegaM_zero⟩,
        opairM_mem_prodM.mpr ⟨hB₀, mem_omegaM_zero⟩⟩⟩
  obtain ⟨dec, hdec_fn, hdec_inf⟩ := exists_inf_surj_omegaM hReqDom_cnt hReqDom_ne
  let IsSuccState := IsSuccessorState F hdim U K c r
  -- Initial state `st₀` on `E₀`:
  have hE₀dim_ne : ∃ x : N, x ∈ₘ funsM dim E₀ := ⟨vZeroM F dim, mem_funsM.mpr (mkFuncM_isFunc _
    fun _ _ => hE₀.2.1)⟩
  obtain ⟨ePts₀, hePts₀_fn, hePts₀_surj⟩ := exists_surj_omegaM (cardLeM_funsM_omega hE₀cnt hdim)
    hE₀dim_ne
  obtain ⟨eLoc₀, heLoc₀_fn, heLoc₀_surj⟩ := exists_surj_omegaM (cardLeM_locusSetM F hdim hE₀cnt)
    (locusSetM_nonempty F hdim hdim_ne hE₀)
  let st₀ := opairM (opairM E₀ (opairM (emptyM N) (emptyM N))) (opairM ePts₀ eLoc₀)
  have hst₀_ok : IsSuccState st₀ := by
    dsimp only [IsSuccState, IsSuccessorState, getE, getD, getG, getPts, getLoc, st₀]
    simp only [fstM_opairM, sndM_opairM]
    have hK0 : Kdim ∪ₘ emptyM N = Kdim := extM fun z => by rw [mem_unionM]; simp [notMem_emptyM]
    have hc0 : c ∪ₘ emptyM N = c := extM fun z => by rw [mem_unionM]; simp [notMem_emptyM]
    rw [hK0, hc0]
    exact ⟨trivial, hE₀, hE₀cnt, hKE₀, hrE₀, isFiniteM_empty, emptyM_sub _, fun _ h =>
      (notMem_emptyM _ h).elim,
      ⟨emptyM_sub _, fun _ h => (notMem_emptyM _ h).elim⟩, fun _ h => (notMem_emptyM _ h).elim,
        hc_dist,
      hePts₀_fn, hePts₀_surj, heLoc₀_fn, fun L hL => heLoc₀_surj L ((mem_locusSetM F hdim).mpr hL)⟩
  obtain ⟨Fseq, hF_fn, hF_ok, hF_step, hF_mono⟩ :=
    exists_successorRun F hdim hdim_ne (r := r) hSt_op hc_fn hKdim_subR hdec_fn hst₀_ok
  obtain ⟨K', c', hStage', hKK', hcc', hrK'⟩ :=
    exists_successorLimit F hdim hF_fn hF_ok hF_step hdec_inf hB₀_ne hF_mono hc_fn hc_ball
  refine ⟨opairM K' c', hStage', ?_, ?_⟩
  · simpa only [StageExtendsM, fstM_opairM, sndM_opairM] using And.intro hKK' hcc'
  · simpa only [fstM_opairM] using hrK'

end KunenSucc

end Internal
end Erdos1127
