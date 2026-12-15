/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.KunenLocus

/-!
# Internal Kunen Stages: Base Stage and Successor Stage Inside `N ⊨ ZFC`

Working over an internal complete ordered field `F : CompleteOrderedFieldM N`, positive dimension
`dim ∈ₘ omegaM N` (`dim ≠ emptyM N`), and rational-ball enumeration `U : ω → RatBallSetM F dim`:

1. **Deterministic `WO`-least selection (`woLeastM`, `defFn1_woLeastM`)**:
   turns any `Def2` relation with witnesses inside a fixed ambient set `Amb` into a definable
   function `DefFn1` via `well_order_exists` and `ord_least`.
2. **Stages (`IsStageM`, `StageExtendsM`, `def1_isStageM`)**:
   pairs `⟨K, c⟩` where `K` is a countable Euclidean subfield of `F.R` and `c : K^dim → ω`
   satisfies Ball Constraint, Distinct Pairwise Distances, and Small-Ball-Richness.
3. **Base Stage (`exists_baseStageM`)**:
   constructs a valid stage on `euclidClosureM F ∅` via `omega_rec` and
     `exists_non_isosceles_tripleM`.
4. **Successor Stage (`exists_succStageM`)**:
   given any valid stage `⟨K, c⟩` and any `r ∈ F.R`, constructs a valid extension `⟨K', c'⟩`
   with `r ∈ K'` via `transfinite_rec` of length `ω` using `exists_minLocusM`, `miracle_safetyM`,
   `sub_locus_validBallM`, `axis_disjoint_validBallM`, and `exists_generic_pointM`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section KunenStage

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-! ### 1. Generic Deterministic `WO`-Least Witness Selection (`woLeastM`) -/

/-- Given a well-ordering `e : θ ≃ Amb` and a definable relation `R : N → N → Prop`, return
`e ⬝ₘ β` for the least `β ∈ θ` satisfying `R x (e ⬝ₘ β)`, or `dflt` if none exists. -/
noncomputable def woLeastM (θ e : N) (R : N → N → Prop) (dflt : N) (x : N) : N := by
  classical
  exact if h : ∃ β : N, β ∈ₘ θ ∧ R x (e ⬝ₘ β) ∧ ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ θ ∧ R x (e ⬝ₘ γ))
    then e ⬝ₘ Classical.choose h
    else dflt

lemma defFn1_woLeastM {θ Amb e : N} (hθ : IsOrdinalM θ) (_he : IsBijM e θ Amb)
    {R : N → N → Prop} (hR : Def2 N R) (dflt : N) :
    DefFn1 N (woLeastM θ e R dflt) := by
  have hGood : Def2 N (fun x β => β ∈ₘ θ ∧ R x (e ⬝ₘ β)) := by
    have h3 : Definable N (k := 3) (fun zs => zs 1 ∈ₘ θ ∧ (e ⬝ₘ zs 1) = zs 2 ∧ R (zs 0) (zs 2)) :=
      (Definable.reindex (g := (![1] : Fin 1 → Fin 3)) (Def1.mem_const θ)).and
        ((Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) (DefFn2.fix_left defFn2_appM e)).and
          (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) hR))
    exact (Definable.ex h3).iff_of_equiv fun xs => by
      constructor
      · rintro ⟨y, h1, h2, h3⟩; change (e ⬝ₘ xs 1) = y at h2; exact ⟨h1, h2 ▸ h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨e ⬝ₘ xs 1, h1, rfl, h3⟩
  let Least : N → N → Prop := fun x β => (β ∈ₘ θ ∧ R x (e ⬝ₘ β)) ∧ ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ θ ∧
    R x (e ⬝ₘ γ))
  have hLeast : Def2 N Least :=
    hGood.and (Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02 hGood).not))
  have hHit : Def2 N (fun x y => ∃ β : N, Least x β ∧ (e ⬝ₘ β) = y) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 hLeast).and (Def3.of_def2_12 (DefFn2.fix_left defFn2_appM
      e).swap))
  have hMiss : Def2 N (fun x y => (¬ ∃ β : N, Least x β) ∧ y = dflt) :=
    (Def2.of_def1_left (Def1.ex_of_def2 hLeast).not).and (Def2.of_def1_right (Def1.eq_const dflt))
  refine (hHit.or hMiss).iff_of_equiv fun x y => by
    classical
    unfold woLeastM
    by_cases h : ∃ β : N, Least x β
    · have h' : ∃ β : N, β ∈ₘ θ ∧ R x (e ⬝ₘ β) ∧ ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ θ ∧ R x (e ⬝ₘ γ)) := by
        rcases h with ⟨β, ⟨h1, h2⟩, h3⟩; exact ⟨β, h1, h2, h3⟩
      rw [dite_eq_left_of_eq_true (eq_true h')]
      have hs := Classical.choose_spec h'
      constructor
      · rintro (⟨β, hLβ, heβ⟩ | ⟨hnot, _⟩)
        · have heq : Classical.choose h' = β := by
            rcases ord_trichotomy (isOrdinalM_mem hθ hs.1) (isOrdinalM_mem hθ hLβ.1.1) with hlt
              | heq | hgt
            · exact (hLβ.2 _ hlt ⟨hs.1, hs.2.1⟩).elim
            · exact heq
            · exact (hs.2.2 _ hgt hLβ.1).elim
          rw [heq]; exact heβ
        · exact (hnot h).elim
      · rintro rfl
        exact Or.inl ⟨Classical.choose h', ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, rfl⟩
    · have h' : ¬ ∃ β : N, β ∈ₘ θ ∧ R x (e ⬝ₘ β) ∧ ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ θ ∧ R x (e ⬝ₘ γ)) := by
        rintro ⟨β, h1, h2, h3⟩; exact h ⟨β, ⟨h1, h2⟩, h3⟩
      rw [dite_eq_right_of_eq_false (eq_false h')]
      constructor
      · rintro (⟨β, hLβ, _⟩ | ⟨_, hy⟩)
        · exact (h ⟨β, hLβ⟩).elim
        · exact hy.symm
      · intro hy; exact Or.inr ⟨h, hy.symm⟩

lemma woLeastM_spec {θ Amb e : N} (hθ : IsOrdinalM θ) (he : IsBijM e θ Amb)
    {R : N → N → Prop} (hR : Def2 N R) (dflt x : N)
    (hex : ∃ y : N, y ∈ₘ Amb ∧ R x y) :
    woLeastM θ e R dflt x ∈ₘ Amb ∧ R x (woLeastM θ e R dflt x) := by
  have hGood : Def1 N (fun β => β ∈ₘ θ ∧ R x (e ⬝ₘ β)) := by
    have h2 : Def2 N (fun β y => β ∈ₘ θ ∧ (e ⬝ₘ β) = y ∧ R x y) :=
      (Def2.of_def1_left (Def1.mem_const θ)).and
        ((DefFn2.fix_left defFn2_appM e).and (Def2.of_def1_right (Def1.of_def2_left x hR)))
    exact (Def1.ex_of_def2 h2).iff_of_equiv fun β =>
      ⟨fun ⟨y, h1, h2, h3⟩ => ⟨h1, h2 ▸ h3⟩, fun ⟨h1, h3⟩ => ⟨e ⬝ₘ β, h1, rfl, h3⟩⟩
  rcases hex with ⟨y, hyAmb, hRxy⟩
  rcases he.2 y hyAmb with ⟨β₀, hβ₀θ, heβ₀⟩
  obtain ⟨β, _, ⟨hβθ, hRβ⟩, hmin⟩ := ord_least hGood ⟨β₀, isOrdinalM_mem hθ hβ₀θ, hβ₀θ,
    heβ₀.symm ▸ hRxy⟩
  have h' : ∃ β : N, β ∈ₘ θ ∧ R x (e ⬝ₘ β) ∧ ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ θ ∧ R x (e ⬝ₘ γ)) :=
    ⟨β, hβθ, hRβ, hmin⟩
  classical
  unfold woLeastM
  rw [dite_eq_left_of_eq_true (eq_true h')]
  have hs := Classical.choose_spec h'
  exact ⟨appM_mem he.1.1 hs.1, hs.2.1⟩

/-! ### 2. Definable Predicates for Loci, Valid Balls, and Stages -/

/-- `Def4` for `linCombM F dim d c basis = y` on valid inputs `(d ∈ ω, c : d → F.R, basis : d →
  F.R^dim)`. -/
lemma def4_linCombM_on (F : CompleteOrderedFieldM N) {dim : N} (_hdim : dim ∈ₘ omegaM N) :
    Definable N (k := 4) (fun zs =>
      zs 0 ∈ₘ omegaM N ∧ IsFuncM (zs 1) (zs 0) F.R ∧ IsFuncM (zs 2) (zs 0) (funsM dim F.R) ∧
      linCombM F dim (zs 0) (zs 1) (zs 2) = zs 3) := by
  let IsLCSeq : (Fin 5 → N) → Prop := fun ws =>
    ws 0 ∈ₘ omegaM N ∧ IsFuncM (ws 1) (ws 0) F.R ∧ IsFuncM (ws 2) (ws 0) (funsM dim F.R) ∧
    IsFuncM (ws 4) (succOrdM (ws 0)) (funsM dim F.R) ∧
    (ws 4 ⬝ₘ emptyM N) = vZeroM F dim ∧
    (ws 4 ⬝ₘ ws 0) = ws 3 ∧
    ∀ j : N, j ∈ₘ ws 0 →
      (ws 4 ⬝ₘ succOrdM j) = vAddM F dim (ws 4 ⬝ₘ j) (vScaleM F dim (ws 1 ⬝ₘ j) (ws 2 ⬝ₘ j))
  have hIsLCSeq : Definable N (k := 5) IsLCSeq := by
    have hStep : Definable N (k := 6) (fun us =>
        us 5 ∈ₘ us 0 →
        ∃ sj cj vj sc prev next : N,
          succOrdM (us 5) = sj ∧ (us 1 ⬝ₘ us 5) = cj ∧ (us 2 ⬝ₘ us 5) = vj ∧
          vScaleM F dim cj vj = sc ∧ (us 4 ⬝ₘ us 5) = prev ∧
          vAddM F dim prev sc = next ∧ (us 4 ⬝ₘ sj) = next) := by
      have hBody : Definable N (k := 12) (fun vs =>
          succOrdM (vs 5) = vs 6 ∧ (vs 1 ⬝ₘ vs 5) = vs 7 ∧ (vs 2 ⬝ₘ vs 5) = vs 8 ∧
          vScaleM F dim (vs 7) (vs 8) = vs 9 ∧ (vs 4 ⬝ₘ vs 5) = vs 10 ∧
          vAddM F dim (vs 10) (vs 9) = vs 11 ∧ (vs 4 ⬝ₘ vs 6) = vs 11) :=
        (Definable.reindex (g := (![5, 6] : Fin 2 → Fin 12)) defFn1_succOrdM).and
          ((Definable.reindex (g := (![1, 5, 7] : Fin 3 → Fin 12)) defFn2_appM).and
            ((Definable.reindex (g := (![2, 5, 8] : Fin 3 → Fin 12)) defFn2_appM).and
              ((Definable.reindex (g := (![7, 8, 9] : Fin 3 → Fin 12)) (defFn2_vScaleM F dim)).and
                ((Definable.reindex (g := (![4, 5, 10] : Fin 3 → Fin 12)) defFn2_appM).and
                  ((Definable.reindex (g := (![10, 9, 11] : Fin 3 → Fin 12)) (defFn2_vAddM F
                    dim)).and
                    (Definable.reindex (g := (![4, 6, 11] : Fin 3 → Fin 12)) defFn2_appM))))))
      exact (Definable.reindex (g := (![5, 0] : Fin 2 → Fin 6)) Def2.mem).imp
        (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
          hBody))))))
    have hStep' : Definable N (k := 5) (fun ws =>
        ∀ j : N, j ∈ₘ ws 0 →
          (ws 4 ⬝ₘ succOrdM j) = vAddM F dim (ws 4 ⬝ₘ j) (vScaleM F dim (ws 1 ⬝ₘ j) (ws 2 ⬝ₘ j))) :=
      (Definable.all hStep).iff_of_equiv fun ws => by
        constructor
        · intro h j hj
          rcases h j hj with ⟨sj, cj, vj, sc, prev, next, h1, h2, h3, h4, h5, h6, h7⟩
          change succOrdM j = sj at h1; change (ws 1 ⬝ₘ j) = cj at h2; change (ws 2 ⬝ₘ j) = vj at h3
          change vScaleM F dim cj vj = sc at h4; change (ws 4 ⬝ₘ j) = prev at h5
          change vAddM F dim prev sc = next at h6
          subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; exact h7
        · intro h j hj; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h j hj⟩
    have hFuncSeq : Definable N (k := 5) (fun ws => IsFuncM (ws 4) (succOrdM (ws 0))
      (funsM dim F.R)) := by
      have h6 : Definable N (k := 6) (fun us => succOrdM (us 0) = us 5 ∧ IsFuncM (us 4) (us 5)
        (funsM dim F.R)) :=
        (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 6)) defFn1_succOrdM).and
          (Definable.reindex (g := (![4, 5] : Fin 2 → Fin 6)) (Def2.of_def3_third (funsM dim F.R)
            def3_isFuncM))
      exact (Definable.ex h6).iff_of_equiv fun ws => by
        constructor
        · rintro ⟨sd, h1, h2⟩; change succOrdM (ws 0) = sd at h1; exact h1 ▸ h2
        · intro h; exact ⟨succOrdM (ws 0), rfl, h⟩
    have hZero : Definable N (k := 5) (fun ws => (ws 4 ⬝ₘ emptyM N) = vZeroM F dim) :=
      Definable.reindex (g := (![4] : Fin 1 → Fin 5))
        ((Def1.eq_const (vZeroM F dim)).comp_fn (DefFn2.fix_right defFn2_appM (emptyM N)))
    have hEnd : Definable N (k := 5) (fun ws => (ws 4 ⬝ₘ ws 0) = ws 3) :=
      Definable.reindex (g := (![4, 0, 3] : Fin 3 → Fin 5)) defFn2_appM
    exact (Definable.reindex (g := (![0] : Fin 1 → Fin 5)) (Def1.mem_const (omegaM N))).and
      ((Definable.reindex (g := (![1, 0] : Fin 2 → Fin 5)) (Def2.of_def3_third F.R
        def3_isFuncM)).and
        ((Definable.reindex (g := (![2, 0] : Fin 2 → Fin 5)) (Def2.of_def3_third (funsM dim F.R)
          def3_isFuncM)).and
          (hFuncSeq.and (hZero.and (hEnd.and hStep')))))
  refine (Definable.ex hIsLCSeq).iff_of_equiv fun zs => by
    constructor
    · rintro ⟨seq, hdω, hc, hb, hseq_fn, h0, hend, hstep⟩
      change zs 0 ∈ₘ omegaM N at hdω
      change IsFuncM (zs 1) (zs 0) F.R at hc
      change IsFuncM (zs 2) (zs 0) (funsM dim F.R) at hb
      change IsFuncM seq (succOrdM (zs 0)) (funsM dim F.R) at hseq_fn
      change (seq ⬝ₘ emptyM N) = vZeroM F dim at h0
      change (seq ⬝ₘ zs 0) = zs 3 at hend
      change ∀ j : N, j ∈ₘ zs 0 → (seq ⬝ₘ succOrdM j) = vAddM F dim (seq ⬝ₘ j) (vScaleM F dim
        (zs 1 ⬝ₘ j) (zs 2 ⬝ₘ j)) at hstep
      refine ⟨hdω, hc, hb, ?_⟩
      let Q : N → Prop := fun j => j ⊆ₘ zs 0 → (seq ⬝ₘ j) = linCombM F dim j (zs 1) (zs 2)
      have hQ : Def1 N Q :=
        (Def1.of_def2_right (zs 0) def2_subM).imp
          ((Def1.ex_of_def2 ((DefFn2.fix_left defFn2_appM seq).and
            ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim (zs 1) (zs 2))).comp
              defFn1_sndM))).iff_of_equiv fun j =>
            ⟨fun ⟨y, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨seq ⬝ₘ j, rfl, h.symm⟩⟩)
      have heq := omegaM_ind hQ
        (fun _ => h0.trans (linCombM_zero F dim (zs 1) (zs 2)).symm)
        (fun j hj ih hsj => by
          have hjd : j ∈ₘ zs 0 := hsj j (mem_succOrdM.mpr (Or.inl rfl))
          have hjsub : j ⊆ₘ zs 0 := fun u hu => hsj u (mem_succOrdM.mpr (Or.inr hu))
          rw [hstep j hjd, ih hjsub, linCombM_succ F dim (zs 1) (zs 2) hj])
        (zs 0) hdω (subM_refl (zs 0))
      exact heq.symm.trans hend
    · rintro ⟨hdω, hc, hb, hEq⟩
      let seq := mkFuncM (succOrdM (zs 0)) (f := fun j => linCombM F dim j (zs 1) (zs 2))
        ((DefFn2.fix_left defFn2_appM (linCombSeqM F dim (zs 1) (zs 2))).comp defFn1_sndM)
      have hseq_fn : IsFuncM seq (succOrdM (zs 0)) (funsM dim F.R) :=
        mkFuncM_isFunc _ fun j hj => by
          have hjsub : j ⊆ₘ zs 0 := by
            rcases mem_succOrdM.mp hj with rfl | hjd
            · exact subM_refl _
            · exact (isOrdinalM_mem omegaM_isOrdinal hdω).1 j hjd
          have hjω : j ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdω) j hj
          exact mem_funsM.mpr (linCombM_isFunc F hdω hc hb j hjsub hjω)
      have h0in : emptyM N ∈ₘ succOrdM (zs 0) := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero)
            (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hdω)) with hlt | heq | hgt
        · exact hlt
        · exact (notMem_emptyM (zs 0) (heq ▸ mem_succOrdM.mpr (Or.inl rfl))).elim
        · exact (notMem_emptyM _ hgt).elim
      refine ⟨seq, hdω, hc, hb, hseq_fn,
        (mkFuncM_app' hseq_fn h0in).trans (linCombM_zero F dim (zs 1) (zs 2)),
        (mkFuncM_app' hseq_fn (mem_succOrdM.mpr (Or.inl rfl))).trans hEq, fun j hj => ?_⟩
      change j ∈ₘ zs 0 at hj
      change (seq ⬝ₘ succOrdM j) = vAddM F dim (seq ⬝ₘ j) (vScaleM F dim (zs 1 ⬝ₘ j) (zs 2 ⬝ₘ j))
      have hjω : j ∈ₘ omegaM N := omegaM_isOrdinal.1 _ hdω j hj
      have hsin : succOrdM j ∈ₘ succOrdM (zs 0) := by
        rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hjω))
            (isOrdinalM_mem omegaM_isOrdinal hdω) with hlt | heq | hgt
        · exact mem_succOrdM.mpr (Or.inr hlt)
        · exact mem_succOrdM.mpr (Or.inl heq)
        · rcases mem_succOrdM.mp hgt with heq | hlt
          · exact (mem_irreflM _ (heq ▸ hj)).elim
          · exact (mem_irreflM _ ((isOrdinalM_mem omegaM_isOrdinal hdω).1 j hj _ hlt)).elim
      rw [mkFuncM_app' hseq_fn hsin, mkFuncM_app' hseq_fn (mem_succOrdM.mpr (Or.inr hj)),
          linCombM_succ F dim (zs 1) (zs 2) hjω]

/-- `Def2` for `(K, L) ↦ IsLocusM F dim K L`. -/
lemma def2_isLocusM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def2 N (fun K L => IsLocusM F dim K L) := by
  have hRad : Def3 N (fun K d radOpt => radOpt = emptyM N ∨
      ∃ R0 : N, radOpt = singM R0 ∧ R0 ∈ₘ K ∧ opairM F.zero R0 ∈ₘ F.le ∧ R0 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ d) := by
    have h4 : Definable N (k := 4) (fun zs =>
        -- 0=K, 1=d, 2=radOpt, 3=R0
        singM (zs 3) = zs 2 ∧ zs 3 ∈ₘ zs 0 ∧ opairM F.zero (zs 3) ∈ₘ F.le ∧ zs 3 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ zs 1) :=
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) defFn1_singM).and
        ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem).and
          ((Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.of_def2_left F.zero
            (ElemM.def2_leF F))).and
            ((Definable.reindex (g := (![3] : Fin 1 → Fin 4)) (Def1.eq_const F.zero).not).and
              (Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.const_mem (succOrdM
                (emptyM N)))))))
    have hSph : Def3 N (fun K d radOpt => ∃ R0 : N, radOpt = singM R0 ∧ R0 ∈ₘ K ∧
        opairM F.zero R0 ∈ₘ F.le ∧ R0 ≠ F.zero ∧ succOrdM (emptyM N) ∈ₘ d) :=
      (Definable.ex h4).iff_of_equiv fun xs =>
        ⟨fun ⟨R0, h1, h2⟩ => ⟨R0, h1.symm, h2⟩, fun ⟨R0, h1, h2⟩ => ⟨R0, h1.symm, h2⟩⟩
    exact (Def3.of_def1_2 (Def1.eq_const (emptyM N))).or hSph
  have hBasisK : Def3 N (fun K d basis => ∀ i : N, i ∈ₘ d → IsFuncM (basis ⬝ₘ i) dim K) := by
    have h5 : Definable N (k := 5) (fun zs =>
        -- 0=K, 1=d, 2=basis, 3=i, 4=vi
        (zs 2 ⬝ₘ zs 3) = zs 4 ∧ IsFuncM (zs 4) dim (zs 0)) :=
      (Definable.reindex (g := (![2, 3, 4] : Fin 3 → Fin 5)) defFn2_appM).and
        (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 5))
          (Definable.fix_last dim (Definable.reindex (g := (![0, 2, 1] : Fin 3 →
            Fin 3)) def3_isFuncM)))
    have h4 : Definable N (k := 4) (fun zs => zs 3 ∈ₘ zs 1 → IsFuncM (zs 2 ⬝ₘ zs 3) dim (zs 0)) :=
      (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) Def2.mem).imp
        ((Definable.ex h5).iff_of_equiv fun xs =>
          ⟨fun ⟨vi, h1, h2⟩ => by change (xs 2 ⬝ₘ xs 3) = vi at h1; exact h1 ▸ h2,
           fun h => ⟨xs 2 ⬝ₘ xs 3, rfl, h⟩⟩)
    exact Definable.all h4
  have hBody : Definable N (k := 6) (fun zs =>
      -- 0=K, 1=L, 2=d, 3=base, 4=basis, 5=radOpt
      (∃ p1 p2 : N, opairM (zs 4) (zs 5) = p1 ∧ opairM (zs 3) p1 = p2 ∧ opairM (zs 2) p2 = zs 1) ∧
      zs 2 ∈ₘ succOrdM dim ∧ zs 2 ≠ emptyM N ∧
      IsFuncM (zs 3) dim (zs 0) ∧
      IsOrthonormalM F dim (zs 2) (zs 4) ∧
      (∀ i : N, i ∈ₘ zs 2 → IsFuncM (zs 4 ⬝ₘ i) dim (zs 0)) ∧
      (zs 5 = emptyM N ∨ ∃ R0 : N, zs 5 = singM R0 ∧ R0 ∈ₘ zs 0 ∧ opairM F.zero R0 ∈ₘ F.le ∧
        R0 ≠ F.zero ∧
        succOrdM (emptyM N) ∈ₘ zs 2)) := by
    have hPack : Definable N (k := 6) (fun zs =>
        ∃ p1 p2 : N, opairM (zs 4) (zs 5) = p1 ∧ opairM (zs 3) p1 = p2 ∧ opairM (zs 2) p2 = zs 1) :=
      Definable.ex (Definable.ex
        ((Definable.reindex (g := (![4, 5, 6] : Fin 3 → Fin 8)) defFn2_opairM).and
          ((Definable.reindex (g := (![3, 6, 7] : Fin 3 → Fin 8)) defFn2_opairM).and
            (Definable.reindex (g := (![2, 7, 1] : Fin 3 → Fin 8)) defFn2_opairM))))
    have hBaseK : Definable N (k := 6) (fun zs => IsFuncM (zs 3) dim (zs 0)) :=
      Definable.reindex (g := (![3, 0] : Fin 2 → Fin 6))
        (Definable.fix_last dim (Definable.reindex (g := (![0, 2, 1] : Fin 3 →
          Fin 3)) def3_isFuncM))
    exact hPack.and
      ((Definable.reindex (g := (![2] : Fin 1 → Fin 6)) (Def1.mem_const (succOrdM dim))).and
        ((Definable.reindex (g := (![2] : Fin 1 → Fin 6)) (Def1.eq_const (emptyM N)).not).and
          (hBaseK.and
            ((Definable.reindex (g := (![2, 4] : Fin 2 → Fin 6)) (def2_isOrthonormalM F hdim)).and
              ((Definable.reindex (g := (![0, 2, 4] : Fin 3 → Fin 6)) hBasisK).and
                (Definable.reindex (g := (![0, 2, 5] : Fin 3 → Fin 6)) hRad))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex hBody)))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨d, base, basis, radOpt, ⟨p1, p2, hp1, hp2, hp3⟩, hd1, hd2, hb, ho, hbk, hrad⟩
      change opairM basis radOpt = p1 at hp1; change opairM base p1 = p2 at hp2; change opairM d
        p2 = xs 1 at hp3
      subst hp1; subst hp2
      exact ⟨d, base, basis, radOpt, hp3.symm, hd1, hd2, mem_funsM.mpr hb, ho,
        fun i hi => mem_funsM.mpr (hbk i hi), hrad⟩
    · rintro ⟨d, base, basis, radOpt, hL, hd1, hd2, hb, ho, hbk, hrad⟩
      exact ⟨d, base, basis, radOpt, ⟨_, _, rfl, rfl, hL.symm⟩, hd1, hd2, mem_funsM.mp hb, ho,
        fun i hi => mem_funsM.mp (hbk i hi), hrad⟩

/-- `Def3` for `(K, x, L) ↦ IsLocusM F dim K L ∧ MemLocusM F dim x L` (when `K ⊆ F.R`). -/
lemma def3_isLocus_memLocusM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def3 N (fun K x L => K ⊆ₘ F.R ∧ IsLocusM F dim K L ∧ MemLocusM F dim x L) := by
  have hUnpack : Definable N (k := 7) (fun zs =>
      -- 0=K, 1=x, 2=L, 3=d, 4=base, 5=basis, 6=radOpt
      (∃ p1 p2 : N, opairM (zs 5) (zs 6) = p1 ∧ opairM (zs 4) p1 = p2 ∧ opairM (zs 3) p2 = zs 2) ∧
      zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 2) ∧ zs 1 ∈ₘ funsM dim F.R ∧
      (∃ c y : N, (zs 3 ∈ₘ omegaM N ∧ IsFuncM c (zs 3) F.R ∧ IsFuncM (zs 5) (zs 3) (funsM dim F.R) ∧
        linCombM F dim (zs 3) c (zs 5) = y) ∧ vAddM F dim (zs 4) y = zs 1) ∧
      (∀ R0 : N, R0 ∈ₘ zs 6 → zs 1 ∈ₘ funsM dim F.R ∧ zs 4 ∈ₘ funsM dim F.R ∧ sqDistM F dim (zs 1)
        (zs 4) = R0)) := by
    have hPack : Definable N (k := 7) (fun zs =>
        ∃ p1 p2 : N, opairM (zs 5) (zs 6) = p1 ∧ opairM (zs 4) p1 = p2 ∧ opairM (zs 3) p2 = zs 2) :=
      Definable.ex (Definable.ex
        ((Definable.reindex (g := (![5, 6, 7] : Fin 3 → Fin 9)) defFn2_opairM).and
          ((Definable.reindex (g := (![4, 7, 8] : Fin 3 → Fin 9)) defFn2_opairM).and
            (Definable.reindex (g := (![3, 8, 2] : Fin 3 → Fin 9)) defFn2_opairM))))
    have hCombo : Definable N (k := 7) (fun zs =>
        ∃ c y : N, (zs 3 ∈ₘ omegaM N ∧ IsFuncM c (zs 3) F.R ∧ IsFuncM (zs 5) (zs 3)
          (funsM dim F.R) ∧
          linCombM F dim (zs 3) c (zs 5) = y) ∧ vAddM F dim (zs 4) y = zs 1) :=
      Definable.ex (Definable.ex
        ((Definable.reindex (g := (![3, 7, 5, 8] : Fin 4 → Fin 9)) (def4_linCombM_on F hdim)).and
          (Definable.reindex (g := (![4, 8, 1] : Fin 3 → Fin 9)) (defFn2_vAddM F dim))))
    have hSph : Definable N (k := 7) (fun zs =>
        ∀ R0 : N, R0 ∈ₘ zs 6 → zs 1 ∈ₘ funsM dim F.R ∧ zs 4 ∈ₘ funsM dim F.R ∧ sqDistM F dim
          (zs 1) (zs 4) = R0) :=
      Definable.all
        ((Definable.reindex (g := (![7, 6] : Fin 2 → Fin 8)) Def2.mem).imp
          (Definable.reindex (g := (![1, 4, 7] : Fin 3 → Fin 8)) (def3_sqDistM_on F hdim)))
    exact hPack.and
      ((Definable.reindex (g := (![0] : Fin 1 → Fin 7)) (Def1.of_def2_right F.R def2_subM)).and
        ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 7)) (def2_isLocusM F hdim)).and
          ((Definable.reindex (g := (![1] : Fin 1 → Fin 7)) (Def1.mem_const (funsM dim F.R))).and
            (hCombo.and hSph))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex hUnpack)))).iff_of_equiv
    fun xs => by
    constructor
    · rintro ⟨d, base, basis, radOpt, ⟨p1, p2, hp1, hp2, hp3⟩, hKR, hL, hxR, ⟨c, y, ⟨_, hc, _,
      hlc⟩, hadd⟩, hsph⟩
      change opairM basis radOpt = p1 at hp1; change opairM base p1 = p2 at hp2; change opairM d
        p2 = xs 2 at hp3
      change xs 0 ⊆ₘ F.R at hKR; change IsLocusM F dim (xs 0) (xs 2) at hL; change xs 1 ∈ₘ funsM
        dim F.R at hxR
      change IsFuncM c d F.R at hc; change linCombM F dim d c basis = y at hlc; change vAddM F dim
        base y = xs 1 at hadd
      change ∀ R0 : N, R0 ∈ₘ radOpt → xs 1 ∈ₘ funsM dim F.R ∧ base ∈ₘ funsM dim F.R ∧
        sqDistM F dim (xs 1) base = R0 at hsph
      subst hp1; subst hp2
      refine ⟨hKR, hL, ?_⟩
      rw [← hp3]; simp only [MemLocusM, fstM_opairM, sndM_opairM]
      exact ⟨hxR, ⟨c, hc, by rw [← hadd, hlc]⟩, fun R0 hR0 => (hsph R0 hR0).2.2⟩
    · rintro ⟨hKR, hL, hxL⟩
      rcases hL with ⟨d, base, basis, radOpt, hLeq, hd1, hd2, hbaseK, ho, hbk, hrad⟩
      have hdω : d ∈ₘ omegaM N := omegaM_isOrdinal.1 _ (mem_omegaM_succ hdim) d hd1
      have hbaseR : base ∈ₘ funsM dim F.R := mem_funsM.mpr (funsM_sub_R hKR hbaseK)
      rw [hLeq] at hxL; simp only [MemLocusM, fstM_opairM, sndM_opairM] at hxL
      rcases hxL with ⟨hxR, ⟨c, hc, hxeq⟩, hsph⟩
      refine ⟨d, base, basis, radOpt, ⟨_, _, rfl, rfl, hLeq.symm⟩, hKR,
        ⟨d, base, basis, radOpt, hLeq, hd1, hd2, hbaseK, ho, hbk, hrad⟩, hxR,
        ⟨c, linCombM F dim d c basis, ⟨hdω, hc, ho.1, rfl⟩, hxeq.symm⟩,
        fun R0 hR0 => ⟨hxR, hbaseR, hsph R0 hR0⟩⟩

/-- `Def3` for `(K, L, B) ↦ K ⊆ F.R ∧ IsLocusM F dim K L ∧ ValidBallM F dim L B`. -/
lemma def3_isLocus_validBallM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def3 N (fun K L B => K ⊆ₘ F.R ∧ IsLocusM F dim K L ∧ ValidBallM F dim L B) := by
  have hMeet : Def3 N (fun K L B => ∃ p : N, MemBallM F dim p B ∧ (K ⊆ₘ F.R ∧ IsLocusM F dim K L ∧
    MemLocusM F dim p L)) := by
    have h4 : Definable N (k := 4) (fun zs =>
        MemBallM F dim (zs 3) (zs 2) ∧ (zs 0 ⊆ₘ F.R ∧ IsLocusM F dim (zs 0) (zs 1) ∧
          MemLocusM F dim (zs 3) (zs 1))) :=
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (def2_memBallM F hdim)).and
        (Definable.reindex (g := (![0, 3, 1] : Fin 3 → Fin 4)) (def3_isLocus_memLocusM F hdim))
    exact Definable.ex h4
  have hRadCond : Def2 N (fun L B =>
      ∀ R0 : N, R0 ∈ₘ sndM (sndM (sndM L)) →
        let r2 := F.mul ⬝ₘ opairM (sndM B) (sndM B)
        let r4 := F.add ⬝ₘ opairM (F.add ⬝ₘ opairM r2 r2) (F.add ⬝ₘ opairM r2 r2)
        opairM r4 R0 ∈ₘ F.le ∧ r4 ≠ R0) := by
    have hBody : Definable N (k := 8) (fun zs =>
        -- 0=L, 1=B, 2=R0, 3=radOpt, 4=r, 5=r2, 6=r22, 7=r4
        sndM (sndM (sndM (zs 0))) = zs 3 ∧ sndM (zs 1) = zs 4 ∧
        (F.mul ⬝ₘ opairM (zs 4) (zs 4)) = zs 5 ∧ (F.add ⬝ₘ opairM (zs 5) (zs 5)) = zs 6 ∧
        (F.add ⬝ₘ opairM (zs 6) (zs 6)) = zs 7 ∧
        (zs 2 ∈ₘ zs 3 → opairM (zs 7) (zs 2) ∈ₘ F.le ∧ zs 7 ≠ zs 2)) :=
      (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 8)) ((defFn1_sndM.comp defFn1_sndM).comp
        defFn1_sndM)).and
        ((Definable.reindex (g := (![1, 4] : Fin 2 → Fin 8)) defFn1_sndM).and
          ((Definable.reindex (g := (![4, 4, 5] : Fin 3 → Fin 8)) (ElemM.defFn2_mulF F)).and
            ((Definable.reindex (g := (![5, 5, 6] : Fin 3 → Fin 8)) (ElemM.defFn2_addF F)).and
              ((Definable.reindex (g := (![6, 6, 7] : Fin 3 → Fin 8)) (ElemM.defFn2_addF F)).and
                ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 8)) Def2.mem).imp
                  ((Definable.reindex (g := (![7, 2] : Fin 2 → Fin 8)) (ElemM.def2_leF F)).and
                    (Definable.reindex (g := (![7, 2] : Fin 2 → Fin 8)) Def2.eq.not)))))))
    have h3 : Def3 N (fun L B R0 => R0 ∈ₘ sndM (sndM (sndM L)) →
        let r2 := F.mul ⬝ₘ opairM (sndM B) (sndM B)
        let r4 := F.add ⬝ₘ opairM (F.add ⬝ₘ opairM r2 r2) (F.add ⬝ₘ opairM r2 r2)
        opairM r4 R0 ∈ₘ F.le ∧ r4 ≠ R0) :=
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
        hBody))))).iff_of_equiv fun xs => by
        constructor
        · rintro ⟨ro, r, r2, r22, r4, h1, h2, h3, h4, h5, h6⟩
          change sndM (sndM (sndM (xs 0))) = ro at h1; change sndM (xs 1) = r at h2
          change (F.mul ⬝ₘ opairM r r) = r2 at h3; change (F.add ⬝ₘ opairM r2 r2) = r22 at h4
          change (F.add ⬝ₘ opairM r22 r22) = r4 at h5
          subst h1; subst h2; subst h3; subst h4; subst h5; exact h6
        · intro h; exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, h⟩
    exact Def2.all_of_def3 h3
  exact ((Def3.of_def1_0 (Def1.of_def2_right F.R def2_subM)).and
    ((Def3.of_def2_01 (def2_isLocusM F hdim)).and
      ((Def3.of_def1_2 (Def1.mem_const (RatBallSetM F dim))).and
        (hMeet.and (Def3.of_def2_12 hRadCond))))).iff_of_equiv fun K L B => by
    constructor
    · rintro ⟨hKR, hL, hB, ⟨p, hpB, _, _, hpL⟩, hrad⟩; exact ⟨hKR, hL, hB, ⟨p, hpB, hpL⟩, hrad⟩
    · rintro ⟨hKR, hL, hB, ⟨p, hpB, hpL⟩, hrad⟩; exact ⟨hKR, hL, hB, ⟨p, hpB, hKR, hL, hpL⟩, hrad⟩

/-- `Def2` for `(S, c) ↦ S ⊆ funsM dim F.R ∧ DistinctOnM F dim S c`. -/
lemma def2_distinctOnM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) :
    Def2 N (fun S c => S ⊆ₘ funsM dim F.R ∧ DistinctOnM F dim S c) := by
  have hBody : Definable N (k := 8) (fun zs =>
      -- 0=S, 1=c, 2=x, 3=y, 4=u, 5=v, 6=k, 7=d
      (zs 2 ∈ₘ zs 0 ∧ zs 3 ∈ₘ zs 0 ∧ zs 4 ∈ₘ zs 0 ∧ zs 5 ∈ₘ zs 0 ∧
       (zs 1 ⬝ₘ zs 2) = zs 6 ∧ (zs 1 ⬝ₘ zs 3) = zs 6 ∧ (zs 1 ⬝ₘ zs 4) = zs 6 ∧ (zs 1 ⬝ₘ zs 5) =
         zs 6 ∧
       zs 2 ≠ zs 3 ∧ zs 4 ≠ zs 5 ∧
       (zs 2 ∈ₘ funsM dim F.R ∧ zs 3 ∈ₘ funsM dim F.R ∧ sqDistM F dim (zs 2) (zs 3) = zs 7) ∧
       (zs 4 ∈ₘ funsM dim F.R ∧ zs 5 ∈ₘ funsM dim F.R ∧ sqDistM F dim (zs 4) (zs 5) = zs 7)) →
      ((zs 2 = zs 4 ∧ zs 3 = zs 5) ∨ (zs 2 = zs 5 ∧ zs 3 = zs 4))) :=
    ((Definable.reindex (g := (![2, 0] : Fin 2 → Fin 8)) Def2.mem).and
      ((Definable.reindex (g := (![3, 0] : Fin 2 → Fin 8)) Def2.mem).and
        ((Definable.reindex (g := (![4, 0] : Fin 2 → Fin 8)) Def2.mem).and
          ((Definable.reindex (g := (![5, 0] : Fin 2 → Fin 8)) Def2.mem).and
            ((Definable.reindex (g := (![1, 2, 6] : Fin 3 → Fin 8)) defFn2_appM).and
              ((Definable.reindex (g := (![1, 3, 6] : Fin 3 → Fin 8)) defFn2_appM).and
                ((Definable.reindex (g := (![1, 4, 6] : Fin 3 → Fin 8)) defFn2_appM).and
                  ((Definable.reindex (g := (![1, 5, 6] : Fin 3 → Fin 8)) defFn2_appM).and
                    ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 8)) Def2.eq.not).and
                      ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 8)) Def2.eq.not).and
                        ((Definable.reindex (g := (![2, 3, 7] : Fin 3 → Fin 8)) (def3_sqDistM_on F
                          hdim)).and
                          (Definable.reindex (g := (![4, 5, 7] : Fin 3 → Fin 8)) (def3_sqDistM_on
                            F hdim))))))))))))).imp
      (((Definable.reindex (g := (![2, 4] : Fin 2 → Fin 8)) Def2.eq).and
          (Definable.reindex (g := (![3, 5] : Fin 2 → Fin 8)) Def2.eq)).or
        ((Definable.reindex (g := (![2, 5] : Fin 2 → Fin 8)) Def2.eq).and
          (Definable.reindex (g := (![3, 4] : Fin 2 → Fin 8)) Def2.eq)))
  have hAll : Def2 N (fun S c => ∀ x y u v k d : N,
      (x ∈ₘ S ∧ y ∈ₘ S ∧ u ∈ₘ S ∧ v ∈ₘ S ∧
       (c ⬝ₘ x) = k ∧ (c ⬝ₘ y) = k ∧ (c ⬝ₘ u) = k ∧ (c ⬝ₘ v) = k ∧
       x ≠ y ∧ u ≠ v ∧
       (x ∈ₘ funsM dim F.R ∧ y ∈ₘ funsM dim F.R ∧ sqDistM F dim x y = d) ∧
       (u ∈ₘ funsM dim F.R ∧ v ∈ₘ funsM dim F.R ∧ sqDistM F dim u v = d)) →
      ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :=
    Definable.all (Definable.all (Definable.all (Definable.all (Definable.all (Definable.all
      hBody)))))
  exact ((Def2.of_def1_left (Def1.of_def2_right (funsM dim F.R) def2_subM)).and hAll).iff_of_equiv
    fun S c => by
    constructor
    · rintro ⟨hSsub, hA⟩
      refine ⟨hSsub, fun x y u v hx hy hu hv h1 h2 h3 hxy huv hsd => ?_⟩
      exact hA x y u v (c ⬝ₘ x) (sqDistM F dim x y)
        ⟨hx, hy, hu, hv, rfl, h1.symm, h2.symm, h3.symm, hxy, huv,
          ⟨hSsub x hx, hSsub y hy, rfl⟩, ⟨hSsub u hu, hSsub v hv, hsd.symm⟩⟩
    · rintro ⟨hSsub, hD⟩
      refine ⟨hSsub, fun x y u v k d ⟨hx, hy, hu, hv, h1, h2, h3, h4, hxy, huv, ⟨_, _, hsd1⟩, ⟨_,
        _, hsd2⟩⟩ => ?_⟩
      exact hD x y u v hx hy hu hv (h1.trans h2.symm) (h1.trans h3.symm) (h1.trans h4.symm) hxy
        huv (hsd1.trans hsd2.symm)

/-- Ambient set containing all Kunen stages `⟨K, c⟩`: `𝒫(F.R) × 𝒫(F.R^dim × ω)`. -/
noncomputable def StageAmbM (F : CompleteOrderedFieldM N) (dim : N) : N :=
  powersetM F.R ×ₘ powersetM (funsM dim F.R ×ₘ omegaM N)

/-- Small-Ball-Richness of a coloring `c : K^dim → ω` for every `K`-locus `L` and valid ball `B`. -/
def SmallBallRichM (F : CompleteOrderedFieldM N) (dim U K c : N) : Prop :=
  ∀ L B j : N, IsLocusM F dim K L → ValidBallM F dim L B → j ∈ₘ omegaM N →
    ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B ∧
      ∃ p₁ p₂ p₃ : N,
        p₁ ∈ₘ funsM dim K ∧ p₂ ∈ₘ funsM dim K ∧ p₃ ∈ₘ funsM dim K ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        MemLocusM F dim p₁ L ∧ MemLocusM F dim p₂ L ∧ MemLocusM F dim p₃ L ∧
        (c ⬝ₘ p₁) = k ∧ (c ⬝ₘ p₂) = k ∧ (c ⬝ₘ p₃) = k

/-- `IsStageM F dim U st`: `st = ⟨K, c⟩` is a valid countable Euclidean-subfield stage satisfying
Ball Constraint, Distinct Pairwise Distances, and Small-Ball-Richness. -/
def IsStageM (F : CompleteOrderedFieldM N) (dim U st : N) : Prop :=
  let K := fstM st
  let c := sndM st
  st = opairM K c ∧
  IsEuclidSubfieldM F K ∧
  CardLeM K (omegaM N) ∧
  IsFuncM c (funsM dim K) (omegaM N) ∧
  (∀ x : N, x ∈ₘ funsM dim K → MemBallM F dim x (U ⬝ₘ (c ⬝ₘ x))) ∧
  DistinctOnM F dim (funsM dim K) c ∧
  SmallBallRichM F dim U K c

/-- Stage extension relation `StageExtendsM st₁ st₂`: `K₁ ⊆ K₂` and `c₁ ⊆ c₂`. -/
def StageExtendsM (st₁ st₂ : N) : Prop :=
  fstM st₁ ⊆ₘ fstM st₂ ∧ sndM st₁ ⊆ₘ sndM st₂

lemma isStageM_mem_amb (F : CompleteOrderedFieldM N) {dim U st : N} (h : IsStageM F dim U st) :
    st ∈ₘ StageAmbM F dim := by
  rcases h with ⟨heq, hK, _, hc_fn, _, _, _⟩
  rw [heq]
  refine opairM_mem_prodM.mpr ⟨mem_powersetM.mpr hK.1, mem_powersetM.mpr fun p hp => ?_⟩
  rcases mem_prodM.mp (hc_fn.1 p hp) with ⟨x, hx, k, hk, rfl⟩
  exact opairM_mem_prodM.mpr ⟨mem_funsM.mpr (funsM_sub_R hK.1 hx), hk⟩

lemma def2_stageExtendsM : Def2 N (StageExtendsM (N := N)) := by
  have h4 : Definable N (k := 4) (fun zs =>
      fstM (zs 0) = zs 2 ∧ fstM (zs 1) = zs 3 ∧ zs 2 ⊆ₘ zs 3) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_fstM).and
      ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_fstM).and
        (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) def2_subM))
  have h4' : Definable N (k := 4) (fun zs =>
      sndM (zs 0) = zs 2 ∧ sndM (zs 1) = zs 3 ∧ zs 2 ⊆ₘ zs 3) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_sndM).and
      ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_sndM).and
        (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) def2_subM))
  exact ((Definable.ex (Definable.ex h4)).and (Definable.ex (Definable.ex h4'))).iff_of_equiv
    fun xs => by
    constructor
    · rintro ⟨⟨a1, a2, h1, h2, h3⟩, ⟨b1, b2, h4, h5, h6⟩⟩
      change fstM (xs 0) = a1 at h1; change fstM (xs 1) = a2 at h2
      change sndM (xs 0) = b1 at h4; change sndM (xs 1) = b2 at h5
      subst h1; subst h2; subst h4; subst h5; exact ⟨h3, h6⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, _, rfl, rfl, h1⟩, ⟨_, _, rfl, rfl, h2⟩⟩

/-- Membership in the ball assigned by a coloring is internally definable. -/
lemma def3_mem_assigned_ball (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U : N) :
    Def3 N (fun D g x => x ∈ₘ D → MemBallM F dim x (U ⬝ₘ (g ⬝ₘ x))) := by
  have h5 : Definable N (k := 5) (fun zs => (zs 1 ⬝ₘ zs 2) = zs 3 ∧ (U ⬝ₘ zs 3) = zs 4 ∧
    MemBallM F dim (zs 2) (zs 4)) :=
    (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 5)) defFn2_appM).and
      ((Definable.reindex (g := (![3, 4] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM U)).and
        (Definable.reindex (g := (![2, 4] : Fin 2 → Fin 5)) (def2_memBallM F hdim)))
  exact (Def3.of_def2_02 Def2.mem.swap).imp
    ((Definable.ex (Definable.ex h5)).iff_of_equiv fun xs =>
      ⟨fun ⟨k, B, h1, h2, h3⟩ => by
        change (xs 1 ⬝ₘ xs 2) = k at h1
        change (U ⬝ₘ k) = B at h2
        subst h1
        subst h2
        exact h3,
       fun h => ⟨_, _, rfl, rfl, h⟩⟩)

/-- `Def1` for `IsStageM F dim U`! -/
lemma def1_isStageM (F : CompleteOrderedFieldM N) {dim : N} (hdim : dim ∈ₘ omegaM N) (U : N) :
    Def1 N (IsStageM F dim U) := by
  -- Express over `(K, c, Kdim)` with `Kdim = funsM dim K`:
  have hBall := def3_mem_assigned_ball F hdim U
  have hRich : Definable N (k := 3) (fun zs =>
      -- 0=K, 1=c, 2=Kdim
      zs 0 ⊆ₘ F.R → SmallBallRichM F dim U (zs 0) (zs 1)) := by
    -- Context: 0=K, 1=c, 2=Kdim, 3=L, 4=B, 5=j, 6=k, 7=p1, 8=p2, 9=p3
    have hWit : Definable N (k := 10) (fun ws =>
        ws 6 ∈ₘ omegaM N ∧ ws 5 ⊆ₘ ws 6 ∧ (U ⬝ₘ ws 6) = ws 4 ∧
        IsFuncM (ws 7) dim (ws 0) ∧ IsFuncM (ws 8) dim (ws 0) ∧ IsFuncM (ws 9) dim (ws 0) ∧
        ws 7 ≠ ws 8 ∧ ws 7 ≠ ws 9 ∧ ws 8 ≠ ws 9 ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 7) (ws 3)) ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 8) (ws 3)) ∧
        (ws 0 ⊆ₘ F.R ∧ IsLocusM F dim (ws 0) (ws 3) ∧ MemLocusM F dim (ws 9) (ws 3)) ∧
        (ws 1 ⬝ₘ ws 7) = ws 6 ∧ (ws 1 ⬝ₘ ws 8) = ws 6 ∧ (ws 1 ⬝ₘ ws 9) = ws 6) :=
      let hFnK := Definable.fix_last dim (Definable.reindex (g := (![0, 2, 1] : Fin 3 →
        Fin 3)) def3_isFuncM)
      (Definable.reindex (g := (![6] : Fin 1 → Fin 10)) (Def1.mem_const (omegaM N))).and
        ((Definable.reindex (g := (![5, 6] : Fin 2 → Fin 10)) def2_subM).and
          ((Definable.reindex (g := (![6, 4] : Fin 2 → Fin 10)) (DefFn2.fix_left defFn2_appM U)).and
            ((Definable.reindex (g := (![7, 0] : Fin 2 → Fin 10)) hFnK).and
              ((Definable.reindex (g := (![8, 0] : Fin 2 → Fin 10)) hFnK).and
                ((Definable.reindex (g := (![9, 0] : Fin 2 → Fin 10)) hFnK).and
                  ((Definable.reindex (g := (![7, 8] : Fin 2 → Fin 10)) Def2.eq.not).and
                    ((Definable.reindex (g := (![7, 9] : Fin 2 → Fin 10)) Def2.eq.not).and
                      ((Definable.reindex (g := (![8, 9] : Fin 2 → Fin 10)) Def2.eq.not).and
                        ((Definable.reindex (g := (![0, 7, 3] : Fin 3 → Fin 10))
                          (def3_isLocus_memLocusM F hdim)).and
                          ((Definable.reindex (g := (![0, 8, 3] : Fin 3 → Fin 10))
                            (def3_isLocus_memLocusM F hdim)).and
                            ((Definable.reindex (g := (![0, 9, 3] : Fin 3 → Fin 10))
                              (def3_isLocus_memLocusM F hdim)).and
                              ((Definable.reindex (g := (![1, 7, 6] : Fin 3 →
                                Fin 10)) defFn2_appM).and
                                ((Definable.reindex (g := (![1, 8, 6] : Fin 3 →
                                  Fin 10)) defFn2_appM).and
                                  (Definable.reindex (g := (![1, 9, 6] : Fin 3 →
                                    Fin 10)) defFn2_appM))))))))))))))
    have h6 : Definable N (k := 6) (fun us =>
        ((us 0 ⊆ₘ F.R ∧ IsLocusM F dim (us 0) (us 3) ∧ ValidBallM F dim (us 3) (us 4)) ∧
          us 5 ∈ₘ omegaM N) →
        ∃ k p₁ p₂ p₃ : N, _) :=
      ((Definable.reindex (g := (![0, 3, 4] : Fin 3 → Fin 6)) (def3_isLocus_validBallM F hdim)).and
        (Definable.reindex (g := (![5] : Fin 1 → Fin 6)) (Def1.mem_const (omegaM N)))).imp
        (Definable.ex (Definable.ex (Definable.ex (Definable.ex hWit))))
    exact ((Definable.reindex (g := (![0] : Fin 1 → Fin 3)) (Def1.of_def2_right F.R def2_subM)).imp
      (Definable.all (Definable.all (Definable.all h6)))).iff_of_equiv fun xs => by
      constructor
      · intro h hKR L B j hL hVB hj
        rcases h hKR L B j ⟨⟨hKR, hL, hVB⟩, hj⟩ with ⟨k, p₁, p₂, p₃, hk, hjk, hUk, hp1, hp2, hp3,
          h12, h13, h23, hL1, hL2, hL3, hc1, hc2, hc3⟩
        exact ⟨k, hk, hjk, hUk, p₁, p₂, p₃, mem_funsM.mpr hp1, mem_funsM.mpr hp2, mem_funsM.mpr hp3,
          h12, h13, h23, hL1.2.2, hL2.2.2, hL3.2.2, hc1, hc2, hc3⟩
      · intro h hKR L B j ⟨⟨_, hL, hVB⟩, hj⟩
        rcases h hKR L B j hL hVB hj with ⟨k, hk, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13,
          h23, hL1, hL2, hL3, hc1, hc2, hc3⟩
        exact ⟨k, p₁, p₂, p₃, hk, hjk, hUk, mem_funsM.mp hp1, mem_funsM.mp hp2, mem_funsM.mp hp3,
          h12, h13, h23, ⟨hKR, hL, hL1⟩, ⟨hKR, hL, hL2⟩, ⟨hKR, hL, hL3⟩, hc1, hc2, hc3⟩
  have hBody : Definable N (k := 4) (fun zs =>
      -- 0=st, 1=K, 2=c, 3=Kdim
      opairM (zs 1) (zs 2) = zs 0 ∧ funsM dim (zs 1) = zs 3 ∧
      IsEuclidSubfieldM F (zs 1) ∧ CardLeM (zs 1) (omegaM N) ∧
      IsFuncM (zs 2) (zs 3) (omegaM N) ∧
      (∀ x : N, x ∈ₘ zs 3 → MemBallM F dim x (U ⬝ₘ (zs 2 ⬝ₘ x))) ∧
      (zs 3 ⊆ₘ funsM dim F.R ∧ DistinctOnM F dim (zs 3) (zs 2)) ∧
      (zs 1 ⊆ₘ F.R → SmallBallRichM F dim U (zs 1) (zs 2))) :=
    (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 4)) defFn2_opairM).and
      ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_funsM dim)).and
        ((Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (def1_isEuclidSubfieldM F)).and
          ((Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.of_def2_right
            (omegaM N) def2_cardLeM)).and
            ((Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) (Def2.of_def3_third
              (omegaM N) def3_isFuncM)).and
              ((Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (Def2.all_of_def3 hBall)).and
                ((Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (def2_distinctOnM F hdim)).and
                  (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) hRich)))))))
  exact (Definable.ex (Definable.ex (Definable.ex hBody))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨K, c, Kdim, hop, hKd, hK, hKcnt, hc, hB, ⟨_, hD⟩, hR⟩
      change opairM K c = xs 0 at hop; change funsM dim K = Kdim at hKd
      subst hKd
      have hfst : fstM (xs 0) = K := by rw [← hop, fstM_opairM]
      have hsnd : sndM (xs 0) = c := by rw [← hop, sndM_opairM]
      unfold IsStageM; rw [hfst, hsnd]
      exact ⟨hop.symm, hK, hKcnt, hc, hB, hD, hR hK.1⟩
    · intro h
      rcases h with ⟨hop, hK, hKcnt, hc, hB, hD, hR⟩
      have hKsub : funsM dim (fstM (xs 0)) ⊆ₘ funsM dim F.R := fun z hz => mem_funsM.mpr
        (funsM_sub_R hK.1 hz)
      exact ⟨fstM (xs 0), sndM (xs 0), funsM dim (fstM (xs 0)), hop.symm, rfl, hK, hKcnt, hc, hB,
        ⟨hKsub, hD⟩, fun _ => hR⟩

/-! ### 3. Countable Enumeration Helpers & Base Stage (`exists_baseStageM`) -/

/-- Any finite subset of `ω` is strictly bounded above by some `b ∈ ω`. -/
lemma exists_bound_fin_omegaM {S : N} (hSfin : IsFiniteM S) :
    ∃ b : N, b ∈ₘ omegaM N ∧ ∀ x : N, x ∈ₘ S → x ∈ₘ omegaM N → x ∈ₘ b := by
  let T := sepM S (Def1.mem_const (omegaM N))
  have hTfin : IsFiniteM T := isFiniteM_of_subM (fun _ h => ((mem_sepM _).mp h).1) hSfin
  rcases hTfin with ⟨k, hk, hEq⟩
  rcases cardEqM_symm hEq with ⟨f, hf_bij⟩
  let P : N → Prop := fun j => j ⊆ₘ k → ∃ b : N, b ∈ₘ omegaM N ∧ ∀ p : N, p ∈ₘ f → fstM p ∈ₘ j →
    sndM p ∈ₘ b
  have hP : Def1 N P := by
    have hFstMem : Def2 N (fun p j => fstM p ∈ₘ j) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv fun p j =>
        ⟨fun ⟨u, hu, huj⟩ => hu ▸ huj, fun h => ⟨fstM p, rfl, h⟩⟩
    have hSndMem : Def2 N (fun p b => sndM p ∈ₘ b) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv fun p b =>
        ⟨fun ⟨u, hu, hub⟩ => hu ▸ hub, fun h => ⟨sndM p, rfl, h⟩⟩
    have hIn : Def3 N (fun j b p => p ∈ₘ f → fstM p ∈ₘ j → sndM p ∈ₘ b) :=
      (Def3.of_def1_2 (Def1.mem_const f)).imp
        ((Def3.of_def2_02 hFstMem.swap).imp (Def3.of_def2_12 hSndMem.swap))
    exact (Def1.of_def2_right k def2_subM).imp
      (Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (omegaM N))).and (Def2.all_of_def3
        hIn)))
  have hres : P k := omegaM_ind hP
    (fun _ => ⟨emptyM N, mem_omegaM_zero, fun _ _ hp0 => (notMem_emptyM _ hp0).elim⟩)
    (fun m _ ih hsm => by
      have hmk : m ∈ₘ k := hsm m (mem_succOrdM.mpr (Or.inl rfl))
      have hmsub : m ⊆ₘ k := fun z hz => hsm z (mem_succOrdM.mpr (Or.inr hz))
      rcases ih hmsub with ⟨b₁, hb₁ω, hb₁⟩
      have hfmT : (f ⬝ₘ m) ∈ₘ T := appM_mem hf_bij.1.1 hmk
      have hfmω : (f ⬝ₘ m) ∈ₘ omegaM N := ((mem_sepM _).mp hfmT).2
      let b₂ := succOrdM (b₁ ∪ₘ (f ⬝ₘ m))
      have hb₁_ord := isOrdinalM_mem omegaM_isOrdinal hb₁ω
      have hfm_ord := isOrdinalM_mem omegaM_isOrdinal hfmω
      have hun_eq : b₁ ∪ₘ (f ⬝ₘ m) = b₁ ∨ b₁ ∪ₘ (f ⬝ₘ m) = (f ⬝ₘ m) := by
        rcases ord_trichotomy hb₁_ord hfm_ord with hlt | heq | hgt
        · exact Or.inr (extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim
          (fun h1 => hfm_ord.1 _ hlt z h1) id, Or.inr⟩)
        · exact Or.inl (extM fun z => by rw [mem_unionM, heq]; exact ⟨fun h => h.elim id id,
          Or.inl⟩)
        · exact Or.inl (extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id
          (fun h2 => hb₁_ord.1 _ hgt z h2), Or.inl⟩)
      have hb₂ω : b₂ ∈ₘ omegaM N := by
        dsimp only [b₂]; rcases hun_eq with h | h <;> rw [h]
        · exact mem_omegaM_succ hb₁ω
        · exact mem_omegaM_succ hfmω
      have hb₁_sub : b₁ ⊆ₘ b₂ := fun z hz => mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hz)))
      have hfm_lt : (f ⬝ₘ m) ∈ₘ b₂ := by
        dsimp only [b₂]
        rcases hun_eq with h | h
        · rw [h]
          rcases ord_trichotomy hfm_ord hb₁_ord with hlt | heq | hgt
          · exact mem_succOrdM.mpr (Or.inr hlt)
          · exact mem_succOrdM.mpr (Or.inl heq)
          · exfalso
            have : b₁ ∈ₘ (b₁ ∪ₘ (f ⬝ₘ m)) := mem_unionM.mpr (Or.inr hgt)
            rw [h] at this; exact mem_irreflM b₁ this
        · rw [h]; exact mem_succOrdM.mpr (Or.inl rfl)
      refine ⟨b₂, hb₂ω, fun p hpf hpm => ?_⟩
      rcases mem_prodM.mp (hf_bij.1.1.1 p hpf) with ⟨i, _, y, _, rfl⟩
      rw [fstM_opairM] at hpm; rw [sndM_opairM]
      rcases mem_succOrdM.mp hpm with rfl | him
      · exact (appM_eq_of_mem hf_bij.1.1 hpf) ▸ hfm_lt
      · exact hb₁_sub y (by have := hb₁ (opairM i y) hpf (by rw [fstM_opairM]; exact him); rwa
        [sndM_opairM] at this))
    k hk
  rcases hres (subM_refl k) with ⟨b, hbω, hb⟩
  refine ⟨b, hbω, fun x hxS hxω => ?_⟩
  have hxT : x ∈ₘ T := (mem_sepM _).mpr ⟨hxS, hxω⟩
  rcases hf_bij.2 x hxT with ⟨i, hik, hfi⟩
  have := hb (opairM i x) (hfi ▸ opairM_appM_mem hf_bij.1.1 hik) (by rw [fstM_opairM]; exact hik)
  rwa [sndM_opairM] at this

/-- Any nonempty countable set `A` admits a surjection `g : ω → A`. -/
lemma exists_surj_omegaM {A : N} (hA : CardLeM A (omegaM N)) (hAne : ∃ a : N, a ∈ₘ A) :
    ∃ g : N, IsFuncM g (omegaM N) A ∧ ∀ a : N, a ∈ₘ A → ∃ n : N, n ∈ₘ omegaM N ∧ (g ⬝ₘ n) = a := by
  rcases hAne with ⟨a₀, ha₀⟩
  rcases hA with ⟨ι, hι⟩
  have hg_def : DefFn1 N (fun n => by
      classical exact if h : ∃ a : N, a ∈ₘ A ∧ (ι ⬝ₘ a) = n then Classical.choose h else a₀) := by
    have h1 : Def2 N (fun n a => a ∈ₘ A ∧ (ι ⬝ₘ a) = n) :=
      (Def2.of_def1_right (Def1.mem_const A)).and (DefFn2.fix_left defFn2_appM ι).swap
    have h2 : Def2 N (fun n a => (¬ ∃ a' : N, a' ∈ₘ A ∧ (ι ⬝ₘ a') = n) ∧ a = a₀) :=
      (Def2.of_def1_left (Def1.ex_of_def2 h1).not).and (Def2.of_def1_right (Def1.eq_const a₀))
    refine (h1.or h2).iff_of_equiv fun n a => by
      classical
      dsimp only
      by_cases h : ∃ a' : N, a' ∈ₘ A ∧ (ι ⬝ₘ a') = n
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        have hs := Classical.choose_spec h
        constructor
        · rintro (⟨ha, heq⟩ | ⟨hnot, _⟩)
          · exact hι.2 _ hs.1 _ ha (hs.2.trans heq.symm)
          · exact (hnot h).elim
        · rintro rfl; exact Or.inl hs
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        constructor
        · rintro (ha | ⟨_, heq⟩)
          · exact (h ⟨a, ha⟩).elim
          · exact heq.symm
        · intro heq; exact Or.inr ⟨h, heq.symm⟩
  let g := mkFuncM (omegaM N) hg_def
  have hg_fn : IsFuncM g (omegaM N) A := mkFuncM_isFunc hg_def fun n _ => by
    classical by_cases h : ∃ a : N, a ∈ₘ A ∧ (ι ⬝ₘ a) = n
    · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (Classical.choose_spec h).1
    · rw [dite_eq_right_of_eq_false (eq_false h)]; exact ha₀
  refine ⟨g, hg_fn, fun a ha => ⟨ι ⬝ₘ a, appM_mem hι.1 ha, ?_⟩⟩
  rw [mkFuncM_app' hg_fn (appM_mem hι.1 ha)]
  classical
  have hex : ∃ a' : N, a' ∈ₘ A ∧ (ι ⬝ₘ a') = (ι ⬝ₘ a) := ⟨a, ha, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hι.2 _ (Classical.choose_spec hex).1 a ha (Classical.choose_spec hex).2

/-- For any positive `dim ∈ ω` and Euclidean subfield `K`, `LocusSetM F hdim K` is nonempty
(witnessed by the coordinate line `⟨1, 0, {(0, e_0)}, ∅⟩`). -/
lemma locusSetM_nonempty (F : CompleteOrderedFieldM N) {dim K : N} (hdim : dim ∈ₘ omegaM N)
    (hdim_ne : dim ≠ emptyM N) (hK : IsEuclidSubfieldM F K) :
    ∃ L : N, L ∈ₘ LocusSetM F hdim K := by
  have h0_in_dim : emptyM N ∈ₘ dim := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal mem_omegaM_zero) (isOrdinalM_mem
      omegaM_isOrdinal hdim) with hlt | heq | hgt
    · exact hlt
    · exact (hdim_ne heq.symm).elim
    · exact (notMem_emptyM dim hgt).elim
  let d1 := succOrdM (emptyM N)
  have hd1_in : d1 ∈ₘ succOrdM dim := by
    rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ mem_omegaM_zero))
        (isOrdinalM_mem omegaM_isOrdinal hdim) with hlt | heq | hgt
    · exact mem_succOrdM.mpr (Or.inr hlt)
    · exact mem_succOrdM.mpr (Or.inl heq)
    · rcases mem_succOrdM.mp hgt with h0 | h0
      · exact (hdim_ne h0).elim
      · exact (notMem_emptyM dim h0).elim
  have hd1_ne0 : d1 ≠ emptyM N := fun h0 => by
    have h1 : emptyM N ∈ₘ d1 := mem_succOrdM.mpr (Or.inl rfl)
    rw [h0] at h1; exact notMem_emptyM _ h1
  let e0 := eVecM F dim (emptyM N)
  have he0R := eVecM_isFunc F dim (emptyM N)
  have he0K : e0 ∈ₘ funsM dim K := mem_funsM.mpr (mkFuncM_isFunc _ fun i _ => by
    classical by_cases h : i = emptyM N <;> simp [h, hK.2.1, hK.2.2.1])
  let bas := singM (opairM (emptyM N) e0)
  have hbas_fn : IsFuncM bas d1 (funsM dim F.R) := by
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · rw [mem_singM.mp hp]; exact opairM_mem_prodM.mpr ⟨mem_succOrdM.mpr (Or.inl rfl),
      mem_funsM.mpr he0R⟩
    · rcases mem_succOrdM.mp hi with rfl | h0
      · exact ⟨e0, mem_funsM.mpr he0R, mem_singM.mpr rfl, fun y hy => (opairM_inj (mem_singM.mp
        hy)).2⟩
      · exact (notMem_emptyM i h0).elim
  have hbas_app0 : (bas ⬝ₘ emptyM N) = e0 := appM_eq_of_mem hbas_fn (mem_singM.mpr rfl)
  have ho : IsOrthonormalM F dim d1 bas := by
    refine ⟨hbas_fn, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases mem_succOrdM.mp hi with rfl | h0
      · rw [hbas_app0]
        have hdot := dotElem_eVec F hdim he0R h0_in_dim
        exact (congrArg ElemM.val hdot).trans (eVecM_app_eq F h0_in_dim)
      · exact (notMem_emptyM i h0).elim
    · rcases mem_succOrdM.mp hi with rfl | h0
      · rcases mem_succOrdM.mp hj with rfl | h0'
        · exact (hij rfl).elim
        · exact (notMem_emptyM j h0').elim
      · exact (notMem_emptyM i h0).elim
  let L := opairM d1 (opairM (vZeroM F dim) (opairM bas (emptyM N)))
  refine ⟨L, (mem_locusSetM F hdim).mpr ⟨d1, vZeroM F dim, bas, emptyM N, rfl, hd1_in, hd1_ne0,
    mem_funsM.mpr (mkFuncM_isFunc _ fun _ _ => hK.2.1), ho, fun i hi => ?_, Or.inl rfl⟩⟩
  rcases mem_succOrdM.mp hi with rfl | h0
  · rw [hbas_app0]; exact he0K
  · exact (notMem_emptyM i h0).elim

/-- Helper: given a finite coloring `g : D → ω` and a color `k ∉ ranM g`, extending `g` by 1 point
`(x, k)` (with `x ∉ D`) preserves functionality and distinct pairwise distances! -/
lemma extend_fin_by_one (F : CompleteOrderedFieldM N) {dim D g x k : N}
    (hg : IsFuncM g D (omegaM N)) (hDist : DistinctOnM F dim D g)
    (hxnot : ¬ (x ∈ₘ D)) (hkω : k ∈ₘ omegaM N) (hknot : ¬ (k ∈ₘ ranM g)) :
    let D' := insertM x D
    let g' := insertM (opairM x k) g
    IsFuncM g' D' (omegaM N) ∧ g ⊆ₘ g' ∧ (g' ⬝ₘ x) = k ∧
    (∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) = (g ⬝ₘ y)) ∧
    DistinctOnM F dim D' g' := by
  intro D' g'
  have hg'_fn : IsFuncM g' D' (omegaM N) := by
    refine ⟨fun p hp => ?_, fun y hy => ?_⟩
    · rcases mem_insertM.mp hp with rfl | hpg
      · exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inl rfl), hkω⟩
      · rcases mem_prodM.mp (hg.1 p hpg) with ⟨a, haD, b, hbω, rfl⟩
        exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inr haD), hbω⟩
    · rcases mem_insertM.mp hy with rfl | hyD
      · refine ⟨k, hkω, mem_insertM.mpr (Or.inl rfl), fun z hz => ?_⟩
        rcases mem_insertM.mp hz with h | h
        · exact (opairM_inj h).2
        · exact (hxnot (opairM_mem_prodM.mp (hg.1 _ h)).1).elim
      · rcases hg.2 y hyD with ⟨b, hbω, hyb, huniq⟩
        refine ⟨b, hbω, mem_insertM.mpr (Or.inr hyb), fun z hz => ?_⟩
        rcases mem_insertM.mp hz with h | h
        · exact (hxnot ((opairM_inj h).1 ▸ hyD)).elim
        · exact huniq z h
  have hsub : g ⊆ₘ g' := fun _ hp => mem_insertM.mpr (Or.inr hp)
  have hgx : (g' ⬝ₘ x) = k := appM_eq_of_mem hg'_fn (mem_insertM.mpr (Or.inl rfl))
  have hgy : ∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) = (g ⬝ₘ y) := fun y hyD =>
    appM_eq_of_mem hg'_fn (mem_insertM.mpr (Or.inr (opairM_appM_mem hg hyD)))
  refine ⟨hg'_fn, hsub, hgx, hgy, fun a b u v ha hb hu hv h1 h2 h3 hab huv hsd => ?_⟩
  have hnot_x : ∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) ≠ k := fun y hyD heq => by
    rw [hgy y hyD] at heq
    exact hknot (mem_ranM.mpr ⟨y, heq ▸ opairM_appM_mem hg hyD⟩)
  rcases mem_insertM.mp ha with rfl | haD
  · rcases mem_insertM.mp hb with rfl | hbD
    · exact (hab rfl).elim
    · exact (hnot_x b hbD (h1.symm.trans hgx)).elim
  · rcases mem_insertM.mp hb with rfl | hbD
    · exact (hnot_x a haD (h1.trans hgx)).elim
    · rcases mem_insertM.mp hu with rfl | huD
      · exact (hnot_x a haD (h2.trans hgx)).elim
      · rcases mem_insertM.mp hv with rfl | hvD
        · exact (hnot_x a haD (h3.trans hgx)).elim
        · rw [hgy a haD, hgy b hbD] at h1; rw [hgy a haD, hgy u huD] at h2; rw [hgy a haD,
          hgy v hvD] at h3
          exact hDist a b u v haD hbD huD hvD h1 h2 h3 hab huv hsd

/-- Helper: given a finite coloring `g : D → ω`, a color `k ∉ ranM g`, and 3 pairwise distinct
points `p₁, p₂, p₃ ∉ D` with distinct pairwise distances, extending `g` by `(pᵢ, k)` preserves
functionality and distinct pairwise distances! -/
lemma extend_fin_by_triple (F : CompleteOrderedFieldM N) {dim D g p₁ p₂ p₃ k : N}
    (hdim : dim ∈ₘ omegaM N) (hg : IsFuncM g D (omegaM N)) (hDist : DistinctOnM F dim D g)
    (hp₁R : p₁ ∈ₘ funsM dim F.R) (hp₂R : p₂ ∈ₘ funsM dim F.R) (hp₃R : p₃ ∈ₘ funsM dim F.R)
    (hp₁not : ¬ (p₁ ∈ₘ D)) (hp₂not : ¬ (p₂ ∈ₘ D)) (hp₃not : ¬ (p₃ ∈ₘ D))
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hd1 : sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₁ p₃)
    (hd2 : sqDistM F dim p₁ p₂ ≠ sqDistM F dim p₂ p₃)
    (hd3 : sqDistM F dim p₁ p₃ ≠ sqDistM F dim p₂ p₃)
    (hkω : k ∈ₘ omegaM N) (hknot : ¬ (k ∈ₘ ranM g)) :
    let D' := insertM p₃ (insertM p₂ (insertM p₁ D))
    let g' := insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g))
    IsFuncM g' D' (omegaM N) ∧ g ⊆ₘ g' ∧
    (g' ⬝ₘ p₁) = k ∧ (g' ⬝ₘ p₂) = k ∧ (g' ⬝ₘ p₃) = k ∧
    (∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) = (g ⬝ₘ y)) ∧
    DistinctOnM F dim D' g' := by
  intro D' g'
  have hg'_fn : IsFuncM g' D' (omegaM N) := by
    refine ⟨fun q hq => ?_, fun y hy => ?_⟩
    · rcases mem_insertM.mp hq with rfl | hq2
      · exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inl rfl), hkω⟩
      · rcases mem_insertM.mp hq2 with rfl | hq1
        · exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))), hkω⟩
        · rcases mem_insertM.mp hq1 with rfl | hqg
          · exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
            (mem_insertM.mpr (Or.inl rfl))))), hkω⟩
          · rcases mem_prodM.mp (hg.1 q hqg) with ⟨a, haD, b, hbω, rfl⟩
            exact opairM_mem_prodM.mpr ⟨mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
              (mem_insertM.mpr (Or.inr haD))))), hbω⟩
    · rcases mem_insertM.mp hy with rfl | hy2
      · refine ⟨k, hkω, mem_insertM.mpr (Or.inl rfl), fun z hz => ?_⟩
        rcases mem_insertM.mp hz with h | h
        · exact (opairM_inj h).2
        · rcases mem_insertM.mp h with h | h
          · exact (h23 (opairM_inj h).1.symm).elim
          · rcases mem_insertM.mp h with h | h
            · exact (h13 (opairM_inj h).1.symm).elim
            · exact (hp₃not (opairM_mem_prodM.mp (hg.1 _ h)).1).elim
      · rcases mem_insertM.mp hy2 with rfl | hy1
        · refine ⟨k, hkω, mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))), fun z hz => ?_⟩
          rcases mem_insertM.mp hz with h | h
          · exact (h23 (opairM_inj h).1).elim
          · rcases mem_insertM.mp h with h | h
            · exact (opairM_inj h).2
            · rcases mem_insertM.mp h with h | h
              · exact (h12 (opairM_inj h).1.symm).elim
              · exact (hp₂not (opairM_mem_prodM.mp (hg.1 _ h)).1).elim
        · rcases mem_insertM.mp hy1 with rfl | hyD
          · refine ⟨k, hkω, mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr (mem_insertM.mpr
            (Or.inl rfl))))), fun z hz => ?_⟩
            rcases mem_insertM.mp hz with h | h
            · exact (h13 (opairM_inj h).1).elim
            · rcases mem_insertM.mp h with h | h
              · exact (h12 (opairM_inj h).1).elim
              · rcases mem_insertM.mp h with h | h
                · exact (opairM_inj h).2
                · exact (hp₁not (opairM_mem_prodM.mp (hg.1 _ h)).1).elim
          · rcases hg.2 y hyD with ⟨b, hbω, hyb, huniq⟩
            refine ⟨b, hbω, mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr (mem_insertM.mpr
              (Or.inr hyb))))), fun z hz => ?_⟩
            rcases mem_insertM.mp hz with h | h
            · exact (hp₃not ((opairM_inj h).1 ▸ hyD)).elim
            · rcases mem_insertM.mp h with h | h
              · exact (hp₂not ((opairM_inj h).1 ▸ hyD)).elim
              · rcases mem_insertM.mp h with h | h
                · exact (hp₁not ((opairM_inj h).1 ▸ hyD)).elim
                · exact huniq z h
  have hsub : g ⊆ₘ g' := fun _ h => mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
    (mem_insertM.mpr (Or.inr h)))))
  have hgp3 : (g' ⬝ₘ p₃) = k := appM_eq_of_mem hg'_fn (mem_insertM.mpr (Or.inl rfl))
  have hgp2 : (g' ⬝ₘ p₂) = k := appM_eq_of_mem hg'_fn (mem_insertM.mpr (Or.inr (mem_insertM.mpr
    (Or.inl rfl))))
  have hgp1 : (g' ⬝ₘ p₁) = k := appM_eq_of_mem hg'_fn (mem_insertM.mpr (Or.inr (mem_insertM.mpr
    (Or.inr (mem_insertM.mpr (Or.inl rfl))))))
  have hgy : ∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) = (g ⬝ₘ y) := fun y hyD =>
    appM_eq_of_mem hg'_fn (hsub _ (opairM_appM_mem hg hyD))
  have hnot_D : ∀ y : N, y ∈ₘ D → (g' ⬝ₘ y) ≠ k := fun y hyD heq => by
    rw [hgy y hyD] at heq; exact hknot (mem_ranM.mpr ⟨y, heq ▸ opairM_appM_mem hg hyD⟩)
  have hcomm : ∀ x y : N, x ∈ₘ funsM dim F.R → y ∈ₘ funsM dim F.R → sqDistM F dim x y =
    sqDistM F dim y x := fun x y hx hy =>
    congrArg ElemM.val (sqDistElem_comm F hdim (mem_funsM.mp hx) (mem_funsM.mp hy))
  refine ⟨hg'_fn, hsub, hgp1, hgp2, hgp3, hgy, fun a b u v ha hb hu hv h1 h2 h3 hab huv hsd => ?_⟩
  by_cases haD : a ∈ₘ D
  · -- All four must lie in `D` since `g'(a) ≠ k`!
    have hne_k : (g' ⬝ₘ a) ≠ k := hnot_D a haD
    have hmemD : ∀ z : N, z ∈ₘ D' → (g' ⬝ₘ a) = (g' ⬝ₘ z) → z ∈ₘ D := fun z hz heq => by
      rcases mem_insertM.mp hz with rfl | hz2
      · exact (hne_k (heq.trans hgp3)).elim
      · rcases mem_insertM.mp hz2 with rfl | hz1
        · exact (hne_k (heq.trans hgp2)).elim
        · rcases mem_insertM.mp hz1 with rfl | hzD
          · exact (hne_k (heq.trans hgp1)).elim
          · exact hzD
    have hbD := hmemD b hb h1; have huD := hmemD u hu h2; have hvD := hmemD v hv h3
    rw [hgy a haD, hgy b hbD] at h1
    rw [hgy a haD, hgy u huD] at h2
    rw [hgy a haD, hgy v hvD] at h3
    exact hDist a b u v haD hbD huD hvD h1 h2 h3 hab huv hsd
  · -- `a ∈ {p₁, p₂, p₃}`, so `g'(a) = k`, hence `a, b, u, v ∈ {p₁, p₂, p₃}`!
    have hga : (g' ⬝ₘ a) = k := by
      rcases mem_insertM.mp ha with rfl | ha2
      · exact hgp3
      · rcases mem_insertM.mp ha2 with rfl | ha1
        · exact hgp2
        · rcases mem_insertM.mp ha1 with rfl | h
          · exact hgp1
          · exact (haD h).elim
    have hIn3 : ∀ z : N, z ∈ₘ D' → (g' ⬝ₘ z) = k → z = p₁ ∨ z = p₂ ∨ z = p₃ := fun z hz hgz => by
      rcases mem_insertM.mp hz with rfl | hz2
      · exact Or.inr (Or.inr rfl)
      · rcases mem_insertM.mp hz2 with rfl | hz1
        · exact Or.inr (Or.inl rfl)
        · rcases mem_insertM.mp hz1 with rfl | hzD
          · exact Or.inl rfl
          · exact (hnot_D z hzD hgz).elim
    have ha3 := hIn3 a ha hga
    have hb3 := hIn3 b hb (h1.symm.trans hga)
    have hu3 := hIn3 u hu (h2.symm.trans hga)
    have hv3 := hIn3 v hv (h3.symm.trans hga)
    have htag : ∀ x y : N, (x = p₁ ∨ x = p₂ ∨ x = p₃) → (y = p₁ ∨ y = p₂ ∨ y = p₃) → x ≠ y →
        ((x = p₁ ∧ y = p₂) ∨ (x = p₂ ∧ y = p₁) → sqDistM F dim x y = sqDistM F dim p₁ p₂) ∧
        ((x = p₁ ∧ y = p₃) ∨ (x = p₃ ∧ y = p₁) → sqDistM F dim x y = sqDistM F dim p₁ p₃) ∧
        ((x = p₂ ∧ y = p₃) ∨ (x = p₃ ∧ y = p₂) → sqDistM F dim x y = sqDistM F dim p₂ p₃) := by
      intro x y _ _ _
      refine ⟨?_, ?_, ?_⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
        · rw [hx, hy]; exact hcomm p₂ p₁ hp₂R hp₁R
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
        · rw [hx, hy]; exact hcomm p₃ p₁ hp₃R hp₁R
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
        · rw [hx, hy]; exact hcomm p₃ p₂ hp₃R hp₂R
    -- Direct 9-case dispatch on unordered pairs `{a, b}` and `{u, v}` inside `{p₁, p₂, p₃}`!
    have hcls : ∀ x y : N, (x = p₁ ∨ x = p₂ ∨ x = p₃) → (y = p₁ ∨ y = p₂ ∨ y = p₃) → x ≠ y →
        ((x = p₁ ∧ y = p₂) ∨ (x = p₂ ∧ y = p₁)) ∨
        ((x = p₁ ∧ y = p₃) ∨ (x = p₃ ∧ y = p₁)) ∨
        ((x = p₂ ∧ y = p₃) ∨ (x = p₃ ∧ y = p₂)) := by
      intro x y hx hy hne
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hne rfl).elim
    rcases hcls a b ha3 hb3 hab with hAB1 | hAB2 | hAB3 <;> rcases hcls u v hu3 hv3 huv with hUV1
      | hUV2 | hUV3
    · rcases hAB1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hUV1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; rw [(htag a b ha3 hb3 hab).1 hAB1, (htag u v hu3 hv3 huv).2.1 hUV2] at hsd; exact
      hd1 hsd
    · exfalso; rw [(htag a b ha3 hb3 hab).1 hAB1, (htag u v hu3 hv3 huv).2.2 hUV3] at hsd; exact
      hd2 hsd
    · exfalso; rw [(htag a b ha3 hb3 hab).2.1 hAB2, (htag u v hu3 hv3 huv).1 hUV1] at hsd; exact
      hd1 hsd.symm
    · rcases hAB2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hUV2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; rw [(htag a b ha3 hb3 hab).2.1 hAB2, (htag u v hu3 hv3 huv).2.2 hUV3] at hsd; exact
      hd3 hsd
    · exfalso; rw [(htag a b ha3 hb3 hab).2.2 hAB3, (htag u v hu3 hv3 huv).1 hUV1] at hsd; exact
      hd2 hsd.symm
    · exfalso; rw [(htag a b ha3 hb3 hab).2.2 hAB3, (htag u v hu3 hv3 huv).2.1 hUV2] at hsd; exact
      hd3 hsd.symm
    · rcases hAB3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hUV3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

/-- The range of an internal function has cardinality at most its domain. -/
lemma cardLeM_ran_of_isFuncM {g A B : N} (hg_fn : IsFuncM g A B) : CardLeM (ranM g) A := by
  have hg_ran : IsFuncM g A (ranM g) := by
    constructor
    · intro p hp
      rcases mem_prodM.mp (hg_fn.1 p hp) with ⟨a, ha, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩
    · intro a ha
      obtain ⟨b, _, hab, huniq⟩ := hg_fn.2 a ha
      exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩
  refine cardLeM_of_surj hg_ran ?_
  intro y hy
  rcases mem_ranM.mp hy with ⟨a, hay⟩
  exact ⟨a, (opairM_mem_prodM.mp (hg_fn.1 _ hay)).1, appM_eq_of_mem hg_fn hay⟩

private def IsBaseFiniteColoring (F : CompleteOrderedFieldM N) (dim U K₀dim st : N) : Prop :=
  st = opairM (fstM st) (sndM st) ∧
  IsFiniteM (fstM st) ∧ fstM st ⊆ₘ K₀dim ∧
  IsFuncM (sndM st) (fstM st) (omegaM N) ∧
  (∀ x : N, x ∈ₘ fstM st → MemBallM F dim x (U ⬝ₘ (sndM st ⬝ₘ x))) ∧
  DistinctOnM F dim (fstM st) (sndM st)

private lemma def1_isBaseFiniteColoring (F : CompleteOrderedFieldM N) {dim K₀dim : N}
    (hdim : dim ∈ₘ omegaM N) (U : N) (hK₀dim_subR : K₀dim ⊆ₘ funsM dim F.R) :
    Def1 N (IsBaseFiniteColoring F dim U K₀dim) := by
  have hBall := def3_mem_assigned_ball F hdim U
  have h3 : Definable N (k := 3) (fun zs =>
      opairM (zs 1) (zs 2) = zs 0 ∧ zs 1 ∈ₘ finSubM K₀dim ∧
      IsFuncM (zs 2) (zs 1) (omegaM N) ∧
      (∀ x : N, x ∈ₘ zs 1 → MemBallM F dim x (U ⬝ₘ (zs 2 ⬝ₘ x))) ∧
      (zs 1 ⊆ₘ funsM dim F.R ∧ DistinctOnM F dim (zs 1) (zs 2))) :=
    (Definable.reindex (g := (![1, 2, 0] : Fin 3 → Fin 3)) defFn2_opairM).and
      ((Definable.reindex (g := (![1] : Fin 1 → Fin 3)) (Def1.mem_const (finSubM K₀dim))).and
        ((Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) (Def2.of_def3_third
          (omegaM N) def3_isFuncM)).and
          ((Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) (Def2.all_of_def3 hBall)).and
            (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 3)) (def2_distinctOnM F hdim)))))
  exact (Definable.ex (Definable.ex h3)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨D, g, hop, hD, hg, hB, ⟨_, hD'⟩⟩
      change opairM D g = xs 0 at hop
      have h1 : fstM (xs 0) = D := by rw [← hop, fstM_opairM]
      have h2 : sndM (xs 0) = g := by rw [← hop, sndM_opairM]
      dsimp only [IsBaseFiniteColoring]; rw [h1, h2]
      exact ⟨hop.symm, (mem_finSubM.mp hD).2, (mem_finSubM.mp hD).1, hg, hB, hD'⟩
    · rintro ⟨hop, hfin, hsub, hg, hB, hD'⟩
      exact ⟨fstM (xs 0), sndM (xs 0), hop.symm, mem_finSubM.mpr ⟨hsub, hfin⟩, hg, hB,
        ⟨fun z hz => hK₀dim_subR z (hsub z hz), hD'⟩⟩

private def BaseColoringStep (F : CompleteOrderedFieldM N)
    (dim U K₀ enumPts enumReq cur nxt : N) : Prop :=
  let IsFinPart := IsBaseFiniteColoring F dim U (funsM dim K₀)
  let n := fstM cur
  let st := sndM cur
  let st' := sndM nxt
  fstM nxt = succOrdM n ∧
  IsFinPart st' ∧
  StageExtendsM st st' ∧
  (enumPts ⬝ₘ n) ∈ₘ fstM st' ∧
  (let req := enumReq ⬝ₘ n
   let L := fstM (fstM req)
   let B := sndM (fstM req)
   let j := sndM req
   (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ ValidBallM F dim L B) →
     ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B ∧
       ∃ p₁ p₂ p₃ : N,
         p₁ ∈ₘ fstM st' ∧ p₂ ∈ₘ fstM st' ∧ p₃ ∈ₘ fstM st' ∧
         p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
         (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ MemLocusM F dim p₁ L) ∧
         (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ MemLocusM F dim p₂ L) ∧
         (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ MemLocusM F dim p₃ L) ∧
         (sndM st' ⬝ₘ p₁) = k ∧ (sndM st' ⬝ₘ p₂) = k ∧ (sndM st' ⬝ₘ p₃) = k)

private lemma def2_baseColoringStep (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (U K₀ enumPts enumReq : N)
    (hIsFinPart_def : Def1 N (IsBaseFiniteColoring F dim U (funsM dim K₀))) :
    Def2 N (BaseColoringStep F dim U K₀ enumPts enumReq) := by
  have hRichOne : Definable N (k := 5) (fun zs =>
      (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 2) ∧ ValidBallM F dim (zs 2) (zs 3)) →
      ∃ k p₁ p₂ p₃ : N,
        k ∈ₘ omegaM N ∧ zs 4 ⊆ₘ k ∧ (U ⬝ₘ k) = zs 3 ∧
        p₁ ∈ₘ zs 0 ∧ p₂ ∈ₘ zs 0 ∧ p₃ ∈ₘ zs 0 ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 2) ∧ MemLocusM F dim p₁ (zs 2)) ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 2) ∧ MemLocusM F dim p₂ (zs 2)) ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 2) ∧ MemLocusM F dim p₃ (zs 2)) ∧
        (zs 1 ⬝ₘ p₁) = k ∧ (zs 1 ⬝ₘ p₂) = k ∧ (zs 1 ⬝ₘ p₃) = k) := by
    have hWit : Definable N (k := 9) (fun ws =>
        ws 5 ∈ₘ omegaM N ∧ ws 4 ⊆ₘ ws 5 ∧ (U ⬝ₘ ws 5) = ws 3 ∧
        ws 6 ∈ₘ ws 0 ∧ ws 7 ∈ₘ ws 0 ∧ ws 8 ∈ₘ ws 0 ∧
        ws 6 ≠ ws 7 ∧ ws 6 ≠ ws 8 ∧ ws 7 ≠ ws 8 ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (ws 2) ∧ MemLocusM F dim (ws 6) (ws 2)) ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (ws 2) ∧ MemLocusM F dim (ws 7) (ws 2)) ∧
        (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (ws 2) ∧ MemLocusM F dim (ws 8) (ws 2)) ∧
        (ws 1 ⬝ₘ ws 6) = ws 5 ∧ (ws 1 ⬝ₘ ws 7) = ws 5 ∧ (ws 1 ⬝ₘ ws 8) = ws 5) :=
      let hMemL : Def2 N (fun x L => K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ MemLocusM F dim x L) :=
        Definable.fix_last K₀ (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3))
          (def3_isLocus_memLocusM F hdim))
      (Definable.reindex (g := (![5] : Fin 1 → Fin 9)) (Def1.mem_const (omegaM N))).and
        ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 9)) def2_subM).and
          ((Definable.reindex (g := (![5, 3] : Fin 2 → Fin 9)) (DefFn2.fix_left defFn2_appM
            U)).and
            ((Definable.reindex (g := (![6, 0] : Fin 2 → Fin 9)) Def2.mem).and
              ((Definable.reindex (g := (![7, 0] : Fin 2 → Fin 9)) Def2.mem).and
                ((Definable.reindex (g := (![8, 0] : Fin 2 → Fin 9)) Def2.mem).and
                  ((Definable.reindex (g := (![6, 7] : Fin 2 → Fin 9)) Def2.eq.not).and
                    ((Definable.reindex (g := (![6, 8] : Fin 2 → Fin 9)) Def2.eq.not).and
                      ((Definable.reindex (g := (![7, 8] : Fin 2 → Fin 9)) Def2.eq.not).and
                        ((Definable.reindex (g := (![6, 2] : Fin 2 → Fin 9)) hMemL).and
                          ((Definable.reindex (g := (![7, 2] : Fin 2 → Fin 9)) hMemL).and
                            ((Definable.reindex (g := (![8, 2] : Fin 2 → Fin 9)) hMemL).and
                              ((Definable.reindex (g := (![1, 6, 5] : Fin 3 →
                                Fin 9)) defFn2_appM).and
                                ((Definable.reindex (g := (![1, 7, 5] : Fin 3 →
                                  Fin 9)) defFn2_appM).and
                                  (Definable.reindex (g := (![1, 8, 5] : Fin 3 →
                                    Fin 9)) defFn2_appM))))))))))))))
    let hVB : Def2 N (fun L B => K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ L ∧ ValidBallM F dim L B) :=
      Definable.fix_last K₀ (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3))
        (def3_isLocus_validBallM F hdim))
    exact (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 5)) hVB).imp
      (Definable.ex (Definable.ex (Definable.ex (Definable.ex hWit))))
  have hBig : Definable N (k := 11) (fun zs =>
      fstM (zs 0) = zs 2 ∧ sndM (zs 0) = zs 3 ∧ sndM (zs 1) = zs 4 ∧
      fstM (zs 4) = zs 5 ∧ sndM (zs 4) = zs 6 ∧
      (enumPts ⬝ₘ zs 2) = zs 7 ∧
      fstM (fstM (enumReq ⬝ₘ zs 2)) = zs 8 ∧ sndM (fstM (enumReq ⬝ₘ zs 2)) = zs 9 ∧ sndM
        (enumReq ⬝ₘ zs 2) = zs 10 ∧
      (fstM (zs 1) = succOrdM (zs 2)) ∧
      IsBaseFiniteColoring F dim U (funsM dim K₀) (zs 4) ∧
      StageExtendsM (zs 3) (zs 4) ∧
      zs 7 ∈ₘ zs 5 ∧
      ((K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 8) ∧ ValidBallM F dim (zs 8) (zs 9)) →
        ∃ k p₁ p₂ p₃ : N,
          k ∈ₘ omegaM N ∧ zs 10 ⊆ₘ k ∧ (U ⬝ₘ k) = zs 9 ∧
          p₁ ∈ₘ zs 5 ∧ p₂ ∈ₘ zs 5 ∧ p₃ ∈ₘ zs 5 ∧
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 8) ∧ MemLocusM F dim p₁ (zs 8)) ∧
          (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 8) ∧ MemLocusM F dim p₂ (zs 8)) ∧
          (K₀ ⊆ₘ F.R ∧ IsLocusM F dim K₀ (zs 8) ∧ MemLocusM F dim p₃ (zs 8)) ∧
          (zs 6 ⬝ₘ p₁) = k ∧ (zs 6 ⬝ₘ p₂) = k ∧ (zs 6 ⬝ₘ p₃) = k)) := by
    have hFnFst1 : Def2 N (fun nxt n => fstM nxt = succOrdM n) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12
        defFn1_succOrdM))).iff_of_equiv fun nxt n =>
        ⟨fun ⟨u, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨fstM nxt, rfl, h.symm⟩⟩
    have hReqL : DefFn1 N (fun n => fstM (fstM (enumReq ⬝ₘ n))) :=
      ((DefFn2.fix_left defFn2_appM enumReq).comp defFn1_fstM).comp defFn1_fstM
    have hReqB : DefFn1 N (fun n => sndM (fstM (enumReq ⬝ₘ n))) :=
      ((DefFn2.fix_left defFn2_appM enumReq).comp defFn1_fstM).comp defFn1_sndM
    have hReqJ : DefFn1 N (fun n => sndM (enumReq ⬝ₘ n)) :=
      (DefFn2.fix_left defFn2_appM enumReq).comp defFn1_sndM
    exact (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 11)) defFn1_fstM).and
      ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 11)) defFn1_sndM).and
        ((Definable.reindex (g := (![1, 4] : Fin 2 → Fin 11)) defFn1_sndM).and
          ((Definable.reindex (g := (![4, 5] : Fin 2 → Fin 11)) defFn1_fstM).and
            ((Definable.reindex (g := (![4, 6] : Fin 2 → Fin 11)) defFn1_sndM).and
              ((Definable.reindex (g := (![2, 7] : Fin 2 → Fin 11)) (DefFn2.fix_left defFn2_appM
                enumPts)).and
                ((Definable.reindex (g := (![2, 8] : Fin 2 → Fin 11)) hReqL).and
                  ((Definable.reindex (g := (![2, 9] : Fin 2 → Fin 11)) hReqB).and
                    ((Definable.reindex (g := (![2, 10] : Fin 2 → Fin 11)) hReqJ).and
                      ((Definable.reindex (g := (![1, 2] : Fin 2 → Fin 11)) hFnFst1).and
                        ((Definable.reindex (g := (![4] : Fin 1 → Fin 11)) hIsFinPart_def).and
                          ((Definable.reindex (g := (![3, 4] : Fin 2 →
                            Fin 11)) def2_stageExtendsM).and
                            ((Definable.reindex (g := (![7, 5] : Fin 2 → Fin 11)) Def2.mem).and
                              (Definable.reindex (g := (![5, 6, 8, 9, 10] : Fin 5 →
                                Fin 11)) hRichOne)))))))))))))
  exact (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex (Definable.ex
    (Definable.ex (Definable.ex (Definable.ex hBig))))))))).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨n, st, st', D', g', x, L, B, j, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsuc, hfp,
      hext, hxin, hrich⟩
      change fstM (xs 0) = n at h1; change sndM (xs 0) = st at h2; change sndM (xs 1) = st' at h3
      change fstM st' = D' at h4; change sndM st' = g' at h5; change (enumPts ⬝ₘ n) = x at h6
      change fstM (fstM (enumReq ⬝ₘ n)) = L at h7; change sndM (fstM (enumReq ⬝ₘ n)) =
        B at h8; change sndM (enumReq ⬝ₘ n) = j at h9
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9
      refine ⟨hsuc, hfp, hext, hxin, fun hcond => ?_⟩
      rcases hrich hcond with ⟨k, p₁, p₂, p₃, hk, hjk, hUk, hp1, hp2, hp3, h12, h13, h23, hL1,
        hL2, hL3, hc1, hc2, hc3⟩
      exact ⟨k, hk, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2,
        hc3⟩
    · rintro ⟨hsuc, hfp, hext, hxin, hrich⟩
      refine ⟨fstM (xs 0), sndM (xs 0), sndM (xs 1), fstM (sndM (xs 1)), sndM (sndM (xs 1)),
        enumPts ⬝ₘ fstM (xs 0), fstM (fstM (enumReq ⬝ₘ fstM (xs 0))), sndM (fstM
          (enumReq ⬝ₘ fstM (xs 0))),
        sndM (enumReq ⬝ₘ fstM (xs 0)), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsuc, hfp,
          hext, hxin, fun hcond => ?_⟩
      rcases hrich hcond with ⟨k, hk, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1,
        hL2, hL3, hc1, hc2, hc3⟩
      exact ⟨k, p₁, p₂, p₃, hk, hjk, hUk, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2,
        hc3⟩

private lemma exists_baseColoringStep (F : CompleteOrderedFieldM N) {dim U K₀ enumPts enumReq : N}
    (hdim : dim ∈ₘ omegaM N) (hK₀_euc : IsEuclidSubfieldM F K₀)
    (hU_rep : ∀ B : N, B ∈ₘ RatBallSetM F dim → ∀ j : N, j ∈ₘ omegaM N →
      ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B)
    (henumPts_fn : IsFuncM enumPts (omegaM N) (funsM dim K₀))
    (henumReq_fn : IsFuncM enumReq (omegaM N)
      ((LocusSetM F hdim K₀ ×ₘ RatBallSetM F dim) ×ₘ omegaM N)) :
    let K₀dim := funsM dim K₀
    let FinAmb := finSubM K₀dim ×ₘ powersetM (K₀dim ×ₘ omegaM N)
    let StepAmb := omegaM N ×ₘ FinAmb
    ∀ n st : N, n ∈ₘ omegaM N → IsBaseFiniteColoring F dim U K₀dim st →
      ∃ nxt : N, nxt ∈ₘ StepAmb ∧
        BaseColoringStep F dim U K₀ enumPts enumReq (opairM n st) nxt := by
  intro K₀dim FinAmb StepAmb
  let ReqSet := (LocusSetM F hdim K₀ ×ₘ RatBallSetM F dim) ×ₘ omegaM N
  have hK₀dim_subR : K₀dim ⊆ₘ funsM dim F.R := fun z hz =>
    mem_funsM.mpr (funsM_sub_R hK₀_euc.1 hz)
  intro n st hnω hst
  rcases hst with ⟨hst_eq, hDfin, hDsub, hg_fn, hg_ball, hg_dist⟩
  set D := fstM st; set g := sndM st
  -- Substep 1: cover `x := enumPts ⬝ₘ n`!
  let x := enumPts ⬝ₘ n
  have hxK : x ∈ₘ K₀dim := appM_mem henumPts_fn hnω
  have hex1 : ∃ D₁ g₁ : N, IsFiniteM D₁ ∧ D₁ ⊆ₘ K₀dim ∧ IsFuncM g₁ D₁ (omegaM N) ∧
      D ⊆ₘ D₁ ∧ g ⊆ₘ g₁ ∧ x ∈ₘ D₁ ∧
      (∀ y : N, y ∈ₘ D₁ → MemBallM F dim y (U ⬝ₘ (g₁ ⬝ₘ y))) ∧
      DistinctOnM F dim D₁ g₁ := by
    by_cases hxD : x ∈ₘ D
    · exact ⟨D, g, hDfin, hDsub, hg_fn, subM_refl D, subM_refl g, hxD, hg_ball, hg_dist⟩
    · obtain ⟨q, r, hqQ, hrP, hxB, _, _⟩ := exists_small_ratBallM F hdim (funsM_sub_R hK₀_euc.1
      hxK) (zero_lt_one (α := ElemM F))
      have hBin : opairM q r ∈ₘ RatBallSetM F dim := opairM_mem_prodM.mpr ⟨hqQ, hrP⟩
      have hran_fin := isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hg_fn) hDfin
      obtain ⟨b, hbω, hb_bound⟩ := exists_bound_fin_omegaM hran_fin
      obtain ⟨k, hkω, hbk, hUk⟩ := hU_rep (opairM q r) hBin b hbω
      have hknot : ¬ (k ∈ₘ ranM g) := fun hk => mem_irreflM k (hbk k (hb_bound k hk hkω))
      obtain ⟨hg1_fn, hg_sub, hg1x, hg1y, hg1_dist⟩ := extend_fin_by_one F hg_fn hg_dist hxD hkω
        hknot
      refine ⟨insertM x D, insertM (opairM x k) g, isFiniteM_insert hDfin,
        fun z hz => by
          rcases mem_insertM.mp hz with rfl | hzD
          · exact hxK
          · exact hDsub z hzD,
        hg1_fn, fun z hz => mem_insertM.mpr (Or.inr hz), hg_sub, mem_insertM.mpr (Or.inl rfl),
          fun y hy => ?_, hg1_dist⟩
      rcases mem_insertM.mp hy with rfl | hyD
      · rw [hg1x, hUk]; exact hxB
      · rw [hg1y y hyD]; exact hg_ball y hyD
  rcases hex1 with ⟨D₁, g₁, hD₁fin, hD₁sub, hg₁_fn, hDD₁, hgg₁, hxD₁, hg₁_ball, hg₁_dist⟩
  -- Substep 2: satisfy `req := enumReq ⬝ₘ n = ⟨⟨L, B⟩, j⟩`!
  let req := enumReq ⬝ₘ n
  have hreq_mem : req ∈ₘ ReqSet := appM_mem henumReq_fn hnω
  rcases mem_prodM.mp hreq_mem with ⟨LB, hLB, j, hjω, hreq_eq⟩
  rcases mem_prodM.mp hLB with ⟨L, hL_Loc, B, hB_Rat, hLB_eq⟩
  have hL_eq : fstM (fstM req) = L := by rw [hreq_eq, fstM_opairM, hLB_eq, fstM_opairM]
  have hB_eq : sndM (fstM req) = B := by rw [hreq_eq, fstM_opairM, hLB_eq, sndM_opairM]
  have hj_eq : sndM req = j := by rw [hreq_eq, sndM_opairM]
  have hL_is : IsLocusM F dim K₀ L := (mem_locusSetM F hdim).mp hL_Loc
  by_cases hVB : ValidBallM F dim L B
  · have hran1_fin := isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hg₁_fn) hD₁fin
    obtain ⟨b, hbω, hb_bound⟩ := exists_bound_fin_omegaM hran1_fin
    let j' := j ∪ₘ b
    have hj'ω : j' ∈ₘ omegaM N := by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal hjω) (isOrdinalM_mem
        omegaM_isOrdinal hbω) with hlt | heq | hgt
      · have : j' = b := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim (fun h1 =>
        (isOrdinalM_mem omegaM_isOrdinal hbω).1 _ hlt z h1) id, Or.inr⟩
        rwa [this]
      · have : j' = j := extM fun z => by rw [mem_unionM, heq]; exact ⟨fun h => h.elim id id,
        Or.inl⟩
        rwa [this]
      · have : j' = j := extM fun z => by rw [mem_unionM]; exact ⟨fun h => h.elim id (fun h2 =>
        (isOrdinalM_mem omegaM_isOrdinal hjω).1 _ hgt z h2), Or.inl⟩
        rwa [this]
    obtain ⟨k, hkω, hj'k, hUk⟩ := hU_rep B hB_Rat j' hj'ω
    have hjk : j ⊆ₘ k := fun z hz => hj'k z (mem_unionM.mpr (Or.inl hz))
    have hknot : ¬ (k ∈ₘ ranM g₁) := fun hk => mem_irreflM k (hj'k k (mem_unionM.mpr (Or.inr
      (hb_bound k hk hkω))))
    obtain ⟨p₁, p₂, p₃, hp1K, hp2K, hp3K, hp1n, hp2n, hp3n, hp1B, hp2B, hp3B, hp1L, hp2L, hp3L,
      h12, h13, h23, hd1, hd2, hd3⟩ :=
      exists_non_isosceles_tripleM F hdim hK₀_euc hL_is hB_Rat hVB.2.1 hD₁fin
    obtain ⟨hg2_fn, hg12_sub, hg2p1, hg2p2, hg2p3, hg2y, hg2_dist⟩ :=
      extend_fin_by_triple F hdim hg₁_fn hg₁_dist (hK₀dim_subR _ hp1K) (hK₀dim_subR _ hp2K)
        (hK₀dim_subR _ hp3K)
        hp1n hp2n hp3n h12 h13 h23 hd1 hd2 hd3 hkω hknot
    let D₂ := insertM p₃ (insertM p₂ (insertM p₁ D₁))
    let g₂ := insertM (opairM p₃ k) (insertM (opairM p₂ k) (insertM (opairM p₁ k) g₁))
    have hD₂fin : IsFiniteM D₂ := isFiniteM_insert (isFiniteM_insert (isFiniteM_insert hD₁fin))
    have hD₂sub : D₂ ⊆ₘ K₀dim := fun z hz => by
      rcases mem_insertM.mp hz with rfl | hz2; · exact hp3K
      rcases mem_insertM.mp hz2 with rfl | hz1; · exact hp2K
      rcases mem_insertM.mp hz1 with rfl | hzD; · exact hp1K
      exact hD₁sub z hzD
    have hD₁D₂ : D₁ ⊆ₘ D₂ := fun z hz => mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr
      (mem_insertM.mpr (Or.inr hz)))))
    have hg₂_ball : ∀ y : N, y ∈ₘ D₂ → MemBallM F dim y (U ⬝ₘ (g₂ ⬝ₘ y)) := fun y hy => by
      rcases mem_insertM.mp hy with rfl | hy2; · rw [hg2p3, hUk]; exact hp3B
      rcases mem_insertM.mp hy2 with rfl | hy1; · rw [hg2p2, hUk]; exact hp2B
      rcases mem_insertM.mp hy1 with rfl | hyD; · rw [hg2p1, hUk]; exact hp1B
      rw [hg2y y hyD]; exact hg₁_ball y hyD
    let st' := opairM D₂ g₂
    have hst'_amb : st' ∈ₘ FinAmb := opairM_mem_prodM.mpr ⟨mem_finSubM.mpr ⟨hD₂sub, hD₂fin⟩,
      mem_powersetM.mpr fun p hp => by
        rcases mem_prodM.mp (hg2_fn.1 p hp) with ⟨a, ha, b', hb', rfl⟩
        exact opairM_mem_prodM.mpr ⟨hD₂sub a ha, hb'⟩⟩
    refine ⟨opairM (succOrdM n) st', opairM_mem_prodM.mpr ⟨mem_omegaM_succ hnω, hst'_amb⟩, ?_⟩
    dsimp only [BaseColoringStep, IsBaseFiniteColoring, StageExtendsM, st']
    simp only [fstM_opairM, sndM_opairM]
    refine ⟨trivial, ⟨trivial, hD₂fin, hD₂sub, hg2_fn, hg₂_ball, hg2_dist⟩,
      ⟨fun z hz => hD₁D₂ z (hDD₁ z hz), fun z hz => hg12_sub z (hgg₁ z hz)⟩, hD₁D₂ x hxD₁,
        fun _ => ?_⟩
    rw [hL_eq, hB_eq, hj_eq]
    exact ⟨k, hkω, hjk, hUk, p₁, p₂, p₃,
      mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))))),
      mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))),
      mem_insertM.mpr (Or.inl rfl), h12, h13, h23,
      ⟨hK₀_euc.1, hL_is, hp1L⟩, ⟨hK₀_euc.1, hL_is, hp2L⟩, ⟨hK₀_euc.1, hL_is, hp3L⟩, hg2p1,
        hg2p2, hg2p3⟩
  · -- `¬ ValidBallM F dim L B`: just return `⟨succ n, ⟨D₁, g₁⟩⟩`!
    let st' := opairM D₁ g₁
    have hst'_amb : st' ∈ₘ FinAmb := opairM_mem_prodM.mpr ⟨mem_finSubM.mpr ⟨hD₁sub, hD₁fin⟩,
      mem_powersetM.mpr fun p hp => by
        rcases mem_prodM.mp (hg₁_fn.1 p hp) with ⟨a, ha, b', hb', rfl⟩
        exact opairM_mem_prodM.mpr ⟨hD₁sub a ha, hb'⟩⟩
    refine ⟨opairM (succOrdM n) st', opairM_mem_prodM.mpr ⟨mem_omegaM_succ hnω, hst'_amb⟩, ?_⟩
    dsimp only [BaseColoringStep, IsBaseFiniteColoring, StageExtendsM, st']
    simp only [fstM_opairM, sndM_opairM]
    refine ⟨trivial, ⟨trivial, hD₁fin, hD₁sub, hg₁_fn, hg₁_ball, hg₁_dist⟩, ⟨hDD₁, hgg₁⟩, hxD₁,
      fun h => ?_⟩
    rw [hL_eq, hB_eq] at h; exact (hVB h.2.2).elim

private lemma baseStage_of_coloring_sequence (F : CompleteOrderedFieldM N)
    {dim U K₀ enumPts enumReq StepAmb seq : N}
    (hdim : dim ∈ₘ omegaM N) (hK₀_euc : IsEuclidSubfieldM F K₀) (hK₀_cnt : CardLeM K₀ (omegaM N))
    (henumPts_surj : ∀ x : N, x ∈ₘ funsM dim K₀ →
      ∃ n : N, n ∈ₘ omegaM N ∧ (enumPts ⬝ₘ n) = x)
    (henumReq_surj : ∀ x : N, x ∈ₘ (LocusSetM F hdim K₀ ×ₘ RatBallSetM F dim) ×ₘ omegaM N →
      ∃ n : N, n ∈ₘ omegaM N ∧ (enumReq ⬝ₘ n) = x)
    (hseq_ok : ∀ n : N, n ∈ₘ omegaM N →
      (seq ⬝ₘ n) ∈ₘ StepAmb ∧ fstM (seq ⬝ₘ n) = n ∧
        IsBaseFiniteColoring F dim U (funsM dim K₀) (sndM (seq ⬝ₘ n)))
    (hstep_rel : ∀ n : N, n ∈ₘ omegaM N →
      BaseColoringStep F dim U K₀ enumPts enumReq (seq ⬝ₘ n) (seq ⬝ₘ succOrdM n))
    (hmono : ∀ m n : N, m ∈ₘ omegaM N → n ∈ₘ omegaM N → m ⊆ₘ n →
      StageExtendsM (sndM (seq ⬝ₘ m)) (sndM (seq ⬝ₘ n))) :
    ∃ st₀ : N, IsStageM F dim U st₀ := by
  let K₀dim := funsM dim K₀
  let ReqSet := (LocusSetM F hdim K₀ ×ₘ RatBallSetM F dim) ×ₘ omegaM N
  -- Take `c₀ := ⋃_{n ∈ ω} sndM (sndM (seq ⬝ₘ n))`!
  have hgOf_def : DefFn1 N (fun n => sndM (sndM (seq ⬝ₘ n))) :=
    ((DefFn2.fix_left defFn2_appM seq).comp defFn1_sndM).comp defFn1_sndM
  let c₀ := sUnionM (imageM (omegaM N) hgOf_def)
  have hgn_sub : ∀ n : N, n ∈ₘ omegaM N → sndM (sndM (seq ⬝ₘ n)) ⊆ₘ c₀ := fun n hn p hp =>
    mem_sUnionM.mpr ⟨sndM (sndM (seq ⬝ₘ n)), (mem_imageM hgOf_def).mpr ⟨n, hn, rfl⟩, hp⟩
  have hstep_cov : ∀ n : N, n ∈ₘ omegaM N → (enumPts ⬝ₘ n) ∈ₘ fstM (sndM (seq ⬝ₘ succOrdM n)) :=
    fun n hn => by
    have h := (hstep_rel n hn).2.2.2.1
    rw [(hseq_ok n hn).2.1] at h; exact h
  have hc₀_fn : IsFuncM c₀ K₀dim (omegaM N) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases mem_sUnionM.mp hp with ⟨g, hg, hpg⟩
      rcases (mem_imageM hgOf_def).mp hg with ⟨n, hn, rfl⟩
      rcases (hseq_ok n hn).2.2 with ⟨_, _, hDsub, hg_fn, _, _⟩
      rcases mem_prodM.mp (hg_fn.1 p hpg) with ⟨a, ha, k, hk, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hDsub a ha, hk⟩
    · rcases henumPts_surj x hx with ⟨n, hn, hxn⟩
      have hxD : x ∈ₘ fstM (sndM (seq ⬝ₘ succOrdM n)) := hxn ▸ hstep_cov n hn
      have hg_fn := (hseq_ok (succOrdM n) (mem_omegaM_succ hn)).2.2.2.2.2.1
      rcases hg_fn.2 x hxD with ⟨k, hkω, hxk, huniq⟩
      refine ⟨k, hkω, hgn_sub (succOrdM n) (mem_omegaM_succ hn) _ hxk, fun k' hk' => ?_⟩
      rcases mem_sUnionM.mp hk' with ⟨g', hg', hxk'⟩
      rcases (mem_imageM hgOf_def).mp hg' with ⟨m, hm, rfl⟩
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal (mem_omegaM_succ hn)) (isOrdinalM_mem
        omegaM_isOrdinal hm) with hlt | heq | hgt
      · have hsub := (hmono (succOrdM n) m (mem_omegaM_succ hn) hm ((isOrdinalM_mem
        omegaM_isOrdinal hm).1 _ hlt)).2
        have hgm := (hseq_ok m hm).2.2.2.2.2.1
        exact (appM_eq_of_mem hgm hxk').symm.trans (appM_eq_of_mem hgm (hsub _ hxk))
      · rw [← heq] at hxk'; exact huniq k' hxk'
      · have hsub := (hmono m (succOrdM n) hm (mem_omegaM_succ hn) ((isOrdinalM_mem
        omegaM_isOrdinal (mem_omegaM_succ hn)).1 _ hgt)).2
        exact huniq k' (hsub _ hxk')
  have hc₀_app_eq : ∀ n x : N, n ∈ₘ omegaM N → x ∈ₘ fstM (sndM (seq ⬝ₘ n)) →
      (c₀ ⬝ₘ x) = (sndM (sndM (seq ⬝ₘ n)) ⬝ₘ x) := fun n x hn hxD =>
    appM_eq_of_mem hc₀_fn (hgn_sub n hn _ (opairM_appM_mem (hseq_ok n hn).2.2.2.2.2.1 hxD))
  refine ⟨opairM K₀ c₀, ?_⟩
  unfold IsStageM; simp only [fstM_opairM, sndM_opairM]
  refine ⟨trivial, hK₀_euc, hK₀_cnt, hc₀_fn, ?_, ?_, ?_⟩
  · -- Ball constraint!
    intro x hx
    rcases henumPts_surj x hx with ⟨n, hn, hxn⟩
    have hxD : x ∈ₘ fstM (sndM (seq ⬝ₘ succOrdM n)) := hxn ▸ hstep_cov n hn
    rw [hc₀_app_eq (succOrdM n) x (mem_omegaM_succ hn) hxD]
    exact (hseq_ok (succOrdM n) (mem_omegaM_succ hn)).2.2.2.2.2.2.1 x hxD
  · -- Distinct distances: any 4 points lie in `D_M` for `M = max(n₁, n₂, n₃, n₄)`!
    intro x y u v hx hy hu hv h1 h2 h3 hxy huv hsd
    rcases henumPts_surj x hx with ⟨n₁, hn₁, hxn₁⟩
    rcases henumPts_surj y hy with ⟨n₂, hn₂, hyn₂⟩
    rcases henumPts_surj u hu with ⟨n₃, hn₃, hun₃⟩
    rcases henumPts_surj v hv with ⟨n₄, hn₄, hvn₄⟩
    have hmax2 : ∀ a b : N, a ∈ₘ omegaM N → b ∈ₘ omegaM N → ∃ M : N, M ∈ₘ omegaM N ∧ a ⊆ₘ M ∧
      b ⊆ₘ M := fun a b ha hb => by
      rcases ord_trichotomy (isOrdinalM_mem omegaM_isOrdinal ha) (isOrdinalM_mem omegaM_isOrdinal
        hb) with hlt | heq | hgt
      · exact ⟨b, hb, (isOrdinalM_mem omegaM_isOrdinal hb).1 a hlt, subM_refl b⟩
      · exact ⟨a, ha, subM_refl a, heq ▸ subM_refl a⟩
      · exact ⟨a, ha, subM_refl a, (isOrdinalM_mem omegaM_isOrdinal ha).1 b hgt⟩
    rcases hmax2 (succOrdM n₁) (succOrdM n₂) (mem_omegaM_succ hn₁) (mem_omegaM_succ hn₂) with ⟨m₁,
      hm₁, h1m, h2m⟩
    rcases hmax2 (succOrdM n₃) (succOrdM n₄) (mem_omegaM_succ hn₃) (mem_omegaM_succ hn₄) with ⟨m₂,
      hm₂, h3m, h4m⟩
    rcases hmax2 m₁ m₂ hm₁ hm₂ with ⟨M, hM, hm1M, hm2M⟩
    have hxM : x ∈ₘ fstM (sndM (seq ⬝ₘ M)) := (hmono _ M (mem_omegaM_succ hn₁) hM (fun z hz =>
      hm1M z (h1m z hz))).1 x (hxn₁ ▸ hstep_cov n₁ hn₁)
    have hyM : y ∈ₘ fstM (sndM (seq ⬝ₘ M)) := (hmono _ M (mem_omegaM_succ hn₂) hM (fun z hz =>
      hm1M z (h2m z hz))).1 y (hyn₂ ▸ hstep_cov n₂ hn₂)
    have huM : u ∈ₘ fstM (sndM (seq ⬝ₘ M)) := (hmono _ M (mem_omegaM_succ hn₃) hM (fun z hz =>
      hm2M z (h3m z hz))).1 u (hun₃ ▸ hstep_cov n₃ hn₃)
    have hvM : v ∈ₘ fstM (sndM (seq ⬝ₘ M)) := (hmono _ M (mem_omegaM_succ hn₄) hM (fun z hz =>
      hm2M z (h4m z hz))).1 v (hvn₄ ▸ hstep_cov n₄ hn₄)
    rw [hc₀_app_eq M x hM hxM, hc₀_app_eq M y hM hyM] at h1
    rw [hc₀_app_eq M x hM hxM, hc₀_app_eq M u hM huM] at h2
    rw [hc₀_app_eq M x hM hxM, hc₀_app_eq M v hM hvM] at h3
    exact (hseq_ok M hM).2.2.2.2.2.2.2 x y u v hxM hyM huM hvM h1 h2 h3 hxy huv hsd
  · -- Small-Ball-Richness!
    intro L B j hL hVB hj
    have hreq_in : opairM (opairM L B) j ∈ₘ ReqSet :=
      opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨(mem_locusSetM F hdim).mpr hL, hVB.1⟩, hj⟩
    rcases henumReq_surj _ hreq_in with ⟨n, hn, hreq_eq⟩
    have hrel := (hstep_rel n hn).2.2.2.2
    have hfst_n : fstM (seq ⬝ₘ n) = n := (hseq_ok n hn).2.1
    dsimp only at hrel
    rw [hfst_n, hreq_eq] at hrel
    simp only [fstM_opairM, sndM_opairM] at hrel
    rcases hrel ⟨hK₀_euc.1, hL, hVB⟩ with ⟨k, hkω, hjk, hUk, p₁, p₂, p₃, hp1D, hp2D, hp3D, h12,
      h13, h23, hL1, hL2, hL3, hc1, hc2, hc3⟩
    have hDsub := (hseq_ok (succOrdM n) (mem_omegaM_succ hn)).2.2.2.2.1
    refine ⟨k, hkω, hjk, hUk, p₁, p₂, p₃, hDsub p₁ hp1D, hDsub p₂ hp2D, hDsub p₃ hp3D, h12, h13,
      h23,
      hL1.2.2, hL2.2.2, hL3.2.2, ?_, ?_, ?_⟩
    · rw [hc₀_app_eq (succOrdM n) p₁ (mem_omegaM_succ hn) hp1D]; exact hc1
    · rw [hc₀_app_eq (succOrdM n) p₂ (mem_omegaM_succ hn) hp2D]; exact hc2
    · rw [hc₀_app_eq (succOrdM n) p₃ (mem_omegaM_succ hn) hp3D]; exact hc3

/-- **Existence of Base Stage (`exists_baseStageM`)**:
There exists a valid stage `st₀ = ⟨K₀, c₀⟩` on `K₀ := euclidClosureM F ∅`! -/
theorem exists_baseStageM (F : CompleteOrderedFieldM N) {dim U : N}
    (hdim : dim ∈ₘ omegaM N) (hdim_ne : dim ≠ emptyM N)
    (_hU_fn : IsFuncM U (omegaM N) (RatBallSetM F dim))
    (hU_rep : ∀ B : N, B ∈ₘ RatBallSetM F dim → ∀ j : N, j ∈ₘ omegaM N →
      ∃ k : N, k ∈ₘ omegaM N ∧ j ⊆ₘ k ∧ (U ⬝ₘ k) = B) :
    ∃ st₀ : N, IsStageM F dim U st₀ := by
  let K₀ := euclidClosureM F (emptyM N)
  have hK₀_euc : IsEuclidSubfieldM F K₀ := euclidClosureM_isEuclidSubfield F (emptyM_sub F.R)
  have hK₀_cnt : CardLeM K₀ (omegaM N) := cardLeM_euclidClosureM F (emptyM_sub F.R)
    (cardLeM_of_subM (emptyM_sub _))
  let K₀dim := funsM dim K₀
  have hK₀dim_cnt : CardLeM K₀dim (omegaM N) := cardLeM_funsM_omega hK₀_cnt hdim
  have hK₀dim_ne : ∃ x : N, x ∈ₘ K₀dim := ⟨vZeroM F dim, mem_funsM.mpr (mkFuncM_isFunc _
    fun _ _ => hK₀_euc.2.1)⟩
  obtain ⟨enumPts, henumPts_fn, henumPts_surj⟩ := exists_surj_omegaM hK₀dim_cnt hK₀dim_ne
  let Loc₀ := LocusSetM F hdim K₀
  have hLoc₀_cnt : CardLeM Loc₀ (omegaM N) := cardLeM_locusSetM F hdim hK₀_cnt
  have hLoc₀_ne : ∃ L : N, L ∈ₘ Loc₀ := locusSetM_nonempty F hdim hdim_ne hK₀_euc
  let ReqSet := (Loc₀ ×ₘ RatBallSetM F dim) ×ₘ omegaM N
  have hReq_cnt : CardLeM ReqSet (omegaM N) :=
    cardLeM_prod omega_isInfCardinal (cardLeM_prod omega_isInfCardinal hLoc₀_cnt
      (cardLeM_ratBallSetM F hdim)) (cardLeM_refl _)
  have hB₀_ne : ∃ B : N, B ∈ₘ RatBallSetM F dim := by
    have h0q : F.zero ∈ₘ ratSetM F := hK₀_euc.ratSetM_sub |> fun _ => mem_ratSetM.mpr
      ⟨F.zero_mem, emptyM N, emptyM N, succOrdM (emptyM N), mem_omegaM_zero, mem_omegaM_zero,
        mem_omegaM_succ mem_omegaM_zero, fun h0 => by
          have h1 : emptyM N ∈ₘ succOrdM (emptyM N) := mem_succOrdM.mpr (Or.inl rfl)
          rw [h0] at h1; exact notMem_emptyM _ h1,
        by rw [natToF_zero, sub_self, zero_div]; rfl⟩
    exact ⟨opairM (vZeroM F dim) F.one, opairM_mem_prodM.mpr ⟨mem_funsM.mpr (mkFuncM_isFunc _
      fun _ _ => h0q), one_mem_ratPosSetM F⟩⟩
  have hReq_ne : ∃ q : N, q ∈ₘ ReqSet := by
    rcases hLoc₀_ne with ⟨L₀, hL₀⟩; rcases hB₀_ne with ⟨B₀, hB₀⟩
    exact ⟨opairM (opairM L₀ B₀) (emptyM N), opairM_mem_prodM.mpr ⟨opairM_mem_prodM.mpr ⟨hL₀,
      hB₀⟩, mem_omegaM_zero⟩⟩
  obtain ⟨enumReq, henumReq_fn, henumReq_surj⟩ := exists_surj_omegaM hReq_cnt hReq_ne
  let FinAmb := finSubM K₀dim ×ₘ powersetM (K₀dim ×ₘ omegaM N)
  let IsFinPart := IsBaseFiniteColoring F dim U K₀dim
  have hK₀dim_subR : K₀dim ⊆ₘ funsM dim F.R := fun z hz =>
    mem_funsM.mpr (funsM_sub_R hK₀_euc.1 hz)
  have hIsFinPart_def := def1_isBaseFiniteColoring F hdim U hK₀dim_subR
  let StepAmb := omegaM N ×ₘ FinAmb
  obtain ⟨θS, hθS_ord, woS, hwoS_bij⟩ := well_order_exists StepAmb
  let BaseRel := BaseColoringStep F dim U K₀ enumPts enumReq
  have hBaseRel_def := def2_baseColoringStep F hdim U K₀ enumPts enumReq hIsFinPart_def
  have hBaseStep_ex := exists_baseColoringStep F hdim hK₀_euc hU_rep henumPts_fn henumReq_fn
  -- Run `omega_rec` from `x₀ = ⟨∅, ⟨∅, ∅⟩⟩` using `H := woLeastM θS woS BaseRel x₀`!
  let st_init := opairM (emptyM N) (emptyM N)
  let x₀ := opairM (emptyM N) st_init
  let H := woLeastM θS woS BaseRel x₀
  have hH_def : DefFn1 N H := defFn1_woLeastM hθS_ord hwoS_bij hBaseRel_def x₀
  obtain ⟨seq, hseq_fn, hseq_0, hseq_succ⟩ := omega_rec x₀ hH_def
  -- Prove by `omegaM_ind`: `∀ n ∈ ω, seq ⬝ₘ n ∈ StepAmb ∧ fstM (seq ⬝ₘ n) = n ∧ IsFinPart (sndM
  -- (seq ⬝ₘ n))`!
  have hseq_ok : ∀ n : N, n ∈ₘ omegaM N →
      (seq ⬝ₘ n) ∈ₘ StepAmb ∧ fstM (seq ⬝ₘ n) = n ∧ IsFinPart (sndM (seq ⬝ₘ n)) := by
    let Q : N → Prop := fun n => (seq ⬝ₘ n) ∈ₘ StepAmb ∧ fstM (seq ⬝ₘ n) = n ∧ IsFinPart (sndM
      (seq ⬝ₘ n))
    have hQ : Def1 N Q :=
      ((Def1.mem_const StepAmb).comp_fn (DefFn2.fix_left defFn2_appM seq)).and
        (((Def1.ex_of_def2 (((DefFn2.fix_left defFn2_appM seq).comp defFn1_fstM).and
          Def2.eq.swap)).iff_of_equiv fun n =>
          ⟨fun ⟨y, h1, h2⟩ => h1.trans h2, fun h => ⟨n, h, rfl⟩⟩).and
          (hIsFinPart_def.comp_fn ((DefFn2.fix_left defFn2_appM seq).comp defFn1_sndM)))
    refine omegaM_ind hQ ?_ ?_
    · rw [hseq_0]; dsimp only [x₀]; simp only [fstM_opairM, sndM_opairM]
      have hst0_amb : st_init ∈ₘ FinAmb := opairM_mem_prodM.mpr
        ⟨mem_finSubM.mpr ⟨emptyM_sub _, isFiniteM_empty⟩, mem_powersetM.mpr (emptyM_sub _)⟩
      refine ⟨opairM_mem_prodM.mpr ⟨mem_omegaM_zero, hst0_amb⟩, trivial, ?_⟩
      dsimp only [IsFinPart, IsBaseFiniteColoring, st_init]; simp only [fstM_opairM, sndM_opairM]
      exact ⟨trivial, isFiniteM_empty, emptyM_sub _,
        ⟨emptyM_sub _, fun _ h => (notMem_emptyM _ h).elim⟩,
        fun _ h => (notMem_emptyM _ h).elim, fun _ _ _ _ h => (notMem_emptyM _ h).elim⟩
    · intro n hn ⟨hmem, hfst, hfp⟩
      rw [hseq_succ n hn]
      rcases mem_prodM.mp hmem with ⟨a, _, b, _, hab⟩
      have ha : a = n := by rw [hab, fstM_opairM] at hfst; exact hfst
      have hb : b = sndM (seq ⬝ₘ n) := by rw [hab, sndM_opairM]
      have hcur_eq : (seq ⬝ₘ n) = opairM n (sndM (seq ⬝ₘ n)) := by rw [hab, ha, hb]; simp only
        [sndM_opairM]
      have hex : ∃ nxt : N, nxt ∈ₘ StepAmb ∧ BaseRel (seq ⬝ₘ n) nxt := by
        rw [hcur_eq]; exact hBaseStep_ex n (sndM (seq ⬝ₘ n)) hn hfp
      have hsp := woLeastM_spec hθS_ord hwoS_bij hBaseRel_def x₀ (seq ⬝ₘ n) hex
      refine ⟨hsp.1, ?_, hsp.2.2.1⟩
      have h1 := hsp.2.1; rw [hfst] at h1; exact h1
  have hstep_rel : ∀ n : N, n ∈ₘ omegaM N → BaseRel (seq ⬝ₘ n) (seq ⬝ₘ succOrdM n) := fun n hn => by
    rcases hseq_ok n hn with ⟨hmem, hfst, hfp⟩
    rcases mem_prodM.mp hmem with ⟨a, _, b, _, hab⟩
    have hcur_eq : (seq ⬝ₘ n) = opairM n (sndM (seq ⬝ₘ n)) := by
      have ha : a = n := by rw [hab, fstM_opairM] at hfst; exact hfst
      have hb : b = sndM (seq ⬝ₘ n) := by rw [hab, sndM_opairM]
      rw [hab, ha, hb]; simp only [sndM_opairM]
    rw [hseq_succ n hn]
    have hex : ∃ nxt : N, nxt ∈ₘ StepAmb ∧ BaseRel (seq ⬝ₘ n) nxt := by
      rw [hcur_eq]; exact hBaseStep_ex n (sndM (seq ⬝ₘ n)) hn hfp
    exact (woLeastM_spec hθS_ord hwoS_bij hBaseRel_def x₀ (seq ⬝ₘ n) hex).2
  -- Monotonicity: `m ⊆ n → StageExtendsM (sndM (seq m)) (sndM (seq n))`!
  have hmono : ∀ m n : N, m ∈ₘ omegaM N → n ∈ₘ omegaM N → m ⊆ₘ n →
      StageExtendsM (sndM (seq ⬝ₘ m)) (sndM (seq ⬝ₘ n)) := fun m n hm hn hmn => by
    let Q : N → Prop := fun k => m ⊆ₘ k → StageExtendsM (sndM (seq ⬝ₘ m)) (sndM (seq ⬝ₘ k))
    have hQ : Def1 N Q :=
      (Def1.of_def2_left m def2_subM).imp
        ((Def1.of_def2_left (sndM (seq ⬝ₘ m)) def2_stageExtendsM).comp_fn ((DefFn2.fix_left
          defFn2_appM seq).comp defFn1_sndM))
    refine omegaM_ind hQ
      (fun hm0 => by
        have hm_eq : m = emptyM N := extM fun z => ⟨fun hz => hm0 z hz, fun hz => (notMem_emptyM z
          hz).elim⟩
        rw [hm_eq]; exact ⟨subM_refl _, subM_refl _⟩)
      (fun k hk ih hmsk => by
        rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hm) (isOrdinalM_mem omegaM_isOrdinal
          (mem_omegaM_succ hk))).mp hmsk with hlt | heq
        · have hmk : m ⊆ₘ k := by
            rcases mem_succOrdM.mp hlt with rfl | hlt'
            · exact subM_refl m
            · exact (isOrdinalM_mem omegaM_isOrdinal hk).1 m hlt'
          have h1 := ih hmk
          have h2 : StageExtendsM (sndM (seq ⬝ₘ k)) (sndM (seq ⬝ₘ succOrdM k)) := (hstep_rel k
            hk).2.2.1
          exact ⟨fun z hz => h2.1 z (h1.1 z hz), fun z hz => h2.2 z (h1.2 z hz)⟩
        · rw [heq]; exact ⟨subM_refl _, subM_refl _⟩)
      n hn hmn
  exact baseStage_of_coloring_sequence F hdim hK₀_euc hK₀_cnt henumPts_surj henumReq_surj
    hseq_ok hstep_rel hmono

end KunenStage

end Internal
end Erdos1127
