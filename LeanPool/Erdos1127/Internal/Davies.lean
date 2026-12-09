/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.RealModel
public import LeanPool.Erdos1127.Cohen.CohenForcing

/-!
# Davies's Converse Inside ZFC and Unprovability of Erdős #1127

[Davies (1972), Theorem 2](https://doi.org/10.1017/S0305004100046983) proved the converse
on the real line by adapting Erdős and Kakutani's method. This file internalizes the
converse in models of ZFC and applies it in the Cohen extension.

1. `e1127Dim1_imp_CH`: if any internal complete ordered field `F : CompleteOrderedFieldM N`
   admits a countable distinct-distance coloring in dimension `1`, then `N ⊨ chSentence`
   (internalized translate-pigeonhole injection `F.R ↪ ω × (ω₁ × ω₁)`).
2. `models_E1127_imp_CH`: `(N ⊨ erdos1127Sentence) → (N ⊨ chSentence)` (instantiated at
`realFieldM N`
   and `dim = 1`).
3. `erdos1127_consistent_neg`: `Consistent ZFC → Consistent (insert (∼ erdos1127Sentence) ZFC)`
   (via Cohen forcing `not_CH_consistent`).
4. `erdos1127_not_provable`: unconditional `¬ (ZFC ⊨ᵇ erdos1127Sentence)` (via `ZFC_consistent`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible Forcing Cohen

section InternalDavies

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-- Embed a scalar `r ∈ F.R` as the 1-tuple `{(0, r)} ∈ funsM 1 F.R`. -/
noncomputable def vec1M (r : N) : N := singM (opairM (emptyM N) r)

lemma vec1M_isFunc {R r : N} (hr : r ∈ₘ R) : IsFuncM (vec1M r) (natToM N 1) R := by
  have h0in1 : emptyM N ∈ₘ natToM N 1 := mem_succOrdM.mpr (Or.inl rfl)
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rw [vec1M, mem_singM] at hp; subst hp
    exact opairM_mem_prodM.mpr ⟨h0in1, hr⟩
  · rcases mem_succOrdM.mp hi with rfl | hi0
    · refine ⟨r, hr, mem_singM.mpr rfl, fun y hy => ?_⟩
      exact (opairM_inj (mem_singM.mp hy)).2
    · exact (notMem_emptyM i hi0).elim

lemma vec1M_mem_funs {R r : N} (hr : r ∈ₘ R) : vec1M r ∈ₘ funsM (natToM N 1) R :=
  mem_funsM.mpr (vec1M_isFunc hr)

lemma vec1M_app {R r : N} (hr : r ∈ₘ R) : (vec1M r ⬝ₘ emptyM N) = r :=
  appM_eq_of_mem (vec1M_isFunc hr) (mem_singM.mpr rfl)

lemma vec1M_inj {r₁ r₂ : N} (h : vec1M r₁ = vec1M r₂) : r₁ = r₂ := by
  have hmem : opairM (emptyM N) r₁ ∈ₘ vec1M r₂ := h ▸ mem_singM.mpr rfl
  exact (opairM_inj (mem_singM.mp hmem)).2

lemma defFn1_vec1M : DefFn1 N (vec1M (N := N)) :=
  (DefFn2.fix_left defFn2_opairM (emptyM N)).comp defFn1_singM

/-- Squared distance in dimension 1 equals `(a - b)²`. -/
lemma sqDistSeq_dim1 (F : CompleteOrderedFieldM N) (a b : ElemM F) :
    let s := mkPairTupleM F.zero ((a - b) * (a - b)).val
    IsSqDistSeqM F (natToM N 1) (vec1M a.val) (vec1M b.val) s ∧ (s ⬝ₘ natToM N 1) = ((a - b) *
      (a - b)).val := by
  intro s
  have hsq_mem : ((a - b) * (a - b)).val ∈ₘ F.R := ((a - b) * (a - b)).mem
  have hs_fn : IsFuncM s (succOrdM (natToM N 1)) F.R :=
    isFuncM_mkPairTupleM F.zero_mem hsq_mem
  refine ⟨⟨hs_fn, appM_mkPairTupleM_zero F.zero_mem hsq_mem, fun i hi => ?_⟩,
    appM_mkPairTupleM_one F.zero_mem hsq_mem⟩
  rcases mem_succOrdM.mp hi with rfl | hi0
  · refine ⟨(a - b).val, (a - b).mem, ?_, ?_⟩
    · change (F.add ⬝ₘ opairM (vec1M b.val ⬝ₘ emptyM N) (a - b).val) = (vec1M a.val ⬝ₘ emptyM N)
      rw [vec1M_app a.mem, vec1M_app b.mem]
      exact congrArg ElemM.val (show b + (a - b) = a by ring)
    · change (s ⬝ₘ natToM N 1) = (F.add ⬝ₘ opairM (s ⬝ₘ emptyM N) (F.mul ⬝ₘ opairM (a - b).val
      (a - b).val))
      rw [appM_mkPairTupleM_zero F.zero_mem hsq_mem, appM_mkPairTupleM_one F.zero_mem hsq_mem]
      exact (congrArg ElemM.val (show (0 : ElemM F) + (a - b) * (a - b) = (a - b) *
        (a - b) by ring)).symm
  · exact (notMem_emptyM i hi0).elim

lemma sqDistEq_dim1_of_sq_eq (F : CompleteOrderedFieldM N) {a b u v : ElemM F}
    (h : (a - b) * (a - b) = (u - v) * (u - v)) :
    SqDistEqM F (natToM N 1) (vec1M a.val) (vec1M b.val) (vec1M u.val) (vec1M v.val) := by
  have h1 := sqDistSeq_dim1 F a b
  have h2 := sqDistSeq_dim1 F u v
  exact ⟨_, _, ((a - b) * (a - b)).val, ((a - b) * (a - b)).mem, h1.1, h2.1, h1.2,
    h2.2.trans (congrArg ElemM.val h.symm)⟩

private lemma defFn2_translatedColor (F : CompleteOrderedFieldM N) (c ι : N) :
    DefFn2 N (fun x α => c ⬝ₘ vec1M (F.add ⬝ₘ opairM x (ι ⬝ₘ α))) := by
  have h4 : Definable N (k := 5) (fun zs =>
      (ι ⬝ₘ zs 1) = zs 3 ∧ (F.add ⬝ₘ opairM (zs 0) (zs 3)) = zs 4 ∧ (c ⬝ₘ vec1M (zs 4)) =
        zs 2) := by
    have c1 : Definable N (k := 5) (fun zs => (ι ⬝ₘ zs 1) = zs 3) :=
      Definable.reindex (g := (![1, 3] : Fin 2 → Fin 5)) (DefFn2.fix_left defFn2_appM ι)
    have c2 : Definable N (k := 5) (fun zs => (F.add ⬝ₘ opairM (zs 0) (zs 3)) = zs 4) :=
      Definable.reindex (g := (![0, 3, 4] : Fin 3 → Fin 5)) (ElemM.defFn2_addF F)
    have c3 : Definable N (k := 5) (fun zs => (c ⬝ₘ vec1M (zs 4)) = zs 2) :=
      Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5))
        (defFn1_vec1M.comp (DefFn2.fix_left defFn2_appM c))
    exact c1.and (c2.and c3)
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨d, s, hd, hs, hc⟩
      change (ι ⬝ₘ xs 1) = d at hd; change (F.add ⬝ₘ opairM (xs 0) d) = s at hs
      change (c ⬝ₘ vec1M s) = xs 2 at hc
      rw [← hd] at hs; rw [← hs] at hc; exact hc
    · intro h; exact ⟨ι ⬝ₘ xs 1, F.add ⬝ₘ opairM (xs 0) (ι ⬝ₘ xs 1), rfl, rfl, h⟩

omit [N ⊨ ZFC] in
private lemma def3_eq_of_same_first_argument {col : N → N → N} (hcol_def : DefFn2 N col) :
    Def3 N (fun x α β => col x α = col x β) := by
  have h4 : Definable N (k := 4) (fun zs => col (zs 0) (zs 1) = zs 3 ∧ col (zs 0) (zs 2) =
    zs 3) :=
    (Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) hcol_def).and
      (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) hcol_def)
  exact (Definable.ex h4).iff_of_equiv fun xs => by
    constructor
    · rintro ⟨k, h1, h2⟩; exact h1.trans h2.symm
    · intro h; exact ⟨col (xs 0) (xs 1), rfl, h.symm⟩

/-- Internal form of [Davies (1972), Theorem 2](https://doi.org/10.1017/S0305004100046983).
If a complete ordered field `F` in a model of ZFC has a countable distinct-distance coloring
in dimension one, the model satisfies CH. -/
theorem e1127Dim1_imp_CH (F : CompleteOrderedFieldM N) (h1 : E1127DimM F (natToM N 1)) :
    N ⊨ chSentence := by
  rw [models_CH_iff]
  set ω := omegaM N
  set ω₁ := succCardM ω
  have hω₁_card : IsCardinalM ω₁ := (succCardM_spec omegaM_isCardinal).1
  have hω₁_inf : IsInfCardinalM ω₁ :=
    ⟨hω₁_card, hω₁_card.1.1 ω (succCardM_spec omegaM_isCardinal).2.2.1⟩
  have hω₁_le_P : CardLeM ω₁ (powersetM ω) := succCardM_omega_le_powersetM
  have hR_eq_P : CardEqM F.R (powersetM ω) := cardEqM_R_powerset_omega F
  -- Obtain an injection `ι : ω₁ ↪ F.R`.
  have hω₁_le_R : CardLeM ω₁ F.R := cardLeM_trans hω₁_le_P (cardLeM_of_cardEqM (cardEqM_symm
    hR_eq_P))
  rcases hω₁_le_R with ⟨ι, hι_inj⟩
  rcases h1 with ⟨c, hc_fn, hc_dist⟩
  -- Definable map `col x α = c(vec1(x + ι(α)))` on `F.R × ω₁ → ω`.
  let col : N → N → N := fun x α => c ⬝ₘ vec1M (F.add ⬝ₘ opairM x (ι ⬝ₘ α))
  have hcol_def : DefFn2 N col := defFn2_translatedColor F c ι
  have hcol_eq_def := def3_eq_of_same_first_argument hcol_def
  -- For every `x ∈ F.R`, `α ↦ col x α` maps `ω₁ → ω` and hence is not injective!
  have hpair_exists : ∀ x : N, x ∈ₘ F.R →
      ∃ α : N, α ∈ₘ ω₁ ∧ ∃ β : N, β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β := by
    intro x hx
    by_contra hnone
    push Not at hnone
    -- Build an injection `f : ω₁ ↪ ω` from `α ↦ col x α`, contradicting `ω < ω₁`.
    have hf_def : DefFn1 N (fun α => opairM α (col x α)) :=
      (Definable.ex ((Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) (DefFn2.fix_left hcol_def
        x)).and
        (Definable.reindex (g := (![0, 2, 1] : Fin 3 → Fin 3)) defFn2_opairM))).iff_of_equiv
          fun xs => by
        constructor
        · rintro ⟨k, hk, hop⟩; change col x (xs 0) = k at hk; rw [← hk] at hop; exact hop
        · intro h; exact ⟨col x (xs 0), rfl, h⟩
    let f : N := imageM ω₁ hf_def
    have hf_fn : IsFuncM f ω₁ ω := by
      refine ⟨fun p hp => ?_, fun α hα => ?_⟩
      · rcases (mem_imageM hf_def).mp hp with ⟨α, hα, rfl⟩
        have hsum_mem : (F.add ⬝ₘ opairM x (ι ⬝ₘ α)) ∈ₘ F.R :=
          appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨hx, appM_mem hι_inj.1 hα⟩)
        exact opairM_mem_prodM.mpr ⟨hα, appM_mem hc_fn (vec1M_mem_funs hsum_mem)⟩
      · have hsum_mem : (F.add ⬝ₘ opairM x (ι ⬝ₘ α)) ∈ₘ F.R :=
          appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨hx, appM_mem hι_inj.1 hα⟩)
        refine ⟨col x α, appM_mem hc_fn (vec1M_mem_funs hsum_mem),
          (mem_imageM hf_def).mpr ⟨α, hα, rfl⟩, fun y hy => ?_⟩
        rcases (mem_imageM hf_def).mp hy with ⟨α', _, hop⟩
        rcases opairM_inj hop with ⟨h1, h2⟩
        rw [h1] at h2; exact h2.symm
    have hf_inj : IsInjM f ω₁ ω := by
      refine ⟨hf_fn, fun α hα β hβ heq => ?_⟩
      have hαv : (f ⬝ₘ α) = col x α := appM_eq_of_mem hf_fn ((mem_imageM hf_def).mpr ⟨α, hα, rfl⟩)
      have hβv : (f ⬝ₘ β) = col x β := appM_eq_of_mem hf_fn ((mem_imageM hf_def).mpr ⟨β, hβ, rfl⟩)
      by_contra hne
      exact hnone α hα β hβ hne (hαv.symm.trans (heq.trans hβv))
    exact not_cardLeM_of_ord_lt hω₁_card (succCardM_spec omegaM_isCardinal).2.2.1 ⟨f, hf_inj⟩
  -- Define canonical least witnesses `αOf(x) ∈ ω₁` and `βOf(x) ∈ ω₁` via `ord_least`!
  have hHasPair : Def2 N (fun x α => α ∈ₘ ω₁ ∧ ∃ β : N, β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) :=
    (Def2.of_def1_right (Def1.mem_const ω₁)).and
      (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const ω₁)).and
        ((Def3.of_def2_12 Def2.eq.not).and hcol_eq_def)))
  have hIsLeastα : Def2 N (fun x α => (α ∈ₘ ω₁ ∧ ∃ β : N, β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) ∧
      ∀ γ : N, γ ∈ₘ α → ¬ (γ ∈ₘ ω₁ ∧ ∃ β : N, β ∈ₘ ω₁ ∧ γ ≠ β ∧ col x γ = col x β)) := by
    have h3 : Def3 N (fun x α γ => γ ∈ₘ α → ¬ (γ ∈ₘ ω₁ ∧ ∃ β : N, β ∈ₘ ω₁ ∧ γ ≠ β ∧ col x γ =
      col x β)) :=
      (Def3.of_def2_12 Def2.mem.swap).imp (Def3.of_def2_02 hHasPair.not)
    exact hHasPair.and (Def2.all_of_def3 h3)
  have hIsLeastβ : Def3 N (fun x α β => (β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) ∧
      ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ ω₁ ∧ α ≠ γ ∧ col x α = col x γ)) := by
    have hBase : Def3 N (fun x α β => β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) :=
      (Def3.of_def1_2 (Def1.mem_const ω₁)).and ((Def3.of_def2_12 Def2.eq.not).and hcol_eq_def)
    have h4 : Definable N (k := 4) (fun zs =>
        zs 3 ∈ₘ zs 2 → ¬ (zs 3 ∈ₘ ω₁ ∧ zs 1 ≠ zs 3 ∧ col (zs 0) (zs 1) = col (zs 0) (zs 3))) :=
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem).imp
        ((Definable.reindex (g := (![0, 1, 3] : Fin 3 → Fin 4)) hBase).not)
    exact hBase.and ((Definable.all h4).iff_of_equiv fun _ => Iff.rfl)
  -- Build the internal graph `Φ ⊆ F.R × (ω × (ω₁ × ω₁))` mapping `x ↦ ⟨col x α, ⟨α, β⟩⟩`!
  have hΦ_def : Def1 N (fun p => ∃ x α β : N,
      x ∈ₘ F.R ∧
      ((α ∈ₘ ω₁ ∧ ∃ β' : N, β' ∈ₘ ω₁ ∧ α ≠ β' ∧ col x α = col x β') ∧
        ∀ γ : N, γ ∈ₘ α → ¬ (γ ∈ₘ ω₁ ∧ ∃ β' : N, β' ∈ₘ ω₁ ∧ γ ≠ β' ∧ col x γ = col x β')) ∧
      ((β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) ∧
        ∀ γ : N, γ ∈ₘ β → ¬ (γ ∈ₘ ω₁ ∧ α ≠ γ ∧ col x α = col x γ)) ∧
      p = opairM x (opairM (col x α) (opairM α β))) := by
    have h4 : Definable N (k := 4) (fun zs =>
        zs 1 ∈ₘ F.R ∧
        ((zs 2 ∈ₘ ω₁ ∧ ∃ β' : N, β' ∈ₘ ω₁ ∧ zs 2 ≠ β' ∧ col (zs 1) (zs 2) = col (zs 1) β') ∧
          ∀ γ : N, γ ∈ₘ zs 2 → ¬ (γ ∈ₘ ω₁ ∧ ∃ β' : N, β' ∈ₘ ω₁ ∧ γ ≠ β' ∧ col (zs 1) γ = col
            (zs 1) β')) ∧
        ((zs 3 ∈ₘ ω₁ ∧ zs 2 ≠ zs 3 ∧ col (zs 1) (zs 2) = col (zs 1) (zs 3)) ∧
          ∀ γ : N, γ ∈ₘ zs 3 → ¬ (γ ∈ₘ ω₁ ∧ zs 2 ≠ γ ∧ col (zs 1) (zs 2) = col (zs 1) γ)) ∧
        zs 0 = opairM (zs 1) (opairM (col (zs 1) (zs 2)) (opairM (zs 2) (zs 3)))) := by
      have c1 : Definable N (k := 4) (fun zs => zs 1 ∈ₘ F.R) :=
        Definable.reindex (g := (![1] : Fin 1 → Fin 4)) (Def1.mem_const F.R)
      have c2 := Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) hIsLeastα
      have c3 := Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) hIsLeastβ
      have c4 : Definable N (k := 4) (fun zs =>
          zs 0 = opairM (zs 1) (opairM (col (zs 1) (zs 2)) (opairM (zs 2) (zs 3)))) := by
        have h7 : Definable N (k := 7) (fun ys =>
            col (ys 1) (ys 2) = ys 4 ∧ opairM (ys 2) (ys 3) = ys 5 ∧
            opairM (ys 4) (ys 5) = ys 6 ∧ opairM (ys 1) (ys 6) = ys 0) :=
          (Definable.reindex (g := (![1, 2, 4] : Fin 3 → Fin 7)) hcol_def).and
            ((Definable.reindex (g := (![2, 3, 5] : Fin 3 → Fin 7)) defFn2_opairM).and
              ((Definable.reindex (g := (![4, 5, 6] : Fin 3 → Fin 7)) defFn2_opairM).and
                (Definable.reindex (g := (![1, 6, 0] : Fin 3 → Fin 7)) defFn2_opairM)))
        exact (Definable.ex (Definable.ex (Definable.ex h7))).iff_of_equiv fun xs => by
          constructor
          · rintro ⟨k, p1, p2, hk, hp1, hp2, hp0⟩
            change col (xs 1) (xs 2) = k at hk; change opairM (xs 2) (xs 3) = p1 at hp1
            change opairM k p1 = p2 at hp2; change opairM (xs 1) p2 = xs 0 at hp0
            rw [← hk, ← hp1] at hp2; rw [← hp2] at hp0; exact hp0.symm
          · intro h; exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩
      exact c1.and (c2.and (c3.and c4))
    exact (Definable.ex (Definable.ex (Definable.ex h4))).iff_of_equiv fun _ => Iff.rfl
  let Φ : N := sepM (F.R ×ₘ (ω ×ₘ (ω₁ ×ₘ ω₁))) hΦ_def
  have hΦ_fn : IsFuncM Φ F.R (ω ×ₘ (ω₁ ×ₘ ω₁)) := by
    refine ⟨fun p hp => (mem_sepM hΦ_def).mp hp |>.1, fun x hx => ?_⟩
    rcases hpair_exists x hx with ⟨α₀, hα₀, hβ₀⟩
    obtain ⟨α, _, hα_good, hα_min⟩ := ord_least (Def1.of_def2_left x hHasPair)
      ⟨α₀, isOrdinalM_mem hω₁_card.1 hα₀, hα₀, hβ₀⟩
    rcases hα_good.2 with ⟨β₀, hβ₀, hαβ₀, hcol₀⟩
    have hBdef : Def1 N (fun β => β ∈ₘ ω₁ ∧ α ≠ β ∧ col x α = col x β) :=
      (Def1.mem_const ω₁).and ((Def1.eq_const α).not.iff_of_equiv (fun _ => ne_comm) |>.and
        (Def1.of_def2_right (col x α) (DefFn2.fix_left hcol_def x) |>.iff_of_equiv
          fun _ => eq_comm))
    obtain ⟨β, _, hβ_good, hβ_min⟩ := ord_least hBdef
      ⟨β₀, isOrdinalM_mem hω₁_card.1 hβ₀, hβ₀, hαβ₀, hcol₀⟩
    have hsum_mem : (F.add ⬝ₘ opairM x (ι ⬝ₘ α)) ∈ₘ F.R :=
      appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨hx, appM_mem hι_inj.1 hα_good.1⟩)
    have hk_ω : col x α ∈ₘ ω := appM_mem hc_fn (vec1M_mem_funs hsum_mem)
    have hmem_cod : opairM (col x α) (opairM α β) ∈ₘ ω ×ₘ (ω₁ ×ₘ ω₁) :=
      opairM_mem_prodM.mpr ⟨hk_ω, opairM_mem_prodM.mpr ⟨hα_good.1, hβ_good.1⟩⟩
    refine ⟨opairM (col x α) (opairM α β), hmem_cod,
      (mem_sepM hΦ_def).mpr ⟨opairM_mem_prodM.mpr ⟨hx, hmem_cod⟩, x, α, β, hx, ⟨hα_good, hα_min⟩,
        ⟨hβ_good, hβ_min⟩, rfl⟩, fun w hw => ?_⟩
    rcases ((mem_sepM hΦ_def).mp hw).2 with ⟨x', α', β', _, ⟨hα'g, hα'm⟩, ⟨hβ'g, hβ'm⟩, hop⟩
    rcases opairM_inj hop with ⟨hx', hw'⟩
    subst hx'
    have hαeq : α' = α := by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_card.1 hα'g.1) (isOrdinalM_mem hω₁_card.1
        hα_good.1) with h | h | h
      · exact (hα_min α' h hα'g).elim
      · exact h
      · exact (hα'm α h hα_good).elim
    subst hαeq
    have hβeq : β' = β := by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_card.1 hβ'g.1) (isOrdinalM_mem hω₁_card.1
        hβ_good.1) with h | h | h
      · exact (hβ_min β' h hβ'g).elim
      · exact h
      · exact (hβ'm β h hβ_good).elim
    subst hβeq
    exact hw'
  have hΦ_inj : IsInjM Φ F.R (ω ×ₘ (ω₁ ×ₘ ω₁)) := by
    refine ⟨hΦ_fn, fun x hx y hy hΦeq => ?_⟩
    have h1 : opairM x (Φ ⬝ₘ x) ∈ₘ Φ := opairM_appM_mem hΦ_fn hx
    have h2 : opairM y (Φ ⬝ₘ x) ∈ₘ Φ := hΦeq ▸ opairM_appM_mem hΦ_fn hy
    rcases ((mem_sepM hΦ_def).mp h1).2 with ⟨x', α, β, _, ⟨hαg, _⟩, ⟨hβg, _⟩, hop1⟩
    rcases ((mem_sepM hΦ_def).mp h2).2 with ⟨y', α', β', _, ⟨hα'g, _⟩, ⟨hβ'g, _⟩, hop2⟩
    rcases opairM_inj hop1 with ⟨hx', hz1⟩
    rcases opairM_inj hop2 with ⟨hy', hz2⟩
    subst hx'; subst hy'
    have hzeq := opairM_inj (hz1.symm.trans hz2)
    have hαβeq := opairM_inj hzeq.2
    rcases hαβeq with ⟨rfl, rfl⟩
    let X : ElemM F := ⟨x, hx⟩
    let Y : ElemM F := ⟨y, hy⟩
    let d₁ : ElemM F := ⟨ι ⬝ₘ α, appM_mem hι_inj.1 hαg.1⟩
    let d₂ : ElemM F := ⟨ι ⬝ₘ β, appM_mem hι_inj.1 hβg.1⟩
    have hd_ne : d₁ ≠ d₂ := fun heq => hβg.2.1
      (hι_inj.2 α hαg.1 β hβg.1 (congrArg ElemM.val heq))
    have hne1 : vec1M (X + d₁).val ≠ vec1M (X + d₂).val := fun h =>
      hd_ne (add_left_cancel (ElemM.ext (vec1M_inj h)))
    have hne2 : vec1M (Y + d₁).val ≠ vec1M (Y + d₂).val := fun h =>
      hd_ne (add_left_cancel (ElemM.ext (vec1M_inj h)))
    have hsq : SqDistEqM F (natToM N 1) (vec1M (X + d₁).val) (vec1M (X + d₂).val)
        (vec1M (Y + d₁).val) (vec1M (Y + d₂).val) :=
      sqDistEq_dim1_of_sq_eq F (by ring)
    have hres := hc_dist
      (vec1M (X + d₁).val) (vec1M_mem_funs (X + d₁).mem)
      (vec1M (X + d₂).val) (vec1M_mem_funs (X + d₂).mem)
      (vec1M (Y + d₁).val) (vec1M_mem_funs (Y + d₁).mem)
      (vec1M (Y + d₂).val) (vec1M_mem_funs (Y + d₂).mem)
      (show (c ⬝ₘ vec1M (X + d₁).val) = (c ⬝ₘ vec1M (X + d₂).val) from hβg.2.2)
      (show (c ⬝ₘ vec1M (X + d₁).val) = (c ⬝ₘ vec1M (Y + d₁).val) from hzeq.1)
      (show (c ⬝ₘ vec1M (X + d₁).val) = (c ⬝ₘ vec1M (Y + d₂).val) from hzeq.1.trans hβ'g.2.2)
      hne1 hne2 hsq
    rcases hres with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hXY : X + d₁ = Y + d₁ := ElemM.ext (vec1M_inj h1)
      exact congrArg ElemM.val (add_right_cancel hXY)
    · have hE1 : X + d₁ = Y + d₂ := ElemM.ext (vec1M_inj h1)
      have hE2 : X + d₂ = Y + d₁ := ElemM.ext (vec1M_inj h2)
      have h2d : d₁ + d₁ = d₂ + d₂ := by linear_combination hE1 - hE2
      have h2ne : (2 : ElemM F) ≠ 0 := by
        have h01 : (0 : ElemM F) < 1 := zero_lt_one
        exact ne_of_gt (by linarith)
      have hd_eq : d₁ = d₂ := by
        have hmul : (2 : ElemM F) * d₁ = 2 * d₂ := by ring_nf at h2d ⊢; linear_combination h2d
        exact mul_left_cancel₀ h2ne hmul
      exact (hd_ne hd_eq).elim
  -- Cardinality bound: `|𝒫(ω)| = |F.R| ≤ |ω × (ω₁ × ω₁)| ≤ ω₁`.
  have hprod_le : CardLeM (ω ×ₘ (ω₁ ×ₘ ω₁)) ω₁ :=
    cardLeM_prod hω₁_inf (cardLeM_of_subM hω₁_inf.2)
      (cardLeM_prod hω₁_inf (cardLeM_refl ω₁) (cardLeM_refl ω₁))
  have hP_le_ω₁ : CardLeM (powersetM ω) ω₁ :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm hR_eq_P))
      (cardLeM_trans ⟨Φ, hΦ_inj⟩ hprod_le)
  exact cardLeM_antisymm hP_le_ω₁ hω₁_le_P

/-- Inside any model `N ⊨ ZFC`, `N ⊨ erdos1127Sentence → N ⊨ chSentence`. -/
theorem models_E1127_imp_CH : (N ⊨ erdos1127Sentence) → (N ⊨ chSentence) := by
  intro hE
  have h1ne0 : natToM N 1 ≠ emptyM N := fun h0 => by
    have hmem : emptyM N ∈ₘ natToM N 1 := mem_succOrdM.mpr (Or.inl rfl)
    rw [h0] at hmem; exact notMem_emptyM (emptyM N) hmem
  have h1 := (models_E1127_iff (N := N)).mp hE (realFieldM N) (natToM N 1)
    (mem_omegaM_succ mem_omegaM_zero) h1ne0
  exact e1127Dim1_imp_CH (realFieldM N) h1

/-- Inside any model `N ⊨ ZFC`, `¬ (N ⊨ chSentence) → (N ⊨ ∼ erdos1127Sentence)`. -/
theorem not_CH_imp_not_E1127 : ¬ (N ⊨ chSentence) → (N ⊨ ∼ erdos1127Sentence) := by
  intro hnCH
  rw [Sentence.realize_not]
  exact fun hE => hnCH (models_E1127_imp_CH hE)

/-- **Direction 2 (Negative Relative Consistency)**:
`Con(ZFC) → Con(ZFC + ¬ erdos1127Sentence)`, via Cohen forcing `Add(ω, ω₂)` and internal Davies. -/
theorem erdos1127_consistent_neg : Consistent ZFC →
  Consistent (insert (∼ erdos1127Sentence) ZFC) := by
  intro hcon
  obtain ⟨M, _, _, _, hM⟩ := exists_countable_model_of_consistent Set.Subset.rfl hcon
  let ℙ := cohenPoset M
  obtain ⟨G, _, hG⟩ := exists_generic_filter ℙ ℙ.one_mem
  have : Nonempty (ForcingExt ℙ hG) := ⟨embedG ℙ hG (emptyM M)⟩
  have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
  have hnotCH : ¬ (ForcingExt ℙ hG ⊨ chSentence) := by
    have h := cohen_models_not_CH hG
    rwa [Sentence.realize_not] at h
  have : ForcingExt ℙ hG ⊨ insert (∼ erdos1127Sentence) ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact not_CH_imp_not_E1127 hnotCH
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert (∼ erdos1127Sentence) ZFC) (ForcingExt ℙ hG)

/-- **Direction 2 (Unconditional Unprovability)**: `ZFC ⊭ erdos1127Sentence`. -/
theorem erdos1127_not_provable : ¬ (ZFC ⊨ᵇ erdos1127Sentence) := by
  rw [models_iff_not_consistent]
  exact not_not.mpr (erdos1127_consistent_neg ZFC_consistent)

end InternalDavies

end Internal
end Erdos1127
