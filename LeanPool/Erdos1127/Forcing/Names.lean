/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Model.Bridge

/-!
# Internal Forcing Posets, Rasiowa–Sikorski Generic Filters, and `ℙ`-Names

For an arbitrary first-order model `M ⊨ ZFC`, this module defines:

1. **Internal forcing preorders** `ForcingPoset M` (`P`, `le`, `one`), compatibility, dense sets,
   and external `M`-generic filters `IsGenericFilter ℙ G`.
2. **Rasiowa–Sikorski Lemma** (`exists_generic_filter`): for any countable `M ⊨ ZFC`, any
   `ℙ : ForcingPoset M`, and any `p₀ ∈ₘ ℙ.P`, there exists an `M`-generic filter `G` with `p₀ ∈ G`.
3. **Internal `ℙ`-names** (`pNameStage ℙ α`, `IsPName ℙ τ`, `nameRank ℙ τ`) constructed via
   `transfinite_rec` with zero well-foundedness assumptions on `M`.
4. **Canonical check names** `checkM ℙ x`, generic filter name `Gdot ℙ`, and basic name
   constructors (`upairName`, `opairName`, `unionName`, `powerName`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Forcing

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 0. Small Helpers for Internal Products and Application -/

lemma defFn2_prodM : DefFn2 M (prodM (M := M)) := by
  have h5 : Definable M (fun ys : Fin 5 → M =>
      ∃ b : M, ys 4 ∈ₘ ys 0 ∧ b ∈ₘ ys 1 ∧ opairM (ys 4) b = ys 3) := by
    have h6 : Definable M (fun zs : Fin 6 → M =>
        zs 4 ∈ₘ zs 0 ∧ zs 5 ∈ₘ zs 1 ∧ opairM (zs 4) (zs 5) = zs 3) :=
      (Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![4, 0] : Fin 2 → Fin 6)) Def2.mem)).and
      ((Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![5, 1] : Fin 2 → Fin 6)) Def2.mem)).and
      (Definable.iff_of_equiv (fun zs => by simp)
        (Definable.reindex (g := (![4, 5, 3] : Fin 3 → Fin 6)) defFn2_opairM)))
    exact (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
  have h4_rhs : Definable M (fun xs : Fin 4 → M =>
      ∃ a b : M, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = xs 3) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 2 ↔ ∃ a b : M, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = xs 3) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
  exact (Definable.all h4).iff_of_equiv fun xs => by
    constructor
    · intro h
      apply extM; intro p
      rw [mem_prodM]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact (h _).mpr ⟨a, b, ha, hb, rfl⟩
      · intro hp
        rcases (h p).mp hp with ⟨a, b, ha, hb, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    · intro h p
      change p ∈ₘ xs 2 ↔ ∃ a b : M, a ∈ₘ xs 0 ∧ b ∈ₘ xs 1 ∧ opairM a b = p
      rw [← h, mem_prodM]
      exact ⟨fun ⟨a, ha, b, hb, heq⟩ => ⟨a, b, ha, hb, heq.symm⟩,
             fun ⟨a, b, ha, hb, heq⟩ => ⟨a, ha, b, hb, heq.symm⟩⟩

lemma appM_eq_of_unique {f a b : M}
    (hab : opairM a b ∈ₘ f) (huniq : ∀ b' : M, opairM a b' ∈ₘ f → b' = b) :
    (f ⬝ₘ a) = b := by
  classical
  have hex : ∃ y : M, opairM a y ∈ₘ f ∧ ∀ y' : M, opairM a y' ∈ₘ f → y' = y :=
    ⟨b, hab, huniq⟩
  dsimp only [appM]
  simp only [hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex).1

/-! ### 1. Internal Forcing Preorders and Generic Filters -/

/-- An internal forcing preorder `(P, ≤, 1)` inside a model `M ⊨ ZFC`.
`opairM q p ∈ₘ le` means `q ≤ p` (`q` extends / is stronger than `p`). -/
structure ForcingPoset (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] where
  /-- The set of forcing conditions in the ground model. -/
  P : M
  /-- The graph of the extension preorder, with stronger conditions on the left. -/
  le : M
  /-- The weakest forcing condition. -/
  one : M
  one_mem : one ∈ₘ P
  le_sub : le ⊆ₘ (P ×ₘ P)
  refl : ∀ p : M, p ∈ₘ P → opairM p p ∈ₘ le
  trans : ∀ p q r : M, opairM p q ∈ₘ le → opairM q r ∈ₘ le → opairM p r ∈ₘ le
  le_one : ∀ p : M, p ∈ₘ P → opairM p one ∈ₘ le

variable (ℙ : ForcingPoset M)

/-- `ple ℙ q p` means `q ≤ p` (`q` is an extension of `p`) in `ℙ`. -/
def ple (q p : M) : Prop := opairM q p ∈ₘ ℙ.le

lemma ple_refl {p : M} (hp : p ∈ₘ ℙ.P) : ple ℙ p p := ℙ.refl p hp

lemma ple_trans {p q r : M} (h1 : ple ℙ p q) (h2 : ple ℙ q r) : ple ℙ p r := ℙ.trans p q r h1 h2

lemma ple_one {p : M} (hp : p ∈ₘ ℙ.P) : ple ℙ p ℙ.one := ℙ.le_one p hp

lemma ple_mem_left {q p : M} (h : ple ℙ q p) : q ∈ₘ ℙ.P :=
  (opairM_mem_prodM.mp (ℙ.le_sub _ h)).1

lemma ple_mem_right {q p : M} (h : ple ℙ q p) : p ∈ₘ ℙ.P :=
  (opairM_mem_prodM.mp (ℙ.le_sub _ h)).2

lemma def2_ple : Def2 M (ple ℙ) := by
  have h3 : Def3 M (fun q p l => opairM q p ∈ₘ l) :=
    Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)
  exact Def2.of_def3_third ℙ.le h3

/-- Compatibility of two conditions `p, q` in `ℙ`. -/
def compat (p q : M) : Prop :=
  ∃ r : M, r ∈ₘ ℙ.P ∧ ple ℙ r p ∧ ple ℙ r q

lemma compat_symm {p q : M} (h : compat ℙ p q) : compat ℙ q p :=
  let ⟨r, hr, h1, h2⟩ := h; ⟨r, hr, h2, h1⟩

lemma def2_compat : Def2 M (compat ℙ) :=
  Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const ℙ.P)).and
    ((Def3.of_def2_02 (def2_ple ℙ).swap).and (Def3.of_def2_12 (def2_ple ℙ).swap)))

/-- Internal density of a set `D : M` in `ℙ`. -/
def IsDenseM (D : M) : Prop :=
  D ⊆ₘ ℙ.P ∧ ∀ p : M, p ∈ₘ ℙ.P → ∃ q : M, q ∈ₘ D ∧ ple ℙ q p

/-- Internal density of `D` below a condition `p`. -/
def IsDenseBelowM (D p : M) : Prop :=
  D ⊆ₘ ℙ.P ∧ ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p → ∃ r : M, r ∈ₘ D ∧ ple ℙ r q

lemma def1_isDenseM : Def1 M (IsDenseM ℙ) := by
  have h3 : Def3 M (fun D p q => q ∈ₘ D ∧ ple ℙ q p) :=
    (Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 (def2_ple ℙ).swap)
  have h2 : Def2 M (fun D p => p ∈ₘ ℙ.P → ∃ q : M, q ∈ₘ D ∧ ple ℙ q p) :=
    (Def2.of_def1_right (Def1.mem_const ℙ.P)).imp (Def2.ex_of_def3 h3)
  exact (Def1.of_def2_right ℙ.P def2_subM).and (Def1.all_of_def2 h2)

/-- An external filter `G : Set M` that is `M`-generic over `ℙ`. -/
structure IsGenericFilter (G : Set M) : Prop where
  sub_P : ∀ p : M, p ∈ G → p ∈ₘ ℙ.P
  nonempty : G.Nonempty
  upward : ∀ {p q : M}, p ∈ G → q ∈ₘ ℙ.P → ple ℙ p q → q ∈ G
  compat : ∀ {p q : M}, p ∈ G → q ∈ G → ∃ r : M, r ∈ G ∧ ple ℙ r p ∧ ple ℙ r q
  generic : ∀ D : M, IsDenseM ℙ D → ∃ p : M, p ∈ G ∧ p ∈ₘ D

lemma IsGenericFilter.one_mem {G : Set M} (hG : IsGenericFilter ℙ G) : ℙ.one ∈ G := by
  obtain ⟨p, hp⟩ := hG.nonempty
  exact hG.upward hp ℙ.one_mem (ple_one ℙ (hG.sub_P p hp))

lemma IsGenericFilter.meets_denseBelow {G : Set M} (hG : IsGenericFilter ℙ G)
    {D p : M} (hp : p ∈ G) (hD : IsDenseBelowM ℙ D p) :
    ∃ r : M, r ∈ G ∧ r ∈ₘ D ∧ ple ℙ r p := by
  have hE_def : Def1 M (fun q => (q ∈ₘ D ∧ ple ℙ q p) ∨ ¬ Forcing.compat ℙ q p) :=
    ((Def1.mem_const D).and (Def1.of_def2_right p (def2_ple ℙ))).or
      ((Def1.of_def2_right p (def2_compat ℙ)).not)
  set E := sepM ℙ.P hE_def
  have hE_dense : IsDenseM ℙ E := by
    refine ⟨sepM_sub hE_def, fun q hq => ?_⟩
    by_cases hc : Forcing.compat ℙ q p
    · obtain ⟨u, hu, huq, hup⟩ := hc
      obtain ⟨r, hrD, hru⟩ := hD.2 u hu hup
      have hrp : ple ℙ r p := ple_trans ℙ hru hup
      refine ⟨r, (mem_sepM hE_def).mpr ⟨hD.1 r hrD, Or.inl ⟨hrD, hrp⟩⟩, ple_trans ℙ hru huq⟩
    · exact ⟨q, (mem_sepM hE_def).mpr ⟨hq, Or.inr hc⟩, ple_refl ℙ hq⟩
  obtain ⟨r, hrG, hrE⟩ := hG.generic E hE_dense
  rcases ((mem_sepM hE_def).mp hrE).2 with ⟨hrD, hrp⟩ | hnc
  · exact ⟨r, hrG, hrD, hrp⟩
  · obtain ⟨u, huG, hur, hup⟩ := hG.compat hrG hp
    exact (hnc ⟨u, hG.sub_P u huG, hur, hup⟩).elim

/-- **Rasiowa–Sikorski Lemma**: for any countable `M ⊨ ZFC`, any internal forcing poset
`ℙ : ForcingPoset M`, and any condition `p₀ ∈ₘ ℙ.P`, there exists an `M`-generic filter `G`
containing `p₀`. -/
theorem exists_generic_filter [Countable M] {p₀ : M} (hp₀ : p₀ ∈ₘ ℙ.P) :
    ∃ G : Set M, p₀ ∈ G ∧ IsGenericFilter ℙ G := by
  classical
  have : Nonempty M := ⟨p₀⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat M
  -- Build a descending chain `seq : ℕ → {p : M // p ∈ₘ ℙ.P}` starting at `p₀`.
  let step : ℕ → {p : M // p ∈ₘ ℙ.P} → {p : M // p ∈ₘ ℙ.P} := fun n cur =>
    if h : IsDenseM ℙ (enum n) then
      let q := Classical.choose (h.2 cur.val cur.property)
      ⟨q, h.1 q (Classical.choose_spec (h.2 cur.val cur.property)).1⟩
    else cur
  let seq : ℕ → {p : M // p ∈ₘ ℙ.P} := Nat.rec ⟨p₀, hp₀⟩ step
  have hstep_le : ∀ n : ℕ, ple ℙ (seq (n + 1)).val (seq n).val := by
    intro n
    change ple ℙ (step n (seq n)).val (seq n).val
    dsimp only [step]
    split_ifs with h
    · exact (Classical.choose_spec (h.2 (seq n).val (seq n).property)).2
    · exact ple_refl ℙ (seq n).property
  have hmono : ∀ {m n : ℕ}, m ≤ n → ple ℙ (seq n).val (seq m).val := by
    intro m n hmn
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm; exact ple_refl ℙ (seq 0).property
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with hle | rfl
      · exact ple_trans ℙ (hstep_le n) (ih hle)
      · exact ple_refl ℙ (seq (n + 1)).property
  let G : Set M := {q : M | q ∈ₘ ℙ.P ∧ ∃ n : ℕ, ple ℙ (seq n).val q}
  refine ⟨G, ⟨hp₀, 0, ple_refl ℙ hp₀⟩, ?_⟩
  refine ⟨fun p hp => hp.1, ⟨p₀, hp₀, 0, ple_refl ℙ hp₀⟩, ?_, ?_, ?_⟩
  · intro p q ⟨_, n, hnp⟩ hq hqp
    exact ⟨hq, n, ple_trans ℙ hnp hqp⟩
  · intro p q ⟨_, m, hmp⟩ ⟨_, n, hnq⟩
    refine ⟨(seq (max m n)).val,
      ⟨(seq (max m n)).property, max m n, ple_refl ℙ (seq (max m n)).property⟩,
      ple_trans ℙ (hmono (Nat.le_max_left m n)) hmp,
      ple_trans ℙ (hmono (Nat.le_max_right m n)) hnq⟩
  · intro D hD
    obtain ⟨n, rfl⟩ := henum D
    have hmemD : (seq (n + 1)).val ∈ₘ enum n := by
      change (step n (seq n)).val ∈ₘ enum n
      dsimp only [step]
      simp only [hD, ↓reduceDIte]
      exact (Classical.choose_spec (hD.2 (seq n).val (seq n).property)).1
    exact ⟨(seq (n + 1)).val,
      ⟨(seq (n + 1)).property, n + 1, ple_refl ℙ (seq (n + 1)).property⟩, hmemD⟩

/-! ### 2. Internal Hierarchy of `ℙ`-Names (`pNameStage`, `IsPName`, `nameRank`) -/

/-- Recursion step for the `ℙ`-name hierarchy: `pNameStep ℙ f = powersetM (⋃(ran f) ×ₘ ℙ.P)`. -/
noncomputable def pNameStep (f : M) : M :=
  powersetM (sUnionM (ranM f) ×ₘ ℙ.P)

lemma defFn1_pNameStep : DefFn1 M (pNameStep ℙ) := by
  have h1 : DefFn1 M (fun f => sUnionM (ranM f) ×ₘ ℙ.P) :=
    DefFn1.comp (DefFn1.comp defFn1_ranM defFn1_sUnionM) (DefFn2.fix_right defFn2_prodM ℙ.P)
  exact DefFn1.comp (f := fun f => sUnionM (ranM f) ×ₘ ℙ.P) h1 defFn1_powersetM

/-- Transfinite stage `pNameStage ℙ α` (`V_α^ℙ`) of `ℙ`-names of rank `≤ α`. -/
noncomputable def pNameStage (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then
    Classical.choose (transfinite_rec (defFn1_pNameStep ℙ) (succOrdM α) (isOrdinalM_succ h)) ⬝ₘ α
  else emptyM M

lemma pNameStage_eq {α F : M} (hα : IsOrdinalM α)
    (hF : IsApproxM (pNameStep ℙ) (succOrdM α) F) :
    pNameStage ℙ α = (F ⬝ₘ α) := by
  dsimp only [pNameStage]
  simp only [hα, ↓reduceDIte]
  have hF' := Classical.choose_spec (transfinite_rec (defFn1_pNameStep ℙ) (succOrdM α)
    (isOrdinalM_succ hα))
  rw [isApproxM_unique hF' hF]

lemma mem_pNameStage {α τ : M} (hα : IsOrdinalM α) :
    τ ∈ₘ pNameStage ℙ α ↔
      ∀ x : M, x ∈ₘ τ → ∃ σ p : M, x = opairM σ p ∧ (∃ β : M, β ∈ₘ α ∧ σ ∈ₘ pNameStage ℙ β) ∧
        p ∈ₘ ℙ.P := by
  obtain ⟨F, hF⟩ := transfinite_rec (defFn1_pNameStep ℙ) (succOrdM α) (isOrdinalM_succ hα)
  have hstage : ∀ β : M, β ∈ₘ succOrdM α → pNameStage ℙ β = (F ⬝ₘ β) := by
    intro β hβ
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem (isOrdinalM_succ hα) hβ
    obtain ⟨Fβ, hFβ⟩ := transfinite_rec (defFn1_pNameStep ℙ) (succOrdM β) (isOrdinalM_succ hβ_ord)
    rw [pNameStage_eq ℙ hβ_ord hFβ]
    exact isApproxM_agree hFβ hF β (mem_succOrdM.mpr (Or.inl rfl)) hβ
  rw [hstage α (mem_succOrdM.mpr (Or.inl rfl)), hF.2.2 α (mem_succOrdM.mpr (Or.inl rfl)),
      pNameStep, mem_powersetM]
  have hrest_fn := isFuncM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz))
  constructor
  · intro hsub x hx
    rcases mem_prodM.mp (hsub x hx) with ⟨σ, hσU, p, hp, rfl⟩
    rcases mem_sUnionM.mp hσU with ⟨S, hSran, hσS⟩
    rcases mem_ranM.mp hSran with ⟨β, hβS⟩
    have hβα : β ∈ₘ α := (opairM_mem_prodM.mp (hrest_fn.1 _ hβS)).1
    have hFS : (F ⬝ₘ β) = S := by
      have h1 := appM_eq_of_mem hrest_fn hβS
      rwa [appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα] at h1
    refine ⟨σ, p, rfl, ⟨β, hβα, ?_⟩, hp⟩
    rw [hstage β (mem_succOrdM.mpr (Or.inr hβα)), hFS]
    exact hσS
  · intro hall x hx
    rcases hall x hx with ⟨σ, p, rfl, ⟨β, hβα, hσβ⟩, hp⟩
    refine opairM_mem_prodM.mpr ⟨mem_sUnionM.mpr ⟨F ⬝ₘ β, ?_, ?_⟩, hp⟩
    · refine mem_ranM.mpr ⟨β, ?_⟩
      rw [← appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα]
      exact opairM_appM_mem hrest_fn hβα
    · rwa [← hstage β (mem_succOrdM.mpr (Or.inr hβα))]

lemma pNameStage_mono {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) (hαβ : α ⊆ₘ β) :
    pNameStage ℙ α ⊆ₘ pNameStage ℙ β := by
  intro τ hτ
  rw [mem_pNameStage ℙ hβ]
  intro x hx
  rcases (mem_pNameStage ℙ hα).mp hτ x hx with ⟨σ, p, rfl, ⟨γ, hγα, hσγ⟩, hp⟩
  exact ⟨σ, p, rfl, ⟨γ, hαβ γ hγα, hσγ⟩, hp⟩

lemma defFn1_pNameStage : DefFn1 M (pNameStage ℙ) := by
  have hpos : Def2 M (fun α y => ∃ F, IsApproxM (pNameStep ℙ) (succOrdM α) F ∧ (F ⬝ₘ α) = y) := by
    have h1 : Def3 M (fun α _ F => IsApproxM (pNameStep ℙ) (succOrdM α) F) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          succOrdM (xs 0) = xs 3 ∧ IsApproxM (pNameStep ℙ) (xs 3) (xs 2)) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (isApproxM_def2 (defFn1_pNameStep
            ℙ))))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 0), rfl, h⟩⟩
    have h2 : Def3 M (fun α y F => (F ⬝ₘ α) = y) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) defFn2_appM)
    exact Def2.ex_of_def3 (h1.and h2)
  refine (((Def2.of_def1_left def1_isOrdinalM).and hpos).or
    ((Def2.of_def1_left def1_isOrdinalM.not).and
      (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α y => ?_
  classical
  dsimp only [pNameStage]
  by_cases hα : IsOrdinalM α
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨_, F, hF, hFy⟩ | ⟨hnot, _⟩)
      · have hF' := Classical.choose_spec (transfinite_rec (defFn1_pNameStep ℙ) (succOrdM α)
        (isOrdinalM_succ hα))
        rw [isApproxM_unique hF' hF, hFy]
      · exact (hnot trivial).elim
    · rintro rfl
      exact Or.inl ⟨trivial, _, Classical.choose_spec
        (transfinite_rec (defFn1_pNameStep ℙ) (succOrdM α) (isOrdinalM_succ hα)), rfl⟩
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨hα', _⟩ | ⟨_, hy0⟩)
      · exact hα'.elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-- `IsPName ℙ τ`: `τ` is an internal `ℙ`-name (lies in some `pNameStage ℙ α`). -/
def IsPName (τ : M) : Prop :=
  ∃ α : M, IsOrdinalM α ∧ τ ∈ₘ pNameStage ℙ α

lemma def1_isPName : Def1 M (IsPName ℙ) :=
  Def1.ex_of_def2 ((Def2.of_def1_right def1_isOrdinalM).and
    ((Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_pNameStage ℙ)).and (Def3.of_def2_02
      Def2.mem))).iff_of_equiv
      fun _τ α => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩))

/-- Recursive characterization of `ℙ`-names. -/
theorem isPName_iff {τ : M} :
    IsPName ℙ τ ↔
      ∀ x : M, x ∈ₘ τ → ∃ σ p : M, x = opairM σ p ∧ IsPName ℙ σ ∧ p ∈ₘ ℙ.P := by
  constructor
  · rintro ⟨α, hα, hτα⟩ x hx
    rcases (mem_pNameStage ℙ hα).mp hτα x hx with ⟨σ, p, rfl, ⟨β, hβα, hσβ⟩, hp⟩
    exact ⟨σ, p, rfl, ⟨β, isOrdinalM_mem hα hβα, hσβ⟩, hp⟩
  · intro hall
    have hfstS : Def2 M (fun x S => fstM x ∈ₘ S) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_fstM).and (Def3.of_def2_12
        Def2.mem.swap))).iff_of_equiv
        fun x _S => ⟨fun ⟨_a, ha, ham⟩ => ha ▸ ham, fun h => ⟨fstM x, rfl, h⟩⟩
    have hR : Def2 M (fun x α => fstM x ∈ₘ pNameStage ℙ α) :=
      (Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_pNameStage ℙ)).and (Def3.of_def2_02
        hfstS))).iff_of_equiv
        fun _x α => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩
    let rk : M → M := ordMinM _ hR
    have hrk_def : DefFn1 M rk := defFn1_ordMinM hR
    set R := imageM τ hrk_def
    have hR_ord : IsOrdinalM (sUnionM R) := by
      refine isOrdinalM_sUnion fun α hα => ?_
      rcases (mem_imageM hrk_def).mp hα with ⟨x, hx, rfl⟩
      rcases hall x hx with ⟨σ, p, rfl, ⟨β, hβ, hσβ⟩, _⟩
      exact (ordMinM_spec hR ⟨β, hβ, by rw [fstM_opairM]; exact hσβ⟩).1
    refine ⟨succOrdM (sUnionM R), isOrdinalM_succ hR_ord, (mem_pNameStage ℙ (isOrdinalM_succ
      hR_ord)).mpr ?_⟩
    intro x hx
    rcases hall x hx with ⟨σ, p, rfl, ⟨β, hβ, hσβ⟩, hp⟩
    have hsp := ordMinM_spec hR ⟨β, hβ, by rw [fstM_opairM σ p]; exact hσβ⟩
    have hrk_in_R : rk (opairM σ p) ∈ₘ R := (mem_imageM hrk_def).mpr ⟨opairM σ p, hx, rfl⟩
    have hrk_le : rk (opairM σ p) ⊆ₘ sUnionM R := fun z hz => mem_sUnionM.mpr ⟨_, hrk_in_R, hz⟩
    have hrk_lt : rk (opairM σ p) ∈ₘ succOrdM (sUnionM R) := by
      rcases (ord_sub_iff hsp.1 hR_ord).mp hrk_le with hlt | heq
      · exact mem_succOrdM.mpr (Or.inr hlt)
      · exact mem_succOrdM.mpr (Or.inl heq)
    refine ⟨σ, p, rfl, ⟨rk (opairM σ p), hrk_lt, ?_⟩, hp⟩
    have h2 := hsp.2.1
    rw [fstM_opairM] at h2
    exact h2

lemma isPName_empty : IsPName ℙ (emptyM M) :=
  (isPName_iff ℙ).mpr fun _ h => (notMem_emptyM _ h).elim

lemma isPName_of_mem {τ σ p : M} (hτ : IsPName ℙ τ) (hmem : opairM σ p ∈ₘ τ) :
    IsPName ℙ σ ∧ p ∈ₘ ℙ.P := by
  rcases (isPName_iff ℙ).mp hτ _ hmem with ⟨σ', p', heq, hσ', hp'⟩
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  exact ⟨hσ', hp'⟩

/-- Canonical `ℙ`-name rank `nameRank ℙ τ`: the least ordinal `α` with `τ ∈ₘ pNameStage ℙ α`. -/
noncomputable def nameRank (τ : M) : M :=
  ordMinM (fun τ α => τ ∈ₘ pNameStage ℙ α)
    ((Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_pNameStage ℙ)).and (Def3.of_def2_02
      Def2.mem))).iff_of_equiv
      fun _τ α => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩) τ

lemma nameRank_spec {τ : M} (hτ : IsPName ℙ τ) :
    IsOrdinalM (nameRank ℙ τ) ∧ τ ∈ₘ pNameStage ℙ (nameRank ℙ τ) ∧
      ∀ β : M, β ∈ₘ nameRank ℙ τ → ¬ (τ ∈ₘ pNameStage ℙ β) :=
  ordMinM_spec _ hτ

lemma nameRank_lt_of_mem {τ σ p : M} (hτ : IsPName ℙ τ) (hmem : opairM σ p ∈ₘ τ) :
    nameRank ℙ σ ∈ₘ nameRank ℙ τ := by
  have hsp := nameRank_spec ℙ hτ
  rcases (mem_pNameStage ℙ hsp.1).mp hsp.2.1 _ hmem with ⟨σ', p', heq, ⟨β, hβ, hσβ⟩, _⟩
  obtain ⟨rfl, rfl⟩ := opairM_inj heq
  have hσsp := nameRank_spec ℙ (isPName_of_mem ℙ hτ hmem).1
  rcases ord_trichotomy hσsp.1 (isOrdinalM_mem hsp.1 hβ) with hlt | heq | hgt
  · exact ord_mem_trans hsp.1 hlt hβ
  · rwa [heq]
  · exact (hσsp.2.2 β hgt hσβ).elim

/-! ### 3. Canonical Check Names `checkM ℙ x` and Generic Name `Gdot ℙ` -/

lemma defFn1_checkStep_inner (prev : M) :
    DefFn1 M (fun x => imageM x (DefFn1.comp (DefFn2.fix_left defFn2_appM prev)
      (DefFn2.fix_right defFn2_opairM ℙ.one))) := by
  let g : M → M := fun y => opairM (prev ⬝ₘ y) ℙ.one
  have hg : DefFn1 M g :=
    DefFn1.comp (DefFn2.fix_left defFn2_appM prev) (DefFn2.fix_right defFn2_opairM ℙ.one)
  have h4 : Definable M (fun xs : Fin 4 → M =>
      xs 3 ∈ₘ xs 0 ∧ opairM (prev ⬝ₘ xs 3) ℙ.one = xs 2) :=
    (Definable.iff_of_equiv (fun xs => by simp)
      (Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem)).and
    (Definable.iff_of_equiv (fun xs => by simp [g])
      (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hg))
  have h3 : Def3 M (fun x I z => z ∈ₘ I ↔ ∃ y : M, y ∈ₘ x ∧ opairM (prev ⬝ₘ y) ℙ.one = z) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl)
  exact (Def2.all_of_def3 h3).iff_of_equiv fun x I =>
    ⟨fun h => extM fun z => (mem_imageM hg).trans (h z).symm,
     fun h z => by rw [← h]; exact mem_imageM hg⟩

/-- Step function for defining `checkMap ℙ α : vonNeumannM α → M` by transfinite recursion. -/
noncomputable def checkStep (f : M) : M :=
  mkFuncM (vonNeumannM (domM f)) (defFn1_checkStep_inner ℙ (sUnionM (ranM f)))

lemma defFn1_checkStep : DefFn1 M (checkStep ℙ) := by
  have hprev : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
  have hdomV : DefFn1 M (fun f => vonNeumannM (domM f)) := DefFn1.comp defFn1_domM
    defFn1_vonNeumannM
  have hval : Def3 M (fun f x I =>
      ∀ z : M, z ∈ₘ I ↔ ∃ y : M, y ∈ₘ x ∧ opairM (sUnionM (ranM f) ⬝ₘ y) ℙ.one = z) := by
    have h5_op : Definable M (fun ys : Fin 5 → M => opairM (sUnionM (ranM (ys 0)) ⬝ₘ ys 4) ℙ.one =
      ys 3) := by
      have h7 : Definable M (fun ws : Fin 7 → M =>
          sUnionM (ranM (ws 0)) = ws 5 ∧ (ws 5 ⬝ₘ ws 4) = ws 6 ∧ opairM (ws 6) ℙ.one = ws 3) :=
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 7)) hprev)).and
        ((Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![5, 4, 6] : Fin 3 → Fin 7)) defFn2_appM)).and
        (Definable.iff_of_equiv (fun ws => by simp)
          (Definable.reindex (g := (![6, 3] : Fin 2 → Fin 7)) (DefFn2.fix_right defFn2_opairM
            ℙ.one))))
      have h6 : Definable M (fun zs : Fin 6 → M =>
          ∃ v, sUnionM (ranM (zs 0)) = zs 5 ∧ (zs 5 ⬝ₘ zs 4) = v ∧ opairM v ℙ.one = zs 3) :=
        (Definable.ex h7).iff_of_equiv fun zs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨P, v, hP, hv, ho⟩ => by rw [← hP] at hv; rw [← hv] at ho; exact ho,
               fun h => ⟨sUnionM (ranM (ys 0)), sUnionM (ranM (ys 0)) ⬝ₘ ys 4, rfl, rfl, h⟩⟩
    have h5_mem : Definable M (fun ys : Fin 5 → M => ys 4 ∈ₘ ys 1) :=
      Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)
    have h4_rhs : Definable M (fun xs : Fin 4 → M =>
        ∃ y : M, y ∈ₘ xs 1 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ y) ℙ.one = xs 3) :=
      (Definable.ex (h5_mem.and h5_op)).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h4 : Definable M (fun xs : Fin 4 → M =>
        xs 3 ∈ₘ xs 2 ↔ ∃ y : M, y ∈ₘ xs 1 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ y) ℙ.one = xs 3) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) Def2.mem)).iff h4_rhs
    exact (Definable.all h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3_mem : Def3 M (fun f _ p =>
      ∃ x I : M, x ∈ₘ vonNeumannM (domM f) ∧
        (∀ z : M, z ∈ₘ I ↔ ∃ y : M, y ∈ₘ x ∧ opairM (sUnionM (ranM f) ⬝ₘ y) ℙ.one = z) ∧
        opairM x I = p) := by
    have h5_xV : Definable M (fun ys : Fin 5 → M => ys 3 ∈ₘ vonNeumannM (domM (ys 0))) := by
      have h6 : Definable M (fun zs : Fin 6 → M => vonNeumannM (domM (zs 0)) = zs 5 ∧
        zs 3 ∈ₘ zs 5) :=
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![0, 5] : Fin 2 → Fin 6)) hdomV)).and
        (Definable.iff_of_equiv (fun zs => by simp)
          (Definable.reindex (g := (![3, 5] : Fin 2 → Fin 6)) Def2.mem))
      exact (Definable.ex h6).iff_of_equiv fun ys => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨V, hV, hm⟩ => hV ▸ hm, fun h => ⟨vonNeumannM (domM (ys 0)), rfl, h⟩⟩
    have h5 : Definable M (fun ys : Fin 5 → M =>
        ys 3 ∈ₘ vonNeumannM (domM (ys 0)) ∧
        (∀ z : M, z ∈ₘ ys 4 ↔ ∃ y : M, y ∈ₘ ys 3 ∧ opairM (sUnionM (ranM (ys 0)) ⬝ₘ y) ℙ.one = z) ∧
        opairM (ys 3) (ys 4) = ys 2) :=
      h5_xV.and ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 3, 4] : Fin 3 → Fin 5)) hval)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![3, 4, 2] : Fin 3 → Fin 5)) defFn2_opairM)))
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∃ I : M, xs 3 ∈ₘ vonNeumannM (domM (xs 0)) ∧
          (∀ z : M, z ∈ₘ I ↔ ∃ y : M, y ∈ₘ xs 3 ∧ opairM (sUnionM (ranM (xs 0)) ⬝ₘ y) ℙ.one = z) ∧
          opairM (xs 3) I = xs 2) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3_ext : Def3 M (fun f g p =>
      p ∈ₘ g ↔ ∃ x I : M, x ∈ₘ vonNeumannM (domM f) ∧
        (∀ z : M, z ∈ₘ I ↔ ∃ y : M, y ∈ₘ x ∧ opairM (sUnionM (ranM f) ⬝ₘ y) ℙ.one = z) ∧
        opairM x I = p) :=
    (Def3.of_def2_12 Def2.mem.swap).iff h3_mem
  exact (Def2.all_of_def3 h3_ext).iff_of_equiv fun f g => by
    constructor
    · intro h
      apply extM; intro p
      rw [checkStep, mem_mkFuncM]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (h _).mpr ⟨x, _, hx, fun z => mem_imageM _, rfl⟩
      · intro hp
        rcases (h p).mp hp with ⟨x, I, hx, hI, rfl⟩
        have hIeq : I = imageM x (DefFn1.comp (DefFn2.fix_left defFn2_appM (sUnionM (ranM f)))
            (DefFn2.fix_right defFn2_opairM ℙ.one)) :=
          extM fun z => (hI z).trans (mem_imageM _).symm
        exact ⟨x, hx, by rw [hIeq]⟩
    · rintro rfl p
      rw [checkStep, mem_mkFuncM]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, _, hx, fun z => mem_imageM _, rfl⟩
      · rintro ⟨x, I, hx, hI, rfl⟩
        have hIeq : I = imageM x (DefFn1.comp (DefFn2.fix_left defFn2_appM (sUnionM (ranM f)))
            (DefFn2.fix_right defFn2_opairM ℙ.one)) :=
          extM fun z => (hI z).trans (mem_imageM _).symm
        exact ⟨x, hx, by rw [hIeq]⟩

/-- Stage `checkStage ℙ α`: the check-name map on `vonNeumannM α`. -/
noncomputable def checkStage (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then
    Classical.choose (transfinite_rec (defFn1_checkStep ℙ) (succOrdM α) (isOrdinalM_succ h)) ⬝ₘ α
  else emptyM M

lemma checkStage_eq {α F : M} (hα : IsOrdinalM α)
    (hF : IsApproxM (checkStep ℙ) (succOrdM α) F) :
    checkStage ℙ α = (F ⬝ₘ α) := by
  dsimp only [checkStage]
  simp only [hα, ↓reduceDIte]
  have hF' := Classical.choose_spec (transfinite_rec (defFn1_checkStep ℙ) (succOrdM α)
    (isOrdinalM_succ hα))
  rw [isApproxM_unique hF' hF]

lemma defFn1_checkStage : DefFn1 M (checkStage ℙ) := by
  have hpos : Def2 M (fun α y => ∃ F, IsApproxM (checkStep ℙ) (succOrdM α) F ∧ (F ⬝ₘ α) = y) := by
    have h1 : Def3 M (fun α _ F => IsApproxM (checkStep ℙ) (succOrdM α) F) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          succOrdM (xs 0) = xs 3 ∧ IsApproxM (checkStep ℙ) (xs 3) (xs 2)) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) defFn1_succOrdM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) (isApproxM_def2 (defFn1_checkStep
            ℙ))))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨s, hs, ha⟩ => hs ▸ ha, fun h => ⟨succOrdM (xs 0), rfl, h⟩⟩
    have h2 : Def3 M (fun α y F => (F ⬝ₘ α) = y) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) defFn2_appM)
    exact Def2.ex_of_def3 (h1.and h2)
  refine (((Def2.of_def1_left def1_isOrdinalM).and hpos).or
    ((Def2.of_def1_left def1_isOrdinalM.not).and
      (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α y => ?_
  classical
  dsimp only [checkStage]
  by_cases hα : IsOrdinalM α
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨_, F, hF, hFy⟩ | ⟨hnot, _⟩)
      · have hF' := Classical.choose_spec (transfinite_rec (defFn1_checkStep ℙ) (succOrdM α)
        (isOrdinalM_succ hα))
        rw [isApproxM_unique hF' hF, hFy]
      · exact (hnot trivial).elim
    · rintro rfl
      exact Or.inl ⟨trivial, _, Classical.choose_spec
        (transfinite_rec (defFn1_checkStep ℙ) (succOrdM α) (isOrdinalM_succ hα)), rfl⟩
  · simp only [hα, ↓reduceDIte]
    constructor
    · rintro (⟨hα', _⟩ | ⟨_, hy0⟩)
      · exact hα'.elim
      · exact hy0.symm
    · rintro rfl; exact Or.inr ⟨not_false, rfl⟩

/-- Coherence and recursion equation for `checkStage ℙ α`. -/
lemma checkStage_props : ∀ α : M, IsOrdinalM α →
    IsFuncM (checkStage ℙ α) (vonNeumannM α) (ranM (checkStage ℙ α)) ∧
    (∀ β : M, β ∈ₘ α → checkStage ℙ β ⊆ₘ checkStage ℙ α) ∧
    (∀ x : M, x ∈ₘ vonNeumannM α → ∀ z : M,
      z ∈ₘ (checkStage ℙ α ⬝ₘ x) ↔
        ∃ y : M, y ∈ₘ x ∧ z = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one) := by
  have hP : Def1 M (fun α =>
      IsFuncM (checkStage ℙ α) (vonNeumannM α) (ranM (checkStage ℙ α)) ∧
      (∀ β : M, β ∈ₘ α → checkStage ℙ β ⊆ₘ checkStage ℙ α) ∧
      (∀ x : M, x ∈ₘ vonNeumannM α → ∀ z : M,
        z ∈ₘ (checkStage ℙ α ⬝ₘ x) ↔
          ∃ y : M, y ∈ₘ x ∧ z = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one)) := by
    have h1 : Def1 M (fun α => IsFuncM (checkStage ℙ α) (vonNeumannM α) (ranM (checkStage ℙ α)))
      := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          checkStage ℙ (xs 0) = xs 1 ∧ vonNeumannM (xs 0) = xs 2 ∧
          ranM (xs 1) = xs 3 ∧ IsFuncM (xs 1) (xs 2) (xs 3)) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 1] : Fin 2 → Fin 4)) (defFn1_checkStage ℙ))).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) defFn1_vonNeumannM)).and
        ((Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_ranM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![1, 2, 3] : Fin 3 → Fin 4)) def3_isFuncM))))
      have h3 : Def3 M (fun α c V => ∃ R, checkStage ℙ α = c ∧ vonNeumannM α = V ∧ ranM c = R ∧
        IsFuncM c V R) :=
        (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3)).iff_of_equiv fun α =>
        ⟨fun ⟨c, V, R, hc, hV, hR, hf⟩ => by rw [← hc] at hR hf; rw [← hV, ← hR] at hf; exact hf,
         fun h => ⟨checkStage ℙ α, vonNeumannM α, ranM (checkStage ℙ α), rfl, rfl, rfl, h⟩⟩
    have h2 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → checkStage ℙ β ⊆ₘ checkStage ℙ α) := by
      have hsub : Def2 M (fun α β => checkStage ℙ β ⊆ₘ checkStage ℙ α) := by
        have h4 : Definable M (fun xs : Fin 4 → M =>
            checkStage ℙ (xs 1) = xs 2 ∧ checkStage ℙ (xs 0) = xs 3 ∧ xs 2 ⊆ₘ xs 3) :=
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) (defFn1_checkStage ℙ))).and
          ((Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (defFn1_checkStage ℙ))).and
          (Definable.iff_of_equiv (fun xs => by simp)
            (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) def2_subM)))
        have h3 : Def3 M (fun α β a => ∃ b, checkStage ℙ β = a ∧ checkStage ℙ α = b ∧ a ⊆ₘ b) :=
          (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
        exact (Def2.ex_of_def3 h3).iff_of_equiv fun α β =>
          ⟨fun ⟨a, b, ha, hb, h⟩ => by rw [← ha, ← hb] at h; exact h,
           fun h => ⟨checkStage ℙ β, checkStage ℙ α, rfl, rfl, h⟩⟩
      exact Def1.all_of_def2 (Def2.mem.swap.imp hsub)
    have h3 : Def1 M (fun α => ∀ x : M, x ∈ₘ vonNeumannM α → ∀ z : M,
        z ∈ₘ (checkStage ℙ α ⬝ₘ x) ↔
          ∃ y : M, y ∈ₘ x ∧ z = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one) := by
      have hcy : DefFn1 M (fun y => opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one) :=
        DefFn1.comp (DefFn1.comp2 (DefFn1.comp (DefFn1.comp defFn1_rankM defFn1_succOrdM)
          (defFn1_checkStage ℙ))
          (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl) defFn2_appM) (DefFn2.fix_right defFn2_opairM
            ℙ.one)
      have h4_lhs : Definable M (fun xs : Fin 4 → M => xs 2 ∈ₘ (checkStage ℙ (xs 0) ⬝ₘ xs 1)) := by
        have h6 : Definable M (fun zs : Fin 6 → M =>
            checkStage ℙ (zs 0) = zs 4 ∧ (zs 4 ⬝ₘ zs 1) = zs 5 ∧ zs 2 ∈ₘ zs 5) :=
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 6)) (defFn1_checkStage ℙ))).and
          ((Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![4, 1, 5] : Fin 3 → Fin 6)) defFn2_appM)).and
          (Definable.iff_of_equiv (fun zs => by simp)
            (Definable.reindex (g := (![2, 5] : Fin 2 → Fin 6)) Def2.mem)))
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ∃ v, checkStage ℙ (ys 0) = ys 4 ∧ (ys 4 ⬝ₘ ys 1) = v ∧ ys 2 ∈ₘ v) :=
          (Definable.ex h6).iff_of_equiv fun ys => by simp only [Fin.snoc]; rfl
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨c, v, hc, hv, hm⟩ => by rw [← hc] at hv; rw [← hv] at hm; exact hm,
                 fun h => ⟨checkStage ℙ (xs 0), checkStage ℙ (xs 0) ⬝ₘ xs 1, rfl, rfl, h⟩⟩
      have h4_rhs : Definable M (fun xs : Fin 4 → M =>
          ∃ y : M, y ∈ₘ xs 1 ∧ xs 2 = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one) := by
        have h5 : Definable M (fun ys : Fin 5 → M =>
            ys 4 ∈ₘ ys 1 ∧ opairM (checkStage ℙ (succOrdM (rankM (ys 4))) ⬝ₘ ys 4) ℙ.one = ys 2) :=
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 1] : Fin 2 → Fin 5)) Def2.mem)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := (![4, 2] : Fin 2 → Fin 5)) hcy))
        exact (Definable.ex h5).iff_of_equiv fun xs => by
          simp only [Fin.snoc]
          exact ⟨fun ⟨y, hy, heq⟩ => ⟨y, hy, heq.symm⟩, fun ⟨y, hy, heq⟩ => ⟨y, hy, heq.symm⟩⟩
      have h3_iff : Def3 M (fun α x z => z ∈ₘ (checkStage ℙ α ⬝ₘ x) ↔
          ∃ y : M, y ∈ₘ x ∧ z = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one) :=
        Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 1, 2, 2] : Fin 4 → Fin 3)) (h4_lhs.iff h4_rhs))
      have h2_memV : Def2 M (fun α x => x ∈ₘ vonNeumannM α) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_vonNeumannM).and (Def3.of_def2_12
          Def2.mem))).iff_of_equiv
          fun α x => ⟨fun ⟨V, hV, hm⟩ => hV ▸ hm, fun h => ⟨vonNeumannM α, rfl, h⟩⟩
      exact Def1.all_of_def2 (h2_memV.imp (Def2.all_of_def3 h3_iff))
    exact h1.and (h2.and h3)
  refine ord_ind hP fun α hα ih => ?_
  obtain ⟨F, hF⟩ := transfinite_rec (defFn1_checkStep ℙ) (succOrdM α) (isOrdinalM_succ hα)
  have hstage : ∀ β : M, β ∈ₘ succOrdM α → checkStage ℙ β = (F ⬝ₘ β) := by
    intro β hβ
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem (isOrdinalM_succ hα) hβ
    obtain ⟨Fβ, hFβ⟩ := transfinite_rec (defFn1_checkStep ℙ) (succOrdM β) (isOrdinalM_succ hβ_ord)
    rw [checkStage_eq ℙ hβ_ord hFβ]
    exact isApproxM_agree hFβ hF β (mem_succOrdM.mpr (Or.inl rfl)) hβ
  have hrest_fn := isFuncM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz))
  have hdom_rest : domM (restrictM F α) = α := domM_eq_of_isFuncM hrest_fn
  set prev := sUnionM (ranM (restrictM F α))
  have hcheck_α : checkStage ℙ α =
      mkFuncM (vonNeumannM α) (defFn1_checkStep_inner ℙ prev) := by
    rw [hstage α (mem_succOrdM.mpr (Or.inl rfl)), hF.2.2 α (mem_succOrdM.mpr (Or.inl rfl))]
    dsimp only [checkStep]
    rw [hdom_rest]
  have hprev_app : ∀ β y : M, β ∈ₘ α → y ∈ₘ vonNeumannM β →
      (prev ⬝ₘ y) = (checkStage ℙ β ⬝ₘ y) := by
    intro β y hβα hyβ
    have hprev_mem : opairM y (checkStage ℙ β ⬝ₘ y) ∈ₘ prev := by
      refine mem_sUnionM.mpr ⟨checkStage ℙ β, ?_, opairM_appM_mem (ih β hβα).1 hyβ⟩
      rw [hstage β (mem_succOrdM.mpr (Or.inr hβα))]
      refine mem_ranM.mpr ⟨β, ?_⟩
      rw [← appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hβα]
      exact opairM_appM_mem hrest_fn hβα
    have hprev_uniq : ∀ v : M, opairM y v ∈ₘ prev → v = (checkStage ℙ β ⬝ₘ y) := by
      intro v hv
      rcases mem_sUnionM.mp hv with ⟨S, hSran, hvyS⟩
      rcases mem_ranM.mp hSran with ⟨γ, hγS⟩
      have hγα : γ ∈ₘ α := (opairM_mem_prodM.mp (hrest_fn.1 _ hγS)).1
      have hS_eq : S = checkStage ℙ γ := by
        rw [hstage γ (mem_succOrdM.mpr (Or.inr hγα))]
        have h1 := appM_eq_of_mem hrest_fn hγS
        rw [appM_restrict hF.2.1 (fun z hz => mem_succOrdM.mpr (Or.inr hz)) hγα] at h1
        exact h1.symm
      rw [hS_eq] at hvyS
      rcases ord_trichotomy (isOrdinalM_mem hα hγα) (isOrdinalM_mem hα hβα) with hlt | heq | hgt
      · exact (appM_eq_of_mem (ih β hβα).1 ((ih β hβα).2.1 γ hlt _ hvyS)).symm
      · rw [heq] at hvyS; exact (appM_eq_of_mem (ih β hβα).1 hvyS).symm
      · have hpair_in_γ : opairM y (checkStage ℙ β ⬝ₘ y) ∈ₘ checkStage ℙ γ :=
          (ih γ hγα).2.1 β hgt _ (opairM_appM_mem (ih β hβα).1 hyβ)
        exact ((appM_eq_of_mem (ih γ hγα).1 hvyS).symm.trans (appM_eq_of_mem (ih γ hγα).1
          hpair_in_γ))
    exact appM_eq_of_unique hprev_mem hprev_uniq
  have hfn_α : IsFuncM (checkStage ℙ α) (vonNeumannM α) (ranM (checkStage ℙ α)) := by
    rw [hcheck_α]
    refine isFuncM_mkFuncM _ fun x hx => mem_ranM.mpr ⟨x, (mem_mkFuncM _).mpr ⟨x, hx, rfl⟩⟩
  have hval_α : ∀ x : M, x ∈ₘ vonNeumannM α → ∀ z : M,
      z ∈ₘ (checkStage ℙ α ⬝ₘ x) ↔
        ∃ y : M, y ∈ₘ x ∧ z = opairM (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) ℙ.one := by
    intro x hx z
    have happ_x : (checkStage ℙ α ⬝ₘ x) =
        imageM x (DefFn1.comp (DefFn2.fix_left defFn2_appM prev)
          (DefFn2.fix_right defFn2_opairM ℙ.one)) := by
      have h1 : opairM x (imageM x (DefFn1.comp (DefFn2.fix_left defFn2_appM prev)
          (DefFn2.fix_right defFn2_opairM ℙ.one))) ∈ₘ checkStage ℙ α := by
        rw [hcheck_α]; exact (mem_mkFuncM _).mpr ⟨x, hx, rfl⟩
      exact appM_eq_of_mem hfn_α h1
    rw [happ_x, mem_imageM]
    -- Show `prev ⬝ₘ y = checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y` for every `y ∈ₘ x ∈ₘ V_α`!
    have hpy : ∀ y : M, y ∈ₘ x → (prev ⬝ₘ y) = (checkStage ℙ (succOrdM (rankM y)) ⬝ₘ y) := by
      intro y hyx
      rcases (mem_vonNeumannM hα).mp hx with ⟨β, hβα, hxβ⟩
      have hyβ : y ∈ₘ vonNeumannM β := hxβ y hyx
      have hry_lt : succOrdM (rankM y) ⊆ₘ β := by
        rcases (mem_vonNeumannM (isOrdinalM_mem hα hβα)).mp hyβ with ⟨γ, hγβ, hyγ⟩
        have hry_le_γ : rankM y ⊆ₘ γ := by
          rcases ord_trichotomy (rankM_isOrdinal y) (isOrdinalM_mem (isOrdinalM_mem hα hβα)
            hγβ) with hlt | heq | hgt
          · exact (isOrdinalM_mem (isOrdinalM_mem hα hβα) hγβ).1 _ hlt
          · rw [heq]; exact subM_refl _
          · exact (rankM_minimal hgt hyγ).elim
        intro w hw
        rcases mem_succOrdM.mp hw with rfl | hwr
        · have hγ_ord := isOrdinalM_mem (isOrdinalM_mem hα hβα) hγβ
          rcases (ord_sub_iff (rankM_isOrdinal y) hγ_ord).mp hry_le_γ with hlt | heq
          · exact ord_mem_trans (isOrdinalM_mem hα hβα) hlt hγβ
          · exact heq ▸ hγβ
        · exact ord_mem_trans (isOrdinalM_mem hα hβα) (hry_le_γ w hwr) hγβ
      have hsy_in : y ∈ₘ vonNeumannM (succOrdM (rankM y)) :=
        (mem_vonNeumannM_succ (rankM_isOrdinal y)).mpr (subM_vonNeumannM_rankM y)
      rw [hprev_app β y hβα hyβ]
      rcases (ord_sub_iff (isOrdinalM_succ (rankM_isOrdinal y)) (isOrdinalM_mem hα hβα)).mp
        hry_lt with hlt | heq
      · exact appM_eq_of_mem (ih β hβα).1
          ((ih β hβα).2.1 _ hlt _ (opairM_appM_mem (ih _ (ord_mem_trans hα hlt hβα)).1 hsy_in))
      · rw [heq]
    constructor
    · rintro ⟨y, hyx, rfl⟩
      exact ⟨y, hyx, by rw [hpy y hyx]⟩
    · rintro ⟨y, hyx, rfl⟩
      exact ⟨y, hyx, by rw [hpy y hyx]⟩
  refine ⟨hfn_α, fun β hβα p hp => ?_, hval_α⟩
  rcases mem_prodM.mp ((ih β hβα).1.1 p hp) with ⟨x, hxβ, v, _, rfl⟩
  have hv : (checkStage ℙ β ⬝ₘ x) = v := appM_eq_of_mem (ih β hβα).1 hp
  have hxα : x ∈ₘ vonNeumannM α := vonNeumannM_mono (isOrdinalM_mem hα hβα) hα (hα.1 β hβα) x hxβ
  have heq_v : (checkStage ℙ α ⬝ₘ x) = v := by
    rw [← hv]
    apply extM; intro z
    rw [hval_α x hxα z, (ih β hβα).2.2 x hxβ z]
  exact heq_v ▸ opairM_appM_mem hfn_α hxα

/-- Canonical check name `checkM ℙ x` inside `M`. -/
noncomputable def checkM (x : M) : M :=
  checkStage ℙ (succOrdM (rankM x)) ⬝ₘ x

lemma defFn1_checkM : DefFn1 M (checkM ℙ) :=
  DefFn1.comp2 (DefFn1.comp (DefFn1.comp defFn1_rankM defFn1_succOrdM) (defFn1_checkStage ℙ))
    (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl) defFn2_appM

@[simp]
lemma mem_checkM {x z : M} :
    z ∈ₘ checkM ℙ x ↔ ∃ y : M, y ∈ₘ x ∧ z = opairM (checkM ℙ y) ℙ.one := by
  have hxV : x ∈ₘ vonNeumannM (succOrdM (rankM x)) :=
    (mem_vonNeumannM_succ (rankM_isOrdinal x)).mpr (subM_vonNeumannM_rankM x)
  exact (checkStage_props ℙ (succOrdM (rankM x)) (isOrdinalM_succ (rankM_isOrdinal x))).2.2 x hxV z

lemma isPName_checkM (x : M) : IsPName ℙ (checkM ℙ x) := by
  have hP : Def1 M (fun α => ∀ y : M, rankM y = α → IsPName ℙ (checkM ℙ y)) :=
    Def1.all_of_def2 ((defFn1_rankM.swap).imp
      (Def2.of_def1_right (Def1.comp_fn (defFn1_checkM ℙ) (def1_isPName ℙ))))
  refine ord_ind hP (fun α _ ih y hy => ?_) (rankM x) (rankM_isOrdinal x) x rfl
  refine (isPName_iff ℙ).mpr fun z hz => ?_
  rcases (mem_checkM ℙ).mp hz with ⟨w, hwy, rfl⟩
  exact ⟨checkM ℙ w, ℙ.one, rfl, ih (rankM w) (hy ▸ rankM_lt_of_mem hwy) w rfl, ℙ.one_mem⟩

/-- Canonical `ℙ`-name `Gdot ℙ` for the generic filter `G`. -/
noncomputable def Gdot : M :=
  imageM ℙ.P (DefFn1.comp2 (defFn1_checkM ℙ) (Def2.eq.iff_of_equiv fun _ _ => Iff.rfl)
    defFn2_opairM)

@[simp]
lemma mem_Gdot {z : M} : z ∈ₘ Gdot ℙ ↔ ∃ p : M, p ∈ₘ ℙ.P ∧ z = opairM (checkM ℙ p) p := by
  rw [Gdot, mem_imageM]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩

lemma isPName_Gdot : IsPName ℙ (Gdot ℙ) := by
  refine (isPName_iff ℙ).mpr fun z hz => ?_
  rcases (mem_Gdot ℙ).mp hz with ⟨p, hp, rfl⟩
  exact ⟨checkM ℙ p, p, rfl, isPName_checkM ℙ p, hp⟩

/-! ### 4. Basic `ℙ`-Name Constructors (Pairing, Ordered Pairing, Union, Power) -/

/-- Unordered pair `ℙ`-name `{σ, τ}_ℙ`. -/
noncomputable def upairName (σ τ : M) : M :=
  pairM (opairM σ ℙ.one) (opairM τ ℙ.one)

lemma isPName_upairName {σ τ : M} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (upairName ℙ σ τ) := by
  refine (isPName_iff ℙ).mpr fun z hz => ?_
  rcases mem_pairM.mp hz with rfl | rfl
  · exact ⟨σ, ℙ.one, rfl, hσ, ℙ.one_mem⟩
  · exact ⟨τ, ℙ.one, rfl, hτ, ℙ.one_mem⟩

/-- Kuratowski ordered pair `ℙ`-name `⟨σ, τ⟩_ℙ`. -/
noncomputable def opairName (σ τ : M) : M :=
  upairName ℙ (upairName ℙ σ σ) (upairName ℙ σ τ)

lemma isPName_opairName {σ τ : M} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (opairName ℙ σ τ) :=
  isPName_upairName ℙ (isPName_upairName ℙ hσ hσ) (isPName_upairName ℙ hσ hτ)

lemma def1_unionName_pred (τ : M) :
    Def1 M (fun x => ∃ σ p : M, opairM σ p ∈ₘ τ ∧
      ∃ s : M, opairM (fstM x) s ∈ₘ σ ∧ ple ℙ (sndM x) p ∧ ple ℙ (sndM x) s) := by
  have hmem_fst : Definable M (fun xs : Fin 4 → M => opairM (fstM (xs 0)) (xs 3) ∈ₘ xs 1) := by
    have h5 : Definable M (fun ys : Fin 5 → M => fstM (ys 0) = ys 4 ∧ opairM (ys 4) (ys 3) ∈ₘ ys
      1) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![0, 4] : Fin 2 → Fin 5)) defFn1_fstM)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := (![1, 4, 3] : Fin 3 → Fin 5)) def3_mem_opairM))
    exact (Definable.ex h5).iff_of_equiv fun xs => by
      simp only [Fin.snoc]
      exact ⟨fun ⟨a, ha, hm⟩ => ha ▸ hm, fun h => ⟨fstM (xs 0), rfl, h⟩⟩
  have hsnd_ple : Def2 M (fun x q => ple ℙ (sndM x) q) :=
    (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_sndM).and
      (Def3.of_def2_12 (def2_ple ℙ).swap))).iff_of_equiv fun x q =>
      ⟨fun ⟨r, hr, hle⟩ => hr ▸ hle, fun h => ⟨sndM x, rfl, h⟩⟩
  have h4 : Definable M (fun xs : Fin 4 → M =>
      opairM (fstM (xs 0)) (xs 3) ∈ₘ xs 1 ∧ ple ℙ (sndM (xs 0)) (xs 2) ∧ ple ℙ (sndM (xs 0))
        (xs 3)) :=
    hmem_fst.and
      ((Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hsnd_ple)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hsnd_ple)))
  have h3_ex : Def3 M (fun x σ p =>
      ∃ s : M, opairM (fstM x) s ∈ₘ σ ∧ ple ℙ (sndM x) p ∧ ple ℙ (sndM x) s) :=
    (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  have h3_tau : Def3 M (fun _ σ p => opairM σ p ∈ₘ τ) := by
    have h3' : Def3 M (fun σ p t => opairM σ p ∈ₘ t) :=
      Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![2, 0, 1] : Fin 3 → Fin 3)) def3_mem_opairM)
    exact Def3.of_def2_12 (Def2.of_def3_third τ h3')
  exact Def1.ex_of_def2 (Def2.ex_of_def3 (h3_tau.and h3_ex))

/-- Union `ℙ`-name `⋃_ℙ τ`. -/
noncomputable def unionName (τ : M) : M :=
  sepM (domM (sUnionM (domM τ)) ×ₘ ℙ.P) (def1_unionName_pred ℙ τ)

lemma mem_unionName {τ x : M} :
    x ∈ₘ unionName ℙ τ ↔
      ∃ ρ r : M, x = opairM ρ r ∧ r ∈ₘ ℙ.P ∧
        ∃ σ p s : M, opairM σ p ∈ₘ τ ∧ opairM ρ s ∈ₘ σ ∧ ple ℙ r p ∧ ple ℙ r s := by
  rw [unionName, mem_sepM]
  constructor
  · rintro ⟨hxP, σ, p, hστ, s, hρs, hrp, hrs⟩
    rcases mem_prodM.mp hxP with ⟨ρ, _, r, hr, rfl⟩
    rw [fstM_opairM] at hρs
    rw [sndM_opairM] at hrp hrs
    exact ⟨ρ, r, rfl, hr, σ, p, s, hστ, hρs, hrp, hrs⟩
  · rintro ⟨ρ, r, rfl, hr, σ, p, s, hστ, hρs, hrp, hrs⟩
    refine ⟨opairM_mem_prodM.mpr ⟨mem_domM.mpr ⟨s, mem_sUnionM.mpr ⟨σ, mem_domM.mpr ⟨p, hστ⟩,
      hρs⟩⟩, hr⟩,
      σ, p, hστ, s, ?_⟩
    rw [fstM_opairM, sndM_opairM]
    exact ⟨hρs, hrp, hrs⟩

lemma isPName_unionName {τ : M} (hτ : IsPName ℙ τ) : IsPName ℙ (unionName ℙ τ) := by
  refine (isPName_iff ℙ).mpr fun x hx => ?_
  rcases (mem_unionName ℙ).mp hx with ⟨ρ, r, rfl, hr, σ, p, s, hστ, hρs, _, _⟩
  exact ⟨ρ, r, rfl, (isPName_of_mem ℙ (isPName_of_mem ℙ hτ hστ).1 hρs).1, hr⟩

/-- Power-set bounding `ℙ`-name `powerName ℙ τ := powersetM (domM τ ×ₘ ℙ.P) ×ₘ singM ℙ.one`. -/
noncomputable def powerName (τ : M) : M :=
  powersetM (domM τ ×ₘ ℙ.P) ×ₘ singM ℙ.one

lemma isPName_powerName {τ : M} (hτ : IsPName ℙ τ) : IsPName ℙ (powerName ℙ τ) := by
  refine (isPName_iff ℙ).mpr fun x hx => ?_
  rcases mem_prodM.mp hx with ⟨σ, hσ, p, hp, rfl⟩
  rw [mem_singM.mp hp]
  refine ⟨σ, ℙ.one, rfl, (isPName_iff ℙ).mpr fun y hy => ?_, ℙ.one_mem⟩
  rcases mem_prodM.mp ((mem_powersetM.mp hσ) y hy) with ⟨π, hπ, q, hq, rfl⟩
  rcases mem_domM.mp hπ with ⟨s, hπs⟩
  exact ⟨π, q, rfl, (isPName_of_mem ℙ hτ hπs).1, hq⟩

end Forcing
end Erdos1127
