/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Constructible.Def

/-!
# Gödel's Constructible Hierarchy `levelM`, Lévy Reflection, `LModel M ⊨ ZF`, and `levelOrderM`

For an arbitrary model `M ⊨ ZFC`, this module builds:
1. The constructible hierarchy `levelM α` via `transfinite_rec` (`L_0 = ∅`, `L_{α+1} = defPowM
(L_α)`,
   `L_λ = ⋃_{β < λ} L_β`), with `defFn1_L_M`, transitivity, monotonicity, and `α ∈ L_{α+1}`.
2. The class `InL x := ∃ α, IsOrdinalM α ∧ x ∈ₘ levelM α` and inner model `LModel M := {x :
  M // InL x}`.
3. **Lévy Reflection Theorem** (`levy_reflection_L`): for any finite set of `ZFCLanguage`
formulas and any
   ordinal `α₀`, there exists a limit ordinal `β > α₀` such that all subformulas are absolute
   between `levelM β` and `InL`.
4. All 9 ZF axioms in `LModel M` (`LModel_models_ZF`: Ext, Empty, Pair, Union, Power, Inf, Reg,
   Separation schema, Replacement schema).
5. The coherent canonical well-order hierarchy `levelOrderM α` on `levelM α` (`woL_M_isWellOrder`,
   `woL_M_agrees`, `woL_M_initial_seg`) and global well-order `LtL`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Constructible

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Constructible Hierarchy `levelM α` via `transfinite_rec` -/

/-- Step functional `LStepG` for transfinite recursion defining `levelM`:
- `dom f = ∅ₘ` → `∅ₘ`,
- `dom f = succOrdM β` → `defPowM (f ⬝ₘ β)`,
- otherwise (limit) → `sUnionM (ranM f)`. -/
noncomputable def LStepG (f : M) : M :=
  open Classical in
  if domM f = emptyM M then emptyM M
  else if h : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β then
    defPowM (f ⬝ₘ Classical.choose h)
  else sUnionM (ranM f)

lemma defFn1_LStepG : DefFn1 M (LStepG (M := M)) := by
  have h0 : Def1 M (fun f => domM f = emptyM M) :=
    Def1.comp_fn defFn1_domM (Def1.eq_const (emptyM M))
  have hs_rel : Def2 M (fun f β => IsOrdinalM β ∧ domM f = succOrdM β) := by
    have h3 : Def3 M (fun f β d => domM f = d ∧ succOrdM β = d) :=
      (Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12 defFn1_succOrdM)
    exact (Def2.of_def1_right def1_isOrdinalM).and
      ((Def2.ex_of_def3 h3).iff_of_equiv fun f β =>
        ⟨fun ⟨d, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨succOrdM β, h, rfl⟩⟩)
  have hs_ex : Def1 M (fun f => ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β) :=
    Def1.ex_of_def2 hs_rel
  have hs_val : Def2 M (fun f y => ∃ β : M, (IsOrdinalM β ∧ domM f = succOrdM β) ∧ defPowM
    (f ⬝ₘ β) = y) := by
    have h4 : Definable M (fun xs : Fin 4 → M => (xs 0 ⬝ₘ xs 2) = xs 3 ∧ defPowM (xs 3) = xs 1) :=
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![0, 2, 3] : Fin 3 → Fin 4)) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 1] : Fin 2 → Fin 4)) defFn1_defPowM))
    have h3_dp : Def3 M (fun f y β => defPowM (f ⬝ₘ β) = y) :=
      (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨v, hv, hd⟩ => hv ▸ hd, fun h => ⟨xs 0 ⬝ₘ xs 2, rfl, h⟩⟩
    exact Def2.ex_of_def3 ((Def3.of_def2_02 hs_rel).and h3_dp)
  have hlim : DefFn1 M (fun f => sUnionM (ranM f)) := DefFn1.comp defFn1_ranM defFn1_sUnionM
  refine (((Def2.of_def1_left h0).and (Def2.of_def1_right (Def1.eq_const (emptyM M)))).or
    (((Def2.of_def1_left h0.not).and hs_val).or
     ((Def2.of_def1_left h0.not).and ((Def2.of_def1_left hs_ex.not).and hlim)))).iff_of_equiv
       fun f y => ?_
  dsimp only [LStepG]
  by_cases hdom0 : domM f = emptyM M
  · simp only [eq_true hdom0, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false, eq_comm]
  · simp only [eq_false hdom0, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
    by_cases hsucc : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β
    · simp only [hsucc, ↓reduceDIte, not_true_eq_false, false_and, or_false]
      have hch := Classical.choose_spec hsucc
      constructor
      · rintro ⟨β, ⟨hβ, hdomβ⟩, hy⟩
        have hβeq : Classical.choose hsucc = β :=
          succOrdM_inj hch.1 hβ (hch.2.symm.trans hdomβ)
        rwa [hβeq]
      · rintro rfl; exact ⟨Classical.choose hsucc, hch, rfl⟩
    · simp only [hsucc, ↓reduceDIte, not_false_eq_true, true_and]
      constructor
      · rintro (⟨β, hβ, _⟩ | hy)
        · exact (hsucc ⟨β, hβ⟩).elim
        · exact hy
      · intro hy; exact Or.inr hy

/-- `levelM α` is the `α`-th level of Gödel's constructible hierarchy inside `M` (and `emptyM M`
if `α` is not an ordinal). -/
noncomputable def levelM (α : M) : M :=
  open Classical in
  if h : IsOrdinalM α then LStepG (Classical.choose (transfinite_rec defFn1_LStepG α h))
  else emptyM M

lemma L_M_spec {α : M} (hα : IsOrdinalM α) :
    ∃ f : M, IsApproxM (LStepG (M := M)) α f ∧ levelM α = LStepG f := by
  dsimp only [levelM]
  simp only [hα, ↓reduceDIte]
  exact ⟨Classical.choose (transfinite_rec defFn1_LStepG α hα),
    Classical.choose_spec (transfinite_rec defFn1_LStepG α hα), rfl⟩

lemma L_M_eq_of_approx {α f : M} (hα : IsOrdinalM α) (hf : IsApproxM (LStepG (M := M)) α f) :
    levelM α = LStepG f := by
  obtain ⟨f', hf', hEq⟩ := L_M_spec hα
  rw [hEq, isApproxM_unique hf' hf]

lemma L_M_app_of_approx {α β f : M} (hα : IsOrdinalM α) (hf : IsApproxM (LStepG (M := M)) α f)
    (hβα : β ∈ₘ α) : (f ⬝ₘ β) = levelM β := by
  have hβ_ord : IsOrdinalM β := isOrdinalM_mem hα hβα
  have hfn_r := isFuncM_restrict hf.2.1 (hα.1 β hβα)
  have hfn_ran : IsFuncM (restrictM f β) β (ranM (restrictM f β)) :=
    ⟨fun p hp => by
      rcases mem_prodM.mp (hfn_r.1 p hp) with ⟨a, ha, b, _, rfl⟩
      exact opairM_mem_prodM.mpr ⟨ha, mem_ranM.mpr ⟨a, hp⟩⟩,
     fun a ha => by
      obtain ⟨b, _, hab, huniq⟩ := hfn_r.2 a ha
      exact ⟨b, mem_ranM.mpr ⟨a, hab⟩, hab, huniq⟩⟩
  have hrest : IsApproxM (LStepG (M := M)) β (restrictM f β) := by
    refine ⟨hβ_ord, hfn_ran, fun γ hγβ => ?_⟩
    have hγα : γ ∈ₘ α := hα.1 β hβα γ hγβ
    have hres_eq : restrictM (restrictM f β) γ = restrictM f γ := by
      apply extM; intro p
      simp only [restrictM, mem_sepM]
      constructor
      · rintro ⟨⟨hp, _⟩, rest⟩; exact ⟨hp, rest⟩
      · rintro ⟨hp, a, b, haγ, hpab⟩
        exact ⟨⟨hp, a, b, hβ_ord.1 γ hγβ a haγ, hpab⟩, a, b, haγ, hpab⟩
    rw [appM_restrict hf.2.1 (hα.1 β hβα) hγβ, hres_eq, hf.2.2 γ hγα]
  rw [hf.2.2 β hβα, L_M_eq_of_approx hβ_ord hrest]

lemma defFn1_L_M : DefFn1 M (levelM (M := M)) := by
  have hpos : Def2 M (fun α y => IsOrdinalM α ∧ ∃ f : M, IsApproxM (LStepG (M := M)) α f ∧
    LStepG f = y) :=
    (Def2.of_def1_left def1_isOrdinalM).and
      (Def2.ex_of_def3 ((Def3.of_def2_02 (isApproxM_def2 defFn1_LStepG)).and
        (Def3.of_def2_12 defFn1_LStepG.swap)))
  refine (hpos.or ((Def2.of_def1_left def1_isOrdinalM.not).and
    (Def2.of_def1_right (Def1.eq_const (emptyM M))))).iff_of_equiv fun α y => ?_
  dsimp only [levelM]
  by_cases hα : IsOrdinalM α
  · simp only [eq_true hα, ↓reduceDIte, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hspec := Classical.choose_spec (transfinite_rec defFn1_LStepG α hα)
      rw [isApproxM_unique hspec hf]
    · rintro rfl
      exact ⟨Classical.choose (transfinite_rec defFn1_LStepG α hα),
        Classical.choose_spec (transfinite_rec defFn1_LStepG α hα), rfl⟩
  · simp only [eq_false hα, ↓reduceDIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]

@[simp]
lemma L_M_zero : levelM (emptyM M) = emptyM M := by
  obtain ⟨f, hf, hEq⟩ := L_M_spec (isOrdinalM_empty (M := M))
  rw [hEq, LStepG]
  have hdom : domM f = emptyM M := domM_eq_of_isFuncM hf.2.1
  simp only [eq_true hdom, ↓reduceIte]

lemma L_M_succ {α : M} (hα : IsOrdinalM α) : levelM (succOrdM α) = defPowM (levelM α) := by
  obtain ⟨f, hf, hEq⟩ := L_M_spec (isOrdinalM_succ hα)
  rw [hEq, LStepG]
  have hdom : domM f = succOrdM α := domM_eq_of_isFuncM hf.2.1
  have hne0 : domM f ≠ emptyM M := fun h0 =>
    notMem_emptyM α (h0 ▸ hdom ▸ mem_succOrdM.mpr (Or.inl rfl))
  have hex : ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β := ⟨α, hα, hdom⟩
  simp only [eq_false hne0, ↓reduceIte, hex, ↓reduceDIte]
  have hch := Classical.choose_spec hex
  have hβ : Classical.choose hex = α := succOrdM_inj hch.1 hα (hch.2.symm.trans hdom)
  rw [hβ, L_M_app_of_approx (isOrdinalM_succ hα) hf (mem_succOrdM.mpr (Or.inl rfl))]

lemma L_M_limit {α : M} (hα : IsLimitOrdM α) :
    levelM α = sUnionM (imageM α defFn1_L_M) := by
  obtain ⟨f, hf, hEq⟩ := L_M_spec hα.1
  rw [hEq, LStepG]
  have hdom : domM f = α := domM_eq_of_isFuncM hf.2.1
  have hne0 : domM f ≠ emptyM M := fun h0 => by
    obtain ⟨a, ha⟩ := hα.2.1
    exact notMem_emptyM a (h0 ▸ hdom ▸ ha)
  have hns : ¬ ∃ β : M, IsOrdinalM β ∧ domM f = succOrdM β := by
    rintro ⟨β, _, hdomβ⟩
    have hβα : β ∈ₘ α := by rw [← hdom, hdomβ]; exact mem_succOrdM.mpr (Or.inl rfl)
    obtain ⟨b, hbα, hβb⟩ := hα.2.2 β hβα
    have hb_s : b ∈ₘ succOrdM β := by rw [← hdomβ, hdom]; exact hbα
    rcases mem_succOrdM.mp hb_s with rfl | hbβ
    · exact mem_irreflM _ hβb
    · exact mem_asymmM hβb hbβ
  simp only [eq_false hne0, ↓reduceIte, hns, ↓reduceDIte]
  have hran : ranM f = imageM α defFn1_L_M := by
    apply extM; intro S
    rw [mem_ranM, mem_imageM]
    constructor
    · rintro ⟨β, hβ⟩
      have hβα : β ∈ₘ α := (opairM_mem_prodM.mp (hf.2.1.1 _ hβ)).1
      exact ⟨β, hβα, (L_M_app_of_approx hα.1 hf hβα).symm.trans (appM_eq_of_mem hf.2.1 hβ)⟩
    · rintro ⟨β, hβα, rfl⟩
      exact ⟨β, (L_M_app_of_approx hα.1 hf hβα) ▸ opairM_appM_mem hf.2.1 hβα⟩
  rw [hran]

omit hM in
lemma def1_isTransitiveM : Def1 M (IsTransitiveM (M := M)) :=
  (Def1.all_of_def2 (Def2.mem.swap.imp def2_subM.swap)).iff_of_equiv fun _ => Iff.rfl

lemma L_M_isTransitive {α : M} (hα : IsOrdinalM α) : IsTransitiveM (levelM α) := by
  have hP : Def1 M (fun β => IsTransitiveM (levelM β)) :=
    Def1.comp_fn defFn1_L_M def1_isTransitiveM
  refine ord_ind hP (fun β hβ ih => ?_) α hα
  rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hlim
  · rw [L_M_zero]; exact fun _ h => (notMem_emptyM _ h).elim
  · rw [L_M_succ hγ]; exact isTransitiveM_defPowM (ih γ (mem_succOrdM.mpr (Or.inl rfl)))
  · rw [L_M_limit hlim]
    intro S hS x hxS
    rcases mem_sUnionM.mp hS with ⟨T, hT, hST⟩
    rcases (mem_imageM defFn1_L_M).mp hT with ⟨γ, hγβ, rfl⟩
    exact mem_sUnionM.mpr ⟨levelM γ, (mem_imageM defFn1_L_M).mpr ⟨γ, hγβ, rfl⟩,
      ih γ hγβ S hST x hxS⟩

lemma L_M_mono {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) (hαβ : α ⊆ₘ β) :
    levelM α ⊆ₘ levelM β := by
  have hP : Def1 M (fun γ => α ⊆ₘ γ → levelM α ⊆ₘ levelM γ) :=
    (Def1.of_def2_left α def2_subM).imp
      (Def1.comp_fn defFn1_L_M (Def1.of_def2_left (levelM α) def2_subM))
  refine ord_ind hP (fun γ hγ ih hαγ => ?_) β hβ hαβ
  rcases (ord_sub_iff hα hγ).mp hαγ with hlt | heq
  · rcases ord_cases hγ with rfl | ⟨δ, hδ, rfl⟩ | hlim
    · exact (notMem_emptyM _ hlt).elim
    · rw [L_M_succ hδ]
      have hαδ : α ⊆ₘ δ := by
        rcases mem_succOrdM.mp hlt with rfl | hαδ
        · exact subM_refl α
        · exact hδ.1 α hαδ
      exact subM_trans (ih δ (mem_succOrdM.mpr (Or.inl rfl)) hαδ)
        (sub_defPowM_of_trans (L_M_isTransitive hδ))
    · rw [L_M_limit hlim]
      intro x hx
      exact mem_sUnionM.mpr ⟨levelM α, (mem_imageM defFn1_L_M).mpr ⟨α, hlt, rfl⟩, hx⟩
  · rw [heq]; exact subM_refl _

lemma L_M_mem_succ {α : M} (hα : IsOrdinalM α) : levelM α ∈ₘ levelM (succOrdM α) := by
  rw [L_M_succ hα]; exact mem_defPowM_self (levelM α)

lemma L_M_mem_of_lt {α β : M} (hα : IsOrdinalM α) (hβ : IsOrdinalM β) (hlt : α ∈ₘ β) :
    levelM α ∈ₘ levelM β :=
  L_M_mono (isOrdinalM_succ hα) hβ (ord_succ_le_of_lt hα hβ hlt) _ (L_M_mem_succ hα)

/-- Every `levelM α` is contained in `vonNeumannM α`, hence every ordinal in `levelM α` is `< α`. -/
lemma L_M_sub_vonNeumannM {α : M} (hα : IsOrdinalM α) : levelM α ⊆ₘ vonNeumannM α := by
  have hP : Def1 M (fun β => levelM β ⊆ₘ vonNeumannM β) :=
    (Def1.ex_of_def2 (defFn1_L_M.and
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_vonNeumannM).and (Def3.of_def2_12
        def2_subM))))).iff_of_equiv
      fun β => ⟨fun ⟨A, hA, B, hB, hs⟩ => hA ▸ hB ▸ hs, fun h => ⟨levelM β, rfl, vonNeumannM β, rfl,
        h⟩⟩
  refine ord_ind hP (fun β hβ ih => ?_) α hα
  rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hlim
  · rw [L_M_zero]; exact emptyM_sub _
  · rw [L_M_succ hγ]
    intro S hS
    exact (mem_vonNeumannM_succ hγ).mpr (subM_trans (mem_powersetM.mp (defPowM_sub_powerset
      (levelM γ) S hS))
      (ih γ (mem_succOrdM.mpr (Or.inl rfl))))
  · rw [L_M_limit hlim]
    intro x hx
    rcases mem_sUnionM.mp hx with ⟨S, hS, hxS⟩
    rcases (mem_imageM defFn1_L_M).mp hS with ⟨γ, hγβ, rfl⟩
    exact vonNeumannM_mono (isOrdinalM_mem hlim.1 hγβ) hlim.1 (hlim.1.1 γ hγβ) x (ih γ hγβ x hxS)

/-- Subtype of elements of an internal set `X : M`, endowed with the induced
`ZFCLanguage`-structure. -/
abbrev SubSetM (X : M) := {a : M // a ∈ₘ X}

instance instSubSetMStructure (X : M) : ZFCLanguage.Structure (SubSetM X) :=
  subStructure (fun a => a ∈ₘ X)

omit hM in
/-- `IsOrdinalM` is Δ₀-absolute for any transitive set `X`. -/
lemma realizeInM_isOrdinalF {X : M} (hX : IsTransitiveM X) {x : M} (hx : x ∈ₘ X) :
    realizeInM X (isOrdinalF (n := 1) 0) ![x] ↔ IsOrdinalM x := by
  have hsub : realizeInM X (isOrdinalF (n := 1) 0) ![x] ↔
      (isOrdinalF (n := 1) 0).Realize Empty.elim (![⟨x, hx⟩] : Fin 1 → SubSetM X) := by
    have h := (realize_subStructure (fun a => a ∈ₘ X) (isOrdinalF (n := 1) 0) (![⟨x, hx⟩] : Fin 1
      → SubSetM X)).symm
    have heq : (fun i => ((![⟨x, hx⟩] : Fin 1 → SubSetM X) i).val) = ![x] := by
      funext i; match i with | ⟨0, _⟩ => rfl
    rwa [heq] at h
  rw [hsub]
  simp only [isOrdinalF, isTransitiveF, subF, BoundedFormula.realize_inf, realize_ballF,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    realize_memF, realize_eqF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  change ((((∀ a : SubSetM X, a.val ∈ₘ x → ∀ b : SubSetM X, b.val ∈ₘ a.val → b.val ∈ₘ x) ∧
      ∀ a : SubSetM X, a.val ∈ₘ x → ¬ (a.val ∈ₘ a.val)) ∧
      ∀ a : SubSetM X, a.val ∈ₘ x → ∀ b : SubSetM X, b.val ∈ₘ x → ∀ c : SubSetM X, c.val ∈ₘ x →
        a.val ∈ₘ b.val ∧ b.val ∈ₘ c.val → a.val ∈ₘ c.val) ∧
      ∀ a : SubSetM X, a.val ∈ₘ x → ∀ b : SubSetM X, b.val ∈ₘ x →
        (a.val ∈ₘ b.val ∨ a = b) ∨ b.val ∈ₘ a.val) ↔
        IsOrdinalM x
  constructor
  · rintro ⟨⟨⟨htr, hirr⟩, htrans⟩, hlin⟩
    refine ⟨fun y hy z hz => htr ⟨y, hX x hx y hy⟩ hy ⟨z, hX y (hX x hx y hy) z hz⟩ hz,
      fun y hy => hirr ⟨y, hX x hx y hy⟩ hy,
      fun a ha b hb c hc hab hbc => htrans ⟨a, hX x hx a ha⟩ ha ⟨b, hX x hx b hb⟩ hb ⟨c,
        hX x hx c hc⟩ hc ⟨hab, hbc⟩,
      fun y hy z hz => ?_⟩
    rcases hlin ⟨y, hX x hx y hy⟩ hy ⟨z, hX x hx z hz⟩ hz with (hlt | heq) | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inl (congrArg Subtype.val heq))
    · exact Or.inr (Or.inr hgt)
  · intro hord
    refine ⟨⟨⟨fun a ha b hb => hord.1 a.val ha b.val hb, fun a ha => hord.2.1 a.val ha⟩,
      fun a ha b hb c hc ⟨hab, hbc⟩ => hord.2.2.1 a.val ha b.val hb c.val hc hab hbc⟩,
      fun a ha b hb => ?_⟩
    rcases hord.2.2.2 a.val ha b.val hb with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr (Subtype.ext heq))
    · exact Or.inr hgt

/-- Every ordinal `α` satisfies `α ⊆ₘ levelM α` and `α ∈ₘ levelM (succOrdM α)`. -/
lemma ord_sub_L_M {α : M} (hα : IsOrdinalM α) : α ⊆ₘ levelM α := by
  have hord_lt : ∀ δ : M, IsOrdinalM δ → ∀ y : M, IsOrdinalM y → y ∈ₘ vonNeumannM δ → y ∈ₘ δ := by
    have hQ : Def1 M (fun δ => ∀ y : M, IsOrdinalM y → y ∈ₘ vonNeumannM δ → y ∈ₘ δ) := by
      have h2 : Def2 M (fun δ y => (IsOrdinalM y ∧ y ∈ₘ vonNeumannM δ) → y ∈ₘ δ) :=
        ((Def2.of_def1_right def1_isOrdinalM).and
          ((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_vonNeumannM).and (Def3.of_def2_12
            Def2.mem))).iff_of_equiv
            fun δ y => ⟨fun ⟨V, hV, hm⟩ => hV ▸ hm, fun h => ⟨vonNeumannM δ, rfl,
              h⟩⟩)).imp Def2.mem.swap
      exact (Def1.all_of_def2 h2).iff_of_equiv fun δ =>
        ⟨fun h y h1 h2 => h y ⟨h1, h2⟩, fun h y ⟨h1, h2⟩ => h y h1 h2⟩
    intro δ hδ
    refine ord_ind hQ (fun ε hε ihε y hy hyV => ?_) δ hδ
    rcases (mem_vonNeumannM hε).mp hyV with ⟨ζ, hζε, hyζ⟩
    have hζ : IsOrdinalM ζ := isOrdinalM_mem hε hζε
    have hsub : y ⊆ₘ ζ := fun z hz => ihε ζ hζε z (isOrdinalM_mem hy hz) (hyζ z hz)
    rcases (ord_sub_iff hy hζ).mp hsub with hlt | heq
    · exact hε.1 ζ hζε y hlt
    · exact heq ▸ hζε
  have hP : Def1 M (fun β => β ⊆ₘ levelM β) :=
    (Def1.ex_of_def2 (defFn1_L_M.and def2_subM)).iff_of_equiv fun β =>
      ⟨fun ⟨A, hA, hs⟩ => hA ▸ hs, fun h => ⟨levelM β, rfl, h⟩⟩
  refine ord_ind hP (fun β hβ ih => ?_) α hα
  rcases ord_cases hβ with rfl | ⟨γ, hγ, rfl⟩ | hlim
  · exact emptyM_sub _
  · have hγ_sub : γ ⊆ₘ levelM γ := ih γ (mem_succOrdM.mpr (Or.inl rfl))
    have hγ_mem : γ ∈ₘ levelM (succOrdM γ) := by
      rw [L_M_succ hγ]
      obtain ⟨S, hS_def, hS_spec⟩ := mem_defPowM_of_realizeInM (levelM γ) (isOrdinalF (n :=
        1) 0) Fin.elim0
        (fun i => Fin.elim0 i)
      have hS_eq : S = γ := by
        apply extM; intro x
        rw [hS_spec x]
        have heq_vec : Fin.cons (α := fun _ => M) x Fin.elim0 = ![x] := by
          funext i; match i with | ⟨0, _⟩ => rfl
        rw [heq_vec]
        constructor
        · rintro ⟨hxL, hord_in⟩
          have hx_ord : IsOrdinalM x := (realizeInM_isOrdinalF (L_M_isTransitive hγ) hxL).mp hord_in
          exact hord_lt γ hγ x hx_ord (L_M_sub_vonNeumannM hγ x hxL)
        · intro hxγ
          have hxL : x ∈ₘ levelM γ := hγ_sub x hxγ
          exact ⟨hxL, (realizeInM_isOrdinalF (L_M_isTransitive hγ) hxL).mpr (isOrdinalM_mem hγ hxγ)⟩
      exact hS_eq ▸ hS_def
    intro x hx
    rcases mem_succOrdM.mp hx with rfl | hxγ
    · exact hγ_mem
    · exact L_M_mono hγ (isOrdinalM_succ hγ) (fun _ h => mem_succOrdM.mpr (Or.inr h)) x
        (hγ_sub x hxγ)
  · intro x hx
    rw [L_M_limit hlim]
    obtain ⟨b, hbβ, hxb⟩ := hlim.2.2 x hx
    exact mem_sUnionM.mpr ⟨levelM b, (mem_imageM defFn1_L_M).mpr ⟨b, hbβ, rfl⟩, ih b hbβ x hxb⟩

lemma ord_mem_L_M_succ {α : M} (hα : IsOrdinalM α) : α ∈ₘ levelM (succOrdM α) :=
  ord_sub_L_M (isOrdinalM_succ hα) α (mem_succOrdM.mpr (Or.inl rfl))

/-! ### 2. The Constructible Class `InL` and Inner Model `LModel M` -/

/-- `InL x` asserts that `x` is constructible (`∃ α, IsOrdinalM α ∧ x ∈ₘ levelM α`). -/
def InL (x : M) : Prop :=
  ∃ α : M, IsOrdinalM α ∧ x ∈ₘ levelM α

lemma def1_InL : Def1 M (InL (M := M)) := by
  have h2 : Def2 M (fun x α => IsOrdinalM α ∧ x ∈ₘ levelM α) :=
    (Def2.of_def1_right def1_isOrdinalM).and
      ((Def2.ex_of_def3 ((Def3.of_def2_12 defFn1_L_M).and (Def3.of_def2_02 Def2.mem))).iff_of_equiv
        fun x α => ⟨fun ⟨A, hA, hxA⟩ => hA ▸ hxA, fun h => ⟨levelM α, rfl, h⟩⟩)
  exact Def1.ex_of_def2 h2

lemma InL_trans {x y : M} (hx : InL x) (hyx : y ∈ₘ x) : InL y := by
  obtain ⟨α, hα, hxα⟩ := hx
  exact ⟨α, hα, L_M_isTransitive hα x hxα y hyx⟩

lemma InL_of_ord {α : M} (hα : IsOrdinalM α) : InL α :=
  ⟨succOrdM α, isOrdinalM_succ hα, ord_mem_L_M_succ hα⟩

lemma def2_mem_L_M : Def2 M (fun x α => x ∈ₘ levelM α) :=
  (Def2.ex_of_def3 ((Def3.of_def2_12 defFn1_L_M).and (Def3.of_def2_02 Def2.mem))).iff_of_equiv
    fun _ α => ⟨fun ⟨_, hA, hxA⟩ => hA ▸ hxA, fun h => ⟨levelM α, rfl, h⟩⟩

/-- The canonical birth ordinal `birthL x`: least ordinal `α` with `x ∈ₘ levelM α`. -/
noncomputable def birthL (x : M) : M :=
  ordMinM (fun x α => x ∈ₘ levelM α) def2_mem_L_M x

lemma birthL_spec {x : M} (hx : InL x) :
    IsOrdinalM (birthL x) ∧ x ∈ₘ levelM (birthL x) :=
  let h := ordMinM_spec def2_mem_L_M hx
  ⟨h.1, h.2.1⟩

lemma defFn1_birthL : DefFn1 M (birthL (M := M)) :=
  defFn1_ordMinM def2_mem_L_M

/-- Gödel's constructible inner model `LModel M := {x : M // InL x}`. -/
abbrev LModel (M : Type*) [ZFCLanguage.Structure M] [M ⊨ ZFC] : Type _ :=
  {x : M // InL x}

instance instLModelStructure : ZFCLanguage.Structure (LModel M) :=
  subStructure (InL (M := M))

lemma LModel_mem_iff (x y : LModel M) : x ∈ₘ y ↔ x.val ∈ₘ y.val := Iff.rfl

/-! ### 3. Lévy Reflection Theorem for `levelM` -/

lemma def2_reflectWitRel {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    Def2 M (fun t γ => ∃ y : M, y ∈ₘ levelM γ ∧
      ¬ realizeInP InL φ (Fin.snoc (tupleToFin t) y)) := by
  have hreal : Def2 M (fun t y => realizeInP InL φ (Fin.snoc (tupleToFin t) y)) := by
    let vec : ∀ k : ℕ, M → M → Fin (k + 2) → M := fun _ t y i =>
      match i.val with
      | 0 => t
      | 1 => y
      | j + 2 => t ⬝ₘ natToM M j
    suffices ∀ (k : ℕ) (Q : (Fin (k + 2) → M) → Prop),
        Definable M Q → Def2 M (fun t y => Q (vec k t y)) by
      let g : Fin (n + 1) → Fin (n + 2) :=
        Fin.snoc (α := fun _ => Fin (n + 2)) (fun i : Fin n => (⟨i.val + 2, by omega⟩ : Fin (n
          + 2))) 1
      have hQ : Definable M (fun ws : Fin (n + 2) → M =>
          realizeInP InL φ (Fin.snoc (α := fun _ => M) (fun i : Fin n => ws ⟨i.val + 2, by omega⟩)
            (ws 1))) :=
        (Definable.reindex (g := g) (def_realizeInP def1_InL φ)).iff_of_equiv fun ws => by
          have heq : ws ∘ g = Fin.snoc (α := fun _ => M) (fun i : Fin n => ws ⟨i.val + 2, by omega⟩)
            (ws 1) := by
            funext i; cases i using Fin.lastCases <;> simp [g]
          rw [heq]
      exact (this n _ hQ).iff_of_equiv fun t y => by
        have heq : Fin.snoc (α := fun _ => M) (fun i : Fin n => vec n t y ⟨i.val + 2, by omega⟩)
          (vec n t y 1) =
            Fin.snoc (α := fun _ => M) (tupleToFin t) y := by
          funext i; cases i using Fin.lastCases <;> simp [vec, tupleToFin]
        rw [heq]
    intro k
    induction k with
    | zero =>
      intro Q hQ
      exact hQ.iff_of_equiv fun xs => by
        have heq : xs = vec 0 (xs 0) (xs 1) := by
          funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        conv_lhs => rw [heq]
    | succ k ih =>
      intro Q hQ
      have hstep := Definable.subst_last_app (natToM M k) hQ
      exact (ih _ hstep).iff_of_equiv fun t y => by
        have heq : Fin.snoc (vec k t y) (vec k t y 0 ⬝ₘ natToM M k) = vec (k + 1) t y := by
          funext i
          cases i using Fin.lastCases with
          | last => simp [vec]
          | cast j =>
            simp only [Fin.snoc_castSucc]
            match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨r + 2, _⟩ => rfl
        rw [heq]
  exact Def2.ex_of_def3 ((Def3.of_def2_12 def2_mem_L_M.swap).and (Def3.of_def2_02 hreal.not))

/-- For a single `φ : BoundedFormula Empty (n + 1)`, given an ordinal `α`, compute a strict
upper bound `reflectStep φ α > α` containing witnesses in `InL` for every failing `∀' φ`
on `n`-tuples from `levelM α`. -/
noncomputable def reflectStep {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) (α : M) : M :=
  succOrdM (α ∪ₘ sUnionM (imageM (funsM (natToM M n) (levelM α)) (defFn1_ordMinM (def2_reflectWitRel
    φ))))

lemma defFn1_reflectStep {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) :
    DefFn1 M (reflectStep (M := M) φ) := by
  have himg : ∀ {g : M → M} (hg : DefFn1 M g), DefFn1 M (fun A => imageM A hg) := fun {g} hg => by
    have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ xs 0 ∧ g (xs 3) = xs 2) :=
      (Definable.mem 3 0).and (Definable.iff_of_equiv (fun xs => by simp)
        (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hg))
    have h3_rhs : Def3 M (fun A _ y => ∃ x, x ∈ₘ A ∧ g x = y) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3 : Def3 M (fun A W y => y ∈ₘ W ↔ ∃ x, x ∈ₘ A ∧ g x = y) :=
      (Def3.of_def2_12 Def2.mem.swap).iff h3_rhs
    exact (Def2.all_of_def3 h3).iff_of_equiv fun A W =>
      ⟨fun h => extM fun y => (mem_imageM hg).trans (h y).symm,
       fun h y => by rw [← h, mem_imageM]⟩
  have hfuns : DefFn1 M (fun α => funsM (natToM M n) (levelM α)) :=
    DefFn1.comp (f := levelM) defFn1_L_M (DefFn2.fix_left defFn2_funsM (natToM M n))
  have hsU : DefFn1 M (fun α => sUnionM (imageM (funsM (natToM M n) (levelM α))
      (defFn1_ordMinM (def2_reflectWitRel φ)))) :=
    DefFn1.comp (f := fun α => imageM (funsM (natToM M n) (levelM α)) (defFn1_ordMinM
      (def2_reflectWitRel φ)))
      (DefFn1.comp (f := fun α => funsM (natToM M n) (levelM α)) hfuns
        (himg (defFn1_ordMinM (def2_reflectWitRel φ))))
      defFn1_sUnionM
  have hid : DefFn1 M (fun α : M => α) := Def2.eq
  exact DefFn1.comp (f := fun α => α ∪ₘ sUnionM (imageM (funsM (natToM M n) (levelM α))
      (defFn1_ordMinM (def2_reflectWitRel φ))))
    (DefFn1.comp2 hid hsU defFn2_unionM) defFn1_succOrdM

lemma reflectStep_spec {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty (n + 1)) {α : M} (hα :
  IsOrdinalM α) :
    IsOrdinalM (reflectStep φ α) ∧ α ∈ₘ reflectStep φ α ∧
    ∀ xs : Fin n → M, (∀ i, xs i ∈ₘ levelM α) →
      (∃ y : M, InL y ∧ ¬ realizeInP InL φ (Fin.snoc xs y)) →
      ∃ y : M, y ∈ₘ levelM (reflectStep φ α) ∧ ¬ realizeInP InL φ (Fin.snoc xs y) := by
  set hR := def2_reflectWitRel (M := M) φ
  set W := imageM (funsM (natToM M n) (levelM α)) (defFn1_ordMinM hR)
  have hW_ord : ∀ γ : M, γ ∈ₘ W → IsOrdinalM γ := by
    intro γ hγ
    rcases (mem_imageM (defFn1_ordMinM hR)).mp hγ with ⟨t, _, rfl⟩
    dsimp only [ordMinM]
    split_ifs with hex
    · exact (Classical.choose_spec (ord_least (Def1.of_def2_left t hR) hex)).1
    · exact isOrdinalM_empty
  have hsU_ord : IsOrdinalM (sUnionM W) := isOrdinalM_sUnion hW_ord
  have hu_ord : IsOrdinalM (α ∪ₘ sUnionM W) := ord_union_isOrdinal hα hsU_ord
  have hstep_ord : IsOrdinalM (reflectStep φ α) := isOrdinalM_succ hu_ord
  have hα_lt : α ∈ₘ reflectStep φ α := by
    rcases ord_union_eq_max hα hsU_ord with heq | heq
    · change α ∈ₘ succOrdM (α ∪ₘ sUnionM W); rw [heq]; exact mem_succOrdM.mpr (Or.inl rfl)
    · change α ∈ₘ succOrdM (α ∪ₘ sUnionM W)
      have hsub : α ⊆ₘ sUnionM W := fun z hz => heq ▸ mem_unionM.mpr (Or.inl hz)
      rw [heq, mem_succOrdM]
      rcases (ord_sub_iff hα hsU_ord).mp hsub with hlt | hEq
      · exact Or.inr hlt
      · exact Or.inl hEq
  refine ⟨hstep_ord, hα_lt, fun xs hxs ⟨y₀, ⟨γ₀, hγ₀, hy₀γ⟩, hfail₀⟩ => ?_⟩
  set t := finToTuple xs
  have ht_mem : t ∈ₘ funsM (natToM M n) (levelM α) := mem_funsM.mpr (isFuncM_finToTuple hxs)
  have hex : ∃ γ : M, IsOrdinalM γ ∧ ∃ y : M, y ∈ₘ levelM γ ∧ ¬ realizeInP InL φ (Fin.snoc
    (tupleToFin t) y) :=
    ⟨γ₀, hγ₀, y₀, hy₀γ, by rw [tupleToFin_finToTuple hxs]; exact hfail₀⟩
  have hsp := ordMinM_spec hR hex
  set γ_min := ordMinM _ hR t
  have hγ_in_W : γ_min ∈ₘ W := (mem_imageM (defFn1_ordMinM hR)).mpr ⟨t, ht_mem, rfl⟩
  have hγ_le : γ_min ⊆ₘ reflectStep φ α := fun z hz =>
    mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inr (mem_sUnionM.mpr ⟨γ_min, hγ_in_W, hz⟩))))
  obtain ⟨y, hyL, hyFail⟩ := hsp.2.1
  rw [tupleToFin_finToTuple hxs] at hyFail
  exact ⟨y, L_M_mono hsp.1 hstep_ord hγ_le y hyL, hyFail⟩

/-- Combined reflection step for ALL universal subformulas of a formula `φ` (or finite list). -/
noncomputable def reflectListStep : List (Σ n : ℕ, ZFCLanguage.BoundedFormula Empty (n + 1)) → M → M
  | [], α => succOrdM α
  | ⟨_, φ⟩ :: l, α => reflectStep φ (reflectListStep l α)

lemma defFn1_reflectListStep (l : List (Σ n : ℕ, ZFCLanguage.BoundedFormula Empty (n + 1))) :
    DefFn1 M (reflectListStep (M := M) l) := by
  induction l with
  | nil => exact defFn1_succOrdM
  | cons hd tl ih => exact DefFn1.comp (f := reflectListStep tl) ih (defFn1_reflectStep hd.2)

lemma reflectListStep_spec (l : List (Σ n : ℕ, ZFCLanguage.BoundedFormula Empty (n + 1))) {α :
  M} (hα :
  IsOrdinalM α) :
    IsOrdinalM (reflectListStep l α) ∧ α ∈ₘ reflectListStep l α ∧
    ∀ p ∈ l, ∀ xs : Fin p.1 → M, (∀ i, xs i ∈ₘ levelM α) →
      (∃ y : M, InL y ∧ ¬ realizeInP InL p.2 (Fin.snoc xs y)) →
      ∃ y : M, y ∈ₘ levelM (reflectListStep l α) ∧ ¬ realizeInP InL p.2 (Fin.snoc xs y) := by
  induction l with
  | nil =>
    exact ⟨isOrdinalM_succ hα, mem_succOrdM.mpr (Or.inl rfl), fun _ h => (List.not_mem_nil h).elim⟩
  | cons hd tl ih =>
    rcases hd with ⟨n, φ⟩
    obtain ⟨htl_ord, hα_lt_tl, htl_wit⟩ := ih
    obtain ⟨hstep_ord, htl_lt_step, hφ_wit⟩ := reflectStep_spec φ htl_ord
    have hα_lt : α ∈ₘ reflectStep φ (reflectListStep tl α) :=
      ord_mem_trans hstep_ord hα_lt_tl htl_lt_step
    refine ⟨hstep_ord, hα_lt, fun p hp xs hxs hex => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hptl
    · exact hφ_wit xs (fun i => L_M_mono hα htl_ord (htl_ord.1 α hα_lt_tl) _ (hxs i)) hex
    · obtain ⟨y, hy_tl, hy_fail⟩ := htl_wit p hptl xs hxs hex
      exact ⟨y, L_M_mono htl_ord hstep_ord (hstep_ord.1 _ htl_lt_step) y hy_tl, hy_fail⟩

/-- Collect all universal subformulas `∀' ψ` of `φ` into a finite list. -/
def allSubformulas : ∀ {n : ℕ}, ZFCLanguage.BoundedFormula Empty n → List (Σ k : ℕ,
  ZFCLanguage.BoundedFormula
  Empty (k + 1))
  | _, .falsum => []
  | _, .equal _ _ => []
  | _, .rel _ _ => []
  | _, .imp φ ψ => allSubformulas φ ++ allSubformulas ψ
  | n, .all φ => ⟨n, φ⟩ :: allSubformulas φ

/-- **Lévy Reflection Theorem for `levelM`**: for any finite list `L` of `ZFCLanguage` formulas
(Wait: given
any list `l` of universal subformulas closed under subformulas) and any ordinal `α₀`, there exists
a limit ordinal `β > α₀` such that EVERY formula `φ` whose `allSubformulas φ ⊆ l` is absolute
between `levelM β` and `InL`! -/
theorem levy_reflection_L (l : List (Σ n : ℕ, ZFCLanguage.BoundedFormula Empty (n + 1)))
    {α₀ : M} (hα₀ : IsOrdinalM α₀) :
    ∃ β : M, IsLimitOrdM β ∧ α₀ ∈ₘ β ∧
      ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
        (∀ p ∈ allSubformulas φ, p ∈ l) →
        ∀ xs : Fin n → M, (∀ i, xs i ∈ₘ levelM β) →
        (realizeInM (levelM β) φ xs ↔ realizeInP InL φ xs) := by
  obtain ⟨F, hF_fn, hF_0, hF_succ⟩ := omega_rec α₀ (defFn1_reflectListStep l)
  -- Show by `omegaM_ind`: `F ⬝ₘ k` is an ordinal and `F ⬝ₘ k ∈ₘ F ⬝ₘ succOrdM k` for all `k ∈ₘ ωₘ`!
  have hF_ord : ∀ k : M, k ∈ₘ omegaM M → IsOrdinalM (F ⬝ₘ k) := by
    refine omegaM_ind (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) def1_isOrdinalM)
      (hF_0.symm ▸ hα₀) (fun k hk ih => ?_)
    rw [hF_succ k hk]; exact (reflectListStep_spec l ih).1
  have hF_lt_succ : ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ k) ∈ₘ (F ⬝ₘ succOrdM k) := fun k hk => by
    rw [hF_succ k hk]; exact (reflectListStep_spec l (hF_ord k hk)).2.1
  have hF_mono : ∀ k m : M, k ∈ₘ omegaM M → m ∈ₘ omegaM M → k ⊆ₘ m → (F ⬝ₘ k) ⊆ₘ (F ⬝ₘ m) := by
    intro k m hk hm
    have hP : Def1 M (fun n => k ⊆ₘ n → (F ⬝ₘ k) ⊆ₘ (F ⬝ₘ n)) :=
      (Def1.of_def2_left k def2_subM).imp
        (Def1.comp_fn (DefFn2.fix_left defFn2_appM F) (Def1.of_def2_left (F ⬝ₘ k) def2_subM))
    refine omegaM_ind hP (fun h0 => ?_) (fun n hn ih hsub => ?_) m hm
    · have hk0 : k = emptyM M := eq_emptyM_iff.mpr fun z hz => notMem_emptyM z (h0 z hz)
      rw [hk0]; exact subM_refl _
    · rcases (ord_sub_iff (isOrdinalM_mem omegaM_isOrdinal hk)
        (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hn))).mp hsub with hlt | heq
      · have hkn : k ⊆ₘ n := by
          rcases mem_succOrdM.mp hlt with rfl | hkn
          · exact subM_refl k
          · exact (isOrdinalM_mem omegaM_isOrdinal hn).1 k hkn
        exact subM_trans (ih hkn) ((hF_ord _ (mem_omegaM_succ hn)).1 _ (hF_lt_succ n hn))
      · rw [heq]; exact subM_refl _
  set β := sUnionM (ranM F)
  have hβ_ord : IsOrdinalM β := isOrdinalM_sUnion fun γ hγ => by
    rcases mem_ranM.mp hγ with ⟨k, hk⟩
    have hkω : k ∈ₘ omegaM M := (opairM_mem_prodM.mp (hF_fn.1 _ hk)).1
    exact (appM_eq_of_mem hF_fn hk) ▸ hF_ord k hkω
  have hF_lt_β : ∀ k : M, k ∈ₘ omegaM M → (F ⬝ₘ k) ∈ₘ β := fun k hk =>
    mem_sUnionM.mpr ⟨F ⬝ₘ succOrdM k, mem_ranM.mpr ⟨succOrdM k, opairM_appM_mem hF_fn
      (mem_omegaM_succ hk)⟩,
      hF_lt_succ k hk⟩
  have hα₀_lt_β : α₀ ∈ₘ β := hF_0 ▸ hF_lt_β (emptyM M) mem_omegaM_zero
  have hβ_lim : IsLimitOrdM β := by
    refine ⟨hβ_ord, ⟨α₀, hα₀_lt_β⟩, fun γ hγ => ?_⟩
    rcases mem_sUnionM.mp hγ with ⟨δ, hδ, hγδ⟩
    rcases mem_ranM.mp hδ with ⟨k, hk⟩
    have hkω : k ∈ₘ omegaM M := (opairM_mem_prodM.mp (hF_fn.1 _ hk)).1
    have hγFk : γ ∈ₘ (F ⬝ₘ k) := (appM_eq_of_mem hF_fn hk).symm ▸ hγδ
    exact ⟨F ⬝ₘ k, hF_lt_β k hkω, hγFk⟩
  -- Every finite tuple `xs : Fin n → levelM β` lies in `levelM (F ⬝ₘ k)` for some `k ∈ₘ ωₘ`!
  have htuple_stage : ∀ {n : ℕ} (xs : Fin n → M), (∀ i, xs i ∈ₘ levelM β) →
      ∃ k : M, k ∈ₘ omegaM M ∧ ∀ i, xs i ∈ₘ levelM (F ⬝ₘ k) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨emptyM M, mem_omegaM_zero, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro xs hxs
      obtain ⟨k₁, hk₁, h1⟩ := ih (Fin.init xs) (fun i => hxs i.castSucc)
      have hlast : xs (Fin.last n) ∈ₘ levelM β := hxs (Fin.last n)
      rw [L_M_limit hβ_lim, mem_sUnionM] at hlast
      rcases hlast with ⟨S, hS, hlastS⟩
      rcases (mem_imageM defFn1_L_M).mp hS with ⟨γ, hγβ, rfl⟩
      rcases mem_sUnionM.mp hγβ with ⟨δ, hδ, hγδ⟩
      rcases mem_ranM.mp hδ with ⟨k₂, hk₂⟩
      have hk₂ω : k₂ ∈ₘ omegaM M := (opairM_mem_prodM.mp (hF_fn.1 _ hk₂)).1
      have hγFk₂ : γ ∈ₘ (F ⬝ₘ k₂) := (appM_eq_of_mem hF_fn hk₂).symm ▸ hγδ
      set k := k₁ ∪ₘ k₂
      have hk : k ∈ₘ omegaM M := by
        rcases ord_union_eq_max (isOrdinalM_mem omegaM_isOrdinal hk₁)
          (isOrdinalM_mem omegaM_isOrdinal hk₂ω) with heq | heq
        · dsimp only [k]; rw [heq]; exact hk₁
        · dsimp only [k]; rw [heq]; exact hk₂ω
      refine ⟨k, hk, fun i => ?_⟩
      cases i using Fin.lastCases with
      | last =>
        have hle : γ ⊆ₘ (F ⬝ₘ k) := subM_trans ((hF_ord k₂ hk₂ω).1 γ hγFk₂)
          (hF_mono k₂ k hk₂ω hk (fun _ h => mem_unionM.mpr (Or.inr h)))
        exact L_M_mono (isOrdinalM_mem hβ_ord hγβ) (hF_ord k hk) hle _ hlastS
      | cast j =>
        exact L_M_mono (hF_ord k₁ hk₁) (hF_ord k hk)
          (hF_mono k₁ k hk₁ hk (fun _ h => mem_unionM.mpr (Or.inl h))) _ (h1 j)
  -- Now prove absoluteness by structural induction on `φ`!
  have habs : ∀ {n : ℕ} (φ : ZFCLanguage.BoundedFormula Empty n),
      (∀ p ∈ allSubformulas φ, p ∈ l) →
      ∀ xs : Fin n → M, (∀ i, xs i ∈ₘ levelM β) →
      (realizeInM (levelM β) φ xs ↔ realizeInP InL φ xs) := by
    intro n φ
    induction φ with
    | falsum => intro _ _ _; exact Iff.rfl
    | equal _ _ => intro _ _ _; exact Iff.rfl
    | rel r ts =>
      rename_i m
      match m with
      | 0 => exact PEmpty.elim r
      | 1 => exact PEmpty.elim r
      | 2 => intro _ _ _; exact Iff.rfl
      | _ + 3 => exact PEmpty.elim r
    | imp φ ψ ih₁ ih₂ =>
      intro hsub xs hxs
      exact imp_congr
        (ih₁ (fun p hp => hsub p (List.mem_append_left _ hp)) xs hxs)
        (ih₂ (fun p hp => hsub p (List.mem_append_right _ hp)) xs hxs)
    | all φ ih =>
      rename_i n'
      intro hsub xs hxs
      have hφ_in : ⟨n', φ⟩ ∈ l := hsub _ List.mem_cons_self
      have hsub' : ∀ p ∈ allSubformulas φ, p ∈ l := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
      simp only [realizeInM, realizeInP]
      constructor
      · intro hβ_all y hyL
        by_contra hfail
        obtain ⟨k, hk, hxs_k⟩ := htuple_stage xs hxs
        obtain ⟨y', hy'_succ, hy'_fail⟩ :=
          (reflectListStep_spec l (hF_ord k hk)).2.2 ⟨n', φ⟩ hφ_in xs hxs_k ⟨y, hyL, hfail⟩
        have hy'_β : y' ∈ₘ levelM β := by
          rw [← hF_succ k hk] at hy'_succ
          exact L_M_mono (hF_ord (succOrdM k) (mem_omegaM_succ hk)) hβ_ord
            (hβ_ord.1 _ (hF_lt_β (succOrdM k) (mem_omegaM_succ hk))) y' hy'_succ
        exact hy'_fail ((ih hsub' (Fin.snoc (α := fun _ => M) xs y') (snoc_mem hxs hy'_β)).mp
          (hβ_all y' hy'_β))
      · intro hL_all y hyβ
        exact (ih hsub' (Fin.snoc (α := fun _ => M) xs y) (snoc_mem hxs hyβ)).mpr
          (hL_all y ⟨β, hβ_ord, hyβ⟩)
  exact ⟨β, hβ_lim, hα₀_lt_β, habs⟩

/-! ### 4. All 9 ZF Axioms Hold in `LModel M` -/

lemma InL_empty : InL (emptyM M) :=
  ⟨succOrdM (emptyM M), isOrdinalM_succ isOrdinalM_empty, by
    rw [L_M_succ isOrdinalM_empty]
    exact mem_defPowM_empty _⟩

lemma InL_pair {a b : M} (ha : InL a) (hb : InL b) : InL (pairM a b) := by
  obtain ⟨α, hα, haα⟩ := ha
  obtain ⟨β, hβ, hbβ⟩ := hb
  set γ := α ∪ₘ β
  have hγ : IsOrdinalM γ := ord_union_isOrdinal hα hβ
  have haγ : a ∈ₘ levelM γ := L_M_mono hα hγ (fun _ h => mem_unionM.mpr (Or.inl h)) a haα
  have hbγ : b ∈ₘ levelM γ := L_M_mono hβ hγ (fun _ h => mem_unionM.mpr (Or.inr h)) b hbβ
  let φ : ZFCLanguage.BoundedFormula Empty 3 := eqF 0 1 ⊔ eqF 0 2
  obtain ⟨S, hS_def, hS_spec⟩ := mem_defPowM_of_realizeInM (levelM γ) φ ![a, b]
    (fun i => match i with | ⟨0, _⟩ => haγ | ⟨1, _⟩ => hbγ)
  have hS_eq : S = pairM a b := by
    apply extM; intro x
    rw [hS_spec x, mem_pairM]
    have hphi : realizeInM (levelM γ) φ (Fin.cons (α := fun _ => M) x ![a, b]) ↔ x = a ∨ x = b := by
      change ((x = a → False) → x = b) ↔ x = a ∨ x = b
      tauto
    rw [hphi]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ haγ) (· ▸ hbγ), h⟩⟩
  exact ⟨succOrdM γ, isOrdinalM_succ hγ, by rw [L_M_succ hγ, ← hS_eq]; exact hS_def⟩

lemma InL_sUnion {a : M} (ha : InL a) : InL (sUnionM a) := by
  obtain ⟨α, hα, haα⟩ := ha
  let φ : ZFCLanguage.BoundedFormula Empty 2 := ∃' (memF z0 1 ⊓ memF 0 z0)
  obtain ⟨S, hS_def, hS_spec⟩ := mem_defPowM_of_realizeInM (levelM α) φ ![a]
    (fun i => match i with | ⟨0, _⟩ => haα)
  have hS_eq : S = sUnionM a := by
    apply extM; intro x
    rw [hS_spec x, mem_sUnionM]
    have hphi : realizeInM (levelM α) φ (Fin.cons (α := fun _ => M) x ![a]) ↔
        ∃ y : M, y ∈ₘ levelM α ∧ y ∈ₘ a ∧ x ∈ₘ y := by
      change ((∀ y : M, y ∈ₘ levelM α → ((y ∈ₘ a → (x ∈ₘ y → False)) → False) → False) → False) ↔ _
      constructor
      · intro h; by_contra hnot; push Not at hnot
        exact h fun y hy h1 => h1 fun hya hxy => hnot y hy hya hxy
      · rintro ⟨y, hy, hya, hxy⟩ h
        exact h y hy fun h1 => h1 hya hxy
    rw [hphi]
    exact ⟨fun ⟨_, y, _, hya, hxy⟩ => ⟨y, hya, hxy⟩,
           fun ⟨y, hya, hxy⟩ => ⟨L_M_isTransitive hα y (L_M_isTransitive hα a haα y hya) x hxy,
             y, L_M_isTransitive hα a haα y hya, hya, hxy⟩⟩
  exact ⟨succOrdM α, isOrdinalM_succ hα, by rw [L_M_succ hα, ← hS_eq]; exact hS_def⟩

lemma InL_powerset_L {a : M} (ha : InL a) :
    ∃ P : M, InL P ∧ ∀ y : M, y ∈ₘ P ↔ InL y ∧ y ⊆ₘ a := by
  set PL := sepM (powersetM a) def1_InL
  set B := imageM PL defFn1_birthL
  have hB_ord : ∀ γ : M, γ ∈ₘ B → IsOrdinalM γ := by
    intro γ hγ
    rcases (mem_imageM defFn1_birthL).mp hγ with ⟨y, hyPL, rfl⟩
    exact (birthL_spec ((mem_sepM def1_InL).mp hyPL).2).1
  obtain ⟨α₀, hα₀, haα₀⟩ := ha
  set β := succOrdM (α₀ ∪ₘ sUnionM B)
  have hβ : IsOrdinalM β := isOrdinalM_succ (ord_union_isOrdinal hα₀ (isOrdinalM_sUnion hB_ord))
  have haβ : a ∈ₘ levelM β :=
    L_M_mono hα₀ hβ (fun z hz => mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inl hz)))) a haα₀
  have hPL_sub : PL ⊆ₘ levelM β := by
    intro y hyPL
    have hyL : InL y := ((mem_sepM def1_InL).mp hyPL).2
    have hby := birthL_spec hyL
    have hby_le : birthL y ⊆ₘ β := fun z hz =>
      mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inr
        (mem_sUnionM.mpr ⟨birthL y, (mem_imageM defFn1_birthL).mpr ⟨y, hyPL, rfl⟩, hz⟩))))
    exact L_M_mono hby.1 hβ hby_le y hby.2
  let φ : ZFCLanguage.BoundedFormula Empty 2 := ∀' (memF z0 0 ⟹ memF z0 1)
  obtain ⟨S, hS_def, hS_spec⟩ := mem_defPowM_of_realizeInM (levelM β) φ ![a]
    (fun i => match i with | ⟨0, _⟩ => haβ)
  refine ⟨S, ⟨succOrdM β, isOrdinalM_succ hβ, by rw [L_M_succ hβ]; exact hS_def⟩, fun y => ?_⟩
  rw [hS_spec y]
  have hphi : realizeInM (levelM β) φ (Fin.cons (α := fun _ => M) y ![a]) ↔
      ∀ z : M, z ∈ₘ levelM β → z ∈ₘ y → z ∈ₘ a := Iff.rfl
  rw [hphi]
  constructor
  · rintro ⟨hyβ, hsub⟩
    exact ⟨⟨β, hβ, hyβ⟩, fun z hz => hsub z (L_M_isTransitive hβ y hyβ z hz) hz⟩
  · rintro ⟨hyL, hya⟩
    have hyPL : y ∈ₘ PL := (mem_sepM def1_InL).mpr ⟨mem_powersetM.mpr hya, hyL⟩
    exact ⟨hPL_sub y hyPL, fun z _ hzy => hya z hzy⟩

/-- Every `ZFCLanguage.Formula (Fin k)` translates to an equivalent `BoundedFormula Empty k` on
`LModel
  M`. -/
lemma formula_to_bounded_LModel {k : ℕ} (φ : ZFCLanguage.Formula (Fin k)) (xs : Fin k → LModel M) :
    φ.Realize xs ↔ realizeInP InL (substVars id φ) (fun i => (xs i).val) := by
  have h1 : (substVars id φ).Realize Empty.elim xs ↔ φ.Realize xs := by
    simp [Function.comp_id]
  exact h1.symm.trans (realize_subStructure InL (substVars id φ) xs)

lemma InL_tuple_bound : ∀ {k : ℕ} (xs : Fin k → LModel M),
    ∃ α : M, IsOrdinalM α ∧ ∀ i : Fin k, (xs i).val ∈ₘ levelM α
  | 0, _ => ⟨emptyM M, isOrdinalM_empty, fun i => Fin.elim0 i⟩
  | k + 1, xs => by
      obtain ⟨α₁, hα₁, h1⟩ := InL_tuple_bound (Fin.init xs)
      obtain ⟨α₂, hα₂, h2⟩ := (xs (Fin.last k)).property
      refine ⟨α₁ ∪ₘ α₂, ord_union_isOrdinal hα₁ hα₂, fun i => ?_⟩
      cases i using Fin.lastCases with
      | last => exact L_M_mono hα₂ (ord_union_isOrdinal hα₁ hα₂) (fun _ h => mem_unionM.mpr
        (Or.inr h)) _ h2
      | cast j => exact L_M_mono hα₁ (ord_union_isOrdinal hα₁ hα₂) (fun _ h => mem_unionM.mpr
        (Or.inl h)) _ (h1 j)

/-- All 9 axioms of ZF hold in `LModel M`. -/
lemma LModel_models_axExt : LModel M ⊨ axExt := by
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff, Subtype.ext_iff]
  intro x y ⟨h1, h2⟩
  exact extM fun z =>
    ⟨fun hzx => h1 ⟨z, InL_trans x.property hzx⟩ hzx,
      fun hzy => h2 ⟨z, InL_trans y.property hzy⟩ hzy⟩

lemma LModel_models_axEmpty : LModel M ⊨ axEmpty := by
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, z0, Fin.snoc_last, LModel_mem_iff]
  exact ⟨⟨emptyM M, InL_empty⟩, fun a => notMem_emptyM a.val⟩

lemma LModel_models_axPair : LModel M ⊨ axPair := by
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc,
    LModel_mem_iff]
  intro a b
  exact ⟨⟨pairM a.val b.val, InL_pair a.property b.property⟩,
    fun z => mem_pairM.trans (by simp [Subtype.ext_iff])⟩

lemma LModel_models_axUnion : LModel M ⊨ axUnion := by
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_bexF, realize_memF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro a
  refine ⟨⟨sUnionM a.val, InL_sUnion a.property⟩, fun z => ?_⟩
  rw [mem_sUnionM]
  exact ⟨fun ⟨y, hya, hzy⟩ => ⟨⟨y, InL_trans a.property hya⟩, hya, hzy⟩,
         fun ⟨y, hya, hzy⟩ => ⟨y.val, hya, hzy⟩⟩

lemma LModel_models_axPower : LModel M ⊨ axPower := by
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_subF, realize_memF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro a
  obtain ⟨P, hPL, hP_spec⟩ := InL_powerset_L a.property
  refine ⟨⟨P, hPL⟩, fun y => (hP_spec y.val).trans ?_⟩
  exact ⟨fun ⟨_, hsub⟩ z hzy => hsub z.val hzy,
         fun hsub => ⟨y.property, fun z hzy => hsub ⟨z, InL_trans y.property hzy⟩ hzy⟩⟩

lemma LModel_models_axInf : LModel M ⊨ axInf := by
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  refine ⟨⟨omegaM M, InL_of_ord omegaM_isOrdinal⟩,
    ⟨⟨emptyM M, InL_empty⟩, fun a => notMem_emptyM a.val, mem_omegaM_zero⟩, fun x hx => ?_⟩
  refine ⟨⟨succOrdM x.val, InL_of_ord (isOrdinalM_succ (isOrdinalM_mem omegaM_isOrdinal hx))⟩,
    fun z => mem_succOrdM.trans (by simp [Subtype.ext_iff, or_comm]), mem_omegaM_succ hx⟩

lemma LModel_models_axReg : LModel M ⊨ axReg := by
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_bexF, realize_memF, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro x ⟨a, hax⟩
  obtain ⟨y, hyx, hdisj⟩ := regM ⟨a.val, hax⟩
  exact ⟨⟨y, InL_trans x.property hyx⟩, hyx, fun z hzy hzx => hdisj z.val hzy hzx⟩

lemma snoc_val {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) f a i = if h : i.val < n then f ⟨i.val, h⟩ else a := by
  cases i using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast j => simp [Fin.snoc_castSucc, j.isLt]

lemma cons_val {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (i : Fin (n + 1)) :
    Fin.cons (α := fun _ => α) a f i = if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩ := by
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Separation schema holds in `LModel M` via Lévy Reflection (`levy_reflection_L`)! -/
lemma LModel_models_axSep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 1))) :
    LModel M ⊨ axSep n φ := by
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro ps A
  let gMap : Fin (n + 1) → Fin (n + 2) := fun i =>
    if h : i.val < n then ⟨i.val + 2, by omega⟩ else 0
  let φ' : ZFCLanguage.BoundedFormula Empty (n + 2) := memF 0 1 ⊓ substVars gMap φ
  let params : Fin (n + 1) → LModel M := Fin.cons (α := fun _ => LModel M) A ps
  obtain ⟨α₀, hα₀, hparams⟩ := InL_tuple_bound params
  obtain ⟨β, hβ_lim, hα₀β, hrefl⟩ := levy_reflection_L (allSubformulas φ') hα₀
  have hparams_β : ∀ i : Fin (n + 1), (params i).val ∈ₘ levelM β := fun i =>
    L_M_mono hα₀ hβ_lim.1 (hβ_lim.1.1 α₀ hα₀β) _ (hparams i)
  obtain ⟨B, hB_def, hB_spec⟩ := mem_defPowM_of_realizeInM (levelM β) φ' (fun i => (params i).val)
    hparams_β
  let B' : LModel M := ⟨B, succOrdM β, isOrdinalM_succ hβ_lim.1, by rw [L_M_succ hβ_lim.1]; exact
    hB_def⟩
  refine ⟨B', fun x => ?_⟩
  rw [hB_spec x.val]
  have hcomp_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B') x ∘
      fun i : Fin (n + 1) => if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 3)) else ⟨n + 2,
        by omega⟩) =
      Fin.snoc (α := fun _ => LModel M) ps x := by
    funext i; dsimp only [Function.comp]
    by_cases h : i.val < n <;> simp [h, snoc_val, show i.val < n + 2 by omega, show i.val < n
      + 1 by omega]
  rw [hcomp_eq]
  have hφ_iff : (x.val ∈ₘ A.val ∧ φ.Realize (Fin.snoc (α := fun _ => LModel M) ps x)) ↔
      realizeInP InL φ' (Fin.cons (α := fun _ => M) x.val (fun i => (params i).val)) := by
    have h1 : φ'.Realize Empty.elim (Fin.cons (α := fun _ => LModel M) x params) ↔
        realizeInP InL φ' (Fin.cons (α := fun _ => M) x.val (fun i => (params i).val)) := by
      have h := realize_subStructure InL φ' (Fin.cons (α := fun _ => LModel M) x params)
      have heq_fn : (fun i => (Fin.cons (α := fun _ => LModel M) x params i).val) =
          Fin.cons (α := fun _ => M) x.val (fun i => (params i).val) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [heq_fn] at h
    rw [← h1]
    simp only [φ', BoundedFormula.realize_inf, realize_memF, realize_substVars, LModel_mem_iff]
    refine and_congr Iff.rfl ?_
    have heq2 : (Fin.cons (α := fun _ => LModel M) x params ∘ gMap) =
        Fin.snoc (α := fun _ => LModel M) ps x := by
      funext i; dsimp only [Function.comp, gMap, params]
      by_cases h : i.val < n <;> simp [h, snoc_val, cons_val]
    rw [heq2]
  constructor
  · rintro ⟨hxβ, hrealβ⟩
    have hcons_β : ∀ i : Fin (n + 2),
        Fin.cons (α := fun _ => M) x.val (fun i => (params i).val) i ∈ₘ levelM β :=
      Fin.cases hxβ hparams_β
    exact hφ_iff.mpr ((hrefl φ' (fun _ h => h) _ hcons_β).mp hrealβ)
  · rintro ⟨hxA, hφx⟩
    have hxβ : x.val ∈ₘ levelM β := L_M_isTransitive hβ_lim.1 A.val (hparams_β 0) x.val hxA
    have hcons_β : ∀ i : Fin (n + 2),
        Fin.cons (α := fun _ => M) x.val (fun i => (params i).val) i ∈ₘ levelM β :=
      Fin.cases hxβ hparams_β
    exact ⟨hxβ, (hrefl φ' (fun _ h => h) _ hcons_β).mpr (hφ_iff.mp ⟨hxA, hφx⟩)⟩

omit hM in
private theorem definable_fix_middle :
    ∀ {k : ℕ} (Q : (Fin (k + 2) → M) → Prop) (cs : Fin k → M),
        Definable M Q → Def2 M (fun x y => Q (Fin.snoc (α := fun _ => M) (Fin.cons (α :=
          fun _ => M) y cs) x)) := by
  intro k
  induction k with
  | zero =>
    intro Q cs hQ
    exact (Definable.reindex (g := ![1, 0]) hQ).iff_of_equiv fun xs => by
      suffices (xs ∘ ![1, 0]) = Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M)
        (xs 1) cs) (xs 0) by
        rw [this]
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | succ k ih =>
    intro Q cs hQ
    let perm : Fin (k + 3) → Fin (k + 3) := fun i =>
      if h0 : i.val = 0 then 0
      else if hlast : i.val = k + 2 then ⟨k + 1, by omega⟩
      else if hpen : i.val = k + 1 then Fin.last (k + 2)
      else ⟨i.val, by omega⟩
    have hQ' : Definable M (fun ws : Fin (k + 2) → M =>
        Q (Fin.snoc (α := fun _ => M)
          (Fin.cons (α := fun _ => M) (ws 0)
            (Fin.snoc (α := fun _ => M) (fun i : Fin k => ws ⟨i.val + 1, by omega⟩) (cs
              (Fin.last k))))
          (ws (Fin.last (k + 1))))) :=
      (Definable.fix_last (cs (Fin.last k)) (Definable.reindex (g := perm) hQ)).iff_of_equiv
        fun ws => by
        suffices (Fin.snoc (α := fun _ => M) ws (cs (Fin.last k)) ∘ perm) =
            Fin.snoc (α := fun _ => M)
              (Fin.cons (α := fun _ => M) (ws 0)
                (Fin.snoc (α := fun _ => M) (fun i : Fin k => ws ⟨i.val + 1, by omega⟩) (cs
                  (Fin.last k))))
              (ws (Fin.last (k + 1))) by rw [this]
        funext i; dsimp only [Function.comp, perm]
        split_ifs with h0 hlast hpen
        · simp [snoc_val, cons_val, h0]
        · simp [snoc_val, hlast]; rfl
        · simp [snoc_val, cons_val, hpen, show k + 1 < k + 2 by omega]
        · have hlt : i.val < k + 1 := by omega
          have hpos : 0 < i.val := by omega
          simp only [Fin.eta, snoc_val, show i.val < k + 2 by omega, ↓reduceDIte,
            cons_val, h0, show i.val - 1 < k by omega]
          congr 1; ext; simp; omega
    exact (ih _ (Fin.init cs) hQ').iff_of_equiv fun x y => by
      have heq : Fin.snoc (α := fun _ => M)
          (fun i : Fin k => Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y
            (Fin.init cs)) x ⟨i.val + 1, by omega⟩)
          (cs (Fin.last k)) = cs := by
        funext i; cases i using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [snoc_val, cons_val, j.isLt]; rfl
      have h0 : Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y (Fin.init cs)) x 0 =
        y := by
        simp [snoc_val, cons_val]
      have hl : Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y (Fin.init cs)) x
        (Fin.last (k + 1)) = x :=
        Fin.snoc_last _ _
      rw [h0, hl, heq]

/-- Replacement schema holds in `LModel M` via Replacement in `M` + Lévy Reflection! -/
lemma LModel_models_axRep (n : ℕ) (φ : ZFCLanguage.Formula (Fin (n + 2))) :
    LModel M ⊨ axRep n φ := by
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc, LModel_mem_iff]
  intro ps A hfunc
  have hfunc' : ∀ x : LModel M, x.val ∈ₘ A.val → ∀ y z : LModel M,
      φ.Realize (Fin.snoc (Fin.snoc ps x) y) → φ.Realize (Fin.snoc (Fin.snoc ps x) z) → y.val =
        z.val := by
    intro x hxA y z hxy hxz
    have heq_yz : y = z := hfunc x hxA y z ⟨?_, ?_⟩
    · exact congrArg Subtype.val heq_yz
    · convert hxy using 1
      funext i; dsimp only [Function.comp]
      split_ifs with h1 h2
      · simp [snoc_val, h1, show i.val < n + 3 by omega, show i.val < n + 2 by omega, show i.val < n
        + 1 by omega]
      · simp [snoc_val, h2, show n + 1 < n + 3 by omega, show n + 1 < n + 2 by omega, show n < n
        + 1 by omega]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, hi]
    · convert hxz using 1
      funext i; dsimp only [Function.comp]
      split_ifs with h1 h2
      · simp [snoc_val, h1, show i.val < n + 3 by omega, show i.val < n + 2 by omega, show i.val < n
        + 1 by omega]
      · simp [snoc_val, h2, show n + 1 < n + 3 by omega, show n + 1 < n + 2 by omega, show n < n
        + 1 by omega]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, hi]
  let gMap : Fin (n + 2) → Fin (n + 3) := fun i =>
    if h1 : i.val < n then ⟨i.val + 2, by omega⟩
    else if h2 : i.val = n then Fin.last (n + 2)
    else 0
  let ψ : ZFCLanguage.BoundedFormula Empty (n + 3) := memF (Fin.last (n + 2)) 1 ⊓ substVars gMap φ
  let φ_img : ZFCLanguage.BoundedFormula Empty (n + 2) := ∃' ψ
  let R_M : M → M → Prop := fun x y =>
    InL x ∧ InL y ∧ realizeInP InL (substVars gMap φ)
      (Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y (Fin.cons (α := fun _ => M) A.val
        (fun i => (ps i).val))) x)
  have hR_def : Def2 M R_M := by
    have hbase := def_realizeInP (M := M) def1_InL (substVars gMap φ)
    exact (Def2.of_def1_left def1_InL).and
      ((Def2.of_def1_right def1_InL).and
        (definable_fix_middle _ (Fin.cons (α := fun _ => M) A.val (fun i => (ps i).val)) hbase))
  have hR_equiv : ∀ (x y : LModel M), R_M x.val y.val ↔ φ.Realize (Fin.snoc (Fin.snoc ps x) y) := by
    intro x y
    dsimp only [R_M]
    simp only [x.property, y.property, true_and]
    have h1 : (substVars gMap φ).Realize Empty.elim
        (Fin.snoc (α := fun _ => LModel M) (Fin.cons (α := fun _ => LModel M) y (Fin.cons (α :=
          fun _ => LModel M) A ps)) x) ↔
        realizeInP InL (substVars gMap φ)
          (Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y.val (Fin.cons (α :=
            fun _ => M) A.val (fun i => (ps i).val))) x.val) := by
      have h := realize_subStructure InL (substVars gMap φ)
        (Fin.snoc (α := fun _ => LModel M) (Fin.cons (α := fun _ => LModel M) y (Fin.cons (α :=
          fun _ => LModel M) A ps)) x)
      have heq_fn : (fun i => (Fin.snoc (α := fun _ => LModel M)
          (Fin.cons (α := fun _ => LModel M) y (Fin.cons (α := fun _ => LModel M) A ps)) x i).val) =
          Fin.snoc (α := fun _ => M) (Fin.cons (α := fun _ => M) y.val (Fin.cons (α :=
            fun _ => M) A.val (fun i => (ps i).val))) x.val := by
        funext i; by_cases h1 : i.val < n + 2 <;> simp [snoc_val, cons_val, h1]
        split_ifs <;> rfl
      rwa [heq_fn] at h
    rw [← h1, realize_substVars]
    have heq2 : (Fin.snoc (α := fun _ => LModel M)
        (Fin.cons (α := fun _ => LModel M) y (Fin.cons (α := fun _ => LModel M) A ps)) x ∘ gMap) =
        Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M) ps x) y := by
      funext i; dsimp only [Function.comp, gMap]
      split_ifs with h1 h2
      · simp [snoc_val, cons_val, h1, show i.val < n + 1 by omega]
      · simp [snoc_val, h2]
      · have hi : i.val = n + 1 := by omega
        simp [snoc_val, cons_val, hi]
    rw [heq2]
  have hR_func : ∀ x : M, x ∈ₘ A.val → ∀ y₁ y₂ : M, R_M x y₁ → R_M x y₂ → y₁ = y₂ := by
    intro x hxA y₁ y₂ h1 h2
    exact hfunc' ⟨x, h1.1⟩ hxA ⟨y₁, h1.2.1⟩ ⟨y₂, h2.2.1⟩
      ((hR_equiv ⟨x, h1.1⟩ ⟨y₁, h1.2.1⟩).mp h1) ((hR_equiv ⟨x, h1.1⟩ ⟨y₂, h2.2.1⟩).mp h2)
  set Img := repM A.val hR_def hR_func
  set BOrds := imageM Img defFn1_birthL
  have hBOrds_ord : ∀ γ : M, γ ∈ₘ BOrds → IsOrdinalM γ := by
    intro γ hγ
    rcases (mem_imageM defFn1_birthL).mp hγ with ⟨y, hyImg, rfl⟩
    rcases (mem_repM hR_def hR_func).mp hyImg with ⟨_, _, hRxy⟩
    exact (birthL_spec hRxy.2.1).1
  let params : Fin (n + 1) → LModel M := Fin.cons (α := fun _ => LModel M) A ps
  obtain ⟨α₀, hα₀, hparams⟩ := InL_tuple_bound params
  set α₁ := succOrdM (α₀ ∪ₘ sUnionM BOrds)
  have hα₁ : IsOrdinalM α₁ := isOrdinalM_succ (ord_union_isOrdinal hα₀ (isOrdinalM_sUnion
    hBOrds_ord))
  obtain ⟨β, hβ_lim, hα₁β, hrefl⟩ := levy_reflection_L (allSubformulas φ_img) hα₁
  have hparams_β : ∀ i : Fin (n + 1), (params i).val ∈ₘ levelM β := fun i =>
    L_M_mono hα₀ hβ_lim.1 (subM_trans (fun z hz => mem_succOrdM.mpr (Or.inr (mem_unionM.mpr
      (Or.inl hz))))
      (hβ_lim.1.1 α₁ hα₁β)) _ (hparams i)
  have hImg_sub : Img ⊆ₘ levelM β := by
    intro y hyImg
    rcases (mem_repM hR_def hR_func).mp hyImg with ⟨x, hxA, hRxy⟩
    have hby := birthL_spec hRxy.2.1
    have hby_le : birthL y ⊆ₘ β := fun z hz =>
      hβ_lim.1.1 α₁ hα₁β z (mem_succOrdM.mpr (Or.inr (mem_unionM.mpr (Or.inr
        (mem_sUnionM.mpr ⟨birthL y, (mem_imageM defFn1_birthL).mpr ⟨y, hyImg, rfl⟩, hz⟩)))))
    exact L_M_mono hby.1 hβ_lim.1 hby_le y hby.2
  obtain ⟨B, hB_def, hB_spec⟩ :=
    mem_defPowM_of_realizeInM (levelM β) φ_img (fun i => (params i).val) hparams_β
  let B' : LModel M := ⟨B, succOrdM β, isOrdinalM_succ hβ_lim.1, by rw [L_M_succ hβ_lim.1]; exact
    hB_def⟩
  refine ⟨B', fun y => ?_⟩
  rw [hB_spec y.val]
  have himg_iff : (∃ x : LModel M, x.val ∈ₘ A.val ∧ φ.Realize (Fin.snoc (Fin.snoc ps x) y)) ↔
      realizeInP InL φ_img (Fin.cons (α := fun _ => M) y.val (fun i => (params i).val)) := by
    have h1 : φ_img.Realize Empty.elim (Fin.cons (α := fun _ => LModel M) y params) ↔
        realizeInP InL φ_img (Fin.cons (α := fun _ => M) y.val (fun i => (params i).val)) := by
      have h := realize_subStructure InL φ_img (Fin.cons (α := fun _ => LModel M) y params)
      have heq_fn : (fun i => (Fin.cons (α := fun _ => LModel M) y params i).val) =
          Fin.cons (α := fun _ => M) y.val (fun i => (params i).val) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [heq_fn] at h
    rw [← h1]
    simp only [φ_img, ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memF,
      realize_substVars, LModel_mem_iff]
    refine exists_congr fun x => and_congr ?_ ?_
    · simp [snoc_val, cons_val, params]
    · have heq2 : (Fin.snoc (α := fun _ => LModel M) (Fin.cons (α := fun _ => LModel M) y params)
      x ∘ gMap) =
          Fin.snoc (α := fun _ => LModel M) (Fin.snoc (α := fun _ => LModel M) ps x) y := by
        funext i; dsimp only [Function.comp, gMap, params]
        split_ifs with h1 h2
        · simp [snoc_val, cons_val, h1, show i.val < n + 1 by omega]
        · simp [snoc_val, h2]
        · have hi : i.val = n + 1 := by omega
          simp [snoc_val, cons_val, hi]
      rw [heq2]
  have hrhs_eq : (∃ a : LModel M, a.val ∈ₘ A.val ∧
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B') y) a ∘
        fun i : Fin (n + 2) =>
          if h : i.val < n then (⟨i.val, by omega⟩ : Fin (n + 4))
          else if h2 : i.val = n then ⟨n + 3, by omega⟩
          else ⟨n + 2, by omega⟩)) ↔
      ∃ x : LModel M, x.val ∈ₘ A.val ∧ φ.Realize (Fin.snoc (Fin.snoc ps x) y) := by
    refine exists_congr fun x => and_congr Iff.rfl ?_
    apply Iff.of_eq; congr 1
    funext i; dsimp only [Function.comp]
    split_ifs with h1 h2
    · simp [snoc_val, h1, show i.val < n + 3 by omega, show i.val < n + 2 by omega, show i.val < n
      + 1 by omega]
    · simp [snoc_val, h2]
    · have hi : i.val = n + 1 := by omega
      simp [snoc_val, hi]
  rw [hrhs_eq]
  constructor
  · rintro ⟨hyβ, hrealβ⟩
    have hcons_β : ∀ i : Fin (n + 2),
        Fin.cons (α := fun _ => M) y.val (fun i => (params i).val) i ∈ₘ levelM β :=
      Fin.cases hyβ hparams_β
    exact himg_iff.mpr ((hrefl φ_img (fun _ h => h) _ hcons_β).mp hrealβ)
  · rintro ⟨x, hxA, hφxy⟩
    have hyImg : y.val ∈ₘ Img := (mem_repM hR_def hR_func).mpr ⟨x.val, hxA, (hR_equiv x y).mpr hφxy⟩
    have hyβ : y.val ∈ₘ levelM β := hImg_sub y.val hyImg
    have hcons_β : ∀ i : Fin (n + 2),
        Fin.cons (α := fun _ => M) y.val (fun i => (params i).val) i ∈ₘ levelM β :=
      Fin.cases hyβ hparams_β
    exact ⟨hyβ, (hrefl φ_img (fun _ h => h) _ hcons_β).mpr (himg_iff.mp ⟨x, hxA, hφxy⟩)⟩

end Constructible
end Erdos1127
