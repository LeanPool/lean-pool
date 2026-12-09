/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.KunenSucc

/-!
# Internal Kunen Construction (`CH → E1127` inside any `N ⊨ ZFC`)

Inside any model `N ⊨ ZFC`, this module completes the transfinite `ω₁`-recursion
of Kunen's coloring construction for any complete ordered field `F` and any finite
positive dimension `dim ∈ₘ ω \ {0}`:

1. `limitStageM`: union of a coherent countable limit chain of stages is a valid stage
   extending every earlier stage.
2. `CH_imp_e1127DimM`: assuming `N ⊨ chSentence`, `ω₁`-recursion using `exists_baseStageM`,
   `exists_succStageM`, and `limitStageM` produces a countable coloring `c : F.R^dim → ω`
   with pairwise distinct distances inside every color class (`E1127DimM F dim`).
3. `CH_imp_models_E1127`: `(N ⊨ chSentence) → (N ⊨ erdos1127Sentence)`.
4. `LModel_models_E1127`: `LModel M ⊨ erdos1127Sentence`.
5. `erdos1127_consistent_pos`: `Consistent ZFC → Consistent (insert erdos1127Sentence ZFC)`.
6. `erdos1127_not_refutable`: `¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Internal

open ZFCLanguage Model Constructible

section InternalKunen

variable {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC]

/-! ### 1. Cardinal & Ordinal Helpers -/

lemma cardLeM_of_mem_succCardM_omega {α : N} (hα : α ∈ₘ succCardM (omegaM N)) :
    CardLeM α (omegaM N) := by
  have hsc := succCardM_spec (M := N) omegaM_isCardinal
  have hα_ord : IsOrdinalM α := isOrdinalM_mem hsc.1.1 hα
  have hc_le : cardM α ⊆ₘ α := by
    rcases ord_trichotomy (cardM_isCardinal α).1 hα_ord with hlt | heq | hgt
    · exact hα_ord.1 _ hlt
    · rw [heq]; exact subM_refl α
    · exact (not_cardLeM_of_ord_lt (cardM_isCardinal α) hgt
        (cardLeM_of_cardEqM (cardM_cardEq α))).elim
  have hc_lt : cardM α ∈ₘ succCardM (omegaM N) := by
    rcases ord_trichotomy (cardM_isCardinal α).1 hsc.1.1 with hlt | heq | hgt
    · exact hlt
    · exact (mem_irreflM α (hc_le α (heq ▸ hα))).elim
    · exact (mem_irreflM α (hc_le α ((cardM_isCardinal α).1.1 _ hgt α hα))).elim
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
    (cardLeM_of_subM (hsc.2.2.2 _ hc_lt (cardM_isCardinal α)))

lemma isLimitOrdM_zero_mem {α : N} (hα : IsLimitOrdM α) : emptyM N ∈ₘ α := by
  rcases hα.2.1 with ⟨a, ha⟩
  rcases ord_trichotomy isOrdinalM_empty (isOrdinalM_mem hα.1 ha) with hlt | heq | hgt
  · exact hα.1.1 a ha (emptyM N) hlt
  · exact heq ▸ ha
  · exact (notMem_emptyM a hgt).elim

lemma isLimitOrdM_succ_mem {α β : N} (hα : IsLimitOrdM α) (hβ : β ∈ₘ α) :
    succOrdM β ∈ₘ α := by
  rcases hα.2.2 β hβ with ⟨γ, hγα, hβγ⟩
  have hβ_ord : IsOrdinalM β := isOrdinalM_mem hα.1 hβ
  have hγ_ord : IsOrdinalM γ := isOrdinalM_mem hα.1 hγα
  rcases ord_trichotomy (isOrdinalM_succ hβ_ord) hγ_ord with hlt | heq | hgt
  · exact hα.1.1 γ hγα _ hlt
  · exact heq ▸ hγα
  · exact (mem_irreflM γ (ord_succ_le_of_lt hβ_ord hγ_ord hβγ γ hgt)).elim

/-! ### 2. Definable Limit Stage Operation -/

/-- Limit stage of a prefix function `f` whose values are stages `⟨K_β, c_β⟩`:
`limStageOf f = ⟨⋃_{β} K_β, ⋃_{β} c_β⟩`. -/
noncomputable def limStageOf (f : N) : N :=
  opairM (sUnionM (imageM (ranM f) defFn1_fstM)) (sUnionM (imageM (ranM f) defFn1_sndM))

lemma defFn1_limStageOf : DefFn1 N (limStageOf (N := N)) := by
  have hImg : ∀ {fn : N → N} (hfn : DefFn1 N fn), DefFn1 N (fun f => imageM (ranM f) hfn) := by
    intro fn hfn
    have hR : Def2 N (fun f A => ∀ y, y ∈ₘ A ↔ ∃ s, s ∈ₘ ranM f ∧ fn s = y) := by
      have h3 : Definable N (k := 3) (fun zs =>
          zs 2 ∈ₘ zs 1 ↔ ∃ s, s ∈ₘ ranM (zs 0) ∧ fn s = zs 2) := by
        have hEx : Definable N (k := 3) (fun zs => ∃ s, s ∈ₘ ranM (zs 0) ∧ fn s = zs 2) := by
          have h4 : Definable N (k := 4) (fun ws => ws 3 ∈ₘ ranM (ws 0) ∧ fn (ws 3) = ws 2) :=
            (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4))
              ((Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_ranM).and (Def3.of_def2_12
                Def2.mem))).iff_of_equiv
                fun f s => ⟨fun ⟨r, h1, h2⟩ => h1 ▸ h2, fun h => ⟨ranM f, rfl, h⟩⟩)).and
              (Definable.reindex (g := (![3, 2] : Fin 2 → Fin 4)) hfn)
          exact Definable.ex h4
        exact (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) Def2.mem).iff hEx
      exact (Definable.all h3).iff_of_equiv fun xs => by
        constructor
        · intro h y; exact h y
        · intro h y; exact h y
    exact hR.iff_of_equiv fun f A => by
      constructor
      · intro h; exact extM fun y => by rw [mem_imageM hfn]; exact (h y).symm
      · rintro rfl y; exact mem_imageM hfn
  have hFstU : DefFn1 N (fun f => sUnionM (imageM (ranM f) defFn1_fstM)) :=
    (hImg defFn1_fstM).comp defFn1_sUnionM
  have hSndU : DefFn1 N (fun f => sUnionM (imageM (ranM f) defFn1_sndM)) :=
    (hImg defFn1_sndM).comp defFn1_sUnionM
  have h4 : Definable N (k := 4) (fun zs =>
      sUnionM (imageM (ranM (zs 0)) defFn1_fstM) = zs 2 ∧
      sUnionM (imageM (ranM (zs 0)) defFn1_sndM) = zs 3 ∧ opairM (zs 2) (zs 3) = zs 1) :=
    (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hFstU).and
      ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hSndU).and
        (Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) defFn2_opairM))
  exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
    ⟨fun ⟨a, b, h1, h2, h3⟩ => by
      dsimp only [limStageOf]
      change sUnionM (imageM (ranM (xs 0)) defFn1_fstM) = a at h1
      change sUnionM (imageM (ranM (xs 0)) defFn1_sndM) = b at h2
      change opairM a b = xs 1 at h3
      rw [h1, h2]; exact h3,
     fun h => ⟨_, _, rfl, rfl, h⟩⟩

/-- **Limit Stage Lemma**: The union `limStageOf f` of a coherent countable limit chain
of valid stages is a valid stage extending every stage in the chain. -/
theorem limitStageM (F : CompleteOrderedFieldM N) {dim U α f : N}
    (hdim : dim ∈ₘ omegaM N)
    (hα_lim : IsLimitOrdM α) (hα_cnt : CardLeM α (omegaM N))
    (hf_fn : IsFuncM f α (StageAmbM F dim))
    (hf_stage : ∀ β : N, β ∈ₘ α → IsStageM F dim U (f ⬝ₘ β))
    (hf_ext : ∀ β γ : N, β ∈ₘ α → γ ∈ₘ α → β ⊆ₘ γ → StageExtendsM (f ⬝ₘ β) (f ⬝ₘ γ)) :
    IsStageM F dim U (limStageOf f) ∧
    ∀ β : N, β ∈ₘ α → StageExtendsM (f ⬝ₘ β) (limStageOf f) := by
  let Kset := imageM (ranM f) defFn1_fstM
  let cset := imageM (ranM f) defFn1_sndM
  let Klim := sUnionM Kset
  let clim := sUnionM cset
  have hran_iff : ∀ s : N, s ∈ₘ ranM f ↔ ∃ β : N, β ∈ₘ α ∧ (f ⬝ₘ β) = s := fun s => by
    rw [mem_ranM]
    constructor
    · rintro ⟨β, hβs⟩
      have hβα := (opairM_mem_prodM.mp (hf_fn.1 _ hβs)).1
      exact ⟨β, hβα, appM_eq_of_mem hf_fn hβs⟩
    · rintro ⟨β, hβα, rfl⟩
      exact ⟨β, opairM_appM_mem hf_fn hβα⟩
  have hKset_iff : ∀ A : N, A ∈ₘ Kset ↔ ∃ β : N, β ∈ₘ α ∧ fstM (f ⬝ₘ β) = A := fun A => by
    rw [mem_imageM defFn1_fstM]
    constructor
    · rintro ⟨s, hs, rfl⟩; rcases (hran_iff s).mp hs with ⟨β, hβα, rfl⟩; exact ⟨β, hβα, rfl⟩
    · rintro ⟨β, hβα, rfl⟩; exact ⟨f ⬝ₘ β, (hran_iff _).mpr ⟨β, hβα, rfl⟩, rfl⟩
  have hcset_iff : ∀ g : N, g ∈ₘ cset ↔ ∃ β : N, β ∈ₘ α ∧ sndM (f ⬝ₘ β) = g := fun g => by
    rw [mem_imageM defFn1_sndM]
    constructor
    · rintro ⟨s, hs, rfl⟩; rcases (hran_iff s).mp hs with ⟨β, hβα, rfl⟩; exact ⟨β, hβα, rfl⟩
    · rintro ⟨β, hβα, rfl⟩; exact ⟨f ⬝ₘ β, (hran_iff _).mpr ⟨β, hβα, rfl⟩, rfl⟩
  have hKlim_iff : ∀ x : N, x ∈ₘ Klim ↔ ∃ β : N, β ∈ₘ α ∧ x ∈ₘ fstM (f ⬝ₘ β) := fun x => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨A, hA, hxA⟩; rcases (hKset_iff A).mp hA with ⟨β, hβα, rfl⟩; exact ⟨β, hβα, hxA⟩
    · rintro ⟨β, hβα, hxβ⟩; exact ⟨fstM (f ⬝ₘ β), (hKset_iff _).mpr ⟨β, hβα, rfl⟩, hxβ⟩
  have hclim_iff : ∀ p : N, p ∈ₘ clim ↔ ∃ β : N, β ∈ₘ α ∧ p ∈ₘ sndM (f ⬝ₘ β) := fun p => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨g, hg, hpg⟩; rcases (hcset_iff g).mp hg with ⟨β, hβα, rfl⟩; exact ⟨β, hβα, hpg⟩
    · rintro ⟨β, hβα, hpβ⟩; exact ⟨sndM (f ⬝ₘ β), (hcset_iff _).mpr ⟨β, hβα, rfl⟩, hpβ⟩
  have hKset_ne : ∃ A : N, A ∈ₘ Kset :=
    ⟨fstM (f ⬝ₘ emptyM N), (hKset_iff _).mpr ⟨emptyM N, isLimitOrdM_zero_mem hα_lim, rfl⟩⟩
  have hord_comp : ∀ β γ : N, β ∈ₘ α → γ ∈ₘ α → β ⊆ₘ γ ∨ γ ⊆ₘ β := fun β γ hβ hγ => by
    rcases ord_trichotomy (isOrdinalM_mem hα_lim.1 hβ) (isOrdinalM_mem hα_lim.1 hγ) with hlt | rfl
      | hgt
    · exact Or.inl ((isOrdinalM_mem hα_lim.1 hγ).1 β hlt)
    · exact Or.inl (subM_refl β)
    · exact Or.inr ((isOrdinalM_mem hα_lim.1 hβ).1 γ hgt)
  have hKset_chain : ∀ A B : N, A ∈ₘ Kset → B ∈ₘ Kset → A ⊆ₘ B ∨ B ⊆ₘ A := fun A B hA hB => by
    rcases (hKset_iff A).mp hA with ⟨β, hβ, rfl⟩
    rcases (hKset_iff B).mp hB with ⟨γ, hγ, rfl⟩
    rcases hord_comp β γ hβ hγ with hle | hle
    · exact Or.inl (hf_ext β γ hβ hγ hle).1
    · exact Or.inr (hf_ext γ β hγ hβ hle).1
  have hKlim_euc : IsEuclidSubfieldM F Klim :=
    isEuclidSubfieldM_sUnion_chain F hKset_ne hKset_chain fun A hA => by
      rcases (hKset_iff A).mp hA with ⟨β, hβ, rfl⟩
      exact (hf_stage β hβ).2.1
  have hKlim_cnt : CardLeM Klim (omegaM N) := by
    have hran_cnt : CardLeM (ranM f) (omegaM N) :=
      cardLeM_trans (cardLeM_ran_of_isFuncM hf_fn) hα_cnt
    have hKset_cnt : CardLeM Kset (omegaM N) :=
      cardLeM_trans (cardLeM_imageM (ranM f) defFn1_fstM) hran_cnt
    exact cardLeM_sUnion omega_isInfCardinal hKset_cnt fun A hA => by
      rcases (hKset_iff A).mp hA with ⟨β, hβ, rfl⟩
      exact (hf_stage β hβ).2.2.1
  have hlift_vec : ∀ {β x : N}, β ∈ₘ α → x ∈ₘ funsM dim (fstM (f ⬝ₘ β)) → x ∈ₘ funsM dim Klim :=
    fun {β x} hβ hx => mem_funsM_of_subset_range
      (fun y hy => (hKlim_iff y).mpr ⟨β, hβ, hy⟩) hx
  have hreflect_vec : ∀ x : N, x ∈ₘ funsM dim Klim → ∃ β : N, β ∈ₘ α ∧ x ∈ₘ funsM dim (fstM
    (f ⬝ₘ β)) := fun x hx => by
    have hfn := mem_funsM.mp hx
    have hran_fin : IsFiniteM (ranM x) :=
      isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hfn) ⟨dim, hdim, cardEqM_refl dim⟩
    have hran_sub : ranM x ⊆ₘ Klim := fun y hy => by
      rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact (opairM_mem_prodM.mp (hfn.1 _ hiy)).2
    rcases finite_sub_chain_mem hKset_ne hKset_chain hran_fin hran_sub with ⟨A, hA, hsubA⟩
    rcases (hKset_iff A).mp hA with ⟨β, hβ, rfl⟩
    exact ⟨β, hβ, mem_funsM_of_ran_subset hx hsubA⟩
  have hclim_fn : IsFuncM clim (funsM dim Klim) (omegaM N) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases (hclim_iff p).mp hp with ⟨β, hβ, hpβ⟩
      rcases mem_prodM.mp ((hf_stage β hβ).2.2.2.1.1 p hpβ) with ⟨x, hx, k, hk, rfl⟩
      exact opairM_mem_prodM.mpr ⟨hlift_vec hβ hx, hk⟩
    · rcases hreflect_vec x hx with ⟨β, hβ, hxβ⟩
      have hfnβ := (hf_stage β hβ).2.2.2.1
      refine ⟨sndM (f ⬝ₘ β) ⬝ₘ x, appM_mem hfnβ hxβ,
        (hclim_iff _).mpr ⟨β, hβ, opairM_appM_mem hfnβ hxβ⟩, fun k' hk' => ?_⟩
      rcases (hclim_iff _).mp hk' with ⟨γ, hγ, hxk'⟩
      rcases hord_comp β γ hβ hγ with hle | hle
      · have hfnγ := (hf_stage γ hγ).2.2.2.1
        have h1 : opairM x (sndM (f ⬝ₘ β) ⬝ₘ x) ∈ₘ sndM (f ⬝ₘ γ) :=
          (hf_ext β γ hβ hγ hle).2 _ (opairM_appM_mem hfnβ hxβ)
        exact ((appM_eq_of_mem hfnγ hxk').symm.trans (appM_eq_of_mem hfnγ h1))
      · have h1 : opairM x k' ∈ₘ sndM (f ⬝ₘ β) := (hf_ext γ β hγ hβ hle).2 _ hxk'
        exact (appM_eq_of_mem hfnβ h1).symm
  have hclim_eq : ∀ {β x : N}, β ∈ₘ α → x ∈ₘ funsM dim (fstM (f ⬝ₘ β)) →
      (clim ⬝ₘ x) = (sndM (f ⬝ₘ β) ⬝ₘ x) := fun {β x} hβ hx =>
    appM_eq_of_mem hclim_fn ((hclim_iff _).mpr ⟨β, hβ, opairM_appM_mem (hf_stage β hβ).2.2.2.1 hx⟩)
  have hmax2 : ∀ β γ : N, β ∈ₘ α → γ ∈ₘ α → ∃ δ : N, δ ∈ₘ α ∧ β ⊆ₘ δ ∧ γ ⊆ₘ δ := fun β γ hβ hγ => by
    rcases hord_comp β γ hβ hγ with hle | hle
    · exact ⟨γ, hγ, hle, subM_refl γ⟩
    · exact ⟨β, hβ, subM_refl β, hle⟩
  have hclim_ball : ∀ x : N, x ∈ₘ funsM dim Klim → MemBallM F dim x (U ⬝ₘ (clim ⬝ₘ x)) :=
    fun x hx => by
    rcases hreflect_vec x hx with ⟨β, hβ, hxβ⟩
    rw [hclim_eq hβ hxβ]
    exact (hf_stage β hβ).2.2.2.2.1 x hxβ
  have hclim_dist : DistinctOnM F dim (funsM dim Klim) clim := by
    intro x y u v hx hy hu hv h1 h2 h3 hxy huv hsd
    rcases hreflect_vec x hx with ⟨β₁, hβ₁, hx₁⟩
    rcases hreflect_vec y hy with ⟨β₂, hβ₂, hy₂⟩
    rcases hreflect_vec u hu with ⟨β₃, hβ₃, hu₃⟩
    rcases hreflect_vec v hv with ⟨β₄, hβ₄, hv₄⟩
    rcases hmax2 β₁ β₂ hβ₁ hβ₂ with ⟨δ₁, hδ₁, h1δ, h2δ⟩
    rcases hmax2 β₃ β₄ hβ₃ hβ₄ with ⟨δ₂, hδ₂, h3δ, h4δ⟩
    rcases hmax2 δ₁ δ₂ hδ₁ hδ₂ with ⟨δ, hδ, hd1, hd2⟩
    have hliftK : ∀ {γ δ' z : N}, γ ∈ₘ α → δ' ∈ₘ α → γ ⊆ₘ δ' →
        z ∈ₘ funsM dim (fstM (f ⬝ₘ γ)) → z ∈ₘ funsM dim (fstM (f ⬝ₘ δ')) := fun {γ δ' z} hγ hδ'
          hle hz =>
      mem_funsM_of_subset_range (hf_ext γ δ' hγ hδ' hle).1 hz
    have hxδ := hliftK hβ₁ hδ (fun z hz => hd1 z (h1δ z hz)) hx₁
    have hyδ := hliftK hβ₂ hδ (fun z hz => hd1 z (h2δ z hz)) hy₂
    have huδ := hliftK hβ₃ hδ (fun z hz => hd2 z (h3δ z hz)) hu₃
    have hvδ := hliftK hβ₄ hδ (fun z hz => hd2 z (h4δ z hz)) hv₄
    rw [hclim_eq hδ hxδ, hclim_eq hδ hyδ] at h1
    rw [hclim_eq hδ hxδ, hclim_eq hδ huδ] at h2
    rw [hclim_eq hδ hxδ, hclim_eq hδ hvδ] at h3
    exact (hf_stage δ hδ).2.2.2.2.2.1 x y u v hxδ hyδ huδ hvδ h1 h2 h3 hxy huv hsd
  have hclim_rich : SmallBallRichM F dim U Klim clim := by
    intro L B j hL hVB hjω
    rcases isLocusM_sUnion_chain F hdim hKset_ne hKset_chain hL with ⟨A, hA, hLA⟩
    rcases (hKset_iff A).mp hA with ⟨β, hβ, rfl⟩
    rcases (hf_stage β hβ).2.2.2.2.2.2 L B j hLA hVB hjω with
      ⟨k, hkω, hjk, hUk, p₁, p₂, p₃, hp1, hp2, hp3, h12, h13, h23, hL1, hL2, hL3, hc1, hc2, hc3⟩
    exact ⟨k, hkω, hjk, hUk, p₁, p₂, p₃,
      hlift_vec hβ hp1, hlift_vec hβ hp2, hlift_vec hβ hp3,
      h12, h13, h23, hL1, hL2, hL3,
      (hclim_eq hβ hp1).trans hc1, (hclim_eq hβ hp2).trans hc2, (hclim_eq hβ hp3).trans hc3⟩
  refine ⟨?_, fun β hβ => ?_⟩
  · dsimp only [IsStageM, limStageOf]; simp only [fstM_opairM, sndM_opairM]
    exact ⟨trivial, hKlim_euc, hKlim_cnt, hclim_fn, hclim_ball, hclim_dist, hclim_rich⟩
  · dsimp only [StageExtendsM, limStageOf]; simp only [fstM_opairM, sndM_opairM]
    exact ⟨fun z hz => (hKlim_iff z).mpr ⟨β, hβ, hz⟩, fun p hp => (hclim_iff p).mpr ⟨β, hβ, hp⟩⟩

/-! ### 3. Main Internal Kunen Theorem (`CH → E1127`) -/

private def IsColoringChain (F : CompleteOrderedFieldM N) (dim U enumR Fchain α : N) :
    Prop :=
    α ∈ₘ succCardM (omegaM N) →
      (Fchain ⬝ₘ α) ∈ₘ StageAmbM F dim ∧
      IsStageM F dim U (Fchain ⬝ₘ α) ∧
      (∀ β : N, β ∈ₘ α → StageExtendsM (Fchain ⬝ₘ β) (Fchain ⬝ₘ α)) ∧
      (∀ β : N, β ∈ₘ α → (enumR ⬝ₘ β) ∈ₘ fstM (Fchain ⬝ₘ α))

private lemma exists_coloringChain (F : CompleteOrderedFieldM N) {dim U enumR st₀ : N}
    (hdim : dim ∈ₘ omegaM N) (hdim_ne : dim ≠ emptyM N)
    (henumR_bij : IsBijM enumR (succCardM (omegaM N)) F.R) (hst₀ : IsStageM F dim U st₀) :
    ∃ Fchain : N, IsFuncM Fchain (succCardM (omegaM N)) (ranM Fchain) ∧
      ∀ α : N, IsOrdinalM α → IsColoringChain F dim U enumR Fchain α := by
  let ω₁ := succCardM (omegaM N)
  have hω₁_ord : IsOrdinalM ω₁ := (succCardM_spec (M := N) omegaM_isCardinal).1.1
  -- Well-order `StageAmbM F dim` for deterministic successor choice!
  obtain ⟨θ, hθ_ord, wo, hwo_bij⟩ := well_order_exists (StageAmbM F dim)
  -- Successor relation on prefix `f` (with `domM f = succOrdM β`, so `β = sUnionM (domM f)`):
  let SuccRel : N → N → Prop := fun f st' =>
    IsStageM F dim U st' ∧
    StageExtendsM (f ⬝ₘ sUnionM (domM f)) st' ∧
    (enumR ⬝ₘ sUnionM (domM f)) ∈ₘ fstM st'
  have hSuccRel_def : Def2 N SuccRel := by
    have hBeta : DefFn1 N (fun f => sUnionM (domM f)) := defFn1_domM.comp defFn1_sUnionM
    have hPrev := defFn1_previousState (N := N)
    have hRβ : DefFn1 N (fun f => enumR ⬝ₘ sUnionM (domM f)) :=
      hBeta.comp (DefFn2.fix_left defFn2_appM enumR)
    have hExt : Def2 N (fun f st' => StageExtendsM (f ⬝ₘ sUnionM (domM f)) st') := by
      have h3 : Definable N (k := 3) (fun zs => (zs 0 ⬝ₘ sUnionM (domM (zs 0))) = zs 2 ∧
        StageExtendsM (zs 2) (zs 1)) :=
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 3)) hPrev).and
          (Definable.reindex (g := (![2, 1] : Fin 2 → Fin 3)) def2_stageExtendsM)
      exact (Definable.ex h3).iff_of_equiv fun xs =>
        ⟨fun ⟨p, h1, h2⟩ => by
          change (xs 0 ⬝ₘ sUnionM (domM (xs 0))) = p at h1
          change StageExtendsM (xs 0 ⬝ₘ sUnionM (domM (xs 0))) (xs 1)
          rw [h1]
          exact h2,
         fun h => ⟨_, rfl, h⟩⟩
    have hMemR : Def2 N (fun f st' => (enumR ⬝ₘ sUnionM (domM f)) ∈ₘ fstM st') := by
      have h4 : Definable N (k := 4) (fun zs => (enumR ⬝ₘ sUnionM (domM (zs 0))) = zs 2 ∧ fstM
        (zs 1) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
        (Definable.reindex (g := (![0, 2] : Fin 2 → Fin 4)) hRβ).and
          ((Definable.reindex (g := (![1, 3] : Fin 2 → Fin 4)) defFn1_fstM).and
            (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.mem))
      exact (Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
        ⟨fun ⟨r, K, h1, h2, h3⟩ => by
          change (enumR ⬝ₘ sUnionM (domM (xs 0))) = r at h1
          change fstM (xs 1) = K at h2
          change (enumR ⬝ₘ sUnionM (domM (xs 0))) ∈ₘ fstM (xs 1)
          rw [h1, h2]
          exact h3,
         fun h => ⟨_, _, rfl, rfl, h⟩⟩
    exact (Def2.of_def1_right (def1_isStageM F hdim U)).and (hExt.and hMemR)
  -- Transfinite recursion step function `G`:
  let G : N → N := fun f => by
    classical
    exact if domM f = emptyM N then st₀
      else if IsLimitOrdM (domM f) then limStageOf f
      else woLeastM θ wo SuccRel st₀ f
  have hG_def : DefFn1 N G := by
    have hDom0 : Def1 N (fun f => domM f = emptyM N) := (Def1.eq_const (emptyM N)).comp_fn
      defFn1_domM
    have hDomLim : Def1 N (fun f => IsLimitOrdM (domM f)) := def1_isLimitOrdM.comp_fn defFn1_domM
    have hW := defFn1_woLeastM hθ_ord hwo_bij hSuccRel_def st₀
    exact (((Def2.of_def1_left hDom0).and (Def2.of_def1_right (Def1.eq_const st₀))).or
      (((Def2.of_def1_left (hDom0.not.and hDomLim)).and defFn1_limStageOf).or
        ((Def2.of_def1_left (hDom0.not.and hDomLim.not)).and hW))).iff_of_equiv fun f y => by
      classical dsimp only [G]
      by_cases h0 : domM f = emptyM N
      · simp [h0, eq_comm]
      · by_cases hlim : IsLimitOrdM (domM f) <;> simp [h0, hlim, eq_comm]
  obtain ⟨Fchain, _, hFc_fn, hFc_rec⟩ := transfinite_rec hG_def ω₁ hω₁_ord
  -- Transfinite induction up to `ω₁`: every `α ∈ ω₁` produces a valid stage extending all `β ∈ α`
  -- and covering `enumR ⬝ₘ β`!
  let Q := IsColoringChain F dim U enumR Fchain
  have hQ_def : Def1 N Q := by
    have hAppFc : DefFn1 N (fun α => Fchain ⬝ₘ α) := DefFn2.fix_left defFn2_appM Fchain
    have hExtAll : Def1 N (fun α => ∀ β : N, β ∈ₘ α → StageExtendsM (Fchain ⬝ₘ β) (Fchain ⬝ₘ α))
      := by
      have hExt2 : Def2 N (fun α β => β ∈ₘ α → StageExtendsM (Fchain ⬝ₘ β) (Fchain ⬝ₘ α)) := by
        have h4 : Definable N (k := 4) (fun zs =>
            (Fchain ⬝ₘ zs 1) = zs 2 ∧ (Fchain ⬝ₘ zs 0) = zs 3 ∧ StageExtendsM (zs 2) (zs 3)) :=
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) hAppFc).and
            ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) hAppFc).and
              (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) def2_stageExtendsM))
        exact Def2.mem.swap.imp ((Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨a, b, h1, h2, h3⟩ => by
            change (Fchain ⬝ₘ xs 1) = a at h1
            change (Fchain ⬝ₘ xs 0) = b at h2
            change StageExtendsM (Fchain ⬝ₘ xs 1) (Fchain ⬝ₘ xs 0)
            rw [h1, h2]
            exact h3,
           fun h => ⟨_, _, rfl, rfl, h⟩⟩)
      exact Def1.all_of_def2 hExt2
    have hCovAll : Def1 N (fun α => ∀ β : N, β ∈ₘ α → (enumR ⬝ₘ β) ∈ₘ fstM (Fchain ⬝ₘ α)) := by
      have hCov2 : Def2 N (fun α β => β ∈ₘ α → (enumR ⬝ₘ β) ∈ₘ fstM (Fchain ⬝ₘ α)) := by
        have h4 : Definable N (k := 4) (fun zs =>
            (enumR ⬝ₘ zs 1) = zs 2 ∧ fstM (Fchain ⬝ₘ zs 0) = zs 3 ∧ zs 2 ∈ₘ zs 3) :=
          (Definable.reindex (g := (![1, 2] : Fin 2 → Fin 4)) (DefFn2.fix_left defFn2_appM
            enumR)).and
            ((Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (hAppFc.comp defFn1_fstM)).and
              (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.mem))
        exact Def2.mem.swap.imp ((Definable.ex (Definable.ex h4)).iff_of_equiv fun xs =>
          ⟨fun ⟨r, K, h1, h2, h3⟩ => by
            change (enumR ⬝ₘ xs 1) = r at h1
            change fstM (Fchain ⬝ₘ xs 0) = K at h2
            change (enumR ⬝ₘ xs 1) ∈ₘ fstM (Fchain ⬝ₘ xs 0)
            rw [h1, h2]
            exact h3,
           fun h => ⟨_, _, rfl, rfl, h⟩⟩)
      exact Def1.all_of_def2 hCov2
    exact (Def1.mem_const ω₁).imp
      (((Def1.mem_const (StageAmbM F dim)).comp_fn hAppFc).and
        (((def1_isStageM F hdim U).comp_fn hAppFc).and (hExtAll.and hCovAll)))
  have hFc_ok : ∀ α : N, IsOrdinalM α → Q α := ord_ind hQ_def fun α hα_ord ih hαω₁ => by
    have hα_sub : α ⊆ₘ ω₁ := hω₁_ord.1 α hαω₁
    have hres_fn : IsFuncM (restrictM Fchain α) α (StageAmbM F dim) := by
      have h1 := isFuncM_restrict hFc_fn hα_sub
      refine ⟨fun p hp => ?_, fun β hβ => ?_⟩
      · rcases mem_prodM.mp (h1.1 p hp) with ⟨β, hβ, s, _, rfl⟩
        have hs : s = (Fchain ⬝ₘ β) := (appM_eq_of_mem h1 hp).symm.trans (appM_restrict hFc_fn
          hα_sub hβ)
        exact opairM_mem_prodM.mpr ⟨hβ, hs ▸ (ih β hβ (hα_sub β hβ)).1⟩
      · rcases h1.2 β hβ with ⟨s, _, hβs, huniq⟩
        have hs : s = (Fchain ⬝ₘ β) := (appM_eq_of_mem h1 hβs).symm.trans (appM_restrict hFc_fn
          hα_sub hβ)
        exact ⟨s, hs ▸ (ih β hβ (hα_sub β hβ)).1, hβs, huniq⟩
    have hdom_res : domM (restrictM Fchain α) = α := domM_eq_of_isFuncM hres_fn
    rcases ord_cases hα_ord with rfl | ⟨γ, hγ_ord, rfl⟩ | hα_lim
    · -- Base case `α = ∅`: `Fchain ⬝ₘ ∅ = st₀`!
      have h0 : (Fchain ⬝ₘ emptyM N) = st₀ := by
        rw [hFc_rec (emptyM N) hαω₁]
        classical dsimp only [G]; rw [hdom_res, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      rw [h0]
      exact ⟨isStageM_mem_amb F hst₀, hst₀,
        fun β hβ => (notMem_emptyM β hβ).elim, fun β hβ => (notMem_emptyM β hβ).elim⟩
    · -- Successor case `α = succOrdM γ`: apply `exists_succStageM` + `woLeastM_spec`!
      have hγ_in_α : γ ∈ₘ succOrdM γ := mem_succOrdM.mpr (Or.inl rfl)
      have hγ_lt_ω₁ : γ ∈ₘ ω₁ := hα_sub γ hγ_in_α
      have hγ_ih := ih γ hγ_in_α hγ_lt_ω₁
      have hα_ne0 : succOrdM γ ≠ emptyM N := fun h0 => notMem_emptyM γ (h0 ▸ hγ_in_α)
      have hα_notLim : ¬ IsLimitOrdM (succOrdM γ) := fun hlim => by
        rcases hlim.2.2 γ hγ_in_α with ⟨b, hb, hγb⟩
        rcases mem_succOrdM.mp hb with hbe | hbγ
        · rw [hbe] at hγb; exact mem_irreflM γ hγb
        · exact mem_irreflM γ ((isOrdinalM_succ hγ_ord).2.2.1 γ hγ_in_α b hb γ hγ_in_α hγb hbγ)
      have hr_mem : (enumR ⬝ₘ γ) ∈ₘ F.R := appM_mem henumR_bij.1.1 hγ_lt_ω₁
      have hex : ∃ st' : N, st' ∈ₘ StageAmbM F dim ∧ SuccRel (restrictM Fchain (succOrdM γ)) st'
        := by
        obtain ⟨st', hst'_ok, hst'_ext, hr_in⟩ :=
          exists_succStageM F hdim hdim_ne hγ_ih.2.1 hr_mem
        refine ⟨st', isStageM_mem_amb F hst'_ok, ?_⟩
        dsimp only [SuccRel]
        rw [hdom_res, sUnionM_succOrdM hγ_ord, appM_restrict hFc_fn hα_sub hγ_in_α]
        exact ⟨hst'_ok, hst'_ext, hr_in⟩
      have hrec_eq : (Fchain ⬝ₘ succOrdM γ) = woLeastM θ wo SuccRel st₀ (restrictM Fchain
        (succOrdM γ)) := by
        rw [hFc_rec (succOrdM γ) hαω₁]
        classical
        dsimp only [G]
        rw [hdom_res, ite_eq_right_iff.mpr (fun h => (hα_ne0 h).elim),
            ite_eq_right_iff.mpr (fun h => (hα_notLim h).elim)]
      have hsp := woLeastM_spec hθ_ord hwo_bij hSuccRel_def st₀ (restrictM Fchain (succOrdM γ)) hex
      rw [← hrec_eq] at hsp
      have hrel := hsp.2
      dsimp only [SuccRel] at hrel
      rw [hdom_res, sUnionM_succOrdM hγ_ord, appM_restrict hFc_fn hα_sub hγ_in_α] at hrel
      refine ⟨hsp.1, hrel.1, fun β hβ => ?_, fun β hβ => ?_⟩
      · rcases mem_succOrdM.mp hβ with rfl | hβγ
        · exact hrel.2.1
        · have he1 := hγ_ih.2.2.1 β hβγ
          exact ⟨fun z hz => hrel.2.1.1 z (he1.1 z hz), fun p hp => hrel.2.1.2 p (he1.2 p hp)⟩
      · rcases mem_succOrdM.mp hβ with rfl | hβγ
        · exact hrel.2.2
        · exact hrel.2.1.1 _ (hγ_ih.2.2.2 β hβγ)
    · -- Limit case `IsLimitOrdM α`: apply `limitStageM`!
      have hα_ne0 : α ≠ emptyM N := fun h0 => notMem_emptyM _ (h0 ▸ isLimitOrdM_zero_mem hα_lim)
      have hrec_eq : (Fchain ⬝ₘ α) = limStageOf (restrictM Fchain α) := by
        rw [hFc_rec α hαω₁]
        classical
        dsimp only [G]
        rw [hdom_res, ite_eq_right_iff.mpr (fun h => (hα_ne0 h).elim),
            ite_eq_left_iff.mpr (fun h => (h hα_lim).elim)]
      have hlim_ok := limitStageM F hdim hα_lim (cardLeM_of_mem_succCardM_omega hαω₁) hres_fn
        (fun β hβ => by rw [appM_restrict hFc_fn hα_sub hβ]; exact (ih β hβ (hα_sub β hβ)).2.1)
        (fun β γ hβ hγ hle => by
          rw [appM_restrict hFc_fn hα_sub hβ, appM_restrict hFc_fn hα_sub hγ]
          rcases ord_trichotomy (isOrdinalM_mem hα_ord hβ) (isOrdinalM_mem hα_ord hγ) with hlt
            | rfl | hgt
          · exact (ih γ hγ (hα_sub γ hγ)).2.2.1 β hlt
          · exact ⟨subM_refl _, subM_refl _⟩
          · exact (mem_irreflM γ (hle γ hgt)).elim)
      rw [hrec_eq]
      refine ⟨isStageM_mem_amb F hlim_ok.1, hlim_ok.1, fun β hβ => ?_, fun β hβ => ?_⟩
      · have h1 := hlim_ok.2 β hβ
        rwa [appM_restrict hFc_fn hα_sub hβ] at h1
      · have hβs : succOrdM β ∈ₘ α := isLimitOrdM_succ_mem hα_lim hβ
        have h1 := hlim_ok.2 (succOrdM β) hβs
        rw [appM_restrict hFc_fn hα_sub hβs] at h1
        exact h1.1 _ ((ih (succOrdM β) hβs (hα_sub _ hβs)).2.2.2 β (mem_succOrdM.mpr (Or.inl rfl)))
  exact ⟨Fchain, hFc_fn, hFc_ok⟩

/-- Under `N ⊨ chSentence`, every complete ordered field `F` and every positive finite
dimension `dim ∈ₘ ω \ {0}` satisfies `E1127DimM F dim`. -/
theorem CH_imp_e1127DimM (F : CompleteOrderedFieldM N) {dim : N}
    (hdim : dim ∈ₘ omegaM N) (hdim_ne : dim ≠ emptyM N)
    (hCH : N ⊨ chSentence) : E1127DimM F dim := by
  let ω₁ := succCardM (omegaM N)
  have hω₁_spec := succCardM_spec (M := N) omegaM_isCardinal
  have hω₁_ord : IsOrdinalM ω₁ := hω₁_spec.1.1
  -- Enumerate `F.R` in order-type `ω₁` using `CH` + `|F.R| = |𝒫(ω)|`!
  have hω₁_eq_R : CardEqM ω₁ F.R :=
    cardEqM_trans (cardEqM_symm ((models_CH_iff (N := N)).mp hCH))
      (cardEqM_symm (cardEqM_R_powerset_omega F))
  obtain ⟨enumR, henumR_bij⟩ := hω₁_eq_R
  -- Ball enumeration `U : ω → RatBallSetM F dim` and base stage `st₀`!
  obtain ⟨U, hU_fn, hU_inf⟩ := exists_ballEnumM F hdim
  obtain ⟨st₀, hst₀⟩ := exists_baseStageM F hdim hdim_ne hU_fn hU_inf
  obtain ⟨Fchain, hFc_fn, hFc_ok⟩ := exists_coloringChain F hdim hdim_ne henumR_bij hst₀
  -- Assemble final coloring `c_final = ⋃_{α < ω₁} sndM (Fchain ⬝ₘ α)` on all of `F.R^dim`!
  let Kset := imageM (ranM Fchain) defFn1_fstM
  let cset := imageM (ranM Fchain) defFn1_sndM
  let c_final := sUnionM cset
  have hran_iff : ∀ s : N, s ∈ₘ ranM Fchain ↔ ∃ α : N, α ∈ₘ ω₁ ∧ (Fchain ⬝ₘ α) = s := fun s => by
    rw [mem_ranM]
    constructor
    · rintro ⟨α, hαs⟩
      have hαω₁ := (opairM_mem_prodM.mp (hFc_fn.1 _ hαs)).1
      exact ⟨α, hαω₁, appM_eq_of_mem hFc_fn hαs⟩
    · rintro ⟨α, hαω₁, rfl⟩; exact ⟨α, opairM_appM_mem hFc_fn hαω₁⟩
  have hKset_iff : ∀ A : N, A ∈ₘ Kset ↔ ∃ α : N, α ∈ₘ ω₁ ∧ fstM (Fchain ⬝ₘ α) = A := fun A => by
    rw [mem_imageM defFn1_fstM]
    constructor
    · rintro ⟨s, hs, rfl⟩; rcases (hran_iff s).mp hs with ⟨α, hα, rfl⟩; exact ⟨α, hα, rfl⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨Fchain ⬝ₘ α, (hran_iff _).mpr ⟨α, hα, rfl⟩, rfl⟩
  have hc_iff : ∀ p : N, p ∈ₘ c_final ↔ ∃ α : N, α ∈ₘ ω₁ ∧ p ∈ₘ sndM (Fchain ⬝ₘ α) := fun p => by
    rw [mem_sUnionM]
    constructor
    · rintro ⟨g, hg, hpg⟩
      rcases (mem_imageM defFn1_sndM).mp hg with ⟨s, hs, rfl⟩
      rcases (hran_iff s).mp hs with ⟨α, hα, rfl⟩
      exact ⟨α, hα, hpg⟩
    · rintro ⟨α, hα, hpα⟩
      exact ⟨sndM (Fchain ⬝ₘ α), (mem_imageM defFn1_sndM).mpr ⟨Fchain ⬝ₘ α, (hran_iff _).mpr ⟨α,
        hα, rfl⟩, rfl⟩, hpα⟩
  have hFc_stage : ∀ α : N, α ∈ₘ ω₁ → IsStageM F dim U (Fchain ⬝ₘ α) := fun α hα =>
    (hFc_ok α (isOrdinalM_mem hω₁_ord hα) hα).2.1
  have hFc_ext : ∀ α β : N, α ∈ₘ ω₁ → β ∈ₘ ω₁ → α ⊆ₘ β → StageExtendsM (Fchain ⬝ₘ α) (Fchain ⬝ₘ β)
    :=
    fun α β hα hβ hle => by
      rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hα) (isOrdinalM_mem hω₁_ord hβ) with hlt | rfl
        | hgt
      · exact (hFc_ok β (isOrdinalM_mem hω₁_ord hβ) hβ).2.2.1 α hlt
      · exact ⟨subM_refl _, subM_refl _⟩
      · exact (mem_irreflM β (hle β hgt)).elim
  have hord_comp : ∀ α β : N, α ∈ₘ ω₁ → β ∈ₘ ω₁ → α ⊆ₘ β ∨ β ⊆ₘ α := fun α β hα hβ => by
    rcases ord_trichotomy (isOrdinalM_mem hω₁_ord hα) (isOrdinalM_mem hω₁_ord hβ) with hlt | rfl
      | hgt
    · exact Or.inl ((isOrdinalM_mem hω₁_ord hβ).1 α hlt)
    · exact Or.inl (subM_refl α)
    · exact Or.inr ((isOrdinalM_mem hω₁_ord hα).1 β hgt)
  have hKset_ne : ∃ A : N, A ∈ₘ Kset := by
    have h0ω₁ : emptyM N ∈ₘ ω₁ := hω₁_ord.1 _ hω₁_spec.2.2.1 _ mem_omegaM_zero
    exact ⟨fstM (Fchain ⬝ₘ emptyM N), (hKset_iff _).mpr ⟨emptyM N, h0ω₁, rfl⟩⟩
  have hKset_chain : ∀ A B : N, A ∈ₘ Kset → B ∈ₘ Kset → A ⊆ₘ B ∨ B ⊆ₘ A := fun A B hA hB => by
    rcases (hKset_iff A).mp hA with ⟨α, hα, rfl⟩
    rcases (hKset_iff B).mp hB with ⟨β, hβ, rfl⟩
    rcases hord_comp α β hα hβ with hle | hle
    · exact Or.inl (hFc_ext α β hα hβ hle).1
    · exact Or.inr (hFc_ext β α hβ hα hle).1
  -- `⋃ Kset = F.R` because `enumR : ω₁ ≃ F.R` and `succOrdM β ∈ₘ ω₁` for every `β ∈ₘ ω₁`!
  have hR_sub_sUnion : F.R ⊆ₘ sUnionM Kset := fun r hr => by
    rcases henumR_bij.2 r hr with ⟨β, hβ, rfl⟩
    have hβ_ord : IsOrdinalM β := isOrdinalM_mem hω₁_ord hβ
    have hβs_lt : succOrdM β ∈ₘ ω₁ := by
      have hω₁_lim : IsLimitOrdM ω₁ := by
        refine ⟨hω₁_ord, ⟨emptyM N, hω₁_ord.1 _ hω₁_spec.2.2.1 _ mem_omegaM_zero⟩, fun γ hγ => ?_⟩
        have hγ_ord : IsOrdinalM γ := isOrdinalM_mem hω₁_ord hγ
        have hγs_cnt : CardLeM (succOrdM γ) (omegaM N) := by
          have h1 : succOrdM γ = singM γ ∪ₘ γ := extM fun z => by rw [mem_succOrdM, mem_unionM,
            mem_singM]
          have hsing : CardLeM (singM γ) (omegaM N) :=
            cardLeM_trans (Y := pairM γ γ) (cardLeM_of_subM fun z hz => mem_pairM.mpr (Or.inl
              (mem_singM.mp hz)))
              (cardLeM_pair_omega γ γ)
          exact h1 ▸ cardLeM_union omega_isInfCardinal hsing (cardLeM_of_mem_succCardM_omega hγ)
        rcases ord_trichotomy (isOrdinalM_succ hγ_ord) hω₁_ord with hlt | heq | hgt
        · exact ⟨succOrdM γ, hlt, mem_succOrdM.mpr (Or.inl rfl)⟩
        · rw [heq] at hγs_cnt
          exact (not_cardLeM_of_ord_lt hω₁_spec.1 hω₁_spec.2.2.1 hγs_cnt).elim
        · exact (not_cardLeM_of_ord_lt hω₁_spec.1 hω₁_spec.2.2.1
            (cardLeM_trans (cardLeM_of_subM ((isOrdinalM_succ hγ_ord).1 _ hgt)) hγs_cnt)).elim
      exact isLimitOrdM_succ_mem hω₁_lim hβ
    have hr_in : (enumR ⬝ₘ β) ∈ₘ fstM (Fchain ⬝ₘ succOrdM β) :=
      (hFc_ok (succOrdM β) (isOrdinalM_succ hβ_ord) hβs_lt).2.2.2 β (mem_succOrdM.mpr (Or.inl rfl))
    exact mem_sUnionM.mpr ⟨fstM (Fchain ⬝ₘ succOrdM β), (hKset_iff _).mpr ⟨succOrdM β, hβs_lt,
      rfl⟩, hr_in⟩
  have hreflect_R : ∀ x : N, x ∈ₘ funsM dim F.R → ∃ α : N, α ∈ₘ ω₁ ∧ x ∈ₘ funsM dim (fstM
    (Fchain ⬝ₘ α)) := fun x hx => by
    have hfn := mem_funsM.mp hx
    have hran_fin : IsFiniteM (ranM x) :=
      isFiniteM_of_cardLeM (cardLeM_ran_of_isFuncM hfn) ⟨dim, hdim, cardEqM_refl dim⟩
    have hran_sub : ranM x ⊆ₘ sUnionM Kset := fun y hy => by
      rcases mem_ranM.mp hy with ⟨i, hiy⟩; exact hR_sub_sUnion y (opairM_mem_prodM.mp
        (hfn.1 _ hiy)).2
    rcases finite_sub_chain_mem hKset_ne hKset_chain hran_fin hran_sub with ⟨A, hA, hsubA⟩
    rcases (hKset_iff A).mp hA with ⟨α, hα, rfl⟩
    exact ⟨α, hα, mem_funsM_of_ran_subset hx hsubA⟩
  have hcf_fn : IsFuncM c_final (funsM dim F.R) (omegaM N) := by
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · rcases (hc_iff p).mp hp with ⟨α, hα, hpα⟩
      rcases mem_prodM.mp ((hFc_stage α hα).2.2.2.1.1 p hpα) with ⟨x, hx, k, hk, rfl⟩
      exact opairM_mem_prodM.mpr ⟨mem_funsM.mpr (funsM_sub_R (hFc_stage α hα).2.1.1 hx), hk⟩
    · rcases hreflect_R x hx with ⟨α, hα, hxα⟩
      have hfnα := (hFc_stage α hα).2.2.2.1
      refine ⟨sndM (Fchain ⬝ₘ α) ⬝ₘ x, appM_mem hfnα hxα,
        (hc_iff _).mpr ⟨α, hα, opairM_appM_mem hfnα hxα⟩, fun k' hk' => ?_⟩
      rcases (hc_iff _).mp hk' with ⟨β, hβ, hxk'⟩
      rcases hord_comp α β hα hβ with hle | hle
      · have hfnβ := (hFc_stage β hβ).2.2.2.1
        have h1 : opairM x (sndM (Fchain ⬝ₘ α) ⬝ₘ x) ∈ₘ sndM (Fchain ⬝ₘ β) :=
          (hFc_ext α β hα hβ hle).2 _ (opairM_appM_mem hfnα hxα)
        exact ((appM_eq_of_mem hfnβ hxk').symm.trans (appM_eq_of_mem hfnβ h1))
      · have h1 : opairM x k' ∈ₘ sndM (Fchain ⬝ₘ α) := (hFc_ext β α hβ hα hle).2 _ hxk'
        exact (appM_eq_of_mem hfnα h1).symm
  have hcf_eq : ∀ {α x : N}, α ∈ₘ ω₁ → x ∈ₘ funsM dim (fstM (Fchain ⬝ₘ α)) →
      (c_final ⬝ₘ x) = (sndM (Fchain ⬝ₘ α) ⬝ₘ x) := fun {α x} hα hx =>
    appM_eq_of_mem hcf_fn ((hc_iff _).mpr ⟨α, hα, opairM_appM_mem (hFc_stage α hα).2.2.2.1 hx⟩)
  have hmax2 : ∀ α β : N, α ∈ₘ ω₁ → β ∈ₘ ω₁ → ∃ γ : N, γ ∈ₘ ω₁ ∧ α ⊆ₘ γ ∧ β ⊆ₘ γ := fun α β hα hβ
    => by
    rcases hord_comp α β hα hβ with hle | hle
    · exact ⟨β, hβ, hle, subM_refl β⟩
    · exact ⟨α, hα, subM_refl α, hle⟩
  refine ⟨c_final, hcf_fn, fun x hx y hy u hu v hv h1 h2 h3 hxy huv hsd => ?_⟩
  rcases hreflect_R x hx with ⟨α₁, hα₁, hx₁⟩
  rcases hreflect_R y hy with ⟨α₂, hα₂, hy₂⟩
  rcases hreflect_R u hu with ⟨α₃, hα₃, hu₃⟩
  rcases hreflect_R v hv with ⟨α₄, hα₄, hv₄⟩
  rcases hmax2 α₁ α₂ hα₁ hα₂ with ⟨γ₁, hγ₁, h1γ, h2γ⟩
  rcases hmax2 α₃ α₄ hα₃ hα₄ with ⟨γ₂, hγ₂, h3γ, h4γ⟩
  rcases hmax2 γ₁ γ₂ hγ₁ hγ₂ with ⟨γ, hγ, hg1, hg2⟩
  have hliftK : ∀ {α γ' z : N}, α ∈ₘ ω₁ → γ' ∈ₘ ω₁ → α ⊆ₘ γ' →
      z ∈ₘ funsM dim (fstM (Fchain ⬝ₘ α)) → z ∈ₘ funsM dim (fstM (Fchain ⬝ₘ γ')) := fun {α γ' z}
        hα hγ' hle hz =>
    mem_funsM_of_subset_range (hFc_ext α γ' hα hγ' hle).1 hz
  have hxγ := hliftK hα₁ hγ (fun z hz => hg1 z (h1γ z hz)) hx₁
  have hyγ := hliftK hα₂ hγ (fun z hz => hg1 z (h2γ z hz)) hy₂
  have huγ := hliftK hα₃ hγ (fun z hz => hg2 z (h3γ z hz)) hu₃
  have hvγ := hliftK hα₄ hγ (fun z hz => hg2 z (h4γ z hz)) hv₄
  rw [hcf_eq hγ hxγ, hcf_eq hγ hyγ] at h1
  rw [hcf_eq hγ hxγ, hcf_eq hγ huγ] at h2
  rw [hcf_eq hγ hxγ, hcf_eq hγ hvγ] at h3
  have hsd' : sqDistM F dim x y = sqDistM F dim u v :=
    (sqDistEqM_iff_sqDistM F hdim (mem_funsM.mp hx) (mem_funsM.mp hy) (mem_funsM.mp hu)
      (mem_funsM.mp hv)).mp hsd
  exact (hFc_stage γ hγ).2.2.2.2.2.1 x y u v hxγ hyγ huγ hvγ h1 h2 h3 hxy huv hsd'

/-- Inside any model `N ⊨ ZFC`, `N ⊨ chSentence → N ⊨ erdos1127Sentence`. -/
theorem CH_imp_models_E1127 : (N ⊨ chSentence) → (N ⊨ erdos1127Sentence) := by
  intro hCH
  rw [models_E1127_iff]
  intro F dim hdim hdim_ne
  exact CH_imp_e1127DimM F hdim hdim_ne hCH

/-- Inside Gödel's constructible universe `LModel M` of any model `M ⊨ ZFC`,
`erdos1127Sentence` holds. -/
theorem LModel_models_E1127 {M : Type*} [ZFCLanguage.Structure M] [M ⊨ ZFC] :
    Constructible.LModel M ⊨ erdos1127Sentence := by
  have : Nonempty (Constructible.LModel M) := ⟨⟨emptyM M, Constructible.InL_empty⟩⟩
  have : Constructible.LModel M ⊨ ZFC := Constructible.LModel_models_ZFC
  exact CH_imp_models_E1127 (Constructible.LModel_models_CH (M := M))

/-- **Direction 1 (Positive Relative Consistency)**:
`Con(ZFC) → Con(ZFC + erdos1127Sentence)`, via Gödel's `L` and internal Kunen. -/
theorem erdos1127_consistent_pos : Consistent ZFC → Consistent (insert erdos1127Sentence ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (Constructible.LModel M) := ⟨⟨emptyM M, Constructible.InL_empty⟩⟩
  have : Constructible.LModel M ⊨ ZFC := Constructible.LModel_models_ZFC
  have : Constructible.LModel M ⊨ insert erdos1127Sentence ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_models_E1127 (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert erdos1127Sentence ZFC) (Constructible.LModel M)

/-- **Direction 1 (Unconditional Non-Refutability)**: `ZFC ⊭ ¬ erdos1127Sentence`. -/
theorem erdos1127_not_refutable : ¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence) := by
  intro hRef
  obtain ⟨M⟩ := erdos1127_consistent_pos ZFC_consistent
  have hE : M ⊨ erdos1127Sentence :=
    Theory.realize_sentence_of_mem (insert erdos1127Sentence ZFC) (Set.mem_insert _ _)
  have : M ⊨ ZFC := Theory.Model.mono (by infer_instance : M ⊨ insert erdos1127Sentence ZFC)
    (Set.subset_insert _ _)
  exact hRef (Theory.ModelType.of ZFC M) default default hE

end InternalKunen

end Internal
end Erdos1127
