/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Forcing.ZFC

/-!
# Ground-Model Absoluteness, `κ`-cc, `κ`-Closure, and Product Forcing Preservation

Building on `ForcingExt ℙ hG ⊨ ZFC`, this module establishes the cardinal and product
preservation infrastructure used by downstream forcing constructions (including Cohen forcing):

1. **Absoluteness of `embedG ℙ hG : M → ForcingExt ℙ hG`**: exact preservation of set
   operations, ordered pairs, functions, application, ordinals, `ωₘ`, finiteness, and downward
   preservation of cardinals.
2. **Regularity (`IsRegularCardM`) & Function-Forcing Helpers** (`funcFormula`, `appCheckFormula`,
   `forces_appCheck_unique`, `decide_appCheck_exists`).
3. **`κ`-Chain Condition (`IsKappaCCM`)**: covering lemma (`kappaCC_func_covering`), preservation
   of regular cardinals `≥ κ` (`kappaCC_preserves_regular`), and preservation of all cardinals
   `≥ κ` when `κ` is regular (`kappaCC_preserves_cardinals_ge`).
4. **`κ`-Closure (`IsKappaClosedM`)**: no new `< κ`-sequences of ground-model elements
   (`kappaClosed_no_new_seq`), no new bounded subsets of `< κ`
     (`kappaClosed_no_new_bounded_subset`),
   and preservation of all cardinals `≤ κ` (`kappaClosed_preserves_cardinals_le`).
5. **Product Forcing & Poset Isomorphisms**: `ForcingPosetIso` (`forcingExtEquiv_of_iso`),
   `prodPoset`, generic projections (`projLeftG`, `projRightG`), generic factoring into `M[G₁]`
   (`isGenericFilter_prod_right_in_ext`), and Easton's product preservation theorem
   (`prod_cc_closed_preserves_regular`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127
namespace Forcing

open ZFCLanguage Model

variable {M : Type*} [ZFCLanguage.Structure M] [hM : M ⊨ ZFC]

/-! ### 1. Absoluteness of `embedG` Between `M` and `ForcingExt ℙ hG` -/

section Absoluteness

variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

lemma embedG_subM {x y : M} : embedG ℙ hG x ⊆ₘ embedG ℙ hG y ↔ x ⊆ₘ y := by
  constructor
  · intro h z hzx
    exact (embedG_mem_iff ℙ hG).mp (h (embedG ℙ hG z) ((embedG_mem_iff ℙ hG).mpr hzx))
  · intro h a ha
    rcases (mem_embedG_iff ℙ hG a x).mp ha with ⟨z, hzx, rfl⟩
    exact (embedG_mem_iff ℙ hG).mpr (h z hzx)

lemma embedG_emptyM : embedG ℙ hG (emptyM M) = emptyM (ForcingExt ℙ hG) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG]
  exact ⟨fun ⟨y, hy, _⟩ => (notMem_emptyM y hy).elim, fun h => (notMem_emptyM a h).elim⟩

lemma embedG_pairM (x y : M) :
    embedG ℙ hG (pairM x y) = pairM (embedG ℙ hG x) (embedG ℙ hG y) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_pairM]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_pairM.mp hz with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl)
    · exact ⟨x, mem_pairM.mpr (Or.inl rfl), rfl⟩
    · exact ⟨y, mem_pairM.mpr (Or.inr rfl), rfl⟩

lemma embedG_singM (x : M) : embedG ℙ hG (singM x) = singM (embedG ℙ hG x) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_singM]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_singM.mp hz]
  · rintro rfl; exact ⟨x, mem_singM.mpr rfl, rfl⟩

lemma embedG_opairM (x y : M) :
    embedG ℙ hG (opairM x y) = opairM (embedG ℙ hG x) (embedG ℙ hG y) := by
  rw [opairM, opairM, embedG_pairM, embedG_singM, embedG_pairM]

lemma embedG_unionM (x y : M) :
    embedG ℙ hG (x ∪ₘ y) = (embedG ℙ hG x ∪ₘ embedG ℙ hG y) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_unionM, mem_embedG_iff ℙ hG, mem_embedG_iff ℙ hG]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_unionM.mp hz with h | h <;> [exact Or.inl ⟨z, h, rfl⟩; exact Or.inr ⟨z, h, rfl⟩]
  · rintro (⟨z, h, rfl⟩ | ⟨z, h, rfl⟩)
    · exact ⟨z, mem_unionM.mpr (Or.inl h), rfl⟩
    · exact ⟨z, mem_unionM.mpr (Or.inr h), rfl⟩

lemma embedG_sUnionM (x : M) : embedG ℙ hG (sUnionM x) = sUnionM (embedG ℙ hG x) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_sUnionM]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases mem_sUnionM.mp hz with ⟨w, hwx, hzw⟩
    exact ⟨embedG ℙ hG w, (embedG_mem_iff ℙ hG).mpr hwx, (embedG_mem_iff ℙ hG).mpr hzw⟩
  · rintro ⟨b, hbx, hab⟩
    rcases (mem_embedG_iff ℙ hG b x).mp hbx with ⟨w, hwx, rfl⟩
    rcases (mem_embedG_iff ℙ hG a w).mp hab with ⟨z, hzw, rfl⟩
    exact ⟨z, mem_sUnionM.mpr ⟨w, hwx, hzw⟩, rfl⟩

lemma embedG_prodM (X Y : M) :
    embedG ℙ hG (X ×ₘ Y) = (embedG ℙ hG X ×ₘ embedG ℙ hG Y) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_prodM]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_prodM.mp hp with ⟨x, hx, y, hy, rfl⟩
    exact ⟨embedG ℙ hG x, (embedG_mem_iff ℙ hG).mpr hx, embedG ℙ hG y,
      (embedG_mem_iff ℙ hG).mpr hy, embedG_opairM ℙ hG x y⟩
  · rintro ⟨a', ha', b', hb', rfl⟩
    rcases (mem_embedG_iff ℙ hG a' X).mp ha' with ⟨x, hx, rfl⟩
    rcases (mem_embedG_iff ℙ hG b' Y).mp hb' with ⟨y, hy, rfl⟩
    exact ⟨opairM x y, opairM_mem_prodM.mpr ⟨hx, hy⟩, (embedG_opairM ℙ hG x y).symm⟩

lemma embedG_isFuncM {f X Y : M} :
    IsFuncM (embedG ℙ hG f) (embedG ℙ hG X) (embedG ℙ hG Y) ↔ IsFuncM f X Y := by
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨fun p hp => (embedG_subM ℙ hG).mp (embedG_prodM ℙ hG X Y ▸ hsub) p hp, fun a ha => ?_⟩
    obtain ⟨b', hb', hab', huniq⟩ := htot (embedG ℙ hG a) ((embedG_mem_iff ℙ hG).mpr ha)
    rcases (mem_embedG_iff ℙ hG b' Y).mp hb' with ⟨b, hb, rfl⟩
    refine ⟨b, hb, (embedG_mem_iff ℙ hG).mp (embedG_opairM ℙ hG a b ▸ hab'), fun b₂ hb₂ => ?_⟩
    exact (embedG_inj ℙ hG).mp (huniq (embedG ℙ hG b₂) (embedG_opairM ℙ hG a b₂ ▸ (embedG_mem_iff
      ℙ hG).mpr hb₂))
  · rintro ⟨hsub, htot⟩
    refine ⟨embedG_prodM ℙ hG X Y ▸ (embedG_subM ℙ hG).mpr hsub, fun a' ha' => ?_⟩
    rcases (mem_embedG_iff ℙ hG a' X).mp ha' with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab, huniq⟩ := htot a ha
    refine ⟨embedG ℙ hG b, (embedG_mem_iff ℙ hG).mpr hb,
      embedG_opairM ℙ hG a b ▸ (embedG_mem_iff ℙ hG).mpr hab, fun b' hb' => ?_⟩
    rcases (mem_embedG_iff ℙ hG (opairM (embedG ℙ hG a) b') f).mp hb' with ⟨p, hp, hpeq⟩
    rcases mem_prodM.mp (hsub p hp) with ⟨a₂, _, b₂, _, rfl⟩
    rw [embedG_opairM] at hpeq
    obtain ⟨ha_eq, hb_eq⟩ := opairM_inj hpeq
    have ha₂ : a₂ = a := (embedG_inj ℙ hG).mp ha_eq.symm
    subst ha₂
    rw [hb_eq, huniq b₂ hp]

lemma embedG_appM {f X Y a : M} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    (embedG ℙ hG f ⬝ₘ embedG ℙ hG a) = embedG ℙ hG (f ⬝ₘ a) :=
  appM_eq_of_mem ((embedG_isFuncM ℙ hG).mpr hf)
    (embedG_opairM ℙ hG a (f ⬝ₘ a) ▸ (embedG_mem_iff ℙ hG).mpr (opairM_appM_mem hf ha))

lemma embedG_isBijM {f X Y : M} :
    IsBijM (embedG ℙ hG f) (embedG ℙ hG X) (embedG ℙ hG Y) ↔ IsBijM f X Y := by
  constructor
  · rintro ⟨⟨hf, hinj⟩, hsurj⟩
    have hfM : IsFuncM f X Y := (embedG_isFuncM ℙ hG).mp hf
    refine ⟨⟨hfM, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩, fun y hy => ?_⟩
    · exact (embedG_inj ℙ hG).mp (hinj _ ((embedG_mem_iff ℙ hG).mpr ha₁) _
        ((embedG_mem_iff ℙ hG).mpr ha₂) (by rw [embedG_appM ℙ hG hfM ha₁, embedG_appM ℙ hG hfM
          ha₂, heq]))
    · obtain ⟨a', ha', hfa'⟩ := hsurj (embedG ℙ hG y) ((embedG_mem_iff ℙ hG).mpr hy)
      rcases (mem_embedG_iff ℙ hG a' X).mp ha' with ⟨a, ha, rfl⟩
      rw [embedG_appM ℙ hG hfM ha] at hfa'
      exact ⟨a, ha, (embedG_inj ℙ hG).mp hfa'⟩
  · rintro ⟨⟨hf, hinj⟩, hsurj⟩
    have hfE : IsFuncM (embedG ℙ hG f) (embedG ℙ hG X) (embedG ℙ hG Y) := (embedG_isFuncM ℙ
      hG).mpr hf
    refine ⟨⟨hfE, fun a₁' ha₁' a₂' ha₂' heq => ?_⟩, fun y' hy' => ?_⟩
    · rcases (mem_embedG_iff ℙ hG a₁' X).mp ha₁' with ⟨a₁, ha₁, rfl⟩
      rcases (mem_embedG_iff ℙ hG a₂' X).mp ha₂' with ⟨a₂, ha₂, rfl⟩
      rw [embedG_appM ℙ hG hf ha₁, embedG_appM ℙ hG hf ha₂] at heq
      rw [hinj a₁ ha₁ a₂ ha₂ ((embedG_inj ℙ hG).mp heq)]
    · rcases (mem_embedG_iff ℙ hG y' Y).mp hy' with ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hfa⟩ := hsurj y hy
      exact ⟨embedG ℙ hG a, (embedG_mem_iff ℙ hG).mpr ha, by rw [embedG_appM ℙ hG hf ha, hfa]⟩

lemma embedG_isOrdinalM {α : M} : IsOrdinalM (embedG ℙ hG α) ↔ IsOrdinalM α := by
  constructor
  · rintro ⟨htr, hirr, htrans, htri⟩
    refine ⟨fun x hx y hy => (embedG_mem_iff ℙ hG).mp
        (htr _ ((embedG_mem_iff ℙ hG).mpr hx) _ ((embedG_mem_iff ℙ hG).mpr hy)),
      fun x hx hxx => hirr _ ((embedG_mem_iff ℙ hG).mpr hx) ((embedG_mem_iff ℙ hG).mpr hxx),
      fun x hx y hy z hz hxy hyz => (embedG_mem_iff ℙ hG).mp
        (htrans _ ((embedG_mem_iff ℙ hG).mpr hx) _ ((embedG_mem_iff ℙ hG).mpr hy)
          _ ((embedG_mem_iff ℙ hG).mpr hz) ((embedG_mem_iff ℙ hG).mpr hxy) ((embedG_mem_iff ℙ
            hG).mpr hyz)),
      fun x hx y hy => ?_⟩
    rcases htri _ ((embedG_mem_iff ℙ hG).mpr hx) _ ((embedG_mem_iff ℙ hG).mpr hy) with h | h | h
    · exact Or.inl ((embedG_mem_iff ℙ hG).mp h)
    · exact Or.inr (Or.inl ((embedG_inj ℙ hG).mp h))
    · exact Or.inr (Or.inr ((embedG_mem_iff ℙ hG).mp h))
  · rintro ⟨htr, hirr, htrans, htri⟩
    refine ⟨fun a ha b hb => ?_, fun a ha haa => ?_, fun a ha b hb c hc hab hbc => ?_,
      fun a ha b hb => ?_⟩
    · rcases (mem_embedG_iff ℙ hG a α).mp ha with ⟨x, hx, rfl⟩
      rcases (mem_embedG_iff ℙ hG b x).mp hb with ⟨y, hy, rfl⟩
      exact (embedG_mem_iff ℙ hG).mpr (htr x hx y hy)
    · rcases (mem_embedG_iff ℙ hG a α).mp ha with ⟨x, hx, rfl⟩
      exact hirr x hx ((embedG_mem_iff ℙ hG).mp haa)
    · rcases (mem_embedG_iff ℙ hG a α).mp ha with ⟨x, hx, rfl⟩
      rcases (mem_embedG_iff ℙ hG b α).mp hb with ⟨y, hy, rfl⟩
      rcases (mem_embedG_iff ℙ hG c α).mp hc with ⟨z, hz, rfl⟩
      exact (embedG_mem_iff ℙ hG).mpr (htrans x hx y hy z hz
        ((embedG_mem_iff ℙ hG).mp hab) ((embedG_mem_iff ℙ hG).mp hbc))
    · rcases (mem_embedG_iff ℙ hG a α).mp ha with ⟨x, hx, rfl⟩
      rcases (mem_embedG_iff ℙ hG b α).mp hb with ⟨y, hy, rfl⟩
      rcases htri x hx y hy with h | rfl | h
      · exact Or.inl ((embedG_mem_iff ℙ hG).mpr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((embedG_mem_iff ℙ hG).mpr h))

lemma embedG_succOrdM (α : M) :
    embedG ℙ hG (succOrdM α) = succOrdM (embedG ℙ hG α) := by
  apply extM; intro a
  rw [mem_embedG_iff ℙ hG, mem_succOrdM, mem_embedG_iff ℙ hG]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_succOrdM.mp hy with rfl | hyα
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hyα, rfl⟩
  · rintro (rfl | ⟨y, hyα, rfl⟩)
    · exact ⟨α, mem_succOrdM.mpr (Or.inl rfl), rfl⟩
    · exact ⟨y, mem_succOrdM.mpr (Or.inr hyα), rfl⟩

lemma embedG_omegaM : embedG ℙ hG (omegaM M) = omegaM (ForcingExt ℙ hG) := by
  have hord : IsOrdinalM (embedG ℙ hG (omegaM M)) := (embedG_isOrdinalM ℙ hG).mpr omegaM_isOrdinal
  have hlim : IsLimitOrdM (embedG ℙ hG (omegaM M)) := by
    refine ⟨hord, ⟨embedG ℙ hG (emptyM M), (embedG_mem_iff ℙ hG).mpr mem_omegaM_zero⟩,
      fun a ha => ?_⟩
    rcases (mem_embedG_iff ℙ hG a (omegaM M)).mp ha with ⟨n, hn, rfl⟩
    exact ⟨embedG ℙ hG (succOrdM n), (embedG_mem_iff ℙ hG).mpr (mem_omegaM_succ hn),
      (embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inl rfl))⟩
  rcases ord_trichotomy hord omegaM_isOrdinal with hlt | heq | hgt
  · exact (omegaM_minimal hlt hlim).elim
  · exact heq
  · rcases (mem_embedG_iff ℙ hG (omegaM (ForcingExt ℙ hG)) (omegaM M)).mp hgt with ⟨u, hu, heq⟩
    have hulim : IsLimitOrdM u := by
      have h1 : IsLimitOrdM (embedG ℙ hG u) := heq ▸ omegaM_isLimitOrd
      refine ⟨(embedG_isOrdinalM ℙ hG).mp h1.1, ?_, fun α hα => ?_⟩
      · obtain ⟨a, ha⟩ := h1.2.1
        rcases (mem_embedG_iff ℙ hG a u).mp ha with ⟨y, hy, rfl⟩
        exact ⟨y, hy⟩
      · obtain ⟨b, hbu, hαb⟩ := h1.2.2 (embedG ℙ hG α) ((embedG_mem_iff ℙ hG).mpr hα)
        rcases (mem_embedG_iff ℙ hG b u).mp hbu with ⟨β, hβu, rfl⟩
        exact ⟨β, hβu, (embedG_mem_iff ℙ hG).mp hαb⟩
    exact (omegaM_minimal hu hulim).elim

lemma embedG_isCardinalM_down {κ : M} (hκ : IsCardinalM (embedG ℙ hG κ)) : IsCardinalM κ := by
  refine ⟨(embedG_isOrdinalM ℙ hG).mp hκ.1, fun β hβ ⟨f, hf⟩ => ?_⟩
  exact hκ.2 (embedG ℙ hG β) ((embedG_mem_iff ℙ hG).mpr hβ)
    ⟨embedG ℙ hG f, (embedG_isBijM ℙ hG).mpr hf⟩

end Absoluteness

/-! ### 2. Internal Regular Cardinals & Function-Forcing Formulas -/

/-- `IsRegularCardM κ`: `κ` is an infinite cardinal in `M` with no bounded-domain cofinal map
`f : α → κ` (`α ∈ₘ κ`). -/
def IsRegularCardM (κ : M) : Prop :=
  IsInfCardinalM κ ∧ ∀ α f : M, α ∈ₘ κ → IsFuncM f α κ →
    ∃ δ : M, δ ∈ₘ κ ∧ ∀ i : M, i ∈ₘ α → (f ⬝ₘ i) ∈ₘ δ

/-- Every successor of an infinite cardinal is regular in `M ⊨ ZFC`. -/
theorem succCardM_isRegular {κ : M} (hκ : IsInfCardinalM κ) :
    IsRegularCardM (succCardM κ) := by
  have hsuc := succCardM_spec hκ.1
  have hinf : IsInfCardinalM (succCardM κ) :=
    ⟨hsuc.1, subM_trans hκ.2 (hsuc.1.1.1 κ hsuc.2.2.1)⟩
  refine ⟨hinf, fun α f hα hf => ?_⟩
  -- Set `δ := sUnionM (ranM f) ⊆ₘ succCardM κ`; change `δ ∈ₘ succCardM κ` via `cardLeM_sUnion`!
  have hδ_ord : IsOrdinalM (sUnionM (ranM f)) := by
    refine isOrdinalM_sUnion fun γ hγ => ?_
    rcases mem_ranM.mp hγ with ⟨i, hi⟩
    exact isOrdinalM_mem hsuc.1.1 (opairM_mem_prodM.mp (hf.1 _ hi)).2
  have hδ_sub : sUnionM (ranM f) ⊆ₘ succCardM κ := fun z hz => by
    rcases mem_sUnionM.mp hz with ⟨γ, hγ, hzγ⟩
    rcases mem_ranM.mp hγ with ⟨i, hi⟩
    exact hsuc.1.1.1 γ (opairM_mem_prodM.mp (hf.1 _ hi)).2 z hzγ
  have hα_le : CardLeM α κ := by
    have hc : cardM α ⊆ₘ κ := by
      have hlt : cardM α ∈ₘ succCardM κ := by
        rcases (ord_sub_iff (cardM_isCardinal α).1 (isOrdinalM_mem hsuc.1.1 hα)).mp
            (cardM_sub_ord (isOrdinalM_mem hsuc.1.1 hα)) with hlt | heq
        · exact hsuc.1.1.1 α hα _ hlt
        · rw [heq]; exact hα
      exact hsuc.2.2.2 _ hlt (cardM_isCardinal α)
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α))) (cardLeM_of_subM hc)
  have hran_le : CardLeM (ranM f) κ := by
    have hf_ran : IsFuncM f α (ranM f) :=
      ⟨fun p hp => by
        rcases mem_prodM.mp (hf.1 p hp) with ⟨i, hi, v, _, rfl⟩
        exact opairM_mem_prodM.mpr ⟨hi, mem_ranM.mpr ⟨i, hp⟩⟩,
       fun i hi => by
        obtain ⟨v, _, hiv, huniq⟩ := hf.2 i hi
        exact ⟨v, mem_ranM.mpr ⟨i, hiv⟩, hiv, huniq⟩⟩
    exact cardLeM_trans (cardLeM_of_surj hf_ran fun v hv => by
      rcases mem_ranM.mp hv with ⟨i, hi⟩
      exact ⟨i, (opairM_mem_prodM.mp (hf.1 _ hi)).1, appM_eq_of_mem hf_ran hi⟩) hα_le
  have hδ_le : CardLeM (sUnionM (ranM f)) κ := by
    refine cardLeM_sUnion hκ hran_le fun γ hγ => ?_
    rcases mem_ranM.mp hγ with ⟨i, hi⟩
    have hγs : γ ∈ₘ succCardM κ := (opairM_mem_prodM.mp (hf.1 _ hi)).2
    have hc : cardM γ ⊆ₘ κ := by
      have hlt : cardM γ ∈ₘ succCardM κ := by
        rcases (ord_sub_iff (cardM_isCardinal γ).1 (isOrdinalM_mem hsuc.1.1 hγs)).mp
            (cardM_sub_ord (isOrdinalM_mem hsuc.1.1 hγs)) with hlt | heq
        · exact hsuc.1.1.1 γ hγs _ hlt
        · rw [heq]; exact hγs
      exact hsuc.2.2.2 _ hlt (cardM_isCardinal γ)
    exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq γ))) (cardLeM_of_subM hc)
  have hδ_lt : sUnionM (ranM f) ∈ₘ succCardM κ := by
    rcases (ord_sub_iff hδ_ord hsuc.1.1).mp hδ_sub with hlt | heq
    · exact hlt
    · exact (not_cardLeM_of_ord_lt hsuc.1 hsuc.2.2.1 (heq ▸ hδ_le)).elim
  have hsucc_lt : succOrdM (sUnionM (ranM f)) ∈ₘ succCardM κ := by
    rcases ord_trichotomy (isOrdinalM_succ hδ_ord) hsuc.1.1 with hlt | heq | hgt
    · exact hlt
    · exfalso
      -- `succCardM κ` is an infinite cardinal, hence a limit ordinal (cannot equal `succOrdM δ`)!
      have hle_eq : CardLeM (succOrdM (sUnionM (ranM f))) κ := by
        have h1 : succOrdM (sUnionM (ranM f)) = insertM (sUnionM (ranM f)) (sUnionM (ranM f)) := by
          apply extM; intro z; rw [mem_succOrdM, mem_insertM]
        have hsing : CardLeM (singM (sUnionM (ranM f))) κ := by
          have h0κ : emptyM M ∈ₘ κ := zero_mem_of_ne_empty hκ.1.1 (fun h0 =>
            notMem_emptyM _ (h0 ▸ hκ.2 _ mem_omegaM_zero))
          refine ⟨mkFuncM (singM (sUnionM (ranM f))) (DefFn1.const (emptyM M)),
            isFuncM_mkFuncM _ fun _ _ => h0κ, fun x₁ hx₁ x₂ hx₂ _ => (mem_singM.mp hx₁).trans
              (mem_singM.mp hx₂).symm⟩
        have hsub : succOrdM (sUnionM (ranM f)) ⊆ₘ (singM (sUnionM (ranM f)) ∪ₘ sUnionM
          (ranM f)) := by
          intro z hz
          rcases mem_succOrdM.mp hz with rfl | hzd
          · exact mem_unionM.mpr (Or.inl (mem_singM.mpr rfl))
          · exact mem_unionM.mpr (Or.inr hzd)
        exact cardLeM_trans (cardLeM_of_subM hsub) (cardLeM_union hκ hsing hδ_le)
      exact not_cardLeM_of_ord_lt hsuc.1 hsuc.2.2.1 (heq ▸ hle_eq)
    · exfalso
      rcases mem_succOrdM.mp hgt with heq | hlt
      · exact mem_irreflM _ (heq ▸ hδ_lt)
      · exact mem_asymmM hlt hδ_lt
  refine ⟨succOrdM (sUnionM (ranM f)), hsucc_lt, fun i hi => ?_⟩
  have hsub_fi : (f ⬝ₘ i) ⊆ₘ sUnionM (ranM f) := fun z hz =>
    mem_sUnionM.mpr ⟨f ⬝ₘ i, mem_ranM.mpr ⟨i, opairM_appM_mem hf hi⟩, hz⟩
  rcases (ord_sub_iff (isOrdinalM_mem hsuc.1.1 (appM_mem hf hi)) hδ_ord).mp hsub_fi with hlt | heq
  · exact mem_succOrdM.mpr (Or.inr hlt)
  · exact mem_succOrdM.mpr (Or.inl heq)

/-- First-order formula `isFuncF 0 1 2` (`f : A → B`) in context `Fin 3`. -/
def funcFormula : ZFCLanguage.BoundedFormula Empty 3 := isFuncF 0 1 2

/-- First-order formula `memOpairF 0 1 2` (`⟨a, b⟩ ∈ f`) in context `Fin 3`. -/
def appCheckFormula : ZFCLanguage.BoundedFormula Empty 3 := memOpairF 0 1 2

lemma realize_funcFormula {A : Type*} [ZFCLanguage.Structure A] [A ⊨ ZFC] (f X Y : A) :
    funcFormula.Realize Empty.elim ![f, X, Y] ↔ IsFuncM f X Y := by
  simpa [funcFormula] using realize_isFuncF_iff (M := A) 0 1 2 Empty.elim ![f, X, Y]

lemma realize_appCheckFormula {A : Type*} [ZFCLanguage.Structure A] [A ⊨ ZFC] (f a b : A) :
    appCheckFormula.Realize Empty.elim ![f, a, b] ↔ opairM a b ∈ₘ f := by
  simp only [appCheckFormula, realize_memOpairF, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  constructor
  · rintro ⟨p, hpf, s₁, s₂, hs₁, hs₂, hp⟩
    have h1 : s₁ = singM a := extM fun z => (hs₁ z).trans mem_singM.symm
    have h2 : s₂ = pairM a b := extM fun z => (hs₂ z).trans mem_pairM.symm
    have hpeq : p = opairM a b := extM fun z => (hp z).trans (by rw [h1, h2, opairM, mem_pairM])
    exact hpeq ▸ hpf
  · intro h
    exact ⟨opairM a b, h, singM a, pairM a b, fun _ => mem_singM, fun _ => mem_pairM,
      fun _ => mem_pairM⟩

lemma def3_forces_appCheck (ℙ : ForcingPoset M) (fdot : M) :
    Def3 M (fun q a b => Forces ℙ q appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b]) := by
  have h4 : Def3 M (fun q ca cb => Forces ℙ q appCheckFormula ![fdot, ca, cb]) := by
    have h0 := definable_forces ℙ appCheckFormula
    have hre : Definable M (fun as : Fin 4 → M =>
        Forces ℙ (as 0) appCheckFormula ![as 3, as 1, as 2]) :=
      Definable.iff_of_equiv (fun as => by
        have hvec : (fun i : Fin 3 => as ((![0, 3, 1, 2] : Fin 4 → Fin 4) i.succ)) =
            ![as 3, as 1, as 2] := by
          funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
        simp only [Function.comp_apply, Matrix.cons_val_zero, hvec])
        (Definable.reindex (g := (![0, 3, 1, 2] : Fin 4 → Fin 4)) h0)
    exact (Definable.fix_last fdot hre).iff_of_equiv fun xs => by
      have hvec : ![(Fin.snoc xs fdot : Fin 4 → M) 3, (Fin.snoc xs fdot : Fin 4 → M) 1,
          (Fin.snoc xs fdot : Fin 4 → M) 2] = ![fdot, xs 1, xs 2] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      have h0' : (Fin.snoc xs fdot : Fin 4 → M) 0 = xs 0 := rfl
      rw [h0', hvec]
  have h5 : Definable M (fun ys : Fin 5 → M =>
      checkM ℙ (ys 1) = ys 3 ∧ checkM ℙ (ys 2) = ys 4 ∧
      Forces ℙ (ys 0) appCheckFormula ![fdot, ys 3, ys 4]) :=
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![1, 3]) (defFn1_checkM ℙ))).and
    ((Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![2, 4]) (defFn1_checkM ℙ))).and
    (Definable.iff_of_equiv (fun ys => by simp)
      (Definable.reindex (g := ![0, 3, 4]) h4)))
  have h4' : Definable M (fun xs : Fin 4 → M =>
      ∃ cb, checkM ℙ (xs 1) = xs 3 ∧ checkM ℙ (xs 2) = cb ∧
      Forces ℙ (xs 0) appCheckFormula ![fdot, xs 3, cb]) :=
    (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
  exact (Definable.ex h4').iff_of_equiv fun xs => by
    simp only [Fin.snoc]
    exact ⟨fun ⟨ca, cb, h1, h2, hf⟩ => by rw [← h1, ← h2] at hf; exact hf,
           fun h => ⟨checkM ℙ (xs 1), checkM ℙ (xs 2), rfl, rfl, h⟩⟩

/-- Suppose `p₀` forces `fdot` to be a function from the check name of `A` to that of `B`.
Two extensions of `p₀` that force different ground-model values at the check name of `a` are
incompatible. -/
lemma forces_appCheck_incompat [Countable M] (ℙ : ForcingPoset M) {p₀ q₁ q₂ fdot A B a b₁ b₂ : M}
    (hfdot : IsPName ℙ fdot)
    (hp₀ : Forces ℙ p₀ funcFormula ![fdot, checkM ℙ A, checkM ℙ B])
    (hq₁ : ple ℙ q₁ p₀) (hq₂ : ple ℙ q₂ p₀)
    (hf₁ : Forces ℙ q₁ appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b₁])
    (hf₂ : Forces ℙ q₂ appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b₂])
    (hne : b₁ ≠ b₂) : ¬ compat ℙ q₁ q₂ := by
  rintro ⟨r, hr, hrq₁, hrq₂⟩
  obtain ⟨H, hrH, hH⟩ := exists_generic_filter ℙ hr
  have hp₀H : p₀ ∈ H := hH.upward hrH (ple_mem_right ℙ hq₁) (ple_trans ℙ hrq₁ hq₁)
  have hq₁H : q₁ ∈ H := hH.upward hrH (ple_mem_left ℙ hq₁) hrq₁
  have hq₂H : q₂ ∈ H := hH.upward hrH (ple_mem_left ℙ hq₂) hrq₂
  let tupF : Fin 3 → PName ℙ := ![⟨fdot, hfdot⟩, ⟨checkM ℙ A, isPName_checkM ℙ A⟩, ⟨checkM ℙ B,
    isPName_checkM ℙ B⟩]
  have hfuncH : IsFuncM (mkExt ℙ hH ⟨fdot, hfdot⟩) (embedG ℙ hH A) (embedG ℙ hH B) := by
    rw [← realize_funcFormula]
    have hvec : (fun i : Fin 3 => mkExt ℙ hH (tupF i)) =
        ![mkExt ℙ hH ⟨fdot, hfdot⟩, embedG ℙ hH A, embedG ℙ hH B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [← hvec, truth_lemma ℙ hH funcFormula tupF]
    refine ⟨p₀, hp₀H, ?_⟩
    have hval : (fun i : Fin 3 => (tupF i).val) = ![fdot, checkM ℙ A, checkM ℙ B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rwa [hval]
  let tup1 : Fin 3 → PName ℙ := ![⟨fdot, hfdot⟩, ⟨checkM ℙ a, isPName_checkM ℙ a⟩, ⟨checkM ℙ b₁,
    isPName_checkM ℙ b₁⟩]
  let tup2 : Fin 3 → PName ℙ := ![⟨fdot, hfdot⟩, ⟨checkM ℙ a, isPName_checkM ℙ a⟩, ⟨checkM ℙ b₂,
    isPName_checkM ℙ b₂⟩]
  have hmem1 : opairM (embedG ℙ hH a) (embedG ℙ hH b₁) ∈ₘ mkExt ℙ hH ⟨fdot, hfdot⟩ := by
    rw [← realize_appCheckFormula]
    have hvec : (fun i : Fin 3 => mkExt ℙ hH (tup1 i)) =
        ![mkExt ℙ hH ⟨fdot, hfdot⟩, embedG ℙ hH a, embedG ℙ hH b₁] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [← hvec, truth_lemma ℙ hH appCheckFormula tup1]
    refine ⟨q₁, hq₁H, ?_⟩
    have hval : (fun i : Fin 3 => (tup1 i).val) = ![fdot, checkM ℙ a, checkM ℙ b₁] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rwa [hval]
  have hmem2 : opairM (embedG ℙ hH a) (embedG ℙ hH b₂) ∈ₘ mkExt ℙ hH ⟨fdot, hfdot⟩ := by
    rw [← realize_appCheckFormula]
    have hvec : (fun i : Fin 3 => mkExt ℙ hH (tup2 i)) =
        ![mkExt ℙ hH ⟨fdot, hfdot⟩, embedG ℙ hH a, embedG ℙ hH b₂] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [← hvec, truth_lemma ℙ hH appCheckFormula tup2]
    refine ⟨q₂, hq₂H, ?_⟩
    have hval : (fun i : Fin 3 => (tup2 i).val) = ![fdot, checkM ℙ a, checkM ℙ b₂] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rwa [hval]
  have heq : embedG ℙ hH b₁ = embedG ℙ hH b₂ :=
    (appM_eq_of_mem hfuncH hmem1).symm.trans (appM_eq_of_mem hfuncH hmem2)
  exact hne ((embedG_inj ℙ hH).mp heq)

/-- Below a condition `p₀` that forces `fdot` to be a function from the check name of `A`
to that of `B`, every `q ≤ p₀` has an extension deciding the value at the check name of `a`
as the check name of some `b ∈ₘ B`. -/
lemma decide_appCheck_exists [Countable M] (ℙ : ForcingPoset M) {p₀ q fdot A B a : M}
    (hfdot : IsPName ℙ fdot)
    (hp₀ : Forces ℙ p₀ funcFormula ![fdot, checkM ℙ A, checkM ℙ B])
    (hq : ple ℙ q p₀) (ha : a ∈ₘ A) :
    ∃ r b : M, ple ℙ r q ∧ b ∈ₘ B ∧ Forces ℙ r appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b] := by
  obtain ⟨H, hqH, hH⟩ := exists_generic_filter ℙ (ple_mem_left ℙ hq)
  have hp₀H : p₀ ∈ H := hH.upward hqH (ple_mem_right ℙ hq) hq
  let tupF : Fin 3 → PName ℙ := ![⟨fdot, hfdot⟩, ⟨checkM ℙ A, isPName_checkM ℙ A⟩, ⟨checkM ℙ B,
    isPName_checkM ℙ B⟩]
  have hfuncH : IsFuncM (mkExt ℙ hH ⟨fdot, hfdot⟩) (embedG ℙ hH A) (embedG ℙ hH B) := by
    rw [← realize_funcFormula]
    have hvec : (fun i : Fin 3 => mkExt ℙ hH (tupF i)) =
        ![mkExt ℙ hH ⟨fdot, hfdot⟩, embedG ℙ hH A, embedG ℙ hH B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [← hvec, truth_lemma ℙ hH funcFormula tupF]
    refine ⟨p₀, hp₀H, ?_⟩
    have hval : (fun i : Fin 3 => (tupF i).val) = ![fdot, checkM ℙ A, checkM ℙ B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rwa [hval]
  have hval_mem : (mkExt ℙ hH ⟨fdot, hfdot⟩ ⬝ₘ embedG ℙ hH a) ∈ₘ embedG ℙ hH B :=
    appM_mem hfuncH ((embedG_mem_iff ℙ hH).mpr ha)
  rcases (mem_embedG_iff ℙ hH _ B).mp hval_mem with ⟨b, hbB, hbeq⟩
  have hpair_in : opairM (embedG ℙ hH a) (embedG ℙ hH b) ∈ₘ mkExt ℙ hH ⟨fdot, hfdot⟩ :=
    hbeq ▸ opairM_appM_mem hfuncH ((embedG_mem_iff ℙ hH).mpr ha)
  let tup : Fin 3 → PName ℙ := ![⟨fdot, hfdot⟩, ⟨checkM ℙ a, isPName_checkM ℙ a⟩, ⟨checkM ℙ b,
    isPName_checkM ℙ b⟩]
  have hreal : appCheckFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hH (tup i)) := by
    have hvec : (fun i : Fin 3 => mkExt ℙ hH (tup i)) =
        ![mkExt ℙ hH ⟨fdot, hfdot⟩, embedG ℙ hH a, embedG ℙ hH b] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvec, realize_appCheckFormula]; exact hpair_in
  obtain ⟨u, huH, huf⟩ := (truth_lemma ℙ hH appCheckFormula tup).mp hreal
  obtain ⟨r, _, hrq, hru⟩ := hH.compat hqH huH
  have hval : (fun i : Fin 3 => (tup i).val) = ![fdot, checkM ℙ a, checkM ℙ b] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hval] at huf
  exact ⟨r, b, hrq, hbB, forces_le ℙ hru huf⟩

/-! ### 3. `κ`-Chain Condition (`IsKappaCCM`) and Preservation of Cardinals `≥ κ` -/

/-- `IsAntichainM ℙ A`: `A ⊆ₘ ℙ.P` is a set of pairwise incompatible conditions. -/
def IsAntichainM (ℙ : ForcingPoset M) (A : M) : Prop :=
  A ⊆ₘ ℙ.P ∧ ∀ p q : M, p ∈ₘ A → q ∈ₘ A → p ≠ q → ¬ compat ℙ p q

/-- `IsKappaCCM ℙ κ`: `κ` is an infinite cardinal and every antichain in `ℙ` has size `< κ`. -/
def IsKappaCCM (ℙ : ForcingPoset M) (κ : M) : Prop :=
  IsInfCardinalM κ ∧ ∀ A : M, IsAntichainM ℙ A → CardLtM A κ

/-- **`κ`-cc Covering Lemma**: if `ℙ` has the `κ`-chain condition and `f : embedG A → embedG B`
in `ForcingExt ℙ hG`, then there is a ground-model function `F : A → powersetM B` such that
`|F ⬝ₘ a| < κ` and `(f ⬝ₘ embedG a) ∈ₘ embedG (F ⬝ₘ a)` for all `a ∈ₘ A`. -/
theorem kappaCC_func_covering [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ A B : M} (hcc : IsKappaCCM ℙ κ)
    {f : ForcingExt ℙ hG} (hf : IsFuncM f (embedG ℙ hG A) (embedG ℙ hG B)) :
    ∃ F : M, IsFuncM F A (powersetM B) ∧
      (∀ a : M, a ∈ₘ A → CardLtM (F ⬝ₘ a) κ) ∧
      (∀ a : M, a ∈ₘ A → (f ⬝ₘ embedG ℙ hG a) ∈ₘ embedG ℙ hG (F ⬝ₘ a)) := by
  obtain ⟨fdot, rfl⟩ := Quotient.exists_rep f
  change IsFuncM (mkExt ℙ hG fdot) (embedG ℙ hG A) (embedG ℙ hG B) at hf
  let tupF : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ A, isPName_checkM ℙ A⟩, ⟨checkM ℙ B,
    isPName_checkM ℙ B⟩]
  have hrealF : funcFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hG (tupF i)) := by
    have hvec : (fun i : Fin 3 => mkExt ℙ hG (tupF i)) =
        ![mkExt ℙ hG fdot, embedG ℙ hG A, embedG ℙ hG B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvec, realize_funcFormula]; exact hf
  obtain ⟨p₀, hp₀G, hp₀F⟩ := (truth_lemma ℙ hG funcFormula tupF).mp hrealF
  have hvalF : (fun i : Fin 3 => (tupF i).val) = ![fdot.val, checkM ℙ A, checkM ℙ B] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hvalF] at hp₀F
  -- Define `Poss a := {b ∈ₘ B | ∃ q, ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.1, checkM a,
  -- checkM b]}`!
  have hPoss_rel : Def2 M (fun a b =>
      ∃ q : M, ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b]) := by
    have h3 : Def3 M (fun a b q => ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a,
      checkM ℙ b]) :=
      (Def3.of_def1_2 (Def1.of_def2_right p₀ (def2_ple ℙ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![2, 0, 1]) (def3_forces_appCheck ℙ fdot.val)))
    exact Def2.ex_of_def3 h3
  let Poss : M → M := fun a => sepM B (Def1.of_def2_left a hPoss_rel)
  have hPoss_mem : ∀ a b : M, b ∈ₘ Poss a ↔ b ∈ₘ B ∧
      ∃ q : M, ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b] :=
    fun _ _ => mem_sepM _
  have hPoss_def : DefFn1 M Poss := by
    have h3 : Def3 M (fun a S b => b ∈ₘ S ↔ b ∈ₘ B ∧
        ∃ q : M, ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b]) :=
      (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const B)).and
        (Def3.of_def2_02 hPoss_rel))
    exact (Def2.all_of_def3 h3).iff_of_equiv fun a S =>
      ⟨fun h => extM fun b => (hPoss_mem a b).trans (h b).symm,
       fun h b => by rw [← h]; exact hPoss_mem a b⟩
  set F := mkFuncM A hPoss_def
  have hF_mem : ∀ a : M, a ∈ₘ A → Poss a ∈ₘ powersetM B := fun _ _ => mem_powersetM.mpr (sepM_sub _)
  have hF_fn : IsFuncM F A (powersetM B) := isFuncM_mkFuncM hPoss_def hF_mem
  refine ⟨F, hF_fn, fun a ha => ?_, fun a ha => ?_⟩
  · -- Show `CardLtM (Poss a) κ` by picking an antichain `AC ⊆ₘ ℙ.P` indexed by `Poss a`!
    rw [appM_mkFuncM hPoss_def hF_mem ha]
    have hwit_rel : Def2 M (fun b q => ple ℙ q p₀ ∧ Forces ℙ q appCheckFormula ![fdot.val,
      checkM ℙ a, checkM ℙ b]) :=
      (Def2.of_def1_right (Def1.of_def2_right p₀ (def2_ple ℙ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![1, 0]) (Def2.of_def3_second a (def3_forces_appCheck ℙ
            fdot.val))))
    let wit : M → M := fun b => sepM ℙ.P (Def1.of_def2_left b hwit_rel)
    have hwit_mem : ∀ b q : M, q ∈ₘ wit b ↔ q ∈ₘ ℙ.P ∧ ple ℙ q p₀ ∧
        Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b] := fun _ _ => mem_sepM _
    have hwit_def : DefFn1 M wit := by
      have h3 : Def3 M (fun b W q => q ∈ₘ W ↔ q ∈ₘ ℙ.P ∧ ple ℙ q p₀ ∧
          Forces ℙ q appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b]) :=
        (Def3.of_def2_12 Def2.mem.swap).iff ((Def3.of_def1_2 (Def1.mem_const ℙ.P)).and
          (Def3.of_def2_02 hwit_rel))
      exact (Def2.all_of_def3 h3).iff_of_equiv fun b W =>
        ⟨fun h => extM fun q => (hwit_mem b q).trans (h q).symm,
         fun h q => by rw [← h]; exact hwit_mem b q⟩
    set Fam := imageM (Poss a) hwit_def
    have hFam_ne : ∀ W : M, W ∈ₘ Fam → ∃ q : M, q ∈ₘ W := by
      intro W hW
      rcases (mem_imageM hwit_def).mp hW with ⟨b, hb, rfl⟩
      obtain ⟨_, q, hqp₀, hqf⟩ := (hPoss_mem a b).mp hb
      exact ⟨q, (hwit_mem b q).mpr ⟨ple_mem_left ℙ hqp₀, hqp₀, hqf⟩⟩
    obtain ⟨ch, _, hch_mem⟩ := choiceM hFam_ne
    let pick : M → M := fun b => ch ⬝ₘ wit b
    have hpick_def : DefFn1 M pick := DefFn1.comp hwit_def (DefFn2.fix_left defFn2_appM ch)
    have hpick_spec : ∀ b : M, b ∈ₘ Poss a → ple ℙ (pick b) p₀ ∧
        Forces ℙ (pick b) appCheckFormula ![fdot.val, checkM ℙ a, checkM ℙ b] := by
      intro b hb
      have hw : wit b ∈ₘ Fam := (mem_imageM hwit_def).mpr ⟨b, hb, rfl⟩
      exact ((hwit_mem b _).mp (hch_mem _ hw)).2
    set AC := imageM (Poss a) hpick_def
    have hAC_anti : IsAntichainM ℙ AC := by
      refine ⟨fun q hq => ?_, fun q₁ q₂ hq₁ hq₂ hne => ?_⟩
      · rcases (mem_imageM hpick_def).mp hq with ⟨b, hb, rfl⟩
        exact ple_mem_left ℙ (hpick_spec b hb).1
      · rcases (mem_imageM hpick_def).mp hq₁ with ⟨b₁, hb₁, rfl⟩
        rcases (mem_imageM hpick_def).mp hq₂ with ⟨b₂, hb₂, rfl⟩
        have hbne : b₁ ≠ b₂ := fun h => hne (by rw [h])
        exact forces_appCheck_incompat ℙ fdot.property hp₀F
          (hpick_spec b₁ hb₁).1 (hpick_spec b₂ hb₂).1
          (hpick_spec b₁ hb₁).2 (hpick_spec b₂ hb₂).2 hbne
    have hAC_lt : CardLtM AC κ := hcc.2 AC hAC_anti
    have hPoss_le_AC : CardLeM (Poss a) AC := by
      refine ⟨mkFuncM (Poss a) hpick_def,
        isFuncM_mkFuncM hpick_def fun b hb => (mem_imageM hpick_def).mpr ⟨b, hb, rfl⟩,
        fun b₁ hb₁ b₂ hb₂ heq => ?_⟩
      rw [appM_mkFuncM hpick_def (fun b hb => (mem_imageM hpick_def).mpr ⟨b, hb, rfl⟩) hb₁,
          appM_mkFuncM hpick_def (fun b hb => (mem_imageM hpick_def).mpr ⟨b, hb, rfl⟩) hb₂] at heq
      by_contra hne
      have hinc := forces_appCheck_incompat ℙ fdot.property hp₀F
        (hpick_spec b₁ hb₁).1 (hpick_spec b₂ hb₂).1
        (hpick_spec b₁ hb₁).2 (hpick_spec b₂ hb₂).2 hne
      exact hinc ⟨pick b₁, ple_mem_left ℙ (hpick_spec b₁ hb₁).1,
        ple_refl ℙ (ple_mem_left ℙ (hpick_spec b₁ hb₁).1),
        by rw [← heq]; exact ple_refl ℙ (ple_mem_left ℙ (hpick_spec b₁ hb₁).1)⟩
    have hcard_lt : cardM AC ∈ₘ κ := by
      rw [← cardM_eq_self hcc.1.1]; exact cardM_lt_iff.mpr hAC_lt
    have hcard_le : cardM (Poss a) ⊆ₘ cardM AC := cardM_le_iff.mpr hPoss_le_AC
    have hcard_Poss_lt : cardM (Poss a) ∈ₘ κ := by
      rcases (ord_sub_iff (cardM_isCardinal _).1 (cardM_isCardinal _).1).mp hcard_le with hlt | heq
      · exact hcc.1.1.1.1 _ hcard_lt _ hlt
      · exact heq ▸ hcard_lt
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hcc.1.1]; exact hcard_Poss_lt)
  · -- Show `(mkExt fdot ⬝ₘ embedG a) ∈ₘ embedG (Poss a)`!
    rw [appM_mkFuncM hPoss_def hF_mem ha]
    change (mkExt ℙ hG fdot ⬝ₘ embedG ℙ hG a) ∈ₘ embedG ℙ hG (Poss a)
    have hvalB : (mkExt ℙ hG fdot ⬝ₘ embedG ℙ hG a) ∈ₘ embedG ℙ hG B :=
      appM_mem hf ((embedG_mem_iff ℙ hG).mpr ha)
    rcases (mem_embedG_iff ℙ hG _ B).mp hvalB with ⟨b, hbB, hbeq⟩
    rw [hbeq, embedG_mem_iff ℙ hG, hPoss_mem]
    refine ⟨hbB, ?_⟩
    have hpair_in : opairM (embedG ℙ hG a) (embedG ℙ hG b) ∈ₘ mkExt ℙ hG fdot :=
      hbeq ▸ opairM_appM_mem hf ((embedG_mem_iff ℙ hG).mpr ha)
    let tup : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ a, isPName_checkM ℙ a⟩, ⟨checkM ℙ b,
      isPName_checkM ℙ b⟩]
    have hreal : appCheckFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hG (tup i)) := by
      have hvec : (fun i : Fin 3 => mkExt ℙ hG (tup i)) =
          ![mkExt ℙ hG fdot, embedG ℙ hG a, embedG ℙ hG b] := by
        funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
      rw [hvec, realize_appCheckFormula]; exact hpair_in
    obtain ⟨u, huG, huf⟩ := (truth_lemma ℙ hG appCheckFormula tup).mp hreal
    obtain ⟨q, _, hqp₀, hqu⟩ := hG.compat hp₀G huG
    have hval : (fun i : Fin 3 => (tup i).val) = ![fdot.val, checkM ℙ a, checkM ℙ b] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hval] at huf
    exact ⟨q, hqp₀, forces_le ℙ hqu huf⟩

/-- **`κ`-cc Preservation of Regular Cardinals `≥ κ`**: if `ℙ` has the `κ`-cc and `lam ≥ κ` is
a regular cardinal in `M`, then `embedG ℙ hG lam` is a regular cardinal in `ForcingExt ℙ hG`. -/
theorem kappaCC_preserves_regular [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ lam : M} (hcc : IsKappaCCM ℙ κ)
    (hlam : IsRegularCardM lam) (hκ_le : κ ⊆ₘ lam) :
    IsRegularCardM (embedG ℙ hG lam) := by
  -- First show every `f : embedG α → embedG lam` (`α ∈ₘ lam`) is bounded in `embedG lam`!
  have hbound : ∀ α' f : ForcingExt ℙ hG, α' ∈ₘ embedG ℙ hG lam →
      IsFuncM f α' (embedG ℙ hG lam) →
      ∃ δ' : ForcingExt ℙ hG, δ' ∈ₘ embedG ℙ hG lam ∧ ∀ i : ForcingExt ℙ hG, i ∈ₘ α' →
        (f ⬝ₘ i) ∈ₘ δ' := by
    intro α' f hα' hf
    rcases (mem_embedG_iff ℙ hG α' lam).mp hα' with ⟨α, hα, rfl⟩
    obtain ⟨F, hF_fn, hF_lt, hF_cov⟩ := kappaCC_func_covering ℙ hG hcc hf
    -- For each `i ∈ₘ α`, `F ⬝ₘ i ⊆ₘ lam` has size `< κ ≤ lam`, hence is bounded below `lam` by
    -- regularity of `lam`!
    have hbd_i : ∀ i : M, i ∈ₘ α → ∃ δ : M, δ ∈ₘ lam ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ := by
      intro i hi
      have hFi_sub : (F ⬝ₘ i) ⊆ₘ lam := mem_powersetM.mp (appM_mem hF_fn hi)
      have hFi_lt_lam : cardM (F ⬝ₘ i) ∈ₘ lam := by
        have hlt_κ : cardM (F ⬝ₘ i) ∈ₘ κ := by
          rw [← cardM_eq_self hcc.1.1]; exact cardM_lt_iff.mpr (hF_lt i hi)
        exact hκ_le _ hlt_κ
      obtain ⟨e, he_bij⟩ := cardM_cardEq (F ⬝ₘ i)
      have he_lam : IsFuncM e (cardM (F ⬝ₘ i)) lam :=
        ⟨fun p hp => by
          rcases mem_prodM.mp (he_bij.1.1.1 p hp) with ⟨j, hj, y, hy, rfl⟩
          exact opairM_mem_prodM.mpr ⟨hj, hFi_sub y hy⟩,
         fun j hj => by
          obtain ⟨y, hy, hjy, huniq⟩ := he_bij.1.1.2 j hj
          exact ⟨y, hFi_sub y hy, hjy, huniq⟩⟩
      obtain ⟨δ, hδ, hδbd⟩ := hlam.2 (cardM (F ⬝ₘ i)) e hFi_lt_lam he_lam
      refine ⟨δ, hδ, fun y hy => ?_⟩
      obtain ⟨j, hj, hej⟩ := he_bij.2 y hy
      exact hej ▸ hδbd j hj
    -- Pick the least upper bound `supFi i ∈ₘ lam` via `ordMinM`!
    have hR : Def2 M (fun i δ => δ ∈ₘ lam ∧ ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ) := by
      have hFi : Def2 M (fun i y => y ∈ₘ (F ⬝ₘ i)) :=
        (Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM F)).and
          (Def3.of_def2_12 Def2.mem))).iff_of_equiv fun i y =>
          ⟨fun ⟨S, hS, hyS⟩ => by dsimp only at hS; rwa [hS], fun h => ⟨F ⬝ₘ i, rfl, h⟩⟩
      have hall : Def2 M (fun i δ => ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ δ) :=
        Def2.all_of_def3 ((Def3.of_def2_02 hFi).imp (Def3.of_def2_12 Def2.mem.swap))
      exact (Def2.of_def1_right (Def1.mem_const lam)).and hall
    let supFi : M → M := ordMinM _ hR
    have hsup_def : DefFn1 M supFi := defFn1_ordMinM hR
    have hsup_mem : ∀ i : M, i ∈ₘ α → supFi i ∈ₘ lam := fun i hi => by
      obtain ⟨δ, hδ, hδbd⟩ := hbd_i i hi
      exact (ordMinM_spec hR ⟨δ, isOrdinalM_mem hlam.1.1.1 hδ, hδ, hδbd⟩).2.1.1
    have hsup_bd : ∀ i : M, i ∈ₘ α → ∀ y : M, y ∈ₘ (F ⬝ₘ i) → y ∈ₘ supFi i := fun i hi => by
      obtain ⟨δ, hδ, hδbd⟩ := hbd_i i hi
      exact (ordMinM_spec hR ⟨δ, isOrdinalM_mem hlam.1.1.1 hδ, hδ, hδbd⟩).2.1.2
    obtain ⟨δ, hδ, hδbd⟩ := hlam.2 α (mkFuncM α hsup_def) hα (isFuncM_mkFuncM hsup_def hsup_mem)
    refine ⟨embedG ℙ hG δ, (embedG_mem_iff ℙ hG).mpr hδ, fun i' hi' => ?_⟩
    rcases (mem_embedG_iff ℙ hG i' α).mp hi' with ⟨i, hi, rfl⟩
    rcases (mem_embedG_iff ℙ hG _ (F ⬝ₘ i)).mp (hF_cov i hi) with ⟨y, hyFi, hyeq⟩
    rw [hyeq, embedG_mem_iff ℙ hG]
    have h1 : y ∈ₘ supFi i := hsup_bd i hi y hyFi
    have h2 : supFi i ∈ₘ δ := by
      have h := hδbd i hi
      rwa [appM_mkFuncM hsup_def hsup_mem hi] at h
    exact (isOrdinalM_mem hlam.1.1.1 hδ).1 _ h2 y h1
  -- From `hbound`, `embedG ℙ hG lam` is an infinite cardinal (cannot have a bijection from any
  -- `β' ∈ₘ embedG lam`)!
  have hcard : IsCardinalM (embedG ℙ hG lam) := by
    refine ⟨(embedG_isOrdinalM ℙ hG).mpr hlam.1.1.1, fun β' hβ' ⟨f, hf⟩ => ?_⟩
    obtain ⟨δ', hδ', hδbd⟩ := hbound β' f hβ' hf.1.1
    obtain ⟨i', hi', hfi'⟩ := hf.2 δ' hδ'
    exact mem_irreflM δ' (hfi' ▸ hδbd i' hi')
  refine ⟨⟨hcard, ?_⟩, hbound⟩
  rw [← embedG_omegaM ℙ hG]
  exact (embedG_subM ℙ hG).mpr hlam.1.2

/-- **`κ`-cc Preservation of All Cardinals `≥ κ`** (for regular `κ`): if `ℙ` has the `κ`-cc
with `κ` regular, then every cardinal `lam ≥ κ` in `M` remains a cardinal in `ForcingExt ℙ hG`. -/
theorem kappaCC_preserves_cardinals_ge [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ lam : M} (hcc : IsKappaCCM ℙ κ) (hκ_reg : IsRegularCardM κ)
    (hlam : IsCardinalM lam) (hκ_le : κ ⊆ₘ lam) :
    IsCardinalM (embedG ℙ hG lam) := by
  refine ⟨(embedG_isOrdinalM ℙ hG).mpr hlam.1, fun β' hβ' hbij => ?_⟩
  rcases (mem_embedG_iff ℙ hG β' lam).mp hβ' with ⟨β, hβ, rfl⟩
  -- Pick a regular cardinal `μ` with `κ ⊆ₘ μ` and `β ∈ₘ μ ⊆ₘ lam`!
  rcases ord_trichotomy (isOrdinalM_mem hlam.1 hβ) hκ_reg.1.1.1 with hβlt | hβeq | hβgt
  -- `β ∈ₘ κ ⊆ₘ lam`: `embedG κ` is a cardinal, yet `embedG κ ⊆ₘ embedG lam ≃ₘ embedG β`,
  -- contradiction!
  · have hκ_card : IsCardinalM (embedG ℙ hG κ) :=
      (kappaCC_preserves_regular ℙ hG hcc hκ_reg (subM_refl κ)).1.1
    have hle : CardLeM (embedG ℙ hG κ) (embedG ℙ hG β) :=
      cardLeM_trans (cardLeM_of_subM ((embedG_subM ℙ hG).mpr hκ_le))
        (cardLeM_of_cardEqM (cardEqM_symm hbij))
    exact not_cardLeM_of_ord_lt hκ_card ((embedG_mem_iff ℙ hG).mpr hβlt) hle
  · -- `β = κ`, so `κ ∈ₘ lam`, hence `succCardM κ ⊆ₘ lam` is regular and `β ∈ₘ succCardM κ`!
    set μ := succCardM κ
    have hμ_reg : IsRegularCardM μ := succCardM_isRegular hcc.1
    have hμ_card : IsCardinalM (embedG ℙ hG μ) :=
      (kappaCC_preserves_regular ℙ hG hcc hμ_reg (hμ_reg.1.1.1.1 κ (succCardM_spec
        hcc.1.1).2.2.1)).1.1
    have hμ_le_lam : μ ⊆ₘ lam := by
      rcases ord_trichotomy hμ_reg.1.1.1 hlam.1 with hlt | heq | hgt
      · exact hlam.1.1 _ hlt
      · rw [heq]; exact subM_refl _
      · exact (mem_irreflM _ ((succCardM_spec hcc.1.1).2.2.2 lam hgt hlam _ (hβeq ▸ hβ))).elim
    have hle : CardLeM (embedG ℙ hG μ) (embedG ℙ hG β) :=
      cardLeM_trans (cardLeM_of_subM ((embedG_subM ℙ hG).mpr hμ_le_lam))
        (cardLeM_of_cardEqM (cardEqM_symm hbij))
    exact not_cardLeM_of_ord_lt hμ_card
      ((embedG_mem_iff ℙ hG).mpr (hβeq ▸ (succCardM_spec hcc.1.1).2.2.1)) hle
  · -- `κ ∈ₘ β ∈ₘ lam`: take `μ := succCardM (cardM β)` (regular, `κ ⊆ₘ μ ⊆ₘ lam`, `β ∈ₘ μ`)!
    have hβ_inf : IsInfCardinalM (cardM β) := by
      have hκ_le_c : κ ⊆ₘ cardM β := by
        rw [← cardM_eq_self hcc.1.1]
        exact cardM_le_iff.mpr (cardLeM_of_subM ((isOrdinalM_mem hlam.1 hβ).1 κ hβgt))
      exact ⟨cardM_isCardinal β, subM_trans hcc.1.2 hκ_le_c⟩
    set μ := succCardM (cardM β)
    have hμ_reg : IsRegularCardM μ := succCardM_isRegular hβ_inf
    have hκ_le_μ : κ ⊆ₘ μ := by
      have hκ_le_c : κ ⊆ₘ cardM β := by
        rw [← cardM_eq_self hcc.1.1]
        exact cardM_le_iff.mpr (cardLeM_of_subM ((isOrdinalM_mem hlam.1 hβ).1 κ hβgt))
      exact subM_trans hκ_le_c (hμ_reg.1.1.1.1 _ (succCardM_spec (cardM_isCardinal β)).2.2.1)
    have hμ_card : IsCardinalM (embedG ℙ hG μ) :=
      (kappaCC_preserves_regular ℙ hG hcc hμ_reg hκ_le_μ).1.1
    have hβ_lt_μ : β ∈ₘ μ := by
      rcases ord_trichotomy (isOrdinalM_mem hlam.1 hβ) hμ_reg.1.1.1 with hlt | heq | hgt
      · exact hlt
      · exact (hμ_reg.1.1.2 _ (succCardM_spec (cardM_isCardinal β)).2.2.1 (heq ▸ cardM_cardEq
        β)).elim
      · exact (not_cardLeM_of_ord_lt hμ_reg.1.1 (succCardM_spec (cardM_isCardinal β)).2.2.1
          (cardLeM_trans (cardLeM_of_subM ((isOrdinalM_mem hlam.1 hβ).1 _ hgt))
            (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq β))))).elim
    have hμ_le_lam : μ ⊆ₘ lam := by
      rcases ord_trichotomy hμ_reg.1.1.1 hlam.1 with hlt | heq | hgt
      · exact hlam.1.1 _ hlt
      · rw [heq]; exact subM_refl _
      · have hlam_le_c : lam ⊆ₘ cardM β := (succCardM_spec (cardM_isCardinal β)).2.2.2 lam hgt hlam
        exact (not_cardLeM_of_ord_lt hlam hβ
          (cardLeM_trans (cardLeM_of_subM hlam_le_c) (cardLeM_of_cardEqM (cardM_cardEq β)))).elim
    have hle : CardLeM (embedG ℙ hG μ) (embedG ℙ hG β) :=
      cardLeM_trans (cardLeM_of_subM ((embedG_subM ℙ hG).mpr hμ_le_lam))
        (cardLeM_of_cardEqM (cardEqM_symm hbij))
    exact not_cardLeM_of_ord_lt hμ_card ((embedG_mem_iff ℙ hG).mpr hβ_lt_μ) hle

/-! ### 4. `κ`-Closure (`IsKappaClosedM`), No New `< κ`-Sequences, & Preservation of Cardinals `≤
  κ` -/

/-- `IsKappaClosedM ℙ κ`: `κ` is an infinite cardinal and every descending `< κ`-sequence
in `ℙ` has a lower bound in `ℙ`. -/
def IsKappaClosedM (ℙ : ForcingPoset M) (κ : M) : Prop :=
  IsInfCardinalM κ ∧
  ∀ γ s : M, IsOrdinalM γ → γ ∈ₘ κ → IsFuncM s γ ℙ.P →
    (∀ α β : M, α ∈ₘ γ → β ∈ₘ γ → α ∈ₘ β → ple ℙ (s ⬝ₘ β) (s ⬝ₘ α)) →
    ∃ q : M, q ∈ₘ ℙ.P ∧ ∀ α : M, α ∈ₘ γ → ple ℙ q (s ⬝ₘ α)

private theorem definable_deciding_step (ℙ : ForcingPoset M) (fdot q θ wo : M) :
    Def2 M (fun h idx => idx ∈ₘ θ ∧
    ple ℙ (fstM (wo ⬝ₘ idx)) q ∧
    (∀ β : M, β ∈ₘ domM h → ple ℙ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ β))) ∧
    Forces ℙ (fstM (wo ⬝ₘ idx)) appCheckFormula ![fdot, checkM ℙ (domM h), checkM ℙ (sndM
      (wo ⬝ₘ idx))]) := by
  have hwo1 : DefFn1 M (fun idx => fstM (wo ⬝ₘ idx)) :=
    DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_fstM
  have hwo2 : DefFn1 M (fun idx => sndM (wo ⬝ₘ idx)) :=
    DefFn1.comp (DefFn2.fix_left defFn2_appM wo) defFn1_sndM
  have hle_q : Def1 M (fun idx => ple ℙ (fstM (wo ⬝ₘ idx)) q) :=
    Def1.comp_fn hwo1 (Def1.of_def2_right q (def2_ple ℙ))
  have hle_prev : Def2 M (fun h idx => ∀ β : M, β ∈ₘ domM h →
      ple ℙ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ β))) := by
    have hβdom : Def2 M (fun h β => β ∈ₘ domM h) :=
      (Def2.ex_of_def3 ((Def3.of_def2_02 defFn1_domM).and (Def3.of_def2_12
        Def2.mem))).iff_of_equiv
        fun h _β => ⟨fun ⟨_d, hd, hm⟩ => hd ▸ hm, fun h' => ⟨domM h, rfl, h'⟩⟩
    have hle_β : Def3 M (fun h idx β => ple ℙ (fstM (wo ⬝ₘ idx)) (fstM (h ⬝ₘ β))) := by
      have h5 : Definable M (fun ys : Fin 5 → M =>
          fstM (wo ⬝ₘ ys 1) = ys 3 ∧ fstM (ys 0 ⬝ₘ ys 2) = ys 4 ∧ ple ℙ (ys 3) (ys 4)) := by
        have hfh : DefFn2 M (fun h β => fstM (h ⬝ₘ β)) := by
          have h4 : Definable M (fun as : Fin 4 → M => (as 0 ⬝ₘ as 1) = as 3 ∧ fstM (as 3) =
            as 2) :=
            (Definable.iff_of_equiv (fun as => by simp)
              (Definable.reindex (g := ![0, 1, 3]) defFn2_appM)).and
            (Definable.iff_of_equiv (fun as => by simp)
              (Definable.reindex (g := ![3, 2]) defFn1_fstM))
          exact (Definable.ex h4).iff_of_equiv fun as => by
            simp only [Fin.snoc]
            exact ⟨fun ⟨v, hv, hf'⟩ => hv ▸ hf', fun h' => ⟨as 0 ⬝ₘ as 1, rfl, h'⟩⟩
        exact (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := ![1, 3]) hwo1)).and
          ((Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := ![0, 2, 4]) hfh)).and
          (Definable.iff_of_equiv (fun ys => by simp)
            (Definable.reindex (g := ![3, 4]) (def2_ple ℙ))))
      have h4 : Definable M (fun xs : Fin 4 → M =>
          ∃ v, fstM (wo ⬝ₘ xs 1) = xs 3 ∧ fstM (xs 0 ⬝ₘ xs 2) = v ∧ ple ℙ (xs 3) v) :=
        (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨r, v, hr, hv, hle⟩ => by rw [← hr, ← hv] at hle; exact hle,
               fun h' => ⟨fstM (wo ⬝ₘ xs 1), fstM (xs 0 ⬝ₘ xs 2), rfl, rfl, h'⟩⟩
    exact Def2.all_of_def3 ((Def3.of_def2_02 hβdom).imp hle_β)
  have hfc : Def2 M (fun h idx =>
      Forces ℙ (fstM (wo ⬝ₘ idx)) appCheckFormula ![fdot, checkM ℙ (domM h), checkM ℙ (sndM
        (wo ⬝ₘ idx))]) := by
    have h5 : Definable M (fun ys : Fin 5 → M =>
        fstM (wo ⬝ₘ ys 1) = ys 2 ∧ domM (ys 0) = ys 3 ∧ sndM (wo ⬝ₘ ys 1) = ys 4 ∧
        Forces ℙ (ys 2) appCheckFormula ![fdot, checkM ℙ (ys 3), checkM ℙ (ys 4)]) :=
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![1, 2]) hwo1)).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![0, 3]) defFn1_domM)).and
      ((Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![1, 4]) hwo2)).and
      (Definable.iff_of_equiv (fun ys => by simp)
        (Definable.reindex (g := ![2, 3, 4]) (def3_forces_appCheck ℙ fdot)))))
    have h4 : Definable M (fun xs : Fin 4 → M =>
        ∃ b, fstM (wo ⬝ₘ xs 1) = xs 2 ∧ domM (xs 0) = xs 3 ∧ sndM (wo ⬝ₘ xs 1) = b ∧
        Forces ℙ (xs 2) appCheckFormula ![fdot, checkM ℙ (xs 3), checkM ℙ b]) :=
      (Definable.ex h5).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    have h3 : Def3 M (fun h idx r =>
        ∃ d b, fstM (wo ⬝ₘ idx) = r ∧ domM h = d ∧ sndM (wo ⬝ₘ idx) = b ∧
        Forces ℙ r appCheckFormula ![fdot, checkM ℙ d, checkM ℙ b]) :=
      (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
    exact (Def2.ex_of_def3 h3).iff_of_equiv fun h idx =>
      ⟨fun ⟨r, d, b, hr, hd, hb, hf'⟩ => by rw [← hr, ← hd, ← hb] at hf'; exact hf',
       fun h' => ⟨fstM (wo ⬝ₘ idx), domM h, sndM (wo ⬝ₘ idx), rfl, rfl, rfl, h'⟩⟩
  exact (Def2.of_def1_right (Def1.mem_const θ)).and
    ((Def2.of_def1_right hle_q).and (hle_prev.and hfc))

/-- **`κ`-Closure Sequence Theorem**: if `ℙ` is `κ`-closed, `γ ∈ₘ κ` is an ordinal, and
`f : embedG γ → embedG B` in `ForcingExt ℙ hG`, then `f = embedG g` for some `g : γ → B` in `M`. -/
theorem kappaClosed_no_new_seq [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ γ B : M} (hcl : IsKappaClosedM ℙ κ)
    (hγ_ord : IsOrdinalM γ) (hγ_lt : γ ∈ₘ κ)
    {f : ForcingExt ℙ hG} (hf : IsFuncM f (embedG ℙ hG γ) (embedG ℙ hG B)) :
    ∃ g : M, IsFuncM g γ B ∧ f = embedG ℙ hG g := by
  obtain ⟨fdot, rfl⟩ := Quotient.exists_rep f
  change IsFuncM (mkExt ℙ hG fdot) (embedG ℙ hG γ) (embedG ℙ hG B) at hf
  let tupF : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ γ, isPName_checkM ℙ γ⟩, ⟨checkM ℙ B,
    isPName_checkM ℙ B⟩]
  have hrealF : funcFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hG (tupF i)) := by
    have hvec : (fun i : Fin 3 => mkExt ℙ hG (tupF i)) =
        ![mkExt ℙ hG fdot, embedG ℙ hG γ, embedG ℙ hG B] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hvec, realize_funcFormula]; exact hf
  obtain ⟨p₀, hp₀G, hp₀F⟩ := (truth_lemma ℙ hG funcFormula tupF).mp hrealF
  have hvalF : (fun i : Fin 3 => (tupF i).val) = ![fdot.val, checkM ℙ γ, checkM ℙ B] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hvalF] at hp₀F
  -- Define `D := {r ∈ₘ ℙ.P | ∃ g ∈ₘ funsM γ B, ∀ α ∈ₘ γ, Forces ℙ r appCheckFormula ![fdot.1,
  -- checkM α, checkM (g ⬝ₘ α)]}`!
  have hD_def : Def1 M (fun r => ∃ g : M, g ∈ₘ funsM γ B ∧
      ∀ α : M, α ∈ₘ γ → Forces ℙ r appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ (g ⬝ₘ α)]) := by
    have h3_f : Def3 M (fun r g α => Forces ℙ r appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ
      (g ⬝ₘ α)]) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          (xs 1 ⬝ₘ xs 2) = xs 3 ∧ Forces ℙ (xs 0) appCheckFormula ![fdot.val, checkM ℙ (xs 2),
            checkM ℙ (xs 3)]) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![1, 2, 3]) defFn2_appM)).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := ![0, 2, 3]) (def3_forces_appCheck ℙ fdot.val)))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨b, hb, hf'⟩ => hb ▸ hf', fun h => ⟨xs 1 ⬝ₘ xs 2, rfl, h⟩⟩
    have h2_all : Def2 M (fun r g => ∀ α : M, α ∈ₘ γ →
        Forces ℙ r appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ (g ⬝ₘ α)]) :=
      Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const γ)).imp h3_f)
    exact Def1.ex_of_def2 ((Def2.of_def1_right (Def1.mem_const (funsM γ B))).and h2_all)
  set D := sepM ℙ.P hD_def
  -- Show `D` is dense below `p₀` using `transfinite_rec` + `IsKappaClosedM ℙ κ`!
  have hD_below : IsDenseBelowM ℙ D p₀ := by
    refine ⟨sepM_sub hD_def, fun q hq hqp₀ => ?_⟩
    -- Well-order `ℙ.P ×ₘ B` so `transfinite_rec` can make canonical deterministic choices!
    obtain ⟨θ, hθ_ord, wo, hwo_bij⟩ := well_order_exists (ℙ.P ×ₘ B)
    -- Step predicate `GoodStep h idx`: `idx ∈ₘ θ` and `wo ⬝ₘ idx = opairM r b` extends `q` and
    -- every `fstM (h ⬝ₘ β)`
    -- and forces `fdot` at the check name of `domM h` to equal the check name of `b`.
    have hGood_def := definable_deciding_step ℙ fdot.val q θ wo
    let stepFn : M → M := fun h => wo ⬝ₘ ordMinM _ hGood_def h
    have hstep_def : DefFn1 M stepFn :=
      DefFn1.comp (defFn1_ordMinM hGood_def) (DefFn2.fix_left defFn2_appM wo)
    obtain ⟨H, hH⟩ := transfinite_rec hstep_def γ hγ_ord
    -- Prove by `ord_ind` that `H ⬝ₘ α = opairM r_α b_α` is a valid descending deciding sequence!
    have hInv_def : Def1 M (fun α => α ∈ₘ γ →
        (H ⬝ₘ α) ∈ₘ (ℙ.P ×ₘ B) ∧
        ple ℙ (fstM (H ⬝ₘ α)) q ∧
        (∀ β : M, β ∈ₘ α → ple ℙ (fstM (H ⬝ₘ α)) (fstM (H ⬝ₘ β))) ∧
        Forces ℙ (fstM (H ⬝ₘ α)) appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ (sndM
          (H ⬝ₘ α))]) := by
      have hH1 : DefFn1 M (fun α => fstM (H ⬝ₘ α)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
      have hH2 : DefFn1 M (fun α => sndM (H ⬝ₘ α)) :=
        DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM
      have h1 : Def1 M (fun α => (H ⬝ₘ α) ∈ₘ (ℙ.P ×ₘ B)) :=
        Def1.comp_fn (DefFn2.fix_left defFn2_appM H) (Def1.mem_const (ℙ.P ×ₘ B))
      have h2 : Def1 M (fun α => ple ℙ (fstM (H ⬝ₘ α)) q) :=
        Def1.comp_fn hH1 (Def1.of_def2_right q (def2_ple ℙ))
      have h3 : Def1 M (fun α => ∀ β : M, β ∈ₘ α → ple ℙ (fstM (H ⬝ₘ α)) (fstM (H ⬝ₘ β))) := by
        have hle : Def2 M (fun α β => ple ℙ (fstM (H ⬝ₘ α)) (fstM (H ⬝ₘ β))) := by
          have h4 : Definable M (fun xs : Fin 4 → M =>
              fstM (H ⬝ₘ xs 0) = xs 2 ∧ fstM (H ⬝ₘ xs 1) = xs 3 ∧ ple ℙ (xs 2) (xs 3)) :=
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![0, 2]) hH1)).and
            ((Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 3]) hH1)).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![2, 3]) (def2_ple ℙ))))
          have h3' : Def3 M (fun α β r => ∃ s, fstM (H ⬝ₘ α) = r ∧ fstM (H ⬝ₘ β) = s ∧ ple ℙ r s) :=
            (Definable.ex h4).iff_of_equiv fun xs => by simp only [Fin.snoc]; rfl
          exact (Def2.ex_of_def3 h3').iff_of_equiv fun α β =>
            ⟨fun ⟨r, s, hr, hs, hle'⟩ => by rw [← hr, ← hs] at hle'; exact hle',
             fun h' => ⟨fstM (H ⬝ₘ α), fstM (H ⬝ₘ β), rfl, rfl, h'⟩⟩
        exact Def1.all_of_def2 (Def2.mem.swap.imp hle)
      have h4 : Def1 M (fun α => Forces ℙ (fstM (H ⬝ₘ α)) appCheckFormula ![fdot.val, checkM ℙ α,
        checkM ℙ (sndM (H ⬝ₘ α))]) := by
        have h3' : Def3 M (fun α r b => fstM (H ⬝ₘ α) = r ∧ sndM (H ⬝ₘ α) = b ∧
            Forces ℙ r appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ b]) :=
          (Def3.of_def2_01 hH1).and ((Def3.of_def2_02 hH2).and
            (Definable.iff_of_equiv (fun xs => by simp)
              (Definable.reindex (g := ![1, 0, 2]) (def3_forces_appCheck ℙ fdot.val))))
        exact (Def1.ex_of_def2 (Def2.ex_of_def3 h3')).iff_of_equiv fun α =>
          ⟨fun ⟨r, b, hr, hb, hf'⟩ => by rw [← hr, ← hb] at hf'; exact hf',
           fun h' => ⟨fstM (H ⬝ₘ α), sndM (H ⬝ₘ α), rfl, rfl, h'⟩⟩
      exact (Def1.mem_const γ).imp (h1.and (h2.and (h3.and h4)))
    have hH_ok : ∀ α : M, α ∈ₘ γ →
        (H ⬝ₘ α) ∈ₘ (ℙ.P ×ₘ B) ∧
        ple ℙ (fstM (H ⬝ₘ α)) q ∧
        (∀ β : M, β ∈ₘ α → ple ℙ (fstM (H ⬝ₘ α)) (fstM (H ⬝ₘ β))) ∧
        Forces ℙ (fstM (H ⬝ₘ α)) appCheckFormula ![fdot.val, checkM ℙ α, checkM ℙ (sndM
          (H ⬝ₘ α))] := by
      intro α hαγ
      refine ord_ind hInv_def (fun δ hδ ih hδγ => ?_) α (isOrdinalM_mem hγ_ord hαγ) hαγ
      -- Find a lower bound `u ≤ q` below `fstM (H ⬝ₘ β)` for all `β ∈ₘ δ` using `hcl`!
      have hu_ex : ∃ u : M, ple ℙ u q ∧ ∀ β : M, β ∈ₘ δ → ple ℙ u (fstM (H ⬝ₘ β)) := by
        by_cases hδ0 : δ = emptyM M
        · exact ⟨q, ple_refl ℙ hq, fun β hβ => (notMem_emptyM β (hδ0 ▸ hβ)).elim⟩
        · have h0δ : emptyM M ∈ₘ δ := zero_mem_of_ne_empty hδ hδ0
          have hs_def : DefFn1 M (fun β => fstM (H ⬝ₘ β)) :=
            DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
          have hs_mem : ∀ β : M, β ∈ₘ δ → fstM (H ⬝ₘ β) ∈ₘ ℙ.P := fun β hβ =>
            ple_mem_left ℙ (ih β hβ (hγ_ord.1 δ hδγ β hβ)).2.1
          set s := mkFuncM δ hs_def
          have hs_fn : IsFuncM s δ ℙ.P := isFuncM_mkFuncM hs_def hs_mem
          have hs_desc : ∀ β₁ β₂ : M, β₁ ∈ₘ δ → β₂ ∈ₘ δ → β₁ ∈ₘ β₂ → ple ℙ (s ⬝ₘ β₂) (s ⬝ₘ β₁) := by
            intro β₁ β₂ hβ₁ hβ₂ hlt
            rw [appM_mkFuncM hs_def hs_mem hβ₁, appM_mkFuncM hs_def hs_mem hβ₂]
            exact (ih β₂ hβ₂ (hγ_ord.1 δ hδγ β₂ hβ₂)).2.2.1 β₁ hlt
          obtain ⟨u, _, hubd⟩ := hcl.2 δ s hδ (hcl.1.1.1.1 γ hγ_lt δ hδγ) hs_fn hs_desc
          have hu_le : ∀ β : M, β ∈ₘ δ → ple ℙ u (fstM (H ⬝ₘ β)) := fun β hβ => by
            have h := hubd β hβ
            rwa [appM_mkFuncM hs_def hs_mem hβ] at h
          exact ⟨u, ple_trans ℙ (hu_le (emptyM M) h0δ) (ih (emptyM M) h0δ (hγ_ord.1 δ hδγ _
            h0δ)).2.1, hu_le⟩
      obtain ⟨u, huq, hubd⟩ := hu_ex
      obtain ⟨r, b, hru, hbB, hrf⟩ :=
        decide_appCheck_exists ℙ fdot.property hp₀F (ple_trans ℙ huq hqp₀) hδγ
      obtain ⟨idx₀, hidx₀θ, hwo₀⟩ := hwo_bij.2 (opairM r b) (opairM_mem_prodM.mpr ⟨ple_mem_left ℙ
        hru, hbB⟩)
      have hrest_fn := isFuncM_restrict hH.2.1 (hγ_ord.1 δ hδγ)
      have hdom_eq : domM (restrictM H δ) = δ := domM_eq_of_isFuncM hrest_fn
      have hex_good : ∃ idx : M, IsOrdinalM idx ∧ idx ∈ₘ θ ∧
          ple ℙ (fstM (wo ⬝ₘ idx)) q ∧
          (∀ β : M, β ∈ₘ domM (restrictM H δ) → ple ℙ (fstM (wo ⬝ₘ idx)) (fstM (restrictM H δ ⬝ₘ
            β))) ∧
          Forces ℙ (fstM (wo ⬝ₘ idx)) appCheckFormula
            ![fdot.val, checkM ℙ (domM (restrictM H δ)), checkM ℙ (sndM (wo ⬝ₘ idx))] := by
        refine ⟨idx₀, isOrdinalM_mem hθ_ord hidx₀θ, hidx₀θ, ?_, ?_, ?_⟩
        · rw [hwo₀, fstM_opairM]; exact ple_trans ℙ hru huq
        · intro β hβ
          rw [hdom_eq] at hβ
          rw [hwo₀, fstM_opairM, appM_restrict hH.2.1 (hγ_ord.1 δ hδγ) hβ]
          exact ple_trans ℙ hru (hubd β hβ)
        · rw [hwo₀, fstM_opairM, sndM_opairM, hdom_eq]; exact hrf
      have hsp := ordMinM_spec hGood_def hex_good
      rw [hH.2.2 δ hδγ]
      dsimp only [stepFn]
      refine ⟨appM_mem hwo_bij.1.1 hsp.2.1.1, hsp.2.1.2.1, fun β hβ => ?_, ?_⟩
      · have h := hsp.2.1.2.2.1 β (hdom_eq.symm ▸ hβ)
        rwa [appM_restrict hH.2.1 (hγ_ord.1 δ hδγ) hβ] at h
      · simpa only [hdom_eq] using hsp.2.1.2.2.2
    -- Now take a single lower bound `r* ≤ q` below `fstM (H ⬝ₘ α)` for all `α ∈ₘ γ`!
    have hr_ex : ∃ r : M, ple ℙ r q ∧ ∀ α : M, α ∈ₘ γ → ple ℙ r (fstM (H ⬝ₘ α)) := by
      by_cases hγ0 : γ = emptyM M
      · exact ⟨q, ple_refl ℙ hq, fun α hα => (notMem_emptyM α (hγ0 ▸ hα)).elim⟩
      · have h0γ : emptyM M ∈ₘ γ := zero_mem_of_ne_empty hγ_ord hγ0
        have hs_def : DefFn1 M (fun α => fstM (H ⬝ₘ α)) :=
          DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_fstM
        have hs_mem : ∀ α : M, α ∈ₘ γ → fstM (H ⬝ₘ α) ∈ₘ ℙ.P := fun α hα =>
          ple_mem_left ℙ (hH_ok α hα).2.1
        set s := mkFuncM γ hs_def
        have hs_fn : IsFuncM s γ ℙ.P := isFuncM_mkFuncM hs_def hs_mem
        have hs_desc : ∀ α₁ α₂ : M, α₁ ∈ₘ γ → α₂ ∈ₘ γ → α₁ ∈ₘ α₂ → ple ℙ (s ⬝ₘ α₂) (s ⬝ₘ α₁) := by
          intro α₁ α₂ hα₁ hα₂ hlt
          rw [appM_mkFuncM hs_def hs_mem hα₁, appM_mkFuncM hs_def hs_mem hα₂]
          exact (hH_ok α₂ hα₂).2.2.1 α₁ hlt
        obtain ⟨r, _, hrbd⟩ := hcl.2 γ s hγ_ord hγ_lt hs_fn hs_desc
        have hr_le : ∀ α : M, α ∈ₘ γ → ple ℙ r (fstM (H ⬝ₘ α)) := fun α hα => by
          have h := hrbd α hα
          rwa [appM_mkFuncM hs_def hs_mem hα] at h
        exact ⟨r, ple_trans ℙ (hr_le (emptyM M) h0γ) (hH_ok (emptyM M) h0γ).2.1, hr_le⟩
    obtain ⟨r, hrq, hrbd⟩ := hr_ex
    have hg_def : DefFn1 M (fun α => sndM (H ⬝ₘ α)) :=
      DefFn1.comp (DefFn2.fix_left defFn2_appM H) defFn1_sndM
    have hg_mem : ∀ α : M, α ∈ₘ γ → sndM (H ⬝ₘ α) ∈ₘ B := fun α hα => by
      rcases mem_prodM.mp (hH_ok α hα).1 with ⟨_, _, b, hb, heq⟩
      rw [heq, sndM_opairM]; exact hb
    set g := mkFuncM γ hg_def
    have hg_fn : IsFuncM g γ B := isFuncM_mkFuncM hg_def hg_mem
    refine ⟨r, (mem_sepM hD_def).mpr ⟨ple_mem_left ℙ hrq, g, mem_funsM.mpr hg_fn, fun α hα => ?_⟩,
      hrq⟩
    rw [appM_mkFuncM hg_def hg_mem hα]
    exact forces_le ℙ (hrbd α hα) (hH_ok α hα).2.2.2
  -- Generic filter `G` meets `D` below `p₀`!
  obtain ⟨r, hrG, hrD, _⟩ := hG.meets_denseBelow ℙ hp₀G hD_below
  obtain ⟨g, hg_funs, hrf⟩ := ((mem_sepM hD_def).mp hrD).2
  have hg_fn : IsFuncM g γ B := mem_funsM.mp hg_funs
  refine ⟨g, hg_fn, isFuncM_ext hf ((embedG_isFuncM ℙ hG).mpr hg_fn) fun a' ha' => ?_⟩
  rcases (mem_embedG_iff ℙ hG a' γ).mp ha' with ⟨α, hα, rfl⟩
  rw [embedG_appM ℙ hG hg_fn hα]
  let tup : Fin 3 → PName ℙ := ![fdot, ⟨checkM ℙ α, isPName_checkM ℙ α⟩, ⟨checkM ℙ (g ⬝ₘ α),
    isPName_checkM ℙ (g ⬝ₘ α)⟩]
  have hreal : appCheckFormula.Realize Empty.elim (fun i : Fin 3 => mkExt ℙ hG (tup i)) := by
    rw [truth_lemma ℙ hG appCheckFormula tup]
    refine ⟨r, hrG, ?_⟩
    have hval : (fun i : Fin 3 => (tup i).val) = ![fdot.val, checkM ℙ α, checkM ℙ (g ⬝ₘ α)] := by
      funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
    rw [hval]; exact hrf α hα
  have hvec : (fun i : Fin 3 => mkExt ℙ hG (tup i)) =
      ![mkExt ℙ hG fdot, embedG ℙ hG α, embedG ℙ hG (g ⬝ₘ α)] := by
    funext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [hvec, realize_appCheckFormula] at hreal
  exact appM_eq_of_mem hf hreal

/-- **`κ`-Closure Subset Corollary**: a `κ`-closed forcing adds no new subsets of any ordinal
`γ ∈ₘ κ`. -/
theorem kappaClosed_no_new_bounded_subset [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ γ : M} (hcl : IsKappaClosedM ℙ κ)
    (hγ_ord : IsOrdinalM γ) (hγ_lt : γ ∈ₘ κ)
    {X : ForcingExt ℙ hG} (hX : X ⊆ₘ embedG ℙ hG γ) :
    ∃ A : M, A ⊆ₘ γ ∧ X = embedG ℙ hG A := by
  classical
  -- Indicator function `χ : embedG γ → embedG (natToM M 2)`!
  let χFn : ForcingExt ℙ hG → ForcingExt ℙ hG := fun a =>
    if a ∈ₘ X then embedG ℙ hG (natToM M 1) else embedG ℙ hG (emptyM M)
  have hχ_def : DefFn1 (ForcingExt ℙ hG) χFn := by
    refine (((Def2.of_def1_left (Def1.mem_const X)).and
        (Def2.of_def1_right (Def1.eq_const (embedG ℙ hG (natToM M 1))))).or
      ((Def2.of_def1_left (Def1.mem_const X).not).and
        (Def2.of_def1_right (Def1.eq_const (embedG ℙ hG (emptyM M)))))).iff_of_equiv fun a y => ?_
    dsimp only [χFn]
    by_cases ha : a ∈ₘ X
    · simp only [ha, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false, eq_comm]
    · simp only [ha, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or, eq_comm]
  have hχ_mem : ∀ a : ForcingExt ℙ hG, a ∈ₘ embedG ℙ hG γ → χFn a ∈ₘ embedG ℙ hG (natToM M 2) := by
    intro a _
    dsimp only [χFn]
    split_ifs
    · exact (embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inl rfl))
    · exact (embedG_mem_iff ℙ hG).mpr (mem_succOrdM.mpr (Or.inr (mem_succOrdM.mpr (Or.inl rfl))))
  obtain ⟨g, hg_fn, hgeq⟩ := kappaClosed_no_new_seq ℙ hG hcl hγ_ord hγ_lt (isFuncM_mkFuncM hχ_def
    hχ_mem)
  have hA_def : Def1 M (fun α => (g ⬝ₘ α) = natToM M 1) :=
    Def1.comp_fn (DefFn2.fix_left defFn2_appM g) (Def1.eq_const (natToM M 1))
  set A := sepM γ hA_def
  refine ⟨A, sepM_sub hA_def, extM fun a => ?_⟩
  rw [mem_embedG_iff ℙ hG]
  have h1ne0 : natToM M 1 ≠ emptyM M := fun h0 => by
    have h0in1 : emptyM M ∈ₘ natToM M 1 := mem_succOrdM.mpr (Or.inl rfl)
    exact notMem_emptyM (emptyM M) (h0 ▸ h0in1)
  constructor
  · intro haX
    rcases (mem_embedG_iff ℙ hG a γ).mp (hX a haX) with ⟨α, hα, rfl⟩
    refine ⟨α, (mem_sepM hA_def).mpr ⟨hα, ?_⟩, rfl⟩
    have happ : (mkFuncM (embedG ℙ hG γ) hχ_def ⬝ₘ embedG ℙ hG α) = embedG ℙ hG (g ⬝ₘ α) := by
      rw [hgeq, embedG_appM ℙ hG hg_fn hα]
    rw [appM_mkFuncM hχ_def hχ_mem ((embedG_mem_iff ℙ hG).mpr hα)] at happ
    dsimp only [χFn] at happ
    simp only [haX, ↓reduceIte] at happ
    exact ((embedG_inj ℙ hG).mp happ).symm
  · rintro ⟨α, hαA, rfl⟩
    obtain ⟨hαγ, hgα⟩ := (mem_sepM hA_def).mp hαA
    have happ : (mkFuncM (embedG ℙ hG γ) hχ_def ⬝ₘ embedG ℙ hG α) = embedG ℙ hG (natToM M 1) := by
      rw [hgeq, embedG_appM ℙ hG hg_fn hαγ, hgα]
    rw [appM_mkFuncM hχ_def hχ_mem ((embedG_mem_iff ℙ hG).mpr hαγ)] at happ
    dsimp only [χFn] at happ
    by_contra hnot
    simp only [hnot, ↓reduceIte] at happ
    exact h1ne0 ((embedG_inj ℙ hG).mp happ.symm)

/-- **`κ`-Closure Preservation of Cardinals `≤ κ`**: if `ℙ` is `κ`-closed, then every cardinal
`μ ⊆ₘ κ` in `M` remains a cardinal in `ForcingExt ℙ hG`. -/
theorem kappaClosed_preserves_cardinals_le [Countable M] (ℙ : ForcingPoset M) {G : Set M}
    (hG : IsGenericFilter ℙ G) {κ μ : M} (hcl : IsKappaClosedM ℙ κ)
    (hμ : IsCardinalM μ) (hμ_le : μ ⊆ₘ κ) :
    IsCardinalM (embedG ℙ hG μ) := by
  refine ⟨(embedG_isOrdinalM ℙ hG).mpr hμ.1, fun β' hβ' ⟨f, hf⟩ => ?_⟩
  rcases (mem_embedG_iff ℙ hG β' μ).mp hβ' with ⟨β, hβ, rfl⟩
  obtain ⟨g, _, hgeq⟩ := kappaClosed_no_new_seq ℙ hG hcl (isOrdinalM_mem hμ.1 hβ) (hμ_le β hβ)
    hf.1.1
  rw [hgeq] at hf
  exact hμ.2 β hβ ⟨g, (embedG_isBijM ℙ hG).mp hf⟩

end Forcing
end Erdos1127
