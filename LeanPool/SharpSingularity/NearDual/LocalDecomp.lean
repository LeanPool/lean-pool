/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalDefs
public import LeanPool.SharpSingularity.Stopping.PairCount

/-!
# Decomposition of pairing expectations by local data

For an embedded vertex set `e : Fin s ↪ Fin M`, the pairings with a prescribed valid local
datum `φ` are those containing the `a = pairCntL φ` stub pairs it records, so there are
`pairCount (3M - 2a)` of them. Consequently the pairing expectation of a function of the
local datum is a weighted sum over valid local data, with weight
`pairCount (3M - 2a) / pairCount (3M) = 1 / ∏_{i<a} (3M - 2i - 1)`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {s : ℕ}

/-! ### The local pairs as a matching -/

section Abstract

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The stub pairs recorded by a local datum. -/
def locR (φ : Fin s × Fin 3 → LocTgt E s) : Finset (Sym2 (LocTgt E s)) :=
  univ.image fun x => s(Sum.inl x, φ x)

omit [DecidableEq E] [Fintype E] in
theorem inl_ne_of_valid {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) (x : Fin s × Fin 3) :
    (Sum.inl x : LocTgt E s) ≠ φ x := by
  classical
  intro h
  exact (hφ.2 x x h.symm).2 rfl

omit [Fintype E] in
theorem isMatching_locR {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    IsMatching (locR φ) := by
  refine ⟨fun e he => ?_, fun e he e' he' z hz hz' => ?_⟩
  · simp only [locR, mem_image, mem_univ, true_and] at he
    obtain ⟨x, rfl⟩ := he
    rw [Sym2.mk_isDiag_iff]
    exact inl_ne_of_valid hφ x
  · simp only [locR, mem_image, mem_univ, true_and] at he he'
    obtain ⟨x, rfl⟩ := he
    obtain ⟨x', rfl⟩ := he'
    rw [Sym2.mem_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · rw [Sum.inl.inj h]
    · -- `inl x = φ x'`
      have := (hφ.2 x' x h.symm).1
      rw [this, Sym2.eq_swap, h]
    · have := (hφ.2 x x' h).1
      rw [← h, this, Sym2.eq_swap]
    · rw [hφ.1 h]

omit [Fintype E] in
theorem matchSupport_locR (φ : Fin s × Fin 3 → LocTgt E s) :
    matchSupport (locR φ) = univ.image Sum.inl ∪ univ.image φ := by
  ext z
  simp only [mem_matchSupport, locR, mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨e, ⟨x, rfl⟩, hz⟩
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨_, ⟨x, rfl⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, ⟨x, rfl⟩, Sym2.mem_mk_right _ _⟩

omit [Fintype E] in
theorem card_matchSupport_locR {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    (matchSupport (locR φ)).card = 3 * s + extCnt φ := by
  classical
  rw [matchSupport_locR, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff,
    card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have h : univ.image φ \ univ.image Sum.inl = (univ.filter fun x => (φ x).isRight).image φ := by
    ext z
    simp only [mem_sdiff, mem_image, mem_univ, true_and, mem_filter, not_exists]
    constructor
    · rintro ⟨⟨x, rfl⟩, hn⟩
      refine ⟨x, ?_, rfl⟩
      cases hx : φ x with
      | inl y => exact absurd hx.symm (hn y)
      | inr _ => rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, fun y hy => ?_⟩
      rw [← hy] at hx
      simp at hx
  rw [h, card_image_of_injective _ hφ.1]
  unfold extCnt
  ring

omit [Fintype E] in
theorem two_mul_card_locR {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    2 * (locR φ).card = 3 * s + extCnt φ := by
  rw [← card_matchSupport (isMatching_locR hφ), card_matchSupport_locR hφ]

omit [DecidableEq E] [Fintype E] in
theorem two_mul_pairCntL {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    2 * pairCntL φ = 3 * s + extCnt φ := by
  classical
  unfold pairCntL
  rw [← two_mul_card_locR hφ, Nat.mul_div_cancel_left _ (by norm_num)]

omit [Fintype E] in
theorem card_locR {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    (locR φ).card = pairCntL φ := by
  have h1 := two_mul_card_locR hφ
  have h2 := two_mul_pairCntL hφ
  omega

omit [DecidableEq E] [Fintype E] in
theorem pairCntL_le {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    pairCntL φ ≤ 3 * s := by
  classical
  have h1 := two_mul_pairCntL hφ
  have h2 : extCnt φ ≤ 3 * s := by
    unfold extCnt
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  omega

end Abstract

/-! ### Matchings under injective maps -/

theorem isMatching_map {α β : Type*} {R : Finset (Sym2 α)}
    (hR : IsMatching R) (f : α ↪ β) :
    IsMatching (R.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩) := by
  classical
  refine ⟨fun e he => ?_, fun e he e' he' z hz hz' => ?_⟩
  · simp only [mem_map, Function.Embedding.coeFn_mk] at he
    obtain ⟨e0, he0, rfl⟩ := he
    rw [Sym2.isDiag_map f.injective]
    exact hR.1 e0 he0
  · simp only [mem_map, Function.Embedding.coeFn_mk] at he he'
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨e1, he1, rfl⟩ := he'
    rw [Sym2.mem_map] at hz hz'
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, hab⟩ := hz'
    rw [f.injective hab] at hb
    rw [hR.2 e0 he0 e1 he1 a ha hb]

/-! ### Pair membership for involutions -/

theorem isPairOf_mk_iff_inv {α : Type*} {σ : Equiv.Perm α} (hσ : ∀ x, σ (σ x) = x) {a b : α} :
    IsPairOf σ s(a, b) ↔ σ a = b := by
  constructor
  · intro h
    have := h a (Sym2.mem_mk_left a b)
    rw [this]
    exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left a b))
  · intro h z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · rw [h]
      exact (Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left z b))).symm
    · have h1 : σ z = a := by rw [← h, hσ]
      rw [h1]
      have h2 : s(z, Sym2.Mem.other hz) = s(z, a) := (Sym2.other_spec hz).trans Sym2.eq_swap
      exact (Sym2.congr_right.mp h2).symm

/-! ### Local data of pairings -/

section Model

variable {M : ℕ} (e : Fin s ↪ Fin M)

/-- The stub of `Fin M × Fin 3` named by a local target. -/
def tgtStub : LocTgt (Ext M e) s → Fin M × Fin 3
  | Sum.inl (i, k) => (e i, k)
  | Sum.inr (v, k) => (v.val, k)

theorem tgtStub_injective : Function.Injective (tgtStub e) := by
  rintro (⟨i, k⟩ | ⟨v, k⟩) (⟨i', k'⟩ | ⟨v', k'⟩) h <;> simp only [tgtStub, Prod.mk.injEq] at h
  · rw [e.injective h.1, h.2]
  · exact absurd ⟨i, h.1⟩ v'.property
  · exact absurd ⟨i', h.1.symm⟩ v.property
  · rw [Subtype.ext h.1, h.2]

/-- `tgtStub` as an embedding. -/
def tgtEmb : LocTgt (Ext M e) s ↪ Fin M × Fin 3 := ⟨tgtStub e, tgtStub_injective e⟩

theorem tgtStub_locOf (σ : Equiv.Perm (Fin M × Fin 3)) (x : Fin s × Fin 3) :
    tgtStub e (locOf e σ x) = σ (e x.1, x.2) := by
  unfold locOf
  split_ifs with h
  · simp only [tgtStub, Function.Embedding.left_inv_of_invOfMemRange]
  · rfl

theorem locOf_eq_iff (σ : Equiv.Perm (Fin M × Fin 3)) (φ : Fin s × Fin 3 → LocTgt (Ext M e) s) :
    locOf e σ = φ ↔ ∀ x, σ (e x.1, x.2) = tgtStub e (φ x) := by
  constructor
  · rintro rfl x; rw [tgtStub_locOf]
  · intro h; funext x
    exact tgtStub_injective e (by rw [tgtStub_locOf, h])

theorem locValid_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    LocValid (locOf e σ) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have h := congrArg (tgtStub e) hxy
    rw [tgtStub_locOf, tgtStub_locOf] at h
    have h2 := Prod.mk.inj (σ.injective h)
    exact Prod.ext (e.injective h2.1) h2.2
  · have h1 : σ (e x.1, x.2) = (e y.1, y.2) := by
      rw [← tgtStub_locOf, hxy]; rfl
    have h2 : σ (e y.1, y.2) = (e x.1, x.2) := by rw [← h1, (hσ _).1]
    refine ⟨tgtStub_injective e (by rw [tgtStub_locOf, h2]; rfl), fun hyx => ?_⟩
    subst hyx
    exact (hσ _).2 h1

/-- The stub pairs of a local datum, in `Fin M × Fin 3`. -/
def locRM (φ : Fin s × Fin 3 → LocTgt (Ext M e) s) : Finset (Sym2 (Fin M × Fin 3)) :=
  (locR φ).map ⟨Sym2.map (tgtEmb e), Sym2.map.injective (tgtEmb e).injective⟩

theorem containsPairs_locRM_iff {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ)
    (φ : Fin s × Fin 3 → LocTgt (Ext M e) s) :
    ContainsPairs σ (locRM e φ) ↔ locOf e σ = φ := by
  rw [locOf_eq_iff]
  have hmem : ∀ x, s((e x.1, x.2), tgtStub e (φ x)) ∈ locRM e φ := by
    intro x
    unfold locRM locR
    rw [mem_map]
    exact ⟨s(Sum.inl x, φ x), mem_image.mpr ⟨x, mem_univ _, rfl⟩, rfl⟩
  constructor
  · intro h x
    have := h _ (hmem x)
    rwa [isPairOf_mk_iff_inv (fun y => (hσ y).1)] at this
  · intro h e0 he0
    unfold locRM locR at he0
    rw [mem_map] at he0
    obtain ⟨z, hz, rfl⟩ := he0
    obtain ⟨x, -, rfl⟩ := mem_image.mp hz
    change IsPairOf σ s((e x.1, x.2), tgtStub e (φ x))
    rw [isPairOf_mk_iff_inv (fun y => (hσ y).1)]
    exact h x

theorem card_locOf_eq (_hM : Even (M * 3)) (φ : Fin s × Fin 3 → LocTgt (Ext M e) s)
    (hφ : LocValid φ) :
    ((pairings M 3).filter fun σ => locOf e σ = φ).card = pairCount (3 * M - 2 * pairCntL φ) := by
  classical
  have hR : IsMatching (locRM e φ) := isMatching_map (isMatching_locR hφ) (tgtEmb e)
  have hcard : (locRM e φ).card = pairCntL φ := by
    unfold locRM; rw [card_map, card_locR hφ]
  have h := card_containsPairs hR
  rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm M 3] at h
  rw [← h]
  congr 1
  rw [pairings_eq_allPairings]
  refine filter_congr fun σ hσ => ?_
  have hσ' : IsPairing σ := by
    rw [← pairings_eq_allPairings] at hσ; exact isPairing_of_mem hσ
  rw [containsPairs_locRM_iff e hσ']

open Classical in
theorem pairExp_locOf (hM : Even (M * 3)) (G : (Fin s × Fin 3 → LocTgt (Ext M e) s) → ℝ) :
    pairExp M 3 (fun σ => G (locOf e σ)) =
      ∑ φ ∈ univ.filter (fun φ => LocValid φ),
        G φ * ((pairCount (3 * M - 2 * pairCntL φ) : ℝ) / pairCount (3 * M)) := by
  unfold pairExp
  rw [← sum_fiberwise_of_maps_to (s := pairings M 3) (t := univ.filter (fun φ => LocValid φ))
    (g := locOf e) (fun σ hσ => by
      simp only [mem_filter, mem_univ, true_and]
      exact locValid_locOf e (isPairing_of_mem hσ)), sum_div]
  refine sum_congr rfl fun φ hφ => ?_
  simp only [mem_filter, mem_univ, true_and] at hφ
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul,
    card_locOf_eq e hM φ hφ, card_pairings, mul_comm M 3]
  ring

end Model

/-! ### The weight -/

theorem pairCount_ratio {M a : ℕ} (hM : Even (3 * M)) (h : 2 * a ≤ 3 * M) :
    (pairCount (3 * M - 2 * a) : ℝ) / pairCount (3 * M) =
      1 / ∏ i ∈ range a, ((3 * M - 2 * i - 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < pairCount (3 * M - 2 * a) := by
    have : Even (3 * M - 2 * a) := by
      rw [Nat.even_sub h]; simp [hM]
    exact_mod_cast pairCount_pos this
  rw [pairCount_eq_prod_mul h]
  push_cast
  rw [prod_congr rfl fun i _ => by rw [show 3 * M - 1 - 2 * i = 3 * M - 2 * i - 1 by omega]]
  field_simp

end SharpSingularity
