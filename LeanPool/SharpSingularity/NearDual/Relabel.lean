/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalDefs
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Relabelling the exterior: the double count over embeddings

For local data on exterior types `E` (`|E| = a`) and `E'` (`|E'| = b ≥ a`), every valid
datum `ψ` on `E'` visiting `k` exterior vertices is the relabelling `relab ι φ` of exactly
one datum `φ` for each of the `c(k)` embeddings `ι : E ↪ E'` whose range covers the visited
vertices, and `c(k) · C(b, k) = b^{(a)} · C(a, k)` by symmetry. Hence for relabelling-invariant
weights

`∑_{ψ valid on E'} G ψ = ∑_{φ valid on E} G' φ · b^{(k φ)} / a^{(k φ)}`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {s : ℕ}

section Basic

variable {E E' : Type*}

/-- The relabelling map on targets. -/
def tgtMap (ι : E ↪ E') : LocTgt E s → LocTgt E' s := Sum.map id (Prod.map ι id)

theorem tgtMap_injective (ι : E ↪ E') : Function.Injective (tgtMap (s := s) ι) := by
  intro t t' h
  rcases t with y | ⟨v, k⟩ <;> rcases t' with y' | ⟨v', k'⟩ <;>
    simp only [tgtMap, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      id, Prod.map, Prod.mk.injEq] at h
  · rw [h]
  · rw [ι.injective h.1, h.2]

theorem relab_eq_comp (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    relab ι φ = tgtMap ι ∘ φ := rfl

theorem tgtMap_eq_inl (ι : E ↪ E') (t : LocTgt E s) (y : Fin s × Fin 3) :
    tgtMap ι t = Sum.inl y ↔ t = Sum.inl y := by
  cases t <;> simp [tgtMap]

theorem locValid_relab_iff (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    LocValid (relab ι φ) ↔ LocValid φ := by
  unfold LocValid
  rw [relab_eq_comp, (tgtMap_injective ι).of_comp_iff]
  simp only [Function.comp_apply, tgtMap_eq_inl]

theorem locValid_relab (ι : E ↪ E') {φ : Fin s × Fin 3 → LocTgt E s} (h : LocValid φ) :
    LocValid (relab ι φ) := (locValid_relab_iff ι φ).mpr h

theorem locValid_of_relab (ι : E ↪ E') {φ : Fin s × Fin 3 → LocTgt E s}
    (h : LocValid (relab ι φ)) : LocValid φ := (locValid_relab_iff ι φ).mp h

theorem relab_injective (ι : E ↪ E') : Function.Injective (relab (s := s) ι) := by
  intro φ φ' h
  funext x
  exact tgtMap_injective ι (congrFun h x)

end Basic

section Supp

variable {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

open Classical in
/-- The exterior vertices visited by a local datum. -/
noncomputable def suppE (φ : Fin s × Fin 3 → LocTgt E s) : Finset E :=
  univ.filter fun v => ∃ x k, φ x = Sum.inr (v, k)

theorem mem_suppE {φ : Fin s × Fin 3 → LocTgt E s} {v : E} :
    v ∈ suppE φ ↔ ∃ x k, φ x = Sum.inr (v, k) := by
  classical
  unfold suppE
  simp

theorem extV_eq_card_suppE (φ : Fin s × Fin 3 → LocTgt E s) :
    extV φ = (suppE φ).card := by
  classical
  unfold extV
  congr 1
  ext v
  rw [mem_suppE, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    unfold cT at hj
    obtain ⟨kk, hkk⟩ := Finset.card_ne_zero.mp hj
    simp only [mem_filter, mem_univ, true_and] at hkk
    exact ⟨(j, kk.1), kk.2, hkk⟩
  · rintro ⟨⟨j, k⟩, k', h⟩
    refine ⟨j, ?_⟩
    unfold cT
    refine Finset.card_ne_zero.mpr ⟨(k, k'), ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact h

theorem suppE_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    suppE (relab ι φ) = (suppE φ).map ι := by
  ext v'
  rw [mem_suppE, mem_map]
  simp only [mem_suppE]
  constructor
  · rintro ⟨x, k, h⟩
    unfold relab at h
    rcases hφ : φ x with y | ⟨v, k''⟩
    · rw [hφ] at h; simp at h
    · rw [hφ] at h
      simp only [Sum.map_inr, Prod.map, id, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨v, ⟨x, k'', hφ⟩, h.1⟩
  · rintro ⟨v, ⟨x, k, h⟩, rfl⟩
    refine ⟨x, k, ?_⟩
    unfold relab
    rw [h]
    rfl

theorem card_suppE_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    (suppE (relab ι φ)).card = (suppE φ).card := by
  rw [suppE_relab, card_map]

theorem card_suppE_le (φ : Fin s × Fin 3 → LocTgt E s) : (suppE φ).card ≤ 3 * s := by
  classical
  let g : Fin s × Fin 3 → Finset E := fun x => (φ x).elim (fun _ => ∅) (fun p => {p.1})
  have hsub : suppE φ ⊆ univ.biUnion g := by
    intro v hv
    obtain ⟨x, k, h⟩ := mem_suppE.mp hv
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨x, by simp [g, h]⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have : ∀ x, (g x).card ≤ 1 := by
    intro x
    simp only [g]
    cases φ x <;> simp
  calc ∑ x, (g x).card ≤ ∑ _x : Fin s × Fin 3, 1 := sum_le_sum fun x _ => this x
    _ = 3 * s := by simp [mul_comm]

omit [DecidableEq E] [Fintype E] in
theorem exists_relab_eq (ι : E ↪ E') (ψ : Fin s × Fin 3 → LocTgt E' s)
    (h : (suppE ψ : Set E') ⊆ Set.range ι) : ∃ φ, relab ι φ = ψ := by
  classical
  have hx : ∀ x, ∃ t, tgtMap ι t = ψ x := by
    intro x
    rcases hψ : ψ x with y | ⟨v, k⟩
    · exact ⟨Sum.inl y, rfl⟩
    · obtain ⟨w, hw⟩ := h (mem_coe.mpr (mem_suppE.mpr ⟨x, k, hψ⟩))
      exact ⟨Sum.inr (w, k), by simp [tgtMap, hw]⟩
  exact ⟨fun x => Classical.choose (hx x), funext fun x => Classical.choose_spec (hx x)⟩

end Supp

section Count

variable {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

open Classical in
/-- `c(K)`: the embeddings whose range covers `K`. -/
noncomputable def coverCnt (E : Type*) [Fintype E] (K : Finset E') : ℕ :=
  (univ.filter fun ι : E ↪ E' => (K : Set E') ⊆ Set.range ι).card

omit [DecidableEq E'] [DecidableEq E] in
theorem coverCnt_le_of_card_eq {K K' : Finset E'} (hc : K.card = K'.card) :
    coverCnt E K ≤ coverCnt E K' := by
  classical
  let e : {x // x ∈ K} ≃ {x // x ∈ K'} := Fintype.equivOfCardEq (by simp [hc])
  let π : Equiv.Perm E' := e.extendSubtype
  have hπK : K.map π.toEmbedding = K' := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [card_map, hc])
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    exact Equiv.extendSubtype_mem e u hu
  unfold coverCnt
  refine card_le_card_of_injOn (fun ι => ι.trans π.toEmbedding) (fun ι hι => ?_)
    (fun ι₁ _ ι₂ _ h => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hι ⊢
    intro v' hv'
    rw [← hπK] at hv'
    obtain ⟨u, hu, rfl⟩ := mem_map.mp (mem_coe.mp hv')
    obtain ⟨w, hw⟩ := hι (mem_coe.mpr hu)
    exact ⟨w, by simp [hw]⟩
  · ext w
    have := congrArg (fun ι : E ↪ E' => ι w) h
    simpa using this

omit [DecidableEq E'] [DecidableEq E] in
theorem coverCnt_eq_of_card_eq {K K' : Finset E'} (hc : K.card = K'.card) :
    coverCnt E K = coverCnt E K' :=
  le_antisymm (coverCnt_le_of_card_eq hc) (coverCnt_le_of_card_eq hc.symm)

omit [DecidableEq E'] [DecidableEq E] in
theorem sum_coverCnt (k : ℕ) :
    ∑ K ∈ powersetCard k (univ : Finset E'), coverCnt E K =
      (Fintype.card E').descFactorial (Fintype.card E) * (Fintype.card E).choose k := by
  classical
  unfold coverCnt
  simp_rw [card_filter]
  rw [sum_comm]
  have : ∀ ι : E ↪ E', (∑ K ∈ powersetCard k (univ : Finset E'),
      if (K : Set E') ⊆ Set.range ι then 1 else 0) = (Fintype.card E).choose k := by
    intro ι
    rw [← card_filter]
    have hf : ((powersetCard k (univ : Finset E')).filter
        (fun K : Finset E' => (K : Set E') ⊆ Set.range ι) : Finset (Finset E')) =
        (powersetCard k (univ.map ι) : Finset (Finset E')) := by
      ext K
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hk, hK⟩
        refine ⟨fun v hv => ?_, hk⟩
        obtain ⟨w, rfl⟩ := hK (mem_coe.mpr hv)
        exact mem_map_of_mem _ (mem_univ w)
      · rintro ⟨hK, hk⟩
        refine ⟨hk, fun v hv => ?_⟩
        obtain ⟨w, _, rfl⟩ := mem_map.mp (hK (mem_coe.mp hv))
        exact ⟨w, rfl⟩
    rw [hf, card_powersetCard, card_map, card_univ]
  rw [sum_congr rfl fun ι _ => this ι, sum_const, card_univ, Fintype.card_embedding_eq,
    smul_eq_mul]

omit [DecidableEq E'] [DecidableEq E] in
/-- **The covering count**: `c(K) · C(b, k) = b^{(a)} · C(a, k)`. -/
theorem coverCnt_mul_choose (K : Finset E') :
    coverCnt E K * (Fintype.card E').choose K.card =
      (Fintype.card E').descFactorial (Fintype.card E) * (Fintype.card E).choose K.card := by
  classical
  rw [← sum_coverCnt K.card]
  have : ∀ K' ∈ powersetCard K.card (univ : Finset E'), coverCnt E K' = coverCnt E K :=
    fun K' hK' => coverCnt_eq_of_card_eq (mem_powersetCard.mp hK').2
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]

/-- The covering count as a real number. -/
noncomputable def coverR (a b k : ℕ) : ℝ := (b.descFactorial a * a.choose k : ℝ) / b.choose k

omit [DecidableEq E'] [DecidableEq E] in
theorem coverCnt_eq_coverR (K : Finset E') (hK : K.card ≤ Fintype.card E') :
    (coverCnt E K : ℝ) = coverR (Fintype.card E) (Fintype.card E') K.card := by
  classical
  unfold coverR
  have h := coverCnt_mul_choose (E := E) K
  have hc : ((Fintype.card E').choose K.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hK).ne'
  rw [eq_div_iff hc]
  exact_mod_cast h

theorem coverR_pos {a b k : ℕ} (hka : k ≤ a) (hab : a ≤ b) : 0 < coverR a b k := by
  unfold coverR
  have h1 : 0 < b.descFactorial a := Nat.descFactorial_pos.mpr hab
  have h2 : 0 < a.choose k := Nat.choose_pos hka
  have h3 : 0 < b.choose k := Nat.choose_pos (hka.trans hab)
  positivity

theorem descFactorial_div_coverR {a b k : ℕ} (hka : k ≤ a) (hab : a ≤ b) :
    (b.descFactorial a : ℝ) / coverR a b k = (b.descFactorial k : ℝ) / a.descFactorial k := by
  unfold coverR
  have h1 : (0 : ℝ) < b.descFactorial a := by exact_mod_cast Nat.descFactorial_pos.mpr hab
  have h2 : (0 : ℝ) < a.choose k := by exact_mod_cast Nat.choose_pos hka
  have h3 : (0 : ℝ) < b.choose k := by exact_mod_cast Nat.choose_pos (hka.trans hab)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Nat.descFactorial_eq_factorial_mul_choose b k, Nat.descFactorial_eq_factorial_mul_choose a k]
  push_cast
  field_simp

end Count

section Main

variable {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

open Classical in
omit [DecidableEq E] in
/-- The fibre of the relabelling map over `ψ` has `c(supp ψ)` members. -/
theorem card_relab_fibre {ψ : Fin s × Fin 3 → LocTgt E' s} (hψ : LocValid ψ) :
    ((univ ×ˢ univ.filter (fun φ : Fin s × Fin 3 → LocTgt E s => LocValid φ)).filter
      (fun p : (E ↪ E') × (Fin s × Fin 3 → LocTgt E s) => relab p.1 p.2 = ψ)).card =
      coverCnt E (suppE ψ) := by
  classical
  unfold coverCnt
  refine card_nbij' (fun p => p.1)
    (fun ι => (ι, if h : (suppE ψ : Set E') ⊆ Set.range ι then
      Classical.choose (exists_relab_eq ι ψ h) else fun x => Sum.inl x)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, mem_univ, mem_filter, true_and, Set.mem_ofPred_eq] at hp ⊢
    rw [← hp.2, suppE_relab, coe_map]
    exact Set.image_subset_range _ _
  · intro ι hι
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hι
    have hspec := Classical.choose_spec (exists_relab_eq ι ψ hι)
    simp only [coe_filter, mem_product, mem_univ, mem_filter, true_and, Set.mem_ofPred_eq,
      hι, ↓reduceDIte]
    exact ⟨locValid_of_relab ι (by rw [hspec]; exact hψ), hspec⟩
  · intro p hp
    simp only [coe_filter, mem_product, mem_univ, mem_filter, true_and, Set.mem_ofPred_eq] at hp
    have hcov : (suppE ψ : Set E') ⊆ Set.range p.1 := by
      rw [← hp.2, suppE_relab, coe_map]
      exact Set.image_subset_range _ _
    have hspec := Classical.choose_spec (exists_relab_eq p.1 ψ hcov)
    simp only [hcov, ↓reduceDIte]
    refine Prod.ext rfl ?_
    exact relab_injective p.1 (hspec.trans hp.2.symm)
  · intro ι _
    rfl

open Classical in
omit [DecidableEq E'] in
/-- **The relabelling double count.** For weights `G` on local data over `E'` whose value on
`relab ι φ` is `G' φ` for every embedding `ι`, summing over valid data:
`∑_ψ G ψ = ∑_φ G' φ · b^{(k φ)} / a^{(k φ)}`, `k φ = |supp φ|`, `a = |E|`, `b = |E'|`. -/
theorem sum_valid_relab (hab : 3 * s ≤ Fintype.card E) (hcard : Fintype.card E ≤ Fintype.card E')
    (G : (Fin s × Fin 3 → LocTgt E' s) → ℝ) (G' : (Fin s × Fin 3 → LocTgt E s) → ℝ)
    (hG : ∀ (ι : E ↪ E') φ, LocValid φ → G (relab ι φ) = G' φ) :
    ∑ ψ ∈ univ.filter (fun ψ => LocValid ψ), G ψ =
      ∑ φ ∈ univ.filter (fun φ => LocValid φ), G' φ *
        (((Fintype.card E').descFactorial (suppE φ).card : ℝ) /
          (Fintype.card E).descFactorial (suppE φ).card) := by
  classical
  have hkE : ∀ φ : Fin s × Fin 3 → LocTgt E s, (suppE φ).card ≤ Fintype.card E :=
    fun φ => (card_suppE_le φ).trans hab
  have hkE' : ∀ ψ : Fin s × Fin 3 → LocTgt E' s, (suppE ψ).card ≤ Fintype.card E :=
    fun ψ => (card_suppE_le ψ).trans hab
  -- the normalised weight
  let H : (Fin s × Fin 3 → LocTgt E' s) → ℝ := fun ψ =>
    G ψ / coverR (Fintype.card E) (Fintype.card E') (suppE ψ).card
  set V := univ.filter (fun φ : Fin s × Fin 3 → LocTgt E s => LocValid φ)
  set V' := univ.filter (fun ψ : Fin s × Fin 3 → LocTgt E' s => LocValid ψ)
  set P := (univ : Finset (E ↪ E')) ×ˢ V
  -- double count of `∑_{(ι, φ)} H (relab ι φ)`
  have hmaps : ∀ p ∈ P, relab p.1 p.2 ∈ V' := by
    intro p hp
    simp only [P, V, V', mem_product, mem_univ, mem_filter, true_and] at hp ⊢
    exact locValid_relab p.1 hp
  have h1 : ∑ p ∈ P, H (relab p.1 p.2) = ∑ ψ ∈ V', G ψ := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun ψ hψ => ?_
    have hψv : LocValid ψ := (mem_filter.mp hψ).2
    rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], sum_const, nsmul_eq_mul,
      card_relab_fibre hψv]
    have hcov := coverCnt_eq_coverR (E := E) (suppE ψ) ((hkE' ψ).trans hcard)
    rw [hcov]
    have hpos := coverR_pos (hkE' ψ) hcard
    simp only [H]
    field_simp
  have h2 : ∑ p ∈ P, H (relab p.1 p.2) =
      ∑ φ ∈ V, G' φ * (((Fintype.card E').descFactorial (suppE φ).card : ℝ) /
        (Fintype.card E).descFactorial (suppE φ).card) := by
    rw [sum_product, sum_comm]
    refine sum_congr rfl fun φ hφ => ?_
    have hφv : LocValid φ := (mem_filter.mp hφ).2
    have : ∀ ι : E ↪ E', H (relab ι φ) =
        G' φ / coverR (Fintype.card E) (Fintype.card E') (suppE φ).card := by
      intro ι
      simp only [H]
      rw [hG ι φ hφv, card_suppE_relab]
    rw [sum_congr rfl fun ι _ => this ι, sum_const, card_univ, Fintype.card_embedding_eq,
      nsmul_eq_mul, ← descFactorial_div_coverR (hkE φ) hcard]
    ring
  rw [← h1, h2]

end Main

end SharpSingularity
