/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LocalDefs

/-!
# Local tallies: globalization, relabelling invariance, constraints

* (A) At an embedded set `S = e(Fin s)`, the global tallies (`hCnt`, `zSet`, `jSet`, `hSet`,
  `mCnt`, `mHCnt`) and local kernels `kerOn` of `pairMat σ` agree with the local ones of the
  local datum `locOf e σ`.
* (B) All local quantities are invariant under relabelling of the exterior.
* (C) For valid local data: `|Z| + |J| + |H| = s`, `m = |J| + m_H`, `2|H| ≤ m_H ≤ 3|H|`, and
  the exponent inequality `a - v' ≥ (3s - m)/2` used in estimate (10).
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {s : ℕ}

section General

theorem card_filter_emb {α β : Type*} [Fintype α] [Fintype β] (f : α ↪ β) (P : β → Prop)
    [DecidablePred P] (hP : ∀ b, P b → b ∈ Set.range f) :
    (univ.filter P).card = (univ.filter fun a => P (f a)).card := by
  classical
  have : univ.filter P = (univ.filter fun a => P (f a)).map f := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hb
      obtain ⟨a, rfl⟩ := hP b hb
      exact ⟨a, hb, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  rw [this, card_map]

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β) (P : β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun a => P (f a)).card :=
  card_filter_emb f.toEmbedding P fun b _ => ⟨f.symm b, by simp⟩

theorem card_filter_eq_one_of_sum {f : Fin s → ℕ} (h : ∑ j, f j = 1) :
    (univ.filter fun j => f j = 1).card = 1 := by
  obtain ⟨j0, hj0⟩ : ∃ j0, f j0 ≠ 0 := by
    by_contra hne
    push Not at hne
    rw [sum_eq_zero fun j _ => hne j] at h
    exact zero_ne_one h
  have hle : ∀ j, f j ≤ 1 := fun j => h ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h0 : f j0 = 1 := by have := hle j0; omega
  have hz : ∀ j, j ≠ j0 → f j = 0 := by
    intro j hj
    have := sum_le_sum_of_subset (f := f) (subset_univ {j0, j})
    rw [sum_pair (Ne.symm hj), h, h0] at this
    omega
  rw [card_eq_one]
  refine ⟨j0, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hj; by_contra hne; rw [hz j hne] at hj; exact zero_ne_one hj
  · rintro rfl; exact h0

end General

/-! ### (B) Relabelling invariance -/

section Relab

variable {E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Relabelling of rows (targets). -/
def relT (ι : E ↪ E') : (Fin s ⊕ E) ↪ (Fin s ⊕ E') :=
  ⟨Sum.map id ι, fun a b h => by
    rcases a with a | a <;> rcases b with b | b <;> simp_all [ι.injective.eq_iff]⟩

omit [DecidableEq E'] [DecidableEq E] [Fintype E'] [Fintype E] in
@[simp] theorem relT_apply (ι : E ↪ E') (t : Fin s ⊕ E) : relT ι t = Sum.map id ι t := by
  classical
  exact rfl

omit [DecidableEq E'] [DecidableEq E] [Fintype E'] [Fintype E] in
theorem relab_eq_tagT (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) (x : Fin s × Fin 3)
    (t : Fin s ⊕ E) (k : Fin 3) :
    relab ι φ x = tagT (Sum.map id ι t) k ↔ φ x = tagT t k := by
  classical
  unfold relab
  rcases φ x with ⟨i, k'⟩ | ⟨v, k'⟩ <;> rcases t with i' | v' <;>
    simp [tagT, ι.injective.eq_iff]

omit [DecidableEq E'] [DecidableEq E] [Fintype E'] [Fintype E] in
theorem relab_ne_inr (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) (x : Fin s × Fin 3)
    {w : E'} (hw : w ∉ Set.range ι) (k : Fin 3) : relab ι φ x ≠ Sum.inr (w, k) := by
  classical
  unfold relab
  rcases φ x with ⟨i, k'⟩ | ⟨v, k'⟩
  · simp
  · intro h
    simp only [Sum.map_inr, Prod.map, id, Sum.inr.injEq, Prod.mk.injEq] at h
    exact hw ⟨v, h.1⟩

omit [Fintype E'] [Fintype E] in
theorem cT_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) (t : Fin s ⊕ E) (j : Fin s) :
    cT (relab ι φ) (Sum.map id ι t) j = cT φ t j := by
  unfold cT
  congr 1
  exact filter_congr fun kk _ => relab_eq_tagT ι φ _ t kk.2

omit [DecidableEq E] [Fintype E'] [Fintype E] in
theorem cT_relab_out (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) {t' : Fin s ⊕ E'}
    (ht : t' ∉ Set.range (relT (s := s) ι)) (j : Fin s) : cT (relab ι φ) t' j = 0 := by
  classical
  rcases t' with i | w
  · exact absurd ⟨Sum.inl i, rfl⟩ ht
  · have hw : w ∉ Set.range ι := by
      rintro ⟨v, rfl⟩; exact ht ⟨Sum.inr v, rfl⟩
    unfold cT
    rw [card_eq_zero, filter_eq_empty_iff]
    intro kk _
    exact relab_ne_inr ι φ _ hw kk.2

omit [Fintype E'] [Fintype E] in
theorem rowL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) (t : Fin s ⊕ E) :
    rowL (relab ι φ) (Sum.map id ι t) = rowL φ t := by
  unfold rowL; exact sum_congr rfl fun j _ => cT_relab ι φ t j

omit [DecidableEq E] [Fintype E'] [Fintype E] in
theorem rowL_relab_out (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) {t' : Fin s ⊕ E'}
    (ht : t' ∉ Set.range (relT (s := s) ι)) : rowL (relab ι φ) t' = 0 := by
  classical
  unfold rowL; exact sum_eq_zero fun j _ => cT_relab_out ι φ ht j

theorem hL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    hL (relab ι φ) = hL φ := by
  funext j
  unfold hL
  rw [card_filter_emb (relT ι)]
  · congr 1
    exact filter_congr fun t _ => by simp only [relT_apply, rowL_relab, cT_relab]
  · intro t' ht'
    by_contra hout
    rw [rowL_relab_out ι φ hout] at ht'
    exact zero_ne_one ht'.1

theorem zL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) : zL (relab ι φ) = zL φ := by
  unfold zL; rw [hL_relab]

theorem jL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) : jL (relab ι φ) = jL φ := by
  unfold jL; rw [hL_relab]

theorem hSetL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    hSetL (relab ι φ) = hSetL φ := by
  unfold hSetL; rw [hL_relab]

theorem mL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) : mL (relab ι φ) = mL φ := by
  unfold mL
  rw [card_filter_emb (relT ι)]
  · congr 1
    exact filter_congr fun t _ => by simp only [relT_apply, rowL_relab]
  · intro t' ht'
    by_contra hout
    rw [rowL_relab_out ι φ hout] at ht'
    exact zero_ne_one ht'

theorem mHL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) : mHL (relab ι φ) = mHL φ := by
  unfold mHL; rw [hSetL_relab, hL_relab]

omit [DecidableEq E'] [DecidableEq E] [Fintype E'] [Fintype E] in
theorem extCnt_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    extCnt (relab ι φ) = extCnt φ := by
  classical
  unfold extCnt relab
  congr 1
  exact filter_congr fun x _ => by rw [Sum.isRight_map]

omit [DecidableEq E'] [DecidableEq E] [Fintype E'] [Fintype E] in
theorem pairCntL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    pairCntL (relab ι φ) = pairCntL φ := by
  classical
  unfold pairCntL; rw [extCnt_relab]

theorem extV_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    extV (relab ι φ) = extV φ := by
  unfold extV
  rw [card_filter_emb ι]
  · congr 1
    exact filter_congr fun v _ => by
      simp only [show (Sum.inr (ι v) : Fin s ⊕ E') = Sum.map id ι (Sum.inr v) from rfl, cT_relab]
  · intro w ⟨j, hj⟩
    by_contra hw
    exact hj (cT_relab_out ι φ (t' := Sum.inr w) (by
      rintro ⟨t, ht⟩
      rcases t with i | v
      · cases ht
      · exact hw ⟨v, by simpa using ht⟩) j)

theorem kerL_relab (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) (Z : Finset (Fin s)) (ℓ : ℕ)
    [NeZero ℓ] : kerL (relab ι φ) Z ℓ = kerL φ Z ℓ := by
  unfold kerL
  congr 1
  refine filter_congr fun y _ => and_congr_right fun _ => ?_
  constructor
  · intro h t
    have := h (Sum.map id ι t)
    simpa only [cT_relab] using this
  · intro h t'
    by_cases ht : t' ∈ Set.range (relT (s := s) ι)
    · obtain ⟨t, rfl⟩ := ht
      simpa only [relT_apply, cT_relab] using h t
    · exact sum_eq_zero fun j _ => by rw [cT_relab_out ι φ ht j]; simp

end Relab

/-! ### (C) Constraints for local data -/

section Constraints

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem sum_tagT_eq (x : LocTgt E s) :
    ∑ t : Fin s ⊕ E, ∑ k : Fin 3, (if x = tagT t k then 1 else 0 : ℕ) = 1 := by
  rcases x with ⟨i, k0⟩ | ⟨v, k0⟩ <;>
    simp [tagT, Fintype.sum_sum_type, Prod.mk.injEq, ite_and]

/-- Every set vertex has exactly three stubs: `∑_t c(t, j) = 3`. -/
theorem sum_cT_tgt (φ : Fin s × Fin 3 → LocTgt E s) (j : Fin s) :
    ∑ t, cT φ t j = 3 := by
  unfold cT
  simp_rw [card_filter, Fintype.sum_prod_type]
  rw [sum_comm]
  rw [sum_congr rfl fun k' _ => sum_tagT_eq (φ (j, k'))]
  simp

theorem hL_le_three (φ : Fin s × Fin 3 → LocTgt E s) (j : Fin s) : hL φ j ≤ 3 := by
  rw [← sum_cT_tgt φ j]
  unfold hL
  rw [card_eq_sum_ones]
  calc ∑ t ∈ univ.filter (fun t => rowL φ t = 1 ∧ cT φ t j = 1), 1
      ≤ ∑ t ∈ univ.filter (fun t => rowL φ t = 1 ∧ cT φ t j = 1), cT φ t j :=
        sum_le_sum fun t ht => by rw [(mem_filter.mp ht).2.2]
    _ ≤ ∑ t, cT φ t j := sum_le_sum_of_subset (subset_univ _)

theorem sum_hL_eq_mL (φ : Fin s × Fin 3 → LocTgt E s) : ∑ j, hL φ j = mL φ := by
  unfold hL mL
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : rowL φ t = 1
  · simp only [h, true_and]
    rw [← card_filter]
    exact card_filter_eq_one_of_sum h
  · simp [h]

theorem card_zL_add (φ : Fin s × Fin 3 → LocTgt E s) :
    (zL φ).card + (jL φ).card + (hSetL φ).card = s := by
  unfold zL jL hSetL
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  rw [sum_congr rfl fun j _ => (show ((if hL φ j = 0 then 1 else 0) +
      (if hL φ j = 1 then 1 else 0) + if 2 ≤ hL φ j then 1 else 0 : ℕ) = 1 by
        split_ifs <;> omega)]
  simp

theorem mL_eq (φ : Fin s × Fin 3 → LocTgt E s) : mL φ = (jL φ).card + mHL φ := by
  rw [← sum_hL_eq_mL, ← sum_filter_add_sum_filter_not univ (fun j => 2 ≤ hL φ j), add_comm]
  unfold mHL hSetL
  congr 1
  rw [sum_congr rfl fun j hj => (show hL φ j = if hL φ j = 1 then 1 else 0 by
      have := (mem_filter.mp hj).2; split_ifs <;> omega), sum_boole, filter_filter]
  unfold jL
  simp only [Nat.cast_id]
  congr 1
  exact filter_congr fun j _ => by omega

theorem two_card_hSetL_le (φ : Fin s × Fin 3 → LocTgt E s) :
    2 * (hSetL φ).card ≤ mHL φ := by
  unfold mHL
  have := card_nsmul_le_sum (hSetL φ) (hL φ) 2 fun j hj => by
    unfold hSetL at hj; exact (mem_filter.mp hj).2
  rw [smul_eq_mul] at this; linarith

theorem mHL_le (φ : Fin s × Fin 3 → LocTgt E s) : mHL φ ≤ 3 * (hSetL φ).card := by
  unfold mHL
  have := sum_le_card_nsmul (hSetL φ) (hL φ) 3 fun j _ => hL_le_three φ j
  rw [smul_eq_mul] at this; linarith

/-- The internal partner of a local stub (itself if exterior). -/
def partnerL (φ : Fin s × Fin 3 → LocTgt E s) (x : Fin s × Fin 3) : Fin s × Fin 3 :=
  Sum.elim id (fun _ => x) (φ x)

omit [DecidableEq E] [Fintype E] in
theorem even_card_left {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    Even (univ.filter fun x => (φ x).isLeft).card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even]
  have hsum : ((univ.filter fun x => (φ x).isLeft).card : ZMod 2) =
      ∑ x ∈ univ.filter (fun x => (φ x).isLeft), (1 : ZMod 2) := by simp
  rw [hsum]
  have key : ∀ x ∈ univ.filter (fun x => (φ x).isLeft),
      φ (partnerL φ x) = Sum.inl x ∧ partnerL φ x ≠ x := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    unfold partnerL
    rcases h : φ x with y | v
    · exact hφ.2 x y h
    · rw [h] at hx; simp at hx
  refine sum_involution (fun x _ => partnerL φ x) (fun _ _ => by decide)
    (fun x hx _ => (key x hx).2) (fun x hx => ?_) (fun x hx => ?_)
  · simp only [mem_filter, mem_univ, true_and]; rw [(key x hx).1]; rfl
  · have h1 := (key x hx).1
    unfold partnerL at h1 ⊢
    rw [h1]; rfl

omit [DecidableEq E] [Fintype E] in
theorem extCnt_le (φ : Fin s × Fin 3 → LocTgt E s) : extCnt φ ≤ 3 * s := by
  classical
  unfold extCnt
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

omit [DecidableEq E] [Fintype E] in
theorem two_pairCntL {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    2 * pairCntL φ = 3 * s + extCnt φ := by
  classical
  have hev := even_card_left hφ
  have hsplit := card_filter_add_card_filter_not (s := univ)
    (fun x : Fin s × Fin 3 => (φ x).isLeft)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsplit
  have hR : (univ.filter fun x => ¬ (φ x).isLeft).card = extCnt φ := by
    unfold extCnt; congr 1; exact filter_congr fun x _ => by simp
  rw [hR] at hsplit
  unfold pairCntL
  obtain ⟨c, hc⟩ := hev
  omega

theorem extCnt_eq_sum (φ : Fin s × Fin 3 → LocTgt E s) :
    extCnt φ = ∑ v : E, rowL φ (Sum.inr v) := by
  have hrow : ∀ v : E, rowL φ (Sum.inr v) = ∑ x : Fin s × Fin 3, ∑ k : Fin 3,
      (if φ x = Sum.inr (v, k) then 1 else 0 : ℕ) := by
    intro v
    unfold rowL cT
    simp_rw [card_filter, Fintype.sum_prod_type]
    rfl
  simp_rw [hrow]
  rw [Finset.sum_comm]
  unfold extCnt
  rw [card_filter]
  refine sum_congr rfl fun x _ => ?_
  rcases φ x with ⟨i, k0⟩ | ⟨v, k0⟩ <;> simp [ite_and]

omit [Fintype E] in
theorem rowL_ne_zero_iff (φ : Fin s × Fin 3 → LocTgt E s) (v : E) :
    (∃ j, cT φ (Sum.inr v) j ≠ 0) ↔ rowL φ (Sum.inr v) ≠ 0 := by
  unfold rowL
  rw [Ne, sum_eq_zero_iff]
  simp

theorem extV_le_extCnt (φ : Fin s × Fin 3 → LocTgt E s) : extV φ ≤ extCnt φ := by
  rw [extCnt_eq_sum]
  unfold extV
  rw [card_eq_sum_ones]
  calc ∑ v ∈ univ.filter (fun v : E => ∃ j, cT φ (Sum.inr v) j ≠ 0), 1
      ≤ ∑ v ∈ univ.filter (fun v : E => ∃ j, cT φ (Sum.inr v) j ≠ 0), rowL φ (Sum.inr v) :=
        sum_le_sum fun v hv => by
          have := (rowL_ne_zero_iff φ v).mp (mem_filter.mp hv).2
          omega
    _ ≤ ∑ v, rowL φ (Sum.inr v) := sum_le_sum_of_subset (subset_univ _)

theorem two_extV_le (φ : Fin s × Fin 3 → LocTgt E s) :
    2 * extV φ ≤ extCnt φ + mL φ := by
  obtain ⟨V, hV⟩ : ∃ V, V = univ.filter (fun v : E => ∃ j, cT φ (Sum.inr v) j ≠ 0) :=
    ⟨_, rfl⟩
  have hW : (V.filter fun v => rowL φ (Sum.inr v) = 1).card ≤ mL φ := by
    unfold mL
    rw [← card_map (Function.Embedding.inr : E ↪ Fin s ⊕ E)]
    refine card_le_card fun t ht => ?_
    simp only [mem_map, mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨v, ⟨_, hv⟩, rfl⟩ := ht
    exact hv
  have h1 : ∑ v ∈ V, rowL φ (Sum.inr v) ≤ extCnt φ := by
    rw [extCnt_eq_sum]; exact sum_le_sum_of_subset (subset_univ _)
  have h2 : 2 * V.card ≤ ∑ v ∈ V, rowL φ (Sum.inr v) +
      (V.filter fun v => rowL φ (Sum.inr v) = 1).card := by
    rw [card_filter (fun v => rowL φ (Sum.inr v) = 1) V, ← sum_add_distrib, mul_comm,
      ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun v hv => ?_
    rw [hV] at hv
    have := (rowL_ne_zero_iff φ v).mp (mem_filter.mp hv).2
    split_ifs <;> omega
  unfold extV
  rw [← hV]
  omega

/-- **Exponent inequality for estimate (10)**: `a - v' ≥ (3s - m)/2`. -/
theorem exponent_ineq {φ : Fin s × Fin 3 → LocTgt E s} (hφ : LocValid φ) :
    extV φ ≤ pairCntL φ ∧ 3 * s ≤ 2 * pairCntL φ - 2 * extV φ + mL φ := by
  have h1 := two_pairCntL hφ
  have h2 := two_extV_le φ
  have h3 := extV_le_extCnt φ
  have h4 := extCnt_le φ
  omega

end Constraints

/-! ### (A) Global tallies equal local tallies -/

section Global

open Matrix

variable {M : ℕ} (e : Fin s ↪ Fin M)

/-- Rows of `Fin M` as targets: set vertices and exterior vertices. -/
noncomputable def tgtEquiv : (Fin s ⊕ Ext M e) ≃ Fin M :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun a => a ∈ Set.range e)

@[simp] theorem tgtEquiv_inl (i : Fin s) : tgtEquiv e (Sum.inl i) = e i := rfl

@[simp] theorem tgtEquiv_inr (v : Ext M e) : tgtEquiv e (Sum.inr v) = v.val := rfl

theorem tgtEquiv_symm_e (j : Fin s) : (tgtEquiv e).symm (e j) = Sum.inl j := by
  rw [Equiv.symm_apply_eq]; rfl

variable (σ : Equiv.Perm (Fin M × Fin 3))

theorem locOf_eq_inl_iff (x : Fin s × Fin 3) (i : Fin s) (k : Fin 3) :
    locOf e σ x = Sum.inl (i, k) ↔ σ (e x.1, x.2) = (e i, k) := by
  unfold locOf
  split_ifs with h
  · simp only [Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine Prod.ext ?_ h2
      rw [← h1, Function.Embedding.left_inv_of_invOfMemRange]
    · intro h'
      refine ⟨?_, by rw [h']⟩
      apply e.injective
      rw [Function.Embedding.left_inv_of_invOfMemRange]
      exact congrArg Prod.fst h'
  · simp only [false_iff]
    intro h'
    exact h ⟨i, by rw [h']⟩

theorem locOf_eq_inr_iff (x : Fin s × Fin 3) (v : Ext M e) (k : Fin 3) :
    locOf e σ x = Sum.inr (v, k) ↔ σ (e x.1, x.2) = (v.val, k) := by
  unfold locOf
  split_ifs with h
  · simp only [false_iff]
    intro h'
    rw [h'] at h
    exact v.property h
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    · intro h'; rw [h']; exact ⟨rfl, rfl⟩

theorem locOf_eq_tagT (x : Fin s × Fin 3) (t : Fin s ⊕ Ext M e) (k : Fin 3) :
    locOf e σ x = tagT t k ↔ σ (e x.1, x.2) = (tgtEquiv e t, k) := by
  rcases t with i | v
  · exact locOf_eq_inl_iff e σ x i k
  · exact locOf_eq_inr_iff e σ x v k

theorem cT_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (t : Fin s ⊕ Ext M e)
    (j : Fin s) : cT (locOf e σ) t j = pairAdj σ (tgtEquiv e t) (e j) := by
  rw [pairAdj_symm hσ]
  unfold cT pairAdj
  congr 1
  exact filter_congr fun kk _ => locOf_eq_tagT e σ _ t kk.2

theorem cT_locOf_inl {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (i j : Fin s) :
    cT (locOf e σ) (Sum.inl i) j = pairAdj σ (e i) (e j) := by
  rw [← tgtEquiv_inl e i]; exact cT_locOf e hσ (Sum.inl i) j

theorem cT_locOf_inr {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (v : Ext M e)
    (j : Fin s) : cT (locOf e σ) (Sum.inr v) j = pairAdj σ v.val (e j) := by
  rw [← tgtEquiv_inr e v]; exact cT_locOf e hσ (Sum.inr v) j

theorem rowCnt_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ)
    (t : Fin s ⊕ Ext M e) :
    rowCnt (pairMat σ) (univ.map e) (tgtEquiv e t) = (rowL (locOf e σ) t : ℤ) := by
  unfold rowCnt rowL
  rw [sum_map]
  push_cast
  exact sum_congr rfl fun j _ => by rw [cT_locOf e hσ]; rfl

theorem rowCnt_locOf_inl {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (i : Fin s) :
    rowCnt (pairMat σ) (univ.map e) (e i) = (rowL (locOf e σ) (Sum.inl i) : ℤ) := by
  rw [← tgtEquiv_inl e i]; exact rowCnt_locOf e hσ (Sum.inl i)

theorem rowCnt_locOf_inr {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (v : Ext M e) :
    rowCnt (pairMat σ) (univ.map e) v.val = (rowL (locOf e σ) (Sum.inr v) : ℤ) := by
  rw [← tgtEquiv_inr e v]; exact rowCnt_locOf e hσ (Sum.inr v)

theorem hCnt_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (j : Fin s) :
    hCnt (pairMat σ) (univ.map e) (e j) = hL (locOf e σ) j := by
  unfold hCnt hL
  rw [card_filter_equiv (tgtEquiv e)]
  congr 1
  refine filter_congr fun t _ => ?_
  unfold SingAt
  rw [rowCnt_locOf e hσ, show pairMat σ (tgtEquiv e t) (e j) = (cT (locOf e σ) t j : ℤ) by
    rw [cT_locOf e hσ]; rfl]
  simp

theorem zSet_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    zSet (pairMat σ) (univ.map e) = (zL (locOf e σ)).map e := by
  unfold zSet zL
  rw [filter_map]
  congr 1
  exact filter_congr fun j _ => by simp [hCnt_locOf e hσ]

theorem jSet_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    jSet (pairMat σ) (univ.map e) = (jL (locOf e σ)).map e := by
  unfold jSet jL
  rw [filter_map]
  congr 1
  exact filter_congr fun j _ => by simp [hCnt_locOf e hσ]

theorem hSet_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    hSet (pairMat σ) (univ.map e) = (hSetL (locOf e σ)).map e := by
  unfold hSet hSetL
  rw [filter_map]
  congr 1
  exact filter_congr fun j _ => by simp [hCnt_locOf e hσ]

theorem mCnt_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    mCnt (pairMat σ) (univ.map e) = mL (locOf e σ) := by
  unfold mCnt mL
  rw [card_filter_equiv (tgtEquiv e)]
  congr 1
  exact filter_congr fun t _ => by rw [rowCnt_locOf e hσ]; simp

theorem mHCnt_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) :
    mHCnt (pairMat σ) (univ.map e) = mHL (locOf e σ) := by
  unfold mHCnt mHL
  rw [hSet_locOf e hσ, sum_map]
  exact sum_congr rfl fun j _ => hCnt_locOf e hσ j

theorem mulVec_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (ℓ : ℕ)
    (x : Fin M → ZMod ℓ) (hx : ∀ u, u ∉ Set.range e → x u = 0) (t : Fin s ⊕ Ext M e) :
    ((pairMat σ).map (Int.cast : ℤ → ZMod ℓ) *ᵥ x) (tgtEquiv e t) =
      ∑ j, (cT (locOf e σ) t j : ZMod ℓ) * x (e j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← (tgtEquiv e).sum_comp, Fintype.sum_sum_type]
  rw [sum_eq_zero (s := (univ : Finset (Ext M e))) fun v _ => by
    rw [tgtEquiv_inr, hx v.val v.property, mul_zero], add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [tgtEquiv_inl, cT_locOf e hσ]
  simp [pairMat]

theorem kerOn_locOf {σ : Equiv.Perm (Fin M × Fin 3)} (hσ : IsPairing σ) (Z : Finset (Fin s))
    (ℓ : ℕ) [NeZero ℓ] : kerOn (pairMat σ) (Z.map e) ℓ = kerL (locOf e σ) Z ℓ := by
  have hsupp : ∀ x : Fin M → ZMod ℓ, (∀ i, i ∉ Z.map e → x i = 0) →
      ∀ u, u ∉ Set.range e → x u = 0 := fun x hx u hu => hx u fun h => by
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    exact hu ⟨j, rfl⟩
  unfold kerOn kerL
  refine card_nbij' (fun x j => x (e j)) (fun y u => Sum.elim y 0 ((tgtEquiv e).symm u))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨fun j hj => hx.1 _ (by rwa [mem_map' e]), fun t => ?_⟩
    rw [← mulVec_locOf e hσ ℓ x (hsupp x hx.1) t, hx.2]
    rfl
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    have hval : ∀ t, Sum.elim y 0 ((tgtEquiv e).symm (tgtEquiv e t)) = Sum.elim y 0 t := by
      intro t; rw [Equiv.symm_apply_apply]
    have hext : ∀ u, u ∉ Set.range e → Sum.elim y 0 ((tgtEquiv e).symm u) = 0 := by
      intro u hu
      obtain ⟨t, rfl⟩ := (tgtEquiv e).surjective u
      rw [hval]
      rcases t with j | v
      · exact absurd ⟨j, rfl⟩ hu
      · rfl
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := (tgtEquiv e).surjective u
      rw [hval]
      rcases t with j | v
      · exact hy.1 j fun hj => hu (by rw [tgtEquiv_inl]; exact mem_map_of_mem e hj)
      · rfl
    · funext u
      obtain ⟨t, rfl⟩ := (tgtEquiv e).surjective u
      rw [mulVec_locOf e hσ ℓ _ hext t]
      simp only [tgtEquiv_symm_e, Sum.elim_inl]
      exact hy.2 t
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext u
    obtain ⟨t, rfl⟩ := (tgtEquiv e).surjective u
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases t with j | v
    · rfl
    · exact (hsupp x hx.1 v.val v.property).symm
  · intro y _
    funext j
    dsimp only
    simp only [tgtEquiv_symm_e, Sum.elim_inl]

end Global

end SharpSingularity
