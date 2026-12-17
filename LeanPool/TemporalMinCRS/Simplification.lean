/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.TemporalMinCRS.CallSequence
import Mathlib.Tactic.Push

/-! # Removing repeated calls without losing reachability -/

@[expose] public section

namespace TemporalMinCRS

@[simp]
private theorem sym2_map_mk {α β : Type*} (f : α → β) (x y : α) :
    Sym2.map f s(x, y) = s(f x, f y) := rfl

private theorem ite_pos_eq {α : Type*} {P : Prop} [Decidable P] {x y : α} (h : P) :
    (if P then x else y) = x := by
  simp [h]

private theorem ite_neg_eq {α : Type*} {P : Prop} [Decidable P] {x y : α} (h : ¬ P) :
    (if P then x else y) = y := by
  simp [h]

/-- Finset preimage under `π : α → β`. -/
private def preimageFinset {α β : Type*} [Fintype α] [DecidableEq β]
    (π : α → β) (X : Finset β) : Finset α :=
  Finset.univ.filter (fun v => π v ∈ X)

private theorem mem_preimageFinset {α β : Type*} [Fintype α] [DecidableEq β]
    (π : α → β) (X : Finset β) (v : α) :
    v ∈ preimageFinset π X ↔ π v ∈ X := by
  simp [preimageFinset]

private theorem preimageFinset_union {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (π : α → β) (X Y : Finset β) :
    preimageFinset π (X ∪ Y) = preimageFinset π X ∪ preimageFinset π Y := by
  ext v
  simp [preimageFinset]

private theorem preimageFinset_mono {α β : Type*} [Fintype α] [DecidableEq β]
    (π : α → β) {X Y : Finset β} (h : X ⊆ Y) :
    preimageFinset π X ⊆ preimageFinset π Y := by
  intro v hv
  rw [mem_preimageFinset] at hv ⊢
  exact h hv

/-! ### Elementary `List` combinatorics -/

private theorem length_eq_length_filter_ne_add_count {α : Type*} [DecidableEq α]
    (L : List α) (e₀ : α) :
    L.length = (L.filter (· ≠ e₀)).length + L.count e₀ := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = e₀
    · subst hx
      simp [List.count_cons_self, ih]
      omega
    · simp [hx, List.count_cons_of_ne hx, ih]
      omega

private theorem exists_count_ge_two_of_not_nodup {α : Type*} [DecidableEq α]
    {L : List α} (h : ¬ L.Nodup) : ∃ e ∈ L, 2 ≤ L.count e := by
  induction L with
  | nil => exact False.elim (h List.nodup_nil)
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have hc : 1 ≤ xs.count x := List.count_pos_iff.mpr hx
      exact ⟨x, List.mem_cons_self, by rw [List.count_cons_self]; omega⟩
    · have hxs : ¬ xs.Nodup := fun hn => h (List.nodup_cons.mpr ⟨hx, hn⟩)
      rcases ih hxs with ⟨e, he, hce⟩
      refine ⟨e, List.mem_cons_of_mem x he, ?_⟩
      rw [List.count_cons]
      omega

private theorem exists_split_first {α : Type*} (P : α → Prop)
    {S : List α} (hex : ∃ x ∈ S, P x) :
    ∃ (S₁ : List α) (f₀ : α) (S₂ : List α),
      S = S₁ ++ f₀ :: S₂ ∧ (∀ f ∈ S₁, ¬ P f) ∧ P f₀ := by
  classical
  induction S with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    by_cases hx : P x
    · exact ⟨[], x, xs, rfl, by simp, hx⟩
    · rcases hex with ⟨y, hy, hPy⟩
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact False.elim (hx hPy)
      · rcases ih ⟨y, hyxs, hPy⟩ with ⟨S₁, f₀, S₂, rfl, h1, h0⟩
        refine ⟨x :: S₁, f₀, S₂, rfl, ?_, h0⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hfS₁
        · exact hx
        · exact h1 f hfS₁

private theorem perm_cons_append {α : Type*} (x : α) (A B : List α) :
    (x :: (A ++ B)).Perm (A ++ x :: B) := by
  induction A with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (List.Perm.swap a x (as ++ B)).trans (ih.cons a)

private theorem nodup_insert_middle {α : Type*} {A B : List α} {x : α}
    (hAB : (A ++ B).Nodup) (hx : x ∉ A ++ B) :
    (A ++ x :: B).Nodup :=
  ((perm_cons_append x A B).nodup_iff).mp (List.nodup_cons.mpr ⟨hx, hAB⟩)

/-! ### Contraction `π : Fin (m + 2) → Fin (m + 1)` and lift `ι : Fin (m + 1) → Fin (m + 2)` -/

private def cStar {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) : Fin (m + 1) :=
  ⟨a.val, by have := b.isLt; have : a.val < b.val := hab; omega⟩

private def liftV {m : ℕ} (b : Fin (m + 2)) (z : Fin (m + 1)) : Fin (m + 2) :=
  if z.val < b.val then ⟨z.val, by omega⟩ else ⟨z.val + 1, by omega⟩

private def contractV {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (v : Fin (m + 2)) : Fin (m + 1) :=
  if hvb : v = b then cStar a b hab
  else if hlt : v.val < b.val then ⟨v.val, by have := b.isLt; omega⟩
  else ⟨v.val - 1, by
    have hne : v.val ≠ b.val := fun hv => hvb (Fin.ext hv)
    have := v.isLt
    omega⟩

private theorem liftV_cStar {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    liftV b (cStar a b hab) = a := by
  have hlt : a.val < b.val := hab
  ext
  simp [liftV, cStar, hlt]

private theorem liftV_ne_b {m : ℕ} (b : Fin (m + 2)) (z : Fin (m + 1)) :
    liftV b z ≠ b := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hz : z.val < b.val
  · simp [liftV, hz] at hv
    omega
  · simp [liftV, hz] at hv
    omega

private theorem liftV_injective {m : ℕ} (b : Fin (m + 2)) :
    Function.Injective (liftV b) := by
  intro z₁ z₂ h
  have hv := congrArg Fin.val h
  ext
  by_cases h1 : z₁.val < b.val <;> by_cases h2 : z₂.val < b.val <;>
    simp [liftV, h1, h2] at hv <;> omega

private theorem contractV_a {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    contractV a b hab a = cStar a b hab := by
  have hlt : a.val < b.val := hab
  have hne : a ≠ b := fun h => by rw [h] at hlt; omega
  ext
  simp [contractV, cStar, hne, hlt]

private theorem contractV_b {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    contractV a b hab b = cStar a b hab := by
  simp [contractV]

private theorem contractV_liftV {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (z : Fin (m + 1)) :
    contractV a b hab (liftV b z) = z := by
  have hnb : liftV b z ≠ b := liftV_ne_b b z
  ext
  simp only [contractV, hnb, ↓reduceDIte]
  by_cases hz : z.val < b.val
  · have hval : (liftV b z).val = z.val := by simp [liftV, hz]
    simp [hval, hz]
  · have hval : (liftV b z).val = z.val + 1 := by simp [liftV, hz]
    have hnot : ¬ z.val + 1 < b.val := by omega
    simp [hval, hnot]

private theorem liftV_contractV_of_ne_b {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    {v : Fin (m + 2)} (hvb : v ≠ b) :
    liftV b (contractV a b hab v) = v := by
  have hne : v.val ≠ b.val := fun hv => hvb (Fin.ext hv)
  ext
  by_cases hv : v.val < b.val
  · have hcval : (contractV a b hab v).val = v.val := by simp [contractV, hvb, hv]
    simp [liftV, hcval, hv]
  · have hcval : (contractV a b hab v).val = v.val - 1 := by simp [contractV, hvb, hv]
    have hnot : ¬ v.val - 1 < b.val := by omega
    simp [liftV, hcval, hnot]
    omega

private theorem contractV_eq_cStar_iff {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (v : Fin (m + 2)) :
    contractV a b hab v = cStar a b hab ↔ v = a ∨ v = b := by
  constructor
  · intro hv
    by_cases hvb : v = b
    · exact Or.inr hvb
    · left
      rw [← liftV_contractV_of_ne_b a b hab hvb, hv, liftV_cStar]
  · rintro (hva | hvb)
    · rw [hva]; exact contractV_a a b hab
    · rw [hvb]; exact contractV_b a b hab

private theorem contractV_eq_iff {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    {x y : Fin (m + 2)} (hxy : x ≠ y) :
    contractV a b hab x = contractV a b hab y ↔ s(x, y) = s(a, b) := by
  constructor
  · intro heq
    by_cases hxb : x = b
    · rw [hxb, contractV_b] at heq
      rcases (contractV_eq_cStar_iff a b hab y).mp heq.symm with hya | hyb
      · rw [hxb, hya, Sym2.eq_swap]
      · exact False.elim (hxy (hxb.trans hyb.symm))
    · by_cases hyb : y = b
      · rw [hyb, contractV_b] at heq
        rcases (contractV_eq_cStar_iff a b hab x).mp heq with hxa | hxb'
        · rw [hxa, hyb]
        · exact False.elim (hxb hxb')
      · have : x = y := by
          rw [← liftV_contractV_of_ne_b a b hab hxb, heq,
            liftV_contractV_of_ne_b a b hab hyb]
        exact False.elim (hxy this)
  · intro hs
    rcases Sym2.eq_iff.mp hs with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · rw [hxa, hyb, contractV_a, contractV_b]
    · rw [hxb, hya, contractV_b, contractV_a]

private theorem preimage_singleton_cStar {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) :
    preimageFinset (contractV a b hab) {cStar a b hab} = {a, b} := by
  ext v
  simp [mem_preimageFinset, contractV_eq_cStar_iff]

private theorem preimage_singleton_ne_cStar {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    {z : Fin (m + 1)} (hz : z ≠ cStar a b hab) :
    preimageFinset (contractV a b hab) {z} = {liftV b z} := by
  ext v
  simp only [mem_preimageFinset, Finset.mem_singleton]
  constructor
  · intro hv
    have hvb : v ≠ b := by
      intro hvb
      rw [hvb] at hv
      exact hz (hv.symm.trans (contractV_b a b hab))
    rw [← hv, liftV_contractV_of_ne_b a b hab hvb]
  · intro hv
    rw [hv]
    exact contractV_liftV a b hab z

/-! ### Step 3.1: Contracted call list and Sublemma 3.1 (Projection Invariant) -/

private def contractCalls {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (M : List (Sym2 (Fin (m + 2)))) : List (Sym2 (Fin (m + 1))) :=
  (M.filter (· ≠ s(a, b))).map (Sym2.map (contractV a b hab))

private theorem validCalls_contractCalls {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    {M : List (Sym2 (Fin (m + 2)))} (hM : ValidCalls M) :
    ValidCalls (contractCalls a b hab M) := by
  intro q hq
  simp only [contractCalls, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  rcases hq with ⟨p, ⟨hpM, hpne⟩, rfl⟩
  have hpdiag : ¬ p.IsDiag := hM p hpM
  induction p using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hpdiag
    simp only [sym2_map_mk, Sym2.mk_isDiag_iff]
    intro hce
    exact hpne ((contractV_eq_iff a b hab hxy).mp hce)

private theorem projection_invariant {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (M : List (Sym2 (Fin (m + 2)))) (hM : ValidCalls M) (v : Fin (m + 2)) :
    foldCalls M v ⊆
      preimageFinset (contractV a b hab)
        (foldCalls (contractCalls a b hab M) (contractV a b hab v)) := by
  induction M using List.reverseRecOn generalizing v with
  | nil =>
    simp [contractCalls, preimageFinset]
  | append_singleton M p ih =>
    rcases validCalls_append.mp hM with ⟨hM₀, hpV⟩
    have hpdiag : ¬ p.IsDiag := hpV p (by simp)
    induction p using Sym2.inductionOn with
    | _ x y =>
      have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hpdiag
      by_cases hp : s(x, y) = s(a, b)
      · rw [hp]
        have hc_eq : contractCalls a b hab (M ++ [s(a, b)]) = contractCalls a b hab M := by
          simp [contractCalls]
        rw [hc_eq, foldCalls_snoc, callStep_mk]
        by_cases hv : v = a ∨ v = b
        · rw [ite_pos_eq hv]
          have hpiv : contractV a b hab v = cStar a b hab :=
            (contractV_eq_cStar_iff a b hab v).mpr hv
          rw [hpiv]
          intro u hu
          rcases Finset.mem_union.mp hu with hua | hub
          · have h1 := ih hM₀ a hua
            rwa [contractV_a] at h1
          · have h2 := ih hM₀ b hub
            rwa [contractV_b] at h2
        · rw [ite_neg_eq hv]
          exact ih hM₀ v
      · have hc_ne : contractCalls a b hab (M ++ [s(x, y)]) =
            contractCalls a b hab M ++ [s(contractV a b hab x, contractV a b hab y)] := by
          simp [contractCalls, hp]
        rw [hc_ne, foldCalls_snoc, foldCalls_snoc, callStep_mk, callStep_mk]
        by_cases hv : v = x ∨ v = y
        · have hpiv : contractV a b hab v = contractV a b hab x ∨
              contractV a b hab v = contractV a b hab y := by
            rcases hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          rw [ite_pos_eq hv, ite_pos_eq hpiv, preimageFinset_union]
          intro u hu
          rcases Finset.mem_union.mp hu with hux | huy
          · exact Finset.mem_union.mpr (Or.inl (ih hM₀ x hux))
          · exact Finset.mem_union.mpr (Or.inr (ih hM₀ y huy))
        · rw [ite_neg_eq hv]
          by_cases hpiv : contractV a b hab v = contractV a b hab x ∨
              contractV a b hab v = contractV a b hab y
          · rw [ite_pos_eq hpiv]
            intro u hu
            have h1 := ih hM₀ v hu
            rw [mem_preimageFinset] at h1 ⊢
            rcases hpiv with hpx | hpy
            · rw [← hpx]; exact Finset.mem_union.mpr (Or.inl h1)
            · rw [← hpy]; exact Finset.mem_union.mpr (Or.inr h1)
          · rw [ite_neg_eq hpiv]
            exact ih hM₀ v

/-! ### Step 3.3: Uncontraction phases -/

/-- Phase 1 (`c*`-avoiding calls): lifting via `liftV b` keeps `a` at `{a}`, `b` at `{b}`,
`c*` at `{c*}`, and matches `σ(K(π(v)))` on `V \ {a, b}`. -/
private theorem lift_avoiding_cStar {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (M : List (Sym2 (Fin (m + 1)))) (havoid : ∀ f ∈ M, cStar a b hab ∉ f) :
    let M_lift := M.map (Sym2.map (liftV b))
    foldCalls M (cStar a b hab) = {cStar a b hab} ∧
    foldCalls M_lift a = {a} ∧
    foldCalls M_lift b = {b} ∧
    ∀ v : Fin (m + 2), v ≠ a → v ≠ b →
      foldCalls M_lift v =
        preimageFinset (contractV a b hab) (foldCalls M (contractV a b hab v)) := by
  induction M using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro v hva hvb
    have hpc : contractV a b hab v ≠ cStar a b hab := by
      rw [ne_eq, contractV_eq_cStar_iff]
      push Not
      exact ⟨hva, hvb⟩
    simp only [List.map_nil, foldCalls_nil]
    rw [preimage_singleton_ne_cStar a b hab hpc, liftV_contractV_of_ne_b a b hab hvb]
  | append_singleton M f ih =>
    have havoidM : ∀ g ∈ M, cStar a b hab ∉ g :=
      fun g hg => havoid g (List.mem_append_left _ hg)
    have hcf : cStar a b hab ∉ f := havoid f (List.mem_append_right _ (by simp))
    rcases ih havoidM with ⟨ih_c, ih_a, ih_b, ih_v⟩
    induction f using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.mem_iff] at hcf
      push Not at hcf
      rcases hcf with ⟨hcx, hcy⟩
      have hix_a : liftV b x ≠ a := by
        intro h
        exact hcx ((liftV_injective b (h.trans (liftV_cStar a b hab).symm)).symm)
      have hiy_a : liftV b y ≠ a := by
        intro h
        exact hcy ((liftV_injective b (h.trans (liftV_cStar a b hab).symm)).symm)
      have hix_b : liftV b x ≠ b := liftV_ne_b b x
      have hiy_b : liftV b y ≠ b := liftV_ne_b b y
      simp only [List.map_append, List.map_cons, List.map_nil, sym2_map_mk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [foldCalls_snoc, callStep_mk, ite_neg_eq (by push Not; exact ⟨hcx, hcy⟩), ih_c]
      · rw [foldCalls_snoc, callStep_mk,
          ite_neg_eq (by push Not; exact ⟨hix_a.symm, hiy_a.symm⟩), ih_a]
      · rw [foldCalls_snoc, callStep_mk,
          ite_neg_eq (by push Not; exact ⟨hix_b.symm, hiy_b.symm⟩), ih_b]
      · intro v hva hvb
        rw [foldCalls_snoc, foldCalls_snoc, callStep_mk, callStep_mk]
        have heqv : (v = liftV b x ∨ v = liftV b y) ↔
            (contractV a b hab v = x ∨ contractV a b hab v = y) := by
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl (contractV_liftV a b hab x)
            · exact Or.inr (contractV_liftV a b hab y)
          · rintro (hvx | hvy)
            · left; rw [← hvx, liftV_contractV_of_ne_b a b hab hvb]
            · right; rw [← hvy, liftV_contractV_of_ne_b a b hab hvb]
        by_cases hpv : contractV a b hab v = x ∨ contractV a b hab v = y
        · have hlv : v = liftV b x ∨ v = liftV b y := heqv.mpr hpv
          rw [ite_pos_eq hlv, ite_pos_eq hpv, preimageFinset_union,
            ih_v (liftV b x) hix_a hix_b, ih_v (liftV b y) hiy_a hiy_b,
            contractV_liftV, contractV_liftV]
        · have hlv : ¬ (v = liftV b x ∨ v = liftV b y) := fun h => hpv (heqv.mp h)
          rw [ite_neg_eq hlv, ite_neg_eq hpv]
          exact ih_v v hva hvb

/-- Phase 3 (calls after the first `c*` call): `Sym2.map (liftV b)` preserves the unified
invariant `∀ v ≠ b, K_lift v = σ(K_S(π(v)))` regardless of whether `c*` appears! -/
private theorem foldl_liftV_preserves {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (S₂ : List (Sym2 (Fin (m + 1))))
    (K_S : Fin (m + 1) → Finset (Fin (m + 1)))
    (K_L : Fin (m + 2) → Finset (Fin (m + 2)))
    (hinv : ∀ v : Fin (m + 2), v ≠ b →
      K_L v = preimageFinset (contractV a b hab) (K_S (contractV a b hab v))) :
    ∀ v : Fin (m + 2), v ≠ b →
      (S₂.map (Sym2.map (liftV b))).foldl (fun acc p => callStep p acc) K_L v =
        preimageFinset (contractV a b hab)
          (S₂.foldl (fun acc p => callStep p acc) K_S (contractV a b hab v)) := by
  induction S₂ generalizing K_S K_L with
  | nil => exact hinv
  | cons f tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    intro v hvb
    induction f using Sym2.inductionOn with
    | _ x y =>
      simp only [sym2_map_mk, callStep_mk]
      have heqv : (v = liftV b x ∨ v = liftV b y) ↔
          (contractV a b hab v = x ∨ contractV a b hab v = y) := by
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl (contractV_liftV a b hab x)
          · exact Or.inr (contractV_liftV a b hab y)
        · rintro (hvx | hvy)
          · left; rw [← hvx, liftV_contractV_of_ne_b a b hab hvb]
          · right; rw [← hvy, liftV_contractV_of_ne_b a b hab hvb]
      by_cases hpv : contractV a b hab v = x ∨ contractV a b hab v = y
      · have hlv : v = liftV b x ∨ v = liftV b y := heqv.mpr hpv
        rw [ite_pos_eq hlv, ite_pos_eq hpv, preimageFinset_union,
          hinv (liftV b x) (liftV_ne_b b x), hinv (liftV b y) (liftV_ne_b b y),
          contractV_liftV, contractV_liftV]
      · have hlv : ¬ (v = liftV b x ∨ v = liftV b y) := fun h => hpv (heqv.mp h)
        rw [ite_neg_eq hlv, ite_neg_eq hpv]
        exact hinv v hvb

private theorem validCalls_map_liftV {m : ℕ} (b : Fin (m + 2))
    {S : List (Sym2 (Fin (m + 1)))} (hS : ValidCalls S) :
    ValidCalls (S.map (Sym2.map (liftV b))) := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨f, hfS, rfl⟩
  have hf : ¬ f.IsDiag := hS f hfS
  induction f using Sym2.inductionOn with
  | _ x y =>
    have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hf
    simp only [sym2_map_mk, Sym2.mk_isDiag_iff]
    exact fun h => hxy (liftV_injective b h)

private theorem b_not_mem_map_liftV {m : ℕ} (b : Fin (m + 2))
    {S : List (Sym2 (Fin (m + 1)))} {q : Sym2 (Fin (m + 2))}
    (hq : q ∈ S.map (Sym2.map (liftV b))) : b ∉ q := by
  rcases List.mem_map.mp hq with ⟨f, _, rfl⟩
  induction f using Sym2.inductionOn with
  | _ x y =>
    simp only [sym2_map_mk, Sym2.mem_iff]
    rintro (hb | hb)
    · exact liftV_ne_b b x hb.symm
    · exact liftV_ne_b b y hb.symm

/-- Split the first call involving the contracted vertex into two calls, then restore
the contracted pair as the last call. Two extra calls suffice. -/
private theorem uncontract_touching {m : ℕ} (a b : Fin (m + 2)) (hab : a < b)
    (L : List (Sym2 (Fin (m + 2)))) (S : List (Sym2 (Fin (m + 1))))
    (hVS : ValidCalls S) (hNS : S.Nodup) (hlen : S.length + 2 ≤ L.length)
    (hstar : ∀ v : Fin (m + 2),
      foldCalls L v ⊆ preimageFinset (contractV a b hab) (foldCalls S (contractV a b hab v)))
    (htouch : ∃ f ∈ S, cStar a b hab ∈ f) :
    ∃ L' : List (Sym2 (Fin (m + 2))),
      ValidCalls L' ∧ L'.Nodup ∧ L'.length ≤ L.length ∧
        ∀ v : Fin (m + 2), foldCalls L v ⊆ foldCalls L' v := by
  have hab_ne : a ≠ b := ne_of_lt hab
  let c := cStar a b hab
  have hnodup_map : (S.map (Sym2.map (liftV b))).Nodup :=
    hNS.map (Sym2.map.injective (liftV_injective b))
  rcases exists_split_first (fun f : Sym2 (Fin (m + 1)) => c ∈ f) htouch with
    ⟨S₁, f₀, S₂, hS_eq, havoid₁, hcf₀⟩
  have hf₀_diag : ¬ f₀.IsDiag := by
    rw [hS_eq] at hVS
    exact hVS f₀ (by simp)
  have hex_z₀ : ∃ z₀ : Fin (m + 1), z₀ ≠ c ∧ f₀ = s(c, z₀) := by
    induction f₀ using Sym2.inductionOn with
    | _ x y =>
      have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hf₀_diag
      rcases Sym2.mem_iff.mp hcf₀ with rfl | rfl
      · exact ⟨y, hxy.symm, rfl⟩
      · exact ⟨x, hxy, Sym2.eq_swap⟩
  rcases hex_z₀ with ⟨z₀, hz₀, hf₀_eq⟩
  let w₀ : Fin (m + 2) := liftV b z₀
  have hw₀_a : w₀ ≠ a := by
    intro h
    exact hz₀ (liftV_injective b (h.trans (liftV_cStar a b hab).symm))
  have hw₀_b : w₀ ≠ b := liftV_ne_b b z₀
  have hf₀_map : Sym2.map (liftV b) f₀ = s(a, w₀) := by
    rw [hf₀_eq, sym2_map_mk, liftV_cStar]
  let S₁_lift := S₁.map (Sym2.map (liftV b))
  let S₂_lift := S₂.map (Sym2.map (liftV b))
  let L_pre := S₁_lift ++ [s(b, w₀), s(a, w₀)] ++ S₂_lift
  let L' := L_pre ++ [s(a, b)]
  -- 1. ValidCalls L'
  have hVL' : ValidCalls L' := by
    have hVS_parts : ValidCalls S₁ ∧ ValidCalls S₂ := by
      rw [hS_eq] at hVS
      rcases validCalls_append.mp hVS with ⟨h1, h2⟩
      exact ⟨h1, fun g hg => h2 g (List.mem_cons_of_mem f₀ hg)⟩
    intro q hq
    simp only [L', L_pre, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with ((hq1 | (rfl | rfl)) | hq2) | rfl
    · exact validCalls_map_liftV b hVS_parts.1 q hq1
    · exact Sym2.mk_isDiag_iff.not.mpr hw₀_b.symm
    · exact Sym2.mk_isDiag_iff.not.mpr hw₀_a.symm
    · exact validCalls_map_liftV b hVS_parts.2 q hq2
    · exact Sym2.mk_isDiag_iff.not.mpr hab_ne
  -- 2. L'.Nodup
  have hNL' : L'.Nodup := by
    have hpre_eq : L_pre = S₁_lift ++ s(b, w₀) :: (s(a, w₀) :: S₂_lift) := by
      simp [L_pre]
    have hall_eq : S.map (Sym2.map (liftV b)) =
        S₁_lift ++ (s(a, w₀) :: S₂_lift) := by
      rw [hS_eq, List.map_append, List.map_cons, hf₀_map]
    have hbw_not : s(b, w₀) ∉ S₁_lift ++ (s(a, w₀) :: S₂_lift) := by
      rw [← hall_eq]
      intro hmem
      exact b_not_mem_map_liftV b hmem (Sym2.mem_mk_left b w₀)
    have hN_pre : L_pre.Nodup := by
      rw [hpre_eq]
      apply nodup_insert_middle _ hbw_not
      rwa [← hall_eq]
    have hab_not_pre : s(a, b) ∉ L_pre := by
      rw [hpre_eq]
      intro hmem
      rcases List.mem_append.mp hmem with h1 | hcons
      · have hmem_all : s(a, b) ∈ S.map (Sym2.map (liftV b)) := by
          rw [hall_eq]; exact List.mem_append_left _ h1
        exact b_not_mem_map_liftV b hmem_all (Sym2.mem_mk_right a b)
      · rcases List.mem_cons.mp hcons with hbw | hrest
        · rcases Sym2.eq_iff.mp hbw with ⟨hab', _⟩ | ⟨haw, _⟩
          · exact hab_ne hab'
          · exact hw₀_a haw.symm
        · have hmem_all : s(a, b) ∈ S.map (Sym2.map (liftV b)) := by
            rw [hall_eq]; exact List.mem_append_right _ hrest
          exact b_not_mem_map_liftV b hmem_all (Sym2.mem_mk_right a b)
    exact List.nodup_append.mpr ⟨hN_pre, List.nodup_singleton _,
      fun x hx y hy => by
        rw [List.mem_singleton.mp hy]
        exact fun hxy => hab_not_pre (hxy ▸ hx)⟩
  -- 3. L'.length ≤ L.length
  have hlenL' : L'.length ≤ L.length := by
    have hS_len : S.length = S₁.length + 1 + S₂.length := by
      rw [hS_eq, List.length_append, List.length_cons]
      omega
    have hLp_len : L'.length = S₁.length + 2 + S₂.length + 1 := by
      simp [L', L_pre, S₁_lift, S₂_lift]
      omega
    omega
  -- 4. Knowledge domination: Phase 1 -> Phase 2 -> Phase 3 -> final s(a, b)
  rcases lift_avoiding_cStar a b hab S₁ havoid₁ with ⟨h1_c, h1_a, h1_b, h1_v⟩
  let K_mid := foldCalls (S₁ ++ [s(c, z₀)])
  let K_lift_mid := foldCalls (S₁_lift ++ [s(b, w₀), s(a, w₀)])
  have hmid_inv : ∀ v : Fin (m + 2), v ≠ b →
      K_lift_mid v =
        preimageFinset (contractV a b hab) (K_mid (contractV a b hab v)) := by
    have hK_mid_eq : K_mid = callStep s(c, z₀) (foldCalls S₁) := by
      simp [K_mid]
    have hK_lmid_eq : K_lift_mid =
        callStep s(a, w₀) (callStep s(b, w₀) (foldCalls S₁_lift)) := by
      have hsplit : S₁_lift ++ [s(b, w₀), s(a, w₀)] =
          (S₁_lift ++ [s(b, w₀)]) ++ [s(a, w₀)] := by simp
      rw [show K_lift_mid = foldCalls (S₁_lift ++ [s(b, w₀), s(a, w₀)]) from rfl,
        hsplit, foldCalls_snoc, foldCalls_snoc]
    have hw₀_pre : foldCalls S₁_lift w₀ =
        preimageFinset (contractV a b hab) (foldCalls S₁ z₀) := by
      have h := h1_v w₀ hw₀_a hw₀_b
      rwa [contractV_liftV] at h
    have hstep1_a : callStep s(b, w₀) (foldCalls S₁_lift) a = {a} := by
      rw [callStep_mk, ite_neg_eq (by push Not; exact ⟨hab_ne, hw₀_a.symm⟩), h1_a]
    have hstep1_w₀ : callStep s(b, w₀) (foldCalls S₁_lift) w₀ =
        {b} ∪ preimageFinset (contractV a b hab) (foldCalls S₁ z₀) := by
      rw [callStep_mk, ite_pos_eq (Or.inr rfl), h1_b, hw₀_pre]
    have hunion_ab : ({a} : Finset (Fin (m + 2))) ∪
        ({b} ∪ preimageFinset (contractV a b hab) (foldCalls S₁ z₀)) =
        preimageFinset (contractV a b hab) ({c} ∪ foldCalls S₁ z₀) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_singleton, mem_preimageFinset]
      change u = a ∨ (u = b ∨ contractV a b hab u ∈ foldCalls S₁ z₀) ↔
        contractV a b hab u = cStar a b hab ∨ contractV a b hab u ∈ foldCalls S₁ z₀
      rw [contractV_eq_cStar_iff, or_assoc]
    intro v hvb
    rw [hK_mid_eq, hK_lmid_eq]
    by_cases hva : v = a
    · subst hva
      rw [callStep_mk, ite_pos_eq (Or.inl rfl), hstep1_a, hstep1_w₀, hunion_ab,
        contractV_a, callStep_mk, ite_pos_eq (Or.inl rfl), h1_c]
    · by_cases hvw : v = w₀
      · subst hvw
        rw [callStep_mk, ite_pos_eq (Or.inr rfl), hstep1_a, hstep1_w₀, hunion_ab,
          contractV_liftV, callStep_mk, ite_pos_eq (Or.inr rfl), h1_c]
      · have hpv_c : contractV a b hab v ≠ c := by
          change contractV a b hab v ≠ cStar a b hab
          rw [ne_eq, contractV_eq_cStar_iff]
          push Not
          exact ⟨hva, hvb⟩
        have hpv_z₀ : contractV a b hab v ≠ z₀ := by
          intro h
          apply hvw
          rw [← liftV_contractV_of_ne_b a b hab hvb, h]
        rw [callStep_mk, ite_neg_eq (by push Not; exact ⟨hva, hvw⟩),
          callStep_mk, ite_neg_eq (by push Not; exact ⟨hvb, hvw⟩),
          callStep_mk, ite_neg_eq (by push Not; exact ⟨hpv_c, hpv_z₀⟩),
          h1_v v hva hvb]
  have hpre_inv : ∀ v : Fin (m + 2), v ≠ b →
      foldCalls L_pre v =
        preimageFinset (contractV a b hab) (foldCalls S (contractV a b hab v)) := by
    have hS_fold : foldCalls S =
        S₂.foldl (fun acc p => callStep p acc) K_mid := by
      have hS_app : S = (S₁ ++ [s(c, z₀)]) ++ S₂ := by
        rw [hS_eq, ← hf₀_eq]; simp
      rw [hS_app]
      unfold foldCalls
      rw [List.foldl_append]
      rfl
    have hLpre_fold : foldCalls L_pre =
        S₂_lift.foldl (fun acc p => callStep p acc) K_lift_mid := by
      unfold foldCalls
      rw [List.foldl_append]
      rfl
    intro v hvb
    rw [hLpre_fold, hS_fold]
    exact foldl_liftV_preserves a b hab S₂ K_mid K_lift_mid hmid_inv v hvb
  refine ⟨L', hVL', hNL', hlenL', ?_⟩
  intro v
  apply (hstar v).trans
  rw [show L' = L_pre ++ [s(a, b)] from rfl, foldCalls_snoc, callStep_mk]
  by_cases hvb_ab : v = a ∨ v = b
  · rw [ite_pos_eq hvb_ab]
    have hpv : contractV a b hab v = c :=
      (contractV_eq_cStar_iff a b hab v).mpr hvb_ab
    rw [hpv]
    have ha_eq : foldCalls L_pre a =
        preimageFinset (contractV a b hab) (foldCalls S c) := by
      have h := hpre_inv a hab_ne
      rwa [contractV_a] at h
    rw [ha_eq]
    exact Finset.subset_union_left
  · rw [ite_neg_eq hvb_ab]
    push Not at hvb_ab
    rw [hpre_inv v hvb_ab.2]

/-! ### Theorem 3: Global Contraction–Uncontraction Simplification -/

/-- Every valid call list `L` on `Fin n` is dominated in final knowledge by a repeat-free
(`Nodup`) valid call list `L'` of length at most `L.length`. -/
theorem call_list_simplify (n : ℕ) :
    ∀ (L : List (Sym2 (Fin n))), ValidCalls L →
      ∃ L' : List (Sym2 (Fin n)),
        ValidCalls L' ∧ L'.Nodup ∧ L'.length ≤ L.length ∧
        ∀ v : Fin n, foldCalls L v ⊆ foldCalls L' v := by
  induction n with
  | zero =>
    intro L hL
    have hnil : L = [] := by
      cases L with
      | nil => rfl
      | cons p _ =>
        exact Sym2.inductionOn p (fun x _ => Fin.elim0 x)
    subst hnil
    exact ⟨[], validCalls_nil, List.nodup_nil, le_rfl, fun v => Fin.elim0 v⟩
  | succ n₁ ih_prev =>
    cases n₁ with
    | zero =>
      intro L hL
      have hnil : L = [] := by
        cases L with
        | nil => rfl
        | cons p _ =>
          exfalso
          have hp : ¬ p.IsDiag := hL p List.mem_cons_self
          induction p using Sym2.inductionOn with
          | _ x y =>
            have hxy : x = y := by ext; omega
            exact hp (Sym2.mk_isDiag_iff.mpr hxy)
      subst hnil
      exact ⟨[], validCalls_nil, List.nodup_nil, le_rfl, fun _ _ h => h⟩
    | succ m =>
      change ∀ (L : List (Sym2 (Fin (m + 2)))), ValidCalls L →
        ∃ L' : List (Sym2 (Fin (m + 2))),
          ValidCalls L' ∧ L'.Nodup ∧ L'.length ≤ L.length ∧
          ∀ v : Fin (m + 2), foldCalls L v ⊆ foldCalls L' v
      intro L hL
      by_cases hN : L.Nodup
      · exact ⟨L, hL, hN, le_rfl, fun _ _ h => h⟩
      · rcases exists_count_ge_two_of_not_nodup hN with ⟨e₀, he₀L, hcount⟩
        have he₀_diag : ¬ e₀.IsDiag := hL e₀ he₀L
        -- Extract ordered endpoints `a < b` with `e₀ = s(a, b)`.
        have hex_ab : ∃ a b : Fin (m + 2), a < b ∧ e₀ = s(a, b) := by
          induction e₀ using Sym2.inductionOn with
          | _ u w =>
            have huw : u ≠ w := by rwa [Sym2.mk_isDiag_iff] at he₀_diag
            rcases lt_trichotomy u w with hlt | rfl | hgt
            · exact ⟨u, w, hlt, rfl⟩
            · exact False.elim (huw rfl)
            · exact ⟨w, u, hgt, Sym2.eq_swap⟩
        rcases hex_ab with ⟨a, b, hab, rfl⟩
        have hab_ne : a ≠ b := ne_of_lt hab
        -- Step 3.1: Contract `{a, b}` onto `c* : Fin (m + 1)`.
        let L_star := contractCalls a b hab L
        have hV_star : ValidCalls L_star := validCalls_contractCalls a b hab hL
        have hlen_star : L_star.length + 2 ≤ L.length := by
          have hfl := length_eq_length_filter_ne_add_count L s(a, b)
          have hml : L_star.length = (L.filter (· ≠ s(a, b))).length := by
            dsimp [L_star, contractCalls]
            rw [List.length_map]
          omega
        -- Step 3.2: Apply IH on `Fin (m + 1)`.
        rcases ih_prev L_star hV_star with ⟨S, hVS, hNS, hlenS, hdomS⟩
        have hstar : ∀ v : Fin (m + 2),
            foldCalls L v ⊆
              preimageFinset (contractV a b hab) (foldCalls S (contractV a b hab v)) := by
          intro v
          exact (projection_invariant a b hab L hL v).trans
            (preimageFinset_mono (contractV a b hab) (hdomS (contractV a b hab v)))
        let c := cStar a b hab
        have hnodup_map : (S.map (Sym2.map (liftV b))).Nodup :=
          hNS.map (Sym2.map.injective (liftV_injective b))
        -- Step 3.3: Uncontract `S` back to `Fin (m + 2)`.
        by_cases htouch : ∃ f ∈ S, c ∈ f
        · exact uncontract_touching a b hab L S hVS hNS (by omega) hstar htouch
        · -- Case A: `c` never appears in `S`.
          have havoid : ∀ f ∈ S, c ∉ f := fun f hf hcf => htouch ⟨f, hf, hcf⟩
          let S_lift := S.map (Sym2.map (liftV b))
          let L' := S_lift ++ [s(a, b)]
          have hVL' : ValidCalls L' := by
            rw [validCalls_append]
            refine ⟨validCalls_map_liftV b hVS, ?_⟩
            intro q hq
            rw [List.mem_singleton.mp hq]
            exact Sym2.mk_isDiag_iff.not.mpr hab_ne
          have hNL' : L'.Nodup := by
            have hab_not : s(a, b) ∉ S_lift := fun hmem =>
              b_not_mem_map_liftV b hmem (Sym2.mem_mk_right a b)
            exact List.nodup_append.mpr ⟨hnodup_map, List.nodup_singleton _,
              fun x hx y hy => by
                rw [List.mem_singleton.mp hy]
                exact fun hxy => hab_not (hxy ▸ hx)⟩
          have hlenL' : L'.length ≤ L.length := by
            simp only [L', S_lift, List.length_append, List.length_singleton, List.length_map]
            omega
          rcases lift_avoiding_cStar a b hab S havoid with ⟨h_c, h_a, h_b, h_v⟩
          refine ⟨L', hVL', hNL', hlenL', ?_⟩
          intro v
          apply (hstar v).trans
          rw [show L' = S_lift ++ [s(a, b)] from rfl, foldCalls_snoc, callStep_mk]
          by_cases hvb_ab : v = a ∨ v = b
          · rw [ite_pos_eq hvb_ab]
            have hpv : contractV a b hab v = c :=
              (contractV_eq_cStar_iff a b hab v).mpr hvb_ab
            rw [hpv, h_c, preimage_singleton_cStar]
            change ({a, b} : Finset (Fin (m + 2))) ⊆
              foldCalls (S.map (Sym2.map (liftV b))) a ∪
              foldCalls (S.map (Sym2.map (liftV b))) b
            rw [h_a, h_b]
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hb_mem
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self _))
            · rw [Finset.mem_singleton.mp hb_mem]
              exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
          · rw [ite_neg_eq hvb_ab]
            push Not at hvb_ab
            rw [h_v v hvb_ab.1 hvb_ab.2]

end TemporalMinCRS

end
