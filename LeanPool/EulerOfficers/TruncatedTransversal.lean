/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.Idempotent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Truncated transversal designs

The construction of Bose, Shrikhande and Parker which fills a transversal design, with one or two
of its groups truncated, by smaller families of orthogonal Latin squares.

Adapted from `PaperLib/Combinatorics/LatinSquare/TruncatedTransversal.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

public section

namespace EulerOfficers

namespace LatinSquare

section TruncatedTD

private def tdCoord {k t m : ℕ} (M : Fin (k + t - 2) → LatinSquare (Fin m))
    (c : Fin (k + t)) (x y : Fin m) : Fin m :=
  match c with
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨d + 2, _⟩ => M ⟨d, by omega⟩ x y

private lemma tdCoord_bijective {k t m : ℕ} (M : Fin (k + t - 2) → LatinSquare (Fin m))
    (hM : AreMutuallyOrthogonal M) {c₁ c₂ : Fin (k + t)} (hc : c₁ ≠ c₂) :
    Function.Bijective
      (fun p : Fin m × Fin m ↦ (tdCoord M c₁ p.1 p.2, tdCoord M c₂ p.1 p.2)) := by
  rcases c₁ with ⟨i, hi⟩
  rcases c₂ with ⟨j, hj⟩
  match i, j with
  | 0, 0 => exact (hc rfl).elim
  | 0, 1 => exact Function.bijective_id
  | 1, 0 => exact (Equiv.prodComm (Fin m) (Fin m)).bijective
  | 1, 1 => exact (hc rfl).elim
  | 0, d + 2 =>
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ (q.1, (M ⟨d, by omega⟩).ldiv q.1 q.2), fun p ↦ ?_, fun q ↦ ?_⟩ <;>
      ext <;> simp [tdCoord]
  | d + 2, 0 =>
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ (q.2, (M ⟨d, by omega⟩).ldiv q.2 q.1), fun p ↦ ?_, fun q ↦ ?_⟩ <;>
      ext <;> simp [tdCoord]
  | 1, d + 2 =>
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ ((M ⟨d, by omega⟩).rdiv q.2 q.1, q.1), fun p ↦ ?_, fun q ↦ ?_⟩ <;>
      ext <;> simp [tdCoord]
  | d + 2, 1 =>
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q ↦ ((M ⟨d, by omega⟩).rdiv q.1 q.2, q.2), fun p ↦ ?_, fun q ↦ ?_⟩ <;>
      ext <;> simp [tdCoord]
  | d₁ + 2, d₂ + 2 =>
    have hne : (⟨d₁, by omega⟩ : Fin (k + t - 2)) ≠ ⟨d₂, by omega⟩ := by
      intro heq
      apply hc
      ext
      simpa using congrArg Fin.val heq
    exact hM hne

private noncomputable def tdBlockEquiv {k t m : ℕ}
    (M : Fin (k + t - 2) → LatinSquare (Fin m))
    (hM : AreMutuallyOrthogonal M)
    {c₁ c₂ : Fin (k + t)} (hc : c₁ ≠ c₂) : (Fin m × Fin m) ≃ (Fin m × Fin m) :=
  Equiv.ofBijective _ (tdCoord_bijective M hM hc)

private lemma tdBlockEquiv_symm_fst {k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)}
    (hM : AreMutuallyOrthogonal M) {c₁ c₂ : Fin (k + t)} (hc : c₁ ≠ c₂)
    (z₁ z₂ : Fin m) :
    tdCoord M c₁ ((tdBlockEquiv M hM hc).symm (z₁, z₂)).1
      ((tdBlockEquiv M hM hc).symm (z₁, z₂)).2 = z₁ :=
  congrArg Prod.fst ((tdBlockEquiv M hM hc).apply_symm_apply (z₁, z₂))

private lemma tdBlockEquiv_symm_snd {k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)}
    (hM : AreMutuallyOrthogonal M) {c₁ c₂ : Fin (k + t)} (hc : c₁ ≠ c₂)
    (z₁ z₂ : Fin m) :
    tdCoord M c₂ ((tdBlockEquiv M hM hc).symm (z₁, z₂)).1
      ((tdBlockEquiv M hM hc).symm (z₁, z₂)).2 = z₂ :=
  congrArg Prod.snd ((tdBlockEquiv M hM hc).apply_symm_apply (z₁, z₂))

private lemma tdBlock_unique {k t m : ℕ} {M : Fin (k + t - 2) → LatinSquare (Fin m)}
    (hM : AreMutuallyOrthogonal M) {c₁ c₂ : Fin (k + t)} (hc : c₁ ≠ c₂)
    (b₁ b₂ : Fin m × Fin m)
    (h1 : tdCoord M c₁ b₁.1 b₁.2 = tdCoord M c₁ b₂.1 b₂.2)
    (h2 : tdCoord M c₂ b₁.1 b₁.2 = tdCoord M c₂ b₂.1 b₂.2) : b₁ = b₂ :=
  (tdBlockEquiv M hM hc).injective (Prod.ext h1 h2)

private lemma td_eq_of_coord {k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} {allSize : Fin (k + t) → ℕ}
    {hall : ∀ c, allSize c ≤ m} (b : Fin m × Fin m)
    {p q : (c : Fin (k + t)) × Fin (allSize c)} (hc : p.1 = q.1)
    (hp : Fin.castLE (hall p.1) p.2 = tdCoord M p.1 b.1 b.2)
    (hq : Fin.castLE (hall q.1) q.2 = tdCoord M q.1 b.1 b.2) : p = q := by
  rcases p with ⟨c₁, z₁⟩
  rcases q with ⟨c₂, z₂⟩
  dsimp only at hc
  subst hc
  have hv : z₁.val = z₂.val := by
    have := congrArg Fin.val (hp.trans hq.symm)
    simpa using this
  exact congrArg (Sigma.mk c₁) (Fin.ext hv)

private noncomputable def tdFun {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)}
    (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c : Fin (k + t), Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y : Fin m, Fin r →
      LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (l : Fin r) (p q : (c : Fin (k + t)) × Fin (allSize c)) :
    (c : Fin (k + t)) × Fin (allSize c) :=
  if h : p.1 = q.1 then
    ⟨p.1, G p.1 l p.2 (cast (congrArg Fin (congrArg allSize h.symm)) q.2)⟩
  else
    let b := (tdBlockEquiv M hM h).symm (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q.1) q.2)
    have hfst : (tdCoord M p.1 b.1 b.2).val < allSize p.1 := by
      rw [tdBlockEquiv_symm_fst hM h]
      exact p.2.isLt
    have hsnd : (tdCoord M q.1 b.1 b.2).val < allSize q.1 := by
      rw [tdBlockEquiv_symm_snd hM h]
      exact q.2.isLt
    let c' := K b.1 b.2 l ⟨p.1, hfst⟩ ⟨q.1, hsnd⟩
    ⟨c'.val, ⟨(tdCoord M c'.val b.1 b.2).val, c'.property⟩⟩

private lemma tdFun_of_eq {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (l : Fin r) {p q : (c : Fin (k + t)) × Fin (allSize c)} (h : p.1 = q.1) :
    tdFun hM hall G K l p q =
      ⟨p.1, G p.1 l p.2 (cast (congrArg Fin (congrArg allSize h.symm)) q.2)⟩ := by
  dsimp only [tdFun]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma tdFun_of_ne {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (l : Fin r) {p q : (c : Fin (k + t)) × Fin (allSize c)} (h : p.1 ≠ q.1) :
    let b := (tdBlockEquiv M hM h).symm (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q.1) q.2)
    let hp : (tdCoord M p.1 b.1 b.2).val < allSize p.1 := by
      rw [tdBlockEquiv_symm_fst hM h]; exact p.2.isLt
    let hq : (tdCoord M q.1 b.1 b.2).val < allSize q.1 := by
      rw [tdBlockEquiv_symm_snd hM h]; exact q.2.isLt
    let c' := K b.1 b.2 l ⟨p.1, hp⟩ ⟨q.1, hq⟩
    tdFun hM hall G K l p q = ⟨c'.val, ⟨(tdCoord M c'.val b.1 b.2).val, c'.property⟩⟩ := by
  dsimp only [tdFun]
  rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma tdFun_group_eq_fst {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (hKI : ∀ x y l, (K x y l).IsIdempotent) (l : Fin r)
    (p q : (c : Fin (k + t)) × Fin (allSize c)) :
    (tdFun hM hall G K l p q).1 = p.1 ↔ p.1 = q.1 := by
  by_cases h : p.1 = q.1
  · rw [tdFun_of_eq hM hall G K l h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [tdFun_of_ne hM hall G K l h]
    refine ⟨fun hfst ↦ ?_, fun heq ↦ (h heq).elim⟩
    exfalso
    set b := (tdBlockEquiv M hM h).symm (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q.1) q.2)
    have hcol := ((K b.1 b.2 l).row_injective ⟨p.1, _⟩)
      ((Subtype.ext hfst).trans (hKI b.1 b.2 l ⟨p.1, _⟩).symm)
    exact h (congrArg Subtype.val hcol).symm

private lemma tdFun_group_eq_snd {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (hKI : ∀ x y l, (K x y l).IsIdempotent) (l : Fin r)
    (p q : (c : Fin (k + t)) × Fin (allSize c)) :
    (tdFun hM hall G K l p q).1 = q.1 ↔ p.1 = q.1 := by
  by_cases h : p.1 = q.1
  · rw [tdFun_of_eq hM hall G K l h]
  · rw [tdFun_of_ne hM hall G K l h]
    refine ⟨fun hfst ↦ ?_, fun heq ↦ (h heq).elim⟩
    exfalso
    set b := (tdBlockEquiv M hM h).symm (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q.1) q.2)
    have hrow := ((K b.1 b.2 l).col_injective ⟨q.1, _⟩)
      ((Subtype.ext hfst).trans (hKI b.1 b.2 l ⟨q.1, _⟩).symm)
    exact h (congrArg Subtype.val hrow)

private lemma td_active_congr {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} {allSize : Fin (k + t) → ℕ}
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    {b₁ b₂ : Fin m × Fin m} (hb : b₁ = b₂) (l : Fin r)
    {c₁ c₂ : Fin (k + t)} (h1 : (tdCoord M c₁ b₁.1 b₁.2).val < allSize c₁)
    (h2 : (tdCoord M c₂ b₁.1 b₁.2).val < allSize c₂)
    {c₁' c₂' : Fin (k + t)} (h1' : (tdCoord M c₁' b₂.1 b₂.2).val < allSize c₁')
    (h2' : (tdCoord M c₂' b₂.1 b₂.2).val < allSize c₂')
    (heq : (K b₁.1 b₁.2 l ⟨c₁, h1⟩ ⟨c₂, h2⟩).val = (K b₂.1 b₂.2 l ⟨c₁', h1'⟩ ⟨c₂', h2'⟩).val)
    (h1'' : (tdCoord M c₁' b₁.1 b₁.2).val < allSize c₁')
    (h2'' : (tdCoord M c₂' b₁.1 b₁.2).val < allSize c₂') :
    K b₁.1 b₁.2 l ⟨c₁, h1⟩ ⟨c₂, h2⟩ = K b₁.1 b₁.2 l ⟨c₁', h1''⟩ ⟨c₂', h2''⟩ := by
  subst hb
  exact Subtype.ext heq

private lemma tdFun_row_bijective {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (hKI : ∀ x y l, (K x y l).IsIdempotent) (l : Fin r)
    (p : (c : Fin (k + t)) × Fin (allSize c)) :
    Function.Bijective (fun q ↦ tdFun hM hall G K l p q) := by
  rw [← Finite.injective_iff_bijective]
  intro q₁ q₂ heq
  dsimp only at heq
  have h1 : p.1 = q₁.1 ↔ p.1 = q₂.1 := by
    rw [← tdFun_group_eq_fst hM hall G K hKI l p q₁,
      ← tdFun_group_eq_fst hM hall G K hKI l p q₂, heq]
  by_cases hp1 : p.1 = q₁.1
  · have hp2 : p.1 = q₂.1 := h1.mp hp1
    rw [tdFun_of_eq hM hall G K l hp1, tdFun_of_eq hM hall G K l hp2] at heq
    rcases q₁ with ⟨c₁, z₁⟩
    rcases q₂ with ⟨c₂, z₂⟩
    dsimp only at hp1 hp2
    subst hp1 hp2
    have hval : G p.1 l p.2 z₁ = G p.1 l p.2 z₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact congrArg (Sigma.mk p.1) ((G p.1 l).row_injective p.2 hval)
  · have hp2 : p.1 ≠ q₂.1 := fun h ↦ hp1 (h1.mpr h)
    let b₁ := (tdBlockEquiv M hM hp1).symm
      (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q₁.1) q₁.2)
    let b₂ := (tdBlockEquiv M hM hp2).symm
      (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q₂.1) q₂.2)
    let s₁ := tdFun hM hall G K l p q₁
    have hps : p.1 ≠ s₁.1 := fun h ↦ hp1 ((tdFun_group_eq_fst hM hall G K hKI l p q₁).mp h.symm)
    have hblk : b₁ = b₂ := by
      refine tdBlock_unique hM hps b₁ b₂ ?_ ?_
      · exact (tdBlockEquiv_symm_fst hM hp1 _ _).trans
          (tdBlockEquiv_symm_fst hM hp2 _ _).symm
      · have hs1_val : s₁.2.val = (tdCoord M s₁.1 b₁.1 b₁.2).val := by
          dsimp only [s₁]
          rw [tdFun_of_ne hM hall G K l hp1]
        have hs2_val : s₁.2.val = (tdCoord M s₁.1 b₂.1 b₂.2).val := by
          dsimp only [s₁]
          rw [heq, tdFun_of_ne hM hall G K l hp2]
        exact Fin.ext (hs1_val.symm.trans hs2_val)
    have hsnd1 : Fin.castLE (hall q₁.1) q₁.2 = tdCoord M q₁.1 b₁.1 b₁.2 :=
      (tdBlockEquiv_symm_snd hM hp1 _ _).symm
    have hsnd2 : Fin.castLE (hall q₂.1) q₂.2 = tdCoord M q₂.1 b₁.1 b₁.2 := by
      rw [hblk]; exact (tdBlockEquiv_symm_snd hM hp2 _ _).symm
    have hp_act : (tdCoord M p.1 b₁.1 b₁.2).val < allSize p.1 := by
      rw [tdBlockEquiv_symm_fst hM hp1]; exact p.2.isLt
    have hq1_act : (tdCoord M q₁.1 b₁.1 b₁.2).val < allSize q₁.1 := by
      rw [tdBlockEquiv_symm_snd hM hp1]; exact q₁.2.isLt
    have hq2_act : (tdCoord M q₂.1 b₁.1 b₁.2).val < allSize q₂.1 := by
      rw [hblk, tdBlockEquiv_symm_snd hM hp2]; exact q₂.2.isLt
    have hfst : (tdFun hM hall G K l p q₁).1 = (tdFun hM hall G K l p q₂).1 :=
      congrArg Sigma.fst heq
    rw [tdFun_of_ne hM hall G K l hp1, tdFun_of_ne hM hall G K l hp2] at hfst
    have heq_sub := td_active_congr K hblk l hp_act hq1_act _ _ hfst hp_act hq2_act
    have hqc : q₁.1 = q₂.1 := congrArg Subtype.val ((K b₁.1 b₁.2 l).row_injective _ heq_sub)
    exact td_eq_of_coord b₁ hqc hsnd1 hsnd2

private lemma tdFun_col_bijective {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (hKI : ∀ x y l, (K x y l).IsIdempotent) (l : Fin r)
    (q : (c : Fin (k + t)) × Fin (allSize c)) :
    Function.Bijective (fun p ↦ tdFun hM hall G K l p q) := by
  rw [← Finite.injective_iff_bijective]
  intro p₁ p₂ heq
  dsimp only at heq
  have h1 : p₁.1 = q.1 ↔ p₂.1 = q.1 := by
    rw [← tdFun_group_eq_snd hM hall G K hKI l p₁ q,
      ← tdFun_group_eq_snd hM hall G K hKI l p₂ q, heq]
  by_cases hp1 : p₁.1 = q.1
  · have hp2 : p₂.1 = q.1 := h1.mp hp1
    rw [tdFun_of_eq hM hall G K l hp1, tdFun_of_eq hM hall G K l hp2] at heq
    rcases q with ⟨cq, zq⟩
    rcases p₁ with ⟨c₁, z₁⟩
    rcases p₂ with ⟨c₂, z₂⟩
    dsimp only at hp1 hp2
    subst c₁ c₂
    have hval : G cq l z₁ zq = G cq l z₂ zq :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact congrArg (Sigma.mk cq) ((G cq l).col_injective zq hval)
  · have hp2 : p₂.1 ≠ q.1 := fun h ↦ hp1 (h1.mpr h)
    let b₁ := (tdBlockEquiv M hM hp1).symm
      (Fin.castLE (hall p₁.1) p₁.2, Fin.castLE (hall q.1) q.2)
    let b₂ := (tdBlockEquiv M hM hp2).symm
      (Fin.castLE (hall p₂.1) p₂.2, Fin.castLE (hall q.1) q.2)
    let s₁ := tdFun hM hall G K l p₁ q
    have hsq : s₁.1 ≠ q.1 := fun h ↦ hp1 ((tdFun_group_eq_snd hM hall G K hKI l p₁ q).mp h)
    have hblk : b₁ = b₂ := by
      refine tdBlock_unique hM hsq b₁ b₂ ?_ ?_
      · have hs1_val : s₁.2.val = (tdCoord M s₁.1 b₁.1 b₁.2).val := by
          dsimp only [s₁]
          rw [tdFun_of_ne hM hall G K l hp1]
        have hs2_val : s₁.2.val = (tdCoord M s₁.1 b₂.1 b₂.2).val := by
          dsimp only [s₁]
          rw [heq, tdFun_of_ne hM hall G K l hp2]
        exact Fin.ext (hs1_val.symm.trans hs2_val)
      · exact (tdBlockEquiv_symm_snd hM hp1 _ _).trans
          (tdBlockEquiv_symm_snd hM hp2 _ _).symm
    have hfst1 : Fin.castLE (hall p₁.1) p₁.2 = tdCoord M p₁.1 b₁.1 b₁.2 :=
      (tdBlockEquiv_symm_fst hM hp1 _ _).symm
    have hfst2 : Fin.castLE (hall p₂.1) p₂.2 = tdCoord M p₂.1 b₁.1 b₁.2 := by
      rw [hblk]; exact (tdBlockEquiv_symm_fst hM hp2 _ _).symm
    have hp1_act : (tdCoord M p₁.1 b₁.1 b₁.2).val < allSize p₁.1 := by
      rw [tdBlockEquiv_symm_fst hM hp1]; exact p₁.2.isLt
    have hp2_act : (tdCoord M p₂.1 b₁.1 b₁.2).val < allSize p₂.1 := by
      rw [hblk, tdBlockEquiv_symm_fst hM hp2]; exact p₂.2.isLt
    have hq_act : (tdCoord M q.1 b₁.1 b₁.2).val < allSize q.1 := by
      rw [tdBlockEquiv_symm_snd hM hp1]; exact q.2.isLt
    have hfst : (tdFun hM hall G K l p₁ q).1 = (tdFun hM hall G K l p₂ q).1 :=
      congrArg Sigma.fst heq
    rw [tdFun_of_ne hM hall G K l hp1, tdFun_of_ne hM hall G K l hp2] at hfst
    have heq_sub := td_active_congr K hblk l hp1_act hq_act _ _ hfst hp2_act hq_act
    have hpc : p₁.1 = p₂.1 := congrArg Subtype.val ((K b₁.1 b₁.2 l).col_injective _ heq_sub)
    exact td_eq_of_coord b₁ hpc hfst1 hfst2

private lemma tdFun_orthogonal {r k t m : ℕ}
    {M : Fin (k + t - 2) → LatinSquare (Fin m)} (hM : AreMutuallyOrthogonal M)
    {allSize : Fin (k + t) → ℕ} (hall : ∀ c, allSize c ≤ m)
    (G : ∀ c, Fin r → LatinSquare (Fin (allSize c)))
    (hG : ∀ c, AreMutuallyOrthogonal (G c))
    (K : ∀ x y, Fin r → LatinSquare { c : Fin (k + t) // (tdCoord M c x y).val < allSize c })
    (hKO : ∀ x y, AreMutuallyOrthogonal (K x y))
    (hKI : ∀ x y l, (K x y l).IsIdempotent) :
    let T : Fin r → LatinSquare ((c : Fin (k + t)) × Fin (allSize c)) :=
      fun l ↦ ⟨tdFun hM hall G K l,
        tdFun_row_bijective hM hall G K hKI l, tdFun_col_bijective hM hall G K hKI l⟩
    AreMutuallyOrthogonal T := by
  intro T r₁ r₂ hr
  rw [orthogonal_iff_injective]
  intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  have hs₀ : tdFun hM hall G K r₁ p₁ q₁ = tdFun hM hall G K r₁ p₂ q₂ := congrArg Prod.fst heq
  have hs₁ : tdFun hM hall G K r₂ p₁ q₁ = tdFun hM hall G K r₂ p₂ q₂ := congrArg Prod.snd heq
  have hdiff_ne : ∀ p q (hpq : p.1 ≠ q.1),
      (tdFun hM hall G K r₁ p q).1 ≠ (tdFun hM hall G K r₂ p q).1 := by
    intro p q hpq heq_c
    rw [tdFun_of_ne hM hall G K r₁ hpq, tdFun_of_ne hM hall G K r₂ hpq] at heq_c
    set b := (tdBlockEquiv M hM hpq).symm (Fin.castLE (hall p.1) p.2, Fin.castLE (hall q.1) q.2)
    have hp_act : (tdCoord M p.1 b.1 b.2).val < allSize p.1 := by
      rw [tdBlockEquiv_symm_fst hM hpq]; exact p.2.isLt
    have hq_act : (tdCoord M q.1 b.1 b.2).val < allSize q.1 := by
      rw [tdBlockEquiv_symm_snd hM hpq]; exact q.2.isLt
    let c := K b.1 b.2 r₁ ⟨p.1, hp_act⟩ ⟨q.1, hq_act⟩
    have hc2 : K b.1 b.2 r₂ ⟨p.1, hp_act⟩ ⟨q.1, hq_act⟩ = c := Subtype.ext heq_c.symm
    have hpair : (K b.1 b.2 r₁ ⟨p.1, hp_act⟩ ⟨q.1, hq_act⟩,
        K b.1 b.2 r₂ ⟨p.1, hp_act⟩ ⟨q.1, hq_act⟩) =
        (K b.1 b.2 r₁ c c, K b.1 b.2 r₂ c c) := by
      rw [hc2, hKI b.1 b.2 r₁ c, hKI b.1 b.2 r₂ c]
    have hcpq : (⟨p.fst, hp_act⟩, ⟨q.fst, hq_act⟩) = (c, c) :=
      (hKO b.1 b.2 hr).injective hpair
    exact hpq (congrArg Subtype.val ((Prod.ext_iff.mp hcpq).1.trans (Prod.ext_iff.mp hcpq).2.symm))
  have hsame_grp : p₁.1 = q₁.1 ↔ p₂.1 = q₂.1 := by
    have h1 : (tdFun hM hall G K r₁ p₁ q₁).1 = (tdFun hM hall G K r₂ p₁ q₁).1 ↔ p₁.1 = q₁.1 :=
      ⟨fun heqc ↦ by by_contra hpq; exact hdiff_ne p₁ q₁ hpq heqc,
        fun hpq ↦ by rw [tdFun_of_eq hM hall G K r₁ hpq, tdFun_of_eq hM hall G K r₂ hpq]⟩
    have h2 : (tdFun hM hall G K r₁ p₂ q₂).1 = (tdFun hM hall G K r₂ p₂ q₂).1 ↔ p₂.1 = q₂.1 :=
      ⟨fun heqc ↦ by by_contra hpq; exact hdiff_ne p₂ q₂ hpq heqc,
        fun hpq ↦ by rw [tdFun_of_eq hM hall G K r₁ hpq, tdFun_of_eq hM hall G K r₂ hpq]⟩
    rw [← h1, ← h2, hs₀, hs₁]
  by_cases hp1 : p₁.1 = q₁.1
  · have hp2 : p₂.1 = q₂.1 := hsame_grp.mp hp1
    rw [tdFun_of_eq hM hall G K r₁ hp1, tdFun_of_eq hM hall G K r₁ hp2] at hs₀
    rw [tdFun_of_eq hM hall G K r₂ hp1, tdFun_of_eq hM hall G K r₂ hp2] at hs₁
    have hc12 : p₁.1 = p₂.1 := (Sigma.mk.inj_iff.mp hs₀).1
    rcases p₁ with ⟨c₁, xp₁⟩; rcases q₁ with ⟨cq₁, xq₁⟩
    rcases p₂ with ⟨c₂, xp₂⟩; rcases q₂ with ⟨cq₂, xq₂⟩
    dsimp only at hp1 hp2 hc12
    subst hp1 hp2 hc12
    have hs0' : G c₁ r₁ xp₁ xq₁ = G c₁ r₁ xp₂ xq₂ := eq_of_heq (Sigma.mk.inj_iff.mp hs₀).2
    have hs1' : G c₁ r₂ xp₁ xq₁ = G c₁ r₂ xp₂ xq₂ := eq_of_heq (Sigma.mk.inj_iff.mp hs₁).2
    have hpair : (xp₁, xq₁) = (xp₂, xq₂) := (hG c₁ hr).injective (Prod.ext hs0' hs1')
    rcases Prod.ext_iff.mp hpair with ⟨hx, hy⟩
    subst hx hy
    rfl
  · have hp2 : p₂.1 ≠ q₂.1 := fun h ↦ hp1 (hsame_grp.mpr h)
    have h01 : (tdFun hM hall G K r₁ p₁ q₁).1 ≠ (tdFun hM hall G K r₂ p₁ q₁).1 := hdiff_ne p₁ q₁ hp1
    let b₁ := (tdBlockEquiv M hM hp1).symm
      (Fin.castLE (hall p₁.1) p₁.2, Fin.castLE (hall q₁.1) q₁.2)
    let b₂ := (tdBlockEquiv M hM hp2).symm
      (Fin.castLE (hall p₂.1) p₂.2, Fin.castLE (hall q₂.1) q₂.2)
    have hblk : b₁ = b₂ := by
      refine tdBlock_unique hM h01 b₁ b₂ ?_ ?_
      · have ha : (tdFun hM hall G K r₁ p₁ q₁).2.val =
            (tdCoord M (tdFun hM hall G K r₁ p₁ q₁).1 b₁.1 b₁.2).val := by
          rw [tdFun_of_ne hM hall G K r₁ hp1]
        have hb : (tdFun hM hall G K r₁ p₁ q₁).2.val =
            (tdCoord M (tdFun hM hall G K r₁ p₁ q₁).1 b₂.1 b₂.2).val := by
          rw [hs₀, tdFun_of_ne hM hall G K r₁ hp2]
        exact Fin.ext (ha.symm.trans hb)
      · have ha : (tdFun hM hall G K r₂ p₁ q₁).2.val =
            (tdCoord M (tdFun hM hall G K r₂ p₁ q₁).1 b₁.1 b₁.2).val := by
          rw [tdFun_of_ne hM hall G K r₂ hp1]
        have hb : (tdFun hM hall G K r₂ p₁ q₁).2.val =
            (tdCoord M (tdFun hM hall G K r₂ p₁ q₁).1 b₂.1 b₂.2).val := by
          rw [hs₁, tdFun_of_ne hM hall G K r₂ hp2]
        exact Fin.ext (ha.symm.trans hb)
    have hp1_act : (tdCoord M p₁.1 b₁.1 b₁.2).val < allSize p₁.1 := by
      rw [tdBlockEquiv_symm_fst hM hp1]; exact p₁.2.isLt
    have hq1_act : (tdCoord M q₁.1 b₁.1 b₁.2).val < allSize q₁.1 := by
      rw [tdBlockEquiv_symm_snd hM hp1]; exact q₁.2.isLt
    have hp2_act : (tdCoord M p₂.1 b₁.1 b₁.2).val < allSize p₂.1 := by
      rw [hblk, tdBlockEquiv_symm_fst hM hp2]; exact p₂.2.isLt
    have hq2_act : (tdCoord M q₂.1 b₁.1 b₁.2).val < allSize q₂.1 := by
      rw [hblk, tdBlockEquiv_symm_snd hM hp2]; exact q₂.2.isLt
    have hfst1 : (tdFun hM hall G K r₁ p₁ q₁).1 = (tdFun hM hall G K r₁ p₂ q₂).1 :=
      congrArg Sigma.fst hs₀
    rw [tdFun_of_ne hM hall G K r₁ hp1, tdFun_of_ne hM hall G K r₁ hp2] at hfst1
    have hfst2 : (tdFun hM hall G K r₂ p₁ q₁).1 = (tdFun hM hall G K r₂ p₂ q₂).1 :=
      congrArg Sigma.fst hs₁
    rw [tdFun_of_ne hM hall G K r₂ hp1, tdFun_of_ne hM hall G K r₂ hp2] at hfst2
    have heqK1 := td_active_congr K hblk r₁ hp1_act hq1_act _ _ hfst1 hp2_act hq2_act
    have heqK2 := td_active_congr K hblk r₂ hp1_act hq1_act _ _ hfst2 hp2_act hq2_act
    let Act := { c : Fin (k + t) // (tdCoord M c b₁.1 b₁.2).val < allSize c }
    have hpairK : ((⟨p₁.1, hp1_act⟩, ⟨q₁.1, hq1_act⟩) : Act × Act) =
        (⟨p₂.1, hp2_act⟩, ⟨q₂.1, hq2_act⟩) :=
      (hKO b₁.1 b₁.2 hr).injective (Prod.ext heqK1 heqK2)
    have hp_c : p₁.1 = p₂.1 := congrArg Subtype.val (Prod.ext_iff.mp hpairK).1
    have hq_c : q₁.1 = q₂.1 := congrArg Subtype.val (Prod.ext_iff.mp hpairK).2
    have hx1 : Fin.castLE (hall p₁.1) p₁.2 = tdCoord M p₁.1 b₁.1 b₁.2 :=
      (tdBlockEquiv_symm_fst hM hp1 _ _).symm
    have hx2 : Fin.castLE (hall p₂.1) p₂.2 = tdCoord M p₂.1 b₁.1 b₁.2 := by
      rw [hblk]; exact (tdBlockEquiv_symm_fst hM hp2 _ _).symm
    have hy1 : Fin.castLE (hall q₁.1) q₁.2 = tdCoord M q₁.1 b₁.1 b₁.2 :=
      (tdBlockEquiv_symm_snd hM hp1 _ _).symm
    have hy2 : Fin.castLE (hall q₂.1) q₂.2 = tdCoord M q₂.1 b₁.1 b₁.2 := by
      rw [hblk]; exact (tdBlockEquiv_symm_snd hM hp2 _ _).symm
    exact Prod.ext (td_eq_of_coord b₁ hp_c hx1 hx2) (td_eq_of_coord b₁ hq_c hy1 hy2)

private lemma td_existsMols_mono {r s m : ℕ} (hle : r ≤ s) (h : ExistsMols s m) :
    ExistsMols r m := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i ↦ M (Fin.castLE hle i), fun i j hij ↦ hM (fun heq ↦ hij ?_)⟩
  have hval : (Fin.castLE hle i).val = (Fin.castLE hle j).val := congrArg Fin.val heq
  exact Fin.ext (by simpa using hval)

private lemma td_le_sub_two_of_existsIdempotentMols {r k : ℕ} (hk : 2 ≤ k)
    (h : ExistsIdempotentMols r k) : r ≤ k - 2 := by
  obtain ⟨K, hK, hKI⟩ := h
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
  have hge2 : ∀ i : Fin r, 2 ≤ (K i a b).val := by
    intro i
    have h0 : (K i a b).val ≠ 0 := by
      intro heq
      have h' : K i a b = K i a a := by
        rw [hKI i a]
        exact Fin.ext heq
      exact hab ((K i).row_injective a h').symm
    have h1 : (K i a b).val ≠ 1 := by
      intro heq
      have h' : K i a b = K i b b := by
        rw [hKI i b]
        exact Fin.ext heq
      exact hab ((K i).col_injective b h')
    omega
  let f : Fin r → Fin (k - 2) := fun i ↦
    ⟨(K i a b).val - 2, by have := (K i a b).isLt; have := hge2 i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (K i a b).val - 2 = (K j a b).val - 2 := congrArg Fin.val hij
    have hi2 := hge2 i
    have hj2 := hge2 j
    have hcab : K i a b = K j a b := Fin.ext (by omega)
    let c := K i a b
    have hpair : (K i a b, K j a b) = (K i c c, K j c c) := by
      rw [hKI i c, hKI j c]
      exact Prod.ext rfl hcab.symm
    have heqab : (a, b) = (c, c) := (hK hne).injective hpair
    exact hab ((Prod.ext_iff.mp heqab).1.trans (Prod.ext_iff.mp heqab).2.symm)
  simpa using Fintype.card_le_of_injective f hf

/-- General `t`-group truncated transversal design construction for `r` mutually orthogonal Latin
squares: given `2 ≤ k`, `t` truncated group sizes `size j ≤ m`, `k + t - 2` MOLS of order `m`,
`r` MOLS of each truncated group size `size j`, and `r` idempotent MOLS of every block size `s`
with `k ≤ s ≤ k + t`, there exist `r` mutually orthogonal Latin squares of order
`k * m + ∑ j, size j`. -/
theorem existsMols_of_truncated_td {r k t m : ℕ} (hk : 2 ≤ k)
    (size : Fin t → ℕ) (hsize : ∀ j, size j ≤ m)
    (hm_mols : ExistsMols (k + t - 2) m)
    (hgrp : ∀ j, ExistsMols r (size j))
    (hblk : ∀ s, k ≤ s → s ≤ k + t → ExistsIdempotentMols r s) :
    ExistsMols r (k * m + ∑ j : Fin t, size j) := by
  classical
  have hr_le : r ≤ k + t - 2 := by
    have hk_le : r ≤ k - 2 :=
      td_le_sub_two_of_existsIdempotentMols hk (hblk k le_rfl (Nat.le_add_right k t))
    omega
  have hmr : ExistsMols r m := td_existsMols_mono hr_le hm_mols
  let allSize : Fin (k + t) → ℕ := Fin.addCases (fun _ ↦ m) size
  have hall : ∀ c : Fin (k + t), allSize c ≤ m := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · dsimp only [allSize]; rw [Fin.addCases_left]
    · dsimp only [allSize]; rw [Fin.addCases_right]; exact hsize j
  have hcardV : Fintype.card ((c : Fin (k + t)) × Fin (allSize c)) =
      k * m + ∑ j : Fin t, size j := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_add]
    simp [allSize]
  obtain ⟨M, hM⟩ := hm_mols
  obtain ⟨Gm, hGm⟩ := hmr
  have hG_all : ∀ c : Fin (k + t), ∃ G : Fin r → LatinSquare (Fin (allSize c)),
      AreMutuallyOrthogonal G := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · dsimp only [allSize]; rw [Fin.addCases_left]; exact ⟨Gm, hGm⟩
    · dsimp only [allSize]; rw [Fin.addCases_right]; exact hgrp j
  let G : ∀ c, Fin r → LatinSquare (Fin (allSize c)) := fun c ↦ Classical.choose (hG_all c)
  have hG : ∀ c, AreMutuallyOrthogonal (G c) :=
    fun c ↦ Classical.choose_spec (hG_all c)
  let Active (x y : Fin m) := { c : Fin (k + t) // (tdCoord M c x y).val < allSize c }
  have hK_all : ∀ x y : Fin m, ∃ K : Fin r → LatinSquare (Active x y),
      AreMutuallyOrthogonal K ∧ ∀ l, (K l).IsIdempotent := by
    intro x y
    have hlo : k ≤ Fintype.card (Active x y) := by
      let f : Fin k → Active x y := fun i ↦
        ⟨Fin.castAdd t i, by
          have hi : allSize (Fin.castAdd t i) = m := by simp [allSize]
          rw [hi]
          exact (tdCoord M (Fin.castAdd t i) x y).isLt⟩
      have hf : Function.Injective f := fun _ _ heq ↦
        Fin.ext (congrArg (fun x ↦ x.val.val) heq)
      simpa using Fintype.card_le_of_injective f hf
    have hhi : Fintype.card (Active x y) ≤ k + t := by
      simpa using Fintype.card_subtype_le
        (fun c : Fin (k + t) ↦ (tdCoord M c x y).val < allSize c)
    obtain ⟨K, hK, hKI⟩ := hblk (Fintype.card (Active x y)) hlo hhi
    exact (existsIdempotentMols_iff_of_equiv (Equiv.refl (Fin r))
      (Fintype.equivFin (Active x y))).mpr ⟨K, hK, hKI⟩
  let K : ∀ x y, Fin r → LatinSquare (Active x y) := fun x y ↦ Classical.choose (hK_all x y)
  have hKO : ∀ x y, AreMutuallyOrthogonal (K x y) :=
    fun x y ↦ (Classical.choose_spec (hK_all x y)).1
  have hKI : ∀ x y l, (K x y l).IsIdempotent :=
    fun x y l ↦ (Classical.choose_spec (hK_all x y)).2 l
  exact (existsMols_iff_of_card (Fintype.card_fin r) hcardV).mp
    ⟨_, tdFun_orthogonal hM hall G hG K hKO hKI⟩

/-- One-group truncated transversal design construction for `r` MOLS: given `2 ≤ k`, `u ≤ m`,
`k - 1` MOLS of order `m`, `r` MOLS of order `u`, and `r` idempotent MOLS of orders `k` and
`k + 1`, there exist `r` mutually orthogonal Latin squares of order `k * m + u`. -/
theorem existsMols_of_one_truncated_td {r k m u : ℕ} (hk : 2 ≤ k) (hu : u ≤ m)
    (hkm : ExistsMols (k - 1) m) (hu_mols : ExistsMols r u)
    (hk_idem : ExistsIdempotentMols r k) (hk1_idem : ExistsIdempotentMols r (k + 1)) :
    ExistsMols r (k * m + u) := by
  have hkm' : ExistsMols (k + 1 - 2) m := by
    simpa [show k + 1 - 2 = k - 1 by omega] using hkm
  have haux := existsMols_of_truncated_td hk (fun _ : Fin 1 ↦ u) (fun _ ↦ hu) hkm'
    (fun _ ↦ hu_mols) (fun s hs1 hs2 ↦ by
      have hs : s = k ∨ s = k + 1 := by omega
      rcases hs with rfl | rfl
      · exact hk_idem
      · exact hk1_idem)
  simpa using haux

/-- Two-group truncated transversal design construction for `r` MOLS: given `2 ≤ k`, `u ≤ m`,
`w ≤ m`, `k` MOLS of order `m`, `r` MOLS of orders `u` and `w`, and `r` idempotent MOLS of orders
`k`, `k + 1`, and `k + 2`, there exist `r` mutually orthogonal Latin squares of order
`k * m + u + w`. -/
theorem existsMols_of_two_truncated_td {r k m u w : ℕ} (hk : 2 ≤ k) (hu : u ≤ m) (hw : w ≤ m)
    (hkm : ExistsMols k m) (hu_mols : ExistsMols r u) (hw_mols : ExistsMols r w)
    (hk_idem : ExistsIdempotentMols r k) (hk1_idem : ExistsIdempotentMols r (k + 1))
    (hk2_idem : ExistsIdempotentMols r (k + 2)) :
    ExistsMols r (k * m + u + w) := by
  have hkm' : ExistsMols (k + 2 - 2) m := by simpa using hkm
  have haux := existsMols_of_truncated_td (t := 2) hk ![u, w]
    (fun j ↦ by fin_cases j <;> assumption) hkm'
    (fun j ↦ by fin_cases j <;> assumption)
    (fun s hs1 hs2 ↦ by
      have hs : s = k ∨ s = k + 1 ∨ s = k + 2 := by omega
      rcases hs with rfl | rfl | rfl <;> assumption)
  simpa [Fin.sum_univ_two, add_assoc] using haux

/-- Specialized one-group truncated transversal design construction for two MOLS with `4 ≤ k`.
See `LatinSquare.existsMols_of_one_truncated_td` for the general `r`-MOLS version with `2 ≤ k`
and without the redundant `hm2` hypothesis. -/
theorem existsMols_two_of_one_truncated_td {k m u : ℕ} (hk4 : 4 ≤ k) (hu : u ≤ m)
    (hkm : ExistsMols (k - 1) m) (hm2 : ExistsMols 2 m) (hu2 : ExistsMols 2 u)
    (hk2 : ExistsIdempotentMols 2 k) (hk12 : ExistsIdempotentMols 2 (k + 1)) :
    ExistsMols 2 (k * m + u) :=
  (fun _ ↦ existsMols_of_one_truncated_td (by omega) hu hkm hu2 hk2 hk12) hm2

/-- Specialized two-group truncated transversal design construction for two MOLS at `k = 7`.
See `LatinSquare.existsMols_of_two_truncated_td` for the general `r`-MOLS, arbitrary-`k` version
without the redundant `hm2` hypothesis. -/
theorem existsMols_two_of_two_truncated_td {m u w : ℕ} (hu : u ≤ m) (hw : w ≤ m)
    (hm7 : ExistsMols 7 m) (hm2 : ExistsMols 2 m) (hu2 : ExistsMols 2 u) (hw2 : ExistsMols 2 w) :
    ExistsMols 2 (7 * m + u + w) :=
  (fun _ ↦ existsMols_of_two_truncated_td (k := 7) (by decide) hu hw hm7 hu2 hw2
    (existsIdempotentMols_two_of_prime_pow Nat.prime_seven.isPrimePow (by decide))
    (existsIdempotentMols_two_of_prime_pow
      ((isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩) (by decide))
    (existsIdempotentMols_two_of_prime_pow
      ((isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩) (by decide))) hm2

/-- Concrete application: two orthogonal Latin squares of order `50 = 7 * 7 + 1` via a one-group
truncated `TD(8, 7)`. -/
theorem existsMols_two_fifty : ExistsMols 2 50 := by
  have h7p : IsPrimePow 7 := Nat.prime_seven.isPrimePow
  have h8p : IsPrimePow 8 :=
    (isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩
  exact existsMols_of_one_truncated_td (k := 7) (m := 7) (u := 1) (by decide) (by decide)
    (existsMols_prime_pow h7p) (existsMols_one_right 2)
    (existsIdempotentMols_two_of_prime_pow h7p (by decide))
    (existsIdempotentMols_two_of_prime_pow h8p (by decide))

end TruncatedTD

end LatinSquare

end EulerOfficers
