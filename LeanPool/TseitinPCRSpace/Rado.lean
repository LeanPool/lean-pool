/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Rado's theorem for an abstract finite rank function

Not in Mathlib (rev d13f23b7). Stated for a rank function on `Finset α`
(normalized, monotone, unit increase, submodular), which is what the proof of
the compression lemma (lemma B) needs (the linear rank of the projections of the `F₂` cycle
space and its contractions).
-/

@[expose] public section

namespace TseitinPCRSpace

/-- A matroid rank function on finite subsets of `α`. -/
structure RankFn (α : Type*) [DecidableEq α] where
  /-- The rank of a finite subset of the ground type. -/
  r : Finset α → ℕ
  empty : r ∅ = 0
  mono : ∀ A B : Finset α, A ⊆ B → r A ≤ r B
  insert_le : ∀ (A : Finset α) (e : α), r (insert e A) ≤ r A + 1
  submod : ∀ A B : Finset α, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

namespace RankFn

variable {α : Type*} [DecidableEq α] (ρ : RankFn α)

/-- Independent sets: rank equals cardinality. -/
def Indep (I : Finset α) : Prop := ρ.r I = I.card

theorem le_card (A : Finset α) : ρ.r A ≤ A.card := by
  refine Finset.induction_on A ?_ ?_
  · simp [ρ.empty]
  · intro a s ha ih
    have h1 := ρ.insert_le s a
    rw [Finset.card_insert_of_notMem ha]
    omega

/-- Contraction by `X`: `r_X(A) = r(A ∪ X) − r(X)`. -/
def contract (X : Finset α) : RankFn α where
  r A := ρ.r (A ∪ X) - ρ.r X
  empty := by simp
  mono := by
    intro A B h
    exact Nat.sub_le_sub_right (ρ.mono _ _ (Finset.union_subset_union h (subset_refl X))) _
  insert_le := by
    intro A e
    have h1 := ρ.insert_le (A ∪ X) e
    have h2 := ρ.mono X (A ∪ X) Finset.subset_union_right
    rw [Finset.insert_union]
    omega
  submod := by
    intro A B
    have h := ρ.submod (A ∪ X) (B ∪ X)
    have e1 : (A ∪ X) ∪ (B ∪ X) = (A ∪ B) ∪ X := by
      ext x
      simp [or_left_comm, or_comm]
    have e2 : (A ∪ X) ∩ (B ∪ X) = (A ∩ B) ∪ X := by ext; simp; tauto
    rw [e1, e2] at h
    have m1 := ρ.mono X ((A ∪ B) ∪ X) Finset.subset_union_right
    have m2 := ρ.mono X ((A ∩ B) ∪ X) Finset.subset_union_right
    have m3 := ρ.mono X (A ∪ X) Finset.subset_union_right
    have m4 := ρ.mono X (B ∪ X) Finset.subset_union_right
    omega

theorem contract_r (X A : Finset α) : (ρ.contract X).r A = ρ.r (A ∪ X) - ρ.r X := rfl

/-- `ρ(A ∪ X) ≥ ρ(X)`, so the subtraction in `contract` is exact. -/
theorem contract_r_add (X A : Finset α) :
    (ρ.contract X).r A + ρ.r X = ρ.r (A ∪ X) := by
  rw [contract_r]
  exact Nat.sub_add_cancel (ρ.mono X (A ∪ X) Finset.subset_union_right)

/-- Elements of `X` are loops of the contraction. -/
theorem contract_r_of_subset (X A : Finset α) (h : A ⊆ X) : (ρ.contract X).r A = 0 := by
  rw [contract_r, Finset.union_eq_right.mpr h, Nat.sub_self]

/-- An independent set of the contraction misses `X` (if it consists of non-loops). -/
theorem contract_indep_disjoint (X I : Finset α) (h : (ρ.contract X).Indep I) :
    Disjoint I X := by
  rw [Finset.disjoint_left]
  intro e heI heX
  have h1 : I ∪ X = I.erase e ∪ X := by
    ext z
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hz | hz)
      · by_cases hze : z = e
        · right
          rw [hze]
          exact heX
        · left
          exact ⟨hze, hz⟩
      · right
        exact hz
    · rintro (⟨_, hz⟩ | hz)
      · left
        exact hz
      · right
        exact hz
  have h2 := (ρ.contract X).le_card (I.erase e)
  have h3 := Finset.card_erase_of_mem heI
  have h4 : (ρ.contract X).r I = (ρ.contract X).r (I.erase e) := by
    rw [contract_r, contract_r, h1]
  have h5 : 0 < I.card := Finset.card_pos.mpr ⟨e, heI⟩
  unfold Indep at h
  omega

/-- Subsets of independent sets are independent. -/
theorem indep_subset {A B : Finset α} (hA : ρ.Indep A) (hBA : B ⊆ A) : ρ.Indep B := by
  have hs := ρ.submod B (A \ B)
  rw [Finset.union_sdiff_of_subset hBA, Finset.inter_sdiff_self, ρ.empty] at hs
  have h1 := ρ.le_card (A \ B)
  have h2 := Finset.card_sdiff_add_card_eq_card hBA
  have h3 := ρ.le_card B
  unfold Indep at hA ⊢
  omega

/-- If `K ⊆ X` is independent and `P` is independent in `M / X`, then `K ∪ P` is
independent (and `K`, `P` are disjoint). -/
theorem indep_union_of_contract {K X P : Finset α} (hK : ρ.Indep K) (hKX : K ⊆ X)
    (hP : (ρ.contract X).Indep P) : ρ.Indep (K ∪ P) := by
  have hdisj := ρ.contract_indep_disjoint X P hP
  have hs := ρ.submod (K ∪ P) X
  have e1 : K ∪ P ∪ X = P ∪ X := by
    ext z
    simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (hKX h)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have e2 : (K ∪ P) ∩ X = K := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd hx (Finset.disjoint_left.mp hdisj h)
    · intro h
      exact ⟨Or.inl h, hKX h⟩
  rw [e1, e2] at hs
  have hKP : Disjoint K P :=
    Finset.disjoint_left.mpr fun z hzK hzP => Finset.disjoint_left.mp hdisj hzP (hKX hzK)
  have hc := Finset.card_union_add_card_inter K P
  rw [Finset.disjoint_iff_inter_eq_empty.mp hKP, Finset.card_empty] at hc
  have hm := ρ.mono X (P ∪ X) Finset.subset_union_right
  have h3 := ρ.le_card (K ∪ P)
  unfold Indep at hK hP ⊢
  rw [contract_r] at hP
  omega

/-- If `P ∪ T` (disjoint) is independent in `M / X`, then `T` is independent in
`M / (X ∪ P)`. -/
theorem contract_indep_union_right {X P T : Finset α} (h : (ρ.contract X).Indep (P ∪ T))
    (hPT : Disjoint P T) : (ρ.contract (X ∪ P)).Indep T := by
  unfold Indep at h ⊢
  rw [contract_r] at h ⊢
  have e1 : P ∪ T ∪ X = T ∪ (X ∪ P) := by ext; simp; tauto
  rw [e1] at h
  have hc := Finset.card_union_add_card_inter P T
  rw [Finset.disjoint_iff_inter_eq_empty.mp hPT, Finset.card_empty] at hc
  have h1 := (ρ.contract X).le_card P
  rw [contract_r, Finset.union_comm P X] at h1
  have h3 := (ρ.contract (X ∪ P)).le_card T
  rw [contract_r] at h3
  have m1 := ρ.mono X (X ∪ P) Finset.subset_union_left
  have m2 := ρ.mono (X ∪ P) (T ∪ (X ∪ P)) Finset.subset_union_right
  omega

/-- If deleting `x` from `A i` breaks the Hall–Rado condition, the witness is a set
`J ∌ i` with `r((A i ∖ x) ∪ ⋃_{j ∈ J} A j) ≤ |J|`. -/
theorem rado_fail_witness {ι : Type*} [DecidableEq ι] (A : ι → Finset α)
    (hall : ∀ I : Finset ι, I.card ≤ ρ.r (I.biUnion A)) (i : ι) (x : α) (I : Finset ι)
    (hI : ρ.r (I.biUnion (Function.update A i ((A i).erase x))) < I.card) :
    ∃ J : Finset ι, i ∉ J ∧ ρ.r ((A i).erase x ∪ J.biUnion A) ≤ J.card := by
  by_cases hi : i ∈ I
  · refine ⟨I.erase i, Finset.notMem_erase i I, ?_⟩
    have hJ : (I.erase i).biUnion (Function.update A i ((A i).erase x)) =
        (I.erase i).biUnion A :=
      Finset.biUnion_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [← Finset.insert_erase hi, Finset.biUnion_insert, Function.update_self, hJ,
      Finset.card_insert_of_notMem (Finset.notMem_erase i I)] at hI
    omega
  · exfalso
    have hJ : I.biUnion (Function.update A i ((A i).erase x)) = I.biUnion A :=
      Finset.biUnion_congr rfl fun j hj =>
        Function.update_of_ne (fun (h : j = i) => hi (h ▸ hj)) _ _
    rw [hJ] at hI
    exact absurd (hall I) (by omega)

/-- Two distinct elements of `A i` cannot both be critical (submodularity). -/
theorem rado_not_both_critical {ι : Type*} (A : ι → Finset α)
    (hall : ∀ I : Finset ι, I.card ≤ ρ.r (I.biUnion A)) (i : ι) (x y : α) (hxy : x ≠ y)
    (J₁ J₂ : Finset ι) (hi₁ : i ∉ J₁) (hi₂ : i ∉ J₂)
    (h₁ : ρ.r ((A i).erase x ∪ J₁.biUnion A) ≤ J₁.card)
    (h₂ : ρ.r ((A i).erase y ∪ J₂.biUnion A) ≤ J₂.card) : False := by
  classical
  set S₁ := (A i).erase x ∪ J₁.biUnion A
  set S₂ := (A i).erase y ∪ J₂.biUnion A
  have hsub := ρ.submod S₁ S₂
  have hU : (insert i (J₁ ∪ J₂)).biUnion A ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion]
    rw [Finset.mem_insert, Finset.mem_union] at hj
    rcases hj with hji | hj1 | hj2
    · rw [hji] at hzj
      by_cases hzx : z = x
      · right
        left
        exact ⟨fun hzy => hxy (hzx.symm.trans hzy), hzj⟩
      · left
        left
        exact ⟨hzx, hzj⟩
    · left
      right
      exact ⟨j, hj1, hzj⟩
    · right
      right
      exact ⟨j, hj2, hzj⟩
  have hI : (J₁ ∩ J₂).biUnion A ⊆ S₁ ∩ S₂ := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz
    rw [Finset.mem_inter] at hj ⊢
    exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj.1, hzj⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj.2, hzj⟩)⟩
  have hU' := (hall (insert i (J₁ ∪ J₂))).trans (ρ.mono _ _ hU)
  have hI' := (hall (J₁ ∩ J₂)).trans (ρ.mono _ _ hI)
  have hiU : i ∉ J₁ ∪ J₂ := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hi₁ h
    · exact hi₂ h
  rw [Finset.card_insert_of_notMem hiU] at hU'
  have hc := Finset.card_union_add_card_inter J₁ J₂
  omega

/-- Rado's theorem (sufficiency direction): if every subfamily `I` satisfies
`|I| ≤ r(⋃_{i ∈ I} A i)`, the family has a system of distinct representatives that is
independent. Repeated sets in the family are allowed (indexed family). -/
theorem rado {ι : Type*} [Fintype ι] (A : ι → Finset α)
    (hall : ∀ I : Finset ι, I.card ≤ ρ.r (I.biUnion A)) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
      ρ.Indep (Finset.univ.image f) := by
  classical
  suffices H : ∀ n (A : ι → Finset α), ∑ i, (A i).card = n →
      (∀ I : Finset ι, I.card ≤ ρ.r (I.biUnion A)) →
      ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
        ρ.Indep (Finset.univ.image f) from H _ A rfl hall
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hall
  by_cases hs : ∀ i, (A i).card ≤ 1
  · have hne : ∀ i, (A i).Nonempty := by
      intro i
      rw [← Finset.ne_empty_iff_nonempty]
      intro he
      have := hall {i}
      rw [Finset.singleton_biUnion, he, ρ.empty, Finset.card_singleton] at this
      omega
    choose f hf using hne
    have hAf : ∀ i, A i = {f i} := by
      intro i
      exact Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hf i, fun b hb => Finset.card_le_one.mp (hs i) b hb (f i) (hf i)⟩
    have hbU : ∀ I : Finset ι, I.biUnion A = I.image f := by
      intro I
      ext z
      simp [Finset.mem_biUnion, hAf, eq_comm]
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h2 := hall {i, j}
      rw [hbU, Finset.image_insert, Finset.image_singleton, hij, Finset.insert_eq_of_mem
        (Finset.mem_singleton_self _), Finset.card_pair hne] at h2
      have := ρ.le_card {f j}
      rw [Finset.card_singleton] at this
      omega
    refine ⟨f, hinj, hf, ?_⟩
    have h1 := hall Finset.univ
    rw [hbU, Finset.card_univ] at h1
    have h2 := ρ.le_card (Finset.univ.image f)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h2
    unfold Indep
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    omega
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hi
    have hdec : ∀ z ∈ A i, ∑ j, (Function.update A i ((A i).erase z) j).card < n := by
      intro z hz
      rw [← hn]
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          exact Finset.card_erase_le
        · simp [Function.update_of_ne hji]
      · exact ⟨i, Finset.mem_univ _, by
          rw [Function.update_self]
          exact Finset.card_erase_lt_of_mem hz⟩
    have hsubA : ∀ z j, Function.update A i ((A i).erase z) j ⊆ A j := by
      intro z j
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact Finset.erase_subset _ _
      · simp [Function.update_of_ne hji]
    have key : ∃ z ∈ A i, ∀ I : Finset ι,
        I.card ≤ ρ.r (I.biUnion (Function.update A i ((A i).erase z))) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨I₁, hI₁⟩ := hcon x hx
      obtain ⟨I₂, hI₂⟩ := hcon y hy
      obtain ⟨J₁, hi₁, h₁⟩ := ρ.rado_fail_witness A hall i x I₁ hI₁
      obtain ⟨J₂, hi₂, h₂⟩ := ρ.rado_fail_witness A hall i y I₂ hI₂
      exact ρ.rado_not_both_critical A hall i x y hxy J₁ J₂ hi₁ hi₂ h₁ h₂
    obtain ⟨z, hz, hallz⟩ := key
    obtain ⟨f, hinj, hmem, hind⟩ := ih _ (hdec z hz) _ rfl hallz
    exact ⟨f, hinj, fun j => hsubA z j (hmem j), hind⟩

end RankFn

end TseitinPCRSpace
