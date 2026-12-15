/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapCyclic
public import LeanPool.EffectiveBGT.GapSeries

/-! Splitting a short abelian extension into cyclic extensions. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X Y : Finset G}
variable {H : Subgroup G} {g : G} {u L r : ℕ}


/-- Only the infinite cyclic lifting theorem is needed for the series. -/
def CyclicLift (S : Finset G) (u L : ℕ) : Prop :=
  ∀ Y ⊆ S ^ L, ∀ g ∈ S ^ L, g ∈ Subgroup.normalizer (gen Y) →
    PowerRank (gen Y) (u ^ 4) → Virtual (gen Y) → Virtual (extendBy (gen Y) g)

omit [DecidableEq G] in
theorem distinct_powers (free : ∀ p : ℕ, 0 < p → g ^ p ∉ H) {i j : ℕ} (lt : i < j)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) : g ^ i * x ≠ g ^ j * y := by
  intro eq
  have t : x = g ^ (j - i) * y := by
    apply mul_left_cancel (a := g ^ i)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le]
    exact eq
  apply free (j - i) (by omega)
  have e := H.mul_mem hx (H.inv_mem hy)
  rwa [t, mul_inv_cancel_right] at e

theorem repeated {m : ℕ} (hg : g ∈ S ^ m) (n : ℕ) : g ^ n ∈ S ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mem_power ih hg

/-- A box of prescribed cardinality inside both a bounded power of the alphabet and the chosen
subgroup. -/
def Box (S : Finset G) (L r : ℕ) (H : Subgroup G) : Prop :=
  ∃ C ⊆ S ^ (L ^ 2 * r), (∀ c ∈ C, c ∈ H) ∧ C.card = L ^ r

theorem Box.mono (a : Box S L r H) {K : Subgroup G} (le : H ≤ K) : Box S L r K := by
  obtain ⟨C, c, d, e⟩ := a
  exact ⟨C, c, fun _ x => le (d _ x), e⟩

theorem Box.adjoin (a : Box S L r H) (s : Alphabet S) (hg : g ∈ S ^ L)
    (free : ∀ p : ℕ, 0 < p → g ^ p ∉ H) : Box S L (r + 1) (extendBy H g) := by
  obtain ⟨C, c, d, e⟩ := a
  let f := fun t : Fin L × G => g ^ t.1.val * t.2
  let A := (univ : Finset (Fin L)) ×ˢ C
  have inj : Set.InjOn f A := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy eq
    have xi := d _ (mem_product.mp hx).2
    have yi := d _ (mem_product.mp hy).2
    rcases lt_trichotomy i j with ij|rfl|ji
    · exact (distinct_powers free ij xi yi eq).elim
    · exact Prod.ext rfl (mul_left_cancel eq)
    exact (distinct_powers free ji yi xi eq.symm).elim
  refine ⟨A.image f,?_,?_,?_⟩
  · intro w hw
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_image.mp hw
    have b : L * i.val ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ i.isLt.le
    rw [Nat.mul_succ, add_comm]
    exact mem_power (s.pad (repeated hg i.val) b) (c (mem_product.mp hx).2)
  · intro w hw
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_image.mp hw
    exact (extendBy H g).mul_mem ((extendBy H g).pow_mem (extension_mem _ _) _)
      (base_le _ _ (d _ (mem_product.mp hx).2))
  rw [card_image_of_injOn inj]
  simp only [A, card_product, card_univ, Fintype.card_fin, e, pow_succ']

theorem Box.bound (a : Box S L (r + 1) H) (hr : r ≤ u) (h : Scale u L) (s : Alphabet S)
    (vol : (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u) : r + 1 ≤ u := by
  have cap : L ^ 2 * (r + 1) ≤ L ^ growthVolumeExponent := by
    have big := h.large
    have l := h.ul
    have z : r + 1 ≤ L ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_left _ z).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right h.lp (by decide))
  obtain ⟨C, cs, _, size⟩ := a
  have b :=
    size.symm.le.trans ((card_le_card (cs.trans (pow_subset_pow_right s.unit cap))).trans vol)
  exact (Nat.pow_le_pow_iff_right (by have := h.large; omega : 1 < L)).mp b

theorem series_rank_bound (big : 1048576 ≤ u) {n : ℕ} (hn : n ≤ (u + 1) ^ 2) :
    n * u ≤ u ^ 4 := by
  calc
    _ ≤ (2 * u) ^ 2 * u := Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left (by omega) _))
    _ = 4 * u ^ 3 := by ring
    _ ≤ u * u ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' u 3).symm

theorem lift_abelian (h : Scale u L) (s : Alphabet S) (vol : (S ^ (L ^ growthVolumeExponent)).card
    ≤ L ^ u)
    (lift : CyclicLift S u L) (xs : X ⊆ S ^ L) (ys : Y ⊆ S ^ L)
    (eq : gen Y = ⁅gen X, gen X⁆) {n : ℕ} (hn : n + 1 ≤ (u + 1) ^ 2)
    (rk : PowerRank (gen Y) (n * u)) (v : Virtual (gen Y)) :
    PowerRank (gen X) ((n + 1) * u) ∧ Virtual (gen X) := by
  have base : gen Y ≤ gen X := eq.le.trans (Subgroup.commutator_le_self _)
  have aux (T : Finset G) (ts : T ⊆ X) :
      ∃ j ≤ u, Box S L j (gen (T ∪ Y)) ∧ PowerRank (gen (T ∪ Y)) (n * u + j) ∧
        Virtual (gen (T ∪ Y)) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [empty_union]
      exact ⟨0, Nat.zero_le _, ⟨{1}, by simp, by simp, by simp⟩, rk, v⟩
    | @insert g T _ ih =>
      obtain ⟨gx, t⟩ := insert_subset_iff.mp ts
      obtain ⟨j, ju, box, p, w⟩ := ih t
      have sub : gen (T ∪ Y) ≤ gen X := by
        apply gen_le.mpr
        intro x hx
        exact (mem_union.mp hx).elim (fun e => letter (t e)) (fun e => base (letter e))
      have norm : g ∈ Subgroup.normalizer (gen (T ∪ Y)) :=
        normalizes_of_comm sub (eq.ge.trans (gen_mono subset_union_right)) (letter gx)
      rw [insert_union, gen_insert]
      by_cases e : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ gen (T ∪ Y)
      · obtain ⟨k, hk, pow⟩ := e
        have c := (Covers.of_le le_rfl).cyclic norm hk pow
        exact ⟨j, ju, box.mono (base_le _ _), p.extend (base_le _ _) c, w.extend (base_le _ _) c⟩
      push Not at e
      have box' := box.adjoin s (xs gx) e
      have step_bound : n * u + j ≤ (n + 1) * u := by
        rw [Nat.succ_mul]
        omega
      have lim := step_bound.trans (series_rank_bound h.big hn)
      exact ⟨j + 1, box'.bound ju h s vol, box', p.cyclic norm,
        lift _ (union_subset (t.trans xs) ys) g (xs gx) norm (p.mono lim) w⟩
  have top : gen (X ∪ Y) = gen X := by
    apply le_antisymm _ (gen_mono subset_union_left)
    apply gen_le.mpr
    intro x hx
    exact (mem_union.mp hx).elim letter (fun e => base (letter e))
  obtain ⟨j, ju, _, p, w⟩ := aux X (Subset.refl _)
  rw [top] at p w
  exact ⟨p.mono (by rw [Nat.succ_mul]; omega), w⟩

theorem Series.lift (h : Scale u L) (s : Alphabet S) (vol : (S ^ (L ^ growthVolumeExponent)).card
    ≤ L ^ u)
    (lift : CyclicLift S u L) {n : ℕ} (chain : Series (S ^ L) n H) (hn : n ≤ (u + 1) ^ 2) :
    PowerRank H (n * u) ∧ Virtual H := by
  induction chain with
  | start fin => exact ⟨(rank_finite fin).mono (Nat.zero_le _), virtual_finite fin⟩
  | extend _ le fi ih => exact ⟨(ih hn).1.extend le fi, (ih hn).2.extend le fi⟩
  | abelian _ xs ys eq ih =>
    obtain ⟨rk, v⟩ := ih (by omega)
    exact lift_abelian h s vol lift xs ys eq hn rk v

end BGT.Gap
