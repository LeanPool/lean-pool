/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapSelection

/-! Generating the derived subgroup by conjugated commutators of bounded length. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped commutatorElement
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
variable {H : Subgroup G} {i k : ℕ}

open Classical in
/-- The conjugated commutator tests obtained from two letters and a word of length `k`. -/
def brackets (S : Finset G) (k : ℕ) :=
  S.biUnion fun x => S.biUnion fun y => (S ^ k).image (twist x y)

open Classical in
theorem mem_brackets {a : G} : a ∈ brackets S k ↔
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S ^ k, twist x y z = a := by
  simp only [brackets, mem_biUnion, mem_image]

open Classical in
theorem brackets_subset (h : Alphabet S) (k : ℕ) :
    brackets S k ⊆ S ^ (2 * k + 4) := by
  intro a ha
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp ha
  exact twist_mem h.inv (in_power h.unit hx (by decide : 1 ≤ 1))
    (in_power h.unit hy (by decide)) hz

open Classical in
theorem brackets_mono (h : Alphabet S) (le : i ≤ k) :
    brackets S i ⊆ brackets S k := by
  intro a ha
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp ha
  exact mem_brackets.mpr ⟨x, hx, y, hy, z, h.pad hz le, rfl⟩

open Classical in
theorem brackets_alpha (h : Alphabet S) (k : ℕ) : Alphabet (brackets S k) := by
  constructor
  · exact mem_brackets.mpr ⟨1, h.unit, 1, h.unit, 1, one_mem_pow h.unit, by simp [twist]⟩
  intro a ha
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp ha
  exact mem_brackets.mpr ⟨y, hy, x, hx, z, hz, by unfold twist; group⟩

open Classical in
theorem brackets_le (S : Finset G) (k : ℕ) : gen (brackets S k) ≤ ⁅gen S, gen S⁆ := by
  apply gen_le.mpr
  intro a ha
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp ha
  have t := word hz
  have mem (s : G) (hs : s ∈ S) : z⁻¹ * s⁻¹ * z ∈ gen S :=
    (gen S).mul_mem ((gen S).mul_mem ((gen S).inv_mem t) ((gen S).inv_mem (letter hs))) t
  have twist_eq : twist x y z = ⁅z⁻¹ * x⁻¹ * z, z⁻¹ * y⁻¹ * z⁆ := by
    unfold twist
    rw [commutatorElement_def]
    group
  rw [twist_eq]
  exact Subgroup.commutator_mem_commutator (mem _ hx) (mem _ hy)

open Classical in
omit [DecidableEq G] in
theorem conj_gen {s : G} (step : ∀ a ∈ T, s * a * s⁻¹ ∈ H) {a : G} (ha : a ∈ gen T) :
    s * a * s⁻¹ ∈ H := by
  have sub : gen T ≤ H.comap (MulAut.conj s).toMonoidHom := gen_le.mpr step
  exact sub ha

open Classical in
omit [DecidableEq G] in
theorem lift_comm (h : Alphabet S) (stable : ∀ s ∈ S, ∀ a ∈ H, s * a * s⁻¹ ∈ H)
    {y : G} (base : ∀ x ∈ S, ⁅x, y⁆ ∈ H) {x : G} (hx : x ∈ gen S) : ⁅x, y⁆ ∈ H := by
  apply h.induction_left (p := fun g => ⁅g, y⁆ ∈ H) (by simp) _ hx
  intro s hs a ha
  have e : ⁅s * a, y⁆ = s*⁅a, y⁆*s⁻¹*⁅s, y⁆ := by simp only [commutatorElement_def]; group
  rw [e]
  exact H.mul_mem (stable s hs _ ha) (base _ hs)

open Classical in
theorem brackets_stable (h : Alphabet S) (plateau : gen (brackets S (i + 1)) ≤ gen (brackets S i)) :
    ⁅gen S, gen S⁆ ≤ gen (brackets S i) := by
  let H := gen (brackets S i)
  have st (s : G) (hs : s ∈ S) (a : G) (ha : a ∈ H) : s * a * s⁻¹ ∈ H := by
    refine conj_gen ?_ ha
    intro b hb
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_brackets.mp hb
    apply plateau
    apply letter
    apply mem_brackets.mpr
    refine ⟨x, hx, y, hy, z * s⁻¹, by rw [pow_succ]; exact mul_mem_mul hz (h.inv _ hs),?_⟩
    unfold twist
    group
  have b (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) : ⁅x, y⁆ ∈ H := by
    apply letter
    exact mem_brackets.mpr ⟨x⁻¹, h.inv _ hx, y⁻¹, h.inv _ hy, 1, one_mem_pow h.unit, by
      unfold twist; rw [commutatorElement_def]; group⟩
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  refine lift_comm h st ?_ hx
  intro z hz
  rw [← commutatorElement_inv]
  exact H.inv_mem (lift_comm h st (fun t ht => b t ht z hz) hy)

open Classical in
theorem brackets_complete (h : Alphabet S) (vol : (S ^ ((2 * k + 4) * k)).card < 2 ^ k) :
    gen (brackets S k) = ⁅gen S, gen S⁆ := by
  apply le_antisymm (brackets_le S k)
  by_contra bad
  let R := 2 * k + 4
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ C ⊆ S ^ (R * i), (∀ c ∈ C, c ∈ gen (brackets S i)) ∧ C.card = 2 ^ i := by
    induction i with
    | zero => exact ⟨{1}, by simp, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨C, cs, g, size⟩ := ih (by omega)
      have ex : ∃ x ∈ brackets S (i + 1), x ∉ gen (brackets S i) := by
        by_contra! no
        exact bad ((brackets_stable h (gen_le.mpr no)).trans
          (gen_mono (brackets_mono h (by omega))))
      obtain ⟨x, hx, out⟩ := ex
      refine ⟨C ∪ C.image (fun y => x * y),?_,?_,?_⟩
      · rw [Nat.mul_succ, add_comm]
        apply union_subset (cs.trans (pow_subset_pow_right h.unit (by omega)))
        intro t ht
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
        exact mem_power (h.pad (brackets_subset h _ hx) (by unfold R; omega)) (cs hy)
      · have grow := gen_mono (brackets_mono h (Nat.le_succ i))
        intro t ht
        rcases mem_union.mp ht with e|e
        · exact grow (g _ e)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp e
        exact (gen _).mul_mem (letter hx) (grow (g _ hy))
      rw [extend_code out g, size, pow_succ']
  obtain ⟨C, cs, _, size⟩ := aux k le_rfl
  exact vol.not_ge (size.symm.le.trans (card_le_card cs))

end BGT.Gap
