/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapLift

/-! Passing a relative cardinality estimate to a section by any subgroup.
The same section at twice the initial radius serves as denominator. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T W Y : Finset G}
variable {H : Subgroup G} {g : G} {u L M R : ℕ}

open Classical in
theorem section_mono {i j : ℕ} (s : Alphabet S) (le : i ≤ j) :
    sectionBall S H i ⊆ sectionBall S H j :=
  fun _ e => section_spec.mpr ⟨s.pad (section_spec.mp e).1 le, (section_spec.mp e).2⟩

open Classical in
theorem section_product (s : Alphabet S) (H : Subgroup G) (a b : ℕ) :
    (S ^ a).card * (sectionBall S H b).card ≤
      (S ^ (a + b)).card * (sectionBall S H (a + a)).card := by
  let A := (S ^ a) ×ˢ (sectionBall S H b)
  let F : G × G → G := fun v => v.1 * v.2
  let U := A.image F
  have sub : U ⊆ S ^ (a + b) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact mem_power (mem_product.mp hv).1 (section_spec.mp (mem_product.mp hv).2).1
  have reps : ∀ x : G, ∃ t : G × G, x ∈ U → t ∈ A ∧ F t = x := by
    intro x
    by_cases h : x ∈ U
    · obtain ⟨t, ht, eq⟩ := mem_image.mp h
      exact ⟨t, fun _ => ⟨ht, eq⟩⟩
    exact ⟨(1, 1), fun p => (h p).elim⟩
  choose r hr using reps
  let f : G × G → G × G := fun v => (F v, (r (F v)).1⁻¹ * v.1)
  have im : A.image f ⊆ (S ^ (a + b)) ×ˢ (sectionBall S H (a + a)) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    have e : F v ∈ U := mem_image_of_mem _ hv
    obtain ⟨hp, eq⟩ := hr _ e
    have q := mem_product.mp hp
    have t := mem_product.mp hv
    refine mem_product.mpr ⟨sub e, section_spec.mpr
      ⟨mem_power (inv_power s.inv q.1) t.1,?_⟩⟩
    change (r (F v)).1 * (r (F v)).2 = v.1 * v.2 at eq
    have id : (r (F v)).1⁻¹ * v.1 = (r (F v)).2 * v.2⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq, mul_inv_cancel_right]
    change (r (F v)).1⁻¹ * v.1 ∈ H
    rw [id]
    exact H.mul_mem (section_spec.mp q.2).2 (H.inv_mem (section_spec.mp t.2).2)
  have inj : Function.Injective f := by
    intro x y he
    obtain ⟨e, d⟩ := Prod.mk.inj he
    change (r (F x)).1⁻¹ * x.1 = (r (F y)).1⁻¹ * y.1 at d
    rw [e] at d
    have t : x.1 = y.1 := mul_left_cancel d
    change x.1 * x.2 = y.1 * y.2 at e
    rw [t] at e
    exact Prod.ext t (mul_left_cancel e)
  have t := card_le_card im
  rwa [card_image_of_injective _ inj, card_product, card_product] at t

open Classical in
theorem section_relative {a b k n : ℕ} (s : Alphabet S) (H : Subgroup G)
    (vol : (S ^ n).card ≤ k * (S ^ a).card) (room : a + b ≤ n) :
    (sectionBall S H b).card ≤ k * (sectionBall S H (a + a)).card := by
  have pos : 0 < (S ^ a).card := card_pos.mpr ⟨1, one_mem_pow s.unit⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  have e := (card_le_card (pow_subset_pow_right s.unit room)).trans vol
  exact (section_product s H _ _).trans ((Nat.mul_le_mul_right _ e).trans_eq (by ring))

open Classical in
theorem ratio_from {n c : ℕ} (f : ℕ → ℕ) (np : 0 < n)
    (last : f n ≤ c ^ n * f 0) : ∃ i < n, f (i + 1) ≤ c * f i := by
  by_contra! h
  have t (i : ℕ) (hi : i < n) : c ^ (i + 1) * f 0 < f (i + 1) := by
    induction i with
    | zero => rw [pow_one]; exact h 0 hi
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega)).le).trans_lt (h _ hi)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  exact last.not_gt (t i (by omega))


open Classical in
/-- The relative volume bound at the selected power of the generating set. -/
def Relative (S : Finset G) (u L : ℕ) : Prop :=
  (S ^ (L ^ growthVolumeExponent)).card ≤ L ^ u * S.card

open Classical in
theorem scale_two (h : Scale u L) : 2 ≤ L := le_trans (by decide) h.large

/-- Exponent of the section-ball radius available in the relative volume estimate. -/
def relativeSectionExponent : ℕ := 10000

/-- Rank degree allowed in the adapted-generator bound. -/
def adaptedRankExponent : ℕ := 490

open Classical in
theorem Relative.sections (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (H : Subgroup G) {b r : ℕ} (room : b ≤ L ^ relativeSectionExponent) (lo : 2 ≤ r) :
    (sectionBall S H b).card ≤ L ^ u * (sectionBall S H r).card := by
  have bound : 1 + b ≤ L ^ growthVolumeExponent := by
    have t : 1 ≤ L ^ relativeSectionExponent := Nat.one_le_pow _ _ h.lp
    exact (show 1 + b ≤ 2 * L ^ relativeSectionExponent by omega).trans
      ((Nat.mul_le_mul_right _ (scale_two h)).trans
        ((pow_succ' L relativeSectionExponent).symm.le.trans (Nat.pow_le_pow_right h.lp (by
            decide))))
  exact (section_relative (a := 1) s H (by rwa [pow_one] : (S ^ (L ^ growthVolumeExponent)).card ≤
      L ^ u * (S ^
      1).card)
    bound).trans (Nat.mul_le_mul_left _ (card_le_card (section_mono s lo)))

open Classical in
theorem Relative.adapted_scale (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (H : Subgroup G) :
    ∃ R : ℕ, L ^ 4 ≤ R ∧
      (sectionBall S H (4 * R)).card ≤ 2 ^ u * (sectionBall S H R).card := by
  let f := fun i : ℕ => (sectionBall S H (4 ^ i * L ^ 4)).card
  have r : 4 ^ (u ^ descentExponent) * L ^ 4 ≤ L ^ relativeSectionExponent := by
    rw [show 4 ^ (u ^ descentExponent) = L ^ 2 by rw [h.exp, ← pow_mul, show 4 = 2 ^ 2 by decide,
      ← pow_mul, mul_comm], ← pow_add]
    exact Nat.pow_le_pow_right h.lp (by decide)
  have last : f (u ^ descentExponent) ≤ (2 ^ u) ^ (u ^ descentExponent) * f 0 := by
    have e : (2 ^ u) ^ (u ^ descentExponent) = L ^ u :=
      by rw [h.exp, ← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    exact v.sections h s H r (by
      rw [pow_zero, one_mul]
      exact (scale_two h).trans (Nat.le_self_pow (by decide) _))
  obtain ⟨i, _, b⟩ := ratio_from f (by have := h.up; positivity) last
  refine ⟨4 ^ i * L ^ 4, Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  unfold f at b
  rwa [pow_succ' 4 i, mul_assoc] at b

open Classical in
theorem Relative.adapted (vol : Relative S u L) (h : Scale u L) (s : Alphabet S)
    {r : ℕ} (rk : r ≤ u ^ adaptedRankExponent) (ys : Y ⊆ S ^ L) (gs : g ∈ S ^ L) (hg : g ∈
        Subgroup.normalizer
        (gen Y)) :
    ∃ B, Alphabet B ∧ gen B = gen Y ∧ Slow B g (16 ^ r) := by
  obtain ⟨R, radius, cap⟩ := vol.adapted_scale h s (gen Y)
  let W := sectionBall S (gen Y) R
  let M := 16 ^ r
  have m : M ≤ L := by
    have := h.big
    unfold M
    rw [show 16 = 2 ^ 4 by decide, ← pow_mul, h.exp]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ u)).trans
      ((Nat.mul_le_mul_left u rk).trans ((pow_succ' _ adaptedRankExponent).symm.le.trans
          (Nat.pow_le_pow_right
          h.up (by decide))))
  have two : 2 ^ u ≤ L := by
    rw [h.exp]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have lim : L * (2 ^ u * M) ≤ R := by
    refine (Nat.mul_le_mul_left L (Nat.mul_le_mul two m)).trans ?_
    rw [← sq, ← pow_succ']
    exact (Nat.pow_le_pow_right h.lp (by decide : 3 ≤ 4)).trans radius
  have z : (conjugates g W (2 ^ u * M) * W).card ≤ 2 ^ u * W.card :=
    (card_le_card (section_limit s gs hg lim)).trans cap
  obtain ⟨i, _, a⟩ := step_small (section_alpha s (gen Y) R) z
  refine ⟨_, alpha_conjugates g (section_alpha s (gen Y) R) (i * M),?_, a⟩
  apply le_antisymm (gen_le.mpr (fun _ hx => section_conjugates hg hx))
  have p := section_gen s ys ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans radius)
  exact p.ge.trans (gen_mono (sub_conjugates _ _ _))

open Classical in
theorem Relative.cyclic_lift (v : Relative S u L) (h : Scale u L) (s : Alphabet S)
    {r : ℕ} (rk : r ≤ u ^ adaptedRankExponent) (ys : Y ⊆ S ^ L) (gs : g ∈ S ^ L)
    (norm : g ∈ Subgroup.normalizer (gen Y)) (rank : PowerRank (gen Y) r) (w : Virtual (gen Y)) :
    Virtual (extendBy (gen Y) g) := by
  obtain ⟨B, b, e, slow⟩ := v.adapted h s rk ys gs norm
  rw [← e] at norm rank w ⊢
  exact slow_lift b norm w rank slow

end BGT.Gap
