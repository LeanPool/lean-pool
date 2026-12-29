/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.HeckeTower.WildType
public import LeanPool.GeneralizedRiemannHypothesis.Lib.GaloisRep.Main.AttachedDefs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Galois representations attached to forms on definite unitary groups (known result; see
Lib.GaloisRep.Main.AvatarCompatibility).

This file: Enough places above a split quadratic place, using roots of unity. -/

@[expose] public section

namespace GRH

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset
variable {E} [Field E] [NumberField E] [IsCMField E] {d} [HasQuadSubfield d E] {w : FinPlace E}

lemma IsSplitPrimeToDisc.star_ne (h : IsSplitPrimeToDisc (w.below (QuadField d))) :
  w.IsSplit := by grind [below_star, star_ne_and_prime_norm]

lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) : ∀ᶠ w in cofinite,
  w ∉ S ∧ star w ∉ S ∧
  ↑ℓ ∉ w.asIdeal := by simpa [↓eventually_and, finite_natCast_mem] using! S.finite_toSet.star

/-- For E stably unramified containing K = ℚ(√−d), u a split place of K prime to d
(`IsSplitPrimeToDisc`) and any places a, b of E, some place of E above u differs from a and b. -/
lemma IsSplitPrimeToDisc.exists_place_above_ne [U : StablyUnram E] {u} (h :
  IsSplitPrimeToDisc u) (a b : FinPlace E) : ∃ v, .below (QuadField d) v = u ∧
  v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by_contra fun c ↦ by
  obtain ⟨⟨ζ, z⟩, p, o⟩ := U.exists_primitive_root, h.star_ne_and_prime_norm.2.imp_left Fact.mk
  have H m e (k : ℕ+) [NeZero m] (t : _ = e * m ∧ ¬m.totient ≤ 4 * k.val ∧ ∀ x : ZMod m, IsUnit x →
    x ^ k.val = 1 := by open Calc in decide +kernel) : u.q ∣ m := by_contra fun n ↦ t.2.1 ((fun
    (K : IntermediateField ..) (_ : IsCyclotomicExtension _ ℚ K) ↦ by
    simp only [← finrank m K, ← RingOfIntegers.rank,
      ← sum_ramification_inertia_eq_finrank (span {(u.q : ℤ)}),
      ramificationIdx_eq_of_not_dvd _ K _ n, inertiaDeg_eq_of_not_dvd _ K _ n, one_mul,
      sum_const, card_univ, fintypeCard_eq_ncard, smul_eq_mul]
    grw [orderOf_le_of_pow_eq_one k.property (t.2.2 _ (ZMod.isUnit_prime_of_not_dvd p.out n)),
      ncard_le_ncard (t := Finset.image (·.below K |>.asIdeal) {a, b, star a, star b}) fun P l ↦ by
      obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E)
        ⟨P, l.1, by cases l.2; aesop (add simp u.ne_bot)⟩
      exact mem_image_of_mem _ (by grind [=_ below_star, star_star, (o (v.below _)).2
        (by simpa using l.2.over.le)]), ncard_coe_finset, card_image_le, card_le_four]
    exact le_rfl) _
    ((z.pow (by lia) t.1).intermediateField_adjoin_isCyclotomicExtension _))
  exact p.out.not_dvd_one (dvd_gcd (H 80 63 4) (H 63 80 6))

end GRH
