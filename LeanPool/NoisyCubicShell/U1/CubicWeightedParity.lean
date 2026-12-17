/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeParity

/-! # Cubic Weighted Parity -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- The inverse Frobenius on its actual image returns the unique square root. -/
theorem coe_squareIso (x : RF) : (squareIso x : RF) = x ^ 2 :=
  rfl

/-- For a specified nonzero rational coefficient, membership in the true square
subfield determines all three residue bits. This uniform assertion is the
nonbranching part of higher-order descent; coefficients need not be monomials. -/
theorem square_weight_parity_unique {c : RF} (hc : c ≠ 0) {p q : Site} (hp : c * lo p ∈ Sq)
    (hq : c * lo q ∈ Sq) : siteResidue 1 p = siteResidue 1 q :=
  by
  have row (a : CubicPrime) (x : Site) (h : c * lo x ∈ Sq) :
    2 ∣ valLog (shellValuation a) c + valLog (shellValuation a) (lo x) :=
    by
    have d := frobeniusSubfield_valLog_dvd (shellValuation a) 1 ⟨c * lo x, h⟩
    rw [← valLog_mul _ hc (show lo x ≠ 0 from siteM_nonzero _)]
    exact d
  have px := row .x p hp
  have qx := row .x q hq
  have py := row .y p hp
  have qy := row .y q hq
  have pz := row .z p hp
  have qz := row .z q hq
  simp only [lo, shell_label_log_valuation, siteResidue, resolution, pow_one,
    Nat.cast_ofNat] at px qx py qy pz qz ⊢
  apply Prod.ext <;> dsimp
  · omega
  · apply Prod.ext <;> dsimp <;> omega

variable {I : Type*}

/-- The sole candidate low pattern at a rank-one split, for an anchored
coefficient family after harmless division by the anchor coefficient. -/
def squareCompatible (c : I → RF) (p : I → Site) : Prop :=
  ∀ i, c i * lo (p i) ∈ Sq

theorem squareCompatible_unique {c : I → RF} (hc : ∀ i, c i ≠ 0) {p q : I → Site}
    (hp : squareCompatible c p) (hq : squareCompatible c q) :
    (fun i => siteResidue 1 (p i)) = (fun i => siteResidue 1 (q i)) :=
  funext fun i => square_weight_parity_unique (hc i) (hp i) (hq i)

/-- Exact rooted coefficients, not assumed to have bounded degree or a fixed
prime support. The higher-order argument may therefore induct uniformly in them. -/
def squareNext (c : I → RF) (p : I → Site) (h : squareCompatible c p) (i : I) : RF :=
  squareIso.symm ⟨c i * lo (p i), h i⟩

theorem squareNext_unique {c : I → RF} (hc : ∀ i, c i ≠ 0) {p q : I → Site}
    (hp : squareCompatible c p) (hq : squareCompatible c q) :
    squareNext c p hp = squareNext c q hq :=
  by
  funext i
  apply congrArg squareIso.symm
  apply Subtype.ext
  exact congrArg (fun z => c i * siteM z) (congrFun (squareCompatible_unique hc hp hq) i)

theorem squareNext_nonzero {c : I → RF} (hc : ∀ i, c i ≠ 0) {p : I → Site}
    (h : squareCompatible c p) (i : I) : squareNext c p h i ≠ 0 :=
  by
  intro hz
  have eq := congrArg squareIso hz
  simp only [squareNext, RingEquiv.apply_symm_apply, map_zero] at eq
  exact mul_ne_zero (hc i) (siteM_nonzero _) (congrArg Subtype.val eq)

/-- Equal-rank Frobenius descent transfers all subset sums on their original
indices, hence preserves minimality without introducing a new relation premise. -/
theorem squareCompatible_sum {c : I → RF} {p : I → Site} (h : squareCompatible c p)
    (s : Finset I) :
    (∑ i ∈ s, c i * siteM (p i)) = 0 ↔ (∑ i ∈ s, squareNext c p h i * hi (p i)) = 0 :=
  by
  let f := iterateFrobenius RF 2 1
  have term (i : I) : c i * siteM (p i) = f (squareNext c p h i * hi (p i)) :=
    by
    have es := congrArg Subtype.val (squareIso.apply_symm_apply (⟨c i * lo (p i), h i⟩ : Sq))
    change (squareIso (squareNext c p h i) : RF) = c i * lo (p i) at es
    rw [coe_squareIso] at es
    change c i * siteM (p i) = (squareNext c p h i * hi (p i)) ^ 2
    rw [mul_pow, es, shell_label_dyadic_factor 1 (p i)]
    simp only [hi, lo, pow_one]; ring
  simp_rw [term]
  rw [← map_sum, map_eq_zero]

theorem squareCompatible_minimal {c : I → RF} {p : I → Site} (h : squareCompatible c p)
    (s : Finset I) :
    MinimalBlock (fun i => c i * siteM (p i)) s ↔
      MinimalBlock (fun i => squareNext c p h i * hi (p i)) s :=
  by
  unfold MinimalBlock
  rw [squareCompatible_sum h]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact
    ⟨fun H t ht hn hz => H t ht hn ((squareCompatible_sum h t).mpr hz), fun H t ht hn hz =>
      H t ht hn ((squareCompatible_sum h t).mp hz)⟩

end
end U1.Chi.Descent
