/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ScaleBridge.Imports

namespace LeanPool.ScaleBridge

challenge_pair

theorem homogeneous_zero_determined_by_ratio_challenge {f : Rat → Rat → Rat} (hf : Homogeneous 0 f) {x y : Rat} (hy : y ≠ 0) :
    f x y = f (x / y) 1 := sorry

theorem dimensionless_cannot_recover_scale_challenge {F D : Rat → Rat} (hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x) (hD : ∀ x : Rat, D (F x) = x) {x : Rat} :
    x = 0 := sorry

theorem density_invariant_iff_challenge {μ lam m v : Rat} (hlam : lam ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    (μ * m) / (lam ^ 3 * v) = m / v ↔ μ = lam ^ 3 := sorry

theorem replication_doubling_challenge {mAtom : Rat} (hm : mAtom ≠ 0) (c a rho v r : Rat) :
    girthOf c (2 * r) = 2 * girthOf c r ∧ areaOf a (2 * r) = 4 * areaOf a r ∧ massOf rho v (2 * r) = 8 * massOf rho v r ∧ atomCount (massOf rho v (2 * r)) mAtom = 8 * atomCount (massOf rho v r) mAtom := sorry

theorem carbon_anchor_conditional_challenge {rho v c r₁ r₂ : Rat} (hrho : rho ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) (h : massOf rho v r₁ = massOf rho v r₂) :
    girthOf c r₁ = girthOf c r₂ ∧ massOf 8 v 1 = massOf 1 v 2 ∧ girthOf c 1 ≠ girthOf c 2 := sorry

theorem mass_per_girth_cube_challenge {rho v c r : Rat} (hc : c ≠ 0) (hr : r ≠ 0) :
    massOf rho v r / (girthOf c r) ^ 3 = rho * v / c ^ 3 := sorry

theorem attenKw_self_similar_challenge {c s w lam : Rat} (hs : s ≠ 0) (hlam : lam ≠ 0) :
    attenKw (kwOf c (s * w) (s * lam)) = attenKw (kwOf c w lam) := sorry

theorem attenKw_grow_challenge {s kw : Rat} (hs : 1 < s) (hkw : kw ≠ 0) :
    attenKw (s * kw) < attenKw kw := sorry

theorem three_percent_iff_challenge {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := sorry

theorem a3667_attenuated_below_57_challenge {z t : Rat} (h1 : 2139 / 1000 ≤ z) (h2 : z ≤ 3605 / 1000) (ht : 0 ≤ t) :
    0 < rEff z t ∧ rEff z t < 57 / 100 := sorry

theorem rxcj_band_challenge {z : Rat} (h1 : 896 / 1000 ≤ z) (h2 : z ≤ 1226 / 1000) :
    -7 / 100 < rSharp z ∧ rSharp z < 11 / 100 ∧ rSharp z * rSharp z < 121 / 10000 := sorry

theorem two_front_solve_unique_challenge {W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂) :
    ∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂ ∧ ∀ a' b' : Rat, loadModel a' b' W₁ = y₁ → loadModel a' b' W₂ = y₂ → a' = a ∧ b' = b := sorry

theorem third_front_consistent_iff_challenge {W₁ W₂ W₃ y₁ y₂ y₃ : Rat} (hW : W₁ ≠ W₂) :
    (∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂ ∧ loadModel a b W₃ = y₃) ↔ (W₃ - W₁) * (y₂ - y₁) = (W₂ - W₁) * (y₃ - y₁) := sorry

theorem one_front_underdetermined_challenge (W y a' : Rat) :
    ∃ b' : Rat, loadModel a' b' W = y := sorry

theorem bridge_characterization_challenge (s : Rat) :
    latticeMass * s = electronAnchor ↔ s = 511 / 19000 := sorry

theorem ipr_bounds_challenge {xs : List Rat} (hn : xs.length ≠ 0) (h : sumSq xs = 1) :
    1 / (xs.length : Rat) ≤ sumFourth xs ∧ sumFourth xs ≤ 1 := sorry

theorem scale_missing_obstruction_challenge :
    (∀ F D : Rat → Rat, (∀ s x : Rat, s ≠ 0 → F (s * x) = F x) → (∀ x : Rat, D (F x) = x) → False) ∧ (∀ c : Rat, kwOf c 1 1 = kwOf c 2 2 ∧ (1 : Rat) ≠ 2) ∧ (bounceOfPair 2 1 = bounceOfPair 4 2 ∧ (2 : Rat) ≠ 4) ∧ (∀ v c : Rat, c ≠ 0 → massOf 8 v 1 = massOf 1 v 2 ∧ girthOf c 1 ≠ girthOf c 2) ∧ (∀ a : Rat, latticeMass * (a / latticeMass) = a) := sorry

end LeanPool.ScaleBridge
