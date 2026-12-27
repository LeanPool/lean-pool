/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Imports

namespace LeanPool.ScaleBridge

theorem homogeneous_zero_determined_by_ratio_submission {f : Rat → Rat → Rat} (hf : Homogeneous 0 f) {x y : Rat} (hy : y ≠ 0) :
    f x y = f (x / y) 1 := homogeneous_zero_determined_by_ratio hf hy

theorem dimensionless_cannot_recover_scale_submission {F D : Rat → Rat} (hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x) (hD : ∀ x : Rat, D (F x) = x) {x : Rat} :
    x = 0 := dimensionless_cannot_recover_scale hF hD

theorem density_invariant_iff_submission {μ lam m v : Rat} (hlam : lam ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    (μ * m) / (lam ^ 3 * v) = m / v ↔ μ = lam ^ 3 := density_invariant_iff hlam hv hm

theorem replication_doubling_submission {mAtom : Rat} (hm : mAtom ≠ 0) (c a rho v r : Rat) :
    girthOf c (2 * r) = 2 * girthOf c r ∧ areaOf a (2 * r) = 4 * areaOf a r ∧ massOf rho v (2 * r) = 8 * massOf rho v r ∧ atomCount (massOf rho v (2 * r)) mAtom = 8 * atomCount (massOf rho v r) mAtom := replication_doubling hm c a rho v r

theorem carbon_anchor_conditional_submission {rho v c r₁ r₂ : Rat} (hrho : rho ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) (h : massOf rho v r₁ = massOf rho v r₂) :
    girthOf c r₁ = girthOf c r₂ ∧ massOf 8 v 1 = massOf 1 v 2 ∧ girthOf c 1 ≠ girthOf c 2 := carbon_anchor_conditional hrho hv hc h

theorem mass_per_girth_cube_submission {rho v c r : Rat} (hc : c ≠ 0) (hr : r ≠ 0) :
    massOf rho v r / (girthOf c r) ^ 3 = rho * v / c ^ 3 := mass_per_girth_cube hc hr

theorem attenKw_self_similar_submission {c s w lam : Rat} (hs : s ≠ 0) (hlam : lam ≠ 0) :
    attenKw (kwOf c (s * w) (s * lam)) = attenKw (kwOf c w lam) := attenKw_self_similar hs hlam

theorem attenKw_grow_submission {s kw : Rat} (hs : 1 < s) (hkw : kw ≠ 0) :
    attenKw (s * kw) < attenKw kw := attenKw_grow hs hkw

theorem three_percent_iff_submission {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := three_percent_iff hz

theorem a3667_attenuated_below_57_submission {z t : Rat} (h1 : 2139 / 1000 ≤ z) (h2 : z ≤ 3605 / 1000) (ht : 0 ≤ t) :
    0 < rEff z t ∧ rEff z t < 57 / 100 := a3667_attenuated_below_57 h1 h2 ht

theorem rxcj_band_submission {z : Rat} (h1 : 896 / 1000 ≤ z) (h2 : z ≤ 1226 / 1000) :
    -7 / 100 < rSharp z ∧ rSharp z < 11 / 100 ∧ rSharp z * rSharp z < 121 / 10000 := rxcj_band h1 h2

theorem two_front_solve_unique_submission {W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂) :
    ∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂ ∧ ∀ a' b' : Rat, loadModel a' b' W₁ = y₁ → loadModel a' b' W₂ = y₂ → a' = a ∧ b' = b := two_front_solve_unique hW

theorem third_front_consistent_iff_submission {W₁ W₂ W₃ y₁ y₂ y₃ : Rat} (hW : W₁ ≠ W₂) :
    (∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂ ∧ loadModel a b W₃ = y₃) ↔ (W₃ - W₁) * (y₂ - y₁) = (W₂ - W₁) * (y₃ - y₁) := third_front_consistent_iff hW

theorem one_front_underdetermined_submission (W y a' : Rat) :
    ∃ b' : Rat, loadModel a' b' W = y := one_front_underdetermined W y a'

theorem bridge_characterization_submission (s : Rat) :
    latticeMass * s = electronAnchor ↔ s = 511 / 19000 := bridge_characterization s

theorem ipr_bounds_submission {xs : List Rat} (hn : xs.length ≠ 0) (h : sumSq xs = 1) :
    1 / (xs.length : Rat) ≤ sumFourth xs ∧ sumFourth xs ≤ 1 := ipr_bounds hn h

theorem scale_missing_obstruction_submission :
    (∀ F D : Rat → Rat, (∀ s x : Rat, s ≠ 0 → F (s * x) = F x) → (∀ x : Rat, D (F x) = x) → False) ∧ (∀ c : Rat, kwOf c 1 1 = kwOf c 2 2 ∧ (1 : Rat) ≠ 2) ∧ (bounceOfPair 2 1 = bounceOfPair 4 2 ∧ (2 : Rat) ≠ 4) ∧ (∀ v c : Rat, c ≠ 0 → massOf 8 v 1 = massOf 1 v 2 ∧ girthOf c 1 ≠ girthOf c 2) ∧ (∀ a : Rat, latticeMass * (a / latticeMass) = a) := scale_missing_obstruction

end LeanPool.ScaleBridge
