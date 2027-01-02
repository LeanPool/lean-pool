/-
Copyright (c) 2027 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HyperbolicTrigonometry.Congruence
public import LeanPool.HyperbolicTrigonometry.Pants
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.HyperbolicTrigonometry UpperHalfPlane Real
open scoped Congruent

public theorem problem_cosh_dist_eq :
    ∀ z w u : ℍ, cosh (dist w u) = cosh (dist z w) * cosh (dist z u) -
      sinh (dist z w) * sinh (dist z u) * cos (interiorAngle z w u) :=
  cosh_dist_eq

public theorem problem_sinh_mul_sin_eq :
    ∀ {z w : ℍ}, z ≠ w → ∀ u : ℍ, sinh (dist z u) * sin (interiorAngle z w u) =
      sinh (dist w u) * sin (interiorAngle w u z) :=
  sinh_mul_sin_eq

public theorem problem_cos_add_cos_mul_cos :
    ∀ {z w u : ℍ}, z ≠ w → w ≠ u → u ≠ z →
      cos (interiorAngle u z w) + cos (interiorAngle z w u) * cos (interiorAngle w u z) =
        sin (interiorAngle z w u) * sin (interiorAngle w u z) * cosh (dist z w) :=
  cos_add_cos_mul_cos

public theorem problem_congruent_of_interiorAngle_eq :
    ∀ {z w u z' w' u' : ℍ}, z ≠ w → w ≠ u → u ≠ z → z' ≠ w' → w' ≠ u' → u' ≠ z' →
      0 < interiorAngle z w u → 0 < interiorAngle w u z → 0 < interiorAngle u z w →
      interiorAngle z w u = interiorAngle z' w' u' → interiorAngle w u z = interiorAngle w' u' z' →
      interiorAngle u z w = interiorAngle u' z' w' → ![z, w, u] ≅ ![z', w', u'] :=
  congruent_of_interiorAngle_eq

public theorem problem_exists_dist_eq_iff :
    ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      ((∃ z w u : ℍ, dist w u = a ∧ dist u z = b ∧ dist z w = c) ↔
        a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b) :=
  exists_dist_eq_iff

public theorem problem_cosh_side :
    ∀ (H : Hexagon) (i : ZMod 6),
      cosh (H.side (i + 2)) * (sinh (H.side (i + 1)) * sinh (H.side (i + 3))) =
        cosh (H.side (i + 1)) * cosh (H.side (i + 3)) + cosh (H.side (i + 5)) :=
  Hexagon.cosh_side

public theorem problem_exists_hexagon :
    ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      ∃ H : Hexagon, H.side 1 = a ∧ H.side 3 = b ∧ H.side 5 = c :=
  exists_hexagon

public theorem problem_existsUnique_isometry :
    ∀ {H K : Hexagon}, H.side 1 = K.side 1 → H.side 3 = K.side 3 → H.side 5 = K.side 5 →
      ∃! φ : ℍ ≃ᵢ ℍ, ∀ i, φ (H.P i) = K.P i :=
  Hexagon.existsUnique_isometry

public theorem problem_exists_pants :
    ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      ∃ H : Hexagon, Function.Injective H.pants ∧ (∀ g z, H.pants g z = z → g = 1) ∧
        (∀ K L : Set ℍ, Bornology.IsBounded K → Bornology.IsBounded L →
          {g | (H.pants g '' K ∩ L).Nonempty}.Finite) ∧
        IsLeast (Set.range fun z => dist z (H.pants (.of 0) z)) a ∧
        IsLeast (Set.range fun z => dist z (H.pants (.of 1) z)) b ∧
        IsLeast (Set.range fun z => dist z (H.pants (.of 1 * (.of 0)⁻¹) z)) c :=
  exists_pants

public theorem problem_pants_conj_iff :
    ∀ H H' : Hexagon, (∃ φ : ℍ ≃ᵢ ℍ, ∀ g, H'.pants g = φ * H.pants g * φ⁻¹) ↔
      H.side 1 = H'.side 1 ∧ H.side 3 = H'.side 3 ∧ H.side 5 = H'.side 5 :=
  Hexagon.pants_conj_iff
