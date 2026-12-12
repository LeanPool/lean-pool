/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Init.Grind

/-! # Conditional order-theoretic profile after graded localization (C173)

The parameter type is the entire fixed box (use a subtype), not the
bounded coefficient box. The graded encoder is used only for competitors.
The code has no analytic or probabilistic assumptions hidden in instances.
-/

@[expose] public section
namespace C173.Call10
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Exact order characterization of the infimum of all squared distances. -/
structure SquaredInfimum {P : Type} (D : P → R) (I : R) : Prop where
  /-- An infimum is no larger than the squared distance at any candidate. -/
  le_cost : ∀ p, I ≤ D p ^ 2
  /-- Every common lower bound is bounded by the infimum. -/
  greatest : ∀ b, (∀ p, b ≤ D p ^ 2) → b ≤ I

private theorem sq_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := le_trans hx hxy
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (c := x) hxy hx
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (c := y) hxy hy
  grind

/-- The unshifted candidate forces an additive almost-minimizer to be competitive.
The costs and additive tolerance here are already normalized by the scale. -/
theorem almost_minimizer_competitive {P : Type} {D : P → R} {I t B : R}
    (hI : SquaredInfimum D I) (p₀ p : P) (hB : 0 ≤ B)
    (hd : D p₀ ≤ B) (hd₀ : 0 ≤ D p₀)
    (ht : t ≤ 1) (hp : D p ^ 2 ≤ I + t) : D p ≤ B + 1 := by
  have hu : D p ^ 2 ≤ B ^ 2 + 1 := by
    have h := hI.le_cost p₀
    have h' := sq_mono hd₀ hd
    grind
  by_cases hc : D p ≤ B + 1
  · exact hc
  exfalso
  have hpos : 0 < (D p - (B+1)) * (D p + (B+1)) := by
    apply OrderedRing.mul_pos <;> grind
  grind

/-- Conditional enclosure of the full infimum. The uniform expansion is only
needed for competitors; all other alternatives are bounded below outright. -/
theorem full_squared_profile_enclosure {P Z : Type} {D : P → R} {I m C e M : R}
    (encode : P → Z) (size r : Z → R) (pstar : P)
    (hI : SquaredInfimum D I) (he : 0 ≤ e) (hem : e ≤ m) (hC : m ≤ C)
    (hD : ∀ p, 0 ≤ D p) (hmin : ∀ z, m ≤ r z)
    (hlocal : ∀ p, D p ≤ C → size (encode p) ≤ M)
    (hexpand : ∀ p, size (encode p) ≤ M → r (encode p) - e ≤ D p)
    (hrec : D pstar ≤ m + e) :
    (m-e)^2 ≤ I ∧ I ≤ (m+e)^2 := by
  constructor
  · apply hI.greatest
    intro p
    have hlo : m-e ≤ D p := by
      by_cases hc : D p ≤ C
      · have h := hexpand p (hlocal p hc)
        have h' := hmin (encode p)
        grind
      · grind
    exact sq_mono (by grind) hlo
  · exact le_trans (hI.le_cost pstar) (sq_mono (hD pstar) hrec)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The quarter factor when numerator comparisons have kept the root factor one half. -/
theorem quarter_factor (m r : R) (h : 2*m = r) : 4*m^2 = r^2 := by
  grind

end C173.Call10


@[expose] public section
namespace C173.Call10
open Std Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F]
    [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Epsilon-delta form of the right limit at zero, equivalent over the reals to
Tendsto f (𝓝[>] 0) (𝓝 L). No sequential restriction on the alternatives. -/
def RightLimitZero (f : F → F) (L : F) : Prop :=
  ∀ η : F, 0 < η → ∃ δ : F, 0 < δ ∧ ∀ g, 0 < g → g < δ → L-η < f g ∧ f g < L+η

/-- Uniform closeness on all competitive alternatives and a point in the same
box recovering the minimal residual give the genuine right-side infimum limit. -/
theorem fixed_box_right_limit {P Z : Type}
    (D : F → P → F) (I : F → F) (encode : F → P → Z) (size r : Z → F)
    {m C M : F}
    (hm : 0 < m) (hC : m ≤ C) (hmin : ∀ z, m ≤ r z)
    (hdata : ∀ e, 0 < e → e ≤ m → ∃ δ, 0 < δ ∧ ∀ g, 0 < g → g < δ →
      SquaredInfimum (D g) (I g) ∧ (∀ p, 0 ≤ D g p) ∧
      (∀ p, D g p ≤ C → size (encode g p) ≤ M) ∧
      (∀ p, size (encode g p) ≤ M → r (encode g p) - e ≤ D g p) ∧
      (∃ pstar, D g pstar ≤ m + e)) :
    RightLimitZero I (m^2) := by
  intro η hη
  let S : F := 2*m+1
  have hS : 0 < S := by
    dsimp [S]
    grind
  let t : F := η * S⁻¹
  have ht : 0 < t :=
    OrderedRing.mul_pos hη (Field.IsOrdered.inv_pos_iff.mpr hS)
  have hηeq : t*S = η := by
    dsimp [t]
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hS),
      Semiring.mul_one]
  have hposOne : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hex : ∃ e : F, 0 < e ∧ e ≤ m ∧ e ≤ 1 ∧ e < t := by
    have h2 : (0 : F) < 2 := by grind
    let u := t * (2:F)⁻¹
    have hu : 0 < u := OrderedRing.mul_pos ht (Field.IsOrdered.inv_pos_iff.mpr h2)
    have hut : u < t := by
      have heq : u*2 = t := by
        dsimp [u]
        rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt h2),
          Semiring.mul_one]
      grind
    by_cases hu₁ : u ≤ 1
    · by_cases hum : u ≤ m
      · exact ⟨u, hu, hum, hu₁, hut⟩
      · exact ⟨m, hm, by grind, by grind, by grind⟩
    · by_cases hm₁ : m ≤ 1
      · exact ⟨m, hm, by grind, hm₁, by grind⟩
      · exact ⟨1, hposOne, by grind, by grind, by grind⟩
  obtain ⟨e, he, hem, heone, het⟩ := hex
  have hsmall : e*S < η := by
    rw [← hηeq]
    exact OrderedRing.mul_lt_mul_of_pos_right het hS
  have hsq : e^2 ≤ e := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left (c := e) heone (by grind)
    grind
  have he2 : 0 ≤ e^2 := OrderedRing.sq_nonneg
  obtain ⟨δ, hδ, hδdata⟩ := hdata e he hem
  refine ⟨δ, hδ, fun g hg hgδ => ?_⟩
  obtain ⟨hI, hD, hloc, hExp, pstar, hRec⟩ := hδdata g hg hgδ
  obtain ⟨hl, hu⟩ := full_squared_profile_enclosure (encode g) size r pstar
    hI (by grind) hem hC hD hmin hloc hExp hRec
  dsimp [S] at hsmall
  grind

end C173.Call10
