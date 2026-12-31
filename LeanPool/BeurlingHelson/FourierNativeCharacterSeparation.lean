/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.MeasureTheory.Function.L2Space
public import LeanPool.BeurlingHelson.FourierHaarRegularRepresentation
public import LeanPool.BeurlingHelson.FourierCompactRankAverage
public import LeanPool.BeurlingHelson.FourierSpectralMoved

/-! # Continuous characters separate points -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierNativeCharacterSeparation
open MeasureTheory FourierHaarRegularRepresentation FourierCompactRankAverage FourierSpectralMoved
open scoped ENNReal

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Native compact Hausdorff abelian character separation, proved from
actual Haar translations and rank-one averaging plus the compact
self-adjoint spectral theorem. No separation or duality assumption. -/
theorem native_character_detect_nonzero (a : G) (ha : a ≠ 0) :
    ∃ χ : G→ₜ+ UnitAddCircle, χ a≠0 := by
  let M := Multiplicative G
  let : T2Space M := inferInstanceAs (T2Space G)
  let μ : Measure M := compactHaar
  let W := E (G:=M)
  let Ua : G→W→ₗᵢ[ℂ]W := fun x=>U (Multiplicative.ofAdd x : M)
  have hzero (w : W) : Ua 0 w=w := U_one w
  have hadd (x y : G) (w : W) : Ua (x+y) w=Ua x (Ua y w) := U_mul _ _ _
  have hcont (w : W) : Continuous (fun x=>Ua x w) := U_orbit_continuous w
  obtain ⟨z,hz⟩ := moved_test (Multiplicative.ofAdd a : M) (by exact ha)
  let v : M→W := fun x=>U x z
  have hv : Continuous v := U_orbit_continuous z
  have hmv : U (Multiplicative.ofAdd a : M) (v 1)≠v 1 := by
    change U (Multiplicative.ofAdd a : M) (U 1 z)≠U 1 z
    rwa [U_one]
  let T : W→L[ℂ]W := FourierCompactRankAverage.average μ v
  have hT : IsCompactOperator T := average_compact μ hv
  have hTs : T.IsSymmetric := average_symm μ hv
  have hcomm (x : G) (w : W) : T (Ua x w)=Ua x (T w) := by
    exact (average_commutes μ hv (Ua x) (Multiplicative.ofAdd x : M)
      (fun t=>U_mul _ t z) w).symm
  have hp0 := moved_average_pos μ hv (Ua a) (1:M) hmv
  have hp : 0<Complex.re (inner ℂ (Ua a z-z) (T (Ua a z-z))) := by
    change 0<Complex.re (inner ℂ (Ua a (U 1 z)-U 1 z) (T (Ua a (U 1 z)-U 1 z))) at hp0
    simpa only [U_one] using hp0
  have hn : inner ℂ (Ua a z-z) (T (Ua a z-z))≠0 := by
    intro he
    rw [he,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  exact spectral_character_separates Ua hzero hadd hcont T hT hTs hcomm a z hn

theorem native_character_separates_points (x y : G) (hxy : x ≠ y) :
    ∃ χ : G→ₜ+ UnitAddCircle,χ x≠χ y := by
  obtain ⟨χ,hχ⟩:=native_character_detect_nonzero (x-y) (sub_ne_zero.mpr hxy)
  refine ⟨χ,?_⟩
  intro h
  exact hχ (by rw [map_sub,h,sub_self])

end FourierNativeCharacterSeparation

end
end FourierBank
