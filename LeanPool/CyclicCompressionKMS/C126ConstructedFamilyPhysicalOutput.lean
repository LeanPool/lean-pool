/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126MinimalCentralScalarSpan
public import LeanPool.CyclicCompressionKMS.C126PhysicalCentralCoefficientStates

/-!
Current supervised status: focused kernel acceptance, before this comment-only
revision's complete cold validation. ANY SAME complete minimal actual central family yields
derived center span, actual physical output density mixture, real simplex weights and
equal-weight stationary-output equality; no desired span/output/classification premise.

Original draft wording and failures remain frozen in the case acceptance
evidence. Any remaining historical draft-status comment describes that earlier
development; current exact scope and prerequisites are those stated here.
-/

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix

namespace C126ConstructedFamilyPhysicalOutput

open C126FaithfulSector C126FixedAlgebraKrausCommutant
open C126MinimalActualCentralProjectionFamily C126MinimalCentralScalarSpan
open C126ActualStationaryComplementCenter C126PhysicalCentralCoefficientStates

variable {n e : Type*}
variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

omit [Fintype n] [DecidableEq n] in
/-- Exact transport: the finite subtype contains each actual matrix once. -/
theorem sum_familySubtype {M : Type*} [AddCommMonoid M]
    (s : Finset (Op n)) (f : Op n → M) :
    (∑ p : s, f p.val) = ∑ p ∈ s, f p := by
  classical
  exact Finset.sum_coe_sort s f

/-- Distinct minimal CENTRAL projections are orthogonal. In particular the
any-family interface below does not need to assume orthogonality separately. -/
theorem minimalCentral_mul_eq_zero_of_ne
    {A : StarSubalgebra ℂ (Op n)} {p q : Op n}
    (hp : IsMinimalCentralProjection A p)
    (hq : IsMinimalCentralProjection A q) (hpq : p ≠ q) :
    p * q = 0 := by
  have hprod : IsCentralProjection A (p * q) :=
    centralProjection_mul hp.toIsCentralProjection hq.toIsCentralProjection
  have hbelow : (p * q) * p = p * q := by
    calc
      (p * q) * p = p * (q * p) := Matrix.mul_assoc _ _ _
      _ = p * (p * q) := by rw [← hp.central q hq.mem]
      _ = (p * p) * q := (Matrix.mul_assoc _ _ _).symm
      _ = p * q := by rw [hp.projection.isIdempotentElem.eq]
  rcases hp.minimal (p * q) hprod hbelow with hz | heq
  · exact hz
  · rcases hq.minimal p hp.toIsCentralProjection heq with hp0 | heqp
    · exact (hp.nonzero hp0).elim
    · exact (hpq heqp).elim

/-- The explicit actual-center predicate commutes in the opposite order from
the center-star-algebra API. Both directions reverse that equality explicitly. -/
theorem actualFixedCenter_iff_mem_centerStarSubalgebra
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (Z : Op n) :
    ActualFixedCenter W Z ↔
      Z ∈ centerStarSubalgebra (fixedStarSubalgebra σ hσ W hW hstationary) := by
  constructor
  · rintro ⟨hZ, hcomm⟩
    apply (mem_centerStarSubalgebra_iff _ Z).mpr
    refine ⟨(mem_fixedStarSubalgebra σ hσ W hW hstationary Z).mpr hZ, ?_⟩
    intro X hX
    exact (hcomm X ((mem_fixedStarSubalgebra σ hσ W hW hstationary X).mp hX)).symm
  · intro hZ
    obtain ⟨hmem, hcomm⟩ := (mem_centerStarSubalgebra_iff _ Z).mp hZ
    refine ⟨(mem_fixedStarSubalgebra σ hσ W hW hstationary Z).mp hmem, ?_⟩
    intro X hX
    exact (hcomm X ((mem_fixedStarSubalgebra σ hσ W hW hstationary X).mpr hX)).symm

/-- Derived subtype span for ANY complete minimal central family of the actual
fixed algebra. The coefficient function is restricted, not selected anew. -/
theorem actual_center_span_familySubtype
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1) :
    ∀ Z : Op n, ActualFixedCenter W Z →
      ∃ c : s → ℂ, Z = ∑ i : s, c i • i.val := by
  classical
  intro Z hZ
  obtain ⟨c, hc⟩ := center_span_of_complete_minimal_family s hminimal hcomplete Z
    ((actualFixedCenter_iff_mem_centerStarSubalgebra σ hσ W hW hstationary Z).mp hZ)
  refine ⟨fun i => c i.val, ?_⟩
  exact hc.trans (sum_familySubtype s (fun p => c p • p)).symm

/-- All fields needed by the physical coefficient theorem are extracted from
minimal centrality and completeness of the SAME supplied family. -/
theorem actual_minimal_family_fields
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1) :
    (∀ i : s, OrthogonalProjection i.val) ∧
      (∀ i : s, i.val ≠ 0) ∧
      (∀ i : s, dual W i.val = i.val) ∧
      (∀ i j : s, i ≠ j → i.val * j.val = 0) ∧
      (∑ i : s, i.val) = 1 := by
  classical
  refine ⟨fun i => (hminimal i.val i.property).toIsCentralProjection.orthogonalProjection,
    fun i => (hminimal i.val i.property).nonzero, ?_, ?_, ?_⟩
  · intro i
    exact (mem_fixedStarSubalgebra σ hσ W hW hstationary i.val).mp
      (hminimal i.val i.property).mem
  · intro i j hij
    apply minimalCentral_mul_eq_zero_of_ne
      (hminimal i.val i.property) (hminimal j.val j.property)
    intro hval
    exact hij (Subtype.ext hval)
  · exact (sum_familySubtype s (fun p => p)).trans hcomplete

/-- Main SAME-family join. Normalized corners are actual stationary density
matrices and the coefficients are their ACTUAL complementary outputs.
No hspan, desired expansion, coefficient positivity, or classification premise.
The arbitrary stationary input rho in the linear identity need not be positive. -/
theorem actual_stationary_physical_expansion_any_complete_minimal_family
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1) :
    (∀ i : s,
      0 < sectorWeight σ i.val ∧
        Density (sectorState σ i.val) ∧
        (∀ Z : Op n,
          Matrix.trace (sectorState σ i.val * dual W Z) =
            Matrix.trace (sectorState σ i.val * Z)) ∧
        Density (actualComplement W (sectorState σ i.val))) ∧
      ∀ ρ : Op n,
        (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
        actualComplement W ρ =
          ∑ i : s, Matrix.trace (i.val * ρ) •
            actualComplement W (sectorState σ i.val) := by
  classical
  obtain ⟨hp, hn, hf, ho, _⟩ :=
    actual_minimal_family_fields σ hσ W hW hstationary s hminimal hcomplete
  obtain ⟨_, hexpansion⟩ := actual_stationary_physical_expansion_GIVEN_center_span
    σ hσ W hW hstationary (fun i : s => i.val) hp hn hf ho
    (actual_center_span_familySubtype σ hσ W hW hstationary s hminimal hcomplete)
  refine ⟨?_, hexpansion⟩
  intro i
  exact actual_minimal_projection_physicalSector σ hσ W hW hstationary
    i.val (hminimal i.val i.property)

/-- On a density input the actual central trace weights are real, nonnegative,
and sum to one. Completeness, including its subtype sum, is proved above. -/
theorem density_weights_simplex_any_complete_minimal_family
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1)
    (ρ : Op n) (hρ : Density ρ) :
    ∃ w : s → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ i, Matrix.trace (i.val * ρ) = (w i : ℂ) := by
  classical
  obtain ⟨hp, _, _, _, hsumP⟩ :=
    actual_minimal_family_fields σ hσ W hW hstationary s hminimal hcomplete
  have hreal : ∀ i : s,
      0 ≤ (Matrix.trace (i.val * ρ)).re ∧ (Matrix.trace (i.val * ρ)).im = 0 := by
    intro i
    exact RCLike.nonneg_iff.mp (sectorWeight_nonneg ρ hρ.1 i.val (hp i))
  have hsum : (∑ i : s, Matrix.trace (i.val * ρ)) = 1 := by
    calc
      (∑ i : s, Matrix.trace (i.val * ρ)) =
          Matrix.trace ((∑ i : s, i.val) * ρ) := by
        rw [Finset.sum_mul, Matrix.trace_sum]
      _ = 1 := by rw [hsumP, Matrix.one_mul, hρ.2]
  refine ⟨fun i => (Matrix.trace (i.val * ρ)).re, fun i => (hreal i).1, ?_, ?_⟩
  · calc
      (∑ i : s, (Matrix.trace (i.val * ρ)).re) =
          Complex.reCLM (∑ i : s, Matrix.trace (i.val * ρ)) :=
        (map_sum Complex.reCLM _ _).symm
      _ = 1 := by rw [hsum]; rfl
  · intro i
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using (hreal i).2

/-- The actual output is a convex mixture of actual output density matrices.
The real coefficients below are the actual central weights, not free inputs. -/
theorem actual_stationary_density_physical_mixture_any_complete_minimal_family
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1)
    (ρ : Op n) (hρ : Density ρ)
    (hρstationary : ∀ Z : Op n,
      Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) :
    ∃ w : s → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, Matrix.trace (i.val * ρ) = (w i : ℂ)) ∧
      actualComplement W ρ =
        ∑ i : s, (w i : ℂ) • actualComplement W (sectorState σ i.val) := by
  classical
  obtain ⟨w, hw, hsum, hcast⟩ := density_weights_simplex_any_complete_minimal_family
    σ hσ W hW hstationary s hminimal hcomplete ρ hρ
  refine ⟨w, hw, hsum, hcast, ?_⟩
  calc
    actualComplement W ρ = ∑ i : s, Matrix.trace (i.val * ρ) •
        actualComplement W (sectorState σ i.val) :=
      (actual_stationary_physical_expansion_any_complete_minimal_family
        σ hσ W hW hstationary s hminimal hcomplete).2 ρ hρstationary
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcast i]

/-- A later weight-conservation caller may supply its SAME family here.
No second family is chosen and no equality of independently chosen families
is required. Both inputs must actually be stationary. -/
theorem actual_complement_eq_of_same_minimal_family_weights
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (s : Finset (Op n))
    (hminimal : ∀ p ∈ s, IsMinimalCentralProjection
      (fixedStarSubalgebra σ hσ W hW hstationary) p)
    (hcomplete : ∑ p ∈ s, p = 1)
    (ρ ψ : Op n)
    (hρ : ∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z))
    (hψ : ∀ Z : Op n, Matrix.trace (ψ * dual W Z) = Matrix.trace (ψ * Z))
    (hweights : ∀ p ∈ s, Matrix.trace (p * ρ) = Matrix.trace (p * ψ)) :
    actualComplement W ρ = actualComplement W ψ := by
  classical
  have hexp := (actual_stationary_physical_expansion_any_complete_minimal_family
    σ hσ W hW hstationary s hminimal hcomplete).2
  rw [hexp ρ hρ, hexp ψ hψ]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hweights i.val i.property]

/-- Unconditional construction relative to the physical W/sigma hypotheses.
The finite family is obtained from the accepted actual-algebra construction;
no desired family, span, output expansion, or coefficient density is an input. -/
theorem exists_constructed_minimal_family_actual_physical_output
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    ∃ s : Finset (Op n),
      (∀ p ∈ s, IsMinimalCentralProjection
        (fixedStarSubalgebra σ hσ W hW hstationary) p) ∧
      (∑ p ∈ s, p) = 1 ∧
      (∀ i : s, Density (actualComplement W (sectorState σ i.val))) ∧
      (∀ ρ : Op n,
        (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
        actualComplement W ρ = ∑ i : s, Matrix.trace (i.val * ρ) •
          actualComplement W (sectorState σ i.val)) ∧
      (∀ ρ : Op n, Density ρ →
        (∀ Z : Op n, Matrix.trace (ρ * dual W Z) = Matrix.trace (ρ * Z)) →
        ∃ w : s → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
          (∀ i, Matrix.trace (i.val * ρ) = (w i : ℂ)) ∧
          actualComplement W ρ = ∑ i : s, (w i : ℂ) •
            actualComplement W (sectorState σ i.val)) := by
  classical
  obtain ⟨s, hm, _, hc⟩ := exists_complete_minimal_central_family
    (fixedStarSubalgebra σ hσ W hW hstationary)
  have hphysical := actual_stationary_physical_expansion_any_complete_minimal_family
    σ hσ W hW hstationary s hm hc
  refine ⟨s, hm, hc, fun i => (hphysical.1 i).2.2.2, hphysical.2, ?_⟩
  intro ρ hρ hρstationary
  exact actual_stationary_density_physical_mixture_any_complete_minimal_family
    σ hσ W hW hstationary s hm hc ρ hρ hρstationary

end C126ConstructedFamilyPhysicalOutput

-- Requests only. These have NOT been executed and are not audit evidence.
