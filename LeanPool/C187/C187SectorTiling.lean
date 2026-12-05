/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FormLocality
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Nodal orbit exhaustion for the real antisymmetric Schrödinger form. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

/-- Both populations are labeled, and each particle has two spatial coordinates. -/
abbrev Configuration (N M : ℕ) := EuclideanSpace ℝ (Fin (N + M) × Fin 2)

/-- Independent permutations of the two particle populations. -/
abbrev SpeciesPermutations (N M : ℕ) := Equiv.Perm (Fin N) × Equiv.Perm (Fin M)

variable {N M : ℕ}

/-- Independent permutations on the two population blocks. -/
def particleRelabel (p : SpeciesPermutations N M) : Equiv.Perm (Fin (N + M)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin N) (Fin M) p)

/-- Relabel whole particles while keeping their trap axes fixed. -/
noncomputable def relabel (p : SpeciesPermutations N M) :
    Configuration N M ≃ₗᵢ[ℝ] Configuration N M :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((particleRelabel p).prodCongr (Equiv.refl (Fin 2)))

@[simp] theorem relabel_apply (p : SpeciesPermutations N M) (x : Configuration N M)
    (i : Fin (N + M)) (a : Fin 2) :
    relabel p x (i, a) = x ((particleRelabel p).symm i, a) := rfl

theorem particleRelabel_one : particleRelabel (1 : SpeciesPermutations N M) = 1 := by
  ext i
  simp [particleRelabel, Equiv.Perm.one_apply]

theorem particleRelabel_mul (p q : SpeciesPermutations N M) :
    particleRelabel (p * q) = particleRelabel p * particleRelabel q := by
  unfold particleRelabel
  rw [map_mul]
  ext i
  simp [Equiv.Perm.mul_apply]

@[simp] theorem relabel_one (x : Configuration N M) : relabel 1 x = x := by
  ext ⟨i, a⟩
  simp [particleRelabel_one, Equiv.Perm.one_def]

theorem relabel_mul (p q : SpeciesPermutations N M) (x : Configuration N M) :
    relabel (p * q) x = relabel p (relabel q x) := by
  ext ⟨i, a⟩
  simp only [relabel_apply, particleRelabel_mul]
  change x ((particleRelabel p * particleRelabel q)⁻¹ i, a) =
    x ((particleRelabel q)⁻¹ ((particleRelabel p)⁻¹ i), a)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- The real character expressing antisymmetry in each population. -/
def permutationSign (p : SpeciesPermutations N M) : ℝ :=
  ((Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2 : ℤˣ) : ℤ)

theorem permutationSign_ne_zero (p : SpeciesPermutations N M) : permutationSign p ≠ 0 := by
  unfold permutationSign
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

/-- A pointwise separately antisymmetric representative. -/
def SeparatelyAntisymmetric (f : Configuration N M → ℝ) : Prop :=
  ∀ p : SpeciesPermutations N M, ∀ x, f (relabel p x) = permutationSign p * f x

/-- The permutation action on the open nonzero set of a signed wavefunction. -/
noncomputable def relabelNonzero {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (p : SpeciesPermutations N M)
    (x : {x : Configuration N M // f x ≠ 0}) : {x : Configuration N M // f x ≠ 0} :=
  ⟨relabel p x, by
    rw [hf p]
    exact mul_ne_zero (permutationSign_ne_zero p) x.property⟩

theorem continuous_relabelNonzero {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (p : SpeciesPermutations N M) :
    Continuous (relabelNonzero hf p) :=
  ((relabel p).continuous.comp continuous_subtype_val).subtype_mk _

theorem relabelNonzero_one {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (x : {x : Configuration N M // f x ≠ 0}) :
    relabelNonzero hf 1 x = x :=
  Subtype.ext (relabel_one x.val)

theorem relabelNonzero_mul {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (p q : SpeciesPermutations N M)
    (x : {x : Configuration N M // f x ≠ 0}) :
    relabelNonzero hf (p * q) x = relabelNonzero hf p (relabelNonzero hf q x) :=
  Subtype.ext (relabel_mul p q x.val)

theorem relabelNonzero_component {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (p : SpeciesPermutations N M)
    {x y : {x : Configuration N M // f x ≠ 0}} (hxy : (x : NodalDomains f) = y) :
    (relabelNonzero hf p x : NodalDomains f) = relabelNonzero hf p y := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (continuous_relabelNonzero hf p).mapsTo_connectedComponent y
    (ConnectedComponents.coe_eq_coe'.mp hxy)

/-- A nodal-domain orbit is represented by the components of the images of a single point. -/
noncomputable def permutationNodalOrbit {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (x : {x : Configuration N M // f x ≠ 0}) :
    Set (NodalDomains f) :=
  range fun p : SpeciesPermutations N M ↦ (relabelNonzero hf p x : NodalDomains f)

theorem permutationNodalOrbit_invariant {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (base : {x : Configuration N M // f x ≠ 0})
    (p : SpeciesPermutations N M) (x : {x : Configuration N M // f x ≠ 0}) :
    (relabelNonzero hf p x : NodalDomains f) ∈ permutationNodalOrbit hf base ↔
      (x : NodalDomains f) ∈ permutationNodalOrbit hf base := by
  have forward (q : SpeciesPermutations N M) (y : {x : Configuration N M // f x ≠ 0})
      (hy : (y : NodalDomains f) ∈ permutationNodalOrbit hf base) :
      (relabelNonzero hf q y : NodalDomains f) ∈ permutationNodalOrbit hf base := by
    obtain ⟨r, hr⟩ := hy
    refine ⟨q * r, ?_⟩
    change (relabelNonzero hf (q * r) base : NodalDomains f) = relabelNonzero hf q y
    rw [relabelNonzero_mul]
    exact relabelNonzero_component hf q hr
  refine ⟨fun hx ↦ ?_, forward p x⟩
  have hh := forward p⁻¹ (relabelNonzero hf p x) hx
  rwa [← relabelNonzero_mul, inv_mul_cancel, relabelNonzero_one] at hh

theorem separatelyAntisymmetric_permutationRestriction {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (base : {x : Configuration N M // f x ≠ 0}) :
    SeparatelyAntisymmetric ((nodalUnion f (permutationNodalOrbit hf base)).indicator f) := by
  intro p x
  by_cases hx : f x = 0
  · have hp : f (relabel p x) = 0 := by simp [hf p x, hx]
    classical
    simp [indicator_apply, hx, hp]
  · let xn : {x : Configuration N M // f x ≠ 0} := ⟨x, hx⟩
    have hiff : relabel p x ∈ nodalUnion f (permutationNodalOrbit hf base) ↔
        x ∈ nodalUnion f (permutationNodalOrbit hf base) :=
      (mem_nodalUnion (relabelNonzero hf p xn)).trans
        ((permutationNodalOrbit_invariant hf base p xn).trans (mem_nodalUnion xn).symm)
    by_cases hs : x ∈ nodalUnion f (permutationNodalOrbit hf base)
    · rw [indicator_of_mem hs, indicator_of_mem (hiff.mpr hs), hf p x]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun hp ↦ hs (hiff.mp hp)), mul_zero]

/-- Real square-integrable states on the labeled configuration space. -/
noncomputable abbrev ConfigurationL2 (N M : ℕ) := Lp ℝ 2 (volume : Measure (Configuration N M))

/-- The antisymmetric form domain with finite oscillator and absolute pair form terms. -/
def antisymmetricFormDomain (U V : Configuration N M → ℝ) : Set (ConfigurationL2 N M) :=
  {u | HasL2WeakPartials u ∧ WeightFinite U u ∧ WeightFinite V u ∧
    ∀ p : SpeciesPermutations N M, (fun x ↦ u (relabel p x)) =ᵐ[volume]
      (fun x ↦ permutationSign p * u x)}

theorem separatelyAntisymmetric_congr {u : ConfigurationL2 N M} {f : Configuration N M → ℝ}
    (hf : SeparatelyAntisymmetric f) (hu : ⇑u =ᵐ[volume] f) (p : SpeciesPermutations N M) :
    (fun x ↦ u (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * u x) := by
  filter_upwards [(relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu, hu]
    with x hp hx
  change u (relabel p x) = f (relabel p x) at hp
  rw [hp, hx, hf p x]

/-- Passage from an a.e. sector representative to actual antisymmetry for continuous states. -/
theorem separatelyAntisymmetric_of_mem_formDomain {U V f : Configuration N M → ℝ}
    (hf : Continuous f) (hL2 : MemLp f 2 volume)
    (hdomain : hL2.toLp f ∈ antisymmetricFormDomain U V) : SeparatelyAntisymmetric f := by
  intro p
  have hp := hdomain.2.2.2 p
  have hpre := (relabel p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hL2.coeFn_toLp
  have h : (fun x ↦ f (relabel p x)) =ᵐ[volume] (fun x ↦ permutationSign p * f x) := by
    filter_upwards [hp, hpre, hL2.coeFn_toLp] with x heq hpre hx
    change hL2.toLp f (relabel p x) = f (relabel p x) at hpre
    rw [← hpre, heq, hx]
  exact congrFun (volume.eq_of_ae_eq h (hf.comp (relabel p).continuous)
    (continuous_const.mul hf))

/-- The restricted real state is admissible once its indicator weak-gradient formula is known. -/
theorem permutationRestriction_mem_formDomain {U V f : Configuration N M → ℝ}
    (hf : Continuous f) (hL2 : MemLp f 2 volume) (ha : SeparatelyAntisymmetric f)
    (base : {x : Configuration N M // f x ≠ 0}) (hU : WeightFinite U f) (hV : WeightFinite V f)
    {D : (Fin (N + M) × Fin 2) → Configuration N M → ℝ}
    (hDL2 : ∀ i, MemLp (D i) 2 volume)
    (hDcut : HasWeakPartials ((nodalUnion f (permutationNodalOrbit ha base)).indicator f)
      (fun i ↦ (nodalUnion f (permutationNodalOrbit ha base)).indicator (D i))) :
    (memLp_nodalRestriction hf hL2 (permutationNodalOrbit ha base)).toLp _ ∈
      antisymmetricFormDomain U V := by
  let s := nodalUnion f (permutationNodalOrbit ha base)
  have hs : MeasurableSet s := (isOpen_nodalUnion hf _).measurableSet
  let hv := memLp_nodalRestriction hf hL2 (permutationNodalOrbit ha base)
  exact ⟨⟨_, hDcut.congr hv.coeFn_toLp, fun i ↦ (hDL2 i).indicator hs.nullMeasurableSet⟩,
    (hU.indicator hs).congr hv.coeFn_toLp, (hV.indicator hs).congr hv.coeFn_toLp,
    separatelyAntisymmetric_congr (separatelyAntisymmetric_permutationRestriction ha base)
      hv.coeFn_toLp⟩

/-- The orbit of every nonzero point exhausts the nodal domains, given the weak ground-state
equation, simplicity, and the Sobolev gradient formula for cutting whole nodal components. -/
theorem permutationNodalOrbit_eq_univ {U V f : Configuration N M → ℝ} {g E : ℝ}
    (hf : Continuous f) (hL2 : MemLp f 2 volume) (ha : SeparatelyAntisymmetric f)
    (base : {x : Configuration N M // f x ≠ 0}) (hU : WeightFinite U f) (hV : WeightFinite V f)
    {D : (Fin (N + M) × Fin 2) → Configuration N M → ℝ}
    (hD : HasWeakPartials f D) (hDL2 : ∀ i, MemLp (D i) 2 volume)
    (hDcut : HasWeakPartials ((nodalUnion f (permutationNodalOrbit ha base)).indicator f)
      (fun i ↦ (nodalUnion f (permutationNodalOrbit ha base)).indicator (D i)))
    (hweak : ∀ v ∈ antisymmetricFormDomain U V,
      weightedSchrodingerForm U V g (hL2.toLp f) v = E * ⟪hL2.toLp f, v⟫_ℝ)
    (hsimple : ∀ v ∈ antisymmetricFormDomain U V,
      weightedSchrodingerForm U V g v v = E * ‖v‖ ^ 2 →
      ∃ c : ℝ, v = c • hL2.toLp f) :
    permutationNodalOrbit ha base = univ := by
  apply nodal_domains_exhausted_of_ground_restriction hf hL2 _ (range_nonempty _)
    (antisymmetricFormDomain U V) (weightedSchrodingerForm U V g) E
    (permutationRestriction_mem_formDomain hf hL2 ha base hU hV hDL2 hDcut) _ hweak hsimple
  exact weightedSchrodingerForm_indicator (isOpen_nodalUnion hf _).measurableSet hL2 hD hDL2 hDcut

end C187.PassB

end
