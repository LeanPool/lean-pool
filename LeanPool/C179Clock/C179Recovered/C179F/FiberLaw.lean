/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.HeightSpecialization
public import LeanPool.C179Clock.C179Fold.GenericPorts

/-! # Fiber Law

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 MeasureTheory Polynomial UpperHalfPlane
open scoped UpperHalfPlane
/-- A faithful physical specialization exists at almost every real height for
each countable coefficient field, even when that field is complex. -/
theorem ae_height (F : Subfield ℂ) [Countable F] : ∀ᵐ t : ℝ, Transcendental F (t:ℂ) := by
  classical
  let : Countable F[X] := Function.Injective.countable (f:=fun p : F[X] => (⟨p.natDegree+1,fun i :
    Fin (p.natDegree+1) => p.coeff i⟩ : Σ n, Fin n → F)) (by
    intro p q eq
    have deg := congrArg Sigma.fst eq
    simp only at deg
    ext j
    by_cases hj : j<p.natDegree+1
    · have h := congrArg (fun d : Σ n, Fin n → F => if h : j<d.1 then d.2 ⟨j,h⟩ else 0) eq
      simpa [hj,←deg] using h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)])
  have h : ∀ᵐ t : ℝ, ∀ p : F[X], p ≠ 0 → aeval (t:ℂ) p ≠ 0 := by
    apply ae_all_iff.mpr
    intro p
    by_cases e : p=0
    · exact Filter.Eventually.of_forall (by simp [e])
    let g := p.map F.subtype
    have gn : g ≠ 0 := (Polynomial.map_ne_zero_iff F.subtype_injective).mpr e
    have fin := (Polynomial.finite_setOfPred_isRoot gn).preimage Complex.ofReal_injective.injOn
    filter_upwards [fin.countable.ae_notMem (volume : Measure ℝ)] with t ht
    intro _ hh
    apply ht
    exact (Polynomial.eval_map _ _).trans hh
  filter_upwards [h] with t ht
  exact fun ⟨p,hp,he⟩ => ht p hp he

theorem ae_transverse (w : Cell → ℍ) : ∀ᵐ x : ℝ, transverse w x := by
  have a : ∀ᵐ x : ℝ, ∀ k, x ≠ (w k).re := ae_all_iff.mpr fun k => Measure.ae_ne _ _
  have b : ∀ᵐ x : ℝ, ∀ k j, x ≠ ((w k).re+(w j).re)/2 :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => Measure.ae_ne _ _
  filter_upwards [a,b] with x ha hb
  exact ⟨ha,fun i j _ e => hb i j (by linarith)⟩

/-- For every fixed catalogue of distinct physical centers, almost every
horizontal coordinate and then almost every positive height supply both the
actual host sign chart and all dyadic proper-denominator charts. -/
theorem ae_physical_fiber (w : Cell → ℍ) (hw : Function.Injective w) :
    ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, ∀ ht : 0<t,
      let u : ℍ := ⟨⟨x,t⟩,ht⟩
      Nonempty (SignChart (fun k => dist u (w k)) 1) ∧
      ∀ r, RootInput (fun k => dist u (w k)) (2^r) := by
  filter_upwards [ae_transverse w] with x hx
  filter_upwards [ae_height (constants w x)] with t h
  intro ht
  exact specialized ⟨⟨x,t⟩,ht⟩ w hw hx h
end C179F
