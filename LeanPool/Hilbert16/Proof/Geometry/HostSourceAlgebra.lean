/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.FieldIntersectionJet

/-!
# Evaluation and corner jets of the specified source host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3, lines 179–237.
DAG node: `G05_HostSourceAlgebra`. All identities concern the explicit source formulas.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- The three polynomial inputs evaluate to the exact scalar source factors. -/
theorem eval_component {s : ℕ} (d : Data s) (F : PerturbationFamily.Component)
    (x : ℝ × ℝ) :
    MvPolynomial.eval (InvariantSaddles.coordinates x)
      (PerturbationFamily.componentPolynomial (perturbationData d) F) =
        SamplingData.componentValue s F x := by
  have eval_coordinateLift (P : Polynomial ℝ) (i : Fin 2) (z : Plane) :
      MvPolynomial.eval z (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval (z i) := by
    have hcomp : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [Polynomial.hom_eval₂, hcomp, MvPolynomial.eval_X]
    rfl
  cases F <;>
    simp [PerturbationFamily.componentPolynomial, perturbationData,
      SamplingData.APolynomial, SamplingData.BPolynomial, SamplingData.CPolynomial,
      SamplingData.qPolynomial, SamplingData.componentValue, ChebyshevData.A,
      ChebyshevData.B, ChebyshevData.C, ChebyshevData.q, ChebyshevData.f,
      ChebyshevData.H, eval_coordinateLift, InvariantSaddles.coordinates] <;> ring

/-- The incoming-ratio table stays strictly positive on the stated parameter interval. -/
theorem perturbedRatio_pos {s : ℕ} (d : Data s) (τ : ℝ)
    (hτ : |τ| < ratioRadius d) (k : Edge s) : 0 < perturbedRatio d τ k := by
  unfold perturbedRatio
  split_ifs with hk
  · subst k
    have h := (abs_lt.mp hτ).1
    have hp := d.ratio_pos (last s)
    unfold ratioRadius at h
    linarith
  · simpa using d.ratio_pos k

/-- Vertex injectivity leaves exactly one correction at a corner-grid point. -/
theorem nodalValue_at_vertex {s : ℕ} (d : Data s) (F : PerturbationFamily.Component)
    (τ : ℝ) (j : Fin (2 * s + 1)) (x : ℝ) (k : Edge s)
    (hk : d.labeling.geometry.vertex k = (x, rowHeight s j)) :
    nodalValue d F τ j x =
      if component d.labeling.geometry (previous k) = F then perturbedRatio d τ k else 1 := by
  classical
  unfold nodalValue
  rw [Finset.sum_eq_single k]
  · simp only [hk, true_and]
    split_ifs <;> ring
  · intro b _ hbk
    have hb : d.labeling.geometry.vertex b ≠ (x, rowHeight s j) := by
      intro h
      exact hbk (d.labeling.geometry.vertex_injective (h.trans hk.symm))
    simp [hb]
  · simp

/-- Every datum in the actual interpolation table is positive, including auxiliary nodes.
Source: §2.2, lines 199–213. At a vertex the finite correction sum collapses to the
assigned positive ratio or one; away from all vertices every summand is zero. -/
theorem nodalValue_pos {s : ℕ} (d : Data s) (F : PerturbationFamily.Component)
    (τ : ℝ) (hτ : |τ| < ratioRadius d) (j : Fin (2 * s + 1)) (x : ℝ) :
    0 < nodalValue d F τ j x := by
  classical
  by_cases h : ∃ k, d.labeling.geometry.vertex k = (x, rowHeight s j)
  · obtain ⟨k, hk⟩ := h
    rw [nodalValue_at_vertex d F τ j x k hk]
    split_ifs
    · exact perturbedRatio_pos d τ hτ k
    · norm_num
  · have hn (k : Edge s) : d.labeling.geometry.vertex k ≠ (x, rowHeight s j) := by
      exact fun hk ↦ h ⟨k, hk⟩
    simp [nodalValue, hn]

/-- Every source vertex is the intersection of two distinct component polynomials. -/
theorem vertex_components {s : ℕ} (d : Data s) (k : Edge s) :
    ∃ i j : PerturbationFamily.Component, i ≠ j ∧
      MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
        (PerturbationFamily.componentPolynomial (perturbationData d) i) = 0 ∧
      MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
        (PerturbationFamily.componentPolynomial (perturbationData d) j) = 0 := by
  have h := d.labeling.geometry.vertex_range ▸
    (Set.mem_range_self k : d.labeling.geometry.vertex k ∈ Set.range d.labeling.geometry.vertex)
  rcases h with h | h
  · exact ⟨.A, .B, by decide, (eval_component d .A _).trans h.1,
      (eval_component d .B _).trans h.2⟩
  · exact ⟨.B, .C, by decide, (eval_component d .B _).trans h.1,
      (eval_component d .C _).trans h.2⟩

/-- Each complementary product contains a vanishing factor at a component intersection. -/
theorem unperturbed_intersection_zero {s : ℕ} (d : Data s) (τ : ℝ) (z : Plane)
    (i j : PerturbationFamily.Component) (hij : i ≠ j)
    (hi : MvPolynomial.eval z
      (PerturbationFamily.componentPolynomial (perturbationData d) i) = 0)
    (hj : MvPolynomial.eval z
      (PerturbationFamily.componentPolynomial (perturbationData d) j) = 0) :
    fieldValue (unperturbedField d τ) z = 0 := by
  have hK (F : PerturbationFamily.Component) :
      MvPolynomial.eval z (PerturbationFamily.complementProduct (perturbationData d) F) = 0 := by
    by_cases hF : F = i
    · exact PerturbationFamily.complement_zero _ hj (hF ▸ hij)
    · exact PerturbationFamily.complement_zero _ hi hF
  ext l
  simp [fieldValue, unperturbedField, hK]

/-- The actual source corners have their exact time-scaled first jets for every parameter.
Source: §2.3, lines 229–237. Geometry identifies an A/B or B/C intersection. All three
base summands vanish there. Apply `field_intersection_jet` to the specified base field.
Neither positivity of T nor the ratio-parameter restriction is needed for this identity. -/
theorem vertex_jet {s : ℕ} (d : Data s) (T τ : ℝ) (q : Edge s → ℝ) (k : Edge s) :
    let z := InvariantSaddles.coordinates (d.labeling.geometry.vertex k)
    field d T q τ z = 0 ∧
      fderiv ℝ (field d T q τ) z =
        MvPolynomial.eval z (PerturbationFamily.timeFactor (perturbationData d) T) •
          fderiv ℝ (fieldValue (unperturbedField d τ)) z := by
  obtain ⟨i, j, hij, hi, hj⟩ := vertex_components d k
  exact PerturbationFamily.field_intersection_jet _ _ T q _ i j hij hi hj
    (unperturbed_intersection_zero d τ _ i j hij hi hj)

/-- Zeroing the active component parameters preserves the whole field on an open edge.
Source: §2.3, line 232. The labeling identifies the active zero factor, and every other
perturbation direction contains its square. Apply the algebraic field restriction twice. -/
theorem field_eq_on_edge {s : ℕ} (d : Data s) (T τ : ℝ) (q : Edge s → ℝ)
    (e : Edge s) (z : Plane)
    (hz : z ∈ InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e)
    (hq : ∀ e', (perturbationData d).component e' = (perturbationData d).component e →
      q e' = 0) : field d T q τ z = field d T 0 τ z := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hxzero := (d.labeling.component_edge e).2.2 hx
  have heval : MvPolynomial.eval (InvariantSaddles.coordinates x)
      (PerturbationFamily.componentPolynomial (perturbationData d)
        ((perturbationData d).component e)) = 0 :=
    (eval_component d _ x).trans hxzero
  exact (PerturbationFamily.field_on_component _ _ _ T q _ heval hq).trans
    (PerturbationFamily.field_on_component _ _ _ T 0 _ heval (by simp)).symm

end Hilbert16.HostSourceFamily
