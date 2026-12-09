/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C179Clock
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_manuscript_headline :
    ∀ (G : Subgroup (Matrix.ProjGenLinGroup (Fin 2) ℝ)) [IsMulTorsionFree ↥G]
      [ProperlyDiscontinuousSMul (↥G) UpperHalfPlane] [CompactSpace (C179Clock.Surface G)]
      (A B : Set UpperHalfPlane),
      ∀ᵐ (z :
        C179Clock.Surface G ×
          C179Clock.Surface
            G) ∂@MeasureTheory.Measure.prod _ _ (C179Clock.surfaceBorel G)
          (C179Clock.surfaceBorel G) (C179Clock.portLaw G A) (C179Clock.portLaw G B),
        ∀ (u v : UpperHalfPlane),
          ⟦u⟧ = z.1 →
            ⟦v⟧ = z.2 →
              ∀ (Δ : Subgroup (Matrix.ProjGenLinGroup (Fin 2) ℝ)) [IsMulTorsionFree ↥Δ]
                [ProperlyDiscontinuousSMul (↥Δ) UpperHalfPlane]
                [CompactSpace (C179Clock.Surface Δ)] (D t : ℝ),
                C179Clock.diameterLe Δ D →
                  0 ≤ D →
                    0 ≤ t →
                      ∀ (oriented : Bool),
                        (oriented = Bool.true → C179Clock.orientationPreserving Δ) →
                          ∀ (a b : UpperHalfPlane) (P Q : Polynomial ℝ),
                            P.natDegree ≤ 2 →
                              Q.natDegree ≤ 2 →
                                (∀ (x : ℝ),
                                    0 ≤ x →
                                      0 <
                                        Polynomial.eval x
                                          ((Polynomial.derivative :
                                              Polynomial ℝ → Polynomial ℝ)
                                            P)) →
                                  (∀ (x : ℝ),
                                      0 ≤ x →
                                        0 <
                                          Polynomial.eval x
                                            ((Polynomial.derivative :
                                                Polynomial ℝ → Polynomial ℝ)
                                              Q)) →
                                    (fun (x : ℝ) ↦ Polynomial.eval x Q) ''
                                          (C179Clock.arrivals Δ a b ∩
                                            Set.Icc t
                                              (t +
                                                if oriented = Bool.true then 26 * D
                                                else 50 * D)) ⊆
                                        (fun (x : ℝ) ↦ Polynomial.eval x P) ''
                                          C179Clock.arrivals G u v →
                                      Set.EqOn (β := ℝ) (fun (x : ℝ) ↦ Polynomial.eval x P)
                                        (fun (x : ℝ) ↦ Polynomial.eval x Q) (Set.Ici 0) :=
  _root_.C179Clock.manuscript_headline

open Matrix UpperHalfPlane A62U5.Deck C179Ax.UnmarkedTrain C179Cover MeasureTheory Polynomial Set
open C179Analytic.QuotientPortPairDescent
open scoped MatrixGroups MeasureTheory UpperHalfPlane
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel

public theorem problem_c179_E3_original_prop8_canonical_host_area :
    ∀ (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ],
      ∀ᵐ q ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
        ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
        ∀ (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ] (u' v' : ℍ) (D : ℝ),
          DiamLe Λ D → 0 < D →
          (nativeCalibratedArrivals Λ u' v' ∩ Icc 0 (171 * D) ⊆ nativeCalibratedArrivals Γ u v ∨
            ∃ a : ℝ, 0 ≤ a ∧
              nativeCalibratedArrivals Λ u' v' ∩ Icc a (a + 344 * D) ⊆
                nativeCalibratedArrivals Γ u v) →
          c179NativeProp8Cover Γ Λ u v u' v' :=
  _root_.C179Cover.c179_E3_original_prop8_canonical_host_area

public theorem problem_c179_E3_native_presented_cover_arrival_converse :
    ∀ (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v' : ℍ) (A : PGL(2, ℝ))
      (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ),
      (let portMap := c179E3NativeQuotientMap Γ Λ A hInc
       (portMap (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ u ∧
          portMap (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ v) ∨
       (portMap (c179E3NativeOrbitPoint Λ u') = c179E3NativeOrbitPoint Γ v ∧
          portMap (c179E3NativeOrbitPoint Λ v') = c179E3NativeOrbitPoint Γ u)) →
      nativeCalibratedArrivals Λ u' v' ⊆ nativeCalibratedArrivals Γ u v :=
  _root_.C179Cover.c179_E3_native_presented_cover_arrival_converse

public theorem problem_actual_canonical_area_two_sided_isometry :
    ∀ (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
      [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)],
      ∀ᵐ q ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
        ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
        ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
          [CompactSpace (HostSurface Λ)] (u' v' : ℍ) (D : ℝ),
          DiamLe Γ D → DiamLe Λ D → 0 < D → ∀ I : Set ℝ, GeometryWindow D I →
          nativeCalibratedArrivals Γ u v ∩ I = nativeCalibratedArrivals Λ u' v' ∩ I →
          NativePointedIsometry Γ Λ u v u' v' :=
  _root_.C179Cover.actual_canonical_area_two_sided_isometry

public theorem problem_actual_clock_then_pointed_geometry :
    ∀ (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
      [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)],
      ∀ᵐ q ∂((c179E3OriginalHostArea Γ).prod (c179E3OriginalHostArea Γ)),
        ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
        ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
          [CompactSpace (HostSurface Λ)] (u' v' : ℍ) (D t : ℝ),
          DiamLe Λ D → 0 < D → 0 ≤ t → ∀ oriented : Bool,
          (oriented = true → PositiveHost Λ) →
          ∀ P Q : ℝ[X], P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
            (∀ x, 0 ≤ x → 0 < P.derivative.eval x) →
            (∀ x, 0 ≤ x → 0 < Q.derivative.eval x) →
            Q.eval '' (marks Λ u' v' ∩ Icc t (t + (if oriented then 26 * D else 50 * D))) ⊆
              P.eval '' marks Γ u v →
            EqOn P.eval Q.eval (Ici 0) ∧
            (∀ I : Set ℝ, GeometryWindow D I →
              Q.eval '' (marks Λ u' v' ∩ I) ⊆ P.eval '' marks Γ u v →
              c179NativeProp8Cover Γ Λ u v u' v') ∧
            (DiamLe Γ D → ∀ I : Set ℝ, GeometryWindow D I →
              P.eval '' (marks Γ u v ∩ I) = Q.eval '' (marks Λ u' v' ∩ I) →
              NativePointedIsometry Γ Λ u v u' v') :=
  _root_.C179Cover.actual_clock_then_pointed_geometry
