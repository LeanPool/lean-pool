/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom.Field
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Tactic.Ring

/-!
Exact transformations of discrete strip epigraph laws. Translation produces
one common endpoint phase. The half-turn exchanges the faces, so its
displacement agrees with the original after exchanging the endpoints.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
  TopologicalSpace
open scoped NNReal ENNReal

namespace FPPLattice

private abbrev Triple := ℝ × ℝ × ℝ

private noncomputable def int_limitGeom_translateTriple (d : ℝ) : Triple ≃ₜ Triple :=
  (Homeomorph.addRight d).prodCongr ((Homeomorph.addRight d).prodCongr (Homeomorph.refl ℝ))

private def int_limitGeom_reverseTriple : Triple ≃ₜ Triple where
  toFun p := (-p.2.1, -p.1, p.2.2)
  invFun p := (-p.2.1, -p.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem int_limitGeom_fieldEpi_carrier_image
    (μ : PtNorm 1) (t b q w : ℝ) (hw : 0 < w) (a c a' c' : ℤ)
    (T T' : IntStripField) (e : Triple ≃ₜ Triple)
    (hset : e '' intFieldEpiSet μ t b q w hw a c T = intFieldEpiSet μ t b q w hw a' c' T') :
    e.onePointCongr '' (intFieldEpi μ t b q w hw a c T : Set (OnePoint Triple)) =
      (intFieldEpi μ t b q w hw a' c' T' : Set (OnePoint Triple)) := by
  let coePoint : Triple → OnePoint Triple := (↑)
  change e.onePointCongr '' closure (insert OnePoint.infty (coePoint '' _)) =
    closure (insert OnePoint.infty (coePoint '' _))
  rw [e.onePointCongr.image_closure, image_insert_eq, image_image, ← hset, image_image]
  rfl

private theorem int_limitGeom_fieldEpiSet_image
    (μ : PtNorm 1) (t b q w : ℝ) (hw : 0 < w) (a c a' c' : ℤ)
    (T T' : IntStripField) (e : Triple ≃ₜ Triple) (s : ℤ × ℤ ≃ ℤ × ℤ)
    (hchart : ∀ i j z,
      e (intSpace t w hw a i, intSpace t w hw c j, z) =
        (intSpace t w hw a' (s (i, j)).1, intSpace t w hw c' (s (i, j)).2, z))
    (hdisp : ∀ i j, vtx c' (s (i, j)).2 - vtx a' (s (i, j)).1 = vtx c j - vtx a i)
    (htime : ∀ i j, T' (vtx a' (s (i, j)).1, vtx c' (s (i, j)).2) = T (vtx a i, vtx c j)) :
    e '' intFieldEpiSet μ t b q w hw a c T = intFieldEpiSet μ t b q w hw a' c' T' := by
  ext p
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨i, j, rfl, rfl, hn, ht⟩, rfl⟩
    rw [hchart]
    exact ⟨(s (i, j)).1, (s (i, j)).2, rfl, rfl,
      by simpa only [hdisp i j, htime i j] using And.intro hn ht⟩
  · rintro ⟨i', j', hx, hy, hn, ht⟩
    obtain ⟨⟨i, j⟩, hs⟩ := s.surjective (i', j')
    have hdisp' := hdisp i j
    have htime' := htime i j
    rw [hs] at hdisp' htime'
    refine ⟨(intSpace t w hw a i, intSpace t w hw c j, p.2.2),
      ⟨i, j, rfl, rfl, ?_⟩, ?_⟩
    · exact ⟨by simpa only [← hdisp'] using hn, by simpa only [← hdisp', ← htime'] using ht⟩
    · rw [hchart, hs]
      exact Prod.ext hx.symm (Prod.ext hy.symm rfl)

private theorem int_limitGeom_translate_fieldEpi
    (μ : PtNorm 1) (t b q w : ℝ) (hw : 0 < w) (a c A B : ℤ) (T : IntStripField) :
    intTranslateEpi (((B : ℝ) - t * A) / w)
        (intFieldEpi μ t b q w hw a c (fun uv => T (uv.1 + vtx A B, uv.2 + vtx A B))) =
      intFieldEpi μ t b q w hw (a + A) (c + A) T := by
  let e := int_limitGeom_translateTriple (((B : ℝ) - t * A) / w)
  let s : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight B).prodCongr (Equiv.addRight B)
  apply NonemptyCompacts.ext
  rw [int_translateEpi_carrier]
  change e.onePointCongr '' _ = _
  apply int_limitGeom_fieldEpi_carrier_image
  apply int_limitGeom_fieldEpiSet_image μ t b q w hw a c (a + A) (c + A) _ _ e s
  · intro i j z
    change (intSpace t w hw a i + ((B : ℝ) - t * A) / w,
      intSpace t w hw c j + ((B : ℝ) - t * A) / w, z) =
      (intSpace t w hw (a + A) (i + B), intSpace t w hw (c + A) (j + B), z)
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp only [intSpace, scCoordY, vtx, Int.cast_add] <;> ring
  · intro i j
    change vtx (c + A) (j + B) - vtx (a + A) (i + B) = vtx c j - vtx a i
    ext <;> simp only [vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] <;> omega
  · intro i j
    rfl

private theorem int_limitGeom_reverse_fieldEpi
    (μ : PtNorm 1) (t b q w : ℝ) (hw : 0 < w) (N B : ℤ) (T : IntStripField)
    (hsymm : ∀ u v, T (u, v) = T (v, u)) :
    intTranslateEpi (((B : ℝ) - t * N) / w)
        (intReverseEpi (intFieldEpi μ t b q w hw 0 N T)) =
      intFieldEpi μ t b q w hw 0 N (fun uv => T (vtx N B - uv.1, vtx N B - uv.2)) := by
  let e := int_limitGeom_reverseTriple.trans
    (int_limitGeom_translateTriple (((B : ℝ) - t * N) / w))
  let s : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (B - p.2, B - p.1)
      invFun := fun p => (B - p.2, B - p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  apply NonemptyCompacts.ext
  rw [int_translateEpi_carrier, int_reverseEpi_carrier, image_image]
  have hmap : (fun x => OnePoint.map
      (fun p : Triple => (p.1 + ((B : ℝ) - t * N) / w, p.2.1 + ((B : ℝ) - t * N) / w, p.2.2))
      (OnePoint.map (fun p : Triple => (-p.2.1, -p.1, p.2.2)) x)) = e.onePointCongr := by
    funext x
    induction x using OnePoint.rec <;> rfl
  rw [hmap]
  change e.onePointCongr '' _ = _
  apply int_limitGeom_fieldEpi_carrier_image
  apply int_limitGeom_fieldEpiSet_image μ t b q w hw 0 N 0 N _ _ e s
  · intro i j z
    change (-intSpace t w hw N j + ((B : ℝ) - t * N) / w,
      -intSpace t w hw 0 i + ((B : ℝ) - t * N) / w, z) =
      (intSpace t w hw 0 (B - j), intSpace t w hw N (B - i), z)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    all_goals
      simp only [intSpace, scCoordY, vtx, Int.cast_sub, Int.cast_zero, mul_zero, sub_zero]
      ring
  · intro i j
    change vtx N (B - i) - vtx 0 (B - j) = vtx N j - vtx 0 i
    ext <;> simp only [vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    omega
  · intro i j
    change T (vtx N B - vtx 0 (B - j), vtx N B - vtx N (B - i)) = T (vtx 0 i, vtx N j)
    have hleft : vtx N B - vtx 0 (B - j) = vtx N j := by
      ext <;> simp only [vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] <;> omega
    have hright : vtx N B - vtx N (B - i) = vtx 0 i := by
      ext <;> simp only [vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] <;> omega
    rw [hleft, hright, hsymm]

/-- Translating the lattice strip with an integer vector shifts both chart coordinates
by the same phase. -/
theorem int_map_gridEpi_add (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w) (a c A B : ℤ) :
    P.map (intGridEpi μ t b q w hq hw (a + A) (c + A)) =
      (P.map (intGridEpi μ t b q w hq hw a c)).map
        (intTranslateEpi (((B : ℝ) - t * A) / w)) := by
  let d := ((B : ℝ) - t * A) / w
  have h := (identDistrib_stripTime_add F P hP a c (vtx A B)).comp
    ((int_continuous_translateEpi d).measurable.comp
      (int_measurable_fieldEpi μ t b q w hq hw a c))
  have hshift :
      (intTranslateEpi d ∘ intFieldEpi μ t b q w hw a c) ∘
        (fun ω (uv : Vertex 1 × Vertex 1) =>
          stripTime (a + A) (c + A) ω (uv.1 + vtx A B) (uv.2 + vtx A B)) =
      intGridEpi μ t b q w hq hw (a + A) (c + A) := by
    funext ω
    exact (int_limitGeom_translate_fieldEpi μ t b q w hw a c A B
      (fun uv => stripTime (a + A) (c + A) ω uv.1 uv.2)).trans
      (int_fieldEpi_stripTime μ t b q w hq hw (a + A) (c + A) ω)
  have heq := h.map_eq
  change Measure.map ((intTranslateEpi d ∘ intFieldEpi μ t b q w hw a c) ∘
    (fun ω (uv : Vertex 1 × Vertex 1) =>
      stripTime (a + A) (c + A) ω (uv.1 + vtx A B) (uv.2 + vtx A B))) P =
    Measure.map (intTranslateEpi d ∘ intGridEpi μ t b q w hq hw a c) P at heq
  rw [hshift, ← Measure.map_map (int_continuous_translateEpi d).measurable
    (int_measurable_gridEpi μ t b q w hq hw a c)] at heq
  exact heq

private theorem int_limitGeom_identDistrib_halfTurn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (N B : ℤ) :
    IdentDistrib (fun ω (uv : Vertex 1 × Vertex 1) =>
      stripTime 0 N ω (vtx N B - uv.1) (vtx N B - uv.2))
      (fun ω (uv : Vertex 1 × Vertex 1) => stripTime 0 N ω uv.1 uv.2) P P := by
  let negPairs (T : IntStripField) : IntStripField := fun uv => T (-uv.1, -uv.2)
  have hm : Measurable negPairs := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hadd := (identDistrib_stripTime_add F P hP (-N) 0 (vtx N B)).comp hm
  change IdentDistrib (fun ω (uv : Vertex 1 × Vertex 1) =>
    stripTime (-N + N) (0 + N) ω (-uv.1 + vtx N B) (-uv.2 + vtx N B))
    (fun ω (uv : Vertex 1 × Vertex 1) => stripTime (-N) 0 ω (-uv.1) (-uv.2)) P P at hadd
  rw [neg_add_cancel, zero_add] at hadd
  simpa only [neg_zero, sub_eq_add_neg, add_comm] using
    hadd.trans (identDistrib_stripTime_neg F P hP 0 N)

/-- Half-turn symmetry with the exact lattice phase in the transverse coordinates. -/
theorem int_map_gridEpi_reverse (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w) (N B : ℤ) :
    ((P.map (intGridEpi μ t b q w hq hw 0 N)).map intReverseEpi).map
        (intTranslateEpi (((B : ℝ) - t * N) / w)) =
      P.map (intGridEpi μ t b q w hq hw 0 N) := by
  let d := ((B : ℝ) - t * N) / w
  have h := (int_limitGeom_identDistrib_halfTurn F P hP N B).comp
    (int_measurable_fieldEpi μ t b q w hq hw 0 N)
  have hturn :
      intFieldEpi μ t b q w hw 0 N ∘
        (fun ω (uv : Vertex 1 × Vertex 1) => stripTime 0 N ω (vtx N B - uv.1) (vtx N B - uv.2)) =
      intTranslateEpi d ∘ intReverseEpi ∘ intGridEpi μ t b q w hq hw 0 N := by
    funext ω
    exact (int_limitGeom_reverse_fieldEpi μ t b q w hw N B
      (fun uv => stripTime 0 N ω uv.1 uv.2) (stripTime_symm 0 N ω)).symm
  have heq := h.map_eq
  change Measure.map (intFieldEpi μ t b q w hw 0 N ∘ _) P =
    Measure.map (intGridEpi μ t b q w hq hw 0 N) P at heq
  rw [hturn, ← Measure.map_map (int_continuous_translateEpi d).measurable
    (int_continuous_reverseEpi.measurable.comp (int_measurable_gridEpi μ t b q w hq hw 0 N)),
    ← Measure.map_map int_continuous_reverseEpi.measurable
      (int_measurable_gridEpi μ t b q w hq hw 0 N)] at heq
  exact heq

end FPPLattice
