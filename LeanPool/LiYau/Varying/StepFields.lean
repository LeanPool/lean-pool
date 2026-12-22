/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Linearize

/-! # Step-two lifts and auxiliary directions in the kernel of projection -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ}

open Bochner
variable [Fintype ι]
local notation "H" => (ι → ℝ)
local notation "D" => (ι → ℝ) × E
local notation "K" => 𝓘(ℝ,(ι → ℝ) × E)
variable [FiniteDimensional ℝ E]

open scoped Classical in
/-- The two families of lifted values built from the field secant and its compensating
direction. -/
def liftValue (V : ι → VectorForm.Field J E) (p : E × ℝ) (i : ι ⊕ ι) (z : D) : D :=
  Sum.elim (fun j => (Pi.single j 1,secant (coordinateWord V (.leaf j)) p.1 (offset V p z) p.2))
    (fun j => (p.2 • Pi.single j 1,-((V j).val p.1 : E))) i

theorem lift_smooth (V : ι → VectorForm.Field J E) (i : ι ⊕ ι) :
    ContDiff ℝ ∞ (fun z : (E × ℝ) × (D) => liftValue V z.1 i z.2) := by
  classical
  rcases i with j|j
  · have c : ContDiff ℝ ∞ (coordinateWord V (.leaf j)) :=
      contMDiff_vectorSpace_iff_contDiff.mp (V j).property
    exact (contDiff_const (c:=(Pi.single j 1 : ι → ℝ))).prodMk
      (secant_smooth c (contDiff_fst.comp contDiff_fst) (offset_smooth V)
        (contDiff_snd.comp contDiff_fst))
  exact ((contDiff_snd.comp contDiff_fst).smul (contDiff_const (c:=(Pi.single j 1 : ι → ℝ)))).prodMk
    (((contMDiff_vectorSpace_iff_contDiff.mp (V j).property).comp
      (contDiff_fst.comp contDiff_fst)).neg)

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem freeze {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → F → Z} (p : E) (g : ContDiff ℝ ∞ (fun z : E × F => f z.1 z.2)) :
    ContDiff ℝ ∞ (f p) := g.comp (contDiff_const.prodMk contDiff_id)

/-- The smooth lifted fields at fixed base point and scale. -/
def liftFields (V : ι → VectorForm.Field J E) (p : E × ℝ) (i : ι ⊕ ι) :
    VectorForm.Field K (D) :=
  ⟨liftValue V p i,contMDiff_vectorSpace_iff_contDiff.mpr
    (freeze (f:=fun a => liftValue V a i) p (lift_smooth V i))⟩


theorem lift_zoom (V : ι → VectorForm.Field J E) (p : E × ℝ) :
    Zoom (liftFields V p) (pad V) (plane V p) p.2 univ := by
  classical
  refine ⟨contMDiff_iff_contDiff.mpr
    (freeze (f:=plane V) p (plane_smooth V)),isOpen_univ,?_⟩
  intro i z _
  rw [mfderiv_eq_fderiv,(plane_derivative V p z).fderiv]
  change p.2 • offset V p (liftValue V p i z) = p.2 • ((pad V i).val (plane V p z) : E)
  congr 1
  rw [offset_apply]
  rcases i with j|j
  · have c : ContDiff ℝ ∞ (coordinateWord V (.leaf j)) :=
      contMDiff_vectorSpace_iff_contDiff.mp (V j).property
    change synthesis V p.1 (Pi.single j 1) + p.2 •
      secant (coordinateWord V (.leaf j)) p.1 (offset V p z) p.2 =
        coordinateWord V (.leaf j) (plane V p z)
    rw [synthesis_basis,secant_eq c]
    change coordinateWord V (.leaf j) p.1 + (coordinateWord V (.leaf j)
      (plane V p z) - coordinateWord V (.leaf j) p.1) = _
    rw [add_comm,sub_add_cancel]
  change synthesis V p.1 (p.2 • Pi.single j 1) + p.2 • (-coordinateWord V (.leaf j) p.1) = 0
  rw [map_smul,synthesis_basis,smul_neg]
  exact add_neg_cancel (p.2 • coordinateWord V (.leaf j) p.1)
end
end LiYau.Varying
