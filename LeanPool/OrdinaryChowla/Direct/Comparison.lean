/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Joint
public import LeanPool.OrdinaryChowla.Direct.ProductScale
public import LeanPool.OrdinaryChowla.Direct.Readout
public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestComplement

/-! # Local comparison for the complete bundle of sparse witnesses -/

@[expose] public section
noncomputable section

/-! ## The projection with a fixed-dimensional fiber

The two factors are a single base model for all the sparse witnesses
and the original source model. The kernel dimension is controlled by
the latter alone. Boolean product indexing keeps both coordinate
projections on the original rational bases.
-/

section

open OAI.Erdos3 Module
open Real (exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct.Fiber

open Minimax (track)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d e : ℕ} (D : Geometry s d) (E : Geometry s e)

/-- Dimensions of the two factors indexed by a Boolean. -/
def dim (d e : ℕ) : Bool → ℕ
  | false => d
  | true => e

/-- The two geometries as a family over the Boolean index. -/
def pair : ∀ i, Geometry s (dim d e i)
  | false => D
  | true => E

/-- Joint space for comparing two geometries. -/
abbrev space := Joint.space (pair D E)

/-- Projection from the joint space onto the first factor. -/
abbrev projection : (space D E).L →ₗ⁅ℚ⁆ D.L :=
  Joint.projection (pair D E) false

/-- An element in the kernel is determined entirely by its fiber
coordinate. -/
theorem kernel :
    finrank ℚ (LinearMap.ker (projection D E).toLinearMap) ≤ e := by
  let K := LinearMap.ker (projection D E).toLinearMap
  let j : K →ₗ[ℚ] E.L :=
    (Joint.projection (pair D E) true).toLinearMap.comp K.subtype
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    funext b
    cases b with
    | false =>
      exact (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
    | true => exact h
  let : FiniteDimensional ℚ E.L := E.model.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis E.model.basis, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hj

theorem pair_bound {r : ℝ} (hD : D.model.GeometryComplexityLE r)
    (hE : E.model.GeometryComplexityLE r) (i : Bool) :
    (pair D E i).model.GeometryComplexityLE r := by
  cases i
  · exact hD
  · exact hE

theorem data {r p : ℝ} {k : ℕ} (hr : 2 ≤ r) (hp : growth r ≤ p) (hk : e ≤ k)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    LocalLift.Data (space D E).model D.model (projection D E) k p := by
  have hr0 : 0 ≤ r := by linarith
  have hrp := (le_growth r).trans hp
  refine ⟨?_, hD.mono D.model hrp, ?_, Joint.layers (pair D E) false, (kernel D E).trans hk⟩
  · exact (Joint.bound (pair D E) hr0 (by simpa using hr) (pair_bound D E hD hE)).mono _
      ((geometry hr0).trans hp)
  · exact Joint.height (pair D E) false (hr0.trans hrp)

/-- Pair of orbits viewed as an orbit in each factor. -/
def combine (g : D.Orbit) (h : E.Orbit) : ∀ i, (pair D E i).Orbit
  | false => g
  | true => h

/-- Every prescribed pair lifts, and every possible global lift reads
as the same base trajectory with an arbitrary fiber trajectory. -/
def productReadout {r : ℝ} (hr : 2 ≤ r)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    ProductReadout (track (space D E)) (track D) (track E)
      (Joint.project (pair D E) false) (growth r) where
  view x := (Joint.view (pair D E) false x, Joint.view (pair D E) true x)
  lip x y := by
    have hr0 : 0 ≤ r := by linarith
    have hι : (Fintype.card Bool : ℝ) ≤ r := by simpa using hr
    have h (i : Bool) := (Joint.lip (pair D E) hr0 hι (pair_bound D E hD hE) i x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ProductScale.projection hr0))
        ((track (space D E)).nonneg x y))
    exact max_le (h false) (h true)
  lift g h := by
    let u := combine D E g h
    exact ⟨Joint.combine (pair D E) u, Joint.project_combine _ false u, fun n =>
      Prod.ext (Joint.view_combine _ false u n) (Joint.view_combine _ true u n)⟩
  down j := ⟨Joint.project (pair D E) true j, fun n =>
    Prod.ext (Joint.view_read _ false j n) (Joint.view_read _ true j n)⟩

end Chowla.Direct.Fiber

end

/-! ## A common degree and one model for a bundle of native tracks -/

section

open OAI.Erdos3
open Real (exp exp_add exp_pos)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track track admitted)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Geometry

variable {s t d : ℕ} (D : Geometry s d) (hst : s ≤ t)

/-- The same geometry with a larger bound on the filtration step. -/
def raise : Geometry t d := { L := D.L, model := D.model.raiseStep hst }

theorem raise_bound {x : ℝ} (hD : D.model.GeometryComplexityLE x) :
    (D.raise hst).model.GeometryComplexityLE x :=
  D.model.raiseStep_geometry hst hD

/-- The higher layers are already zero. Every trajectory in the
raised group still reads as a trajectory of the original degree. -/
def raisedReadout {x : ℝ} (hx : 0 ≤ x) (hD : D.model.GeometryComplexityLE x) :
    Readout (track (D.raise hst)) (track D) ((x + 2) ^ 2) where
  view := D.model.raiseStepProjection hst
  lip a b := by
    let := (D.model.raiseStep hst).metricSpace
    let := D.model.metricSpace
    have hle := coordinateLipschitzBound_le_exp d d 1 hx hD.1 hD.1
      (by simpa using Real.one_le_exp_iff.mpr hx)
    exact ((D.model.raiseStepProjection_lipschitz hst).dist_le_mul a b).trans
      (mul_le_mul_of_nonneg_right hle ((track (D.raise hst)).nonneg a b))
  lift g := ⟨D.model.raiseStepRealOrbit hst g,
    fun n => D.model.raiseStepProjection_orbit hst g (fun _ => n)⟩
  down g := by
    change (D.raise hst).Orbit at g
    let h : D.Orbit := NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted
    exact ⟨h, fun n => D.model.raiseStepProjection_orbit hst h (fun _ => n)⟩

end Geometry

/-- Taking the sup of the coordinate distances introduces no factor
depending on the number of coordinates, even for an empty product. -/
def jointReadout {m s : ℕ} {d : Fin m → ℕ} (D : ∀ i, Geometry s (d i))
    (A : Fin m → Track) {x : ℝ} (hx : 0 ≤ x) (hm : (m : ℝ) ≤ x)
    (hD : ∀ i, (D i).model.GeometryComplexityLE x)
    (R : ∀ i, Readout (track (D i)) (A i) ((x + 2) ^ 2)) :
    Readout (track (Joint.space D)) (Track.bundle A) (growth x) where
  view z i := (R i).view (Joint.view D i z)
  lip a b := by
    refine Real.iSup_le ?_ (mul_nonneg (exp_pos _).le ((track (Joint.space D)).nonneg a b))
    intro i
    have hι : (Fintype.card (Fin m) : ℝ) ≤ x := by simpa using hm
    refine ((R i).lip _ _).trans
      ((mul_le_mul_of_nonneg_left (Joint.lip D hx hι hD i a b) (exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (readout hx))
      ((track (Joint.space D)).nonneg _ _)
  lift a := by
    choose g hg using fun i => (R i).lift (a i)
    refine ⟨Joint.combine D g, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_combine D i g n)).trans (hg i n)
  down g := by
    choose a ha using fun i => (R i).down (Joint.project D i g)
    refine ⟨a, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_read D i g n)).trans (ha i n)

/-- The bundle of all witness tracks can be represented on one native
base manifold of any larger prescribed degree. -/
theorem assemble {m s t : ℕ} (hst : s ≤ t) {q x : ℝ}
    (hx : 0 ≤ x) (hm : (m : ℝ) ≤ x) (hq : q ≤ x)
    (A : Fin m → Track) (hA : ∀ i, admitted s q (A i)) :
    ∃ d, ∃ D : Geometry t d, D.model.GeometryComplexityLE (growth x) ∧
      Nonempty (Readout (track D) (Track.bundle A) (growth x)) := by
  unfold Minimax.admitted at hA
  choose d D hD hEq using hA
  let E := fun i => (D i).raise hst
  have hc (i) := (hD i).mono (D i).model hq
  have he (i) : (E i).model.GeometryComplexityLE x :=
    (D i).raise_bound hst (hc i)
  have R (i) : Nonempty (Readout (track (E i)) (A i) ((x + 2) ^ 2)) := by
    rw [hEq i]
    exact ⟨(D i).raisedReadout hst hx (hc i)⟩
  refine ⟨_, Joint.space E, ?_, ⟨jointReadout E A hx hm he (fun i => (R i).some)⟩⟩
  exact (Joint.bound E hx (by simpa using hm) he).mono _ (geometry hx)

end Chowla.Direct

end

open OAI.Erdos3
open Real (log exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track track testSize testSize_bounds)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The native local comparison for fixed degree and kernel dimension
controls the product tracks with an explicit logarithmic budget. -/
theorem bundle_comparison {s s₀ k C : ℕ}
    (hc : LocalLift.Comparison (max s s₀) k C) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    BundleComparison s s₀ k C q₀ := by
  obtain ⟨d, hd, hbudget⟩ := ProductScale.bound q₀ hq₀
  refine ⟨d, hd, ?_⟩
  intro q m hq hm p P H₀ H T hP hH hT hTp hL hL' hscale R hR k' hk F hF
  let x := initial q q₀ m
  let r := growth x
  have hb : total x ≤ p := hbudget hq hm
  obtain ⟨hx, hqx, h₀x, hmx⟩ := initial_bounds hq hq₀ m
  have hx0 : 0 ≤ x := by change 2 ≤ x at hx; linarith
  have hr : 2 ≤ r := hx.trans (le_growth x)
  obtain ⟨ht, hg⟩ := total_bounds hx
  have hp : 2 ≤ p := ht.trans hb
  obtain ⟨e, D, hD, ⟨V⟩⟩ := assemble (le_max_left s s₀) hx0 hmx hqx R hR
  let E := F.raise (le_max_right s s₀)
  have hFx := hF.mono F.model h₀x
  have hE : E.model.GeometryComplexityLE r :=
    (F.raise_bound (le_max_right s s₀) hFx).mono _ (le_growth x)
  let W : Readout (track E) (track F) r :=
    (F.raisedReadout (le_max_right s s₀) hx0 hFx).mono (geometry hx0)
  let data := Fiber.data D E hr (hg.trans hb) hk hD hE
  let U := Fiber.productReadout D E hr hD hE
  obtain ⟨hK, hK'⟩ := liftedSize_bounds hx0 hqx h₀x
  have hprobe := hc (Fiber.space D E).model D.model (Fiber.projection D E) p hp data
    P H₀ H (liftedSize q q₀ x) T hP hH hK hT (hK'.trans (exp_le_exp.mpr hb))
    hTp hL hL' hscale
  obtain ⟨hQ, hQ', _⟩ := testSize_bounds q (exp_pos q₀).le
  intro g
  exact ⟨testSize q (exp q₀), hQ, hQ',
    U.transfer V W (K := liftedSize q q₀ x) le_rfl hprobe g⟩

end Chowla.Direct
