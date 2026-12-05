/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleLinearEquivCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Structure

/-!
# Gauge: Affine Action
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Gauge

/-- A weak bump function property, stable under product. -/
def HasBumps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ s ∈ 𝓝 (0 : E), ∃ f : E → ℝ, Smooth ⊤ f ∧ f =ᶠ[𝓝 0] 1 ∧ tsupport f ⊆ s

/-- Smooth linear action. -/
structure SmoothRepresentation (G E : Type*) [Group G] [TopologicalSpace G] [Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Lin of `SmoothRepresentation`, of type `G →G (E ≃L[ℝ] E)`. -/
  lin : G →G (E ≃L[ℝ] E)

/-- Smooth affine action. -/
structure AffineAction (G E : Type*) [Group G] [TopologicalSpace G] [Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] extends SmoothRepresentation G E where
  /-- Shift of `AffineAction`, of type `G → E`. -/
  shift : G → E
  smooth_shift : Smooth ⊤ shift
  shift_mul (g h : G) : shift (g*h) = lin g (shift h) + shift g

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinitesimal orbit tangent, linear case. -/
def SmoothRepresentation.d [LieGroup G] (ρ : SmoothRepresentation G E) (x : E) : Lie G →L[ℝ] E :=
  fderiv ℝ (fun ξ => ρ.lin (Lie.exp G ξ) x) 0

/-- The compact derivative condition `∀ x, IsCompactOperator (ρ.d x)`. -/
def SmoothRepresentation.CompactDerivative [LieGroup G] (ρ : SmoothRepresentation G E) : Prop :=
    ∀ x, IsCompactOperator (ρ.d x)

namespace AffineAction

variable (a : AffineAction G E)

/-- Act defined by `a.lin g x + a.shift g`. -/
def act (g : G) (x : E) : E := a.lin g x + a.shift g

/-- The condition `∀ g, MapsTo (a.act g) s s`. -/
def Stable (s : Set E) : Prop := ∀ g, MapsTo (a.act g) s s

/-- The condition `∀ ⦃g⦄, a.act g x = x → g = 1`. -/
def Free (x : E) : Prop := ∀ ⦃g⦄, a.act g x = x → g = 1

@[simp]
theorem shift_one : a.shift 1 = 0 := by
  simpa using (a.shift_mul 1 1).symm

@[simp]
theorem one_act (x : E) : a.act 1 x = x := by
  simp only [act, map_one, shift_one, add_zero]
  rfl

theorem mul_act (g h : G) (x : E) : a.act (g*h) x = a.act g (a.act h x) := by
  simp only [act, shift_mul, map_mul, map_add, add_assoc]
  rfl

@[simp]
theorem inv_act_act (g : G) (x : E) : a.act g⁻¹ (a.act g x) = x := by
  simp [← mul_act]

@[simp]
theorem act_inv_act (g : G) (x : E) : a.act g (a.act g⁻¹ x) = x := by
  simp [← mul_act]

/-- The equivalence relation of belonging to the same affine-action orbit. -/
def setoid : Setoid E where
  r x y := ∃ g, a.act g x = y
  iseqv := by
    refine ⟨fun x => ⟨1, a.one_act x⟩, ?_, ?_⟩
    · rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, a.inv_act_act g x⟩
    · rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨_, a.mul_act h g x⟩

/-- Orbit space (with quotient topology). -/
def OrbitSpace := Quotient a.setoid

instance : TopologicalSpace a.OrbitSpace := inferInstanceAs (TopologicalSpace (Quotient a.setoid))

/-- Orbit projection. -/
def orbitProjection : E → a.OrbitSpace := Quotient.mk a.setoid

theorem q_eq_q {x y : E} : a.orbitProjection x = a.orbitProjection y ↔ ∃ g, a.act g x = y :=
  Quotient.eq

@[simp]
theorem q_act (g : G) (x : E) : a.orbitProjection (a.act g x) = a.orbitProjection x :=
    (a.q_eq_q.mpr ⟨g, rfl⟩).symm

theorem surjective_q : Function.Surjective a.orbitProjection := Quotient.mk_surjective

theorem continuous_q : Continuous a.orbitProjection := continuous_quotient_mk'

theorem continuous_act_const (g : G) : Continuous (a.act g) :=
  (a.lin g).continuous.add continuous_const

theorem isOpenMap_q : IsOpenMap a.orbitProjection := by
  intro s hs
  change IsOpen (a.orbitProjection ⁻¹' a.orbitProjection '' s)
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨y, hy, h⟩
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp h.symm
  exact ⟨a.act g ⁻¹' s, fun z hz => ⟨a.act g z, hz, a.q_act g z⟩,
    hs.preimage (a.continuous_act_const g), hy⟩

/--
A convergent sequence of points with convergent images has a subsequence of converging acting
elements.
-/
def SequentiallyProper : Prop :=
  ∀ {g : ℕ → G} {x : ℕ → E} {y z : E}, Tendsto x atTop (𝓝 y) →
    Tendsto (fun n => a.act (g n) (x n)) atTop (𝓝 z) →
    ∃ (φ : ℕ → ℕ) (h : G), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 h)

/-- Linear parts of acting elements are uniformly bounded on bounded pairs of inputs and images. -/
def BoundedSlope : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ g x, ‖x‖ ≤ R → ‖a.act g x‖ ≤ R → ‖(a.lin g : E →L[ℝ] E)‖ ≤ C

variable [LieGroup G]

/-- Infinitesimal orbit tangent. -/
def velocity (x : E) : Lie G →L[ℝ] E :=
  fderiv ℝ (fun ξ => a.act (Lie.exp G ξ) x) 0

/-- Hypotheses for the raw affine degree setting. -/
structure Regular : Prop where
  compact_derivative : a.toSmoothRepresentation.CompactDerivative
  proper : a.SequentiallyProper
  bounded_slope : a.BoundedSlope
  split : ∃ B : E →L[ℝ] Lie G,
    IsCompactOperator (B ∘L a.velocity 0 - ContinuousLinearMap.id ℝ (Lie G))
  has_bumps : HasBumps E

/-- A slice in a neighborhood of a free orbit. -/
structure Slice (x : E) (B : E →L[ℝ] Lie G) where
  /-- U of `Slice`, of type `Set E`. -/
  U : Set E
  /-- Gauge of `Slice`, of type `E → G`. -/
  gauge : E → G
  isOpen : IsOpen U
  stable : a.Stable U
  mem : x ∈ U
  smooth : SmoothOn ⊤ gauge U
  gauge_act (g : G) {y : E} (hy : y ∈ U) : gauge (a.act g y) = g * gauge y
  local_iff : ∀ᶠ y in 𝓝 x, gauge y = 1 ↔ B (y - x) = 0
  aligned {y : E} (hy : y ∈ U) : B (a.act (gauge y)⁻¹ y - x) = 0
  left : B ∘L a.velocity x = .id ℝ _

/-- Projection defined by `a.act (s.gauge y)⁻¹ y`. -/
def Slice.proj {a : AffineAction G E} {x : E} {B : E →L[ℝ] Lie G}
    (s : a.Slice x B) (y : E) : E := a.act (s.gauge y)⁻¹ y

end AffineAction
end Yamabe.Gauge

end

end

end ExoticFourSphere
