/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.OrbitTools
public import LeanPool.LatticeDiracDerivation.Core.C19Fourier
public import LeanPool.LatticeDiracDerivation.Core.SubstrateActionVariation

/-! # C19 uncertainty · Packets -/

@[expose] public section

noncomputable section

/- Spatial readout of the V3.7 χ spring. All identities are pointwise on ℤ³. -/

namespace C19Heisenberg
open LeanDirac
open Stage1Native.SharedAction (infiniteGeometry)
open Complex (I)

/-- A site on the infinite cubic lattice. -/
abbrev Site := InfiniteCubicSite
/-- Scalar complex amplitude at every site. -/
abbrev Field := Site → ℂ
/-- One of the three coordinate axes. -/
abbrev Axis := Fin 3

/-- One copy of the positive spatial difference operator in the native spring. -/
def stiffness (f : Field) : Field :=
  Stage1Native.scalarC19Laplacian infiniteGeometry f

/-- The infinite incident and stencil APIs agree site by site. -/
theorem stiffness_expansion (f : Field) (x : Site) :
    stiffness f x = ∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (f x - f (infiniteC19Neighbor x d)) := by
  rfl

/-- Both directed copies contribute. No restriction on Ψ is needed for this summand. -/
theorem spring_derivative (q : LeanEinstein.V37Substrate.State Site) (x : Site)
    (v : LeanEinstein.V37Substrate.C3) :
    HasDerivAt (fun t => LeanEinstein.chiSpatialIncidentEnergy infiniteGeometry q.chi x
      (Stage1Native.c3Line (q.chi x) v t))
      (2 * Stage1Native.c3RealPair (fun j => stiffness (fun y => q.chi y j) x) v) 0 := by
  have h := LeanEinstein.chi_spatial_incident_hasDerivAt infiniteGeometry q.chi x v
  rw [LeanEinstein.spring_empty_force_pair] at h
  exact h

/-- Multiplication by the selected integer coordinate. -/
def position (a : Axis) (f : Field) : Field := fun x => (x a : ℂ) * f x

/-- The commutator X L − L X before normalization. -/
def response (a : Axis) (f : Field) : Field :=
  fun x => position a (stiffness f) x - stiffness (position a f) x

theorem response_formula (a : Axis) (f : Field) (x : Site) :
    response a f x = ∑ d : C19Neighbor, (c19Weight d : ℂ) *
      (c19Coord a d : ℂ) * f (infiniteC19Neighbor x d) := by
  unfold response position
  rw [stiffness_expansion, stiffness_expansion, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [infiniteC19Neighbor, Int.cast_add]
  ring

theorem first (a : Axis) :
    ∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) = 0 := by
  simp_rw [c19_weight_is_integer_weight, Complex.ofReal_intCast]
  have h := c19_first_moment_zero a
  unfold c19FirstMoment at h
  exact_mod_cast h

theorem second (a b : Axis) :
    ∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ)
      = if a = b then 12 else 0 := by
  simp_rw [c19_weight_is_integer_weight, Complex.ofReal_intCast]
  have h := c19_second_moment_isotropic a b
  unfold c19SecondMoment at h
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢
    exact_mod_cast h
  · rw [ite_eq_right hab] at h ⊢
    exact_mod_cast h

/-- Probe any coordinate ramp with arbitrary offset and slope. -/
theorem response_affine (a b : Axis) (offset slope : ℂ) (x : Site) :
    response a (fun y => offset + slope * (y b : ℂ)) x =
      if a = b then 12 * slope else 0 := by
  rw [response_formula]
  calc
    _ = (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ)) *
          (offset + slope * (x b : ℂ)) +
        (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ)) *
          slope := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [infiniteC19Neighbor, Int.cast_add]
      ring
    _ = _ := by rw [first, second]; split <;> ring

/-- Unique calibration within scalar multiples of this response. -/
theorem unit_slope_iff (a : Axis) (x : Site) (s : ℂ) :
    s * response a (fun y => (y a : ℂ)) x = 1 ↔ s = 1 / 12 := by
  have h := response_affine a a 0 1 x
  simp only [one_mul, zero_add, ite_true, mul_one] at h
  rw [h, eq_div_iff (by norm_num : (12 : ℂ) ≠ 0)]

/-- Proposed momentum in lattice units. The factor -i is the complex wave convention. -/
def momentum (a : Axis) (f : Field) : Field := fun x => -I * response a f x / 12

/-- The position and momentum observables commute with complex scalar multiplication. -/
theorem operator_mul (a : Axis) (A : Field → Field) (hA : A = position a ∨ A = momentum a)
    (f : Field) (z : ℂ) (x : Site) : A (fun y => z * f y) x = z * A f x := by
  rcases hA with rfl | rfl
  · simp only [position]
    ring
  · have h : response a (fun y => z * f y) x = z * response a f x := by
      rw [response_formula, response_formula, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [momentum, h]
    ring

/-- Position and momentum sample translated values. -/
def overlap (a b : Axis) (f : Field) : Field := fun x =>
  (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) * (c19Coord b d : ℂ) *
    f (infiniteC19Neighbor x d)) / 12

theorem commutator (a b : Axis) (f : Field) (x : Site) :
    position a (momentum b f) x - momentum b (position a f) x = I * overlap a b f x := by
  simp only [position, momentum, overlap, response_formula]
  simp only [← mul_div_assoc, ← sub_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [infiniteC19Neighbor, Int.cast_add]
  ring

theorem constant_response (a b : Axis) (c : ℂ) (x : Site) :
    overlap a b (fun _ => c) x = if a = b then c else 0 := by
  unfold overlap
  rw [← Finset.sum_mul, second]
  split <;> ring

/-- A spike contributes nothing to the diagonal commutator at its own site. -/
theorem spike_response (a : Axis) (x : Site) :
    overlap a a (fun y => if y = x then 1 else 0) x = 0 := by
  unfold overlap
  suffices ∀ d : C19Neighbor, infiniteC19Neighbor x d ≠ x by simp [this]
  intro d he
  have hz : ∀ b, c19Coord b d = 0 := by
    intro b
    exact add_left_cancel (show x b + c19Coord b d = x b + 0 by
      rw [add_zero]; exact congrFun he b)
  exact (by decide : ∀ d : C19Neighbor, ¬ (∀ b, c19Coord b d = 0)) d hz

end C19Heisenberg

/-
Finite-support packets on ℤ³. The finite set used for evaluation must include
every site where either the field or a one-step translation is nonzero.
No stencil is clipped or periodically identified.
-/
namespace C19Heisenberg
open LeanDirac
open Complex (I)
open scoped ComplexConjugate

/-- Directed face or edge displacement in the native stencil. -/
abbrev Dir := C19Neighbor

/-- Lattice translation by one specified neighbor displacement. -/
def shift (d : Dir) : Site ≃ Site where
  toFun x := infiniteC19Neighbor x d
  invFun x := infiniteC19Neighbor x (c19Reverse d)
  left_inv x := by ext a; simp [infiniteC19Neighbor, c19_reverse_coord]
  right_inv x := by ext a; simp [infiniteC19Neighbor, c19_reverse_coord]

/-- Permutation exchanging each bond direction with its opposite. -/
def reverseDir : Dir ≃ Dir :=
  ⟨c19Reverse, c19Reverse, c19_reverse_involutive, c19_reverse_involutive⟩

/-- Total squared amplitude of a scalar channel on the window. -/
def massSq (s : Finset Site) (f : Field) : ℝ := ∑ x ∈ s, Complex.normSq (f x)

/-- Operator output measured about a specified common center. -/
def dev (A : Field → Field) (c : ℝ) (f : Field) : Field :=
  fun x => A f x - (c : ℂ) * f x

theorem mass_scale (s : Finset Site) (f : Field) (z : ℂ) :
    massSq s (fun x => z * f x) = Complex.normSq z * massSq s f := by
  simp only [massSq, map_mul, Finset.mul_sum]

theorem dev_scale (s : Finset Site) (a : Axis) (A : Field → Field)
    (hA : A = position a ∨ A = momentum a) (c : ℝ) (f : Field) (z : ℂ) :
    massSq s (dev A c (fun x => z * f x)) = Complex.normSq z * massSq s (dev A c f) := by
  rw [← mass_scale]
  congr 1
  funext x
  simp only [dev, operator_mul a A hA]
  ring

/-- Normalized field with a finite window covering its support and halo. -/
structure Packet where
  /-- Complex amplitude on the entire lattice. -/
  f : Field
  /-- Summation window including the one-hop halo. -/
  s : Finset Site
  off : ∀ x ∉ s, f x = 0
  halo : ∀ x ∉ s, ∀ d, f (shift d x) = 0
  unit : ∑ x ∈ s, Complex.normSq (f x) = 1

/-- Every finitely supported normalized packet admits such a window. -/
def packetOf (f : Field) (t : Finset Site) (off : ∀ x ∉ t, f x = 0)
    (h : ∑ x ∈ t, Complex.normSq (f x) = 1) : Packet := by
  classical
  let s := t ∪ Finset.univ.biUnion (fun d : Dir => t.image (shift d).symm)
  have sub : t ⊆ s := Finset.subset_union_left
  refine ⟨f, s, fun x hx => off x (fun ht => hx (sub ht)), ?_, ?_⟩
  · intro x hx d
    apply off
    intro hm
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_univ _, Finset.mem_image.mpr ⟨shift d x, hm, Equiv.symm_apply_apply _ _⟩⟩))
  · rw [← h]
    symm
    exact Finset.sum_subset sub (fun x _ hx => by simp [off x hx])

/-- Shift a weighted square without dropping a boundary contribution. -/
theorem translate_sq (p : Packet) (d : Dir) (g : Site → ℝ) :
    (∑ x ∈ p.s, g (shift d x) * Complex.normSq (p.f (shift d x))) =
      ∑ x ∈ p.s, g x * Complex.normSq (p.f x) := by
  have h := (shift d).tsum_eq (fun x => g x * Complex.normSq (p.f x))
  rw [tsum_eq_sum (s := p.s) (fun x hx => by simp [p.halo x hx d]),
    tsum_eq_sum (s := p.s) (fun x hx => by simp [p.off x hx])] at h
  exact h

namespace Packet
variable (p : Packet)

/-- Complex inner product over the packet window. -/
def dot (u v : Field) : ℂ := ∑ x ∈ p.s, conj (u x) * v x

/-- Euclidean norm of the samples inside the window. -/
def size (u : Field) : ℝ := Real.sqrt (massSq p.s u)

/-- Real expectation of an operator in the given packet. -/
def mean (A : Field → Field) : ℝ := (p.dot p.f (A p.f)).re

/-- Operator output with its mean times the input subtracted. -/
def centered (A : Field → Field) : Field := dev A (p.mean A) p.f

/-- Norm of the centered operator output. -/
def spread (A : Field → Field) : ℝ := p.size (p.centered A)

/-- Product of position and momentum spreads along one axis. -/
def product (a : Axis) : ℝ := p.spread (position a) * p.spread (momentum a)

theorem dot_bound (u v : Field) : ‖p.dot u v‖ ≤ p.size u * p.size v := by
  unfold dot size
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, Complex.norm_conj, massSq, Complex.sq_norm] using
    Real.sum_mul_le_sqrt_mul_sqrt p.s (fun x => ‖u x‖) (fun x => ‖v x‖)

/-- Only the first factor needs to vanish off the window and its halo. -/
theorem shift_pair (d : Dir) (v : Field) :
    ∑ x ∈ p.s, conj (p.f x) * v (shift d x) =
    ∑ x ∈ p.s, conj (p.f (shift (c19Reverse d) x)) * v x := by
  let g := fun x => conj (p.f x) * v (shift d x)
  have h := (shift d).symm.tsum_eq g
  rw [tsum_eq_sum (s := p.s) (f := g) (fun x hx => by simp [g, p.off x hx]),
      tsum_eq_sum (s := p.s) (f := fun x => g ((shift d).symm x))
        (fun x hx => by
          have hx' : p.f ((shift d).symm x) = 0 := p.halo x hx (c19Reverse d)
          simp [g, hx'])] at h
  simp only [g, Equiv.apply_symm_apply] at h
  exact h.symm

/-- Complex weight of one shift in the momentum observable. -/
def coeff (a : Axis) (d : Dir) : ℂ :=
  -I * (c19Weight d : ℂ) * (c19Coord a d : ℂ) / 12

theorem momentum_sum (a : Axis) (f : Field) (x : Site) :
    momentum a f x = ∑ d : Dir, coeff a d * f (shift d x) := by
  simp only [momentum, response_formula, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  change _ = coeff a d * f (infiniteC19Neighbor x d)
  unfold coeff
  ring

theorem coeff_reverse (a : Axis) (d : Dir) : conj (coeff a (c19Reverse d)) = coeff a d := by
  simp only [coeff, c19_reverse_coord, c19_reverse_weight, Int.cast_neg, map_div₀,
    map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  ring

theorem symmetric (a : Axis) (v : Field) :
    p.dot p.f (momentum a v) = p.dot (momentum a p.f) v := by
  simp only [dot, momentum_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := p.s)]
  apply Fintype.sum_equiv reverseDir
  intro d
  change _ = ∑ x ∈ p.s, conj (coeff a (c19Reverse d) *
    p.f (shift (c19Reverse d) x)) * v x
  simp only [map_mul, coeff_reverse, mul_assoc]
  rw [← Finset.mul_sum, ← p.shift_pair d v, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem mean_momentum_real (a : Axis) :
    conj (p.dot p.f (momentum a p.f)) = p.dot p.f (momentum a p.f) := by
  conv_rhs => rw [p.symmetric a p.f]
  simp only [dot, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem mean_position_real (a : Axis) :
    conj (p.dot p.f (position a p.f)) = p.dot p.f (position a p.f) := by
  simp only [dot, position, map_sum, map_mul, starRingEnd_self_apply, map_intCast]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The full centered sums have no omitted contribution outside the window. -/
theorem full_spreads (a : Axis) (x : Site) (hx : x ∉ p.s) :
    p.centered (position a) x = 0 ∧ p.centered (momentum a) x = 0 := by
  simp [centered, dev, position, p.off x hx, momentum_sum, p.halo x hx]

theorem centered_identity (a : Axis) :
    p.dot (p.centered (position a)) (p.centered (momentum a)) -
      p.dot (p.centered (momentum a)) (p.centered (position a)) =
        I * p.dot p.f (overlap a a p.f) := by
  have hm := p.symmetric a p.f
  have hp := p.symmetric a (position a p.f)
  calc
    _ = p.dot p.f (position a (momentum a p.f)) - p.dot (momentum a p.f) (position a p.f)
        - (p.mean (position a) : ℂ) * (p.dot p.f (momentum a p.f) -
          p.dot (momentum a p.f) p.f) := by
      simp only [dot, centered, dev, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [position, map_sub, map_mul, Complex.conj_ofReal, map_intCast]
      ring
    _ = _ := by
      rw [hm, sub_self, mul_zero, sub_zero, ← hp]
      simp only [dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_sub, commutator]
      ring

theorem uncertainty (a : Axis) :
    ‖p.dot p.f (overlap a a p.f)‖ / 2 ≤ p.product a := by
  have h := p.centered_identity a
  have b := norm_sub_le (p.dot (p.centered (position a)) (p.centered (momentum a)))
    (p.dot (p.centered (momentum a)) (p.centered (position a)))
  rw [h, norm_mul, Complex.norm_I, one_mul] at b
  have k := b.trans (add_le_add (p.dot_bound _ _) (p.dot_bound _ _))
  unfold product spread
  linarith

end Packet
end C19Heisenberg

/- The finite-spacing correction and its long-wavelength limit. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

theorem coord_range : ∀ a : Axis, ∀ d : Dir, -1 ≤ c19Coord a d ∧ c19Coord a d ≤ 1 := by
  decide

/-- Bond weight times squared displacement along the chosen axis. -/
def weight (a : Axis) (d : Dir) : ℝ := c19Weight d * (c19Coord a d : ℝ) ^ 2

theorem weight_bounds (a : Axis) (d : Dir) : 0 ≤ weight a d ∧ weight a d ≤ c19Weight d := by
  have hw := (c19_weight_positive d).le
  have hc : (c19Coord a d : ℝ) ^ 2 ≤ 1 := by
    have hl : (-1 : ℝ) ≤ c19Coord a d := by exact_mod_cast (coord_range a d).1
    have hu : (c19Coord a d : ℝ) ≤ 1 := by exact_mod_cast (coord_range a d).2
    nlinarith
  exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_of_le_one_right hw hc⟩

theorem weight_sum (a : Axis) : ∑ d : Dir, weight a d = 12 := by
  have h := second a a
  rw [ite_eq_left (rfl : a = a)] at h
  simp only [weight, sq, ← mul_assoc]
  exact_mod_cast h

/-- Unnormalized axial difference energy of one scalar channel. -/
def rough (s : Finset Site) (a : Axis) (f : Field) : ℝ :=
  ∑ d, weight a d * massSq s (fun x => f (shift d x) - f x)

theorem rough_scale (s : Finset Site) (a : Axis) (f : Field) (z : ℂ) :
    rough s a (fun x => z * f x) = Complex.normSq z * rough s a f := by
  simp only [rough, ← mul_sub, mass_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Packet
variable (p : Packet)

/-- Squared norm of the field change along one shift. -/
def changeSq (d : Dir) : ℝ := massSq p.s (fun x => p.f (shift d x) - p.f x)

/-- Directed bond differences, without a kinetic or potential prefactor. -/
def energy : ℝ := ∑ d : Dir, c19Weight d * p.changeSq d

/-- Sum of squared neighbor differences with axial weights. -/
def directional (a : Axis) : ℝ := rough p.s a p.f

/-- Real overlap with a shifted copy of the packet. -/
def correlation (d : Dir) : ℝ :=
  ∑ x ∈ p.s, (p.f (shift d x) * conj (p.f x)).re

theorem change_nonneg (d : Dir) : 0 ≤ p.changeSq d :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem directional_bounds (a : Axis) : 0 ≤ p.directional a ∧ p.directional a ≤ p.energy := by
  change 0 ≤ (∑ d : Dir, weight a d * p.changeSq d) ∧
    (∑ d : Dir, weight a d * p.changeSq d) ≤ p.energy
  exact ⟨Finset.sum_nonneg fun d _ => mul_nonneg (weight_bounds a d).1 (p.change_nonneg d),
    Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (weight_bounds a d).2
      (p.change_nonneg d)⟩

theorem shift_unit (d : Dir) :
    ∑ x ∈ p.s, Complex.normSq (p.f (shift d x)) = 1 := by
  simpa only [one_mul, p.unit] using translate_sq p d (fun _ => 1)

theorem change_eq (d : Dir) : p.changeSq d = 2 - 2 * p.correlation d := by
  simp only [changeSq, massSq, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, shift_unit, unit, correlation]
  ring

theorem weighted_overlap (a : Axis) :
    12 * (p.dot p.f (overlap a a p.f)).re =
      ∑ d : Dir, weight a d * p.correlation d := by
  have h : (12 : ℂ) * p.dot p.f (overlap a a p.f) =
      ∑ d : Dir, (weight a d : ℂ) * ∑ x ∈ p.s, p.f (shift d x) * conj (p.f x) := by
    simp only [dot, overlap, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [weight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
    change _ = _ * (p.f (infiniteC19Neighbor x d) * conj (p.f x))
    ring
  have hr := congrArg Complex.re h
  simpa [Complex.re_sum, Complex.mul_re, correlation] using hr

/-- The expectation is real because the centered commutator is skew. -/
theorem overlap_real (a : Axis) : (p.dot p.f (overlap a a p.f)).im = 0 := by
  have h := p.centered_identity a
  have hs : ∀ u v : Field, p.dot v u = conj (p.dot u v) := by
    intro u v
    simp only [dot, map_sum, map_mul, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hs (p.centered (position a)) (p.centered (momentum a))] at h
  have hr := congrArg Complex.re h
  simpa using hr.symm

theorem exact_overlap (a : Axis) :
    p.dot p.f (overlap a a p.f) = ((1 - p.directional a / 24 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h : p.directional a = 2 * (∑ d : Dir, weight a d) -
        2 * ∑ d : Dir, weight a d * p.correlation d := by
      change (∑ d : Dir, weight a d * p.changeSq d) = _
      simp only [change_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [weight_sum, ← p.weighted_overlap] at h
    linarith
  · exact p.overlap_real a

theorem heisenberg (a : Axis) : |1 - p.directional a / 24| / 2 ≤ p.product a := by
  simpa only [p.exact_overlap a, Complex.norm_real, Real.norm_eq_abs] using p.uncertainty a

/-- One finite-spacing estimate for all axes, valid even for rough packets. -/
theorem energy_bound (a : Axis) : 1 / 2 - p.energy / 48 ≤ p.product a := by
  linarith [(p.directional_bounds a).2, le_abs_self (1 - p.directional a / 24), p.heisenberg a]

end Packet

/-- Long wavelengths mean vanishing total squared neighbor difference at unit norm. -/
def LongWave (p : ℕ → Packet) := Tendsto (fun n => (p n).energy) atTop (𝓝 0)

theorem bound_limit {p : ℕ → Packet} (h : LongWave p) (a : ℕ → Axis) :
    Tendsto (fun n => |1 - (p n).directional (a n) / 24| / 2) atTop (𝓝 (1/2)) := by
  have hd : Tendsto (fun n => (p n).directional (a n)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze h (fun n => ((p n).directional_bounds (a n)).1)
      (fun n => ((p n).directional_bounds (a n)).2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hd.div_const 24)).abs.div_const 2

theorem continuum {p : ℕ → Packet} (h : LongWave p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Axis, 1/2 - ε ≤ (p n).product a := by
  have he : ∀ᶠ n in atTop, (p n).energy < 48 * ε :=
    (show Tendsto _ _ _ from h).eventually (gt_mem_nhds (by positivity : 0 < 48 * ε))
  filter_upwards [he] with n hn a
  linarith [(p n).energy_bound a]

end C19Heisenberg

/- A normalized family with growing finite support and vanishing difference energy. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open scoped ComplexConjugate

/-- Integer sites of a centered box with the given radius. -/
def box (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem mem_box (n : ℕ) (x : Site) :
    x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

theorem box_card (n : ℕ) : (box n).card = (2*n + 1)^3 := by
  unfold box
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- Constant amplitude giving the box unit norm. -/
def level (n : ℕ) : ℝ := Real.sqrt (1 / ((2*(n : ℝ)+1)^3))
/-- Field constant on the box and zero elsewhere. -/
def flat (n : ℕ) : Field := fun x => if x ∈ box n then (level n : ℂ) else 0

theorem level_sq (n : ℕ) : level n ^ 2 = 1 / ((2*(n : ℝ)+1)^3) :=
  Real.sq_sqrt (by positivity)

theorem flat_unit (n : ℕ) : ∑ x ∈ box n, Complex.normSq (flat n x) = 1 := by
  calc
    _ = ∑ _x ∈ box n, (level n)^2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [flat, hx, Complex.normSq_apply, sq]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, box_card, level_sq]
      push_cast
      field_simp

/-- No periodic boundary or zero infinite plane wave. -/
def cube (n : ℕ) : Packet :=
  packetOf (flat n) (box n) (fun x hx => by simp [flat, hx]) (flat_unit n)

theorem cube_value (n : ℕ) (x : Site) :
    (cube n).f x = if x ∈ box n then (level n : ℂ) else 0 := rfl

theorem inside (n : ℕ) {x : Site} (hx : x ∈ box n) :
    x ∈ box (n+1) ∧ ∀ d : Dir, shift d x ∈ box (n+1) := by
  rw [mem_box] at hx
  constructor
  · rw [mem_box]
    intro i
    specialize hx i
    omega
  · intro d
    rw [mem_box]
    intro i
    specialize hx i
    have := coord_range i d
    change -((↑(n+1) : ℤ)) ≤ x i + c19Coord i d ∧ x i + c19Coord i d ≤ (↑(n+1) : ℤ)
    omega

/-- Each interior site contributes the full squared amplitude in every direction. -/
theorem cube_corr (n : ℕ) (d : Dir) :
    ((2*(n : ℝ)+1)/(2*(n : ℝ)+3))^3 ≤ (cube (n+1)).correlation d := by
  have sub : box n ⊆ (cube (n+1)).s := by
    intro x hx
    exact Finset.mem_union_left _ (inside n hx).1
  unfold Packet.correlation
  let g := fun x => ((cube (n+1)).f (shift d x) * conj ((cube (n+1)).f x)).re
  calc
    _ = ∑ _x ∈ box n, (level (n+1))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, box_card, level_sq]
      push_cast
      rw [div_pow]
      ring_nf
    _ = ∑ x ∈ box n, g x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hi, hd⟩ := inside n hx
      simp [g, cube_value, hi, hd d, sq]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro x _ _
      simp only [g, cube_value]
      split_ifs <;> simp [Complex.mul_re, mul_self_nonneg]

theorem cube_change (d : Dir) :
    Tendsto (fun n => (cube (n+1)).changeSq d) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => 2*(n : ℝ)+3) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : Tendsto (fun n : ℕ => ((2*(n : ℝ)+1)/(2*(n : ℝ)+3))^3) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden)
    have ht := h.pow 3
    simp only [sub_zero, one_pow] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    field_simp
    ring
  have hb := (tendsto_const_nhds (x := (2 : ℝ))).sub (hr.const_mul 2)
  norm_num at hb
  refine tendsto_const_nhds.squeeze hb (fun n => (cube (n+1)).change_nonneg d) ?_
  intro n
  dsimp
  rw [Packet.change_eq]
  linarith [cube_corr n d]

theorem cube_long_wave : LongWave (fun n => cube (n+1)) := by
  have h := tendsto_finsetSum (s := Finset.univ)
    (fun (d : Dir) _ => (cube_change d).const_mul (c19Weight d))
  simpa only [LongWave, Packet.energy, mul_zero, Finset.sum_const_zero] using h

theorem cube_bound_limit (a : Axis) :
    Tendsto (fun n => |1 - (cube (n+1)).directional a / 24| / 2) atTop (𝓝 (1/2)) :=
  bound_limit cube_long_wave (fun _ => a)

end C19Heisenberg

/- Identify the difference energy in the *unchanged* directed spring term. -/
namespace C19Heisenberg
open LeanDirac Filter Topology

namespace Packet
variable (p : Packet)

/-- A test direction at one instant. This does not change the field equations. -/
def perturbation (j : Axis) : State Site where
  psi := 0
  chi := fun x k => if k = j then p.f x else 0

/-- Symmetric second difference of a single native spring energy. -/
def responseAt (q : State Site) (j : Axis) (x : Site) (d : Dir) : ℝ :=
  let U := fun t => substrateChiSpringBond (stateLine q (p.perturbation j) t)
    (infiniteC19Bond x d)
  U 1 + U (-1) - 2 * substrateChiSpringBond q (infiniteC19Bond x d)

private theorem polarize (u v : C3) :
    density (c3Line u v 1) + density (c3Line u v (-1)) - 2 * density u =
      2 * density v := by
  simp only [density, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [c3Line, c3Add, c3ScaleReal, Complex.normSq_apply]
  ring

theorem bond_response (q : State Site) (j : Axis) (x : Site) (d : Dir) :
    p.responseAt q j x d =
      c19Weight d * Complex.normSq (p.f (shift d x) - p.f x) := by
  let b := infiniteC19Bond x d
  let v := p.perturbation j
  have hv : density (chiBondFirstVariation v b) =
      Complex.normSq (p.f (shift d x) - p.f x) := by
    unfold density
    rw [Finset.sum_eq_single j]
    · simp [v, perturbation, chiBondFirstVariation, difference, b, infiniteC19Bond, shift]
    · intro k _ hk
      simp [v, perturbation, chiBondFirstVariation, difference, hk]
    · simp
  change b.weight / 2 * density (chiBondDifference (stateLine q v 1) b) +
    b.weight / 2 * density (chiBondDifference (stateLine q v (-1)) b) -
    2 * (b.weight / 2 * density (chiBondDifference q b)) = b.weight * _
  rw [chi_bond_state_line_exact, chi_bond_state_line_exact, ← hv,
    ← mul_add, mul_left_comm 2, ← mul_sub, polarize]
  ring

/-- Sum local differences before summing over space, even for an infinite background. -/
def springResponse (q : State Site) (j : Axis) : ℝ :=
  ∑ x ∈ p.s, ∑ d : Dir, p.responseAt q j x d

theorem response_off (q : State Site) (j : Axis) (x : Site) (hx : x ∉ p.s) (d : Dir) :
    p.responseAt q j x d = 0 := by
  simp [bond_response, p.halo x hx d, p.off x hx]

theorem spring_eq (q : State Site) (j : Axis) : p.springResponse q j = p.energy := by
  simp only [springResponse, bond_response, energy, changeSq, massSq, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem native_bound (q : State Site) (j a : Axis) :
    1/2 - p.springResponse q j / 48 ≤ p.product a := by
  rw [spring_eq]
  exact p.energy_bound a

end Packet

/-- Any limits of the reciprocally rescaled spreads obey the same bound.
No assumption of convergence is needed in the eventual inequality 'continuum'. -/
theorem limiting_spreads {p : ℕ → Packet} (q : ℕ → State Site) (j a : Axis)
    (h : Tendsto (fun n => (p n).springResponse (q n) j) atTop (𝓝 0))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) {sx sp : ℝ}
    (hx : Tendsto (fun n => r n * (p n).spread (position a)) atTop (𝓝 sx))
    (hp : Tendsto (fun n => (p n).spread (momentum a) / r n) atTop (𝓝 sp)) :
    1/2 ≤ sx * sp := by
  have hw : LongWave p := by simpa only [Packet.spring_eq, LongWave] using h
  refine le_of_tendsto_of_tendsto (bound_limit hw (fun _ => a)) (hx.mul hp) ?_
  filter_upwards with n
  have hn := (hr n).ne'
  convert (p n).heisenberg a using 1
  unfold Packet.product
  field_simp

end C19Heisenberg

/- Arbitrary real centers and the minimum second moment. -/
namespace C19Heisenberg.Packet
open LeanDirac

/-- Squared deviation from an arbitrary real center. -/
def moment (p : Packet) (A : Field → Field) (b : ℝ) : ℝ :=
  massSq p.s (dev A b p.f)

theorem moment_eq (p : Packet) (A : Field → Field) (b : ℝ) :
    p.moment A b = p.moment A 0 + b ^ 2 - 2 * b * p.mean A := by
  have h : b ^ 2 = ∑ x ∈ p.s, b ^ 2 * Complex.normSq (p.f x) := by
    rw [← Finset.mul_sum, p.unit, mul_one]
  rw [h]
  simp only [moment, massSq, dev, mean, dot, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem spread_sq (p : Packet) (A : Field → Field) :
    p.spread A ^ 2 = p.moment A (p.mean A) := by
  unfold spread size moment centered
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem min_moment (p : Packet) (A : Field → Field) (b : ℝ) :
    p.spread A ^ 2 ≤ p.moment A b := by
  rw [spread_sq, moment_eq, moment_eq p A b]
  nlinarith [sq_nonneg (b - p.mean A)]

theorem bell_position (p : Packet) (a : Axis) (b : ℝ) :
    p.moment (position a) b =
      ∑ x ∈ p.s, ((x a : ℝ) - b)^2 * Complex.normSq (p.f x) := by
  unfold moment massSq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dev, position, ← sub_mul, map_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, sq]

end C19Heisenberg.Packet
