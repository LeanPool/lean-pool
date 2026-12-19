/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.ActionSupport

/-! # Phase current, transverse sections and the periodic quarter-turn launch -/

@[expose] public section

namespace C19Pulse.PsiPhaseCurrent
noncomputable section
open C19Pulse.V37Substrate

/-- Imaginary part of the Hermitian pairing. -/
def imagPair (u v : C3) : ℝ :=
  ∑ component, (starRingEnd ℂ (u component) * v component).im

/-- Directed phase current from two neighboring exterior areas. -/
def phaseInflow (weight : ℝ) (areaI areaJ : C3) : ℝ :=
  2 * weight / chi0 ^ 2 * imagPair areaI areaJ

/-- Phase charge paired across two field layers. -/
def phaseChargeLink (left right : C3) : ℝ := imagPair left right

/-- Oriented area spanned by the local chi and matter vectors. -/
def area (chi psi : C3) : C3 := wedge chi psi

end
end C19Pulse.PsiPhaseCurrent

namespace C19Pulse.TransportSplit
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.PsiPhaseCurrent
open C19Pulse.GeometryAudit
variable {S : Type}

/-- True selects faces, false selects edges. -/
def weight (faces : Bool) (d : C19Neighbor) : ℝ :=
  if decide (d.val < 6) = faces then c19Weight d else 0

theorem rotor_link (v : C3) (r s : ℝ) :
    phaseChargeLink v (fun j => ((r : ℂ) + (s : ℂ) * Complex.I) * v j) =
    s * density v := by
  unfold phaseChargeLink imagPair density
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- Phase flow on one directed bond for the selected neighbor class. -/
def bond (f : Bool) (g : C19Lattice S) (q : State S) (e : C19Edge S) : ℝ :=
  let j := g.neighbor e.1 e.2
  phaseInflow (weight f e.2) (area (q.chi e.1) (q.psi e.1)) (area (q.chi j) (q.psi j))

/-- Total selected flow through the positive side of an axial cut. -/
def cut (axis : Fin 3) (f : Bool) (g : C19Lattice S) (q : State S) (i : S) : ℝ :=
  ∑ d : C19Neighbor, if c19Coord axis d = 1 then bond f g q (i,d) else 0

theorem sumDirections {A : Type} [AddCommMonoid A] (f : C19Neighbor → A) :
    ∑ d, f d = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp [C19Neighbor, Fin.sum_univ_succ, add_assoc]

theorem cut_weight (axis : Fin 3) (f : Bool) :
    (∑ d : C19Neighbor, if c19Coord axis d = 1 then weight f d else 0) =
      if f then 2 else 4 := by
  fin_cases axis <;> cases f <;>
    norm_num [sumDirections, weight, c19Weight, c19Coord]

theorem axial_cut (axis : Fin 3) (f : Bool) (g : C19Lattice S) (q : State S)
    (i : S) (v : C3) (plane : ∀ d, c19Coord axis d = 1 →
      area (q.chi (g.neighbor i d)) (q.psi (g.neighbor i d)) = v) :
    cut axis f g q i =
      (if f then 2 else 4) * phaseInflow 1 (area (q.chi i) (q.psi i)) v := by
  rw [← cut_weight axis f, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c19Coord axis d = 1
  · simp only [ite_eq_left h, bond, plane d h, phaseInflow]
    ring
  · simp [h]

theorem axial_edge_twice_face (axis : Fin 3) (g : C19Lattice S) (q : State S)
    (i : S) (v : C3) (plane : ∀ d, c19Coord axis d = 1 →
      area (q.chi (g.neighbor i d)) (q.psi (g.neighbor i d)) = v) :
    cut axis false g q i = 2 * cut axis true g q i := by
  rw [axial_cut axis false g q i v plane, axial_cut axis true g q i v plane]
  simp
  ring

/-- Quarter-turn phase for a signed stencil displacement. -/
def turn (n : ℤ) : ℂ := if n = 0 then 1 else if n = 1 then Complex.I else - Complex.I

/-- Product of the three coordinate turns for a neighbor direction. -/
def quarter (d : C19Neighbor) : ℂ :=
  turn (c19Coord 0 d) * turn (c19Coord 1 d) * turn (c19Coord 2 d)

theorem edge_quarter_real (d : C19Neighbor) (hd : 6 ≤ d.val) :
    (quarter d).im = 0 := by
  fin_cases d <;> norm_num [quarter,turn,c19Coord] at *

theorem positive_face_quarter (axis : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord axis d = 1) : (quarter d).im = 1 := by
  fin_cases d <;> norm_num [quarter, turn, c19Coord] at *
  all_goals fin_cases axis <;> norm_num at *

/-- Current on an individual bond with the specified three-axis phase. -/
theorem quarter_current (d : C19Neighbor) (v : C3) :
    phaseInflow (c19Weight d) v (fun j => quarter d * v j) =
    2 * c19Weight d / chi0 ^ 2 * ((quarter d).im * density v) := by
  have h := rotor_link v (quarter d).re (quarter d).im
  rw [Complex.re_add_im] at h
  rw [phaseInflow, ← h]
  rfl

theorem quarter_edge_zero (d : C19Neighbor) (hd : 6 ≤ d.val) (v : C3) :
    phaseInflow (c19Weight d) v (fun j => quarter d * v j) = 0 := by
  rw [quarter_current,edge_quarter_real d hd]
  ring

theorem quarter_face_positive (axis : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord axis d = 1) (v : C3) (hv : 0 < density v) :
    0 < phaseInflow (c19Weight d) v (fun j => quarter d * v j) := by
  rw [quarter_current,positive_face_quarter axis d hd ha, face_neighbor_weight d hd]
  unfold chi0
  positivity

theorem quarter_symbol :
    (∑ d : C19Neighbor, (c19Weight d : ℂ) * (1 - quarter d)) = 24 := by
  norm_num [sumDirections,quarter,turn,c19Weight,c19Coord]
  ring

end
end C19Pulse.TransportSplit

namespace C19Pulse.QuarterCell
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.TransportSplit

/-- Site in the periodic four-by-four-by-four cell. -/
abbrev Site := PeriodicCubicSite 4

/-- C19 geometry on the repeated quarter-turn cell. -/
def grid := periodicC19Geometry 4

/-- Fourth root of unity indexed by a residue modulo four. -/
def root (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] (k : Fin 4)

/-- Product phase of the three periodic site coordinates. -/
def phase (x : Site) := root (x 0) * root (x 1) * root (x 2)

/-- Alternating sign obtained by squaring the site phase. -/
def parity (x : Site) := (phase x) ^ 2

theorem root_norm (k : ZMod 4) : Complex.normSq (root k) = 1 := by
  change Fin 4 at k
  fin_cases k <;> norm_num [root]

theorem forward (k : ZMod 4) : root (k + 1) = Complex.I * root k := by
  have h : ∀ j : Fin 4, root (@Add.add (ZMod 4) _ j 1) = Complex.I*root j := by
    intro j
    fin_cases j
    · change Complex.I = Complex.I * 1
      ring
    · change -1 = Complex.I*Complex.I
      simp
    · change -Complex.I = Complex.I*(-1)
      ring
    · change 1 = Complex.I*(-Complex.I)
      simp
  exact h k

theorem backward (k : ZMod 4) : root (k+ -1) = -Complex.I * root k := by
  have h := forward (k+ -1)
  rw [show k + -1 + 1 = k by ring] at h
  conv => rhs; rw [h]
  rw [← mul_assoc]
  simp

theorem unit (x : Site) : Complex.normSq (phase x) = 1 := by
  simp [phase,map_mul,root_norm]

theorem hopping (x : Site) (d : C19Neighbor) :
    phase (grid.neighbor x d) = quarter d * phase x := by
  fin_cases d <;> norm_num [phase,grid,periodicC19Geometry,periodicC19Neighbor,
    quarter,turn,c19Coord,forward,backward] <;> ring_nf <;> simp [Complex.I_sq]

end
end C19Pulse.QuarterCell

namespace C19Pulse.FaceFamily
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.QuarterCell
open C19Pulse.PsiPhaseCurrent
open C19Pulse.BlochCarrierReduction

/-- Positive forward face currents and zero edge currents at every site. -/
def faces (q : State Site) : Prop :=
  (∀ i : Site, ∀ axis : Fin 3, ∀ d : C19Neighbor, d.val < 6 → c19Coord axis d = 1 →
    0 < phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d))) ∧
  (∀ i : Site, ∀ d : C19Neighbor, 6 ≤ d.val →
    phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d)) = 0)

end
end C19Pulse.FaceFamily

namespace C19Pulse.SlowRelease
noncomputable section

/-- Two complex carrier values and the radial displacement and increment. -/
structure Orbit where
  /-- Current complex amplitude. -/
  z : ℂ
  /-- Previous complex amplitude. -/
  old : ℂ
  /-- Scaled displacement of the current radius. -/
  y : ℝ
  /-- Increment used to reconstruct the preceding radius. -/
  v : ℝ

end
end C19Pulse.SlowRelease

namespace C19Pulse.FlatZoom
noncomputable section

/-- Radius corresponding to a scaled radial displacement. -/
def radius (d y : ℝ) := 19 * (1 - d * y / 2)

end
end C19Pulse.FlatZoom

namespace C19Pulse.ScaledCarrier
noncomputable section
open C19Pulse.SlowRelease

/-- Fifth-power rescaling of the two complex carrier values. -/
def lift (t : ℝ) (q : Orbit) : Orbit :=
  ⟨(t:ℂ)^5*q.z,(t:ℂ)^5*q.old,q.y,q.v⟩

end
end C19Pulse.ScaledCarrier

namespace C19Pulse.CapacityBridge
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.SlowRelease
open C19Pulse.FlatZoom
open C19Pulse.BlochCarrierReduction
variable {S : Type}

/-- Carrier layer with a prescribed spatial phase profile. -/
def state (h : S → ℂ) (z : ℂ) (r : ℝ) :=
  carrierState (fun i => z*h i) 1 r

/-- Previous and current layers of the scaled carrier. -/
def layers (h : S → ℂ) (d : ℝ) (q : Orbit) :=
  (state h q.old (radius d (q.y+q.v)),state h q.z (radius d q.y))

end
end C19Pulse.CapacityBridge

namespace C19Pulse.PreparedSplit
noncomputable section
open C19Pulse.V37Substrate
open C19Pulse.QuarterCell
open C19Pulse.CapacityBridge
open C19Pulse.BlochCarrierReduction

/-- Initial layer with an alternating transverse chi perturbation. -/
def init (r e : ℝ) (z : ℂ) : State Site where
  chi i := ![(r : ℂ), e * parity i, 0]
  psi i := ![0,z*phase i,0]

theorem identify (r : ℝ) (z : ℂ) : state phase z r = init r 0 z := by
  have ext : ∀ x y : State Site, x.psi = y.psi → x.chi = y.chi → x = y := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp only [State.mk.injEq]
    exact fun a b => ⟨a,b⟩
  apply ext
  all_goals
    funext i j
    fin_cases j <;> simp [state,carrierState,init,axisChi,transversePsi]

end
end C19Pulse.PreparedSplit

namespace C19Pulse.LiveResponse
noncomputable section
open C19Pulse.SlowRelease
open C19Pulse.FlatZoom
open C19Pulse.CapacityBridge
open C19Pulse.QuarterCell
open C19Pulse.ScaledCarrier

/-- Current carrier radius at the quadratic scale. -/
def r (t : ℝ) (q : Orbit) := radius (t ^ 2) q.y

/-- Two-layer quarter-turn carrier built from the rescaled orbit. -/
def packet (t : ℝ) (q : Orbit) := layers phase (t ^ 2) (lift t q)

end
end C19Pulse.LiveResponse
