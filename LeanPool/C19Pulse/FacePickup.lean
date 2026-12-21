/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.C19Pulse.PulsePickup
public import LeanPool.C19Pulse.FaceSupport

/-! # Compatibility of a quarter-phase current and a material pickup -/

@[expose] public section

namespace C19Pulse.Station.FacePickup
open C19Pulse.V37Substrate C19Pulse.QuarterCell
open C19Pulse.BlochCarrierReduction C19Pulse.PsiPhaseCurrent
open C19Pulse.PopulationBound C19Pulse.SpatialRelease
open C19Pulse.TransportSplit C19Pulse.FaceFamily
open CircularSector CircularSector.Pulse
noncomputable section

theorem blankImpossible {q : State Site} (h : faces q) (i : Site) :
    crossAreaField q (grid.neighbor i 0) ≠ 0 := by
  have k := h.1 i 0 0 (by decide) (by rfl)
  intro b
  rw [b] at k
  simp [phaseInflow,imagPair] at k

theorem needsMatter {q : State Site} (h : faces q) (i : Site) :
    q.psi (grid.neighbor i 0) ≠ 0 := by
  intro b
  apply blankImpossible h i
  funext j
  fin_cases j <;> simp [crossAreaField,b,standardCross]

theorem needsChi {q : State Site} (h : faces q) (i : Site) :
    q.chi (grid.neighbor i 0) ≠ 0 := by
  intro b
  apply blankImpossible h i
  funext j
  fin_cases j <;> simp [crossAreaField,b,standardCross]

/-- Even a local copy of the original pulse head conflicts with forward flow. -/
theorem noHead {q : State Site} (h : faces q) (i : Site) {P : Block} {j : ℤ}
    {T : ℂ} {p : ℝ} (v : Head P j T p)
    (a : q.psi (grid.neighbor i 0) = (fields P.2).psi (j + 1))
    (b : q.chi (grid.neighbor i 0) = (fields P.2).chi (j + 1)) : False := by
  have zero := v.right
  unfold det at zero
  apply blankImpossible h i
  unfold crossAreaField
  rw [a,b]
  funext k
  let z := P.2.z (j + 1)
  let r := P.2.r (j + 1)
  let x := P.2.a (j + 1)
  let y := P.2.b (j + 1)
  fin_cases k
  · change z * (-Complex.I * y) - (-Complex.I * z) * y = 0
    ring
  · change -Complex.I * z * x - r * (-Complex.I * y) = 0
    change r * y - z * x = 0 at zero
    linear_combination Complex.I * zero
  · exact zero

/-- Raw material input positions of the same V1 pickup on the periodic lattice. -/
def pickup (q n : State Site) (i : Site) :=
  Pickup.meter (q.psi i 0) (n.psi i 0) (n.psi i 1)
    ((push grid dt q n).psi (grid.neighbor i 0) 0)

/-- On the original face-only carrier neither the clock nor the denominator is active. -/
theorem original (t : ℝ) (q : SlowRelease.Orbit) (i : Site) :
    let n := (LiveResponse.packet t q).2
    n.psi i 0 = 0 ∧ beat (n.psi i) = 0 ∧ helix (n.chi i) = 0 ∧
      ∀ o, pickup o n i = 0 := by
  have e : (LiveResponse.packet t q).2 =
      PreparedSplit.init (LiveResponse.r t q) 0 (ScaledCarrier.lift t q).z :=
    PreparedSplit.identify _ _
  dsimp only
  rw [e]
  simp [PreparedSplit.init,beat,helix,pickup,Pickup.meter]

/-- X carries the circular chi wave. Y and Z supply the transverse material phase.
The product is the original quarter turn on each of the three axes. -/
def X (i : Site) := root (i 0)

/-- Product of the two transverse quarter-turn phases. -/
def YZ (i : Site) := root (i 1) * root (i 2)

/-- Three-amplitude state with separate axial and transverse phase factors. -/
def wave (a b z : ℂ) : State Site where
  psi i := vec (a * YZ i) (b * YZ i)
  chi i := vec 0 (z * X i)

theorem xy (i : Site) : X i * YZ i = QuarterCell.phase i := by
  simp only [X,YZ,QuarterCell.phase,mul_assoc]

theorem areaWave (a b z : ℂ) (i : Site) :
    crossAreaField (wave a b z) i =
      vec 0 (-Complex.I * z * a * QuarterCell.phase i) := by
  rw [← xy]
  funext j
  fin_cases j <;> simp [crossAreaField,standardCross,wave,vec] <;>
    ring_nf
  simp [Complex.I_sq]

theorem hop (a b z : ℂ) (i : Site) (d : C19Neighbor) :
    crossAreaField (wave a b z) (grid.neighbor i d) =
      fun j => quarter d * crossAreaField (wave a b z) i j := by
  funext j
  rw [areaWave,areaWave,hopping]
  fin_cases j <;> simp [vec] <;> ring

theorem flowing {a b z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    faces (wave a b z) := by
  constructor
  · intro i axis d hd h
    rw [hop]
    apply quarter_face_positive axis d hd h
    rw [areaWave,Rising.densityVec]
    have az := Complex.normSq_pos.mpr ha
    have zz := Complex.normSq_pos.mpr hz
    have hI : 0 < Complex.normSq (-Complex.I) :=
      Complex.normSq_pos.mpr (neg_ne_zero.mpr Complex.I_ne_zero)
    simp only [map_mul,map_zero,QuarterCell.unit]
    positivity
  · intro i d hd
    rw [hop]
    exact quarter_edge_zero d hd _

theorem responseWave (a b z : ℂ) (i : Site) (j : Fin 3) :
    areaResponse grid (wave a b z) i j =
      24 * crossAreaField (wave a b z) i j := by
  rw [areaResponse,c19Response,← quarter_symbol,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [hop]
  ring

theorem xNorm (i : Site) : Complex.normSq (X i) = 1 := root_norm _
theorem yzNorm (i : Site) : Complex.normSq (YZ i) = 1 := by
  rw [YZ,map_mul,root_norm,root_norm,mul_one]

theorem xHop (i : Site) (d : C19Neighbor) :
    X (grid.neighbor i d) = TransportSplit.turn (c19Coord 0 d) * X i := by
  change root (i 0 + (c19Coord 0 d : ZMod 4)) = _ * root (i 0)
  have h : c19Coord 0 d = 0 ∨ c19Coord 0 d = 1 ∨ c19Coord 0 d = -1 := by
    fin_cases d <;> decide
  rcases h with h|h|h <;> simp [h,TransportSplit.turn,forward,backward]

theorem springWave (a b z : ℂ) (i : Site) (j : Fin 3) :
    chiSpringResponse grid (wave a b z) i j = 12 * (wave a b z).chi i j := by
  have w : (∑ d : C19Neighbor,
      (c19Weight d : ℂ) * (1 - TransportSplit.turn (c19Coord 0 d))) = 12 := by
    norm_num [TransportSplit.sumDirections,c19Weight,c19Coord,TransportSplit.turn]
    ring
  rw [chiSpringResponse,c19Response,← w,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  fin_cases j <;> simp [wave,vec,xHop] <;> ring

theorem chiDensity (a b z : ℂ) (i : Site) :
    density ((wave a b z).chi i) = 2 * Complex.normSq z := by
  simp [wave,Rising.densityVec,map_mul,xNorm]

theorem psiDensity (a b z : ℂ) (i : Site) :
    density ((wave a b z).psi i) = Complex.normSq a + 2 * Complex.normSq b := by
  simp [wave,Rising.densityVec,map_mul,yzNorm]

/-- The area force on matter sees the squared transverse magnitude. -/
theorem materialForce (a b z : ℂ) (i : Site) :
    psiAcceleration grid (wave a b z) i 0 =
      -((Complex.normSq a + 2 * Complex.normSq b + 2 * Complex.normSq z : ℝ) : ℂ) * (a * YZ i)
      - ((2 / chi0 ^ 2 : ℝ) : ℂ) * (48 * Complex.normSq z * (a * YZ i)) := by
  have h : z * X i * starRingEnd ℂ (z * X i) = (Complex.normSq z : ℂ) := by
    rw [mul_comm,← Complex.normSq_eq_conj_mul_self,map_mul,xNorm,mul_one]
  simp only [psiAcceleration,localS,chiDensity,psiDensity,standardCross,responseWave,
    areaWave,← xy,c3Conj]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_add_rev, wave,
    vec, neg_mul, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_pow,
    mul_neg, neg_neg, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul, Complex.conj_I,
    sub_right_inj, mul_eq_mul_left_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq,
    not_false_eq_true, pow_eq_zero_iff, Complex.ofReal_eq_zero, false_or]
  simp only [map_mul] at h
  rw [← h]
  ring_nf
  simp [Complex.I_sq]

theorem samePickup (q : State Site) (a b z w : ℂ)
    (hz : Complex.normSq z = Complex.normSq w) (i : Site) :
    pickup q (wave a b z) i = pickup q (wave a b w) i := by
  simp only [pickup,push,stepVector,materialForce,hz]
  rfl

/-- Scalar contribution of matter and the radial restoring term to the chi update. -/
def load (a b z : ℂ) : ℝ :=
  Complex.normSq a + 2*Complex.normSq b + 3*(2*Complex.normSq z-chi0^2)^5/chi0^8 +
    48/chi0^2 * Complex.normSq a + 24

theorem transverseForce (a b z : ℂ) (i : Site) (j : Fin 3) (hj : j ≠ 0) :
    chiAcceleration grid (wave a b z) i j =
      -(load a b z : ℂ) * (wave a b z).chi i j := by
  have h : a * YZ i * starRingEnd ℂ (a * YZ i) = (Complex.normSq a : ℂ) := by
    rw [mul_comm,← Complex.normSq_eq_conj_mul_self,map_mul,yzNorm,mul_one]
  simp only [chiAcceleration,radialCoefficient,chiDensity,psiDensity,standardCross,responseWave,
    areaWave,← xy,c3Conj,springWave]
  unfold load
  push_cast
  rw [← h]
  fin_cases j
  · exact (hj rfl).elim
  all_goals
    simp [wave,vec,chi0]
    ring_nf
  simp [Complex.I_sq]
  ring

end
end C19Pulse.Station.FacePickup
