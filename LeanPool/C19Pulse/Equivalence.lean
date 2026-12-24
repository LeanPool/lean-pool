/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanDarkEnergyDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Core.Stationarity
public import LeanPool.C19Pulse.Fields
public import LeanPool.C19Pulse.ActionSupport

/-! The V1 action and update in their original basis. The provider uses
a distinct State structure. No restriction on the test fields is imposed. -/

@[expose] public section

namespace C19Pulse.ActionBridge
noncomputable section
open V37Substrate BlochCarrierReduction SpatialRelease PopulationBound
open LeanDirac (c3RealPair)
open EnergyTransfer (reverseEdgeEquiv reverseEdge)
variable {S : Type}

/-- Interpret the two pulse profiles as a state of the shared action. -/
def core (q : State S) : LeanEinstein.V37Substrate.State S := ⟨q.psi, q.chi⟩

/-- Retain the neighbor map and its reversal proof in shared coordinates. -/
def geom (g : C19Lattice S) : LeanEinstein.V37Substrate.C19Lattice S :=
  ⟨g.neighbor,g.neighbor_reverse⟩

/-- Finite-difference velocities between adjacent layers. -/
def vel (h : ℝ) (x y : State S) : Velocity S :=
  ⟨fun i j => (y.psi i j - x.psi i j) / (h:ℂ),
   fun i j => (y.chi i j - x.chi i j) / (h:ℂ)⟩

/-- Two consecutive action contributions with a common middle layer. -/
def two [Fintype S] (g : C19Lattice S) (h : ℝ) (p q r : State S) :=
  h * action g p (vel h p q) + h * action g q (vel h q r)

theorem sameAction [Fintype S] (g : C19Lattice S) (h : ℝ) (p q r : State S) :
    two g h p q r = LeanEinstein.Stage1.twoStepAction (geom g) h (core p) (core q) (core r) := by
  rfl

/-- Affine variation of one field by a real parameter. -/
def line (x u : S → C3) (t : ℝ) : S → C3 := fun i j => x i j + (t : ℂ) * u i j

/-- Vanishing first derivatives in both middle-layer fields for every test profile. -/
def stationary [Fintype S] (g : C19Lattice S) (h : ℝ) (p q r : State S) :=
  ∀ u : S → C3,
    HasDerivAt (fun t => two g h p ⟨line q.psi u t, q.chi⟩ r) 0 0 ∧
    HasDerivAt (fun t => two g h p ⟨q.psi, line q.chi u t⟩ r) 0 0

theorem gather (g : C19Lattice S) (x y : S → C3) (i : S) :
    c3RealPair (c19Response g x i) (y i) =
    ∑ n, c19Weight n * c3RealPair (difference (x (g.neighbor i n)) (x i)) (y i) := by
  simp only [c3RealPair, c19Response, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro j _
  simp [difference, Complex.mul_re, Complex.mul_im]
  ring

theorem parts [Fintype S] (g : C19Lattice S) (x y : S → C3) :
    (∑ e : C19Edge S, c19Weight e.2 *
      c3RealPair (difference (x e.1) (x (g.neighbor e.1 e.2)))
        (difference (y e.1) (y (g.neighbor e.1 e.2)))) =
    ∑ i, 2 * c3RealPair (c19Response g x i) (y i) := by
  let F := fun e : C19Edge S => c19Weight e.2 *
    c3RealPair (difference (x (g.neighbor e.1 e.2)) (x e.1)) (y e.1)
  have split (e : C19Edge S) :
      c19Weight e.2 * c3RealPair (difference (x e.1) (x (g.neighbor e.1 e.2)))
        (difference (y e.1) (y (g.neighbor e.1 e.2))) = F e + F (reverseEdgeEquiv g e) := by
    rcases e with ⟨i,n⟩
    simp only [F, reverseEdgeEquiv, Equiv.coe_fn_mk, reverseEdge, g.neighbor_reverse,
      GeometryAudit.c19_reverse_weight, c3RealPair, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [difference, Complex.mul_re]
    ring
  simp_rw [split]
  rw [Finset.sum_add_distrib, Equiv.sum_comp (reverseEdgeEquiv g) F, ← two_mul,
    Fintype.sum_prod_type, Finset.mul_sum]
  simp only [F,gather]

/-- Local exterior area of the two fields. -/
def W (q : State S) (i : S) := wedge (q.chi i) (q.psi i)

/-- First variation of the exterior area in a joint field direction. -/
def D (q d : State S) (i : S) :=
  Stage1Native.c3Add (wedge (d.chi i) (q.psi i)) (wedge (q.chi i) (d.psi i))

theorem areaParts [Fintype S] (g : C19Lattice S) (q d : State S) :
    (∑ e : C19Edge S, Stage1Native.exteriorAreaBondFirstVariation chi0
      (core q) (core d) (Stage1Native.c19Bond (geom g) e)) =
    ∑ i, (2 / chi0 ^ 2) * c3RealPair (c19Response g (W q) i) (D q d i) := by
  have eq := congrArg (fun z : ℝ => z / chi0^2) (parts g (W q) (D q d))
  simp only [Finset.sum_div, mul_div_right_comm] at eq
  exact eq

theorem hodge (g : C19Lattice S) (q : State S) (i : S) :
    hodgeArea (c19Response g (W q) i) = areaResponse g q i := by
  funext j
  fin_cases j
  · rfl
  · change -(∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (W q i 1 - W q (g.neighbor i d) 1)) = _
    unfold areaResponse c19Response
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    change -(_ * (W q i 1 - W q (g.neighbor i d) 1)) =
      (c19Weight d : ℂ) * (crossAreaField q i 1 - crossAreaField q (g.neighbor i d) 1)
    simp only [crossAreaField, W, wedge, standardCross]
    ring
  · rfl

theorem triple (c p u v w : C3) :
    c3RealPair w (Stage1Native.c3Add (wedge v p) (wedge c u)) =
    c3RealPair (standardCross (hodgeArea w) (c3Conj c)) u +
    c3RealPair (standardCross (c3Conj p) (hodgeArea w)) v := by
  simp [c3RealPair,Stage1Native.c3Add,LeanDirac.c3Add,Fin.sum_univ_succ,wedge,
    hodgeArea,standardCross,c3Conj,Complex.mul_re,Complex.mul_im]
  ring

theorem pairP (a b : ℝ) (x y u : C3) :
    c3RealPair (fun j => -(a : ℂ) * x j - (b : ℂ) * y j) u =
      -a * c3RealPair x u - b * c3RealPair y u := by
  simp only [c3RealPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem pairC (a b : ℝ) (x y z v : C3) :
    c3RealPair (fun j => -(a : ℂ) * x j - (b : ℂ) * y j - 2 * z j) v =
      -a * c3RealPair x v - b * c3RealPair y v - 2 * c3RealPair z v := by
  simp only [c3RealPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem force [Fintype S] (g : C19Lattice S) (q d : State S) :
    -Stage1Native.potentialFirstVariation chi0 (core q) (core d) (Stage1Native.c19Bond (geom g))
      - LeanEinstein.FlatClock.variationDelta (geom g) (core q) (core d) =
    ∑ i, (c3RealPair (psiAcceleration g q i) (d.psi i) +
           c3RealPair (chiAcceleration g q i) (d.chi i)) := by
  have spring : LeanEinstein.chiSpatialKineticVariation (geom g) (core q).chi (core d).chi =
      ∑ i, 2 * c3RealPair (chiSpringResponse g q i) (d.chi i) :=
    parts g q.chi d.chi
  unfold Stage1Native.potentialFirstVariation LeanEinstein.FlatClock.variationDelta
  rw [areaParts, spring]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : c3RealPair (c19Response g (W q) i) (D q d i) =
      c3RealPair (standardCross (areaResponse g q i) (c3Conj (q.chi i))) (d.psi i) +
      c3RealPair (standardCross (c3Conj (q.psi i)) (areaResponse g q i)) (d.chi i) := by
    rw [← hodge]
    exact triple _ _ _ _ _
  rw [e]
  have hp := pairP (localS q i) (2 / chi0^2) (q.psi i)
      (standardCross (areaResponse g q i) (c3Conj (q.chi i))) (d.psi i)
  have hc := pairC (density (q.psi i) + radialCoefficient q i) (2 / chi0^2) (q.chi i)
      (standardCross (c3Conj (q.psi i)) (areaResponse g q i)) (chiSpringResponse g q i) (d.chi i)
  change c3RealPair (psiAcceleration g q i) (d.psi i) = _ at hp
  change c3RealPair (chiAcceleration g q i) (d.chi i) = _ at hc
  rw [hp, hc]
  simp only [localS,radialCoefficient,
    Stage1Native.sitePotentialFirstVariation,core]
  change -((density (q.chi i)-chi0^2+density (q.psi i))*_ +
    (density (q.chi i)+density (q.psi i))*_ + _) -
    (_ - ((density (q.chi i)-chi0^2)-3*(density (q.chi i)-chi0^2)^5/chi0^8)*_) = _
  ring

theorem separate [Fintype S] {x y : S → C3}
    (h : ∀ u : S → C3, (∑ i, c3RealPair (x i) (u i)) = ∑ i, c3RealPair (y i) (u i)) :
    x = y := by
  classical
  funext i j
  have coord (w : S → C3) (z : ℂ) :
      (∑ k, c3RealPair (w k) (if k = i then (fun l => if l = j then z else 0) else 0)) =
      (w i j * star z).re := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      unfold c3RealPair
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro k _ hk
      simp [hk,c3RealPair]
    · simp
  have obs (z : ℂ) : (x i j * star z).re = (y i j * star z).re := by
    rw [← coord x z, ← coord y z]
    exact h (fun k => if k = i then (fun l => if l = j then z else 0) else 0)
  apply Complex.ext
  · simpa using obs 1
  · simpa [Complex.mul_re] using obs Complex.I

theorem forces [Fintype S] (g : C19Lattice S) (q : State S) (u : S → C3) :
    (Stage1Native.psiEulerLagrangeForce LeanEinstein.V37Substrate.chi0 (core q)
      (Stage1Native.c19Bond (geom g)) u -
      LeanEinstein.FlatClock.variationDelta (geom g) (core q) (Stage1Native.purePsiDirection u)
      = ∑ i, c3RealPair (psiAcceleration g q i) (u i)) ∧
    (Stage1Native.chiEulerLagrangeForce LeanEinstein.V37Substrate.chi0 (core q)
      (Stage1Native.c19Bond (geom g)) u -
      LeanEinstein.FlatClock.variationDelta (geom g) (core q) (Stage1Native.pureChiDirection u)
      = ∑ i, c3RealPair (chiAcceleration g q i) (u i)) := by
  have zero (v : C3) : c3RealPair v 0 = 0 := by simp [c3RealPair]
  constructor
  · have e := force g q ⟨u,0⟩
    simp only [Pi.zero_apply, zero, add_zero] at e
    exact e
  · have e := force g q ⟨0,u⟩
    simp only [Pi.zero_apply, zero, zero_add] at e
    exact e

theorem centered {h : ℝ} (hh : h ≠ 0) (x y z f : S → C3) :
    (fun i j => (z i j - 2 * y i j + x i j) / (h : ℂ) ^ 2) = f ↔
    z = (fun i => stepVector (x i) (y i) (f i) h) := by
  have h2 : (h:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hh)
  constructor <;> intro e <;> funext i j <;> have eq := congrFun (congrFun e i) j
  · rw [div_eq_iff h2] at eq
    unfold stepVector
    linear_combination eq
  · rw [div_eq_iff h2]
    simp only [stepVector] at eq
    linear_combination eq

/-- No restriction to a mode or to probes in the occupied plane. -/
theorem stationary_iff [Fintype S] (g : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (p q r : State S) :
    stationary g h p q r ↔ r = push g h p q := by
  have ep (u : S → C3) (t : ℝ) :
      Stage1Native.stateLine (core q) (Stage1Native.purePsiDirection u) t =
        core ⟨line q.psi u t,q.chi⟩ := by
    simp [Stage1Native.stateLine,Stage1Native.purePsiDirection,core,
      Stage1Native.c3Line, LeanDirac.c3Line, Stage1Native.c3Zero]
    rfl
  have ec (u : S → C3) (t : ℝ) :
      Stage1Native.stateLine (core q) (Stage1Native.pureChiDirection u) t =
        core ⟨q.psi,line q.chi u t⟩ := by
    simp [Stage1Native.stateLine,Stage1Native.pureChiDirection,core,
      Stage1Native.c3Line, LeanDirac.c3Line, Stage1Native.c3Zero]
    rfl
  have e := LeanEinstein.Stage1.equations_of_motion (geom g) h hh (core p) (core q) (core r)
  simp only [ep,ec,← sameAction, (forces g q _).1, (forces g q _).2,
    Stage1Native.psiMomentumPair,Stage1Native.chiMomentumPair,one_mul] at e
  refine e.trans ?_
  constructor
  · intro both
    have hp := (centered hh p.psi q.psi r.psi (psiAcceleration g q)).mp
      (separate (fun u => (both u).1))
    have hc := (centered hh p.chi q.chi r.chi (chiAcceleration g q)).mp
      (separate (fun u => (both u).2))
    exact (show ∀ a b : State S, a.psi = b.psi → a.chi = b.chi → a = b by
      rintro ⟨_,_⟩ ⟨_,_⟩
      simp only [State.mk.injEq]
      exact And.intro) r (push g h p q) hp hc
  · rintro rfl u
    have hp := (centered hh p.psi q.psi (push g h p q).psi (psiAcceleration g q)).mpr rfl
    have hc := (centered hh p.chi q.chi (push g h p q).chi (chiAcceleration g q)).mpr rfl
    change (∑ i, c3RealPair ((fun i j => ((push g h p q).psi i j - 2*q.psi i j +
      p.psi i j) / (h:ℂ)^2) i) (u i)) = _ ∧
      (∑ i, c3RealPair ((fun i j => ((push g h p q).chi i j - 2*q.chi i j +
      p.chi i j) / (h:ℂ)^2) i) (u i)) = _
    rw [hp, hc]
    exact ⟨rfl,rfl⟩


/-- The middle-layer equation sees one C19 neighborhood. The three distinct
axial positions fit into a periodic cube of side three. Only the center value
of the next layer is read. Consecutive neighborhoods need not repeat. -/
abbrev Cell := PeriodicCubicSite 3

/-- Signed axial displacement represented by the three-site periodic coordinate. -/
def offset (x : Cell) : ℤ :=
  if x 0 = 0 then 0 else if x 0 = 1 then 1 else -1

theorem shifts (n : C19Neighbor) :
    offset ((periodicC19Geometry 3).neighbor 0 n) = c19Coord 0 n := by
  fin_cases n <;> decide

/-- Restriction of an axial profile to the periodic neighborhood of one site. -/
def patch (q : State ℤ) (i : ℤ) : State Cell :=
  ⟨fun x => q.psi (i + offset x), fun x => q.chi (i + offset x)⟩

theorem restrictResponse (f : ℤ → C3) (i : ℤ) :
    c19Response (periodicC19Geometry 3) (fun x => f (i + offset x)) 0 =
    c19Response Line.axial f i := by
  have hz : offset 0 = 0 := by decide
  funext j
  simp only [c19Response, shifts, hz, add_zero]
  rfl

theorem restriction (h : ℝ) (p q : State ℤ) (i : ℤ) :
    let t := push (periodicC19Geometry 3) h (patch p i) (patch q i)
    t.psi 0 = (push Line.axial h p q).psi i ∧
    t.chi 0 = (push Line.axial h p q).chi i := by
  have area : areaResponse (periodicC19Geometry 3) (patch q i) 0 =
      areaResponse Line.axial q i := restrictResponse (crossAreaField q) i
  have spring : chiSpringResponse (periodicC19Geometry 3) (patch q i) 0 =
      chiSpringResponse Line.axial q i := restrictResponse q.chi i
  have hz : offset 0 = 0 := by decide
  constructor <;> funext j <;>
    simp only [push,stepVector,psiAcceleration,chiAcceleration,area,spring] <;>
    simp only [localS,radialCoefficient,patch,hz,add_zero]

/-- Local stationarity for an unbounded configuration uses actual finite
actions. At each center the proposed next value must extend to a stationary
next layer on its finite neighborhood. No infinite sum is assumed. -/
def locallyStationary (h : ℝ) (p q r : State ℤ) :=
  ∀ i, ∃ t : State Cell,
    stationary (periodicC19Geometry 3) h (patch p i) (patch q i) t ∧
    t.psi 0 = r.psi i ∧ t.chi 0 = r.chi i

theorem axial_iff (h : ℝ) (hh : h ≠ 0) (p q r : State ℤ) :
    locallyStationary h p q r ↔ r = push Line.axial h p q := by
  constructor
  · intro hs
    have both (i : ℤ) :
        r.psi i = (push Line.axial h p q).psi i ∧ r.chi i = (push Line.axial h p q).chi i := by
      obtain ⟨t, ht, hp, hc⟩ := hs i
      rw [stationary_iff _ _ hh] at ht
      subst t
      exact ⟨hp.symm.trans (restriction h p q i).1, hc.symm.trans (restriction h p q i).2⟩
    have extState {x y : State ℤ} (a : x.psi = y.psi) (b : x.chi = y.chi) : x = y := by
      cases x; cases y; simp_all only
    exact extState (funext fun i => (both i).1) (funext fun i => (both i).2)
  · rintro rfl i
    exact ⟨_, (stationary_iff _ h hh _ _ _).mpr rfl, restriction h p q i⟩

open Station.CircularSector in
theorem populated_iff (h : ℝ) (hh : h ≠ 0) (p q : Amplitudes) (r : State ℤ) :
    locallyStationary h (fields p) (fields q) r ↔ r = fields (next h p q) := by
  rw [axial_iff _ hh, closed]

end
end C19Pulse.ActionBridge
