/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-! # Two complex fields, the axial C19 update and material sampling -/

@[expose] public section

namespace C19Pulse.V37Substrate
noncomputable section
open BigOperators

abbrev C3 := Fin 3 → ℂ

def chi0 : ℝ := 19

structure State (Site : Type) where
  psi : Site → C3
  chi : Site → C3

def density (v : C3) : ℝ :=
  ∑ component, Complex.normSq (v component)

def difference (u v : C3) : C3 :=
  fun component ↦ v component - u component

abbrev C19Neighbor := Fin 18

def c19Coord (axis : Fin 3) (neighbor : C19Neighbor) : ℤ :=
  match neighbor.val, axis.val with
  | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1
  | 4, 2 => 1 | 5, 2 => -1
  | 6, 0 => -1 | 6, 1 => -1
  | 7, 0 => -1 | 7, 1 => 1
  | 8, 0 => 1 | 8, 1 => -1
  | 9, 0 => 1 | 9, 1 => 1
  | 10, 0 => -1 | 10, 2 => -1
  | 11, 0 => -1 | 11, 2 => 1
  | 12, 0 => 1 | 12, 2 => -1
  | 13, 0 => 1 | 13, 2 => 1
  | 14, 1 => -1 | 14, 2 => -1
  | 15, 1 => -1 | 15, 2 => 1
  | 16, 1 => 1 | 16, 2 => -1
  | 17, 1 => 1 | 17, 2 => 1
  | _, _ => 0

def c19Weight (neighbor : C19Neighbor) : ℝ :=
  if neighbor.val < 6 then 2 else 1

def c19Reverse (neighbor : C19Neighbor) : C19Neighbor :=
  ⟨match neighbor.val with
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
    | 6 => 9 | 7 => 8 | 8 => 7 | 9 => 6
    | 10 => 13 | 11 => 12 | 12 => 11 | 13 => 10
    | 14 => 17 | 15 => 16 | 16 => 15 | _ => 14,
    by
      have h := neighbor.isLt
      interval_cases neighbor.val <;> decide⟩

theorem c19_reverse_coord (axis : Fin 3) (neighbor : C19Neighbor) :
    c19Coord axis (c19Reverse neighbor) = -c19Coord axis neighbor := by
  fin_cases axis <;> fin_cases neighbor <;> rfl

structure C19Lattice (Site : Type) where
  neighbor : Site → C19Neighbor → Site
  neighbor_reverse : ∀ site direction,
    neighbor (neighbor site direction) (c19Reverse direction) = site
end
end C19Pulse.V37Substrate

namespace C19Pulse.EnergyTransfer
open C19Pulse.V37Substrate
noncomputable section

def c3Add (u v : C3) : C3 := fun component ↦ u component + v component

def realPair (u v : C3) : ℝ :=
  ∑ component, (starRingEnd ℂ (u component) * v component).re

/-- Outward power current assigned to the direct chi spring from endpoint i
to endpoint j. -/
def chiBondCurrent (weight : ℝ) (chiI chiJ chiDotI chiDotJ : C3) : ℝ :=
  -weight * realPair (difference chiI chiJ) (c3Add chiDotI chiDotJ)
end
end C19Pulse.EnergyTransfer

namespace C19Pulse.BlochCarrierReduction
open C19Pulse.V37Substrate
noncomputable section

def standardCross (u v : C3) : C3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | _ => u 0 * v 1 - u 1 * v 0

def c3Conj (u : C3) : C3 :=
  fun component ↦ starRingEnd ℂ (u component)

/-- Directed C19 neighbor-difference response of a native C3 field. -/
def c19Response {Site : Type} (geometry : C19Lattice Site)
    (field : Site → C3) (site : Site) : C3 :=
  fun component ↦ ∑ direction : C19Neighbor,
    (c19Weight direction : ℂ) *
      (field site component - field (geometry.neighbor site direction) component)

def crossAreaField {Site : Type} (state : State Site) : Site → C3 :=
  fun site ↦ standardCross (state.chi site) (state.psi site)

def areaResponse {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  c19Response geometry (crossAreaField state) site

def chiSpringResponse {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  c19Response geometry state.chi site

def localS {Site : Type} (state : State Site) (site : Site) : ℝ :=
  density (state.psi site) + density (state.chi site)

def radialCoefficient {Site : Type} (state : State Site) (site : Site) : ℝ :=
  3 * (density (state.chi site) - chi0 ^ 2) ^ 5 / chi0 ^ 8

/-- Canonical compact Psi acceleration, including the reciprocal directed-area
factor of two. -/
def psiAcceleration {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  fun component ↦
    -(localS state site : ℂ) * state.psi site component -
      ((2 / chi0 ^ 2 : ℝ) : ℂ) *
        standardCross (areaResponse geometry state site)
          (c3Conj (state.chi site)) component

/-- Canonical compact chi acceleration, including the sixth-power well,
reciprocal area response, and direct full-vector C19 spring. -/
def chiAcceleration {Site : Type} (geometry : C19Lattice Site)
    (state : State Site) (site : Site) : C3 :=
  fun component ↦
    -((density (state.psi site) + radialCoefficient state site : ℝ) : ℂ) *
        state.chi site component -
      ((2 / chi0 ^ 2 : ℝ) : ℂ) *
        standardCross (c3Conj (state.psi site))
          (areaResponse geometry state site) component -
      (2 : ℂ) * chiSpringResponse geometry state site component
end
end C19Pulse.BlochCarrierReduction

namespace C19Pulse.PopulationBound
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.EnergyTransfer
noncomputable section
variable {S : Type}

def stepVector (prev now force : C3) (dt : ℝ) : C3 :=
  fun j ↦ 2*now j - prev j + (dt : ℂ)^2 * force j
end
end C19Pulse.PopulationBound

namespace C19Pulse.SpatialRelease
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.PopulationBound
open Filter Topology
noncomputable section
variable {S : Type}

def push (g : C19Lattice S) (dt : ℝ) (old q : State S) : State S where
  psi i := stepVector (old.psi i) (q.psi i) (psiAcceleration g q i) dt
  chi i := stepVector (old.chi i) (q.chi i) (chiAcceleration g q i) dt
end
end C19Pulse.SpatialRelease

namespace C19Pulse.Clump
open C19Pulse.V37Substrate C19Pulse.EnergyTransfer
open C19Pulse.PopulationBound
open C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease
noncomputable section
variable {S : Type} [Fintype S]

def Free (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S) :=
  ∀ n, x (n+1) = ((x n).2, push g dt (x n).1 (x n).2)
end
end C19Pulse.Clump

namespace C19Pulse.Station
open C19Pulse.V37Substrate
open C19Pulse.SpatialRelease
open C19Pulse.BlochCarrierReduction
open Filter Topology
noncomputable section
open C19Pulse.PopulationBound
open C19Pulse.EnergyTransfer
open Complex (normSq)

/-- Local beat between the populated Psi axis and a counter-rotating component. -/
def beat (a : C3) := a 1 * star (a 0)
def helix (b : C3) : ℂ := (b 1).re + Complex.I * (b 2).re
def optical (b : C3) : C3 := fun j ↦ if j = 0 then 0 else b j
def delta (a b : ℂ) := Complex.arg (star a * b)

/-- Spring-channel balance on a single centered time link. The two velocity
    arguments are centered displacements per update, before clock conversion. -/
def half (a b : C3) : C3 := fun j ↦ (b j - a j)/2
end
end C19Pulse.Station

namespace C19Pulse.Station
open C19Pulse.V37Substrate
open C19Pulse.SpatialRelease
open C19Pulse.BlochCarrierReduction
open Filter Topology
noncomputable section
open C19Pulse.PopulationBound
open C19Pulse.EnergyTransfer
open Complex (normSq)
variable {S : Type}

def read (q : State S) (i : S) := optical (q.chi i)

def localPower (g : C19Lattice S) (o q n : State S) (i : S) (d : C19Neighbor) :=
  let v := fun k ↦ half (read o k) (read n k)
  chiBondCurrent (c19Weight d) (read q i) (read q (g.neighbor i d)) (v i) (v (g.neighbor i d))
end
end C19Pulse.Station

namespace C19Pulse.Station
open C19Pulse.V37Substrate
open C19Pulse.SpatialRelease
open C19Pulse.BlochCarrierReduction
open Filter Topology
noncomputable section
open C19Pulse.PopulationBound
open C19Pulse.EnergyTransfer
open Complex (normSq)

/-- Ordered local readings only. The receiver neither knows the lattice time
    nor the distance to any emitter. Signs select the declared helicity. -/
structure Sample where
  clock : ℝ
  line : ℝ
  energy : ℝ
variable {S : Type}

def sample (g : C19Lattice S) (i : S) (o q n : State S) : Sample where
  clock := delta (beat (q.psi i)) (beat (n.psi i))
  line := delta (helix (n.chi i)) (helix (q.chi i))
  energy := ∑ d, if c19Coord 0 d = 1 then localPower g o q n i d else 0

def record (g : C19Lattice S) (i : S) (x : ℕ → State S × State S) (n : ℕ) :=
  sample g i (x n).1 (x n).2 (x (n+1)).2

def collect (r : ℕ → Sample) (a b : ℕ) : Sample where
  clock := ∑ n ∈ Finset.Ico a b, (r n).clock
  line := ∑ n ∈ Finset.Ico a b, (r n).line
  energy := ∑ n ∈ Finset.Ico a b, (r n).energy

def valid (a : Sample) := 0 < a.clock ∧ 0 < a.line ∧ 0 < a.energy

def frequency (a : Sample) := a.line/a.clock

def redshift (a b : Sample) := frequency a / frequency b - 1
end
end C19Pulse.Station

namespace C19Pulse.Line
open C19Pulse.V37Substrate
open C19Pulse.SpatialRelease
open C19Pulse.BlochCarrierReduction
open Filter Topology
noncomputable section
open C19Pulse.PopulationBound
open C19Pulse.EnergyTransfer
open Complex (normSq)

/-- Exact axial symmetry reduction of the C19 bond sum, with all
    transverse shifts retained. Integer x permits arbitrary pitch. -/
def axial : C19Lattice ℤ where
  neighbor i d := i + c19Coord 0 d
  neighbor_reverse i d := by simp [c19_reverse_coord]
end
end C19Pulse.Line

namespace C19Pulse.Station
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.PopulationBound C19Pulse.SpatialRelease
noncomputable section
variable {S : Type}

def loadTerm (q : State S) (i : S) :=
  density (q.psi i) + radialCoefficient q i

theorem phaseSlope (z : ℂ) (h : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  obtain ⟨a,b⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg,Real.arctan_tan a b]
end
end C19Pulse.Station

namespace C19Pulse.Line.Enclose.Rules
open C19Pulse.V37Substrate C19Pulse.SpatialRelease
open Set
noncomputable section
open C19Pulse.BlochCarrierReduction

open C19Pulse.Station

def deficit (ref obs : Sample) := 1 - frequency obs / frequency ref
end
end C19Pulse.Line.Enclose.Rules

namespace C19Pulse.Station
open C19Pulse.Line C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.PopulationBound C19Pulse.SpatialRelease
noncomputable section

abbrev WaveHistory := ℕ → State ℤ × State ℤ

theorem axialStencil (q : State ℤ) (i : ℤ) (j : Fin 3) :
    chiSpringResponse axial q i j =
    -6 * (q.chi (i+1) j - 2*q.chi i j + q.chi (i-1) j) := by
  norm_num [chiSpringResponse,c19Response,axial,c19Coord,c19Weight,Fin.sum_univ_succ,sub_eq_add_neg]
  ring
end
end C19Pulse.Station

namespace C19Pulse.Station.CircularSector
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.PopulationBound C19Pulse.SpatialRelease C19Pulse.Line
noncomputable section

def vec (a z : ℂ) : C3 := ![a,z,-Complex.I*z]
structure Amplitudes where
  a : ℤ → ℂ
  b : ℤ → ℂ
  r : ℤ → ℂ
  z : ℤ → ℂ

def fields (q : Amplitudes) : State ℤ :=
  ⟨fun i ↦ vec (q.a i) (q.b i),fun i ↦ vec (q.r i) (q.z i)⟩
def det (q : Amplitudes) (i : ℤ) := q.r i*q.b i - q.z i*q.a i
def bond (f : ℤ → ℂ) (i : ℤ) := -6 * (f (i+1)-2*f i+f (i-1))
def strength : ℂ := ((2 / chi0^2 : ℝ) : ℂ)

theorem readout (a z : ℂ) :
    helix (vec a z) = z ∧ beat (vec a z) = z * star a := by
  refine ⟨?_,rfl⟩
  apply Complex.ext <;> simp [helix,vec,Complex.mul_re,Complex.mul_im]

theorem response (q : Amplitudes) (i : ℤ) :
    areaResponse axial (fields q) i =
      ![0,Complex.I*bond (det q) i,bond (det q) i] := by
  let w : State ℤ := ⟨fun _ ↦ 0, crossAreaField (fields q)⟩
  funext j
  change chiSpringResponse axial w i j = _
  rw [axialStencil]
  fin_cases j <;> simp [w,crossAreaField,standardCross,fields,vec,det,bond] <;> ring

def advance (dt : ℝ) (u v acc : ℂ) := 2*v-u+(dt : ℂ)^2 * acc
def next (dt : ℝ) (o q : Amplitudes) : Amplitudes where
  a i := advance dt (o.a i) (q.a i)
    (-(localS (fields q) i : ℂ)*q.a i + 2*strength*bond (det q) i*star (q.z i))
  b i := advance dt (o.b i) (q.b i)
    (-(localS (fields q) i : ℂ)*q.b i - strength*bond (det q) i*star (q.r i))
  r i := advance dt (o.r i) (q.r i)
    (-(loadTerm (fields q) i : ℂ)*q.r i - 2*strength*bond (det q) i*star (q.b i) -
      2*bond q.r i)
  z i := advance dt (o.z i) (q.z i)
    (-(loadTerm (fields q) i : ℂ)*q.z i + strength*bond (det q) i*star (q.a i) -
      2*bond q.z i)

theorem closed (dt : ℝ) (o q : Amplitudes) :
    push axial dt (fields o) (fields q) = fields (next dt o q) := by
  have extState {x y : State ℤ} (hp : x.psi = y.psi) (hc : x.chi = y.chi) : x = y := by
    cases x; cases y; simp_all only
  apply extState
  · funext i j
    simp only [push,stepVector,psiAcceleration,response]
    fin_cases j <;>
      simp [standardCross,c3Conj,fields,vec,next,advance,strength] <;>
      ring_nf <;> simp [Complex.I_sq]
    ring_nf
    simp
  · funext i j
    simp only [push,stepVector,chiAcceleration,response,axialStencil]
    fin_cases j <;>
      simp [standardCross,c3Conj,fields,vec,next,advance,strength,loadTerm,bond] <;>
      ring_nf <;> simp [Complex.I_sq]
    ring_nf
    simp
end
end C19Pulse.Station.CircularSector

namespace C19Pulse.Station.CircularSector.Rising
open C19Pulse.V37Substrate C19Pulse.BlochCarrierReduction
open C19Pulse.SpatialRelease C19Pulse.Line C19Pulse.EnergyTransfer
noncomputable section

theorem densityVec (r z : ℂ) :
    density (vec r z) = Complex.normSq r + 2*Complex.normSq z := by
  simp [density,vec,Fin.sum_univ_succ,map_mul]
  ring
end
end C19Pulse.Station.CircularSector.Rising
