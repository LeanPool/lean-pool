/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
573bd07e667a9b61157881c2e2610c24422ef98c.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Gauge.Projected
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy

/-! # Native projected holonomy compared with the independent Tau Ceti definition -/

@[expose] public section
noncomputable section
namespace LeanGauge.TauCetiHolonomy
open LeanDirac Quaternion Metric
open scoped ComplexConjugate

/-- Reversing the ordered pair conjugates the actual quaternion overlap. -/
theorem overlap_reverse (p q : Q) : overlap q p = conj (overlap p q) := by
  have hr (x : Q) : readK (star x) = conj (readK x) := by
    apply Complex.ext <;> simp [readK]
  calc
    overlap q p = readK (star (star p * q)) := by simp [overlap, star_mul]
    _ = conj (overlap p q) := hr _

theorem projected_reverse (p q : Q) : projected q p = conj (projected p q) := by
  simp only [projected, phaseOf, overlap_reverse p q, Complex.norm_conj, map_div₀,
    Complex.conj_ofReal]

/-- Only nonzero native overlaps give links in Mathlib's independent unit circle. -/
def circleLink (p q : Q) (h : overlap p q ≠ 0) : Circle :=
  ⟨projected p q, mem_sphere_zero_iff_norm.mpr (unit_projected h)⟩

@[simp] theorem coe_circleLink (p q : Q) (h : overlap p q ≠ 0) :
    (circleLink p q h : ℂ) = projected p q := rfl

/-- Native nondegenerate directed links form an independent Tau Ceti graph cochain.
The graph and frame assignment are supplied; zero overlaps never acquire a phase. -/
def nativeCochain {V : Type*} (G : SimpleGraph V) (f : V → Q)
    (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0) : G.oneCochains Circle :=
  ⟨fun d => circleLink (f d.fst) (f d.snd) (h d), by
    apply SimpleGraph.mem_oneCochains_iff.mpr
    intro d
    apply Circle.ext
    change projected (f d.snd) (f d.fst) =
      (((circleLink (f d.fst) (f d.snd) (h d))⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv_eq_conj, coe_circleLink, projected_reverse]⟩

@[simp] theorem coe_nativeCochain {V : Type*} (G : SimpleGraph V) (f : V → Q)
    (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0) (d : G.Dart) :
    ((nativeCochain G f h : G.Dart → Circle) d : ℂ) = projected (f d.fst) (f d.snd) := rfl

/-- The subgroup of right frame phases is read into the same independent Circle. -/
def phaseCircle (u : Q) (hu : Phase u) : Circle :=
  ⟨readK u, mem_sphere_zero_iff_norm.mpr (phase_norm hu)⟩

@[simp] theorem coe_phaseCircle (u : Q) (hu : Phase u) :
    (phaseCircle u hu : ℂ) = readK u := rfl

theorem rotated_nonzero {V : Type*} (G : SimpleGraph V) (f u : V → Q)
    (hu : ∀ v, Phase (u v)) (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0) :
    ∀ d : G.Dart, overlap (f d.fst * u d.fst) (f d.snd * u d.snd) ≠ 0 := by
  intro d hz
  have hcov := projected_covariant (f d.fst) (f d.snd) (u d.fst) (u d.snd)
    (hu d.fst) (hu d.snd)
  have he : projected (f d.fst * u d.fst) (f d.snd * u d.snd) = 0 := by
    simp [projected, phaseOf, hz]
  have hn := congrArg norm (he.symm.trans hcov)
  simp [phase_norm (hu d.fst), phase_norm (hu d.snd), unit_projected (h d)] at hn

/-- A native right phase change changes the projected cochain by Tau Ceti's
actual vertex coboundary, on the same graph and nonzero-overlap domain. -/
theorem native_phase_coboundary {V : Type*} (G : SimpleGraph V) (f u : V → Q)
    (hu : ∀ v, Phase (u v)) (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0) :
    nativeCochain G (fun v => f v * u v) (rotated_nonzero G f u hu h) =
      nativeCochain G f h * G.coboundary Circle (fun v => phaseCircle (u v) (hu v)) := by
  apply Subtype.ext
  funext d
  rw [Subgroup.coe_mul, Pi.mul_apply, SimpleGraph.coboundary_apply]
  apply Circle.ext
  simp only [coe_nativeCochain, Circle.coe_mul, div_eq_mul_inv, Circle.coe_inv_eq_conj,
    coe_phaseCircle]
  rw [projected_covariant _ _ _ _ (hu d.fst) (hu d.snd)]
  ring

/-- The independent graph cohomology class is unchanged by native frame phases. -/
theorem native_phase_class_invariant {V : Type*} (G : SimpleGraph V) (f u : V → Q)
    (hu : ∀ v, Phase (u v)) (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0) :
    SimpleGraph.FirstCohomology.mk G Circle
        (nativeCochain G (fun v => f v * u v) (rotated_nonzero G f u hu h)) =
      SimpleGraph.FirstCohomology.mk G Circle (nativeCochain G f h) := by
  rw [native_phase_coboundary G f u hu h, map_mul,
    SimpleGraph.FirstCohomology.mk_coboundary, mul_one]

/-- The same closed-walk holonomy is preserved, by the independent graph
cohomology classification theorem. This is projected U(1), not raw local gauge. -/
theorem native_phase_closed_holonomy {V : Type*} (G : SimpleGraph V) (f u : V → Q)
    (hu : ∀ v, Phase (u v)) (h : ∀ d : G.Dart, overlap (f d.fst) (f d.snd) ≠ 0)
    {v : V} (p : G.Walk v v) :
    p.holonomy (nativeCochain G (fun v => f v * u v) (rotated_nonzero G f u hu h)) =
      p.holonomy (nativeCochain G f h) :=
  (SimpleGraph.FirstCohomology.mk_eq_mk_iff_forall_holonomy.mp
    (native_phase_class_invariant G f u hu h)) p

/-- The native curved-square example has three nonzero projected links. -/
theorem curved_overlap_nonzero : overlap 1 pFrame ≠ 0 ∧ overlap pFrame qFrame ≠ 0 ∧
    overlap qFrame 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have c := curved_square
    simp [projected, phaseOf, h] at c
  · intro h
    have c := curved_square
    simp [projected, phaseOf, h] at c
  · intro h
    have c := curved_square
    simp [projected, phaseOf, h] at c

/-- A graph on distinct labels, admitting exactly nonzero frame overlaps. -/
def overlapGraph {V : Type*} (f : V → Q) : SimpleGraph V where
  Adj v w := v ≠ w ∧ overlap (f v) (f w) ≠ 0
  symm := ⟨fun v w h => ⟨h.1.symm, by
    intro hz
    apply h.2
    have hc := congrArg (fun z : ℂ => conj z) hz
    simpa [overlap_reverse (f v) (f w)] using hc⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The original three nonidentity links of the curved square close at its
repeated identity frame. These three labels form an actual graph walk. -/
def curvedFrame (v : Fin 3) : Q := if v = 0 then 1 else if v = 1 then pFrame else qFrame

/-- The nondegenerate overlap graph of the original curved-square frames. -/
def curvedGraph : SimpleGraph (Fin 3) := overlapGraph curvedFrame

/-- The actual nonzero projected overlap cochain on the curved graph. -/
def curvedCochain : curvedGraph.oneCochains Circle :=
  nativeCochain curvedGraph curvedFrame (fun d => d.adj.2)

theorem edge01 : curvedGraph.Adj 0 1 := by
  change (0 : Fin 3) ≠ 1 ∧ overlap (curvedFrame 0) (curvedFrame 1) ≠ 0
  exact ⟨by decide, by simpa [curvedFrame] using curved_overlap_nonzero.1⟩

theorem edge12 : curvedGraph.Adj 1 2 := by
  change (1 : Fin 3) ≠ 2 ∧ overlap (curvedFrame 1) (curvedFrame 2) ≠ 0
  exact ⟨by decide, by simpa [curvedFrame] using curved_overlap_nonzero.2.1⟩

theorem edge20 : curvedGraph.Adj 2 0 := by
  change (2 : Fin 3) ≠ 0 ∧ overlap (curvedFrame 2) (curvedFrame 0) ≠ 0
  exact ⟨by decide, by simpa [curvedFrame] using curved_overlap_nonzero.2.2⟩

/-- The three-link closed walk obtained from the original curved square. -/
def curvedWalk : curvedGraph.Walk (0 : Fin 3) 0 :=
  .cons edge01 (.cons edge12 (.cons edge20 .nil))

/-- Tau Ceti's independent holonomy does not equal the identity on the
concrete curved native cycle, using the original projected-square theorem. -/
theorem curved_holonomy_nonidentity : curvedWalk.holonomy curvedCochain ≠ 1 := by
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [curvedWalk, SimpleGraph.Walk.holonomy_cons, SimpleGraph.Walk.holonomy_nil,
    mul_one, Circle.coe_mul, Circle.coe_one, curvedCochain, coe_nativeCochain] at hc
  have he : projected 1 pFrame * projected pFrame qFrame * projected qFrame 1 = 1 := by
    simpa [curvedFrame, mul_assoc] using hc
  have hi : projected 1 1 = 1 := by
    have hh : overlap 1 1 = 1 := by apply Complex.ext <;> norm_num [overlap, readK]
    simp [projected, phaseOf, hh]
  have c := curved_square
  rw [hi, mul_one, he] at c
  norm_num at c

/-- The concrete native projected cochain has a nontrivial external H1 class.
It cannot be a vertex coboundary, regardless of the choice of site phases. -/
theorem curved_class_nontrivial :
    SimpleGraph.FirstCohomology.mk curvedGraph Circle curvedCochain ≠ 1 := by
  intro h
  exact curved_holonomy_nonidentity
    ((SimpleGraph.FirstCohomology.mk_eq_one_iff_forall_holonomy.mp h) curvedWalk)

end LeanGauge.TauCetiHolonomy
