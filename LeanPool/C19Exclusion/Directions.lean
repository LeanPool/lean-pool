/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Born.Readout
public import LeanPool.LatticeDiracDerivation.NativeC19CliffordRoot
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-! # Cubical incidence and the obstruction for a single raise -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction C19Born

/-- An integer lattice site. -/
abbrev Site := CubicSite
/-- The two native fields on successive layers. -/
abbrev History := ℕ → C19Born.Field

/-- Both field values at one site. -/
def cell (q : C19Born.Field) (x : Site) := (q.psi x, q.chi x)

end C19Bell

namespace C19Bell.Bits
open LeanDirac C19Pauli C19Born C19Heisenberg

private def activeAxes (j : CubicalCorner) : Finset (Fin 3) :=
  ![∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}] j

private def corner (axes : Finset (Fin 3)) : CubicalCorner :=
  (if 0 ∈ axes then 4 else 0) + (if 1 ∈ axes then 2 else 0) + (if 2 ∈ axes then 1 else 0)

private theorem corner_activeAxes (j : CubicalCorner) : corner (activeAxes j) = j := by
  fin_cases j <;> decide

private theorem activeAxes_corner (axes : Finset (Fin 3)) : activeAxes (corner axes) = axes := by
  by_cases zero : 0 ∈ axes <;> by_cases one : 1 ∈ axes <;> by_cases two : 2 ∈ axes <;>
    ext i <;> fin_cases i <;> simp [corner, activeAxes, zero, one, two]

private abbrev exteriorBasis := Pi.basisFun ℂ (Fin 3)

private def coordinates (w : CubicalCell8) (axes : Finset (Fin 3)) : ℂ := w (corner axes)

private theorem coordinates_coboundary (i : Fin 3) (w : CubicalCell8) :
    coordinates (cubicalCoboundaryAxis i w) = exteriorBasis.exteriorCreation i (coordinates w) := by
  funext axes
  rw [← activeAxes_corner axes, Module.Basis.exteriorCreation_apply,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  simp only [coordinates, corner_activeAxes]
  generalize corner axes = j
  fin_cases i <;> fin_cases j <;>
    simp [activeAxes, corner, cubicalCoboundaryAxis, cubicalAxisBit, cubicalIncidenceSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalBit0, cubicalBit1, cubicalBit2,
      Finset.filter_insert, Finset.filter_singleton]

/-- The cubical incidence maps realize the canonical anticommutation
identities on the three direction bits. There is no particle index. -/
theorem relations (i k : Fin 3) (w : CubicalCell8) :
    cubicalCoboundaryAxis i (cubicalCoboundaryAxis k w) +
      cubicalCoboundaryAxis k (cubicalCoboundaryAxis i w) = 0 ∧
    cubicalBoundaryAxis i (cubicalBoundaryAxis k w) +
      cubicalBoundaryAxis k (cubicalBoundaryAxis i w) = 0 ∧
    cubicalBoundaryAxis i (cubicalCoboundaryAxis k w) +
      cubicalCoboundaryAxis k (cubicalBoundaryAxis i w) = (if i = k then w else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · funext j
    have exchange := congrFun
      (DFunLike.congr_fun
        (exteriorBasis.exteriorCreation_mul_exteriorCreation_add_swap i k) (coordinates w))
      (activeAxes j)
    simpa only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply, Pi.add_apply,
      Pi.zero_apply, ← coordinates_coboundary, coordinates, corner_activeAxes] using exchange
  all_goals
    funext j
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [cubicalCoboundaryAxis, cubicalBoundaryAxis, cubicalAxisBit,
        cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2, cubicalIncidenceSign,
        cubicalBit0, cubicalBit1, cubicalBit2]

/-- One way along an edge is nilpotent. The two-way generator instead
returns the original word after two applications. -/
theorem address (i : Fin 3) (w : CubicalCell8) :
    cubicalCoboundaryAxis i (cubicalCoboundaryAxis i w) = 0 ∧
    cubicalBoundaryAxis i (cubicalBoundaryAxis i w) = 0 ∧
    (fun j => cubicalCoboundaryAxis i w j + cubicalBoundaryAxis i w j) =
      cubicalGamma i w ∧ cubicalGamma i (cubicalGamma i w) = w := by
  obtain ⟨raise, lower, _⟩ := relations i i w
  refine ⟨?_, ?_, cubical_boundary_coboundary_axis_eq_gamma i w, cubical_gamma_square i w⟩
  · funext j
    have equality := congrFun raise j
    simp only [Pi.add_apply, Pi.zero_apply] at equality ⊢
    linear_combination equality / 2
  · funext j
    have equality := congrFun lower j
    simp only [Pi.add_apply, Pi.zero_apply] at equality ⊢
    linear_combination equality / 2

/-- Read the actual address bit by lowering and then raising.
The complex content of every selected entry survives unchanged. -/
theorem mask (i : Fin 3) (w : CubicalCell8) (j : CubicalCorner) :
    cubicalCoboundaryAxis i (cubicalBoundaryAxis i w) j =
      if cubicalAxisBit i j = 1 then w j else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [cubicalCoboundaryAxis,cubicalBoundaryAxis,cubicalAxisBit,
      cubicalFlip,cubicalFlip0,cubicalFlip1,cubicalFlip2,cubicalIncidenceSign,
      cubicalBit0,cubicalBit1,cubicalBit2]

end C19Bell.Bits

namespace C19Bell.Exchange
open LeanDirac (UniformCell2)

theorem self_neg_zero {a : ℂ} (e : a = -a) : a = 0 := by
  have z : 2 * a = 0 := (two_mul a).trans (eq_neg_iff_add_eq_zero.mp e)
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

/-- The alternating scalar on transverse coordinates. -/
def det (u v : UniformCell2) := u 0 * v 1 - u 1 * v 0

theorem repeated (u : UniformCell2) : det u u = 0 := by
  unfold det
  ring

end C19Bell.Exchange

namespace C19Bell.SpinTest
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Pauli
open LeanDirac (UniformCell2)
open scoped ComplexConjugate

/-- Conjugate spinor with the opposite axis. -/
def partner (v : UniformCell2) : UniformCell2 := ![-conj (v 1),conj (v 0)]

theorem other_axis (v : UniformCell2) :
    Angles.size (partner v) = Angles.size v ∧
    Angles.axis (partner v) =
      ⟨-(Angles.axis v).x, -(Angles.axis v).y, -(Angles.axis v).z⟩ := by
  have s : Angles.size (partner v) = Angles.size v := by
    simp [Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,partner,add_comm]
  refine ⟨s,?_⟩
  unfold Angles.axis
  unfold Angles.size at s
  rw [s]
  rw [Direction.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> simp [partner] <;> ring

theorem partner_determinant (v : UniformCell2) :
    Exchange.det v (partner v) = (Angles.size v : ℂ) := by
  simp [Exchange.det,partner,Angles.size,LeanDirac.uniformCell2Density,Fin.sum_univ_two,
      Complex.mul_conj,sub_eq_add_neg]

end C19Bell.SpinTest

namespace C19Bell.Creation
open LeanDirac C19Pauli C19Heisenberg C19Born

/-- Complex coefficients of the three cubical directions. -/
abbrev Weights := Fin 3 → ℂ

/-- Sum of the three signed one-way incidences with the given weights. -/
def raiseBits (c : Weights) (w : CubicalCell8) : CubicalCell8 :=
  fun j => ∑ i, c i * cubicalCoboundaryAxis i w j

private theorem expand (u v : Weights) (w : CubicalCell8) (a : CubicalCorner) :
    raiseBits u (raiseBits v w) a =
      ∑ i, ∑ j, u i * v j * cubicalCoboundaryAxis i (cubicalCoboundaryAxis j w) a := by
  unfold raiseBits
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : cubicalAxisBit i a = 1
  · simp only [cubicalCoboundaryAxis,e,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [cubicalCoboundaryAxis,e]

/-- The minus sign comes from the incidence relations of the cube. -/
theorem exchange (u v : Weights) (w : CubicalCell8) :
    raiseBits u (raiseBits v w) = -raiseBits v (raiseBits u w) := by
  funext a
  rw [Pi.neg_apply,expand,expand,Finset.sum_comm (f := fun i j =>
    v i * u j * cubicalCoboundaryAxis i (cubicalCoboundaryAxis j w) a),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e := congrFun (eq_neg_iff_add_eq_zero.mpr (Bits.relations i j w).1) a
  rw [e,Pi.neg_apply]
  ring

theorem axis (i : Fin 3) (w : CubicalCell8) :
    raiseBits (fun k => if k = i then 1 else 0) w = cubicalCoboundaryAxis i w := by
  funext j
  simp [raiseBits]

/-- All three single-bit entries read the same input entry 000. -/
def single : Fin 3 → CubicalCorner := ![4,2,1]

theorem root (c : Weights) (w : CubicalCell8) : raiseBits c w 0 = 0 := by
  simp [raiseBits,Fin.sum_univ_succ,cubicalCoboundaryAxis,cubicalAxisBit,
    cubicalBit0,cubicalBit1,cubicalBit2]

theorem singles (c : Weights) (w : CubicalCell8) (i : Fin 3) :
    raiseBits c w (single i) = c i * w 0 := by
  fin_cases i <;>
    simp [raiseBits,single,Fin.sum_univ_succ,cubicalCoboundaryAxis,cubicalAxisBit,
      cubicalBit0,cubicalBit1,cubicalBit2,cubicalIncidenceSign,cubicalFlip,
      cubicalFlip0,cubicalFlip1,cubicalFlip2]

theorem blocked_iff {w : CubicalCell8} (nz : w 0 ≠ 0) (c : Weights) :
    raiseBits c w = 0 ↔ c = 0 := by
  constructor
  · intro e
    funext i
    have h := singles c w i
    rw [e] at h
    exact (mul_eq_zero.mp h.symm).resolve_right nz
  · rintro rfl
    funext j
    simp [raiseBits]

/-- In each copy the corner 000 sees one of the upper spinor entries,
at any momentum. This uses the canonical readout, not a support ansatz. -/
def slot (copy : Bool) : Fin 2 := if copy then 1 else 0

/-- Full positive-frequency word in the specified copy. -/
def electron (copy : Bool) (k : LatticeMomentum) (v : UniformCell2) :=
  embed copy (spinor k v)

theorem read_root (copy : Bool) (k : LatticeMomentum) (v : UniformCell2) :
    electron copy k v 0 =
      (if copy then (-1:ℂ) else 1) *
        (positiveFrequencyScale chi0 (shellEnergy k) : ℂ) * v (slot copy) := by
  unfold electron spinor canonicalSpectralMomentumReadout
  rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos _).ne']
  cases copy <;>
    simp [embed,cubicalDiracEmbedPlus,cubicalDiracEmbedMinus,cubicalEmbedPlus,
      cubicalEmbedMinus,standardToCubicalMinus,standardToCubicalPlus,
      normalizedPositiveFrequencyEmbedding,slot]

theorem visible {copy : Bool} (k : LatticeMomentum) {v : UniformCell2}
    (hv : v (slot copy) ≠ 0) : electron copy k v 0 ≠ 0 := by
  have s : 0 < positiveFrequencyScale chi0 (shellEnergy k) := by
    have p := shell_pos k
    unfold positiveFrequencyScale chi0
    positivity
  rw [read_root]
  exact mul_ne_zero (mul_ne_zero (by split <;> norm_num)
    (Complex.ofReal_ne_zero.mpr s.ne')) hv

/-- No choice of reference word or weights can create the exact two
representations of a nonzero electron directly by adding a bit. -/
theorem first_copy (k : LatticeMomentum) {v : UniformCell2} (hv : v ≠ 0) :
    ∃ copy, ∀ (c : Weights) (w : CubicalCell8), raiseBits c w ≠ electron copy k v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have s : ∃ copy, slot copy = j := by
    fin_cases j
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨copy,e⟩ := s
  refine ⟨copy,?_⟩
  intro c w eq
  apply visible (copy := copy) k (v := v) (e.symm ▸ hj)
  rw [← eq,root]

/-- Even treating the first electron as given, a fixed raising
operation which kills that state kills *everything* when 000 is live.
No linearity of the choice of weights in the incoming spin is assumed. -/
theorem no_partner {copy : Bool} (k : LatticeMomentum) {v : UniformCell2}
    (hv : v (slot copy) ≠ 0) (c : Weights)
    (reject : raiseBits c (electron copy k v) = 0) :
    ∀ w : CubicalCell8, raiseBits c w = 0 := by
  rw [(blocked_iff (visible k hv) c).mp reject]
  intro w
  funext j
  simp [raiseBits]

/-- One counterexample direction works in either copy, including if
weights are chosen separately for each incoming spin and momentum. -/
theorem no_exclusion (copy : Bool) (k : LatticeMomentum) :
    ¬ ∃ choose : UniformCell2 → Weights, ∀ v : UniformCell2, v ≠ 0 →
      raiseBits (choose v) (electron copy k v) = 0 ∧
      raiseBits (choose v) (electron copy k (SpinTest.partner v)) ≠ 0 := by
  rintro ⟨choose,test⟩
  let v : UniformCell2 := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  obtain ⟨bad,ok⟩ := test v hv
  exact ok (no_partner (copy := copy) k (v := v) one_ne_zero (choose v) bad _)

end C19Bell.Creation

namespace C19Bell.Creation
open LeanDirac C19Born LeanEinstein.Stage1

/-- Retain the cancellation between different directions as well as
the repeated-axis zeros. -/
theorem twice (c : Weights) (w : CubicalCell8) :
    raiseBits c (raiseBits c w) = 0 := by
  funext j
  exact Exchange.self_neg_zero (congrFun (exchange c c w) j)

/-- A fixed addition to initial data only. Both χ contributions can be
zero or part of the preparation. All subsequent updates use V3.7. -/
def plus (p a : C19Born.Field) : C19Born.Field :=
  ⟨p.psi + a.psi, p.chi + a.chi⟩

/-- Subtract a field preparation. -/
def less (p a : C19Born.Field) : C19Born.Field :=
  ⟨p.psi - a.psi, p.chi - a.chi⟩

theorem cancel (p a : C19Born.Field) : plus (less p a) a = p := by
  simp [plus,less]

/-- The same operation must represent adding the same mode regardless
of the initial state. The readout can use every site and every turn.
This tests ordinary addition on unrestricted initial data. It does not
apply to a restricted sector or a different operation on two particles. -/
theorem no_late_readout (h : ℝ) (a b : C19Born.Field) (c : Weights)
    (read : History → CubicalCell8)
    (rep : ∀ p q, read (run h (plus p a) (plus q b)) = raiseBits c (read (run h p q)))
    {f : History} (hf : FreelyEvolves h f) : read f = 0 := by
  have back (p q : C19Born.Field) :
      read (run h p q) = raiseBits c (read (run h (less p a) (less q b))) := by
    simpa only [cancel] using rep (less p a) (less q b)
  rw [unique_run hf,back (f 0) (f 1),back (less (f 0) a) (less (f 1) b),twice]

/-- Conversely, one nonzero free reading refutes the proposed rule
on some starting data for each added profile and choice of weights. -/
theorem late_mismatch (h : ℝ) (a b : C19Born.Field) (c : Weights)
    (read : History → CubicalCell8) (p q : C19Born.Field) (nz : read (run h p q) ≠ 0) :
    ∃ u v, read (run h (plus u a) (plus v b)) ≠ raiseBits c (read (run h u v)) := by
  by_contra! rep
  exact nz (no_late_readout h a b c read rep (free h p q))

end C19Bell.Creation
