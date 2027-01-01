/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Pairs
public import LeanPool.C19Exclusion.TauCetiBridge
meta import LeanPoolLinters.Challenge

/-! # Pauli exclusion algebra from cubical Dirac modes -/

challenge_pair

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open C19Bell C19Bell.CornerPair C19Bell.SpinDimension C19Bell.NativePair
open C19Bell.Creation (raiseBits Weights electron)
open C19Bell.SpinTest (partner)
open C19Bell.DirectExclusion (Test diagonal amp)
open C19Bell.SharedCorner (record)

public theorem problem_exchange :
    ∀ (u v : C3) (w : CubicalCell8),
      raiseBits u (raiseBits v w) = -raiseBits v (raiseBits u w) :=
  _root_.C19Bell.CornerPair.exchange

public theorem problem_bonds :
    ∀ (q : C19Born.Field) (w : CubicalCell8) (_root : w 0 = 1),
      lap (fun x => twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w))) = areaLap q :=
  _root_.C19Bell.CornerPair.bonds

public theorem problem_full_sector :
    ∀ (b : Bool) (k : LatticeMomentum) (x y : CubicalCell8)
      (_hx : x ∈ copySpace b) (_ex : shell8 k x) (_hy : y ∈ copySpace b) (_ey : shell8 k y)
      (_nx : x ≠ 0),
      ∃ u v : UniformCell2, mode b k u = x ∧ mode b k v = y ∧
        (∀ a, mode b k a = x → a = u) ∧ (∀ a, mode b k a = y → a = v) ∧
        (pair u v = 0 ↔ ∃ z : ℂ, y = z • x) ∧
        pair u (partner u) ≠ 0 ∧ LinearIndependent ℂ ![x,mode b k (partner u)] :=
  _root_.C19Bell.CornerPair.full_sector

public theorem problem_live_record :
    ∀ (h : ℝ) (u v : UniformCell2) (w : CubicalCell8),
      let f := SharedCorner.flow h u v
      FreelyEvolves h f ∧
      raiseBits ((f 2).psi (Optics.tip 0)) (raiseBits ((f 3).psi (Optics.tip 0)) w) 6 =
        128 * (h:ℂ)^6 * pair u v w 6 :=
  _root_.C19Bell.CornerPair.live_record

public theorem problem_classification :
    ∀ {h : ℝ} (_hh : 0 < h) (B : Test) (b : Bool) (k : LatticeMomentum),
      diagonal B b k ↔
        ∃! c : ℂ, ∀ u v, amp B b k u v = c * record h u v :=
  _root_.C19Bell.DirectExclusion.classification

public theorem problem_comparison :
    ∀ {h : ℝ} (_hh : 0 < h) (bg : Data) (load : CubicalCell8 → Data)
      (read : History → ℂ) (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (_hu : u ≠ 0),
      let v := partner u
      let L := fun w => load (mode b k w)
      let R := fun a c => read (launch h bg (L a) (L c))
      LinearIndependent ℂ ![mode b k u,mode b k v] ∧
      record h u u = 0 ∧ record h u v ≠ 0 ∧
      Creation.electron b k (C19Pauli.Receiver.transverse (SharedCorner.changeP h u u)) ≠ 0 ∧
      (‖record h u v‖ ≤ ‖R u v - record h u v‖ ∨
        ‖record h u v‖ ≤ ‖R v u - record h v u‖) ∧
      ¬ (R u v = record h u v ∧ R v u = record h v u) :=
  _root_.C19Bell.DirectExclusion.comparison

public theorem problem_no_exclusion :
    ∀ (copy : Bool) (k : LatticeMomentum),
      ¬ ∃ choose : UniformCell2 → Weights, ∀ v : UniformCell2, v ≠ 0 →
        raiseBits (choose v) (electron copy k v) = 0 ∧
        raiseBits (choose v) (electron copy k (SpinTest.partner v)) ≠ 0 :=
  _root_.C19Bell.Creation.no_exclusion

public theorem problem_no_sum_decision :
    ∀ (h : ℝ) (prep : CubicalCell8 → Data) (b : Bool)
      (k : LatticeMomentum) {u : UniformCell2} (_hu : u ≠ 0),
      let start := fun x y => prep (mode b k x + mode b k y)
      let f := fun x y => run h (start x y).1 (start x y).2
      ¬ ∃ accept : History → Prop, ∀ x y : UniformCell2,
        Angles.size x = Angles.size u → Angles.size y = Angles.size u →
        (accept (f x y) ↔ pair x y ≠ 0) :=
  _root_.C19Bell.CornerPair.no_sum_decision

open C19Bell.TauCetiExclusion
open scoped InnerProductSpace ComplexOrder

/-- At fixed native momentum and copy, a composed cubical pair operator is nonzero precisely
when the independent exterior two-vector of the complete native words is nonzero, for a nonzero
first input. -/
public theorem problem_native_pair_iff_full_wedge_nonzero :
    ∀ (b : Bool) (k : LatticeMomentum)
    {u : UniformCell2} (_ : u ≠ 0) (v : UniformCell2),
      pair u v ≠ 0 ↔ fullWedge b k u v ≠ 0 :=
  _root_.C19Bell.TauCetiExclusion.native_pair_iff_full_wedge_nonzero

/-- The independent sesquilinear exterior pairing on the complete native words is exactly their
two-by-two Hilbert Gram determinant. -/
public theorem problem_fullGram_eq_det :
    ∀ (b : Bool) (k : LatticeMomentum) (u v : UniformCell2),
      fullGram b k u v =
      (Matrix.of fun i j : Fin 2 =>
        inner ℂ (![fullMode b k u, fullMode b k v] i)
          (![fullMode b k u, fullMode b k v] j)).det :=
  _root_.C19Bell.TauCetiExclusion.fullGram_eq_det

/-- The native two-raise operator vanishes exactly when the independent Gram determinant
vanishes, for a nonzero first spin input. -/
public theorem problem_native_pair_zero_iff_fullGram_zero :
    ∀ (b : Bool) (k : LatticeMomentum)
    {u : UniformCell2} (_ : u ≠ 0) (v : UniformCell2),
      pair u v = 0 ↔ fullGram b k u v = 0 :=
  _root_.C19Bell.TauCetiExclusion.native_pair_zero_iff_fullGram_zero

/-- At a positive native time step the actual ordered record is nonzero if and only if the
independent full exterior pair is nonzero; the signed record is not identified with a Gram
amplitude. -/
public theorem problem_native_record_iff_full_wedge_nonzero :
    ∀ {h : ℝ} (_ : 0 < h)
    (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (_ : u ≠ 0)
    (v : UniformCell2),
      SharedCorner.record h u v ≠ 0 ↔ fullWedge b k u v ≠ 0 :=
  _root_.C19Bell.TauCetiExclusion.native_record_iff_full_wedge_nonzero

/-- At the explicit positive native rest-mode time step 1/19 and unit spin input, repeated
input has zero record and zero Gram pairing while the opposite-spin input freely evolves, has a
nonzero ordered record and positive Gram pairing. -/
public theorem problem_explicit_rest_gram_witness :
    let u : UniformCell2 := ![1, 0]
    let h : ℝ := 1 / 19
    LeanEinstein.Stage1.FreelyEvolves h (SharedCorner.flow h u (partner u)) ∧
      SharedCorner.record h u u = 0 ∧
      fullGram false (fun _ => 0) u u = 0 ∧
      SharedCorner.record h u (partner u) ≠ 0 ∧
      0 < fullGram false (fun _ => 0) u (partner u) :=
  _root_.C19Bell.TauCetiExclusion.explicit_rest_gram_witness
