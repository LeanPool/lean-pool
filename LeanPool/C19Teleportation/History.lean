/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Messages

/-! # Teleportation algebra on one freely evolving cubical history -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

open C19Heisenberg (shellEnergy)
open LeanEinstein.Stage1

/-- Use the actual normalized word as the pair, with rotations of that
very same word for analysis. No independent singlet argument is supplied. -/
def recordColumn (w : CubicalCell8) (v : UniformCell2) (a : Fin 4) : UniformCell2 :=
  fun k => overlap (onFirst a (OneWord.unit w)) (slice (attach v (OneWord.unit w)) k)

theorem record_eq {w : CubicalCell8} (hw : w 6 ≠ 0) (v : UniformCell2) (a : Fin 4) :
    recordColumn w v a = branch (scale w) (scale w) v a := by
  unfold recordColumn
  rw [(resource w hw).1]
  rfl

theorem from_history {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    FreelyEvolves h (Unequal.path h k l 1 1) ∧
      OneWord.output h k l w 6 ≠ 0 := by
  have e := CommonTurn.native_word hh ne w hw
  exact ⟨e.1, (Origin.after_iff _).mp e.2.2.1⟩

/-- Every input, branch and receiver matrix is evaluated on the output
of the same launch. The receiver's exact correction requires the label. -/
theorem teleportation {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    let W := OneWord.output h k l w
    FreelyEvolves h (Unequal.path h k l 1 1) ∧
    W 6 ≠ 0 ∧
    (∀ a b, overlap (onFirst a (OneWord.unit W)) (onFirst b (OneWord.unit W)) =
      if a = b then 1 else 0) ∧
    (∀ v, assemble (scale W) (recordColumn W v) = attach v (OneWord.unit W)) ∧
    (∀ v a, weight (recordColumn W v a) = weight v / 4 ∧
      decode (label (bits a)) (recordColumn W v a) = v) ∧
    (∀ v i j, (∑ a, cross (recordColumn W v a) (recordColumn W v a) i j) =
      if i = j then (weight v : ℂ) / 2 else 0) ∧
    (∀ v u i j, (∑ a, cross (rotor a (recordColumn W v a))
      (rotor a (recordColumn W u a)) i j) = v i * conj (u j)) := by
  intro W
  obtain ⟨live, nz⟩ := from_history hh ne w hw
  have ok : W 6 ≠ 0 := nz
  have hz := (resource W ok).2
  refine ⟨live, ok, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [← from_record W ok, ← from_record W ok]
    exact orthonormal hz a b
  · intro v
    have e : recordColumn W v = branch (scale W) (scale W) v :=
      funext (record_eq ok v)
    rw [e, (resource W ok).1]
    exact expansion hz _
  · intro v a
    rw [record_eq ok]
    exact ⟨quarter hz hz v a, two_bits hz v a⟩
  · intro v i j
    simp only [record_eq ok]
    simpa only [weight_inner, unread] using before_message hz hz v v i j
  · intro v u i j
    simp only [record_eq ok]
    exact congrFun (congrFun (after_message hz hz v u) i) j

/-- A concrete family with arbitrary positive launch scale and arbitrary
positive update interval. It witnesses the hypotheses without selecting a
special input spinor. -/
theorem example_launch (h t : ℝ) (hh : 0 < h) (ht : 0 < t) :
    let k : LatticeMomentum := ![t, 0, 0]
    let l : LatticeMomentum := ![-2 * t, 0, 0]
    let w : CubicalCell8 := fun _ => 1
    let W := OneWord.output h k l w
    FreelyEvolves h (Unequal.path h k l 1 1) ∧
    ∀ v a, weight (recordColumn W v a) = weight v / 4 ∧
      decode (label (bits a)) (recordColumn W v a) = v := by
  intro k l w W
  have g := teleportation hh (OneWord.example_pair t ht) w rfl
  exact ⟨g.1, g.2.2.2.2.1⟩

/-- Entanglement swapping and the message lower bound for this same
family. The reference may already be entangled with the input. -/
theorem native_channel {h : ℝ} (hh : 0 < h) {k l : LatticeMomentum}
    (ne : shellEnergy k ≠ shellEnergy l) (w : CubicalCell8) (hw : w 0 = 1) :
    let z := scale (OneWord.output h k l w)
    (∀ n (V : Register n) r s i j, mixture (tagged z z V) r s i j =
      if i = j then marginal V r s / 2 else 0) ∧
    (∀ n (V : Register n) r s i j, mixture (output z z V) r s i j =
      V r i * conj (V s j)) ∧
    (∀ a, (-2 : ℂ) • output z z (pair z) a = pair z) ∧
    (∀ u v, pair z ≠ productPair u v) ∧
    (∀ send D, ¬ restoresLine z (send : Fin 4 → Bool) D) ∧
    restoresLine z bits (fun b => decode (label b)) := by
  intro z
  have hz : balanced z := (resource _ (from_history hh ne w hw).2).2
  exact ⟨fun _ => decoupling hz hz, fun _ => reference_channel hz hz, swap_pair hz z,
    nonproduct hz, one_bit_impossible hz, two_bits_suffice hz⟩

end C19Teleportation
