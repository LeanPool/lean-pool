/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Table

/-! # A single history for every setting and the separated comparison -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein.Stage1 C19Born C19Born.Angles
open LeanDirac (UniformCell2)

namespace FixedPair
open LeanDirac (LatticeMomentum CubicalCell8)
open C19Heisenberg SpinDimension
open OneWord (entry unit expand)
open SpinTest (partner)

/-- A Bell comparison against all bounded local histories, including
trial-dependent meters. The preparation average is common to the four
settings. No identifications of joint weights with local events. -/
def separatedLimit (h : ℝ) (Q : Bool → Bool → ℝ) : Prop :=
  ∀ {ι : Type} {m : ℕ} {X Y : Set Site} (t : ι → Trial m X Y)
    (L : ι → Meter m X) (R : ι → Meter m Y) (μ : Average ι),
    let E := fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b)
    |score E| ≤ 2 ∧ |score E| < |score Q| ∧
      ∃ a b, (Real.sqrt 2 - 1)/2 ≤ |Q a b - E a b|

theorem gap {Q : Bool → Bool → ℝ} (q : score Q = -(2 * Real.sqrt 2)) (h : ℝ) :
    separatedLimit h Q := by
  intro ι m X Y t L R μ E
  have b : |score E| ≤ 2 := memory_bound h t L R μ
  have e : |score Q| = 2 * Real.sqrt 2 := by
    rw [q,abs_neg,abs_of_nonneg (by positivity)]
  refine ⟨b,e.symm ▸ b.trans_lt above_two,?_⟩
  obtain ⟨i,j,p⟩ := mismatch (fun a b => -Q a b) (fun a b => -E a b)
    (by rw [SingletLaw.score_neg,q,neg_neg])
    (by rw [SingletLaw.score_neg,abs_neg]; exact b)
  rw [show -Q i j - -E i j = -(Q i j - E i j) by ring,abs_neg] at p
  exact ⟨i,j,p⟩

/-- One freely evolved history supplies every spin weight. The spin
shell statements apply to the launch. Projection and squared norm
are the mathematical readout, not additional evolution equations. -/
def result (h : ℝ) (k l : LatticeMomentum) (w : CubicalCell8)
    (u v : Bool → UniformCell2) : Prop :=
  let f := Unequal.path h k l 1 1
  let W := OneWord.localWord (f 1) (f 2) 0 w
  let T := unit W
  let Q := table T u v
  FreelyEvolves h f ∧
  (∀ s copy, let m := if s then k else l
             let z := LeanDirac.canonicalSpectralMomentumReadout LeanDirac.chi0
               (shellEnergy m) m (Crossing.channel h f s)
             shell4 m z ∧ C19Pauli.embed copy z ≠ 0 ∧ shell8 m (C19Pauli.embed copy z)) ∧
  W 6 ≠ 0 ∧ CommonTurn.compatible entry ∧ Origin.singlet (entry W) ∧
  (∀ R, CommonTurn.compatible R → R W = 0 ∨ Origin.singlet (R W)) ∧
  (∀ c d x y, expand c d k l T ≠ Whole.product x y) ∧
  (∀ x y : UniformCell2, x ≠ 0 → y ≠ 0 →
    let a := weight T x y
    let b := weight T x (partner y)
    let c := weight T (partner x) y
    let d := weight T (partner x) (partner y)
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    a+b+c+d = 1 ∧ a+b = 1/2 ∧ c+d = 1/2 ∧ a+c = 1/2 ∧ b+d = 1/2 ∧
    corr T x y = -((axis x).dot (axis y))) ∧
  (∀ p q : Bool → UniformCell2, (∀ i, p i ≠ 0) → (∀ j, q j ≠ 0) →
    |score (table T p q)| ≤ 2 * Real.sqrt 2) ∧
  score Q = -(2 * Real.sqrt 2) ∧ separatedLimit h Q

/-- The two setting pairs are fixed before the source and step are
chosen. In particular no setting changes the native input history. -/
theorem bell :
    ∃ u v : Bool → UniformCell2,
      (∀ i, u i ≠ 0 ∧ axis (u i) = inputAxis i) ∧
      (∀ j, v j ≠ 0 ∧ axis (v j) = analyzerAxis j) ∧
      ∀ {h : ℝ}, 0 < h → ∀ {k l : LatticeMomentum}, shellEnergy k ≠ shellEnergy l →
      ∀ w : CubicalCell8, w 0 = 1 → result h k l w u v := by
  obtain ⟨u,v,hu,hv,attain⟩ := optimal
  refine ⟨u,v,hu,hv,?_⟩
  intro h hh k l ne w hw
  obtain ⟨live,ok,sig,all⟩ := CommonTurn.native_word hh ne w hw
  have nz := (Origin.after_iff _).mp sig
  have sc := attain _ nz
  exact ⟨live,(OneWord.one_history hh ne false false w hw).2.1,nz,ok,sig,
    fun R hr => all R hr 1 2 0,fun c d => OneWord.nonproduct _ nz c d k l,
    fun _ _ hx hy => law nz hx hy,fun _ _ a b => ceiling nz a b,sc,gap sc h⟩

/-- Nonvacuity for an explicit family of sources and every positive step. -/
theorem example_family :
    ∃ u v : Bool → UniformCell2, ∀ h t : ℝ, 0 < h → 0 < t →
      result h ![t,0,0] ![-2*t,0,0] (fun _ => 1) u v := by
  obtain ⟨u,v,_,_,go⟩ := bell
  exact ⟨u,v,fun _ t hh ht => go hh (OneWord.example_pair t ht) _ rfl⟩

end FixedPair

end C19Bell
