/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Screened.Fold
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Exceptional

/-! The actual native homogeneous pressure density under the same
finite independent fair Bool law fed into the inverse gradient. -/

@[expose] public section

namespace C183Screened
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
/-- The Bernoulli bias one half as an element of the unit interval. -/
def fairMark : I := ⟨1/2,by constructor <;> norm_num⟩

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
/-- Reindexes marks on torus sites as a function of two coordinates. -/
def curryMarks (a : Site L → Bool) : Mark L := fun x y=>a (x,y)

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
/-- The local homogeneous pressure difference field of the given mark configuration. -/
def nativePressureField (β J t : ℝ) {R : ℕ} (r : R ≤ L)
    (a : Site L → Bool) : Site L→ℝ :=
  localHomogeneousDifference β J t (curryMarks a) r

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
theorem fair_word_mass_constant (a : Fin (Fintype.card (Site L)) → Bool) :
    binaryWordMass (gridBias (fun _ : Site L=>fairMark)) a=
      (1/2:ℝ)^(Fintype.card (Site L)) := by
  unfold binaryWordMass
  calc
    _=∏ _i : Fin (Fintype.card (Site L)),(1/2:ℝ) := by
      apply prod_congr rfl
      intro i _
      cases h : a i <;> norm_num [gridBias,Function.comp_def,fairMark,h]
    _=_ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
theorem fair_grid_odd_mean (F : (Site L → Bool) → ℝ)
    (odd : ∀ a, F (fun i => !(a i)) = -F a) :
    gridExpectation (fun _=>fairMark) F=0 := by
  unfold gridExpectation
  rw [bitExpect_actual_product]
  let N := Fintype.card (Site L)
  let flip (a : Fin N→Bool) (i : Fin N) := !(a i)
  have invol : Function.Involutive flip := by
    intro a
    funext i
    simp [flip]
  let E := invol.toPerm flip
  let c := (1/2:ℝ)^N
  have swap := Equiv.sum_comp (E : (Fin N→Bool)≃(Fin N→Bool)) (fun a=>c*F (gridWord a))
  have e (a : Fin N→Bool) : gridWord (E a)=(fun i=>!(gridWord a i)) := rfl
  change (∑ a : Fin N→Bool,c*F (gridWord (E a)))=∑ a : Fin N→Bool,c*F (gridWord a) at swap
  simp_rw [e,odd,mul_neg,sum_neg_distrib] at swap
  simp only [fair_word_mass_constant]
  change (∑ a : Fin N→Bool,c*F (gridWord a))=0
  linarith

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
theorem native_fair_pressure_coordinate_center (β J t : ℝ) {R : ℕ} (r : R ≤ L) (x : Site L) :
    gridExpectation (fun _=>fairMark) (fun a=>nativePressureField β J t r a x)=0 := by
  apply fair_grid_odd_mean
  intro a
  have eq : curryMarks (fun i=>!(a i))=invert (curryMarks a) := by
    funext u v
    cases h : a (u,v) <;> rfl
  change localHomogeneousDifference β J t (curryMarks (fun i=> !(a i))) r x=_
  rw [eq,exact_sitewise_homogeneous_odd]
  rfl

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
/-- The temperature-dependent prefactor of the screened pressure influence bound. -/
def screenedAmplitude (β J t : ℝ) : ℝ :=
  (8*Real.exp 1*Real.exp 1*nativeSiteConstant 1)*Real.exp (-β*(8*J-4*t))

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
theorem positive_screened_amplitude (β J t : ℝ) : 0<screenedAmplitude β J t := by
  unfold screenedAmplitude nativeSiteConstant
  positivity

open Classical Finset Filter unitInterval C183Dipole C183Cold C183Reach in
open C183Local C183Exp C183Gradient in
theorem physical_folded_pressure_influence {β J t : ℝ} (t0 : 0 ≤ t) (L4 : 4 ≤ L)
    (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R ≤ L) (poly : R ≤ ⌈β ^ 2⌉₊)
    (i : Site L) (a : Site L → Bool) (x : Site L) :
    |nativePressureField β J t r (Function.update a i true) x-
      nativePressureField β J t r (Function.update a i false) x|≤
      torusEnvelope (screenedAmplitude β J t) (1/28) (x-i) := by
  have eq (y : Point L) (ne : y≠i) :
      curryMarks (Function.update a i true) y.1 y.2=
        curryMarks (Function.update a i false) y.1 y.2 := by
    simp [curryMarks,Function.update_of_ne ne]
  exact (centered_homogeneous_site_influence t0 L4 H r poly
    (curryMarks (Function.update a i true)) (curryMarks (Function.update a i false)) x i eq).trans
    (native_spatial_exponential_bounded_by_folded_product
      (positive_screened_amplitude β J t).le x i)

end
end C183Screened
