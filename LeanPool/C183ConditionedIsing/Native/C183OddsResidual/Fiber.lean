/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Centered.Limit
public import LeanPool.C183ConditionedIsing.Native.C183BiasStrict.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict odds and the current center on the full observation fiber. -/

@[expose] public section
namespace C183OddsResidual
open C183Inference C183Centered C183Posterior C183Dipole C183Gradient C183Unsigned C183BiasStrict
  MeasureTheory ProbabilityTheory Finset unitInterval
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- The observed unsigned dipole field of a disorder word. -/
abbrev field (t : ℝ) (a : Word L) := absField t (Function.curry a)
open scoped Classical in
private def atom (p : I) (w : Word L) : ℝ := (iid p (Site L)).real {w}
open scoped Classical in
private def mass (p : I) (t : ℝ) (w : Word L) : ℝ := observedMass p t (Function.curry w)

open scoped Classical in
/-- The conditional expectation uses the full real absolute field and
the unchanged finite iid marks, even when the test is a strict Gibbs odds. -/
def average (p : I) (t : ℝ) (a : Word L) (f : Word L → ℝ) : ℝ :=
  conditioned p t (Function.curry a) (fun b=>f (Function.uncurry b))

open scoped Classical in
private def weight (p : I) (t : ℝ) (a b : Word L) : ℝ :=
  if field t b=field t a then atom p b/mass p t a else 0

open scoped Classical in
private theorem e_atoms (p : I) (f : Word L → ℝ) :
    E p f=∑ a : Word L,atom p a*f a := by
  rw [E,integral_fintype (finiteIntegrable p f)]
  simp only [atom,smul_eq_mul]

open scoped Classical in
private theorem mass_atoms (p : I) (t : ℝ) (a : Word L) :
    mass p t a=∑ b : Word L,if field t b=field t a then atom p b else 0 := by
  unfold mass observedMass gridEvent
  rw [actual_grid_expectation]
  rw [integral_fintype (finiteIntegrable p _)]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp [atom,smul_eq_mul]

open scoped Classical in
private theorem mass_pos (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (a : Word L) : 0<mass p t a :=
  (actual_conditioned_native_joint_law p hp hq ht (Function.curry a) (fun _ _=>0)).1

open scoped Classical in
private theorem mass_eq (p : I) (t : ℝ) {a b : Word L} (h : field t a = field t b) :
    mass p t a=mass p t b := by
  rw [mass_atoms,mass_atoms,h]

open scoped Classical in
private theorem average_atoms (p : I) (t : ℝ) (a : Word L) (f : Word L → ℝ) :
    average p t a f=∑ w : Word L,weight p t a w*f w := by
  unfold average conditioned
  rw [actual_grid_expectation]
  change E p (fun b=>if field t b=field t a then f b else 0)/(mass p t a)=_
  rw [e_atoms,Finset.sum_div]
  apply sum_congr rfl
  intro w _
  unfold weight
  split_ifs <;> ring

open scoped Classical in
private theorem weight_nonneg (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (a b : Word L) : 0≤weight p t a b := by
  unfold weight
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg (mass_pos p hp hq ht a).le
  · exact le_rfl

open scoped Classical in
private theorem weight_total (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (a : Word L) :
    (∑ b : Word L,weight p t a b)=1 := by
  calc
    _=(∑ b : Word L,if field t b=field t a then atom p b else 0)/mass p t a := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro b _
      unfold weight
      split_ifs <;> ring
    _=1 := by rw [←mass_atoms,div_self (mass_pos p hp hq ht a).ne']

open scoped Classical in
private theorem detailed (p : I) (t : ℝ) (a b : Word L) :
    atom p a*weight p t a b=atom p b*weight p t b a := by
  by_cases hh : field t a=field t b
  · rw [weight,weight,ite_eq_left hh.symm,ite_eq_left hh,mass_eq p t hh]
    ring
  · simp [weight,hh,Ne.symm hh]

open scoped Classical in
theorem average_data (p : I) (t : ℝ) {a b : Word L} (h : field t a = field t b) (f : Word L → ℝ) :
    average p t a f=average p t b f := by
  simp only [average_atoms,weight,h,mass_eq p t h]

open scoped Classical in
private theorem average_congr_fiber (p : I) (t : ℝ) (a : Word L) {f g : Word L → ℝ}
    (h : ∀ b, field t b = field t a → f b = g b) :
    average p t a f=average p t a g := by
  rw [average_atoms,average_atoms]
  apply sum_congr rfl
  intro b _
  by_cases e : field t b=field t a
  · rw [h b e]
  · simp [weight,e]

open scoped Classical in
/-- The exact finite conditioning tower under the physical disorder law. -/
theorem actual_fiber_tower (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (f : Word L → ℝ) : E p (fun a=>average p t a f)=E p f := by
  calc
    _ = ∑ a : Word L,∑ b : Word L,atom p a*(weight p t a b*f b) := by
      rw [e_atoms]
      simp only [average_atoms,mul_sum]
    _ = ∑ b : Word L,∑ a : Word L,atom p b*(weight p t b a*f b) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [←mul_assoc,←detailed p t a b]
      ring
    _ = E p f := by
      rw [e_atoms]
      apply sum_congr rfl
      intro b _
      have h (a : Word L) : atom p b*(weight p t b a*f b)=weight p t b a*(atom p b*f b) := by ring
      simp_rw [h,←sum_mul]
      rw [weight_total p hp hq ht,one_mul]

open scoped Classical in
theorem average_abs_difference (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (a : Word L) (f g : Word L → ℝ) :
    |average p t a f-average p t a g|≤average p t a (fun b=>|f b-g b|) := by
  simp only [average_atoms,←sum_sub_distrib,←mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl
  intro b _
  rw [abs_mul,abs_of_nonneg (weight_nonneg p hp hq ht a b)]

open scoped Classical in
private theorem average_square (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t : ℝ}
    (ht : 0 < t) (a : Word L) (f : Word L → ℝ) :
    (average p t a f)^2≤average p t a (fun b=>(f b)^2) := by
  let c := average p t a f
  have z : 0≤∑ b : Word L,weight p t a b*(f b-c)^2 :=
    sum_nonneg (fun b _=>mul_nonneg (weight_nonneg p hp hq ht a b) (sq_nonneg _))
  have eq (b : Word L) : weight p t a b*(f b-c)^2 =
      weight p t a b*(f b)^2-(2*c)*(weight p t a b*f b)+weight p t a b*c^2 := by ring
  simp_rw [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,
    weight_total p hp hq ht,one_mul,←average_atoms] at z
  change 0≤average p t a (fun b=>(f b)^2)-2*c*c+c^2 at z
  nlinarith only [z]

open scoped Classical in
/-- The vertical current minus its conditional center, multiplied by `k`. -/
def currentResidual (p : I) (t k : ℝ) (a : Word L) : ℝ :=
  k*(verticalCurrent (Function.curry a)-residualCenter p t (Function.curry a))

open scoped Classical in
/-- The strict-sector log odds minus `quantum β J t` times the conditional center of the vertical
current. -/
def strictResidual (p : I) (β J t : ℝ) (a : Word L) : ℝ :=
  strictOdds β J t a - quantum β J t*residualCenter p t (Function.curry a)

open scoped Classical in
/-- Gibbs test conditioned on the measured unsigned field rather than a spin. -/
def strictTest (p : I) (β J t : ℝ) (a : Word L) (f : ℝ → ℝ) : ℝ :=
  average p t a (fun b=>f (strictResidual p β J t b))

open scoped Classical in
theorem strictTest_same_data (p : I) (β J t : ℝ) {a b : Word L}
    (h : field t a = field t b) (f : ℝ → ℝ) :
    strictTest p β J t a f=strictTest p β J t b f :=
  average_data p t h _

open scoped Classical in
theorem strict_test_uses_given_fiber_center (p : I) (β J t : ℝ) (a : Word L) (f : ℝ → ℝ) :
    strictTest p β J t a f=conditioned p t (Function.curry a)
      (fun b=>f (actualOdds β J t b-quantum β J t*residualCenter p t (Function.curry a))) := by
  let g (b : Word L) := f (strictOdds β J t b-quantum β J t*residualCenter p t (Function.curry a))
  change average p t a (fun b=>f (strictResidual p β J t b))=average p t a g
  apply average_congr_fiber
  intro b h
  have c : residualCenter p t (Function.curry b)=residualCenter p t (Function.curry a) :=
    average_data p t h (fun w=>verticalCurrent (Function.curry w))
  simp only [strictResidual,g,c]

open scoped Classical in
theorem current_test_average (p : I) (t k : ℝ) (a : Word L) (f : ℝ → ℝ) :
    residualTest p t k (Function.curry a) f=average p t a (fun b=>f (currentResidual p t k b)) := by
  let g (b : Word L) :=
    f (k*(verticalCurrent (Function.curry b)-residualCenter p t (Function.curry a)))
  change average p t a g=_
  apply average_congr_fiber
  intro b h
  have c : residualCenter p t (Function.curry b)=residualCenter p t (Function.curry a) :=
    average_data p t h (fun w=>verticalCurrent (Function.curry w))
  simp only [currentResidual,g,c]

open scoped Classical in
/-- Native conditional centering preserves a uniform order-one second-moment
bound at critical scale. No such bound is used for the log odds. -/
theorem current_residual_second_le (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {t k : ℝ}
    (ht : 0 < t) :
    E p (fun a : Word L=>(currentResidual p t k a)^2)≤
      4*k^2*E p (fun a : Word L=>(verticalCurrent (Function.curry a))^2) := by
  let V (a : Word L) := verticalCurrent (Function.curry a)
  let C (a : Word L) := average p t a V
  have z := actual_fiber_tower p hp hq ht (fun a : Word L=>(V a)^2)
  have J : E p (fun a=>(C a)^2)≤E p (fun a=>(V a)^2) := by
    rw [←z]
    exact integral_mono (finiteIntegrable p _) (finiteIntegrable p _)
      (fun a=>average_square p hp hq ht a V)
  change E p (fun a=>(k*(V a-C a))^2)≤_
  have h : E p (fun a=>(k*(V a-C a))^2)≤
      E p (fun a=>(2*k^2)*((V a)^2+(C a)^2)) :=
    integral_mono (finiteIntegrable p _) (finiteIntegrable p _)
      (fun a=>by
        rw [mul_pow]
        calc
        _ ≤ k^2*(2*((V a)^2+(C a)^2)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith only [sq_nonneg (V a+C a)]
        _ = _ := by ring)
  rw [e_const_mul,e_add] at h
  have j : E p (fun a=>(V a)^2)+E p (fun a=>(C a)^2)≤
      E p (fun a=>(V a)^2)+E p (fun a=>(V a)^2) := add_le_add le_rfl J
  calc
    _≤2*k^2*(E p (fun a=>(V a)^2)+E p (fun a=>(C a)^2)) := h
    _≤2*k^2*(E p (fun a=>(V a)^2)+E p (fun a=>(V a)^2)) :=
      mul_le_mul_of_nonneg_left j (by positivity)
    _=_ := by ring

end
end C183OddsResidual
