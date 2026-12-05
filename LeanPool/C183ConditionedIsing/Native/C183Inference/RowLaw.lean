/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Posterior.Exponential
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! One-row laws on observed field-magnitude fibers. -/

@[expose] public section
namespace C183Inference
open C183Dipole C183Gradient C183Unsigned C183X Finset
open MeasureTheory ProbabilityTheory unitInterval
noncomputable section

open scoped Classical in
/-- The finite iid measure on the physical marks. -/
abbrev iid (p : I) (A : Type*) [Fintype A] : Measure (A → Bool) :=
  Measure.pi (fun _ : A => bernoulliMeasure true false p)

open scoped Classical in
private theorem iid_word_mass {A : Type*} [Fintype A] (p : I) (w : A → Bool) :
    (iid p A).real {w} = ∏ i, if w i then (p:ℝ) else 1-(p:ℝ) := by
  simp only [Measure.real_def,Measure.pi_singleton,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure true false p).real {w i} = _
  cases w i <;> simp

open scoped Classical in
/-- Exact identification with the original grid's finite weighted binary expectation.
This is the finite product bridge from CurrentBlocks, without importing the global CLT. -/
theorem actual_grid_expectation {L : ℕ} [NeZero L] (p : I) (f : (Site L → Bool) → ℝ) :
    gridExpectation (fun _ => p) f = ∫ w,f w ∂iid p (Site L) := by
  have hin : Integrable f (iid p (Site L)) := by
    rw [← integrableOn_univ]
    exact IntegrableOn.of_finite Set.finite_univ
  rw [integral_fintype hin]
  unfold gridExpectation
  rw [bitExpect_actual_product]
  let e := gridIndex L
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← E.sum_comp (fun a => binaryWordMass (gridBias (fun _ : Site L => p)) a * f (gridWord a))]
  apply sum_congr rfl
  intro w _
  rw [iid_word_mass,smul_eq_mul]
  have hw : gridWord (E w) = w := by
    funext x
    change w (e.symm (e x)) = w x
    rw [e.symm_apply_apply]
  rw [hw]
  congr 1
  unfold binaryWordMass
  change (∏ i, if w (e.symm i) then (p:ℝ) else 1-(p:ℝ)) = _
  exact e.symm.prod_comp (fun i => if w i then (p:ℝ) else 1-(p:ℝ))

open scoped Classical in
/-- The mean of the signed spin for a Bernoulli mark of parameter `p`. -/
abbrev meanSign (p : I) : ℝ := ((2 : ℕ) : ℝ)*(p:ℝ)-1

open scoped Classical in
/-- Expectation of a real-valued observable under the finite iid mark measure. -/
def E {A : Type*} [Fintype A] (p : I) (f : (A → Bool) → ℝ) : ℝ :=
  ∫ a,f a ∂iid p A

open scoped Classical in
theorem finiteIntegrable {A : Type*} [Fintype A] (p : I) {G : Type*}
    [NormedAddCommGroup G] (f : (A → Bool) → G) : Integrable f (iid p A) := by
  rw [← integrableOn_univ]
  exact IntegrableOn.of_finite Set.finite_univ

open scoped Classical in
theorem e_sum {A B : Type*} [Fintype A] (p : I) (s : Finset B)
    (f : B → (A → Bool) → ℝ) :
    E p (fun a => ∑ i∈s, f i a) = ∑ i∈s,E p (f i) := by
  exact integral_finsetSum _ (fun _ _ => finiteIntegrable p _)

open scoped Classical in
theorem e_const_mul {A : Type*} [Fintype A] (p : I) (c : ℝ)
    (f : (A → Bool) → ℝ) : E p (fun a => c*f a) = c*E p f :=
  integral_const_mul _ _

open scoped Classical in
theorem e_add {A : Type*} [Fintype A] (p : I) (f g : (A → Bool) → ℝ) :
    E p (fun a => f a+g a) = E p f+E p g :=
  integral_add (finiteIntegrable p f) (finiteIntegrable p g)

open scoped Classical in
theorem e_sub {A : Type*} [Fintype A] (p : I) (f g : (A → Bool) → ℝ) :
    E p (fun a => f a-g a) = E p f-E p g :=
  integral_sub (finiteIntegrable p f) (finiteIntegrable p g)

open scoped Classical in
theorem e_const {A : Type*} [Fintype A] (p : I) (c : ℝ) :
    E p (fun _ : A → Bool => c) = c := by simp [E]

open scoped Classical in
theorem e_perm {A : Type*} [Fintype A] (p : I) (s : Equiv.Perm A)
    (f : (A → Bool) → ℝ) : E p (fun a => f (a ∘ s)) = E p f := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : A => Bool) s.symm
  have hg (a : A → Bool) : g a = a ∘ s := by
    funext i
    simpa [g] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : A => Bool) s.symm a (s i))
  have H : MeasurePreserving g (iid p A) (iid p A) :=
    measurePreserving_piCongrLeft (α := fun _ : A => Bool)
      (fun _ : A => bernoulliMeasure true false p) s.symm
  unfold E
  simp_rw [← hg]
  exact H.integral_comp' f

open scoped Classical in
/-- The condition that the observable depends only on marks at the selected indices. -/
def Reads {A : Type*} (s : Finset A) (f : (A → Bool) → ℝ) : Prop :=
  ∀ a b, (∀ i ∈ s, a i=b i) → f a=f b

open scoped Classical in
theorem independent {A : Type*} [Fintype A] (p : I) {s t : Finset A}
    (st : Disjoint s t) {f g : (A → Bool) → ℝ} (hf : Reads s f) (hg : Reads t g) :
    IndepFun f g (iid p A) := by
  let readExt (r : Finset A) (u : r → Bool) (i : A) := if h : i ∈ r then u ⟨i,h⟩ else false
  have h : iIndepFun (fun (i : A) (a : A → Bool) => a i) (iid p A) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have H := h.indepFun_finset s t st (fun i => measurable_pi_apply i)
  have H' := H.comp (φ := f ∘ readExt s) (ψ := g ∘ readExt t)
    (measurable_of_finite _) (measurable_of_finite _)
  have F : (f ∘ readExt s) ∘ (fun (a : A → Bool) (i : s) => a i) = f := by
    funext a
    apply hf
    intro i hi
    simp [readExt,hi]
  have G : (g ∘ readExt t) ∘ (fun (a : A → Bool) (i : t) => a i) = g := by
    funext a
    apply hg
    intro i hi
    simp [readExt,hi]
  rwa [F,G] at H'

open scoped Classical in
theorem e_independent_mul {A : Type*} [Fintype A] (p : I) {s t : Finset A}
    (st : Disjoint s t) {f g : (A → Bool) → ℝ} (hf : Reads s f) (hg : Reads t g) :
    E p (fun a => f a*g a) = E p f * E p g := by
  exact (independent p st hf hg).integral_mul_eq_mul_integral
    (measurable_of_finite f).aestronglyMeasurable (measurable_of_finite g).aestronglyMeasurable

open scoped Classical in
theorem e_spin {A : Type*} [Fintype A] (p : I) (i : A) :
    E p (fun a => spin (a i)) = meanSign p := by
  have h : (iid p A).map (fun (a : A → Bool) => a i) = bernoulliMeasure true false p :=
    by simpa [iid,
      Function.eval] using Measure.pi_map_eval (fun _ : A => bernoulliMeasure true false p) i
  rw [E, ← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite spin).aestronglyMeasurable,h]
  rw [integral_bernoulliMeasure]
  simp [spin]
  ring

open scoped Classical in
theorem e_spinProd {A : Type*} [Fintype A] (p : I) (s : Finset A) :
    E p (fun a => ∏ i∈s, spin (a i)) = (meanSign p)^s.card := by
  have h : iIndepFun (fun (i : A) (a : A → Bool) => spin (a i)) (iid p A) :=
    iIndepFun_pi (X := fun _ => spin) (fun _ => (measurable_of_finite spin).aemeasurable)
  have hs := h.precomp (Subtype.val_injective (p := (· ∈ s)))
  have H := hs.integral_fun_prod_eq_prod_integral
    (fun i => (measurable_of_finite (fun (a : A → Bool)=>spin (a i.val))).aestronglyMeasurable)
  have hprod (a : A → Bool) : (∏ i : s, spin (a i.val))=∏ i∈s,spin (a i) :=
    (Finset.prod_subtype s (fun _ => Iff.rfl) (fun i=>spin (a i))).symm
  simp_rw [hprod] at H
  change E p (fun a => ∏ i∈s,spin (a i)) = (meanSign p)^s.card
  rw [show E p (fun a => ∏ i∈s,spin (a i)) = ∏ i : s,E p (fun a => spin (a i.val)) from H]
  simp [e_spin]

variable {L : ℕ} [NeZero L]

open scoped Classical in
/-- A site-indexed Boolean mark configuration on the torus of side length `L`. -/
abbrev Word (L : ℕ) := Site L → Bool

open scoped Classical in
/-- The signed spin of the mark at site `(x, y)`. -/
def sgn (x y : ZMod L) (a : Word L) : ℝ := spin (a (x,y))
open scoped Classical in
/-- The sum of signed spins in row `y` of the site-indexed mark word. -/
def S (y : ZMod L) (a : Word L) : ℝ := rowScore (Function.curry a) y
open scoped Classical in
/-- The contribution of row `y` to vertical current for a site-indexed mark word. -/
def W (y : ZMod L) (a : Word L) : ℝ := rowCurrent (Function.curry a) y

open scoped Classical in
@[simp] theorem spin_abs (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]

open scoped Classical in
omit [NeZero L] in
@[simp] theorem sgn_sq (x y : ZMod L) (a : Word L) : sgn x y a ^ 2 = 1 := spin_square _
open scoped Classical in
omit [NeZero L] in
@[simp] theorem sgn_abs (x y : ZMod L) (a : Word L) : |sgn x y a|=1 := spin_abs _

open scoped Classical in
/-- The sites in the row with second coordinate `y`. -/
def rowSites (y : ZMod L) : Finset (Site L) := univ.filter (fun i => i.2=y)

open scoped Classical in
@[simp] theorem mem_rowSites (i : Site L) (y : ZMod L) : i ∈ rowSites y ↔ i.2=y := by
  simp [rowSites]

open scoped Classical in
theorem S_sum (y : ZMod L) (a : Word L) : S y a = ∑ x,sgn x y a := rfl

open scoped Classical in
theorem rowScore_read (y : ZMod L) : Reads (rowSites y) (S y) := by
  intro a b h
  unfold S rowScore
  exact sum_congr rfl (fun x _ => congrArg spin (h (x,y) (by simp)))

end
end C183Inference
