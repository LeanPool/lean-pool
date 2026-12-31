/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.FiberLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic.DeriveCountable

/-! # Measurable Field

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open MeasureTheory Polynomial Set
/-- Field expressions generated from atoms and the unit by the displayed operations. -/
inductive Formula (A : Type) where
  | atom (a : A) | unit | neg (a : Formula A) | inv (a : Formula A)
  | add (a b : Formula A) | mul (a b : Formula A)
  deriving Countable
/-- Interpret a field expression in the complex numbers under a valuation of its atoms. -/
noncomputable def Formula.value {A : Type} (v : A → ℂ) : Formula A → ℂ
  | .atom a => v a | .unit => 1 | .neg e => -(e.value v) | .inv e => (e.value v)⁻¹
  | .add a b => a.value v+b.value v | .mul a b => a.value v*b.value v
theorem formula_surj {A : Type} (v : A → ℂ) {c : ℂ} (hc : c ∈ Subfield.closure (range v)) :
    ∃ f : Formula A, f.value v=c := by
  induction hc using Subfield.closure_induction with
  | mem a h => obtain ⟨i,rfl⟩ := h; exact ⟨.atom i,rfl⟩
  | one => exact ⟨.unit,rfl⟩
  | neg a _ h => obtain ⟨i,rfl⟩ := h; exact ⟨.neg i,rfl⟩
  | inv a _ h => obtain ⟨i,rfl⟩ := h; exact ⟨.inv i,rfl⟩
  | add a b _ _ ha hb => obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hb; exact ⟨.add i j,rfl⟩
  | mul a b _ _ ha hb => obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hb; exact ⟨.mul i j,rfl⟩
theorem measurable_value {A Z : Type} [MeasurableSpace Z] (v : A → Z → ℂ)
    (mv : ∀ i, Measurable (v i)) (f : Formula A) :
    Measurable (fun x => f.value (fun i => v i x)) := by
  induction f with
  | atom i => exact mv i
  | unit => exact measurable_const
  | neg _ h => exact h.neg
  | inv _ h => exact h.inv
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
/-- This *measurable* sufficient set handles coefficient fields depending
on a continuous context. Fiberwise a.e. assertions alone do not imply Fubini. -/
def Honest {A : Type} (v : A → ℂ) (t : ℝ) : Prop :=
  ∀ n (c : Fin n → Formula A) (j : Fin n),
    (∑ i, (c i).value v * (t:ℂ)^(i:ℕ)) = 0 → (c j).value v=0
theorem honest_meas {A Z : Type} [Countable A] [MeasurableSpace Z]
    (v : A → Z → ℂ) (mv : ∀ i, Measurable (v i)) :
    MeasurableSet {p : Z × ℝ | Honest (fun i => v i p.1) p.2} := by
  simp only [Honest,Set.ofPred_forall]
  apply MeasurableSet.iInter; intro n; apply MeasurableSet.iInter; intro c
  apply MeasurableSet.iInter; intro j
  have h (i : Fin n) : Measurable (fun p : Z × ℝ => (c i).value (fun k => v k p.1)) :=
    (measurable_value v mv (c i)).comp (measurable_fst (β:=ℝ))
  have e : Measurable (fun p : Z × ℝ => ∑ i, (c i).value (fun k => v k p.1) * (p.2:ℂ)^(i:ℕ)) :=
    Finset.measurable_fun_sum _ (fun i _ => (h i).mul ((Complex.continuous_ofReal.measurable.comp
      measurable_snd).pow_const _))
  convert (measurableSet_eq_fun e (measurable_const (a:=(0:ℂ)))).compl.union (measurableSet_eq_fun
    (h j) (measurable_const (a:=(0:ℂ)))) using 1; ext p; simp; tauto
theorem ae_honest {A : Type} [Countable A] (v : A → ℂ) : ∀ᵐ t : ℝ, Honest v t := by
  classical
  apply ae_all_iff.mpr; intro n; apply ae_all_iff.mpr; intro c; apply ae_all_iff.mpr; intro j
  by_cases e : (c j).value v=0
  · exact Filter.Eventually.of_forall (fun _ _ => e)
  let p : ℂ[X] := ∑ i, C ((c i).value v)*X^(i:ℕ)
  have pz : p≠0 := by
    intro z
    apply e
    simpa [p, coeff_C_mul, coeff_X_pow, Fin.val_eq_val] using
      congrArg (fun f : ℂ[X] => f.coeff j) z
  have fin := (finite_setOfPred_isRoot pz).preimage Complex.ofReal_injective.injOn
  filter_upwards [fin.countable.ae_notMem (volume : Measure ℝ)] with x hx
  intro eq
  exact (hx (by simpa [Polynomial.IsRoot,p,eval_finsetSum] using eq)).elim
theorem honest_trans {A : Type} (v : A → ℂ) {t : ℝ} (H : Honest v t) :
    Transcendental (Subfield.closure (range v)) (t:ℂ) := by
  rintro ⟨p,pz,he⟩
  let n := p.natDegree+1
  choose c hc using (fun i : Fin n => formula_surj v (p.coeff i).property)
  have eq : (∑ i, (c i).value v * (t:ℂ)^(i:ℕ))=0 := by
    simp only [hc]
    rw [Polynomial.aeval_eq_sum_range,←Fin.sum_univ_eq_sum_range] at he
    exact he
  let j : Fin n := ⟨p.natDegree,by dsimp [n];omega⟩
  have h := H n c j eq
  rw [hc] at h
  exact (Polynomial.leadingCoeff_ne_zero.mpr pz) (Subtype.ext h)
end C179F
