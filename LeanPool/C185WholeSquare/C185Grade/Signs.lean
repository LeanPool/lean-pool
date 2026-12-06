/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185Grade.Matching

/-!
# Signs in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace C185Grade
/-- A fixed-length word over the three observed edge codes. -/
abbrev Cell (m : ℕ) := C185Fine.Cell m

/-- The indicator that a single observation matches a wildcard or specified code. -/
def single (a x : Fin 3) : ℝ := if a=0 ∨ a=x then 1 else 0
/-- The coefficient used to recover one literal letter from the wildcard tests. -/
def sign (y a : Fin 3) : ℝ := if y = C185Ternary.blank then (if a = C185Ternary.blank then 1
  else -1) else if a = y then 1 else 0
/-- The indicator that a cell matches every letter specified by the test word. -/
def hits {m} (a x : Cell m) := ∏ i, single (a i) (x i)
/-- The product of the coordinate coefficients for recovering a literal word. -/
def signed {m} (y a : Cell m) := ∏ i, sign (y i) (a i)
/-- The mass of cells matching the given wildcard test. -/
def testMass {m} (p : Cell m → ℝ) (a : Cell m) := ∑ x, hits a x * p x

theorem ternary_inversion {m : ℕ} (p : Cell m → ℝ) (y : Cell m) :
    p y = ∑ a : Cell m, signed y a * testMass p a := by
  classical
  have one (b t : Fin 3) : (∑ a, sign b a * single a t) = if b=t then 1 else 0 := by
    fin_cases b <;> fin_cases t <;> norm_num [sign,single,Fin.sum_univ_succ]
  have id (x : Cell m) : (∑ a : Cell m, signed y a*hits a x) = if y=x then 1 else 0 := by
    unfold signed hits
    simp_rw [←Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin m) (a : Fin 3) => sign (y i) a * single a (x i))];
      simp_rw [one]
    by_cases h : y=x
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp only [testMass,Finset.mul_sum,←mul_assoc]; rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,id,ite_mul,one_mul,zero_mul]; simp

/-- A directed pair of adjacent vertices required by a nonblank test letter. -/
def arrows {m : ℕ} (a : Cell m) (i j : Fin (m + 1)) :=
  ∃ e : Fin m, (a e = C185Ternary.first ∧ i=e.castSucc ∧ j=e.succ) ∨ (a e = C185Ternary.second
    ∧ i=e.succ ∧ j=e.castSucc)

/-- The wildcard tests invert exactly to *all* ternary words, including recorded zeros.
Under the physical iid path, such a test is precisely the conjunction of its selected arrows. -/
theorem physical_test {m : ℕ} (a : Cell m) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c r s : ℝ} (H : C185Physical.LinearTail μ c r) (h1 : s ≤ 1) :
    testMass (C185Square.cellMass m μ s) a = raw (arrows a) μ s := by
  classical
  let S := Finset.univ.filter (fun x : Cell m => ∀ e, a e=0 ∨ a e=x e)
  have hit (x : Cell m) : hits a x = if x ∈ S then 1 else 0 := by
    by_cases h : x∈S
    · have hx := (Finset.mem_filter.mp h).2
      simp [hits,single,h,hx]
    · have hn : ¬ ∀ e, a e=0 ∨ a e=x e := fun hx => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
      obtain ⟨e,he⟩ := not_forall.mp hn
      rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
  have eq : testMass (C185Square.cellMass m μ s) a =
      (C185Square.oneBlock m μ).real (C185Square.cell m s ⁻¹' (↑S : Set _)) := by
    rw [←sum_measureReal_preimage_singleton S (f := C185Square.cell m s)
      (fun x _ => C185Square.measurable_cell m s (measurableSet_singleton x))]
    simp only [testMass,hit,ite_mul,one_mul,zero_mul,←Finset.sum_filter,C185Square.cellMass]
    simp
  rw [eq]; apply measureReal_congr
  have hb : ∀ᵐ x ∂(C185Square.oneBlock m μ), ∀ i, x i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin (m+1) => μ)
      i).quasiMeasurePreserving.ae H.supported
  filter_upwards [hb] with x hx
  change (C185Square.cell m s x ∈ S) ↔ ∀ i j, arrows a i j → x i < s*x j
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro g i j ⟨e,he⟩
    rcases he with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
    · exact (C185Square.code_one ..).mp ((g e).resolve_left (by simp [k]) |>.symm.trans k)
    · exact (C185Square.code_two h1 (hx _).1.le (hx _).1.le).mp
        ((g e).resolve_left (by simp [k]) |>.symm.trans k)
  · intro g e
    rcases show a e=0 ∨ a e=1 ∨ a e=2 by have := (a e).isLt; omega with k|k|k
    · exact .inl k
    · exact .inr (k.trans ((C185Square.code_one ..).mpr (g _ _ ⟨e,.inl ⟨k,rfl,rfl⟩⟩)).symm)
    · exact .inr (k.trans ((C185Square.code_two h1 (hx _).1.le (hx _).1.le).mpr
        (g _ _ ⟨e,.inr ⟨k,rfl,rfl⟩⟩)).symm)
end C185Grade
