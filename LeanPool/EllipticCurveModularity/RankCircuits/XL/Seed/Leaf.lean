/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.EchoCoeff
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import LeanPool.EllipticCurveModularity.Support.Algebra.Order.MultiplicationBounds

/-! # Elementary echo corresponding to one Euler factor -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open DirSeries Filter
open scoped Topology ComplexConjugate

open scoped Classical in
/-- The data of one Euler factor: a prime, a positive degree and a complex coefficient of norm at
most `1`. -/
structure Leaf where
  /-- The underlying rational prime. -/
  p : Nat.Primes
  /-- The degree, so that the norm is `p ^ f`. -/
  f : ℕ
  pos : 0 < f
  /-- The complex coefficient of the Euler factor. -/
  u : ℂ
  bound : ‖u‖ ≤ 1

namespace Leaf

variable (a : Leaf)

open scoped Classical in
/-- The norm `p ^ f` of the Euler factor. -/
def n : ℕ := a.p.val ^ a.f
open scoped Classical in
lemma n_one : 1 < a.n := one_lt_pow₀ a.p.prop.one_lt a.pos.ne'
open scoped Classical in
lemma n_pos : 0 < a.n := lt_trans zero_lt_one a.n_one

open scoped Classical in
/-- The coefficient at a prime power `q`: `f * u ^ (k / f)` if `q.p = p` and `f ∣ k`, else `0`. -/
def wtAt (q : PP) :=
  if q.p = a.p ∧ a.f ∣ q.k then a.f * a.u ^ (q.k / a.f) else 0

open scoped Classical in
lemma wtAt_bound (q : PP) : ‖a.wtAt q‖ ≤ a.f := by
  unfold wtAt
  split
  · rw [norm_mul,Complex.norm_natCast,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) a.bound)
  · simp

open scoped Classical in
/-- The echo whose coefficients are the weights of this Euler factor. -/
def echo : Echo := ⟨a.wtAt,_,Nat.cast_nonneg _,a.wtAt_bound⟩

open scoped Classical in
lemma echo_apply (q : PP) : a.echo q =
    if q.p = a.p ∧ a.f ∣ q.k then a.f * a.u ^ (q.k / a.f) else 0 := rfl

open scoped Classical in
lemma echo_zero (h : a.u = 0) : a.echo = 0 := by
  apply Echo.ext
  intro q
  rw [echo_apply,h,Echo.zero_apply]
  split
  · rw [zero_pow (Nat.div_pos (Nat.le_of_dvd q.k_pos ‹_ ∧ _›.2) a.pos).ne',mul_zero]
  rfl

open scoped Classical in
/-- The Euler polynomial `1 - u * wt s n`. -/
def pol (s : ℂ) := 1 - a.u * wt s a.n

open scoped Classical in
lemma psmall {s : ℂ} (h : 0 < s.re) : ‖a.u * wt s a.n‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) a.bound)
    (norm_wt_lt h a.n_one)

open scoped Classical in
lemma pol_ne {s : ℂ} (h : 0 < s.re) : a.pol s ≠ 0 :=
  sub_ne_zero.mpr fun e ↦ (psmall a h).ne (by rw [← e, norm_one])

open scoped Classical in
lemma diff_pol : Differentiable ℂ a.pol := by unfold pol wt; fun_prop

open scoped Classical in
lemma hasSum {s : ℂ} (h : 0 < s.re) :
    HasSum (term a.echo.logWt s) (-Complex.log (a.pol s)) := by
  let i (j : ℕ) : PP := (a.p,⟨a.f * (j+1),mul_pos a.pos (Nat.succ_pos _)⟩)
  have inj : Function.Injective i := by
    intro j k h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left a.pos (congrArg PP.k h))
  rw [← inj.hasSum_iff]
  · have hs : HasSum (fun j : ℕ ↦ (a.u * wt s a.n)^(j+1) / ((j+1 : ℕ) : ℂ))
        (-Complex.log (a.pol s)) := by
      simpa [pol] using (hasSum_nat_add_iff' 1).mpr
        (Complex.hasSum_taylorSeries_neg_log (a.psmall h))
    apply hs.congr_fun
    intro j
    rw [Function.comp_apply,term,Echo.logWt,echo_apply,
      ite_eq_left (show (i j).p = a.p ∧ a.f ∣ (i j).k from ⟨rfl,dvd_mul_right ..⟩),
      ← ppn_log,← wt]
    have e : ppn (i j) = a.n ^ (j+1) := pow_mul ..
    rw [e, wt_pow, mul_pow, show (i j).k = a.f * (j+1) from rfl,
      Nat.mul_div_cancel_left _ a.pos,Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr a.pos.ne'), div_mul_eq_mul_div]
  · intro q hq
    rw [term,Echo.logWt,echo_apply,ite_eq_right,zero_div,zero_mul]
    rintro ⟨hp,j,e⟩
    cases j with
    | zero => rw [mul_zero] at e; exact q.k_pos.ne' e
    | succ j => exact hq ⟨j,Prod.ext hp.symm (Subtype.ext e.symm)⟩

open scoped Classical in
lemma L_eq {s : ℂ} (h : 0 < s.re) : a.echo.L s = (a.pol s)⁻¹ := by
  rw [Echo.L,total,(a.hasSum h).tsum_eq, Complex.exp_neg,Complex.exp_log (a.pol_ne h)]

open scoped Classical in
lemma coeff_sub (E : Echo) (m : ℕ) :
    (E - a.echo).coeff m = E.coeff m - a.u * pushCoeff a.n E.coeff m := by
  apply Echo.coeff_eq _ (f := fun m ↦ E.coeff m - a.u * pushCoeff a.n E.coeff m)
  · simp [pushCoeff]
  intro s hs
  rw [Echo.L_sub _ _ hs,L_eq _ (by linarith),div_inv_eq_mul,pol,mul_sub,mul_one,
    mul_left_comm (E.L s)]
  have h := E.hasSum hs
  exact (h.sub ((hasSum_push a.n_pos E.coeff_zero h).mul_left a.u)).congr_fun
    (fun m ↦ by rw [sub_mul,mul_assoc])

open scoped Classical in
/-- The Euler factor with complex conjugate coefficient. -/
def bar : Leaf := { a with u := conj a.u, bound := by simpa using a.bound }

open scoped Classical in
lemma echo_bar : a.bar.echo = a.echo.bar := by
  apply Echo.ext
  intro q
  simp only [Echo.bar_apply,echo_apply,bar]
  split <;> simp

open scoped Classical in
/-- The Euler factor with coefficient multiplied by `χ` at its norm. -/
def twisted (χ : MultWt) : Leaf :=
  { a with
    u := χ a.n * a.u
    bound := by
      rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (χ.le_one _)
          (norm_nonneg _) a.bound }

open scoped Classical in
lemma echo_twisted (χ : MultWt) : (a.twisted χ).echo = Echo.twist χ a.echo := by
  apply Echo.ext
  intro q
  simp only [Echo.twist_apply,echo_apply,twisted]
  split
  next h =>
    have e : ppn q = a.n ^ (q.k / a.f) := by
      rw [ppn,h.1,n, ← pow_mul,Nat.mul_div_cancel' h.2]
    rw [mul_pow,e,map_pow,mul_left_comm]
  rw [mul_zero]

end Leaf

open scoped Classical in
/-- `z` is a root of unity. -/
def Spark (z : ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ z^n = 1

open scoped Classical in
lemma Spark.norm {z : ℂ} (h : Spark z) : ‖z‖ = 1 :=
  let ⟨_,hn,e⟩ := h
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp (by rw [← norm_pow,e,norm_one,one_pow])

open scoped Classical in
lemma Spark.conj {z : ℂ} (h : Spark z) : Spark (conj z) :=
  let ⟨_,hn,e⟩ := h
  ⟨_,hn,by rw [← map_pow,e,map_one]⟩

namespace Echo

open scoped Classical in
/-- Finite integer combinations of root-of-unity leaves. -/
def finitePart : AddSubgroup Echo :=
  AddSubgroup.closure {E | ∃ a : Leaf, Spark a.u ∧ E = a.echo}

open scoped Classical in
lemma leaf_finite (a : Leaf) (h : Spark a.u) : a.echo ∈ finitePart :=
  AddSubgroup.subset_closure ⟨a,h,rfl⟩

open scoped Classical in
/-- Induction by addition and negation. -/
lemma finite_ind {P : Echo → Prop} {E : Echo} (h : E ∈ finitePart)
    (leaf : ∀ a : Leaf, Spark a.u → P a.echo)
    (zero : P 0)
    (add : ∀ E F, E ∈ finitePart → F ∈ finitePart → P E → P F → P (E+F))
    (neg : ∀ E, E ∈ finitePart → P E → P (-E)) : P E :=
  AddSubgroup.closure_induction (p := fun E _ ↦ P E)
    (by rintro _ ⟨a,h,rfl⟩; exact leaf _ h) zero add neg h

open scoped Classical in
/-- The component of an echo at `p`: the echo minus its twist by `MultWt.skip p`. -/
def part (p : Nat.Primes) : Echo →+ Echo :=
  AddMonoidHom.id _ - twist (MultWt.skip p)

open scoped Classical in
lemma part_apply (p : Nat.Primes) (E : Echo) (q : PP) :
    part p E q = if q.p = p then E q else 0 := by
  change E q - MultWt.skip p (ppn q) * E q = _
  rw [MultWt.skip_ppn]
  split <;> simp

open scoped Classical in
lemma part_leaf (p : Nat.Primes) (a : Leaf) :
    part p a.echo = if a.p = p then a.echo else 0 := by
  ext q
  rw [part_apply]
  by_cases h : q.p = a.p
  · rw [h]; split <;> rfl
  split_ifs <;> simp [Leaf.echo_apply,h]

open scoped Classical in
/-- The additive subgroup of echoes whose component at every prime lies in `finitePart`. -/
def organic : AddSubgroup Echo where
  carrier := {E | ∀ p, part p E ∈ finitePart}
  zero_mem' p := by rw [map_zero]; exact zero_mem _
  add_mem' h j p := by rw [map_add]; exact add_mem (h p) (j p)
  neg_mem' h p := by rw [map_neg]; exact neg_mem (h p)

open scoped Classical in
lemma mem_organic {E : Echo} :
    E ∈ organic ↔ ∀ p, part p E ∈ finitePart := .rfl

open scoped Classical in
lemma finite_le : finitePart ≤ organic := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨a,h,rfl⟩ p
  rw [part_leaf]
  split
  · exact leaf_finite _ h
  · exact zero_mem _

open scoped Classical in
lemma bar_zero : (0 : Echo).bar = 0 := by ext; simp
open scoped Classical in
lemma bar_add (E F : Echo) : (E+F).bar = E.bar + F.bar := by ext; simp
open scoped Classical in
lemma bar_neg (E : Echo) : (-E).bar = -E.bar := by ext; simp

open scoped Classical in
lemma bar_organic {E : Echo} (h : E ∈ organic) : E.bar ∈ organic := by
  intro p
  rw [show part p E.bar = (part p E).bar by
    ext; rw [part_apply,bar_apply,bar_apply,part_apply]; split <;> simp]
  refine finite_ind (P := fun X ↦ X.bar ∈ finitePart) (h p) (fun a ha ↦ ?_) ?_ ?_ ?_
  · rw [← Leaf.echo_bar]
    exact leaf_finite _ ha.conj
  · rw [bar_zero]; exact zero_mem _
  · intro _ _ _ _ h j; rw [bar_add]; exact add_mem h j
  · intro _ _ h; rw [bar_neg]; exact neg_mem h

open scoped Classical in
lemma finite_of_sparse {E : Echo} (h : E ∈ organic) (t : Finset Nat.Primes)
    (vanish : ∀ q : PP, q.p ∉ t → E q = 0) : E ∈ finitePart := by
  have : E = ∑ p ∈ t, part p E := by
    ext q
    simp only [sum_apply,part_apply,Finset.sum_ite_eq]
    split
    · rfl
    · exact vanish q ‹_›
  rw [this]
  exact sum_mem (fun p _ ↦ h p)

open scoped Classical in
lemma coeff_integral {E : Echo} (h : E ∈ organic) (R : Subring ℂ)
    (incl : ∀ z, Spark z → z ∈ R) (n : ℕ) : E.coeff n ∈ R := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [coeff_zero]; exact zero_mem _
    by_cases one : n = 1
    · rw [one,coeff_one]; exact one_mem _
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    let l : Nat.Primes := ⟨p,hp⟩
    have shift (F : Echo) (hf : F ∈ finitePart) :
        ∀ X ∈ organic, (X-F).coeff n ∈ R ↔ X.coeff n ∈ R := by
      refine finite_ind (P := fun Y ↦ ∀ X ∈ organic, (X-Y).coeff n ∈ R ↔ X.coeff n ∈ R)
        hf ?_ (by simp) ?_ ?_
      · intro a s X hx
        rw [Leaf.coeff_sub]
        have t : pushCoeff a.n X.coeff n ∈ R := by
          unfold pushCoeff
          split
          · exact ih _ (Nat.div_lt_self hn a.n_one) hx
          · exact zero_mem _
        have j := R.mul_mem (incl _ s) t
        exact ⟨fun h ↦ by simpa using add_mem h j, fun h ↦ sub_mem h j⟩
      · intro _ _ m _ f g X hx
        rw [← sub_sub, g _ (sub_mem hx (finite_le m)), f _ hx]
      · intro Y m f X hx
        rw [sub_neg_eq_add,← f _ (add_mem hx (finite_le m)),add_sub_cancel_right]
    rw [← shift _ (h l) _ h]
    rw [coeff_fade _ l (fun q e ↦ by rw [sub_apply,part_apply,ite_eq_left e,sub_self]) d]
    exact zero_mem _

end Echo

end OAI.NumberTheory.RankCircuits.XL.Seed
