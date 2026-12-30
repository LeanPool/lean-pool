/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.DirSeries

/-! # Bounded Euler data and their L-functions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open DirSeries Filter
open scoped Topology ComplexConjugate

open scoped Classical in
/-- The prime power `p^k` represented by `q`. -/
def ppn (q : PP) : ℕ := q.p.val ^ q.k

open scoped Classical in
lemma ppn_pos (q : PP) : 0 < ppn q := pow_pos q.p.prop.pos _
open scoped Classical in
lemma ppn_one (q : PP) : 1 < ppn q := one_lt_pow₀ q.p.prop.one_lt q.k_pos.ne'

open scoped Classical in
lemma ppn_log (q : PP) : Real.log (ppn q) = q.y := by
  rw [ppn,Nat.cast_pow,Real.log_pow]; rfl

open scoped Classical in
/-- The Dirichlet weight `n^(-s)`, written `exp (-s log n)`. -/
def wt (s : ℂ) (n : ℕ) := Complex.exp (-s * Real.log n)

open scoped Classical in
lemma wt_ne (s : ℂ) (n : ℕ) : wt s n ≠ 0 := Complex.exp_ne_zero _
open scoped Classical in
@[simp] lemma wt_one (s : ℂ) : wt s 1 = 1 := by simp [wt]

open scoped Classical in
lemma wt_mul (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    wt s (m*n) = wt s m * wt s n := by
  rw [wt,wt,wt,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Complex.ofReal_add,mul_add,Complex.exp_add]

open scoped Classical in
lemma wt_pow (s : ℂ) (m n : ℕ) : wt s (m^n) = wt s m ^ n := by
  rw [wt,wt,Nat.cast_pow,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_left_comm,Complex.exp_natCast_mul]

open scoped Classical in
lemma norm_wt (s : ℂ) (n : ℕ) : ‖wt s n‖ = Real.exp (-s.re * Real.log n) := by
  rw [wt,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

open scoped Classical in
lemma norm_wt_lt {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 < n) : ‖wt s n‖ < 1 := by
  rw [norm_wt,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by simpa) (Real.log_pos (by exact_mod_cast hn))

open scoped Classical in
/-- The complex vector space of bounded functions on prime powers. -/
def boundedEcho : Submodule ℂ (PP → ℂ) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖f q‖ ≤ C}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨C,h,hf⟩ ⟨D,j,hg⟩
    exact ⟨_,add_nonneg h j,fun q ↦ (norm_add_le ..).trans (add_le_add (hf q) (hg q))⟩
  smul_mem' := by
    rintro c f ⟨C,h,hf⟩
    exact ⟨_,mul_nonneg (norm_nonneg c) h,fun q ↦ by
      rw [Pi.smul_apply,norm_smul]; gcongr; exact hf _⟩

open scoped Classical in
/-- A bounded complex-valued function on prime powers. -/
def Echo := ↥boundedEcho

open scoped Classical in
instance : AddCommGroup Echo := inferInstanceAs (AddCommGroup ↥boundedEcho)
open scoped Classical in
instance : Module ℂ Echo := inferInstanceAs (Module ℂ ↥boundedEcho)
open scoped Classical in
instance : FunLike Echo PP ℂ where
  coe E := E.val
  coe_injective _ _ := Subtype.ext

namespace Echo

variable (E F : Echo)

open scoped Classical in
@[ext] lemma ext {E F : Echo} (h : ∀ q, E q = F q) : E = F := DFunLike.ext _ _ h

open scoped Classical in
lemma bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖E q‖ ≤ C := E.property

open scoped Classical in
/-- Evaluation at the prime power `q`, as a linear map. -/
def eval (q : PP) : Echo →ₗ[ℂ] ℂ where
  toFun E := E q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
@[simp] lemma zero_apply (q : PP) : (0 : Echo) q = 0 := rfl
open scoped Classical in
@[simp] lemma add_apply (q : PP) : (E+F) q = E q + F q := rfl
open scoped Classical in
@[simp] lemma neg_apply (q : PP) : (-E) q = -E q := rfl
open scoped Classical in
@[simp] lemma sub_apply (q : PP) : (E-F) q = E q - F q := rfl
open scoped Classical in
@[simp] lemma smul_apply (c : ℂ) (q : PP) : (c • E) q = c * E q := rfl
open scoped Classical in
@[simp] lemma nsmul_apply (n : ℕ) (q : PP) : (n • E) q = n • E q := rfl
open scoped Classical in
@[simp] lemma sum_apply {ι : Type*} (t : Finset ι) (f : ι → Echo) (q : PP) :
    (∑ i ∈ t, f i) q = ∑ i ∈ t, f i q := map_sum (eval q) f t

open scoped Classical in
/-- The complex conjugate of an echo. -/
def bar : Echo := ⟨fun q ↦ conj (E q), by
  obtain ⟨C,h,b⟩ := E.bound
  exact ⟨_,h,fun q ↦ by simpa using b q⟩⟩

open scoped Classical in
@[simp] lemma bar_apply (q : PP) : E.bar q = conj (E q) := rfl
open scoped Classical in
@[simp] lemma bar_bar : E.bar.bar = E := by ext; simp

open scoped Classical in
/-- Dirichlet-series coefficient of the logarithm. -/
def logWt (q : PP) := E q / q.k

open scoped Classical in
/-- The L-function `exp` of the Dirichlet total of `E.logWt` at `s`. -/
def L (s : ℂ) := Complex.exp (total E.logWt s)
open scoped Classical in
/-- The Dirichlet total of `diff E.logWt` at `s`. -/
def slope (s : ℂ) := total (diff E.logWt) s

open scoped Classical in
lemma L_ne (s : ℂ) : E.L s ≠ 0 := Complex.exp_ne_zero _

variable {σ : ℝ} {s : ℂ}

open scoped Classical in
lemma log_abs (h : 1 < σ) : Abs E.logWt σ := by
  obtain ⟨_,hC,b⟩ := E.bound
  apply abs_of_bound h _ hC
  intro q
  rw [logWt,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast q.k_pos)).trans (b q)

open scoped Classical in
lemma slope_abs (h : 1 < σ) : Abs (diff E.logWt) σ :=
  let ⟨_,l,r⟩ := exists_between h
  (E.log_abs l).diff r

open scoped Classical in
lemma diff_logWt (q : PP) : diff E.logWt q = E q * PNT.logp q.p := by
  rw [diff,logWt,PP.y,Complex.ofReal_mul,Complex.ofReal_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast q.k_pos.ne')]

open scoped Classical in
lemma slope_hasSum (h : 1 < s.re) :
    HasSum (fun q ↦ E q * (PNT.logp q.p * wt s (ppn q))) (E.slope s) := by
  refine (E.slope_abs h).hasSum.congr_fun (fun q ↦ ?_)
  rw [term,diff_logWt,wt,ppn_log,mul_assoc]

open scoped Classical in
lemma hasDerivAt (h : 1 < s.re) : HasDerivAt E.L (E.L s * -E.slope s) s :=
  let ⟨_,l,r⟩ := exists_between h
  ((E.log_abs l).hasDerivAt r).cexp

open scoped Classical in
lemma L_add (h : 1 < s.re) : (E+F).L s = E.L s * F.L s := by
  rw [L,L,L,← Complex.exp_add]
  congr 1
  refine ((E+F).log_abs h).hasSum.unique
    (((E.log_abs h).hasSum.add (F.log_abs h).hasSum).congr_fun (fun q ↦ ?_))
  simp [term,logWt,add_div,add_mul]

open scoped Classical in
@[simp] lemma L_zero (s : ℂ) : (0 : Echo).L s = 1 := by simp [L,total,term,logWt]

open scoped Classical in
lemma L_neg (h : 1 < s.re) : (-E).L s = (E.L s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← L_add _ _ h,neg_add_cancel,L_zero])

open scoped Classical in
lemma L_sub (h : 1 < s.re) : (E-F).L s = E.L s / F.L s := by
  rw [sub_eq_add_neg,L_add _ _ h,L_neg _ h,div_eq_mul_inv]

open scoped Classical in
lemma L_sum {ι : Type*} (t : Finset ι) (f : ι → Echo) (h : 1 < s.re) :
    (∑ i ∈ t, f i).L s = ∏ i ∈ t, (f i).L s := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi,L_add _ _ h,ih,Finset.prod_insert hi]

open scoped Classical in
lemma L_bar (s : ℂ) : E.bar.L s = conj (E.L (conj s)) := by
  rw [L,L,← Complex.exp_conj,total,total,tsum_congr (g := fun q ↦
    conj (term E.logWt (conj s) q)) _,← RCLike.conj_tsum]
  intro q
  simp [term,logWt,← Complex.exp_conj]

open scoped Classical in
lemma L_lower (h : 1 < σ) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, σ ≤ s.re → c ≤ ‖E.L s‖ := by
  let B q := ‖E.logWt q‖ * Real.exp (-σ * q.y)
  refine ⟨_,Real.exp_pos (-(∑' q, B q)), fun s hs ↦ ?_⟩
  rw [L,Complex.norm_exp,Real.exp_le_exp]
  apply le_trans _ ((abs_le.mp (Complex.abs_re_le_norm _)).1)
  rw [neg_le_neg_iff,total]
  apply (norm_tsum_le_tsum_norm (E.log_abs (h.trans_le hs)).sum.norm).trans
  apply (E.log_abs (h.trans_le hs)).sum.norm.tsum_le_tsum _ (E.log_abs h)
  intro q
  rw [norm_term]
  gcongr
  exact q.y_pos.le

end Echo

open scoped Classical in
/-- Bounded completely multiplicative twist. -/
structure MultWt where
  /-- The multiplicative map `ℕ →* ℂ`. -/
  hom : ℕ →* ℂ
  bound : ∀ n, ‖hom n‖ ≤ 1

namespace MultWt

open scoped Classical in
instance : FunLike MultWt ℕ ℂ where
  coe χ := χ.hom
  coe_injective := by rintro ⟨χ,_⟩ ⟨ψ,_⟩ h; cases DFunLike.coe_injective h; rfl

open scoped Classical in
instance : MonoidHomClass MultWt ℕ ℂ where
  map_one χ := map_one χ.hom
  map_mul χ := map_mul χ.hom

open scoped Classical in
/-- The multiplicative weight that is `0` on multiples of `p` and `1` otherwise. -/
def skip (p : Nat.Primes) : MultWt where
  hom :=
    { toFun := fun n ↦ if p.val ∣ n then 0 else 1
      map_one' := ite_eq_right p.prop.not_dvd_one
      map_mul' := by
        intro x y
        by_cases h : p.val ∣ x <;> simp [p.prop.dvd_mul,h] }
  bound n := by change ‖if p.val ∣ n then (0 : ℂ) else 1‖ ≤ _; split <;> simp

open scoped Classical in
lemma skip_eq (p : Nat.Primes) (n : ℕ) :
    skip p n = if p.val ∣ n then 0 else 1 := rfl

open scoped Classical in
lemma skip_ppn (p : Nat.Primes) (q : PP) :
    skip p (ppn q) = if q.p = p then 0 else 1 := by
  have e : p.val ∣ ppn q ↔ q.p = p := by
    constructor
    · intro h
      exact (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.p.prop).mp
        (p.prop.dvd_of_dvd_pow h))).symm
    · rintro rfl; exact dvd_pow_self _ q.k_pos.ne'
  simp only [skip_eq,e]

end MultWt

open scoped Classical in
lemma MultWt.le_one (χ : MultWt) (n : ℕ) : ‖χ n‖ ≤ 1 := χ.bound n

open scoped Classical in
/-- The twist of an echo by a multiplicative weight, evaluated at the prime power. -/
def Echo.twist (χ : MultWt) : Echo →+ Echo where
  toFun E := ⟨fun q ↦ χ (ppn q) * E q, by
    obtain ⟨C,h,b⟩ := E.bound
    exact ⟨_,h,fun q ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.le_one _)).trans (b _)⟩⟩
  map_zero' := Echo.ext (fun _ ↦ mul_zero _)
  map_add' _ _ := Echo.ext (fun _ ↦ mul_add ..)

open scoped Classical in
lemma Echo.twist_apply (χ : MultWt) (E : Echo) (q : PP) :
    twist χ E q = χ (ppn q) * E q := rfl

end OAI.NumberTheory.RankCircuits.XL.Seed
