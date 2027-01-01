/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Block
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! # The normalized repair as a block in one extra variable -/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
namespace Dugue
open MvPowerSeries Real Finset

variable {σ : Type} {A U V : MvPowerSeries σ ℝ} {x : σ → ℝ}

/-- Evaluation of a monomial with finitely many nonzero exponents. -/
def monWeight (x : σ → ℝ) (d : σ →₀ ℕ) : ℝ := d.prod (fun i n => x i ^ n)

@[simp] theorem monWeight_zero (x : σ → ℝ) : monWeight x 0 = 1 := by
  simp [monWeight]

@[simp] theorem monWeight_one (d : σ →₀ ℕ) : monWeight (fun _ => 1) d = 1 := by
  simp [monWeight, Finsupp.prod]

theorem monWeight_const (R : ℝ) (d : σ →₀ ℕ) :
    monWeight (fun _ => R) d = R ^ d.sum (fun _ k => k) := by
  simp only [monWeight, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

theorem monWeight_add (x : σ → ℝ) (d e : σ →₀ ℕ) :
    monWeight x (d+e) = monWeight x d * monWeight x e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monWeight_abs (x : σ → ℝ) (d : σ →₀ ℕ) :
    monWeight (fun i => |x i|) d = |monWeight x d| := by
  simp only [monWeight, Finsupp.prod, Finset.abs_prod, abs_pow]

theorem monWeight_nonneg (hx : ∀ i, 0 ≤ x i) (d : σ →₀ ℕ) : 0 ≤ monWeight x d :=
  prod_nonneg fun i _ => pow_nonneg (hx i) _

theorem monWeight_option (x : Option σ → ℝ) (d : Option σ →₀ ℕ) :
    monWeight x d = x none ^ d none * monWeight (x ∘ some) d.some :=
  Finsupp.prod_option_index d (fun i n => x i ^ n)
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- The coefficients sum unconditionally to `a` at the real argument `x`. -/
def HasValue (A : MvPowerSeries σ ℝ) (x : σ → ℝ) (a : ℝ) : Prop :=
  HasSum (fun d => coeff d A * monWeight x d) a

variable {a b : ℝ}

theorem HasValue.one (x : σ → ℝ) : HasValue 1 x 1 := by
  refine (hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℝ)).congr_fun ?_
  intro d
  by_cases hd : d = 0 <;> simp [coeff_one, hd]

theorem HasValue.smul (h : HasValue A x a) (c : ℝ) : HasValue (c • A) x (c*a) := by
  unfold HasValue at *
  simpa only [coeff_smul, mul_assoc] using h.mul_left c

theorem HasValue.mul (hA : HasValue A x a) (hU : HasValue U x b) :
    HasValue (A * U) x (a*b) := by
  unfold HasValue at *
  have h := hA.mul hU (summable_mul_of_summable_norm
    (f := fun d => coeff d A * monWeight x d) (g := fun d => coeff d U * monWeight x d)
    (by simpa only [Real.norm_eq_abs] using hA.summable.abs)
    (by simpa only [Real.norm_eq_abs] using hU.summable.abs))
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h).sigma ?_
  intro d
  rw [coeff_mul, Finset.sum_mul, ← Finset.sum_finset_coe]
  refine (hasSum_fintype _).congr_fun ?_
  rintro ⟨p, hp⟩
  change coeff p.1 A * monWeight x p.1 * (coeff p.2 U * monWeight x p.2) =
    coeff p.1 A * coeff p.2 U * monWeight x d
  rw [← mem_antidiagonal.mp hp, monWeight_add]
  ring

theorem HasValue.pow (hA : HasValue A x a) (n : ℕ) : HasValue (A^n) x (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one x
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hA

theorem HasValue.sum {ι : Type*} {s : Finset ι} {F : ι → MvPowerSeries σ ℝ} {f : ι → ℝ}
    (h : ∀ i ∈ s, HasValue (F i) x (f i)) : HasValue (∑ i ∈ s, F i) x (∑ i ∈ s, f i) := by
  unfold HasValue at *
  simp only [map_sum, Finset.sum_mul]
  exact hasSum_sum h

theorem HasValue.repaired {u v : ℝ} (hA : HasValue A x a)
    (hU : HasValue U x u) (hV : HasValue V x v) (H τ ℓ : ℝ) (n : ℕ) :
    HasValue (Dugue.repaired H τ ℓ A U V n) x (Dugue.repaired H τ ℓ a u v n) :=
  hA.mul (HasValue.sum fun p _ => ((hU.pow p.1).mul (hV.pow p.2)).smul _)

theorem EntireCoeffs.hasValue [Finite σ] (hA : EntireCoeffs A) (x : σ → ℝ) :
    ∃ a, HasValue A x a := by
  let := Fintype.ofFinite σ
  let R := ∑ i, |x i|
  have hR : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hx : ∀ i, |x i| ≤ R := fun i =>
    single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  change Summable _
  refine Summable.of_norm_bounded (hA R hR) fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, ← monWeight_abs, ← monWeight_const]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hx i) (d i))) (abs_nonneg _)

private theorem powSeriesUnique {f : ℝ → ℝ} {c e : ℕ → ℝ}
    (hc : ∀ y : ℝ, HasSum (fun n => c n * y ^ n) (f y))
    (he : ∀ y : ℝ, HasSum (fun n => e n * y ^ n) (f y)) (n : ℕ) : c n = e n := by
  have h (d : ℕ → ℝ) (hd : ∀ y : ℝ, HasSum (fun n => d n * y ^ n) (f y)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun y => ?_
    simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using hd y
  have hce := (h c hc).eq_formalMultilinearSeries (h e he)
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun s => FormalMultilinearSeries.coeff s n) hce

private theorem realCauchy {c e : ℕ → ℝ} {y u v : ℝ}
    (hc : HasSum (fun n => c n * y ^ n) u) (he : HasSum (fun n => e n * y ^ n) v) :
    HasSum (fun n => (∑ ij ∈ antidiagonal n, c ij.1 * e ij.2) * y ^ n) (u*v) := by
  have hp := hc.mul he (summable_mul_of_summable_norm
    (f := fun n => c n * y ^ n) (g := fun n => e n * y ^ n)
    (by simpa only [Real.norm_eq_abs] using hc.summable.abs)
    (by simpa only [Real.norm_eq_abs] using he.summable.abs))
  refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hp).sigma ?_
  intro d
  rw [Finset.sum_mul, ← Finset.sum_finset_coe]
  refine (hasSum_fintype _).congr_fun ?_
  rintro ⟨p, hp⟩
  change c p.1 * y^p.1 * (e p.2 * y^p.2) = c p.1 * e p.2 * y^d
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

private theorem realSliceAdd (H r a s b U V : ℝ) (n : ℕ) :
    repairSlice H (r+s) (a+b) U V n =
    ∑ ij ∈ antidiagonal n, repairSlice H r a U V ij.1 * repairSlice H s b U V ij.2 := by
  refine powSeriesUnique (hasSum_repairSlice H (r+s) (a+b) U V)
    (e := fun k => ∑ ij ∈ antidiagonal k,
      repairSlice H r a U V ij.1 * repairSlice H s b U V ij.2) ?_ n
  intro y
  have h := realCauchy (hasSum_repairSlice H r a U V y) (hasSum_repairSlice H s b U V y)
  rw [← Real.exp_add] at h
  convert h using 2
  ring

private theorem map_repairSlice {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (H r a : ℝ) (U V : R) (n : ℕ) :
    f (repairSlice H r a U V n) = repairSlice H r a (f U) (f V) n := by
  simp only [repairSlice, map_sum, map_smul, map_mul, map_pow]

theorem repairSlice_add {R : Type*} [CommRing R] [Algebra ℝ R]
    (H r a s b : ℝ) (U V : R) (n : ℕ) :
    repairSlice H (r+s) (a+b) U V n =
    ∑ ij ∈ antidiagonal n, repairSlice H r a U V ij.1 * repairSlice H s b U V ij.2 := by
  let X : MvPolynomial Bool ℝ := MvPolynomial.X false
  let Y : MvPolynomial Bool ℝ := MvPolynomial.X true
  have hp : repairSlice H (r+s) (a+b) X Y n =
      ∑ ij ∈ antidiagonal n, repairSlice H r a X Y ij.1 * repairSlice H s b X Y ij.2 := by
    apply MvPolynomial.funext
    intro z
    change MvPolynomial.aeval z _ = MvPolynomial.aeval z _
    simp only [map_sum, map_mul, map_repairSlice]
    exact realSliceAdd _ _ _ _ _ _ _ _
  let z : Bool → R := fun b => if b then V else U
  have h := congrArg (MvPolynomial.aeval (R := ℝ) z) hp
  simpa only [map_sum, map_mul, map_repairSlice, X, Y, MvPolynomial.aeval_X, z, Bool.false_eq_true,
    ↓reduceIte] using h

/-- The fresh variable has index `none`. -/
def joinRows (P : ℕ → MvPowerSeries σ ℝ) : MvPowerSeries (Option σ) ℝ :=
  fun d => coeff d.some (P (d none))

theorem coeff_joinRows (P : ℕ → MvPowerSeries σ ℝ) (d : Option σ →₀ ℕ) :
    coeff d (joinRows P) = coeff d.some (P (d none)) := rfl

theorem coeff_joinRows_pair (P : ℕ → MvPowerSeries σ ℝ) (n : ℕ) (d : σ →₀ ℕ) :
    coeff (Finsupp.optionEquiv.symm (n,d)) (joinRows P) = coeff d (P n) := by
  change (fun p : ℕ × (σ →₀ ℕ) => coeff p.2 (P p.1))
    (Finsupp.optionEquiv (Finsupp.optionEquiv.symm (n,d))) = _
  rw [Equiv.apply_symm_apply]

theorem joinRows_mul (P Q : ℕ → MvPowerSeries σ ℝ) :
    joinRows (fun n => ∑ ij ∈ antidiagonal n, P ij.1 * Q ij.2) = joinRows P * joinRows Q := by
  ext w
  rw [coeff_joinRows, map_sum, coeff_mul]
  simp only [coeff_mul]
  let e : (Option σ →₀ ℕ) ≃ ℕ × (σ →₀ ℕ) := Finsupp.optionEquiv
  let f (z : (ℕ × ℕ) × (σ →₀ ℕ) × (σ →₀ ℕ)) :=
    coeff z.2.1 (P z.1.1) * coeff z.2.2 (Q z.1.2)
  symm
  refine Eq.trans ?_ (Finset.sum_product (antidiagonal (w none)) (antidiagonal w.some) f)
  refine Finset.sum_equiv
    ((Equiv.prodCongr e e).trans (Equiv.prodProdProdComm _ _ _ _)) ?_ ?_
  · intro z
    rw [mem_product, mem_antidiagonal, mem_antidiagonal, mem_antidiagonal, ← e.injective.eq_iff]
    simp only [e, Finsupp.optionEquiv_apply, Finsupp.some_add, add_apply,
      Prod.mk.injEq]
    rfl
  · intro z _
    rfl

/-- Internal component of the Dugué power-domain formalization. -/
def rawRepair (H τ ℓ : ℝ) (A U V : MvPowerSeries σ ℝ) : MvPowerSeries (Option σ) ℝ :=
  joinRows (repaired H τ ℓ A U V)

theorem rawRepair_add (H τ ℓ τ' ℓ' : ℝ) (A B U V : MvPowerSeries σ ℝ) :
    rawRepair H (τ+τ') (ℓ+ℓ') (A*B) U V =
      rawRepair H τ ℓ A U V * rawRepair H τ' ℓ' B U V := by
  unfold rawRepair
  rw [← joinRows_mul]
  apply congrArg joinRows
  funext n
  simp only [repaired, add_div, show (τ+τ'-(ℓ+ℓ'))/H = (τ-ℓ)/H + (τ'-ℓ')/H by ring,
    repairSlice_add, Finset.mul_sum]
  exact sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _

private theorem repairSlice_zeroParams {R : Type*} [CommRing R] [Algebra ℝ R]
    (H : ℝ) (U V : R) (n : ℕ) (hn : n ≠ 0) : repairSlice H 0 0 U V n = 0 := by
  let X : MvPolynomial Bool ℝ := MvPolynomial.X false
  let Y : MvPolynomial Bool ℝ := MvPolynomial.X true
  have hp : repairSlice H 0 0 X Y n = 0 := by
    apply MvPolynomial.funext
    intro z
    change MvPolynomial.aeval z _ = MvPolynomial.aeval z _
    rw [map_repairSlice, map_zero]
    have he := powSeriesUnique (hasSum_repairSlice H 0 0
      (MvPolynomial.aeval z X) (MvPolynomial.aeval z Y))
      (e := fun k => if k = 0 then 1 else 0) (fun y => by
        simp only [zero_mul, sub_zero, exp_zero]
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun k => ?_
        by_cases hk : k = 0 <;> simp [hk]) n
    simpa [hn] using he
  let z : Bool → R := fun b => if b then V else U
  have h := congrArg (MvPolynomial.aeval (R := ℝ) z) hp
  simpa only [map_zero, map_repairSlice, X, Y, MvPolynomial.aeval_X, z, Bool.false_eq_true,
    ↓reduceIte] using h

theorem rawRepair_zero (H : ℝ) (U V : MvPowerSeries σ ℝ) :
    rawRepair H 0 0 1 U V = 1 := by
  ext d
  rw [rawRepair, coeff_joinRows, coeff_one]
  have he : d = 0 ↔ d none = 0 ∧ d.some = 0 := by
    rw [← Finsupp.optionEquiv.injective.eq_iff, Finsupp.optionEquiv_apply,
      Finsupp.optionEquiv_apply, Prod.mk.injEq]
    simp
  by_cases hd : d none = 0
  · simp [hd, he, coeff_one]
  · simp [hd, he, repaired, repairSlice_zeroParams H U V _ hd]

theorem HasValue.slice {u v : ℝ} (hU : HasValue U x u) (hV : HasValue V x v)
    (H r a : ℝ) (n : ℕ) :
    HasValue (repairSlice H r a U V n) x (repairSlice H r a u v n) :=
  HasValue.sum fun p _ => ((hU.pow p.1).mul (hV.pow p.2)).smul _

private theorem radialValue (hA : EntireCoeffs A) (R : ℝ) (hR : 0 ≤ R) :
    ∃ a, HasValue A (fun _ => R) a := by
  change Summable _
  refine Summable.of_norm_bounded (hA R hR) fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, monWeight_const, abs_of_nonneg (pow_nonneg hR _)]

private theorem joinRows_entire {P : ℕ → MvPowerSeries σ ℝ}
    (hp : ∀ n, CoeffNonneg (P n))
    (hv : ∀ R : ℝ, 0 ≤ R → ∃ p : ℕ → ℝ, (∀ n, HasValue (P n) (fun _ => R) (p n)) ∧
      Summable (fun n => p n * R^n)) :
    EntireCoeffs (joinRows P) := by
  intro R hR
  obtain ⟨p, hval, hsum⟩ := hv R hR
  let f (z : ℕ × (σ →₀ ℕ)) := coeff z.2 (P z.1) * monWeight (fun _ => R) z.2 * R^z.1
  have hs (n : ℕ) : HasSum (fun d => f (n,d)) (p n * R^n) :=
    HasSum.mul_right _ (hval n)
  have h : Summable f := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun n => (hs n).summable,
      hsum.congr (fun n => (hs n).tsum_eq.symm)⟩
    intro z
    exact mul_nonneg (mul_nonneg (hp _ _) (monWeight_nonneg (fun _ => hR) _))
      (pow_nonneg hR _)
  refine (Finsupp.optionEquiv.summable_iff.mpr h).congr ?_
  intro d
  rw [coeff_joinRows, abs_of_nonneg (hp _ _), ← monWeight_const, monWeight_option]
  exact mul_right_comm _ _ _ |>.trans (by rw [mul_assoc]; rfl)

private theorem majorant_entire {G : MvPowerSeries σ ℝ}
    (hg : CoeffNonneg G) (hge : EntireCoeffs G)
    (hu : CoeffNonneg U) (hue : EntireCoeffs U) (hv : CoeffNonneg V) (hve : EntireCoeffs V)
    {H R T : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    EntireCoeffs (joinRows (fun n => G * repairSlice H R (-T) U V n)) := by
  refine joinRows_entire (fun n => hg.mul (repairSlice_nonneg hH hu hv n
    (fun i j _ => repairCoeff_nonneg_of_le hR ((neg_nonpos.mpr hT).trans hR) i j))) ?_
  intro y hy
  obtain ⟨g, hG⟩ := radialValue hge y hy
  obtain ⟨u, hU⟩ := radialValue hue y hy
  obtain ⟨v, hV⟩ := radialValue hve y hy
  refine ⟨fun n => g * repairSlice H R (-T) u v n,
    fun n => hG.mul (hU.slice hV H R (-T) n), ?_⟩
  simpa only [mul_assoc] using (hasSum_repairSlice H R (-T) u v y).summable.mul_left g

private theorem repairSlice_bound {H r a R T : ℝ} (hH : 0 ≤ H)
    (hr : |r| ≤ R) (ha : |a| ≤ T) (hu : CoeffNonneg U) (hv : CoeffNonneg V)
    (n : ℕ) (d : σ →₀ ℕ) :
    |coeff d (repairSlice H r a U V n)| ≤ exp (2 * R) * coeff d (repairSlice H R (-T) U V n) := by
  rw [repairSlice, repairSlice, map_sum, map_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ij _ => ?_)
  have h := ((hu.pow ij.1).mul (hv.pow ij.2)) d
  rw [coeff_smul, coeff_smul, abs_mul, abs_mul, abs_of_nonneg h,
    abs_of_nonneg (pow_nonneg hH _), ← mul_assoc, mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (repairCoeff_bound hr ha _ _) (pow_nonneg hH _)) h

private theorem rawRepair_bound {H τ ℓ R T : ℝ} (hH : 0 ≤ H)
    (hr : |τ / H| ≤ R) (ha : |(τ - ℓ) / H| ≤ T)
    {G : MvPowerSeries σ ℝ} (hg : CoeffNonneg G) (hA : ∀ d, |coeff d A| ≤ coeff d G)
    (hu : CoeffNonneg U) (hv : CoeffNonneg V) (d : Option σ →₀ ℕ) :
    |coeff d (rawRepair H τ ℓ A U V)| ≤
      exp (2 * R) * coeff d (joinRows (fun n => G * repairSlice H R (-T) U V n)) := by
  rw [rawRepair, coeff_joinRows, coeff_joinRows, repaired, coeff_mul, coeff_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ij _ => ?_)
  rw [abs_mul, mul_left_comm (exp _)]
  exact mul_le_mul (hA _) (repairSlice_bound hH hr ha hu hv _ _) (abs_nonneg _) (hg _)

variable {d : ℕ}
local notation "E" => (Fin d → ℝ)
local notation "Form" => (Fin d → ℝ) →L[ℝ] ℝ

private theorem compact_upper {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : Continuous f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ q ∈ K, f q ≤ b := by
  obtain ⟨b, hb⟩ := hK.bddAbove_image hf.continuousOn
  exact ⟨max b 0, le_max_right _ _, fun q hq =>
    (hb (Set.mem_image_of_mem f hq)).trans (le_max_left _ _)⟩

private theorem rawRepair_major (F : Block d σ) {H : ℝ} (hH : 0 < H) (τ ℓ : Form)
    (hu : CoeffNonneg U) (hue : EntireCoeffs U) (hv : CoeffNonneg V) (hve : EntireCoeffs V)
    {K : Set E} (hK : IsCompact K) :
    ∃ G : MvPowerSeries (Option σ) ℝ, CoeffNonneg G ∧ EntireCoeffs G ∧
      ∀ q ∈ K, ∀ k, |coeff k (rawRepair H (τ q) (ℓ q) (F.a q) U V)| ≤ coeff k G := by
  obtain ⟨G, hg, hge, hbound⟩ := F.major K hK
  obtain ⟨R, hR, hr⟩ := compact_upper hK (τ.continuous.div_const H).abs
  obtain ⟨T, hT, ha⟩ := compact_upper hK ((τ.continuous.sub ℓ.continuous).div_const H).abs
  refine ⟨exp (2 * R) • joinRows (fun n => G * repairSlice H R (-T) U V n), ?_,
    (majorant_entire hg hge hu hue hv hve hH.le hR hT).smul _, ?_⟩
  · intro k
    rw [coeff_smul, coeff_joinRows]
    exact mul_nonneg (exp_pos _).le ((hg.mul (repairSlice_nonneg hH.le hu hv _
      (fun i j _ => repairCoeff_nonneg_of_le hR ((neg_nonpos.mpr hT).trans hR) i j))) _)
  · intro q hq k
    rw [coeff_smul]
    exact rawRepair_bound hH.le (hr q hq) (ha q hq) hg (hbound _ hq) hu hv k

theorem rawRepair_cont (F : Block d σ) (H : ℝ) (τ ℓ : Form) (U V : MvPowerSeries σ ℝ)
    (k : Option σ →₀ ℕ) :
    Continuous (fun q => coeff k (rawRepair H (τ q) (ℓ q) (F.a q) U V)) := by
  simp only [rawRepair, coeff_joinRows, repaired, coeff_mul, repairSlice, map_sum, coeff_smul]
  refine continuous_finsetSum _ fun z _ => (F.cont _).mul
    (continuous_finsetSum _ fun ij _ => ?_)
  exact (continuous_const.mul
    (continuous_repairCoeff (τ.continuous.div_const H)
      ((τ.continuous.sub ℓ.continuous).div_const H) _ _)).mul continuous_const

/-- This logarithm at all variables equal to one is linear in the two parameters. -/
def repairLog (H τ ℓ u v : ℝ) : ℝ :=
  τ/H * (exp (H * (u+v)) - 1) + (ℓ-τ) * v

theorem repairLog_cont (H : ℝ) (τ ℓ : Form) (u v : ℝ) :
    Continuous (fun q => repairLog H (τ q) (ℓ q) u v) :=
  ((τ.continuous.div_const H).mul continuous_const).add
    ((ℓ.continuous.sub τ.continuous).mul continuous_const)

theorem rawRepair_mass (F : Block d σ) {H : ℝ} (hH : 0 < H) (τ ℓ : Form)
    (hu : CoeffNonneg U) (hue : EntireCoeffs U) (hv : CoeffNonneg V) (hve : EntireCoeffs V)
    {u v : ℝ} (hu' : HasValue U (fun _ => 1) u) (hv' : HasValue V (fun _ => 1) v) (q : E) :
    HasSum (fun k => coeff k (rawRepair H (τ q) (ℓ q) (F.a q) U V))
      (exp (repairLog H (τ q) (ℓ q) u v)) := by
  obtain ⟨G, hg, hge, hb⟩ := rawRepair_major F hH τ ℓ hu hue hv hve
    (isCompact_singleton (x := q))
  have hsg : Summable (fun k => coeff k G) := by
    apply Summable.of_abs
    simpa only [one_pow, mul_one] using hge 1 zero_le_one
  have hs : Summable (fun k => coeff k (rawRepair H (τ q) (ℓ q) (F.a q) U V)) := by
    refine Summable.of_norm_bounded hsg fun k => ?_
    rw [Real.norm_eq_abs]
    exact hb q rfl k
  have hF : HasValue (F.a q) (fun _ => 1) 1 := by simpa [HasValue] using F.mass q
  have hz : HasSum (fun n => repaired H (τ q) (ℓ q) 1 u v n)
      (exp (repairLog H (τ q) (ℓ q) u v)) := by
    simpa only [repairLog, one_mul, mul_one, one_pow] using
      hasSum_repaired hH.ne' (τ q) (ℓ q) 1 u v 1
  have hs' := Finsupp.optionEquiv.symm.hasSum_iff.mpr hs.hasSum
  have he := hs'.prod_fiberwise (g := fun n => repaired H (τ q) (ℓ q) 1 u v n)
    (fun n => by
      simpa only [Function.comp_apply, rawRepair, coeff_joinRows_pair, HasValue, monWeight_one,
        mul_one] using hF.repaired hu' hv' H (τ q) (ℓ q) n)
  exact he.unique hz ▸ hs.hasSum

/-- Positive normalization of the rows, with value one at all ones.
Both the correction and the normalizing logarithm respect addition of parameters. -/
def Block.repair (F : Block d σ) {H : ℝ} (hH : 0 < H) (τ ℓ : Form)
    (hu : CoeffNonneg U) (hue : EntireCoeffs U) (hv : CoeffNonneg V) (hve : EntireCoeffs V)
    {u v : ℝ} (hu' : HasValue U (fun _ => 1) u) (hv' : HasValue V (fun _ => 1) v) :
    Block d (Option σ) where
  a q := exp (-repairLog H (τ q) (ℓ q) u v) • rawRepair H (τ q) (ℓ q) (F.a q) U V
  zero := by simp [repairLog, F.zero, rawRepair_zero]
  add q t := by
    rw [map_add, map_add, F.add, rawRepair_add,
      show -repairLog H (τ q + τ t) (ℓ q + ℓ t) u v =
        -repairLog H (τ q) (ℓ q) u v + -repairLog H (τ t) (ℓ t) u v by
          unfold repairLog; ring,
      Real.exp_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  mass q := by
    simp only [coeff_smul]
    have h := (rawRepair_mass F hH τ ℓ hu hue hv hve hu' hv' q).mul_left
      (exp (-repairLog H (τ q) (ℓ q) u v))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  pos q := by
    simp only [coeff_smul, rawRepair, coeff_joinRows, zero_apply,
      Finsupp.some_zero, repaired_zero]
    exact mul_pos (exp_pos _) (F.pos q)
  cont k := by
    simp only [coeff_smul]
    exact (Real.continuous_exp.comp (repairLog_cont H τ ℓ u v).neg).mul
      (rawRepair_cont F H τ ℓ U V k)
  major K hK := by
    obtain ⟨G, hg, hge, hb⟩ := rawRepair_major F hH τ ℓ hu hue hv hve hK
    obtain ⟨c, hc, hc'⟩ := compact_upper hK (Real.continuous_exp.comp
      (repairLog_cont H τ ℓ u v).neg)
    refine ⟨c • G, ?_, hge.smul c, fun q hq k => ?_⟩
    · intro k
      rw [coeff_smul]
      exact mul_nonneg hc (hg _)
    · rw [coeff_smul, coeff_smul, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hc' q hq) (hb q hq k) (abs_nonneg _) hc

theorem Block.pass_repair (F : Block d σ) {H : ℝ} (hH : 0 < H) (τ ℓ : Form)
    (hu : CoeffNonneg U) (hue : EntireCoeffs U) (hv : CoeffNonneg V) (hve : EntireCoeffs V)
    {u v : ℝ} (hu' : HasValue U (fun _ => 1) u) (hv' : HasValue V (fun _ => 1) v) (q : E) :
    q ∈ (F.repair hH τ ℓ hu hue hv hve hu' hv').pass ↔
      ∀ n, CoeffNonneg (repaired H (τ q) (ℓ q) (F.a q) U V n) := by
  change CoeffNonneg (exp (-repairLog H (τ q) (ℓ q) u v) •
    rawRepair H (τ q) (ℓ q) (F.a q) U V) ↔ _
  constructor
  · intro h n k
    have hs := h (Finsupp.optionEquiv.symm (n,k))
    rw [coeff_smul, rawRepair, coeff_joinRows_pair] at hs
    exact nonneg_of_mul_nonneg_right hs (exp_pos _)
  · intro h k
    rw [coeff_smul, rawRepair, coeff_joinRows]
    exact mul_nonneg (exp_pos _).le (h _ _)

/-- A translated-event separator yields a single new normalized block. The repair
preserves the passes on the small set and compact set and rejects the target. -/
theorem repair_block [Finite σ] (F : Block d σ) {P K : Set E} {p : E} {τ ℓ : Form} {M : ℝ}
    (hK : IsCompact K) (hM : 0 < M)
    (hP : ∀ x ∈ P, 0 ≤ τ x ∧ 0 ≤ ℓ x)
    (hK' : ∀ x ∈ K, 0 < τ x ∧ τ x ≤ 2 * M ∧ |ℓ x| ≤ τ x)
    (hp : 0 < τ p) (hPF : P ⊆ F.pass) (hKF : K ⊆ F.pass) (hpF : p ∈ F.pass)
    (B : Finset (σ →₀ ℕ)) (hs : ∀ q ∈ K, ∀ z, shiftMass (F.a q) B z ≤ 1 / 4)
    (hB : 1 < (1 - ℓ p / τ p) * ∑ b ∈ B, coeff b (F.a p)) :
    ∃ D : Block d (Option σ), P ⊆ D.pass ∧ K ⊆ D.pass ∧ p ∉ D.pass := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hH : 0 < 16*M := by positivity
  obtain ⟨G, hg, hge, hb⟩ := F.major K hK
  obtain ⟨U,V,k,hu,hv,hue,hve,hpass,hfail⟩ := event_repair
    (K := K) (F := fun q => F.a q.val) (τ := fun q => τ q.val) (ℓ := fun q => ℓ q.val)
    (ℓ₀ := ℓ p) hH hp (fun q => (hK' _ q.property).1)
    (fun q => by linarith only [(hK' _ q.property).2.1]) (fun q => (hK' _ q.property).2.2)
    (fun w => (F.cont w).comp continuous_subtypeVal)
    (fun q => hKF q.property) (fun q => F.mass _) (fun q => F.pos _) hg hge
    (fun q w => (le_abs_self _).trans (hb _ q.property w)) hpF (F.mass p) B
    (fun q => hs _ q.property) hB
  obtain ⟨u,hu'⟩ := hue.hasValue (fun _ => 1)
  obtain ⟨v,hv'⟩ := hve.hasValue (fun _ => 1)
  have he := F.pass_repair hH τ ℓ hu hue hv hve hu' hv'
  refine ⟨F.repair hH τ ℓ hu hue hv hve hu' hv', ?_, ?_, ?_⟩
  · intro q hq
    exact (he q).mpr (repaired_cone hH (hP _ hq).1 (hP _ hq).2 (hPF hq) hu hv)
  · intro q hq
    exact (he q).mpr (hpass ⟨q,hq⟩)
  · intro h
    exact hfail.not_ge ((he p).mp h 1 k)

end Dugue
