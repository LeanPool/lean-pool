/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B139.Histogram
public import LeanPool.BinaryMovieApproximation.U12B136.Clock

/-! Poisson marking on the literal finite count-plus-uniform-epochs
experiment. Events are computed directly under the inherited epochLaw. -/

@[expose] public section
namespace U12B139
open Finset Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Bridge
  A62U12.Window U12B136
open scoped NNReal ENNReal Nat
noncomputable section

variable {I : Type*}

/-- Probability that a uniform fractional epoch receives the specified mark. -/
def cellWeight (mark : Fraction → I) (i : I) : ℝ≥0 :=
  (uniformFraction (mark ⁻¹' {i})).toNNReal

theorem cellWeight_coe (mark : Fraction → I) (i : I) :
    ((cellWeight mark i:ℝ≥0):ℝ≥0∞)=uniformFraction (mark ⁻¹' {i}) :=
  ENNReal.coe_toNNReal (measure_ne_top _ _)

variable [MeasurableSpace I]

theorem cellWeight_sum [Fintype I] [MeasurableSingletonClass I] (mark : Fraction → I) (mm :
    Measurable mark) :
    ∑ i,cellWeight mark i=1 := by
  apply ENNReal.coe_injective
  rw [ENNReal.ofNNReal_finsetSum,ENNReal.coe_one]
  simp_rw [cellWeight_coe]
  rw [sum_measure_preimage_singleton univ (fun i _=>(measurableSet_singleton i).preimage mm)]
  simp

/-- Read the marks of the first `n` fractional epochs. -/
def gridWord (mark : Fraction → I) (n : ℕ) (w : ℕ → Fraction) : Fin n → I :=
  fun j=>mark (w j.val)

theorem gridWord_meas (mark : Fraction → I) (mm : Measurable mark) (n : ℕ) :
    Measurable (gridWord mark n) :=
  Measurable.of_eval (fun j=>mm.comp (measurable_pi_apply j.val))

theorem gridWord_mass [MeasurableSingletonClass I] (mark : Fraction → I) (mm :
    Measurable mark) (n : ℕ) (f : Fin n → I) :
    TapeLaw (gridWord mark n ⁻¹' {f}) = ∏ j, (cellWeight mark (f j):ℝ≥0∞) := by
  let Q (j : ℕ) : Set Fraction := if hj : j<n then mark ⁻¹' {f ⟨j,hj⟩} else Set.univ
  have e : gridWord mark n ⁻¹' {f}=Set.pi (↑(Finset.range n) : Set ℕ) Q := by
    ext w
    constructor
    · intro hw j hj
      have hn : j<n := Finset.mem_range.mp hj
      have h := congrFun (Set.mem_singleton_iff.mp hw) (⟨j,hn⟩ : Fin n)
      simpa [Q,hn,gridWord] using h
    · intro hw
      apply Set.mem_singleton_iff.mpr
      funext j
      have z := hw j.val (Finset.mem_range.mpr j.isLt)
      simpa [Q,j.isLt,gridWord] using z
  rw [e,Measure.infinitePi_pi]
  · rw [←Fin.prod_univ_eq_prod_range (fun i=>uniformFraction (Q i))]
    apply Finset.prod_congr rfl
    intro j _
    simp [Q,j.isLt,cellWeight_coe]
  · intro j hj
    simp only [Q,dite_eq_left (mem_range.mp hj)]
    exact (measurableSet_singleton _).preimage mm

/-- Count how many sampled epochs carry each mark. -/
def markCount (mark : Fraction → I) (ω : Epochs) : I → ℕ :=
  counts (gridWord mark ω.1 ω.2)

theorem markCount_meas [Finite I] [MeasurableSingletonClass I] (mark : Fraction → I) (mm :
    Measurable mark) :
    Measurable (markCount mark) := by
  classical
  let := Fintype.ofFinite I
  apply index_meas (idx:=Prod.fst) (g:=fun n (ω : Epochs)=>(counts (gridWord mark n ω.2):I→ℕ))
  · exact measurable_fst
  · intro n
    exact (measurable_of_countable (fun f : Fin n → I=>(counts f:I→ℕ))).comp
      ((gridWord_meas mark mm n).comp measurable_snd)

theorem fixed_count_mass [Fintype I] [MeasurableSingletonClass I] (mark : Fraction → I) (mm :
    Measurable mark) (n : ℕ) (d : I →₀ ℕ) :
    TapeLaw {w | counts (gridWord mark n w)=d} =
      if ∑ i,d i=n then (d.multinomial:ℝ≥0∞)*∏ i,(cellWeight mark i:ℝ≥0∞)^(d i) else 0 := by
  classical
  let F : Finset (Fin n → I) := Finset.univ.filter (fun f=>counts f=d)
  have eq : ((gridWord mark n) ⁻¹' (↑F : Set (Fin n → I)))={w | counts (gridWord mark n w)=d} := by
    ext w
    simp [F]
  rw [←eq,←sum_measure_preimage_singleton F (fun i _=>(measurableSet_singleton i).preimage
    (gridWord_meas mark mm n))]
  rw [Finset.sum_congr rfl (fun i _=>gridWord_mass mark mm n i)]
  simpa only [F,Finset.sum_filter] using weighted_histogram (fun i=>(cellWeight mark i:ℝ≥0∞)) d n

omit [MeasurableSpace I] in
theorem poisson_factor [Fintype I] (r : ℝ≥0) (p : I → ℝ≥0) (psum : ∑ i, p i = 1)
    (d : I →₀ ℕ) :
    poissonMeasure r {∑ i, d i} * ((d.multinomial : ℝ≥0∞) * ∏ i, (p i : ℝ≥0∞) ^ (d i)) =
      ∏ i, poissonMeasure (r * p i) {d i} := by
  have hp (i : I) : (0 : ℝ) ≤ (p i : ℝ) := (p i).val_nonneg
  have hr : (0 : ℝ) ≤ (r : ℝ) := r.val_nonneg
  have fact : (∏ i, ((d i)! : ℝ)) * (d.multinomial : ℝ) = ((∑ i, d i)! : ℝ) := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast Nat.multinomial_spec Finset.univ d
  have inv : (∏ i, ((d i)! : ℝ)) ≠ 0 := by positivity
  have ps : ∑ i, (p i : ℝ) = 1 := by exact_mod_cast psum
  have es : ∏ i, Real.exp (-(r : ℝ) * (p i : ℝ)) = Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, ps, mul_one]
  have pow : ∏ i, (r : ℝ) ^ (d i) = (r : ℝ) ^ (∑ i, d i) := by rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [poissonMeasure_singleton, NNReal.coe_mul]
  have D : (d.multinomial : ℝ≥0∞) = ENNReal.ofReal (d.multinomial : ℝ) := by simp
  have P (i : I) : (p i : ℝ≥0∞) = ENNReal.ofReal (p i : ℝ) := by simp
  simp_rw [D, P, ← ENNReal.ofReal_pow (hp _), ←
    ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (hp i) _)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d.multinomial : ℝ)), ←
    ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  simp only [neg_mul] at es
  rw [es, pow, ← fact]
  have d0 : (d.multinomial : ℝ) ≠ 0 := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast (Nat.multinomial_pos Finset.univ d).ne'
  field_simp [inv, d0]

/-- Independent Poisson cell counts for every finite measurable marking of
the *actual* uniform epochs. This includes zero-weight cells. -/
theorem markCount_law [Fintype I] [MeasurableSingletonClass I] (mark : Fraction → I) (mm :
    Measurable mark) (r : ℝ≥0) :
    (epochLaw r).map (markCount mark)=Measure.pi (fun i=>poissonMeasure (r*cellWeight mark i)) := by
  apply Measure.ext_of_singleton
  intro v
  let d : I→₀ℕ := Finsupp.equivFunOnFinite.symm v
  have de : (d:I→ℕ)=v := Finsupp.equivFunOnFinite.apply_symm_apply v
  let n := ∑ i,v i
  have e : markCount mark ⁻¹' {v}={n} ×ˢ {w | counts (gridWord mark n w)=d} := by
    ext ω
    obtain ⟨j,w⟩ := ω
    change (↑(counts (gridWord mark j w)) : I→ℕ)=v ↔ j=n ∧ counts (gridWord mark n w)=d
    constructor
    · intro h
      have jn : j=n := (counts_total (gridWord mark j w)).symm.trans (by rw [h])
      subst j
      exact ⟨rfl, DFunLike.coe_injective (h.trans de.symm)⟩
    · rintro ⟨rfl,h⟩
      rw [h,de]
  rw [Measure.map_apply (markCount_meas mark mm) (measurableSet_singleton
    _),e,epochLaw,Measure.prod_prod,
    fixed_count_mass mark mm n d,Measure.pi_singleton]
  have eq : ∑ i,d i=n := congrArg (fun (v : I→ℕ)=>∑ i,v i) de
  rw [ite_eq_left eq,←eq,poisson_factor r _ (cellWeight_sum mark mm) d]
  simp_rw [show ∀ i,d i=v i from congrFun de]

end
end U12B139
