/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.BehrensFisher.Gaussian
public import TauCeti.Probability.Distributions.StudentT.ChiSquared

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# The Behrens–Fisher model

Lemma 1 for the fiducial widths (attainment, positive homogeneity), the Student pivots, the
independence of the location errors and the scales, and the reduction of the Behrens–Fisher
statements to Theorem 1 and Proposition 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TauCeti.Probability (chiSquaredMeasure chiSquaredMeasure_singleton studentTMeasure
  isProbabilityMeasure_studentTMeasure hasLaw_studentT_of_gaussian_chiSquared)

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-! ## Laws -/

lemma isProbabilityMeasure_studentTVec {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) :
    IsProbabilityMeasure (studentTVec ν) := by
  have (i : ι) : IsProbabilityMeasure (studentTMeasure (ν i)) :=
    isProbabilityMeasure_studentTMeasure (by exact_mod_cast hν i)
  unfold studentTVec
  infer_instance

/-! ## Lemma 1 for a general threshold -/

section Threshold

variable {N : ℝ → ℝ} (hN : PosHom N) {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
  {a : ℝ≥0∞}

include hN

lemma measurable_scaledSum (s : ι → ℝ) :
    Measurable fun T : ι → ℝ => N (∑ i, s i * T i) :=
  hN.measurable.comp (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i))

/-- **Lemma 1, attainment**: `d*(s) ≥ 0` and `pr(N(∑ s_i T_i) ≤ d*(s)) ≥ a`, for `a < 1`. -/
lemma threshold_mem (ha : a < 1) (s : ι → ℝ) :
    0 ≤ threshold N ν a s ∧ a ≤ ν {T | N (∑ i, s i * T i) ≤ threshold N ν a s} :=
  sInf_admissible_mem (measurable_scaledSum hN s)
    (admissible_nonempty ha)

omit hN [IsProbabilityMeasure ν] in
/-- **Lemma 1, minimality**: every admissible `t` is at least `d*(s)`. -/
lemma threshold_le (s : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : a ≤ ν {T | N (∑ i, s i * T i) ≤ t}) : threshold N ν a s ≤ t :=
  sInf_admissible_le (ν := ν) (g := fun T => N (∑ i, s i * T i)) ⟨ht, h⟩

lemma threshold_smul_le (ha : a < 1) (s : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    threshold N ν a (fun i => c * s i) ≤ c * threshold N ν a s := by
  obtain ⟨h0, hmem⟩ := threshold_mem hN (ν := ν) ha s
  refine threshold_le (N := N) _ (mul_nonneg hc.le h0) (hmem.trans (measure_mono fun T hT => ?_))
  simp only [mem_ofPred_eq] at hT ⊢
  have hsum : (∑ i, (c * s i) * T i) = c * ∑ i, s i * T i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hN.hom c _ hc]
  exact mul_le_mul_of_nonneg_left hT hc.le

/-- **Lemma 1, positive homogeneity**: `d*(c s) = c d*(s)` for `c > 0`. -/
lemma threshold_smul (ha : a < 1) (s : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    threshold N ν a (fun i => c * s i) = c * threshold N ν a s := by
  refine le_antisymm (threshold_smul_le hN ha s hc) ?_
  have h := threshold_smul_le hN (ν := ν) ha (fun i => c * s i) (one_div_pos.2 hc)
  have hs : (fun i => 1 / c * (c * s i)) = s := by
    funext i; field_simp
  rw [hs] at h
  calc c * threshold N ν a s ≤ c * (1 / c * threshold N ν a fun i => c * s i) :=
        mul_le_mul_of_nonneg_left h hc.le
    _ = threshold N ν a fun i => c * s i := by field_simp

end Threshold

lemma posHom_abs : PosHom fun x : ℝ => |x| where
  measurable := continuous_abs.measurable
  nonneg := fun x => abs_nonneg x
  hom := fun a x ha => by rw [abs_mul, abs_of_pos ha]

lemma posHom_pos : PosHom fun x : ℝ => max x 0 where
  measurable := measurable_id.max measurable_const
  nonneg := fun x => le_max_right x 0
  hom := fun a x ha => by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le hx), mul_zero]
    · rw [max_eq_left hx, max_eq_left (mul_nonneg ha.le hx)]

lemma fiducialHalfWidth_eq (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) :
    fiducialHalfWidth ν ε s
      = threshold (fun x => |x|) (studentTVec ν) (ENNReal.ofReal (1 - ε)) s := rfl

lemma fiducialUpperWidth_eq (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) :
    fiducialUpperWidth ν ε s
      = sInf (admissible (studentTVec ν) (fun T => ∑ i, s i * T i) (ENNReal.ofReal (1 - ε))) :=
  rfl

/-- **Lemma 1 for the fiducial half-width**: it is nonnegative, attained (so it satisfies
display (1)), minimal, and positively homogeneous. -/
theorem fiducialHalfWidth_spec {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) {ε : ℝ} (hε : 0 < ε)
    (s : ι → ℝ) :
    0 ≤ fiducialHalfWidth ν ε s ∧
    ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ fiducialHalfWidth ν ε s} ∧
    (∀ t, 0 ≤ t → ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ t} →
      fiducialHalfWidth ν ε s ≤ t) ∧
    (∀ c : ℝ, 0 < c → fiducialHalfWidth ν ε (fun i => c * s i) = c * fiducialHalfWidth ν ε s) := by
  have := isProbabilityMeasure_studentTVec hν
  have ha : ENNReal.ofReal (1 - ε) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨h0, h1⟩ := threshold_mem posHom_abs (ν := studentTVec ν) ha s
  exact ⟨h0, h1, fun t ht h => threshold_le (N := fun x => |x|) s ht h,
    fun c hc => threshold_smul posHom_abs ha s hc⟩

/-! ## Gaussian affine maps -/

lemma gaussianReal_map_affine (m : ℝ) (V : ℝ≥0) (c : ℝ) :
    (gaussianReal m V).map (fun x => c * (x - m)) = gaussianReal 0 ((c ^ 2).toNNReal * V) := by
  have : (fun x => c * (x - m)) = (fun y => c * y) ∘ (fun x => x - m) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_const_mul, sub_self, mul_zero]
  congr 1
  ext; simp [sq_nonneg]

/-! ## The reduction -/

/-- The Behrens–Fisher statement for a general `N` and a general threshold `d` controlling the
scaled sums of independent Student variables. -/
theorem bf_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ → ℝ} (hN : PosHom N)
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0)
    (a : ι → ℝ) (ha : ∀ i, a i ≠ 0)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (chiSquaredMeasure ((n i - 1 : ℕ) : ℝ)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (d : (ι → ℝ) → ℝ)
    (hd : ∀ s' : ι → ℝ, (∀ i, 0 < s' i) →
      ENNReal.ofReal (1 - ε) ≤ studentTVec (fun i => n i - 1) {T | N (∑ i, s' i * T i) ≤ d s'}) :
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, a i * xbar i ω - ∑ i, a i * μ i) ≤
      d (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hk
  · -- no groups: everything is constant
    set s0 : ι → ℝ := fun i => (IsEmpty.false i).elim
    have hall : ∀ f : ι → ℝ, f = s0 := fun f => Subsingleton.elim _ _
    have h := hd s0 (fun i => (IsEmpty.false i).elim)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self] at h ⊢
    by_cases hc : N 0 ≤ d s0
    · have hset : {ω : Ω | N 0 ≤ d (fun i => |a i| * s i ω / Real.sqrt (n i))} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; rw [hall (fun i => _)]; exact hc
      have : IsProbabilityMeasure (studentTVec fun i : ι => n i - 1) :=
        isProbabilityMeasure_studentTVec (fun i => (IsEmpty.false i).elim)
      rw [hset, measure_univ]
      exact h.trans prob_le_one
    · have : {T : ι → ℝ | N 0 ≤ d s0} = ∅ := by
        ext T; simp [hc]
      rw [this, measure_empty] at h
      exact h.trans bot_le
  -- at least one group
  set ν : ι → ℕ := fun i => n i - 1 with hνdef
  have hν : ∀ i, 0 < ν i := fun i => by simp only [hνdef]; have := hn i; omega
  have hνcast : ∀ i, (0 : ℝ) < (ν i : ℝ) := fun i => by exact_mod_cast hν i
  have hnpos : ∀ i, (0 : ℝ) < (n i : ℝ) := fun i => by
    have := hn i; exact_mod_cast (by omega : 0 < n i)
  have hσpos : ∀ i, (0 : ℝ) < (σ i : ℝ) := fun i => by
    have := hσ i; positivity
  have hapos : ∀ i, 0 < |a i| := fun i => abs_pos.2 (ha i)
  have : IsProbabilityMeasure (studentTVec ν) := isProbabilityMeasure_studentTVec hν
  -- location errors and scales
  set X : ι → Ω → ℝ := fun i ω => a i * (xbar i ω - μ i) with hXdef
  set S : ι → Ω → ℝ := fun i ω => |a i| * s i ω / Real.sqrt (n i) with hSdef
  have hXm : ∀ i, Measurable (X i) := fun i => measurable_const.mul ((hxm i).sub measurable_const)
  have hSm : ∀ i, Measurable (S i) := fun i =>
    (measurable_const.mul (hsm i)).div measurable_const
  -- `S > 0` almost surely
  have hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω := by
    rw [ae_all_iff]
    intro i
    have hVm : Measurable fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2 := by
      fun_prop
    have h0 : P ((fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply hVm (measurableSet_singleton 0), (hs i).map_eq]
      exact chiSquaredMeasure_singleton (hνcast i) 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    simp only [mem_preimage, mem_singleton_iff] at hω
    have hsne : s i ω ≠ 0 := by
      intro h; apply hω; rw [h]; ring
    have hspos : 0 < s i ω := lt_of_le_of_ne (hs0 i ω) (Ne.symm hsne)
    have := Real.sqrt_pos.2 (hnpos i)
    have := hapos i
    simp only [hSdef]
    positivity
  -- joint laws
  have hpairm : ∀ i, Measurable fun ω => (xbar i ω, s i ω) := fun i => (hxm i).prodMk (hsm i)
  have hpairlaw : ∀ i, P.map (fun ω => (xbar i ω, s i ω)) = (P.map (xbar i)).prod (P.map (s i)) :=
    fun i => (indepFun_iff_map_prod_eq_prod_map_map (hxm i).aemeasurable
      (hsm i).aemeasurable).1 (hwithin i)
  have hpairs : P.map (fun ω i => (xbar i ω, s i ω)) =
      Measure.pi fun i => (P.map (xbar i)).prod (P.map (s i)) := by
    rw [hindep.map_fun_eq_pi_map fun i => (hpairm i).aemeasurable]
    exact congrArg Measure.pi (funext hpairlaw)
  have hxbarind : iIndepFun xbar P :=
    hindep.comp (fun _ p => p.1) (fun _ => measurable_fst)
  have hsind : iIndepFun s P :=
    hindep.comp (fun _ p => p.2) (fun _ => measurable_snd)
  have hxvec : P.map (fun ω i => xbar i ω) = Measure.pi fun i => P.map (xbar i) :=
    hxbarind.map_fun_eq_pi_map fun i => (hxm i).aemeasurable
  have hsvec : P.map (fun ω i => s i ω) = Measure.pi fun i => P.map (s i) :=
    hsind.map_fun_eq_pi_map fun i => (hsm i).aemeasurable
  have hxvm : Measurable fun ω i => xbar i ω := measurable_pi_iff.2 hxm
  have hsvm : Measurable fun ω i => s i ω := measurable_pi_iff.2 hsm
  have hjoint : P.map (fun ω => ((fun i => xbar i ω), (fun i => s i ω))) =
      (P.map fun ω i => xbar i ω).prod (P.map fun ω i => s i ω) := by
    have hcomp : (fun ω => ((fun i => xbar i ω), (fun i => s i ω))) =
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (ι)) ∘
          (fun ω i => (xbar i ω, s i ω)) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (ι)).measurable
      (measurable_pi_iff.2 hpairm), hpairs,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (ι) _ _).map_eq, hxvec, hsvec]
  have hxs : IndepFun (fun ω i => xbar i ω) (fun ω i => s i ω) P :=
    (indepFun_iff_map_prod_eq_prod_map_map hxvm.aemeasurable hsvm.aemeasurable).2 hjoint
  have hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P := by
    have := hxs.comp (φ := fun x i => a i * (x i - μ i))
      (ψ := fun y i => |a i| * y i / Real.sqrt (n i)) (by fun_prop) (by fun_prop)
    exact this
  -- the law of `X` and Proposition 1
  set v : ι → ℝ≥0 := fun i => (a i ^ 2).toNNReal * (σ i ^ 2 / n i) with hvdef
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    simp only [hvdef]
    refine mul_ne_zero ?_ (div_ne_zero (pow_ne_zero 2 (hσ i)) ?_)
    · have := ha i
      exact (Real.toNNReal_pos.2 (by positivity)).ne'
    · exact_mod_cast (by have := hn i; omega : n i ≠ 0)
  have hXlaw : P.map (fun ω i => X i ω) = Measure.pi fun i => gaussianReal 0 (v i) := by
    have hcomp : (fun ω i => X i ω) = (fun x i => a i * (x i - μ i)) ∘ (fun ω i => xbar i ω) :=
      rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hxvm, hxvec,
      Measure.pi_map_pi (f := fun i (y : ℝ) => a i * (y - μ i)) (fun i => by fun_prop)]
    refine congrArg Measure.pi (funext fun i => ?_)
    rw [(hxbar i).map_eq, gaussianReal_map_affine]
  have hconc : Concentration N (P.map fun ω i => X i ω) (fun i => (v i : ℝ) / ∑ j, (v j : ℝ)) := by
    rw [hXlaw]
    exact gaussian_concentration' hN hk v hv
  -- the Student pivots
  set piv : ι → Ω → ℝ := fun i ω => X i ω / S i ω with hpivdef
  have hpivm : ∀ i, Measurable (piv i) := fun i => (hXm i).div (hSm i)
  have hpivind : iIndepFun piv P :=
    hindep.comp (fun i p => (a i * (p.1 - μ i)) / (|a i| * p.2 / Real.sqrt (n i)))
      (fun i => by fun_prop)
  have hpivlaw : ∀ i, P.map (piv i) = studentTMeasure (ν i) := by
    intro i
    set c : ℝ := a i / |a i| * (Real.sqrt (n i) / σ i) with hcdef
    set φ : ℝ → ℝ := fun x => c * (x - μ i) with hφdef
    set ψ : ℝ → ℝ := fun y => ((n i - 1 : ℕ) : ℝ) * y ^ 2 / (σ i : ℝ) ^ 2 with hψdef
    have hφm : Measurable φ := by fun_prop
    have hψm : Measurable ψ := by fun_prop
    have hpoint : piv i = (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / (ν i : ℝ))) ∘
        (fun ω => (φ (xbar i ω), ψ (s i ω))) := by
      funext ω
      simp only [Function.comp, hpivdef, hXdef, hSdef, hφdef, hψdef, hcdef]
      have hy := hs0 i ω
      have hsq : Real.sqrt (((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2 / (ν i : ℝ)) =
          s i ω / σ i := by
        rw [show ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2 / (ν i : ℝ) =
            (s i ω / σ i) ^ 2 by
          have h1 : ((n i - 1 : ℕ) : ℝ) ≠ 0 := (hνcast i).ne'
          have h2 := (hσpos i).ne'
          simp only [hνdef]
          field_simp]
        exact Real.sqrt_sq (div_nonneg hy (hσpos i).le)
      rw [hsq]
      have := (hσpos i).ne'
      have := (hapos i).ne'
      have := (Real.sqrt_pos.2 (hnpos i)).ne'
      rcases hy.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have := hpos.ne'
        field_simp
    have hlawφ : P.map (φ ∘ xbar i) = gaussianReal 0 1 := by
      rw [← Measure.map_map hφm (hxm i), (hxbar i).map_eq, hφdef, gaussianReal_map_affine]
      have hc2 : c ^ 2 = (n i : ℝ) / (σ i : ℝ) ^ 2 := by
        rw [hcdef, mul_pow, div_pow, div_pow, sq_abs, Real.sq_sqrt (hnpos i).le,
          div_self (pow_ne_zero 2 (ha i)), one_mul]
      congr 1
      rw [hc2]
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      have := (hσpos i).ne'
      have := (hnpos i).ne'
      push_cast
      field_simp
    have hZ : HasLaw (φ ∘ xbar i) (gaussianReal 0 1) P :=
      ⟨(hφm.comp (hxm i)).aemeasurable, hlawφ⟩
    have hV : HasLaw (ψ ∘ s i) (chiSquaredMeasure (ν i)) P :=
      ⟨(hψm.comp (hsm i)).aemeasurable, (hs i).map_eq⟩
    rw [hpoint]
    exact (hasLaw_studentT_of_gaussian_chiSquared (hνcast i)
      ((hwithin i).comp hφm hψm) hZ hV).map_eq
  have hpivvec : P.map (fun ω i => piv i ω) = studentTVec ν := by
    rw [hpivind.map_fun_eq_pi_map fun i => (hpivm i).aemeasurable]
    exact congrArg Measure.pi (funext hpivlaw)
  -- display (1) for `d`
  have h1 : ∀ s' : ι → ℝ, (∀ i, 0 < s' i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s' i * (X i ω / S i ω)) ≤ d s'} := by
    intro s' hs'
    have hmeas : MeasurableSet {T : ι → ℝ | N (∑ i, s' i * T i) ≤ d s'} :=
      measurableSet_le (measurable_scaledSum hN s') measurable_const
    have := hd s' hs'
    rw [← hpivvec, Measure.map_apply (measurable_pi_iff.2 hpivm) hmeas] at this
    exact this
  have key := plugin_inequality' hN hXm hSm hSpos hXS hconc ε d h1
  refine key.trans (le_of_eq ?_)
  congr 1
  ext ω
  simp only [mem_ofPred_eq, hXdef, hSdef, mul_sub, Finset.sum_sub_distrib]

/-! ## Restricting to a subset of the groups

Groups with coefficient `a_i = 0` do not enter the interval. We drop them by restricting the
Student vector to the coordinates in a subtype. -/

section Restrict

variable {p : ι → Prop} [DecidablePred p]

/-- The marginal of independent Student variables on a subset of the coordinates. -/
lemma studentTVec_map_restrict {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) :
    (studentTVec ν).map (fun (T : ι → ℝ) (j : {i // p i}) => T j) =
      studentTVec (fun j : {i // p i} => ν j) := by
  have (i : ι) : IsProbabilityMeasure (studentTMeasure (ν i)) :=
    isProbabilityMeasure_studentTMeasure (by exact_mod_cast hν i)
  have hind : iIndepFun (fun i (T : ι → ℝ) => T i) (studentTVec ν) :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
  have hind' := hind.precomp (g := fun j : {i // p i} => (j : ι)) Subtype.val_injective
  rw [hind'.map_fun_eq_pi_map fun j => (measurable_pi_apply _).aemeasurable]
  refine congrArg Measure.pi (funext fun j => ?_)
  exact (measurePreserving_eval (fun i => studentTMeasure (ν i)) (j : ι)).map_eq

/-- A sum over `ι` whose terms vanish outside `p` is the sum over the subtype. -/
lemma sum_eq_sum_subtype {f : ι → ℝ} (hf : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ j : {i // p i}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // ¬ p i} => f i)
      (fun i _ => hf i i.property), add_zero]

/-- The `(1-ε)`-quantile of `g(∑ s_i T_i)` only involves the groups where `s_i ≠ 0`. -/
lemma sInf_studentTVec_restrict {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) {g : ℝ → ℝ} (hg : Measurable g)
    (b : ℝ≥0∞) {s : ι → ℝ} (hs : ∀ i, ¬ p i → s i = 0) :
    sInf {t : ℝ | 0 ≤ t ∧ b ≤ studentTVec ν {T | g (∑ i, s i * T i) ≤ t}} =
      sInf {t : ℝ | 0 ≤ t ∧ b ≤ studentTVec (fun j : {i // p i} => ν j)
        {T | g (∑ j : {i // p i}, s j * T j) ≤ t}} := by
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  have hmeas : MeasurableSet {T : {i // p i} → ℝ | g (∑ j : {i // p i}, s j * T j) ≤ t} :=
    measurableSet_le (hg.comp (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_pi_apply j))) measurable_const
  rw [← studentTVec_map_restrict (p := p) hν, Measure.map_apply (by fun_prop) hmeas]
  have hset : {T : ι → ℝ | g (∑ i, s i * T i) ≤ t} =
      (fun (T : ι → ℝ) (j : {i // p i}) => T j) ⁻¹' {T | g (∑ j : {i // p i}, s j * T j) ≤ t} := by
    ext T
    simp only [mem_ofPred_eq, mem_preimage]
    rw [sum_eq_sum_subtype (p := p) (f := fun i => s i * T i) fun i hi => by simp [hs i hi]]
  rw [hset]

lemma fiducialHalfWidth_restrict {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) {s : ι → ℝ}
    (hs : ∀ i, ¬ p i → s i = 0) :
    fiducialHalfWidth ν ε s = fiducialHalfWidth (fun j : {i // p i} => ν j) ε (fun j => s j) :=
  by unfold fiducialHalfWidth; exact sInf_studentTVec_restrict hν continuous_abs.measurable _ hs

lemma fiducialUpperWidth_restrict {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) {s : ι → ℝ}
    (hs : ∀ i, ¬ p i → s i = 0) :
    fiducialUpperWidth ν ε s = fiducialUpperWidth (fun j : {i // p i} => ν j) ε (fun j => s j) :=
  by unfold fiducialUpperWidth; exact sInf_studentTVec_restrict (g := id) hν measurable_id _ hs

end Restrict

end BehrensFisher
