/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module


public import LeanPool.SolaUnique.Paper.Existence.Lift.Step3
public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Library.Common.Flux

/-! # prop:lift#step4

Test the shifted level law before adding back the lift equation. This separates the
absolutely integrable flux pairing from the two errors on the bad pieces.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)]

variable {hn : 2 ≤ n} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
  {hp1 : 1 < p}
  {a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
  {V : (Fin n → ℝ) → EReal}
  {μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
  {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
  {u₀ : SobolevSpace Ω p} {u₀t ut : (Fin n → ℝ) → ℝ}

private theorem small_error {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (β : ℕ → FiniteMeasure X)
    (b : FiniteMeasure X) (hb : Tendsto β atTop (𝓝 b))
    (E : ℕ → Set X) (hE : ∀ j, MeasurableSet (E j))
    (ht : Tendsto (fun j => (β j : Measure X) (E j)ᶜ) atTop (𝓝 0))
    (w : X → ℝ) (φ : X →ᵇ ℝ) {M : ℝ}
    (hi : ∀ᶠ j in atTop, Integrable w (β j : Measure X))
    (he : ∀ᶠ j in atTop, ∀ᵐ x ∂(β j : Measure X), ‖w x‖ ≤ M ∧ (x ∈ E j → w x = φ x)) :
    Tendsto (fun j => ∫ x, w x ∂(β j : Measure X)) atTop (𝓝 (∫ x, φ x ∂(b : Measure X))) := by
  have hh := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).mul_const (M + ‖φ‖)
  rw [ENNReal.toReal_zero, zero_mul] at hh
  have hz : Tendsto (fun j => (∫ x, w x ∂(β j : Measure X)) -
      ∫ x, φ x ∂(β j : Measure X)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hi, he] with j hj h
    have hφ := φ.integrable (μ := (β j : Measure X))
    rw [← integral_sub hj hφ]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 := (integrable_const (μ := (β j : Measure X)) (M + ‖φ‖)).indicator (hE j).compl
    refine (integral_mono_ae (hj.sub hφ).norm h1 ?_).trans ?_
    · filter_upwards [h] with x hx
      by_cases hx' : x ∈ E j
      · rw [Set.indicator_of_notMem (not_not.mpr hx'), Pi.sub_apply, hx.2 hx', sub_self, norm_zero]
      rw [Set.indicator_of_mem (show x ∈ (E j)ᶜ from hx')]
      exact (norm_sub_le _ _).trans (add_le_add hx.1 (φ.norm_coe_le_norm x))
    · rw [integral_indicator_const _ (hE j).compl, smul_eq_mul]
      exact le_rfl
  simpa only [sub_add_cancel, zero_add] using hz.add
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hb φ)

variable {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
  {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}

private theorem level_limit (hp : 1 < p)
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (b : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) (hb : Tendsto β atTop (𝓝 b))
    (hd : ∀ j : ℕ, 0 < j → ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → (β j : Measure ↥(Problem.dirichlet.carrier Ω)) E = 0)
    (E : ℕ → Set ↥(Problem.dirichlet.carrier Ω)) (hE : ∀ j, MeasurableSet (E j))
    (ht : Tendsto (fun j : ℕ => (β j : Measure ↥(Problem.dirichlet.carrier Ω)) (E j)ᶜ) atTop (𝓝 0))
    (hgood : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(β j : Measure ↥(Problem.dirichlet.carrier Ω)),
      x ∈ E j → (j : ℝ) / 2 < σ * ut x)
    {w q : (Fin n → ℝ) → ℝ} (hw : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) w)
    (hq : ContinuousOn q (Ω : Set (Fin n → ℝ)))
    (hqb : MemLp q ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |w x| ≤ M))
    (hi : ∀ j : ℕ, 0 < j → Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => w x)
      (β j : Measure ↥(Problem.dirichlet.carrier Ω)))
    {k : ℝ} (hk : 0 < k) (he : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      k < σ * u x → w x = q x) :
    Tendsto (fun j : ℕ => ∫ x, w (x : Fin n → ℝ)
      ∂(β j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
      (𝓝 (∫ x, q (x : Fin n → ℝ) ∂(b : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  obtain ⟨C, -, hC⟩ := DMOP.DR1_bound_of_continuousOn hq hqb
  let φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => q x) hq.domRestrict C
      (fun x => by rw [Real.norm_eq_abs]; exact hC x x.property)
  refine small_error (fun j => β j) b (hb.comp tendsto_natCast_atTop_atTop)
    E hE ht (fun x => w x) φ (M := M) ((eventually_gt_atTop 0).mono hi) ?_
  let t := k + 1
  have hkt : k < t := lt_add_one _
  have ht0 := hk.trans hkt
  obtain ⟨z, hz, -⟩ := htr t ht0
  have hzt := hut t ht0 z hz
  let F := fun s : ℝ => max 0 (min 1 ((σ * s - k) / (t - k)))
  have hF : Continuous F := by unfold F; fun_prop
  have hq' := DMOP.DR1_qe_eq_on hp hzt.1 (hzt.2.1.trans hz) hF hw hq (by
    filter_upwards [he] with x hx hne
    apply hx
    have h := DMOP.DR1_cut_ne_zero hkt hne
    rcases hσ with rfl | rfl
    · rw [one_mul] at h ⊢
      exact DMOP.DR1_trunc_gt ht0 hk h
    · rw [neg_one_mul] at h ⊢
      linarith [DMOP.DR1_trunc_lt ht0 hk (show trunc t ht0 (u x) < -k by linarith)])
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 * t))] with j hj hj'
  filter_upwards [DMOP.DR1_ae_of_qe hp (hd j hj) hM, hgood j hj,
    DMOP.DR1_ae_of_qe hp (hd j hj) hq'] with x hx hy hz
  refine ⟨by rwa [Real.norm_eq_abs], fun hx' => hz ?_⟩
  have h : t < σ * ut x := by linarith [hy hx']
  change F (trunc t ht0 (ut x)) = 1
  have hEq : σ * trunc t ht0 (ut x) = t := by
    unfold trunc
    rcases hσ with rfl | rfl
    · rw [one_mul] at h ⊢
      rw [min_eq_right h.le, max_eq_right (by linarith)]
    · rw [neg_one_mul] at h ⊢
      rw [max_eq_left ((min_le_left _ _).trans (by linarith)), neg_neg]
  unfold F
  rw [hEq, DMOP.DR1_cut_one hkt]

private theorem pairing
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hflux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => a x (D x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (w : SobolevSpace Ω p) {k r : ℝ} (hk : 0 < k) (hr : (n : ℝ) < r)
    {hr1 : 1 ≤ r} {wp wm : (Fin n → ℝ) → ℝ} {Gp Gm : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGp : MemSobolev Ω r hr1 wp Gp) (hGm : MemSobolev Ω r hr1 wm Gm)
    (hwp : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < u x → w.value x = wp x)
    (hwm : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x < -k → w.value x = wm x) :
    Integrable (fun x => dot (a x (D x)) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp1 := one_lt_two.trans hp
  have hr' : 1 < r := by linarith
  have : (ENNReal.ofReal (r / (r - 1))).HolderConjugate (ENNReal.ofReal r) :=
    (Real.HolderConjugate.conjExponent hr').symm.ennrealOfReal
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hA := hflux (r / (r - 1)) (by rw [le_div_iff₀ (by linarith)]; linarith)
    (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  have hi := integrable_dot hA hGp.2.1
  have hj := integrable_dot hA hGm.2.1
  obtain ⟨z, -, hz⟩ := htr (k + 1) (by positivity)
  have hgrow : ∀ᵐ x ∂m, ∀ y, len (a x y) ≤ Λ * (1 + len y ^ (p - 1)) :=
    hg.mono fun _ hx y => (hx y y y).1
  have hB := memLp_flux hp1 ha.1 ha.2 (memLp_const (μ := m) (1 : ℝ)) hgrow (Lp.memLp z.grad)
  have hw := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp w.grad)
  have hl := integrable_dot ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      hB) hw
  refine ((hl.norm.add hi.norm).add hj.norm).mono'
    (continuous_dot.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)) ?_
  filter_upwards [DMOP.DR1_grad_eq_on hΩb hr1 w hGp hwp,
    DMOP.DR1_grad_eq_on hΩb hr1 w hGm hwm, hz] with x hx hy hz
  change _ ≤ ‖dot (a x (WithLp.ofLp (z.grad x))) (WithLp.ofLp (w.grad x))‖ +
    ‖dot (a x (D x)) (Gp x)‖ + ‖dot (a x (D x)) (Gm x)‖
  by_cases hx' : k < u x
  · rw [hx hx']
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  by_cases hy' : u x < -k
  · rw [hy hy']
    exact le_add_of_nonneg_left (by positivity)
  have hm : x ∈ {x | |u x| < k + 1} := by
    change |u x| < k + 1
    rw [abs_lt]
    constructor <;> linarith
  rw [hz, Set.indicator_of_mem hm]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

private theorem diffuse_part {X : Type} [MeasurableSpace X] (d : SignedMeasure X)
    (S : ℕ → Set X) (hS : ∀ j, MeasurableSet (S j))
    (hcov : ∀ᵐ x ∂d.variation, ∀ᶠ j in atTop, x ∈ S j)
    (w : X → ℝ) {M : ℝ} (hb : ∀ᵐ x ∂d.variation, |w x| ≤ M)
    (hi : ∀ j : ℕ, 0 < j → (d.restrict (S j)).Integrable w) :
    d.Integrable w ∧ Tendsto (fun j => ∫ᵛ x, w x ∂<•(d.restrict (S j))) atTop
      (𝓝 (∫ᵛ x, w x ∂<•d)) := by
  have : IsFiniteMeasure d.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable ((S j).indicator w) d.variation := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    refine (aestronglyMeasurable_indicator_iff (hS j)).2 ?_
    have h := (hi j hj).aestronglyMeasurable
    rwa [VectorMeasure.variation_restrict (hS j)] at h
  have ht : ∀ᵐ x ∂d.variation, Tendsto (fun j => (S j).indicator w x) atTop (𝓝 (w x)) :=
    hcov.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun j hj =>
      (Set.indicator_of_mem hj w).symm)
  have hw : AEStronglyMeasurable w d.variation :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => show
      AEStronglyMeasurable ((S (j + 1)).indicator w) d.variation from by
        refine (aestronglyMeasurable_indicator_iff (hS (j + 1))).2 ?_
        have h := (hi _ (Nat.succ_pos j)).aestronglyMeasurable
        rwa [VectorMeasure.variation_restrict (hS (j + 1))] at h)
      (ht.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
  refine ⟨(integrable_const M).mono' hw (hb.mono fun x hx => by rwa [Real.norm_eq_abs]), ?_⟩
  have h := VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) hm
    ⟨M, Eventually.of_forall fun j => hb.mono fun x hx => (norm_indicator_le_norm_self _ _).trans
      (by rwa [Real.norm_eq_abs])⟩ ht
  exact h.congr fun j => VectorMeasure.integral_indicator (hS j)

omit [Fact (1 ≤ p)] in
private theorem shifted_limit
    (hshift : IsEnergyLiftShift a u₀ a₀)
    (hD : D = fun x => WithLp.ofLp (u₀.grad x) + G x)
    (w : SobolevSpace Ω p)
    (hi : Integrable (fun x => dot (a x (D x)) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hi₀ : Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hlev : ∀ j : ℕ, 0 < j → Integrable ({x | |v x| < (j : ℝ)}.indicator
      (fun x => dot (a₀ x (G x)) (WithLp.ofLp (w.grad x)))) (volume.restrict (Ω : Set (Fin n →
          ℝ)))) :
    Tendsto (fun j : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)), {x | |v x| < (j : ℝ)}.indicator
      (fun x => dot (a₀ x (G x)) (WithLp.ofLp (w.grad x))) x) atTop
      (𝓝 ((∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (D x)) (WithLp.ofLp (w.grad x))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp (w.grad
            x)))) := by
  let F := fun x => dot (a₀ x (G x)) (WithLp.ofLp (w.grad x))
  have hf : F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => dot (a x (D x)) (WithLp.ofLp (w.grad x)) -
        dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp (w.grad x))) := by
    filter_upwards [hshift (fun x => WithLp.ofLp (u₀.grad x)) EventuallyEq.rfl] with x hx
    unfold F
    rw [hx, dot_sub_left, hD]
  have hiF : Integrable F (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hi.sub hi₀).congr hf.symm
  have hl : Tendsto (fun j : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
      {x | |v x| < (j : ℝ)}.indicator F x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
      ((eventually_gt_atTop 0).mono fun j hj => (hlev j hj).aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
      hiF.norm (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |v x|)] with j hj
    exact (Set.indicator_of_mem (show x ∈ {y | |v y| < (j : ℝ)} from hj) F).symm
  rw [integral_congr_ae hf, integral_sub hi hi₀] at hl
  exact hl

private theorem rearrange {a b c d e : ℝ} (h : a - b = c + d - e) :
    a = c + b + d - e := by linarith

private theorem integrable_cont_tail {q : (Fin n → ℝ) → ℝ} (hq : ContinuousOn q (Ω : Set (Fin n
    → ℝ)))
      (hb : MemLp q ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
      (b : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => q x) (b : Measure
          ↥(Problem.dirichlet.carrier Ω)) := by
    obtain ⟨C, -, hC⟩ := DMOP.DR1_bound_of_continuousOn hq hb
    exact (integrable_const C).mono' hq.domRestrict.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x x.property)

private theorem covers_real (t : EReal) (ht : t ≠ ⊤ ∧ t ≠ ⊥) :
    ∀ᶠ j : ℕ in atTop, ((-(j : ℝ) : ℝ) : EReal) < t ∧ t < ((j : ℝ) : EReal) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop |t.toReal|)] with j hj
  have hh : -(j : ℝ) < t.toReal ∧ t.toReal < (j : ℝ) := abs_lt.mp hj
  conv => lhs; rhs; rw [← EReal.coe_toReal ht.1 ht.2]
  conv => rhs; lhs; rw [← EReal.coe_toReal ht.1 ht.2]
  exact ⟨EReal.coe_lt_coe_iff.mpr hh.1, EReal.coe_lt_coe_iff.mpr hh.2⟩

private theorem diffuse_limit_of_levels
    (hp1 : 1 < p)
    (hd' : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.variation E = 0)
    (hv : Measurable (fun x : ↥(Problem.dirichlet.carrier Ω) => V x))
    (hfin : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => V x ≠ ⊤ ∧ V x ≠ ⊥))
    {M : ℝ} {wt : (Fin n → ℝ) → ℝ}
    (hMq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |wt x| ≤ M)) :
    let S := fun j : ℕ => {x : ↥(Problem.dirichlet.carrier Ω) |
      ((-(j : ℝ) : ℝ) : EReal) < V x ∧ V x < ((j : ℝ) : EReal)}
    (∀ j : ℕ, 0 < j → (μd.restrict (S j)).Integrable (fun x => wt (x : Fin n → ℝ))) →
    μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
    Tendsto (fun j => ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(μd.restrict (S j))) atTop
      (𝓝 (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd)) := by
  intro S hi
  have hc : ∀ᵐ x ∂μd.variation, ∀ᶠ j in atTop, x ∈ S j := by
    filter_upwards [DMOP.DR1_ae_of_qe hp1 hd' hfin] with x hx
    exact covers_real (V x) hx
  have hs : ∀ j, MeasurableSet (S j) := fun j => hv
    (measurableSet_Ioo (a := ((-(j : ℝ) : ℝ) : EReal)) (b := ((j : ℝ) : EReal)))
  have hb : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, |wt x| ≤ M :=
      DMOP.DR1_ae_of_qe hp1 hd' hMq
  exact diffuse_part μd S hs hc (fun x => wt x) hb hi

/-- prop:lift#step4. The identity for all bounded zero-trace tests
with continuous Sobolev tail partners. The sets `Ep`, `Em` are the good sets of Step 3.
Only their mass and height properties are used. -/
theorem step4
    (hp : 2 < p) (hpn : p < n) {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (h₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (u₀.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = ℒ φ)
    (hshift : IsEnergyLiftShift a u₀ a₀)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hLL : DMOP.LevelLaws hn Ω hΩb p hp1 a₀ μd μp μm v G V βp βm)
    (hfin : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => V x ≠ ⊤ ∧ V x ≠ ⊥))
    (hD : D = fun x => WithLp.ofLp (u₀.grad x) + G x)
    (hflux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => a x (D x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator D)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .dirichlet Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (Ep Em : ℕ → Set ↥(Problem.dirichlet.carrier Ω))
    (hEp : ∀ j, MeasurableSet (Ep j)) (hEm : ∀ j, MeasurableSet (Em j))
    (hlp : Tendsto (fun j : ℕ => (βp j : Measure ↥(Problem.dirichlet.carrier Ω)) (Ep j)ᶜ)
      atTop (𝓝 0))
    (hlm : Tendsto (fun j : ℕ => (βm j : Measure ↥(Problem.dirichlet.carrier Ω)) (Em j)ᶜ)
      atTop (𝓝 0))
    (hgp : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βp j : Measure ↥(Problem.dirichlet.carrier Ω)),
      x ∈ Ep j → (j : ℝ) / 2 < ut x)
    (hgm : ∀ j : ℕ, 0 < j → ∀ᵐ x ∂(βm j : Measure ↥(Problem.dirichlet.carrier Ω)),
      x ∈ Em j → (j : ℝ) / 2 < -ut x) :
    ∀ (w : ↥(Problem.dirichlet.testSubmodule Ω p)),
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ (k r : ℝ) (hr1 : 1 ≤ r) (wp wm : (Fin n → ℝ) → ℝ), 0 < k → (n : ℝ) < r →
      (∃ Gp, MemSobolev Ω r hr1 wp Gp) → (∃ Gm, MemSobolev Ω r hr1 wm Gm) →
      MemLp wp ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp wm ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ContinuousOn wp (Ω : Set (Fin n → ℝ)) → ContinuousOn wm (Ω : Set (Fin n → ℝ)) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < u x → (w : SobolevSpace Ω p).value x =
          wp x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), u x < -k → (w : SobolevSpace Ω p).value x =
          wm x) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
      wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
      Integrable (fun x => dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (D x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
        (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) + ℒ w +
          (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  intro w hwb k r hr1 wp wm hk hr hGp hGm hwpb hwmb hwpc hwmc hwp hwm wt hwtq hwtw
  obtain ⟨Gp, hGp⟩ := hGp
  obtain ⟨Gm, hGm⟩ := hGm
  have hi := pairing hΩb hp hpn ha hg hflux htr w hk hr hGp hGm hwp hwm
  have hlev := fun (j : ℕ) (hj : 0 < j) => hLL.2.2.2.2 _ (Nat.cast_pos.mpr hj) w w.property
    hwb wt hwtq hwtw
  obtain ⟨M, hMq⟩ : ∃ M : ℝ,
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |wt x| ≤ M) :=
    ⟨_, DMOP.DR1_qe_bound hp1 lpNorm_nonneg hwtq hwtw
      ((ae_le_lpNorm_exponent_top hwb).mono fun x hx => by rwa [Real.norm_eq_abs] at hx)⟩
  have lp := level_limit hp1 htr hut 1 (.inl rfl) βp μp hLL.2.2.1
    (fun j hj E hE hs => ((hLL.2.1 _ (Nat.cast_pos.mpr hj)).1 E hE hs).1)
    Ep hEp hlp (by simpa only [one_mul] using hgp) hwtq hwpc hwpb hMq
    (fun j hj => (hlev j hj).2.2.1) hk (by
      filter_upwards [hwtw, hwp] with x hx hy
      rw [one_mul, hx]
      exact hy)
  have lm := level_limit hp1 htr hut (-1) (.inr rfl) βm μm hLL.2.2.2.1
    (fun j hj E hE hs => ((hLL.2.1 _ (Nat.cast_pos.mpr hj)).1 E hE hs).2)
    Em hEm hlm (by simpa only [neg_one_mul] using hgm) hwtq hwmc hwmb hMq
    (fun j hj => (hlev j hj).2.2.2.1) hk (by
      filter_upwards [hwtw, hwm] with x hx hy
      rw [neg_one_mul, hx]
      exact fun h => hy (by linarith only [h]))
  have hd' := hd.2.1
  rw [SignedMeasure.totalVariation_eq_variation] at hd'
  obtain ⟨hiD, ld⟩ := diffuse_limit_of_levels hp1 hd' hLL.1 hfin hMq (fun j hj => (hlev j hj).2.1)
  refine ⟨hi, hiD, integrable_cont_tail hwpc hwpb μp, integrable_cont_tail hwmc hwmb μm, ?_⟩
  have hl := shifted_limit (v := v) hshift hD w hi (h₀ w).1 (fun j hj => (hlev j hj).1)
  rw [(h₀ w).2] at hl
  refine rearrange (tendsto_nhds_unique (hl.congr' ?_) ((ld.add lp).sub lm))
  exact (eventually_gt_atTop 0).mono fun j hj => (hlev j hj).2.2.2.2

end PLaplace.Paper.prop_lift

end
