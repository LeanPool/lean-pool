/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.WeightedBK.Quantile
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.BK
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The BK inequality for strict path inequalities

Let `F` be an atomless probability law on `[0, ∞)` and `Q` the product of copies of `F` on a
finite index set `ι` (the edges). A *path event* is given by a finite family of witnesses
`(W, β)`, `W ⊆ ι`: it occurs when some witness has `∑_{e ∈ W} ω e < β`. For path events
`A₀, …, A_{q-1}` (repetitions allowed), the *disjoint occurrence* asks for witnesses with pairwise
disjoint edge sets.

**Weighted BK** (`measure_disjEv_le`): `Q(disjoint occurrence) ≤ ∏ Q(A_k)`.

Proof. At precision `r` each weight is replaced by the upper end of its
dyadic quantile bin; the bin index is a uniformly distributed `r`-bit number
(`map_bitsMap_eq_bernoulliPi`), the rounded path inequalities are decreasing events of the
independent fair bits, and disjoint witnesses give disjoint bit certificates. The finite Bernoulli
BK inequality (`AhlbergHoffman.BK.measure_disjointOccFamily_le_of_isLowerSet`) bounds the rounded
disjoint occurrence; rounded witnesses are witnesses, and every disjoint occurrence is a rounded
one at all fine precisions, almost surely (`eventually_theta_bin_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology unitInterval
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413.WeightedBK

open AhlbergHoffman.BK

/-! ### Bits -/

/-- `r`-bit vectors and the numbers below `2^r`. -/
def bitsEquiv (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The value of a bit vector. -/
def valB {r : ℕ} (γ : Fin r → Bool) : ℕ := bitsEquiv r γ

theorem valB_lt {r : ℕ} (γ : Fin r → Bool) : valB γ < 2 ^ r := (bitsEquiv r γ).isLt

theorem valB_eq {r : ℕ} (γ : Fin r → Bool) :
    valB γ = ∑ i : Fin r, (if γ i then 1 else 0) * 2 ^ (i : ℕ) := by
  simp only [valB, bitsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    finFunctionFinEquiv_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : γ i <;> simp [h, finTwoEquiv]

theorem valB_mono {r : ℕ} {γ γ' : Fin r → Bool} (h : γ ≤ γ') : valB γ ≤ valB γ' := by
  rw [valB_eq, valB_eq]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  have := h i
  revert this
  cases γ i <;> cases γ' i <;> simp

/-- The bit vector of a number below `2^r` (junk above). -/
def bitsN (r n : ℕ) : Fin r → Bool :=
  if h : n < 2 ^ r then (bitsEquiv r).symm ⟨n, h⟩ else fun _ => false

theorem valB_bitsN {r n : ℕ} (h : n < 2 ^ r) : valB (bitsN r n) = n := by
  rw [bitsN, dite_eq_left_of_eq_true (eq_true h), valB, Equiv.apply_symm_apply]

theorem bitsN_eq_iff {r n : ℕ} (h : n < 2 ^ r) (γ : Fin r → Bool) :
    bitsN r n = γ ↔ n = valB γ := by
  constructor
  · rintro rfl; exact (valB_bitsN h).symm
  · rintro rfl
    rw [bitsN, dite_eq_left_of_eq_true (eq_true h)]
    exact (Equiv.symm_apply_eq _).2 rfl

/-! ### The bit map of a weight configuration -/

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The bits of the bin of a weight. -/
noncomputable def bitsT (F : Measure ℝ≥0) (r : ℕ) (t : ℝ≥0) : Fin r → Bool := bitsN r (bin F r t)

omit [IsProbabilityMeasure F] in
theorem valB_bitsT (r : ℕ) (t : ℝ≥0) : valB (bitsT F r t) = bin F r t :=
  valB_bitsN (bin_lt r t)

theorem measurable_bitsT (hF : ∀ x, F {x} = 0) (r : ℕ) : Measurable (bitsT F r) :=
  (measurable_of_countable (bitsN r)).comp (measurable_bin hF r)

theorem measure_bitsT_eq (hF : ∀ x, F {x} = 0) (r : ℕ) (γ : Fin r → Bool) :
    F {t | bitsT F r t = γ} = ENNReal.ofReal (1 / 2 ^ r) := by
  have : {t | bitsT F r t = γ} = {t | bin F r t = valB γ} := by
    ext t
    exact bitsN_eq_iff (bin_lt r t) γ
  rw [this, measure_bin_eq hF (valB_lt γ)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bits of all the weights. -/
noncomputable def bitsMap (F : Measure ℝ≥0) (r : ℕ) (ω : ι → ℝ≥0) : ι × Fin r → Bool :=
  fun p => bitsT F r (ω p.1) p.2

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_bitsMap (hF : ∀ x, F {x} = 0) (r : ℕ) :
    Measurable (bitsMap (ι := ι) F r) := by
  rw [measurable_pi_iff]
  intro p
  exact (measurable_pi_apply p.2).comp ((measurable_bitsT hF r).comp (measurable_pi_apply p.1))

/-- The fair coin. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

omit [DecidableEq ι] in
/-- **The bits are independent fair coins.** -/
theorem map_bitsMap_eq_bernoulliPi (hF : ∀ x, F {x} = 0) (r : ℕ) :
    (Measure.pi fun _ : ι => F).map (bitsMap F r) = bernoulliPi (fun _ : ι × Fin r => half) := by
  refine Measure.ext_of_singleton fun β => ?_
  rw [Measure.map_apply (measurable_bitsMap hF r) (measurableSet_singleton β)]
  have hpre : bitsMap F r ⁻¹' {β} =
      Set.pi univ (fun e : ι => {t | bitsT F r t = fun i => β (e, i)}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, mem_ofPred_eq, true_imp_iff]
    constructor
    · rintro rfl e; rfl
    · intro h
      funext p
      rw [bitsMap, h p.1]
  rw [hpre, Measure.pi_pi]
  simp_rw [measure_bitsT_eq hF r]
  rw [bernoulliPi, Measure.pi_singleton]
  have hb : ∀ p : ι × Fin r, (Ber(true, false, half) : Measure Bool) {β p} =
      ENNReal.ofReal (1 / 2) := by
    intro p
    rw [bernoulli_singleton]
    congr 1
    cases β p <;> simp [half]; norm_num
  simp_rw [hb]
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
    ← pow_mul, mul_comm, one_div]

/-! ### Path events and their rounded versions -/

/-- A path event: some witness `(W, β)` of the family has `∑_{e ∈ W} ω e < β`. -/
def pathEv (Wt : Finset (Finset ι × ℝ)) : Set (ι → ℝ≥0) :=
  {ω | ∃ p ∈ Wt, ∑ e ∈ p.1, (ω e : ℝ) < p.2}

/-- Disjoint occurrence of path events: witnesses with pairwise disjoint edge sets. -/
def disjEv {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) : Set (ι → ℝ≥0) :=
  {ω | ∃ w : Fin q → Finset ι × ℝ, (∀ k, w k ∈ Wt k) ∧
    Pairwise (fun k l => Disjoint (w k).1 (w l).1) ∧ ∀ k, ∑ e ∈ (w k).1, (ω e : ℝ) < (w k).2}

variable (F) in
/-- The rounded bit event of a path event at precision `r`. -/
noncomputable def bitEv (r : ℕ) (Wt : Finset (Finset ι × ℝ)) : Set (ι × Fin r → Bool) :=
  {β | ∃ p ∈ Wt, (∀ e ∈ p.1, valB (fun i => β (e, i)) + 1 < 2 ^ r) ∧
    ∑ e ∈ p.1, (theta F r (valB (fun i => β (e, i)) + 1) : ℝ) < p.2}

omit [Fintype ι] [DecidableEq ι] in
theorem isLowerSet_bitEv (hF : ∀ x, F {x} = 0) (r : ℕ) (Wt : Finset (Finset ι × ℝ)) :
    IsLowerSet (bitEv F r Wt) := by
  rintro β β' hle ⟨p, hp, htop, hsum⟩
  have hmono : ∀ e, valB (fun i => β' (e, i)) ≤ valB (fun i => β (e, i)) :=
    fun e => valB_mono fun i => hle (e, i)
  refine ⟨p, hp, fun e he => lt_of_le_of_lt (Nat.add_le_add_right (hmono e) 1) (htop e he), ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun e he => ?_) hsum
  exact NNReal.coe_le_coe.2 (theta_le_theta hF (Nat.succ_pos _)
    (Nat.add_le_add_right (hmono e) 1) (htop e he))

omit [Fintype ι] [DecidableEq ι] in
theorem bitsMap_preimage_bitEv_subset (hF : ∀ x, F {x} = 0) (r : ℕ)
    (Wt : Finset (Finset ι × ℝ)) : bitsMap F r ⁻¹' bitEv F r Wt ⊆ pathEv Wt := by
  rintro ω ⟨p, hp, htop, hsum⟩
  refine ⟨p, hp, lt_of_le_of_lt (Finset.sum_le_sum fun e he => ?_) hsum⟩
  have hv : valB (fun i => bitsMap F r ω (e, i)) = bin F r (ω e) := valB_bitsT r (ω e)
  have ht := htop e he
  rw [hv] at ht ⊢
  exact NNReal.coe_le_coe.2 (le_theta_bin hF ht)

variable (F) in
/-- The rounded disjoint occurrence at precision `r`. -/
noncomputable def roundEv (r : ℕ) {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Set (ι → ℝ≥0) :=
  {ω | ∃ w : Fin q → Finset ι × ℝ, (∀ k, w k ∈ Wt k) ∧
    Pairwise (fun k l => Disjoint (w k).1 (w l).1) ∧
    ∀ k, (∀ e ∈ (w k).1, bin F r (ω e) + 1 < 2 ^ r) ∧
      ∑ e ∈ (w k).1, (theta F r (bin F r (ω e) + 1) : ℝ) < (w k).2}

omit [IsProbabilityMeasure F] [Fintype ι] [DecidableEq ι] in
theorem roundEv_subset (r : ℕ) {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    roundEv F r Wt ⊆ bitsMap F r ⁻¹' disjointOccFamily (fun k => bitEv F r (Wt k)) := by
  rintro ω ⟨w, hw, hdisj, hround⟩
  refine ⟨fun k => (w k).1 ×ˢ Finset.univ, fun k l hkl => ?_, fun k β' hβ' => ?_⟩
  · exact Finset.disjoint_product.2 (Or.inl (hdisj hkl))
  · have hv : ∀ e ∈ (w k).1, valB (fun i => β' (e, i)) = bin F r (ω e) := by
      intro e he
      have : (fun i => β' (e, i)) = bitsT F r (ω e) := by
        funext i
        exact hβ' (e, i) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
      rw [this, valB_bitsT]
    refine ⟨w k, hw k, fun e he => (hv e he) ▸ (hround k).1 e he, ?_⟩
    rw [Finset.sum_congr rfl fun e he => by rw [hv e he]]
    exact (hround k).2

omit [DecidableEq ι] in
/-- **BK at a fixed precision.** -/
theorem measure_roundEv_le (hF : ∀ x, F {x} = 0) (r : ℕ) {q : ℕ}
    (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Measure.pi (fun _ : ι => F) (roundEv F r Wt) ≤
      ∏ k, Measure.pi (fun _ : ι => F) (pathEv (Wt k)) := by
  have hmeas : ∀ S : Set (ι × Fin r → Bool), MeasurableSet S := fun S => S.toFinite.measurableSet
  calc Measure.pi (fun _ : ι => F) (roundEv F r Wt)
      ≤ Measure.pi (fun _ : ι => F)
          (bitsMap F r ⁻¹' disjointOccFamily (fun k => bitEv F r (Wt k))) :=
        measure_mono (roundEv_subset r Wt)
    _ = bernoulliPi (fun _ : ι × Fin r => half)
          (disjointOccFamily (fun k => bitEv F r (Wt k))) := by
        rw [← map_bitsMap_eq_bernoulliPi hF r, Measure.map_apply (measurable_bitsMap hF r)
          (hmeas _)]
    _ ≤ ∏ k, bernoulliPi (fun _ : ι × Fin r => half) (bitEv F r (Wt k)) :=
        measure_disjointOccFamily_le_of_isLowerSet _ _ fun k => isLowerSet_bitEv hF r (Wt k)
    _ = ∏ k, Measure.pi (fun _ : ι => F) (bitsMap F r ⁻¹' bitEv F r (Wt k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← map_bitsMap_eq_bernoulliPi hF r, Measure.map_apply (measurable_bitsMap hF r)
          (hmeas _)]
    _ ≤ ∏ k, Measure.pi (fun _ : ι => F) (pathEv (Wt k)) :=
        Finset.prod_le_prod fun k _ =>
          measure_mono (bitsMap_preimage_bitEv_subset hF r (Wt k))

/-! ### Passing to the limit -/

omit [Fintype ι] [DecidableEq ι] in
/-- At a configuration of good weights, a strict witness inequality persists after rounding at all
fine precisions. -/
theorem eventually_round (hF : ∀ x, F {x} = 0) {ω : ι → ℝ≥0} (hgood : ∀ e, ω e ∈ goodSet F)
    {W : Finset ι} {β : ℝ} (hsum : ∑ e ∈ W, (ω e : ℝ) < β) :
    ∀ᶠ r in atTop, (∀ e ∈ W, bin F r (ω e) + 1 < 2 ^ r) ∧
      ∑ e ∈ W, (theta F r (bin F r (ω e) + 1) : ℝ) < β := by
  set g : ℝ := β - ∑ e ∈ W, (ω e : ℝ) with hg
  have hgpos : 0 < g := by linarith
  set δ : ℝ≥0 := (g / (2 * (W.card + 1))).toNNReal with hδ
  have hδval : (δ : ℝ) = g / (2 * (W.card + 1)) :=
    Real.coe_toNNReal _ (div_nonneg hgpos.le (by positivity))
  have hδpos : 0 < δ := by
    rw [← NNReal.coe_pos, hδval]
    exact div_pos hgpos (by positivity)
  have hev : ∀ᶠ r in atTop, ∀ e ∈ W, bin F r (ω e) + 1 < 2 ^ r ∧
      theta F r (bin F r (ω e) + 1) ≤ ω e + δ :=
    (eventually_all_finset W).2 fun e _ => eventually_theta_bin_le hF (hgood e) hδpos
  filter_upwards [hev] with r hr
  refine ⟨fun e he => (hr e he).1, ?_⟩
  calc ∑ e ∈ W, (theta F r (bin F r (ω e) + 1) : ℝ) ≤ ∑ e ∈ W, ((ω e : ℝ) + δ) :=
        Finset.sum_le_sum fun e he => by exact_mod_cast (hr e he).2
    _ = ∑ e ∈ W, (ω e : ℝ) + W.card * (δ : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ < β := by
        have h1 : (W.card : ℝ) * (δ : ℝ) = W.card * g / (2 * (W.card + 1)) := by
          rw [hδval]; ring
        have h2 : (W.card : ℝ) * g / (2 * (W.card + 1)) < g := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Almost surely, every disjoint occurrence is a rounded one at all fine precisions. -/
theorem disjEv_inter_subset (hF : ∀ x, F {x} = 0) {q : ℕ}
    (Wt : Fin q → Finset (Finset ι × ℝ)) :
    disjEv Wt ∩ {ω | ∀ e, ω e ∈ goodSet F} ⊆ ⋃ R : ℕ, ⋂ r ≥ R, roundEv F r Wt := by
  rintro ω ⟨⟨w, hw, hdisj, hsum⟩, hgood⟩
  have hev : ∀ᶠ r in atTop, ∀ k, (∀ e ∈ (w k).1, bin F r (ω e) + 1 < 2 ^ r) ∧
      ∑ e ∈ (w k).1, (theta F r (bin F r (ω e) + 1) : ℝ) < (w k).2 :=
    eventually_all.2 fun k => eventually_round hF hgood (hsum k)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  exact mem_iUnion.2 ⟨R, mem_iInter₂.2 fun r hr => ⟨w, hw, hdisj, hR r hr⟩⟩

omit [DecidableEq ι] in
/-- **Weighted BK** for strict path inequalities, under a product of atomless laws. -/
theorem measure_disjEv_le (hF : ∀ x, F {x} = 0) {q : ℕ} (Wt : Fin q → Finset (Finset ι × ℝ)) :
    Measure.pi (fun _ : ι => F) (disjEv Wt) ≤
      ∏ k, Measure.pi (fun _ : ι => F) (pathEv (Wt k)) := by
  set Q := Measure.pi (fun _ : ι => F) with hQ
  have hnull : Q {ω : ι → ℝ≥0 | ∀ e, ω e ∈ goodSet F}ᶜ = 0 := by
    have : {ω : ι → ℝ≥0 | ∀ e, ω e ∈ goodSet F}ᶜ =
        ⋃ e, (fun ω : ι → ℝ≥0 => ω e) ⁻¹' (goodSet F)ᶜ := by
      ext ω; simp
    rw [this]
    exact measure_iUnion_null fun e => Measure.pi_eval_preimage_null _ (measure_compl_goodSet hF)
  have hmono : Monotone fun R : ℕ => ⋂ r ≥ R, roundEv F r Wt := by
    intro R R' hRR'
    exact biInter_mono (s := Set.Ici R') (s' := Set.Ici R)
      (fun r hr => le_trans hRR' (show R' ≤ r from hr)) (fun _ _ => le_rfl)
  calc Q (disjEv Wt) ≤ Q (disjEv Wt ∩ {ω | ∀ e, ω e ∈ goodSet F}) +
        Q {ω : ι → ℝ≥0 | ∀ e, ω e ∈ goodSet F}ᶜ := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases h : ω ∈ {ω : ι → ℝ≥0 | ∀ e, ω e ∈ goodSet F}
        · exact Or.inl ⟨hω, h⟩
        · exact Or.inr h
    _ = Q (disjEv Wt ∩ {ω | ∀ e, ω e ∈ goodSet F}) := by rw [hnull, add_zero]
    _ ≤ Q (⋃ R : ℕ, ⋂ r ≥ R, roundEv F r Wt) := measure_mono (disjEv_inter_subset hF Wt)
    _ = ⨆ R : ℕ, Q (⋂ r ≥ R, roundEv F r Wt) := hmono.measure_iUnion
    _ ≤ ∏ k, Q (pathEv (Wt k)) := iSup_le fun R =>
        (measure_mono (biInter_subset_of_mem (s := Set.Ici R) (le_refl R))).trans
          (measure_roundEv_le hF R Wt)

end AhlbergHoffman.R413.WeightedBK
