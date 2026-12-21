/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Model
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Burke aux -/

@[expose] public section

/-!
# Domain estimates for the stationary O'Connell–Yor model

R: `B_poly`, `D_grow`, `int_uc`; Z: `eq:shifted-reference`, `eq:BLPP-value`.
The estimates use the common polynomial envelope, without independence.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- The terminal Hamiltonian has no jump terms; Z, `eq:top`. -/
theorem H_terminal {n : ℕ} (B : Environment n) (x : ℝ)
    (γ : JumpTimes (n - (Fin.last n).val)) :
    H B x (Fin.last n) γ = B (Fin.last n) x := by
  have hempty (j : Fin (n - (Fin.last n).val)) : False := by
    have hj := j.isLt
    simp only [Fin.val_last, Nat.sub_self, Nat.not_lt_zero] at hj
  unfold H
  rw [Finset.sum_eq_zero (fun j _ => (hempty j).elim)]
  simp only [jump, Fin.val_last, Nat.sub_self, ↓reduceDIte, add_zero]

/-- The inserted initial jump is zero; Z, `eq:H`. -/
theorem jump_zero {m : ℕ} (γ : JumpTimes m) : jump γ 0 = 0 := by
  simp only [jump, Fin.val_zero, ↓reduceDIte]

/-- Each tail coordinate is the following jump; Z, `eq:H`. -/
theorem jump_succ {m : ℕ} (γ : JumpTimes m) (j : Fin m) : jump γ j.succ = γ j := by
  simp only [jump, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte, Nat.add_sub_cancel]

/-- In one dimension the ordered simplex is the positive half-line;
Z, `eq:shifted-reference`. -/
theorem simplex_one : simplex 1 = {γ : JumpTimes 1 | 0 < γ 0} := by
  ext γ
  simp only [simplex, mem_ofPred_eq, Fin.strictMono_iff_lt_succ, Fin.forall_fin_one,
    Fin.castSucc_zero, jump_zero, jump_succ]

/-- The reference has the printed ordered-simplex density for every positive
number of jumps, including the imported one-jump law; Z, `eq:shifted-reference`. -/
theorem reference_density_provider (β : PositiveReal) (m : ℕ) (hm : 0 < m) :
    reference β m = (volume.restrict (simplex m)).withDensity
      (fun γ => ENNReal.ofReal (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m)))) := by
  by_cases h1 : m = 1
  · subst m
    -- Transport the scalar one-jump density by the one-coordinate equivalence.
    let e : ℝ ≃ᵐ JumpTimes 1 := (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm
    have he : (fun t : ℝ => fun _ : Fin 1 => t) = e := rfl
    have hv : (volume : Measure ℝ).map e = volume :=
      ((volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm e.symm).map_eq
    have hs : e ⁻¹' simplex 1 = Ioi 0 := by
      ext t
      rw [simplex_one]
      rfl
    have hr : ((volume : Measure ℝ).restrict (Ioi 0)).map e = volume.restrict (simplex 1) := by
      rw [← hs, ← e.restrict_map, hv]
    simp only [reference, one_ne_zero, ↓reduceIte, StationaryOneLevel.reference,
      he]
    rw [PathLaws.map_withDensity_equiv _ e _ (by fun_prop), hr]
    congr 1
    funext γ
    simp only [pow_one, show (Fin.last 1) = (0 : Fin 1).succ from rfl,
      jump_succ]
    rfl
  · simp only [reference, (Nat.ne_of_gt hm), h1, ↓reduceIte]

/-- The ordered simplex is open; Z, `eq:shifted-reference`. -/
theorem isOpen_simplex (m : ℕ) : IsOpen (simplex m) := by
  have hc (j : Fin (m + 1)) : Continuous (fun γ : JumpTimes m => jump γ j) := by
    unfold jump
    split
    · exact continuous_const
    · exact continuous_apply _
  have he : simplex m = ⋂ j : Fin m, {γ | jump γ j.castSucc < jump γ j.succ} := by
    ext γ
    simp only [simplex, mem_ofPred_eq, Fin.strictMono_iff_lt_succ, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (hc _) (hc _)

/-- The ordered simplex has positive volume, also for the empty tail;
Z, `eq:shifted-reference`. -/
theorem volume_simplex_pos (m : ℕ) : 0 < volume (simplex m) := by
  apply (isOpen_simplex m).measure_pos volume
  refine ⟨fun j => (j.val : ℝ) + 1, ?_⟩
  have he (j : Fin (m + 1)) : jump (fun j : Fin m => (j.val : ℝ) + 1) j = j.val := by
    unfold jump
    split
    · next h => simp only [h, Nat.cast_zero]
    · next h => push_cast [Nat.cast_sub (show 1 ≤ j.val by omega)]; ring
  intro i j hij
  rw [he, he]
  exact Nat.cast_lt.mpr hij

/-- A jump in the closed simplex lies between zero and the terminal jump;
Z, `eq:BLPP-value`. -/
theorem jump_bounds {m : ℕ} {γ : JumpTimes m} (hγ : γ ∈ closedSimplex m)
    (j : Fin (m + 1)) : 0 ≤ jump γ j ∧ jump γ j ≤ jump γ (Fin.last m) := by
  exact ⟨by simpa only [jump_zero] using hγ (Fin.zero_le j), hγ (Fin.le_last j)⟩

/-- The common polynomial bound implies an arbitrarily small linear bound;
R, `B_poly`, the absorption used in `int_uc`. -/
theorem linear_bound_of_polynomial {n : ℕ} (B : Environment n)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, |B i t| ≤ C + ε * |t| := by
  refine ⟨M + M ^ 4 / ε ^ 3, by positivity, fun i t => ?_⟩
  have hy := PathLaws.mul_rpow_three_quarters_le M ε |t| hM hε (abs_nonneg t)
  have hh := hb i t
  linarith only [hy, hh]

/-- The Hamiltonian absorption is uniform over bounded starts and every
environment with the same polynomial bound; R, `H_grow`, `D_grow`, `int_uc`. -/
theorem uniform_H_linear_bound {n : ℕ} (k : Fin (n + 1))
    (M K ε : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Environment n,
      (∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x : ℝ, |x| ≤ K → ∀ γ : JumpTimes (n - k.val),
        γ ∈ closedSimplex (n - k.val) →
          H B x k γ ≤ C + ε * jump γ (Fin.last (n - k.val)) := by
  -- Absorb polynomial growth with a tolerance shared by all path evaluations.
  let d : ℝ := 2 * (n - k.val : ℕ) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  let a := ε / d
  have ha : 0 < a := div_pos hε hd
  let A := M + M ^ 4 / a ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨d * (A + a * K), by positivity, fun B hb x hx γ hγ => ?_⟩
  have hb' (i : Fin (n + 1)) (t : ℝ) : |B i t| ≤ A + a * |t| := by
    have hy := PathLaws.mul_rpow_three_quarters_le M a |t| hM ha (abs_nonneg t)
    have hh := hb i t
    dsimp only [A]
    linarith only [hy, hh]
  -- Every jump lies between zero and the terminal jump, uniformly in the start.
  let T := jump γ (Fin.last (n - k.val))
  let D := A + a * K + a * T
  have he (i : Fin (n + 1)) (j : Fin (n - k.val + 1)) : |B i (x + jump γ j)| ≤ D := by
    have hj := jump_bounds hγ j
    calc
      _ ≤ A + a * |x + jump γ j| := hb' i _
      _ ≤ A + a * (K + T) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hj.1]; exact add_le_add hx hj.2)
      _ = D := by ring
  -- Sum the increments and the terminal evaluation; the empty sum is included.
  have hs : (∑ j : Fin (n - k.val),
      (B ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) -
        B ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc))) ≤
      (n - k.val : ℕ) * (2 * D) := by
    calc
      _ ≤ ∑ _j : Fin (n - k.val), 2 * D := Finset.sum_le_sum fun j _ =>
        (sub_le_sub (le_abs_self _ |>.trans (he _ _))
          (neg_le_of_abs_le (he _ _))).trans_eq (by ring)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht := (le_abs_self _).trans (he (Fin.last n) (Fin.last (n - k.val)))
  have heq : D + (n - k.val : ℕ) * (2 * D) = d * (A + a * K) + ε * T := by
    dsimp only [D, a, d]
    field_simp
    ring
  exact (add_le_add ht hs).trans_eq heq

/-- The all-level Hamiltonian is sublinear in its terminal jump;
R, `D_grow`, after summing the finitely many path evaluations. -/
theorem H_linear_bound {n : ℕ} (B : Environment n) (x : ℝ)
    (k : Fin (n + 1)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : JumpTimes (n - k.val), γ ∈ closedSimplex (n - k.val) →
      H B x k γ ≤ C + ε * jump γ (Fin.last (n - k.val)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_H_linear_bound k M |x| ε hM (abs_nonneg x) hε
  exact ⟨C, hC, fun γ hγ => hbound B hb x le_rfl γ hγ⟩

/-- Exponential terminal decay is integrable on each ordered simplex;
R, the integrable majorant in `int_uc`. -/
theorem integrableOn_simplex_exp (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun γ : JumpTimes m => Real.exp (-c * jump γ (Fin.last m))) (simplex m) := by
  let a : ℝ := c / m
  have ha : 0 < a := div_pos hc (Nat.cast_pos.mpr hm)
  have hi : Integrable (fun γ : JumpTimes m => ∏ i, Real.exp (-a * γ i))
      (Measure.pi (fun _ : Fin m => volume.restrict (Ioi (0 : ℝ)))) :=
    Integrable.fintype_prod fun _ => integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  rw [← Measure.restrict_pi_pi] at hi
  have hs : simplex m ⊆ Set.univ.pi (fun _ : Fin m => Ioi (0 : ℝ)) := by
    intro γ hγ i _
    have hh := hγ (Fin.succ_pos i)
    simpa only [jump_zero, jump_succ, mem_Ioi] using hh
  apply (IntegrableOn.mono_set hi hs).mono' (by
    apply Continuous.aestronglyMeasurable
    unfold jump
    split <;> fun_prop)
  filter_upwards [ae_restrict_mem (isOpen_simplex m).measurableSet] with γ hγ
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ i : Fin m, γ i) ≤ (m : ℝ) * jump γ (Fin.last m) := by
    calc
      _ ≤ ∑ _i : Fin m, jump γ (Fin.last m) :=
        Finset.sum_le_sum fun i _ => by simpa only [jump_succ] using (jump_bounds hγ.monotone
          i.succ).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hsum ha.le
  have he : a * ((m : ℝ) * jump γ (Fin.last m)) = c * jump γ (Fin.last m) := by
    dsimp only [a]
    field_simp
  rw [he] at hmul
  linarith only [hmul]

/-- The Hamiltonian is continuous in its finitely many jump coordinates;
Z, `eq:H`. -/
theorem continuous_H {n : ℕ} (B : Environment n) (x : ℝ) (k : Fin (n + 1)) :
    Continuous (H B x k) := by
  have hj (j : Fin (n - k.val + 1)) : Continuous (fun γ : JumpTimes (n - k.val) => jump γ j) := by
    unfold jump
    split
    · exact continuous_const
    · exact continuous_apply _
  unfold H
  exact ((B _).continuous.comp (continuous_const.add (hj _))).add
    (continuous_finsetSum _ fun j _ =>
      ((B _).continuous.comp (continuous_const.add (hj _))).sub
        ((B _).continuous.comp (continuous_const.add (hj _))))

/-- Polynomially bounded continuous environments have all finite positive
partition integrals; R, `B_poly`, `D_grow`, `int_uc`, specialized to Z `eq:Z`. -/
theorem integral_domain_of_polynomial (β : PositiveReal) {n : ℕ} (B : Environment n)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ))) :
    integral_domain β B := by
  intro x k
  have hβ : 0 < β.val := β.property
  by_cases h0 : n - k.val = 0
  · have hk : k = Fin.last n := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    subst k
    simp only [Fin.val_last, Nat.sub_self, reference, ↓reduceIte]
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp only [integral_dirac, weight, H_terminal, normalization,
      pow_zero, inv_one, one_mul, Real.exp_pos]
  · have hm : 0 < n - k.val := Nat.pos_of_ne_zero h0
    rw [reference_density_provider β _ hm]
    let q := fun γ => β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val))) *
      weight β B x k γ
    have hd : Measurable (fun γ : JumpTimes (n - k.val) =>
        ENNReal.ofReal (β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val)))))
          := by
      unfold jump
      split <;> fun_prop
    have hdn (γ : JumpTimes (n - k.val)) :
        0 ≤ β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val))) := by positivity
    have hqc : Continuous q := by
      have hc := continuous_H B x k
      dsimp only [q, weight]
      unfold jump
      split <;> fun_prop
    obtain ⟨C, _, hH⟩ := H_linear_bound B x k M hM hb (1 / 2) (by norm_num)
    -- Absorb half the linear reference decay and integrate the remaining tail.
    have hqi : IntegrableOn q (simplex (n - k.val)) := by
      apply ((integrableOn_simplex_exp _ hm (β.val / 2) (half_pos β.property)).const_mul
        (β.val ^ (n - k.val) * Real.exp (β.val * C))).mono' hqc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (isOpen_simplex _).measurableSet] with γ hγ
      rw [Real.norm_eq_abs, abs_of_pos (by dsimp only [q, weight]; positivity)]
      dsimp only [q, weight]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg β.property.le _)
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (hH γ hγ.monotone) β.property.le
      linarith only [hh]
    have hwi : Integrable (weight β B x k)
        ((volume.restrict (simplex (n - k.val))).withDensity
          (fun γ => ENNReal.ofReal (β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n -
            k.val)))))) := by
      rw [integrable_withDensity_iff_integrable_smul' hd (by simp)]
      simpa only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul, Pi.mul_apply, IntegrableOn,
        q] using hqi
    refine ⟨hwi, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul hd (by simp)]
    simp only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul]
    apply mul_pos (inv_pos.mpr (pow_pos β.property _))
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun γ => by dsimp only [q, weight]; positivity) hqi).2
    have he : Function.support q = univ := by
      ext γ
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (show 0 < q γ by dsimp only [q, weight]; positivity).ne'
    rw [he, univ_inter]
    exact volume_simplex_pos _

/-- The same polynomial envelope bounds the zero-temperature variational
energy; R, `D_grow`, and Z, `eq:BLPP-value`. -/
theorem last_passage_domain_of_polynomial {n : ℕ} (B : Environment n)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ))) :
    last_passage_domain B := by
  intro x k
  obtain ⟨C, _, hC⟩ := H_linear_bound B x k M hM hb 1 zero_lt_one
  refine ⟨C, ?_⟩
  rintro _ ⟨γ, rfl⟩
  have hh := hC γ.val γ.property
  change H B x k γ.val - jump γ.val (Fin.last (n - k.val)) ≤ C
  linarith only [hh]

/-- The Brownian polynomial envelope bounds all levels and all starts on one
event; R, `B_poly`. -/
theorem ae_polynomial_bound (n : ℕ) (P : Measure (Environment n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun B => B i) P) :
    ∀ᵐ B ∂P, ∃ M : ℝ, 0 ≤ M ∧ ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ)) := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  have hf := (polynomial_brownian_envelope_moments_provider θ P (fun i B => B i) hB).1
  filter_upwards [hf] with B hfin
  obtain ⟨hM, hb⟩ := polynomialBrownianEnvelope_bound_provider θ B hfin
  exact ⟨_, zero_le_one.trans hM, hb⟩

/-- A full-measure formula domain has a unique probability law on its subtype;
the restriction step used in Z `eq:Z` and R `not_zero`. -/
theorem existsUnique_subtype_law {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (s : Set E) (hs : ∀ᵐ x ∂P, x ∈ s) :
    ∃! ν : Measure s, IsProbabilityMeasure ν ∧ ν.map Subtype.val = P := by
  have hsn : NullMeasurableSet s P := nullMeasurableSet_univ.congr
    (by filter_upwards [hs] with x hx; exact propext (iff_of_true trivial hx))
  let ν : Measure s := P.comap Subtype.val
  have hm : ν.map Subtype.val = P := by
    ext t ht
    rw [Measure.map_apply measurable_subtype_coe ht,
      Measure.comap_preimage _ _ Subtype.coe_injective measurable_subtype_coe
        (fun _ => Measure.MeasurableSet.nullMeasurableSet_subtype_coe hsn) ht,
      Subtype.range_coe]
    exact measure_congr (by filter_upwards [hs] with x hx; simp only [mem_inter_iff, hx, and_true])
  have hn : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    measurable_subtype_coe.aemeasurable).mp (hm.symm ▸ inferInstance)
  refine ⟨ν, ⟨hn, hm⟩, fun ν' hν' => ?_⟩
  -- The subtype sigma-field is induced by the inclusion, so its pushforward determines it.
  ext t ht
  obtain ⟨u, hu, rfl⟩ := ht
  rw [← Measure.map_apply measurable_subtype_coe hu,
    ← Measure.map_apply measurable_subtype_coe hu, hν'.2, hm]

/-- Inserting a deterministic coordinate preserves mutual independence;
the zero increments in Z `cor:Burke`'s Brownian characterization. -/
theorem iIndepFun_of_constant_coordinate {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ι → Ω → ℝ) (p : ι) (c : ℝ)
    (hp : f p = fun _ => c)
    (hind : iIndepFun (fun i : {i : ι // i ≠ p} => f i.val) P) :
    iIndepFun f P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hsets
  have hr (r : Finset ι) (hpr : p ∉ r) (hrs : r ⊆ S) :
      P (⋂ i ∈ r, f i ⁻¹' sets i) = ∏ i ∈ r, P (f i ⁻¹' sets i) := by
    let g : ↥r → {i : ι // i ≠ p} := fun i =>
      ⟨i.val, fun h => hpr (h ▸ i.property)⟩
    have hg : Function.Injective g := fun i j h =>
      Subtype.ext (congrArg (fun z : {i : ι // i ≠ p} => z.val) h)
    have hi := (hind.precomp hg).measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => sets i.val) (fun i _ => hsets _ (hrs i.property))
    simp only [Finset.mem_univ, iInter_true] at hi
    have he : (⋂ i : ↥r, f i.val ⁻¹' sets i.val) = ⋂ i ∈ r, f i ⁻¹' sets i := by
      ext ω
      simp only [mem_iInter]
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
    rw [← he, ← Finset.prod_coe_sort r]
    exact hi
  by_cases hps : p ∈ S
  · rw [← Finset.insert_erase hps, Finset.prod_insert (Finset.notMem_erase p S)]
    have heS : (⋂ i ∈ insert p (S.erase p), f i ⁻¹' sets i) =
        (f p ⁻¹' sets p) ∩ (⋂ i ∈ S.erase p, f i ⁻¹' sets i) := by
      ext ω
      simp only [mem_iInter, Finset.mem_insert, forall_eq_or_imp, mem_inter_iff]
    rw [heS]
    by_cases hc : c ∈ sets p
    · have he : f p ⁻¹' sets p = univ := by
        rw [hp]
        ext ω
        exact iff_of_true hc trivial
      rw [he, univ_inter, measure_univ, one_mul]
      exact hr _ (Finset.notMem_erase p S) (Finset.erase_subset p S)
    · have he : f p ⁻¹' sets p = ∅ := by
        rw [hp]
        ext ω
        exact iff_of_false hc (notMem_empty ω)
      rw [he, empty_inter, measure_empty, zero_mul]
  · exact hr S hps (Finset.Subset.refl S)

/-- Strictly ordered meshes suffice for independent increments: repeated
mesh points add only zero increments; Z, `cor:Burke`. -/
theorem hasIndepIncrements_of_strict_mesh {Ω T : Type*} [MeasurableSpace Ω] [LinearOrder T]
    (X : T → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ (m : ℕ) (t : Fin (m + 1) → T), StrictMono t →
      iIndepFun (fun j : Fin m => fun ω => X (t j.succ) ω - X (t j.castSucc) ω) P) :
    HasIndepIncrements X P := by
  intro m
  induction m with
  | zero => intro t ht; exact iIndepFun.of_subsingleton
  | succ m ih =>
    intro t ht
    by_cases hstrict : StrictMono t
    · exact h _ t hstrict
    · have hbad : ∃ p : Fin (m + 1), t p.succ = t p.castSucc := by
        have hn : ¬ ∀ p : Fin (m + 1), t p.castSucc < t p.succ := by
          rwa [← Fin.strictMono_iff_lt_succ]
        push Not at hn
        obtain ⟨p, hp⟩ := hn
        exact ⟨p, le_antisymm hp (ht p.castSucc_le_succ)⟩
      obtain ⟨p, hp⟩ := hbad
      let s : Fin (m + 1) → T := fun j => t (p.succ.succAbove j)
      have hs : Monotone s := ht.comp (Fin.strictMono_succAbove p.succ).monotone
      have hind := ih s hs
      let f : Fin (m + 1) → Ω → ℝ := fun j ω => X (t j.succ) ω - X (t j.castSucc) ω
      have hf (j : Fin m) : f (p.succAbove j) =
          (fun ω => X (s j.succ) ω - X (s j.castSucc) ω) := by
        dsimp only [f, s]
        by_cases hlt : j.val < p.val
        · have h1 : j.castSucc < p := hlt
          have h2 : j.succ.castSucc < p.succ := by change j.val + 1 < p.val + 1; omega
          have h3 : j.castSucc.castSucc < p.succ := by change j.val < p.val + 1; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ h1,
            Fin.succAbove_of_castSucc_lt _ _ h2, Fin.succAbove_of_castSucc_lt _ _ h3,
            Fin.succ_castSucc]
        · have h1 : p ≤ j.castSucc := by change p.val ≤ j.val; omega
          have h2 : p.succ ≤ j.succ.castSucc := by change p.val + 1 ≤ j.val + 1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ h1,
            Fin.succAbove_of_le_castSucc _ _ h2]
          by_cases heq : j.val = p.val
          · have h3 : j.castSucc.castSucc < p.succ := by change j.val < p.val + 1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ h3]
            have hj : j.castSucc = p := Fin.ext heq
            rw [← Fin.succ_castSucc, hj, hp]
          · have h3 : p.succ ≤ j.castSucc.castSucc := by change p.val + 1 ≤ j.val; omega
            rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succ_castSucc]
      have hpre : iIndepFun (fun j : Fin m => f (p.succAbove j)) P := by
        simpa only [hf] using hind
      have hsurj : Function.Surjective
          (fun j : Fin m => (⟨p.succAbove j, Fin.succAbove_ne _ _⟩ : {j : Fin (m + 1) // j ≠ p}))
            := by
        rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
        exact ⟨i, Subtype.ext hi⟩
      exact iIndepFun_of_constant_coordinate P f p 0 (by funext ω; simp only [f, hp, sub_self])
        (iIndepFun.of_precomp hsurj hpre)

end PathLaws.StationaryOCY
