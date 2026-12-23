/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Step1
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Measure.Real

/-! # Separation: Step2 -/

public section

open MeasureTheory Set

namespace PLaplace.Paper.lem_separation

/-- `lem:separation#step2`: the two Neumann balancing factors.
The same rule applies to the limiting masses and to the masses at each index. -/
@[expose] noncomputable def balanceFactors (mPos mNeg : ℝ) : ℝ × ℝ :=
  if mNeg ≤ mPos ∧ 0 < mNeg then (mNeg / mPos, 1)
  else if mPos < mNeg ∧ 0 < mPos then (1, mPos / mNeg)
  else (0, 0)

open Classical in
/-- The factor on piece `i` in the given problem. -/
@[expose] noncomputable def pieceFactor (P : Problem) (mPos mNeg : ℝ) (i : Fin 4) : ℝ :=
  if P = .neumann then
    if i = 0 ∨ i = 2 then (balanceFactors mPos mNeg).1 else (balanceFactors mPos mNeg).2
  else 1

private theorem balance_spec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (balanceFactors a b).1 ∈ Icc (0 : ℝ) 1 ∧ (balanceFactors a b).2 ∈ Icc (0 : ℝ) 1 ∧
      (balanceFactors a b).1 * a = min a b ∧ (balanceFactors a b).2 * b = min a b := by
  by_cases hab : b ≤ a
  · rcases hb.eq_or_lt with rfl | hb
    · simp [balanceFactors, ha, not_lt.mpr ha]
    · have ha' := hb.trans_le hab
      have hh : b ≤ a ∧ 0 < b := ⟨hab, hb⟩
      rw [balanceFactors, ite_eq_left hh, min_eq_right hab]
      exact ⟨⟨div_nonneg hb.le ha'.le, (div_le_one ha').mpr hab⟩, ⟨zero_le_one, le_rfl⟩,
        div_mul_cancel₀ _ ha'.ne', one_mul _⟩
  · have hab' := lt_of_not_ge hab
    rcases ha.eq_or_lt with rfl | ha
    · simp [balanceFactors, hab, hb]
    · have hb' := ha.trans hab'
      have hn : ¬ (b ≤ a ∧ 0 < b) := fun h => hab h.1
      have hp : a < b ∧ 0 < a := ⟨hab', ha⟩
      rw [balanceFactors, ite_eq_right hn, ite_eq_left hp, min_eq_left hab'.le]
      exact ⟨⟨zero_le_one, le_rfl⟩, ⟨div_nonneg ha.le hb'.le, (div_le_one hb').mpr hab'.le⟩,
        one_mul _, div_mul_cancel₀ _ hb'.ne'⟩

private theorem withDensity_signed_of_unitInterval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {d : X → ℝ} (hdm : Measurable d)
    (hd : ∀ x, d x ∈ Icc (0 : ℝ) 1) :
    let D : X → Icc (0 : ℝ) 1 := fun x => ⟨d x, hd x⟩
    μ.withDensityᵥ d =
      (cap_dec.weightMeasure D (⟨μ, inferInstance⟩ : FiniteMeasure X) : Measure
          X).toSignedMeasure := by
  dsimp only
  have hh : (∫⁻ x, ENNReal.ofReal (d x) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ univ) ?_
    simpa using (lintegral_mono (μ := μ) (g := fun _ => 1)
      (fun x => ENNReal.ofReal_le_one.mpr (hd x).2))
  have hs := withDensityᵥ_toReal (ENNReal.continuous_ofReal.measurable.comp hdm).aemeasurable hh
  have heq : (fun x => (ENNReal.ofReal (d x)).toReal) = d :=
    funext fun x => ENNReal.toReal_ofReal (hd x).1
  exact (congrArg (fun f => μ.withDensityᵥ f) heq).symm.trans hs

private theorem weightMeasure_eq_smul_restrict {X : Type*} [MeasurableSpace X]
    (μ : FiniteMeasure X) {C K : Set X} (hC : (μ : Measure X) Cᶜ = 0)
    (hK : MeasurableSet K) {d : X → Icc (0 : ℝ) 1} {a : ℝ}
    (hd : ∀ x ∈ C, (d x : ℝ) = K.indicator (fun _ => a) x) :
    (cap_dec.weightMeasure d μ : Measure X) = ENNReal.ofReal a • (μ : Measure X).restrict K := by
  change (μ : Measure X).withDensity _ = _
  have h : (fun x => ENNReal.ofReal (d x : ℝ)) =ᵐ[(μ : Measure X)]
      K.indicator (fun _ => ENNReal.ofReal a) := by
    filter_upwards [ae_iff.mpr hC] with x hx
    rw [hd x hx]
    by_cases h : x ∈ K <;> simp [h]
  rw [withDensity_congr_ae h, withDensity_indicator hK, withDensity_const]

private theorem weighted_variation_add {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) {d : X → ℝ} (hdm : Measurable d) (hd : ∀ x, d x ∈ Icc (0 : ℝ) 1) :
    let D : X → Icc (0 : ℝ) 1 := fun x => ⟨d x, hd x⟩
    s.totalVariation = (cap_dec.weightSigned D s).totalVariation +
      (s - cap_dec.weightSigned D s).totalVariation := by
  dsimp only
  let D : X → Icc (0 : ℝ) 1 := fun x => ⟨d x, hd x⟩
  let E : X → Icc (0 : ℝ) 1 := fun x => ⟨1 - d x, sub_nonneg.mpr (hd x).2,
    sub_le_self _ (hd x).1⟩
  let j := s.toJordanDecomposition
  let w (a : X → Icc (0 : ℝ) 1) (μ : Measure X) := μ.withDensity (fun x => ENNReal.ofReal (a x : ℝ))
  have add_weights (μ : Measure X) : w D μ + w E μ = μ := by
    change μ.withDensity (fun x => ENNReal.ofReal (d x)) +
      μ.withDensity (fun x => ENNReal.ofReal (1 - d x)) = μ
    have hm : Measurable (fun x => ENNReal.ofReal (d x)) :=
      ENNReal.continuous_ofReal.measurable.comp hdm
    rw [← withDensity_add_left hm]
    have heq : (fun x => ENNReal.ofReal (d x) + ENNReal.ofReal (1 - d x)) = fun _ => 1 := by
      funext x
      rw [← ENNReal.ofReal_add (hd x).1 (sub_nonneg.mpr (hd x).2), add_sub_cancel,
          ENNReal.ofReal_one]
    exact (congrArg (Measure.withDensity μ) heq).trans withDensity_one
  let J (a : X → Icc (0 : ℝ) 1) : JordanDecomposition X :=
    ⟨cap_dec.weightMeasure a ⟨j.posPart, inferInstance⟩,
      cap_dec.weightMeasure a ⟨j.negPart, inferInstance⟩,
      j.mutuallySingular.mono (cap_dec.withDensity_unitInterval_le _ _)
        (cap_dec.withDensity_unitInterval_le _ _)⟩
  have : IsFiniteMeasure (w D j.posPart) :=
    isFiniteMeasure_of_le j.posPart (cap_dec.withDensity_unitInterval_le _ _)
  have : IsFiniteMeasure (w E j.posPart) :=
    isFiniteMeasure_of_le j.posPart (cap_dec.withDensity_unitInterval_le _ _)
  have : IsFiniteMeasure (w D j.negPart) :=
    isFiniteMeasure_of_le j.negPart (cap_dec.withDensity_unitInterval_le _ _)
  have : IsFiniteMeasure (w E j.negPart) :=
    isFiniteMeasure_of_le j.negPart (cap_dec.withDensity_unitInterval_le _ _)
  have hres : s - (J D).toSignedMeasure = (J E).toSignedMeasure := by
    apply sub_eq_iff_eq_add.mpr
    change s = ((w E j.posPart).toSignedMeasure - (w E j.negPart).toSignedMeasure) +
      ((w D j.posPart).toSignedMeasure - (w D j.negPart).toSignedMeasure)
    have hpos : j.posPart.toSignedMeasure =
        (w E j.posPart).toSignedMeasure + (w D j.posPart).toSignedMeasure := by
      refine (Measure.toSignedMeasure_congr ?_).trans (Measure.toSignedMeasure_add _ _)
      exact ((add_comm _ _).trans (add_weights j.posPart)).symm
    have hneg : j.negPart.toSignedMeasure =
        (w E j.negPart).toSignedMeasure + (w D j.negPart).toSignedMeasure := by
      refine (Measure.toSignedMeasure_congr ?_).trans (Measure.toSignedMeasure_add _ _)
      exact ((add_comm _ _).trans (add_weights j.negPart)).symm
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    change j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = _
    rw [hpos, hneg]
    abel
  change s.totalVariation = (J D).toSignedMeasure.totalVariation +
    (s - (J D).toSignedMeasure).totalVariation
  rw [hres]
  simp only [SignedMeasure.totalVariation,
      JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change j.posPart + j.negPart =
    (w D j.posPart + w D j.negPart) + (w E j.posPart + w E j.negPart)
  rw [add_add_add_comm, add_weights, add_weights]

private theorem real_mass_compl {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {C K : Set X} (_hC : MeasurableSet C)
    (hc : μ Cᶜ = 0) (hK : MeasurableSet K) (hKC : K ⊆ C) :
    μ.real univ - μ.real K = μ.real (C \ K) := by
  have hμ : μ.restrict C = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)
  have := congrArg (fun m : Measure X => m.real univ) hμ
  have hmass : μ.real C = μ.real univ := by
    simpa [measureReal_restrict_apply MeasurableSet.univ] using this
  rw [measureReal_sdiff hKC hK, hmass]

private theorem real_union_retained {X : Type*} [MeasurableSpace X]
    (μ α β : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A B : Set X} (hB : MeasurableSet B) (hAB : Disjoint A B)
    (ha : μ.restrict A = α.restrict A) (hb : μ.restrict B = β.restrict B) :
    μ.real (A ∪ B) = α.real A + β.real B := by
  have h₁ := congrArg (fun m : Measure X => m.real univ) ha
  have h₂ := congrArg (fun m : Measure X => m.real univ) hb
  rw [measureReal_union hAB hB]
  simp only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h₁ h₂
  rw [h₁, h₂]

open Classical in
private theorem separated_mass_loss {X : Type*} [MeasurableSpace X] {P : Problem}
    {lam lamD : SignedMeasure X} {jp jm jpD jmD : Measure X}
    [IsFiniteMeasure jp] [IsFiniteMeasure jm] [IsFiniteMeasure jpD] [IsFiniteMeasure jmD]
    {pieces : Fin 4 → FiniteMeasure X} {C K : Fin 4 → Set X} {mPos mNeg ε : ℝ}
    (hε : 0 < ε)
    (hTVreal : (SignedMeasure.totalVariation (lam - lamD)).real univ =
      jp.real univ + jm.real univ - (jpD.real univ + jmD.real univ))
    (hpos' : jp = (pieces 0 : Measure X) + (pieces 2 : Measure X))
    (hneg' : jm = (pieces 1 : Measure X) + (pieces 3 : Measure X))
    (hmPos : mPos = (pieces 0 : Measure X).real (K 0) + (pieces 2 : Measure X).real (K 2))
    (hmNeg : mNeg = (pieces 1 : Measure X).real (K 1) + (pieces 3 : Measure X).real (K 3))
    (hPieceLoss : ∀ i, (pieces i : Measure X).real univ - (pieces i : Measure X).real (K i) =
      (pieces i : Measure X).real (C i \ K i))
    (hpLoss : jp.real univ - mPos ≤ ε / 2) (hmLoss : jm.real univ - mNeg ≤ ε / 2)
    (hjEq : P = .neumann → jp.real univ = jm.real univ)
    (hJpos : jpD.real univ = pieceFactor P mPos mNeg 0 * mPos)
    (hJneg : jmD.real univ = pieceFactor P mPos mNeg 1 * mNeg)
    (hmass : P = .neumann → jpD.real univ = min mPos mNeg ∧ jmD.real univ = min mPos mNeg)
    (hjDp : lamD.toJordanDecomposition.posPart = jpD)
    (hjDn : lamD.toJordanDecomposition.negPart = jmD) :
    (SignedMeasure.totalVariation (lam - lamD)) univ ≤ ENNReal.ofReal ε ∧
    (P = .dirichlet → (SignedMeasure.totalVariation (lam - lamD)).real univ =
      ∑ i, (pieces i : Measure X).real (C i \ K i)) ∧
    (P = .neumann → lamD.toJordanDecomposition.posPart.real univ = min mPos mNeg ∧
      lamD.toJordanDecomposition.negPart.real univ = min mPos mNeg ∧
      (SignedMeasure.totalVariation (lam - lamD)).real univ =
        2 * (jp.real univ - min mPos mNeg)) := by
  classical
  have hbound : (SignedMeasure.totalVariation (lam - lamD)) univ ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_le_ofReal_iff hε.le]
    change (SignedMeasure.totalVariation (lam - lamD)).real univ ≤ ε
    rw [hTVreal]
    by_cases hP : P = .neumann
    · obtain ⟨hpmin, hmmin⟩ := hmass hP
      rw [hpmin, hmmin]
      rcases le_total mPos mNeg with h | h
      · rw [min_eq_left h]
        linarith only [hjEq hP, hpLoss]
      · rw [min_eq_right h]
        linarith only [hjEq hP, hmLoss]
    · rw [hJpos, hJneg]
      simp only [pieceFactor, hP, ite_false, one_mul]
      linarith only [hpLoss, hmLoss]
  have hDirLoss (hP : P = .dirichlet) :
      (SignedMeasure.totalVariation (lam - lamD)).real univ =
        ∑ i, (pieces i : Measure X).real (C i \ K i) := by
    have hn : P ≠ .neumann := hP.symm ▸ Problem.noConfusion
    rw [hTVreal, hJpos, hJneg]
    simp only [pieceFactor, ite_eq_right hn, one_mul]
    rw [Fin.sum_univ_four, ← hPieceLoss 0, ← hPieceLoss 1, ← hPieceLoss 2, ← hPieceLoss 3,
        hmPos, hmNeg,
      hpos', hneg', measureReal_add_apply, measureReal_add_apply]
    ring
  have hNeuLoss (hP : P = .neumann) :
      lamD.toJordanDecomposition.posPart.real univ = min mPos mNeg ∧
      lamD.toJordanDecomposition.negPart.real univ = min mPos mNeg ∧
      (SignedMeasure.totalVariation (lam - lamD)).real univ =
        2 * (jp.real univ - min mPos mNeg) := by
    obtain ⟨hpmin, hmmin⟩ := hmass hP
    rw [hjDp, hjDn]
    refine ⟨hpmin, hmmin, ?_⟩
    rw [hTVreal, hpmin, hmmin, ← hjEq hP]
    ring
  exact ⟨hbound, hDirLoss, hNeuLoss⟩

private theorem separated_density_formulas {X : Type*} {P : Problem} {K : Fin 4 → Set X}
    {d : X → ℝ} {mPos mNeg : ℝ}
    (hKd : Pairwise (Function.onFun Disjoint K))
    (hdK : ∀ (i : Fin 4) (x : X), x ∈ K i → d x = pieceFactor P mPos mNeg i)
    (hd0 : ∀ x, (∀ i, x ∉ K i) → d x = 0) :
    (P = .dirichlet → d = (⋃ i, K i).indicator (fun _ => 1)) ∧
    (P = .neumann → d = (K 0 ∪ K 2).indicator (fun _ => (balanceFactors mPos mNeg).1) +
      (K 1 ∪ K 3).indicator (fun _ => (balanceFactors mPos mNeg).2)) := by
  classical
  constructor
  · intro hP
    funext x
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h
      rw [hdK i x hi, indicator_of_mem (mem_iUnion.mpr ⟨i, hi⟩)]
      simp [pieceFactor, hP]
    · rw [hd0 x (not_exists.mp h), indicator_of_notMem (mt mem_iUnion.mp h)]
  · intro hP
    funext x
    change d x = ((K 0 ∪ K 2).indicator (fun _ => (balanceFactors mPos mNeg).1) +
      (K 1 ∪ K 3).indicator (fun _ => (balanceFactors mPos mNeg).2)) x
    rw [Pi.add_apply]
    have disj : Disjoint (K 0 ∪ K 2) (K 1 ∪ K 3) := by
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨hKd (by decide : (0 : Fin 4) ≠ 1), hKd (by decide : (0 : Fin 4) ≠ 3)⟩,
        ⟨hKd (by decide : (2 : Fin 4) ≠ 1), hKd (by decide : (2 : Fin 4) ≠ 3)⟩⟩
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h
      rw [hdK i x hi]
      fin_cases i
      · have hx : x ∈ K 0 ∪ K 2 := Or.inl hi
        rw [indicator_of_mem hx, indicator_of_notMem (disjoint_left.mp disj hx), add_zero]
        simp [pieceFactor, hP]
      · have hx : x ∈ K 1 ∪ K 3 := Or.inl hi
        rw [indicator_of_mem hx, indicator_of_notMem (disjoint_left.mp disj.symm hx), zero_add]
        simp [pieceFactor, hP]
      · have hx : x ∈ K 0 ∪ K 2 := Or.inr hi
        rw [indicator_of_mem hx, indicator_of_notMem (disjoint_left.mp disj hx), add_zero]
        simp [pieceFactor, hP]
      · have hx : x ∈ K 1 ∪ K 3 := Or.inr hi
        rw [indicator_of_mem hx, indicator_of_notMem (disjoint_left.mp disj.symm hx), zero_add]
        simp [pieceFactor, hP]
    · have hx := not_exists.mp h
      have hxp : x ∉ K 0 ∪ K 2 := not_or.mpr ⟨hx 0, hx 2⟩
      have hxn : x ∉ K 1 ∪ K 3 := not_or.mpr ⟨hx 1, hx 3⟩
      rw [hd0 x hx, indicator_of_notMem hxp, indicator_of_notMem hxn, add_zero]

/-- `lem:separation#step2`: weight the already selected compact pieces,
preserve their capacitary decomposition, and bound the variation removed by `ε`. -/
theorem step2 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (lam lamd : SignedMeasure ↥(P.carrier Ω)) (lamp lamm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb lam lamd lamp lamm)
    (hbal : P = .neumann → lam univ = 0) (ε : ℝ) (hε : 0 < ε)
    (C K : Fin 4 → Set ↥(P.carrier Ω))
    (hC : ∀ i, MeasurableSet (C i)) (hCd : Pairwise (Function.onFun Disjoint C))
    (hK : ∀ i, IsCompact (K i)) (hKd : Pairwise (Function.onFun Disjoint K))
    (hKC : ∀ i, K i ⊆ C i)
    (hC₂ : IsPolar p (Subtype.val '' C 2)) (hC₃ : IsPolar p (Subtype.val '' C 3)) :
    let pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω) :=
      ![⟨lamd.toJordanDecomposition.posPart, inferInstance⟩,
        ⟨lamd.toJordanDecomposition.negPart, inferInstance⟩, lamp, lamm]
    let jp := lam.toJordanDecomposition.posPart
    let jm := lam.toJordanDecomposition.negPart
    (∀ i, (pieces i : Measure _) (C i)ᶜ = 0) →
    (∀ i, (pieces i : Measure _) (C i \ K i) ≤ ENNReal.ofReal (ε / 4)) →
    (∀ i, (if i = 0 ∨ i = 2 then jp else jm).restrict (K i) =
      (pieces i : Measure _).restrict (K i)) →
    let mPos := jp.real (K 0 ∪ K 2)
    let mNeg := jm.real (K 1 ∪ K 3)
    let w := pieceFactor P mPos mNeg
    ∃ (d : ↥(P.carrier Ω) → ℝ) (lamHat : Fin 4 → FiniteMeasure ↥(P.carrier Ω)),
      (P = .dirichlet → d = (⋃ i, K i).indicator (fun _ => 1)) ∧
      (P = .neumann → d = (K 0 ∪ K 2).indicator (fun _ => (balanceFactors mPos mNeg).1) +
        (K 1 ∪ K 3).indicator (fun _ => (balanceFactors mPos mNeg).2)) ∧
      ∃ (hd : ∀ x, d x ∈ Icc (0 : ℝ) 1),
        let D : ↥(P.carrier Ω) → Icc (0 : ℝ) 1 := fun x => ⟨d x, hd x⟩
        let lamD : SignedMeasure ↥(P.carrier Ω) := jp.withDensityᵥ d - jm.withDensityᵥ d
        Measurable d ∧
        separatedCombination P Ω lamHat = lamD ∧
        (∀ i, (lamHat i : Measure _) = ((pieces i : Measure _).restrict (K i)).withDensity
          (fun x => ENNReal.ofReal (D x : ℝ))) ∧
        (∀ i, (lamHat i : Measure _) =
          ENNReal.ofReal (w i) • (pieces i : Measure _).restrict (K i)) ∧
        IsSeparatedMeasure p hp P Ω hΩb K lamHat ∧
        (lamHat 2 : Measure _) (C 2)ᶜ = 0 ∧ (lamHat 3 : Measure _) (C 3)ᶜ = 0 ∧
        IsCapacitaryDecomposition p P Ω hΩb lamD
          ((lamHat 0 : Measure _).toSignedMeasure - (lamHat 1 : Measure _).toSignedMeasure)
          (lamHat 2) (lamHat 3) ∧
        (SignedMeasure.totalVariation (lam - lamD)) univ ≤ ENNReal.ofReal ε ∧
        lam.totalVariation = lamD.totalVariation + SignedMeasure.totalVariation (lam - lamD) ∧
        (P = .dirichlet → (SignedMeasure.totalVariation (lam - lamD)).real univ =
          ∑ i, (pieces i : Measure _).real (C i \ K i)) ∧
        (P = .neumann →
          lamD.toJordanDecomposition.posPart.real univ = min mPos mNeg ∧
          lamD.toJordanDecomposition.negPart.real univ = min mPos mNeg ∧
          (SignedMeasure.totalVariation (lam - lamD)).real univ =
            2 * (jp.real univ - min mPos mNeg)) := by
  classical
  dsimp only
  intro hcar herr hrest
  let X := ↥(P.carrier Ω)
  let pieces : Fin 4 → FiniteMeasure X := ![⟨lamd.toJordanDecomposition.posPart, inferInstance⟩,
    ⟨lamd.toJordanDecomposition.negPart, inferInstance⟩, lamp, lamm]
  let jp := lam.toJordanDecomposition.posPart
  let jm := lam.toJordanDecomposition.negPart
  let mPos := jp.real (K 0 ∪ K 2)
  let mNeg := jm.real (K 1 ∪ K 3)
  let w := pieceFactor P mPos mNeg
  let d : X → ℝ := fun x => ∑ i, (K i).indicator (fun _ => w i) x
  have hKm (i : Fin 4) : MeasurableSet (K i) := (hK i).isClosed.measurableSet
  have hdK (i : Fin 4) (x : X) (hx : x ∈ K i) : d x = w i := by
    rw [show d x = ∑ j : Fin 4, (K j).indicator (fun _ => w j) x from rfl,
      Finset.sum_eq_single i]
    · exact indicator_of_mem hx _
    · intro j _ hji
      exact indicator_of_notMem (fun hj => disjoint_left.mp (hKd hji) hj hx) _
    · simp
  have hd0 (x : X) (hx : ∀ i, x ∉ K i) : d x = 0 := by
    simp [d, hx]
  have hw (i : Fin 4) : w i ∈ Icc (0 : ℝ) 1 := by
    have hb := balance_spec (a := mPos) (b := mNeg) measureReal_nonneg measureReal_nonneg
    unfold w pieceFactor
    split_ifs with hP hi
    · exact hb.1
    · exact hb.2.1
    · exact ⟨zero_le_one, le_rfl⟩
  have hd (x : X) : d x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := hx
      rw [hdK i x hi]
      exact hw i
    · rw [hd0 x (not_exists.mp hx)]
      exact ⟨le_rfl, zero_le_one⟩
  have hdm : Measurable d :=
    Finset.measurable_sum _ fun i _ => measurable_const.indicator (hKm i)
  let D : X → Icc (0 : ℝ) 1 := fun x => ⟨d x, hd x⟩
  let A (i : Fin 4) : FiniteMeasure X := cap_dec.weightMeasure D (pieces i)
  have hA (i : Fin 4) : (A i : Measure X) = ENNReal.ofReal (w i) •
      (pieces i : Measure X).restrict (K i) := by
    apply weightMeasure_eq_smul_restrict (pieces i) (hcar i) (hKm i)
    intro x hx
    by_cases hi : x ∈ K i
    · simpa only [D, indicator_of_mem hi] using hdK i x hi
    · rw [indicator_of_notMem hi]
      apply hd0 x
      intro j hj
      by_cases hji : j = i
      · exact hi (hji ▸ hj)
      · exact disjoint_left.mp (hCd hji) (hKC j hj) hx
  have hAw (i : Fin 4) :
      (A i : Measure X) = ((pieces i : Measure X).restrict (K i)).withDensity
        (fun x => ENNReal.ofReal (D x : ℝ)) := by
    rw [hA, ← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hKm i)] with x hx
    rw [show (D x : ℝ) = w i from hdK i x hx]
  obtain ⟨hpos, hneg, _, hweighted⟩ :=
    cap_dec.carriers P Ω hΩb hΩc hΩL p hp hpn lam lamd lamp lamm hdec
  have hpos' : jp = (pieces 0 : Measure X) + (pieces 2 : Measure X) := hpos
  have hneg' : jm = (pieces 1 : Measure X) + (pieces 3 : Measure X) := hneg
  let lamD : SignedMeasure ↥(P.carrier Ω) := jp.withDensityᵥ d - jm.withDensityᵥ d
  have hD : lamD = cap_dec.weightSigned D lam := by
    change jp.withDensityᵥ d - jm.withDensityᵥ d = _
    rw [withDensity_signed_of_unitInterval jp hdm hd, withDensity_signed_of_unitInterval jm hdm hd]
    rfl
  have hDec : IsCapacitaryDecomposition p P Ω hΩb lamD
      ((A 0 : Measure X).toSignedMeasure - (A 1 : Measure X).toSignedMeasure) (A 2) (A 3) := by
    rw [hD]
    refine (hweighted D (hdm.subtype_mk) _ _ _).mpr ⟨rfl, rfl, rfl⟩
  have hCom : separatedCombination P Ω A = lamD := by
    rw [separatedCombination, Fin.sum_univ_four]
    change (1 : ℝ) • (A 0 : Measure X).toSignedMeasure +
      (-1 : ℝ) • (A 1 : Measure X).toSignedMeasure +
      (1 : ℝ) • (A 2 : Measure X).toSignedMeasure +
      (-1 : ℝ) • (A 3 : Measure X).toSignedMeasure = lamD
    rw [hDec.1]
    apply VectorMeasure.ext fun E _ => ?_
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  let jpD := jp.withDensity (fun x => ENNReal.ofReal (d x))
  let jmD := jm.withDensity (fun x => ENNReal.ofReal (d x))
  let : IsFiniteMeasure jpD := isFiniteMeasure_of_le jp (cap_dec.withDensity_unitInterval_le jp D)
  let : IsFiniteMeasure jmD := isFiniteMeasure_of_le jm (cap_dec.withDensity_unitInterval_le jm D)
  have hjD : lamD.toJordanDecomposition =
      ⟨jpD, jmD, lam.toJordanDecomposition.mutuallySingular.mono
        (cap_dec.withDensity_unitInterval_le jp D) (cap_dec.withDensity_unitInterval_le jm D)⟩ :=
    SignedMeasure.toJordanDecomposition_eq hD
  have hposD : jpD = (A 0 : Measure X) + (A 2 : Measure X) := by
    change jp.withDensity _ = _
    rw [hpos', withDensity_add_measure]
    rfl
  have hnegD : jmD = (A 1 : Measure X) + (A 3 : Measure X) := by
    change jm.withDensity _ = _
    rw [hneg', withDensity_add_measure]
    rfl
  have hmPos : mPos = (pieces 0 : Measure X).real (K 0) + (pieces 2 : Measure X).real (K 2) :=
    real_union_retained jp _ _ (hKm 2) (hKd (by decide : (0 : Fin 4) ≠ 2)) (hrest 0) (hrest 2)
  have hmNeg : mNeg = (pieces 1 : Measure X).real (K 1) + (pieces 3 : Measure X).real (K 3) :=
    real_union_retained jm _ _ (hKm 3) (hKd (by decide : (1 : Fin 4) ≠ 3)) (hrest 1) (hrest 3)
  have ha (i : Fin 4) : (A i : Measure X).real univ = w i * (pieces i : Measure X).real (K i) := by
    rw [hA, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal
      (hw i).1, Measure.restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  have hJpos : jpD.real univ = w 0 * mPos := by
    rw [hposD, measureReal_add_apply, ha, ha, hmPos, mul_add]
    have hw02 : w 0 = w 2 := by simp [w, pieceFactor]
    rw [hw02]
  have hJneg : jmD.real univ = w 1 * mNeg := by
    rw [hnegD, measureReal_add_apply, ha, ha, hmNeg, mul_add]
    have hw13 : w 1 = w 3 := by simp [w, pieceFactor]
    rw [hw13]
  have hB := balance_spec (a := mPos) (b := mNeg) measureReal_nonneg measureReal_nonneg
  have hmass (hP : P = .neumann) : jpD.real univ = min mPos mNeg ∧ jmD.real univ = min mPos mNeg
      := by
    constructor
    · rw [hJpos]
      simpa [w, pieceFactor, hP] using hB.2.2.1
    · rw [hJneg]
      simpa [w, pieceFactor, hP] using hB.2.2.2
  have hzero (hP : P = .neumann) : lamD univ = 0 := by
    have hs : lamD = jpD.toSignedMeasure - jmD.toSignedMeasure := by
      rw [hD]
      rfl
    rw [hs, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, (hmass hP).1, (hmass hP).2,
          sub_self]
  have hAsupp (i : Fin 4) : (A i : Measure X) (K i)ᶜ = 0 := by
    rw [hA, smul_apply, Measure.restrict_apply (hKm i).compl, compl_inter_self,
      measure_empty, smul_zero]
  have hsep : IsSeparatedMeasure p hp P Ω hΩb K A := by
    refine ⟨hK, hKd, hAsupp, ?_, ?_, fun hP => by rw [hCom]; exact hzero hP⟩
    · intro i hi E hE hEpol
      have hh := hdec.2.1 E hE hEpol
      rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at hh
      have hle := cap_dec.withDensity_unitInterval_le (pieces i : Measure X) D
      apply hle.absolutelyContinuous
      rcases hi with rfl | rfl
      · exact hh.1
      · exact hh.2
    · intro i hi
      have hcompl := (cap_dec.withDensity_unitInterval_le (pieces i : Measure X)
          D).absolutelyContinuous
        (hcar i)
      rcases hi with rfl | rfl
      · exact ⟨C 2, hC 2, hC₂, hcompl⟩
      · exact ⟨C 3, hC 3, hC₃, hcompl⟩
  have hTV : lam.totalVariation = lamD.totalVariation + (SignedMeasure.totalVariation (lam -
      lamD)) := by
    rw [hD]
    exact weighted_variation_add lam hdm hd
  have hTVreal : (SignedMeasure.totalVariation (lam - lamD)).real univ =
      jp.real univ + jm.real univ - (jpD.real univ + jmD.real univ) := by
    have h := congrArg (fun m : Measure X => m.real univ) hTV
    have hs : lam.totalVariation.real univ = jp.real univ + jm.real univ := by
      exact measureReal_add_apply
    have ht : lamD.totalVariation.real univ = jpD.real univ + jmD.real univ := by
      rw [SignedMeasure.totalVariation, hjD, measureReal_add_apply]
    rw [measureReal_add_apply, hs, ht] at h
    linarith only [h]
  have hPieceLoss (i : Fin 4) : (pieces i : Measure X).real univ - (pieces i : Measure X).real
      (K i) =
      (pieces i : Measure X).real (C i \ K i) :=
    real_mass_compl _ (hC i) (hcar i) (hKm i) (hKC i)
  have hloss (i : Fin 4) : (pieces i : Measure X).real univ - (pieces i : Measure X).real (K i)
      ≤ ε / 4 := by
    rw [hPieceLoss, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (herr i)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hpLoss : jp.real univ - mPos ≤ ε / 2 := by
    rw [hpos', measureReal_add_apply, hmPos]
    linarith only [hloss 0, hloss 2]
  have hmLoss : jm.real univ - mNeg ≤ ε / 2 := by
    rw [hneg', measureReal_add_apply, hmNeg]
    linarith only [hloss 1, hloss 3]
  have hjEq (hP : P = .neumann) : jp.real univ = jm.real univ := by
    have h := hbal hP
    rw [← lam.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure,
      _root_.sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at h
    exact sub_eq_zero.mp h
  obtain ⟨hbound, hDirLoss, hNeuLoss⟩ := separated_mass_loss hε hTVreal hpos' hneg'
    hmPos hmNeg hPieceLoss hpLoss hmLoss hjEq hJpos hJneg hmass
    (congrArg JordanDecomposition.posPart hjD) (congrArg JordanDecomposition.negPart hjD)
  refine ⟨d, A, ?_, ?_, hd, hdm, hCom, hAw, hA, hsep, ?_, ?_, hDec, hbound, hTV,
    hDirLoss, hNeuLoss⟩
  · exact (separated_density_formulas hKd hdK hd0).1
  · exact (separated_density_formulas hKd hdK hd0).2
  · exact measure_mono_null (compl_subset_compl.mpr (hKC 2)) (hAsupp 2)
  · exact measure_mono_null (compl_subset_compl.mpr (hKC 3)) (hAsupp 3)

end PLaplace.Paper.lem_separation

end
