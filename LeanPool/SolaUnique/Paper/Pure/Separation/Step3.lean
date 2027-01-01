/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Diagonal
public import LeanPool.SolaUnique.Paper.Pure.Separation.InitialIndices
public import LeanPool.SolaUnique.Paper.Pure.Separation.Step2
public import LeanPool.SolaUnique.Paper.Prelim.Strict
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Separation: Step3 -/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace PLaplace.Paper.lemSeparation

/-- The carrier measure pushes forward to the domain volume. -/
theorem map_carrier_volume {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    (volume.comap (Subtype.val : ↥(P.carrier Ω) → Fin n → ℝ)).map Subtype.val =
      volume.restrict (Ω : Set (Fin n → ℝ)) := by
  cases P with
  | dirichlet => exact map_comap_subtypeVal Ω.isOpen.measurableSet _
  | neumann =>
    change (volume.comap (Subtype.val : ↥(closure (Ω : Set (Fin n → ℝ))) → Fin n → ℝ)).map
      Subtype.val = volume.restrict (Ω : Set (Fin n → ℝ))
    rw [map_comap_subtypeVal isClosed_closure.measurableSet]
    apply Measure.restrict_congr_set
    have hz : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∈ (frontier (Ω : Set (Fin n → ℝ)))ᶜ :=
      ae_iff.mpr (by
        change volume ((frontier (Ω : Set (Fin n → ℝ)))ᶜ)ᶜ = 0
        rw [compl_compl]
        exact lipschitz_frontier_null Ω hΩb hΩL)
    filter_upwards [hz] with x hx
    rw [mem_compl_iff, frontier, Ω.isOpen.interior_eq] at hx
    exact ⟨fun h => not_not.mp fun h' => hx ⟨h, h'⟩, fun h => subset_closure h⟩

private theorem density_jordan {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Integrable g μ) :
    ∃ jd : JordanDecomposition X,
      SignedMeasure.toJordanDecomposition (μ.withDensityᵥ g) = jd ∧
        jd.posPart = μ.withDensity (fun x => ENNReal.ofReal (g x)) ∧
        jd.negPart = μ.withDensity (fun x => ENNReal.ofReal (-g x)) := by
  let g' := hg.aemeasurable.mk g
  have hm : Measurable g' := hg.aemeasurable.measurable_mk
  have hgg : g =ᵐ[μ] g' := hg.aemeasurable.ae_eq_mk
  have hg' := hg.congr hgg
  have : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (g' x))) :=
    isFiniteMeasure_withDensity_ofReal hg'.2
  have : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (-g' x))) :=
    isFiniteMeasure_withDensity_ofReal hg'.neg.2
  let jd : JordanDecomposition X :=
    ⟨μ.withDensity (fun x => ENNReal.ofReal (g' x)),
      μ.withDensity (fun x => ENNReal.ofReal (-g' x)),
      withDensity_ofReal_mutuallySingular hm⟩
  refine ⟨jd, SignedMeasure.toJordanDecomposition_eq ?_, ?_, ?_⟩
  · rw [WithDensityᵥEq.congr_ae hgg]
    exact withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg'
  · exact withDensity_congr_ae (hgg.symm.fun_comp ENNReal.ofReal)
  · exact withDensity_congr_ae (hgg.symm.fun_comp fun a => ENNReal.ofReal (-a))

/-- An integral of a restricted signed measure is an integral on its part. -/
theorem integral_via_part {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Integrable g μ) (ψ : X → ℝ) :
    (∫ x, ψ x ∂μ.withDensity (fun x => ENNReal.ofReal (g x))) =
      ∫ x, ψ x * max (g x) 0 ∂μ := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (g x)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (g x)).toReal * ψ x = ψ x * max (g x) 0
    rw [ENNReal.toReal_ofReal', mul_comm]

private theorem balance_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (balanceFactors a b).1 ∈ Icc (0 : ℝ) 1 ∧
      (balanceFactors a b).2 ∈ Icc (0 : ℝ) 1 ∧
      (balanceFactors a b).1 * a = min a b ∧ (balanceFactors a b).2 * b = min a b := by
  by_cases hab : b ≤ a ∧ 0 < b
  · have hp := hab.2.trans_le hab.1
    rw [balanceFactors, ite_eq_left hab, min_eq_right hab.1]
    exact ⟨⟨div_nonneg hb hp.le, (div_le_one hp).mpr hab.1⟩, ⟨zero_le_one, le_rfl⟩,
      div_mul_cancel₀ _ hp.ne', one_mul _⟩
  by_cases hba : a < b ∧ 0 < a
  · have hn := hba.2.trans hba.1
    rw [balanceFactors, ite_eq_right hab, ite_eq_left hba, min_eq_left hba.1.le]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨div_nonneg ha hn.le, (div_le_one hn).mpr hba.1.le⟩,
      one_mul _, div_mul_cancel₀ _ hn.ne'⟩
  · have hz : min a b = 0 := by
      rcases le_total b a with h | h
      · exact (min_eq_right h).trans (le_antisymm (le_of_not_gt fun hh => hab ⟨h, hh⟩) hb)
      · rcases h.eq_or_lt with he | he
        · have hb0 := le_antisymm (le_of_not_gt fun hh => hab ⟨he.ge, hh⟩) hb
          exact (min_eq_left h).trans (he.trans hb0)
        · exact (min_eq_left h).trans (le_antisymm (le_of_not_gt fun hh => hba ⟨he, hh⟩) ha)
    rw [balanceFactors, ite_eq_right hab, ite_eq_right hba, hz]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, zero_mul _, zero_mul _⟩

private theorem pieceFactor_range (P : Problem) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : Fin 4) : pieceFactor P a b i ∈ Icc (0 : ℝ) 1 := by
  unfold pieceFactor
  split_ifs
  · exact (balance_mass ha hb).1
  · exact (balance_mass ha hb).2.1
  · exact ⟨zero_le_one, le_rfl⟩

private theorem sign_cases (i : Fin 4) : separationSign i = 1 ∨ separationSign i = -1 := by
  unfold separationSign
  split_ifs <;> simp

private theorem domination_of_single {t a w r : ℝ} (h : t = 1 ∨ t = -1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hle : r ≤ max (t * a) 0) :
    let b := t * (w * r)
    (0 ≤ max b 0 ∧ max b 0 ≤ max a 0) ∧ (0 ≤ max (-b) 0 ∧ max (-b) 0 ≤ max (-a) 0) := by
  have hnn := mul_nonneg hw.1 hr
  have hrr := (mul_le_of_le_one_left hr hw.2).trans hle
  rcases h with rfl | rfl
  · simp only [one_mul, max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn)] at hrr ⊢
    exact ⟨⟨hnn, hrr⟩, le_rfl, le_max_right _ _⟩
  · simp only [neg_mul, one_mul, neg_neg, max_eq_right (neg_nonpos.mpr hnn),
      max_eq_left hnn] at hrr ⊢
    exact ⟨⟨le_rfl, le_max_right _ _⟩, hnn, hrr⟩

private theorem loss_eq {a b : ℝ} (hp : max b 0 ≤ max a 0)
    (hm : max (-b) 0 ≤ max (-a) 0) :
    |a - b| = |a| - |b| := by
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by
      rw [max_eq_right (neg_nonpos.mpr ha)] at hm
      exact neg_nonpos.mp ((le_max_left _ _).trans hm)
    rw [max_eq_left hb, max_eq_left ha] at hp
    rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg ha, abs_of_nonneg hb]
  · have ha' := le_of_lt (lt_of_not_ge ha)
    have hb : b ≤ 0 := by
      rw [max_eq_right ha'] at hp
      exact (le_max_left _ _).trans hp
    rw [max_eq_left (neg_nonneg.mpr ha'), max_eq_left (neg_nonneg.mpr hb)] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr (neg_le_neg_iff.mp hm)), abs_of_nonpos ha', abs_of_nonpos hb]
    ring

open Classical in
private theorem domination_of_disjoint_sum (f : ℝ) (r w : Fin 4 → ℝ)
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ i, 0 ≤ r i ∧ r i ≤ max (separationSign i * f) 0)
    (hdisj : ∀ i k, i ≠ k → r i ≠ 0 → r k ≠ 0 → False) :
    (0 ≤ max (∑ i, separationSign i * (w i * r i)) 0 ∧
      max (∑ i, separationSign i * (w i * r i)) 0 ≤ max f 0) ∧
    (0 ≤ max (-(∑ i, separationSign i * (w i * r i))) 0 ∧
      max (-(∑ i, separationSign i * (w i * r i))) 0 ≤ max (-f) 0) := by
  classical
  by_cases hx : ∃ i, r i ≠ 0
  · obtain ⟨i, hi⟩ := hx
    have heq : (∑ k, separationSign k * (w k * r k)) = separationSign i * (w i * r i) := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        have hz : r k = 0 := by
          by_contra hn
          exact hdisj k i hki hn hi
        rw [hz, mul_zero, mul_zero]
      · simp
    rw [heq]
    exact domination_of_single (sign_cases i) (hw i) (hpos i).1 (hpos i).2
  · have hz : ∀ i, r i = 0 := fun i => not_not.mp (not_exists.mp hx i)
    simp [hz]

/-- Weak convergence of the two Jordan parts of the densities `f j`, stated with the positive part
of `±f j` as an ordinary density. -/
private theorem tendsto_integral_signed_part {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {f : ℕ → X → ℝ} (hf : ∀ j, Integrable (f j) m) {lam : SignedMeasure X}
    (ψ : BoundedContinuousFunction X ℝ)
    (hp : Tendsto (fun j => ∫ x, ψ x ∂(SignedMeasure.toJordanDecomposition
      (m.withDensityᵥ (f j))).posPart) atTop (𝓝 (∫ x, ψ x ∂lam.toJordanDecomposition.posPart)))
    (hn : Tendsto (fun j => ∫ x, ψ x ∂(SignedMeasure.toJordanDecomposition
      (m.withDensityᵥ (f j))).negPart) atTop (𝓝 (∫ x, ψ x ∂lam.toJordanDecomposition.negPart)))
    (i : Fin 4) :
    Tendsto (fun j => ∫ x, ψ x * max (separationSign i * f j x) 0 ∂m) atTop
      (𝓝 (∫ x, ψ x ∂(if i = 0 ∨ i = 2 then lam.toJordanDecomposition.posPart
        else lam.toJordanDecomposition.negPart))) := by
  by_cases hi : i = 0 ∨ i = 2
  · rw [ite_eq_left hi]
    refine hp.congr fun j => ?_
    obtain ⟨J, hJ, hpart, _⟩ := density_jordan m (hf j)
    rw [hJ, hpart, integral_via_part m (hf j)]
    simp [separationSign, hi]
  · rw [ite_eq_right hi]
    refine hn.congr fun j => ?_
    obtain ⟨J, hJ, _, hpart⟩ := density_jordan m (hf j)
    have hInt : Integrable (fun x => -f j x) m := (hf j).neg
    rw [hJ, hpart, integral_via_part m hInt]
    simp [separationSign, hi]

/-- A cutoff of the positive part of `±f` is essentially bounded when `f` is. -/
private theorem memLp_top_of_cutoff_part {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {θ f r : α → ℝ} {i : Fin 4} (hθ : AEStronglyMeasurable θ μ) (hf : MemLp f ⊤ μ)
    (hr : ∀ x, r x = θ x * max (separationSign i * f x) 0)
    (hbound : ∀ x, 0 ≤ r x ∧ r x ≤ max (separationSign i * f x) 0) : MemLp r ⊤ μ := by
  have hmeas : AEStronglyMeasurable r μ := by
    have hprod : AEStronglyMeasurable (fun x => θ x * max (separationSign i * f x) 0) μ :=
      hθ.mul ((hf.aestronglyMeasurable.const_mul (separationSign i)).sup
        (aestronglyMeasurable_const (b := (0 : ℝ))))
    exact hprod.congr (Eventually.of_forall fun x => (hr x).symm)
  refine MemLp.mono' hf.norm hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hbound x).1]
  refine (hbound x).2.trans (max_le ?_ (norm_nonneg _))
  rcases sign_cases i with h | h
  · rw [h, one_mul, Real.norm_eq_abs]
    exact le_abs_self _
  · rw [h, neg_mul, one_mul, Real.norm_eq_abs]
    exact neg_le_abs _

/-- The balancing factors make the signed sum of the four pieces have mean zero. -/
private theorem integral_balanced_sum_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : Problem} (hP : P = .neumann) {r : Fin 4 → α → ℝ} (hr : ∀ i x, 0 ≤ r i x)
    (hrInt : ∀ i, Integrable (r i) μ) :
    ∫ x, ∑ i, separationSign i * (pieceFactor P (∫ y, r 0 y + r 2 y ∂μ)
      (∫ y, r 1 y + r 3 y ∂μ) i * r i x) ∂μ = 0 := by
  set a := ∫ y, r 0 y + r 2 y ∂μ with ha_def
  set b := ∫ y, r 1 y + r 3 y ∂μ with hb_def
  have ha : 0 ≤ a := integral_nonneg fun x => add_nonneg (hr 0 x) (hr 2 x)
  have hb : 0 ≤ b := integral_nonneg fun x => add_nonneg (hr 1 x) (hr 3 x)
  have hg : (fun x => ∑ i, separationSign i * (pieceFactor P a b i * r i x)) = fun x =>
      (balanceFactors a b).1 * (r 0 x + r 2 x) - (balanceFactors a b).2 * (r 1 x + r 3 x) := by
    funext x
    rw [Fin.sum_univ_four]
    simp [separationSign, pieceFactor, hP]
    ring
  have hPos : Integrable (fun x => (balanceFactors a b).1 * (r 0 x + r 2 x)) μ :=
    ((hrInt 0).add (hrInt 2)).const_mul _
  have hNeg : Integrable (fun x => (balanceFactors a b).2 * (r 1 x + r 3 x)) μ :=
    ((hrInt 1).add (hrInt 3)).const_mul _
  rw [hg, integral_sub hPos hNeg, integral_const_mul, integral_const_mul, ← ha_def, ← hb_def,
    (balance_mass ha hb).2.2.1, (balance_mass ha hb).2.2.2, sub_self]

/-- `lem:separation#step3`: cut off the four Jordan densities on a common
diagonal and combine them with the indicated factors. The retained approximation is defined at
every original index, including the finite prefix. -/
theorem step3 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hKd : Pairwise (Function.onFun Disjoint K))
    (lam : SignedMeasure ↥(P.carrier Ω)) (pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ) :
    let X := ↥(P.carrier Ω)
    let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
    let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    let dens (g : (Fin n → ℝ) → ℝ) : SignedMeasure X := m.withDensityᵥ (fun x => g x)
    let jp (i : Fin 4) := if i = 0 ∨ i = 2 then lam.toJordanDecomposition.posPart
      else lam.toJordanDecomposition.negPart
    let N := separationNbhd P Ω K hK hKd
    (∀ i, (jp i).restrict (K i) = (pieces i : Measure X).restrict (K i)) →
    (∀ j, MemLp (f j) ⊤ μΩ) →
    (∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧ ∀ᵐ x ∂μΩ, x ∉ C → f j x = 0) →
    (P = .neumann → ∀ j, ∫ x, f j x ∂μΩ = 0) →
    IsStrictlyConvergent P Ω hΩb (fun j => dens (f j)) lam →
    ∃ (r : ℕ → Fin 4 → (Fin n → ℝ) → ℝ) (fHat : ℕ → (Fin n → ℝ) → ℝ),
      let a (j : ℕ) := ∫ x, r j 0 x + r j 2 x ∂μΩ
      let b (j : ℕ) := ∫ x, r j 1 x + r j 3 x ∂μΩ
      let w (j : ℕ) := pieceFactor P (a j) (b j)
      (∀ j i, MemLp (r j i) ⊤ μΩ) ∧
      (∀ j i x, 0 ≤ r j i x ∧ r j i x ≤ max (separationSign i * f j x) 0) ∧
      (∀ j, Pairwise (Function.onFun Disjoint fun i => Function.support (r j i))) ∧
      (∀ δ : ℝ, 0 < δ → ∃ jδ : ℕ, ∀ j, jδ ≤ j →
        ∀ i x, ENNReal.ofReal δ ≤ pieceDistance (K i) x → r j i x = 0) ∧
      (∀ i (φ : C(Y, ℝ)), Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * r j i x ∂m)
        atTop (𝓝 (∫ x, closureTest P Ω φ x ∂(pieces i : Measure X).restrict (K i)))) ∧
      (∀ j x, fHat j x = ∑ i, separationSign i * (w j i * r j i x)) ∧
      (∀ j, MemLp (fHat j) ⊤ μΩ) ∧
      (∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧ ∀ᵐ x ∂μΩ, x ∉ C → fHat j x = 0) ∧
      (∀ j x, (0 ≤ max (fHat j x) 0 ∧ max (fHat j x) 0 ≤ max (f j x) 0) ∧
        (0 ≤ max (-fHat j x) 0 ∧ max (-fHat j x) 0 ≤ max (-f j x) 0)) ∧
      (P = .neumann → ∀ j, ∫ x, fHat j x ∂μΩ = 0) ∧
      (∀ j i x, x ∈ Subtype.val '' N i → separationSign i * fHat j x = w j i * r j i x) ∧
      (∀ j i x, x ∈ Subtype.val '' N i → 0 ≤ separationSign i * fHat j x) ∧
      (∀ j i (x : X), x ∉ N i → r j i x = 0) ∧
      (∀ j, (∫ x, |f j x - fHat j x| ∂μΩ) =
        (∫ x, |f j x| ∂μΩ) - (∫ x, |fHat j x| ∂μΩ)) ∧
      ∃ (j₀ : ℕ) (L : ℕ → ℕ) (θ : Fin 4 → ℕ → (Fin n → ℝ) → ℝ),
        Tendsto L atTop atTop ∧
        (∀ j, j₀ ≤ j → ∀ i, ContDiff ℝ ∞ (θ i (L j)) ∧ HasCompactSupport (θ i (L j))) ∧
        (∀ j, j₀ ≤ j → ∀ i x,
          r j i x = θ i (L j) x * max (separationSign i * f j x) 0) ∧
        (∀ j, j < j₀ → (∀ i, r j i = 0) ∧ fHat j = 0) := by
  classical
  dsimp only
  intro hrest hf hfSupp _hMean hstrict
  let X := ↥(P.carrier Ω)
  let Y := ↥(closure (Ω : Set (Fin n → ℝ)))
  let m : Measure X := volume.comap (Subtype.val : X → Fin n → ℝ)
  let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
  let dens (g : (Fin n → ℝ) → ℝ) : SignedMeasure X := m.withDensityᵥ (fun x => g x)
  let jp (i : Fin 4) := if i = 0 ∨ i = 2 then lam.toJordanDecomposition.posPart
    else lam.toJordanDecomposition.negPart
  let pos (i : Fin 4) (j : ℕ) (x : Fin n → ℝ) := max (separationSign i * f j x) 0
  let N := separationNbhd P Ω K hK hKd
  have : IsFiniteMeasure μΩ := ⟨by
    change (volume.restrict (Ω : Set (Fin n → ℝ))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hΩb.measure_lt_top⟩
  have hem : MeasurableEmbedding (Subtype.val : X → Fin n → ℝ) := by
    cases P
    · exact MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
    · exact MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet
  have hmap : m.map (Subtype.val : X → Fin n → ℝ) = μΩ := map_carrier_volume P Ω hΩb hΩL
  have hfInt (j : ℕ) : Integrable (f j) μΩ := (hf j).integrable (by simp)
  have hfX (j : ℕ) : Integrable (fun x : X => f j x) m := by
    apply hem.integrable_map_iff.mp
    rw [hmap]
    exact hfInt j
  have hwk := (lem_strict P Ω hΩb).2.2.1 (fun j => dens (f j)) lam hstrict
  have : CompactSpace Y := isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
  have hweak (i : Fin 4) (φ : C(Y, ℝ)) :
      Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * pos i j x ∂m) atTop
        (𝓝 (∫ x, closureTest P Ω φ x ∂jp i)) := by
    let incl : C(X, Y) := ⟨fun x => ⟨x, carrier_subset_closure P Ω x.property⟩,
      continuous_subtypeVal.subtype_mk _⟩
    let ψ := (BoundedContinuousFunction.mkOfCompact φ).compContinuous incl
    exact tendsto_integral_signed_part hfX ψ (hwk.1 ψ) (hwk.2 ψ) i
  obtain ⟨l₀, θ, J, L, rTail, _, hθ, _, hLt, htail, hlim, _, _, _⟩ :=
    diagonal P Ω hΩb K hK hKd lam pieces f hrest hfX hweak
  let j₀ := J l₀
  let r (j : ℕ) (i : Fin 4) : (Fin n → ℝ) → ℝ := if j₀ ≤ j then rTail j i else 0
  have hrTail (j : ℕ) (hj : j₀ ≤ j) (i : Fin 4) (x : Fin n → ℝ) :
      r j i x = θ i (L j) x * pos i j x := by
    rw [show r j i = rTail j i from ite_eq_left hj]
    exact (htail j hj).2.1 i x
  have hpos (j : ℕ) (i : Fin 4) (x : Fin n → ℝ) : 0 ≤ r j i x ∧ r j i x ≤ pos i j x := by
    by_cases hj : j₀ ≤ j
    · exact (show r j i = rTail j i from ite_eq_left hj) ▸ (htail j hj).2.2.1 i x
    · rw [show r j i = 0 from ite_eq_right hj]
      exact ⟨le_rfl, le_max_right _ _⟩
  have hdisj (j : ℕ) : Pairwise (Function.onFun Disjoint fun i => Function.support (r j i)) := by
    by_cases hj : j₀ ≤ j
    · simpa only [r, ite_eq_left hj] using (htail j hj).2.2.2.2
    · simp [r, hj, Function.onFun, Pairwise]
  have hsupport (j : ℕ) (i : Fin 4) (x : X) (hx : x ∉ N i) : r j i x = 0 := by
    by_cases hj : j₀ ≤ j
    · have hgood := (htail j hj).1.1.1
      have hd : separationGap P Ω K hK hKd / 3 ≤ pieceDistance (K i) x := le_of_not_gt hx
      rw [show r j i = rTail j i from ite_eq_left hj]
      exact (htail j hj).2.2.2.1 i x (hgood.2.le.trans hd)
    · rw [show r j i = 0 from ite_eq_right hj]
      rfl
  have hshrinks (δ : ℝ) (hδ : 0 < δ) : ∃ T : ℕ, ∀ j, T ≤ j →
      ∀ i x, ENNReal.ofReal δ ≤ pieceDistance (K i) x → r j i x = 0 := by
    obtain ⟨l, hl⟩ := exists_nat_gt (1 / δ)
    have hlpos : (0 : ℝ) < l := (one_div_pos.mpr hδ).trans hl
    have hlδ : 1 / (l : ℝ) ≤ δ := (div_le_iff₀ hlpos).mpr
      (by have hh := (div_lt_iff₀ hδ).mp hl; linarith only [hh])
    obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hLt l)
    refine ⟨max T j₀, fun j hj i x hx => ?_⟩
    have hj₀ := (le_max_right T j₀).trans hj
    rw [show r j i = rTail j i from ite_eq_left hj₀]
    exact (htail j hj₀).2.2.2.1 i x ((ENNReal.ofReal_le_ofReal
      ((one_div_le_one_div_of_le hlpos (Nat.cast_le.mpr (hT j ((le_max_left T j₀).trans hj)))).trans
        hlδ)).trans hx)
  have hrBound (j : ℕ) (i : Fin 4) : MemLp (r j i) ⊤ μΩ := by
    by_cases hj : j₀ ≤ j
    · exact memLp_top_of_cutoff_part
        (hθ i (L j) (htail j hj).1.1.1).1.continuous.measurable.aestronglyMeasurable (hf j)
        (hrTail j hj i) (hpos j i)
    · rw [show r j i = 0 from ite_eq_right hj]
      exact MemLp.zero
  have hrLim (i : Fin 4) (φ : C(Y, ℝ)) :
      Tendsto (fun j => ∫ x : X, closureTest P Ω φ x * r j i x ∂m) atTop
        (𝓝 (∫ x, closureTest P Ω φ x ∂(pieces i : Measure X).restrict (K i))) := by
    refine (hlim i φ).congr' ?_
    filter_upwards [eventually_ge_atTop j₀] with j hj
    exact congrArg (fun g : (Fin n → ℝ) → ℝ =>
      ∫ x : X, closureTest P Ω φ x * g x ∂m) (show r j i = rTail j i from ite_eq_left hj).symm
  let a (j : ℕ) := ∫ x, r j 0 x + r j 2 x ∂μΩ
  let b (j : ℕ) := ∫ x, r j 1 x + r j 3 x ∂μΩ
  let w (j : ℕ) := pieceFactor P (a j) (b j)
  let g (j : ℕ) (x : Fin n → ℝ) := ∑ i, separationSign i * (w j i * r j i x)
  have ha (j : ℕ) : 0 ≤ a j := integral_nonneg fun x => add_nonneg (hpos j 0 x).1 (hpos j 2 x).1
  have hb (j : ℕ) : 0 ≤ b j := integral_nonneg fun x => add_nonneg (hpos j 1 x).1 (hpos j 3 x).1
  have hw (j : ℕ) (i : Fin 4) : w j i ∈ Icc (0 : ℝ) 1 := pieceFactor_range P (ha j) (hb j) i
  obtain ⟨fHat, hTail, hInit⟩ := initial_indices P Ω K hK hKd f g j₀
  have hsum (j : ℕ) : fHat j = g j := by
    by_cases hj : j₀ ≤ j
    · exact hTail j hj
    · rw [(hInit j (lt_of_not_ge hj)).1]
      funext x
      simp [g, r, hj]
  have hzero_all (j : ℕ) (x : Fin n → ℝ) (hx : ∀ i, r j i x = 0) : fHat j x = 0 := by
    rw [hsum j]
    simp [g, hx]
  have hrInt (j : ℕ) (i : Fin 4) : Integrable (r j i) μΩ :=
    (hrBound j i).integrable (by simp)
  have hdom (j : ℕ) (x : Fin n → ℝ) :
      (0 ≤ max (fHat j x) 0 ∧ max (fHat j x) 0 ≤ max (f j x) 0) ∧
      (0 ≤ max (-fHat j x) 0 ∧ max (-fHat j x) 0 ≤ max (-f j x) 0) := by
    rw [hsum j]
    exact domination_of_disjoint_sum (f j x) (fun i => r j i x) (w j) (hw j)
      (fun i => hpos j i x) (fun i k hik hi hk => disjoint_left.mp (hdisj j hik) hi hk)
  have hHatLp (j : ℕ) : MemLp (fHat j) ⊤ μΩ := by
    rw [hsum j]
    exact memLp_finsetSum _ (fun i _ => ((hrBound j i).const_mul _).const_mul _)
  have hHatSupp (j : ℕ) : ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
      ∀ᵐ x ∂μΩ, x ∉ C → fHat j x = 0 := by
    obtain ⟨C, hC, hCΩ, hz⟩ := hfSupp j
    refine ⟨C, hC, hCΩ, ?_⟩
    filter_upwards [hz] with x hx hxc
    apply hzero_all
    intro i
    exact le_antisymm ((hpos j i x).2.trans_eq (by simp [pos, hx hxc])) (hpos j i x).1
  have hHatMean (hp : P = .neumann) (j : ℕ) : ∫ x, fHat j x ∂μΩ = 0 := by
    rw [hsum j]
    exact integral_balanced_sum_eq_zero hp (fun i x => (hpos j i x).1) (hrInt j)
  have hOn (j : ℕ) (i : Fin 4) (x : Fin n → ℝ) (hx : x ∈ Subtype.val '' N i) :
      separationSign i * fHat j x = w j i * r j i x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hsum j, show g j y = ∑ k, separationSign k * (w j k * r j k y) from rfl,
      Finset.sum_eq_single i]
    · rcases sign_cases i with h | h <;> rw [h] <;> ring
    · intro k _ hki
      have hN := (separationNbhd_spec P Ω K hK hKd).2.2 hki
      rw [hsupport j k y (fun hk => disjoint_left.mp hN hk hy), mul_zero, mul_zero]
    · simp
  have hLoss (j : ℕ) : (∫ x, |f j x - fHat j x| ∂μΩ) =
      (∫ x, |f j x| ∂μΩ) - (∫ x, |fHat j x| ∂μΩ) := by
    rw [← integral_sub (hfInt j).abs ((hHatLp j).integrable (by simp)).abs]
    exact integral_congr_ae (Eventually.of_forall fun x => loss_eq (hdom j x).1.2 (hdom j x).2.2)
  have hSign (j : ℕ) (i : Fin 4) (x : Fin n → ℝ) (hx : x ∈ Subtype.val '' N i) :
      0 ≤ separationSign i * fHat j x := by
    rw [hOn j i x hx]
    exact mul_nonneg (hw j i).1 (hpos j i x).1
  refine ⟨r, fHat, hrBound, hpos, hdisj, hshrinks, hrLim, fun j x => congrFun (hsum j) x,
    hHatLp, hHatSupp, hdom, hHatMean, hOn, hSign, hsupport, hLoss, j₀, L, θ, hLt, ?_, hrTail, ?_⟩
  · intro j hj i
    have hh := hθ i (L j) (htail j hj).1.1.1
    exact ⟨hh.1, hh.2.1⟩
  · intro j hj
    exact ⟨fun _ => ite_eq_right (not_le.mpr hj), (hInit j hj).1⟩

end PLaplace.Paper.lemSeparation

end
