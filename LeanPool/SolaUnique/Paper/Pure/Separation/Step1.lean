/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.CapDec.Carriers
public import LeanPool.SolaUnique.Paper.Pure.S1
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split

/-! # Separation: Step1 -/

public section

open MeasureTheory Set

namespace PLaplace.Paper.lem_separation

private theorem restrict_jordan {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) {C : Set X} (hC : MeasurableSet C) :
    SignedMeasure.toJordanDecomposition (s.restrict C) =
      ⟨s.toJordanDecomposition.posPart.restrict C, s.toJordanDecomposition.negPart.restrict C,
        s.toJordanDecomposition.mutuallySingular.mono Measure.restrict_le_self
          Measure.restrict_le_self⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  nth_rw 1 [← s.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hC, VectorMeasure.restrict_toSignedMeasure hC]
  rfl

private theorem restrict_parts_of_nonnegative {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) (μ : Measure X) [IsFiniteMeasure μ]
    {C : Set X} (hC : MeasurableSet C) (h : μ.toSignedMeasure = s.restrict C) :
    s.toJordanDecomposition.posPart.restrict C = μ ∧
      s.toJordanDecomposition.negPart.restrict C = 0 := by
  let j : JordanDecomposition X := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : SignedMeasure.toJordanDecomposition (s.restrict C) = j := by
    apply SignedMeasure.toJordanDecomposition_eq
    simpa [j, JordanDecomposition.toSignedMeasure] using h.symm
  rw [restrict_jordan s hC] at hj
  exact ⟨congrArg JordanDecomposition.posPart hj, congrArg JordanDecomposition.negPart hj⟩

private theorem restrict_parts_of_nonpositive {X : Type*} [MeasurableSpace X]
    (s : SignedMeasure X) (μ : Measure X) [IsFiniteMeasure μ]
    {C : Set X} (hC : MeasurableSet C) (h : μ.toSignedMeasure = -s.restrict C) :
    s.toJordanDecomposition.negPart.restrict C = μ ∧
      s.toJordanDecomposition.posPart.restrict C = 0 := by
  obtain ⟨hp, hm⟩ := restrict_parts_of_nonnegative (-s) μ hC
    (by simpa only [VectorMeasure.restrict_neg] using h)
  simpa only [SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    JordanDecomposition.neg_negPart] using And.intro hp hm

private theorem restrict_compact_pieces {X : Type*} [MeasurableSpace X]
    (μ ν ρ : Measure X) {K C : Set X} (hK : MeasurableSet K) (hKC : K ⊆ C)
    (hμ : μ.restrict C = ρ) (hν : ν.restrict C = 0) :
    μ.restrict K = ρ.restrict K ∧ ν K = 0 := by
  have hv := congrArg (fun m : Measure X => m K) hν
  rw [Measure.restrict_apply hK, inter_eq_left.mpr hKC] at hv
  simp only [Measure.coe_zero, Pi.zero_apply] at hv
  rw [← hμ, Measure.restrict_restrict_of_subset hKC]
  exact ⟨rfl, hv⟩

open Classical in
/-- `lem:separation#step1`: choose four compact subsets of the disjoint
capacitary carriers and identify the restrictions of the two Jordan parts to each compact set. -/
theorem step1 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (lam : SignedMeasure ↥(P.carrier Ω)) (ε : ℝ) (hε : 0 < ε) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ (lamd : SignedMeasure ↥(P.carrier Ω)) (lamp lamm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb lam lamd lamp lamm ∧
      let pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω) :=
        ![⟨lamd.toJordanDecomposition.posPart, inferInstance⟩,
          ⟨lamd.toJordanDecomposition.negPart, inferInstance⟩, lamp, lamm]
      let jp := lam.toJordanDecomposition.posPart
      let jm := lam.toJordanDecomposition.negPart
      ∃ (C K : Fin 4 → Set ↥(P.carrier Ω)),
        (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
        (∀ i, (pieces i : Measure _).toSignedMeasure = separationSign i • lam.restrict (C i)) ∧
        jp = (pieces 0 : Measure _) + (pieces 2 : Measure _) ∧
        jm = (pieces 1 : Measure _) + (pieces 3 : Measure _) ∧
        (∀ i, IsCompact (K i)) ∧ Pairwise (Function.onFun Disjoint K) ∧
        (∀ i, K i ⊆ C i ∧ (pieces i : Measure _) (C i \ K i) ≤ ENNReal.ofReal (ε / 4)) ∧
        (∀ i, (if i = 0 ∨ i = 2 then jp else jm).restrict (K i) =
            (pieces i : Measure _).restrict (K i) ∧
          (if i = 0 ∨ i = 2 then jm else jp) (K i) = 0) ∧
        (∀ i, (pieces i : Measure _) (C i)ᶜ = 0) ∧
        (∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
          IsPolar p (Subtype.val '' E) → (pieces i : Measure _).restrict (K i) E = 0) ∧
        IsPolar p (Subtype.val '' C 2) ∧ IsPolar p (Subtype.val '' C 3) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hp₁ : 1 < p := by linarith
  obtain ⟨lamd, lamp, lamm, hdec⟩ := DMOP.DD1_exists_split
    (fun E : Set ↥(P.carrier Ω) => IsPolar p (Subtype.val '' E))
    (fun A hA => by
      rw [Set.image_iUnion]
      exact le_antisymm ((Capacity.wholeCap_iUnion_le hp₁ _).trans_eq
        (tsum_eq_zero_iff.2 hA)) bot_le)
    (fun E F hE hF => by rw [Set.image_union]; exact isPolar_union hp₁ hE hF)
    (fun _ _ hEF => isPolar_mono (Set.image_mono hEF))
    (by rw [Set.image_empty]; exact isPolar_empty hp₁) lam
  obtain ⟨hpos, hneg, ⟨C, hC, hCd, hC₂, hC₃, h₀, h₁, h₂, h₃⟩, _⟩ :=
    cap_dec.carriers P Ω hΩb hΩc hΩL p hp hpn lam lamd lamp lamm hdec
  refine ⟨lamd, lamp, lamm, hdec, ?_⟩
  dsimp only
  let pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω) :=
    ![⟨lamd.toJordanDecomposition.posPart, inferInstance⟩,
      ⟨lamd.toJordanDecomposition.negPart, inferInstance⟩, lamp, lamm]
  let jp := lam.toJordanDecomposition.posPart
  let jm := lam.toJordanDecomposition.negPart
  have hCparts (i : Fin 4) :
      (if i = 0 ∨ i = 2 then jp else jm).restrict (C i) = (pieces i : Measure _) ∧
        (if i = 0 ∨ i = 2 then jm else jp).restrict (C i) = 0 := by
    fin_cases i
    · exact restrict_parts_of_nonnegative lam _ (hC 0) h₀
    · exact restrict_parts_of_nonpositive lam _ (hC 1) h₁
    · exact restrict_parts_of_nonnegative lam _ (hC 2) h₂
    · exact restrict_parts_of_nonpositive lam _ (hC 3) h₃
  have happrox (i : Fin 4) : ∃ K : Set ↥(P.carrier Ω), K ⊆ C i ∧ IsCompact K ∧
      (pieces i : Measure _) (C i \ K) < ENNReal.ofReal (ε / 4) := by
    have : SigmaCompactSpace ↥(P.carrier Ω) := by
      cases P with
      | dirichlet =>
        have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
        change SigmaCompactSpace Ω
        infer_instance
      | neumann => exact isClosed_closure.sigmaCompactSpace
    exact (hC i).exists_isCompact_sdiff_lt (measure_ne_top _ _)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose K hKC hK herr using happrox
  have hKd : Pairwise (Function.onFun Disjoint K) :=
    fun i j hij => (hCd hij).mono (hKC i) (hKC j)
  refine ⟨C, K, hC, hCd, ?_, hpos, hneg, hK, hKd, fun i => ⟨hKC i, (herr i).le⟩,
    ?_, ?_, ?_, hC₂, hC₃⟩
  · intro i
    fin_cases i
    · simpa [separationSign] using h₀
    · exact h₁.trans (neg_one_smul (R := ℝ)
        (M := SignedMeasure ↥(P.carrier Ω)) (lam.restrict (C 1))).symm
    · simpa [separationSign] using h₂
    · exact h₃.trans (neg_one_smul (R := ℝ)
        (M := SignedMeasure ↥(P.carrier Ω)) (lam.restrict (C 3))).symm
  · intro i
    exact restrict_compact_pieces _ _ _ (hK i).isClosed.measurableSet (hKC i)
      (hCparts i).1 (hCparts i).2
  · intro i
    change (pieces i : Measure _) (C i)ᶜ = 0
    rw [← (hCparts i).1, Measure.restrict_apply (hC i).compl, compl_inter_self, measure_empty]
  · intro i hi E hE hEpol
    have hz := hdec.2.1 E hE hEpol
    rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at hz
    rcases hi with rfl | rfl
    · exact (Measure.restrict_le_self (s := K 0) (μ :=
        lamd.toJordanDecomposition.posPart)).absolutelyContinuous hz.1
    · exact (Measure.restrict_le_self (s := K 1) (μ :=
        lamd.toJordanDecomposition.negPart)).absolutelyContinuous hz.2

end PLaplace.Paper.lem_separation

end
