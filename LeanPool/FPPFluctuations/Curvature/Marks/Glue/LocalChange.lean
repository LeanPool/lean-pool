/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Gluing changes with disjoint supports, each reading only input weights in its own support
and using its own fresh stream. These conditions justify the product density bound used at
`planar.tex`, lines 4499–4501 and 4922. See upstream PF-3 in `lean/ledger/PLANAR-FINDINGS.md`. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

private theorem glue_measurePreserving_reindex {α β X : Type*} [MeasurableSpace X]
    (μ : β → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α → β) (hf : Function.Injective f) :
    MeasurePreserving (fun x : β → X => fun i => x (f i))
      (Measure.infinitePi μ) (Measure.infinitePi fun i => μ (f i)) := by
  let e := Equiv.ofInjective f hf
  let r : (β → X) → (Set.range f → X) := (Set.range f).domRestrict
  have hr : MeasurePreserving r (Measure.infinitePi μ)
      (Measure.infinitePi fun i : Set.range f => μ i) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply (i : β), Measure.infinitePi_map_restrict' μ⟩
  let g := MeasurableEquiv.piCongrLeft (fun _ : α => X) e.symm
  have hg : MeasurePreserving g (Measure.infinitePi fun i : Set.range f => μ i)
      (Measure.infinitePi fun i => μ (f i)) := by
    refine ⟨g.measurable, ?_⟩
    change (Measure.infinitePi fun i : Set.range f => μ i).map g = _
    have hμ : (fun i : Set.range f => μ (f (e.symm i))) = fun i : Set.range f => μ (i : β) :=
      funext fun i => congrArg μ (Equiv.apply_ofInjective_symm hf i)
    simpa only [hμ] using Measure.infinitePi_map_piCongrLeft (fun i : α => μ (f i)) e.symm
  have he : (g ∘ r) = fun x i => x (f i) := by
    funext x i
    simp [g, r, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rw [← he]
  exact hg.comp hr

/-- The fresh streams allocated by candidate index have the joint product law. -/
theorem measurePreserving_freshSlice_pi {κ : Type*} [Encodable κ] (A : Finset κ) :
    MeasurePreserving (fun u : Fresh => fun c : A => freshSlice (Encodable.encode (c : κ)) u)
      freshLaw (Measure.pi fun _ : A => freshLaw) := by
  let f : A × ℕ → ℕ := fun p => Nat.pair (Encodable.encode (p.1 : κ)) p.2
  have hf : Function.Injective f := by
    intro p q hpq
    have h := Nat.pair_eq_pair.mp hpq
    exact Prod.ext (Subtype.ext (Encodable.encode_injective h.1)) h.2
  have hr := glue_measurePreserving_reindex (fun _ : ℕ => (volume : Measure unitInterval)) f hf
  let g := MeasurableEquiv.curry A ℕ unitInterval
  have hg : MeasurePreserving g (Measure.infinitePi fun _ : A × ℕ => volume)
      (Measure.pi fun _ : A => freshLaw) := by
    refine ⟨g.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : A) (_ : ℕ) => volume)
  exact hg.comp hr

/-- Finite products multiply density bounds, including bounds equal to infinity. -/
private theorem glue_pi_le_smul_pi {α I : Type*} [MeasurableSpace α] [Fintype I]
    (μ ρ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (d : I → ℝ≥0∞) (h : ∀ i, μ i ≤ d i • ρ i) :
    Measure.pi μ ≤ (∏ i, d i) • Measure.pi ρ := by
  classical
  revert μ ρ d
  refine Fintype.induction_empty_option (P := fun J [Fintype J] =>
    ∀ (μ ρ : J → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      [∀ i, IsProbabilityMeasure (ρ i)] (d : J → ℝ≥0∞),
      (∀ i, μ i ≤ d i • ρ i) → Measure.pi μ ≤ (∏ i, d i) • Measure.pi ρ) ?_ ?_ ?_ I
  · intro J K _ e ih μ ρ _ _ d h
    let _ : Fintype J := Fintype.ofEquiv K e.symm
    have h' := ih (fun i => μ (e i)) (fun i => ρ (e i)) (fun i => d (e i)) (fun i => h (e i))
    let g := MeasurableEquiv.piCongrLeft (fun _ : K => α) e
    have hm := Measure.map_mono h' g.measurable
    rw [Measure.map_smul _ g.measurable.aemeasurable, Measure.pi_map_piCongrLeft e μ,
      Measure.pi_map_piCongrLeft e ρ, e.prod_comp] at hm
    exact hm
  · intro μ ρ _ _ d _
    have he : μ = ρ := funext fun i => PEmpty.elim i
    simp [he]
  · intro J _ ih μ ρ _ _ d h
    let g := (MeasurableEquiv.piOptionEquivProd (fun _ : Option J => α)).symm
    have hp := Measure.prod_mono
      (ih (fun i => μ (some i)) (fun i => ρ (some i)) (fun i => d (some i))
        (fun i => h (some i))) (h none)
    have hm := Measure.map_mono hp g.measurable
    rw [Measure.prod_smul_left, Measure.prod_smul_right, ← mul_smul,
      Measure.map_smul _ g.measurable.aemeasurable,
      Measure.pi_map_piOptionEquivProd μ, Measure.pi_map_piOptionEquivProd ρ] at hm
    simpa only [Fintype.prod_option, mul_comm] using hm

variable {ι κ : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]

private theorem glue_measurable_refill (s : Set ι) (x : ι → ℝ≥0) : Measurable (refill s x) :=
  (measurable_refill s).comp measurable_prodMk_left

-- Restrict to the disjoint supports at once, then extend each block by the fixed exterior.
private theorem glue_measurePreserving_refill_pi (A : Finset κ) (S : κ → Set ι)
    (hdisj : (A : Set κ).PairwiseDisjoint S) (x : ι → ℝ≥0) :
    MeasurePreserving (fun ξ : ι → ℝ≥0 => fun c : A => refill (S c) x ξ)
      (Measure.infinitePi ν)
      (Measure.pi fun c : A => (Measure.infinitePi ν).map (refill (S c) x)) := by
  let f : (Σ c : A, S c) → ι := fun p => p.2
  have hf : Function.Injective f := by
    rintro ⟨c, i⟩ ⟨d, j⟩ hij
    change (i : ι) = (j : ι) at hij
    have hcd : c = d := by
      by_contra hne
      have h := hdisj c.property d.property (fun h => hne (Subtype.ext h))
      exact Set.disjoint_left.mp h i.property (hij.symm ▸ j.property)
    subst d
    exact congrArg (Sigma.mk c) (Subtype.ext hij)
  have hr := glue_measurePreserving_reindex ν f hf
  let g := MeasurableEquiv.piCurry (fun (c : A) (_ : S c) => ℝ≥0)
  have hg : MeasurePreserving g (Measure.infinitePi fun p => ν (f p))
      (Measure.pi fun c : A => Measure.infinitePi fun i : S c => ν i) := by
    refine ⟨g.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_piCurry (fun (c : A) (i : S c) => ν i)
  let extend (c : A) (z : S c → ℝ≥0) (i : ι) : ℝ≥0 := by
    classical
    exact if hi : i ∈ S c then z ⟨i, hi⟩ else x i
  have he (c : A) : Measurable (extend c) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ S c
    · simpa only [extend, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : S c) :
        Measurable (fun z : S c → ℝ≥0 => z ⟨i, hi⟩))
    · simpa only [extend, dite_eq_right hi] using (measurable_const :
        Measurable (fun _ : S c → ℝ≥0 => x i))
  have he_apply (c : A) (ξ : ι → ℝ≥0) :
      extend c ((S c).domRestrict ξ) = refill (S c) x ξ := by
    funext i
    by_cases hi : i ∈ S c
    · rw [refill_apply_of_mem _ _ hi]
      simp only [extend, dite_eq_left hi, Set.domRestrict_apply]
    · rw [refill_apply_of_notMem _ _ hi]
      simp only [extend, dite_eq_right hi]
  have hlaw (c : A) :
      (Measure.infinitePi fun i : S c => ν i).map (extend c) =
        (Measure.infinitePi ν).map (refill (S c) x) := by
    rw [← Measure.infinitePi_map_restrict' ν, Measure.map_map (he c)
      (Measurable.of_eval fun i => measurable_pi_apply (i : ι))]
    exact congrArg (fun f => (Measure.infinitePi ν).map f) (funext (he_apply c))
  have hm : MeasurePreserving (fun z c => extend c (z c))
      (Measure.pi fun c : A => Measure.infinitePi fun i : S c => ν i)
      (Measure.pi fun c : A => (Measure.infinitePi ν).map (refill (S c) x)) := by
    refine ⟨Measurable.of_eval fun c => (he c).comp (measurable_pi_apply c), ?_⟩
    rw [Measure.pi_map_pi fun c => (he c).aemeasurable]
    simp only [hlaw]
  have hpoint : (fun z c => extend c (z c)) ∘ (g ∘ (fun ξ i => ξ (f i))) =
      fun (ξ : ι → ℝ≥0) (c : A) => refill (S c) x ξ := by
    funext ξ c
    exact he_apply c ξ
  rw [← hpoint]
  exact hm.comp (hg.comp hr)

private noncomputable def glueJoin (A : Finset κ) (S : κ → Set ι)
    (x : ι → ℝ≥0) (z : A → ι → ℝ≥0) (i : ι) : ℝ≥0 := by
  classical
  exact if h : ∃ c : A, i ∈ S c then z h.choose i else x i

private theorem glue_join_of_mem (A : Finset κ) (S : κ → Set ι)
    (hdisj : (A : Set κ).PairwiseDisjoint S) (x : ι → ℝ≥0) (z : A → ι → ℝ≥0)
    (c : A) {i : ι} (hi : i ∈ S c) : glueJoin A S x z i = z c i := by
  classical
  have h : ∃ d : A, i ∈ S d := ⟨c, hi⟩
  have hc : h.choose = c := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj h.choose.property c.property (fun h => hne (Subtype.ext h)))
      h.choose_spec hi
  simp only [glueJoin, dite_eq_left h, hc]

private theorem glue_join_of_notMem (A : Finset κ) (S : κ → Set ι)
    (x : ι → ℝ≥0) (z : A → ι → ℝ≥0) {i : ι} (hi : i ∉ ⋃ c ∈ A, S c) :
    glueJoin A S x z i = x i := by
  classical
  have h : ¬ ∃ c : A, i ∈ S c := fun ⟨c, hc⟩ => hi (mem_iUnion₂.mpr ⟨c, c.property, hc⟩)
  simp only [glueJoin, dite_eq_right h]

private theorem glue_measurable_join {α : Type*} [MeasurableSpace α] (A : Finset κ) (S : κ → Set ι)
    {x : α → ι → ℝ≥0} {z : α → A → ι → ℝ≥0} (hx : Measurable x)
    (hz : ∀ c, Measurable (fun q => z q c)) :
    Measurable (fun q => glueJoin A S (x q) (z q)) := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : ∃ c : A, i ∈ S c
  · simpa only [glueJoin, dite_eq_left h] using (hz h.choose).eval (a := i)
  · simpa only [glueJoin, dite_eq_right h] using hx.eval (a := i)

/-- Gluing disjoint local changes multiplies density bounds and retains the fresh stream
of each candidate across all list choices. -/
theorem exists_localChange_glue {ι κ : Type*} [Encodable κ] {ν : ι → Measure ℝ≥0}
    [∀ i, IsProbabilityMeasure (ν i)] (A : Finset κ) (S : κ → Set ι) (C : κ → ℝ≥0∞)
    (T : ∀ c, LocalChange ν (S c) (C c)) (hdisj : (A : Set κ).PairwiseDisjoint S)
    (hread : ∀ c ∈ A, (T c).ReadsOutside (S c)ᶜ) :
    ∃ G : LocalChange ν (⋃ c ∈ A, S c) (∏ c ∈ A, C c),
      (∀ q, ∀ c ∈ A, ∀ i ∈ S c, G.toFun q i = (T c).toFun (q.1, freshSlice (Encodable.encode c) q.2)
      i) ∧
      G.ReadsOutside (⋃ c ∈ A, S c)ᶜ ∧
      ((∀ c ∈ A, (T c).IsDecreasing) → G.IsDecreasing) := by
  classical
  let U := ⋃ c ∈ A, S c
  let slice (u : Fresh) (c : A) := freshSlice (Encodable.encode (c : κ)) u
  let F (q : (ι → ℝ≥0) × Fresh) :=
    glueJoin A S q.1 (fun c => (T c).toFun (q.1, slice q.2 c))
  have hs : Measurable slice := (measurePreserving_freshSlice_pi A).measurable
  have hF : Measurable F :=
    glue_measurable_join A S measurable_fst fun c =>
      (T c).measurable_toFun.comp (measurable_fst.prodMk ((hs.comp measurable_snd).eval))
  have hmem (q) (c : A) {i : ι} (hi : i ∈ S c) :
      F q i = (T c).toFun (q.1, slice q.2 c) i :=
    glue_join_of_mem A S hdisj _ _ c hi
  have hout (q) {i : ι} (hi : i ∉ U) : F q i = q.1 i :=
    glue_join_of_notMem A S _ _ hi
  have hcond (x : ι → ℝ≥0) :
      ((Measure.infinitePi ν).prod freshLaw).map (fun q => F (refill U x q.1, q.2)) ≤
        (∏ c ∈ A, C c) • (Measure.infinitePi ν).map (refill U x) := by
    let P := Measure.infinitePi ν
    let ρ (c : A) := P.map (refill (S c) x)
    let B (c : A) := (ρ c).prod freshLaw
    let μ (c : A) := (B c).map (T c).toFun
    let J := glueJoin A S x
    let r (ξ : ι → ℝ≥0) (c : A) := refill (S c) x ξ
    let b (q : (ι → ℝ≥0) × Fresh) (c : A) := (r q.1 c, slice q.2 c)
    have hJ : Measurable J :=
      glue_measurable_join A S measurable_const (fun c => measurable_pi_apply c)
    have hr : MeasurePreserving r P (Measure.pi ρ) :=
      glue_measurePreserving_refill_pi A S hdisj x
    let (c : A) : IsProbabilityMeasure (ρ c) :=
      by dsimp [ρ, P]; infer_instance
    let (c : A) : IsProbabilityMeasure (B c) := by dsimp [B]; infer_instance
    let (c : A) : IsProbabilityMeasure (μ c) :=
      by dsimp [μ]; infer_instance
    have hb : MeasurePreserving b (P.prod freshLaw) (Measure.pi B) :=
      ((measurePreserving_arrowProdEquivProdArrow (ι → ℝ≥0) Fresh A ρ
          (fun _ => freshLaw)).symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)).comp
        (hr.prod (measurePreserving_freshSlice_pi A))
    -- Each candidate sees the same weights on its support after either refill.
    have hpoint : (fun q => F (refill U x q.1, q.2)) =
        (J ∘ (fun (z : A → (ι → ℝ≥0) × Fresh) (c : A) => (T c).toFun (z c))) ∘ b := by
      funext q i
      by_cases hi : i ∈ U
      · obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp hi
        rw [hmem _ ⟨c, hc⟩ hci]
        change _ = glueJoin A S x (fun d => (T d).toFun (b q d)) i
        rw [glue_join_of_mem A S hdisj _ _ ⟨c, hc⟩ hci]
        refine hread c hc (refill U x q.1, slice q.2 ⟨c, hc⟩) (b q ⟨c, hc⟩) rfl
          (fun j hj => ?_) i hci
        have hj' : j ∈ S c := by simpa only [Set.mem_compl_iff, not_not] using hj
        have hju : j ∈ U := mem_iUnion₂.mpr ⟨c, hc, hj'⟩
        exact (refill_apply_of_mem _ _ hju).trans (refill_apply_of_mem _ _ hj').symm
      · rw [hout _ hi]
        change refill U x q.1 i = _
        rw [refill_apply_of_notMem _ _ hi]
        change x i = glueJoin A S x (fun d => (T d).toFun (b q d)) i
        exact (glue_join_of_notMem A S x _ hi).symm
    have href : J ∘ r = refill U x := by
      funext ξ i
      by_cases hi : i ∈ U
      · obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp hi
        change glueJoin A S x (r ξ) i = _
        rw [glue_join_of_mem A S hdisj _ _ ⟨c, hc⟩ hci, refill_apply_of_mem _ _ hi]
        exact refill_apply_of_mem _ _ hci
      · exact (glue_join_of_notMem A S x _ hi).trans (refill_apply_of_notMem _ _ hi).symm
    have hμ (c : A) : μ c ≤ C c • ρ c := by
      have hm := MeasurePreserving.id freshLaw
      change ((P.map (refill (S c) x)).prod freshLaw).map (T c).toFun ≤ _
      rw [← hm.map_eq, Measure.map_prod_map _ _ (glue_measurable_refill (S c) x) hm.measurable,
        Measure.map_map (T c).measurable_toFun
          ((glue_measurable_refill (S c) x).prodMap hm.measurable)]
      exact (T c).cond_map_le x
    have hm : Measurable (fun (z : A → (ι → ℝ≥0) × Fresh) (c : A) => (T c).toFun (z c)) :=
      Measurable.of_eval fun c => (T c).measurable_toFun.comp (measurable_pi_apply c)
    have hproduct : (P.prod freshLaw).map (fun q => F (refill U x q.1, q.2)) =
        (Measure.pi μ).map J := by
      rw [hpoint, ← Measure.map_map (hJ.comp hm) hb.measurable, hb.map_eq,
        ← Measure.map_map hJ hm, Measure.pi_map_pi (μ := B) fun c => (T
        c).measurable_toFun.aemeasurable]
    rw [hproduct]
    calc
      _ ≤ ((∏ c : A, C c) • Measure.pi ρ).map J :=
        Measure.map_mono (glue_pi_le_smul_pi μ ρ (fun c => C c) hμ) hJ
      _ = _ := by
        rw [Measure.map_smul _ hJ.aemeasurable, ← hr.map_eq,
          Measure.map_map hJ hr.measurable, href, Finset.prod_coe_sort]
  refine ⟨⟨F, hF, fun q i hi => hout q hi, hcond⟩, fun q c hc i hi => hmem q ⟨c, hc⟩ hi, ?_, ?_⟩
  · intro q q' hu hw i hi
    change F q i = F q' i
    obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp hi
    rw [hmem q ⟨c, hc⟩ hci, hmem q' ⟨c, hc⟩ hci]
    refine hread c hc _ _ (congrArg (fun u => slice u ⟨c, hc⟩) hu) (fun j hj => ?_) i hci
    exact hw j (by
      have hj' : j ∈ S c := by simpa only [Set.mem_compl_iff, not_not] using hj
      simpa only [Set.mem_compl_iff, not_not] using (mem_iUnion₂.mpr ⟨c, hc, hj'⟩ : j ∈ U))
  · intro hd q i
    change F q i ≤ q.1 i
    by_cases hi : i ∈ U
    · obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp hi
      rw [hmem q ⟨c, hc⟩ hci]
      exact hd c hc (q.1, slice q.2 ⟨c, hc⟩) i
    · rw [hout q hi]

end FPPCurvature
