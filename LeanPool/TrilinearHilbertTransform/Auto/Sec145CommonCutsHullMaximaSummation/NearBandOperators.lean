/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec145CommonCutsHullMaximaSummation.StackDensities

/-!
# Near-band operators on the main columns

The transfer operators, restriction identities, and scalar bounds used in the near-band estimate.
-/

@[expose] public section

section
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-- The real form of the extended-norm conclusion of `near_band_positions`. -/
theorem near_real {M ι : Type*} (Ms : Finset M) (U : M → Finset ι) (L : ι → ℝ)
    (hL : ∀ i, 0 ≤ L i) (v : M → ι → ℂ) {X Y₁ Y₂ R : ℝ} (hX : 0 ≤ X) (hY₁ : 0 ≤ Y₁)
    (hY₂ : 0 ≤ Y₂) (hR : 0 ≤ R)
    (h : 7 * ∑ m ∈ Ms, ∑ i ∈ U m, ‖(L i : ℂ) * v m i‖ₑ ≤
      8 * ENNReal.ofReal X * ((ENNReal.ofReal Y₁ * ENNReal.ofReal Y₂) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal R)) :
    ∑ m ∈ Ms, ∑ i ∈ U m, L i * ‖v m i‖ ≤ 8 / 7 * X * Real.sqrt (Y₁ * Y₂) * R := by
  have e1 : ∀ m i, ‖(L i : ℂ) * v m i‖ₑ = ENNReal.ofReal (L i * ‖v m i‖) := fun m i => by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hL i)]
  have hs0 : ∀ m, 0 ≤ ∑ i ∈ U m, L i * ‖v m i‖ := fun m =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hL i) (norm_nonneg _)
  have e2 : ∑ m ∈ Ms, ∑ i ∈ U m, ‖(L i : ℂ) * v m i‖ₑ =
      ENNReal.ofReal (∑ m ∈ Ms, ∑ i ∈ U m, L i * ‖v m i‖) := by
    simp_rw [e1]
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hs0 m]
    exact Finset.sum_congr rfl fun m _ =>
      (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hL i) (norm_nonneg _)).symm
  have e3 : (ENNReal.ofReal Y₁ * ENNReal.ofReal Y₂) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (Y₁ * Y₂)) := by
    rw [← ENNReal.ofReal_mul hY₁, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hY₁ hY₂)
      (by norm_num), Real.sqrt_eq_rpow]
  rw [e2, e3, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have : 0 ≤ ∑ m ∈ Ms, ∑ i ∈ U m, L i * ‖v m i‖ := Finset.sum_nonneg fun m _ => hs0 m
  nlinarith [Real.sqrt_nonneg (Y₁ * Y₂)]

/-! ## Near bands on the main columns (blueprint lines 2426-2443) -/

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ' : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ' c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

/-- The cell form on the main columns sees only the restrictions of its inputs to the cell. -/
theorem Λc_congr_restrictM (I : ℤ × ℤ) {x y : Fin 4 → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)}
    (h : ∀ l, columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2) (x l) =
      columnL2Restriction (dyadicGridCell A.G I.1 I.2)
        (dyadicGridCell_measurable A.G I.1 I.2) (y l)) :
    fp.Λc I x = fp.Λc I y := by
  by_cases hI : I ∈ A.cells
  · rw [fp.Λc_apply hI, fp.Λc_apply hI]
    refine localProgressionForm_congr_cell (A.adm I hI) fun l => ?_
    have hm := dyadicGridCell_measurable A.G I.1 I.2
    have hx := columnL2Indicator_coeFn _ hm (x l)
    have hy := columnL2Indicator_coeFn _ hm (y l)
    have he : (columnL2Indicator _ hm (x l) : ℝ → ColumnHilbert (bf.Lab ⊕ Fin fp.Mc)) =ᵐ[volume]
        (columnL2Indicator _ hm (y l) : ℝ → ColumnHilbert (bf.Lab ⊕ Fin fp.Mc)) := by
      have := congrArg (fun z : ColumnL2 (bf.Lab ⊕ Fin fp.Mc) => (z : ℝ → ColumnHilbert (bf.Lab ⊕
          Fin fp.Mc)))
        (h l)
      exact Filter.EventuallyEq.of_eq this
    filter_upwards [hx, hy, he] with z h1 h2 h3 hz
    rw [h1, h2, Set.indicator_of_mem hz, Set.indicator_of_mem hz] at h3
    unfold augPhys
    rw [h3]
  · unfold FamParams.Λc
    simp [hI]

open Classical in
/-- Blueprint lines 2400-2411 and 2423 at one use, on the main columns: if the restrictions of the
two varying sides to the use are the sums of the selected components of their active
configurations, the cell form is the sum over the pairs of active configurations of the forms of
the glued stacks. -/
theorem Λc_stacks_expandM {I : ℤ × ℤ} {a b : Fin 4} (hab : a ≠ b) (x : Fin 4 → ColumnL2 (bf.Lab ⊕
    Fin fp.Mc))
    (va vb : ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) {Ka Kb : Type*} (Sa : Finset Ka) (Sb : Finset Kb)
    (fa : Ka → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) (fb : Kb → ColumnL2 (bf.Lab ⊕ Fin fp.Mc))
    (ga : Ka → Kb → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) (gb : Ka → Kb → ColumnL2 (bf.Lab ⊕ Fin fp.Mc))
    (hga : ∀ k ∈ Sa, ∀ k' ∈ Sb, columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2) (ga k k') = columnL2Restriction
        (dyadicGridCell A.G I.1 I.2) (dyadicGridCell_measurable A.G I.1 I.2) (fa k))
    (hgb : ∀ k ∈ Sa, ∀ k' ∈ Sb, columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2) (gb k k') = columnL2Restriction
        (dyadicGridCell A.G I.1 I.2) (dyadicGridCell_measurable A.G I.1 I.2) (fb k'))
    (hva : columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2) va = ∑ k ∈ Sa, columnL2Restriction
        (dyadicGridCell A.G I.1 I.2) (dyadicGridCell_measurable A.G I.1 I.2) (fa k))
    (hvb : columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2) vb = ∑ k ∈ Sb, columnL2Restriction
        (dyadicGridCell A.G I.1 I.2) (dyadicGridCell_measurable A.G I.1 I.2) (fb k)) :
    fp.Λc I (Function.update (Function.update x a va) b vb) =
      ∑ ka ∈ Sa, ∑ kb ∈ Sb,
        fp.Λc I (Function.update (Function.update x a (ga ka kb)) b (gb ka kb)) := by
  set rI := columnL2Restriction (V := bf.Lab ⊕ Fin fp.Mc) (dyadicGridCell A.G I.1 I.2)
    (dyadicGridCell_measurable A.G I.1 I.2)
  have hidem : ∀ y, rI (rI y) = rI y := fun y => by
    rw [← ContinuousLinearMap.comp_apply, columnL2Restriction_idem]
  have e1 : fp.Λc I (Function.update (Function.update x a va) b vb) =
      fp.Λc I (Function.update (Function.update x a (∑ k ∈ Sa, rI (fa k))) b
        (∑ k ∈ Sb, rI (fb k))) := by
    refine fp.Λc_congr_restrictM I fun l => ?_
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [hvb, map_sum]; exact Finset.sum_congr rfl fun k _ => (hidem _).symm
    · rw [hva, map_sum]; exact Finset.sum_congr rfl fun k _ => (hidem _).symm
    · rfl
  rw [e1, multilinear_update_two_finsum _ hab]
  refine Finset.sum_congr rfl fun ka hka => Finset.sum_congr rfl fun kb hkb => ?_
  refine fp.Λc_congr_restrictM I fun l => ?_
  simp only [Function.update_apply]
  split_ifs with h1 h2
  · rw [hidem, hgb ka hka kb hkb]
  · rw [hidem, hga ka hka kb hkb]
  · rfl

end ActiveSetup.BasicFamilies.FamParams

namespace ActiveSetup
variable {κ' : LocalKernelClass} {c₀ : ℕ} (A : ActiveSetup κ' c₀)

open Classical in
/-- The maximal cells of the hull of a family of active cells are cells of the family (blueprint
line 2426: "its maximal cells are disjoint roots"). -/
theorem useHull_max_sub {U : Finset (ℤ × ℤ)} (hU : U ⊆ A.cells) :
    maximalDyadicCells A.G (A.useHull U) ⊆ U := by
  intro c hc
  obtain ⟨hcH, hmax⟩ := Finset.mem_filter.mp hc
  obtain ⟨-, c', -, r, hr, -, hcr⟩ := Finset.mem_filter.mp hcH
  have hrc := hmax r (A.mem_useHull hU hr) hcr
  have he : c = r := dyadicGridCell_injective A.G (le_antisymm hcr hrc)
  exact he ▸ hr

end ActiveSetup

/-- The physical parts of a triple slot update. -/
theorem augPhys_update3V {V : Type*} [Fintype V] (F : Fin 4 → ColumnL2 V) (a b c : Fin 4)
    (xa xb xc : ColumnL2 V) :
    (fun l => augPhys (Function.update (Function.update (Function.update F a xa) b xb) c xc l)) =
      Function.update (Function.update (Function.update (fun l => augPhys (F l)) a (augPhys xa))
        b (augPhys xb)) c (augPhys xc) := by
  funext l
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-! ## Global transfer steps on the main columns (blueprint lines 2386-2391) -/

namespace ActiveSetup.BasicFamilies
variable {κ : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ c₀} (bf : A.BasicFamilies)

open Classical in
/-- On an active cell every main column of a relevant label lies in the range of the relabeling
of the relevant labels. -/
theorem mainCol_mem_range (l : Fin 4) (Mc : ℕ) (s : List (CatCol bf.Vtx)) {I : ℤ × ℤ}
    {x : bf.Lab ⊕ Fin Mc} (hx : bf.Relevant s x)
    (hmem : MemLp ((dyadicGridCell A.G I.1 I.2).indicator (privateColumnValue
      (mainScalar Mc (bf.origCols l) s) (mainWeight Mc (bf.origCols l)) x)) 2 volume)
    (hmeas : Measurable (mainScalar Mc (bf.origCols l) s x)) :
    mainCol A.G Mc (bf.origCols l) s I x ∈
      LinearMap.range (colRelabel (bf.rv Mc s)).toLinearMap := by
  set! φR : bf.RLab Mc s → ℝ → ℂ := fun w => mainScalar Mc (bf.origCols l) s w.val
  set! εR : bf.RLab Mc s → ℝ := fun w => mainWeight Mc (bf.origCols l) w.val
  have hmR : MemLp ((dyadicGridCell A.G I.1 I.2).indicator
      (privateColumnValue φR εR ⟨x, hx⟩)) 2 volume := by
    refine hmem.of_le ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact ((privateColumnValue_measurable φR εR ⟨x, hx⟩ hmeas).indicator
        (dyadicGridCell_measurable A.G I.1 I.2)).aestronglyMeasurable
    · have key : relabelCLM (bf.rv Mc s) (privateColumnValue φR εR ⟨x, hx⟩ y) =
          privateColumnValue (mainScalar Mc (bf.origCols l) s) (mainWeight Mc (bf.origCols l))
            x y :=
        relabelCLM_privateColumnValue (f := bf.rv Mc s) (φ := φR) (ε := εR)
          (φ' := mainScalar Mc (bf.origCols l) s) (ε' := mainWeight Mc (bf.origCols l))
          (v := ⟨x, hx⟩) rfl rfl y
      by_cases hy : y ∈ dyadicGridCell A.G I.1 I.2
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← norm_relabelCLM
          (bf.rv_injective Mc s), key]
      · simp [Set.indicator_of_notMem hy]
  refine ⟨wColumn (dyadicGridCell A.G I.1 I.2) φR εR ⟨x, hx⟩, ?_⟩
  exact colRelabel_wColumn (f := bf.rv Mc s) rfl rfl hmR hmem

open Classical in
/-- On an active cell the main range of a slot lies in the range of the relabeling of the relevant
labels of its catalog. -/
theorem mainRange_le_range (l : Fin 4) (Mc : ℕ) (s : List (CatCol bf.Vtx)) {I : ℤ × ℤ}
    (hI : I ∈ A.cells) (r : ℕ) (M : bf.Vtx → Prop) :
    mainRange A.G Mc (bf.origCols l) s I r M ≤
      LinearMap.range (colRelabel (bf.rv Mc s)).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro z (⟨v, hv, -, rfl⟩ | ⟨n, hn, -, -, -, rfl⟩)
  · have hocc : bf.occAvail I v := hv.2
    exact bf.mainCol_mem_range l Mc s (x := Sum.inl v) ⟨I, hI, hocc⟩
      (bf.origCol_memLp l s hocc) ((bf.P v.1 v.2.1).Ψ.D.scalar_measurable v.2.2)
  · refine bf.mainCol_mem_range l Mc s (x := Sum.inr n) hn ?_ (catAtom_measurable s n)
    exact wColumn_memLp (dyadicGridCell_measurable A.G I.1 I.2)
      (by rw [dyadicGridCell_volume]; exact ENNReal.ofReal_lt_top) _ (catAtom_measurable s n)
      (C := 1) fun y _ => catAtom_bound s n y

open Classical in
/-- On an active cell the main projection does not see the complement of the range of the
relabeling: `Q = Q ∘ (C C^*)`. -/
theorem mainProj_relabel_range (l : Fin 4) (Mc : ℕ) (s : List (CatCol bf.Vtx)) {I : ℤ × ℤ}
    (hI : I ∈ A.cells) (r : ℕ) (M : bf.Vtx → Prop) (z : ColumnL2 (bf.Lab ⊕ Fin Mc)) :
    mainProj A.G Mc (bf.origCols l) s I r M
        (colRelabel (bf.rv Mc s) (ContinuousLinearMap.adjoint (colRelabel (bf.rv Mc s)) z)) =
      mainProj A.G Mc (bf.origCols l) s I r M z := by
  set C := colRelabel (bf.rv Mc s)
  set! K := mainRange A.G Mc (bf.origCols l) s I r M
  have horth : z - C (ContinuousLinearMap.adjoint C z) ∈ Kᗮ := by
    refine (Submodule.orthogonal_le (bf.mainRange_le_range l Mc s hI r M))
      ((Submodule.mem_orthogonal _ _).mpr ?_)
    rintro u ⟨w, rfl⟩
    change inner ℂ (C w) (z - C (ContinuousLinearMap.adjoint C z)) = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_right, colRelabel_adjoint_apply_relabel
        (bf.rv_injective Mc s), sub_self]
  have h0 : mainProj A.G Mc (bf.origCols l) s I r M (z - C (ContinuousLinearMap.adjoint C z)) =
      0 := by
    unfold mainProj
    exact (Submodule.starProjection_apply_eq_zero_iff K).mpr horth
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

end ActiveSetup.BasicFamilies

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

open Classical in
/-- On an active cell of the depth, the conjugated global projection with the inherited mask of a
main mask is intertwined with the cell main projection by the restriction to the cell (on all
inputs). -/
theorem gProjC_restrict (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s) (r : ℕ)
    (M : ℤ × ℤ → bf.Vtx → Prop)
    (hM : ∀ c ∈ A.cells, ∀ d ∈ A.cells, dyadicGridCell A.G c.1 c.2 ⊆ dyadicGridCell A.G d.1 d.2 →
      ∀ x, M d x → M c x) {I : ℤ × ℤ} (hI : I ∈ A.cells) :
    (columnL2Restriction (dyadicGridCell A.G I.1 I.2) (dyadicGridCell_measurable A.G I.1 I.2)).comp
        (fp.gProjC s mb (bf.mainMaskT l fp.Mc s mb r M hM) I.1) =
      (mainProj A.G fp.Mc (bf.origCols l) s I r (M I)).comp
        (columnL2Restriction (dyadicGridCell A.G I.1 I.2)
          (dyadicGridCell_measurable A.G I.1 I.2)) := by
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [ContinuousLinearMap.comp_apply]
  unfold gProjC
  simp only [ContinuousLinearMap.comp_apply]
  rw [bf.proj_bridge l fp.Mc s mb r M hM hI, ← colRelabel_restrict,
    ← colRelabel_adjoint_restrict, bf.mainProj_relabel_range l fp.Mc s hI]

end ActiveSetup.BasicFamilies.FamParams

/-! ## Near band forms on the main columns (blueprint lines 2386-2394) -/

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ' : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ' c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

/-- The cell form on the main columns is bounded by the normalized sizes of its inputs. -/
theorem norm_Λc_leM (I : ℤ × ℤ) (x : Fin 4 → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) :
    ‖fp.Λc I x‖ ≤ localFormUniformConstant κ' *
      ∏ l, (‖x l‖ / Real.sqrt (dyadicGridLength A.G I.1)) := by
  have hC := localFormUniformConstant_nonneg κ'
  have hP : 0 ≤ ∏ l, (‖x l‖ / Real.sqrt (dyadicGridLength A.G I.1)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  by_cases hI : I ∈ A.cells
  · rw [fp.Λc_of_mem hI, cellForm_apply]
    have h := admissibleLocalForm_le_localLp (dyadicGridLength_pos A.G I.1) (q := 2) le_rfl
      (A.adm I hI) (fun l => augPhys (x l)) (fun l => columnPhys_measurable (x l))
    rw [show ENNReal.ofReal 2 = 2 by norm_num] at h
    have h2 : ∏ l, eLpNorm (augPhys (x l)) 2
        (normalizedIntervalMeasure (dyadicGridLeft A.G I.1 I.2) (dyadicGridLength A.G I.1)) ≤
        ENNReal.ofReal (∏ l, (‖x l‖ / Real.sqrt (dyadicGridLength A.G I.1))) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
      exact Finset.prod_le_prod fun l _ => augPhys_normalized_le A.G I (x l)
    have h3 := h.trans (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul hC, ← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  · unfold FamParams.Λc
    simp only [hI, ↓reduceDIte, zero_apply, norm_zero]
    positivity

/-- The cell form of four slot values is bounded by the normalized sizes of their restrictions to
the cell. -/
theorem norm_Λc_le_restrictM (I : ℤ × ℤ) (x : Fin 4 → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) :
    ‖fp.Λc I x‖ ≤ localFormUniformConstant κ' *
      ∏ l, (‖columnL2Restriction (dyadicGridCell A.G I.1 I.2)
        (dyadicGridCell_measurable A.G I.1 I.2) (x l)‖ / Real.sqrt (dyadicGridLength A.G I.1)) := by
  rw [fp.Λc_congr_restrictM I (y := fun l => columnL2Restriction (dyadicGridCell A.G I.1 I.2)
    (dyadicGridCell_measurable A.G I.1 I.2) (x l)) fun l => by
      rw [← ContinuousLinearMap.comp_apply, columnL2Restriction_idem]]
  exact fp.norm_Λc_leM I _

/-- Blueprint lines 2386-2394 at one use: a band sum of the cell form with the paired bands
`X_p, Y_p` in two slots and single values `W, F` in the other two is bounded by the product of the
normalized sizes of `F`, `W` and the band families. -/
theorem band_sum_leM (I : ℤ × ℤ) {a b e f : Fin 4} (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f)
    (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f) (x : Fin 4 → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) {β :
        Type*}
    (u : Finset β) (X Y : β → ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) (W F : ColumnL2 (bf.Lab ⊕ Fin fp.Mc)) :
    ‖∑ p ∈ u, fp.Λc I (Function.update (Function.update (Function.update
        (Function.update x f F) a (X p)) b W) e (Y p))‖ ≤
      localFormUniformConstant κ' * ((‖columnL2Restriction (dyadicGridCell A.G I.1 I.2)
        (dyadicGridCell_measurable A.G I.1 I.2) F‖ / Real.sqrt (dyadicGridLength A.G I.1)) *
        (‖columnL2Restriction (dyadicGridCell A.G I.1 I.2)
          (dyadicGridCell_measurable A.G I.1 I.2) W‖ / Real.sqrt (dyadicGridLength A.G I.1)) *
        (Real.sqrt (∑ p ∈ u, ‖columnL2Restriction (dyadicGridCell A.G I.1 I.2)
          (dyadicGridCell_measurable A.G I.1 I.2) (X p)‖ ^ 2) /
            Real.sqrt (dyadicGridLength A.G I.1)) *
        (Real.sqrt (∑ p ∈ u, ‖columnL2Restriction (dyadicGridCell A.G I.1 I.2)
          (dyadicGridCell_measurable A.G I.1 I.2) (Y p)‖ ^ 2) /
            Real.sqrt (dyadicGridLength A.G I.1))) := by
  set! rI := columnL2Restriction (V := bf.Lab ⊕ Fin fp.Mc) (dyadicGridCell A.G I.1 I.2)
    (dyadicGridCell_measurable A.G I.1 I.2)
  set! s := Real.sqrt (dyadicGridLength A.G I.1)
  have hs : 0 < s := Real.sqrt_pos.mpr (dyadicGridLength_pos A.G I.1)
  have hC := localFormUniformConstant_nonneg κ'
  have hterm : ∀ p, ‖fp.Λc I (Function.update (Function.update (Function.update
      (Function.update x f F) a (X p)) b W) e (Y p))‖ ≤
      localFormUniformConstant κ' * ((‖rI F‖ / s) * (‖rI W‖ / s) *
        ((‖rI (X p)‖ / s) * (‖rI (Y p)‖ / s))) := by
    intro p
    refine (fp.norm_Λc_le_restrictM I _).trans (le_of_eq ?_)
    rw [prod_fin4_distinct hab hae haf hbe hbf hef]
    simp only [Function.update_self, Function.update_of_ne hae, Function.update_of_ne hab,
      Function.update_of_ne hbe, Function.update_of_ne hef.symm, Function.update_of_ne hbf.symm,
      Function.update_of_ne haf.symm]
    ring
  have h := sum_mul_le_sqrt_mul_sqrt u (fun p => ‖rI (X p)‖) (fun p => ‖rI (Y p)‖)
  have hFW : 0 ≤ ‖rI F‖ / s * (‖rI W‖ / s) := by positivity
  calc ‖∑ p ∈ u, fp.Λc I (Function.update (Function.update (Function.update
        (Function.update x f F) a (X p)) b W) e (Y p))‖
      ≤ ∑ p ∈ u, localFormUniformConstant κ' * ((‖rI F‖ / s) * (‖rI W‖ / s) *
          ((‖rI (X p)‖ / s) * (‖rI (Y p)‖ / s))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hterm p)
    _ = localFormUniformConstant κ' * ((‖rI F‖ / s) * (‖rI W‖ / s) *
          ((∑ p ∈ u, ‖rI (X p)‖ * ‖rI (Y p)‖) / (s * s))) := by
        rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ localFormUniformConstant κ' * ((‖rI F‖ / s) * (‖rI W‖ / s) *
          ((Real.sqrt (∑ p ∈ u, ‖rI (X p)‖ ^ 2) * Real.sqrt (∑ p ∈ u, ‖rI (Y p)‖ ^ 2)) /
            (s * s))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (mul_nonneg hs.le hs.le)) hFW) hC
    _ = _ := by ring

end ActiveSetup.BasicFamilies.FamParams

/-- A variation capacity is nonnegative (the empty family of intervals). -/
theorem ActiveSetup.VarCap.nonneg {κ' : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ' c₀}
    {γ V : Type*} [Fintype V] {Gs : Finset γ} {Z : γ → ℤ → ColumnL2 V} {ok : γ → ℤ × ℤ → Prop}
    {B : ℝ} (h : A.VarCap Gs Z ok B) : 0 ≤ B := by
  have := h (ι := Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun _ i => i.elim) (fun _ i => i.elim)
  simpa using this

/-- Blueprint line 2438 ("multiplying by the `O(P^{-1})` transfer coefficient"): for `P ≥ 1`, a
banded energy at most `(P + 2) Γ_a` and an untouched energy at most `Γ_b`, the coefficient `2/P`
times `(8/7) Z √(c E_a · c E_b)` is at most `4 Z c √(Γ_a Γ_b) / √P`. -/
theorem near_coeff_le {P Ea Eb Γa Γb Z c : ℝ} (hP : 1 ≤ P) (hEa0 : 0 ≤ Ea) (hEb0 : 0 ≤ Eb)
    (hEa : Ea ≤ (P + 2) * Γa) (hEb : Eb ≤ Γb) (hZ : 0 ≤ Z) (hc : 0 ≤ c) :
    2 / P * (8 / 7 * Z * Real.sqrt ((c * Ea) * (c * Eb))) ≤
      4 * Z * c * Real.sqrt (Γa * Γb) / Real.sqrt P := by
  have hP0 : 0 < P := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hΓa : 0 ≤ Γa := by nlinarith
  have hΓb : 0 ≤ Γb := hEb0.trans hEb
  have e1 : Real.sqrt ((c * Ea) * (c * Eb)) = c * Real.sqrt (Ea * Eb) := by
    rw [show (c * Ea) * (c * Eb) = c ^ 2 * (Ea * Eb) by ring, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc]
  have h2 : Real.sqrt (Ea * Eb) ≤ Real.sqrt (P + 2) * Real.sqrt (Γa * Γb) := by
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    calc Ea * Eb ≤ ((P + 2) * Γa) * Γb := mul_le_mul hEa hEb hEb0 (by positivity)
      _ = (P + 2) * (Γa * Γb) := by ring
  have h3 : 2 / P * (8 / 7 * Real.sqrt (P + 2)) ≤ 4 / Real.sqrt P := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hP0 hsP]
    have hs2 : Real.sqrt (P + 2) * Real.sqrt P ≤ 7 / 4 * P := by
      rw [← Real.sqrt_mul (by linarith)]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith only [hP]
    nlinarith only [hs2]
  rw [e1]
  have hS : 0 ≤ Real.sqrt (Γa * Γb) := Real.sqrt_nonneg _
  calc 2 / P * (8 / 7 * Z * (c * Real.sqrt (Ea * Eb)))
      ≤ 2 / P * (8 / 7 * Z * (c * (Real.sqrt (P + 2) * Real.sqrt (Γa * Γb)))) := by
        gcongr
    _ = (2 / P * (8 / 7 * Real.sqrt (P + 2))) * (Z * c * Real.sqrt (Γa * Γb)) := by ring
    _ ≤ 4 / Real.sqrt P * (Z * c * Real.sqrt (Γa * Γb)) := by
        gcongr
    _ = 4 * Z * c * Real.sqrt (Γa * Γb) / Real.sqrt P := by ring

end TrilinearHT.Auto

end
