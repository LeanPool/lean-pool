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

public import LeanPool.TrilinearHilbertTransform.Auto.Sec144FixedStacksTwoVaryingSides

/-!
# Column stack densities, restrictions, and hull sizes

The integral, phase, and restriction estimates for stacks of the main columns.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-- The physical part of a column has integrated square at most its square norm. -/
theorem lintegral_augPhys_sq_le {V : Type*} [Fintype V] (x : ColumnL2 V) :
    ∫⁻ y, ENNReal.ofReal (‖augPhys x y‖ ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [columnInput_norm_sq_integral, ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp x).integrable_norm_pow two_ne_zero)
    (Filter.Eventually.of_forall fun _ => by positivity)]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  unfold augPhys
  rw [EuclideanSpace.norm_eq]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun i => ‖(x : ℝ → ColumnHilbert V) y i‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ none))

/-! ## Stack densities, use hulls and outer stack energies (blueprint lines 2410-2430) -/

/-- A finite double sum of physical squares has integral at most the sum of the square norms. -/
theorem lintegral_augPhys_sum_le {V : Type*} [Fintype V] {ι β : Type*} (s : Finset ι)
    (u : Finset β) (X : ι → β → ColumnL2 V) :
    ∫⁻ y, ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖augPhys (X i p) y‖ ^ 2) ≤
      ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖X i p‖ ^ 2) := by
  have hm : ∀ i p, Measurable fun y => ENNReal.ofReal (‖augPhys (X i p) y‖ ^ 2) := fun i p =>
    ENNReal.measurable_ofReal.comp ((columnPhys_measurable (X i p)).norm.pow_const 2)
  calc ∫⁻ y, ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖augPhys (X i p) y‖ ^ 2)
      = ∫⁻ y, ∑ i ∈ s, ∑ p ∈ u, ENNReal.ofReal (‖augPhys (X i p) y‖ ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun p _ => by positivity]
        exact Finset.sum_congr rfl fun i _ =>
          ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity
    _ = ∑ i ∈ s, ∑ p ∈ u, ∫⁻ y, ENNReal.ofReal (‖augPhys (X i p) y‖ ^ 2) := by
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun p _ => hm i p]
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun p _ => hm i p
    _ ≤ ∑ i ∈ s, ∑ p ∈ u, ENNReal.ofReal (‖X i p‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => lintegral_augPhys_sq_le _
    _ = ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖X i p‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun p _ => by positivity]
        exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity).symm

/-- The square root of a finite double sum of physical squares, as a stack density. -/
noncomputable def stackDens {V : Type*} [Fintype V] {ι β : Type*} (s : Finset ι) (u : Finset β)
    (X : ι → β → ColumnL2 V) (y : ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ s, ∑ p ∈ u, ‖augPhys (X i p) y‖ ^ 2)

theorem stackDens_measurable {V : Type*} [Fintype V] {ι β : Type*} (s : Finset ι)
    (u : Finset β) (X : ι → β → ColumnL2 V) : Measurable (stackDens s u X) :=
  (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun p _ =>
    (columnPhys_measurable (X i p)).norm.pow_const 2).sqrt

theorem stackDens_enorm_sq {V : Type*} [Fintype V] {ι β : Type*} (s : Finset ι) (u : Finset β)
    (X : ι → β → ColumnL2 V) (y : ℝ) :
    ‖stackDens s u X y‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖augPhys (X i p) y‖ ^ 2) := by
  unfold stackDens
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow
    (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
      fun p _ => by positivity)]

theorem stackDens_eLpNorm_sq {V : Type*} [Fintype V] {ι β : Type*} (s : Finset ι)
    (u : Finset β) (X : ι → β → ColumnL2 V) :
    eLpNorm (stackDens s u X) 2 volume ^ (2 : ℕ) ≤
      ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖X i p‖ ^ 2) := by
  rw [← lintegral_enorm_sq_eq_eLpNorm_sq _ (stackDens_measurable s u X).aestronglyMeasurable]
  simp_rw [stackDens_enorm_sq]
  exact lintegral_augPhys_sum_le s u X

/-- The energy average of a physical square sum on a cell is finite. -/
theorem energyAverage_augPhys_ne_top {V : Type*} [Fintype V] (G : RealDyadicGrid) {ι β : Type*}
    (s : Finset ι) (u : Finset β) (X : ι → β → ColumnL2 V) (d : ℤ × ℤ) :
    dyadicEnergyAverage G (fun y => ENNReal.ofReal (∑ i ∈ s, ∑ p ∈ u, ‖augPhys (X i p) y‖ ^ 2))
      d ≠ ⊤ := by
  unfold dyadicEnergyAverage
  refine ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((setLIntegral_le_lintegral _ _).trans (lintegral_augPhys_sum_le s u X))) ?_
  exact (ENNReal.ofReal_pos.mpr (dyadicGridLength_pos G d.1)).ne'

namespace ActiveSetup
variable {κ' : LocalKernelClass} {c₀ : ℕ} (A : ActiveSetup κ' c₀)

open Classical in
/-- The hull of a family of use cells: the active cells between two of its cells. -/
noncomputable def useHull (U : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A.cells.filter fun d => ∃ c ∈ U, ∃ r ∈ U, dyadicGridCell A.G c.1 c.2 ⊆
    dyadicGridCell A.G d.1 d.2 ∧ dyadicGridCell A.G d.1 d.2 ⊆ dyadicGridCell A.G r.1 r.2

open Classical in
theorem useHull_sub (U : Finset (ℤ × ℤ)) : A.useHull U ⊆ A.cells := Finset.filter_subset _ _

open Classical in
theorem mem_useHull {U : Finset (ℤ × ℤ)} (hU : U ⊆ A.cells) {c : ℤ × ℤ} (hc : c ∈ U) :
    c ∈ A.useHull U :=
  Finset.mem_filter.mpr ⟨hU hc, c, hc, c, hc, subset_rfl, subset_rfl⟩

end ActiveSetup

/-- The unimodular phase undoing the argument of a complex number (zero at zero). -/
noncomputable def unPhase (z : ℂ) : ℂ := if z = 0 then 0 else conj z / (‖z‖ : ℂ)

theorem norm_unPhase_le (z : ℂ) : ‖unPhase z‖ ≤ 1 := by
  unfold unPhase
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr h)]

theorem unPhase_mul (z : ℂ) : unPhase z * z = (‖z‖ : ℂ) := by
  unfold unPhase
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
    ring

/-- A finite sum of moduli is the modulus of the sum with the undoing phases. -/
theorem sum_enorm_eq_unPhase {α : Type*} (s : Finset α) (x : α → ℂ) :
    ∑ i ∈ s, ‖x i‖ₑ = ‖∑ i ∈ s, unPhase (x i) * x i‖ₑ := by
  simp_rw [unPhase_mul]
  rw [← Complex.ofReal_sum, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun i _ => norm_nonneg _), ENNReal.ofReal_sum_of_nonneg
    fun i _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun i _ => (ofReal_norm _).symm

section DepthStacks
variable (G : RealDyadicGrid) {V : Type*} [Fintype V]

/-- The restriction to one cell of the restriction to a disjoint cell vanishes. -/
theorem restrict_restrict_disjoint {I J : ℤ × ℤ}
    (h : Disjoint (dyadicGridCell G I.1 I.2) (dyadicGridCell G J.1 J.2)) (x : ColumnL2 V) :
    columnL2Restriction (dyadicGridCell G I.1 I.2) (dyadicGridCell_measurable G I.1 I.2)
      (columnL2Restriction (dyadicGridCell G J.1 J.2) (dyadicGridCell_measurable G J.1 J.2) x) =
      0 := by
  have hn : ‖columnL2Restriction (dyadicGridCell G I.1 I.2)
      (dyadicGridCell_measurable G I.1 I.2) (columnL2Restriction (dyadicGridCell G J.1 J.2)
        (dyadicGridCell_measurable G J.1 J.2) x)‖ ^ 2 = 0 := by
    rw [columnL2Restriction_norm_sq]
    refine integral_eq_zero_of_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (dyadicGridCell_measurable G I.1 I.2)]
    filter_upwards [columnL2Indicator_coeFn _ (dyadicGridCell_measurable G J.1 J.2) x]
      with y hy hyI
    change ‖(columnL2Indicator (dyadicGridCell G J.1 J.2) (dyadicGridCell_measurable G J.1 J.2) x :
      ℝ → ColumnHilbert V) y‖ ^ 2 = 0
    rw [hy, Set.indicator_of_notMem (Set.disjoint_left.mp h hyI)]
    simp
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hn)

open Classical in
/-- On a cell of `U`, the depth stack at its selection is its local value, if the cells of one
selection are pairwise disjoint. -/
theorem depthStack_restrict (U : Finset (ℤ × ℤ)) (sel : ℤ × ℤ → ℕ)
    (hdis : ∀ I ∈ U, ∀ J ∈ U, sel I = sel J → I ≠ J →
      Disjoint (dyadicGridCell G I.1 I.2) (dyadicGridCell G J.1 J.2))
    (v : ℤ × ℤ → ColumnL2 V) {I : ℤ × ℤ} (hI : I ∈ U) :
    columnL2Restriction (dyadicGridCell G I.1 I.2) (dyadicGridCell_measurable G I.1 I.2)
        (depthStack G U sel v (sel I)) =
      columnL2Restriction (dyadicGridCell G I.1 I.2) (dyadicGridCell_measurable G I.1 I.2)
        (v I) := by
  unfold depthStack
  rw [map_sum, ← Finset.add_sum_erase (U.filter fun J => sel J = sel I) _
    (Finset.mem_filter.mpr ⟨hI, rfl⟩)]
  have hz : ∑ J ∈ (U.filter fun J => sel J = sel I).erase I,
      columnL2Restriction (dyadicGridCell G I.1 I.2) (dyadicGridCell_measurable G I.1 I.2)
        (columnL2Restriction (dyadicGridCell G J.1 J.2) (dyadicGridCell_measurable G J.1 J.2)
          (v J)) = 0 := by
    refine Finset.sum_eq_zero fun J hJ => ?_
    obtain ⟨hJI, hJf⟩ := Finset.mem_erase.mp hJ
    obtain ⟨hJU, hJs⟩ := Finset.mem_filter.mp hJf
    exact restrict_restrict_disjoint G (hdis I hI J hJU hJs.symm (Ne.symm hJI)) _
  rw [hz, add_zero, ← ContinuousLinearMap.comp_apply, columnL2Restriction_idem]

open Classical in
/-- The square norm of a depth stack is the sum of the square norms of the restricted local values
of its cells (disjoint supports). -/
theorem depthStack_norm_sq (U : Finset (ℤ × ℤ)) (sel : ℤ × ℤ → ℕ)
    (hdis : ∀ I ∈ U, ∀ J ∈ U, sel I = sel J → I ≠ J →
      Disjoint (dyadicGridCell G I.1 I.2) (dyadicGridCell G J.1 J.2))
    (v : ℤ × ℤ → ColumnL2 V) (m : ℕ) :
    ‖depthStack G U sel v m‖ ^ 2 = ∑ J ∈ U.filter (fun J => sel J = m),
      ‖columnL2Restriction (dyadicGridCell G J.1 J.2) (dyadicGridCell_measurable G J.1 J.2)
        (v J)‖ ^ 2 := by
  set T := U.filter fun J => sel J = m
  set w := depthStack G U sel v m
  have hTm : MeasurableSet (⋃ J ∈ T, dyadicGridCell G J.1 J.2) :=
    Finset.measurableSet_biUnion _ fun J _ => dyadicGridCell_measurable G J.1 J.2
  have hw : columnL2Restriction (⋃ J ∈ T, dyadicGridCell G J.1 J.2) hTm w = w := by
    simp only [w, depthStack, map_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [← ContinuousLinearMap.comp_apply, columnL2Restriction_comp_of_subset'
      (dyadicGridCell_measurable G J.1 J.2) hTm (Set.subset_biUnion_of_mem (u := fun J =>
        dyadicGridCell G J.1 J.2) hJ)]
  have hpair : Set.Pairwise (↑T)
      (Function.onFun Disjoint fun J : ℤ × ℤ => dyadicGridCell G J.1 J.2) := by
    intro I hI J hJ hIJ
    obtain ⟨hIU, hIs⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJU, hJs⟩ := Finset.mem_filter.mp hJ
    exact hdis I hIU J hJU (hIs.trans hJs.symm) hIJ
  rw [← hw, columnL2Restriction_norm_sq, integral_biUnion_finset T
    (fun J _ => dyadicGridCell_measurable G J.1 J.2) hpair
    (fun J _ => ((Lp.memLp w).integrable_norm_pow two_ne_zero).integrableOn)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [← columnL2Restriction_norm_sq _ (dyadicGridCell_measurable G J.1 J.2)]
  obtain ⟨hJU, hJs⟩ := Finset.mem_filter.mp hJ
  have h := depthStack_restrict G U sel hdis v hJU
  rw [hJs] at h
  rw [h]

end DepthStacks

/-- The energy average of a physical square sum on a cell is at most the restricted square norms
divided by the length. -/
theorem energyAverage_band_le (G : RealDyadicGrid) {V : Type*} [Fintype V] {β : Type*}
    (u : Finset β) (Y : β → ColumnL2 V) (d : ℤ × ℤ) :
    dyadicEnergyAverage G (fun r => ENNReal.ofReal (∑ p ∈ u, ‖augPhys (Y p) r‖ ^ 2)) d ≤
      ENNReal.ofReal ((∑ p ∈ u, ‖columnL2Restriction (dyadicGridCell G d.1 d.2)
        (dyadicGridCell_measurable G d.1 d.2) (Y p)‖ ^ 2) / dyadicGridLength G d.1) := by
  have hr := dyadicGridLength_pos G d.1
  unfold dyadicEnergyAverage
  rw [ENNReal.ofReal_div_of_pos hr]
  refine ENNReal.div_le_div_right ?_ _
  have hm : ∀ p, Measurable fun y => ENNReal.ofReal (‖augPhys (Y p) y‖ ^ 2) := fun p =>
    ENNReal.measurable_ofReal.comp ((columnPhys_measurable (Y p)).norm.pow_const 2)
  calc ∫⁻ x in dyadicGridCell G d.1 d.2, ENNReal.ofReal (∑ p ∈ u, ‖augPhys (Y p) x‖ ^ 2)
      = ∑ p ∈ u, ∫⁻ x in dyadicGridCell G d.1 d.2, ENNReal.ofReal (‖augPhys (Y p) x‖ ^ 2) := by
        rw [← lintegral_finsetSum _ fun p _ => hm p]
        exact lintegral_congr fun x =>
          ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity
    _ ≤ ∑ p ∈ u, ENNReal.ofReal (‖columnL2Restriction (dyadicGridCell G d.1 d.2)
          (dyadicGridCell_measurable G d.1 d.2) (Y p)‖ ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [columnL2Restriction_norm_sq, ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp (Y p)).integrable_norm_pow two_ne_zero).integrableOn
          (Filter.Eventually.of_forall fun _ => by positivity)]
        refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        unfold augPhys
        rw [EuclideanSpace.norm_eq]
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
          (f := fun i => ‖(Y p : ℝ → ColumnHilbert V) y i‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ none))
    _ = ENNReal.ofReal (∑ p ∈ u, ‖columnL2Restriction (dyadicGridCell G d.1 d.2)
          (dyadicGridCell_measurable G d.1 d.2) (Y p)‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity).symm

/-- The energy average of one physical square on a cell is at most the restricted square norm
divided by the length. -/
theorem energyAverage_single_le (G : RealDyadicGrid) {V : Type*} [Fintype V] (F : ColumnL2 V)
    (d : ℤ × ℤ) :
    dyadicEnergyAverage G (fun r => ‖augPhys F r‖ₑ ^ 2) d ≤
      ENNReal.ofReal (‖columnL2Restriction (dyadicGridCell G d.1 d.2)
        (dyadicGridCell_measurable G d.1 d.2) F‖ ^ 2 / dyadicGridLength G d.1) := by
  have h := energyAverage_band_le G ({()} : Finset Unit) (fun _ => F) d
  simp only [Finset.sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext r
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

section PhysicalPart
variable {V V' W : Type*} [Fintype V] [Fintype V'] [Fintype W]

open scoped Classical in
/-- The physical value of the physical embedding. -/
theorem physEmbed_coeFn_none (x : ColumnL2 V) :
    ∀ᵐ y ∂volume, (physEmbed V W x : ℝ → ColumnHilbert W) y none =
      (x : ℝ → ColumnHilbert V) y none := by
  filter_upwards [physEmbed_coeFn (W := W) x] with y hy
  rw [hy]
  simp

end PhysicalPart

/-- Double counting over a finite union of families:
`Σ_ν Σ_{c ∈ U_ν} g c = Σ_{c ∈ ⋃ U} g c · #{ν : c ∈ U_ν}`. -/
theorem sum_families_eq {ι α : Type*} [DecidableEq α] (V : Finset ι) (U : ι → Finset α)
    (g : α → ℝ) :
    ∑ ν ∈ V, ∑ c ∈ U ν, g c =
      ∑ c ∈ V.biUnion U, g c * ((V.filter fun ν => c ∈ U ν).card : ℝ) := by
  have hsub : ∀ ν ∈ V, U ν ⊆ V.biUnion U := fun ν hν c hc => Finset.mem_biUnion.mpr ⟨ν, hν, hc⟩
  calc ∑ ν ∈ V, ∑ c ∈ U ν, g c =
      ∑ ν ∈ V, ∑ c ∈ V.biUnion U, (if c ∈ U ν then g c else 0) := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub ν hν)]
    _ = ∑ c ∈ V.biUnion U, ∑ ν ∈ V, (if c ∈ U ν then g c else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- Blueprint lines 2426-2427 (`Σ_ν |Ω_ν| ≤ M₀ |R|` "by active multiplicity, the main group count,
and the number of configurations"): if the maximal cells of each hull are use cells of `ν` and
every point lies in at most `M` use cells counted over all `ν`, the hull roots have total measure
at most `M |R|`. -/
theorem hull_mass_le (G : RealDyadicGrid) {ι : Type*} (V : Finset ι) (H U : ι → Finset (ℤ × ℤ))
    (hmax : ∀ ν ∈ V, maximalDyadicCells G (H ν) ⊆ U ν) (root : ℤ × ℤ)
    (hU : ∀ ν ∈ V, ∀ c ∈ U ν, dyadicGridCell G c.1 c.2 ⊆ dyadicGridCell G root.1 root.2)
    {M : ℝ} (hM : ∀ y, ∑ ν ∈ V, ((U ν).filter fun c => y ∈ dyadicGridCell G c.1 c.2).card ≤ M) :
    ∑ ν ∈ V, volume (⋃ c ∈ maximalDyadicCells G (H ν), dyadicGridCell G c.1 c.2) ≤
      ENNReal.ofReal (M * dyadicGridLength G root.1) := by
  set f : ℤ × ℤ → ℝ := fun c => ((V.filter fun ν => c ∈ U ν).card : ℝ)
  have hcell : ∀ ν ∈ V, volume (⋃ c ∈ maximalDyadicCells G (H ν), dyadicGridCell G c.1 c.2) ≤
      ENNReal.ofReal (∑ c ∈ U ν, dyadicGridLength G c.1) := by
    intro ν hν
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => (dyadicGridLength_pos G c.1).le]
    refine (Finset.sum_le_sum_of_subset (hmax ν hν)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun c _ => dyadicGridCell_volume G c.1 c.2
  have hswap : ∑ ν ∈ V, ∑ c ∈ U ν, dyadicGridLength G c.1 =
      ∑ c ∈ V.biUnion U, dyadicGridLength G c.1 * f c := by
    convert sum_families_eq V U (fun c => dyadicGridLength G c.1)
  have hpath : ∀ y, ∑ c ∈ V.biUnion U with y ∈ dyadicGridCell G c.1 c.2, f c ≤ M := by
    intro y
    refine le_trans (le_of_eq ?_) (hM y)
    have h := sum_families_eq V U (fun c => if y ∈ dyadicGridCell G c.1 c.2 then (1 : ℝ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_filter]
    convert h.symm using 1
    push_cast
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hWsub : ∀ c ∈ V.biUnion U, dyadicGridCell G c.1 c.2 ⊆ dyadicGridCell G root.1 root.2 := by
    intro c hc
    obtain ⟨ν, hν, hcν⟩ := Finset.mem_biUnion.mp hc
    exact hU ν hν c hcν
  have h := cells_sum_le_of_path G root (V.biUnion U) hWsub (fun c => Nat.cast_nonneg _) hpath
  calc ∑ ν ∈ V, volume (⋃ c ∈ maximalDyadicCells G (H ν), dyadicGridCell G c.1 c.2)
      ≤ ∑ ν ∈ V, ENNReal.ofReal (∑ c ∈ U ν, dyadicGridLength G c.1) := Finset.sum_le_sum hcell
    _ = ENNReal.ofReal (∑ ν ∈ V, ∑ c ∈ U ν, dyadicGridLength G c.1) :=
        (ENNReal.ofReal_sum_of_nonneg fun ν _ => Finset.sum_nonneg fun c _ =>
          (dyadicGridLength_pos G c.1).le).symm
    _ ≤ ENNReal.ofReal (M * dyadicGridLength G root.1) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hswap]; linarith

/-! ## The hull mass of the stacks (blueprint line 2426) -/

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

open Classical in
/-- Blueprint line 2426 ("`Σ_ν |Ω_ν| ≤ M₀ |R|` with `M₀ ≤ exp(k^{O(1)})`, by active multiplicity,
the main group count, and the number of configurations"), pointwise: if the use cells of the
indices `ν = (G, configuration, block)` are cells of a set `Act` (the active cells) where `G` is a
current group of the color `k`, each cell lies in the uses of at most one block for fixed
`(G, configuration)`, and every point lies in at most `M_p` cells of `Act`, then every point lies
in at most `|configurations| M_p D` use cells counted over all `ν` (`D` the vertex bound). With
`hull_mass_le` this gives `Σ_ν |Ω_ν| ≤ |configurations| M_p D |R|`. -/
theorem hull_mult_le {γ : Type*} (Gs : Finset bf.Grp) (Cs : Finset γ) (Bs : Finset ℕ) (k : ℕ)
    (Act : Finset (ℤ × ℤ)) (U : bf.Grp → γ → ℕ → Finset (ℤ × ℤ))
    (hU : ∀ G x b, ∀ c ∈ U G x b, c ∈ Act ∧ G ∈ fp.groupsAt c k)
    (hblk : ∀ G x b b', ∀ c ∈ U G x b, c ∈ U G x b' → b = b') {Mp : ℝ}
    (hMp : ∀ y, ((Act.filter fun c => y ∈ dyadicGridCell A.G c.1 c.2).card : ℝ) ≤ Mp) (y : ℝ) :
    ∑ G ∈ Gs, ∑ x ∈ Cs, ∑ b ∈ Bs,
        (((U G x b).filter fun c => y ∈ dyadicGridCell A.G c.1 c.2).card : ℝ) ≤
      Cs.card * Mp * A.famVtxBound := by
  set Cy := Act.filter fun c => y ∈ dyadicGridCell A.G c.1 c.2
  -- for fixed `(G, x)` the blocks contribute each cell of `Cy` at most once
  have! hblock : ∀ G x, ∑ b ∈ Bs,
      (((U G x b).filter fun c => y ∈ dyadicGridCell A.G c.1 c.2).card : ℝ) ≤
        ((Cy.filter fun c => G ∈ fp.groupsAt c k).card : ℝ) := by
    intro G x
    have! hsub : (Bs.biUnion fun b => (U G x b).filter fun c => y ∈ dyadicGridCell A.G c.1 c.2) ⊆
        Cy.filter fun c => G ∈ fp.groupsAt c k := by
      intro c hc
      obtain ⟨b, -, hcb⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hcU, hy⟩ := Finset.mem_filter.mp hcb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hU G x b c hcU).1, hy⟩,
        (hU G x b c hcU).2⟩
    have! hdisj : (Bs : Set ℕ).PairwiseDisjoint fun b =>
        (U G x b).filter fun c => y ∈ dyadicGridCell A.G c.1 c.2 := by
      intro b _ b' _ hbb
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc hc'
      exact hbb (hblk G x b b' c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc').1)
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj]
    exact_mod_cast Finset.card_le_card hsub
  have! hcell : ∑ G ∈ Gs, ((Cy.filter fun c => G ∈ fp.groupsAt c k).card : ℝ) ≤
      Mp * A.famVtxBound := by
    have! e : ∑ G ∈ Gs, ((Cy.filter fun c => G ∈ fp.groupsAt c k).card : ℝ) =
        ∑ c ∈ Cy, ((Gs.filter fun G => G ∈ fp.groupsAt c k).card : ℝ) := by
      simp only [Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [e]
    calc ∑ c ∈ Cy, ((Gs.filter fun G => G ∈ fp.groupsAt c k).card : ℝ)
        ≤ ∑ _c ∈ Cy, (A.famVtxBound : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have! h1 : (Gs.filter fun G => G ∈ fp.groupsAt c k) ⊆ fp.groupsAt c k := fun G hG =>
            (Finset.mem_filter.mp hG).2
          exact_mod_cast (Finset.card_le_card h1).trans (fp.card_groupsAt_le c k)
      _ = Cy.card * A.famVtxBound := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Mp * A.famVtxBound := by
          have := hMp y
          gcongr
  calc ∑ G ∈ Gs, ∑ x ∈ Cs, ∑ b ∈ Bs,
        (((U G x b).filter fun c => y ∈ dyadicGridCell A.G c.1 c.2).card : ℝ)
      ≤ ∑ G ∈ Gs, ∑ _x ∈ Cs, ((Cy.filter fun c => G ∈ fp.groupsAt c k).card : ℝ) :=
        Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun x _ => hblock G x
    _ = Cs.card * ∑ G ∈ Gs, ((Cy.filter fun c => G ∈ fp.groupsAt c k).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Cs.card * (Mp * A.famVtxBound) :=
        mul_le_mul_of_nonneg_left hcell (Nat.cast_nonneg _)
    _ = Cs.card * Mp * A.famVtxBound := by ring

end ActiveSetup.BasicFamilies.FamParams

end TrilinearHT.Auto

end
