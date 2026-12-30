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

public import LeanPool.TrilinearHilbertTransform.Auto.Sec133BesselRowsLinearSideEnergy.SeparatedModeRows

/-!
# Bessel rows on the main columns

Ball projections, physical restrictions, and the quantitative cost of lift composition.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-! ### Lift rows over all groups of one color (blueprint lines 2066-2072) -/

theorem opAvg_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : ℕ} (Q : Fin P → H →L[ℂ] H)
    (hQ : ∀ p, ContinuousLinearMap.adjoint (Q p) = Q p) :
    ContinuousLinearMap.adjoint (opAvg Q) = opAvg Q := by
  unfold opAvg
  rw [map_smulₛₗ, map_sum]
  simp only [hQ, map_inv₀, Complex.conj_natCast]

section BasicInputs
variable {V W : Type*} [Fintype V] [Fintype W]

open scoped Classical in
theorem norm_physEmbed_apply_le (x : ColumnL2 V) : ‖physEmbed V W x‖ ≤ ‖x‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine (ContinuousLinearMap.norm_compLpL_le _).trans ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single (none : Option W) (1 : ℂ))‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton]; simp
  have h2 : ‖(EuclideanSpace.proj (none : Option V) : ColumnHilbert V →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact PiLp.norm_apply_le x none
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem physEmbed_restrict (s : Set ℝ) (hs : MeasurableSet s) (x : ColumnL2 V) :
    physEmbed V W (columnL2Restriction s hs x) = columnL2Restriction s hs (physEmbed V W x) := by
  classical
  apply Lp.ext
  change (physEmbed V W (columnL2Indicator s hs x) : ℝ → ColumnHilbert W) =ᵐ[volume]
    (columnL2Indicator s hs (physEmbed V W x) : ℝ → ColumnHilbert W)
  filter_upwards [physEmbed_coeFn (W := W) (columnL2Indicator s hs x),
    columnL2Indicator_coeFn s hs x, columnL2Indicator_coeFn s hs (physEmbed V W x),
    physEmbed_coeFn (W := W) x] with y h1 h2 h3 h4
  rw [h1, h3, h2]
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h4]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp

end BasicInputs

/-- Restriction to a set does not increase the squared norm. -/
theorem columnL2Restriction_norm_sq_le {V : Type*} [Fintype V] (s : Set ℝ) (hs : MeasurableSet s)
    (g : ColumnL2 V) : ‖columnL2Restriction s hs g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [columnL2Restriction_norm_sq, columnInput_norm_sq_integral]
  exact setIntegral_le_integral ((Lp.memLp g).integrable_norm_pow two_ne_zero)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

/-- Restricting a sum of physical embeddings costs twice the restricted first energy and
twice the full second energy. This separates the rolling and fixed parts of a side state. -/
theorem norm_sq_restrict_physEmbed_add {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    (s : Set ℝ) (hs : MeasurableSet s) (x : ColumnL2 V) (y : ColumnL2 W) :
    ‖columnL2Restriction (V := U) s hs (physEmbed V U x + physEmbed W U y)‖ ^ 2 ≤
      2 * ‖columnL2Restriction s hs x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖columnL2Restriction s hs (physEmbed V U x)‖ ≤
      ‖columnL2Restriction s hs x‖ := by
    rw [← physEmbed_restrict]
    exact norm_physEmbed_apply_le _
  have h2 : ‖columnL2Restriction s hs (physEmbed W U y)‖ ≤ ‖y‖ := by
    rw [← physEmbed_restrict]
    refine (norm_physEmbed_apply_le _).trans ?_
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (columnL2Restriction_norm_sq_le s hs y)
  rw [map_add]
  have htri := norm_add_le (columnL2Restriction s hs (physEmbed V U x))
    (columnL2Restriction s hs (physEmbed W U y))
  nlinarith only [sq_nonneg (‖columnL2Restriction s hs x‖ - ‖y‖),
    norm_nonneg (columnL2Restriction s hs x), norm_nonneg y,
    norm_nonneg (columnL2Restriction s hs (physEmbed V U x) +
      columnL2Restriction s hs (physEmbed W U y)), h1, h2, htri]

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

/-- At an active cell the cell restriction after the ball depth projection is the cell projection
of the main tree. -/
theorem cell_ballFamT (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (G : bf.Grp) (j : ℕ) (p : Fin fp.P) {I : ℤ × ℤ} (hI : I ∈ A.cells) :
    (columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2)).comp ((fp.ballFamT l s mb G j p).proj I.1) =
      cellColumnProjection (bf.mainTree fp.Mc s mb) (fp.ballMaskT l s mb G j p)
        (fp.mainTree_mem s mb hI) :=
  ((fp.ballFamT l s mb G j p).restrict_proj I.1 (bf.mem_partition_mainBase fp.Mc s mb hI)).1

/-- The outer ball filter at the depth of an active cell commutes with the restriction to the
cell. -/
theorem gBall_restrict_comm (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (G : bf.Grp) (j : ℕ) {I : ℤ × ℤ} (hI : I ∈ A.cells) :
    (fp.gBall l s mb G j I.1).comp (columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2)) =
    (columnL2Restriction (dyadicGridCell A.G I.1 I.2)
      (dyadicGridCell_measurable A.G I.1 I.2)).comp (fp.gBall l s mb G j I.1) := by
  rw [fp.gBall_eq]
  exact opAvg_commute _ _ fun p =>
    (fp.ballFamT_cell l s mb G j p hI).trans (fp.cell_ballFamT l s mb G j p hI).symm

theorem gBall_adjoint (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (G : bf.Grp) (j : ℕ) (h : ℤ) :
    ContinuousLinearMap.adjoint (fp.gBall l s mb G j h) = fp.gBall l s mb G j h := by
  rw [fp.gBall_eq]
  exact opAvg_adjoint _ fun p => (fp.ballFamT l s mb G j p).proj_adjoint h

/-- Blueprint lines 2068-2069 (`lem:compression` with one factor) for one group: rows `Q_e` on the
relevant main columns, Bessel with constant `c` and local to active decision cells `u_e`, stay
Bessel with constant `c C₁²` after inserting the outer averaged ball projection of the group at
the depth of each decision cell. -/
theorem main_rows_group (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (G : bf.Grp) (j : ℕ) {ρ F : Type*} [Fintype ρ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Q : ρ → ColumnL2 (bf.RLab fp.Mc s) →L[ℂ] F) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ x, ∑ e, ‖Q e x‖ ^ 2 ≤ c * ‖x‖ ^ 2) (u : ρ → ℤ × ℤ) (hu : ∀ e, u e ∈ A.cells)
    (hloc : ∀ e, (Q e).comp (columnL2Restriction (dyadicGridCell A.G (u e).1 (u e).2)
      (dyadicGridCell_measurable A.G (u e).1 (u e).2)) = Q e)
    (y : ColumnL2 (bf.RLab fp.Mc s)) :
    ∑ e, ‖Q e (fp.gBall l s mb G j (u e).1 y)‖ ^ 2 ≤
      c * compression1 (bf.mainTree fp.Mc s mb) ^ 2 * ‖y‖ ^ 2 := by
  simp only [gBall_eq]
  refine rows_opAvg_le fp.hP Finset.univ
    (fun e p => (fp.ballFamT l s mb G j p).proj (u e).1) Q y (fun p => ?_)
  have hterm : ∀ e, Q e ((fp.ballFamT l s mb G j p).proj (u e).1 y) =
      Q e (cellColumnProjection (bf.mainTree fp.Mc s mb) (fp.ballMaskT l s mb G j p)
        (fp.mainTree_mem s mb (hu e)) y) := by
    intro e
    conv_lhs => rw [← hloc e]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
      (columnL2Restriction (dyadicGridCell A.G (u e).1 (u e).2)
        (dyadicGridCell_measurable A.G (u e).1 (u e).2)),
      fp.cell_ballFamT l s mb G j p (hu e)]
  simp only [hterm]
  exact rows_projection_compression (bf.mainTree fp.Mc s mb) (fp.ballMaskT l s mb G j p)
    Finset.univ u (fun e => fp.mainTree_mem s mb (hu e)) Q hc hQ (fun e _ => hloc e) y

/-- Blueprint lines 2070-2071 ("every term of `A_G^*` has outer factor `L_{l,G,u_e}`, so its range
is a sum of whole usable main endpoint ranges"): for a row `Q` local to an active cell `u`, the
adjoint of `Q L_{l,G,u}` takes values, after relabeling, in the main ball range of `u` at the
largest pad. -/
theorem gBall_row_adjoint_mem (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (G : bf.Grp) (j : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (Q : ColumnL2 (bf.RLab fp.Mc s) →L[ℂ] F) {u : ℤ × ℤ} (hu : u ∈ A.cells)
    (hloc : Q.comp (columnL2Restriction (dyadicGridCell A.G u.1 u.2)
      (dyadicGridCell_measurable A.G u.1 u.2)) = Q) (w : F) :
    colRelabel (bf.rv fp.Mc s)
        (ContinuousLinearMap.adjoint (Q.comp (fp.gBall l s mb G j u.1)) w) ∈
      mainRange A.G fp.Mc (bf.origCols l) s u (fp.brank j) (fp.bmask u G j fp.P) := by
  have hQa : ContinuousLinearMap.adjoint Q w =
      columnL2Restriction (dyadicGridCell A.G u.1 u.2) (dyadicGridCell_measurable A.G u.1 u.2)
        (ContinuousLinearMap.adjoint Q w) := by
    conv_lhs => rw [← hloc]
    rw [ContinuousLinearMap.adjoint_comp, columnL2Restriction_adjoint,
      ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_comp, fp.gBall_adjoint, ContinuousLinearMap.comp_apply, hQa,
    gBall_eq]
  simp only [opAvg, smul_apply, FunLike.coe_sum, Finset.sum_apply, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => ?_)
  rw [← ContinuousLinearMap.comp_apply ((fp.ballFamT l s mb G j p).proj u.1),
    fp.ballFamT_cell l s mb G j p hu, fp.relabel_ballCell l s mb G j p hu]
  exact mainRange_mono A.G fp.Mc (bf.origCols l) s u le_rfl
    (fun t ht => fp.bmask_pad_mono u G j (show (p : ℕ) + 1 ≤ fp.P from p.isLt) t ht)
    (Submodule.starProjection_apply_mem _ _)

end ActiveSetup.BasicFamilies.FamParams

namespace ActiveSetup.BasicFamilies.FamParams
variable {κ : LocalKernelClass} {c₀ : ℕ} {A : ActiveSetup κ c₀} {bf : A.BasicFamilies}
  (fp : bf.FamParams)

/-- The constant of `lift_composition_global` is at most `c G₀` with
`G₀ = exp(C_q (1 + log 2k)²)`, `C_q = 6144 (c+1) (1024 (c+1) + c + 7) + 4`, under
`log (2 D_m) ≤ k^c`, `log (2 colBudget) ≤ k^c`, shared histories of `O(log k)` factors and the
pair threshold `τ N colBudget² ≤ 1` (blueprint lines 2072-2077: "the loss is `G₀`"). -/
theorem liftConst_le_G0 (l : Fin 4) (s : List (CatCol bf.Vtx)) (mb : bf.MainBudget s)
    (ls : List (ℕ × Bool)) {c : ℝ} (hc : 0 ≤ c) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (hτN : τ * N * A.colBudget ^ 2 ≤ 1) (cc : ℕ) (hcc : 1 ≤ cc) {kk : ℝ} (hk : 1 ≤ kk)
    (hDm : Real.log (2 * mb.B) ≤ kk ^ cc) (hDb : Real.log (2 * A.colBudget) ≤ kk ^ cc)
    (hn : (ls.length : ℝ) ≤ cc * (Real.log kk + 1)) :
    2 * ((1 + τ * N * A.colBudget ^ 2) * (5 * c * compression1 (bf.mainTree fp.Mc s mb) ^ 2) *
        compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
          (compression1 (bf.P l 0).Ψ.D ^ 2 + compression1 (bf.P l 1).Ψ.D ^ 2)) ≤
      c * Real.exp ((6144 * (cc + 1) * (1024 * (cc + 1) + cc + 7) + 4) *
        (1 + Real.log (2 * kk)) ^ 2) := by
  have! hτ0 := hτ.le
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + Real.log (2 * kk) := ⟨_, rfl⟩
  have! hX1 : 1 ≤ X := by
    rw [hX]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * kk by linarith); linarith
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 1024 * (cc + 1) * (1024 * (cc + 1) + cc + 7) := ⟨_, rfl⟩
  have! hn1 : ((1 : ℕ) : ℝ) ≤ cc * (Real.log kk + 1) := by
    have := Real.log_nonneg hk
    have! hc' : (1 : ℝ) ≤ cc := by exact_mod_cast hcc
    push_cast; nlinarith only [this, hc']
  -- the ball insertion
  have! hC1 : compression1 (bf.mainTree fp.Mc s mb) ^ 2 ≤ Real.exp (K1 * X ^ 2) ^ 2 := by
    have! h := (compression1_le_compressionC (bf.mainTree fp.Mc s mb)).trans
      (compressionC_le_overhead (bf.mainTree fp.Mc s mb) 1 cc hk hDm hn1)
    rw [← hX, ← hK1] at h
    exact pow_le_pow_left₀ (compression1_nonneg _) h 2
  -- the history and basic insertions
  have! hDb' : ∀ jb : Fin 2, Real.log (2 * (bf.P l jb).Ψ.D.budget) ≤ kk ^ cc := by
    intro jb
    have! hb := (bf.P l jb).Ψ.D.two_le_budget
    refine le_trans (Real.log_le_log (by linarith) ?_) hDb
    have := bf.budget l jb
    linarith
  have! hL : ∀ jb : Fin 2, compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
      compression1 (bf.P l jb).Ψ.D ^ 2 ≤ Real.exp (4 * (K1 * X ^ 2)) := by
    intro jb
    have! h := compression_loss_le (bf.mainTree fp.Mc s mb) (bf.P l jb).Ψ.D ls.length cc hcc hk hDm
      (hDb' jb) hn
    rw [← hX] at h
    refine h.trans (le_of_eq ?_)
    rw [hK1]; ring_nf
  have! hCw : 1 + τ * N * A.colBudget ^ 2 ≤ 2 := by linarith
  set E1 := Real.exp (K1 * X ^ 2)
  set E4 := Real.exp (4 * (K1 * X ^ 2))
  have! hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have! hE4 : 0 ≤ E4 := (Real.exp_pos _).le
  have! hA : (1 + τ * N * A.colBudget ^ 2) * (5 * c * compression1 (bf.mainTree fp.Mc s mb) ^ 2) ≤
      2 * (5 * c * E1 ^ 2) :=
    mul_le_mul hCw (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity) (by norm_num)
  have! hBB : compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
      (compression1 (bf.P l 0).Ψ.D ^ 2 + compression1 (bf.P l 1).Ψ.D ^ 2) ≤ 2 * E4 := by
    rw [mul_add]; linarith [hL 0, hL 1]
  have! hBB0 : 0 ≤ compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
      (compression1 (bf.P l 0).Ψ.D ^ 2 + compression1 (bf.P l 1).Ψ.D ^ 2) := by positivity
  have! h40 : (40 : ℝ) ≤ Real.exp (4 * X ^ 2) := by
    have! h1 : (40 : ℝ) ≤ Real.exp 1 ^ 4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
        (2.7 : ℝ) ≤ Real.exp 1) 4)
    rw [← Real.exp_natCast_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    push_cast; nlinarith only [hX1]
  have! hexp : E1 ^ 2 * E4 * Real.exp (4 * X ^ 2) =
      Real.exp ((6144 * (cc + 1) * (1024 * (cc + 1) + cc + 7) + 4) * X ^ 2) := by
    simp only [E1, E4]
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, hK1]
    congr 1; push_cast; ring
  calc 2 * ((1 + τ * N * A.colBudget ^ 2) * (5 * c * compression1 (bf.mainTree fp.Mc s mb) ^ 2) *
        compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
          (compression1 (bf.P l 0).Ψ.D ^ 2 + compression1 (bf.P l 1).Ψ.D ^ 2))
      = 2 * (((1 + τ * N * A.colBudget ^ 2) *
          (5 * c * compression1 (bf.mainTree fp.Mc s mb) ^ 2)) *
        (compressionC (bf.mainTree fp.Mc s mb) ls.length ^ 2 *
          (compression1 (bf.P l 0).Ψ.D ^ 2 + compression1 (bf.P l 1).Ψ.D ^ 2))) := by ring
    _ ≤ 2 * ((2 * (5 * c * E1 ^ 2)) * (2 * E4)) := by gcongr
    _ = c * (E1 ^ 2 * E4 * 40) := by ring
    _ ≤ c * (E1 ^ 2 * E4 * Real.exp (4 * X ^ 2)) := by gcongr
    _ = _ := by rw [hexp, hX]

end ActiveSetup.BasicFamilies.FamParams

end TrilinearHT.Auto

end
