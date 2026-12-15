/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call37NativeJoinCandidate
public import LeanPool.C173.C173HarmonicGraphReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact native mixed-log grid identity and its measurability -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Finset Matrix
open scoped NNReal Topology BigOperators

namespace C173.Call42

open Call37
open RootDensity (harmonicGraphMatrix harmonicGraphMatrix_symm)

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ K : ι → ι → ℝ} {T : ℝ}

/-- The native added log is a.e. strongly measurable at every grid, not
merely on a convergent subsequence. No time-mesh hypotheses are needed. -/
theorem added_native_log_aestronglyMeasurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    AEStronglyMeasurable (addedNativeLog path K u R τ t n) P := by
  have h0 : Measurable (path.state 0) :=
    (path.adapted 0 le_rfl).mono (path.past_le 0 le_rfl) le_rfl
  have hV (g : ι → ℝ) (M : ι → ι → ℝ) :
      Measurable (quarticPotential g 0 M) := by
    unfold quarticPotential
    fun_prop
  have hH (j : ℕ) (i : ι) :
      Measurable (fun w ↦ Call33.mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i) :=
    (measurable_pi_apply i).comp
      ((Call33.measurable_mixedStoppedHeight path K (t j).coe_nonneg).mono
        (path.past_le _ (t j).coe_nonneg) le_rfl)
  have hB (j : ℕ) (i : ι) : AEMeasurable (path.noise i (t j)) P :=
    ((path.brownian i).hasLaw_eval (t j)).aemeasurable
  have hmixed : AEMeasurable (Call33.nativeMixedStoppedLog path K u R τ t n) P := by
    unfold Call33.nativeMixedStoppedLog
    refine ((((hV (fun _ ↦ u) K).comp h0).aemeasurable.sub
      (((hV 0 K₀).comp h0).aemeasurable)).neg.div_const _).add ?_
    refine (range n).aemeasurable_fun_sum fun j _ ↦ univ.aemeasurable_fun_sum fun i _ ↦ ?_
    exact ((hH j i).aemeasurable.mul ((hB (j + 1) i).sub (hB j i))).sub
      ((aemeasurable_const.mul ((hH j i).aemeasurable.pow_const 2)).div_const _)
  have he : addedNativeLog path K u R τ t n =
      fun w ↦ Call33.nativeMixedStoppedLog path K u R τ t n w -
        nativeStoppedLog path u R τ t n w :=
    funext fun w ↦ (Call33.native_mixed_relative_log_diff path K u R τ t n w).symm
  rw [he]
  exact (hmixed.sub (nativeStoppedLog_aemeasurable path u R τ t n)).aestronglyMeasurable

private def dartSum (G : SimpleGraph ι) [DecidableRel G.Adj] (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ l, if G.Adj i l then f i l else 0

private def energy (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk : ℝ) (z : ι → ℝ) : ℝ :=
  da * (∑ i, z i ^ 2) + (dk / 2) * dartSum G (fun i l ↦ (z i - z l) ^ 2)

private theorem graph_delta [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (a₀ k₀ a k : ℝ) :
    harmonicGraphMatrix G a k - harmonicGraphMatrix G a₀ k₀ =
      harmonicGraphMatrix G (a-a₀) (k-k₀) := by
  ext i l
  simp only [harmonicGraphMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private theorem graph_dot [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (a₀ k₀ a k : ℝ) (z : ι → ℝ) :
    (∑ i, Call33.deltaForce (harmonicGraphMatrix G a₀ k₀) (harmonicGraphMatrix G a k) z i *
      z i) = energy G (a-a₀) (k-k₀) z := by
  have hL := G.lapMatrix_toLinearMap₂' (R := ℝ) z
  rw [Matrix.toLinearMap₂'_apply'] at hL
  unfold energy dartSum
  calc
    _ = z ⬝ᵥ ((harmonicGraphMatrix G a k - harmonicGraphMatrix G a₀ k₀) *ᵥ z) := by
      apply sum_congr rfl
      intro i _
      simp only [Call33.deltaForce, Matrix.mulVec, dotProduct, Matrix.sub_apply]
      exact mul_comm _ _
    _ = _ := by
      rw [graph_delta, harmonicGraphMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hL]
      simp only [dotProduct, pow_two, smul_eq_mul]
      ring

private theorem graph_trace [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (a₀ k₀ a k : ℝ) :
    (∑ i, (harmonicGraphMatrix G a k i i - harmonicGraphMatrix G a₀ k₀ i i)) =
      (a-a₀) * (∑ _ : ι, (1 : ℝ)) + (k-k₀) * dartSum G (fun _ _ ↦ 1) := by
  unfold dartSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he := congrFun (congrFun (graph_delta G a₀ k₀ a k) i) i
  change harmonicGraphMatrix G a k i i - harmonicGraphMatrix G a₀ k₀ i i =
    harmonicGraphMatrix G (a-a₀) (k-k₀) i i at he
  rw [he]
  simp only [harmonicGraphMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, G.irrefl, ite_false, sub_zero, mul_one]
  rw [G.degree_eq_sum_if_adj]

private def quadPair (D : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ l, D i l * x i * y l

private theorem quad_shift_eq (x : ι → ℝ) :
    Call33.quadShift K₀ K x = quadPair (fun i l ↦ K i l - K₀ i l) x x / 2 := by
  simp only [Call33.quadShift, quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero,
    zero_div, add_zero, quadPair]
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  ring

private theorem quad_step (hD : ∀ i l, K i l - K₀ i l = K l i - K₀ l i)
    (x d : ι → ℝ) :
    2 * (Call33.quadShift K₀ K (x + d) - Call33.quadShift K₀ K x) =
      2 * (∑ i, Call33.deltaForce K₀ K x i * d i) +
        (∑ i, Call33.deltaForce K₀ K d i * d i) := by
  let D (i l : ι) := K i l - K₀ i l
  have hp (v : ι → ℝ) : (∑ i, Call33.deltaForce K₀ K v i * d i) = quadPair D d v := by
    simp only [Call33.deltaForce, quadPair, sum_mul, D]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    ring
  have hsym : quadPair D x d = quadPair D d x := by
    unfold quadPair
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    rw [show D l i = D i l from hD l i]
    ring
  have hexpand : quadPair D (x + d) (x + d) =
      quadPair D x x + quadPair D d x + quadPair D x d + quadPair D d d := by
    simp only [quadPair, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    simp only [Pi.add_apply]
    ring
  rw [quad_shift_eq, quad_shift_eq, hp x, hp d]
  change 2 * (quadPair D (x + d) (x + d)/2 - quadPair D x x/2) = _
  rw [hexpand, hsym]
  ring

private theorem scale_row (σ T F z dt u x : ℝ) (hσ : σ ≠ 0) (hsq : σ ^ 2 = 2 * T) :
    (4 * T) * (-(F/σ * z) - dt * (F/σ) ^ 2/2 - dt * (F/σ) * (u/σ * x ^ 3)) =
      -2 * (F * (σ * z)) - dt * F ^ 2 - 2 * u * (dt * F * x ^ 3) := by
  rw [show 4 * T = 2 * σ ^ 2 by linarith only [hsq]]
  field_simp [hσ]

private theorem telescopic (x : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range k, (x (j + 1) - x j)) = x k - x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring

private theorem edge_sum_prefix (G : SimpleGraph ι) [DecidableRel G.Adj] (k : ℕ)
    (f : ℕ → ι → ι → ℝ) :
    dartSum G (fun i l ↦ ∑ j ∈ range k, f j i l) =
      ∑ j ∈ range k, dartSum G (f j) := by
  classical
  have h (i l : ι) : (if G.Adj i l then ∑ j ∈ range k, f j i l else 0) =
      ∑ j ∈ range k, if G.Adj i l then f j i l else 0 := by
    by_cases ha : G.Adj i l <;> simp [ha]
  simp only [dartSum, h]
  calc
    _ = ∑ i, ∑ j ∈ range k, ∑ l, if G.Adj i l then f j i l else 0 :=
      sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem site_split (σ width : ℝ) (p z dt : ℝ) :
    p ^ 2 = σ ^ 2 * (z ^ 2-width * dt) + (p ^ 2-(σ * z) ^ 2) + σ ^ 2 * (width * dt) := by ring

private theorem energy_split (G : SimpleGraph ι) [DecidableRel G.Adj]
    (da dk σ dt : ℝ) (p z : ι → ℝ) :
    energy G da dk p =
      σ ^ 2 * (da * (∑ i, ((z i) ^ 2-dt)) +
        (dk/2) * dartSum G (fun i l ↦ (z i-z l) ^ 2-2 * dt)) +
      (da * (∑ i, ((p i) ^ 2-(σ * z i) ^ 2)) +
        (dk/2) * dartSum G (fun i l ↦ (p i-p l) ^ 2-(σ * (z i-z l)) ^ 2)) +
      σ ^ 2 * dt * (da * (∑ _ : ι, (1 : ℝ)) + dk * dartSum G (fun _ _ ↦ 1)) := by
  have hsite : (∑ i, (p i) ^ 2) =
      σ ^ 2 * (∑ i, ((z i) ^ 2-dt)) + (∑ i, ((p i) ^ 2-(σ * z i) ^ 2)) +
        σ ^ 2 * dt * (∑ _ : ι, (1 : ℝ)) := by
    simp only [mul_sum, ← sum_add_distrib, mul_one]
    apply sum_congr rfl
    intro i _
    simpa only [one_mul] using site_split σ 1 (p i) (z i) dt
  have hedge : dartSum G (fun i l ↦ (p i-p l) ^ 2) =
      σ ^ 2 * dartSum G (fun i l ↦ (z i-z l) ^ 2-2 * dt) +
      dartSum G (fun i l ↦ (p i-p l) ^ 2-(σ * (z i-z l)) ^ 2) +
      (σ ^ 2 * (2 * dt)) * dartSum G (fun _ _ ↦ 1) := by
    simp only [dartSum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    by_cases ha : G.Adj i l
    · simpa only [ha, ite_true, mul_one] using site_split σ 2 (p i-p l) (z i-z l) dt
    · simp [ha]
  rw [energy, hsite, hedge]
  ring

/-- Exact finite Call37 telescope on the actual continuous physical sample
path. The sole pathwise equality used is the native noise-minus-force
displacement on the cells, supplied almost surely by the reference SDE. -/
theorem added_native_log_grid_eq [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (a₀ k₀ a k : ℝ) (path : GibbsQuarticPath P (harmonicGraphMatrix G a₀ k₀) 0 0 T)
    (hT : 0 < T) (u R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ))
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (hend : (t n : ℝ) = τ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ)
    (hstep : ∀ j < n, ∀ i, Call02.dx (nativeHarmonicCell path t w i j) (Real.sqrt (2 * T)) =
      path.state (t (j + 1)) w i - path.state (t j) w i) :
    addedNativeLog path (harmonicGraphMatrix G a k) u R τ t n w =
      addedBulk path (harmonicGraphMatrix G a k) u t (nativeStopPrefix path R τ t n w) w +
        (2 * T * brownianCentered path G (a-a₀) (k-k₀) R τ t n w +
          physicalReplacement path G (a-a₀) (k-k₀) R τ t n w)/(4 * T) := by
  classical
  obtain ⟨m, hmn, halive, _, _⟩ := radius_stop_grid_prefix path hτ hδ w hc ht h0 hend hm
  rw [nativeStopPrefix_eq path hmn halive]
  let σ := Real.sqrt (2 * T)
  have hsT : 0 < 2 * T := by linarith only [hT]
  have hσ := ne_of_gt (Real.sqrt_pos.2 hsT)
  have hsq : σ ^ 2 = 2 * T := Real.sq_sqrt hsT.le
  have hT4 : (4 * T) ≠ 0 := mul_ne_zero (by norm_num) hT.ne'
  let D₀ := harmonicGraphMatrix G a₀ k₀
  let D₁ := harmonicGraphMatrix G a k
  let x (j : ℕ) := path.state (t j) w
  let Δ (j : ℕ) (i : ι) := x (j + 1) i - x j i
  let Z (j : ℕ) (i : ι) := Call01.rawIncrement path (t j) (t (j + 1)) w i
  let A (j : ℕ) (i : ι) := (nativeHarmonicCell path t w i j).forceIntegral
  let dt (j : ℕ) : ℝ := (t (j + 1) : ℝ) - t j
  let V (j : ℕ) := Call33.quadShift D₀ D₁ (x j)
  let F (j : ℕ) (i : ι) := Call33.deltaForce D₀ D₁ (x j) i
  let J (j : ℕ) : ℝ := ∑ i, F j i * A j i
  let Q (j : ℕ) : ℝ := ∑ i, (F j i) ^ 2 * dt j
  let C (j : ℕ) : ℝ := ∑ i, (F j i * (x j i) ^ 3) * dt j
  let tr : ℝ := ∑ i, (D₁ i i - D₀ i i)
  let da := a-a₀
  let dk := k-k₀
  let siteB (j : ℕ) (i : ι) := (Z j i) ^ 2 - dt j
  let edgeB (j : ℕ) (i l : ι) := (Z j i-Z j l) ^ 2-2 * dt j
  let siteP (j : ℕ) (i : ι) := (Δ j i) ^ 2 - (σ * Z j i) ^ 2
  let edgeP (j : ℕ) (i l : ι) := (Δ j i-Δ j l) ^ 2-(σ * (Z j i-Z j l)) ^ 2
  let b (j : ℕ) := da * (∑ i, siteB j i) + (dk/2) * dartSum G (edgeB j)
  let p (j : ℕ) := da * (∑ i, siteP j i) + (dk/2) * dartSum G (edgeP j)
  have hV0 : Call33.quadShift D₀ D₁ (path.state 0 w) = V 0 := by
    simp only [V, x, h0]
  have hdt : (∑ j ∈ range m, dt j) = (t m : ℝ) := by
    simpa only [dt, h0, sub_zero] using telescopic (fun j ↦ (t j : ℝ)) m
  have hD (i l : ι) : D₁ i l - D₀ i l = D₁ l i - D₀ l i := by
    unfold D₀ D₁
    rw [harmonicGraphMatrix_symm G a k i l, harmonicGraphMatrix_symm G a₀ k₀ i l]
  have hrow (j : ℕ) (hj : j < m) :
      (4 * T) * Call33.extraCell path D₁ u R τ t j w =
        -2 * (V (j + 1)-V j) + energy G da dk (Δ j) - 2 * J j - Q j - 2 * u * C j := by
    have hactive := (halive j (hj.le.trans hmn)).2 hj
    have hs (i : ι) : σ * Z j i = Δ j i + A j i := by
      have he := hstep j (hj.trans_le hmn) i
      change σ * Z j i - A j i = Δ j i at he
      linarith only [he]
    have hx : x j + Δ j = x (j + 1) := by
      funext i
      change x j i + (x (j + 1) i - x j i) = x (j + 1) i
      ring
    have hv := quad_step (K₀ := D₀) (K := D₁) hD (x j) (Δ j)
    rw [hx, graph_dot G a₀ k₀ a k] at hv
    have he :
        (∑ i, (-(2 * (F j i * (σ * Z j i))) - dt j * (F j i) ^ 2
          - 2 * u * (dt j * F j i * (x j i) ^ 3))) =
        -2 * (∑ i, F j i * Δ j i) - 2 * J j - Q j - 2 * u * C j := by
      simp only [J, Q, C, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [hs i]
      ring
    calc
      _ = ∑ i, (-(2 * (F j i * (σ * Z j i))) - dt j * (F j i) ^ 2
            - 2 * u * (dt j * F j i * (x j i) ^ 3)) := by
        simp only [Call33.extraCell, ite_eq_left hactive, mul_sum, NNReal.coe_sub (ht
          (Nat.le_succ j))]
        apply sum_congr rfl
        intro i _
        calc
          _ = -2 * (F j i * (σ * Z j i)) - dt j * (F j i) ^ 2 -
              2 * u * (dt j * F j i * (x j i) ^ 3) :=
            scale_row σ T (F j i) (Z j i) (dt j) u (x j i) hσ hsq
          _ = _ := by ring
      _ = _ := by
        rw [he]
        change 2 * (V (j + 1)-V j) = 2 * (∑ i, F j i * Δ j i) + energy G da dk (Δ j) at hv
        linarith only [hv]
  have hstart :
      addedNativeLog path D₁ u R τ t n w =
        -V 0/T + ∑ j ∈ range m, Call33.extraCell path D₁ u R τ t j w := by
    unfold addedNativeLog
    rw [hV0, ← sum_subset (range_mono hmn)]
    intro j hj hjm
    have hdead : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg :=
      fun ha ↦ hjm (mem_range.mpr ((halive j (mem_range.mp hj).le).1 ha))
    simp [Call33.extraCell, hdead]
  have hsB (i : ι) :
      Call12.rawQV path i t (fun j ↦ unitAlive path R τ (t j)) n w =
        ∑ j ∈ range m, siteB j i := by
    unfold Call12.rawQV
    simpa only [siteB, Z, dt, Call01.rawIncrement, nativeStopPrefix_eq path hmn halive] using
      unit_alive_sum_prefix path R hτ w hc ht h0 hend hδ hm (fun j ↦ siteB j i)
  have heB (i l : ι) :
      Call33.rawEdgeQV path i l t (fun j ↦ unitAlive path R τ (t j)) n w =
        ∑ j ∈ range m, edgeB j i l := by
    unfold Call33.rawEdgeQV
    simpa only [edgeB, Z, dt, nativeStopPrefix_eq path hmn halive] using
      unit_alive_sum_prefix path R hτ w hc ht h0 hend hδ hm (fun j ↦ edgeB j i l)
  have hB : brownianCentered path G da dk R τ t n w = ∑ j ∈ range m, b j := by
    simp only [brownianCentered, hsB, heB]
    change da * (∑ i, ∑ j ∈ range m, siteB j i) +
      (dk/2) * dartSum G (fun i l ↦ ∑ j ∈ range m, edgeB j i l) = _
    rw [edge_sum_prefix G, Finset.sum_comm (s := univ)]
    simp only [b, sum_add_distrib, mul_sum]
  have hsP (i : ι) :
      projectedReplacement path R τ t n w i i 0 = ∑ j ∈ range m, siteP j i := by
    simp only [projectedReplacement, nativeStopPrefix_eq path hmn halive, zero_mul, sub_zero]
    apply sum_congr rfl
    intro j _
    rfl
  have heP (i l : ι) :
      projectedReplacement path R τ t n w i l 1 = ∑ j ∈ range m, edgeP j i l := by
    simp only [projectedReplacement, nativeStopPrefix_eq path hmn halive, one_mul]
    apply sum_congr rfl
    intro j _
    change ((x (j + 1) i - x (j + 1) l) - (x j i - x j l)) ^ 2 -
      (σ * (Z j i-Z j l)) ^ 2 = (Δ j i-Δ j l) ^ 2-(σ * (Z j i-Z j l)) ^ 2
    dsimp only [Δ, x]
    ring
  have hP : physicalReplacement path G da dk R τ t n w = ∑ j ∈ range m, p j := by
    simp only [physicalReplacement, hsP, heP]
    change da * (∑ i, ∑ j ∈ range m, siteP j i) +
      (dk/2) * dartSum G (fun i l ↦ ∑ j ∈ range m, edgeP j i l) = _
    rw [edge_sum_prefix G, Finset.sum_comm (s := univ)]
    simp only [p, sum_add_distrib, mul_sum]
  have hE (j : ℕ) : energy G da dk (Δ j) = σ ^ 2 * b j + p j + σ ^ 2 * dt j * tr := by
    rw [show tr = da * (∑ _ : ι, (1 : ℝ)) + dk * dartSum G (fun _ _ ↦ 1) from
      graph_trace G a₀ k₀ a k]
    exact energy_split G da dk σ (dt j) (Δ j) (Z j)
  have hRows :
      (4 * T) * (∑ j ∈ range m, Call33.extraCell path D₁ u R τ t j w) =
      -2 * (V m - V 0) +
        (2 * T) * brownianCentered path G da dk R τ t n w +
        physicalReplacement path G da dk R τ t n w + (2 * T) * (t m : ℝ) * tr -
        2 * (∑ j ∈ range m, J j) - (∑ j ∈ range m, Q j) - 2 * u * (∑ j ∈ range m, C j) := by
    rw [hB, hP, mul_sum]
    calc
      _ = ∑ j ∈ range m, (-2 * (V (j + 1)-V j) +
            ((2 * T) * b j + p j + (2 * T) * dt j * tr) - 2 * J j - Q j - 2 * u * C j) := by
        apply sum_congr rfl
        intro j hj
        rw [hrow j (mem_range.mp hj), hE, hsq]
      _ = _ := by
        have htTrace : (∑ j ∈ range m, (2 * T) * dt j * tr) = (2 * T) * (t m : ℝ) * tr := by
          rw [← sum_mul, ← mul_sum, hdt]
        have hV := telescopic V m
        rw [sum_sub_distrib] at hV
        simp only [sum_add_distrib, sum_sub_distrib, htTrace, ← mul_sum, hV]
        ring
  have hbulk :
      addedBulk path D₁ u t m w =
        -(V 0 + V m)/(2 * T) + (t m : ℝ) * tr/2 -
          (∑ j ∈ range m, J j)/(2 * T) -
          (∑ j ∈ range m, Q j)/(4 * T) -
          u * (∑ j ∈ range m, C j)/(2 * T) := by
    unfold addedBulk
    dsimp only
    rw [hV0]
    simp only [J, Q, C, F, A, nativeHarmonicCell, x, dt, tr, V]
    rw [Finset.sum_comm (s := range m), Finset.sum_comm (s := range m),
      Finset.sum_comm (s := range m)]
    simp only [D₀, h0]
    ring
  change addedNativeLog path D₁ u R τ t n w = addedBulk path D₁ u t m w +
    (2 * T * brownianCentered path G da dk R τ t n w +
      physicalReplacement path G da dk R τ t n w)/(4 * T)
  apply (mul_right_inj' hT4).mp
  rw [hstart, hbulk, mul_add, hRows]
  field_simp [hT.ne']; ring

/-- Discharge both checked Call37 premises with no user-supplied finite
identity, measurability, or stochastic-variation assumption. -/
theorem added_native_log_tendsto [IsProbabilityMeasure P] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (a₀ k₀ a k : ℝ)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G a₀ k₀) 0 0 T)
    (hT : 0 < T) (u R : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun j ↦ addedNativeLog path (harmonicGraphMatrix G a k) u R τ
      (t j) (n j)) atTop (Call33.nativeQuadraticStoppedAction path (harmonicGraphMatrix G a k)
        u R τ) := by
  refine added_native_log_tendsto_of_telescope path hT G (a-a₀) (k-k₀) _ u R hτ ht h0
    hend hδ hm hlim (fun j ↦ added_native_log_aestronglyMeasurable path _ u R τ (t j) (n j)) ?_
  filter_upwards [path.pathwise τ hτ, ae_native_grid_displacement path hτ] with w hw hd
  have hshift : ContinuousOn (path.shifted w) (Set.Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ) := hshift.add hw.1
  intro j
  apply added_native_log_grid_eq G a₀ k₀ a k path hT u R hτ.le w hc (ht j) (h0 j)
    (hend j) (hδ j) (hm j)
  intro l hl i
  apply hd (ht j (Nat.le_succ l)) _ i
  rw [← hend j]
  exact_mod_cast ht j hl

/-- Fixed-radius native mixed real log limit, before the separate Gibbs
normalizer. No unstopping or uniform-integrability conclusion is claimed. -/
theorem mixed_native_log_tendsto [IsProbabilityMeasure P] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (a₀ k₀ a k : ℝ)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G a₀ k₀) 0 0 T)
    (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun j ↦ Call33.nativeMixedStoppedLog path (harmonicGraphMatrix G a k)
      u R τ (t j) (n j)) atTop (nativeStoppedAction path u R τ +
        Call33.nativeQuadraticStoppedAction path (harmonicGraphMatrix G a k) u R τ) := by
  exact Call33.mixed_log_tendsto_of_added_limit path (harmonicGraphMatrix G a k)
    hT u R hR hτ ht h0 hend hδ hm hlim
    (fun j ↦ added_native_log_aestronglyMeasurable path _ u R τ (t j) (n j))
    (added_native_log_tendsto G a₀ k₀ a k path hT u R hτ ht h0 hend hδ hm hlim)

end C173.Call42
