/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleUniformEnergy

/-! # Truncated uniform-grid integrals are actual martingales -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.AppendixB.Path

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- Stopping at a deterministic date keeps the original filtration. -/
theorem native_martingale_deterministic_stop {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f F P)
    (t : ℝ≥0) : Martingale (fun u => f (min u t)) F P := by
  refine ⟨fun u => (hf.stronglyMeasurable _).mono (F.mono (min_le_left u t)), ?_⟩
  intro u v huv
  by_cases h : u ≤ t
  · simpa only [min_eq_left h] using hf.condExp_ae_eq (le_min huv h)
  · have tu := le_of_not_ge h
    change P[f (min v t) | F u] =ᵐ[P] f (min u t)
    rw [min_eq_right tu, min_eq_right (tu.trans huv)]
    rw [condExp_of_stronglyMeasurable (F.le u) ((hf.stronglyMeasurable t).mono (F.mono tu))
        (hf.integrable t)]

/-- The actual cell holds its original left coefficient and follows the
original driver from the left endpoint until the right endpoint. -/
def nativeMartingaleTruncatedCell (f : ℝ≥0 → Ω → ℝ) (z : Ω → ℝ) (s t u : ℝ≥0) (ω : Ω) : ℝ :=
  z ω * (f (min u t) ω - f (min u s) ω)

theorem native_martingale_truncated_cell_martingale {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f F P)
    (z : Ω → ℝ) (C : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (zm : StronglyMeasurable[F s] z)
    (zb : ∀ ω, ‖z ω‖ ≤ C) : Martingale (nativeMartingaleTruncatedCell f z s t) F P := by
  let d := (fun u => f (min u t)) - (fun u => f (min u s))
  let Z := nativeMartingaleTruncatedCell f z s t
  have hd : Martingale d F P :=
    (native_martingale_deterministic_stop hf t).sub
      (native_martingale_deterministic_stop hf s)
  have at_left (u : ℝ≥0) (h : u ≤ s) : Z u = 0 := by
    funext ω
    simp only [Z, nativeMartingaleTruncatedCell, min_eq_left h, min_eq_left (h.trans hst),
      sub_self, mul_zero, Pi.zero_apply]
  have zI (u : ℝ≥0) : Integrable (Z u) P :=
    (hd.integrable u).bdd_mul (zm.mono (F.le s)).aestronglyMeasurable
      (Eventually.of_forall zb)
  have zM (u : ℝ≥0) : StronglyMeasurable[F u] (Z u) := by
    rcases le_total u s with h | h
    · rw [at_left u h]
      exact stronglyMeasurable_zero
    · exact (zm.mono (F.mono h)).mul (hd.stronglyMeasurable u)
  have cond_from_left (u v : ℝ≥0) (su : s ≤ u) (uv : u ≤ v) : P[Z v | F u] =ᵐ[P] Z u := by
    have pull :=
      condExp_mul_of_stronglyMeasurable_left (zm.mono (F.mono su)) (zI v) (hd.integrable v)
    exact pull.trans ((EventuallyEq.refl (ae P) z).mul (hd.condExp_ae_eq uv))
  refine ⟨zM, fun u v uv => ?_⟩
  by_cases su : s ≤ u
  · exact cond_from_left u v su uv
  · have us := le_of_not_ge su
    change P[Z v | F u] =ᵐ[P] Z u
    rw [at_left u us]
    rcases le_total v s with vs | sv
    · rw [at_left v vs, condExp_zero]
    · have zeroS : P[Z v | F s] =ᵐ[P] 0 := (at_left s le_rfl) ▸ cond_from_left s v le_rfl sv
      exact
        (condExp_condExp_of_le (F.mono us) (F.le s)).symm.trans
          ((condExp_congr_ae zeroS).trans (by rw [condExp_zero]))

omit [IsFiniteMeasure P] in
private theorem truncated_cell_memLp {f : ℝ≥0 → Ω → ℝ} (h2 : ∀ t, MemLp (f t) 2 P) (z : Ω → ℝ)
    (C : ℝ) (zm : Measurable z) (zb : ∀ ω, ‖z ω‖ ≤ C) (s t u : ℝ≥0) :
    MemLp (nativeMartingaleTruncatedCell f z s t u) 2 P := by
  let d := f (min u t) - f (min u s)
  have d2 : MemLp d 2 P := (h2 _).sub (h2 _)
  refine
    d2.of_le_mul (c := C) (zm.aestronglyMeasurable.mul d2.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
  change ‖z ω * d ω‖ ≤ C * ‖d ω‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (zb ω) (norm_nonneg _)

omit [IsFiniteMeasure P] in
private theorem martingale_finsetSum {δ : Type*} (s : Finset δ) {g : δ → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i ∈ s, Martingale (g i) F P) : Martingale (∑ i ∈ s, g i) F P := by
  classical
    induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using martingale_zero ℝ F P
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hg i (mem_insert_self _ _)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

variable [Fintype ι]

/-- Uniform left sums run only as far as the selected physical date.
Inside the active cell the original path itself is evaluated at that date. -/
def nativeMartingaleTruncatedGrid (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  let t := nativeMartingaleUniformDate T n
  ∑ k ∈ range n,
    ∑ i, nativeMartingaleTruncatedCell (M i) (fun ω => H (t k) ω i) (t k) (t (k + 1)) u ω

theorem native_martingale_truncated_grid_martingale {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, Martingale (M i) F P) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i)) (C : ℝ)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (T : ℝ≥0) (n : ℕ) :
    Martingale (nativeMartingaleTruncatedGrid T H M n) F P := by
  let t := nativeMartingaleUniformDate T n
  have e :
    nativeMartingaleTruncatedGrid T H M n =
      ∑ k ∈ range n,
        ∑ i, nativeMartingaleTruncatedCell (M i) (fun ω => H (t k) ω i) (t k) (t (k + 1)) := by
    funext u ω
    simp only [nativeMartingaleTruncatedGrid, t, Finset.sum_apply]
  rw [e]
  apply martingale_finsetSum
  intro k _
  apply martingale_finsetSum
  intro i _
  exact
    native_martingale_truncated_cell_martingale (hM i) _ C
      (native_martingale_uniform_date_mono T n (Nat.le_succ k)) (Hm _ _) (fun ω => HC _ ω _)

omit [IsFiniteMeasure P] in
theorem native_martingale_truncated_grid_memLp {M : ι → ℝ≥0 → Ω → ℝ}
    (h2 : ∀ i t, MemLp (M i t) 2 P) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i)) (C : ℝ)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) (T : ℝ≥0) (n : ℕ) (u : ℝ≥0) :
    MemLp (nativeMartingaleTruncatedGrid T H M n u) 2 P := by
  apply memLp_finsetSum
  intro k _
  apply memLp_finsetSum
  intro i _
  exact
    truncated_cell_memLp (h2 i) _ C ((Hm _ i).mono (F.le _)).measurable (fun ω => HC _ ω i) _
      _ u

theorem native_martingale_uniform_date_le (T : ℝ≥0) (n k : ℕ) :
    nativeMartingaleUniformDate T n k ≤ T :=
  (nativeUniformWindowTime T.coe_nonneg n k).property.2

theorem native_martingale_truncated_grid_terminal (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (M : ι → ℝ≥0 → Ω → ℝ) (n : ℕ) :
    nativeMartingaleTruncatedGrid T H M n T = nativeMartingaleUniformSum T H M n := by
  funext ω
  simp only [nativeMartingaleTruncatedGrid, nativeMartingaleTruncatedCell,
    min_eq_right (native_martingale_uniform_date_le T n _)]
  rfl

theorem native_martingale_truncated_grid_zero (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (M : ι → ℝ≥0 → Ω → ℝ) (n : ℕ) : nativeMartingaleTruncatedGrid T H M n 0 = 0 := by
  funext ω
  simp [nativeMartingaleTruncatedGrid, nativeMartingaleTruncatedCell]

theorem native_martingale_truncated_grid_continuous {M : ι → ℝ≥0 → Ω → ℝ}
    (H : ℝ≥0 → Ω → ι → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω)
    (hc : ∀ i, Continuous (fun t => M i t ω)) :
    Continuous (fun u => nativeMartingaleTruncatedGrid T H M n u ω) := by
  apply continuous_finsetSum _
  intro k _
  apply continuous_finsetSum _
  intro i _
  exact
    continuous_const.mul
      (((hc i).comp (continuous_id.min continuous_const)).sub
        ((hc i).comp (continuous_id.min continuous_const)))

end C201.AppendixB.Path
