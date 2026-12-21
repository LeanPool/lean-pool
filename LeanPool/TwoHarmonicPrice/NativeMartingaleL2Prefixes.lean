/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleTruncatedGrid

/-! # Coherent original-filtration L² prefixes from the terminal integral -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.AppendixB.Path

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

theorem native_martingale_condExpL2_eq_left {J : ℝ≥0 → Ω → ℝ} (hJ : Martingale J F P)
    {s t : ℝ≥0} (hst : s ≤ t) (hs : MemLp (J s) 2 P) (ht : MemLp (J t) 2 P) :
    (condExpL2 ℝ ℝ (F.le s) (ht.toLp (J t)) : Lp ℝ 2 P) = hs.toLp (J s) := by
  apply Lp.ext
  exact
    (ht.condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le s)).trans
      ((hJ.condExp_ae_eq hst).trans hs.coeFn_toLp.symm)

/-- The sharply stopped native martingale of conditional prefix readings. -/
def nativeMartingaleL2Prefix (F : Filtration ℝ≥0 mΩ) (v : Lp ℝ 2 P) (T t : ℝ≥0) : Ω → ℝ :=
  P[(v : Ω → ℝ) | F (min t T)]

theorem native_martingale_L2_prefix_martingale (F : Filtration ℝ≥0 mΩ) (v : Lp ℝ 2 P)
    (T : ℝ≥0) : Martingale (nativeMartingaleL2Prefix F v T) F P :=
  native_martingale_deterministic_stop (martingale_condExp (v : Ω → ℝ) F P) T

theorem native_martingale_L2_prefix_ae_eq_L2 (F : Filtration ℝ≥0 mΩ) (v : Lp ℝ 2 P)
    (T u : ℝ≥0) : nativeMartingaleL2Prefix F v T u =ᵐ[P] condExpL2 ℝ ℝ (F.le (min u T)) v := by
  have h : (Lp.memLp v).toLp (v : Ω → ℝ) = v := Lp.ext (Lp.memLp v).coeFn_toLp
  have e := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le (min u T))
  rw [h] at e
  exact e.symm

variable [Fintype ι]

theorem native_martingale_truncated_grid_absorbs_horizon (T u : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (M : ι → ℝ≥0 → Ω → ℝ) (n : ℕ) :
    nativeMartingaleTruncatedGrid T H M n (min u T) =
      nativeMartingaleTruncatedGrid T H M n u := by
  funext ω
  simp only [nativeMartingaleTruncatedGrid, nativeMartingaleTruncatedCell, min_assoc,
    min_eq_right (native_martingale_uniform_date_le T n _)]

/-- Limits of the continuous truncated grids at every physical date are
the native original-filtration conditional projections of the terminal
L² integral. These prefixes form an original-filtration martingale. -/
theorem native_martingale_uniform_L2_prefixes {M : ι → ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → Ω → ι → ι → ℝ}
    (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ) (hK : 0 ≤ K)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i))
    (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) :
    let J n := nativeMartingaleTruncatedGrid T H M (n + 1)
    ∃ (v : Lp ℝ 2 P) (hJ : ∀ n r, MemLp (J n r) 2 P),
      (∀ r,
          Tendsto (fun n => (hJ n r).toLp (J n r)) atTop
            (𝓝 (condExpL2 ℝ ℝ (F.le (min r T)) v : Lp ℝ 2 P))) ∧
        nativeMartingaleL2Prefix F v T T =ᵐ[P] v ∧
          nativeMartingaleL2Prefix F v T 0 =ᵐ[P] 0 ∧
            (∫ ω, (v ω) ^ 2 ∂P) = ∫ ω, nativeMartingaleEnergy a H T ω ∂P := by
  let J n := nativeMartingaleTruncatedGrid T H M (n + 1)
  let U n := nativeMartingaleUniformSum T H M (n + 1)
  obtain ⟨hU, v, hv, _⟩ :=
    native_martingale_uniform_L2_isometry hM hQ am K hK cap T H Hm Hc C hC HC
  have h2 (i : ι) (t : ℝ≥0) : MemLp (M i t) 2 P :=
    native_martingale_memLp_two_of_square_compensator (hM i)
      (by simpa only [pow_two] using hQ i i)
      (native_martingale_compensator_integrable (P := P) am K cap i i) t
  have hJ (n : ℕ) (r : ℝ≥0) : MemLp (J n r) 2 P :=
    native_martingale_truncated_grid_memLp h2 H Hm C HC T (n + 1) r
  have mart (n : ℕ) : Martingale (J n) F P :=
    native_martingale_truncated_grid_martingale hM H Hm C HC T (n + 1)
  have read (n : ℕ) : J n T = U n := native_martingale_truncated_grid_terminal T H M (n + 1)
  have calcT (n : ℕ) : (hJ n T).toLp (J n T) = (hU n).toLp (U n) := by
    apply Lp.ext
    exact
      (hJ n T).coeFn_toLp.trans ((EventuallyEq.of_eq (read n)).trans (hU n).coeFn_toLp.symm)
  have rlimit (r : ℝ≥0) :
    Tendsto (fun n => (hJ n r).toLp (J n r)) atTop
      (𝓝 (condExpL2 ℝ ℝ (F.le (min r T)) v : Lp ℝ 2 P)) := by
    let Q : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
      (lpMeas ℝ ℝ (F (min r T)) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.le (min r T)))
    have c := (Q.continuous.tendsto v).comp hv.1
    apply c.congr
    intro n
    change Q ((hU n).toLp (U n)) = (hJ n r).toLp (J n r)
    rw [← calcT]
    have left :=
      native_martingale_condExpL2_eq_left (mart n) (min_le_right r T) (hJ n (min r T))
        (hJ n T)
    apply left.trans
    apply Lp.ext
    exact
      (hJ n (min r T)).coeFn_toLp.trans
        ((EventuallyEq.of_eq
              (native_martingale_truncated_grid_absorbs_horizon T r H M (n + 1))).trans
          (hJ n r).coeFn_toLp.symm)
  have terminalL2 : (condExpL2 ℝ ℝ (F.le (min T T)) v : Lp ℝ 2 P) = v :=
    tendsto_nhds_unique (rlimit T) (hv.1.congr fun n => (calcT n).symm)
  have zeroL2 : (condExpL2 ℝ ℝ (F.le (min 0 T)) v : Lp ℝ 2 P) = 0 := by
    have lim : Tendsto (fun n => (hJ n 0).toLp (J n 0)) atTop (𝓝 (0 : Lp ℝ 2 P)) := by
      apply tendsto_const_nhds.congr
      intro n
      symm
      apply Lp.ext
      exact
        (hJ n 0).coeFn_toLp.trans
          ((EventuallyEq.of_eq (native_martingale_truncated_grid_zero T H M (n + 1))).trans
            (Lp.coeFn_zero _ _ _).symm)
    exact tendsto_nhds_unique (rlimit 0) lim
  exact
    ⟨v, hJ, rlimit,
      (native_martingale_L2_prefix_ae_eq_L2 F v T T).trans
        (EventuallyEq.of_eq (congrArg (fun w : Lp ℝ 2 P => (w : Ω → ℝ)) terminalL2)),
      (native_martingale_L2_prefix_ae_eq_L2 F v T 0).trans
        ((EventuallyEq.of_eq (congrArg (fun w : Lp ℝ 2 P => (w : Ω → ℝ)) zeroL2)).trans
          (Lp.coeFn_zero _ _ _)),
      hv.2.2⟩

end C201.AppendixB.Path
