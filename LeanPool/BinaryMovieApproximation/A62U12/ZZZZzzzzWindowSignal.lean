/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzyGuardedFilm

/-! The measured ordinary-time finite-window probability is half the
actual rooted A-origin probability. It is not a Palm assumption. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Family MeasureTheory Set
open scoped NNReal ENNReal
theorem directed_local (k u v z L R J) (hL : 0 ≤ L) (hR : 0 ≤ R) {f g : Film}
    (agree : ∀ t, -L ≤ t → t ≤ R → f t = g t) :
    f∈directed k u v z L R J ↔ g∈directed k u v z L R J := by
  have d (i : ℤ) : decoded L R f i=decoded L R g i := by
    unfold decoded;split_ifs
    · apply layer_local;intro t lo hi;exact agree _ (by linarith) hi.le
    · congr 1;apply layer_local;intro t lo hi;exact agree _ (by linarith) (by linarith)
  have eq : durations L R f=durations L R g := by funext i;simp only [durations,d]
  simp only [directed,mem_ofPred_eq,eq,d,agree 0 (by linarith) hR]
/-- View a finite window as a whole film with its origin shifted to the left reach. -/
def localMovie (L R : ℝ) (m : Icc 0 (L + R) → Bool) : Film := fun t => extendMovie (L+R) m (t+L)
theorem localMovie_meas (L R : ℝ) : Measurable (localMovie L R) := by
  apply Measurable.of_eval;
  intro t;
  unfold localMovie extendMovie;
  split <;> first | exact measurable_pi_apply _ | exact measurable_const
/-- Finite-window event obtained by applying the directed test to the local movie. -/
def windowTest (k : ℕ) (u v z L R : ℝ) (J : Set ℝ≥0) : Set (Icc 0 (L+R)→Bool) :=
  localMovie L R ⁻¹' directed k u v z L R J
theorem windowTest_meas (k u v z L R) {J} (mJ : MeasurableSet J) : MeasurableSet
    (windowTest k u v z L R J) :=
  (directed_meas _ _ _ _ _ _ mJ).preimage (localMovie_meas ..)
theorem window_preimage (k u v z L R J) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    readWindow id (-L) (L+R) ⁻¹' windowTest k u v z L R J=directed k u v z L R J := by
  ext f;apply directed_local _ _ _ _ _ _ _ hL hR
  intro t l r;have ht : t+L∈Icc (0:ℝ) (L+R) := ⟨by linarith,by linarith⟩
  simp [localMovie,extendMovie,readWindow,ht]
theorem true_rejects (k c hc u v z L R J) (mJ : MeasurableSet J) :
    phaseFilm k c hc true (directed k u v z L R J)=0 := by
  rw [phaseFilm,Measure.map_apply (paint_meas ..) (directed_meas _ _ _ _ _ _ mJ)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [physical_good k c hc true,ae_restrict_mem
    (μ:=(atCross k c hc true).prod volume) inside_meas] with p hp hi
  intro h;have bad := h.1
  rw [origin_color true hp hi] at bad;contradiction
theorem true_window_mass (k c hc u v z L R) (hu : 0 ≤ u) (hv : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : z ≤ lo c) (hL : 0 ≤ L) (hR : 0 ≤ R) (J : Set ℝ≥0) (mJ : MeasurableSet J)
    (left : reach k v z ≤ L) (right : ∀ t : ℝ≥0, t ∈ J → u + (t : ℝ) + reach k v z < R) :
    ((idealFilm k c hc).map (readWindow id (-L) (L + R))) (windowTest k u v z L R J) =
      (2 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal u * (theta k u v z * dwell k c hc true (0 : ZMod 2) J)) := by
  rw [Measure.map_apply (readWindow_meas ..) (windowTest_meas _ _ _ _ _ _ mJ),
    window_preimage _ _ _ _ _ _ _ hL hR, idealFilm, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, true_rejects _ _ _ _ _ _ _ _ _ mJ]
  simp only [smul_eq_mul, mul_zero, add_zero]
  congr 1
  rw [phaseFilm, Measure.map_apply (paint_meas ..) (directed_meas _ _ _ _ _ _ mJ), ←
    ordinary_flanks k c hc u v z hu hv hz J mJ]
  apply measure_congr
  filter_upwards [physical_good k c hc false,
    ae_restrict_mem (μ := (atCross k c hc false).prod volume) inside_meas] with p hp hi
  exact (directed_iff hL hR hp hi left right)
end A62U12.Ideal
