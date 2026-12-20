/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCrossClosed

/-! Integral versions together with their L² approximants at every deterministic time. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- A real matrix-valued covariance density indexed by time and sample. -/
abbrev Cov (Ω ι : Type*) :=
  ℝ≥0 → Ω → ι → ι → ℝ
/-- Extracts one scalar coordinate of the covariance density process. -/
def entry (a : Cov Ω ι) (i j : ι) : Proc Ω := fun t ω => a t ω i j

/-- Requires the integrand row to be adapted, pathwise continuous and uniformly bounded. -/
structure Regular (F : Filtration ℝ≥0 mΩ) (H : Field Ω ι) : Prop where
  ad : ∀ t i, StronglyMeasurable[F t] (fun ω => H t ω i)
  cont : ∀ ω i, Continuous (fun t => H t ω i)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ω i, ‖H t ω i‖ ≤ C

/-- A continuous vector martingale starting at zero with a prescribed bracket density. -/
structure VectorMG (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ι → Proc Ω) (a : Cov Ω ι) :
    Prop where
  mg : ∀ i, Martingale (X i) F P
  cont : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω)
  zero : ∀ i, X i 0 =ᵐ[P] 0
  cov : ∀ i j, Cross F P (X i) (X j) (area (entry a i j))
  meas : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ω i j, ‖a t ω i j‖ ≤ K
  paths : ∀ ω i j, Continuous (fun t => a t ω i j)

theorem VectorMG.sq {X : ι → Proc Ω} {a : Cov Ω ι} (x : VectorMG F P X a) (i : ι) (t : ℝ≥0) :
    MemLp (X i t) 2 P := by
  obtain ⟨K, _, cap⟩ := x.bound
  exact
    native_martingale_memLp_two_of_square_compensator (x.mg i)
      (by
        simpa only [pow_two] using
          (show
            Martingale (fun t ω => X i t ω * X i t ω - nativeMartingaleCompensator a i i t ω)
              F P
            from x.cov i i))
      (native_martingale_compensator_integrable (P := P) x.meas K cap i i) t

variable [Fintype ι]

/-- The stopped left-grid stochastic sum with `n + 1` time intervals. -/
abbrev grid (T : ℝ≥0) (H : Field Ω ι) (X : ι → Proc Ω) (n : ℕ) :=
  nativeMartingaleTruncatedGrid T H X (n + 1)

/-- A continuous martingale row integral obtained as the pointwise-in-time L² grid limit. -/
structure Row (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (H : Field Ω ι)
    (X : ι → Proc Ω) (I : Proc Ω) : Prop where
  mg : Martingale I F P
  cont : ∀ᵐ ω ∂P, Continuous (fun t => I t ω)
  zero : I 0 =ᵐ[P] 0
  sq : ∀ t, MemLp (I t) 2 P
  gs : ∀ n t, MemLp (grid T H X n t) 2 P
  approx :
    ∀ t, Tendsto (fun n => (gs n t).toLp (grid T H X n t)) atTop (𝓝 ((sq t).toLp (I t)))

theorem row_exists {X : ι → Proc Ω} {a : Cov Ω ι} (x : VectorMG F P X a) {H : Field Ω ι}
    (h : Regular F H) (T : ℝ≥0) : ∃ I : Proc Ω, Row F P T H X I := by
  obtain ⟨C, hC, b⟩ := h.bound
  obtain ⟨K, hK, c⟩ := x.bound
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) :=
    ae_of_all _ fun ω => continuous_pi (h.cont ω)
  obtain ⟨v, gs, lim, _, _, _⟩ :=
    native_martingale_uniform_L2_prefixes x.mg x.cov x.meas K hK c T H h.ad hc C hC b
  obtain ⟨I, _, w, hw, m, _, z, _, hi, _⟩ :=
    native_martingale_uniform_continuous_prefix x.mg x.cont x.cov x.meas K hK c T H h.ad hc C
      hC b
  let Z := fun t => (condExpL2 ℝ ℝ (F.le (min t T)) v : Lp ℝ 2 P)
  have eq (t : ℝ≥0) : I t =ᵐ[P] Z t := by
    have e := tendstoInMeasure_of_tendsto_Lp ((lim t).comp hw.tendsto_atTop)
    have g : TendstoInMeasure P (fun n => grid T H X (w n) t) atTop (Z t) :=
      e.congr (fun n => (gs (w n) t).coeFn_toLp) (EventuallyEq.rfl)
    have f : ∀ᵐ ω ∂P, Tendsto (fun n => grid T H X (w n) t ω) atTop (𝓝 (I t ω)) :=
      hi.mono fun ω hh => hh.2 t
    exact
      tendstoInMeasure_ae_unique
        (tendstoInMeasure_of_tendsto_ae (fun n => (gs (w n) t).aestronglyMeasurable) f) g
  have sq (t : ℝ≥0) : MemLp (I t) 2 P := (Lp.memLp (Z t)).ae_eq (eq t).symm
  refine ⟨I, m, hi.mono fun _ e => e.1, z, sq, gs, fun t => ?_⟩
  have e : (sq t).toLp (I t) = Z t := Lp.ext ((sq t).coeFn_toLp.trans (eq t))
  rw [e]
  exact lim t

end Bridge
end C201.AppendixB.Path
