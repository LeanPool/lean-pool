/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzCommonMovies

/-! The no-Poisson-tick term bounds the hidden mismatch on every
deterministic interval by the dominating traffic rate times its length. -/

@[expose] public section
noncomputable section




namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Palm A62U12.Mark A62U12.Physical A62U12.Accuracy
  Matrix NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem no_tick_lower (nm : (∑ x, rho A x) = 1) (d : ℝ≥0) (x : Site A) :
    1-(d:ℝ)*dom A≤forward A d x x := by
  let C := uniformClock A nm
  have h := poisson_kernel C d x x
  have lb := h.summable.le_tsum 0 (fun n _ => mul_nonneg (pm_nonneg ..) ((power_prob C n x).1 x))
  rw [h.tsum_eq] at lb
  have e : Real.exp (-((d:ℝ)*dom A))≤forward A d x x := by
    change _≤exp ((d:ℝ) • clockQ (uniformClock A nm)) x x at lb
    rw [genuine_clock] at lb
    have normalized : Real.exp (-(((d * ⟨dom A, (dom_pos A).le⟩ : ℝ≥0) : ℝ))) ≤
        forward A d x x := by
      simpa [pm, C, uniformClock, forward] using lb
    exact_mod_cast normalized
  linarith only [e,Real.add_one_le_exp (-((d:ℝ)*dom A))]
theorem mismatch_row (nm : (∑ x, rho A x) = 1) (d : ℝ≥0) (x : Site A) :
    (∑ y,if y=x then 0 else forward A d x y) ≤ (d:ℝ)*dom A := by
  classical
  have split (y : Site A) : (if y=x then 0 else forward A d x y)+(if y=x then forward A d x y else
    0)=forward A d x y := by split <;> simp_all
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => split y)
  rw [Finset.sum_add_distrib] at e
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  have eq : (∑ y,forward A d x y)=1 := (full_stochastic A nm d x).2
  linarith only [e,eq,no_tick_lower A nm d x]
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass (Site A)]
omit [MeasurableSingletonClass (A62U12.Physical.Site A)] in
omit [MeasurableSingletonClass (Physical.Site A)] in
theorem mismatch_bound (nm : (∑ x, rho A x) = 1) {μ : Measure (ℝ → Site A)}
    (law : hiddenLaw (physicalSkeleton A nm) μ) (a b : ℝ) (ab : a ≤ b) :
    μ {f | f a ≠ f b} ≤ ENNReal.ofReal ((b - a) * dom A) := by
  classical
  let d : ℝ≥0 := ⟨b - a, sub_nonneg.mpr ab⟩
  let E (x : Site A) := traceEvent [(a, ({ x } : Set (Site A))), (b, ({ x } : Set (Site A))ᶜ)]
  have sub : {f : ℝ → Site A | f a ≠ f b} ⊆ ⋃ x, E x := by
    intro f hf; apply mem_iUnion.mpr; refine ⟨f a, ?_⟩
    simp [E, traceEvent, Ne.symm hf]
  refine (measure_mono sub).trans ((measure_iUnion_le E).trans ?_)
  rw [tsum_fintype]
  have nn (x : Site A) : 0 ≤ rho A x := A.pi_nonneg ..
  have pos (x y : Site A) : 0 ≤ forward A d x y := (full_stochastic A nm d x).1 y
  have one (x : Site A) : μ (E x) ≤ ENNReal.ofReal (rho A x * ((b - a) * dom A)) := by
    let l : List (Obs (Site A)) := [(a, { x }), (b, ({ x } : Set (Site A))ᶜ)]
    have h :=
      hidden_weak_rectangles _ law
        (fun t x y => by by_cases e : x = y <;> simp [physical_instant A nm, e]) l
        (by simp [l, weakFrames, ab])
    change μ (E x) = _ at h; rw [h]
    simp only [l, traceMass, physicalSkeleton, physicalStep, mem_singleton_iff, mem_compl_iff,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ENNReal.ofReal_mul (nn x)]; apply mul_le_mul_right
    have p (y : Site A) : 0 ≤ (if y = x then 0 else forward A d x y) := by
      split <;>
        first
        | exact le_rfl
        | exact pos x y
    have w := ENNReal.ofReal_le_ofReal (mismatch_row A nm d x)
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => p y)] at w
    convert w using 1
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hh : y = x <;> simp [hh, d]
      rfl
    · rfl
  refine (Finset.sum_le_sum fun x _ => one x).trans ?_
  rw [←
    ENNReal.ofReal_sum_of_nonneg
      (fun x _ => mul_nonneg (nn x) (mul_nonneg (sub_nonneg.mpr ab) (dom_pos A).le)),
    ← Finset.sum_mul, nm, one_mul]
end A62U12.Path
