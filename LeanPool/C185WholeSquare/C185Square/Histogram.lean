/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Square.Field
public import LeanPool.C185WholeSquare.C185Square.Exposure

/-!
# Histogram in square
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace C185Square

variable {ι : Type*} [Fintype ι]

/-- Mass of the optional label `a` after encoding and marking one block. -/
def markProb {m : ℕ} (μ : Measure ℝ) (s : ℝ) (f : C185Fine.Cell m → Option ι) (a : Option ι) :=
  (oneBlock m μ).real ((f ∘ cell m s) ⁻¹' {a})

/-- Mass of the specified histogram of exclusive marks read from the square. -/
def squareHist (N m : ℕ) (μ : Measure ℝ) (s : ℝ) (f : C185Fine.Cell m → Option ι) (k : ι → ℕ) :=
  (grid N μ).real {x | C185Poisson.hist (fun b => f (readField N m (squareField N s x) b)) = k}

omit [Fintype ι] in
private theorem mark_fiber {m : ℕ} (s : ℝ) (f : C185Fine.Cell m → Option ι) (a : Option ι) :
    MeasurableSet ((f ∘ cell m s) ⁻¹' {a}) :=
  measurable_cell m s (Set.to_countable (f ⁻¹' {a})).measurableSet

private theorem mark_normalized {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (f : C185Fine.Cell m → Option ι) : ∑ a, markProb μ s f a = 1 := by
  simpa [markProb] using sum_measureReal_preimage_singleton (μ := oneBlock m μ)
    Finset.univ (f := f ∘ cell m s) (fun a _ => mark_fiber s f a)

theorem mark_sum_le {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (f : C185Fine.Cell m → Option ι) : C185Poisson.q (fun i => markProb μ s f (some i)) ≤ 1 := by
  have hh := mark_normalized μ s f
  rw [Fintype.sum_option] at hh
  have hn : 0 ≤ markProb μ s f none := measureReal_nonneg
  unfold C185Poisson.q
  linarith

/-- The exact pushforward for arbitrary exclusive marks read only from
the ternary square. In particular it holds for zeros and impossible counts. -/
theorem squareHist_eq (N m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (f : C185Fine.Cell m → Option ι) :
    squareHist N m μ s f = C185Poisson.trials (blocks N m) (fun i => markProb μ s f (some i)) := by
  classical
  let F := fun (x : Site N → ℝ) b => f (readField N m (squareField N s x) b)
  have fiber (w : Fin (blocks N m) → Option ι) :
      F ⁻¹' {w} = extract N m ⁻¹' univ.pi (fun b => (f ∘ cell m s) ⁻¹' {w b}) := by
    ext x
    simp [F,readField_eq,funext_iff]
  have hm (w : Fin (blocks N m) → Option ι) :
      MeasurableSet (univ.pi (fun b => (f ∘ cell m s) ⁻¹' {w b})) :=
    MeasurableSet.univ_pi fun b => mark_fiber s f (w b)
  have hmF (w) : MeasurableSet (F ⁻¹' {w}) := by
    rw [fiber]; exact (extract_preserves N m μ).measurable (hm w)
  have hw (a : Option ι) : markProb μ s f a = C185Poisson.wt (fun i => markProb μ s f (some i))
    a := by
    cases a with
    | some i => rfl
    | none =>
      have hh := mark_normalized μ s f
      rw [Fintype.sum_option] at hh
      change _ = 1 - ∑ i, markProb μ s f (some i)
      linarith
  have mass (w) : (grid N μ).real (F ⁻¹' {w}) =
      ∏ b, C185Poisson.wt (fun i => markProb μ s f (some i)) (w b) := by
    rw [fiber,(extract_preserves N m μ).measureReal_preimage (hm w).nullMeasurableSet]
    simp only [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun b _ => hw (w b)
  funext k
  let D := Finset.univ.filter (fun w : Fin (blocks N m) → Option ι => C185Poisson.hist w = k)
  have he : {x | C185Poisson.hist (F x) = k} = F ⁻¹' (↑D : Set _) := by ext; simp [D]
  change (grid N μ).real {x | C185Poisson.hist (F x) = k} = _
  rw [he,← sum_measureReal_preimage_singleton D (fun w _ => hmF w)]
  simp only [D,Finset.sum_filter,mass,C185Poisson.trials]

/-- Square-exposure law of small numbers for arbitrary exclusive labels. -/
theorem squareHist_poisson {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : C185Fine.Cell m → Option ι) {s : ℕ → ℝ} {B : ℝ≥0} {β : ι → ℝ≥0}
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 (B:ℝ)))
    (hβ : ∀ i, Tendsto (fun N => markProb μ (s N) f (some i)/s N^4) atTop (𝓝 (β i:ℝ))) :
    Tendsto (fun N => C185Poisson.tv (squareHist N m μ (s N) f)
      (C185Poisson.pois fun i => B^2/(m+1)*β i)) atTop (𝓝 0) := by
  simp_rw [squareHist_eq]
  exact C185Poisson.fourth_order_blocks (blocks_grow m) (hp.mono fun _ h => h.ne')
    (by simpa using block_exposure m hs hB) (fun _ _ => measureReal_nonneg)
    (fun _ => mark_sum_le ..) hβ

end C185Square
