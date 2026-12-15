/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import LeanPool.C182DirectionalRank.C182TriadOp.DRE16
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FunProp

/-! # Pockets -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace C182TriadOp

open U22V


/-- The points lying in the pocket carried by their selected mark. -/
def taggedSet {d : ℕ} (S : Finset (Fin 3)) (Ω : Fin 3 → Set (Site d)) : Set (ProbePoint d S) :=
  {p | p.2 ∈ Ω p.1.val}

theorem taggedSet_measurable {d : ℕ} (S : Finset (Fin 3)) (Ω : Fin 3 → Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) : MeasurableSet (taggedSet S Ω) := by
  have eq : taggedSet S Ω = ⋃ i : S, ({i} : Set S) ×ˢ Ω i.val := by
    ext p
    simp [taggedSet]
  rw [eq]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (meas i.val)

theorem probe_integral_fibers {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (S : Finset (Fin 3)) (Ω : Fin 3 → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (g : ProbePoint d S → F) (hg : Integrable g (probeMeasure S Ω)) :
    (∫ p, g p ∂probeMeasure S Ω) = ∑ i : S, ∫ x in Ω i.val, g (i,x) := by
  let B := taggedSet S Ω
  let M := (Measure.count : Measure S).prod (volume : Measure (Site d))
  have hB : MeasurableSet B := taggedSet_measurable S Ω meas
  have hi : Integrable (B.indicator g) M := (integrable_indicator_iff hB).2 hg
  change (∫ p in B, g p ∂M) = _
  rw [← integral_indicator hB, integral_prod _ hi, integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [B,taggedSet,hx]

theorem probe_integrable_fibers {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (S : Finset (Fin 3)) (Ω : Fin 3 → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (g : ProbePoint d S → F) (hg : Integrable g (probeMeasure S Ω)) (i : S) :
    Integrable ((Ω i.val).indicator (fun x => g (i,x))) volume := by
  let B := taggedSet S Ω
  let M := (Measure.count : Measure S).prod (volume : Measure (Site d))
  have hB : MeasurableSet B := taggedSet_measurable S Ω meas
  have hi : Integrable (B.indicator g) M := (integrable_indicator_iff hB).2 hg
  have h := Measure.ae_count_iff.mp hi.prod_right_ae i
  apply h.congr
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [B,taggedSet,hx]

/-- Zero extension of the selected pocket L² field in its original
unscaled momentum coordinate. -/
def pocketZero {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (i : S) : Site d → ℂ :=
  (Ω i.val).indicator (fun x => f (i,x))

theorem pocketZero_integrable {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (i : S) : Integrable (pocketZero f i) := by
  let := finite_probeMeasure_of_bounded S Ω bound
  exact probe_integrable_fibers S Ω meas f ((Lp.memLp f).integrable (by norm_num)) i

theorem pocketZero_memLp {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (i : S) : MemLp (pocketZero f i) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (pocketZero_integrable meas bound f i).aestronglyMeasurable]
  have fq := (Lp.memLp f).integrable_norm_pow (p := 2) (by decide)
  have q := probe_integrable_fibers S Ω meas _ fq i
  apply q.congr
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [pocketZero,hx]

theorem pocketZero_energy {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (f : H2 (probeMeasure S Ω)) :
    ‖f‖ ^ 2 = ∑ i : S, ∫ x, ‖pocketZero f i x‖ ^ 2 := by
  rw [energy_L2, probe_integral_fibers S Ω meas _ ((Lp.memLp f).integrable_norm_pow (p := 2)
      (by decide))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_indicator (meas i.val)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω i.val <;> simp [pocketZero,hx]

/-- Embed the tagged pockets into the full spin-vector momentum field.
No orthogonality of distinct spin tags is assumed. -/
def fusedMomentum {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (f : H2 (probeMeasure S Ω)) (θ : ℝ) (s : Fin 3) (p : Site d) : ℂ :=
  ∑ i : S, unitPhaseTag (Complex.exp ((θ : ℂ) * Complex.I)) i.val s * pocketZero f i p

theorem fusedMomentum_integrable {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (θ : ℝ) (s : Fin 3) : Integrable (fusedMomentum f θ s) := by
  exact integrable_finsetSum _ (fun i _ => (pocketZero_integrable meas bound f i).const_mul _)

theorem fusedMomentum_memLp {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (f : H2 (probeMeasure S Ω)) (θ : ℝ) (s : Fin 3) : MemLp (fusedMomentum f θ s) 2 := by
  exact memLp_finsetSum _ (fun i _ => (pocketZero_memLp meas bound f i).const_mul _)

theorem fusedMomentum_point_energy {d : ℕ} {S : Finset (Fin 3)} {Ω : Fin 3 → Set (Site d)}
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (f : H2 (probeMeasure S Ω)) (θ : ℝ) (p : Site d) :
    (∑ s : Fin 3, ‖fusedMomentum f θ s p‖ ^ 2) =
      ∑ i : S, ‖pocketZero f i p‖ ^ 2 := by
  classical
  by_cases occurs : ∃ i : S, p ∈ Ω i.val
  · obtain ⟨i,hi⟩ := occurs
    have zeros (j : S) (hj : j ≠ i) : pocketZero f j p = 0 := by
      have hj' : j.val ≠ i.val := fun e => hj (Subtype.ext e)
      have ho : p ∉ Ω j.val := fun h => Set.disjoint_left.mp (sep hj') h hi
      simp [pocketZero,ho]
    let u := unitPhaseTag (Complex.exp ((θ : ℂ) * Complex.I)) i.val
    have one (s : Fin 3) : fusedMomentum f θ s p = u s * pocketZero f i p := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hji => by rw [zeros j hji,mul_zero])
    have norm : ∑ s : Fin 3, ‖u s‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_unitPhaseTag (Complex.norm_exp_ofReal_mul_I θ)]
      simp
    simp_rw [one,norm_mul,mul_pow,← Finset.sum_mul,norm,one_mul]
    symm
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hji => by rw [zeros j hji,norm_zero,zero_pow (by decide)])
  · have all (j : S) : pocketZero f j p = 0 := by
      simp [pocketZero,show p ∉ Ω j.val from fun hj => occurs ⟨j,hj⟩]
    simp [fusedMomentum,all]

end C182TriadOp
