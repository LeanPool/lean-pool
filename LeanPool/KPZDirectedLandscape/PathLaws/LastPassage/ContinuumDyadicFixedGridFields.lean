/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicFiniteBlockLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # Continuum dyadic fixed grid fields -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Strict integer intervals indexing the fixed dyadic grid in DOV `L:landscape-S`. -/
abbrev ContinuumGridInterval := {p : ℤ × ℤ // p.1 < p.2}

/-- Number of interior seams in a strict integer interval. -/
def continuumGridSeams (p : ContinuumGridInterval) : ℕ :=
  (p.val.2 - p.val.1).toNat - 1

/-- The whole-sheet fold of the actual adjacent integer-indexed fields. -/
def continuumGridField
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (ω : ℤ → C(ℝ × ℝ, ℝ)) (p : ContinuumGridInterval) : C(ℝ × ℝ, ℝ) :=
  continuumFiniteBlockFold comp (continuumGridSeams p)
    (fun i => ω (p.val.1 + (i.val : ℤ)))

/-- The fixed-grid field is measurable, by `measurable_continuumFiniteBlockFold`. -/
theorem measurable_continuumGridField
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) : Measurable (continuumGridField comp) := by
  apply Measurable.of_eval
  intro p
  exact (measurable_continuumFiniteBlockFold comp hc _).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)

private theorem grid_indep (μ : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure μ]
    (p : ContinuumGridInterval) :
    iIndepFun (fun i : Fin (continuumGridSeams p + 1) =>
      fun ω : ℤ → C(ℝ × ℝ, ℝ) => ω (p.val.1 + (i.val : ℤ)))
      (Measure.infinitePi (fun _ : ℤ => μ)) := by
  apply (iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)).precomp
  intro i j h
  apply Fin.ext
  change p.val.1 + (i.val : ℤ) = p.val.1 + (j.val : ℤ) at h
  have : (i.val : ℤ) = (j.val : ℤ) := by omega
  exact_mod_cast this

private theorem grid_law (μ : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure μ]
    (p : ContinuumGridInterval) (i : Fin (continuumGridSeams p + 1)) :
    HasLaw (fun ω : ℤ → C(ℝ × ℝ, ℝ) => ω (p.val.1 + (i.val : ℤ))) μ
      (Measure.infinitePi (fun _ : ℤ => μ)) := by
  exact ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩

/-- Each fixed-grid whole sheet has its finite-block law, by
`continuumFiniteBlockFold_hasLaw`. -/
theorem continuumGridField_hasLaw
    (η : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (p : ContinuumGridInterval) :
    HasLaw (fun ω => continuumGridField comp ω p) (η (continuumGridSeams p))
      (Measure.infinitePi (fun _ : ℤ => η 0)) := by
  exact continuumFiniteBlockFold_hasLaw _ η comp hc hcomp _ _
    (fun _ => measurable_pi_apply _) (grid_indep (η 0) p) (grid_law (η 0) p)

/-- All fixed-grid blocks simultaneously attain their finite path maximum, by
`continuumFiniteBlockFold_attains`. -/
theorem continuumGridField_attains
    (η : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (hmax : ∀ n, ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ => η 0), ∀ p : ContinuumGridInterval, ∀ x y : ℝ,
      ∃ z : Fin (continuumGridSeams p) → ℝ,
        continuumFinitePathSum x y (fun i => ω (p.val.1 + (i.val : ℤ))) z =
          continuumGridField comp ω p (x, y) ∧
        ∀ w : Fin (continuumGridSeams p) → ℝ, continuumFinitePathSum x y (fun i => ω (p.val.1 +
          (i.val : ℤ))) w ≤
          continuumGridField comp ω p (x, y) := by
  simp only [ae_all_iff]
  intro p
  exact continuumFiniteBlockFold_attains _ η comp hc hcomp hmax _ _
    (fun _ => measurable_pi_apply _) (grid_indep (η 0) p) (grid_law (η 0) p)

/-- A strict interval has exactly one more edge than interior seams, as in DOV
`L:landscape-S`. -/
theorem continuumGridSeams_add_one (p : ContinuumGridInterval) :
    continuumGridSeams p + 1 = (p.val.2 - p.val.1).toNat := by
  unfold continuumGridSeams
  have h : 0 < (p.val.2 - p.val.1).toNat := by have := p.property; omega
  omega

/-- Splitting a strict integer interval adds its child seam counts and the
cut seam, as in DOV `L:landscape-S`. -/
theorem continuumGridSeams_split (i j k : ℤ) (hij : i < j) (hjk : j < k) :
    continuumGridSeams ⟨(i, k), lt_trans hij hjk⟩ =
      continuumGridSeams ⟨(i, j), hij⟩ + continuumGridSeams ⟨(j, k), hjk⟩ + 1 := by
  unfold continuumGridSeams
  change (k - i).toNat - 1 = (j - i).toNat - 1 + ((k - j).toNat - 1) + 1
  have h₁ : 0 < (j - i).toNat := by omega
  have h₂ : 0 < (k - j).toNat := by omega
  have h₃ : (k - i).toNat = (j - i).toNat + (k - j).toNat := by omega
  omega

/-- The simultaneous rational reconstruction follows from the attained finite
maximum via `continuumFiniteReconstruction_eq_of_max`. -/
theorem continuumGridField_reconstruction
    (η : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (hmax : ∀ n, ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ => η 0), ∀ p : ContinuumGridInterval, ∀ x y : ℝ,
      continuumFiniteReconstruction x y (fun i : Fin (continuumGridSeams p + 1) => ω (p.val.1 +
        (i.val : ℤ))) =
        continuumGridField comp ω p (x, y) := by
  filter_upwards [continuumGridField_attains η comp hc hcomp hmax] with ω h
  intro p x y
  obtain ⟨z, hz, hb⟩ := h p x y
  rw [continuumFiniteReconstruction_eq_of_max x y _ z (fun w => by rw [hz]; exact hb w), hz]

private theorem grid_path_cast {m n : ℕ} (e : m = n) (x y : ℝ)
    (g : Fin (n + 1) → C(ℝ × ℝ, ℝ)) (z : Fin m → ℝ) :
    continuumFinitePathSum x y (fun t => g (Fin.cast (congrArg (· + 1) e) t)) z =
      continuumFinitePathSum x y g (fun t => z (Fin.cast e.symm t)) := by
  subst n
  rfl

/-- The fixed-grid fields obey the attained metric law simultaneously, as in
DOV `L:landscape-S`, using `continuumFinitePathSum_split` and
`continuumFinitePathSum_join_seams`. -/
theorem continuumGridField_metric
    (η : ℕ → Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure (η 0)]
    (comp : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hc : Measurable comp) (hcomp : ∀ n, ((η 0).prod (η n)).map comp = η (n + 1))
    (hmax : ∀ n, ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x, z) + p.2 (z, y) ≤ comp p (x, y)) ∧
        ∃ z, p.1 (x, z) + p.2 (z, y) = comp p (x, y)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ => η 0),
      ∀ (i j k : ℤ) (hij : i < j) (hjk : j < k) (x y : ℝ),
        (∀ s : ℝ, continuumGridField comp ω ⟨(i, j), hij⟩ (x, s) +
          continuumGridField comp ω ⟨(j, k), hjk⟩ (s, y) ≤
          continuumGridField comp ω ⟨(i, k), lt_trans hij hjk⟩ (x, y)) ∧
        ∃ s : ℝ, continuumGridField comp ω ⟨(i, j), hij⟩ (x, s) +
          continuumGridField comp ω ⟨(j, k), hjk⟩ (s, y) =
          continuumGridField comp ω ⟨(i, k), lt_trans hij hjk⟩ (x, y) := by
  filter_upwards [continuumGridField_attains η comp hc hcomp hmax] with ω h
  intro i j k hij hjk x y
  let a := continuumGridSeams ⟨(i, j), hij⟩
  let b := continuumGridSeams ⟨(j, k), hjk⟩
  let n := continuumGridSeams ⟨(i, k), lt_trans hij hjk⟩
  have hn : a + (b + 1) = n := by
    dsimp [a, b, n]
    have := continuumGridSeams_split i j k hij hjk
    omega
  let f : Fin ((a + (b + 1)) + 1) → C(ℝ × ℝ, ℝ) :=
    fun t => ω (i + ((Fin.cast (congrArg (· + 1) hn) t).val : ℤ))
  have hleft : (fun t : Fin (a + 1) =>
      f (Fin.cast (by omega) (t.castAdd (b + 1)))) =
      (fun t => ω (i + (t.val : ℤ))) := by
    funext t
    simp only [f, Fin.val_cast, Fin.val_castAdd]
  have hlen : ((a + 1 : ℕ) : ℤ) = j - i := by
    have ht := continuumGridSeams_add_one ⟨(i, j), hij⟩
    change a + 1 = (j - i).toNat at ht
    rw [ht, Int.toNat_of_nonneg (by omega)]
  have hright : (fun t : Fin (b + 1) =>
      f (Fin.cast (by omega) (Fin.natAdd (a + 1) t))) =
      (fun t => ω (j + (t.val : ℤ))) := by
    funext t
    simp only [f, Fin.val_cast, Fin.val_natAdd, Nat.cast_add]
    apply congrArg ω
    omega
  have htransport (z : Fin (a + (b + 1)) → ℝ) :
      continuumFinitePathSum x y f z =
        continuumFinitePathSum x y (fun t : Fin (n + 1) => ω (i + (t.val : ℤ)))
          (fun t => z (Fin.cast hn.symm t)) := by
    exact grid_path_cast hn x y (fun t => ω (i + (t.val : ℤ))) z
  -- Split a full maximizer at the prescribed seam.
  obtain ⟨z, hz, hbound⟩ := h ⟨(i, k), lt_trans hij hjk⟩ x y
  let w : Fin (a + (b + 1)) → ℝ := fun t => z (Fin.cast hn t)
  let l : Fin a → ℝ := fun t => w (t.castAdd (b + 1))
  let r : Fin (b + 1) → ℝ := fun t => w (Fin.natAdd a t)
  have hw : Fin.append l (Fin.cons (r 0) (Fin.tail r)) = w := by
    rw [Fin.cons_self_tail]
    exact Fin.append_castAdd_natAdd
  have hfull : continuumFinitePathSum x y f w =
      continuumGridField comp ω ⟨(i, k), lt_trans hij hjk⟩ (x, y) := by
    rw [htransport]
    simpa [w] using hz
  have hfullbound (v : Fin (a + (b + 1)) → ℝ) :
      continuumFinitePathSum x y f v ≤
        continuumGridField comp ω ⟨(i, k), lt_trans hij hjk⟩ (x, y) := by
    rw [htransport]
    exact hbound _
  constructor
  · -- Glue maximizing child tuples at every prescribed seam.
    intro s
    obtain ⟨l', hl', _⟩ := h ⟨(i, j), hij⟩ x s
    obtain ⟨r', hr', _⟩ := h ⟨(j, k), hjk⟩ s y
    obtain ⟨v, hv, _, _, _⟩ := continuumFinitePathSum_join_seams s l' r'
    have hb := hfullbound v
    rw [hv, continuumFinitePathSum_split, hleft, hright, hl', hr'] at hb
    exact hb
  · refine ⟨r 0, ?_⟩
    have hs := hfull
    rw [← hw, continuumFinitePathSum_split, hleft, hright] at hs
    obtain ⟨_, _, hlbound⟩ := h ⟨(i, j), hij⟩ x (r 0)
    have hl := hlbound l
    obtain ⟨_, _, hrbound⟩ := h ⟨(j, k), hjk⟩ (r 0) y
    have hr := hrbound (Fin.tail r)
    have hb := add_le_add hl hr
    obtain ⟨l', hl', _⟩ := h ⟨(i, j), hij⟩ x (r 0)
    obtain ⟨r', hr', _⟩ := h ⟨(j, k), hjk⟩ (r 0) y
    have hb' := hfullbound (Fin.append l' (Fin.cons (r 0) r'))
    rw [continuumFinitePathSum_split, hleft, hright, hl', hr'] at hb'
    linarith

end PathLaws.DL
