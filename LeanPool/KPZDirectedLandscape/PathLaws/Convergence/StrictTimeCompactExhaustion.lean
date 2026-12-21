/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! # Compact sets in the strict-time domain -/

@[expose] public section

open Set

namespace PathLaws

/-- The closed bounded windows used for the strict-time domain in DOV §11. -/
def strictTimeCompact (m : ℕ) : Set (Fin 4 → ℝ) :=
  {z | (∀ i, |z i| ≤ (m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ z 3 - z 2}

/-- The strict-time windows are compact, as required for the exhaustion in DOV §11. -/
theorem isCompact_strictTimeCompact (m : ℕ) : IsCompact (strictTimeCompact m) := by
  -- The coordinate bounds form a compact product of closed intervals.
  have hc : IsCompact (Set.pi univ (fun _ : Fin 4 => Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  -- The lower bound on the time gap is a closed condition.
  apply hc.of_isClosed_subset
  · change IsClosed ({z : Fin 4 → ℝ | ∀ i, |z i| ≤ (m : ℝ) + 1} ∩
        {z : Fin 4 → ℝ | 1 / ((m : ℝ) + 1) ≤ z 3 - z 2})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le ((show Continuous (fun z : Fin 4 → ℝ => z i) from
        continuous_apply i).abs) continuous_const
    · exact isClosed_le continuous_const ((show Continuous (fun z : Fin 4 → ℝ => z 3) from
      continuous_apply 3).sub (continuous_apply 2))
  · intro z hz
    simp only [mem_pi, mem_univ, true_implies, mem_Icc]
    exact fun i => abs_le.mp (hz.1 i)

/-- Each window belongs to the strict-time domain of DOV §11. -/
theorem strictTimeCompact_subset_domain (m : ℕ) :
    strictTimeCompact m ⊆ {z : Fin 4 → ℝ | z 2 < z 3} := by
  intro z hz
  -- The prescribed inverse gap is strictly positive.
  have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hg := hz.2
  change z 2 < z 3
  linarith

/-- Each DOV §11 window lies in the interior of the next window. -/
theorem strictTimeCompact_subset_interior_succ (m : ℕ) :
    strictTimeCompact m ⊆ interior (strictTimeCompact (m + 1)) := by
  intro z hz
  -- Strictly relaxed coordinate and gap bounds define an open neighborhood.
  let U : Set (Fin 4 → ℝ) := {w | (∀ i, |w i| < (m : ℝ) + 2) ∧
    1 / ((m : ℝ) + 2) < w 3 - w 2}
  have ho : IsOpen U := by
    change IsOpen ({w : Fin 4 → ℝ | ∀ i, |w i| < (m : ℝ) + 2} ∩
      {w : Fin 4 → ℝ | 1 / ((m : ℝ) + 2) < w 3 - w 2})
    apply IsOpen.inter
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt
        ((show Continuous (fun w : Fin 4 → ℝ => w i) from continuous_apply i).abs)
        continuous_const
    · exact isOpen_lt continuous_const
        ((show Continuous (fun w : Fin 4 → ℝ => w 3) from continuous_apply 3).sub
          (continuous_apply 2))
  have hgap : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have hzU : z ∈ U := by
    refine ⟨fun i => ?_, hgap.trans_le hz.2⟩
    linarith [hz.1 i]
  apply (mem_interior_iff_mem_nhds).2
  apply Filter.mem_of_superset (ho.mem_nhds hzU)
  intro w hw
  change (∀ i, |w i| ≤ ((m + 1 : ℕ) : ℝ) + 1) ∧
    1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ w 3 - w 2
  push_cast
  refine ⟨fun i => by linarith [hw.1 i], ?_⟩
  have he : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
  rw [he]
  exact hw.2.le

/-- The DOV §11 windows are increasing. -/
theorem monotone_strictTimeCompact : Monotone strictTimeCompact := by
  -- Interior inclusion gives each successive set inclusion.
  apply monotone_nat_of_le_succ
  intro m z hz
  exact interior_subset (strictTimeCompact_subset_interior_succ m hz)

/-- Every point in the strict-time domain belongs to a DOV §11 window. -/
theorem exists_mem_strictTimeCompact {z : Fin 4 → ℝ} (h : z 2 < z 3) :
    ∃ m, z ∈ strictTimeCompact m := by
  -- Choose indices for the positive gap and the coordinate bound separately.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  refine ⟨max n k, ?_, ?_⟩
  · intro i
    have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    have hm : (k : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_right n k
    linarith
  · have hm : (n : ℝ) + 1 ≤ (max n k : ℕ) + 1 := by
      have hnm : (n : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_left n k
      linarith
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hi : 1 / ((max n k : ℕ) + 1 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hp hm
    exact hi.trans hn.le

/-- Every compact subset of the strict-time domain lies in one DOV §11 window. -/
theorem IsCompact.subset_strictTimeCompact {A : Set (Fin 4 → ℝ)}
    (hA : IsCompact A) (hdom : A ⊆ {z | z 2 < z 3}) :
    ∃ m, A ⊆ strictTimeCompact m := by
  -- The interiors cover the domain, so compactness gives finitely many windows.
  have hcover : A ⊆ ⋃ m, interior (strictTimeCompact m) := by
    intro z hz
    obtain ⟨m, hm⟩ := exists_mem_strictTimeCompact (hdom hz)
    exact mem_iUnion.mpr ⟨m + 1, strictTimeCompact_subset_interior_succ m hm⟩
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover
    (fun m => interior (strictTimeCompact m)) (fun _ => isOpen_interior) hcover
  -- Monotonicity absorbs the finite family into its largest index.
  refine ⟨F.sup id, ?_⟩
  intro z hz
  obtain ⟨m, hm, hz'⟩ := mem_iUnion₂.mp (hF hz)
  exact monotone_strictTimeCompact (Finset.le_sup (f := id) hm) (interior_subset hz')

/-- Around every strict-time point there is a separated physical rectangle
whose open interior contains the point, as used in DOV §11. -/
theorem exists_strictTime_rectangle {z : Fin 4 → ℝ} (h : z 2 < z 3) :
    ∃ R a b c d : ℝ, 0 ≤ R ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      -R < z 0 ∧ z 0 < R ∧ -R < z 1 ∧ z 1 < R ∧
      a < z 2 ∧ z 2 < b ∧ c < z 3 ∧ z 3 < d := by
  -- Use a quarter of the time gap and a common spatial bound.
  let δ : ℝ := (z 3 - z 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨|z 0| + |z 1| + 1, z 2 - δ, z 2 + δ, z 3 - δ, z 3 + δ, ?_⟩
  have h0 := abs_nonneg (z 0)
  have h1 := abs_nonneg (z 1)
  have h2 := neg_abs_le (z 0)
  have h3 := le_abs_self (z 0)
  have h4 := neg_abs_le (z 1)
  have h5 := le_abs_self (z 1)
  dsimp [δ] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Compact subsets of the strict-time domain admit finitely many separated
physical rectangles with open interiors covering the set (DOV §11). -/
theorem IsCompact.exists_finite_strictTime_rectangles {A : Set (Fin 4 → ℝ)}
    (hA : IsCompact A) (hdom : A ⊆ {z | z 2 < z 3}) :
    ∃ (F : Finset A) (R a b c d : A → ℝ),
      (∀ j ∈ F, 0 ≤ R j ∧ a j ≤ b j ∧ b j < c j ∧ c j ≤ d j) ∧
      ∀ z ∈ A, ∃ j ∈ F,
        -R j < z 0 ∧ z 0 < R j ∧ -R j < z 1 ∧ z 1 < R j ∧
        a j < z 2 ∧ z 2 < b j ∧ c j < z 3 ∧ z 3 < d j := by
  classical
  -- Select a separated rectangle around each point of the compact set.
  have hex (j : A) := exists_strictTime_rectangle (hdom j.property)
  choose R a b c d hR hab hbc hcd h0 h0' h1 h1' h2 h2' h3 h3' using hex
  let U (j : A) : Set (Fin 4 → ℝ) := {z |
    -R j < z 0 ∧ z 0 < R j ∧ -R j < z 1 ∧ z 1 < R j ∧
      a j < z 2 ∧ z 2 < b j ∧ c j < z 3 ∧ z 3 < d j}
  have hU (j : A) : IsOpen (U j) := by
    dsimp [U]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt (continuous_apply 2) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 3)).inter
        (isOpen_lt (continuous_apply 3) continuous_const)))))))
  have hcover : A ⊆ ⋃ j, U j := by
    intro z hz
    let j : A := ⟨z, hz⟩
    exact mem_iUnion.mpr ⟨j, h0 j, h0' j, h1 j, h1' j, h2 j, h2' j, h3 j, h3' j⟩
  -- Compactness reduces the open cover to finitely many rectangles.
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover U hU hcover
  refine ⟨F, R, a, b, c, d, ?_, ?_⟩
  · exact fun j _ => ⟨hR j, hab j, hbc j, hcd j⟩
  · intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hF hz)
    exact ⟨j, hj, hzj⟩

end PathLaws
