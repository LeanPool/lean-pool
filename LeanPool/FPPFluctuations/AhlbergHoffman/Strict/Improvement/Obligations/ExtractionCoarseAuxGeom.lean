/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxData

/-!
# Helpers for `extraction_coarse`: the removed set and the retained geometry of the comparison path

`ordered_part` (through `OrderedProp`) applied to the `(A,B)` positions of the cuts of the coarse
structure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem count_map_filter_range (R : Finset ℕ) (F : ℕ → ℤ × ℤ) (k : ℤ × ℤ) (m' : ℕ) :
    (List.count k (((List.range m').filter (fun i => i ∉ R)).map F)) =
      ((Finset.range m' \ R).filter (fun i => F i = k)).card := by
  classical
  have h1 : (List.count k (((List.range m').filter (fun i => i ∉ R)).map F)) =
      (((List.range m').filter (fun i => i ∉ R ∧ F i = k))).length := by
    rw [List.count, List.countP_map, List.countP_filter, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro i _
    by_cases h : F i = k <;> by_cases h2 : i ∈ R <;> simp [h, h2]
  rw [h1]
  have h2 : (Finset.range m' \ R).filter (fun i => F i = k) =
      ((List.range m').filter (fun i => i ∉ R ∧ F i = k)).toFinset := by
    ext i
    simp [Finset.mem_sdiff, and_assoc]
  rw [h2, List.toFinset_card_of_nodup]
  exact List.Nodup.filter _ (List.nodup_range)

theorem abCoord_pieceDisp (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (c : ℕ →
  ℕ) (i : ℕ) :
    abCoord g (pieceDisp g n γ c i) =
      abPos g n (γ.support.getD (c (i + 1)) 0) - abPos g n (γ.support.getD (c i) 0) := by
  unfold pieceDisp abPos
  rw [smul_sub, WallStripAux.abCoord_sub]

theorem cell_close (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) :
    ‖cellCoord (cellOf g n v) - abPos g n v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := cellOf_spec g n v i
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.sub_apply]
  constructor <;> linarith [h.1, h.2]

theorem cell_close_of (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) (w : Fin 2 → ℝ) {B : ℝ}
    (h : ‖abPos g n v - w‖ ≤ B) : ‖cellCoord (cellOf g n v) - w‖ ≤ B + 1 := by
  have h1 := cell_close g n v
  have h2 : cellCoord (cellOf g n v) - w =
      (cellCoord (cellOf g n v) - abPos g n v) + (abPos g n v - w) := by abel
  rw [h2]
  linarith [norm_add_le (cellCoord (cellOf g n v) - abPos g n v) (abPos g n v - w)]

theorem mark_lt_support {g : RoadGeometry f} {n : ℕ+} {K : ℕ} {z : ℤ × ℤ} (γ : grid.Walk 0 z) {i s
  : ℕ}
    (h : exitMark g n (K : ℝ) γ (i + 1) = some s) : s < γ.support.length := by
  obtain ⟨_, _, _, h3, _⟩ := exitMark_succ_spec g n (K : ℝ) γ h
  exact h3


theorem retained_geometry (g : RoadGeometry f) (n : ℕ+) (K Hw : ℕ) (hHK : 4 * Hw + 8 ≤ K) (hH : 1 ≤
  Hw)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) (_hγ : γ.IsPath) (m' : ℕ) (t c ea : ℕ → ℕ)
    (d : CoarseGeom g n K Hw γ m' t c ea)
    (θ θ' B₀ Crem : ℝ) (_hs0 : 0 ≤ (g.s : ℝ)) (_hs : (g.s : ℝ) < 1 / 4) (hθ' : 0 < θ') (hθθ' : θ' <
      θ)
    (hθ : θ ≤ 1 / 2) (hB₀ : (Hw : ℝ) + 2 + 2 * (K : ℝ) ≤ B₀)
    (hord : OrderedProp (g.s : ℝ) θ θ' (K : ℝ) B₀ Crem)
    (N δ : ℝ) (hz0 : (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 0 ≤ 3 * N + 1)
    (hz1 : (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 1 ≤ δ * N + 1)
    (Hord : ℝ) (m₀ : ℕ) (hHord : 30 * (K : ℝ) + 6 * B₀ + 1 ≤ Hord)
    (hm₀ : 1 + 16 * (6 * (K : ℝ) + 6 * B₀) / (K : ℝ) ≤ (m₀ : ℝ)) :
    ∃ R : Finset ℕ, badSet g n θ' γ c m' ⊆ R ∧ R ⊆ Finset.range m' ∧
      (R.card : ℝ) ≤ Crem * ((badSet g n θ' γ c m').card : ℝ) ∧
      (∃ l : List (ℤ × ℤ),
        l = ((List.range m').filter (fun i => i ∉ R)).map (fun i => cellOf g n (γ.support.getD (c
          i) 0)) ∧
        (∀ k, l.count k ≤ m₀) ∧
        l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2,
          -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ (cellCoord p₂ - cellCoord p₁)) i) ∧
        ∀ k ∈ l, -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 0 ∧
          (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 0 ≤ 3 * N + Hord ∧
          -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 1 ∧
          (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 1 ≤ δ * N + Hord) ∧
      (∀ z' : ℤ × ℤ, (((Finset.range m' \ R).filter
        (fun i => cellOf g n (γ.support.getD (t i) 0) = z')).card : ℝ) ≤ (m₀ : ℝ)) ∧
      (∀ z' : ℤ × ℤ, (((Finset.range m' \ R).filter
        (fun i => cellOf g n (γ.support.getD (t (i + 1)) 0) = z')).card : ℝ) ≤ (m₀ : ℝ)) := by
  classical
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hHwR : (0 : ℝ) ≤ (Hw : ℝ) := Nat.cast_nonneg _
  set P : ℕ → Fin 2 → ℝ := fun i => abPos g n (γ.support.getD (c i) 0) with hP
  have hgap : ∀ i < m', (K : ℝ) / 2 ≤ ‖P (i + 1) - P i‖ ∧ ‖P (i + 1) - P i‖ ≤ 2 * (K : ℝ) := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := d.piece i hi
    exact ⟨h1, h2⟩
  have hbad : badSet g n θ' γ c m' ⊆ Finset.range m' := Finset.filter_subset _ _
  have hgood : ∀ i < m', i ∉ badSet g n θ' γ c m' → P (i + 1) - P i ∈ coneAB (g.s : ℝ) θ' := by
    intro i hi hib
    have hint : pieceDisp g n γ c i ∈ interior (coneSet g θ') := by
      by_contra h
      exact hib (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
    have h2 : pieceDisp g n γ c i ∈ coneSet g θ' := interior_subset hint
    have h3 : abCoord g (pieceDisp g n γ c i) ∈ coneAB (g.s : ℝ) θ' := h2
    rwa [abCoord_pieceDisp] at h3
  obtain ⟨R, hbR, hRr, hRcard, H⟩ := hord m' P hgap _ hbad hgood
  have hP0 : ‖P 0‖ ≤ 3 * (K : ℝ) := by
    have h := d.ends.1 (c 0) le_rfl
    rw [abDist, getD_support_zero, MarksOnPathAux.abPos_zero, sub_zero] at h
    exact h
  have hcm : c m' < γ.support.length :=
    lt_of_le_of_lt (d.cut_arc m' le_rfl).2.1 (mark_lt_support γ (d.exit m' le_rfl))
  have hPend : ‖P m' - abPos g n z‖ ≤ 3 * (K : ℝ) := by
    have hlen : γ.length < γ.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hcl : c m' ≤ γ.length := by
      have := hcm
      rw [SimpleGraph.Walk.length_support] at this
      omega
    have h := d.ends.2 γ.length hcl hlen
    rw [abDist, getD_support_length, norm_sub_rev] at h
    exact h
  have hcellc : ∀ i < m', ‖cellCoord (cellOf g n (γ.support.getD (c i) 0)) - P i‖ ≤ B₀ := by
    intro i _
    have := cell_close g n (γ.support.getD (c i) 0)
    have hB : (1 : ℝ) ≤ B₀ := by linarith
    exact this.trans hB
  have hcellt : ∀ i < m', ‖cellCoord (cellOf g n (γ.support.getD (t i) 0)) - P i‖ ≤ B₀ := by
    intro i hi
    have h1 := (d.cut_arc i hi.le).2.2
    rw [abDist] at h1
    have h2 := cell_close_of g n (γ.support.getD (t i) 0) (P i)
      (B := (Hw : ℝ) + 1) (by exact h1.le)
    have hB : (Hw : ℝ) + 1 + 1 ≤ B₀ := by linarith
    exact h2.trans hB
  have hcellt' : ∀ i < m', ‖cellCoord (cellOf g n (γ.support.getD (t (i + 1)) 0)) - P i‖ ≤ B₀ := by
    intro i hi
    have h1 := (d.cut_arc (i + 1) hi).2.2
    rw [abDist] at h1
    obtain ⟨_, h3, _⟩ := d.piece i hi
    rw [abDist] at h3
    have h4 : ‖abPos g n (γ.support.getD (t (i + 1)) 0) - P i‖ ≤ ((Hw : ℝ) + 1) + 2 * (K : ℝ) := by
      have e : abPos g n (γ.support.getD (t (i + 1)) 0) - P i =
          (abPos g n (γ.support.getD (t (i + 1)) 0) - P (i + 1)) + (P (i + 1) - P i) := by abel
      rw [e]
      have h5 : ‖abPos g n (γ.support.getD (t (i + 1)) 0) - P (i + 1)‖ ≤ (Hw : ℝ) + 1 := by
        exact h1.le
      linarith [norm_add_le (abPos g n (γ.support.getD (t (i + 1)) 0) - P (i + 1)) (P (i + 1) - P
        i)]
    have h2 := cell_close_of g n (γ.support.getD (t (i + 1)) 0) (P i) h4
    have hB : ((Hw : ℝ) + 1) + 2 * (K : ℝ) + 1 ≤ B₀ := by linarith
    exact h2.trans hB
  obtain ⟨hpair, hbox, hmult⟩ := H (abPos g n z) (fun i => cellOf g n (γ.support.getD (c i) 0)) hP0
    hPend hcellc
  obtain ⟨-, -, hmultT⟩ := H (abPos g n z) (fun i => cellOf g n (γ.support.getD (t i) 0)) hP0 hPend
    hcellt
  obtain ⟨-, -, hmultT'⟩ :=
    H (abPos g n z) (fun i => cellOf g n (γ.support.getD (t (i + 1)) 0)) hP0 hPend hcellt'
  refine ⟨R, hbR, hRr, hRcard, ⟨_, rfl, ?_, ?_, ?_⟩, fun z' => (hmultT z').trans hm₀,
    fun z' => (hmultT' z').trans hm₀⟩
  · intro k
    rw [count_map_filter_range]
    have := (hmult k).trans hm₀
    exact_mod_cast this
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_range (n := m')).filter _)
    intro a b ha hb hab i
    rw [List.mem_filter, List.mem_range] at ha hb
    have ha' : a ∈ Finset.range m' \ R := by simpa [Finset.mem_sdiff] using ha
    have hb' : b ∈ Finset.range m' \ R := by simpa [Finset.mem_sdiff] using hb
    have := hpair a ha' b hb' hab i
    linarith
  · intro k hk
    rw [List.mem_map] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    rw [List.mem_filter, List.mem_range] at ha
    have ha' : a ∈ Finset.range m' \ R := by simpa [Finset.mem_sdiff] using ha
    obtain ⟨h0, h0'⟩ := hbox a ha' 0
    obtain ⟨h1, h1'⟩ := hbox a ha' 1
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · linarith
    · linarith

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
