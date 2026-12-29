/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Prices
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Finw09
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Finw08
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! Sparse comparison inside a band of whole layers in the cylinder (pl:4117). -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set Filter CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

variable {μ : PtNorm 1} {t : ℝ} {L m : ℕ} {κ : ℤ} {h : ℝ} {D : EReal} {φ : ℤ → ℤ → EReal}

/-- The candidate walk uses no edge of the forbidden set `S`. -/
def CylinderCandidate.avoids (w : CylinderCandidate μ t L m κ h D φ) (S : Set (Edge 1)) : Prop :=
  ∀ e ∈ walkEdgeSet w.val.2.2, e ∉ S

/-- Infimum of the candidate costs over walks avoiding the edge set `S`. -/
noncomputable def cylinderAvoidingValue (S : Set (Edge 1)) : Config 1 → ℝ :=
  separateInf (fun w : CylinderCandidate μ t L m κ h D φ => fun _ =>
    w.avoids S) cylinderCandidateCost

/-- Witness event comparing the unrestricted cylinder cost with the cost avoiding a band. -/
noncomputable def cylinderBandEvent (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (φ : ℤ → ℤ → EReal) (a : ℤ) (s : ℕ) (h' R d : ℝ) : Set (Config 1) :=
  compareWitnessEvent
    (src := fun w : CylinderCandidate μ t L m κ h D φ => cutSite L κ w.val.1)
    (tgt := fun w => cutSite L (κ + m) w.val.2.1)
    (fun w => w.val.2.2) (fun _ _ => True) cylinderCandidateCost
    (fun ω => (cylinderValue μ t L m κ h D φ ω).toReal)
    (cylinderAvoidingValue (μ := μ) (t := t) (L := L) (m := m) (κ := κ)
      (h := h) (D := D) (φ := φ) (bandBox t h' a s (2 * R * scaleW μ s t))) μ t h' R d a s

private theorem cylinder_replacement {b c : ℤ} (hL : 1 ≤ L) (hkb : κ ≤ b)
    (hbc : b ≤ c) (hcm : c ≤ κ + m)
    (w : CylinderCandidate μ t L m κ h D φ) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk (cutSite L κ w.val.1) x)
    (q q' : (latticeGraph 1).Walk x y)
    (r : (latticeGraph 1).Walk y (cutSite L (κ + m) w.val.2.1))
    (happ : w.val.2.2 = p.append (q.append r))
    (hx : x.1 = b * L) (hy : y.1 = c * L)
    (hq' : IsCutCrossing L x y q')
    (hregion : ∀ z ∈ q'.support, z ∈ cylinderRegion μ t L m κ h D) :
    ∃ w' : CylinderCandidate μ t L m κ h D φ,
      ∀ ω ω' : Config 1, ω' ≤ ω →
        cylinderCandidateCost w' ω' ≤ cylinderCandidateCost w ω - walkCost ω q + walkCost ω' q' :=
          by
  classical
  have hp := (cylinder_path_split_layers hL hkb (hbc.trans hcm) hx p (q.append r)
    (happ ▸ w.property.2.1) (happ ▸ w.property.1)).1
  have hr := (cylinder_path_split_layers hL (hkb.trans hbc) hcm hy (p.append q) r
    (by rw [← Walk.append_assoc, ← happ]; exact w.property.2.1)
    (by rw [← Walk.append_assoc, ← happ]; exact w.property.1)).2
  obtain ⟨b', c', hx', hy', hq'⟩ := hq'
  have hLZ : (L : ℤ) ≠ 0 := by omega
  have hb' : b' = b := (mul_left_inj' hLZ).mp (hx'.symm.trans hx)
  have hc' : c' = c := (mul_left_inj' hLZ).mp (hy'.symm.trans hy)
  subst b' c'
  let Q := p.append (q'.append r)
  have hQ : IsLayeredWalk L κ (κ + m) Q := hp.append hkb (hbc.trans hcm) (hq'.append hbc hcm hr)
  have hQR (z : Vertex 1) (hz : z ∈ Q.support) : z ∈ cylinderRegion μ t L m κ h D := by
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact w.property.2.2.1 z (happ ▸ (Walk.support_subset_support_append_left _ _ hz))
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact hregion z hz
    · exact w.property.2.2.1 z (happ ▸ (Walk.support_subset_support_append_right _ _
        (Walk.support_subset_support_append_right q r hz)))
  have hs := Q.darts_bypass_sublist_darts
  let w' : CylinderCandidate μ t L m κ h D φ :=
    ⟨⟨w.val.1, w.val.2.1, Q.bypass⟩,
      ⟨fun d hd => hQ.1 d (hs.subset hd), hQ.2.sublist (hs.map _)⟩,
      Q.bypass_isPath, fun _ hz => hQR _ (Q.support_bypass_subset_support hz), w.property.2.2.2⟩
  refine ⟨w', fun ω ω' hle => ?_⟩
  have h₁ : reducedCost μ t (deriv (slopeCost μ) t) ω' Q.bypass ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω' Q :=
    sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_bypass_le ω' Q)) _
  have h₂ := separate_replacement_le μ t (deriv (slopeCost μ) t) hle p q q' r
  rw [← happ] at h₂
  change (φ w.val.1 w.val.2.1).toReal + _ ≤ (φ w.val.1 w.val.2.1).toReal +
    reducedCost μ t (deriv (slopeCost μ) t) ω w.val.2.2 - walkCost ω q + walkCost ω' q'
  linarith only [h₁, h₂]

private theorem cylinder_compare_floor {q L n j : ℕ} (hqn : n ≤ q) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hsize : 4 * n ≤ q) {b : ℤ} (hj : j < n) :
    let l := q * L / n
    let q' := (j + 1) * q / n - j * q / n
    (cutPartition L b q n (j + 1) - cutPartition L b q n j).toNat = q' * L ∧
    l ≤ 2 * (q' * L) ∧ q' * L ≤ 3 * l := by
  intro l q'
  obtain ⟨_, _, hcuts⟩ := cutPartition_spec L b q n hn hqn
  obtain ⟨hlo, hhi, hdiff⟩ := hcuts j hj
  rw [hdiff] at hlo hhi ⊢
  push_cast at hlo hhi
  have hfloor : l = ⌊(q : ℝ) * L / n⌋₊ := by
    rw [← Nat.cast_mul, Nat.floor_div_natCast, Nat.floor_natCast]
  have hl₀ : (l : ℝ) ≤ q * L / n := hfloor ▸ Nat.floor_le (by positivity)
  have hl₁ : (q : ℝ) * L / n < l + 1 := hfloor ▸ Nat.lt_floor_add_one _
  have h4 : 4 ≤ l := (Nat.le_div_iff_mul_le hn).mpr (hsize.trans (Nat.le_mul_of_pos_right _ hL))
  refine ⟨Int.toNat_natCast _, ?_, ?_⟩
  · have hh : (l : ℝ) ≤ 2 * ((q' * L : ℕ) : ℝ) := by
      rw [mul_comm (2 : ℝ), ← div_div] at hlo
      dsimp only [q']
      push_cast
      linarith only [hlo, hl₀]
    exact_mod_cast hh
  · have h4' : (4 : ℝ) ≤ l := by exact_mod_cast h4
    have hh : ((q' * L : ℕ) : ℝ) ≤ 3 * l := by
      rw [mul_div_assoc] at hhi
      dsimp only [q']
      push_cast
      linarith only [hhi, hl₁, h4']
    exact_mod_cast hh

/-- The probability of a cheap near-minimizing cylinder crossing inside one comparison band,
when the avoiding infimum is close to the global value. -/
theorem cylinder_bandEvent_le_of_useful
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ γ A : ℝ, 0 < γ ∧ 0 < A ∧ ∃ N n₀ k₀ : ℕ, 1 ≤ N ∧ 1 ≤ n₀ ∧ 1 ≤ k₀ ∧
    ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal) (φ : ℤ → ℤ → EReal),
    ∀ (b : ℤ) (q n : ℕ) (R d h' : ℝ),
    let L := k ^ 19
    let a : ℤ := b * L
    let s := q * L
    κ ≤ b → b + q ≤ κ + m → n₀ ≤ n → N * n ≤ q →
    (s : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
    1 ≤ R → R ≤ (n : ℝ) ^ γ → 0 < d → d ≤ scaleR μ s t / (20 * Real.sqrt n) →
    (∀ z : Vertex 1, a ≤ z.1 → z.1 ≤ a + s → |lineOffset t h' z| ≤ 2 * R * scaleW μ s t →
      z ∈ cylinderRegion μ t L m κ h D) →
    (∀ᵐ ω ∂P, (∀ w : CylinderCandidate μ t L m κ h D φ,
      (cylinderValue μ t L m κ h D φ ω).toReal ≤ cylinderCandidateCost w ω) ∧
      ∃ w : CylinderCandidate μ t L m κ h D φ,
        cylinderCandidateCost w ω = (cylinderValue μ t L m κ h D φ ω).toReal) →
    P (cylinderBandEvent μ t L m κ h D φ a s h' R d) ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-γ)) := by
  obtain ⟨γ, B, hγ, hB, hcompare⟩ := compare_partition_of_useful F hU P hP μ hμ
  obtain ⟨L₀, pstar, hL₀, hpstar, q₀, k₀, hbox⟩ :=
    layeredBoxEvent_prob_of_useful F hU P hP μ hμ B hB
  obtain ⟨A, C₀, hA, _, n₀, hcompare⟩ := hcompare L₀ pstar hpstar
  let N := max 4 (max q₀ ⌈C₀⌉₊)
  refine ⟨γ, A, hγ, hA, N, max 1 n₀, max 1 k₀, ?_, le_max_left _ _, le_max_left _ _, ?_⟩
  · exact (show 1 ≤ 4 by decide).trans (le_max_left _ _)
  intro k hk t ht m κ h D φ b q n R d h' L a s hb hbm hn₀ hN hs hR hRn hd hd' hreg hmin
  have hL : 1 ≤ L := Nat.one_le_pow _ _ ((le_max_left _ _).trans hk)
  have hn : 1 ≤ n := (le_max_left _ _).trans hn₀
  have hnq : n ≤ q := (Nat.le_mul_of_pos_left _ (by dsimp only [N]; omega)).trans hN
  have h4 : 4 * n ≤ q := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hN
  have hC : C₀ * n ≤ s := by
    have h₁ : C₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right q₀ ⌈C₀⌉₊).trans (le_max_right 4 _))
    apply (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n)).trans
    exact_mod_cast hN.trans (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨hcut₀, hcutn, hcuts⟩ := cutPartition_spec L b q n hn hnq
  let cut := cutPartition L b q n
  let S := bandBox t h' a s (2 * R * scaleW μ s t)
  let Z : Config 1 → ℝ := cylinderAvoidingValue (μ := μ) (t := t) (L := L) (m := m) (κ := κ)
    (h := h) (D := D) (φ := φ) S
  let U := fun ω => (cylinderValue μ t L m κ h D φ ω).toReal
  have hval (w : CylinderCandidate μ t L m κ h D φ) := cylinder_candidate_cost_measurable w
  have hUm : Measurable U := cylinder_value_measurable.ereal_toReal
  have hZm : Measurable Z := separate_inf_measurable _ _ (fun _ => MeasurableSet.const _) hval
  have hSZ (ω ω' : Config 1) (hω : ∀ e ∉ S, ω e = ω' e) : Z ω = Z ω' := by
    refine separate_inf_congr (fun _ => Iff.rfl) (fun w hw => ?_)
    unfold cylinderCandidateCost reducedCost
    rw [walkCost_congr ω w.val.2.2 (fun e he => hω e (hw e he))]
  have hbox' (j : ℕ) (hj : j < n) (h'' : ℝ) :
      ENNReal.ofReal pstar ≤ P (boxEvent μ t h'' (IsCutCrossing L) B L₀ (s / n) (cut j)
        (cut (j + 1) - cut j).toNat) := by
    have hq₀ : q₀ * n ≤ q := (Nat.mul_le_mul_right _ ((le_max_left q₀ _).trans (le_max_right 4
    _))).trans hN
    have hq₀' : q₀ * L ≤ s / n := (Nat.le_div_iff_mul_le hn).mpr (by
      dsimp only [s]; rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hq₀)
    let q' := (j + 1) * q / n - j * q / n
    obtain ⟨he, h₁, h₂⟩ := cylinder_compare_floor hnq hL hn h4 (b := b) hj
    rw [he]
    exact hbox k ((le_max_right _ _).trans hk) t ht (s / n) hq₀'
      ((by exact_mod_cast Nat.div_le_self s n : ((s / n : ℕ) : ℝ) ≤ s).trans hs)
      q' h₁ h₂ (b + (j * q / n : ℕ)) h''
  have hmono (w : CylinderCandidate μ t L m κ h D φ) (ω ω' : Config 1) (hle : ω ≤ ω') :
      cylinderCandidateCost w ω ≤ cylinderCandidateCost w ω' :=
    add_le_add_right (sub_le_sub_right
      (NNReal.coe_le_coe.mpr (separate_walkCost_mono hle w.val.2.2)) _) _
  have hsubst (w : CylinderCandidate μ t L m κ h D φ) (x y : Vertex 1)
      (p : (latticeGraph 1).Walk (cutSite L κ w.val.1) x) (q₁ : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (cutSite L (κ + m) w.val.2.1))
      (hw : w.val.2.2 = p.append (q₁.append r))
      (hex : ∃ j < n, x.1 = cut j ∧ y.1 = cut (j + 1))
      (q' : (latticeGraph 1).Walk x y) (hq' : IsCutCrossing L x y q')
      (hS : ∀ d ∈ q'.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ S) :
      ∃ w' : CylinderCandidate μ t L m κ h D φ, (∀ _ω : Config 1, True → True) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ S, ω e = ω' e) → ω' ≤ ω →
        cylinderCandidateCost w' ω' ≤ cylinderCandidateCost w ω - walkCost ω q₁ + walkCost ω' q' :=
        by
    obtain ⟨j, hj, hx, hy⟩ := hex
    have hba : κ ≤ b + (j * q / n : ℕ) := hb.trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg
    _))
    have hjk : (j * q / n : ℕ) ≤ (j + 1) * q / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hjq : (j + 1) * q / n ≤ q := (Nat.div_le_div_right
      (Nat.mul_le_mul_right q hj)).trans_eq (Nat.mul_div_cancel_left _ hn)
    have hlt : j * q / n < (j + 1) * q / n := by
      have hh := (hcuts j hj).1
      have hs₀ : 0 < s := Nat.mul_pos (hn.trans hnq) hL
      have hl : 0 < ((cut (j + 1) - cut j : ℤ) : ℝ) :=
        (div_pos (by exact_mod_cast hs₀) (by positivity)).trans_le hh
      by_contra! h
      have he := (hjk.antisymm h)
      have hh' : cut (j + 1) = cut j := by simp only [cut, cutPartition, he]
      simp only [hh', sub_self, Int.cast_zero, lt_irrefl] at hl
    have hxy : x ≠ y := by
      intro he
      have he' : (b + ((j * q / n : ℕ) : ℤ)) = b + (((j + 1) * q / n : ℕ) : ℤ) :=
        (mul_left_inj' (show (L : ℤ) ≠ 0 by omega)).mp (hx.symm.trans (he ▸ hy))
      omega
    have hnot := Walk.not_nil_of_ne (p := q') hxy
    have hregion (z : Vertex 1) (hz : z ∈ q'.support) : z ∈ cylinderRegion μ t L m κ h D := by
      obtain ⟨e, he, hz'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnot).mp hz
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (by simpa only [Walk.edges_eq_map_darts] using he)
      have hb₁ := (hS d hd).1.1 z hz'
      exact hreg z hb₁.1 hb₁.2 ((hS d hd).2 z hz')
    have hb' : b + (j * q / n : ℕ) ≤ b + ((j + 1) * q / n : ℕ) :=
      add_le_add_right (Int.ofNat_le.mpr hjk) b
    have hc' : b + ((j + 1) * q / n : ℕ) ≤ κ + m :=
      (add_le_add_right (Int.ofNat_le.mpr hjq) b).trans hbm
    obtain ⟨w', hw'⟩ := cylinder_replacement hL hba hb' hc' w p q₁ q' r hw hx hy hq' hregion
    exact ⟨w', fun _ ht => ht, fun ω ω' _ hle => hw' ω ω' hle⟩
  have hmin' : ∀ᵐ ω ∂P, (∀ w : CylinderCandidate μ t L m κ h D φ, True →
      U ω ≤ cylinderCandidateCost w ω) ∧ ∃ w : CylinderCandidate μ t L m κ h D φ, True ∧
      cylinderCandidateCost w ω = U ω := by
    filter_upwards [hmin] with ω ⟨hq, w, hw⟩
    exact ⟨fun w _ => hq w, w, trivial, hw⟩
  have bound := hcompare t ht (IsCutCrossing L) hL₀ n ((le_max_right _ _).trans hn₀)
    s hC R hR hRn d hd hd' a h' cut hcut₀ hcutn (fun j hj => ⟨(hcuts j hj).1, (hcuts j hj).2.1⟩)
    (fun j hj h'' _ => hbox' j hj h'')
    (fun w : CylinderCandidate μ t L m κ h D φ => cutSite L κ w.val.1)
    (fun w => cutSite L (κ + m) w.val.2.1) (fun w => w.val.2.2) (fun _ _ => True)
    cylinderCandidateCost U Z (fun _ => MeasurableSet.const _) hval hUm hZm
    (fun _ _ _ _ => Iff.rfl) (fun w ω ω' _ => hmono w ω ω') hsubst hmin' hSZ
  have hm : MeasurableSet (cylinderBandEvent μ t L m κ h D φ a s h' R d) :=
    compare_witnessEvent_measurable
    (fun w : CylinderCandidate μ t L m κ h D φ => w.val.2.2) (fun _ _ => True) cylinderCandidateCost
        U
    Z
    (fun _ => MeasurableSet.const _) hval hUm hZm μ t h' R d a s
  change ∀ᵐ ω ∂P,
    condOutside (fun _ : Edge 1 => F) S (cylinderBandEvent μ t L m κ h D φ a s h' R d) ω ≤ _
      at bound
  rw [IsIIDWeights.eq_infinitePi hP] at bound ⊢
  rw [← lintegral_condOutside (fun _ : Edge 1 => F) S hm]
  exact (lintegral_mono_ae bound).trans_eq (by simp)

end FPPCurvature
