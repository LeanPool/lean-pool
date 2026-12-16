/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Clip
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Excursion
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Maximum
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Outside
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Persistence
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Witness

/-! The deterministic effect of decreasing the weights in the narrow band. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Lemma e:effect (pl:3914–3916): `E_z(C₀)` before a decrease supported on `P₀` and the three
conclusions of e:make after it (with `M₀ = 100 C₀`) give `F_z(C₀)` after it; each infimum drops by
at most `(H_max + 4 C₀) Q_r`; every old `E_w(C₀)` gives the new `E_w(H_max + 10 C₀)`. -/
theorem approachEvent_effect (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4) (L : ℕ) (hL : 1 ≤ L) (i₀ i₁ :
ℤ)
    (f g : Fin 2 → ℤ → EReal) (ρ b : ℕ) (hb : 1 ≤ b) (hbρ : 2 * b ≤ ρ) (C₀ h Hmax : ℝ)
    (hC₀ : 10 ≤ C₀) (hQ : 0 < scaleR μ (ρ * L) t) (hW : 1 ≤ scaleW μ (ρ * L) t)
    (hh : 200 * C₀ * scaleR μ (ρ * L) t ≤ h) (hhH : h ≤ Hmax * scaleR μ (ρ * L) t)
    (κ y : ℤ) (hκ₀ : i₀ + 20 * ρ ≤ κ) (hκ₁ : κ + 20 * ρ ≤ i₁) (ω ω' : Config 1)
    (hle : ∀ e, ω' e ≤ ω e) (hout : ∀ e ∉ bandEdges μ t L ρ b κ y 1, ω' e = ω e)
    (hfin : ∀ J, layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
      layeredValue μ t L i₀ i₁ (f J) (g J) ω ≠ ⊥)
    (hE : ω ∈ approachEvent μ t L i₀ i₁ f g ρ C₀ κ y)
    (hgood : MakeGood μ t L ρ b κ y h Hmax (100 * C₀) ω') :
    ω' ∈ forcedEvent μ t L i₀ i₁ f g ρ C₀ κ y ∧
    (∀ J, layeredValue μ t L i₀ i₁ (f J) (g J) ω' ≤ layeredValue μ t L i₀ i₁ (f J) (g J) ω ∧
      layeredValue μ t L i₀ i₁ (f J) (g J) ω ≤
        layeredValue μ t L i₀ i₁ (f J) (g J) ω' +
          (((Hmax + 4 * C₀) * scaleR μ (ρ * L) t : ℝ) : EReal)) ∧
    ∀ κ' y' : ℤ, ω ∈ approachEvent μ t L i₀ i₁ f g ρ C₀ κ' y' →
      ω' ∈ approachEvent μ t L i₀ i₁ f g ρ (Hmax + 10 * C₀) κ' y' := by
  classical
  let Q := scaleR μ (ρ * L) t
  let B := C₀ * Q
  let M := Hmax * Q
  let U (J : Fin 2) := layeredValue μ t L i₀ i₁ (f J) (g J) ω
  let U' (J : Fin 2) := layeredValue μ t L i₀ i₁ (f J) (g J) ω'
  let A (ω : Config 1) {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) :=
    reducedCost μ t (deriv (slopeCost μ) t) ω π
  let S := bandRegion μ t L ρ b κ y 1
  let R := bandRegion μ t L ρ b κ y 3
  have hB : 0 < B := mul_pos (by linarith) hQ
  have h200 : 200 * B ≤ h := by simpa only [B, Q, mul_assoc] using hh
  have hW₀ : 0 ≤ scaleW μ (ρ * L) t := by linarith
  have hSR : S ⊆ R := approach_band_subset (by norm_num) hW₀
  have hb' : b ≤ ρ := by omega
  have hi : i₀ ≤ κ - 2 * (ρ : ℤ) := by omega
  have hj : κ + 2 * (ρ : ℤ) ≤ i₁ := by omega
  obtain ⟨⟨hsave, hcap⟩, hshared, hbarrier⟩ := hgood
  obtain ⟨H, u, v, m, hh₁, _, _, hm, hmC, hmax⟩ :=
    approach_exists_max_band_saving μ t L ρ b κ y ω' h hW₀ hsave
  have hH : 0 < H := by linarith
  have hHM : H ≤ M := hmC ▸ hcap u v m hm
  have hM : 4 * B ≤ M := by linarith
  have hUle (J : Fin 2) : U' J ≤ U J := approach_layeredValue_mono hle
  have hOutside (J : Fin 2) := approach_old_outside_bounds μ t hL hb' hW₀ hi hj hB.le hfin hE J
  obtain ⟨a, d, π, hπ, hd, hw⟩ :=
    approach_insert_saving_witnesses μ t hL hb' hW₀ hi hj (by linarith) hH hle hfin hE m hm hmC
  have hUpper (J : Fin 2) : U' J ≤ ((U J).toReal + 4 * B - H : ℝ) :=
    (approach_layeredValue_le (π J) (hπ J).1).trans (hπ J).2
  have hWalk (J : Fin 2) (a' b' : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b'))
      (hp : IsLayeredWalk L i₀ i₁ p)
      (hfa : f J a' ≠ ⊤ ∧ f J a' ≠ ⊥) (hgb : g J b' ≠ ⊤ ∧ g J b' ≠ ⊥) :
      let C := (f J a').toReal + A ω' p + (g J b').toReal
      (U J).toReal - 4 * B - H ≤ C ∧
        (C ≤ (U J).toReal + 12 * B - H →
          ∃ (x z : Vertex 1) (q : (latticeGraph 1).Walk x z),
            IsSegmentIn L κ (κ + b) R q ∧ h - 100 * B ≤ -A ω' q ∧
            walkEdgeSet q ⊆ walkEdgeSet p) := by
    dsimp only
    rcases approach_clip_to_changed_edges μ t hout p hp with hEq | hClip
    · change A ω' p = A ω p at hEq
      rw [hEq]
      have hLower := approach_value_toReal_le (μ := μ) (t := t) p hp (hfin J).2 hfa hgb
      change (U J).toReal ≤ _ + A ω p + _ at hLower
      exact ⟨by linarith, fun hnear => False.elim (by linarith)⟩
    · obtain ⟨x, z, p₁, q, p₃, heq, hnil, hx, hz, hq, hp₁, hp₃⟩ := hClip
      have hp' : IsLayeredWalk L i₀ i₁ (p₁.append (q.append p₃)) := heq ▸ hp
      have hOut := (hOutside J).2 a' b' x z p₁ q p₃ (hSR hx) (hSR hz) hfa hgb
        (fun e he => (hq.1 e he).2) hp' hnil
      change (U J).toReal - 4 * B ≤ _ + A ω p₁ + A ω p₃ + _ at hOut
      have hOut' : (U J).toReal - 4 * B ≤ (f J a').toReal + A ω' p₁ + A ω' p₃ + (g J b').toReal :=
      by
        simpa only [A, hp₁, hp₃] using hOut
      have hMiddle := approach_band_cost_or_excursion μ t ht hL hW hH.le hHM hM hout
        (hOutside J).1
        (fun x z q hx hz hq => neg_le.mp (hmax x z q hx hz hq))
        (fun x z q hq hx hz => by
          have hbar := hbarrier x z q hq (Or.inl ⟨hx, hz⟩)
          simpa only [M, Q, mul_assoc] using hbar) q hx hz hq
      have hdecomp : A ω' p = A ω' p₁ + (A ω' q + A ω' p₃) := by
        simp only [A, heq, reducedCost_append]
      rw [hdecomp]
      rcases hMiddle with ⟨hqR, hqC⟩ | hqC
      · change -H ≤ A ω' q at hqC
        refine ⟨by linarith, fun hnear => ⟨x, z, q, hqR, by linarith, ?_⟩⟩
        intro e he
        rw [heq, approach_walkEdgeSet_append, approach_walkEdgeSet_append]
        exact Or.inr (Or.inl he)
      · change 0 ≤ A ω' q at hqC
        exact ⟨by linarith, fun hnear => False.elim (by linarith)⟩
  have hLower (J : Fin 2) : (((U J).toReal - 4 * B - H : ℝ) : EReal) ≤ U' J := by
    apply approach_le_layeredValue
    intro a' b' p hp
    have hfa := approach_price_ne_bot_left p hp (hfin J).2
    have hgb := approach_price_ne_bot_right p hp (hfin J).2
    by_cases hfa' : f J a' = ⊤
    · rw [pricedCost, hfa', EReal.top_add_coe, EReal.top_add_of_ne_bot hgb]
      exact le_top
    by_cases hgb' : g J b' = ⊤
    · rw [pricedCost, hgb', EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hfa, EReal.coe_ne_bot
    _⟩)]
      exact le_top
    rw [approach_pricedCost_coe p ⟨hfa', hfa⟩ ⟨hgb', hgb⟩, EReal.coe_le_coe_iff]
    exact (hWalk J a' b' p hp ⟨hfa', hfa⟩ ⟨hgb', hgb⟩).1
  have hfin' (J : Fin 2) : U' J ≠ ⊤ ∧ U' J ≠ ⊥ :=
    ⟨ne_of_lt ((hUle J).trans_lt (lt_top_iff_ne_top.mpr (hfin J).1)),
      ne_of_gt ((EReal.coe_ne_bot _).bot_lt.trans_le (hLower J))⟩
  have hLower' (J : Fin 2) : (U J).toReal - 4 * B - H ≤ (U' J).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin' J).1 (hfin' J).2]
    exact hLower J
  have hUpper' (J : Fin 2) : (U' J).toReal ≤ (U J).toReal + 4 * B - H := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin' J).1 (hfin' J).2]
    exact hUpper J
  have hdrop (J : Fin 2) : (U J).toReal ≤ (U' J).toReal + (Hmax + 4 * C₀) * Q := by
    rw [add_mul, mul_assoc]
    change _ ≤ _ + (M + 4 * B)
    linarith only [hLower' J, hHM]
  have h8 : 8 * C₀ * Q = 8 * B := by simp only [B, mul_assoc]
  refine ⟨⟨⟨a, d, π, ?_, hd, hw⟩, ?_⟩, ?_, ?_⟩
  · intro J
    refine ⟨(hπ J).1, (hπ J).2.trans ?_⟩
    change (((U J).toReal + 4 * B - H : ℝ) : EReal) ≤ U' J + ((8 * C₀ * Q : ℝ) : EReal)
    rw [h8, ← EReal.coe_toReal (hfin' J).1 (hfin' J).2, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [hLower' J]
  · intro ae be pe he
    have hseg (J : Fin 2) : ∃ (x z : Vertex 1) (q : (latticeGraph 1).Walk x z),
        IsSegmentIn L κ (κ + b) R q ∧
        h - 100 * C₀ * Q ≤ -A ω' q ∧ walkEdgeSet q ⊆ walkEdgeSet (pe J) := by
      have hval := (he J).2
      have hcostfin := pricedCost_finite_of_le_layeredValue_add μ t L i₀ i₁ (f J) (g J) ω'
        (pe J) (he J).1 _ (hfin' J) hval
      obtain ⟨hf, hg⟩ := approach_witness_prices (pe J) (he J).1 (hfin' J).2 hcostfin.1
      change pricedCost μ t L i₀ i₁ (f J) (g J) ω' (pe J) ≤
        U' J + ((8 * C₀ * Q : ℝ) : EReal) at hval
      rw [approach_pricedCost_coe (pe J) hf hg, h8,
        ← EReal.coe_toReal (hfin' J).1 (hfin' J).2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hval
      have hnear : (f J (ae J)).toReal + A ω' (pe J) + (g J (be J)).toReal ≤
          (U J).toReal + 12 * B - H := by
        change _ + A ω' (pe J) + _ ≤ _ at hval
        linarith only [hval, hUpper' J]
      simpa only [B, mul_assoc] using (hWalk J (ae J) (be J) (pe J) (he J).1 hf hg).2 hnear
    obtain ⟨x, z, q, hq, hqC, hqsub⟩ := hseg 0
    obtain ⟨x', z', q', hq', hqC', hqsub'⟩ := hseg 1
    have hnd : ¬Disjoint (walkEdgeSet q) (walkEdgeSet q') :=
      fun hdis => hshared ⟨x, z, x', z', q, q', hq, hq', hdis, hqC, hqC'⟩
    obtain ⟨e, he, he'⟩ := Set.not_disjoint_iff.mp hnd
    exact ⟨e, hqsub he, hqsub' he',
      approach_bandEdges_subset_boxEdges hb' (by norm_num) hW₀
        (approach_walkEdgeSet_subset_regionEdges hq he)⟩
  · intro J
    refine ⟨hUle J, ?_⟩
    change U J ≤ U' J + (((Hmax + 4 * C₀) * Q : ℝ) : EReal)
    have hUfin : U J ≠ ⊤ ∧ U J ≠ ⊥ := hfin J
    rw [← EReal.coe_toReal hUfin.1 hUfin.2,
      ← EReal.coe_toReal (hfin' J).1 (hfin' J).2, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hdrop J
  · exact approachEvent_of_decrease_of_value_bound μ t L i₀ i₁ f g ρ C₀ Hmax
      (by linarith) (nonneg_of_mul_nonneg_left (hH.le.trans hHM) hQ) hQ.le hW₀ ω ω' hle hfin hfin'
      hdrop

end FPPCurvature
