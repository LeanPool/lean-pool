/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Costs
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Deterministic renewal at a regular radius (pl:4173–4183). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem renew_split_encounter {L : ℕ} (hL : 1 ≤ L) {i₀ i₁ i l r a b y : ℤ}
    (hl₀ : i₀ ≤ l) (hl : l ≤ i) (hr : i ≤ r) (hr₁ : r ≤ i₁)
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i y))
    (q : (latticeGraph 1).Walk (cutSite L i y) (cutSite L i₁ b))
    (hp : IsLayeredWalk L i₀ i p) (hq : IsLayeredWalk L i i₁ q) :
    ∃ (x x' : ℤ) (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L l x))
      (p₂ : (latticeGraph 1).Walk (cutSite L l x) (cutSite L r x'))
      (p₃ : (latticeGraph 1).Walk (cutSite L r x') (cutSite L i₁ b)),
      p.append q = p₁.append (p₂.append p₃) ∧ walkEdgeSet p₁ ⊆ walkEdgeSet p ∧
      IsLayeredWalk L i₀ l p₁ ∧ IsLayeredWalk L l r p₂ ∧ IsLayeredWalk L r i₁ p₃ := by
  obtain ⟨p₁, p', hp0, hp₁, hp'⟩ := exists_append_walkCutHeight hL hl₀ hl p hp
  obtain ⟨q', p₃, hq0, hq', hp₃⟩ := exists_append_walkCutHeight hL hr hr₁ q hq
  refine ⟨_, _, p₁, p'.append q', p₃, ?_, ?_, hp₁, hp'.append hl hr hq', hp₃⟩
  · calc
      p.append q = (p₁.append p').append (q'.append p₃) := congrArg₂ Walk.append hp0 hq0
      _ = _ := by simp only [← Walk.append_assoc]
  · calc
      walkEdgeSet p₁ ⊆ walkEdgeSet (p₁.append p') := by
        rw [approach_walkEdgeSet_append]
        exact subset_union_left
      _ = walkEdgeSet p := congrArg walkEdgeSet hp0.symm

private theorem renew_layered_column_ge {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {e : Edge 1} (he : e ∈ walkEdgeSet p) :
    i * L ≤ edgeColumn e := by
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp (show e.val ∈ p.darts.map Dart.edge from he)
  rw [← (show (⟨d.edge, d.edge_mem⟩ : Edge 1) = e from Subtype.ext heq)]
  exact (mul_le_mul_of_nonneg_right (hp.1 d hd).2.1 (Int.natCast_nonneg L)).trans
    (approach_dart_column_ge hL d)

private theorem renew_box_subset_cylinder (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) {D : ℝ}
    (κ y : ℤ) (hD : 4 * (T : ℝ) ≤ D) (hw : 0 ≤ scaleW μ (ρ * L : ℕ) t)
    (hg : scaleW μ (T * ρ * L : ℕ) t ≤ (T : ℝ) * scaleW μ (ρ * L : ℕ) t) :
    approachBox μ t L (T * ρ) κ y ⊆ resampleCylinder μ t L ρ T D κ y := by
  intro v hv
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  change _ ∧ _ ∧ _
  have hn := mul_nonneg (Int.natCast_nonneg T) (Int.natCast_nonneg ρ)
  have hc : (κ - (T : ℤ) * ρ) * L ≤ κ * L :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)
  refine ⟨hc.trans hv₀, by simpa only [Nat.cast_mul] using hv₁, ?_⟩
  have hh : 4 * scaleW μ (T * ρ * L : ℕ) t ≤ D * scaleW μ (ρ * L : ℕ) t := calc
    _ ≤ 4 * ((T : ℝ) * scaleW μ (ρ * L : ℕ) t) := mul_le_mul_of_nonneg_left hg (by norm_num)
    _ = (4 * (T : ℝ)) * scaleW μ (ρ * L : ℕ) t := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hw
  exact hv₂.trans (by simpa only [Nat.cast_mul] using hh)

private theorem renew_approach_witness (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ)
    (i₀ i₁ κ y : ℤ) (f g : Fin 2 → ℤ → EReal) (η : Config 1)
    {c Creg CD D C₂ : ℝ} (hc : 0 < c) (hCreg : 0 < Creg) (hCD : 0 < CD)
    (hC₂ : CD ≤ C₂) (hL : 1 ≤ L) (hm : 0 < (T : ℤ) * ρ)
    (hQ : 0 ≤ scaleR μ (ρ * L : ℕ) t)
    (hQs : c * scaleR μ (ρ * L : ℕ) t ≤ scaleR μ (T * ρ * L : ℕ) t)
    (hbox : approachBox μ t L (T * ρ) κ y ⊆ resampleCylinder μ t L ρ T D κ y)
    (hl₀' : i₀ < κ - 2 * T * ρ) (hr₁' : κ + 2 * T * ρ < i₁)
    (i : ℤ) (a b y₀ x x' : Fin 2 → ℤ)
    (p : ∀ J, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i (y₀ J)))
    (q : ∀ J, (latticeGraph 1).Walk (cutSite L i (y₀ J)) (cutSite L i₁ (b J)))
    (p₁ : ∀ J, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L (κ - 2 * T * ρ) (x J)))
    (p₂old : ∀ J, (latticeGraph 1).Walk (cutSite L (κ - 2 * T * ρ) (x J))
      (cutSite L (κ + 2 * T * ρ) (x' J)))
    (p₃ : ∀ J, (latticeGraph 1).Walk (cutSite L (κ + 2 * T * ρ) (x' J)) (cutSite L i₁ (b J)))
    (s : ∀ J, (latticeGraph 1).Walk (cutSite L (κ - 2 * T * ρ) (x J)) (cutSite L κ y))
    (v : ∀ J, (latticeGraph 1).Walk (cutSite L κ y) (cutSite L (κ + 2 * T * ρ) (x' J)))
    (hpEq : ∀ J, (p J).append (q J) = (p₁ J).append ((p₂old J).append (p₃ J)))
    (hpEdge : ∀ J, walkEdgeSet (p₁ J) ⊆ walkEdgeSet (p J))
    (hdisj : Disjoint (walkEdgeSet (p 0)) (walkEdgeSet (p 1)))
    (hp₁ : ∀ J, IsLayeredWalk L i₀ (κ - 2 * T * ρ) (p₁ J))
    (hp₃ : ∀ J, IsLayeredWalk L (κ + 2 * T * ρ) i₁ (p₃ J))
    (hmLayer : ∀ J, IsLayeredWalk L (κ - 2 * T * ρ) (κ + 2 * T * ρ) ((s J).append (v J)))
    (hCtlW : ∀ J w, w ∈ ((p J).append (q J)).support →
      (κ - 30 * (T : ℤ) * ρ) * L ≤ w.1 → w.1 ≤ (κ + 30 * (T : ℤ) * ρ) * L →
      |lineOffset t 0 (w - cutSite L κ y)| ≤ Creg * scaleW μ (ρ * L : ℕ) t)
    (hsw : ∀ J w, w ∈ (s J).support →
      |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * scaleW μ (ρ * L) t)
    (hvw : ∀ J w, w ∈ (v J).support →
      |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * scaleW μ (ρ * L) t)
    (hx : ∀ J, |lineOffset t 0 (cutSite L (κ - 2 * T * ρ) (x J) - cutSite L κ y)| ≤
      Creg * scaleW μ (ρ * L : ℕ) t)
    (hx' : ∀ J, |lineOffset t 0 (cutSite L (κ + 2 * T * ρ) (x' J) - cutSite L κ y)| ≤
      Creg * scaleW μ (ρ * L : ℕ) t)
    (hCon : CylinderConnections μ t L ρ T D Creg CD κ y η)
    (hLow : CylinderLowerBounds μ t L ρ T D Creg CD κ y η)
    (hslack : ∀ J,
      pricedCost μ t L i₀ i₁ (f J) (g J) η ((p₁ J).append (((s J).append (v J)).append (p₃ J))) ≤
        layeredValue μ t L i₀ i₁ (f J) (g J) η + ((C₂ * scaleR μ (ρ * L : ℕ) t : ℝ) : EReal)) :
    ∀ C₀ : ℝ, 10 + C₂ / c + (Creg + CD) / c ^ 2 ≤ C₀ →
      η ∈ approachEvent μ t L i₀ i₁ f g (T * ρ) C₀ κ y := by
  let C₀s := 10 + C₂ / c + (Creg + CD) / c ^ 2
  let xl : ℤ := κ - 2 * T * ρ
  let xr : ℤ := κ + 2 * T * ρ
  let lo : ℤ := κ - T * ρ
  let hi : ℤ := κ + T * ρ
  let z := cutSite L κ y
  let Q := scaleR μ (ρ * L : ℕ) t
  let W := scaleW μ (ρ * L : ℕ) t
  let Qs := scaleR μ (T * ρ * L : ℕ) t
  let Ws := scaleW μ (T * ρ * L : ℕ) t
  let m (J) := (s J).append (v J)
  let cost := fun (ω' : Config 1) => @reducedCost μ t (deriv (slopeCost μ) t) ω'
  have hC₀s : 10 ≤ C₀s := by
    dsimp [C₀s]
    have h₂ : 0 ≤ C₂ := hCD.le.trans hC₂
    have h₁ : 0 ≤ C₂ / c := div_nonneg h₂ hc.le
    have h₃ : 0 ≤ (Creg + CD) / c ^ 2 := by positivity
    linarith only [h₁, h₃]
  have hW₀ : 0 ≤ W := sq_nonneg Q
  have hlr : xl ≤ xr := by dsimp [xl, xr]; linarith only [hm]
  have hκlo : lo ≤ κ := by dsimp [lo]; linarith only [hm]
  have hCon' (J) (v : Vertex 1) (l : ℤ) (hv : v ∈ resampleCylinder μ t L ρ T D κ y)
      (h₀ : lo ≤ l) (h₁ : l < hi) (hv₀ : l * L ≤ v.1) (hv₁ : v.1 ≤ (l + 1) * L) :=
    hCon (x J) (x' J) v l (by simpa only [Nat.cast_mul] using hx J)
      (by simpa only [Nat.cast_mul] using hx' J) hv h₀ h₁ hv₀ hv₁
  intro C₀ hC₀
  have h10 : 10 ≤ C₀ := hC₀s.trans hC₀
  have hc0 : 0 ≤ C₀ := by linarith only [h10]
  have hqcoef : C₂ / c ≤ C₀ := by
    have h := div_nonneg (by positivity : 0 ≤ Creg + CD) (sq_nonneg c)
    linarith only [hC₀, h]
  have hwcoef : (Creg + CD) / c ^ 2 ≤ C₀ := by
    have h := div_nonneg (hCD.le.trans hC₂) hc.le
    linarith only [hC₀, h]
  have hqbound : C₂ * Q ≤ C₀ * Qs := calc
    _ ≤ (C₀ * c) * Q := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hqcoef) hQ
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQs hc0
  have hWscale : c ^ 2 * W ≤ Ws := by
    change c ^ 2 * Q ^ 2 ≤ Qs ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le hQ) hQs 2
  have hwbound : (Creg + CD) * W ≤ C₀ * Ws := calc
    _ ≤ (C₀ * c ^ 2) * W := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hc)).mp
    hwcoef) hW₀
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWscale hc0
  have hwCreg : Creg * W ≤ C₀ * Ws :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCD.le) hW₀).trans hwbound
  have hwCD : CD * W ≤ C₀ * Ws :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCreg.le) hW₀).trans hwbound
  have hCDQ : CD * Q ≤ C₀ * Qs := (mul_le_mul_of_nonneg_right
    hC₂ hQ).trans hqbound
  let π (J) := (p₁ J).append ((m J).append (p₃ J))
  change η ∈ approachEvent μ t L i₀ i₁ f g (T * ρ) C₀ κ y
  simp only [approachEvent, mem_ofPred_eq, Nat.cast_mul, ← mul_assoc]
  refine ⟨a, b, π, ?_, ?_, ?_, ?_⟩
  · intro J
    refine ⟨(hp₁ J).append hl₀'.le (hlr.trans hr₁'.le)
      ((hmLayer J).append hlr hr₁'.le (hp₃ J)), ?_⟩
    have hs' := hslack J
    have hs₀ := hs'.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hqbound) _)
    simpa only [Qs, Nat.cast_mul] using hs₀
  · intro e he₀ he₁
    have heLow (J) (he : e ∈ walkEdgeSet (π J))
        (hcut : edgeColumn e < (κ - 4 * (T : ℤ) * ρ) * L) :
        e ∈ walkEdgeSet (p J) := by
      have hxl : (κ - 4 * (T : ℤ) * ρ) * L ≤ xl * L :=
        mul_le_mul_of_nonneg_right (by
          dsimp only [xl]
          linarith only [hm]) (Int.natCast_nonneg L)
      change e ∈ walkEdgeSet ((p₁ J).append ((m J).append (p₃ J))) at he
      rw [approach_walkEdgeSet_append, approach_walkEdgeSet_append] at he
      rcases he with he | he | he
      · exact hpEdge J he
      · exact False.elim
          (not_lt_of_ge (hxl.trans (renew_layered_column_ge hL _ (hmLayer J) he)) hcut)
      · exact False.elim (not_lt_of_ge
          (hxl.trans ((mul_le_mul_of_nonneg_right hlr (Int.natCast_nonneg L)).trans
            (renew_layered_column_ge hL _ (hp₃ J) he))) hcut)
    apply le_of_not_gt
    intro hcut
    exact Set.disjoint_left.mp hdisj (heLow 0 he₀ hcut) (heLow 1 he₁ hcut)
  · intro J u hu hu₀ hu₁
    suffices h : |lineOffset t 0 (u - z)| ≤ C₀ * Ws by
      simpa only [Ws, Nat.cast_mul] using h
    have hl' : (κ - 30 * (T : ℤ) * ρ) * L ≤ u.1 := by
      apply le_trans _ hu₀
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg L)
      linarith only [hm]
    have hr' : u.1 ≤ (κ + 30 * (T : ℤ) * ρ) * L := by
      apply hu₁.trans
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg L)
      linarith only [hm]
    change u ∈ ((p₁ J).append ((m J).append (p₃ J))).support at hu
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hu
    rcases hu with hu | hu | hu
    · apply (hCtlW J u _ hl' hr').trans hwCreg
      rw [hpEq]
      exact Walk.support_subset_support_append_left _ _ hu
    · change u ∈ ((s J).append (v J)).support at hu
      rw [Walk.mem_support_append_iff] at hu
      apply le_trans _ hwCD
      simpa only [W, Nat.cast_mul] using hu.elim (hsw J u) (hvw J u)
    · apply (hCtlW J u _ hl' hr').trans hwCreg
      rw [hpEq]
      exact Walk.support_subset_support_append_right _ _
        (Walk.support_subset_support_append_right _ _ hu)
  · intro J
    rw [show κ - 2 * ((T * ρ : ℕ) : ℤ) = xl by simp only [xl, Nat.cast_mul, mul_assoc],
      show κ + 2 * ((T * ρ : ℕ) : ℤ) = xr by simp only [xr, Nat.cast_mul, mul_assoc]]
    refine ⟨x J, x' J, p₁ J, m J, p₃ J, rfl, hp₁ J, hmLayer J, hp₃ J, ?_, ?_⟩
    · have hb := hLow.2 _ _ (m J) (hmLayer J) (by simpa only [W, Nat.cast_mul] using hx J)
        (by simpa only [W, Nat.cast_mul] using hx' J)
      have hmid : -(C₀ * Qs) ≤ cost η (m J) :=
        (neg_le_neg hCDQ).trans (by simpa only [Q, Nat.cast_mul] using hb)
      simpa only [Qs, Nat.cast_mul] using hmid
    · intro w l hw hl hl' hw₀ hw₁
      have hlow : lo ≤ l := hκlo.trans hl
      have hhigh : l < hi := by simpa only [hi, Nat.cast_mul] using hl'
      obtain ⟨⟨p', hp', hpC, hpW⟩, q', hq', hqC, hqW⟩ :=
        hCon' J w l (hbox hw) hlow hhigh hw₀ hw₁
      refine ⟨p', q', hp', hq', ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
      · have hb := (show cost η p' ≤ CD * Q by simpa only [Q, Nat.cast_mul] using hpC).trans hCDQ
        simpa only [Qs, Nat.cast_mul] using hb
      · have hb := (show cost η q' ≤ CD * Q by simpa only [Q, Nat.cast_mul] using hqC).trans hCDQ
        simpa only [Qs, Nat.cast_mul] using hb
      · have hb := (show |lineOffset t 0 (u - z)| ≤ CD * W by
          simpa only [W, Nat.cast_mul] using hpW u hu).trans hwCD
        simpa only [Ws, Nat.cast_mul] using hb
      · have hb := (show |lineOffset t 0 (u - z)| ≤ CD * W by
          simpa only [W, Nat.cast_mul] using hqW u hu).trans hwCD
        simpa only [Ws, Nat.cast_mul] using hb

private theorem renew_cut_order_at_radius {L ρ T₀ : ℕ} (hL : 1 ≤ L) (hρ : 1 ≤ ρ)
    (i₀ i₁ i : ℤ) (M : ℝ) (hM : (3 * (T₀ : ℝ) + 6) * ((ρ * L : ℕ) : ℝ) ≤ M)
    (h₀ : 2 * M ≤ (((i - i₀) * L : ℤ) : ℝ)) (h₁ : 2 * M ≤ (((i₁ - i) * L : ℤ) : ℝ)) :
    let κ := gridCut ρ i
    let l := κ - 2 * (T₀ + 2 : ℕ) * ρ
    let r := κ + 2 * (T₀ + 2 : ℕ) * ρ
    i₀ < l ∧ l ≤ i ∧ i ≤ r ∧ r < i₁ := by
  simpa only [mul_assoc] using renew_cut_order hL hρ i₀ i₁ i M hM h₀ h₁

private theorem renew_encounter_finite_prices {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i₀ i₁ a b : ℤ}
    {f g : ℤ → EReal} {ω : Config 1} (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (hp : IsLayeredWalk L i₀ i₁ p) (hvalue : layeredValue μ t L i₀ i₁ f g ω ≠ ⊥)
    (hcost : pricedCost μ t L i₀ i₁ f g ω p ≠ ⊤) :
    (f a ≠ ⊤ ∧ f a ≠ ⊥) ∧ (g b ≠ ⊤ ∧ g b ≠ ⊥) := by
  have hf := approach_price_ne_bot_left (ω := ω) (f := f) (g := g) p hp hvalue
  have hg := approach_price_ne_bot_right (ω := ω) (f := f) (g := g) p hp hvalue
  obtain ⟨hf', hg'⟩ := approach_prices_finite p hf hg hcost
  exact ⟨⟨hf', hf⟩, ⟨hg', hg⟩⟩

private theorem renew_controlled_split {μ : PtNorm 1} {t : ℝ} {L : ℕ} (hL : 1 ≤ L)
    {i₀ i₁ l r a b x x' c₀ c₁ : ℤ} {ω : Config 1} {z : Vertex 1} {Wb Qb : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L l x))
    (p₂ : (latticeGraph 1).Walk (cutSite L l x) (cutSite L r x'))
    (p₃ : (latticeGraph 1).Walk (cutSite L r x') (cutSite L i₁ b))
    (hEq : p = p₁.append (p₂.append p₃)) (hLayer : IsLayeredWalk L l r p₂)
    (hlr : l ≤ r) (hl : c₀ ≤ l * L) (hr : r * L ≤ c₁)
    (hCtl : WalkControlled μ t ω c₀ c₁ z Wb Qb p) :
    |lineOffset t 0 (cutSite L l x - z)| ≤ Wb ∧
      |lineOffset t 0 (cutSite L r x' - z)| ≤ Wb ∧
      |reducedCost μ t (deriv (slopeCost μ) t) ω p₂| ≤ Qb := by
  have hlr' := mul_le_mul_of_nonneg_right hlr (Int.natCast_nonneg L)
  refine ⟨hCtl.1 _ ?_ hl (hlr'.trans hr), hCtl.1 _ ?_ (hl.trans hlr') hr,
    hCtl.2 _ _ _ _ _ hEq ?_⟩
  · rw [hEq]
    exact Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
  · rw [hEq]
    apply Walk.support_subset_support_append_right
    exact Walk.support_subset_support_append_right _ _ (Walk.start_mem_support _)
  · intro v hv
    have hcol := renew_support_columns hL p₂ hLayer ⟨le_rfl, hlr'⟩ v hv
    exact ⟨hl.trans hcol.1, hcol.2.trans hr⟩

private theorem renew_external_cost {μ : PtNorm 1} {t : ℝ} {L : ℕ}
    {i₀ i₁ l r a b x x' : ℤ} {f g : ℤ → EReal} {ω : Config 1} {Q Creg Pstar : ℝ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (p₁ : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L l x))
    (p₂ : (latticeGraph 1).Walk (cutSite L l x) (cutSite L r x'))
    (p₃ : (latticeGraph 1).Walk (cutSite L r x') (cutSite L i₁ b))
    (hEq : p = p₁.append (p₂.append p₃)) (hp : IsLayeredWalk L i₀ i₁ p)
    (hfa : f a ≠ ⊤ ∧ f a ≠ ⊥) (hgb : g b ≠ ⊤ ∧ g b ≠ ⊥)
    (hOld : layeredValue μ t L i₀ i₁ f g ω ≠ ⊤ ∧ layeredValue μ t L i₀ i₁ f g ω ≠ ⊥)
    (hhi : pricedCost μ t L i₀ i₁ f g ω p ≤
      layeredValue μ t L i₀ i₁ f g ω + ((Pstar * scaleR μ L t : ℝ) : EReal))
    (hCostOld : |reducedCost μ t (deriv (slopeCost μ) t) ω p₂| ≤ Creg * Q)
    (hQ : 0 ≤ Q) (hSl : Pstar * scaleR μ L t ≤ Q) :
    let old := layeredValue μ t L i₀ i₁ f g ω
    let cost := @reducedCost μ t (deriv (slopeCost μ) t) ω
    |(f a).toReal + cost p₁ + (cost p₃ + (g b).toReal) - old.toReal| ≤ (Creg + 1) * Q := by
  intro old cost
  have hlo := approach_layeredValue_le (μ := μ) (t := t) (f := f) (g := g) (ω := ω) p hp
  have hpc := renew_pricedCost_real (μ := μ) (t := t) (f := f) (g := g) (η := ω) p hfa hgb
  change old ≤ pricedCost μ t L i₀ i₁ f g ω p at hlo
  change pricedCost μ t L i₀ i₁ f g ω p ≤ old + ((Pstar * scaleR μ L t : ℝ) : EReal) at hhi
  have hcoe : (old.toReal : EReal) = old := EReal.coe_toReal hOld.1 hOld.2
  rw [hpc, ← hcoe, EReal.coe_le_coe_iff, hEq, reducedCost_append, reducedCost_append] at hlo
  rw [hpc, ← hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff, hEq,
    reducedCost_append, reducedCost_append] at hhi
  have hcost := abs_le.mp hCostOld
  dsimp only [cost]
  exact abs_le.mpr ⟨by nlinarith only [hlo, hcost.2, hQ],
    by nlinarith only [hhi, hcost.1, hSl]⟩

private theorem renew_center_in_box (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) (κ y : ℤ) :
    cutSite L κ y ∈ approachBox μ t L (T * ρ) κ y := by
  change κ * L ≤ κ * L ∧ κ * L ≤ (κ + ((T * ρ : ℕ) : ℤ)) * L ∧
    |lineOffset t 0 (cutSite L κ y - cutSite L κ y)| ≤ 4 * scaleW μ (↑(T * ρ) * ↑L) t
  refine ⟨le_rfl, mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L), ?_⟩
  rw [sub_self, show lineOffset t 0 (0 : Vertex 1) = 0 by simp [lineOffset], abs_zero]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem renew_middle_cost {μ : PtNorm 1} {t Q CD : ℝ} {ω : Config 1}
    {a b c : Vertex 1} (p : (latticeGraph 1).Walk a b) (q : (latticeGraph 1).Walk b c)
    (hp : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ CD * Q)
    (hq : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ CD * Q) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (p.append q) ≤ 2 * CD * Q := by
  rw [reducedCost_append]
  linarith only [hp, hq]

private theorem renew_positive_budgets {Creg CD c : ℝ}
    (hCreg : 0 < Creg) (hCD : 0 < CD) (hc : 0 < c) :
    let B := Creg + 1
    let C₁ := B + 3 * CD
    let C₂ := C₁ + (B + 2 * CD)
    let C₀s := 10 + C₂ / c + (Creg + CD) / c ^ 2
    0 < B ∧ 0 < C₁ ∧ 0 < C₂ ∧ 10 ≤ C₀s := by
  intro B C₁ C₂ C₀s
  have hB : 0 < B := by dsimp [B]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨hB, hC₁, hC₂, ?_⟩
  dsimp only [C₀s]
  linarith only [show 0 ≤ C₂ / c by positivity, show 0 ≤ (Creg + CD) / c ^ 2 by positivity]

/-- Lemma o:renew (pl:4173–4175), deterministic in the old field `ω` and the replacement `ξ` of the
cylinder: at a regular radius of an encounter, on a replacement with (i)–(ii), both infima move by
  at
most `C₁ Q_r`, `E_z(C₀)` (at length `Tr`) holds for every `C₀ ≥ C₀*`, an old walk of slack `b` is
restored to slack at most `b + C₂ Q_r` keeping its prefix to the first visit to `𝒞_z` (or its suffix
from the last visit); `C₁, C₂, C₀*` do not depend on `σ`. -/
theorem renew_of_regularRadius_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁)
    (_hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (_hυ' : υ < lam₁ / 2)
    (_hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (_hD₀ : 1 ≤ D₀) (_hα : 0 < α)
    (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D) (_hDC : 10 * Creg < D) (hCD : 0 < CD) :
    ∃ C₁ C₂ C₀s : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 10 ≤ C₀s ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω ξ : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      CylinderConnections μ t (k ^ 19) (2 ^ j) (T₀ + 2) D Creg CD (gridCut (2 ^ j) i)
        (gridHeight μ t (k ^ 19) (2 ^ j) i h)
        (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) →
      CylinderLowerBounds μ t (k ^ 19) (2 ^ j) (T₀ + 2) D Creg CD (gridCut (2 ^ j) i)
        (gridHeight μ t (k ^ 19) (2 ^ j) i h)
        (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) →
      (∀ J, |(layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ)).toReal -
          (layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω).toReal| ≤
          C₁ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) ≠ ⊥) ∧
      (∀ C₀ : ℝ, C₀s ≤ C₀ →
        refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ ∈
          approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ∧
      (∀ (J : Fin 2) (a b : ℤ) (v : Vertex 1)
        (p : (latticeGraph 1).Walk (cutSite (k ^ 19) i₀ a) v)
        (q : (latticeGraph 1).Walk v (cutSite (k ^ 19) i₁ b)),
        IsLayeredWalk (k ^ 19) i₀ i₁ (p.append q) →
        v ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) →
        ((∀ w ∈ p.support, w ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D
            (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h) → w = v) →
          ∃ (b' : ℤ) (q' : (latticeGraph 1).Walk v (cutSite (k ^ 19) i₁ b')),
            IsLayeredWalk (k ^ 19) i₀ i₁ (p.append q') ∧
            pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) (p.append q') ≤
              layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) +
              (pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J) ω (p.append q) -
                layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω) +
              ((C₂ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t : ℝ) : EReal)) ∧
        ((∀ w ∈ q.support, w ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D
            (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h) → w = v) →
          ∃ (a' : ℤ) (p' : (latticeGraph 1).Walk (cutSite (k ^ 19) i₀ a') v),
            IsLayeredWalk (k ^ 19) i₀ i₁ (p'.append q) ∧
            pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) (p'.append q) ≤
              layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) +
              (pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J) ω (p.append q) -
                layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω) +
              ((C₂ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t : ℝ) : EReal))) := by
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let B := Creg + 1
  let C₁ := B + 3 * CD
  let C₂ := C₁ + (B + 2 * CD)
  let C₀s := 10 + C₂ / c + (Creg + CD) / c ^ 2
  obtain ⟨hB, hC₁, hC₂, hC₀s⟩ := renew_positive_budgets hCreg hCD hc
  obtain ⟨k₀, hk₀⟩ := renew_eventually_scale_separation μ c A₀ lam₁ lam₂ υ hc hlam₂ hυ T₀ 0 hg
  refine ⟨C₁, C₂, C₀s, hC₁, hC₂, hC₀s, k₀, ?_⟩
  intro k hk t ht i₀ i₁ _horder _hspan f g j hr₀ hr₁ i h ω ξ hdist₀ hdist₁ hUold hEnc hReg hCon hLow
  let L : ℕ := k ^ 19
  let ρ : ℕ := 2 ^ j
  let T : ℕ := T₀ + 2
  let κ := gridCut ρ i
  let y := gridHeight μ t L ρ i h
  let z := cutSite L κ y
  let xl : ℤ := κ - 2 * T * ρ
  let xr : ℤ := κ + 2 * T * ρ
  let R := resampleCylinder μ t L ρ T D κ y
  let η := refill (resampleCylinderEdges μ t L ρ T D κ y) ω ξ
  let Q := scaleR μ (ρ * L : ℕ) t
  let W := scaleW μ (ρ * L : ℕ) t
  let Pstar := Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀
  let M := ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)
  let old J := layeredValue μ t L i₀ i₁ (f J) (g J) ω
  let new J := layeredValue μ t L i₀ i₁ (f J) (g J) η
  let cost := fun (ω' : Config 1) => @reducedCost μ t (deriv (slopeCost μ) t) ω'
  obtain ⟨hL, hρ, _, hW, hSl, hQs, hWs, hM⟩ := hk₀ k hk t ht ρ hr₀ hr₁
  have hQ : 0 ≤ Q := Real.sSup_nonneg fun _ hx => hx.1.le
  have hm : 0 < (T : ℤ) * ρ := mul_pos (by dsimp only [T]; omega) (by omega)
  obtain ⟨hl₀', hli', hir', hr₁'⟩ := renew_cut_order_at_radius (T₀ := T₀) hL hρ i₀ i₁ i M
    hM hdist₀ hdist₁
  have hlr := hli'.trans hir'
  have hbox : approachBox μ t L (T * ρ) κ y ⊆ R :=
    renew_box_subset_cylinder μ t L ρ T κ y (show 4 * (T : ℝ) ≤ D by
      have hTn : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
      simp only [T, Nat.cast_add, Nat.cast_ofNat]
      linarith only [hD, hTn]) (zero_le_one.trans hW) (by simpa only [T, Nat.cast_add,
        Nat.cast_ofNat] using hWs)
  obtain ⟨a, b, y₀, p, q, hE, hdisj⟩ := hEnc
  have hp (J) := (hE J).1
  have hq (J) := (hE J).2.1
  have hpq (J) : IsLayeredWalk L i₀ i₁ ((p J).append (q J)) :=
    (hp J).append (hl₀'.le.trans hli') (hir'.trans hr₁'.le) (hq J)
  have hOldWalk (J) : IsEncounterWalk μ t L i₀ i₁ (f J) (g J) Pstar (2 * M) i h ω
      ((p J).append (q J)) := by
    obtain ⟨_, _, htop, hbot, hcost, hh, hcuts⟩ := hE J
    refine ⟨hpq J, htop, hbot, hcost, ?_, hcuts⟩
    rwa [walkCutHeight_eq_of_append hL _ _ (hp J) (hq J)]
  have hCtl (J) := hReg.1 J (a J) (b J) ((p J).append (q J)) (hOldWalk J)
  have hprices (J) := renew_encounter_finite_prices ((p J).append (q J)) (hpq J)
    (hUold J).2 (hOldWalk J).2.1
  have hfa (J) := (hprices J).1
  have hgb (J) := (hprices J).2
  classical
  choose x x' p₁ p₂old p₃ hpEq hpEdge hp₁ hp₂old hp₃ using fun J =>
    renew_split_encounter hL hl₀'.le hli' hir' hr₁'.le (p J) (q J) (hp J) (hq J)
  have hl30 : (κ - 30 * (T : ℤ) * ρ) * L ≤ xl * L :=
    mul_le_mul_of_nonneg_right (by dsimp only [xl]; linarith only [hm]) (Int.natCast_nonneg L)
  have hr30 : xr * L ≤ (κ + 30 * (T : ℤ) * ρ) * L :=
    mul_le_mul_of_nonneg_right (by dsimp only [xr]; linarith only [hm]) (Int.natCast_nonneg L)
  have hCtlW (J) (v) (hv : v ∈ ((p J).append (q J)).support)
      (hv₀ : (κ - 30 * (T : ℤ) * ρ) * L ≤ v.1)
      (hv₁ : v.1 ≤ (κ + 30 * (T : ℤ) * ρ) * L) :
      |lineOffset t 0 (v - z)| ≤ Creg * W := by
    simpa only [W, Nat.cast_mul] using (hCtl J).1 v hv hv₀ hv₁
  have hsplit (J) := renew_controlled_split hL _ (p₁ J) (p₂old J) (p₃ J) (hpEq J)
    (hp₂old J) hlr hl30 hr30 (hCtl J)
  have hx (J) : |lineOffset t 0 (cutSite L xl (x J) - z)| ≤ Creg * W := by
    simpa only [W, Nat.cast_mul] using (hsplit J).1
  have hx' (J) : |lineOffset t 0 (cutSite L xr (x' J) - z)| ≤ Creg * W := by
    simpa only [W, Nat.cast_mul] using (hsplit J).2.1
  have hExt (J) := renew_external_cost ((p J).append (q J)) (p₁ J) (p₂old J) (p₃ J)
    (hpEq J) (hpq J) (hfa J) (hgb J) (hUold J) (hOldWalk J).2.2.2.1
    (by simpa only [Q, Nat.cast_mul] using (hsplit J).2.2) hQ hSl
  have hCon' (J) (v : Vertex 1) (l : ℤ) (hv : v ∈ R) (h₀ : κ - T * ρ ≤ l)
      (h₁ : l < κ + T * ρ) (hv₀ : l * L ≤ v.1) (hv₁ : v.1 ≤ (l + 1) * L) :=
    hCon (x J) (x' J) v l (by simpa only [W, Nat.cast_mul] using hx J)
      (by simpa only [W, Nat.cast_mul] using hx' J) hv h₀ h₁ hv₀ hv₁
  have hzBox := renew_center_in_box μ t L ρ T κ y
  have hκlo : κ - T * ρ ≤ κ := by omega
  have hκhi : κ < κ + T * ρ := by omega
  have hzr : z.1 ≤ (κ + 1) * L :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L)
  choose s hs hsc hsw using fun J => (hCon' J z κ (hbox hzBox) hκlo hκhi le_rfl hzr).1
  choose v hv hvc hvw using fun J => (hCon' J z κ (hbox hzBox) hκlo hκhi le_rfl hzr).2
  let m (J) := (s J).append (v J)
  have hmLayer (J) : IsLayeredWalk L xl xr (m J) :=
    approach_append_overlapping_layer (by dsimp only [xl]; linarith only [hm])
      (by dsimp only [xr]; linarith only [hm]) (hs J) (hv J)
  have hmCost (J) : cost η (m J) ≤ 2 * CD * Q :=
    renew_middle_cost (s J) (v J) (by simpa only [Q, Nat.cast_mul] using hsc J)
      (by simpa only [Q, Nat.cast_mul] using hvc J)
  have hValues (J) : new J ≠ ⊤ ∧ new J ≠ ⊥ ∧ |(new J).toReal - (old J).toReal| ≤ C₁ * Q :=
    renew_value_comparison hL hm hl₀' hr₁' hQ hCD.le B hB.le (hUold J) hReg.2.2.1 hLow
      (p₁ J) (p₃ J) (hp₁ J) (hp₃ J) (hx J) (hx' J) (hfa J) (hgb J) (hExt J)
      (m J) (hmLayer J) (hmCost J)
  have hValLower (J) : (old J).toReal - (new J).toReal ≤ C₁ * Q := by
    linarith only [(abs_le.mp (hValues J).2.2).1]
  refine ⟨fun J => ⟨(hValues J).2.2, (hValues J).1, (hValues J).2.1⟩, ?_, ?_⟩
  · have hCD₂ : CD ≤ C₂ := by dsimp only [C₂, C₁, B]; linarith only [hCreg, hCD]
    refine renew_approach_witness μ t L ρ T i₀ i₁ κ y f g η hc hCreg hCD hCD₂ hL hm hQ hQs
      hbox hl₀' hr₁' i a b y₀ x x' p q p₁ p₂old p₃ s v hpEq hpEdge hdisj hp₁ hp₃ hmLayer
      hCtlW hsw hvw hx hx' hCon hLow fun J => ?_
    exact renew_witness_slack B (p₁ J) (p₃ J) (hp₁ J) (hp₃ J) (hfa J) (hgb J)
      (abs_le.mp (hExt J)).2 ⟨(hValues J).1, (hValues J).2.1⟩
      (hValLower J) (m J) (hmCost J)
  · intro J a' b' v' p' q' hpq' _hv'
    have hV : new J ≠ ⊤ ∧ new J ≠ ⊥ := ⟨(hValues J).1, (hValues J).2.1⟩
    exact ⟨fun hpre => renew_restore_prefix hL hm hl₀' hr₁' hQ hCD.le B hB.le
      (hUold J) hReg.2.2.1 hCon (p₁ J) (p₃ J) (hp₁ J) (hp₃ J) (hx J) (hx' J)
      (hfa J) (hgb J) (abs_le.mp (hExt J)).2 hV (hValLower J) p' q' hpq' hpre,
      fun hpost => renew_restore_suffix hL hm hl₀' hr₁' hQ hCD.le B hB.le
        (hUold J) hReg.2.2.1 hCon (p₁ J) (p₃ J) (hp₁ J) (hp₃ J) (hx J) (hx' J)
        (hfa J) (hgb J) (abs_le.mp (hExt J)).2 hV (hValLower J) p' q' hpq' hpost⟩

end FPPCurvature
