/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxDefect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxCount

/-!
# Helpers for `priceDifference_small`: the probability bound in the grid world

Source: Part V, Section 9.1. In the world of the grid roads, outside a null set and outside the
path-count exception
(a deficient simple path of at least `m` steps starting in the region `R`), the event `|L₊ - L₋| ≤
a` forces the gain of
the low resamplings of the weights of the edges of `R` to be at least `θ c₀ n Δ`
(`defect_ge_of_good`). By conditioning
off these weights (`integral_defect_le`) the probability of this is at most `Γ / (θ c₀ n Δ)`
(`gridBad_le`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The edges with both endpoints in `V`, as an index type. -/
abbrev Fam (V : Finset (ℤ × ℤ)) : Type := {e // e ∈ edgeFinset V}

noncomputable instance (V : Finset (ℤ × ℤ)) : DecidableEq (Fam V) := Classical.decEq _

/-- The path-count exception: a simple path of at least `m` steps starting in `V` with fewer than
`θ` times its length
of high darts. -/
def ExcSet (V : Finset (ℤ × ℤ)) (m : ℕ) (θ : ℝ) (bHi : ℝ≥0) : Set Config :=
  {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y, γ.IsPath ∧ m ≤ γ.length ∧
    ((γ.darts.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length : ℝ) < θ * γ.length}

/-- A near-minimizing admissible crossing exists. -/
theorem exists_candidate (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) {w : World π.U (Bool × ℤ)} {ℓ₀ : ℝ}
    (hlink : link π φ j k w = (ℓ₀ : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x y : ℤ) (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) w).val.1 x)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) w).val.1 y)),
      IsAdmissibleCrossing g n φ j k γ ∧ linkCost π φ j k w x y γ < ℓ₀ + ε := by
  have h : link π φ j k w < ((ℓ₀ + ε : ℝ) : EReal) := by
    rw [hlink]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  unfold link at h
  obtain ⟨x, h⟩ := iInf_lt_iff.mp h
  obtain ⟨y, h⟩ := iInf_lt_iff.mp h
  obtain ⟨γ, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hγ, h⟩ := iInf_lt_iff.mp h
  exact ⟨x, y, γ, hγ, EReal.coe_lt_coe_iff.mp h⟩

/-- The good worlds: both walls tracked (also after merging), both nodes present, and the lower link
finite.
-/
def Good (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (E : Set Edge) (w : World π.U (Bool × ℤ)) : Prop :=
  RoadOK π E (gridRoad g n φ (true, j)) w ∧ RoadOK π E (gridRoad g n φ (true, j + 1)) w ∧
    (∃ k, gNode π φ j w = some k) ∧ (∃ k, gNode π φ (j + 1) w = some k) ∧
    link π φ j (primaryRow j false) w ≠ ⊤ ∧ link π φ j (primaryRow j false) w ≠ ⊥

/-- On a good world outside the exception, the event `|L₊ - L₋| ≤ a` gives a gain of at least `θ c₀
n Δ`.
-/
theorem defect_ge_of_good (π : RoadPair P g n) (φ : ℝ) (j : ℤ) {V : Finset (ℤ × ℤ)} {R : ℤ × ℤ →
Prop}
    {θ c₀ : ℝ} (hV : ∀ v, v ∈ V ↔ R v)
    (hex : ∀ (j' : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j' : ℝ) • directionA g + φ • directionB g))
    i = z)
    (hsmall : 2 * ((g.s : ℝ) / 1000) + 3 * latticeConstant g / n ≤ 1 / 16)
    (hword : ∀ (x y : ℤ × ℤ) (γ : grid.Walk x y), IsAdmissibleCrossing g n φ j (primaryRow j false)
    γ →
      abCoord g ((1 / (n : ℝ)) • toPlane x) 0 ≤ (j : ℝ) + 1 / 16 →
      (j : ℝ) + 15 / 16 ≤ abCoord g ((1 / (n : ℝ)) • toPlane y) 0 →
      ∃ (a b : ℤ × ℤ) (γ' : grid.Walk a b), γ'.IsPath ∧ (∀ v ∈ γ'.support, R v) ∧
        c₀ * (n : ℝ) ≤ (γ'.length : ℝ) ∧ ∀ e ∈ γ'.edges, e ∈ γ.edges)
    (hE : Geom g n φ j (Set.range (Subtype.val : Fam V → Edge)))
    {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (F : Measure ℝ≥0) [IsProbabilityMeasure F] {bHi ℓ : ℝ≥0}
    (hℓ : (ℓ : ℝ) + Δ = bHi) (hL : 0 < F (Set.Iic ℓ)) (hθ : 0 < θ) (hc₀ : 0 < c₀)
    (_hm : 1 ≤ ⌈c₀ * (n : ℝ)⌉₊) {w : World π.U (Bool × ℤ)}
    (hw : Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w)
    (hexc : w.1 ∉ ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi)
    (hband : |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ a) :
    θ * c₀ * n * Δ ≤ defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w := by
  classical
  obtain ⟨hA, hB, ⟨⟨g1, w1⟩, hk1⟩, ⟨⟨g2, w2⟩, hk2⟩, hlt, hgt⟩ := hw
  set ℓ₀ : ℝ := (link π φ j (primaryRow j false) w).toReal with hℓ₀
  have hlink : link π φ j (primaryRow j false) w = (ℓ₀ : EReal) := (EReal.coe_toReal hlt hgt).symm
  have hn : (0 : ℝ) < n := by positivity
  refine defect_ge π φ j Subtype.val_injective hE ha hΔ F hℓ hL hk1 hk2 hlink hband hA hB
    (k := θ * c₀ * n) (by positivity) ?_
  intro ε hε hεΔ
  obtain ⟨x, y, γ, hγ, hcand⟩ := exists_candidate π φ j (primaryRow j false) hlink hε
  have hx := (abs_le.mp ((wall_vertex_xi π φ j (hex j) hA.track x).trans hsmall)).2
  have hy := (abs_le.mp ((wall_vertex_xi π φ (j + 1) (hex (j + 1)) hB.track y).trans hsmall)).1
  push_cast at hy
  obtain ⟨a', b', γ', hpath, hsupp, hlen, hsub⟩ := hword _ _ γ hγ (by linarith) (by linarith)
  have hcount := card_high_le γ' hpath (fun v hv => (hV v).mpr (hsupp v hv)) w.1 bHi
  have hnot : θ * (γ'.length : ℝ) ≤ ((γ'.darts.filter fun d => bHi < w.1 ⟨d.edge,
  d.edge_mem⟩).length : ℝ) := by
    by_contra hlt'
    push Not at hlt'
    refine hexc ⟨a', (hV a').mpr (hsupp a' γ'.start_mem_support), b', γ', hpath, ?_, hlt'⟩
    exact Nat.ceil_le.mpr hlen
  refine ⟨Finset.univ.filter (fun i : Fam V => bHi < w.1 i.val ∧ i.val.val ∈ γ'.edges), ?_, ?_⟩
  · have h1 : θ * (c₀ * n) ≤ θ * (γ'.length : ℝ) := mul_le_mul_of_nonneg_left hlen hθ.le
    have h2 : ((γ'.darts.filter fun d => bHi < w.1 ⟨d.edge, d.edge_mem⟩).length : ℝ) ≤
        ((Finset.univ.filter (fun i : Fam V => bHi < w.1 i.val ∧
            i.val.val ∈ γ'.edges)).card : ℝ) := by
      exact_mod_cast hcount
    calc θ * c₀ * n = θ * (c₀ * n) := by ring
      _ ≤ _ := by linarith
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨hi.1, x, y, γ, hγ, hcand, hsub _ hi.2⟩


/-- Markov's inequality in the form used here. -/
theorem measure_ge_le_of_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
[IsProbabilityMeasure ν]
    {φ : Ω → ℝ} (h0 : 0 ≤ᵐ[ν] φ) (hint : Integrable φ ν) {ε Γ : ℝ} (hε : 0 < ε)
    (hΓ : ∫ x, φ x ∂ν ≤ Γ) : ν {x | ε ≤ φ x} ≤ ENNReal.ofReal (Γ / ε) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 hint ε
  have h2 : ν.real {x | ε ≤ φ x} ≤ Γ / ε := by
    rw [le_div_iff₀ hε]; linarith
  calc ν {x | ε ≤ φ x} = ENNReal.ofReal (ν.real {x | ε ≤ φ x}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Γ / ε) := ENNReal.ofReal_le_ofReal h2

/-- The probability bound in the world of the grid roads. -/
theorem gridBad_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (π : RoadPair
P g n)
    (φ : ℝ) (j : ℤ) {V : Finset (ℤ × ℤ)} {R : ℤ × ℤ → Prop} {θ c₀ c' C' : ℝ} (hV : ∀ v, v ∈ V ↔ R v)
    (hR : ∀ v, R v ↔
      (1 / 8 ≤ abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ∧
        abCoord g ((1 / (n : ℝ)) • toPlane v) 0 - (j : ℝ) ≤ 1 / 4 ∧
        |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - ((j : ℝ) + 7 / 16) * (g.s : ℝ)| ≤ (g.s : ℝ) /
        40))
    (hex : ∀ (j' : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j' : ℝ) • directionA g + φ • directionB g))
    i = z)
    (hKs : 10 * latticeConstant g ≤ (g.s : ℝ) * n)
    (hsmall : 2 * ((g.s : ℝ) / 1000) + 3 * latticeConstant g / n ≤ 1 / 16)
    (hword : ∀ (x y : ℤ × ℤ) (γ : grid.Walk x y), IsAdmissibleCrossing g n φ j (primaryRow j false)
    γ →
      abCoord g ((1 / (n : ℝ)) • toPlane x) 0 ≤ (j : ℝ) + 1 / 16 →
      (j : ℝ) + 15 / 16 ≤ abCoord g ((1 / (n : ℝ)) • toPlane y) 0 →
      ∃ (a b : ℤ × ℤ) (γ' : grid.Walk a b), γ'.IsPath ∧ (∀ v ∈ γ'.support, R v) ∧
        c₀ * (n : ℝ) ≤ (γ'.length : ℝ) ∧ ∀ e ∈ γ'.edges, e ∈ γ.edges)
    {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) {bHi ℓ : ℝ≥0} (hℓ : (ℓ : ℝ) + Δ = bHi) (hL : 0 < F (Set.Iic
    ℓ))
    (hθ : 0 < θ) (hc₀ : 0 < c₀) (hm : 1 ≤ ⌈c₀ * (n : ℝ)⌉₊)
    (hperc : P (ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi) ≤
      ENNReal.ofReal (C' * V.card * Real.exp (-c' * ⌈c₀ * (n : ℝ)⌉₊)))
    (hnode : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
        (∃ k, gNode π φ j w = some k) ∧ (∃ k, gNode π φ (j + 1) w = some k))
    (hlink : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
        link π φ j (primaryRow j false) w ≠ ⊤ ∧ link π φ j (primaryRow j false) w ≠ ⊥)
    (htrA : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), Track π (gridRoad g n φ (true, j)) w)
    (htrB : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), Track π (gridRoad g n φ (true, j + 1)) w) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    worldLaw P π.U (Bool × ℤ)
        {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ a} ≤
      ENNReal.ofReal (C' * V.card * Real.exp (-c' * ⌈c₀ * (n : ℝ)⌉₊)) +
        ENNReal.ofReal (((2 * a + Δ) * Real.sqrt (2 * (V.card : ℝ) *
          ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal))) /
          (θ * c₀ * n * Δ)) := by
  classical
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hemb : Function.Injective (Subtype.val : Fam V → Edge) := Subtype.val_injective
  have hE : Geom g n φ j (Set.range (Subtype.val : Fam V → Edge)) :=
    geom_of_region g n φ j hR hex hKs (fun e he v hv => by
      obtain ⟨i, rfl⟩ := he
      exact (hV v).mp (mem_edgeFinset.mp i.property v hv))
  have hroadA := ae_roadOK F hPF π (Set.range (Subtype.val : Fam V → Edge)) _ hE.disjA htrA
  have hroadB := ae_roadOK F hPF π (Set.range (Subtype.val : Fam V → Edge)) _ hE.disjB htrB
  have hgood : ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), Good π φ j (Set.range (Subtype.val : Fam V →
  Edge)) w := by
    filter_upwards [hroadA, hroadB, hnode, hlink] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2, h4.1, h4.2⟩
  have hℓlt : ℓ < bHi := by
    have : (ℓ : ℝ) < bHi := by linarith
    exact_mod_cast this
  have hΦm := measurable_Phi π φ j a Δ
  have hΦ0 := Phi_nonneg π φ j ha.le hΔ.le
  have hΦB := Phi_le π φ j ha.le hΔ.le
  have hI := integral_defect_le P F hPF hemb bHi ℓ hℓlt hL (2 * a + Δ) (Phi π φ j a Δ) hΦm hΦ0 hΦB
  have hdm := measurable_defect hemb (bHi := bHi) hL (Phi π φ j a Δ) hΦm
  have hint : Integrable (defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ))
      (worldLaw P π.U (Bool × ℤ)) :=
    Integrable.of_bound hdm.aestronglyMeasurable (Fintype.card (Fam V) * (2 * a + Δ))
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact abs_defect_le hL (Phi π φ j a Δ) hΦ0 hΦB w)
  have hnn : 0 ≤ᵐ[worldLaw P π.U (Bool × ℤ)] defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j
  a Δ) := by
    filter_upwards [hgood] with w hw
    exact defect_nonneg π φ j hemb hE hw.1 hw.2.1 ha hΔ F hℓ hL
  have hcard : (Fintype.card (Fam V) : ℝ) ≤ 2 * (V.card : ℝ) := by
    have h1 : Fintype.card (Fam V) = (edgeFinset V).card := Fintype.card_coe _
    rw [h1]
    exact_mod_cast card_edgeFinset_le V
  have hK1 : 0 ≤ (F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal :=
  by
    positivity
  have hΓ : ∫ w, defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w ∂(worldLaw P π.U
  (Bool × ℤ)) ≤
      (2 * a + Δ) * Real.sqrt (2 * (V.card : ℝ) *
        ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal)) := by
    refine hI.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith))
    exact mul_le_mul_of_nonneg_right hcard hK1
  have hk : 0 < θ * c₀ * n * Δ := by positivity
  have hmark := measure_ge_le_of_integral (worldLaw P π.U (Bool × ℤ)) hnn hint hk hΓ
  have hsub : {w : World π.U (Bool × ℤ) | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal|
  ≤ a} ⊆
      (({w | ¬ Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w} ∪
        (Prod.fst ⁻¹' ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi)) ∪
        {w | θ * c₀ * n * Δ ≤ defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w}) := by
    intro w hw
    by_cases hg : Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w
    · by_cases hx : w.1 ∈ ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (defect_ge_of_good π φ j hV hex hsmall hword hE ha hΔ F hℓ hL hθ hc₀ hm hg hx
      hw)
    · exact Or.inl (Or.inl hg)
  have hnull : worldLaw P π.U (Bool × ℤ)
      {w | ¬ Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w} = 0 := ae_iff.mp hgood
  have hexc := (worldLaw_fst_le P π.U (Bool × ℤ) (ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi)).trans hperc
  calc worldLaw P π.U (Bool × ℤ)
        {w | |(gRow π φ j true w).toReal - (gRow π φ j false w).toReal| ≤ a}
      ≤ worldLaw P π.U (Bool × ℤ) ((({w | ¬ Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w} ∪
        (Prod.fst ⁻¹' ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi)) ∪
        {w | θ * c₀ * n * Δ ≤ defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w})) :=
        measure_mono hsub
    _ ≤ worldLaw P π.U (Bool × ℤ) (({w | ¬ Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w} ∪
        (Prod.fst ⁻¹' ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi))) +
        worldLaw P π.U (Bool × ℤ)
          {w | θ * c₀ * n * Δ ≤ defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w} :=
        measure_union_le _ _
    _ ≤ (worldLaw P π.U (Bool × ℤ) {w | ¬ Good π φ j (Set.range (Subtype.val : Fam V → Edge)) w} +
        worldLaw P π.U (Bool × ℤ) (Prod.fst ⁻¹' ExcSet V ⌈c₀ * (n : ℝ)⌉₊ θ bHi)) +
        worldLaw P π.U (Bool × ℤ)
          {w | θ * c₀ * n * Δ ≤ defect (Subtype.val : Fam V → Edge) F bHi ℓ (Phi π φ j a Δ) w} :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (0 + ENNReal.ofReal (C' * V.card * Real.exp (-c' * ⌈c₀ * (n : ℝ)⌉₊))) +
        ENNReal.ofReal (((2 * a + Δ) * Real.sqrt (2 * (V.card : ℝ) *
          ((F (Set.Ioi bHi)).toReal + (F (Set.Ioi bHi)).toReal ^ 2 / (F (Set.Iic ℓ)).toReal))) /
          (θ * c₀ * n * Δ)) := by
        refine add_le_add (add_le_add hnull.le hexc) hmark
    _ = _ := by rw [zero_add]

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
