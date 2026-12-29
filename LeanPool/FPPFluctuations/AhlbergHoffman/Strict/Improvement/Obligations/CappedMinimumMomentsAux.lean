/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.EntropyConcentration
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DetourCostLawAux
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The capped bounded minimum is a finite minimum of independent bounded path costs

Source: Part V, Section 2 (proof of Proposition 2.3, with Lemma 2.2). For `M ≥ 0`, `z` and a length
bound `L`,
the capped bounded minimum `F(ω) = boundedMinimum (min(ω_e, M)) 0 z L` is the minimum, over the
finite set of simple
paths `0 → z` of at most `L` steps, of the sum of the capped weights over the edges of the path. It
depends on the
weights of the finitely many edges `S` of these paths, and the law of the capped weights read on `S`
is a product
measure of laws supported in `[0, M]` (the weights are independent with a common law: the law of the
whole
configuration is the infinite product measure). Hence the concentration bound of
`entropy_concentration` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-! ### The edge set of a path -/

/-- The edge traversed by a dart. -/
def dartEdge (t : grid.Dart) : Edge := ⟨t.edge, t.edge_mem⟩

open Classical in
/-- The finite set of edges traversed by a walk. -/
noncomputable def walkEdgeSet {x y : ℤ × ℤ} (γ : grid.Walk x y) : Finset Edge :=
  (γ.darts.map dartEdge).toFinset

theorem card_walkEdgeSet_le {x y : ℤ × ℤ} (γ : grid.Walk x y) : (walkEdgeSet γ).card ≤ γ.length :=
  by
  classical
  unfold walkEdgeSet
  refine (List.toFinset_card_le _).trans ?_
  simp

/-- The cost of a path is the sum of the weights of its edges. -/
theorem walkCost_eq_sum_of_isPath (ω : Config) {x y : ℤ × ℤ} {γ : grid.Walk x y} (hγ : γ.IsPath) :
    walkCost ω γ = ∑ e ∈ walkEdgeSet γ, ω e := by
  classical
  have hnd : (γ.darts.map dartEdge).Nodup := by
    have h := hγ.isTrail.edges_nodup
    have hmap : (γ.darts.map dartEdge).map Subtype.val = γ.edges := by
      simp [dartEdge, SimpleGraph.Walk.edges, List.map_map, Function.comp_def]
    rw [← hmap] at h
    exact List.Nodup.of_map _ h
  unfold walkEdgeSet
  rw [List.sum_toFinset _ hnd]
  simp [walkCost, dartEdge, List.map_map, Function.comp_def]

/-! ### The law of the capped weights on a finite set of edges -/

/-- The weights are independent with common law `F`: the law of the configuration is the infinite
product of `F`.
-/
theorem eq_infinitePi_of_isIIDWeights_explicit (P : Measure Config) (F :
  Measure ℝ≥0)
    (hPF : IsIIDWeights P F) : P = Measure.infinitePi fun _ : Edge => F :=
      by
  have h := hPF.1.map_fun_eq_infinitePi_map fun e => measurable_pi_apply e
  simp only [(hPF.2 _).map_eq] at h
  simpa using h

/-- The weights `min(ω_e, M)`, as reals, read on a finite set `S` of edges, have the product law of
the law of
`min(τ, M)`. -/
theorem map_capped_restrict (P : Measure Config) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (M : ℝ≥0) (S : Finset Edge) :
    P.map (fun (ω : Config) (e : S) => ((min (ω e.val) M : ℝ≥0) : ℝ)) =
      Measure.pi fun _ : S => F.map fun s : ℝ≥0 => ((min s M : ℝ≥0) : ℝ) := by
  have hg : Measurable fun s : ℝ≥0 => ((min s M : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_id.min measurable_const)
  have h1 : (fun (ω : Config) (e : S) => ((min (ω e.val) M : ℝ≥0) : ℝ)) =
      (fun (w : S → ℝ≥0) (i : S) => ((min (w i) M : ℝ≥0) : ℝ)) ∘ S.restrict := rfl
  have hgm : Measurable fun (w : S → ℝ≥0) (i : S) => ((min (w i) M : ℝ≥0) : ℝ) :=
    Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  rw [h1, ← Measure.map_map hgm (Finset.measurable_restrict S),
  eq_infinitePi_of_isIIDWeights_explicit P F hPF, Measure.infinitePi_map_restrict,
    Measure.pi_map_pi fun _ => hg.aemeasurable]

/-! ### Concentration of the capped bounded minimum -/

/-- Concentration of the capped bounded-length minimum around its mean, with a numerical constant
(`C` of
`entropy_concentration`): the minimum over the finitely many simple paths of at most `L` steps,
  with the weights
`min(ω_e, M)`. -/
theorem cappedMinimum_tail_aux (P : Measure Config) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ≥0) (z : ℤ × ℤ) (L : ℕ), (boundedPaths 0 z L).Nonempty → ∀ t : ℝ, 0 < t
    →
      P {ω | t < |(boundedMinimum (fun e => min (ω e) M) 0 z L).toReal -
          ∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z L).toReal ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (C * ((L : ℝ) * (M : ℝ) ^ 2 + (M : ℝ) * t))))) := by
  classical
  obtain ⟨C, hC, hEnt⟩ := entropy_concentration
  refine ⟨C, hC, fun M z L hne t ht => ?_⟩
  -- the finite set of paths and the finite set of edges they use
  set paths : Finset (grid.Walk 0 z) := (boundedPaths_finite 0 z L).toFinset with hpaths
  have hmem : ∀ γ, γ ∈ paths ↔ γ ∈ boundedPaths 0 z L := fun γ => Set.Finite.mem_toFinset _
  have hpne : paths.Nonempty := by
    obtain ⟨γ, hγ⟩ := hne
    exact ⟨γ, (hmem γ).2 hγ⟩
  set S : Finset Edge := paths.biUnion walkEdgeSet with hS
  have hSmem : ∀ γ ∈ paths, ∀ e ∈ walkEdgeSet γ, e ∈ S := fun γ hγ e he =>
    Finset.mem_biUnion.2 ⟨γ, hγ, he⟩
  -- the capped weights as reals on `S`
  let g : ℝ≥0 → ℝ := fun s => ((min s M : ℝ≥0) : ℝ)
  have hg : Measurable g := measurable_coe_nnreal_real.comp (measurable_id.min measurable_const)
  let r : Config → (S → ℝ) := fun ω e => g (ω e.val)
  have hr : Measurable r := Measurable.of_eval fun e => hg.comp (measurable_pi_apply e.val)
  let ν : S → Measure ℝ := fun _ => F.map g
  have hlaw : P.map r = Measure.pi ν := map_capped_restrict P F hPF M S
  have hν : ∀ e, ∀ᵐ x ∂(ν e), x ∈ Set.Icc (0 : ℝ) (M : ℝ) := fun e => by
    refine (ae_map_iff hg.aemeasurable (measurableSet_Icc : MeasurableSet {x : ℝ | x ∈ Set.Icc 0 (M
    : ℝ)})).2
      (ae_of_all _ fun s => ⟨NNReal.coe_nonneg _, ?_⟩)
    exact_mod_cast min_le_right s M
  -- the family of edge sets of paths
  let fam : Finset (Finset S) := paths.image fun γ => (walkEdgeSet γ).subtype (· ∈ S)
  have hfam : fam.Nonempty := hpne.image _
  have hL : ∀ s ∈ fam, s.card ≤ L := by
    intro s hs
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hs
    calc ((walkEdgeSet γ).subtype (· ∈ S)).card = ((walkEdgeSet γ).filter (· ∈ S)).card :=
          Finset.card_subtype _ _
      _ ≤ (walkEdgeSet γ).card := Finset.card_filter_le _ _
      _ ≤ γ.length := card_walkEdgeSet_le γ
      _ ≤ L := ((hmem γ).1 hγ).2
  let Fv : (S → ℝ) → ℝ := fun w => fam.inf' hfam (fun s => ∑ e ∈ s, w e)
  have hFvm : Measurable Fv := by
    have : Fv = fam.inf' hfam (fun s (w : S → ℝ) => ∑ e ∈ s, w e) := by
      funext w
      simp [Fv, Finset.inf'_apply]
    rw [this]
    exact Finset.inf'_induction (p := fun f : (S → ℝ) → ℝ => Measurable f) hfam _
      (fun _ h1 _ h2 => h1.inf h2)
      (fun s _ => Finset.measurable_sum _ fun e _ => measurable_pi_apply e)
  -- the cost of a path in terms of `r`
  have hpathcost : ∀ (ω : Config) (γ : grid.Walk 0 z), γ ∈ paths →
      ((walkCost (fun e => min (ω e) M) γ : ℝ≥0) : ℝ) = ∑ e ∈ (walkEdgeSet γ).subtype (· ∈ S), r ω e
      := by
    intro ω γ hγ
    rw [walkCost_eq_sum_of_isPath _ ((hmem γ).1 hγ).1, NNReal.coe_sum,
      Finset.sum_subtype_of_mem (fun e : Edge => ((min (ω e) M : ℝ≥0) : ℝ)) (hSmem γ hγ)]
  -- the capped bounded minimum is `Fv ∘ r`
  have hFvr : ∀ ω : Config, (boundedMinimum (fun e => min (ω e) M) 0 z L).toReal = Fv (r ω) := by
    intro ω
    obtain ⟨γ₀, -, hγ₀, hmin⟩ := exists_boundedMinimizer (ω := fun e => min (ω e) M) hne
    apply le_antisymm
    · refine (Finset.le_inf'_iff hfam _).2 fun s hs => ?_
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hs
      rw [← hpathcost ω γ hγ]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (boundedMinimum_le_walkCost _ ((hmem γ).1 hγ))
    · have hγ₀' : γ₀ ∈ paths := (hmem γ₀).2 hγ₀
      refine (Finset.inf'_le _ (Finset.mem_image_of_mem _ hγ₀')).trans ?_
      rw [← hpathcost ω γ₀ hγ₀', hmin]
      simp
  have hint : ∫ ω, Fv (r ω) ∂P = ∫ w, Fv w ∂(Measure.pi ν) := by
    rw [← hlaw, integral_map hr.aemeasurable hFvm.aestronglyMeasurable]
  have hset : {ω : Config | t < |(boundedMinimum (fun e => min (ω e) M) 0 z L).toReal -
        ∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z L).toReal ∂P|} =
      r ⁻¹' {w | t < |Fv w - ∫ w', Fv w' ∂(Measure.pi ν)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hFvr, hint]
  have hmain := hEnt S ν (M : ℝ) M.val_nonneg L hν fam hfam hL Fv (fun w => rfl) t ht
  rw [hset]
  exact (Measure.le_map_apply hr.aemeasurable _).trans (hlaw ▸ hmain)

/-! ### Arithmetic of the exponent -/

/-- The exponent of the concentration bound with `L = k b⁸`, `M = b²`, `t = b^s` dominates `b^e / (C
(k + 1))`.
-/
theorem exponent_ge {C : ℝ} (hC : 0 < C) (k : ℕ) {b : ℝ} (hb : 1 ≤ b) {s e : ℕ} (hs : s ≤ 10)
    (he : e + 12 = 2 * s) :
    1 / (C * ((k : ℝ) + 1)) * b ^ e ≤
      (b ^ s) ^ 2 / (C * ((k : ℝ) * b ^ 8 * (b ^ 2) ^ 2 + b ^ 2 * b ^ s)) := by
  have hb0 : 0 < b := by linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : b ^ 2 * b ^ s ≤ b ^ 12 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hb (by omega)
  have hden : 0 < C * ((k : ℝ) * b ^ 8 * (b ^ 2) ^ 2 + b ^ 2 * b ^ s) := by positivity
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hden]
  have h2 : (b ^ s) ^ 2 = b ^ e * b ^ 12 := by
    rw [← pow_mul, ← pow_add, mul_comm s 2, ← he]
  have h3 : (k : ℝ) * b ^ 8 * (b ^ 2) ^ 2 = k * b ^ 12 := by ring
  rw [h2, h3]
  calc b ^ e * (C * ((k : ℝ) * b ^ 12 + b ^ 2 * b ^ s))
      ≤ b ^ e * (C * ((k : ℝ) * b ^ 12 + b ^ 12)) := by gcongr
    _ = b ^ e * b ^ 12 * (C * ((k : ℝ) + 1)) := by ring

/-- A power of `R` with exponent `n/8` as a power of the eighth root of `R`. -/
theorem rpow_eighth {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {q : ℝ} (hq : q = n / 8) :
    R ^ q = (R ^ (1 / 8 : ℝ)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR, hq]
  congr 1
  ring

/-! ### Mean of the detour costs along a list of bonds -/

theorem lintegral_bonds_sum (P : Measure Config) (w : ℝ≥0∞) (bonds : List ((ℤ × ℤ) × Bool))
    (hb : ∀ b ∈ bonds, ∫⁻ ω, (detourCost ω b.1 b.2 : ℝ≥0∞) ∂P = w) :
    ∫⁻ ω, (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum ∂P = bonds.length * w := by
  induction bonds with
  | nil => simp
  | cons b bonds ih =>
    simp only [List.map_cons, List.sum_cons]
    have hm : Measurable fun ω : Config => (detourCost ω b.1 b.2 : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (measurable_detourCost b.1 b.2)
    rw [lintegral_add_left hm,
      hb b (by simp), ih fun b' hb' => hb b' (by simp [hb']), List.length_cons, Nat.cast_succ,
      add_mul,
      one_mul, add_comm]

end AhlbergHoffman.Strict.Improvement
