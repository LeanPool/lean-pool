/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.VdBK.Gap
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Bounded
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Unbounded
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Union
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModB.Modification
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.ModU.Modification
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Renorm.GoodVisited
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
This module supplies the Lean replacement for the heavy-edge argument at line 286 of
`planar.tex`. The draft invokes a lower count bound for every geodesic outside an event of
exponentially small probability. The formalized strict comparison uses a lower bound on the
expected heavy traversals of a measurably selected geodesic. The proof follows the fixed-box
resampling plan of van den Berg–Kesten described in Jacquet (arXiv:2204.02021v3, §1.5). Its
bounded-support branch adapts §3 of that paper. See PF-4 in the pinned upstream
`lean/ledger/PLANAR-FINDINGS.md` and PD-4 in `lean/ledger/PLANAR-DEVIATIONS.md`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem count_l1Dist_nsmul (N : ℕ) (s t : Vertex 1) :
    l1Dist (N • s) (N • t) = N * l1Dist s t := by
  simp only [l1Dist, Fin.sum_univ_one]
  change (N • s.1 - N • t.1).natAbs + (N • s.2 0 - N • t.2 0).natAbs = _
  simp only [nsmul_eq_mul, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast, mul_add]

private def countResidue (w : ℕ) (hw : 0 < w) (a : ℤ) : Fin w :=
  ⟨(a % (w : ℤ)).toNat, by
    have := Int.emod_lt_of_pos a (show (0 : ℤ) < w by omega)
    omega⟩

private theorem count_coord_eq_of_residue_eq {w : ℕ} {hw : 0 < w} {a b : ℤ}
    (h : countResidue w hw a = countResidue w hw b) (hd : (a - b).natAbs < w) : a = b := by
  have ha := Int.emod_nonneg a (show (w : ℤ) ≠ 0 by omega)
  have hb := Int.emod_nonneg b (show (w : ℤ) ≠ 0 by omega)
  have he := congrArg Fin.val h
  change (a % (w : ℤ)).toNat = (b % (w : ℤ)).toNat at he
  have he' : a % (w : ℤ) = b % (w : ℤ) := by omega
  apply sub_eq_zero.mp
  have hdiv : (w : ℤ) ∣ a - b :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he')
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa only [Int.natAbs_natCast] using hd)

/-- The centres of boxes containing a given vertex have distinct pairs of coordinate residues. -/
private theorem count_centres_finite_ncard {N : ℕ} (hN : 0 < N) (r : ℕ) (x : Vertex 1) :
    {s | x ∈ patBox N r s}.Finite ∧ {s | x ∈ patBox N r s}.ncard ≤ (2 * r + 1)^2 := by
  let w := 2 * r + 1
  let f (s : Vertex 1) : Fin w × Fin w :=
    (countResidue w (by dsimp [w]; omega) s.1, countResidue w (by dsimp [w]; omega) (s.2 0))
  have hinj : InjOn f {s | x ∈ patBox N r s} := by
    intro s hs t ht he
    have hs' : l1Dist x (N • s) ≤ r * N := hs
    have ht' : l1Dist x (N • t) ≤ r * N := ht
    have hd := l1Dist_triangle (N • s) x (N • t)
    rw [count_l1Dist_nsmul, l1Dist_comm (N • s) x] at hd
    have hbound : l1Dist s t ≤ 2 * r := by
      apply Nat.le_of_mul_le_mul_left _ hN
      rw [Nat.mul_comm N (2 * r), two_mul, Nat.add_mul]
      omega
    simp only [l1Dist, Fin.sum_univ_one] at hbound
    have hfst : s.1 = t.1 :=
      count_coord_eq_of_residue_eq (hw := by dsimp [w]; omega)
        (congrArg Prod.fst he) (by dsimp [w]; omega)
    have hsnd : s.2 0 = t.2 0 :=
      count_coord_eq_of_residue_eq (hw := by dsimp [w]; omega)
        (congrArg Prod.snd he) (by dsimp [w]; omega)
    exact Prod.ext hfst (funext fun j => by simpa only [Subsingleton.elim j 0] using hsnd)
  refine ⟨(Set.toFinite _).of_finite_image hinj, ?_⟩
  have hc := ncard_le_ncard_of_injOn (t := (univ : Set (Fin w × Fin w))) f
    (fun _ _ => mem_univ _) hinj
  simpa only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    pow_two, w] using hc

private theorem count_tsum_indicator {A : Set (Vertex 1)} (hA : A.Finite) :
    (∑' s : Vertex 1, A.indicator (fun _ => (1 : ℝ≥0∞)) s) = (A.ncard : ℝ≥0∞) := by
  rw [← tsum_subtype, ENNReal.tsum_one]
  change (A.encard : ℝ≥0∞) = _
  rw [← hA.cast_ncard_eq]
  norm_cast

private theorem count_tsum_visit {N r : ℕ} (hN : 0 < N) {z : Vertex 1}
    (p : (latticeGraph 1).Walk 0 z) (A : Set (Vertex 1))
    (hA : A ⊆ {s | ∃ x ∈ p.support, x ∈ patBox N r s}) :
    (∑' s : Vertex 1, A.indicator (fun _ => (1 : ℝ≥0∞)) s) = (A.ncard : ℝ≥0∞) := by
  classical
  have hfin : (⋃ x ∈ p.support.toFinset, {s | x ∈ patBox N r s}).Finite :=
    Finset.finite_toSet _ |>.biUnion fun x _ => (count_centres_finite_ncard hN r x).1
  apply count_tsum_indicator (hfin.subset ?_)
  intro s hs
  obtain ⟨x, hx, hxs⟩ := hA hs
  exact mem_iUnion₂.mpr ⟨x, List.mem_toFinset.mpr hx, hxs⟩

private theorem count_tsum_success {N r : ℕ} (hN : 0 < N) (M : ℝ≥0) {z : Vertex 1}
    {ω : Config 1} (p : (latticeGraph 1).Walk 0 z) (hp : walkCost ω p = passageTime ω 0 z) :
    (∑' s : Vertex 1,
      {s | AllGeodesicsHeavyIn M (patBox N r s) z ω}.indicator (fun _ => (1 : ℝ≥0∞)) s) ≤
      ((2 * r + 1)^2 : ℕ) * (heavyCount M ω p : ℝ≥0∞) := by
  classical
  let D := (p.darts.filter fun d => decide (M ≤ ω ⟨d.edge, d.edge_mem⟩)).toFinset
  let B (d : (latticeGraph 1).Dart) := {s | d.fst ∈ patBox N r s}
  have hsub : {s | AllGeodesicsHeavyIn M (patBox N r s) z ω} ⊆ ⋃ d ∈ D, B d := by
    intro s hs
    obtain ⟨d, hd, he, hM⟩ := hs p hp
    have hdD : d ∈ D := by
      simp only [D, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hd, hM⟩
    exact mem_iUnion₂.mpr ⟨d, hdD, he _ (Sym2.mem_mk_left _ _)⟩
  have hfin : (⋃ d ∈ D, B d).Finite :=
    (Finset.finite_toSet _).biUnion fun d _ => (count_centres_finite_ncard hN r d.fst).1
  rw [count_tsum_indicator (hfin.subset hsub)]
  have hcard : D.card ≤ heavyCount M ω p := List.toFinset_card_le _
  have hle : {s | AllGeodesicsHeavyIn M (patBox N r s) z ω}.ncard ≤
      (2 * r + 1)^2 * heavyCount M ω p := calc
    _ ≤ (⋃ d ∈ D, B d).ncard := ncard_le_ncard hsub hfin
    _ ≤ ∑ d ∈ D, (B d).ncard := D.set_ncard_biUnion_le B
    _ ≤ ∑ _d ∈ D, (2 * r + 1)^2 :=
      Finset.sum_le_sum fun d _ => (count_centres_finite_ncard hN r d.fst).2
    _ = D.card * (2 * r + 1)^2 := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ (2 * r + 1)^2 * heavyCount M ω p := by
      rw [Nat.mul_comm D.card]
      exact Nat.mul_le_mul_left _ hcard
  exact_mod_cast hle

private theorem count_tsum_measure (P : Measure (Config 1)) (A : Vertex 1 → Set (Config 1))
    (hA : ∀ s, MeasurableSet (A s)) :
    (∑' s, P (A s)) =
      ∫⁻ ω, ∑' s : Vertex 1, {s | ω ∈ A s}.indicator (fun _ => (1 : ℝ≥0∞)) s ∂P := by
  have he (ω : Config 1) (s : Vertex 1) : {s | ω ∈ A s}.indicator (fun _ => (1 : ℝ≥0∞)) s =
      (A s).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : ω ∈ A s <;> simp [h]
  simp_rw [he]
  rw [lintegral_tsum (fun s => (measurable_const.indicator (hA s)).aemeasurable)]
  simp only [lintegral_indicator_const (hA _), one_mul]

private theorem count_measurableSet_visit {z : Vertex 1} (γ : Config 1 → (latticeGraph 1).Walk 0 z)
    (hγ : ∀ p, MeasurableSet {ω | γ ω = p}) (B : Set (Vertex 1)) :
    MeasurableSet {ω | ∃ x ∈ (γ ω).support, x ∈ B} := by
  rw [show {ω | ∃ x ∈ (γ ω).support, x ∈ B} =
    ⋃ p : (latticeGraph 1).Walk 0 z, {ω | γ ω = p} ∩ {_ω : Config 1 | ∃ x ∈ p.support, x ∈ B} by
    ext ω
    constructor
    · exact fun h => mem_iUnion.mpr ⟨γ ω, rfl, h⟩
    · intro h
      obtain ⟨p, hp, hx⟩ := mem_iUnion.mp h
      change γ ω = p at hp
      change ∃ x ∈ (γ ω).support, x ∈ B
      simpa only [hp, mem_ofPred_eq] using hx]
  exact MeasurableSet.iUnion fun p => (hγ p).inter (measurable_const.setOf)

private theorem count_measurableSet_geodesic {z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk 0 z)
    (hγ : ∀ p, MeasurableSet {ω | γ ω = p}) :
    MeasurableSet {ω | walkCost ω (γ ω) = passageTime ω 0 z} := by
  rw [show {ω | walkCost ω (γ ω) = passageTime ω 0 z} =
    ⋃ p : (latticeGraph 1).Walk 0 z, {ω | γ ω = p} ∩
      {ω | walkCost ω p = passageTime ω 0 z} by
    ext ω
    constructor
    · exact fun h => mem_iUnion.mpr ⟨γ ω, rfl, h⟩
    · intro h
      obtain ⟨p, hp, hx⟩ := mem_iUnion.mp h
      change γ ω = p at hp
      change walkCost ω (γ ω) = passageTime ω 0 z
      simpa only [hp, mem_ofPred_eq] using hx]
  exact MeasurableSet.iUnion fun p =>
    (hγ p).inter (measurableSet_eq_fun (measurable_walkCost p) (measurable_passageTime 0 z))

private theorem count_measure_success_of_modification
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P G) (δ' M H : ℝ≥0) (N r : ℕ) (s z : Vertex 1)
    (V : Set (Config 1)) (hV : MeasurableSet V)
    (hmod : ∀ ω ∈ V, (∀ e, minWeight G ≤ ω e) →
      ∃ low heavy : Finset (Edge 1), Disjoint low heavy ∧
        (↑(low ∪ heavy) : Set (Edge 1)) ⊆ edgesIn (patBox N r s) ∧
        ∀ ξ : Config 1, (∀ e, minWeight G ≤ ξ e) →
          (∀ e ∈ low, ξ e ≤ minWeight G + δ') → (∀ e ∈ heavy, ξ e ∈ Icc M H) →
          AllGeodesicsHeavyIn M (patBox N r s) z (replaceOn (low ∪ heavy) ξ ω)) :
    let θ := min (G (Icc (minWeight G) (minWeight G + δ'))) (G (Icc M H))
    let k := (2 * (r * N) + 1)^4
    (θ ^ k / (2 : ℝ≥0∞) ^ k) * P V ≤ P {ω | AllGeodesicsHeavyIn M (patBox N r s) z ω} := by
  classical
  intro θ k
  let K := (finite_edgesIn_patBox N r s).toFinset
  let A := {ω | AllGeodesicsHeavyIn M (patBox N r s) z ω}
  let E := {ω : Config 1 | ∀ e, minWeight G ≤ ω e}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ e : Edge 1, (fun ω : Config 1 => ω e) ⁻¹' Ici (minWeight G) by
      ext ω
      simp only [E, mem_iInter, mem_preimage, mem_Ici, mem_ofPred_eq]]
    exact MeasurableSet.iInter fun e => measurable_pi_apply e measurableSet_Ici
  have hae : ∀ᵐ ω ∂P, ω ∈ E := ae_minWeight_le_config hP
  have hk : K.card ≤ k := pattern_edgesIn_patBox_card_le N r s
  have hθ : θ ≤ 1 := (min_le_left _ _).trans prob_le_one
  have hbound := measure_mul_le_two_pow_card_mul_of_exists_replaceOn G P hP K A (E ∩ V)
    (measurableSet_allGeodesicsHeavyIn M _ z) (hE.inter hV) (θ ^ k) (by
      intro ω hω
      obtain ⟨low, heavy, hd, hsub, hreplace⟩ := hmod ω hω.2 hω.1
      refine ⟨low ∪ heavy, fun e he => (Set.Finite.mem_toFinset _).mpr (hsub he), ?_⟩
      let a (e : Edge 1) := if e ∈ low then minWeight G else M
      let b (e : Edge 1) := if e ∈ low then minWeight G + δ' else H
      let W := {ξ : Config 1 | ∀ e ∈ low ∪ heavy, ξ e ∈ Icc (a e) (b e)}
      have hW : E ∩ W ⊆ {ξ | replaceOn (low ∪ heavy) ξ ω ∈ A} := by
        intro ξ hξ
        refine hreplace ξ hξ.1 (fun e he => ?_) (fun e he => ?_)
        · have hb := hξ.2 e (Finset.mem_union_left _ he)
          simpa only [a, b, ite_eq_left he] using hb.2
        · have hnot := fun hl => Finset.disjoint_left.mp hd hl he
          simpa only [a, b, ite_eq_right hnot] using hξ.2 e (Finset.mem_union_right _ he)
      have hcard : (low ∪ heavy).card ≤ k :=
        (Finset.card_le_card fun e he => (Set.Finite.mem_toFinset _).mpr (hsub he)).trans hk
      calc
        θ ^ k ≤ θ ^ (low ∪ heavy).card := pow_le_pow_right_of_le_one' hθ hcard
        _ = ∏ _e ∈ low ∪ heavy, θ := (Finset.prod_const _).symm
        _ ≤ ∏ e ∈ low ∪ heavy, G (Icc (a e) (b e)) := by
          apply Finset.prod_le_prod
          intro e _
          by_cases he : e ∈ low
          · simpa only [a, b, ite_eq_left he] using (min_le_left (G (Icc (minWeight G)
              (minWeight G + δ'))) (G (Icc M H)))
          · simpa only [a, b, ite_eq_right he] using (min_le_right (G (Icc (minWeight G)
              (minWeight G + δ'))) (G (Icc M H)))
        _ = P W := (measure_forall_mem_Icc_eq_prod G P hP (low ∪ heavy) a b).symm
        _ = P (E ∩ W) := (P.measure_inter_eq_of_ae hae).symm
        _ ≤ _ := measure_mono hW)
  rw [P.measure_inter_eq_of_ae hae] at hbound
  have htwo : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have htop : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.div_le_iff' htwo htop).mpr
  exact hbound.trans (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hk) _)

/-- Sum success probabilities using the uniform multiplicity bound per heavy dart and
at most two endpoint exclusions per residue class. -/
private theorem count_mul_lintegral_visited_le {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {N r₁ r₂ : ℕ} (hN : 0 < N) (M : ℝ≥0) (z : Vertex 1)
    (γ : Config 1 → (latticeGraph 1).Walk 0 z)
    (hgeo : ∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z)
    (typ : Vertex 1 → Set (Config 1)) (q : ℝ≥0∞) (hq : q ≤ 1)
    (hV : ∀ s, MeasurableSet (typ s ∩ {ω | ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}))
    (hprob : ∀ s, 0 ∉ patBox N r₂ s → z ∉ patBox N r₂ s →
      q * P (typ s ∩ {ω | ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}) ≤
        P {ω | AllGeodesicsHeavyIn M (patBox N r₂ s) z ω}) :
    let L : ℕ := (2 * r₂ + 1)^2
    q * (∫⁻ ω, ({s | ω ∈ typ s ∧ ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}.ncard : ℝ≥0∞) ∂P) ≤
      (L : ℝ≥0∞) * (∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P) + (2 * (L : ℝ≥0∞)) := by
  classical
  intro L
  let V (s : Vertex 1) := typ s ∩ {ω | ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}
  let A (s : Vertex 1) := {ω | AllGeodesicsHeavyIn M (patBox N r₂ s) z ω}
  let U := {s | (0 : Vertex 1) ∈ patBox N r₂ s} ∪ {s | z ∈ patBox N r₂ s}
  have hU₀ := count_centres_finite_ncard hN r₂ 0
  have hUz := count_centres_finite_ncard hN r₂ z
  have hU : U.Finite := hU₀.1.union hUz.1
  have hUcard : U.ncard ≤ 2 * L :=
    (ncard_union_le {s | (0 : Vertex 1) ∈ patBox N r₂ s} {s | z ∈ patBox N r₂ s}).trans
      (by rw [two_mul]; exact Nat.add_le_add hU₀.2 hUz.2)
  have hsumV : (∑' s, P (V s)) =
      ∫⁻ ω, ({s | ω ∈ V s}.ncard : ℝ≥0∞) ∂P := by
    rw [count_tsum_measure P V hV]
    exact lintegral_congr fun ω =>
      count_tsum_visit hN (γ ω) _ (fun _ hs => hs.2)
  have hsumA : (∑' s, P (A s)) ≤
      (L : ℝ≥0∞) * (∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P) := by
    rw [count_tsum_measure P A (fun s => measurableSet_allGeodesicsHeavyIn M _ z),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    apply lintegral_mono_ae
    filter_upwards [hgeo] with ω hω
    exact count_tsum_success hN M (γ ω) hω
  change q * (∫⁻ ω, ({s | ω ∈ V s}.ncard : ℝ≥0∞) ∂P) ≤ _
  rw [← hsumV, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' s : Vertex 1, (P (A s) + U.indicator (fun _ => (1 : ℝ≥0∞)) s) := by
      apply tsum_le_tsum
      intro s
      dsimp only
      by_cases hs : s ∈ U
      · rw [indicator_of_mem hs]
        exact ((mul_le_mul' hq prob_le_one).trans_eq (one_mul _)).trans le_add_self
      · rw [indicator_of_notMem hs, add_zero]
        exact hprob s (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))
    _ = (∑' s, P (A s)) + (U.ncard : ℝ≥0∞) := by
      rw [tsum_add, count_tsum_indicator hU]
    _ ≤ _ := add_le_add hsumA (by exact_mod_cast hUcard)

private theorem count_of_mean_bound {q : ℝ≥0∞} (hq : 0 < q) (hq' : q ≠ ⊤)
    {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (c₀ C₀ : ℝ) (d : ℕ)
    {R : ℝ≥0∞} (hR :
      q * ENNReal.ofReal (c₀ * (d : ℝ) / N - C₀) ≤ (L : ℝ≥0∞) * R + 2 * (L : ℝ≥0∞)) :
    ENNReal.ofReal ((q.toReal * c₀ / ((N : ℝ) * L)) * (d : ℝ) -
      (q.toReal * C₀ / (L : ℝ) + 2)) ≤ R := by
  have hqreal : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hq'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  let c := q.toReal * c₀ / ((N : ℝ) * L)
  let C := q.toReal * C₀ / (L : ℝ) + 2
  let x := c * (d : ℝ) - C
  change ENNReal.ofReal x ≤ R
  by_cases hx : x ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hx]
    exact zero_le
  have hx' : 0 ≤ x := (lt_of_not_ge hx).le
  have heq : (L : ℝ) * x + 2 * (L : ℝ) = q.toReal * (c₀ * (d : ℝ) / N - C₀) := by
    dsimp [x, c, C]
    field_simp; ring
  have hcast : ENNReal.ofReal (L : ℝ) = (L : ℝ≥0∞) := ENNReal.ofReal_natCast L
  have hadd : (L : ℝ≥0∞) * ENNReal.ofReal x + 2 * (L : ℝ≥0∞) ≤
      (L : ℝ≥0∞) * R + 2 * (L : ℝ≥0∞) := by
    convert hR using 1
    rw [← hcast, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul hLr.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (mul_nonneg hLr.le hx') (by positivity), heq,
      ENNReal.ofReal_mul hqreal.le, ENNReal.ofReal_toReal hq']
  have hm := ENNReal.le_of_add_le_add_right (by finiteness) hadd
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hL.ne') (ENNReal.natCast_ne_top _)).mp hm

private theorem count_exists_mean_of_typical
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (hW : AssumptionW 1 G)
    (δ' M H : ℝ≥0) (hlo : 0 < G (Icc (minWeight G) (minWeight G + δ')))
    (hhi : 0 < G (Icc M H)) (r₁ r₂ ρ : ℕ) (hr₁ : 1 ≤ r₁)
    (htyp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
        ∃ typ : Vertex 1 → Set (Config 1),
          (∀ s, MeasurableSet (typ s)) ∧
          (∀ s ω ω', (∀ e ∈ edgesIn (patBox N ρ s), ω e = ω' e) → (ω ∈ typ s ↔ ω' ∈ typ s)) ∧
          (∀ s, P (typ s)ᶜ ≤ ENNReal.ofReal ε) ∧
          ∀ (s z : Vertex 1) (ω : Config 1), 0 ∉ patBox N r₂ s → z ∉ patBox N r₂ s →
            (∀ e, minWeight G ≤ ω e) → ω ∈ typ s →
            ∀ p : (latticeGraph 1).Walk 0 z, walkCost ω p = passageTime ω 0 z →
              (∃ x ∈ p.support, x ∈ patBox N r₁ s) →
              ∃ low heavy : Finset (Edge 1), Disjoint low heavy ∧
                (↑(low ∪ heavy) : Set (Edge 1)) ⊆ edgesIn (patBox N r₂ s) ∧
                ∀ ξ : Config 1, (∀ e, minWeight G ≤ ξ e) →
                  (∀ e ∈ low, ξ e ≤ minWeight G + δ') → (∀ e ∈ heavy, ξ e ∈ Icc M H) →
                  AllGeodesicsHeavyIn M (patBox N r₂ s) z (replaceOn (low ∪ heavy) ξ ω)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P G → ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
        (∀ p, MeasurableSet {ω | γ ω = p}) →
        (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
        ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤
          ∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P := by
  obtain ⟨ε, c₀, C₀, hε, hc₀, hC₀, hrenorm⟩ := exists_lintegral_ncard_good_visited_ge G hW r₁ ρ hr₁
  obtain ⟨N, hN, htypN⟩ := htyp ε hε
  let k := (2 * (r₂ * N) + 1)^4
  let θ := min (G (Icc (minWeight G) (minWeight G + δ'))) (G (Icc M H))
  let q := θ ^ k / (2 : ℝ≥0∞) ^ k
  let L : ℕ := (2 * r₂ + 1)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hθ : 0 < θ := lt_min hlo hhi
  have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans prob_le_one
  have htwo : (2 : ℝ≥0∞)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have htwo' : (2 : ℝ≥0∞)^k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hq : 0 < q := ENNReal.div_pos (pow_ne_zero _ hθ.ne') htwo'
  have hq₁ : q ≤ 1 := (ENNReal.div_le_iff htwo htwo').mpr (by
    rw [one_mul]
    exact pow_le_pow_left' (hθ₁.trans (by norm_num)) _)
  have hq' := ne_top_of_le_ne_top ENNReal.one_ne_top hq₁
  have hqreal := ENNReal.toReal_pos hq.ne' hq'
  refine ⟨q.toReal * c₀ / ((N : ℝ) * L), q.toReal * C₀ / (L : ℝ) + 2,
    by positivity, by positivity, fun P _ hP z γ hγ hgeo => ?_⟩
  obtain ⟨typ, hm, hloc, hbad, hmod⟩ := htypN P hP
  let E := {ω | walkCost ω (γ ω) = passageTime ω 0 z}
  let V (s : Vertex 1) := typ s ∩ {ω | ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}
  have hV (s : Vertex 1) : MeasurableSet (V s) :=
    (hm s).inter (count_measurableSet_visit γ hγ _)
  have hprob (s : Vertex 1) (hs₀ : 0 ∉ patBox N r₂ s) (hsz : z ∉ patBox N r₂ s) :
      q * P (V s) ≤ P {ω | AllGeodesicsHeavyIn M (patBox N r₂ s) z ω} := by
    rw [← P.measure_inter_eq_of_ae (t := E) hgeo]
    exact count_measure_success_of_modification hP δ' M H N r₂ s z (E ∩ V s)
      ((count_measurableSet_geodesic γ hγ).inter (hV s))
      (fun ω hω hmin => hmod s z ω hs₀ hsz hmin hω.2.1 (γ ω) hω.1 hω.2.2)
  apply count_of_mean_bound hq hq' hN hL
  exact (mul_le_mul_right (hrenorm N hN P hP typ hm hloc hbad z γ hγ hgeo) q).trans
    (count_mul_lintegral_visited_le hN M z γ hgeo typ q hq₁ hV hprob)

/-- The mean heavy-traversal bound for a measurably selected geodesic that supplies the Lean
replacement for the proof at line 286 of `planar.tex` (upstream PF-4 and PD-4). -/
theorem exists_lintegral_heavyCount_geodesic_ge (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) G)
    (hpos : 0 < minWeight G) (huse : G {minWeight G} < ENNReal.ofReal orientedCriticalProb)
    (M : ℝ≥0) (hM : 0 < G (Ici M)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P G → ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
        (∀ p, MeasurableSet {ω | γ ω = p}) →
        (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
        ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤ ∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P := by
  have hU : UsefulLaw G := ⟨hexp, fun h => (hpos.ne' h).elim, fun _ => huse⟩
  have hW := hU.assumptionW
  obtain ⟨δ, D, hδ, hD, h121⟩ := exists_measure_walkCost_le_minWeight_add_le G hpos huse
  by_cases hb : ∃ S : ℝ≥0, G (Ioi S) = 0
  · obtain ⟨S, hS⟩ := hb
    obtain ⟨δ', r₁, r₂, _, hlo, hhi, hr₁, _, hmod⟩ :=
      exists_heavyModification_bounded G S hS δ hδ M hM hpos
    obtain ⟨K, _, hK⟩ := tendsto_measure_not_isTypicalBox G hW δ D hδ hD h121 1 zero_lt_one
    let r₄ := K + 2 * r₂
    have hr₄ : 2 * r₂ ≤ r₄ := Nat.le_add_left _ _
    have hKr₄ : K * 1 ≤ r₄ := by rw [Nat.mul_one]; exact Nat.le_add_right _ _
    apply count_exists_mean_of_typical G hW δ' M S hlo hhi r₁ r₂ r₄ hr₁
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hK 1 r₄ le_rfl hKr₄ ε hε
    let N := max 1 N₀
    have hN : 1 ≤ N := le_max_left _ _
    refine ⟨N, hN, fun P _ hP => ?_⟩
    obtain ⟨μ, hμ⟩ := CurvatureVariance.Infra.FPP.exists_isTimeConstant le_rfl G hW P hP
    refine ⟨fun s => {ω | IsTypicalBox μ (minWeight G) δ 1 N 1 r₄ s ω},
      measurableSet_isTypicalBox μ _ δ 1 N 1 r₄, fun s _ _ h => isTypicalBox_congr μ _ δ 1 N 1 r₄ s
      h,
      hN₀ N (le_max_right _ _) P hP μ hμ, hmod μ 1 1 r₄ N hr₄ hN⟩
  · obtain ⟨δ', H, r₁, r₂, _, hlo, hhi, hr₁, h12, hmod⟩ :=
      exists_heavyModification_unbounded G δ hδ M hM hpos
    obtain ⟨a, r₃, ha, h23, htyp⟩ :=
      tendsto_measure_not_isTypicalBoxU G hW δ D hδ hD h121 r₁ r₂ h12
    apply count_exists_mean_of_typical G hW δ' M H hlo hhi r₁ r₂ r₃ hr₁
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := htyp ε hε
    let N := max 1 N₀
    have hN : 1 ≤ N := le_max_left _ _
    obtain ⟨Θ, hΘ⟩ := hN₀ N (le_max_right _ _)
    refine ⟨N, hN, fun P _ hP => ?_⟩
    refine ⟨fun s => {ω | IsTypicalBoxU (minWeight G) δ a Θ N r₁ r₂ r₃ s ω},
      measurableSet_isTypicalBoxU _ δ a Θ N r₁ r₂ r₃,
      fun s _ _ h => isTypicalBoxU_congr _ δ a Θ N r₁ r₂ r₃ s h,
      hΘ Θ le_rfl P hP, hmod a Θ r₃ N ha h23 hN⟩

end FPPCurvature
