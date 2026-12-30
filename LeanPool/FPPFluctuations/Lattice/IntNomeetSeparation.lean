/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntNomeetSeparation.Prefixes
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.Contact.Prefixes
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The intrinsic no-meeting switch witness

An exact optimizer has minimizing prefixes. The second optimizer has an initial
segment of strict second type, followed by strict first type after its switch.
The exceptional fields are charged only on the unit lag witness.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

open SimpleGraph

private theorem int_nomeet_switch_walk_bound {N : ℤ} {ω : Config 1} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsStripWalk 0 N p) :
    (stripTime 0 N ω x y : EReal) ≤ ((walkCost ω p : ℝ) : EReal) := by
  rw [← EReal.coe_nnreal_eq_coe_real]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost _ _ _ _ hp)

private theorem int_nomeet_switch_min_suffix {N : ℤ} (ω : Config 1) (I : Finset ℤ)
    (G F : ℤ → ℝ) {v : Vertex 1} {y : ℤ}
    (p : (latticeGraph 1).Walk v (vtx N y)) (hp : IsStripWalk 0 N p)
    (hv : famArrival N ω I G v < ⊤) :
    famMin N ω I G F ≤ famArrival N ω I G v + ((walkCost ω p : ℝ) + F y : ℝ) := by
  refine (famMin_le_famArrival_add_termCost _ _ _ _ _ _ hv).trans (add_le_add_right ?_ _)
  rw [EReal.coe_add]
  exact (iInf_le _ y).trans (add_le_add_left (int_nomeet_switch_walk_bound p hp) _)

/-- The prefix and strip costs of a split at any vertex of a family optimizer agree. -/
private theorem int_nomeet_switch_optimal_split {N : ℤ} (ω : Config 1)
    {I : Finset ℤ} (G F : ℤ → ℝ) {i y : ℤ} (hi : i ∈ I) {v : Vertex 1}
    (pre : (latticeGraph 1).Walk (vtx 0 i) v) (post : (latticeGraph 1).Walk v (vtx N y))
    (hpre : IsStripWalk 0 N pre) (hpost : IsStripWalk 0 N post)
    (hmin : ((G i + (walkCost ω pre : ℝ) + (walkCost ω post : ℝ) + F y : ℝ) : EReal) =
      famMin N ω I G F) :
    famArrival N ω I G v = ((G i + (walkCost ω pre : ℝ) : ℝ) : EReal) ∧
      (walkCost ω pre : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) v := by
  have hoff := famArrival_le_offer N ω G hi v
  have hpre' := int_nomeet_switch_walk_bound (ω := ω) pre hpre
  have ha : famArrival N ω I G v ≤ ((G i + (walkCost ω pre : ℝ) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact hoff.trans (add_le_add_right hpre' _)
  have hlo := int_nomeet_switch_min_suffix ω I G F post hpost
    (ha.trans_lt (EReal.coe_lt_top _))
  rw [← hmin] at hlo
  have hcost : ((G i + (walkCost ω pre : ℝ) : ℝ) : EReal) ≤ famArrival N ω I G v := by
    apply (EReal.addLECancellable_coe ((walkCost ω post : ℝ) + F y)).add_le_add_iff_right.mp
    rw [← EReal.coe_add, ← add_assoc]
    exact hlo
  refine ⟨le_antisymm ha hcost, le_antisymm ?_ (stripTime_le_walkCost _ _ ω pre hpre)⟩
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  rw [EReal.coe_nnreal_eq_coe_real]
  apply (EReal.addLECancellable_coe (G i)).add_le_add_iff_right.mp
  rw [add_comm _ (G i : EReal), add_comm _ (G i : EReal), ← EReal.coe_add]
  exact hcost.trans hoff

private theorem int_nomeet_switch_optimal_take {N : ℤ} (ω : Config 1)
    {I : Finset ℤ} (G F : ℤ → ℝ) {i y : ℤ} (hi : i ∈ I)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)) (hp : IsStripWalk 0 N p)
    (hmin : ((G i + (walkCost ω p : ℝ) + F y : ℝ) : EReal) = famMin N ω I G F)
    (l : ℕ) :
    IsStripWalk 0 N (p.take l) ∧
      famArrival N ω I G (p.getVert l) = ((G i + (walkCost ω (p.take l) : ℝ) : ℝ) : EReal) ∧
      (walkCost ω (p.take l) : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (p.getVert l) := by
  have links := p.append_take_drop_eq l
  have ht : IsStripWalk 0 N (p.take l) := by
    intro e he
    apply hp e
    rw [← links, Walk.darts_append]
    exact List.mem_append_left _ he
  have hd : IsStripWalk 0 N (p.drop l) := by
    intro e he
    apply hp e
    rw [← links, Walk.darts_append]
    exact List.mem_append_right _ he
  have hc := congrArg (walkCost ω) links
  rw [walkCost_append] at hc
  refine ⟨ht, int_nomeet_switch_optimal_split ω G F hi _ _ ht hd ?_⟩
  rw [add_assoc (G i), ← NNReal.coe_add, hc, hmin]

private theorem int_nomeet_switch_optimal_at {N : ℤ} (ω : Config 1)
    {I : Finset ℤ} (G F : ℤ → ℝ) {i y : ℤ} (hi : i ∈ I)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)) (hp : IsStripWalk 0 N p)
    (hmin : ((G i + (walkCost ω p : ℝ) + F y : ℝ) : EReal) = famMin N ω I G F)
    {v : Vertex 1} (hv : v ∈ p.support) :
    famArrival N ω I G v = (stripTime 0 N ω (vtx 0 i) v : EReal) + ↑(G i) := by
  obtain ⟨l, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨_, ha, hc⟩ := int_nomeet_switch_optimal_take ω G F hi p hp hmin l
  rw [ha, ← hc, EReal.coe_nnreal_eq_coe_real, EReal.coe_add, add_comm]

/-- At the end of the winning path, the other population has strictly later arrival. -/
private theorem int_nomeet_switch_winner_terminal {N : ℤ} (ω : Config 1)
    {I J : Finset ℤ} (G H F : ℤ → ℝ) {i y : ℤ} (hi : i ∈ I)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)) (hp : IsStripWalk 0 N p)
    (hmin : ((G i + (walkCost ω p : ℝ) + F y : ℝ) : EReal) = famMin N ω I G F)
    (hwin : famMin N ω I G F < famMin N ω J H F) :
    famArrival N ω I G (vtx N y) < famArrival N ω J H (vtx N y) := by
  by_contra! h
  have hoff := famArrival_le_offer N ω G hi (vtx N y)
  have hb := hoff.trans (add_le_add_right (int_nomeet_switch_walk_bound (ω := ω) p hp) _)
  have hfinite := (h.trans hb).trans_lt (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _))
  have hs := int_nomeet_switch_min_suffix ω J H F
    (Walk.nil : (latticeGraph 1).Walk (vtx N y) (vtx N y)) (by simp [IsStripWalk]) hfinite
  change _ ≤ _ + (((walkCost ω (Walk.nil : (latticeGraph 1).Walk (vtx N y) (vtx N y)) : ℝ) +
    F y : ℝ) : EReal) at hs
  simp only [walkCost, Walk.darts_nil, List.map_nil, List.sum_nil, NNReal.coe_zero, zero_add] at hs
  apply hwin.not_ge
  refine hs.trans ((add_le_add_left (h.trans hb) _).trans_eq ?_)
  rw [← EReal.coe_add, ← EReal.coe_add, hmin]

private theorem int_nomeet_switch_measurable_arrival (N : ℤ) (I : Finset ℤ) (G : ℤ → ℝ)
    (v : Vertex 1) : Measurable fun ω => famArrival N ω I G v := by
  unfold famArrival
  exact Measurable.iInf fun i => Measurable.iInf fun _ =>
    (measurable_stripTime _ _ _ _).coe_ereal_ennreal.const_add _

/-- All ties with finite arrivals lie on a countable union of measurable graphs. -/
private theorem int_nomeet_switch_tie_null (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℤ) (I J : Finset ℤ) (G H : ℤ → ℝ) :
    ∃ T : Set (ℝ × Config 1), MeasurableSet T ∧ (volume.prod P) T = 0 ∧
      ∀ lag ω v, (lag, ω) ∉ T →
        ((famArrival N ω I G v).toReal : EReal) = famArrival N ω I G v →
        ((famArrival N ω J H v).toReal : EReal) = famArrival N ω J H v →
        famArrival N ω I G v ≠ famArrival N ω J H v + (lag : EReal) := by
  let diff (v : Vertex 1) (ω : Config 1) :=
    (famArrival N ω I G v).toReal - (famArrival N ω J H v).toReal
  let T : Set (ℝ × Config 1) := ⋃ v : Vertex 1, {z | z.1 = diff v z.2}
  have hm : MeasurableSet T := MeasurableSet.iUnion fun v =>
    measurableSet_eq_fun measurable_fst
      (((int_nomeet_switch_measurable_arrival N I G v).ereal_toReal.sub
        (int_nomeet_switch_measurable_arrival N J H v).ereal_toReal).comp measurable_snd)
  refine ⟨T, hm, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hm]
    have hs (ω : Config 1) : (fun c : ℝ => (c, ω)) ⁻¹' T = ⋃ v : Vertex 1, {diff v ω} := by
      ext c
      simp only [T, preimage_iUnion, mem_iUnion, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    have hva (ω : Config 1) : volume ((fun c : ℝ => (c, ω)) ⁻¹' T) = 0 := by
      rw [hs]
      exact measure_iUnion_null fun _ => Real.volume_singleton
    simp only [hva, lintegral_zero]
  · intro lag ω v hT hG hH h
    rw [← hG, ← hH, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact hT (mem_iUnion.mpr ⟨v, by change lag = diff v ω; dsimp only [diff]; linarith only [h]⟩)

private theorem int_nomeet_switch_bad_fields (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (K : StripCompetition) {E H : Set (Config 1)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hf : ∀ ω ∈ E,
      ((famMin K.N ω K.I₁ K.G₁ K.F).toReal : EReal) = famMin K.N ω K.I₁ K.G₁ K.F ∧
      ((famMin K.N ω K.I₂ K.G₂ K.F).toReal : EReal) = famMin K.N ω K.I₂ K.G₂ K.F) :
    MeasurableSet (intNomeetLagWitness K E ∩ Prod.snd ⁻¹' H) ∧
      (volume.prod P) (intNomeetLagWitness K E ∩ Prod.snd ⁻¹' H) ≤ P H := by
  have heq : intNomeetLagWitness K E ∩ Prod.snd ⁻¹' H = intNomeetLagWitness K (E ∩ H) := by
    ext z
    constructor
    · rintro ⟨hz, hH⟩
      exact ⟨⟨hz.1, hH⟩, hz.2⟩
    · intro hz
      exact ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩
  rw [heq]
  obtain ⟨hm, hmass⟩ := int_nomeet_lagWitness_measure P K (E ∩ H) (hE.inter hH)
    (fun ω hω => hf ω hω.1)
  exact ⟨hm, hmass.le.trans (measure_mono inter_subset_right)⟩

private theorem int_nomeet_switch_of_routes (N : ℕ) (hN : 2 ≤ (N : ℤ))
    (ω : Config 1) (I J : Finset ℤ) (G H F : ℤ → ℝ) (lag sep : ℝ)
    {i j y z : ℤ} (hi : i ∈ I) (hj : j ∈ J)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y))
    (q : (latticeGraph 1).Walk (vtx 0 j) (vtx N z))
    (hp : IsStripWalk 0 N p) (hq : IsStripWalk 0 N q) (hqpath : q.IsPath)
    (hpmin : ((G i + (walkCost ω p : ℝ) + F y : ℝ) : EReal) = famMin N ω I G F)
    (hqmin : ((H j + (walkCost ω q : ℝ) + F z : ℝ) : EReal) = famMin N ω J H F)
    (hmeet : ∃ v, v ∈ p.support ∧ v ∈ q.support)
    (hlo : famMin N ω I G F + 1 < famMin N ω J H F + (lag : EReal))
    (hhi : famMin N ω J H F + (lag : EReal) < famMin N ω I G F + 2)
    (hstart : PowStrictSecond N I J G H lag ω (vtx 0 j))
    (htie : ∀ v, InStrip 0 N v →
      famArrival N ω I G v ≠ famArrival N ω J H v + (lag : EReal))
    (hsep : ∀ v k, k ∈ I →
      famArrival N ω I G v = (stripTime 0 N ω (vtx 0 k) v : EReal) + ↑(G k) →
      PowStrictFirst N I J G H lag ω v → sep ≤ (j : ℝ) - k) :
    PowSwitch N sep ω I J G H F lag := by
  classical
  let K := powCompetition N I J G H F
  have ha₂ (v : Vertex 1) : K.A₂ ω lag v = famArrival N ω J H v + (lag : EReal) :=
    powPatch_famArrival_add_lag N ω J H lag v
  have hfirst (v : Vertex 1) :
      PowStrictFirst N I J G H lag ω v ↔ K.A₁ ω v < K.A₂ ω lag v := by
    rw [ha₂]
    rfl
  have hsecond (v : Vertex 1) :
      PowStrictSecond N I J G H lag ω v ↔ K.A₂ ω lag v < K.A₁ ω v := by
    rw [ha₂]
    rfl
  have hwin : famMin N ω I G F < famMin N ω J (fun k => H k + lag) F := by
    rw [famMin_add_lag]
    exact (le_add_of_nonneg_right (by norm_num : (0 : EReal) ≤ 1)).trans_lt hlo
  have hterm := int_nomeet_switch_winner_terminal ω G (fun k => H k + lag) F hi p hp hpmin hwin
  have hpopt := (int_nomeet_switch_optimal_split ω G F hi p Walk.nil hp
    (by simp [IsStripWalk]) (by simpa [walkCost] using hpmin)).1
  have hvfirst (v : Vertex 1) (hv : v ∈ p.support) : PowStrictFirst N I J G H lag ω v := by
    apply (hfirst v).mpr
    apply K.A₁_lt_A₂_of_mem_support ω lag hi p hp _ hterm hv
    change (G i : EReal) + ((walkCost ω p : ℝ≥0∞) : EReal) =
      famArrival N ω I G (vtx N y)
    rw [hpopt, EReal.coe_add, EReal.coe_nnreal_eq_coe_real]
  have hqminLag : (((H j + lag) + (walkCost ω q : ℝ) + F z : ℝ) : EReal) =
      famMin N ω J (fun k => H k + lag) F := by
    rw [famMin_add_lag, ← hqmin, ← EReal.coe_add]
    congr 1
    ring
  have hqprefix (l : ℕ) := int_nomeet_switch_optimal_take ω (fun k => H k + lag) F hj q hq hqminLag
    l
  have hsecond_down {l k : ℕ} (hlk : l ≤ k) (hk : PowStrictSecond N I J G H lag ω (q.getVert k)) :
      PowStrictSecond N I J G H lag ω (q.getVert l) := by
    apply (hsecond _).mpr
    have hl : q.getVert l ∈ (q.take k).support := by
      simpa only [Walk.take_getVert, min_eq_right hlk] using (q.take k).getVert_mem_support l
    apply K.A₂_lt_A₁_of_mem_support ω lag hj (q.take k) (hqprefix k).1 _ ((hsecond _).mp hk) hl
    change ((H j + lag : ℝ) : EReal) + ((walkCost ω (q.take k) : ℝ≥0∞) : EReal) =
      famArrival N ω J (fun j => H j + lag) (q.getVert k)
    simpa only [EReal.coe_add, EReal.coe_nnreal_eq_coe_real] using (hqprefix k).2.1.symm
  have hn : 0 ≤ (N : ℤ) := Int.natCast_nonneg _
  have hjstrip : InStrip 0 N (vtx 0 j) := ⟨le_rfl, hn⟩
  have hqstrip (l : ℕ) : InStrip 0 N (q.getVert l) :=
    contact_support_inStrip q hq hjstrip (q.getVert_mem_support l)
  have he : ∃ l : ℕ, l ≤ q.length ∧ PowStrictFirst N I J G H lag ω (q.getVert l) := by
    obtain ⟨v, hvp, hvq⟩ := hmeet
    obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hvq
    exact ⟨l, hl, hvfirst _ hvp⟩
  let s := Nat.find he
  have hslen : s ≤ q.length := (Nat.find_spec he).1
  have hsfirst : PowStrictFirst N I J G H lag ω (q.getVert s) := (Nat.find_spec he).2
  have hspos : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro hs
    rw [hs, Walk.getVert_zero] at hsfirst
    exact hstart.not_gt hsfirst
  let r := s - 1
  have hrs : r + 1 = s := by dsimp [r]; omega
  have hbefore (l : ℕ) (hl : l ≤ r) : PowStrictSecond N I J G H lag ω (q.getVert l) := by
    have hnot := Nat.find_min he (show l < s by omega)
    have hle : famArrival N ω J H (q.getVert l) + (lag : EReal) ≤
        famArrival N ω I G (q.getVert l) := le_of_not_gt (fun h => hnot ⟨by omega, h⟩)
    exact lt_of_le_of_ne hle (Ne.symm (htie _ (hqstrip l)))
  have hafter (l : ℕ) (hl : r < l) (_ : l ≤ q.length) :
      PowStrictFirst N I J G H lag ω (q.getVert l) := by
    have hle : famArrival N ω I G (q.getVert l) ≤
        famArrival N ω J H (q.getVert l) + (lag : EReal) :=
      le_of_not_gt fun h => hsfirst.not_gt (hsecond_down (show s ≤ l by omega) h)
    exact lt_of_le_of_ne hle (htie _ (hqstrip l))
  have hfini : famArrival N ω I G (q.getVert s) < ⊤ := by
    have his : InStrip 0 N (vtx 0 i) := ⟨le_rfl, hn⟩
    exact (famArrival_le_offer (N : ℤ) ω G hi _).trans_lt
      (EReal.add_lt_top (EReal.coe_ne_top _)
        (EReal.coe_ennreal_eq_top_iff.not.mpr (contact_stripTime_lt_top hN ω his (hqstrip s)).ne))
  obtain ⟨k, hk, _, hopt⟩ := exists_famArrival_eq_offer_of_lt_top (N : ℤ) ω G _ hfini
  rw [add_comm] at hopt
  have hqgeo := (int_nomeet_switch_optimal_split ω H F hj q Walk.nil hq
    (by simp [IsStripWalk]) (by simpa [walkCost] using hqmin)).2
  refine ⟨hlo, hhi, k, j, z, q, r, hk, hj, hsep _ _ hk hopt hsfirst, by omega, hq, hqpath, hqgeo,
    ?_, fun v hv => int_nomeet_switch_optimal_at ω H F hj q hq hqmin hv, hbefore, hafter, ?_⟩
  · rw [hqmin]
    exact le_add_of_nonneg_right (by norm_num)
  · rw [hrs]
    exact hopt

/-- The unit witness selects a separated switch outside a small measurable exception. -/
theorem int_nomeet_switch_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_nomeet_scale_bounds_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
        ∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
          c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ scaleR μ (n : ℕ) t ∧
          scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ))
    (h_int_nomeet_ordered_offers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
        ∀ (h M : ℝ), 0 < h → 10 ≤ M →
        ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
          let N := intNomeetLength n h
          let p := intNomeetTilt μ n t γ
          let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
          2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
          |p - deriv (slopeCost μ) t| ≤ η ∧
          (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
          PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
        let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
        let W := intNomeetLagWitness K E
        W ⊆ intNomeetLagWindow q δ ×ˢ (univ : Set (Config 1)) ∧
        ∃ H : Set (ℝ × Config 1), MeasurableSet H ∧ (volume.prod P) H ≤ ENNReal.ofReal ε ∧
          ∀ z ∈ W \ H, PowSwitch N (4 * m : ℝ) z.2 K.I₁ K.I₂ K.G₁ K.G₂ K.F z.1 := by
  obtain ⟨_, c₂, δ₁, _, hc₂, hδ₁, hδ₁', hprefix⟩ :=
    int_nomeet_ordered_prefixes_of_atom_lt_half_of_inputs (Adm := Adm) h_assumptionW
      h_int_nomeet_scale_bounds_of_atom_lt_half h_int_nomeet_ordered_offers_of_atom_lt_half
      F hexp hatom P hP μ hμ ξ h M a b d e u v hξ hh hM hab hbd hde huv
  obtain ⟨c, _, _, hc, _, _, _, hscale⟩ :=
    h_int_nomeet_scale_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨_, _, hordered⟩ :=
    h_int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ
  refine ⟨δ₁, hδ₁, hδ₁', fun ε hε m δ hδ hδ' => ?_⟩
  let L : ℝ := max (2 / δ) (1 + (4 * m : ℝ) / c₂)
  have hcL : 0 < L := (div_pos (by norm_num) hδ).trans_le (le_max_left _ _)
  have hcast : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hevent : ∀ᶠ n : ℕ+ in atTop, L ≤ c * ((n : ℕ) : ℝ) ^ (1 / 6 : ℝ) :=
    (Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp hcast)).eventually_ge_atTop L
  filter_upwards [hprefix ε hε, hordered 1 zero_lt_one h M hh hM, hevent] with n hnpre hnord hnscale
  intro t γ ht hγ
  let q := scaleR μ (n : ℕ) t
  let w := q ^ 2
  let N := intNomeetLength n h
  let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
  let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
  let W := intNomeetLagWitness K E
  have hLq : L ≤ q := hnscale.trans (hscale n t ht).1
  have hq : 0 < q := hcL.trans_le hLq
  have hq₁ : 1 ≤ q := by
    have hh := (le_max_right (2 / δ) (1 + (4 * m : ℝ) / c₂)).trans hLq
    linarith only [hh, (by positivity : 0 ≤ (4 * m : ℝ) / c₂)]
  have hw : 0 < w := pow_pos hq 2
  have hradius : 2 ≤ δ * q := by
    rw [mul_comm δ q]
    exact (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hLq)
  have hseparation : (4 * m : ℝ) ≤ c₂ * w := by
    have hbase : (4 * m : ℝ) / c₂ ≤ q := by
      have hh := (le_max_right (2 / δ) (1 + (4 * m : ℝ) / c₂)).trans hLq
      linarith only [hh]
    have h := (div_le_iff₀ hc₂).mp (hbase.trans (le_self_pow₀ hq₁ (by decide : 2 ≠ 0)))
    rw [mul_comm c₂ w]
    exact h
  have hN : 2 ≤ K.N := by
    have hh := (hnord t γ ξ ht hγ (Icc u v) a b d e hab hbd hde).1
    change 2 ≤ (N : ℤ)
    exact_mod_cast hh
  have hsub : W ⊆ intNomeetLagWindow q δ ×ˢ (univ : Set (Config 1)) :=
    fun z hz => ⟨int_nomeet_meet_lagWitness_subset μ n t γ h ξ M δ a b d e u v hab hde huv hradius
      hz,
      mem_univ _⟩
  obtain ⟨B, hB, hBP, hnpre'⟩ := hnpre t γ δ ht hγ hδ hδ'
  obtain ⟨T, hT, hTzero, hnotie⟩ := int_nomeet_switch_tie_null P K.N K.I₁ K.I₂ K.G₁ K.G₂
  have hE := measurableSet_intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
  have hf (ω : Config 1) (hω : ω ∈ E) :=
    int_nomeet_meet_minima μ n t γ h ξ M δ a b d e u v hab hde huv hω
  obtain ⟨hBW, hBmass⟩ := int_nomeet_switch_bad_fields P K hE hB
    (fun ω hω => ⟨(hf ω hω).1, (hf ω hω).2.1⟩)
  let H := (W ∩ Prod.snd ⁻¹' B) ∪ T
  have hmass : (volume.prod P) H ≤ ENNReal.ofReal ε := by
    refine (measure_union_le _ _).trans ?_
    rw [hTzero, add_zero]
    exact hBmass.trans hBP
  change W ⊆ _ ∧ ∃ H, MeasurableSet H ∧ _ ∧ _
  refine ⟨hsub, H, hBW.union hT, hmass, ?_⟩
  rintro ⟨lag, ω⟩ ⟨hz, hbad⟩
  have hω : ω ∈ E := hz.1
  have hl := (hsub hz).1
  have hωB : ω ∉ B := fun h => hbad (Or.inl ⟨hz, h⟩)
  have hωT : (lag, ω) ∉ T := fun h => hbad (Or.inr h)
  obtain ⟨_, _, i, y, j, z, hi, hj, _, hjnear, p, p', _, hp'path, hp, hp', hpmin, hp'min, hmeet⟩ :=
    hω
  have himem : i ∈ K.I₁ := by
    change i ∈ Finset.Icc (-( (intNomeetCutoff n ξ : ℤ) + (0 : ℕ)) )
      ((intNomeetCutoff n ξ : ℤ) + (0 : ℕ))
    simpa only [Int.natCast_zero, add_zero, Finset.mem_Icc, ← abs_le] using hi
  have hjmem : j ∈ K.I₂ := by
    change j ∈ K.I₁
    change j ∈ Finset.Icc (-( (intNomeetCutoff n ξ : ℤ) + (0 : ℕ)) )
      ((intNomeetCutoff n ξ : ℤ) + (0 : ℕ))
    simpa only [Int.natCast_zero, add_zero, Finset.mem_Icc, ← abs_le] using hj
  obtain ⟨_, hstart, hsep⟩ := hnpre' ω hωB lag hl j hjmem
    (by simpa only [intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero] using hjnear)
  have ha₂ (v : Vertex 1) : K.A₂ ω lag v = famArrival K.N ω K.I₂ K.G₂ v + (lag : EReal) :=
    powPatch_famArrival_add_lag N ω K.I₂ K.G₂ lag v
  have hlo : famMin K.N ω K.I₁ K.G₁ K.F + 1 < famMin K.N ω K.I₂ K.G₂ K.F + (lag : EReal) := by
    have hlag := hz.2.2.2.1
    rw [← hz.2.1, ← hz.2.2.1, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_lt_coe_iff]
    linarith only [hlag]
  have hhi : famMin K.N ω K.I₂ K.G₂ K.F + (lag : EReal) < famMin K.N ω K.I₁ K.G₁ K.F + 2 := by
    have hlag := hz.2.2.2.2
    rw [← hz.2.1, ← hz.2.2.1, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith only [hlag]
  have hfinit {D : Finset ℤ} {G : ℤ → ℝ} {k : ℤ} (hk : k ∈ D)
      {v : Vertex 1} (hv : InStrip 0 K.N v) :
      ((famArrival K.N ω D G v).toReal : EReal) = famArrival K.N ω D G v := by
    have hks : InStrip 0 K.N (vtx 0 k) := ⟨le_rfl, by change 0 ≤ (N : ℤ); positivity⟩
    refine EReal.coe_toReal ((famArrival_le_offer K.N ω G hk v).trans_lt
      (EReal.add_lt_top (EReal.coe_ne_top _)
        (EReal.coe_ennreal_eq_top_iff.not.mpr (contact_stripTime_lt_top hN ω hks hv).ne))).ne ?_
    exact famArrival_ne_bot _ _ _ _ _
  have hI := nonempty_Icc.mpr hab
  have hJ := nonempty_Icc.mpr hde
  have hY := nonempty_Icc.mpr huv
  have heqs := int_nomeet_competition_minima_eq μ n t γ h ξ M 0 _ _ _ hI hJ hY ω
  simp only [Nat.add_zero] at heqs
  have hpval := intSoftPathCost_mul_eq_offers μ t (intNomeetTilt μ n t γ) q w M
    (intNomeetPerturbation n) hq hw N _ _ hI hY ω p
  have hp'val := intSoftPathCost_mul_eq_offers μ t (intNomeetTilt μ n t γ) q w M
    (-intNomeetPerturbation n) hq hw N _ _ hJ hY ω p'
  simp only [intSpace, scCoordY, vtx, Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast]
    at hpval hp'val
  have hpval' : ((K.G₁ i + (walkCost ω p : ℝ) + K.F y : ℝ) : EReal) =
      famMin K.N ω K.I₁ K.G₁ K.F := by
    rw [heqs.1, ← hpmin, ← EReal.coe_mul, EReal.coe_eq_coe_iff, mul_comm q, hpval]
    dsimp only [K, intNomeetCompetition, powCompetition, q, w, N]
    ac_rfl
  have hp'val' : ((K.G₂ j + (walkCost ω p' : ℝ) + K.F z : ℝ) : EReal) =
      famMin K.N ω K.I₂ K.G₂ K.F := by
    rw [heqs.2, ← hp'min, ← EReal.coe_mul, EReal.coe_eq_coe_iff, mul_comm q, hp'val]
    rw [show -intNomeetPerturbation n * (j : ℝ) = -(intNomeetPerturbation n * j) from neg_mul ..]
    let start := intNomeetTilt μ n t γ * (j : ℝ) + q * M * Metric.infDist ((j : ℝ) / w) (Icc d e)
    let perturb := intNomeetPerturbation n * (j : ℝ)
    change (start - perturb) + (walkCost ω p' : ℝ) + K.F z =
      (walkCost ω p' : ℝ) + (start + -perturb) + K.F z
    rw [sub_eq_add_neg, add_comm (start + -perturb) (walkCost ω p' : ℝ)]
  refine int_nomeet_switch_of_routes N hN ω K.I₁ K.I₂ K.G₁ K.G₂ K.F lag (4 * m)
    himem hjmem p p' hp hp' hp'path hpval' hp'val' hmeet hlo hhi ?_ ?_ ?_
  · change K.A₂ ω lag (vtx 0 j) < K.A₁ ω (vtx 0 j) at hstart
    rwa [ha₂] at hstart
  · intro v hv
    exact hnotie lag ω v hωT (hfinit himem hv) (hfinit hjmem hv)
  · intro v k hk hopt hv
    exact hseparation.trans (hsep v k hk hopt (by rw [ha₂]; exact hv))

end FPPLattice
