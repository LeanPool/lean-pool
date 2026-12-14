/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Stability.Net.Net
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Count
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! Vertical covariance of visits and the independent-strip estimate of pl:2921–2931. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem visitNet_dart_mem_strip_iff (a b : ℤ) (d : (latticeGraph 1).Dart) :
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b ↔
      (a ≤ d.fst.1 ∧ d.fst.1 ≤ b) ∧ (a ≤ d.snd.1 ∧ d.snd.1 ≤ b) ∧
      ¬ (d.fst.1 = a ∧ d.snd.1 = a) ∧ ¬ (d.fst.1 = b ∧ d.snd.1 = b) := by
  have hfaces (c : ℤ) : (∀ x ∈ d.edge, x.1 = c) ↔ d.fst.1 = c ∧ d.snd.1 = c := by
    constructor
    · intro h
      exact ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _)⟩
    · rintro ⟨hl, hr⟩ x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hl
      · exact hr
  change ((∀ x ∈ d.edge, a ≤ x.1 ∧ x.1 ≤ b) ∧
    ¬ ∃ c ∈ ({a, b} : Set ℤ), ∀ x ∈ d.edge, x.1 = c) ↔ _
  simp only [hfaces, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _),
      fun h' => hf ⟨a, Or.inl rfl, h'⟩, fun h' => hf ⟨b, Or.inr rfl, h'⟩⟩
  · rintro ⟨hl, hr, ha, hb⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hl
      · exact hr
    · rintro ⟨c, rfl | rfl, h⟩
      · exact ha h
      · exact hb h

private theorem visitNet_strip_map_vertical_iff (a b j : ℤ) {x z : Vertex 1}
    (p : (latticeGraph 1).Walk x z) :
    IsStripWalk a b (p.map (latticeShift (vtx 0 j)).toHom) ↔ IsStripWalk a b p := by
  have hd (d : (latticeGraph 1).Dart) :
      (⟨((latticeShift (vtx 0 j)).toHom.mapDart d).edge,
        ((latticeShift (vtx 0 j)).toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b ↔
      (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ stripEdgeSet a b := by
    rw [visitNet_dart_mem_strip_iff, visitNet_dart_mem_strip_iff]
    change ((a ≤ d.fst.1 + 0 ∧ d.fst.1 + 0 ≤ b) ∧
      (a ≤ d.snd.1 + 0 ∧ d.snd.1 + 0 ≤ b) ∧
      ¬ (d.fst.1 + 0 = a ∧ d.snd.1 + 0 = a) ∧
      ¬ (d.fst.1 + 0 = b ∧ d.snd.1 + 0 = b)) ↔ _
    simp only [add_zero]
  constructor
  · intro hm d hm'
    exact (hd d).mp (hm _ (by rw [Walk.darts_map]; exact List.mem_map_of_mem hm'))
  · intro hm d hm'
    rw [Walk.darts_map, List.mem_map] at hm'
    obtain ⟨d', hd', rfl⟩ := hm'
    exact (hd d').mpr (hm d' hd')

private theorem visitNet_offset_vertical (t h : ℝ) (j : ℤ) (x : Vertex 1) :
    lineOffset t (h + j) (latticeShift (vtx 0 j) x) = lineOffset t h x := by
  change ((x.2 0 + j : ℤ) : ℝ) - (h + j) - t * ((x.1 + 0 : ℤ) : ℝ) = _
  simp only [Int.cast_add, add_zero, lineOffset]
  ring

/-- Translating the environment and translating the height and reference line agree. -/
theorem visitNet_mem_visitSet_translate_iff (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (D lam : ℝ) (ω : Config 1) (y j : ℤ) :
    y ∈ visitSet μ t h a n D lam (translate (vtx 0 j) ω) ↔
      y + j ∈ visitSet μ t (h + j) a n D lam ω := by
  let Φ := latticeShift (vtx 0 j)
  have hcol (x : Vertex 1) : (Φ x).1 = x.1 := add_zero _
  have hz : Φ (vtx (a + (n / 2 : ℕ)) y) = vtx (a + (n / 2 : ℕ)) (y + j) := by
    ext i
    · exact add_zero _
    · rfl
  have hw {x z : Vertex 1} (π : (latticeGraph 1).Walk x z) :
      IsStripWalk a (a + n) π ∧ x.1 = a ∧ z.1 = a + n ∧
        |lineOffset t h x| ≤ D * scaleW μ n t ∧ |lineOffset t h z| ≤ D * scaleW μ n t ∧
        (∀ π' : (latticeGraph 1).Walk x z, IsStripWalk a (a + n) π' →
          (walkCost (translate (vtx 0 j) ω) π : ℝ) ≤
            walkCost (translate (vtx 0 j) ω) π' + lam * scaleR μ n t) ∧
        vtx (a + (n / 2 : ℕ)) y ∈ π.support ↔
      IsStripWalk a (a + n) (π.map Φ.toHom) ∧ (Φ x).1 = a ∧ (Φ z).1 = a + n ∧
        |lineOffset t (h + j) (Φ x)| ≤ D * scaleW μ n t ∧
        |lineOffset t (h + j) (Φ z)| ≤ D * scaleW μ n t ∧
        (∀ π' : (latticeGraph 1).Walk (Φ x) (Φ z), IsStripWalk a (a + n) π' →
          (walkCost ω (π.map Φ.toHom) : ℝ) ≤ walkCost ω π' + lam * scaleR μ n t) ∧
        vtx (a + (n / 2 : ℕ)) (y + j) ∈ (π.map Φ.toHom).support := by
    have hstrip (p : (latticeGraph 1).Walk x z) : IsStripWalk a (a + n) (p.map Φ.toHom) ↔
        IsStripWalk a (a + n) p := visitNet_strip_map_vertical_iff a (a + n) j p
    have hcost (p : (latticeGraph 1).Walk x z) :
        walkCost ω (p.map Φ.toHom) = walkCost (translate (vtx 0 j) ω) p :=
      walkCost_map_latticeShift (vtx 0 j) ω p
    have hmem : vtx (a + (n / 2 : ℕ)) (y + j) ∈ (π.map Φ.toHom).support ↔
        vtx (a + (n / 2 : ℕ)) y ∈ π.support := by
      rw [← hz, Walk.support_map]
      exact List.mem_map_of_injective Φ.injective
    rw [hstrip, hcol, hcol, visitNet_offset_vertical t h j x, visitNet_offset_vertical t h j z,
      hmem]
    simp only [and_congr_right_iff]
    intro _ _ _ _ _
    constructor
    · rintro ⟨h, hy⟩
      refine ⟨fun q hq => ?_, hy⟩
      obtain ⟨p, hp⟩ := (walkIsoEquiv Φ x z).surjective q
      change p.map Φ.toHom = q at hp
      subst q
      rw [hcost, hcost]
      exact h p ((hstrip p).mp hq)
    · rintro ⟨h, hy⟩
      refine ⟨fun p hp => ?_, hy⟩
      simpa only [hcost] using h (p.map Φ.toHom) ((hstrip p).mpr hp)
  constructor
  · rintro ⟨x, z, p, hp⟩
    exact ⟨Φ x, Φ z, p.map Φ.toHom, (hw p).mp hp⟩
  · rintro ⟨x, z, p, hp⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    obtain ⟨z, rfl⟩ := Φ.surjective z
    obtain ⟨q, hq⟩ := (walkIsoEquiv Φ x z).surjective p
    change q.map Φ.toHom = p at hq
    subst p
    exact ⟨x, z, q, (hw q).mpr hp⟩

private def visitNetHit (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam u l : ℝ) :
    Set (Config 1) := {ω | ∃ y ∈ visitSet μ t h a n D lam ω, u ≤ y ∧ (y : ℝ) ≤ u + l}

private theorem measurableSet_visitNetHit (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (D lam u l : ℝ) : MeasurableSet (visitNetHit μ t h a n D lam u l) := by
  simp only [visitNetHit, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun y => (measurableSet_mem_visitSet μ t h a n D lam y).inter
    ((MeasurableSet.const _).inter (MeasurableSet.const _))

private theorem visitNet_measure_hit_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam u l : ℝ) (j : ℤ) :
    P (visitNetHit μ t h a n D lam u l) = P (visitNetHit μ t (h + j) a n D lam (u + j) l) := by
  have hm := IsIIDWeights.measurePreserving_translate hP (vtx 0 j)
  rw [← hm.measure_preimage (measurableSet_visitNetHit μ t h a n D lam u l).nullMeasurableSet]
  congr 1
  ext ω
  change (∃ y ∈ visitSet μ t h a n D lam (translate (vtx 0 j) ω), u ≤ y ∧ (y : ℝ) ≤ u + l) ↔
    ∃ y ∈ visitSet μ t (h + j) a n D lam ω, u + j ≤ y ∧ (y : ℝ) ≤ u + j + l
  constructor
  · rintro ⟨y, hy, hl, hr⟩
    exact ⟨y + j, (visitNet_mem_visitSet_translate_iff μ t h a n D lam ω y j).mp hy,
      by push_cast; linarith only [hl], by push_cast; linarith only [hr]⟩
  · rintro ⟨y, hy, hl, hr⟩
    refine ⟨y - j, (visitNet_mem_visitSet_translate_iff μ t h a n D lam ω (y - j) j).mpr
      (by rwa [sub_add_cancel]), by push_cast; linarith only [hl], by push_cast; linarith only [hr]⟩

private theorem visitNet_visitSet_ref_widen {μ : PtNorm 1} {t h : ℝ} {a : ℤ} {n : ℕ}
    {D lam : ℝ} {ω : Config 1} {y j : ℤ} (hj : |(j : ℝ)| ≤ scaleW μ n t)
    (hy : y ∈ visitSet μ t (h + j) a n D lam ω) : y ∈ visitSet μ t h a n (D + 1) lam ω := by
  have hoff (x : Vertex 1) : lineOffset t h x = lineOffset t (h + j) x + j := by
    simp only [lineOffset]
    ring
  have hwidth (x : Vertex 1) (hx : |lineOffset t (h + j) x| ≤ D * scaleW μ n t) :
      |lineOffset t h x| ≤ (D + 1) * scaleW μ n t := by
    rw [hoff]
    exact (abs_add_le ..).trans (by rw [add_mul, one_mul]; exact add_le_add hx hj)
  obtain ⟨x, z, p, hp, hx, hz, h₁, h₂, hc, hm⟩ := hy
  exact ⟨x, z, p, hp, hx, hz, hwidth _ h₁, hwidth _ h₂, hc, hm⟩

private theorem visitNet_int_card_bound (u v : ℝ) (huv : u ≤ v) :
    ((Finset.Icc ⌈u⌉ ⌊v⌋).card : ℝ) ≤ v - u + 1 := by
  by_cases hab : ⌈u⌉ ≤ ⌊v⌋ + 1
  · have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Icc_of_le _ _ hab)
    push_cast at h
    linarith only [h, Int.floor_le v, Int.le_ceil u]
  · rw [Finset.Icc_eq_empty (by omega : ¬ ⌈u⌉ ≤ ⌊v⌋), Finset.card_empty, Nat.cast_zero]
    linarith only [huv]

open Classical in
private theorem visitNet_hit_count (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    (D lam u R : ℝ) (hR : 0 ≤ R) (ω : Config 1) (J cs : Finset ℤ)
    (hj : ∀ j ∈ J, |(j : ℝ)| ≤ scaleW μ n t)
    (hnet : ∀ y ∈ visitSet μ t h a n (D + 1) lam ω,
      ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R) :
    ((J.filter fun (j : ℤ) => ω ∈ visitNetHit μ t (h + (j : ℝ)) a n D lam (u + (j : ℝ)) (3 *
      R)).card : ℝ) ≤
      cs.card * (4 * R + 1) := by
  let admissible (c : ℤ) := Finset.Icc ⌈(c : ℝ) - u - 3 * R⌉ ⌊(c : ℝ) - u + R⌋
  have hsub : (J.filter fun (j : ℤ) => ω ∈ visitNetHit μ t (h + (j : ℝ)) a n D lam (u + (j : ℝ)) (3
    * R)) ⊆
      cs.biUnion admissible := by
    intro j hj'
    obtain ⟨hjJ, y, hyv, hyl, hyu⟩ := Finset.mem_filter.mp hj'
    obtain ⟨c, hc, hcl, hcu⟩ := hnet y (visitNet_visitSet_ref_widen (hj j hjJ) hyv)
    have hcl' : (c : ℝ) ≤ y := by exact_mod_cast hcl
    push_cast at hcu
    refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr
      ?_⟩⟩
    · linarith only [hcl', hyu]
    · linarith only [hyl, hcu]
  calc
    _ ≤ ((cs.biUnion admissible).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (∑ c ∈ cs, (admissible c).card : ℕ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ cs.card * (4 * R + 1) := by
      push_cast
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro c _
      have hb := visitNet_int_card_bound ((c : ℝ) - u - 3 * R) ((c : ℝ) - u + R) (by linarith only
        [hR])
      change ((admissible c).card : ℝ) ≤ _ at hb
      linarith only [hb]

private theorem visitNet_average_hit (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam u R : ℝ) (hR : 0 ≤ R)
    (J : Finset ℤ) (hJ : J.Nonempty) (hj : ∀ j ∈ J, |(j : ℝ)| ≤ scaleW μ n t)
    (K : ℕ) (η : ℝ) (hcount : K * (4 * R + 1) ≤ J.card * η)
    (G : Set (Config 1)) (hG : MeasurableSet G)
    (hnet : ∀ ω ∈ G, ∃ cs : Finset ℤ, cs.card ≤ K ∧
      ∀ y ∈ visitSet μ t h a n (D + 1) lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R) :
    P (visitNetHit μ t h a n D lam u (3 * R)) ≤ P Gᶜ + ENNReal.ofReal η := by
  classical
  let E (j : ℤ) := visitNetHit μ t (h + (j : ℝ)) a n D lam (u + (j : ℝ)) (3 * R)
  let N (ω : Config 1) : ℝ≥0∞ := ((J.filter fun j => ω ∈ E j).card : ℕ)
  have hE (j : ℤ) : MeasurableSet (E j) := measurableSet_visitNetHit ..
  have hN (ω : Config 1) : N ω = ∑ j ∈ J, (E j).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    encounter_test_count_eq_sum J E ω
  have hI : (∫⁻ ω, N ω ∂P) = P (visitNetHit μ t h a n D lam u (3 * R)) * J.card := by
    simp_rw [hN]
    rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hE j))]
    simp_rw [show (fun _ : Config 1 => (1 : ℝ≥0∞)) = 1 from rfl, lintegral_indicator_one (hE _)]
    simp only [E, ← visitNet_measure_hit_translate F P hP μ t h a n D lam u (3 * R),
      Finset.sum_const, nsmul_eq_mul, mul_comm (J.card : ℝ≥0∞)]
  have hGcount (ω : Config 1) (hω : ω ∈ G) : N ω ≤ ENNReal.ofReal η * J.card := by
    obtain ⟨cs, hcs, hcov⟩ := hnet ω hω
    have hb := visitNet_hit_count μ t h a n D lam u R hR ω J cs hj hcov
    have hK : (cs.card : ℝ) ≤ K := by exact_mod_cast hcs
    have hh := hb.trans ((mul_le_mul_of_nonneg_right hK (by linarith only [hR])).trans hcount)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by positivity), mul_comm]
    simpa only [N, E, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  have hGcompl (ω : Config 1) : N ω ≤ (J.card : ℝ≥0∞) := by
    exact Nat.cast_le.mpr (Finset.card_filter_le J (fun j => ω ∈ E j))
  have hIle : (∫⁻ ω, N ω ∂P) ≤ (P Gᶜ + ENNReal.ofReal η) * J.card := by
    rw [← lintegral_add_compl N hG]
    calc
      _ ≤ (∫⁻ _ in G, ENNReal.ofReal η * J.card ∂P) + ∫⁻ _ in Gᶜ, (J.card : ℝ≥0∞) ∂P := by
        refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono hGcompl)
        exact (ae_restrict_iff' hG).mpr (ae_of_all _ hGcount)
      _ ≤ _ := by
        rw [setLIntegral_const, setLIntegral_const, add_mul]
        calc
          _ ≤ (ENNReal.ofReal η * J.card) * 1 + J.card * P Gᶜ := add_le_add (mul_le_mul_right
            prob_le_one _) le_rfl
          _ = _ := by rw [mul_one, mul_comm (J.card : ℝ≥0∞) (P Gᶜ), add_comm]
  apply (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hJ.card_pos.ne')
    (ENNReal.natCast_ne_top J.card)).mp
  simpa only [mul_comm (J.card : ℝ≥0∞)] using hI.symm.trans_le hIle

private theorem visitNet_uniform_hit (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam u R : ℝ) (hR : 0 ≤ R)
    (K : ℕ) (η : ℝ) (hη : 0 ≤ η) (hcount : K * (4 * R + 1) ≤ scaleW μ n t * η)
    (G : Set (Config 1)) (hG : MeasurableSet G)
    (hnet : ∀ ω ∈ G, ∃ cs : Finset ℤ, cs.card ≤ K ∧
      ∀ y ∈ visitSet μ t h a n (D + 1) lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R) :
    P (visitNetHit μ t h a n D lam u (3 * R)) ≤ P Gᶜ + ENNReal.ofReal η := by
  let J := Finset.Icc (0 : ℤ) ⌊scaleW μ n t⌋
  have hW : 0 ≤ scaleW μ n t := sq_nonneg _
  have hfloor : 0 ≤ ⌊scaleW μ n t⌋ := Int.le_floor.mpr (by simpa only [Int.cast_zero] using hW)
  have hJ : J.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, hfloor⟩⟩
  have hj (j : ℤ) (hj : j ∈ J) : |(j : ℝ)| ≤ scaleW μ n t := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hj
    exact (abs_of_nonneg (by exact_mod_cast hl)).le.trans
      ((by exact_mod_cast hh : (j : ℝ) ≤ (⌊scaleW μ n t⌋ : ℤ)).trans (Int.floor_le _))
  have hcard : scaleW μ n t ≤ (J.card : ℝ) := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Icc_of_le 0 ⌊scaleW μ n t⌋ (by omega))
    push_cast at hc
    change (J.card : ℝ) = _ at hc
    linarith only [hc, Int.lt_floor_add_one (scaleW μ n t)]
  exact visitNet_average_hit F P hP μ t h a n D lam u R hR J hJ hj K η
    (hcount.trans (mul_le_mul_of_nonneg_right hcard hη)) G hG hnet

private theorem visitNet_prod_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ) (D lam R : ℝ) (K : ℕ) (p : ℝ≥0∞)
    (G : Set (Config 1)) (hG : MeasurableSet G)
    (hnet : ∀ ω ∈ G, ∃ cs : Finset ℤ, cs.card ≤ K ∧
      ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R)
    (hhit : ∀ u, P (visitNetHit μ t h a n D lam u (3 * R)) ≤ p) :
    (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
      |((y₁ - y₂ : ℤ) : ℝ)| ≤ R} ≤ P Gᶜ + K * p := by
  let E : Set (Config 1 × Config 1) := {z |
    ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
      |((y₁ - y₂ : ℤ) : ℝ)| ≤ R}
  have hE : MeasurableSet E := by
    simp only [E, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun y₁ =>
      ((measurableSet_mem_visitSet μ t h a n D lam y₁).preimage measurable_fst).inter
        (MeasurableSet.iUnion fun y₂ =>
          ((measurableSet_mem_visitSet μ t h a n D lam y₂).preimage measurable_snd).inter
            (MeasurableSet.const _))
  have hsection (ω : Config 1) (hω : ω ∈ G) : P (Prod.mk ω ⁻¹' E) ≤ K * p := by
    obtain ⟨cs, hcs, hcov⟩ := hnet ω hω
    let A (c : ℤ) := visitNetHit μ t h a n D lam (c - R) (3 * R)
    have hsub : Prod.mk ω ⁻¹' E ⊆ ⋃ c ∈ cs, A c := by
      rintro ξ ⟨y₁, hv₁, y₂, hv₂, hd⟩
      obtain ⟨c, hc, hcl, hcu⟩ := hcov y₁ hv₁
      have hl : (c : ℝ) ≤ y₁ := by exact_mod_cast hcl
      push_cast at hcu hd
      obtain ⟨hlo, hhi⟩ := abs_le.mp hd
      exact mem_iUnion₂.mpr ⟨c, hc, y₂, hv₂,
        by linarith only [hl, hhi], by linarith only [hcu, hlo]⟩
    calc
      _ ≤ P (⋃ c ∈ cs, A c) := measure_mono hsub
      _ ≤ ∑ c ∈ cs, P (A c) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ cs, p := Finset.sum_le_sum fun c _ => hhit (c - R)
      _ ≤ K * p := by simpa only [Finset.sum_const, nsmul_eq_mul] using
        (mul_le_mul_left (by exact_mod_cast hcs : (cs.card : ℝ≥0∞) ≤ K) p)
  change (P.prod P) E ≤ _
  rw [Measure.prod_apply hE, ← lintegral_add_compl _ hG]
  calc
    _ ≤ (∫⁻ _ in G, K * p ∂P) + ∫⁻ _ in Gᶜ, (1 : ℝ≥0∞) ∂P := by
      refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono fun _ => prob_le_one)
      exact (ae_restrict_iff' hG).mpr (ae_of_all _ hsection)
    _ ≤ _ := by
      rw [setLIntegral_const, setLIntegral_const, one_mul, add_comm]
      exact add_le_add le_rfl (mul_le_of_le_one_right' prob_le_one)

private theorem visitNet_measure_compl_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {G : Set (Config 1)} (hG : MeasurableSet G) {d : ℝ} (hd : 0 ≤ d)
    (hprob : ENNReal.ofReal (1 - d) ≤ P G) : P Gᶜ ≤ ENNReal.ofReal d := by
  have hsum : P G + P Gᶜ = 1 := (measure_add_measure_compl hG).trans measure_univ
  have hadd : ENNReal.ofReal (1 - d) + ENNReal.ofReal d ≥ 1 := by
    by_cases h : d ≤ 1
    · rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) hd, sub_add_cancel, ENNReal.ofReal_one]
    · have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge h)
      exact hle.trans le_add_self
  apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
  exact ((add_le_add hprob le_rfl).trans_eq hsum).trans hadd

/-- The independent-strip bound follows from the uniform one-strip net estimate. -/
private theorem visitNet_independent_of_net
    (hnet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F], UsefulLaw F →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ (μ : PtNorm 1), IsTimeConstant P μ → ∀ D : ℝ, 1 ≤ D → ∀ δ : ℝ, 0 < δ →
      ∃ K₀ : ℕ, ∀ r : ℝ, 0 < r → ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (a : ℤ) (h : ℝ),
        ENNReal.ofReal (1 - δ) ≤ P {ω | ∃ cs : Finset ℤ, cs.card ≤ K₀ ∧
          ∀ y ∈ visitSet μ t h a n D lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ r * scaleW μ n t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (a : ℤ) (h : ℝ),
      (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
        |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t} ≤ ENNReal.ofReal ε := by
  obtain ⟨K, h₁⟩ := hnet F hU P hP μ hμ D hD (ε / 2) (by positivity)
  let η := ε / (4 * ((K : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K', h₂⟩ := hnet F hU P hP μ hμ (D + 1) (by linarith only [hD]) η hη
  let r₀ := η / (8 * ((K' : ℝ) + 1))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hrsmall : (K' : ℝ) * (4 * r₀) ≤ η / 2 := by
    dsimp [r₀]
    rw [show (K' : ℝ) * (4 * (η / (8 * ((K' : ℝ) + 1)))) =
      ((K' : ℝ) * η / 2) / ((K' : ℝ) + 1) by
        field_simp
        ring]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hη]
  let W₀ := 2 * ((K' : ℝ) + 1) / η
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  have hNevent : ∀ᶠ n : ℕ in atTop, Real.sqrt W₀ / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hNevent
  obtain ⟨N₁, lam₁, hlam₁, hnet₁⟩ := h₁ r₀ hr₀
  obtain ⟨N₂, lam₂, hlam₂, hnet₂⟩ := h₂ r₀ hr₀
  refine ⟨r₀, hr₀, max 1 (max N (max N₁ N₂)), min lam₁ lam₂, lt_min hlam₁ hlam₂,
    fun t ht r hr hrle n hn lam hlam hl a h => ?_⟩
  have hn₁ : 1 ≤ n := le_trans (le_max_left ..) hn
  have hNle : N ≤ n := le_trans (le_max_left ..) ((le_max_right ..).trans hn)
  have hNle₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right ..).trans ((le_max_right
    ..).trans hn))
  have hNle₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right ..).trans ((le_max_right
    ..).trans hn))
  have hQ : Real.sqrt W₀ ≤ scaleR μ n t :=
    ((div_le_iff₀ hc).mp (hN n hNle)).trans (by
      rw [mul_comm]
      exact (hg t ht 1 n le_rfl (by exact_mod_cast hn₁)).2.2)
  have hW : W₀ ≤ scaleW μ n t := by
    rw [scaleW, ← Real.sq_sqrt hW₀.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hQ 2
  let R := r₀ * scaleW μ n t
  have hR : 0 ≤ R := mul_nonneg hr₀.le (hW₀.le.trans hW)
  let G (D' : ℝ) (K'' : ℕ) := {ω | ∃ cs : Finset ℤ, cs.card ≤ K'' ∧
    ∀ y ∈ visitSet μ t h a n D' lam ω, ∃ c ∈ cs, c ≤ y ∧ ((y - c : ℤ) : ℝ) ≤ R}
  have hm (D' : ℝ) (K'' : ℕ) : MeasurableSet (G D' K'') := measurableSet_visitSet_net ..
  have hp₁ : P (G D K)ᶜ ≤ ENNReal.ofReal (ε / 2) := visitNet_measure_compl_le P (hm ..)
    (by positivity) (hnet₁ t ht n hNle₁ lam hlam (hl.trans (min_le_left ..)) a h)
  have hp₂ : P (G (D + 1) K')ᶜ ≤ ENNReal.ofReal η := visitNet_measure_compl_le P (hm ..)
    hη.le (hnet₂ t ht n hNle₂ lam hlam (hl.trans (min_le_right ..)) a h)
  have hK' : (K' : ℝ) ≤ scaleW μ n t * (η / 2) := by
    have hb := mul_le_mul_of_nonneg_right hW (show 0 ≤ η / 2 by positivity)
    have he : W₀ * (η / 2) = (K' : ℝ) + 1 := by dsimp [W₀]; field_simp [hη.ne']
    rw [he] at hb
    linarith only [hb]
  have hcount : (K' : ℝ) * (4 * R + 1) ≤ scaleW μ n t * η := by
    have hb := mul_le_mul_of_nonneg_right hrsmall (hW₀.le.trans hW)
    dsimp only [R]
    nlinarith only [hb, hK']
  have hhit (u : ℝ) : P (visitNetHit μ t h a n D lam u (3 * R)) ≤
      ENNReal.ofReal η + ENNReal.ofReal η :=
    (visitNet_uniform_hit F P hP μ t h a n D lam u R hR K' η hη.le hcount
      (G (D + 1) K') (hm ..) (fun _ hw => hw)).trans (add_le_add hp₂ le_rfl)
  refine (measure_mono (fun z hz => ?_)).trans ((visitNet_prod_le P μ t h a n D lam R K _
    (G D K) (hm ..) (fun _ hw => hw) hhit).trans ((add_le_add hp₁ le_rfl).trans ?_))
  · obtain ⟨y₁, h₁, y₂, h₂, hd⟩ := hz
    exact ⟨y₁, h₁, y₂, h₂, hd.trans (mul_le_mul_of_nonneg_right hrle (hW₀.le.trans hW))⟩
  · rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : ε = η * (4 * ((K : ℝ) + 1)) := by dsimp [η]; field_simp
    nlinarith only [he, hη]

/-- The independent-strip estimate of pl:2921–2931, from the same inputs as the one-strip net. -/
theorem visitSet_independent_far_of_useful_of_inputs
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_crossing_coverMass_moment_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (d : ℝ) (_hd : 1 ≤ d),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h H : ℝ, 1 ≤ H →
      Measurable (fun ω => ⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ∧
      ∫⁻ ω, (⨆ V : Finset (Vertex 1), ENNReal.ofReal (fracCoverMass V
        (crossingSupports (tangentLine μ t (deriv (slopeCost μ) t)) ω a s
          {y : ℤ | h ≤ y ∧ (y : ℝ) ≤ h + H * scaleW μ s t} V (H * scaleR μ s t)))) ^ d ∂P ≤
            ENNReal.ofReal (C * (1 + H) ^ (3 * d)))
    (h_separate_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (j₁ j₂ : ℝ) (_hj₁ : 1 / 4 < j₁) (_hj : j₁ < j₂)
    (_hj₂ : j₂ < 3 / 4) (d₁ : ℝ) (_hd₁ : 0 < d₁) (C : ℝ) (_hC : 0 < C),
    ∃ L : ℕ, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ H : ℝ, H₀ ≤ H →
    ∀ n : ℕ, H ^ L ≤ (n : ℝ) → ∀ lam : ℝ, 0 ≤ lam → lam ≤ H ^ (-(L : ℝ)) →
    ∀ (a : ℤ) (h : ℝ) (Ed : Set (Edge 1)), midHalfEdges a n ⊆ Ed →
    ∀ (f : Vertex 1 → Vertex 1 → Config 1 → ℝ) (ok : Vertex 1 → Vertex 1 → Config 1 → Prop),
    (∀ x y, Measurable (f x y)) → (∀ x y, MeasurableSet {ω | ok x y ω}) →
    (∀ x y (ω ω' : Config 1), (∀ e ∉ midHalfEdges a n, ω e = ω' e) →
      f x y ω = f x y ω' ∧ (ok x y ω ↔ ok x y ω')) →
    let adm : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop :=
      fun ω x y π => (a : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a + n / 4 ∧ (a : ℝ) + 3 * n / 4 ≤ y.1 ∧
        y.1 ≤ a + n ∧ ok x y ω ∧ ∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ Ed
    let val : Config 1 → (x y : Vertex 1) → (latticeGraph 1).Walk x y → ℝ :=
      fun ω x y π => f x y ω + reducedCost μ t (deriv (slopeCost μ) t) ω π
    (∀ᵐ ω ∂P, ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), adm ω x y π ∧
      ∀ (x' y' : Vertex 1) (π' : (latticeGraph 1).Walk x' y'), adm ω x' y' π' →
        val ω x y π ≤ val ω x' y' π') →
    ∀ᵐ ω ∂P, condOutside (fun _ : Edge 1 => F) (midHalfEdges a n)
      ({ω | ∃ (x y x' y' z z' : Vertex 1) (π : (latticeGraph 1).Walk x y)
          (π' : (latticeGraph 1).Walk x' y'),
        adm ω x y π ∧ adm ω x' y' π' ∧
        (∀ (x'' y'' : Vertex 1) (π'' : (latticeGraph 1).Walk x'' y''), adm ω x'' y'' π'' →
          val ω x y π ≤ val ω x'' y'' π'' + lam * scaleR μ n t ∧
          val ω x' y' π' ≤ val ω x'' y'' π'' + lam * scaleR μ n t) ∧
        |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t ∧
        |lineOffset t h x'| ≤ H * scaleW μ n t ∧ |lineOffset t h y'| ≤ H * scaleW μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π' ≤ H * scaleR μ n t ∧
        z ∈ π.support ∧ z' ∈ π'.support ∧ z.1 = z'.1 ∧
        j₁ * n ≤ ((z.1 - a : ℤ) : ℝ) ∧ ((z.1 - a : ℤ) : ℝ) ≤ j₂ * n ∧
        scaleW μ n t / H < |((z.2 0 - z'.2 0 : ℤ) : ℝ)|} ∩
        visitControlEvent μ t h a n ⌈H ^ (40 : ℕ)⌉₊ H C) ω ≤
      ENNReal.ofReal (H ^ (-d₁)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (D : ℝ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ n₀ : ℕ, ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (a : ℤ) (h : ℝ),
      (P.prod P) {z | ∃ y₁ ∈ visitSet μ t h a n D lam z.1, ∃ y₂ ∈ visitSet μ t h a n D lam z.2,
        |((y₁ - y₂ : ℤ) : ℝ)| ≤ r * scaleW μ n t} ≤ ENNReal.ofReal ε := by
  exact visitNet_independent_of_net
    (fun F _ hU P _ hP μ hμ D hD δ hδ => visitSet_net_of_useful_of_inputs
      h_profile_compact_of_useful h_crossing_coverMass_moment_of_useful
      h_separate_of_useful F hU P hP μ hμ D hD δ hδ)
    F hU P hP μ hμ D hD ε hε

end FPPCurvature
