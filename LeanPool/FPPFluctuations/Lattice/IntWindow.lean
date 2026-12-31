/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntCells.Localization
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Cheap crossings with rounded endpoints and a bounded transverse window. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
  SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift latticeShift_apply)
open scoped NNReal ENNReal Topology

/-- The window contains a strip path below the reduced-cost bound for each indicated pair. -/
@[expose] def intWindowLinks (μ : PtNorm 1) (t b w : ℝ) (hw : 0 < w)
    (a c : ℤ) (s R H : ℝ) (U V : Set ℤ) : Set (Config 1) :=
  {ω | ∀ u ∈ U, ∀ v ∈ V,
    ∃ p : (latticeGraph 1).Walk (vtx a u) (vtx c v),
      p.IsPath ∧ intWindowWalk a c t w R s hw p ∧
        (walkCost ω p : ℝ) ≤ scLinear μ t b (vtx c v - vtx a u) + H}

private theorem intWindow_walkCost_mono {ω ω' : Config 1} (h : ω ≤ ω') {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) : walkCost ω p ≤ walkCost ω' p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih =>
    rw [walkCost_cons, walkCost_cons]
    exact add_le_add (h _) ih

theorem int_measurableSet_windowLinks (μ : PtNorm 1) (t b w : ℝ) (hw : 0 < w)
    (a c : ℤ) (s R H : ℝ) (U V : Set ℤ) :
    MeasurableSet (intWindowLinks μ t b w hw a c s R H U V) ∧
      IsLowerSet (intWindowLinks μ t b w hw a c s R H U V) := by
  constructor
  · have heq : intWindowLinks μ t b w hw a c s R H U V =
        ⋂ u : ℤ, ⋂ (_ : u ∈ U), ⋂ v : ℤ, ⋂ (_ : v ∈ V),
          ⋃ (p : (latticeGraph 1).Walk (vtx a u) (vtx c v)), ⋃ (_ : p.IsPath),
          ⋃ (_ : intWindowWalk a c t w R s hw p),
          {ω | (walkCost ω p : ℝ) ≤ scLinear μ t b (vtx c v - vtx a u) + H} := by
      ext ω
      simp only [intWindowLinks, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_le (measurable_walkCost_real p) measurable_const
  · intro ω ω' h hω' u hu v hv
    obtain ⟨p, hp, hwindow, hcost⟩ := hω' u hu v hv
    exact ⟨p, hp, hwindow, (NNReal.coe_le_coe.mpr (intWindow_walkCost_mono h p)).trans hcost⟩

private theorem intWindow_vertical_walk (m u v : ℤ) (h : |v - u| ≤ 1) :
    ∃ p : (latticeGraph 1).Walk (vtx m u) (vtx m v), p.IsTrail ∧ p.length ≤ 1 := by
  by_cases huv : u = v
  · subst v
    exact ⟨Walk.nil, Walk.IsTrail.nil, by simp only [Walk.length_nil, zero_le]⟩
  have ha : (latticeGraph 1).Adj (vtx m u) (vtx m v) := by
    rw [latticeGraph_adj_iff]
    change |m - m| + |u - v| = 1
    rw [sub_self, abs_zero, zero_add, abs_sub_comm]
    have hn : |v - u| ≠ 0 := by
      intro hz
      exact huv (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm
    have hp := abs_nonneg (v - u)
    omega
  exact ⟨ha.toWalk, ha.isPath_toWalk.isTrail, ha.length_toWalk.le⟩

private theorem intWindow_rounding {m : ℕ} {t : ℝ} {z : ℤ}
    (hz : |z - round ((m : ℝ) * t)| ≤ 1) :
    |(z : ℝ) - t * m| ≤ 3 / 2 := by
  have h₁ : |(z : ℝ) - (round ((m : ℝ) * t) : ℤ)| ≤ 1 := by exact_mod_cast hz
  have h₂ := abs_sub_round ((m : ℝ) * t)
  rw [abs_sub_comm] at h₂
  have he : (m : ℝ) * t = t * m := mul_comm _ _
  nth_rw 2 [he] at h₂
  calc
    _ ≤ |(z : ℝ) - (round ((m : ℝ) * t) : ℤ)| +
        |(round ((m : ℝ) * t) : ℤ) - t * m| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [h₁, h₂]

private theorem intWindow_secant_bound (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u) :
    |symmSecant μ t u| ≤ μ.val (pt2 0 1) := by
  have hd := abs_slopeCost_sub_le μ (t + u) (t - u)
  have he : t + u - (t - u) = 2 * u := by ring
  have hp : 0 < 2 * u := by positivity
  rw [he, abs_of_pos hp] at hd
  rw [symmSecant, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact hd

private theorem intWindow_vtx_add (a i c v : ℤ) :
    vtx a i + vtx c v = vtx (a + c) (i + v) := rfl

private theorem intWindow_vtx_zero : vtx 0 0 = 0 := rfl

private theorem intWindow_space_shift (t w : ℝ) (hw : 0 < w) (a i : ℤ)
    (z : Vertex 1) :
    intSpace t w hw (z + vtx a i).1 ((z + vtx a i).2 0) -
        intSpace t w hw a i = scCoordY t w z := by
  rw [intSpace, scCell_vtx_self, intSpace]
  simp only [scCoordY, Prod.fst_add, Prod.snd_add, Pi.add_apply, vtx, Int.cast_add]
  ring

private theorem intWindow_strip_shift (a i l r : ℤ) {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk l r p) :
    IsStripWalk (l + a) (r + a) (p.map (latticeShift (vtx a i)).toHom) := by
  intro d hd
  rw [Walk.darts_map, List.mem_map] at hd
  obtain ⟨d', hd', rfl⟩ := hd
  have hh := hp d' hd'
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.mp hz with he | he
    · subst z
      have hb := hh.1 d'.fst (Sym2.mem_mk_left _ _)
      change l + a ≤ d'.fst.1 + a ∧ d'.fst.1 + a ≤ r + a
      omega
    · subst z
      have hb := hh.1 d'.snd (Sym2.mem_mk_right _ _)
      change l + a ≤ d'.snd.1 + a ∧ d'.snd.1 + a ≤ r + a
      omega
  · rintro ⟨c, hc, he⟩
    have hl := he _ (Sym2.mem_mk_left _ _)
    have hr := he _ (Sym2.mem_mk_right _ _)
    change d'.fst.1 + a = c at hl
    change d'.snd.1 + a = c at hr
    apply hh.2
    refine ⟨c - a, ?_, ?_⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hc ⊢
      omega
    · intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> omega

private theorem intWindow_strip_support {a c : ℤ} {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk a c p) (hx : InStrip a c x)
    {z : Vertex 1} (hz : z ∈ p.support) : InStrip a c z := by
  rw [← Walk.cons_map_snd_darts, List.mem_cons, List.mem_map] at hz
  rcases hz with rfl | ⟨d, hd, rfl⟩
  · exact hx
  · exact (hp d hd).1 _ (Sym2.mem_mk_right _ _)

private theorem intWindow_measure_shift (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b w : ℝ) (hw : 0 < w) (m : ℕ) (R H : ℝ) (a i z : ℤ) :
    P (intWindowLinks μ t b w hw 0 m (intSpace t w hw 0 0) R H {0} {z}) ≤
      P (intWindowLinks μ t b w hw a (a + m) (intSpace t w hw a i) R H {i} {i + z}) := by
  let E := intWindowLinks μ t b w hw a (a + m) (intSpace t w hw a i) R H {i} {i + z}
  let G := intWindowLinks μ t b w hw 0 m (intSpace t w hw 0 0) R H {0} {z}
  have hm := IsIIDWeights.measurePreserving_translate hP (vtx a i)
  have hG := (int_measurableSet_windowLinks μ t b w hw 0 m (intSpace t w hw 0 0) R H {0} {z}).1
  change P G ≤ P E
  rw [← hm.measure_preimage (s := G) hG.nullMeasurableSet]
  apply measure_mono
  intro ω hω
  obtain ⟨p, hp, hw₁, hc⟩ := hω 0 rfl z rfl
  intro u hu v hv
  rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]
  let p' := p.map (latticeShift (vtx a i)).toHom
  have hx : (latticeShift (vtx a i)) (vtx 0 0) = vtx a i := by
    rw [latticeShift_apply, intWindow_vtx_zero, zero_add]
  have hy : (latticeShift (vtx a i)) (vtx m z) = vtx (a + m) (i + z) := by
    rw [latticeShift_apply, add_comm, intWindow_vtx_add]
  have hd : (latticeShift (vtx a i)) (vtx m z) -
      (latticeShift (vtx a i)) (vtx 0 0) = vtx m z - vtx 0 0 := by
    simp only [latticeShift_apply, add_sub_add_right_eq_sub]
  rw [← hx, ← hy]
  refine ⟨p', hp.map (latticeShift (vtx a i)).injective, ⟨?_, ?_⟩, ?_⟩
  · simpa only [zero_add, add_comm (m : ℤ) a] using intWindow_strip_shift a i 0 m hw₁.1
  · intro y hy'
    change y ∈ (p.map (latticeShift (vtx a i)).toHom).support at hy'
    rw [Walk.support_map, List.mem_map] at hy'
    obtain ⟨y, hy', rfl⟩ := hy'
    change |intSpace t w hw (y + vtx a i).1 ((y + vtx a i).2 0) -
      intSpace t w hw a i| ≤ R
    rw [intWindow_space_shift]
    have h := hw₁.2 y hy'
    rw [intSpace, scCell_vtx_self, intSpace, intWindow_vtx_zero] at h
    simpa only [scCoordY, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, mul_zero,
      sub_zero, zero_div] using h
  · rw [show (walkCost ω p' : ℝ) = walkCost (translate (vtx a i) ω) p by
      exact congrArg NNReal.toReal (walkCost_map_latticeShift (vtx a i) ω p), hd]
    exact hc

private theorem intWindow_duration {h : ℚ} (hh : 0 < h) (n : ℕ) :
    (intDuration h n : ℝ) ≤ (h : ℝ) * n ∧
      (h : ℝ) * n - 1 < (intDuration h n : ℝ) := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hf : 0 ≤ ⌊(h : ℝ) * n⌋ := Int.floor_nonneg.mpr (mul_nonneg hh'.le (Nat.cast_nonneg _))
  have hm : (intDuration h n : ℤ) = ⌊(h : ℝ) * n⌋ := Int.toNat_of_nonneg hf
  have hm' : (intDuration h n : ℝ) = (⌊(h : ℝ) * n⌋ : ℤ) := by exact_mod_cast hm
  rw [hm']
  exact ⟨Int.floor_le _, by linarith only [Int.lt_floor_add_one ((h : ℝ) * n)]⟩

private theorem intWindow_lt_strip_bound {ω : Config 1} {x y : Vertex 1} {a m : ℤ}
    {L B : ℝ} (hL : 0 ≤ L)
    (hstrip : stripTime a m ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal L)
    (hcost : (passageTime ω x y : ℝ) + L < B) :
    ∃ γ : (latticeGraph 1).Walk x y, IsStripWalk a m γ ∧ (walkCost ω γ : ℝ) < B := by
  have hb : 0 < B := (add_nonneg (NNReal.coe_nonneg _) hL).trans_lt hcost
  have h : stripTime a m ω x y < ENNReal.ofReal B := by
    refine hstrip.trans_lt ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) hL]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hcost, hb⟩
  simp only [stripTime, iInf_lt_iff] at h
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨p, hp, (ENNReal.ofReal_lt_ofReal_iff'.mp
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)).1⟩

private theorem intWindow_centered_charge (μ : PtNorm 1) {t u : ℝ} (hu : 0 < u)
    {m : ℕ} {z : ℤ} (hz : |(z : ℝ) - t * m| ≤ 3 / 2) :
    (m : ℝ) * slopeCost μ t - μ.val (pt2 0 1) * (3 / 2) ≤
      scLinear μ t (symmSecant μ t u) (vtx m z - vtx 0 0) := by
  rw [intWindow_vtx_zero, sub_zero, scLinear]
  simp only [vtx, Int.cast_natCast]
  have ha := mul_le_mul (intWindow_secant_bound μ (t := t) hu) hz (abs_nonneg _) (apply_nonneg μ.val
    _)
  rw [← abs_mul] at ha
  have hb := (neg_abs_le (symmSecant μ t u * ((z : ℝ) - t * m))).trans' (neg_le_neg ha)
  linarith only [hb]

private theorem intWindow_slope {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| ≤ 1) {z : ℤ}
    (hz : |(z : ℝ) - t * m| ≤ 3 / 2) : |(z : ℝ)| ≤ 2 * m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have htm : |t * (m : ℝ)| ≤ m := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht
  have h := abs_add_le ((z : ℝ) - t * m) (t * m)
  rw [sub_add_cancel] at h
  linarith only [h, hz, hm', htm]

private theorem intWindow_measure_remove (P : Measure (Config 1)) {E G B₁ B₂ B₃ : Set (Config 1)}
    {η : ℝ} (hη : 0 < η) (hE : ENNReal.ofReal η ≤ P E)
    (h₁ : P B₁ ≤ ENNReal.ofReal (η / 8)) (h₂ : P B₂ ≤ ENNReal.ofReal (η / 8))
    (h₃ : P B₃ ≤ ENNReal.ofReal (η / 8) + ENNReal.ofReal (η / 8))
    (hsub : E ⊆ G ∪ (B₁ ∪ (B₂ ∪ B₃))) : ENNReal.ofReal (η / 2) ≤ P G := by
  have h₈ : 0 ≤ η / 8 := by positivity
  have hB := ((measure_union_le B₁ (B₂ ∪ B₃)).trans
    (add_le_add h₁ ((measure_union_le B₂ B₃).trans (add_le_add h₂ h₃))))
  rw [← ENNReal.ofReal_add h₈ h₈, ← ENNReal.ofReal_add h₈ (add_nonneg h₈ h₈),
    ← ENNReal.ofReal_add h₈ (add_nonneg h₈ (add_nonneg h₈ h₈)),
    show η / 8 + (η / 8 + (η / 8 + η / 8)) = η / 2 by ring] at hB
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (η / 2)) ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact hE.trans ((measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hB)))

private theorem intWindow_exists_cheap_strip_walk (μ : PtNorm 1) {t q w n η : ℝ}
    (hn : 0 < n) (hw : 0 < w) (m : ℕ) (z : ℤ)
    (hz : |(z : ℝ) - t * m| ≤ 3 / 2) (ω : Config 1)
    (p : (latticeGraph 1).Walk (vtx m (round ((m : ℝ) * t))) (vtx m z))
    (hcheap : (passageTime ω 0 (vtx m (round ((m : ℝ) * t))) : ℝ) <
      (m : ℝ) * slopeCost μ t - η * q)
    (hround : (walkCost ω p : ℝ) ≤ η * q / 8)
    (hcharge : μ.val (pt2 0 1) * (3 / 2) ≤ η * q / 8)
    (L : ℝ) (hL : 0 ≤ L) (hLq : L ≤ η * q / 8)
    (hstrip : stripTime 0 m ω (vtx 0 0) (vtx m z) ≤
      (passageTime ω (vtx 0 0) (vtx m z) : ℝ≥0∞) + ENNReal.ofReal L) :
    ∃ γ : (latticeGraph 1).Walk (vtx 0 0) (vtx m z), IsStripWalk 0 m γ ∧
      (walkCost ω γ : ℝ) < scLinear μ t (symmSecant μ t (w / n)) (vtx m z - vtx 0 0) -
        (η / 4) * q := by
  have hadd := passageTime_triangle ω (vtx 0 0) (vtx m (round ((m : ℝ) * t))) (vtx m z)
  have hfree' := hadd.trans (add_le_add_right (passageTime_le_walkCost ω p) _)
  have hfree : (passageTime ω (vtx 0 0) (vtx m z) : ℝ) ≤
      (passageTime ω 0 (vtx m (round ((m : ℝ) * t))) : ℝ) + (walkCost ω p : ℝ) := by
    rw [intWindow_vtx_zero] at hfree' ⊢
    exact_mod_cast hfree'
  have ha := intWindow_centered_charge μ (div_pos hw hn) hz
  apply intWindow_lt_strip_bound hL hstrip
  have hsaving : 0 ≤ η * q / 8 := hL.trans hLq
  calc
    (passageTime ω (vtx 0 0) (vtx m z) : ℝ) + L <
        (m : ℝ) * slopeCost μ t - η * q + η * q / 8 + η * q / 8 :=
      (add_le_add hfree (le_refl L)).trans_lt
        (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hcheap hround) hLq)
    _ ≤ (m : ℝ) * slopeCost μ t - μ.val (pt2 0 1) * (3 / 2) - (η / 4) * q := by
      linarith only [hcharge, hsaving]
    _ ≤ _ := sub_le_sub_right ha _

private theorem intWindow_measure_centered (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n : ℕ) (hn : 1 ≤ n) (h : ℚ) (t η : ℝ) (hη : 0 < η)
    (hcheap : ENNReal.ofReal η ≤ P (intCheapEvent μ n t h η))
    (q w : ℝ) (hqR : q = scaleR μ n t) (hq : 0 < q) (hw : 0 < w) (hw₁ : 3 / 2 ≤ w) (c H V : ℝ) (hc
      : 0 < c)
    (hmH : (intDuration h n : ℝ) ≤ H) (L : ℝ) (hL : 0 ≤ L)
    (hLq : L ≤ η * q / 8) (hcharge : μ.val (pt2 0 1) * (3 / 2) ≤ η * q / 8)
    (hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H ∧
        scCoordY t w x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x y <
          c * |scCoordY t w y - scCoordY t w x| - V} ≤ ENNReal.ofReal (η / 8))
    (z : ℤ) (hz : |z - round ((intDuration h n : ℝ) * t)| ≤ 1)
    (hstrip : P {ω | (passageTime ω (vtx 0 0) (vtx (intDuration h n) z) : ℝ≥0∞) +
          ENNReal.ofReal L < stripTime 0 (intDuration h n) ω (vtx 0 0) (vtx (intDuration h n) z)} ≤
      ENNReal.ofReal (η / 8))
    (hvertical : ∀ {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y), γ.IsTrail → γ.length ≤ 1 →
      P {ω | η * q / 8 < (walkCost ω γ : ℝ)} ≤ ENNReal.ofReal (η / 8)) :
    ENNReal.ofReal (η / 2) ≤ P (intWindowLinks μ t (symmSecant μ t (w / n)) w hw
      0 (intDuration h n) (intSpace t w hw 0 0) (V / c + 2) (-(η / 4) * q) {0} {z}) := by
  let m := intDuration h n
  let b := symmSecant μ t (w / n)
  let R := V / c + 2
  let x := vtx 0 0
  let y := vtx m z
  have hz' := intWindow_rounding hz
  obtain ⟨p, hp, hp₁⟩ := intWindow_vertical_walk m (round ((m : ℝ) * t)) z hz
  have hy : |scCoordY t w y| ≤ 1 := by
    change |((z : ℝ) - t * m) / w| ≤ 1
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
    exact hz'.trans hw₁
  -- Relative to the initial vertex, both endpoints lie in the two cells next to zero.
  let j : ℤ := if 0 ≤ scCoordY t w y then 0 else -1
  have hj : scCoordY t w y ∈ Icc (j : ℝ) (j + 1) := by
    by_cases h : 0 ≤ scCoordY t w y
    · simpa only [j, ite_eq_left h, Int.cast_zero, zero_add, mem_Icc] using
        (show 0 ≤ scCoordY t w y ∧ scCoordY t w y ≤ 1 from ⟨h, (abs_le.mp hy).2⟩)
    · simpa only [j, ite_eq_right h, Int.cast_neg, Int.cast_one, neg_add_cancel, mem_Icc] using
        (show -1 ≤ scCoordY t w y ∧ scCoordY t w y ≤ 0 from ⟨(abs_le.mp hy).1, le_of_not_ge h⟩)
  have hj₁ : |(j : ℝ)| ≤ 1 := by dsimp [j]; split <;> norm_num
  have hxY : scCoordY t w x = 0 := by
    simp only [x, intWindow_vtx_zero, scCoordY, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, zero_div]
  let B₁ : Set (Config 1) := {ω | η * q / 8 < (walkCost ω p : ℝ)}
  let B₂ : Set (Config 1) :=
    {ω | (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal L < stripTime 0 m ω x y}
  let B₃ : Set (Config 1) := {ω | ∃ x y : Vertex 1, x.1 = 0 ∧ y.1 = (m : ℤ) ∧
    scCoordY t w x ∈ Icc (0 : ℝ) (0 + 1) ∧ scCoordY t w y ∈ Icc (j : ℝ) (j + 1) ∧
    ∃ γ : (latticeGraph 1).Walk x y, ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ 0 ∧
      ∃ s ∈ γ.support, 0 ≤ s.1 ∧ s.1 ≤ (m : ℤ) ∧
        (0 + 2 * V) / (2 * c) + (|(0 : ℝ)| + |(j : ℝ)| + 2) / 2 < |scCoordY t w s|}
  have h₃ : P B₃ ≤ ENNReal.ofReal (η / 8) + ENNReal.ofReal (η / 8) := by
    simpa only [B₃, Int.cast_zero] using
      intCell_measure_walk_excursion_le F P hP μ t b q w c H V hq hc (ENNReal.ofReal (η / 8))
        hforward 0 m 0 j (by simpa only [Int.cast_natCast, Int.cast_zero, sub_zero] using hmH) 0
  -- Spend one eighth on each comparison and two eighths on the excursion.
  refine intWindow_measure_remove P hη hcheap (hvertical p hp hp₁) hstrip h₃ ?_
  intro ω hω
  by_cases h₁ : ω ∈ B₁
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : ω ∈ B₂
  · exact Or.inr (Or.inr (Or.inl h₂))
  by_cases h₃ : ω ∈ B₃
  · exact Or.inr (Or.inr (Or.inr h₃))
  left
  intro u hu v hv
  rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hω' : (passageTime ω 0 (vtx m (round ((m : ℝ) * t))) : ℝ) <
      (m : ℝ) * slopeCost μ t - η * q := by
    rwa [hqR]
  obtain ⟨γ, hγ, hcost⟩ := intWindow_exists_cheap_strip_walk μ hn' hw m z hz' ω p hω'
    (le_of_not_gt h₁) hcharge L hL hLq (le_of_not_gt h₂)
  classical
  refine ⟨γ.bypass, γ.bypass_isPath, ⟨hγ.bypass, ?_⟩, ?_⟩
  · intro s hs
    have hs' := γ.support_bypass_subset_support hs
    have hstrip := intWindow_strip_support hγ (show InStrip 0 m x from ⟨le_rfl, by
      change 0 ≤ (m : ℤ)
      exact Int.natCast_nonneg m⟩) hs'
    have hred : ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hq.le
      change (walkCost ω γ : ℝ) - scLinear μ t b (y - x) ≤ 0
      linarith only [hcost, mul_pos (div_pos hη (by norm_num : (0 : ℝ) < 4)) hq]
    have hR : (0 + 2 * V) / (2 * c) + (|(0 : ℝ)| + |(j : ℝ)| + 2) / 2 ≤ R := by
      have he : (0 + 2 * V) / (2 * c) = V / c := by ring
      rw [he, abs_zero]
      dsimp [R]
      linarith only [hj₁]
    have hwindow : |scCoordY t w s| ≤ R := by
      by_contra! hbad
      apply h₃
      refine ⟨x, y, rfl, rfl, ?_, hj, γ, hred, s, hs', hstrip.1, hstrip.2, hR.trans_lt hbad⟩
      rw [hxY]
      exact ⟨le_rfl, by norm_num⟩
    rw [intSpace, scCell_vtx_self, intSpace]
    change |scCoordY t w s - scCoordY t w x| ≤ R
    rwa [hxY, sub_zero]
  · have hloop : (walkCost ω γ.bypass : ℝ) ≤ walkCost ω γ :=
      NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)
    exact hloop.trans (by simpa only [sub_eq_add_neg, neg_mul] using hcost.le)

private theorem intWindow_duration_tendsto {h : ℚ} (hh : 0 < h) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) : Tendsto (fun j => intDuration h (n j)) atTop atTop := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hn' : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(hn'.const_mul_atTop hh').eventually_ge_atTop ((k : ℝ) + 1)] with j hj
  have hk : (k : ℝ) ≤ intDuration h (n j) := by
    linarith only [hj, (intWindow_duration hh (n j)).2]
  exact_mod_cast hk

private theorem intWindow_exists_tail_threshold {A b θ ε : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (hε : 0 < ε) : ∃ v : ℝ, 1 ≤ v ∧ A * Real.exp (-(b * v ^ θ)) ≤ ε := by
  have hlarge := (tendsto_rpow_atTop hθ).const_mul_atTop hb
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlarge).const_mul A
  have ht' : Tendsto (fun v : ℝ => A * Real.exp (-(b * v ^ θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht
  obtain ⟨v, hεv, hv⟩ := ((ht'.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
  exact ⟨v, hv, hεv.le⟩

private theorem intWindow_eventually_log_bound {h : ℚ} (hh : 0 < h) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ j in atTop, C * Real.log (intDuration h (n j)) ^ C ≤ ε * (n j : ℝ) ^ (1 / 10 : ℝ) := by
  let k := (max 1 (h : ℝ)) ^ (1 / 10 : ℝ)
  have hk : 0 < k := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  have hm := intWindow_duration_tendsto hh hn
  have hm' : Tendsto (fun j => (intDuration h (n j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have he := ((isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 1 / 10)).const_mul_left
    C).bound
    (div_pos hε hk)
  filter_upwards [hm'.eventually he, hm.eventually_ge_atTop 1] with j hj hmj
  have hmj' : (1 : ℝ) ≤ intDuration h (n j) := by exact_mod_cast hmj
  have hj' : C * Real.log (intDuration h (n j)) ^ C ≤
      (ε / k) * (intDuration h (n j) : ℝ) ^ (1 / 10 : ℝ) := by
    have hm₀ := zero_lt_one.trans_le hmj'
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hC.le (Real.rpow_nonneg (Real.log_nonneg hmj') _)),
      abs_of_nonneg (Real.rpow_nonneg hm₀.le _)] using hj
  have hmul : (intDuration h (n j) : ℝ) ≤ max 1 (h : ℝ) * (n j : ℝ) :=
    (intWindow_duration hh _).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _))
  refine hj'.trans ?_
  calc
    _ ≤ ε / k * (max 1 (h : ℝ) * (n j : ℝ)) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmul (by norm_num))
        (div_nonneg hε.le hk.le)
    _ = _ := by
      rw [Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) (Nat.cast_nonneg _), ← mul_assoc]
      change ε / k * k * (n j : ℝ) ^ (1 / 10 : ℝ) = _
      rw [div_mul_cancel₀ _ hk.ne']

/-- A central cheap crossing yields a uniform chance of a windowed link at rounded endpoints. -/
theorem int_measure_windowed_cheap_crossing_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_cell_deficit :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
        ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
        scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
          let p := symmSecant μ t (w / n)
          P {ω | ∃ x y : Vertex 1,
            x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
            intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
            intFreeCost μ t p q hq ω x y <
              c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
            ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)) :
    ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
      let m := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      ∃ hw : 0 < w, ∀ a i v : ℤ,
        |v - i - round ((m : ℝ) * t j)| ≤ 1 →
        ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
          a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v}) := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hε : 0 < η / 8 := by positivity
  have hH : 0 < (h : ℝ) + 1 := by positivity
  obtain ⟨c, A, B, θ, hc, _, hB, hθ, n₀, hn₀, hcell⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ 2 ((h : ℝ) + 1) (by norm_num) hH
  obtain ⟨V, hV, hVtail⟩ := intWindow_exists_tail_threshold (A := A) hB hθ hε
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  obtain ⟨C, hC, hstrip⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F (h_assumptionW F hexp hatom) P hP μ hμ
    (h_strictConvex F hexp hatom P hP μ hμ)
    (by norm_num) (by norm_num) hC1 2 (by norm_num)
  obtain ⟨Cp, _, hpstrip⟩ := hstrip 1
  obtain ⟨D, d, hD, hd, hwalk⟩ := measure_walkCost_gt_le F hexp
  obtain ⟨S, hS, hStail⟩ := intWindow_exists_tail_threshold (A := D) hd (zero_lt_one : (0 : ℝ) < 1)
    hε
  rw [Real.rpow_one] at hStail
  obtain ⟨k, _, hk, _, henv⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  let q := fun j => scaleR μ (n j) (t j)
  -- The envelope lower bound comes from its length-one term.
  have hqfloor : ∀ᶠ j in atTop, (k / 2) * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ q j := by
    filter_upwards [hnear, hn.eventually_ge_atTop 1] with j hnear' hnj
    have hnj' : (1 : ℝ) ≤ n j := by exact_mod_cast hnj
    have h := (henv (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl hnj').1
    rw [one_pow, mul_one] at h
    change envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * q j at hnear'
    linarith only [h, hnear']
  have hqTendsto : Tendsto q atTop atTop :=
    tendsto_atTop_mono' _ hqfloor
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop (by
        positivity))
  have hm := intWindow_duration_tendsto hh hn
  have hmR : Tendsto (fun j => (intDuration h (n j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hptail₀ := ((tendsto_rpow_neg_atTop (zero_lt_one : (0 : ℝ) < 1)).comp hmR).const_mul Cp
  have hptail : ∀ᶠ j in atTop, Cp * (intDuration h (n j) : ℝ) ^ (-(1 : ℝ)) ≤ η / 8 := by
    have hlim : Tendsto (fun j => Cp * (intDuration h (n j) : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using hptail₀
    exact (hlim.eventually_lt_const hε).mono fun _ hj => hj.le
  have hlog := intWindow_eventually_log_bound hh hn hC
    (mul_pos hε (show 0 < k / 2 by positivity))
  have hbudget := (hqTendsto.const_mul_atTop hε).eventually_ge_atTop
    (max (D + S) (μ.val (pt2 0 1) * (3 / 2)))
  refine ⟨V / c + 2, η / 2, ?_, half_pos hη, ?_⟩
  · have hV' := zero_lt_one.trans_le hV
    positivity
  filter_upwards [hnear, hcheap, hqfloor, hn.eventually_ge_atTop n₀, hm.eventually_ge_atTop 2,
    hqTendsto.eventually_ge_atTop 2, hptail, hlog, hbudget] with j hnear' hcheap' hfloor hn' hm'
    hq₂ hpt hlog' hbud
  let m := intDuration h (n j)
  let w := q j ^ 2
  have hn₁ : 1 ≤ n j := hn₀.trans hn'
  have hn₁R : (1 : ℝ) ≤ n j := by exact_mod_cast hn₁
  have hn₀R : (0 : ℝ) < n j := zero_lt_one.trans_le hn₁R
  have hw₁ : 3 / 2 ≤ w := by
    change 3 / 2 ≤ q j ^ 2
    nlinarith only [hq₂, sq_nonneg (q j - 2)]
  have hw : 0 < w := (by norm_num : (0 : ℝ) < 3 / 2).trans_le hw₁
  have hspec := scaleR_spec μ hn₀R (t j)
  have hqenv : q j ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
    simpa only [q, scaleRA_one] using
      scaleRA_le_envelopeB μ (ρ := 1 / 10) (by norm_num) zero_lt_one hn₁R (t j)
  have hqenv' : q j ≤ 2 * envelopeB μ (1 / 10) 1 (n j) (t j) :=
    hqenv.trans (le_mul_of_one_le_left (hspec.1.le.trans hqenv) (by norm_num))
  have hmH : (m : ℝ) ≤ ((h : ℝ) + 1) * n j :=
    (intWindow_duration hh _).1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have hforward (a i : ℤ) := (hcell (t j) (ht j) (n j) hn' (q j) w hspec.1 hw le_rfl hqenv'
    hnear' hspec.2 a i V hV).trans (ENNReal.ofReal_le_ofReal hVtail)
  let L := C * Real.log (m : ℝ) ^ C
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from (by omega : 1 ≤ (2 : ℕ)).trans hm')
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg (Real.log_nonneg hm₁) _)
  have hLq : L ≤ η * q j / 8 := by
    change L ≤ (η / 8) * (k / 2) * (n j : ℝ) ^ (1 / 10 : ℝ) at hlog'
    nlinarith only [hlog', mul_le_mul_of_nonneg_left hfloor hε.le]
  have hbud' : max (D + S) (μ.val (pt2 0 1) * (3 / 2)) ≤ η * q j / 8 := by
    linarith only [hbud]
  have hvertical {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) (hγ : γ.IsTrail)
      (hγ₁ : γ.length ≤ 1) :
      P {ω | η * q j / 8 < (walkCost ω γ : ℝ)} ≤ ENNReal.ofReal (η / 8) := by
    have hlen : (γ.length : ℝ) ≤ 1 := by exact_mod_cast hγ₁
    have hcut : D * γ.length + S ≤ η * q j / 8 := by
      have h := (le_max_left (D + S) (μ.val (pt2 0 1) * (3 / 2))).trans hbud'
      linarith only [h, mul_le_mul_of_nonneg_left hlen hD.le]
    refine (measure_mono ?_).trans ((hwalk P hP γ hγ S (zero_le_one.trans hS)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact fun ω hω => hcut.trans_lt hω
    · refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le).trans hStail
      have hlen' : (0 : ℝ) ≤ γ.length := Nat.cast_nonneg _
      linarith only [mul_nonneg hd.le hlen']
  refine ⟨hw, ?_⟩
  intro a i v hv
  let z := v - i
  have hs : |(z : ℝ) - (0 : ℤ)| ≤ 2 * m := by
    rw [Int.cast_zero, sub_zero]
    exact intWindow_slope hm' (ht j) (intWindow_rounding hv)
  have hp := (hpstrip m hm' 0 0 z hs).trans (ENNReal.ofReal_le_ofReal hpt)
  have hbound := intWindow_measure_centered F P hP μ (n j) hn₁ h (t j) η hη hcheap' (q j) w rfl
    hspec.1 hw hw₁ c (((h : ℝ) + 1) * n j) V hc hmH L hL hLq
    ((le_max_right _ _).trans hbud') (by
      intro a i
      refine (measure_mono ?_).trans (hforward a i)
      rintro ω ⟨x, y, hxa, hxy, htime, hphase, hcost⟩
      have hY (x : Vertex 1) : intSpace (t j) w hw x.1 (x.2 0) = scCoordY (t j) w x := by
        rw [intSpace, scCell_vtx_self]
      refine ⟨x, y, hxa, hxy, htime, ?_, ?_⟩
      · rwa [← hxa, hY]
      · rwa [← hxa, hY, hY]) z hv
    (by simpa only [zero_add] using hp) hvertical
  simpa only [z, add_sub_cancel] using hbound.trans
    (intWindow_measure_shift F P hP μ (t j) (symmSecant μ (t j) (w / n j)) w hw m
      (V / c + 2) (-(η / 4) * q j) a i z)

end FPPLattice
