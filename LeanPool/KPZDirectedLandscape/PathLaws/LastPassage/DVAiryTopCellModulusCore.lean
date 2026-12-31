/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedBridgeLogModulus
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! The chord and conditioned cell estimates in Dauvergne–Virág Theorem 8.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeGridMixture
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL.DVAiryTopCellModulusCore

noncomputable section

-- A strict increment violation is open, even when the deterministic test
-- pairs form an uncountable set.
private theorem isOpen_increment_bad {E ι : Type*} [TopologicalSpace E]
    (f g : ι → E → ℝ) (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j))
    (b : ι → ℝ) :
    IsOpen {z | ∃ j, b j < |f j z - g j z|} := by
  rw [Set.ofPred_exists]
  exact isOpen_iUnion fun j => isOpen_lt continuous_const ((hf j).sub (hg j)).abs

-- For a pair closer than one mesh width, either one cell contains both
-- points or one shared node splits the pair.
private theorem short_increment_of_cells {x : ℝ} {l : ℕ} (hx : 0 < x) (hl : 0 < l)
    (f : C(Icc (0 : ℝ) x, ℝ)) {H B : ℝ} (hB : 0 ≤ B) (hH : H < x / l)
    (hf : ∀ (r : Fin l) (u v : cell x l r), 0 ≤ v.val.val - u.val.val →
      v.val.val - u.val.val ≤ H → |f v.val - f u.val| ≤ B) :
    ∀ (u v : Icc (0 : ℝ) x), 0 ≤ v.val - u.val → v.val - u.val ≤ H →
      |f v - f u| ≤ 2 * B := by
  intro u v huv hd
  have cover (z : Icc (0 : ℝ) x) : ∃ r, z ∈ cell x l r :=
    mem_iUnion.mp (by rw [cell_cover x l hl]; trivial)
  obtain ⟨r, hr⟩ := cover u
  obtain ⟨s, hs⟩ := cover v
  change meshTime x l r.castSucc ≤ u.val ∧ u.val ≤ meshTime x l r.succ at hr
  change meshTime x l s.castSucc ≤ v.val ∧ v.val ≤ meshTime x l s.succ at hs
  have hmono : Monotone (meshTime x l) :=
    (Fin.strictMono_iff_lt_succ.mpr (meshTime_lt x hx l hl)).monotone
  rcases lt_trichotomy r.val s.val with hrs | hrs | hrs
  · have hnext : s.val = r.val + 1 := by
      by_contra! hne
      have hbig : s.val ≥ r.val + 2 := by omega
      let q : Fin l := ⟨r.val + 1, by omega⟩
      have hq := meshTime_succ_sub_castSucc x l q
      have hqr : q.castSucc = r.succ := Fin.ext rfl
      rw [hqr] at hq
      have hh : meshTime x l q.succ ≤ meshTime x l s.castSucc :=
        hmono (show q.val + 1 ≤ s.val by dsimp [q]; omega)
      linarith [hr.2, hs.1]
    have he : r.succ = s.castSucc := Fin.ext hnext.symm
    let w : Icc (0 : ℝ) x := ⟨meshTime x l r.succ, meshTime_mem x hx l hl r.succ⟩
    have huw : u.val ≤ w.val := hr.2
    have hwv : w.val ≤ v.val := by dsimp [w]; rw [he]; exact hs.1
    have hwr : w ∈ cell x l r := ⟨(meshTime_lt x hx l hl r).le, le_rfl⟩
    have hws : w ∈ cell x l s := by
      change meshTime x l s.castSucc ≤ meshTime x l r.succ ∧
        meshTime x l r.succ ≤ meshTime x l s.succ
      rw [he]
      exact ⟨le_rfl, (meshTime_lt x hx l hl s).le⟩
    have h1 := hf r ⟨u, hr⟩ ⟨w, hwr⟩ (by dsimp; linarith)
      (by dsimp; linarith)
    have h2 := hf s ⟨w, hws⟩ ⟨v, hs⟩ (by dsimp; linarith)
      (by dsimp; linarith)
    calc
      _ = |(f v - f w) + (f w - f u)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by dsimp at h1 h2; linarith)
  · have he : s = r := Fin.ext hrs.symm
    subst s
    exact (hf r ⟨u, hr⟩ ⟨v, hs⟩ huv hd).trans (by linarith)
  · have hm : meshTime x l s.succ ≤ meshTime x l r.castSucc :=
      hmono (show s.val + 1 ≤ r.val by omega)
    have he : v = u := Subtype.ext (by linarith [hr.1, hs.2])
    rw [he, sub_self, abs_zero]
    positivity

-- DV (78)–(79): subtract the two centered endpoint values and the parabola.
private theorem mesh_chord_bound {x a b L U A T : ℝ}
    (ha : a ∈ Icc (0 : ℝ) x) (hb : b ∈ Icc (0 : ℝ) x) (hT : 0 < T)
    (hba : b - a = T) {q : ℝ}
    (hL : |L + a ^ 2 + q| ≤ A) (hU : |U + b ^ 2 + q| ≤ A) :
    |U - L| / T ≤ 2 * A / T + 2 * x := by
  have hp : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith [ha.1, hb.1]
  have ht : b ^ 2 - a ^ 2 ≤ 2 * x * T := by
    rw [← hba]
    nlinarith [mul_nonneg (show 0 ≤ 2 * x - (a + b) by linarith [ha.2, hb.2])
      (sub_nonneg.mpr (show a ≤ b by linarith))]
  have hd : |U - L| ≤ 2 * A + 2 * x * T := by
    rw [show U - L = ((U + b ^ 2 + q) - (L + a ^ 2 + q)) - (b ^ 2 - a ^ 2) by ring]
    rw [sub_eq_add_neg ((U + b ^ 2 + q) - (L + a ^ 2 + q))]
    exact (abs_add_le _ _).trans (by
      rw [abs_neg, abs_of_nonneg hp]
      have h := abs_sub_le (U + b ^ 2 + q) 0 (L + a ^ 2 + q)
      rw [sub_zero, zero_sub, abs_neg] at h
      linarith)
  apply (div_le_iff₀ hT).2
  rw [add_mul, div_mul_cancel₀ _ hT.ne']
  exact hd


/-- The strict short increment event tested in Dauvergne–Virág Theorem 8.1, (77). -/
def shortBad {a x : ℝ} (H B : ℝ) : Set C(Icc a x, ℝ) :=
  {f | ∃ u v : Icc a x, 0 < v.val - u.val ∧ v.val - u.val ≤ H ∧ B < |f v - f u|}

private theorem shortBad_measurable {a x : ℝ} (H B : ℝ) :
    MeasurableSet (shortBad (a := a) (x := x) H B) := by
  apply IsOpen.measurableSet
  let J := {p : Icc a x × Icc a x // 0 < p.2.val - p.1.val ∧
    p.2.val - p.1.val ≤ H}
  convert isOpen_increment_bad (fun (p : J) (f : C(Icc a x, ℝ)) => f p.val.2)
      (fun p f => f p.val.1) (fun _ => continuous_eval_const _)
      (fun _ => continuous_eval_const _) (fun _ => B) using 1
  ext f
  exact ⟨fun ⟨u,v,h₁,h₂,h₃⟩ => ⟨⟨(u,v),h₁,h₂⟩, h₃⟩,
    fun ⟨p,h⟩ => ⟨p.val.1,p.val.2,p.property.1,p.property.2,h⟩⟩

private theorem measureReal_tv_le {E : Type*} [MeasurableSpace E] (A B : Measure E)
    [IsFiniteMeasure A] [IsFiniteMeasure B] {S : Set E} (hS : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b)
    (h : (B.toSignedMeasure - A.toSignedMeasure).totalVariation univ / 2 ≤
      ENNReal.ofReal b) :
    A.real S ≤ B.real S + 2 * b := by
  have ht := (ENNReal.div_le_iff' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 h
  have he := (B.toSignedMeasure - A.toSignedMeasure).eNorm_measure_le_variation S
  rw [← SignedMeasure.totalVariation_eq_variation, Measure.toSignedMeasure_sub_apply hS,
    Real.eNorm_eq_ofReal_abs] at he
  have hh := he.trans ((measure_mono (subset_univ S)).trans ht)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ)
    ≤ 2),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  have hi := neg_le_abs (B.real S - A.real S)
  exact (by linarith [show |B.real S - A.real S| ≤ b * 2 from by simpa only [mul_comm] using hh,
    hi])

-- A flat upper bound for the conditioning integral leaves the entire
-- exceptional-grid mass in the estimate.
private theorem bind_bad_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : E → Measure F)
    (hK : Measurable K) (hprob : ∀ z, IsProbabilityMeasure (K z))
    {S : Set F} (hS : MeasurableSet S) {G : Set E} (hG : MeasurableSet G) {b : ℝ≥0∞}
    (h : ∀ z ∈ G, K z S ≤ b) :
    ν.bind K S ≤ ν Gᶜ + b := by
  classical
  rw [Measure.bind_apply hS hK.aemeasurable]
  calc
    _ ≤ ∫⁻ z, G.piecewise (fun _ => b) (fun _ => 1) z ∂ν := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ G
      · simpa only [Set.piecewise_eq_of_mem G _ _ hz] using h z hz
      · let := hprob z
        simpa only [Set.piecewise_eq_of_notMem G _ _ hz] using
          (prob_le_one (μ := K z) : K z S ≤ 1)
    _ ≤ _ := by
      rw [lintegral_piecewise hG.nullMeasurableSet, lintegral_const, lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul, add_comm]
      exact add_le_add_right (show b * ν G ≤ b by
        simpa only [mul_one] using mul_le_mul_right (prob_le_one : ν G ≤ 1) b) _

private theorem conditional_mass_one {j l : ℕ} {x δ : ℝ} (hx : 0 < x) (hl : 0 < l)
    (z : legalGrids j l) : IsProbabilityMeasure (conditionalLaw x hx hl δ z) := by
  let a := adjacency δ z.val
  let y : LegalFiber δ a := ⟨z.val, rfl, z.property⟩
  let := compatibleSampleLaw_isProbability x hx hl a y y
  change IsProbabilityMeasure (concatenatedLaw x hx hl a y)
  rw [← compatibleConcatenation_map x hx hl a y y]
  infer_instance

private theorem short_scale {x T H w : ℝ} (hT : T ≤ max 1 x)
    (hH : 0 < H) (hH1 : H ≤ 1) (hw : Real.sqrt (H * (1 + Real.log (2 * max 1 x / H))) ≤ w)
    {s : ℝ} (hs : 0 < s) (hsH : s ≤ H) (hT0 : 0 < T) :
    Real.sqrt (s * Real.log (2 * T / s)) ≤ w := by
  let a := 2 * max 1 x
  have ha : 0 < a := by dsimp [a]; positivity
  have haH : 1 ≤ a / H := (le_div_iff₀ hH).2 (by dsimp [a]; linarith [le_max_left 1 x])
  have heq : Real.log (a / s) = Real.log (a / H) + Real.log (H / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 := Real.log_le_log (show 0 < 2 * T / s by positivity)
    (div_le_div_of_nonneg_right (show 2 * T ≤ a from mul_le_mul_of_nonneg_left hT (by norm_num))
      hs.le)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hH hs)) hs.le
  have h3 := mul_le_mul_of_nonneg_right hsH (Real.log_nonneg haH)
  rw [mul_sub, mul_one, show s * (H / s) = H by field_simp] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 hs.le
  rw [heq, mul_add] at h4
  exact (Real.sqrt_le_sqrt (by rw [mul_add, mul_one]; linarith)).trans hw

-- Proposition 3.5 on an individual physical cell of a conditioned sample.
private theorem conditional_short_cell : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ {j l m : ℕ} {x δ H W R S : ℝ}
    (hx : 0 < x) (hl : 0 < l) (_hH : 0 < H) (_hH1 : H ≤ 1) (_hR : 0 < R)
    (_hw : Real.sqrt (H * (1 + Real.log (2 * max 1 x / H))) ≤ W) (_hS : 0 ≤ S)
    (z : legalGrids j l) (i : Fin (2 * j)) (r : Fin l)
    (_hcap : ∀ v : Vertex (2 * j) l, (componentRows (adjacency δ z.val) v).card ≤ m)
    (_hchord : |z.val i r.succ - z.val i r.castSucc| / (x / l) ≤ S),
    let F (f : Fin (2 * j) → C(Icc (0 : ℝ) x, ℝ)) := f i
    conditionalLaw x hx hl δ z {f | ∃ u v : cell x l r, 0 < v.val.val - u.val.val ∧
      v.val.val - u.val.val ≤ H ∧ R * W + S * H < |F f v.val - F f u.val|} ≤
      ENNReal.ofReal (Real.exp (c * m - d * R ^ 2)) := by
  obtain ⟨_, _, c, d, _, _, hc, hd, hmod⟩ := dv_varianceTwo_bridge_log_modulus
  refine ⟨c, d, hc, hd, ?_⟩
  intro j l m x δ H W R S hx hl hH hH1 hR hw hS z i r hcap hchord F
  let a := adjacency δ z.val
  let y : LegalFiber δ a := ⟨z.val, rfl, z.property⟩
  let v := (vertexLabel a y (i, r)).val
  let p := vertexIndex a y (i, r)
  let T : ℝ≥0 := ⟨x / l, by positivity⟩
  have hT : 0 < (T : ℝ) := by change 0 < x / (l : ℝ); positivity
  let e := cellHomeomorph x hx l hl r
  let g (f : Fin (2 * j) → C(Icc (0 : ℝ) x, ℝ)) :=
    ((f i).restrict (cell x l r)).comp ⟨e.symm, e.continuous_invFun⟩
  let B : Set C(Icc (meshTime x l r.castSucc) (meshTime x l r.succ), ℝ) :=
    shortBad H (R * W + S * H)
  have hB : MeasurableSet B := shortBad_measurable _ _
  have hg : Measurable g := ((ContinuousMap.continuous_precomp ⟨e.symm, e.continuous_invFun⟩).comp
    (ContinuousMap.continuous_restrict (cell x l r))).measurable.comp (measurable_pi_apply i)
  have hpre : g ⁻¹' B = {f | ∃ u v : cell x l r, 0 < v.val.val - u.val.val ∧
      v.val.val - u.val.val ≤ H ∧ R * W + S * H < |F f v.val - F f u.val|} := by
    ext f
    constructor
    · rintro ⟨u,v,hu,hv,hab⟩
      exact ⟨e.symm u,e.symm v,hu,hv,hab⟩
    · rintro ⟨u,v,hu,hv,hab⟩
      refine ⟨e u,e v,hu,hv,?_⟩
      change _ < |f i (e.symm (e v)).val - f i (e.symm (e u)).val|
      rwa [e.symm_apply_apply, e.symm_apply_apply]
  -- Identify the physical row with its coordinate in the conditioned component.
  rw [← hpre, ← Measure.map_apply hg hB]
  change ((conditionalLaw x hx hl δ ⟨y.val, y.property.2⟩).map g) B ≤ _
  rw [conditionalLaw_cell_marginal x hx hl δ a y i r]
  let ep := componentEndpointPair a v y
  have hep : ep.2.val p - ep.1.val p = z.val i r.succ - z.val i r.castSucc := by
    change y.val (componentRowEnumeration a v p) r.succ -
      y.val (componentRowEnumeration a v p) r.castSucc = _
    rw [vertexIndex_row a y (i,r)]
  change ((varianceTwoBridgeLaw T hT ep.1 ep.2).map
    (fun Y => (Y p).comp (meshCellClock x l r))) B ≤ _
  have hN := hcap v
  clear_value ep p
  generalize (componentRows a v).card = N at p ep hep hN ⊢
  cases N with
  | zero => exact Fin.elim0 p
  | succ n =>
    let clock : C(_, Icc (0 : ℝ) (T : ℝ)) := meshCellClock x l r
    have hmapp : Measurable (fun (Y : Fin (n + 1) → C(Icc (0 : ℝ) (T : ℝ), ℝ)) =>
      (Y p).comp clock) := (ContinuousMap.continuous_precomp clock).measurable.comp
        (measurable_pi_apply p)
    change (Measure.map _ (varianceTwoBridgeLaw T hT ep.1 ep.2)) B ≤ _
    rw [Measure.map_apply hmapp hB]
    obtain ⟨M, _, _, hreg, htail⟩ := hmod T hT ep.1 ep.2 p
    refine (measure_mono_ae ?_).trans ((htail R hR).trans ?_)
    · filter_upwards [hreg] with X hX
      rintro ⟨u,v,hu,hv,hbad⟩
      by_contra! hMR
      have hdif : (meshCellClock x l r v).val - (meshCellClock x l r u).val =
          v.val - u.val := by
        change (v.val - meshTime x l r.castSucc) - (u.val - meshTime x l r.castSucc) = _
        ring
      have hm := hX (meshCellClock x l r u) (meshCellClock x l r v) (by linarith)
      rw [hdif, hep] at hm
      have hTx : (T : ℝ) ≤ max 1 x := (div_le_self hx.le
        (by exact_mod_cast hl)).trans (le_max_right _ _)
      have hscale := short_scale hTx hH hH1 hw hu hv hT
      have hrw : M X * Real.sqrt ((v.val-u.val)*Real.log (2*T/(v.val-u.val))) ≤ R * W :=
        mul_le_mul hMR hscale (Real.sqrt_nonneg _) hR.le
      have hsH : |(z.val i r.succ-z.val i r.castSucc) * (v.val-u.val) / T| ≤ S * H := by
        rw [abs_div, abs_of_pos hT, abs_mul, abs_of_pos hu, ← div_mul_eq_mul_div]
        exact mul_le_mul hchord hv hu.le hS
      have ht := abs_sub_le (X p (meshCellClock x l r v) - X p (meshCellClock x l r u))
        ((z.val i r.succ-z.val i r.castSucc) * (v.val-u.val) / T) 0
      rw [sub_zero, sub_zero] at ht
      change _ < |X p (meshCellClock x l r v) - X p (meshCellClock x l r u)| at hbad
      linarith
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hm : (n + 1 : ℝ) ≤ m := by exact_mod_cast hN
      linarith [mul_le_mul_of_nonneg_left hm hc.le]

/-- The exceptional event for a large graph component in DV Theorem 8.1, (83). -/
def largeComponent {j l : ℕ} (δ : ℝ) (m : ℕ) :
    Set (Fin (2 * j) → Fin (l + 1) → ℝ) :=
  {z | ∃ v : Vertex (2 * j) l, m ≤ (componentRows (adjacency δ z) v).card}

private theorem largeComponent_measurable {j l : ℕ} (δ : ℝ) (m : ℕ) :
    MeasurableSet (largeComponent (j := j) (l := l) δ m) := by
  rw [largeComponent, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun v => measurableSet_le measurable_const
    ((measurable_of_finite (fun a : Vertex (2 * j) l → Vertex (2 * j) l → Bool =>
      (componentRows a v).card)).comp (measurable_adjacency δ))

/-- Restriction of one row to the observation interval in DV Theorem 8.1, (77). -/
def restrictedRow (x : ℝ) (i : ℕ) (L : LineEnsemble) : C(Icc (0 : ℝ) x, ℝ) :=
  (L i).restrict (Icc 0 x)

private theorem measurable_restrictedRow (x : ℝ) (i : ℕ) : Measurable (restrictedRow x i) :=
  (ContinuousMap.continuous_restrict _).measurable.comp (measurable_pi_apply _)

/-- DV Theorem 8.1, (78)–(80) and (83), bounds short increments by the chord slope
and the residual from `dv_varianceTwo_bridge_log_modulus` (DV Proposition 3.5).
Integrating over the observation grid retains the rigidity and large component
events. The DV Theorem 7.2 comparison contributes the total variation error. -/
theorem comparison_short_tail : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ (P : ProbabilityMeasure LineEnsemble) {j l m : ℕ} {x δ H W R A q b : ℝ}
      (hx : 0 < x) (hl : 0 < l) (i : Fin j) (hH : 0 < H) (hH1 : H ≤ 1)
      (hshort : H < x / l) (hR : 0 < R) (hA : 0 ≤ A) (hb : 0 ≤ b)
      (hw : Real.sqrt (H * (1 + Real.log (2 * max 1 x / H))) ≤ W)
      (hlegal : ∀ᵐ L ∂P.toMeasure, observations (2 * j) l x L ∈ legalGrids j l),
      let μ := P.toMeasure
      let B := gridMixture j l x hx hl δ μ hlegal
      let _ : IsProbabilityMeasure B := gridMixture_isProbability j l x hx hl δ μ hlegal
      let projectTop := fun (f : Fin (2 * j) → C(Icc (0 : ℝ) x, ℝ)) (i : Fin j) =>
        f ⟨i.val, by omega⟩
      let Actual := μ.map (fun L (i : Fin j) => restrictedRow x i.val L)
      (((B.map projectTop).toSignedMeasure - Actual.toSignedMeasure).totalVariation univ) / 2 ≤
        ENNReal.ofReal b →
      let S := 2 * A / (x / l) + 2 * x
      μ.real (restrictedRow x i.val ⁻¹' shortBad H (2 * (R * W + S * H))) ≤
        (μ.map (observations (2 * j) l x)).real
          ({z | ∃ r, A < |z (⟨i.val, by omega⟩ : Fin (2 * j)) r + meshTime x l r ^ 2 + q|} ∪
            largeComponent δ m) + l * Real.exp (c * m - d * R ^ 2) + 2 * b := by
  classical
  obtain ⟨c, d, hc, hd, hcell⟩ := conditional_short_cell
  refine ⟨c,d,hc,hd,?_⟩
  intro P j l m x δ H W R A q b hx hl i hH hH1 hshort hR hA hb hw hlegal μ B _ projectTop Actual hTV
    S
  let I : Fin (2 * j) := ⟨i.val, by omega⟩
  let bad : Set (Fin (2 * j) → Fin (l + 1) → ℝ) :=
    {z | ∃ r, A < |z I r + meshTime x l r ^ 2 + q|} ∪ largeComponent δ m
  have hbad : MeasurableSet bad := by
    dsimp only [bad]
    rw [Set.ofPred_exists]
    have hcoord (r : Fin (l + 1)) : Measurable (fun z : Fin (2 * j) → Fin (l + 1) → ℝ => z I r) :=
      (measurable_pi_apply r).comp (measurable_pi_apply I)
    exact (MeasurableSet.iUnion fun r => measurableSet_lt measurable_const
      (((hcoord r).add_const _).add_const _).abs).union (largeComponent_measurable δ m)
  let ν := legalObservationLaw j l x μ
  have hmap := map_legalObservationLaw j l x μ hlegal
  have hprob : IsProbabilityMeasure (ν.map Subtype.val) := by rw [hmap]; infer_instance
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_of_map
    measurable_subtypeVal.aemeasurable
  let toActual (L : LineEnsemble) (p : Fin j) := restrictedRow x p.val L
  have hactual : Measurable toActual := Measurable.of_eval fun p => measurable_restrictedRow x p.val
  have hproj : Measurable projectTop := Measurable.of_eval fun _ => measurable_pi_apply _
  let E := (fun f : Fin j → C(Icc (0 : ℝ) x, ℝ) => f i) ⁻¹' shortBad H (2 * (R * W + S * H))
  have hE : MeasurableSet E := (shortBad_measurable _ _).preimage (measurable_pi_apply _)
  -- Transfer the same measurable short increment event from the mixture to Airy.
  have hTV' := measureReal_tv_le Actual (B.map projectTop) hE hb hTV
  rw [map_measureReal_apply hactual hE, map_measureReal_apply hproj hE] at hTV'
  refine hTV'.trans (add_le_add_left ?_ _)
  let G : Set (legalGrids j l) := (Subtype.val ⁻¹' bad)ᶜ
  let K := conditionalLaw (k := j) x hx hl δ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hW : 0 ≤ W := (Real.sqrt_nonneg _).trans hw
  have hcond (z : legalGrids j l) (hz : z ∈ G) :
      K z (projectTop ⁻¹' E) ≤ ENNReal.ofReal (l * Real.exp (c * m - d * R ^ 2)) := by
    have hz' : z.val ∉ bad := hz
    have hcap (v : Vertex (2 * j) l) : (componentRows (adjacency δ z.val) v).card ≤ m :=
      (lt_of_not_ge (fun hv => hz' (Or.inr ⟨v,hv⟩))).le
    have hdev (r : Fin (l + 1)) : |z.val I r + meshTime x l r ^ 2 + q| ≤ A :=
      le_of_not_gt (fun hr => hz' (Or.inl ⟨r,hr⟩))
    let F (r : Fin l) := {f : Fin (2 * j) → C(Icc (0 : ℝ) x, ℝ) |
      ∃ u v : cell x l r, 0 < v.val.val - u.val.val ∧ v.val.val - u.val.val ≤ H ∧
        R * W + S * H < |f I v.val - f I u.val|}
    calc
      _ ≤ K z (⋃ r, F r) := by
        apply measure_mono
        intro f hf
        by_contra hF
        obtain ⟨u,v,hu,hv,hab⟩ := hf
        apply not_le_of_gt hab
        refine short_increment_of_cells hx hl (f I) (by positivity) hshort ?_ u v hu.le hv
        intro r u' v' huv' hd
        by_cases he : u'.val = v'.val
        · rw [he, sub_self, abs_zero]; positivity
        · have hne : v'.val.val - u'.val.val ≠ 0 := fun hh => he (Subtype.ext (by linarith))
          exact le_of_not_gt (fun hh => hF (mem_iUnion.mpr ⟨r, u', v',
            lt_of_le_of_ne huv' hne.symm, hd, hh⟩))
      _ ≤ ∑ r, K z (F r) := measure_iUnion_fintype_le _ _
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
            hcell hx hl hH hH1 hR hw hS z I r hcap
              (mesh_chord_bound (meshTime_mem x hx l hl _) (meshTime_mem x hx l hl _)
                (by positivity) (meshTime_succ_sub_castSucc x l r) (hdev _) (hdev _)))
  -- Charge exceptional grids at mass one and integrate the conditional tail.
  have hbnd := bind_bad_le ν K (measurable_conditionalLaw x hx hl δ)
    (conditional_mass_one hx hl) (hE.preimage hproj)
    (hbad.preimage measurable_subtypeVal).compl hcond
  rw [show Gᶜ = Subtype.val ⁻¹' bad by simp [G],
    ← Measure.map_apply measurable_subtypeVal hbad, hmap] at hbnd
  change B (projectTop ⁻¹' E) ≤ _ at hbnd
  have hreal := ENNReal.toReal_mono (by finiteness) hbnd
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal

end

end PathLaws.DL.DVAiryTopCellModulusCore
