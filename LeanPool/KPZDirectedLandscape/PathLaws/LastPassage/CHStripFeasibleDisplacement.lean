/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripFeasibleGeometry

/-!
The literal pointwise-clearance graph in Corwin–Hammond Lemma 5.10 is
measurable for the completed split bridge law. The author approved this
scope on 2026-12-15. The measurable uniform-margin event supplies the
Borel representative for the same conditioned joint law. Actual heights
and their exact preimage under the centered translation retain their
approved convention.
-/

@[expose] public section
open Set
namespace PathLaws.DL.CHResidual

open MeasureTheory ProbabilityTheory PathLaws.BrownianBridgeGibbs
open scoped NNReal

/-- The two closed strips tested in Corwin–Hammond Lemma 5.10 on the translated interval. -/
def stripTimes (T : ℝ) : Set (Interval T) :=
  {t | (t : ℝ) ≤ 1 ∨ T - 1 ≤ (t : ℝ)}

/-- The physical left cut, at elapsed time one in Corwin–Hammond Lemma 5.10. -/
def leftCut {T : ℝ} (h : 1 ≤ T) : Interval T := ⟨1, zero_le_one, h⟩

/-- The observed pieces in Corwin–Hammond Lemma 5.10 and Lemma 2.8 subtract the
chords to and from the actual height at the left cut, as in
`ch_brownian_bridge_vector_split_law`. -/
noncomputable def leftCutPieces {T : ℝ≥0} (h : (1 : ℝ≥0) < T)
    (x y : ℝ) (p : C(Interval T, ℝ)) : Pieces T (show (1 : ℝ) < T from h).le := by
  let z := p (leftCut (show (1 : ℝ) < T from h).le)
  refine ⟨((show C(LeftInterval, ℝ) from prefixPath h.le p) -
    brownianBridgePath zero_lt_one x z (ContinuousMap.const NNReal 0),
    (show C(RightInterval T, ℝ) from bridgeSuffix (c := 1) p) -
    brownianBridgePath (s := (1 : ℝ)) (t := (T : ℝ))
      h z y (ContinuousMap.const NNReal 0)), ?_, ?_⟩
  · rw [ContinuousMap.sub_apply, brownianBridgePath_end]
    exact sub_self z
  · let h₁ : (1 : ℝ) < T := h
    change z - brownianBridgePath h₁ z y (ContinuousMap.const NNReal 0)
      ⟨1, le_rfl, h₁.le⟩ = 0
    rw [brownianBridgePath_start h₁ z y (ContinuousMap.const NNReal 0) rfl, sub_self]

/-- The actual trial row in Corwin–Hammond Lemma 5.10 adds the two endpoint
weights and the common tent weight to the glued observed residual. -/
noncomputable def leftCutRow {T : ℝ} (h : 1 < T) (x y : ℝ)
    (p : Pieces T h.le) (z : ℝ) : C(Interval T, ℝ) :=
  glue T h.le p + ⟨fun t =>
    max (1 - (t : ℝ)) 0 * x + max (((t : ℝ) - 1) / (T - 1)) 0 * y +
      min (t : ℝ) ((T - (t : ℝ)) / (T - 1)) * z, by fun_prop⟩

/-- Reconstruction at the observed height uses the two chord subtractions of
`ch_brownian_bridge_vector_split_law` and the gluing of Corwin–Hammond Lemma 5.10. -/
theorem leftCutRow_pieces {T : ℝ≥0} (h : (1 : ℝ≥0) < T) (x y : ℝ)
    (p : C(Interval T, ℝ)) :
    let h₁ : (1 : ℝ) < T := h
    leftCutRow h₁ x y (leftCutPieces h x y p) (p (leftCut h₁.le)) = p := by
  intro h₁
  have hd : 0 < (T : ℝ) - 1 := sub_pos.mpr h
  have hT : (0 : ℝ) < T := zero_lt_one.trans h
  ext t
  let z := p (leftCut h₁.le)
  change glue T h₁.le (leftCutPieces h x y p) t + (_ * x + _ * y + _ * z) = p t
  rcases le_total (t : ℝ) 1 with ht | ht
  · -- On the left cell the added chord has weights 1 - t and t.
    have hg := glue_apply T h₁.le (leftCutPieces h x y p) false ⟨t, ht⟩
    change _ = p t - (0 - ((t : ℝ) - 0) / (1 - 0) * 0 + x +
      ((t : ℝ) - 0) / (1 - 0) * (z - x)) at hg
    have hl : (t : ℝ) ≤ (T - (t : ℝ)) / (T - 1) :=
      (le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg hT.le (sub_nonneg.mpr ht)])
    rw [hg, max_eq_left (sub_nonneg.mpr ht),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le), min_eq_left hl]
    ring
  · -- On the right cell the chord has weights (T - t)/(T - 1) and (t - 1)/(T - 1).
    have hg := glue_apply T h₁.le (leftCutPieces h x y p) true ⟨t, ht⟩
    change _ = p t - (0 - ((t : ℝ) - 1) / (T - 1) * 0 + z +
      ((t : ℝ) - 1) / (T - 1) * (y - z)) at hg
    have hr : (T - (t : ℝ)) / (T - 1) ≤ (t : ℝ) :=
      (div_le_iff₀ hd).mpr (by nlinarith [mul_nonneg hT.le (sub_nonneg.mpr ht)])
    rw [hg, max_eq_right (sub_nonpos.mpr ht),
      max_eq_left (div_nonneg (sub_nonneg.mpr ht) hd.le), min_eq_right hr]
    field_simp
    ring

/-- The Borel representative of the actual-height graph at the left cut of
Corwin–Hammond Lemma 5.10 uses one positive bottom margin on both strips,
as in `ch_bridge_product_measurable_wall_conditioning`. -/
def leftCutGraph {n : ℕ} {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ)
    (f : Interval T → ℝ) : Set ((Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ)) :=
  {q | (∀ t ∈ stripTimes T, StrictAnti (fun i => leftCutRow h (x i) (y i) (q.1 i) (q.2 i) t)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ stripTimes T,
      f t + δ ≤ leftCutRow h (x (Fin.last n)) (y (Fin.last n)) (q.1 (Fin.last n)) (q.2 (Fin.last n))
        t}

/-- The literal feasible-height graph from the pointwise strip tests in
Corwin–Hammond Lemma 5.10. -/
def leftCutLiteralGraph {n : ℕ} {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ)
    (f : Interval T → ℝ) : Set ((Fin (n + 1) → Pieces T h.le) × (Fin (n + 1) → ℝ)) :=
  {q | (∀ t ∈ stripTimes T, StrictAnti (fun i => leftCutRow h (x i) (y i) (q.1 i) (q.2 i) t)) ∧
    ∀ t ∈ stripTimes T,
      f t < leftCutRow h (x (Fin.last n)) (y (Fin.last n)) (q.1 (Fin.last n)) (q.2 (Fin.last n)) t}

private theorem leftCut_chamber_at_cut {n : ℕ} {T : ℝ} (h : 1 < T)
    (x y z : Fin (n + 1) → ℝ) (p : Fin (n + 1) → Pieces T h.le)
    (ho : ∀ t ∈ stripTimes T, StrictAnti (fun i => leftCutRow h (x i) (y i) (p i) (z i) t)) :
    StrictAnti z := by
  have hs : leftCut h.le ∈ stripTimes T := Or.inl le_rfl
  have hc (i : Fin (n + 1)) : leftCutRow h (x i) (y i) (p i) (z i) (leftCut h.le) = z i := by
    simp [leftCutRow, leftCut, glue_midpoint, div_self (sub_pos.mpr h).ne']
  simpa only [hc] using ho _ hs

private theorem leftCut_displace_rows {n : ℕ} {T : ℝ} (h : 1 < T)
    (x y z d : Fin (n + 1) → ℝ) (p : Fin (n + 1) → Pieces T h.le)
    (hdec : Antitone d) (hnonneg : ∀ i, 0 ≤ d i)
    (ho : ∀ t ∈ stripTimes T, StrictAnti (fun i => leftCutRow h (x i) (y i) (p i) (z i) t)) :
    (∀ t ∈ stripTimes T, StrictAnti (fun i => leftCutRow h (x i) (y i) (p i) ((z + d) i) t)) ∧
      ∀ i t, leftCutRow h (x i) (y i) (p i) (z i) t ≤
        leftCutRow h (x i) (y i) (p i) ((z + d) i) t := by
  let w (t : Interval T) := min (t : ℝ) ((T - (t : ℝ)) / (T - 1))
  have hw (t : Interval T) : 0 ≤ w t :=
    le_min t.2.1 (div_nonneg (sub_nonneg.mpr t.2.2) (sub_pos.mpr h).le)
  have hadd (i : Fin (n + 1)) (t : Interval T) :
      leftCutRow h (x i) (y i) (p i) ((z + d) i) t =
        leftCutRow h (x i) (y i) (p i) (z i) t + w t * d i := by
    simp only [leftCutRow, ContinuousMap.add_apply, ContinuousMap.coe_mk, Pi.add_apply, w]
    ring
  constructor
  · intro t ht i j hij
    dsimp only
    rw [hadd, hadd]
    exact add_lt_add_of_lt_of_le (ho t ht hij) (mul_le_mul_of_nonneg_left (hdec hij.le) (hw t))
  · intro i t
    rw [hadd]
    exact le_add_of_nonneg_right (mul_nonneg (hw t) (hnonneg i))

/-- The actual-height sections of the Borel representative are decreasing and
stable under Definition 5.11 displacements. Equation (43) gives the translated
preimage in centered coordinates. -/
theorem leftCutGraph_sections {n : ℕ} {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ)
    (f : Interval T → ℝ) (p : Fin (n + 1) → Pieces T h.le) :
    let a : Fin (n + 1) → ℝ := fun i => x i + (y i - x i) / T
    let Q := {z | (p, z) ∈ leftCutGraph h x y f}
    (∀ z ∈ Q, StrictAnti z) ∧
      (∀ z ∈ Q, ∀ d, Antitone d → (∀ i, 0 ≤ d i) → z + d ∈ Q) ∧
      {N | (p, fun i => a i + N i) ∈ leftCutGraph h x y f} =
        (fun N : Fin (n + 1) → ℝ => a + N) ⁻¹' Q := by
  refine ⟨fun z hz => leftCut_chamber_at_cut h x y z p hz.1, ?_, rfl⟩
  intro z hz d hdec hnonneg
  obtain ⟨horder, hraise⟩ := leftCut_displace_rows h x y z d p hdec hnonneg hz.1
  obtain ⟨δ, hδ, hmargin⟩ := hz.2
  exact ⟨horder, δ, hδ, fun t ht => (hmargin t ht).trans (hraise _ _)⟩

/-- The literal feasible sections in Corwin–Hammond Lemma 5.10 lie in the
actual-height chamber. The common nonnegative tent preserves pointwise strict
clearance under every Definition 5.11 displacement. Equation (43) translates
the entire section into centered coordinates. -/
theorem leftCutLiteralGraph_sections {n : ℕ} {T : ℝ} (h : 1 < T) (x y : Fin (n + 1) → ℝ)
    (f : Interval T → ℝ) (p : Fin (n + 1) → Pieces T h.le) :
    let a : Fin (n + 1) → ℝ := fun i => x i + (y i - x i) / T
    let Q := {z | (p, z) ∈ leftCutLiteralGraph h x y f}
    (∀ z ∈ Q, StrictAnti z) ∧
      (∀ z ∈ Q, ∀ d, StrictAnti d → (∀ i, 0 < d i) → z + d ∈ Q) ∧
      {N | (p, fun i => a i + N i) ∈ leftCutLiteralGraph h x y f} =
        (fun N : Fin (n + 1) → ℝ => a + N) ⁻¹' Q := by
  refine ⟨fun z hz => leftCut_chamber_at_cut h x y z p hz.1, ?_, rfl⟩
  intro z hz d hdec hpos
  obtain ⟨horder, hraise⟩ := leftCut_displace_rows h x y z d p hdec.antitone
    (fun i => (hpos i).le) hz.1
  exact ⟨horder, fun t ht => (hz.2 t ht).trans_le (hraise _ _)⟩

private theorem strictMono_rev_iff {n : ℕ} (v : Fin (n + 1) → ℝ) :
    StrictMono (fun i : Fin (n + 1) => v i.rev) ↔ StrictAnti v := by
  rw [← adjacent_order_iff_reversed_strictMono, Fin.strictAnti_iff_succ_lt]

/-- At the physical left cut of Corwin–Hammond Lemma 5.10, condition the literal
strict strip event on the actual bridge product for a floor bounded above by a
continuous majorant strictly below the bottom endpoints. Apply
`ch_bridge_product_measurable_wall_conditioning`, then transport the law to the
observed pieces and actual heights using `ch_brownian_bridge_vector_split_law`.
The uniform-margin graph is Borel in those coordinates. The literal graph
is measurable in the completion of the same law by measurable reconstruction. -/
theorem left_cut_measurable_floor {n : ℕ} {T : ℝ≥0} (hT : 2 < (T : ℝ))
    (x y : Fin (n + 1) → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (f : Interval T → ℝ) (g : C(Interval T, ℝ)) (hfg : ∀ t, f t ≤ g t)
    (hxg : g ⟨0, le_rfl, T.coe_nonneg⟩ < x (Fin.last n))
    (hyg : g ⟨T, T.coe_nonneg, le_rfl⟩ < y (Fin.last n)) :
    let h : (1 : ℝ≥0) < T := (show (1 : ℝ) < 2 by norm_num).trans hT
    let h₁ : (1 : ℝ) < T := h
    let h₀ : (0 : ℝ) < T := zero_lt_one.trans h
    let μ := Measure.pi fun i => (brownianBridgeLaw h₀ (x i.rev) (y i.rev)
      standardWienerPathLaw : Measure C(Interval T, ℝ))
    let A := {p : Fin (n + 1) → C(Interval T, ℝ) |
      (∀ t ∈ stripTimes T, StrictMono (fun i => p i t)) ∧ ∀ t ∈ stripTimes T, f t < p 0 t}
    let B := {p : Fin (n + 1) → C(Interval T, ℝ) |
      (∀ t ∈ stripTimes T, StrictMono (fun i => p i t)) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ stripTimes T, f t + δ ≤ p 0 t}
    let obs := fun (p : Fin (n + 1) → C(Interval T, ℝ)) i => leftCutPieces h (x i) (y i) (p i.rev)
    let raw := fun q : (Fin (n + 1) → Pieces T h₁.le) × (Fin (n + 1) → ℝ) =>
      (fun i => (q.1 i).1, q.2)
    let F := fun p => raw (obs p, fun i => p i.rev (leftCut h₁.le))
    let G := raw '' leftCutGraph h₁ x y f
    let G₀ := raw '' leftCutLiteralGraph h₁ x y f
    let μ₁ := (brownianBridgeLaw zero_lt_one 0 0 standardWienerPathLaw : Measure C(LeftInterval, ℝ))
    let μ₂ := (brownianBridgeLaw (s := (1 : ℝ)) (t := (T : ℝ)) h 0 0
      standardWienerPathLaw : Measure C(RightInterval T, ℝ))
    let v := Real.toNNReal (((T : ℝ) - 1) / T)
    let ν := (Measure.pi fun _ : Fin (n + 1) => μ₁.prod μ₂).prod
      (Measure.pi fun i => gaussianReal (x i + (y i - x i) / T) v)
    0 < v ∧ 0 < μ A ∧ cond μ A = cond μ B ∧ MeasurableSet (leftCutGraph h₁ x y f) ∧
      MeasurableSet G ∧
      μ.map F = ν ∧ (cond μ A).map F = cond ν G ∧ NullMeasurableSet G₀ ν := by
  intro h h₁ h₀ μ A B obs raw F G G₀ μ₁ μ₂ v ν
  have hS : IsCompact (stripTimes T) :=
    ((isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)).isCompact
  -- Compare the two conditionings on the very same product with physical endpoints.
  obtain ⟨hB, hA, _, hApos, hcond⟩ := ch_bridge_product_measurable_wall_conditioning T h₀ n
    (fun i => x i.rev) (fun i => y i.rev) ((strictMono_rev_iff x).2 hx)
    ((strictMono_rev_iff y).2 hy) _ hS f g hfg (by simpa only [Fin.rev_zero] using hxg)
    (by simpa only [Fin.rev_zero] using hyg)
  let R := fun q : (Fin (n + 1) → Pieces T h₁.le) × (Fin (n + 1) → ℝ) =>
    fun i : Fin (n + 1) => leftCutRow h₁ (x i.rev) (y i.rev) (q.1 i.rev) (q.2 i.rev)
  -- Reconstruct the paths measurably, in the increasing order of the product event.
  have hmR : Measurable R := by
    apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hm : Measurable (fun q : (Fin (n + 1) → Pieces T h₁.le) × (Fin (n + 1) → ℝ) =>
        glue T h₁.le (q.1 i.rev) t) :=
      (ContinuousMap.measurable_eval t).comp ((measurable_glue T h₁.le).comp
        ((measurable_pi_apply i.rev).comp measurable_fst))
    exact hm.add (measurable_const.add (measurable_const.mul
      ((measurable_pi_apply i.rev).comp measurable_snd)))
  have hgraph : leftCutGraph h₁ x y f = R ⁻¹' B := by
    ext q
    change q ∈ leftCutGraph h₁ x y f ↔ R q ∈ B
    have horder (t : Interval T) := strictMono_rev_iff
      (fun i => leftCutRow h₁ (x i) (y i) (q.1 i) (q.2 i) t)
    simp only [leftCutGraph, B, R, mem_ofPred_eq, horder, Fin.rev_zero]
  have hgraphMeas : MeasurableSet (leftCutGraph h₁ x y f) :=
    hgraph.symm ▸ hB.preimage hmR
  -- Forgetting the cut compatibility proofs embeds the graph in the raw split coordinates.
  have he : MeasurableEmbedding raw := by
    change MeasurableEmbedding (Prod.map (fun p : Fin (n + 1) → Pieces T h₁.le => fun i => (p i).1)
      id)
    refine MeasurableEmbedding.prodMap ?_ MeasurableEmbedding.id
    let S : Set (C(LeftInterval, ℝ) × C(RightInterval T, ℝ)) :=
      {p | p.1 ⟨1, ⟨by norm_num, le_rfl⟩⟩ = 0 ∧ p.2 ⟨1, ⟨le_rfl, h₁.le⟩⟩ = 0}
    have hS : MeasurableSet S :=
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_fst)
        measurable_const).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd)
          measurable_const)
    have hpieces : MeasurableSet {p : Fin (n + 1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ) |
        ∀ i, p i ∈ S} := MeasurableSet.univ_pi' fun _ => hS
    exact (MeasurableEmbedding.subtype_coe hpieces).comp
      MeasurableEquiv.subtypePiEquivPi.symm.measurableEmbedding
  have hG : MeasurableSet G := he.measurableSet_image.mpr hgraphMeas
  -- Rank reversal transports the physical product to the source product with endpoints x and y.
  let rev := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => C(Interval T, ℝ)) Fin.revPerm
  have hrev (p : Fin (n + 1) → C(Interval T, ℝ)) (i : Fin (n + 1)) : rev p i = p i.rev := by
    simpa only [Fin.revPerm_apply, Fin.rev_rev] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => C(Interval T, ℝ))
        Fin.revPerm p i.rev)
  let split := fun (p : Fin (n + 1) → C(Interval T, ℝ)) =>
    (fun i => (leftCutPieces h (x i) (y i) (p i)).1, fun i => p i (leftCut h₁.le))
  have hsplit : Measurable split := by
    refine (Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
    have hz := ContinuousMap.measurable_eval (Y := ℝ) (leftCut (T := T) h₁.le)
    have hl : Measurable (fun p : C(Interval T, ℝ) => brownianBridgePath zero_lt_one
        (x i) (p (leftCut h₁.le)) (ContinuousMap.const NNReal 0)) :=
      (continuous_brownianBridgePath_joint_provider (s := (0 : ℝ)) (t := (1 : ℝ))
        zero_lt_one).measurable.comp ((measurable_const.prodMk hz).prodMk measurable_const)
    have hr : Measurable (fun p : C(Interval T, ℝ) => brownianBridgePath h₁
        (p (leftCut h₁.le)) (y i) (ContinuousMap.const NNReal 0)) :=
      (continuous_brownianBridgePath_joint_provider h₁).measurable.comp
        ((hz.prodMk measurable_const).prodMk measurable_const)
    exact (((measurable_prefixPath h.le).sub hl).prodMk
      ((measurable_bridgeSuffix (T := T) (c := 1)).sub hr)).comp (measurable_pi_apply i)
  have hF : F = split ∘ rev := by
    funext p
    simp only [F, obs, raw, split, Function.comp_apply, hrev]
  -- The split law gives exactly the two independent residuals and the Gaussian height product.
  have hlaw : μ.map F = ν := by
    rw [hF, ← Measure.map_map hsplit rev.measurable]
    rw [show μ.map rev = _ from Measure.pi_map_piCongrLeft Fin.revPerm (fun i : Fin (n + 1) =>
      (brownianBridgeLaw h₀ (x i) (y i) standardWienerPathLaw : Measure C(Interval T, ℝ)))]
    simpa only [split, leftCutPieces, leftCut, ν, μ₁, μ₂, v, NNReal.coe_one, one_mul,
      one_div_mul_eq_div] using! ch_brownian_bridge_vector_split_law h₀
        (s := 1) (by norm_num) h x y
  have hrec (p) : R (obs p, fun i => p i.rev (leftCut h₁.le)) = p := by
    funext i
    simpa only [R, obs, Fin.rev_rev] using leftCutRow_pieces h (x i.rev) (y i.rev) (p i)
  have hFmeas : Measurable F := hF ▸ hsplit.comp rev.measurable
  -- The Borel graph induces the same conditioned law as the literal path event.
  have hpre : F ⁻¹' G = B := by
    ext p
    change (obs p, fun i => p i.rev (leftCut h₁.le)) ∈ raw ⁻¹' (raw '' leftCutGraph h₁ x y f) ↔ p ∈
      B
    rw [he.injective.preimage_image, hgraph, mem_preimage, hrec p]
  have hconditioned : (cond μ A).map F = cond ν G := by
    calc
      (cond μ A).map F = (cond μ B).map F := congrArg (Measure.map F) hcond
      _ = cond ν G := by rw [← hpre, map_cond_preimage μ F hFmeas G hG, hlaw]
  refine ⟨Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr h₁) h₀), hApos, hcond, hgraphMeas, hG,
    hlaw, hconditioned, ?_⟩
  -- Reconstruct the original paths and transfer measurability of the literal event.
  obtain ⟨R', hRm, hR⟩ := he.exists_measurable_extend hmR (fun _ => ⟨0⟩)
  have hRlaw : ν.map R' = μ := by
    rw [← hlaw, Measure.map_map hRm hFmeas]
    have hid : R' ∘ F = id := by
      funext p
      change R' (raw (obs p, fun i => p i.rev (leftCut h₁.le))) = p
      exact (congrFun hR _).trans (hrec p)
    rw [hid, Measure.map_id]
  have hLiteralPre : raw ⁻¹' G₀ = R ⁻¹' A := by
    ext q
    change q ∈ raw ⁻¹' (raw '' leftCutLiteralGraph h₁ x y f) ↔ R q ∈ A
    rw [he.injective.preimage_image]
    have horder (t : Interval T) := strictMono_rev_iff
      (fun i => leftCutRow h₁ (x i) (y i) (q.1 i) (q.2 i) t)
    simp only [A, R, leftCutLiteralGraph, mem_ofPred_eq, horder, Fin.rev_zero]
  obtain ⟨B₀, hB₀, hAB₀⟩ := hA
  refine ⟨R' ⁻¹' B₀, hB₀.preimage hRm, ?_⟩
  have hq : ∀ᵐ q ∂ν, q ∈ range raw := by
    rw [← hlaw, ae_map_iff hFmeas.aemeasurable (show MeasurableSet {q | q ∈ range raw} from
      he.measurableSet_range)]
    exact Filter.Eventually.of_forall fun p => ⟨_, rfl⟩
  have hagree : ∀ᵐ q ∂ν, R' q ∈ A ↔ R' q ∈ B₀ := by
    apply ae_of_ae_map (μ := ν) (p := fun p => p ∈ A ↔ p ∈ B₀) hRm.aemeasurable
    rw [hRlaw]
    exact hAB₀
  filter_upwards [hq, hagree] with q hq hq'
  obtain ⟨q₀, rfl⟩ := hq
  change raw q₀ ∈ G₀ ↔ R' (raw q₀) ∈ B₀
  rw [← mem_preimage, hLiteralPre, mem_preimage, ← congrFun hR q₀]
  exact hq'

/-- The normalized section tests of the literal graph are measurable in the
completed observation law. -/
theorem literal_section_kernel_aemeasurable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : NullMeasurableSet G (μ.prod ν))
    {E : Set X} (hE : MeasurableSet E) :
    AEMeasurable (fun ω => cond ν (Prod.mk ω ⁻¹' G) E) μ := by
  obtain ⟨B, hB, hGB⟩ := hG
  have hsection : Measurable (fun ω => cond ν (Prod.mk ω ⁻¹' B) E) := by
    simp only [cond_apply' hE]
    have hMass := measurable_measure_prodMk_left (ν := ν) hB
    have hInter := measurable_measure_prodMk_left (ν := ν) (hB.inter (measurable_snd hE))
    exact hMass.inv.mul hInter
  apply hsection.aemeasurable.congr
  filter_upwards [Measure.ae_ae_of_ae_prod hGB] with ω hω
  have hEq : Prod.mk ω ⁻¹' G =ᵐ[ν] Prod.mk ω ⁻¹' B := hω
  simp only [cond_apply' hE]
  rw [measure_congr hEq]
  congr 1
  exact measure_congr (by
    filter_upwards [hEq] with z hz
    simp only [mem_inter_iff, hz])

end PathLaws.DL.CHResidual
