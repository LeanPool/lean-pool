/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridJointLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactBoxPathGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridOverlapTail
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Brownian temporal grid limit overlaps -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace PathLaws.DL

/-- Pointwise almost-sure agreement on the exact intersections yields simultaneous
compatibility, by the countable-dense-set argument in DOV §11. -/
theorem ae_compatible_of_pointwise {ι : Type*} [Countable ι]
    (S : ι → Set (Fin 4 → ℝ))
    (μ : Measure (∀ i, C(S i, ℝ)))
    (h : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      ∀ᵐ f ∂μ, f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∀ᵐ f ∂μ, PathLaws.Compatible S f := by
  classical
  -- Work on the intersection itself, so degenerate intersections are included.
  have hp (i j : ι) : ∀ᵐ f ∂μ, ∀ x : ↥(S i ∩ S j),
      f i ⟨x.val, x.property.1⟩ = f j ⟨x.val, x.property.2⟩ := by
    obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense (↥(S i ∩ S j))
    have hc : ∀ᵐ f ∂μ, ∀ x ∈ D,
        f i ⟨x.val, x.property.1⟩ = f j ⟨x.val, x.property.2⟩ :=
      (ae_ball_iff hD).2 (fun x _ => h i j x.val x.property.1 x.property.2)
    filter_upwards [hc] with f hf x
    -- The closed equalizer contains the dense set.
    exact closure_minimal
      (t := {y : ↥(S i ∩ S j) | f i ⟨y.val, y.property.1⟩ = f j ⟨y.val, y.property.2⟩})
      (fun y hy => hf y hy) (isClosed_eq
      ((f i).continuous.comp (continuous_subtypeVal.subtype_mk _))
      ((f j).continuous.comp (continuous_subtypeVal.subtype_mk _))) (hdense x)
  -- Countability of the index set gives one event for all pairs.
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (hp i))] with f hf
  intro i j x hi hj
  exact hf i j ⟨x, hi, hj⟩

/-- The open discrepancy events vanish in a weak limit when their prelimit
probabilities vanish, by `ProbabilityMeasure.le_liminf_measure_open_of_tendsto` (DOV §11). -/
theorem ae_eval_eq_of_tendsto {ι : Type*} [Countable ι]
    (S : ι → Set (Fin 4 → ℝ)) [∀ i, CompactSpace (S i)]
    (Q : ProbabilityMeasure (∀ i, C(S i, ℝ)))
    (Qn : ℕ → ProbabilityMeasure (∀ i, C(S i, ℝ)))
    (hQ : Tendsto Qn atTop (𝓝 Q)) (i j : ι)
    (x : Fin 4 → ℝ) (hi : x ∈ S i) (hj : x ∈ S j)
    (hvanish : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (Qn n : Measure (∀ i, C(S i, ℝ)))
        {f | ε < |f i ⟨x, hi⟩ - f j ⟨x, hj⟩|}) atTop (𝓝 0)) :
    ∀ᵐ f ∂(Q : Measure (∀ i, C(S i, ℝ))), f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := by
  classical
  -- Each strict discrepancy event is open, so portmanteau makes it null.
  have hn (n : ℕ) : ∀ᵐ f ∂(Q : Measure (∀ i, C(S i, ℝ))),
      ¬ 1 / (n + 1 : ℝ) < |f i ⟨x, hi⟩ - f j ⟨x, hj⟩| := by
    let ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hopen : IsOpen {f : ∀ k, C(S k, ℝ) |
        ε < |f i ⟨x, hi⟩ - f j ⟨x, hj⟩|} :=
      isOpen_lt continuous_const (((continuous_eval_const (⟨x, hi⟩ : S i)).comp
        (continuous_apply i)).sub ((continuous_eval_const (⟨x, hj⟩ : S j)).comp
          (continuous_apply j))).abs
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hopen
    have hz := (hvanish ε hε).liminf_eq
    have hm : (Q : Measure (∀ k, C(S k, ℝ)))
        {f | ε < |f i ⟨x, hi⟩ - f j ⟨x, hj⟩|} = 0 := by
      apply le_antisymm _ (zero_le)
      simpa only [hz] using hle
    apply ae_iff.mpr
    simpa only [not_not] using hm
  -- The reciprocal thresholds detect every nonzero discrepancy.
  filter_upwards [ae_all_iff.2 hn] with f hf
  by_contra hne
  have hp : 0 < |f i ⟨x, hi⟩ - f j ⟨x, hj⟩| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
  exact hf n hn

section Brownian

variable {ι : Type*} [Countable ι]
variable (R a b c d : ι → ℝ)
variable (hR : ∀ i, 0 ≤ R i) (hab : ∀ i, a i ≤ b i)
  (hbc : ∀ i, b i < c i) (hcd : ∀ i, c i ≤ d i)

local notation "K" i => brownianPhysicalRectangle (R i) (a i) (b i) (c i) (d i)
local notation "start[" i "]" => brownianSequenceStart (R i) (a i) (b i) (c i) (d i)
  (hR i) (hab i) (hbc i) (hcd i)
local notation "radius[" i "]" => brownianSequenceRadius (R i) (a i) (b i) (c i) (d i)
  (hR i) (hab i) (hbc i) (hcd i)

local instance (i : ι) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

omit [Countable ι] in
/-- The two common-index coordinates satisfy the same-sample floor-mesh tail
bound of `brownian_floor_mesh_overlap_tail` once both thresholds are reached
(DOV §11). -/
theorem brownianJointField_overlap_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ k, IsTwoSidedBrownianReal (W k) μ) (hind : iIndepFun W μ)
    (i j : ι) (z : Fin 4 → ℝ) (hi : z ∈ K i) (hj : z ∈ K j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Fin 2 → ℝ, ∀ n : ℕ, start[i] ≤ n → start[j] ≤ n →
      μ.completion {ω | ε < |brownianJointField R a b c d hR hab hbc hcd W n ω i ⟨z, hi⟩ -
        brownianJointField R a b c d hR hab hbc hcd W n ω j ⟨z, hj⟩|} ≤
      ENNReal.ofReal (A 0 / (n : ℝ)) / ENNReal.ofReal ((ε/2)^6) +
        ENNReal.ofReal (A 1 / (n : ℝ)) / ENNReal.ofReal ((ε/2)^6) := by
  classical
  -- Choose both radius-dependent constants before the original mesh index.
  let p : Fin 2 → ι := ![i, j]
  let B : Fin 2 → ℝ := fun k => radius[p k]
  have hB : ∀ k, 0 < B k := fun k => (brownianSequenceRadius_spec _ _ _ _ _
    (hR (p k)) (hab (p k)) (hbc (p k)) (hcd (p k))).1
  obtain ⟨A, _, htail⟩ := brownian_floor_mesh_overlap_tail B hB
  refine ⟨A, ?_⟩
  intro n hni hnj
  have hn : ∀ k, start[p k] ≤ n := by
    intro k
    fin_cases k <;> assumption
  let m : Fin 2 → ℕ := fun k => n - start[p k]
  have hindex (k : Fin 2) : brownianSequenceIndex (R (p k)) (a (p k))
      (b (p k)) (c (p k)) (d (p k)) (hR (p k)) (hab (p k)) (hbc (p k))
      (hcd (p k)) (m k) = (n : ℝ) :=
    brownianJointIndex_eq R a b c d hR hab hbc hcd (p k) n (hn k)
  -- Transport each entire guard package at its own local mesh scale.
  have htransport (k : Fin 2) (v : ℝ)
      (hv : brownianSequenceIndex (R (p k)) (a (p k)) (b (p k)) (c (p k))
        (d (p k)) (hR (p k)) (hab (p k)) (hbc (p k)) (hcd (p k)) (m k) = v) :
      1 ≤ v ∧
      (∀ q : Fin ((⌊v * b (p k)⌋ - ⌊v * a (p k)⌋).toNat + 2),
        -B k ≤ (⌊v * a (p k)⌋ : ℝ) / v + (q.val : ℝ) / v ∧
        (⌊v * a (p k)⌋ : ℝ) / v + (q.val : ℝ) / v ≤ B k) ∧
      (∀ q : Fin ((⌊v * d (p k)⌋ - ⌊v * c (p k)⌋).toNat + 2),
        -B k ≤ (⌊v * c (p k)⌋ : ℝ) / v + (q.val : ℝ) / v ∧
        (⌊v * c (p k)⌋ : ℝ) / v + (q.val : ℝ) / v ≤ B k) ∧
      (∀ q : Fin ((⌊v * b (p k)⌋ - ⌊v * a (p k)⌋).toNat + 2),
       ∀ r : Fin ((⌊v * d (p k)⌋ - ⌊v * c (p k)⌋).toNat + 2),
        1 / B k ≤ ((⌊v * c (p k)⌋ : ℝ) / v + (r.val : ℝ) / v) -
          ((⌊v * a (p k)⌋ : ℝ) / v + (q.val : ℝ) / v) ∧
        ((⌊v * c (p k)⌋ : ℝ) / v + (r.val : ℝ) / v) -
          ((⌊v * a (p k)⌋ : ℝ) / v + (q.val : ℝ) / v) ≤ 2 * B k) ∧
      2 * v ^ (-(1 : ℝ) / 3) * (2 * B k + 1) ≤ 1 / (2 * B k) := by
    subst v
    exact brownianSequence_guards (R (p k)) (a (p k)) (b (p k)) (c (p k))
      (d (p k)) (hR (p k)) (hab (p k)) (hbc (p k)) (hcd (p k)) (m k)
  have hguards (k : Fin 2) := htransport k (n : ℝ) (hindex k)
  -- Each physical coordinate lies in both meshes, including boundary points.
  have hcoords (k : Fin 2) : |z 0| ≤ B k ∧ |z 1| ≤ B k ∧
      z 2 ∈ Set.Icc (a (p k)) (b (p k)) ∧ z 3 ∈ Set.Icc (c (p k)) (d (p k)) := by
    have hz : z ∈ K (p k) := by fin_cases k <;> assumption
    change (∀ q : Fin 4, ![-R (p k), -R (p k), a (p k), c (p k)] q ≤ z q) ∧
      (∀ q : Fin 4, z q ≤ ![R (p k), R (p k), b (p k), d (p k)] q) at hz
    have h0 := And.intro (hz.1 0) (hz.2 0)
    have h1 := And.intro (hz.1 1) (hz.2 1)
    have h2 := And.intro (hz.1 2) (hz.2 2)
    have h3 := And.intro (hz.1 3) (hz.2 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2 h3
    have hRB := (brownianSequenceRadius_spec _ _ _ _ _ (hR (p k)) (hab (p k))
      (hbc (p k)) (hcd (p k))).2
    exact ⟨abs_le.mpr ⟨by dsimp [B]; linarith [h0.1], by dsimp [B]; linarith [h0.2]⟩,
      abs_le.mpr ⟨by dsimp [B]; linarith [h1.1], by dsimp [B]; linarith [h1.2]⟩, h2, h3⟩
  -- Feed the transported guards and shared point to the same-sample tail bound.
  have hN : 1 ≤ (n : ℝ) := (hguards 0).1
  have hs : ∀ k, 2 * (n : ℝ) ^ (-(1 : ℝ)/3) * (2 * B k + 1) ≤ 1/(2*B k) :=
    fun k => (hguards k).2.2.2.2
  have htbound := fun k q => abs_le.mpr ((hguards k).2.1 q)
  have hsbound := fun k q => abs_le.mpr ((hguards k).2.2.1 q)
  have hgap := fun k q r => ((hguards k).2.2.2.1 q r).1
  have hupper := fun k q r => ((hguards k).2.2.2.1 q r).2
  have ht := htail (n : ℝ) hN (a ∘ p) (b ∘ p) (c ∘ p) (d ∘ p)
    (fun k => hab (p k)) (fun k => hcd (p k)) hs htbound hsbound hgap hupper
    μ W hW hind (z 0) (z 1) (z 2) (z 3)
    (fun k => (hcoords k).1) (fun k => (hcoords k).2.1)
    (fun k => (hcoords k).2.2.1) (fun k => (hcoords k).2.2.2) ε hε
  -- The inclusion and the two guarded branches evaluate the same mesh fields.
  convert ht using 1
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [brownianJointField_eq R a b c d hR hab hbc hcd W i n hni ω,
    brownianJointField_eq R a b c d hR hab hbc hcd W j n hnj ω]
  apply iff_of_eq
  congr 3
  · generalize hv : (n : ℝ) = v at *
    have he := hindex 0
    clear hv
    subst v
    rfl
  · generalize hv : (n : ℝ) = v at *
    have he := hindex 1
    clear hv
    subst v
    rfl

/-- Any weak subsequential limit of the actual common-index Brownian joint
laws is almost surely compatible on the physical overlaps (DOV §11), by
`brownian_floor_mesh_overlap_tail` and the open-set portmanteau theorem. -/
theorem brownianJointLaw_limit_ae_compatible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ k, IsTwoSidedBrownianReal (W k) μ) (hind : iIndepFun W μ)
    (Q : ProbabilityMeasure (∀ i, C(K i, ℝ))) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hQ : Tendsto (fun n => brownianJointLaw R a b c d hR hab hbc hcd μ W hW (φ n))
      atTop (𝓝 Q)) :
    ∀ᵐ f ∂(Q : Measure (∀ i, C(K i, ℝ))), PathLaws.Compatible (fun i => K i) f := by
  classical
  apply ae_compatible_of_pointwise
  intro i j z hi hj
  apply ae_eval_eq_of_tendsto (fun i => K i) Q
    (fun n => brownianJointLaw R a b c d hR hab hbc hcd μ W hW (φ n)) hQ i j z hi hj
  intro ε hε
  -- Select the two mesh-tail constants independently of the common index.
  obtain ⟨A, htail⟩ := brownianJointField_overlap_tail R a b c d hR hab hbc hcd
    μ W hW hind i j z hi hj ε hε
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hreal : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφtop
  have hbound := (brownian_floor_mesh_overlap_tail_bound_tendsto (A 0) (A 1) ε hε).comp hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Filter.Eventually.of_forall (fun _ => zero_le)
  · -- Both thresholds are eventually reached along this same subsequence.
    filter_upwards [hφtop.eventually (eventually_ge_atTop start[i]),
      hφtop.eventually (eventually_ge_atTop start[j])] with n hni hnj
    have hopen : IsOpen {f : ∀ i, C(K i, ℝ) |
        ε < |f i ⟨z, hi⟩ - f j ⟨z, hj⟩|} :=
      isOpen_lt continuous_const (((continuous_eval_const (⟨z, hi⟩ : K i)).comp
        (continuous_apply i)).sub ((continuous_eval_const (⟨z, hj⟩ : K j)).comp
          (continuous_apply j))).abs
    -- The law is the pushforward of the actual common Brownian sample.
    change (μ.map (brownianJointField R a b c d hR hab hbc hcd W (φ n))) _ ≤ _
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_brownianJointField R a b c d hR hab hbc hcd μ W hW (φ n)) hopen.measurableSet]
    exact htail (φ n) hni hnj

/-- The weak limit gives probability one to the precise compatibility set, by
`brownianJointLaw_limit_ae_compatible` (DOV §11). -/
theorem brownianJointLaw_limit_compatible_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ k, IsTwoSidedBrownianReal (W k) μ) (hind : iIndepFun W μ)
    (Q : ProbabilityMeasure (∀ i, C(K i, ℝ))) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hQ : Tendsto (fun n => brownianJointLaw R a b c d hR hab hbc hcd μ W hW (φ n))
      atTop (𝓝 Q)) :
    (Q : Measure (∀ i, C(K i, ℝ))) {f | PathLaws.Compatible (fun i => K i) f} = 1 := by
  -- Convert the a.e. statement using measurability of the closed compatibility set.
  simpa only [measure_univ] using (ae_iff_measure_eq (PathLaws.isClosed_compatible (fun i
    => K i)).measurableSet.nullMeasurableSet).mp
    (brownianJointLaw_limit_ae_compatible R a b c d hR hab hbc hcd μ W hW hind Q φ hφ hQ)

end Brownian

end PathLaws.DL
