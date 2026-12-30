/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicRealSlabLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicOffGridMetric
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicProjectiveFamily

/-! # Continuum landscape law from dyadic extension -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

private theorem decay_uniform_maximizers (g : C(X, ℝ))
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A)
    (t r s : ℝ) (htr : t < r) (hrs : r < s) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ), ∀ v : ℝ,
        continuumLandscapeSlab t r htr g (p.1, v) +
          continuumLandscapeSlab r s hrs g (v, p.2) ≤
        continuumLandscapeSlab t r htr g (p.1, w) +
          continuumLandscapeSlab r s hrs g (w, p.2) := by
  intro m
  let q := (continuumLandscapeSlab t r htr g, continuumLandscapeSlab r s hrs g)
  -- Bound the seam-zero score below uniformly on the endpoint square.
  let K : Set (ℝ × ℝ) := Set.Icc (-(m : ℝ)) m ×ˢ Set.Icc (-(m : ℝ)) m
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun p : ℝ × ℝ => q.1 (p.1, 0) + q.2 (0, p.2)) := by
    fun_prop
  obtain ⟨L, hL⟩ := hK.bddBelow_image hc.continuousOn
  obtain ⟨D, hD⟩ := hdecay m t s (L/2-1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max D 0)
  refine ⟨N, fun p hp => ?_⟩
  have hpK : p ∈ K := ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩
  have hl : L ≤ q.1 (p.1, 0) + q.2 (0, p.2) := hL ⟨p, hpK, rfl⟩
  -- DOV line 2888's attained dyadic composition is supplied here by the local
  -- Lean derivation: seam zero gives a uniform lower score on the endpoint box,
  -- the compact-window theorem attains a maximizer, and decay excludes distant seams.
  obtain ⟨w, hw, _, hmax⟩ :=
    airySheetCompactComposition_attains N (Nat.cast_nonneg N) q.1 q.2 p
  refine ⟨w, hw, fun v => ?_⟩
  by_cases hv : |v| ≤ N
  · exact hmax v (abs_le.mp hv)
  · have hvD : D ≤ |v| := (le_max_left D 0).trans (hN.le.trans (le_of_not_ge hv))
    have hleft := (hD p.1 v t r hp.1 hvD le_rfl (hrs.le) htr).1
    have hright := (hD p.2 v r s hp.2 hvD htr.le le_rfl hrs).2
    have hzero := hmax 0 (by simp)
    change g ⟨![p.1, v, t, r], htr⟩ + g ⟨![v, p.2, r, s], hrs⟩ ≤
      g ⟨![p.1, w, t, r], htr⟩ + g ⟨![w, p.2, r, s], hrs⟩
    change g ⟨![p.1, 0, t, r], htr⟩ + g ⟨![0, p.2, r, s], hrs⟩ ≤ g ⟨![p.1, w, t, r], htr⟩ + g ⟨![w,
      p.2, r, s], hrs⟩ at hzero
    change L ≤ g ⟨![p.1, 0, t, r], htr⟩ + g ⟨![0, p.2, r, s], hrs⟩ at hl
    linarith

private theorem measurable_slab (t s : ℝ) (h : t < s) :
    Measurable (continuumLandscapeSlab t s h) := by
  unfold continuumLandscapeSlab
  exact (ContinuousMap.continuous_precomp _).measurable

private theorem ae_composer (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I) :
    ∀ᵐ g ∂(P.map G).toMeasure, ∀ (t r s : DyadicClock)
      (htr : t.val < r.val) (hrs : r.val < s.val),
      airySheetRealSeamComposition (continuumLandscapeSlab t.val r.val htr g,
        continuumLandscapeSlab r.val s.val hrs g) =
        continuumLandscapeSlab t.val s.val (htr.trans hrs) g := by
  -- Intersect the measurable whole-sheet equalities over all dyadic clocks.
  let : Countable DyadicClock := countable_dyadicClock
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro s
  by_cases htr : t.val < r.val
  · by_cases hrs : r.val < s.val
    · have hm : MeasurableSet {g : C(X, ℝ) |
          airySheetRealSeamComposition (continuumLandscapeSlab t.val r.val htr g,
            continuumLandscapeSlab r.val s.val hrs g) =
            continuumLandscapeSlab t.val s.val (htr.trans hrs) g} :=
        measurableSet_eq_fun (measurable_airySheetRealSeamComposition.comp
          ((measurable_slab _ _ _).prodMk (measurable_slab _ _ _)))
          (measurable_slab _ _ _)
      have ha : ∀ᵐ g ∂(P.map G).toMeasure,
          airySheetRealSeamComposition (continuumLandscapeSlab t.val r.val htr g,
            continuumLandscapeSlab r.val s.val hrs g) =
            continuumLandscapeSlab t.val s.val (htr.trans hrs) g := by
        apply (ae_map_iff hG.aemeasurable hm).2
        -- DOV line 2888 supplies attained dyadic composition. The measurable
        -- countable equality is pushed through the extension, and agreement
        -- identifies its slabs with the source landscape.
        filter_upwards [hAgree, hP.2.2] with f hf hmetric
        rw [hf ⟨(t,r),htr⟩, hf ⟨(r,s),hrs⟩, hf ⟨(t,s),htr.trans hrs⟩]
        exact airySheetRealSeamComposition_eq_of_attained _ _
          (fun x y => hmetric t r s x y htr hrs)
      filter_upwards [ha] with g hg htr' hrs'
      exact hg
    · exact Filter.Eventually.of_forall (fun _ _ hrs' => (hrs hrs').elim)
  · exact Filter.Eventually.of_forall (fun _ htr' => (htr htr').elim)

/-- The accepted dyadic law and agreeing continuous extension give the real-time
law and compact control of maximizers, conditional on distant-seam decay. For
DOV line 2888, `ae_composer` transfers the measurable countable dyadic equality
through the extension, while `decay_uniform_maximizers` supplies attained dyadic
composition: seam zero gives a local compact window for a dyadic maximizer.
The supplied `hDecay` is the distant-seam consequence of DOV
`C:infty-blowup`. The later off-grid limit and compact-uniform bound on every
maximizing seam come from DOV Lemma 10.8, formalized by
`dyadic_metric_composition_to_real`; that accepted result uses the parent value. -/
theorem continuumLandscapeLaw_of_dyadicExtension
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I)
    (hDecay : ∀ᵐ g ∂(P.map G).toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ,
      ∀ (x z t u : ℝ), |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b →
      ∀ htu : t < u, g ⟨![x,z,t,u],htu⟩ ≤ A ∧ g ⟨![z,x,t,u],htu⟩ ≤ A) :
    IsContinuumLandscapeLaw σ (P.map G) ∧
    (∀ᵐ g ∂(P.map G).toMeasure, ∀ K : Set X, IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      (⟨![x,y,t,s], htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
      g ⟨![x,y,t,s], htr.trans hrs⟩ =
        g ⟨![x,z,t,r], htr⟩ + g ⟨![z,y,r,s], hrs⟩ → |z| ≤ B) := by
  have hmetric : ∀ᵐ g ∂(P.map G).toMeasure,
      (∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s), ∀ z : ℝ,
        g ⟨![x,z,t,r],htr⟩ + g ⟨![z,y,r,s],hrs⟩ ≤
          g ⟨![x,y,t,s],htr.trans hrs⟩) ∧
      (∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s), ∃ z : ℝ,
        g ⟨![x,y,t,s],htr.trans hrs⟩ =
          g ⟨![x,z,t,r],htr⟩ + g ⟨![z,y,r,s],hrs⟩) ∧
      (∀ K : Set X, IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
        ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
        (⟨![x,y,t,s],htr.trans hrs⟩ : X) ∈ K → ∀ z : ℝ,
        g ⟨![x,y,t,s],htr.trans hrs⟩ =
          g ⟨![x,z,t,r],htr⟩ + g ⟨![z,y,r,s],hrs⟩ → |z| ≤ B) := by
    filter_upwards [ae_composer σ P hP G hG hAgree, hDecay] with g hg hd
    -- Recover DOV line 2888's dyadic attained composition from the transferred
    -- measurable composer and local compact-window maximizer argument above.
    apply dyadic_metric_composition_to_real g _ hd
    intro x y t r s htr hrs hgrid
    obtain ⟨k, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hgrid
    let T : DyadicClock := ⟨t, ⟨k, a, ha⟩⟩
    let R : DyadicClock := ⟨r, ⟨k, b, hb⟩⟩
    let S : DyadicClock := ⟨s, ⟨k, c, hc⟩⟩
    let q := (continuumLandscapeSlab t r htr g, continuumLandscapeSlab r s hrs g)
    have hmax := decay_uniform_maximizers g hd t r s htr hrs
    -- The fixed-triple maximizer bound puts this pair in the stabilization domain.
    have hdomain : q ∈ airySheetCompositionDomain :=
      mem_airySheetCompositionDomain_of_maximizers q hmax
    obtain ⟨m, hm⟩ := exists_nat_gt (max |x| |y|)
    obtain ⟨N, hN⟩ := hmax m
    obtain ⟨w, _, hw⟩ := hN (x,y) ⟨(le_max_left _ _).trans hm.le,
      (le_max_right _ _).trans hm.le⟩
    have heq := hg T R S htr hrs
    have hvalue := airySheetMeasurableComposition_eq_of_maximizers q hmax (x,y) w hw
    rw [airySheetRealSeamComposition_eq_airySheetMeasurableComposition q hdomain] at heq
    have hparent : g ⟨![x,y,t,s],htr.trans hrs⟩ =
        g ⟨![x,w,t,r],htr⟩ + g ⟨![w,y,r,s],hrs⟩ := by
      have hv := congrArg (fun f : C(ℝ × ℝ, ℝ) => f (x,y)) heq
      exact hv.symm.trans hvalue
    exact ⟨fun z => by simpa [q, continuumLandscapeSlab, continuumMetricPoint, hparent] using hw z,
      ⟨w, hparent.le⟩⟩
  -- Accepted real-slab transfers give clauses I and II; DOV Lemma 10.8,
  -- through dyadic_metric_composition_to_real and its parent value, gives III.
  refine ⟨⟨continuumLandscapeSlab_map_of_dyadicLaw σ P hP G hG hAgree,
    continuumLandscapeSlabs_independent_of_dyadicLaw σ P hP G hG hAgree, ?_⟩, ?_⟩
  · filter_upwards [hmetric] with g hg
    intro x y t r s htr hrs
    exact ⟨hg.1 x y t r s htr hrs, by
      obtain ⟨z, hz⟩ := hg.2.1 x y t r s htr hrs
      exact ⟨z, hz.symm⟩⟩
  · filter_upwards [hmetric] with g hg
    exact hg.2.2

/-- The conditional existence above and accepted
`continuumLandscapeLawInterface_unique` give the unique law characterized by
DOV `D:directed-landscape`; existence is the preceding dyadic-extension
transfer theorem. -/
theorem continuumLandscapeLaw_existsUnique_of_dyadicExtension
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → C(X, ℝ)) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, ∀ I : DyadicInterval,
      continuumLandscapeSlab I.val.1.val I.val.2.val I.property (G f) = f I)
    (hDecay : ∀ᵐ g ∂(P.map G).toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ,
      ∀ (x z t u : ℝ), |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b →
      ∀ htu : t < u, g ⟨![x,z,t,u],htu⟩ ≤ A ∧ g ⟨![z,x,t,u],htu⟩ ≤ A) :
    ∃! R, IsContinuumLandscapeLaw σ R := by
  refine ⟨P.map G, (continuumLandscapeLaw_of_dyadicExtension σ P hP G hG hAgree hDecay).1, ?_⟩
  intro R hR
  exact continuumLandscapeLawInterface_unique σ R (P.map G) hR
    (continuumLandscapeLaw_of_dyadicExtension σ P hP G hG hAgree hDecay).1

end PathLaws.DL
