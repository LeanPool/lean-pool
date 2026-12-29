/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Attainment
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Marks.Late.BadEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Late.DiscardBounds
import LeanPool.FPPFluctuations.Curvature.Marks.Late.EncounterValue
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Prefixes
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Scales
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.ScaleBound
import LeanPool.FPPFluctuations.Curvature.Marks.Units.Bounds
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites

/-! Discarding the expected mass outside the retained time range (pl:4351–4357). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem late_card_endLayers (m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    (((Finset.range m).filter fun i => ((m - i : ℕ) : ℝ) < u).card : ℝ) ≤ 2 * u := by
  classical
  have hh : ((Finset.range m).filter fun i => ((m - i : ℕ) : ℝ) < u).card ≤ ⌈u⌉₊ := by
    rw [← Finset.card_range ⌈u⌉₊]
    apply Finset.card_le_card_of_injOn (fun i => m - i)
    · intro i hi
      have hu' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (Nat.cast_lt.mp (hu'.trans_le (Nat.le_ceil u)))
    · intro a ha b hb he
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      change m - a = m - b at he
      omega
  have hh' : (((Finset.range m).filter fun i => ((m - i : ℕ) : ℝ) < u).card : ℝ) ≤ ⌈u⌉₊ :=
    Nat.cast_le.mpr hh
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hu)
  linarith only [hh', h, hu]

private theorem late_far_count (S : Finset Site) (E : Finset (ℤ × ℤ)) (f : Site → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ o ∈ S, f o ≤ M)
    (hE : ∀ o ∈ S, f o ≠ 0 → ((o.1 : ℤ), o.2) ∈ E) :
    ∑ o ∈ S, f o ≤ M * (E.card : ℝ) := by
  classical
  let T := S.filter fun o => f o ≠ 0
  have hsub : T ⊆ S := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub (fun o ho hn => not_not.mp fun hf => hn (Finset.mem_filter.mpr ⟨ho,
    hf⟩))]
  have hcard : T.card ≤ E.card := Finset.card_le_card_of_injOn
    (fun o => ((o.1 : ℤ), o.2))
    (fun o ho => hE o (hsub ho) (Finset.mem_filter.mp ho).2)
    (fun a _ b _ he => Prod.ext (Int.natCast_inj.mp (congrArg Prod.fst he)) (congrArg (Prod.snd : ℤ
      × ℤ → ℤ) he))
  calc
    _ ≤ ∑ _o ∈ T, M := Finset.sum_le_sum fun o ho => h o (hsub ho)
    _ = M * (T.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hM

private theorem late_discard_integral (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (L d n₀ : ℕ) (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL)
    (n ε c CG Cb Cr : ℝ) (hn : 1 ≤ n) (hε : 0 ≤ ε) (hεc : ε ≤ c / 16) (hε' : ε ≤ 1 / 200)
    (hCG : 0 ≤ CG) (hCb : 0 ≤ Cb) (hCr : 0 ≤ Cr)
    (hmp : (pr.m : ℝ) ≤ 3 * n ^ 2)
    (hM : 1 + 4 * bL ^ 2 / d ≤ 9 * n ^ ε)
    (S : Finset Site) (hSall : ∀ o ∈ S, o.1 ∈ Finset.range pr.m)
    (G B' : Set RSample) (hG : MeasurableSet G) (hBm : MeasurableSet B')
    (hGprob : sampleLaw F Gᶜ ≤ ENNReal.ofReal (CG * n ^ (-(c + 4))))
    (hBprob' : sampleLaw F B' ≤ ENNReal.ofReal (Cb * n ^ (-c)))
    (hlex : ∀ᵐ ω ∂sampleLaw F, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W)
    (huniG : ∀ ω ∈ G, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W)
    (E : RSample → Finset (ℤ × ℤ))
    (hcntI : Integrable (fun ω => ((E ω).card : ℝ)) (sampleLaw F))
    (hcntRate : ∫ ω in B', ((E ω).card : ℝ) ∂sampleLaw F ≤ Cr * n ^ (-(c / 4)))
    (hBof : ∀ ω ∈ G, ∀ o ∈ S, siteLambda μ t L d n₀ pr bL ω o ≠ 0 → ω ∈ B')
    (hEof : ∀ ω ∈ G, ∀ o ∈ S, o.1 ∉ ((Finset.range pr.m).filter
      fun i => ((pr.m - i : ℕ) : ℝ) < n ^ ε) → siteLambda μ t L d n₀ pr bL ω o ≠ 0 →
      ((o.1 : ℤ), o.2) ∈ E ω) :
    ∫ ω, ∑ o ∈ S, siteLambda μ t L d n₀ pr bL ω o ∂sampleLaw F ≤
      (27 * CG + 18 * Cb + 9 * Cr) * n ^ (-(c / 8)) := by
  classical
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let near := (Finset.range pr.m).filter fun i => ((pr.m - i : ℕ) : ℝ) < n ^ ε
  let cnt := fun ω : RSample => ((E ω).card : ℝ)
  let mass := fun ω : RSample => siteLambda μ t L d n₀ pr bL ω
  have hint (o : Site) : Integrable (fun ω => mass ω o) (sampleLaw F) :=
    late_integrable_siteLambda F μ t L d n₀ pr bL hbL hlex o
  have hn' := zero_lt_one.trans_le hn
  have hMpoly : (pr.m : ℝ) * (9 * n ^ ε) ≤ 27 * n ^ 3 := by
    have he' : n ^ ε ≤ n := (Real.rpow_le_rpow_of_exponent_le hn (show ε ≤ 1 by linarith)).trans_eq
      (Real.rpow_one n)
    have h := mul_le_mul hmp (mul_le_mul_of_nonneg_left he' (by norm_num))
      (by positivity : 0 ≤ 9 * n ^ ε) (by positivity : 0 ≤ 3 * n ^ 2)
    nlinarith only [h]
  have hAall : ∀ᵐ ω ∂sampleLaw F, ∑ o ∈ S, mass ω o ≤ 27 * n ^ 3 := by
    filter_upwards [hlex] with ω hω
    exact (late_sum_siteLambda_le_layers μ t L d n₀ pr bL hbL ω hω S
      (Finset.range pr.m) hSall).trans (by simpa only [Finset.card_range] using
        (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (pr.m : ℝ))).trans hMpoly)
  have hnearCard := late_card_endLayers pr.m (Real.one_le_rpow hn hε)
  have hPoint (ω : RSample) (hω : ω ∈ G) :
      ∑ o ∈ S, mass ω o ≤ 18 * n ^ (ε + ε) + (9 * n ^ ε) * cnt ω := by
    let T : Finset Site := S.filter fun o => o.1 ∈ near
    let U := S.filter fun o => o.1 ∉ near
    have hsplit : (∑ o ∈ T, mass ω o) + (∑ o ∈ U, mass ω o) = ∑ o ∈ S, mass ω o :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hsplit]
    apply add_le_add
    · have huniq := huniG ω hω
      refine (late_sum_siteLambda_le_layers μ t L d n₀ pr bL hbL ω huniq T near
        (fun o ho => (Finset.mem_filter.mp ho).2)).trans ?_
      calc
        _ ≤ (2 * n ^ ε) * (9 * n ^ ε) := mul_le_mul hnearCard hM (by positivity) (by positivity)
        _ = _ := by rw [Real.rpow_add hn']; ring
    · exact late_far_count U (E ω) (mass ω) _ (by positivity)
        (fun o _ => (late_siteLambda_le_of_unique μ t L d n₀ pr bL hbL ω
          (huniG ω hω) o).trans hM)
        (fun o ho hmass => hEof ω hω o (Finset.mem_filter.mp ho).1 (Finset.mem_filter.mp ho).2
          hmass)
  have hres := late_integral_discard_bound (sampleLaw F) (fun ω => ∑ o ∈ S, mass ω o) cnt B' G hBm
    hG
    (integrable_finsetSum S fun o _ => hint o) hcntI (fun ω => by positivity)
    (27 * n ^ 3) (18 * n ^ (ε + ε)) (9 * n ^ ε) (by positivity) (by positivity) hAall
    (fun ω hω hb => Finset.sum_eq_zero fun o ho => not_not.mp fun hmass => hb (hBof ω hω o ho
      hmass))
    (fun ω hω _ => hPoint ω hω)
  refine hres.trans ?_
  have hGreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hGprob
  have hBreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hBprob'
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hGreal (by positivity))
    (mul_le_mul_of_nonneg_left hBreal (by positivity)))
    (mul_le_mul_of_nonneg_left hcntRate (by positivity))).trans ?_
  have hp₁ : n ^ 3 * n ^ (-(c + 4)) ≤ n ^ (-(c / 8)) := by
    rw [← Real.rpow_natCast n 3, ← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hp₂ : n ^ (ε + ε) * n ^ (-c) ≤ n ^ (-(c / 8)) := by
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hp₃ : n ^ ε * n ^ (-(c / 4)) ≤ n ^ (-(c / 8)) := by
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ = (27 * CG) * (n ^ 3 * n ^ (-(c + 4))) +
        (18 * Cb) * (n ^ (ε + ε) * n ^ (-c)) + (9 * Cr) * (n ^ ε * n ^ (-(c / 4))) := by ring
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp₁ (by positivity))
        (mul_le_mul_of_nonneg_left hp₂ (by positivity))) (mul_le_mul_of_nonneg_left hp₃ (by
          positivity))


private theorem late_encounter_count_integral (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hp : MeasurePreserving primaryField (sampleLaw F) P)
    (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (i j : ℤ)
    (f g : Fin 2 → ℤ → EReal) (ps rs : ℝ) (B : Set (Config 1)) (hB : MeasurableSet B)
    (M : ℝ) (hM : 0 ≤ M)
    (h : ∫⁻ ω in B, ((encounterSet μ t n L i j f g ps rs ω).card : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal M) :
    Integrable (fun ω => ((encounterSet μ t n L i j f g ps rs (primaryField ω)).card : ℝ))
        (sampleLaw F) ∧
      ∫ ω in primaryField ⁻¹' B, ((encounterSet μ t n L i j f g ps rs (primaryField ω)).card : ℝ)
        ∂sampleLaw F ≤ M := by
  classical
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let E := encounterSet μ t n L i j f g ps rs
  have hcntE : Measurable fun ω => ((E ω).card : ℝ≥0∞) :=
    late_measurable_encounterSet_card μ t n L i j f g ps rs
  have hcntm : Measurable fun ω => ((E ω).card : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using hcntE.ennreal_toReal
  have hi : Integrable (fun ω => ((E (primaryField ω)).card : ℝ)) (sampleLaw F) := by
    refine Integrable.of_bound (hcntm.comp measurable_primaryField).aestronglyMeasurable
      (((Finset.Icc i j) ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).card : ℝ) ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨hi, ?_⟩
  have hpos : 0 ≤ᵐ[(sampleLaw F).restrict (primaryField ⁻¹' B)]
      fun ω => ((E (primaryField ω)).card : ℝ) :=
    Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hpos hi.restrict.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hM
  simp only [ENNReal.ofReal_natCast]
  rw [hp.setLIntegral_comp_preimage hB hcntE]
  exact h

private theorem late_discard_scale_range {k m : ℕ} {ζ : ℝ} (hk : 1 ≤ k) (hζ : 0 ≤ ζ)
    (hm : respLayers ζ k ≤ m) (hm' : m ≤ 2 * respLayers ζ k)
    (hUpper : 2 * (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 ≤
      3 * ((k : ℝ) ^ 20) ^ (1 + ζ)) :
    (k : ℝ) ^ 20 ≤ (m : ℝ) * ((k ^ 19 : ℕ) : ℝ) ∧
      (m : ℝ) * ((k ^ 19 : ℕ) : ℝ) ≤ 3 * ((k : ℝ) ^ 20) ^ (1 + ζ) := by
  have hn : 1 ≤ (k : ℝ) ^ 20 := one_le_pow₀ (by exact_mod_cast hk)
  rw [Nat.cast_pow]
  constructor
  · have h := late_respLayers_lower hk ζ
    have h₁ : (k : ℝ) ^ 20 ≤ ((k : ℝ) ^ 20) ^ (1 + ζ) :=
      (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    exact h₁.trans (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)))
  · have h : (m : ℝ) ≤ 2 * (respLayers ζ k : ℝ) := by exact_mod_cast hm'
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans hUpper

private theorem late_discard_radius_comparisons {k : ℕ} {ε a N : ℝ} (hk : 0 < k)
    (hN : (k : ℝ) ^ 20 ≤ N)
    (hnear : 2 ≤ ((k : ℝ) ^ 20) ^ (19 / 20 + ε - a))
    (hmid : 4 ≤ ((k : ℝ) ^ 20) ^ (1 - a)) :
    let n := (k : ℝ) ^ 20
    2 * n ^ a ≤ ((k ^ 19 : ℕ) : ℝ) * n ^ ε ∧ 2 * n ^ a ≤ N / 2 := by
  let n := (k : ℝ) ^ 20
  have hn : 0 < n := pow_pos (Nat.cast_pos.mpr hk) _
  have ha := Real.rpow_nonneg hn.le a
  have h₁ := mul_le_mul_of_nonneg_right hnear ha
  have h₂ := mul_le_mul_of_nonneg_right hmid ha
  rw [← Real.rpow_add hn, sub_add_cancel] at h₁
  rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one] at h₂
  have heq : n ^ (19 / 20 : ℝ) = ((k ^ 19 : ℕ) : ℝ) := by
    dsimp only [n]
    rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20,
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  refine ⟨?_, by linarith only [h₂, hN]⟩
  rw [← heq, ← Real.rpow_add hn]
  exact h₁

private theorem late_discard_cut {k L d m : ℕ} {h₀ : ℝ} {o : Site}
    (ho : o ∈ ((Finset.range m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3)
      (((k ^ 20 : ℕ) : ℤ) ^ 3)).filter
      (fun o : Site => |((o.2 * d : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2)) \
      siteSet h₀ (k ^ 20) L d m) :
    o.1 < m ∧ |((o.2 * d : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 ∧
      ((o.1 : ℝ) * L < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) ∨
        (m : ℝ) * L / 2 ≤ (o.1 : ℝ) * L) := by
  obtain ⟨hs, hnS⟩ := Finset.mem_sdiff.mp ho
  obtain ⟨hs', hheight⟩ := Finset.mem_filter.mp hs
  have htime := Finset.mem_range.mp (Finset.mem_product.mp hs').1
  refine ⟨htime, hheight, ?_⟩
  by_contra! h
  apply hnS
  simp only [siteSet, Finset.mem_filter, Nat.cast_pow]
  exact ⟨hs', h.1, h.2, by exact_mod_cast hheight⟩

private theorem late_discard_tolerance {n e a B₀ A Cu cu Q QL QN gap : ℝ}
    (hn : 1 ≤ n) (hQ : 0 < Q)
    (hshort : QL / Q ≤ Cu * n ^ (-(1 / 200 : ℝ)))
    (hgap : gap ≤ A * Q)
    (htol : A + Real.log n ^ B₀ * (2 * Cu * n ^ (-(1 / 200 : ℝ))) ≤
      n ^ (-e) * (cu * n ^ a))
    (hNest : cu * n ^ a * Q ≤ QN) :
    gap + (Real.log n ^ B₀ * QL + Real.log n ^ B₀ * QL) ≤ n ^ (-e) * QN := by
  have hb : Real.log n ^ B₀ * QL + Real.log n ^ B₀ * QL ≤
      Real.log n ^ B₀ * (2 * Cu * n ^ (-(1 / 200 : ℝ))) * Q := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hQ).mp hshort)
      (Real.rpow_nonneg (Real.log_nonneg hn) B₀)
    linarith only [hmul]
  have h := add_le_add hgap hb
  have hNest' := mul_le_mul_of_nonneg_left hNest (Real.rpow_nonneg (by linarith only [hn]) (-e))
  rw [← mul_assoc] at hNest'
  have hScale := mul_le_mul_of_nonneg_right htol hQ.le
  rw [add_mul] at hScale
  exact h.trans (hScale.trans hNest')

private theorem late_discard_good_intersection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Cg Ce Cf x : ℝ} {gg ge gf gl : Set Ω}
    (hg : 0 ≤ Cg * x) (he : 0 ≤ Ce * x) (hf : 0 ≤ Cf * x)
    (hgg : MeasurableSet gg) (hge : MeasurableSet ge) (hgf : MeasurableSet gf)
    (hgl : MeasurableSet gl) (hgg' : P ggᶜ ≤ ENNReal.ofReal (Cg * x))
    (hge' : P geᶜ ≤ ENNReal.ofReal (Ce * x)) (hgf' : P gfᶜ ≤ ENNReal.ofReal (Cf * x))
    (hgl' : P glᶜ = 0) :
    let G := ((gg ∩ ge) ∩ gf) ∩ gl
    MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((Cg + Ce + Cf) * x) := by
  obtain ⟨hge', hge''⟩ := repair_measurableWitness_inter hg he hgg hge hgg' hge'
  obtain ⟨hgef, hgef'⟩ := repair_measurableWitness_inter (add_nonneg hg he) hf hge' hgf hge'' hgf'
  refine ⟨hgef.inter hgl, ?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [hgl', add_zero]
  convert hgef' using 2
  ring

private theorem late_discard_count_range {n ζ N m : ℝ} (hn : 1 ≤ n) (hζ : ζ < 1 / 100)
    (hN : N ≤ 3 * n ^ (1 + ζ)) (hm : m ≤ N) :
    N ≤ 3 * n ^ (101 / 100 : ℝ) ∧ m ≤ 3 * n ^ 2 := by
  have hNrare : N ≤ 3 * n ^ (101 / 100 : ℝ) := hN.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num))
  have h₂ : n ^ (101 / 100 : ℝ) ≤ n ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast n 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  exact ⟨hNrare, hm.trans (hNrare.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))⟩

private theorem late_discard_measurable_bad {F : Measure ℝ≥0}
    {P : Measure (Config 1)} (hp : MeasurePreserving primaryField (sampleLaw F) P)
    {A : Set (Config 1)} {C : ℝ≥0∞} (hA : P A ≤ C) :
    let B := toMeasurable P A
    MeasurableSet B ∧ MeasurableSet (primaryField ⁻¹' B) ∧ P B ≤ C ∧
      sampleLaw F (primaryField ⁻¹' B) ≤ C := by
  let B := toMeasurable P A
  have hB : MeasurableSet B := measurableSet_toMeasurable P _
  have hBprob : P B ≤ C := by rw [measure_toMeasurable]; exact hA
  exact ⟨hB, hp.measurable hB, hBprob, (hp.measure_preimage hB.nullMeasurableSet).le.trans hBprob⟩

/-- The statement assumed as `h_long_tight` in `siteLambda_outside_le_of_inputs`. -/
private abbrev LongTightInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^
        19) m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
            => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun
            _ => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he))

/-- The statement assumed as `h_levelGap_le_holdsWOP` in `siteLambda_outside_le_of_inputs`. -/
private abbrev LevelGapLeHoldsWOPInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t

/-- The statement assumed as `h_siteLambda_early_eq_zero` in `siteLambda_outside_le_of_inputs`. -/
private abbrev SiteLambdaEarlyEqZeroInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0

/-- The statement assumed as `h_siteLambda_pos_mem_encounterSet` in
`siteLambda_outside_le_of_inputs`. -/
private abbrev SiteLambdaPosMemEncounterSetInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω)

/-- The statement assumed as `h_ae_existsUnique_isLexOptimal` in
`siteLambda_outside_le_of_inputs`. -/
private abbrev AeExistsUniqueIsLexOptimalInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤

/-- The statement assumed as `h_ae_levelMin_eq` in `siteLambda_outside_le_of_inputs`. -/
private abbrev AeLevelMinEqInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))

/-- The statement assumed as `h_respTilt_slope_scales_of_useful` in
`siteLambda_outside_le_of_inputs`. -/
private abbrev RespTiltSlopeScalesOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t)

/-- The statement assumed as `h_scaleR_growth` in `siteLambda_outside_le_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The statement assumed as `h_setLIntegral_encounterSet_card_le_of_useful` in
`siteLambda_outside_le_of_inputs`. -/
private abbrev SetLIntegralEncounterSetCardLeOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4)))

/-- The conclusion of `siteLambda_outside_le_of_inputs`. -/
private abbrev SiteLambdaOutsideLeOfInputsConclusion (F : Measure ℝ≥0) (μ : PtNorm 1) : Prop :=
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
        3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
            h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
        3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
            h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ (-c₄)

private theorem siteLambda_outside_le_of_inputs_core_part1 (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config (1 : ℕ))) (hP : IsIIDWeights P F)
    (μ : PtNorm (1 : ℕ)) :
    let _hp : MeasurePreserving primaryField (sampleLaw F) P := measurePreserving_primaryField F hP
    ∀ (ku : ℕ)
      (_hu : ∀ (k : ℕ), ku ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (x : ℝ), |x| ≤ (1 : ℝ) → ∀ (pr :
          LayerProblem), pr.q = respTilt μ k t x → (1 : ℕ) ≤ pr.m → (∀ (J : Cls), (pr.grp
          J).Nonempty) → ∀ᵐ (ω : RSample) ∂sampleLaw F, ∀ (J : Cls), (∃! W : FullWalk (k ^ (19 :
          ℕ)) pr.m, IsLexOptimal μ t (k ^ (19 : ℕ)) pr J ω W) ∧ levelMin μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) ≠ ⊥ ∧ levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) ≠ ⊤) (_ka : ℕ)
      (_kq : ℕ) (cg : ℝ) (_hcg : (0 : ℝ) < cg)
      (_hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → cg * (s / r) ^
          (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ cg
          * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) (kpol : ℕ)
      (_hpol : ∀ (k : ℕ), kpol ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (B₀ : ℝ), (0 : ℝ) ≤ B₀ → (1 :
          ℝ) + (4 : ℝ) * lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) ^ (2 : ℕ) / (↑(respShift μ
          k t) : ℝ) ≤ (9 : ℝ) * Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ ((2 : ℝ) * B₀)) (h₀ : ℝ)
      (_hh₀ : (0 : ℝ) < h₀) (_hh₀' : h₀ < (1 / 10000 : ℝ)),
    let ζ : ℝ := h₀ / (100 : ℝ)
    let e : ℝ := ζ / (40 : ℝ)
    ∀ (_hζ : (0 : ℝ) < ζ) (_hζ' : ζ < (1 / 100 : ℝ)) (cu : ℝ) (Cu : ℝ) (_ks : ℕ) (c : ℝ)
      (_hc : (0 : ℝ) < c) (Cb : ℝ) (_hCb : (0 : ℝ) < Cb) (_kb : ℕ),
    let ε : ℝ := min (c / (16 : ℝ)) (1 / 200 : ℝ)
    ∀ (_hε : (0 : ℝ) < ε) (_hεc : ε ≤ c / (16 : ℝ)) (_hε' : ε ≤ (1 / 200 : ℝ)),
    let lam : ℝ := (1 / 20 : ℝ) - ε / (4 : ℝ)
    let υ : ℝ := ε / (8 : ℝ)
    let D : ℝ := c + (4 : ℝ)
    ∀ (aux2 : ℝ) (Cg : ℝ) (_hCg : (0 : ℝ) < Cg) (_kg : ℕ) (_km : ℕ) (_kD : ℕ) (_kR : ℕ) (_kR' : ℕ)
      (B₀ : ℝ) (_hB₀ : (1 : ℝ) ≤ B₀) (_hB : (0 : ℝ) < B₀) (Ce : ℝ) (_hCe : (0 : ℝ) < Ce) (_ke : ℕ)
      (A₀ : ℝ) (Cf : ℝ) (_hCf : (0 : ℝ) < Cf) (_kf : ℕ) (Cr : ℝ) (_hCr : (0 : ℝ) < Cr) (kr : ℕ)
      (_hrare : ∀ (k : ℕ), kr ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (i₀ i₁ : ℤ), i₀ < i₁ → (↑((i₁
          - i₀) * (↑(k ^ (19 : ℕ)) : ℤ)) : ℝ) ≤ (3 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → ∀
          (f g : Fin (2 : ℕ) → ℤ → EReal), (∀ (J : Fin (2 : ℕ)), ∀ᵐ (ω : Config (1 : ℕ)) ∂P,
          layeredValue μ t (k ^ (19 : ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧ layeredValue μ t (k ^ (19 :
          ℕ)) i₀ i₁ (f J) (g J) ω ≠ ⊥) → ∀ (B : Set (Config (1 : ℕ))), (P : Set (Config (1 : ℕ)) →
          ℝ≥0∞) B ≤ ENNReal.ofReal (Cb * (↑(k ^ (20 : ℕ)) : ℝ) ^ (-c)) → ∫⁻ (ω : Config (1 : ℕ))
          in B, (↑(encounterSet μ t (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) i₀ i₁ f g (Real.log (↑(k ^ (20 :
          ℕ)) : ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam + υ)) ω).card : ℝ≥0∞)
          ∂P ≤ ENNReal.ofReal (Cr * (↑(k ^ (20 : ℕ)) : ℝ) ^ (-(c / (4 : ℝ))))) (kt : ℕ)
      (_hkt : ∀ (k : ℕ), kt ≤ k → Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ aux2 * ((↑k : ℝ) ^ (20 : ℕ)) ^
          (h₀ / (40000 : ℝ)) + Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ B₀ * ((2 : ℝ) * Cu * ((↑k : ℝ) ^
          (20 : ℕ)) ^ (-(1 / 200 : ℝ))) ≤ ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(h₀ / (100 : ℝ) / (40 : ℝ))) *
          (cu * ((↑k : ℝ) ^ (20 : ℕ)) ^ (h₀ / (100 : ℝ) / (10 : ℝ)))) (kp : ℕ)
      (_hkp : ∀ (k : ℕ), kp ≤ k → Real.log ((↑k : ℝ) ^ (20 : ℕ)) ^ ((2 : ℝ) * B₀) ≤ (1 : ℝ) * ((↑k
          : ℝ) ^ (20 : ℕ)) ^ ε) (k : ℕ) (t : ℝ) (_ht : |t| ≤ (1 : ℝ)) (x : ℝ) (_hx : |x| ≤ (1 : ℝ))
      (pr : LayerProblem) (_hq : pr.q = respTilt μ k t x)
      (_hm : respLayers (h₀ / (100 : ℝ)) k ≤ pr.m) (_hgrp : ∀ (J : Cls), (pr.grp J).Nonempty)
      (_hsep : ∀ y ∈ pr.grp Cls.A, ∀ y' ∈ pr.grp Cls.B, ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(h₀ / (20000 :
          ℝ))) * scaleW μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ (↑y' : ℝ) - (↑y : ℝ)) (_hk6 : (6 : ℕ) ≤ k)
      (_hku : ku ≤ k) (_hkpol : kpol ≤ k) (_hkr : kr ≤ k) (_hkt' : kt ≤ k) (_hkp' : kp ≤ k)
      (_hk₁ : (1 : ℕ) ≤ k),
    let L : ℕ := k ^ (19 : ℕ)
    let n : ℝ := (↑k : ℝ) ^ (20 : ℕ)
    let N : ℝ := (↑pr.m : ℝ) * (↑L : ℝ)
    let d : ℕ := respShift μ k t
    let bL : ℝ := lagWindow μ t B₀ (k ^ (20 : ℕ)) L
    ∀ (_hL : (0 : ℕ) < L) (_hn : (1 : ℝ) ≤ n) (_hn' : (0 : ℝ) < n) (_hL₁ : (1 : ℝ) ≤ (↑L : ℝ))
      (_hm₆ : (6 : ℕ) ≤ pr.m) (_hm₁ : (1 : ℕ) ≤ pr.m) (_ht' : |t| ≤ (5 / 4 : ℝ))
      (_hNlow : (↑k : ℝ) ^ (20 : ℕ) ≤ (↑pr.m : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ))
      (_hNup : (↑pr.m : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ) ≤ (3 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) +
          ζ)) (_hQ : ∀ (a : ℝ), (1 : ℝ) ≤ a → (0 : ℝ) < scaleR μ a t)
      (_hQn : (0 : ℝ) < scaleR μ n t) (_hQL : (0 : ℝ) < scaleR μ (↑L : ℝ) t) (_hbL : (0 : ℝ) < bL)
      (tq : ℝ) (_htq : deriv (slopeCost μ) tq = respTilt μ k t x)
      (_htqq : deriv (slopeCost μ) tq = pr.q)
      (_hshort : scaleR μ ((↑k : ℝ) ^ (19 : ℕ)) t / scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ Cu * ((↑k :
          ℝ) ^ (20 : ℕ)) ^ (-(1 / 200 : ℝ)))
      (_hQN : cu * ((↑k : ℝ) ^ (20 : ℕ)) ^ (ζ / (10 : ℝ)) * scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤
          scaleR μ ((↑pr.m : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ)) tq)
      (_hdisj : Disjoint (pr.grp Cls.A) (pr.grp Cls.B)),
    let s : ℝ := n ^ (-e) * scaleR μ N tq
    let B : Set (Config (1 : ℕ)) := toMeasurable P (lateBad μ tq L pr s)
    let _B' : Set RSample := primaryField ⁻¹' B
    ∀ (_hBmeas : MeasurableSet (toMeasurable P (lateBad μ tq L pr s)))
      (_hBm : MeasurableSet (primaryField ⁻¹' toMeasurable P (lateBad μ tq L pr s)))
      (_hBprob : (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (toMeasurable P (lateBad μ tq L pr s)) ≤
          ENNReal.ofReal (Cb * n ^ (-c)))
      (_hBprob' : (sampleLaw F : Set RSample → ℝ≥0∞) (primaryField ⁻¹' toMeasurable P (lateBad μ
          tq L pr s)) ≤ ENNReal.ofReal (Cb * n ^ (-c))) (gg : Set RSample)
      (_hgapω : ∀ ω ∈ gg, |levelGap μ t (k ^ (19 : ℕ)) pr (primaryField ω)| ≤ Real.log ((↑k : ℝ) ^
          (20 : ℕ)) ^ aux2 * ((↑k : ℝ) ^ (20 : ℕ)) ^ (h₀ / (40000 : ℝ)) * scaleR μ ((↑k : ℝ) ^ (20
          : ℕ)) t) (ge : Set RSample)
      (_hearlyω : ∀ ω ∈ ge, ∀ (o : Site), o.1 < pr.m → |(↑(o.2 * (↑(respShift μ k t) : ℤ)) : ℝ)| ≤
          ((↑k : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ) / (2 : ℝ) → (↑(o.1 * k ^ (19 : ℕ)) : ℝ) < ((↑k : ℝ) ^
          (20 : ℕ)) ^ ((1 : ℝ) - h₀ / (16 : ℝ)) → siteLambda μ t (k ^ (19 : ℕ)) (respShift μ k t)
          (k ^ (20 : ℕ)) pr (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ))) ω o = (0 : ℝ))
      (gf : Set RSample)
      (_hencω : ∀ ω ∈ gf, ∀ (o : Site), o.1 < pr.m → |(↑(o.2 * (↑(respShift μ k t) : ℤ)) : ℝ)| ≤
          ((↑k : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ) / (2 : ℝ) → (2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) -
          lam + υ) ≤ (↑(o.1 * k ^ (19 : ℕ)) : ℝ) → (2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) -
          lam + υ) ≤ (↑((pr.m - o.1) * k ^ (19 : ℕ)) : ℝ) → (0 : ℝ) < siteLambda μ t (k ^ (19 :
          ℕ)) (respShift μ k t) (k ^ (20 : ℕ)) pr (lagWindow μ t B₀ (k ^ (20 : ℕ)) (k ^ (19 : ℕ)))
          ω o → ((↑o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ (20 : ℕ)) (k ^ (19 : ℕ)) (0 : ℤ) (↑pr.m
          : ℤ) (problemInitPrice μ t pr) (problemFinalPrice μ t pr) (Real.log (↑(k ^ (20 : ℕ)) :
          ℝ) ^ A₀) ((2 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ ((1 : ℝ) - lam + υ)) (primaryField ω))
      (_hlex : ∀ᵐ (ω : RSample) ∂sampleLaw F, ∀ (J : Cls), (∃! W : FullWalk (k ^ (19 : ℕ)) pr.m,
          IsLexOptimal μ t (k ^ (19 : ℕ)) pr J ω W) ∧ levelMin μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) ≠ ⊥ ∧ levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) ≠ ⊤)
      (gl : Set RSample)
      (_hall : ∀ ω ∈ gl, (∀ (J : Cls), (∃! W : FullWalk (k ^ (19 : ℕ)) pr.m, IsLexOptimal μ t (k ^
          (19 : ℕ)) pr J ω W) ∧ levelMin μ t (k ^ (19 : ℕ)) pr J (primaryField ω) ≠ ⊥ ∧ levelMin μ
          t (k ^ (19 : ℕ)) pr J (primaryField ω) ≠ ⊤) ∧ ((∀ (J : Cls) (i : ℕ), (1 : ℕ) ≤ i → i ≤
          pr.m → ∀ (y : ℤ), arrival μ t (k ^ (19 : ℕ)) pr J (primaryField ω) i y ≠ ⊥ ∧ arrival μ t
          (k ^ (19 : ℕ)) pr J (primaryField ω) i y ≠ ⊤) ∧ (∀ i ≤ pr.m, ∀ (y : ℤ), continuation μ t
          (k ^ (19 : ℕ)) pr (primaryField ω) i y ≠ ⊥ ∧ continuation μ t (k ^ (19 : ℕ)) pr
          (primaryField ω) i y ≠ ⊤) ∧ (∀ (J : Cls), ∀ i ≤ pr.m, levelMin μ t (k ^ (19 : ℕ)) pr J
          (primaryField ω) = ⨅ (y : ℤ), arrival μ t (k ^ (19 : ℕ)) pr J (primaryField ω) i y +
          continuation μ t (k ^ (19 : ℕ)) pr (primaryField ω) i y) ∧ ∀ (J : Cls), levelMin μ t (k
          ^ (19 : ℕ)) pr J (primaryField ω) = (↑(groupValue (k ^ (19 : ℕ)) pr.m pr.q (pr.grp J)
          (pr.price J) (0 : ℤ) (primaryField ω) - (↑pr.m : ℝ) * (↑(k ^ (19 : ℕ)) : ℝ) *
          dualSlopeCost μ (deriv (slopeCost μ) t)) : EReal)) ∧ ∀ (u : Vertex (1 : ℕ)) (M : ℝ≥0),
          {q : (v : Vertex (1 : ℕ)) × (latticeGraph (1 : ℕ)).Walk u v | q.snd.IsPath ∧ walkCost
          (primaryField ω) q.snd ≤ M}.Finite),
    let _G : Set RSample := gg ∩ ge ∩ gf ∩ gl
    ∀ (_hG : MeasurableSet (gg ∩ ge ∩ gf ∩ gl))
      (_hGprob : (sampleLaw F : Set RSample → ℝ≥0∞) (gg ∩ ge ∩ gf ∩ gl)ᶜ ≤ ENNReal.ofReal ((Cg +
          Ce + Cf) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-D))),
    let R : ℝ := (2 : ℝ) * n ^ ((1 : ℝ) - lam + υ)
    let _near : Finset ℕ := {i ∈ Finset.range pr.m | (↑(pr.m - i) : ℝ) < n ^ ε}
    let _E : Config (1 : ℕ) → Finset (ℤ × ℤ) := fun (ω : Config (1 : ℕ)) ↦ encounterSet μ t (k ^
        (20 : ℕ)) L (0 : ℤ) (↑pr.m : ℤ) (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
        (Real.log n ^ A₀) R ω
    let S : Finset Site := {o ∈ Finset.range pr.m ×ˢ Finset.Icc (-(↑(k ^ (20 : ℕ)) : ℤ) ^ (3 : ℕ))
        ((↑(k ^ (20 : ℕ)) : ℤ) ^ (3 : ℕ)) | |(↑(o.2 * (↑(respShift μ k t) : ℤ)) : ℝ)| ≤ ((↑k : ℝ)
        ^ (20 : ℕ)) ^ (3 : ℕ) / (2 : ℝ)} \ siteSet h₀ (k ^ (20 : ℕ)) L d pr.m
    let mass : RSample → Site → ℝ := fun (ω : RSample) ↦ siteLambda μ t L d (k ^ (20 : ℕ)) pr bL ω
    ∀ (_hM : (1 : ℝ) + (4 : ℝ) * bL ^ (2 : ℕ) / (↑d : ℝ) ≤ (9 : ℝ) * n ^ ε)
      (_hRnear : (2 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) - lam + υ) ≤ (↑(k ^ (19 : ℕ)) : ℝ) *
          ((↑k : ℝ) ^ (20 : ℕ)) ^ ε)
      (_hRmid : (2 : ℝ) * ((↑k : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) - lam + υ) ≤ (↑pr.m : ℝ) * (↑(k ^ (19 :
          ℕ)) : ℝ) / (2 : ℝ))
      (_hcut : ∀ o ∈ S, o.1 < pr.m ∧ |(↑(o.2 * (↑d : ℤ)) : ℝ)| ≤ n ^ (3 : ℕ) / (2 : ℝ) ∧ ((↑o.1 :
          ℝ) * (↑L : ℝ) < n ^ ((1 : ℝ) - h₀ / (16 : ℝ)) ∨ N / (2 : ℝ) ≤ (↑o.1 : ℝ) * (↑L : ℝ))),
    ∫ (a : RSample), ∑ i ∈ S, mass a i ∂sampleLaw F ≤ ((27 : ℝ) * (Cg + Ce + Cf) + (18 : ℝ) * Cb +
        (9 : ℝ) * Cr) * ((↑k : ℝ) ^ (20 : ℕ)) ^ (-(c / (8 : ℝ))) := by
  intro hp ku hu ka kq cg hcg hgrowth kpol hpol h₀ hh₀ hh₀' ζ e hζ hζ' cu Cu ks c hc Cb hCb kb ε
    hε hεc hε' lam υ D _ Cg hCg kg km kD kR kR' B₀ hB₀ hB Ce hCe ke A₀ Cf hCf kf Cr hCr kr hrare
      kt hkt kp hkp k t ht x hx pr hq hm hgrp hsep hk6 hku hkpol hkr hkt' hkp' hk₁ L n N d bL hL
        hn hn' hL₁ hm₆ hm₁ ht' hNlow hNup hQ hQn hQL hbL tq htq htqq hshort hQN hdisj s B B'
          hBmeas hBm hBprob hBprob' gg hgapω ge hearlyω gf hencω hlex gl hall G hG hGprob R near E
            S mass hM hRnear hRmid hcut
  have hlo (ω : RSample) (hω : ω ∈ G) (o : Site) (ho : o ∈ S) (hmass : mass ω o ≠ 0) :
      N / 2 ≤ (o.1 : ℝ) * L := by
    obtain ⟨hi, hh, he⟩ := hcut o ho
    exact he.resolve_left (fun hs => hmass (hearlyω ω hω.1.1.2 o hi hh
      (by simpa only [Nat.cast_mul, Nat.cast_pow, L] using hs)))
  have hBof (ω : RSample) (hω : ω ∈ G) (o : Site) (ho : o ∈ S) (hmass : mass ω o ≠ 0) :
      ω ∈ B' := by
    have hh := hall ω hω.2
    have hi := hlo ω hω o ho hmass
    apply subset_toMeasurable P (lateBad μ tq L pr s)
    have htol : |levelGap μ t L pr (primaryField ω)| + (bL + bL) ≤ s := by
      dsimp only [bL, lagWindow, s, L, N, n, e, ζ]
      simpa only [n, Nat.cast_pow] using
        late_discard_tolerance hn hQn hshort (hgapω ω hω.1.1.1) (hkt k hkt') hQN
    have hL₂ : 2 ≤ L := (show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide) _)
    refine late_bad_of_siteLambda_pos μ t tq hL₂ pr htqq hdisj ω o (hcut o ho).1
      (by
        have hN : 0 < N := zero_lt_one.trans_le (hn.trans hNlow)
        dsimp only [N] at *
        linarith only [hi, hN])
      bL s hbL htol (fun J => (hh.1 J).1) (fun J => (hh.1 J).2) hh.2.2 hh.2.1.1 hh.2.1.2.1
      ?_ (lt_of_le_of_ne (late_siteLambda_nonneg μ t L d (k ^ 20) pr bL hbL.le ω o) hmass.symm)
    intro y hy z hz
    have hsep' := hsep y hy z hz
    have hp : 0 < n ^ (-(h₀ / 20000)) * scaleW μ n t :=
      mul_pos (Real.rpow_pos_of_pos hn' _) (sq_pos_of_pos hQn)
    exact_mod_cast (show (y : ℝ) < z by linarith only [hp, hsep'])
  have hEof (ω : RSample) (hω : ω ∈ G) (o : Site) (ho : o ∈ S) (hnear : o.1 ∉ near)
      (hmass : mass ω o ≠ 0) : ((o.1 : ℤ), o.2) ∈ E (primaryField ω) := by
    have hi := (hcut o ho).1
    have hfar : n ^ ε ≤ ((pr.m - o.1 : ℕ) : ℝ) :=
      le_of_not_gt (fun h => hnear (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩))
    have hRfar : R ≤ (((pr.m - o.1) * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact hRnear.trans (by
        rw [mul_comm (L : ℝ)]
        exact mul_le_mul_of_nonneg_right hfar (Nat.cast_nonneg L))
    simpa only [E, R, n, L, Nat.cast_pow] using hencω ω hω.1.2 o hi (hcut o ho).2.1
      (by simpa only [Nat.cast_mul, Nat.cast_pow, L, R, n] using hRmid.trans (hlo ω hω o ho hmass))
      (by simpa only [Nat.cast_pow, Nat.cast_mul, R, n, L] using hRfar)
      (lt_of_le_of_ne (late_siteLambda_nonneg μ t L d (k ^ 20) pr bL hbL.le ω o) hmass.symm)
  obtain ⟨hNrare, hmp⟩ := late_discard_count_range hn hζ' hNup
    (le_mul_of_one_le_right (by positivity) hL₁ : (pr.m : ℝ) ≤ N)
  have hdecimal : (1.01 : ℝ) = 101 / 100 := by norm_num
  have hrare' := hrare k hkr t ht' 0 pr.m (by omega)
    (by simpa only [sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Nat.cast_pow, N, L, n,
      hdecimal] using hNrare)
    (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
    (late_ae_classValue_finite F P hp μ t L pr hlex) B (by simpa only [Nat.cast_pow,
      n] using hBprob)
  have hrare'' : ∫⁻ ω in B, ((E ω).card : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (Cr * n ^ (-(c / 4))) := by simpa only [E, R, n, Nat.cast_pow] using hrare'
  obtain ⟨hcntI, hcntRate⟩ := late_encounter_count_integral F P hp μ t (k ^ 20) L 0 pr.m
    (problemInitPrice μ t pr) (problemFinalPrice μ t pr) (Real.log n ^ A₀) R B hBmeas
    _ (by positivity) hrare''
  exact late_discard_integral F μ t L d (k ^ 20) pr bL hbL.le n ε c (Cg + Ce + Cf) Cb Cr
    hn hε.le hεc hε' (by positivity) hCb.le hCr.le hmp hM S
    (fun o ho => Finset.mem_range.mpr (hcut o ho).1) G B' hG hBm hGprob hBprob'
    (hlex.mono (fun ω hw => (hw .A).1)) (fun ω hω => ((hall ω hω.2).1 .A).1)
    (fun ω => E (primaryField ω)) hcntI hcntRate hBof hEof

/-- The proof of `siteLambda_outside_le_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem siteLambda_outside_le_of_inputs_core (h_long_tight : LongTightInput)
    (h_levelGap_le_holdsWOP : LevelGapLeHoldsWOPInput)
    (h_siteLambda_early_eq_zero : SiteLambdaEarlyEqZeroInput)
    (h_siteLambda_pos_mem_encounterSet : SiteLambdaPosMemEncounterSetInput)
    (h_ae_existsUnique_isLexOptimal : AeExistsUniqueIsLexOptimalInput)
    (h_ae_levelMin_eq : AeLevelMinEqInput)
    (h_respTilt_slope_scales_of_useful : RespTiltSlopeScalesOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput)
    (h_setLIntegral_encounterSet_card_le_of_useful : SetLIntegralEncounterSetCardLeOfUsefulInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    SiteLambdaOutsideLeOfInputsConclusion F μ := by
  unfold SiteLambdaOutsideLeOfInputsConclusion
  classical
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let hp := measurePreserving_primaryField F hP
  obtain ⟨ku, hu⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  obtain ⟨ka, hArr⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨_, _, _, _, kq, htilt⟩ := h_respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨cg, hcg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨kpol, hpol⟩ := one_add_lagWindow_sq_div_le_of_inputs h_scaleR_growth F hU P hP μ hμ
  refine ⟨1 / 10000, by norm_num, fun h₀ hh₀ hh₀' => ?_⟩
  let ζ := h₀ / 100
  let e := ζ / 40
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨cu, Cu, hcu, hCu, ks, hs⟩ := marks_units_of_inputs h_scaleR_growth
    h_respTilt_slope_scales_of_useful F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨c, hc, hbad⟩ := late_measure_bad_of_inputs h_long_tight F hU P hP μ hμ e he
  obtain ⟨Cb, hCb, kb, hbad⟩ := hbad ζ hζ hζ'
  let ε := min (c / 16) (1 / 200)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεc : ε ≤ c / 16 := min_le_left _ _
  have hε' : ε ≤ 1 / 200 := min_le_right _ _
  let lam := 1 / 20 - ε / 4
  let υ := ε / 8
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hlam' : lam < 1 / 20 := by dsimp [lam]; linarith
  have hυ : 0 < υ := by dsimp [υ]; positivity
  have hυ' : υ < lam / 2 := by dsimp [υ, lam]; linarith
  let D := c + 4
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨B', _, hgap⟩ := h_levelGap_le_holdsWOP F hU P hP μ hμ h₀ hh₀ hh₀'
  obtain ⟨Cg, hCg, kg, hgap⟩ := hgap D hD
  obtain ⟨km, hkm⟩ := late_respLayers_upper hζ
  have hζpow : (0 : ℝ) < ζ / 5 - h₀ / 20000 := by dsimp [ζ]; linarith
  obtain ⟨kD, hkD⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hζpow).eventually_ge_atTop (1 / cu ^ 2))
  have hpow₀ : 0 < 19 / 20 + ε - (1 - lam + υ) := by dsimp [lam, υ]; linarith
  have hpow₁ : 0 < 1 - (1 - lam + υ) := by dsimp [lam, υ]; linarith
  obtain ⟨kR, hkR⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hpow₀).eventually_ge_atTop 2)
  obtain ⟨kR', hkR'⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop hpow₁).eventually_ge_atTop 4)
  refine ⟨1, fun B₀ hB₀ => ?_⟩
  have hB : 0 < B₀ := zero_lt_one.trans_le hB₀
  obtain ⟨Ce, hCe, ke, hearly⟩ :=
    h_siteLambda_early_eq_zero F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB D hD
  obtain ⟨A₀, hA₀, henc⟩ := h_siteLambda_pos_mem_encounterSet F hU P hP μ hμ h₀ hh₀ hh₀' B₀ hB
  obtain ⟨Cf, hCf, kf, henc⟩ := henc lam υ hlam hlam' hυ hυ' D hD
  obtain ⟨Cr, hCr, kr, hrare⟩ := h_setLIntegral_encounterSet_card_le_of_useful F hU P hP μ hμ
    lam υ A₀ hlam hlam' hυ hυ' hA₀ c hc Cb hCb
  obtain ⟨kt, hkt⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (late_tolerance hh₀ hcu (show 0 < 2 * Cu by positivity) B' B₀)
  obtain ⟨kp, hkp⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le (2 * B₀) hε (c := 1) zero_lt_one)
  let k₀ := max 6 (max ku (max ka (max kq (max kpol (max ks (max kb (max kg (max km (max kD (max kR
    (max kR' (max ke (max kf (max kr (max kt kp)))))))))))))))
  refine ⟨c / 8, 27 * (Cg + Ce + Cf) + 18 * Cb + 9 * Cr, by positivity, by positivity, k₀, ?_⟩
  intro k hk t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  simp only [k₀, max_le_iff] at hk
  obtain ⟨hk6, hku, hka, hkq, hkpol, hks, hkb, hkg, hkm', hkD', hkR₀, hkR₁, hke, hkf,
    hkr, hkt', hkp'⟩ := hk
  have hk₁ : 1 ≤ k := by omega
  let L := k ^ 19
  let n := (k : ℝ) ^ 20
  let N := (pr.m : ℝ) * (L : ℝ)
  let d := respShift μ k t
  let bL := lagWindow μ t B₀ (k ^ 20) L
  have hL : 0 < L := pow_pos (by omega) _
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hn' := zero_lt_one.trans_le hn
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hm₆ : 6 ≤ pr.m := hk6.trans ((late_respLayers_large hk₁ hζ.le).trans hm)
  have hm₁ : 1 ≤ pr.m := by omega
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  obtain ⟨hNlow, hNup⟩ := late_discard_scale_range hk₁ hζ.le hm hm'.le (hkm k hkm')
  have hQ (a : ℝ) (ha : 1 ≤ a) : 0 < scaleR μ a t :=
    (mul_pos hcg (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha) _)).trans_le
      (hgrowth t ht' 1 a le_rfl ha).2.2
  have hQn := hQ n hn
  have hQL := hQ L hL₁
  have hbL : 0 < bL := by
    dsimp only [bL, lagWindow]
    rw [Nat.cast_pow]
    have hn₂ : 1 < (k : ℝ) ^ 20 := one_lt_pow₀ (by exact_mod_cast (show 1 < k by omega)) (by decide)
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos hn₂) _) hQL
  obtain ⟨tq, htq, _, _, htq', _, _⟩ := htilt k hkq t ht x hx
  have htqq := htq.trans hq.symm
  obtain ⟨hshort, _, hQN, _, _⟩ := hs k hks t ht pr.m hm hm' x hx tq htq
  rw [Nat.cast_mul] at hQN
  have hwstart : ∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ scaleW μ N tq := by
    intro J y hy
    exact (hstart J y hy).trans (late_start_width hn hcu hQn hQN (hkD k hkD'))
  have hdisj : Disjoint (pr.grp .A) (pr.grp .B) :=
    late_groups_disjoint (mul_pos (Real.rpow_pos_of_pos hn' _) (sq_pos_of_pos hQn)) hsep
  let s := n ^ (-e) * scaleR μ N tq
  let B := toMeasurable P (lateBad μ tq L pr s)
  let B' := primaryField ⁻¹' B
  obtain ⟨hBmeas, hBm, hBprob, hBprob'⟩ := late_discard_measurable_bad hp (by
    simpa only [s, N, Nat.cast_mul] using hbad k hkb t ht x hx tq htq' htq pr hm hm'
      hdisj (by simpa only [Nat.cast_mul] using hwstart) hprice hzero :
      P (lateBad μ tq L pr s) ≤ ENNReal.ofReal (Cb * n ^ (-c)))
  obtain ⟨gg, hgg, hgg', hgapω⟩ := hgap k hkg t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  obtain ⟨ge, hge, hge', hearlyω⟩ := hearly k hke t ht x hx pr hq hm hm' hgrp hstart hsep hprice
    hzero
  obtain ⟨gf, hgf, hgf', hencω⟩ := henc k hkf t ht x hx pr hq hm hm' hgrp hstart hsep hprice hzero
  have hlex := hu k hku t ht x hx pr hq hm₁ hgrp
  have ha := hp.quasiMeasurePreserving.ae (hArr k hka t ht x hx pr hq hm₁ hgrp)
  have hwalk := ae_finite_isPath_walkCost_le F hU.assumptionW
  obtain ⟨gl, hgl, hgl', hall⟩ := repair_measurableWitness_of_ae (hlex.and (ha.and hwalk))
  let G := ((gg ∩ ge) ∩ gf) ∩ gl
  obtain ⟨hG, hGprob⟩ := late_discard_good_intersection (sampleLaw F)
    (by positivity) (by positivity) (by positivity) hgg hge hgf hgl hgg' hge' hgf' hgl'
  let R := 2 * n ^ (1 - lam + υ)
  let near := (Finset.range pr.m).filter fun i => ((pr.m - i : ℕ) : ℝ) < n ^ ε
  let E := fun ω : Config 1 => encounterSet μ t (k ^ 20) L 0 pr.m (problemInitPrice μ t pr)
    (problemFinalPrice μ t pr) (Real.log n ^ A₀) R ω
  let S := ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
    3)).filter
    fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \
    siteSet h₀ (k ^ 20) L d pr.m
  let mass := fun ω : RSample => siteLambda μ t L d (k ^ 20) pr bL ω
  have hint (o : Site) : Integrable (fun ω => mass ω o) (sampleLaw F) :=
    late_integrable_siteLambda F μ t L d (k ^ 20) pr bL hbL.le
      (hlex.mono (fun ω hw => (hw .A).1)) o
  refine ⟨fun o _ => hint o, ?_⟩
  change ∑ o ∈ S, ∫ ω, mass ω o ∂sampleLaw F ≤ _
  rw [← integral_finsetSum S (fun o _ => hint o)]
  have hM : 1 + 4 * bL ^ 2 / d ≤ 9 * n ^ ε := by
    have h := hpol k hkpol t ht' B₀ hB.le
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hkp k hkp') (by
      norm_num))
  obtain ⟨hRnear, hRmid⟩ :=
    late_discard_radius_comparisons (by omega) hNlow (hkR k hkR₀) (hkR' k hkR₁)
  have hcut (o : Site) (ho : o ∈ S) : o.1 < pr.m ∧
      |((o.2 * d : ℤ) : ℝ)| ≤ n ^ 3 / 2 ∧
      ((o.1 : ℝ) * L < n ^ (1 - h₀ / 16) ∨ N / 2 ≤ (o.1 : ℝ) * L) :=
    late_discard_cut ho
  exact siteLambda_outside_le_of_inputs_core_part1 F P hP μ ku hu ka kq cg hcg hgrowth kpol hpol
    h₀ hh₀ hh₀' hζ hζ' cu Cu ks c hc Cb hCb kb hε hεc hε' _ Cg hCg kg km kD kR kR' B₀ hB₀ hB Ce
    hCe ke A₀ Cf hCf kf Cr hCr kr hrare kt hkt kp hkp k t ht x hx pr hq hm hgrp hsep hk6 hku hkpol
    hkr hkt' hkp' hk₁ hL hn hn' hL₁ hm₆ hm₁ ht' hNlow hNup hQ hQn hQL hbL tq htq htqq hshort hQN
    hdisj hBmeas hBm hBprob hBprob' gg hgapω ge hearlyω gf hencω hlex gl hall hG hGprob hM hRnear
    hRmid hcut

theorem siteLambda_outside_le_of_inputs
    (h_long_tight : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ e : ℝ, 0 < e → ∃ he : ℝ, 0 < he ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 100 →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
    ∀ t' : ℝ, |t'| ≤ 5 / 4 → deriv (slopeCost μ) t' = respTilt μ k t x →
    ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
    ∀ f : ℤ → EReal, (∀ y, f y ≠ ⊥) → (∃ y, f y = 0) → {y : ℤ | f y ≠ ⊤}.Finite →
      (∀ y, f y ≠ ⊤ → 0 ≤ f y ∧ |(y : ℝ)| ≤ scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') →
      P {ω | ¬ ∀ (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a) (cutSite (k ^
        19) m b))
          (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) 0 a') (cutSite (k ^ 19) m b')),
          IsLayeredWalk (k ^ 19) 0 m π → IsLayeredWalk (k ^ 19) 0 m π' →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π ≤ layeredValue μ t' (k ^ 19) 0 m f (fun _
            => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          pricedCost μ t' (k ^ 19) 0 m f (fun _ => 0) ω π' ≤ layeredValue μ t' (k ^ 19) 0 m f (fun
            _ => 0) ω +
            ((((k : ℝ) ^ 20) ^ (-e) * scaleR μ ((m * k ^ 19 : ℕ) : ℝ) t' : ℝ) : EReal) →
          (∀ c : ℤ, ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) ≤ ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) →
            ((c * (k ^ 19 : ℕ) : ℤ) : ℝ) ≤
              ((m * k ^ 19 : ℕ) : ℝ) - ((m * k ^ 19 : ℕ) : ℝ) * ((k : ℝ) ^ 20) ^ (-he) →
            |((walkCutHeight (k ^ 19) c π - walkCutHeight (k ^ 19) c π' : ℤ) : ℝ)| ≤
              ((k : ℝ) ^ 20) ^ (-he) * scaleW μ ((m * k ^ 19 : ℕ) : ℝ) t') ∧
          ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧
            ((m * k ^ 19 : ℕ) : ℝ) / 4 ≤ (edgeMidpoint e).1 ∧
            (edgeMidpoint e).1 ≤ ((m * k ^ 19 : ℕ) : ℝ) / 3} ≤
        ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-he)))
    (h_levelGap_le_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000),
    ∃ B' : ℝ, 0 < B' ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((k : ℝ) ^ 20) ^ B' * ((k : ℝ) ^ 20) ^ (h₀ / 40000) * scaleR μ ((k : ℝ) ^ 20) t)
    (h_siteLambda_early_eq_zero : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          ((o.1 * k ^ 19 : ℕ) : ℝ) < ((k : ℝ) ^ 20) ^ (1 - h₀ / 16) →
          siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o = 0)
    (h_siteLambda_pos_mem_encounterSet : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000) (B₀ : ℝ) (_hB₀ : 0 < B₀),
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ lam₁ υ : ℝ, 0 < lam₁ → lam₁ < 1 / 20 → 0 < υ → υ < lam₁ / 2 →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧ ∀ ω ∈ G,
        ∀ o : Site, o.1 < pr.m → |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2 →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ ((o.1 * k ^ 19 : ℕ) : ℝ) →
          2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((pr.m - o.1) * k ^ 19 : ℕ) : ℝ) →
          0 < siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^
            19)) ω o →
          ((o.1 : ℤ), o.2) ∈ encounterSet μ t (k ^ 20) (k ^ 19) 0 pr.m (problemInitPrice μ t pr)
            (problemFinalPrice μ t pr) (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
            (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) (primaryField ω))
    (h_ae_existsUnique_isLexOptimal : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
      F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls,
        (∃! W : FullWalk ((k ^ 19)) pr.m, IsLexOptimal μ t ((k ^ 19)) pr J ω W) ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊥ ∧
        levelMin μ t ((k ^ 19)) pr J (primaryField ω) ≠ ⊤)
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_setLIntegral_encounterSet_card_le_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (lam₁ υ A₀ : ℝ) (_hlam₁ : 0 < lam₁) (_hlam₁' : lam₁ <
      1 / 20)
    (_hυ : 0 < υ) (_hυ' : υ < lam₁ / 2) (_hA₀ : 1 ≤ A₀),
    ∀ b : ℝ, 0 < b → ∀ CB : ℝ, 0 < CB → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ f g : Fin 2 → ℤ → EReal,
      (∀ J, ∀ᵐ ω ∂P, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      ∀ B : Set (Config 1), P B ≤ ENNReal.ofReal (CB * ((k ^ 20 : ℕ) : ℝ) ^ (-b)) →
      ∫⁻ ω in B, ((encounterSet μ t (k ^ 20) (k ^ 19) i₀ i₁ f g
          (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀) (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) ω).card :
            ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (C * ((k ^ 20 : ℕ) : ℝ) ^ (-(b / 4))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ →
      ∃ c₄ C : ℝ, 0 < c₄ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤
        1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      (∀ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
        3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
            h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
        Integrable (fun ω => siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t
          B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧
      ∑ o ∈ ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^
        3)).filter
          fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet
            h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k
            ^ 19)) ω o ∂sampleLaw F ≤
        C * ((k : ℝ) ^ 20) ^ (-c₄) :=
  siteLambda_outside_le_of_inputs_core h_long_tight h_levelGap_le_holdsWOP
    h_siteLambda_early_eq_zero h_siteLambda_pos_mem_encounterSet h_ae_existsUnique_isLexOptimal
    h_ae_levelMin_eq h_respTilt_slope_scales_of_useful h_scaleR_growth
    h_setLIntegral_encounterSet_card_le_of_useful F hU P hP μ hμ

end FPPCurvature
