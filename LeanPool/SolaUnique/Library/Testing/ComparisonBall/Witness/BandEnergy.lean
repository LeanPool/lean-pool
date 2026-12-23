/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ComparisonBall.Witness.SuperharmonicWitness
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Precise
public import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Concentrated

/-!
# Energy on a height band of the comparison witness

Testing with a height ramp and a spatial cutoff bounds the energy between
the two ramp levels.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### The band estimate -/

/-- The ramp `t ↦ (min(t, 2a) - a)₊ = min a (max 0 (t - a))`. -/
noncomputable def KB2_ramp (a t : ℝ) : ℝ := min a (max 0 (t - a))

theorem KB2_ramp_lipschitz (a : ℝ) : LipschitzWith 1 (KB2_ramp a) := by
  have h1 : LipschitzWith 1 (fun t : ℝ => t - a) := LipschitzWith.of_dist_le_mul fun s t => by
    simp [Real.dist_eq]
  exact (h1.const_max 0).const_min a

theorem KB2_ramp_mono (a : ℝ) : Monotone (KB2_ramp a) := fun s t hst =>
  min_le_min_left _ (max_le_max_left _ (by linarith))

theorem KB2_ramp_of_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ a) : KB2_ramp a t = 0 := by
  unfold KB2_ramp
  rw [max_eq_left (by linarith), min_eq_right ha]

theorem KB2_ramp_of_ge {a t : ℝ} (ha : 0 ≤ a) (ht : 2 * a ≤ t) : KB2_ramp a t = a := by
  unfold KB2_ramp
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem KB2_ramp_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ KB2_ramp a t :=
  le_min ha (le_max_left _ _)

theorem KB2_ramp_le (a t : ℝ) : KB2_ramp a t ≤ a := min_le_left _ _

theorem KB2_deriv_ramp {a t : ℝ} (h1 : a < t) (h2 : t < 2 * a) : deriv (KB2_ramp a) t = 1 := by
  have heq : KB2_ramp a =ᶠ[𝓝 t] fun s => s - a := by
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    unfold KB2_ramp
    rw [max_eq_right (by linarith [hs.1]), min_eq_right (by linarith [hs.2])]
  rw [heq.deriv_eq]
  simp

/-- For `t ≥ 0`, the ramp is the difference of the truncations at heights `2a` and `a`. -/
theorem KB2_ramp_trunc {a t : ℝ} (ha : 0 < a) (h2a : 0 < 2 * a) (ht : 0 ≤ t) :
    trunc (2 * a) h2a t - trunc a ha t = KB2_ramp a t := by
  unfold trunc KB2_ramp
  rcases le_total t a with h | h
  · rw [min_eq_left (by linarith : t ≤ 2 * a), min_eq_left h, max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right ha.le]
    ring
  rcases le_total t (2 * a) with h' | h'
  · rw [min_eq_left h', min_eq_right h, max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h', min_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_left (by linarith)]
    ring

theorem KB2_deriv_ramp_of_lt {a t : ℝ} (ha : 0 ≤ a) (ht : t < a) : deriv (KB2_ramp a) t = 0 := by
  have heq : KB2_ramp a =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact KB2_ramp_of_le ha (le_of_lt hs)
  rw [heq.deriv_eq]
  simp

/-- At the kink `t = a` the ramp is not differentiable, so its derivative is `0`. -/
theorem KB2_deriv_ramp_self {a : ℝ} (ha : 0 < a) : deriv (KB2_ramp a) a = 0 := by
  by_contra hne
  have hd : DifferentiableAt ℝ (KB2_ramp a) a := by
    by_contra h
    exact hne (deriv_zero_of_not_differentiableAt h)
  have h1 : HasDerivWithinAt (KB2_ramp a) 0 (Set.Icc (a - 1) a) a :=
    (hasDerivWithinAt_const a (Set.Icc (a - 1) a) (0 : ℝ)).congr
      (fun t ht => KB2_ramp_of_le ha.le ht.2) (KB2_ramp_of_le ha.le le_rfl)
  have h2 : HasDerivWithinAt (KB2_ramp a) 1 (Set.Icc a (2 * a)) a :=
    ((hasDerivAt_id a).sub_const a).hasDerivWithinAt.congr
      (fun t ht => by
        unfold KB2_ramp
        rw [max_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.2])]
        rfl)
      (by rw [KB2_ramp_of_le ha.le le_rfl]; simp)
  have e1 := (uniqueDiffOn_Icc (by linarith : a - 1 < a) a ⟨by linarith, le_rfl⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt h1
  have e2 := (uniqueDiffOn_Icc (by linarith : a < 2 * a) a ⟨le_rfl, by linarith⟩).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt h2
  rw [e1] at e2
  exact zero_ne_one e2

theorem KB2_ramp_pos {a t : ℝ} (ha : 0 < a) (ht : a < t) : 0 < KB2_ramp a t :=
  lt_min ha (lt_max_of_lt_right (by linarith))

theorem KB2_ramp_trunc_eq {a : ℝ} (ha : 0 < a) (h2a : 0 < 2 * a) (t : ℝ) :
    KB2_ramp a (trunc (2 * a) h2a t) = KB2_ramp a t := by
  unfold trunc
  rcases le_or_gt (2 * a) t with h1 | h1
  · rw [min_eq_right h1, max_eq_right (by linarith), KB2_ramp_of_ge ha.le le_rfl,
      KB2_ramp_of_ge ha.le h1]
  rcases le_or_gt t (-(2 * a)) with h2 | h2
  · rw [min_eq_left h1.le, max_eq_left h2, KB2_ramp_of_le ha.le (by linarith),
      KB2_ramp_of_le ha.le (by linarith)]
  · rw [min_eq_left h1.le, max_eq_right h2.le]

/-- A constant function has the zero weak gradient on any open set. -/
theorem KB2_hasWeakGradient_const {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (c : ℝ) :
    HasWeakGradient Ω (fun _ => c) (fun _ => 0) := by
  intro i φ hφ hc hs
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    hdφ.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have i3 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hz : ∫ x, fderiv ℝ φ x (Pi.single i 1) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1 : ℝ))
      (g := φ) (v := Pi.single i 1) (by simp)
      (by simpa using i1) (by simpa using i3) (fun x _ => differentiableAt_const _)
      (fun x _ => hφ.differentiable (by simp) x)
    simpa using h
  have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ φ x (Pi.single i 1) =
      ∫ x, fderiv ℝ φ x (Pi.single i 1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hs (tsupport_fderiv_subset ℝ h))
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨(i1.const_mul c).integrableOn, by simp, ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  rw [integral_const_mul, e1, hz, mul_zero]

/-- The union of two polar sets is polar. -/
theorem KB2_isPolar_union {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {A B : Set (Fin n → ℝ)}
    (hA : IsPolar p A) (hB : IsPolar p B) : IsPolar p (A ∪ B) := by
  have hsub : A ∪ B ⊆ ⋃ j : ℕ, if j = 0 then A else B :=
    Set.union_subset (Set.subset_iUnion_of_subset 0 (by simp))
      (Set.subset_iUnion_of_subset 1 (by simp))
  refine le_antisymm ((Capacity.wholeCap_mono hp hsub).trans
    ((Capacity.wholeCap_iUnion_le hp _).trans_eq (tsum_eq_zero_iff.2 fun j => ?_))) bot_le
  split_ifs
  exacts [hA, hB]

theorem KB2_isPolar_mono {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {A B : Set (Fin n → ℝ)}
    (h : A ⊆ B) (hB : IsPolar p B) : IsPolar p A :=
  le_antisymm ((Capacity.wholeCap_mono hp h).trans_eq hB) bot_le

/-- The truncation `T_k U` of the DMOP representative is the cap `min(w, k)` of the
superharmonic envelope quasi everywhere on `Ω`: both are the quasi continuous representative of
the zero-trace truncation `v`. -/
theorem KB2_qe_cap {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : Positive.StructureOn Ω p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {w : (Fin n → ℝ) → EReal} (hsh : Positive.IsSuperharmonic Ω p b w) (k : ℝ)
    (v : SobolevSpace Ω p) (hv0 : v ∈ zeroTraceSubspace Ω p) (U : (Fin n → ℝ) → EReal)
    (hcap : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => (min (w x) (k : EReal)).toReal)
    (hqe : ∀ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
      vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
        (fun x => vt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x =>
      (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal = (min (w x) (k : EReal)).toReal)
          := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith [hp.1, hp.2]
    exact_mod_cast this
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  obtain ⟨f, -, ⟨hfqc, hfae⟩, -⟩ := Capacity.exists_preciseRep hn hp1 (Z ⟨v, hv0⟩)
  have hfv : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
    filter_upwards [ae_restrict_of_ae (s := (Ω : Set (Fin n → ℝ))) hfae,
      ae_restrict_of_ae (s := (Ω : Set (Fin n → ℝ))) (hZ ⟨v, hv0⟩).1,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3
    rw [h1, h2, Set.indicator_of_mem h3]
  have hqcS : ∀ S : Set (Fin n → ℝ), IsQuasiContinuousOn p S f := fun S ε hε => by
    obtain ⟨G, hG, hGc, hcont⟩ := hfqc ε hε
    exact ⟨G, hG, hGc, hcont.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ S))⟩
  have h1 := hqe f (hqcS _) hfv
  have h2 := (Positive.upperCap_precise hp hνΛ hb hm hsh k).2.2 f (hfv.trans hcap)
    (fun D _ _ => hqcS _)
  refine KB2_isPolar_mono hp1 ?_ (KB2_isPolar_union hp1 h1 h2)
  rintro x ⟨hxΩ, hx⟩
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hc
  exact hx ((hc.1 hxΩ).symm.trans (hc.2 hxΩ))

/-- The threshold: if `a < e ≤ L₀ + C W` with `2 L₀ ≤ L`, `2 C ≤ L` and `L < a`, then
`a/L < W`. -/
theorem KB2_lt_wolff {L₀ C L a : ℝ} (hL₀ : 0 < L₀) (hC : 0 ≤ C) (hL : 0 < L)
    (hL₀L : 2 * L₀ ≤ L) (hCL : 2 * C ≤ L) (ha : L < a) {e : EReal} {W : ENNReal}
    (h : e ≤ ((ENNReal.ofReal L₀ + ENNReal.ofReal C * W : ENNReal) : EReal))
    (he : (a : EReal) < e) : ENNReal.ofReal (a / L) < W := by
  by_contra hW'
  have hW := not_lt.1 hW'
  have ha0 : 0 < a := by linarith
  have hCa : C * (a / L) ≤ a / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hL two_pos]
    nlinarith
  have hle : ENNReal.ofReal L₀ + ENNReal.ofReal C * W ≤ ENNReal.ofReal a := by
    calc ENNReal.ofReal L₀ + ENNReal.ofReal C * W
        ≤ ENNReal.ofReal L₀ + ENNReal.ofReal C * ENNReal.ofReal (a / L) := by gcongr
      _ = ENNReal.ofReal (L₀ + C * (a / L)) := by
        rw [ENNReal.ofReal_add hL₀.le (by positivity), ENNReal.ofReal_mul hC]
      _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : e ≤ (a : EReal) := by
    refine h.trans ?_
    rw [← max_eq_left ha0.le, ← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hle
  exact absurd (he.trans_le h2) (lt_irrefl _)

/-- The band estimate `ν ∫_{λ < w < 2λ} |G|^p ≤ λ μ{W^μ(·, r) > λ/L}` for `λ > L`,
`L = max 1 (max (2 L₀) (2 C))`. -/
theorem KB2_band (p ν Λ : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ)) (hν : 0 < ν)
    (hΛ : 0 < Λ) (C : ℝ) (hC : 1 ≤ C)
    (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 < R) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (hb : Positive.StructureOn (euclidBall x₀ (4 * R)) p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))
    (hfin : IsFiniteMeasure μ) (hn2 : 2 ≤ n) (hp1 : 1 < p)
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal)
    (hd : IsCapacitaryDecomposition p Problem.dirichlet (euclidBall x₀ (4 * R))
      (KB2_isBounded_ball rfl) μ.toSignedMeasure μd μp μm)
    (hT : DMOP.IsTail hn2 (euclidBall x₀ (4 * R)) (KB2_isBounded_ball rfl) p hp1 b μd μp μm u G U)
    (w : (Fin n → ℝ) → EReal) (G'' : (Fin n → ℝ) → (Fin n → ℝ))
    (hsh : Positive.IsSuperharmonic (euclidBall x₀ (4 * R)) p b w)
    (hri : Positive.IsRieszMeasure (euclidBall x₀ (4 * R)) b w μ)
    (hnn : ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)), 0 ≤ w x)
    (hwae : w =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      (fun x => ((u x : ℝ) : EReal)))
    (hG''G : G'' =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))] G)
    (r : ℝ) (L₀ : ℝ) (hL₀ : 0 < L₀)
    (hup : ∀ x ∈ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
      w x ≤ ((ENNReal.ofReal L₀ +
        ENNReal.ofReal C * wolff p (by linarith) (μ.map Subtype.val) x r : ENNReal) : EReal)) :
    ∀ lam : ℝ, max 1 (max (2 * L₀) (2 * C)) < lam →
      ENNReal.ofReal ν *
          ∫⁻ x in {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)},
            ENNReal.ofReal (len (G'' x)) ^ p
            ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal lam * μ {y | ENNReal.ofReal (lam / max 1 (max (2 * L₀) (2 * C))) <
          wolff p (by linarith) (μ.map Subtype.val) (y : Fin n → ℝ) r} := by
  intro lam hlam
  have hL₀L : 2 * L₀ ≤ max 1 (max (2 * L₀) (2 * C)) := le_max_of_le_right (le_max_left _ _)
  have hCL : 2 * C ≤ max 1 (max (2 * L₀) (2 * C)) := le_max_of_le_right (le_max_right _ _)
  have hL1 : (1 : ℝ) ≤ max 1 (max (2 * L₀) (2 * C)) := le_max_left _ _
  generalize max 1 (max (2 * L₀) (2 * C)) = L at hlam hL₀L hCL hL1 ⊢
  have hLpos : 0 < L := by linarith
  have hlam0 : 0 < lam := by linarith
  have hk2 : 0 < 2 * lam := by linarith
  have hΩv : volume (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) ≠ ⊤ :=
    (KB2_isBounded_ball (Ω := euclidBall x₀ (4 * R)) rfl).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩv
  obtain ⟨hnnu, hμm, hprod⟩ := DMOP.nonneg_product_on_ball hn2 _ (KB2_isBounded_ball rfl) p hp1
    hpn.le x₀ (4 * R) (by linarith) rfl b ν Λ (fun _ => 0) hb.2.1 hν hΛ MemLp.zero'
    (KB2_field hb hm) ⟨μ, hfin⟩ μd μp μm hd hT
  obtain ⟨E, hE, hEpol, hEp⟩ := hd.2.2.2.1
  obtain ⟨hμp, hμd⟩ := KB2_split μ μd μp μm hd.1 hμm hE (hd.2.1 E hE hEpol) hEp
  have hvi : ∀ f : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) → ℝ,
      ∫ᵛ x, f x ∂<•μd = ∫ x, f x ∂(μ.restrict Eᶜ) := fun f => by
    rw [hμd]
    exact VectorMeasure.integral_toSignedMeasure
  -- The product identity with the ramp `(min(t, 2λ) - λ)₊` and `φ = 1`.
  obtain ⟨v2, hv20, hv2v, -, hv2q⟩ := hT.1.2.2.2.2 (2 * lam) hk2
  obtain ⟨v1, hv10, hv1v, -, -⟩ := hT.1.2.2.2.2 lam hlam0
  have hzv : (v2 - v1).value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => KB2_ramp lam (u x) * (fun _ => (1 : ℝ)) x := by
    have hsub : (v2 - v1).value = v2.value - v1.value := rfl
    filter_upwards [hv2v, hv1v, hnnu, Lp.coeFn_sub v2.value v1.value] with x h1 h2 h3 h4
    rw [hsub, h4, Pi.sub_apply, h1, h2, KB2_ramp_trunc hlam0 hk2 h3, mul_one]
  obtain ⟨hI1, -, -, -, hId⟩ := hprod ((n : ℝ) + 1) (by linarith) (fun _ => 1) (fun _ => 0)
    (KB2_ramp lam) (2 * lam) hk2
    ⟨memLp_const 1, MemLp.zero', KB2_hasWeakGradient_const 1⟩ (memLp_top_const 1)
    continuousOn_const ⟨1, KB2_ramp_lipschitz lam⟩
    (fun t ht => by rw [KB2_ramp_of_ge hlam0.le ht, KB2_ramp_of_ge hlam0.le le_rfl])
    (fun t ht => by rw [KB2_ramp_of_le hlam0.le (by linarith),
      KB2_ramp_of_le hlam0.le (by linarith)])
    ⟨v2 - v1, sub_mem hv20 hv10, hzv⟩
  have hdot0 : ∀ x, dot (b x (G x)) (0 : Fin n → ℝ) = 0 := fun x => by simp [dot]
  simp only [hdot0, mul_zero, integral_zero, add_zero, mul_one] at hId hI1
  rw [KB2_ramp_of_ge hlam0.le le_rfl, hvi, hμp, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ] at hId
  clear hprod
  -- On the diffuse part, `T_{2λ} U = min(w, 2λ)` a.e.
  have hb' := KB2_structureOn_mono hb (le_max_right ν Λ)
  have hcap2 : v2.value =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => (min (w x) ((2 * lam : ℝ) : EReal)).toReal := by
    filter_upwards [hv2v, hwae, hnnu] with x h1 h2 h3
    rw [h1, h2, KB2_toReal_min_coe]
    unfold trunc
    exact max_eq_right (le_min (by linarith) (by linarith))
  have hqe := KB2_qe_cap ⟨hp, hpn⟩ ⟨hν, le_max_left ν Λ⟩ hb' hm hsh (2 * lam) v2 hv20 U hcap2
    hv2q
  have hdiff : ∀ E' : Set ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))),
      MeasurableSet E' → IsPolar p (Subtype.val '' E') → (μ.restrict Eᶜ) E' = 0 := by
    intro E' hE' hpol
    have h0 := SignedMeasure.null_of_totalVariation_zero μd (hd.2.1 E' hE' hpol)
    rw [hμd, Measure.toSignedMeasure_apply_measurable hE'] at h0
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hae : ∀ᵐ y : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) ∂(μ.restrict Eᶜ),
      (max ((-(2 * lam) : ℝ) : EReal) (min ((2 * lam : ℝ) : EReal)
        (U (y : Fin n → ℝ)))).toReal = (min (w (y : Fin n → ℝ)) ((2 * lam : ℝ) : EReal)).toReal :=
    Capacity.ae_of_qe_of_diffuse hp1 (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))
      (euclidBall x₀ (4 * R)).isOpen.measurableSet hdiff
      (KB2_isPolar_mono hp1 (by rintro x ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩) hqe)
  -- Where `w > λ`, the potential exceeds `λ/L`.
  have hgt : ∀ y : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))), (lam : EReal) < w y →
      ENNReal.ofReal (lam / L) < wolff p (by linarith) (μ.map Subtype.val) (y : Fin n → ℝ) r :=
    fun y hy => KB2_lt_wolff hL₀ (by linarith) hLpos hL₀L hCL hlam (hup y y.2) hy
  set S := {y : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) |
    ENNReal.ofReal (lam / L) < wolff p (by linarith) (μ.map Subtype.val) (y : Fin n → ℝ) r}
    with hSdef
  set T := toMeasurable (μ.restrict Eᶜ) S with hTdef
  have hgb : ∀ᵐ y : ↥(Problem.dirichlet.carrier (euclidBall x₀ (4 * R))) ∂(μ.restrict Eᶜ),
      KB2_ramp lam (max ((-(2 * lam) : ℝ) : EReal) (min ((2 * lam : ℝ) : EReal)
        (U (y : Fin n → ℝ)))).toReal ≤ T.indicator (fun _ => lam) y := by
    filter_upwards [hae] with y hy
    rw [hy]
    by_cases hwy : (lam : EReal) < w y
    · rw [Set.indicator_of_mem (s := T)
        (subset_toMeasurable (μ.restrict Eᶜ) S (show y ∈ S from hgt y hwy))]
      exact KB2_ramp_le _ _
    · have h0 : 0 ≤ min (w y) ((2 * lam : ℝ) : EReal) :=
        le_min (hnn y y.2) (EReal.coe_nonneg.2 hk2.le)
      have h1 : min (w y) ((2 * lam : ℝ) : EReal) ≤ (lam : EReal) :=
        (min_le_left _ _).trans (not_lt.1 hwy)
      have h2 : (min (w y) ((2 * lam : ℝ) : EReal)).toReal ≤ lam := by
        have := EReal.toReal_le_toReal h1 (ne_bot_of_le_ne_bot (by simp) h0) (EReal.coe_ne_top _)
        rwa [EReal.toReal_coe] at this
      rw [KB2_ramp_of_le hlam0.le h2]
      exact Set.indicator_nonneg (fun _ _ => hlam0.le) _
  -- On the concentrated part `w = +∞` a.e. , so the potential is infinite there.
  have hfinQ : @IsFiniteMeasure ↥(euclidBall x₀ (4 * R)) _ μ := hfin
  have hΩm := (euclidBall x₀ (4 * R)).isOpen.measurableSet
  have hEm : MeasurableSet (Subtype.val '' E : Set (Fin n → ℝ)) := hΩm.subtype_image hE
  have hsplit : μ = μ.restrict Eᶜ + μ.restrict E := by
    rw [add_comm]
    exact (Measure.restrict_add_restrict_compl hE).symm
  have hdiffA : ∀ A : Set (Fin n → ℝ), A ⊆ (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) →
      MeasurableSet A → IsPolar p A → ((μ.restrict Eᶜ).map Subtype.val) A = 0 := by
    intro A _ hA hpol
    rw [Measure.map_apply measurable_subtype_coe hA]
    exact hdiff _ (measurable_subtype_coe hA)
      (KB2_isPolar_mono hp1 (Set.image_preimage_subset _ _) hpol)
  have hcar : ((μ.restrict E).map Subtype.val)
      ((euclidBall x₀ (4 * R) : Set (Fin n → ℝ)) \ Subtype.val '' E) = 0 := by
    rw [Measure.map_apply measurable_subtype_coe (hΩm.diff hEm),
      Measure.restrict_apply (measurable_subtype_coe (hΩm.diff hEm))]
    refine measure_mono_null (fun y hy => ?_) measure_empty
    exact hy.1.2 ⟨y, hy.2, rfl⟩
  have hlf1 : @IsLocallyFiniteMeasure ↥(euclidBall x₀ (4 * R)) _ _ (μ.restrict Eᶜ) :=
    (inferInstance : IsLocallyFiniteMeasure (μ.restrict Eᶜ))
  have hlf2 : @IsLocallyFiniteMeasure ↥(euclidBall x₀ (4 * R)) _ _ (μ.restrict E) :=
    (inferInstance : IsLocallyFiniteMeasure (μ.restrict E))
  have hpc := @concentrated_measure_finite_value_eq_zero n p _ hp hpn ν Λ hν hΛ
    (euclidBall x₀ (4 * R)) b hb hm w μ (μ.restrict Eᶜ) (μ.restrict E) hlf1 hlf2 hsh hri
    ⟨hsplit, hdiffA, Subtype.val '' E, Subtype.coe_image_subset _ _, hEm, hEpol, hcar⟩
  have hES : μ (E \ S) = 0 := by
    refine measure_mono_null (t := {y | w y < ⊤} ∩ E) ?_ ?_
    · rintro y ⟨hyE, hyS⟩
      refine ⟨?_, hyE⟩
      by_contra htop
      have hw : w y = ⊤ := top_le_iff.1 (not_lt.1 htop)
      apply hyS
      have h := hup y y.2
      rw [hw, top_le_iff, EReal.coe_ennreal_eq_top_iff, ENNReal.add_eq_top] at h
      rcases h with h | h
      · exact absurd h ENNReal.ofReal_ne_top
      · rw [ENNReal.mul_eq_top] at h
        rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hSdef, Set.mem_ofPred_eq, h]
          exact ENNReal.ofReal_lt_top
        · exact absurd h ENNReal.ofReal_ne_top
    · rw [← Measure.restrict_apply' hE]
      exact hpc
  -- The real inequality from the product identity.
  have hkey : ∫ x in (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
      deriv (KB2_ramp lam) (u x) * dot (b x (G x)) (G x) ≤
        lam * (μ.restrict Eᶜ).real T + lam * μ.real E := by
    rw [hId]
    refine add_le_add ?_ le_rfl
    calc _ ≤ ∫ y, T.indicator (fun _ => lam) y ∂(μ.restrict Eᶜ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => KB2_ramp_nonneg hlam0.le _)
            ((integrable_const lam).indicator (measurableSet_toMeasurable _ _)) hgb
      _ = lam * (μ.restrict Eᶜ).real T := by
          rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul, mul_comm]
  -- The left side.
  have hFnn : 0 ≤ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      fun x => deriv (KB2_ramp lam) (u x) * dot (b x (G x)) (G x) := by
    filter_upwards [hb.2.2] with x hx
    exact mul_nonneg (KB2_ramp_mono lam).deriv_nonneg
      (le_trans (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (hx (G x)).1)
  have hset : {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)}
      =ᵐ[volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))]
      {x | lam < u x ∧ u x < 2 * lam} := by
    filter_upwards [hwae] with x hx
    change ((lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)) = (lam < u x ∧ u x < 2 * lam)
    rw [hx, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
  have hnms : NullMeasurableSet {x | lam < u x ∧ u x < 2 * lam}
      (volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) :=
    hT.1.1.nullMeasurable measurableSet_Ioo
  have hLHS : ENNReal.ofReal ν *
      ∫⁻ x in {x | (lam : EReal) < w x ∧ w x < ((2 * lam : ℝ) : EReal)},
        ENNReal.ofReal (len (G'' x)) ^ p
        ∂(volume.restrict (euclidBall x₀ (4 * R) : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (∫ x in (euclidBall x₀ (4 * R) : Set (Fin n → ℝ)),
        deriv (KB2_ramp lam) (u x) * dot (b x (G x)) (G x)) := by
    rw [Measure.restrict_congr_set hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal hI1 hFnn]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    filter_upwards [ae_restrict_of_ae hb.2.2, ae_restrict_of_ae hG''G, ae_restrict_mem₀ hnms]
      with x hx hxG hxS
    rw [hxG, KB2_deriv_ramp hxS.1 hxS.2, one_mul,
      ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ len (G x) from Real.sqrt_nonneg _)
        (by linarith),
      ← ENNReal.ofReal_mul hν.le]
    exact ENNReal.ofReal_le_ofReal (hx (G x)).1
  calc _ ≤ _ := hLHS
    _ ≤ ENNReal.ofReal (lam * (μ.restrict Eᶜ).real T + lam * μ.real E) :=
        ENNReal.ofReal_le_ofReal hkey
    _ = ENNReal.ofReal lam * ((μ.restrict Eᶜ) T + μ E) := by
        rw [← mul_add, ENNReal.ofReal_mul hlam0.le,
          ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
          ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal lam * μ S := by
        congr 1
        rw [measure_toMeasurable, Measure.restrict_apply' hE.compl]
        have h1 : μ E = μ (S ∩ E) := by
          refine le_antisymm ((measure_le_inter_add_sdiff μ E S).trans ?_)
            (measure_mono Set.inter_subset_right)
          rw [hES, add_zero, Set.inter_comm]
        rw [h1, add_comm, ← Set.sdiff_eq]
        exact measure_inter_add_sdiff S hE

end PLaplace.Testing
