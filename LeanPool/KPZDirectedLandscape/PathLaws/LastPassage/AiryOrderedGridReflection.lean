/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOrderedGridTimeSymmetries

/-! # Airy ordered grid reflection -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PathLaws.DL

-- Reflection reverses the sorted clock labels; transport the column weight
-- with the same reversal before using the accepted weighted flip identity.
private theorem reflected_weighted_fredholm {d : ℕ} (y : Fin d → ℝ)
    (w : Fin d × ℝ → ℝ) :
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel ((-y (v j).1.rev) - (-y (v i).1.rev))
            (v i).2 (v j).2 * w ((v j).1.rev, (v j).2)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) =
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j => physicalAirySpectralKernel
          (y (v j).1 - y (v i).1) (v i).2 (v j).2 * w (v j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
  let w' : Fin d × ℝ → ℝ := fun v => w (v.1.rev, v.2)
  calc
    _ = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j => physicalAirySpectralKernel
          (y (v j).1.rev - y (v i).1.rev) (v i).2 (v j).2 * w' (v j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
      exact physicalAiryFredholm_time_reflection (fun i => y i.rev) w'
    _ = _ := by
      simpa only [w', Fin.revPerm_apply, mul_comm] using
        physicalAiryFredholmSeries_clock_permutation (Fin.revPerm : Fin d ≃ Fin d) y w volume


-- The literal count mask follows the same reversal as its clock and PGF
-- variable, while the parabolic cutoff is unchanged by negating the clock.
private theorem count_fredholm_reflection {d r : ℕ} (y : Fin d → ℝ)
    (u : Fin d → Fin r → ℝ) (s : Fin (d * r) → ℝ) :
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel ((-y (v j).1.rev) - (-y (v i).1.rev))
            ((v i).2 + (-y (v i).1.rev)^2) ((v j).2 + (-y (v j).1.rev)^2) *
          (1 - ∏ a : Fin r, if u (v j).1.rev a < (v j).2 then
            s (finProdFinEquiv ((v j).1.rev, a)) else 1)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) =
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel (y (v j).1 - y (v i).1)
            ((v i).2 + (y (v i).1)^2) ((v j).2 + (y (v j).1)^2) *
          (1 - ∏ a : Fin r, if u (v j).1 a < (v j).2 then
            s (finProdFinEquiv ((v j).1, a)) else 1)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
  classical
  let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
  let s' : Fin (d * r) → ℝ := fun a => s (e ((e.symm a).1.rev, (e.symm a).2))
  let w : Fin d × ℝ → ℝ := fun p =>
    1 - ∏ a : Fin r, if u p.1 a + (y p.1)^2 < p.2 then s (e (p.1, a)) else 1
  calc
    _ = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j => physicalAirySpectralKernel
          ((-y (v j).1.rev) - (-y (v i).1.rev)) (v i).2 (v j).2 *
            w ((v j).1.rev, (v j).2)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
      apply tsum_congr
      intro m
      congr 1
      have h := parabolic_count_coefficient (m := m) (fun i => -y i.rev)
        (fun i j => u i.rev j) s'
      simp only [s', e, Equiv.symm_apply_apply, neg_sq] at h
      simp only [neg_sq]
      rw [h]
    _ = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j => physicalAirySpectralKernel
          (y (v j).1 - y (v i).1) (v i).2 (v j).2 * w (v j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) :=
      reflected_weighted_fredholm y w
    _ = _ := by
      apply tsum_congr
      intro m
      congr 1
      exact (parabolic_count_coefficient (m := m) y u s).symm


-- Reverse only the clock part of a flattened grid coordinate.
private def reflectedGridIndex (d r : ℕ) : Equiv.Perm (Fin (d * r)) := by
  let f : Fin (d * r) → Fin (d * r) := fun a => finProdFinEquiv
    (((finProdFinEquiv.symm a).1).rev, (finProdFinEquiv.symm a).2)
  have hf : Function.Involutive f := by
    intro a
    simp only [f, Equiv.symm_apply_apply, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply]
  exact hf.toPerm f

private theorem reflectedGridIndex_involutive (d r : ℕ) :
    Function.Involutive (reflectedGridIndex d r) := by
  intro a
  change finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv
    ((finProdFinEquiv.symm a).1.rev, (finProdFinEquiv.symm a).2))).1.rev,
      (finProdFinEquiv.symm (finProdFinEquiv
        ((finProdFinEquiv.symm a).1.rev, (finProdFinEquiv.symm a).2))).2) = a
  simp only [Equiv.symm_apply_apply, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply]

-- The same involution transports a whole count vector.
private def reflectedCountVector (d r : ℕ) : Equiv.Perm (Fin (d * r) → ℕ) := by
  let f : (Fin (d * r) → ℕ) → (Fin (d * r) → ℕ) := fun c a => c (reflectedGridIndex d r a)
  have hf : Function.Involutive f := by
    intro c
    funext a
    exact congrArg c (reflectedGridIndex_involutive d r a)
  exact hf.toPerm f

private theorem reflectedCountVector_involutive (d r : ℕ) :
    Function.Involutive (reflectedCountVector d r) := by
  intro c
  funext a
  exact congrArg c (reflectedGridIndex_involutive d r a)

-- Reindex both the outer sum over counts and the finite product of PGF
-- variables. No summability is needed for this equivalence of tsums.
private theorem reflected_count_pgf_reindex {d r : ℕ}
    (q : (Fin (d * r) → ℕ) → ℝ) (s : Fin (d * r) → ℝ) :
    (∑' c, q (reflectedCountVector d r c) * ∏ a, s a ^ c a) =
      ∑' c, q c * ∏ a, s (reflectedGridIndex d r a) ^ c a := by
  classical
  let E := reflectedCountVector d r
  let P := reflectedGridIndex d r
  calc
    _ = ∑' c, q (E (E c)) * ∏ a, s a ^ (E c) a := by
      exact (E.tsum_eq (fun c => q (E c) * ∏ a, s a ^ c a)).symm
    _ = _ := by
      apply tsum_congr
      intro c
      have hE : E (E c) = c := reflectedCountVector_involutive d r c
      rw [hE]
      congr 1
      change (∏ a, s a ^ c (P a)) = ∏ a, s (P a) ^ c a
      have hh (a : Fin (d * r)) : P (P a) = a := reflectedGridIndex_involutive d r a
      simpa only [hh] using (Equiv.prod_comp P (fun a => s (P a) ^ c a))


-- Reindex the finite rank-bounded orthant together with its mass argument.
private theorem reflected_count_orthant_reindex {d r : ℕ}
    (q : (Fin (d * r) → ℕ) → ℝ) (b : Fin (d * r) → ℕ) :
    (∑ c ∈ Finset.univ.pi (fun a => Finset.Iic (b (reflectedGridIndex d r a))),
      q (fun a => c (reflectedGridIndex d r a) (Finset.mem_univ _))) =
    ∑ c ∈ Finset.univ.pi (fun a => Finset.Iic (b a)),
      q (fun a => c a (Finset.mem_univ a)) := by
  classical
  let P := reflectedGridIndex d r
  let F := fun (c : ∀ a : Fin (d * r), a ∈ (Finset.univ : Finset _) → ℕ)
    (a : Fin (d * r)) (_ : a ∈ (Finset.univ : Finset _)) => c (P a) (Finset.mem_univ _)
  have hP (a : Fin (d * r)) : P (P a) = a := reflectedGridIndex_involutive d r a
  have hFF (c : ∀ a : Fin (d * r), a ∈ (Finset.univ : Finset _) → ℕ) : F (F c) = c := by
    funext a ha
    simp only [F, hP]
  have hmem (c : ∀ a : Fin (d * r), a ∈ (Finset.univ : Finset _) → ℕ) :
      c ∈ Finset.univ.pi (fun a => Finset.Iic (b (P a))) ↔
      F c ∈ Finset.univ.pi (fun a => Finset.Iic (b a)) := by
    simp only [Finset.mem_pi, Finset.mem_Iic, F]
    constructor
    · intro h a _
      simpa only [hP] using h (P a) (Finset.mem_univ _)
    · intro h a _
      simpa only [hP] using h (P a) (Finset.mem_univ _)
  apply Finset.sum_bij' (fun c _ => F c) (fun c _ => F c)
  · intro c hc
    exact (hmem c).mp hc
  · intro c hc
    apply (hmem (F c)).mpr
    simpa only [hFF] using hc
  · intro c hc
    exact hFF c
  · intro c hc
    exact hFF c
  · intro c hc
    rfl


-- Uniqueness identifies the reflected count law once its reindexed PGF
-- agrees with the original count law on the positive unit cube.
private theorem reflected_count_mass_eq {d r : ℕ}
    (p q : (Fin (d * r) → ℕ) → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c)
    (hps : Summable p) (hqs : Summable q)
    (hpm : ∑' c, p c = 1) (hqm : ∑' c, q c = 1)
    (hpgf : ∀ s : Fin (d * r) → ℝ, (∀ a, 0 < s a) → (∀ a, s a ≤ 1) →
      (∑' c, p c * ∏ a, s (reflectedGridIndex d r a) ^ c a) =
        ∑' c, q c * ∏ a, s a ^ c a) :
    (fun c => p (reflectedCountVector d r c)) = q := by
  let E := reflectedCountVector d r
  have hs : Summable (fun c => p (E c)) := E.summable_iff.mpr hps
  have hm : (∑' c, p (E c)) ≤ 1 := (E.tsum_eq p).trans_le hpm.le
  apply multicount_eq_of_pgf (d * r) _ q (fun c => hp (E c)) hq hs hqs hm hqm.le
  intro s hs₀ hs₁
  exact (reflected_count_pgf_reindex p s).trans (hpgf s hs₀ hs₁)


-- Use the two actual finite-CDF witnesses and identify their orthant sums
-- after transporting the reflected count vector back to the original labels.
private theorem reflected_finite_cdf_common_limit {d r : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y) (rank : Fin d → Fin r → ℕ)
    (u : Fin d → Fin r → ℝ) :
    let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
    let cdf (t : Fin d → ℝ) (R : Fin d → Fin r → ℕ)
        (v : Fin d → Fin r → ℝ) (m : ℕ) :=
      if h : ∀ a : Fin (d * r), R (e.symm a).1 (e.symm a).2 < m + 1 then
        (rescaledBrownianMelonLaw (⟨m+1, Nat.zero_lt_succ m⟩ : ℕ+)).toMeasure.real
          {f | ∀ a : Fin (d * r), f ⟨R (e.symm a).1 (e.symm a).2, h a⟩
            (t (e.symm a).1) ≤ v (e.symm a).1 (e.symm a).2}
      else 0
    ∃ p : ℝ, Tendsto (cdf y rank u) atTop (𝓝 p) ∧
      Tendsto (cdf (fun i => -y i.rev) (fun i j => rank i.rev j)
        (fun i j => u i.rev j)) atTop (𝓝 p) := by
  classical
  intro e cdf
  have hy' : StrictMono (fun i : Fin d => -y i.rev) := by
    intro i j hij
    exact neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))
  obtain ⟨q, hq, hqs, hqm, hcq, hpgfq⟩ :=
    tendsto_rescaledBrownianMelonLaw_finite_cdf y hy rank u
  obtain ⟨p, hp, hps, hpm, hcp, hpgfp⟩ :=
    tendsto_rescaledBrownianMelonLaw_finite_cdf (fun i => -y i.rev) hy'
      (fun i j => rank i.rev j) (fun i j => u i.rev j)
  have hindex (i : Fin d) (j : Fin r) :
      reflectedGridIndex d r (finProdFinEquiv (i,j)) = finProdFinEquiv (i.rev,j) := by
    change finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.rev,
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
    simp only [Equiv.symm_apply_apply]
  -- The reflected PGF uses the same reversal as the reflected count vector.
  have heq : (fun c => p (reflectedCountVector d r c)) = q := by
    apply reflected_count_mass_eq p q hp hq hps hqs hpm hqm
    intro s hs hs1
    let s' : Fin (d * r) → ℝ := fun a => s (reflectedGridIndex d r a)
    have hs' : ∀ a, 0 < s' a := fun a => hs _
    have hs1' : ∀ a, s' a ≤ 1 := fun a => hs1 _
    have h := (hpgfp s' hs' hs1').2
    have h' := (hpgfq s hs hs1).2
    calc
      _ = _ := h
      _ = _ := ?_
      _ = _ := h'.symm
    dsimp only
    simp only [s', hindex]
    exact count_fredholm_reflection y u s
  -- Reindex the bounded rank orthant with the same involution.
  let b : Fin (d * r) → ℕ := fun a => rank (e.symm a).1 (e.symm a).2
  let P := reflectedGridIndex d r
  let E := reflectedCountVector d r
  have hP (a : Fin (d * r)) : P (P a) = a := reflectedGridIndex_involutive d r a
  have hdecode (a : Fin (d * r)) :
      b (P a) = rank (e.symm a).1.rev (e.symm a).2 := by
    change rank (finProdFinEquiv.symm (finProdFinEquiv
      ((finProdFinEquiv.symm a).1.rev, (finProdFinEquiv.symm a).2))).1
      (finProdFinEquiv.symm (finProdFinEquiv
      ((finProdFinEquiv.symm a).1.rev, (finProdFinEquiv.symm a).2))).2 = _
    simp only [Equiv.symm_apply_apply, e]
  have hortho := reflected_count_orthant_reindex (fun c => p (E c)) b
  change (∑ c ∈ Finset.univ.pi (fun a => Finset.Iic (b (P a))),
      p (fun a => c (P (P a)) (Finset.mem_univ _))) =
    ∑ c ∈ Finset.univ.pi (fun a => Finset.Iic (b a)),
      p (fun a => c (P a) (Finset.mem_univ _)) at hortho
  simp only [hP, hdecode] at hortho
  refine ⟨_, hcq, ?_⟩
  convert hcp using 2
  rw [← heq]
  change (∑ c ∈ Finset.univ.pi (fun a => Finset.Iic (b a)),
      p (fun a => c (P a) (Finset.mem_univ _))) =
    ∑ c ∈ Finset.univ.pi (fun a => Finset.Iic
      (rank (e.symm a).1.rev (e.symm a).2)),
      p (fun a => c a (Finset.mem_univ _))
  exact hortho.symm


-- The common finite CDF limit is also the limit of both actual grid
-- rectangles, after reversing the reflected rectangle corner.
private theorem reflected_rectangles_common_limit {d r N : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y) (rank : Fin d → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (a : Fin (d * r) → ℝ) :
    ∃ p : ℝ≥0∞,
      Tendsto (fun m => (orderedRectangleLaw y rank hN m).toMeasure
        (Set.pi Set.univ (fun i => Set.Iic (a i)))) atTop (𝓝 p) ∧
      Tendsto (fun m =>
        (orderedRectangleLaw (fun i : Fin d => -y i.rev)
          (fun i j => rank i.rev j) (fun i j => hN i.rev j) m).toMeasure
        (Set.pi Set.univ (fun i => Set.Iic (a (reflectedGridIndex d r i))))) atTop (𝓝 p) := by
  classical
  let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
  let u : Fin d → Fin r → ℝ := fun i j => a (e (i,j))
  let b : Fin (d * r) → ℝ := fun i => a (reflectedGridIndex d r i)
  obtain ⟨p, hp, hp'⟩ := reflected_finite_cdf_common_limit y hy rank u
  have hreal : Tendsto (fun m => (orderedRectangleLaw y rank hN m).toMeasure.real
      (Set.pi Set.univ (fun i => Set.Iic (a i)))) atTop (𝓝 p) := by
    have h := hp.comp (tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards with m
    have hr : ∀ i : Fin (d * r), rank (e.symm i).1 (e.symm i).2 < (m + N)+1 := by
      intro i
      have h := hN (e.symm i).1 (e.symm i).2
      omega
    simp only [Function.comp_def]
    rw [ordered_rectangle_real_eq_cdf]
    dsimp only [e] at hr
    rw [dite_eq_left hr]
    simp only [u, e, Prod.mk.eta, Equiv.apply_symm_apply]
  have hreal' : Tendsto (fun m =>
      (orderedRectangleLaw (fun i : Fin d => -y i.rev)
        (fun i j => rank i.rev j) (fun i j => hN i.rev j) m).toMeasure.real
        (Set.pi Set.univ (fun i => Set.Iic (b i)))) atTop (𝓝 p) := by
    have h := hp'.comp (tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards with m
    have hr : ∀ i : Fin (d * r), rank (e.symm i).1.rev (e.symm i).2 < (m + N)+1 := by
      intro i
      have h := hN (e.symm i).1.rev (e.symm i).2
      omega
    simp only [Function.comp_def]
    rw [ordered_rectangle_real_eq_cdf]
    dsimp only [e] at hr
    rw [dite_eq_left hr]
    rfl
  refine ⟨ENNReal.ofReal p, ?_, ?_⟩
  · have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    convert h using 1
    funext m
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal'
    convert h using 1
    funext m
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm


/-- The ordered DOV `T:airy-line` grid weak limit is invariant under time
reflection. The proof uses `tendsto_rescaledBrownianMelonLaw_finite_cdf`,
`multicount_eq_of_pgf`, and `physicalAiryFredholm_time_reflection`. -/
theorem orderedRectangleLaw_tendsto_time_reflection {d r N : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y)
    (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1)
    (G : ProbabilityMeasure (Fin (d * r) → ℝ))
    (hG : Tendsto (orderedRectangleLaw y rank hN) atTop (𝓝 G)) :
    let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
    Tendsto (fun m =>
      (orderedRectangleLaw (N := N) (fun i : Fin d => -y i.rev)
        (fun i j => rank i.rev j) (fun i j => hN i.rev j) m).map
        (fun v a => v (e ((e.symm a).1.rev, (e.symm a).2))))
      atTop (𝓝 G) := by
  classical
  intro e
  let P := reflectedGridIndex d r
  let T : (Fin (d * r) → ℝ) → (Fin (d * r) → ℝ) := fun v a => v (P a)
  have hP (a : Fin (d * r)) : P (P a) = a := reflectedGridIndex_involutive d r a
  have hT : Continuous T := continuous_pi fun a => continuous_apply (P a)
  have hy' : StrictMono (fun i : Fin d => -y i.rev) := by
    intro i j hij
    exact neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))
  obtain ⟨Q, hQ, _⟩ := ordered_grid_weak_limit (fun i => -y i.rev) hy'
    (fun i j => rank i.rev j) (fun i j => hN i.rev j)
  have hmap : Tendsto (fun m =>
      (orderedRectangleLaw (fun i : Fin d => -y i.rev)
        (fun i j => rank i.rev j) (fun i j => hN i.rev j) m).map T)
      atTop (𝓝 (Q.map T)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hT
  have hpre (μ : ProbabilityMeasure (Fin (d * r) → ℝ)) (a : Fin (d * r) → ℝ) :
      (μ.map T).toMeasure (Set.pi Set.univ (fun i => Set.Iic (a i))) =
      μ.toMeasure (Set.pi Set.univ (fun i => Set.Iic (a (P i)))) := by
    have hs : MeasurableSet (Set.pi Set.univ (fun i => Set.Iic (a i))) :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hT.measurable hs]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, T]
    constructor <;> intro h i <;> simpa only [hP] using h (P i)
  -- The common finite rectangle limits identify both weak laws at their
  -- common continuity corners, including when atoms occur elsewhere.
  have hEQ : Q.map T = G := by
    apply probabilityMeasure_eq_of_common_continuity_rectangles
    intro a ha hb
    obtain ⟨p, hp, hp'⟩ := reflected_rectangles_common_limit y hy rank hN a
    have hpmap : Tendsto (fun m =>
        ((orderedRectangleLaw (fun i : Fin d => -y i.rev)
          (fun i j => rank i.rev j) (fun i j => hN i.rev j) m).map T).toMeasure
          (Set.pi Set.univ (fun i => Set.Iic (a i)))) atTop (𝓝 p) := by
      simpa only [hpre] using hp'
    exact (lower_rectangle_limit_eq_of_tendsto hmap a ha hpmap).symm.trans
      (lower_rectangle_limit_eq_of_tendsto hG a hb hp)
  exact hEQ ▸ hmap

end PathLaws.DL
