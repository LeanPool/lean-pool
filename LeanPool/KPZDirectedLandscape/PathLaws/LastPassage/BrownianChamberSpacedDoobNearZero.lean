/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSpacedDoobReferenceMoments

/-! # Compact scaling bounds for spaced Brownian chamber paths -/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped NNReal ENNReal

/-- Compact parabolic scaling multiplies the path supremum by at most the
spatial scale, using `brownianChamberCompactScale_apply`. -/
theorem brownianChamberCompactScale_norm_le {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (T : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖brownianChamberCompactScale a ha T X‖ ≤ (a : ℝ) * ‖X‖ := by
  -- Bound each output evaluation by the input supremum at its rescaled time.
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg a.val_nonneg (norm_nonneg X))).2
  intro i
  apply (ContinuousMap.norm_le _ (mul_nonneg a.val_nonneg (norm_nonneg X))).2
  intro u
  rw [brownianChamberCompactScale_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ)
    ≤ a from a.coe_nonneg)]
  exact mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm X i)) a.val_nonneg

/-- The compact Doob supremum moment scales at most linearly with the spatial
scale, by `brownianChamberDoobPathLaw_map_scale`. -/
theorem brownianChamberDoobPathLaw_scaled_moment_le {n : ℕ} (a : ℝ≥0)
    (ha : 0 < a) (T : ℝ≥0) (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw (a ^ 2 * T)
      (brownianChamberScale a ha x)) ≤
      ENNReal.ofReal (a : ℝ) * (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw T x) := by
  -- Pull the test function back through the exact compact scaling law.
  rw [← brownianChamberDoobPathLaw_map_scale a ha T x,
    lintegral_map measurable_norm.ennreal_ofReal (measurable_brownianChamberCompactScale a ha T)]
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal ((a : ℝ) * ‖X‖) ∂brownianChamberDoobPathLaw T x :=
      lintegral_mono fun X => ENNReal.ofReal_le_ofReal (brownianChamberCompactScale_norm_le a ha T
        X)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ a from a.coe_nonneg)]
      rw [lintegral_const_mul _ measurable_norm.ennreal_ofReal]

/-- The first compact window for a spaced start is bounded by the spatial
scale times the fixed unit-start moment, by
`brownianChamberDoobPathLaw_scaled_moment_le` and
`brownianChamberDoobPathLaw_unit_moment`. -/
theorem brownianChamberDoobPathLaw_spaced_initial_moment {n : ℕ} :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (a : ℝ≥0) (ha : 0 < a),
      (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw (a ^ 2)
        ⟨fun i : Fin n => (a : ℝ) * (i : ℝ),
          strictMono_spaced_start (by exact_mod_cast ha)⟩) ≤ ENNReal.ofReal (a : ℝ) * C := by
  -- Fix the unit-spacing reference law and its finite moment.
  let x : BrownianChamber n := ⟨fun i => (1 : ℝ) * (i : ℝ),
    strictMono_spaced_start (by norm_num)⟩
  refine ⟨∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw 1 x,
    brownianChamberDoobPathLaw_unit_moment x, ?_⟩
  intro a ha
  -- Scale the unit interval and its start by the same positive factor.
  have hx : brownianChamberScale a ha x =
      (⟨fun i : Fin n => (a : ℝ) * (i : ℝ),
        strictMono_spaced_start (by exact_mod_cast ha)⟩ : BrownianChamber n) := by
    apply Subtype.ext
    funext i
    simp only [brownianChamberScale, x, one_mul]
  have h := brownianChamberDoobPathLaw_scaled_moment_le a ha 1 x
  rw [mul_one, hx] at h
  exact h

/-- Restricting a compact chamber path to its prefix cannot increase its
supremum norm, by `brownianChamberPathRestrict`. -/
theorem brownianChamberPathRestrict_norm_le {n : ℕ} (s q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ)) :
    ‖brownianChamberPathRestrict s q X‖ ≤ ‖X‖ := by
  -- Every prefix evaluation is also an evaluation of the full path.
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2
  intro i
  apply (ContinuousMap.norm_le _ (norm_nonneg X)).2
  intro t
  exact (ContinuousMap.norm_coe_le_norm (X i) _).trans (norm_le_pi_norm X i)

/-- The first supremum moment of a compact Doob prefix is bounded by the full
window moment, by `brownianChamberDoobPathLaw_restrict`. -/
theorem brownianChamberDoobPathLaw_prefix_moment_le {n : ℕ} (s q : ℝ≥0)
    (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw s x) ≤
      ∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw (s + q) x := by
  -- Transfer the prefix norm through the exact restriction law.
  rw [← brownianChamberDoobPathLaw_restrict s q x,
    lintegral_map measurable_norm.ennreal_ofReal (measurable_brownianChamberPathRestrict s q)]
  exact lintegral_mono fun X => ENNReal.ofReal_le_ofReal
    (brownianChamberPathRestrict_norm_le s q X)

/-- The norm on a compact interval is bounded by the sum of the prefix and
literal shifted suffix norms, using `brownianChamberPathRestrict` and
`brownianChamberPathSuffix`. -/
theorem brownianChamberPath_norm_le_prefix_add_suffix {n : ℕ} (s q : ℝ≥0)
    (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ)) :
    ‖X‖ ≤ ‖brownianChamberPathRestrict s q X‖ + ‖brownianChamberPathSuffix s q X‖ := by
  -- Each time lies in the prefix or in the translated suffix.
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro i
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro t
  by_cases ht : (t : ℝ) ≤ s
  · let u : Set.Icc (0 : ℝ) s := ⟨t, t.property.1, ht⟩
    have h := (ContinuousMap.norm_coe_le_norm (brownianChamberPathRestrict s q X i) u).trans
      (norm_le_pi_norm (brownianChamberPathRestrict s q X) i)
    change ‖X i t‖ ≤ ‖brownianChamberPathRestrict s q X‖ at h
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hs : (s : ℝ) ≤ t := le_of_not_ge ht
    let u : Set.Icc (0 : ℝ) q := ⟨(t : ℝ) - s, sub_nonneg.mpr hs, by
      have h := t.property.2
      simp only [NNReal.coe_add] at h
      linarith⟩
    have h := (ContinuousMap.norm_coe_le_norm (brownianChamberPathSuffix s q X i) u).trans
      (norm_le_pi_norm (brownianChamberPathSuffix s q X) i)
    have he : (s : ℝ) + (u : ℝ) = t := by dsimp [u]; ring
    have hv : brownianChamberPathSuffix s q X i u = X i t := by
      simp only [brownianChamberPathSuffix, ContinuousMap.comp_apply]
      congr 1
      exact Subtype.ext he
    rw [hv] at h
    exact h.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The compact Doob moment is bounded by the moments of its prefix and
literal shifted suffix, by `brownianChamberPath_norm_le_prefix_add_suffix`
and `brownianChamberDoobPathLaw_restrict`. -/
theorem brownianChamberDoobPathLaw_moment_le_prefix_add_suffix {n : ℕ}
    (s q : ℝ≥0) (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw (s + q) x) ≤
      (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw s x) +
      (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix s q X‖
        ∂brownianChamberDoobPathLaw (s + q) x) := by
  -- Integrate the deterministic window decomposition.
  calc
    _ ≤ ∫⁻ X, (ENNReal.ofReal ‖brownianChamberPathRestrict s q X‖ +
        ENNReal.ofReal ‖brownianChamberPathSuffix s q X‖)
        ∂brownianChamberDoobPathLaw (s + q) x := by
      apply lintegral_mono
      intro X
      dsimp only
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (brownianChamberPath_norm_le_prefix_add_suffix s q X)
    _ = _ := by
      have hm : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ) =>
          ENNReal.ofReal ‖brownianChamberPathRestrict s q X‖) :=
        measurable_norm.ennreal_ofReal.comp (measurable_brownianChamberPathRestrict s q)
      rw [lintegral_add_left hm,
        ← lintegral_map measurable_norm.ennreal_ofReal
          (measurable_brownianChamberPathRestrict s q),
        brownianChamberDoobPathLaw_restrict]

/-- In rank zero the literal compact Doob path has zero supremum moment, by
`brownianChamberDoobPathLaw_unit_moment_zero`. -/
theorem brownianChamberDoobPathLaw_moment_zero (T : ℝ≥0) (x : BrownianChamber 0) :
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw T x) = 0 := by
  -- The empty product of path rows has only the zero element.
  have h (X : Fin 0 → C(Set.Icc (0 : ℝ) T, ℝ)) : X = 0 := Subsingleton.elim _ _
  simp only [h, norm_zero, ENNReal.ofReal_zero, lintegral_zero]

-- Transporting the endpoint does not change a path evaluation.
private theorem cast_eval {n : ℕ} {t u : ℝ≥0} (h : t = u)
    (X : Fin n → C(Set.Icc (0 : ℝ) t, ℝ)) (i : Fin n)
    (v : Set.Icc (0 : ℝ) u) :
    (cast (congrArg (fun T : ℝ≥0 => Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) h) X) i v =
      X i ⟨v, by rw [h]; exact v.property⟩ := by
  -- Equal endpoints give identical evaluation maps.
  cases h
  rfl

/-- Scaling a compact path scales the literal shifted suffix norm at most by
its spatial factor, using `brownianChamberCompactScale_apply` and
`brownianChamberPathSuffix`. -/
theorem brownianChamberCompactScale_suffix_norm_le {n : ℕ} (a : ℝ≥0) (ha : 0 < a)
    (s q : ℝ≥0) (X : Fin n → C(Set.Icc (0 : ℝ) (↑(s + q) : ℝ), ℝ)) :
    ‖brownianChamberPathSuffix (n := n) (a^2*s) (a^2*q)
      (cast (by rw [← mul_add]) (brownianChamberCompactScale a ha (s+q) X))‖ ≤
      (a : ℝ) * ‖brownianChamberPathSuffix s q X‖ := by
  -- Bound each rescaled evaluation by the original suffix supremum.
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg a.coe_nonneg (norm_nonneg _))).2
  intro i
  apply (ContinuousMap.norm_le _ (mul_nonneg a.coe_nonneg (norm_nonneg _))).2
  intro u
  simp only [brownianChamberPathSuffix, ContinuousMap.comp_apply]
  rw [cast_eval (mul_add (a^2) s q), brownianChamberCompactScale_apply]
  -- Divide the shifted output time by the positive squared scale.
  have hp : (0 : ℝ) < (a : ℝ)^2 := pow_pos (by exact_mod_cast ha) _
  let v : Set.Icc (0 : ℝ) q := ⟨(u : ℝ) / (a : ℝ)^2,
    div_nonneg u.property.1 hp.le, (div_le_iff₀ hp).2 (by
      have hu := u.property.2
      simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hu)⟩
  have he : (↑(a ^ 2 * s) + (u : ℝ)) / (a : ℝ)^2 = (s : ℝ) + (v : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    dsimp [v]
    field_simp
  -- The rescaled time is the shifted input time, including both endpoints.
  have hv : (X i) ⟨(↑(a ^ 2 * s) + (u : ℝ)) / (a : ℝ)^2, by
      constructor
      · exact div_nonneg (add_nonneg (NNReal.coe_nonneg _) u.property.1) hp.le
      · apply (div_le_iff₀ hp).2
        have hu := u.property.2
        simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add] at *
        nlinarith⟩ = brownianChamberPathSuffix s q X i v := by
    simp only [brownianChamberPathSuffix, ContinuousMap.comp_apply]
    congr 1
    exact Subtype.ext he
  dsimp only [ContinuousMap.coe_mk]
  rw [hv, norm_mul, Real.norm_eq_abs, abs_of_nonneg a.coe_nonneg]
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm _ _).trans
    (norm_le_pi_norm (brownianChamberPathSuffix s q X) i)) a.coe_nonneg

private theorem transport_integral {n : ℕ} {t u : ℝ≥0} (h : t = u)
    (x : BrownianChamber n) (f : (Fin n → C(Set.Icc (0 : ℝ) u, ℝ)) → ℝ≥0∞) :
    (∫⁻ X, f X ∂brownianChamberDoobPathLaw u x) =
      ∫⁻ X, f (cast (congrArg (fun T : ℝ≥0 => Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) h) X)
        ∂brownianChamberDoobPathLaw t x := by
  -- Identify the two endpoint-indexed path spaces.
  cases h
  rfl

private theorem measurable_cast_path {n : ℕ} {t u : ℝ≥0} (h : t = u) :
    Measurable (cast (congrArg (fun T : ℝ≥0 => Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) h)) := by
  -- Endpoint transport is the identity after eliminating the equality.
  cases h
  exact measurable_id

/-- The literal suffix moment scales at most linearly, by
`brownianChamberDoobPathLaw_map_scale` and
`brownianChamberCompactScale_suffix_norm_le`. -/
theorem brownianChamberDoobPathLaw_scaled_suffix_moment_le {n : ℕ}
    (a : ℝ≥0) (ha : 0 < a) (s q : ℝ≥0) (x : BrownianChamber n) :
    (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix (a^2*s) (a^2*q) X‖
      ∂brownianChamberDoobPathLaw (a^2*s+a^2*q) (brownianChamberScale a ha x)) ≤
    ENNReal.ofReal (a : ℝ) * (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix s q X‖
      ∂brownianChamberDoobPathLaw (s+q) x) := by
  -- Transport the endpoint index before applying the exact scaling law.
  have hm : Measurable (fun X : Fin n → C(Set.Icc (0 : ℝ) (↑(a^2*(s+q)) : ℝ), ℝ) =>
      ENNReal.ofReal ‖brownianChamberPathSuffix (a^2*s) (a^2*q)
        (cast (by rw [mul_add]) X)‖) := by
    exact (measurable_norm.ennreal_ofReal.comp
      (measurable_brownianChamberPathSuffix _ _)).comp
        (measurable_cast_path (mul_add (a^2) s q))
  rw [transport_integral (mul_add (a^2) s q) (brownianChamberScale a ha x),
    ← brownianChamberDoobPathLaw_map_scale a ha (s+q) x,
    lintegral_map hm (measurable_brownianChamberCompactScale a ha (s+q))]
  -- Integrate the deterministic suffix bound, then factor out the scale.
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal ((a : ℝ) * ‖brownianChamberPathSuffix s q X‖)
        ∂brownianChamberDoobPathLaw (s+q) x :=
      lintegral_mono fun X => ENNReal.ofReal_le_ofReal
        (brownianChamberCompactScale_suffix_norm_le a ha s q X)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul a.coe_nonneg]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Every adjacent dyadic window has a bound proportional to its spatial
scale, by `brownianChamberDoobPathLaw_spaced_suffix_unit_moment` and
`brownianChamberDoobPathLaw_scaled_suffix_moment_le`. -/
theorem brownianChamberDoobPathLaw_spaced_suffix_moment_le {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (ε a : ℝ≥0) (hε : 0 < ε) (ha : 0 < a), ε ≤ a →
      (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix (a^2) (a^2) X‖
        ∂brownianChamberDoobPathLaw (a^2+a^2)
          ⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
            strictMono_spaced_start (by exact_mod_cast hε)⟩) ≤ (a : ℝ≥0∞) * C := by
  -- Fix the accepted common reference moment and rescale its spaced start.
  obtain ⟨C, hC, hb⟩ := brownianChamberDoobPathLaw_spaced_suffix_unit_moment (n := n)
  refine ⟨C.toNNReal, ?_⟩
  intro ε a hε ha hεa
  let x : BrownianChamber n := ⟨fun i => ((ε : ℝ) / a) * (i : ℝ),
    strictMono_spaced_start (div_pos (by exact_mod_cast hε) (by exact_mod_cast ha))⟩
  have hx : brownianChamberScale a ha x =
      (⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
        strictMono_spaced_start (by exact_mod_cast hε)⟩ : BrownianChamber n) := by
    apply Subtype.ext
    funext i
    change (a : ℝ) * ((ε : ℝ) / a * (i : ℝ)) = _
    field_simp
  -- Transfer the literal suffix through compact scaling.
  have h := brownianChamberDoobPathLaw_scaled_suffix_moment_le a ha 1 1 x
  simp only [hx, ENNReal.ofReal_coe_nnreal] at h
  -- Normalize the endpoint without rewriting a dependent suffix index.
  have h' : (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix (a^2) (a^2) X‖
      ∂brownianChamberDoobPathLaw (a^2+a^2) (brownianChamberScale a ha x)) ≤
      (a : ℝ≥0∞) * (∫⁻ X, ENNReal.ofReal ‖brownianChamberPathSuffix 1 1 X‖
        ∂brownianChamberDoobPathLaw (1+1) x) := by
    have he : a^2*1 = a^2 := mul_one _
    generalize a^2*1 = t at h he
    cases he
    simpa only [hx] using h
  rw [hx] at h'
  -- Apply the reference estimate at spacing ε/a, which is at most one.
  apply h'.trans
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [ENNReal.coe_toNNReal hC.ne]
  exact hb _ (div_pos (by exact_mod_cast hε) (by exact_mod_cast ha))
    ((div_le_one (by exact_mod_cast ha)).2 (by exact_mod_cast hεa))

/-- The sum of the initial and adjacent dyadic window moments is bounded
by a constant times the last spatial scale, by
`brownianChamberDoobPathLaw_spaced_initial_moment` and
`brownianChamberDoobPathLaw_spaced_suffix_moment_le`. -/
theorem brownianChamberDoobPathLaw_spaced_dyadic_moment_le {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (ε : ℝ≥0) (hε : 0 < ε) (k : ℕ),
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw
      (((NNReal.sqrt 2)^k * ε)^2)
      ⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
        strictMono_spaced_start (by exact_mod_cast hε)⟩) ≤
      (((NNReal.sqrt 2)^k * ε : ℝ≥0) : ℝ≥0∞) * C := by
  -- Fix the finite initial and uniform suffix reference moments.
  obtain ⟨A, hA, hbase⟩ := brownianChamberDoobPathLaw_spaced_initial_moment (n := n)
  obtain ⟨B, hwindow⟩ := brownianChamberDoobPathLaw_spaced_suffix_moment_le (n := n)
  let D : ℝ≥0 := A.toNNReal + B
  refine ⟨4 * D, ?_⟩
  intro ε hε k
  let x : BrownianChamber n := ⟨fun i => (ε : ℝ) * (i : ℝ),
    strictMono_spaced_start (by exact_mod_cast hε)⟩
  -- The factor four bounds the geometric sum of successive spatial scales.
  have hs : (NNReal.sqrt 2)^2 = 2 := NNReal.sq_sqrt _
  have hs1 : (1 : ℝ≥0) ≤ NNReal.sqrt 2 := by
    rw [NNReal.le_sqrt_iff_sq_le]
    norm_num
  have hs0 : 0 < NNReal.sqrt 2 := lt_of_lt_of_le zero_lt_one hs1
  have hfive : (5 : ℝ≥0) ≤ 4 * NNReal.sqrt 2 := by
    have hr : (NNReal.sqrt 2 : ℝ)^2 = 2 := by exact_mod_cast hs
    have h : (5 : ℝ) ≤ 4 * (NNReal.sqrt 2 : ℝ) := by
      nlinarith [NNReal.coe_nonneg (NNReal.sqrt 2)]
    exact_mod_cast h
  change (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw _ x) ≤ _
  induction k with
  | zero =>
    -- The initial window is exactly the ε-scaled fixed reference window.
    rw [pow_zero, one_mul]
    have h := hbase ε hε
    rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_toNNReal hA.ne] at h
    apply h.trans
    gcongr
    exact_mod_cast (show A.toNNReal ≤ 4 * D from
      (le_add_of_nonneg_right bot_le).trans
        (le_mul_of_one_le_left bot_le (by norm_num)))
  | succ k ih =>
    -- Append the next adjacent window; no independence is used.
    let a : ℝ≥0 := (NNReal.sqrt 2)^k * ε
    have ha : 0 < a := mul_pos (pow_pos hs0 _) hε
    have hεa : ε ≤ a := by
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs1)
    have he : ((NNReal.sqrt 2)^(k+1)*ε)^2 = a^2+a^2 := by
      dsimp [a]
      rw [pow_succ]
      calc
        _ = (NNReal.sqrt 2)^2 * ((NNReal.sqrt 2)^k * ε)^2 := by ring
        _ = _ := by rw [hs]; ring
    -- Its right endpoint is twice the preceding endpoint.
    rw [he]
    have h := brownianChamberDoobPathLaw_moment_le_prefix_add_suffix (a^2) (a^2) x
    have hw := hwindow ε a hε ha hεa
    apply h.trans
    -- Sum the two moments and absorb the geometric increment.
    calc
      _ ≤ (a : ℝ≥0∞) * (4 * D : ℝ≥0) + (a : ℝ≥0∞) * B := add_le_add ih hw
      _ ≤ (a : ℝ≥0∞) * (4 * D : ℝ≥0) + (a : ℝ≥0∞) * D := by
        gcongr
        exact_mod_cast (show B ≤ D from le_add_left le_rfl)
      _ = ((5 * a * D : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ ≤ (((NNReal.sqrt 2)^(k+1)*ε : ℝ≥0) : ℝ≥0∞) * (4 * D : ℝ≥0) := by
        apply ENNReal.coe_le_coe.mpr
        have ht : 5 * a ≤ 4 * ((NNReal.sqrt 2)^(k+1)*ε) := by
          calc
            _ ≤ (4 * NNReal.sqrt 2) * a := mul_le_mul_of_nonneg_right hfive bot_le
            _ = _ := by dsimp [a]; rw [pow_succ]; ring
        calc
          _ ≤ (4 * ((NNReal.sqrt 2)^(k+1)*ε)) * D := mul_le_mul_of_nonneg_right ht bot_le
          _ = _ := by ring

/-- The literal compact Doob law from spacing ε ≤ √δ has a first supremum
moment bounded by a finite rank-dependent constant times √δ, by
`brownianChamberDoobPathLaw_spaced_dyadic_moment_le` and
`brownianChamberDoobPathLaw_prefix_moment_le`. -/
theorem brownianChamberDoobPathLaw_spaced_near_zero_moment_le {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (δ ε : ℝ≥0), 0 < δ → ∀ hε : 0 < ε,
    ε ≤ NNReal.sqrt δ →
    (∫⁻ X, ENNReal.ofReal ‖X‖ ∂brownianChamberDoobPathLaw δ
      ⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
        strictMono_spaced_start (by exact_mod_cast hε)⟩) ≤
      ENNReal.ofReal ((C : ℝ) * Real.sqrt (δ : ℝ)) := by
  -- Choose the largest dyadic spatial scale below √δ.
  obtain ⟨C, hC⟩ := brownianChamberDoobPathLaw_spaced_dyadic_moment_le (n := n)
  refine ⟨NNReal.sqrt 2 * C, ?_⟩
  intro δ ε _hδ hε hεδ
  rw [← Real.coe_sqrt, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
  have hs : (1 : ℝ≥0) < NNReal.sqrt 2 := by
    rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]
    norm_num
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hε).2 hεδ) hs
  have hlo : (NNReal.sqrt 2)^k * ε ≤ NNReal.sqrt δ := (le_div_iff₀ hε).1 hk
  have hhi : NNReal.sqrt δ ≤ (NNReal.sqrt 2)^(k+1) * ε :=
    ((div_lt_iff₀ hε).1 hk').le
  have ht : δ ≤ ((NNReal.sqrt 2)^(k+1)*ε)^2 :=
    NNReal.sqrt_le_iff_le_sq.mp hhi
  let x : BrownianChamber n := ⟨fun i => (ε : ℝ) * (i : ℝ),
    strictMono_spaced_start (by exact_mod_cast hε)⟩
  -- Restrict the last covering window to the exact desired prefix.
  have hp := brownianChamberDoobPathLaw_prefix_moment_le δ
    (((NNReal.sqrt 2)^(k+1)*ε)^2 - δ) x
  rw [add_tsub_cancel_of_le ht] at hp
  apply hp.trans
  -- The covering endpoint has spatial scale at most √2 times √δ.
  calc
    _ ≤ (((NNReal.sqrt 2)^(k+1)*ε : ℝ≥0) : ℝ≥0∞) * C := hC ε hε (k+1)
    _ = (((NNReal.sqrt 2)^(k+1)*ε*C : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
    _ ≤ _ := by
      apply ENNReal.coe_le_coe.mpr
      calc
        _ = NNReal.sqrt 2 * ((NNReal.sqrt 2)^k*ε) * C := by rw [pow_succ]; ring
        _ ≤ NNReal.sqrt 2 * NNReal.sqrt δ * C := by gcongr
        _ = _ := by ring

/-- The supremum tail under the literal compact spaced Doob law is bounded
by its near-zero moment divided by the threshold, by
`brownianChamberDoobPathLaw_spaced_near_zero_moment_le` and Markov's
inequality `MeasureTheory.meas_ge_le_lintegral_div`. -/
theorem brownianChamberDoobPathLaw_spaced_near_zero_tail_le {n : ℕ} :
    ∃ C : ℝ≥0, ∀ (δ ε : ℝ≥0), 0 < δ → ∀ hε : 0 < ε,
    ε ≤ NNReal.sqrt δ → ∀ η : ℝ, 0 < η →
    brownianChamberDoobPathLaw δ
      (⟨fun i : Fin n => (ε : ℝ) * (i : ℝ),
        strictMono_spaced_start (by exact_mod_cast hε)⟩ : BrownianChamber n)
      {X | η ≤ ‖X‖} ≤
      ENNReal.ofReal ((C : ℝ) * Real.sqrt (δ : ℝ)) / ENNReal.ofReal η := by
  -- Apply Markov to the nonnegative measurable supremum norm.
  obtain ⟨C, hC⟩ := brownianChamberDoobPathLaw_spaced_near_zero_moment_le (n := n)
  refine ⟨C, ?_⟩
  intro δ ε hδ hε hεδ η hη
  let x : BrownianChamber n := ⟨fun i => (ε : ℝ) * (i : ℝ),
    strictMono_spaced_start (by exact_mod_cast hε)⟩
  have h := meas_ge_le_lintegral_div (μ := brownianChamberDoobPathLaw δ x)
    measurable_norm.ennreal_ofReal.aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hη)) ENNReal.ofReal_ne_top
  -- Positive thresholds identify the ENNReal and real tail events.
  have he : {X : Fin n → C(Set.Icc (0 : ℝ) δ, ℝ) | ENNReal.ofReal η ≤ ENNReal.ofReal ‖X‖} =
      {X | η ≤ ‖X‖} := by
    ext X
    exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg X)
  rw [he] at h
  -- Insert the rank-dependent moment bound.
  exact h.trans (ENNReal.div_le_div_right (hC δ ε hδ hε hεδ) _)

end PathLaws
