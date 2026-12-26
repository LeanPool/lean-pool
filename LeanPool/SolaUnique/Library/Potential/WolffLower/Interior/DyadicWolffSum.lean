/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs

/-!
# The dyadic Wolff sum

The annular mass estimate telescopes over dyadic balls. Comparison of the
potential integral with this sum gives the bound at the centre.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

/-- Enlarging the growth constant keeps the structural conditions. -/
theorem WI2_structureOn_max {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn U p ν Λ b) :
    Positive.StructureOn U p ν (max Λ ν) b :=
  ⟨hb.1, hb.2.1, hb.2.2.mono fun _ hx ξ => ⟨(hx ξ).1, (hx ξ).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))⟩⟩

/-- On a dyadic piece `t ∈ (s/2, s]`, the Wolff integrand is bounded by the constant
`2^{dq} (F(s)/s^d)^q / (s/2)`. -/
theorem WI2_integrand_le {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) {F : ℝ → ENNReal}
    (hF : Monotone F) {s t : ℝ} (hs : 0 < s) (hts : s / 2 < t) (ht : t ≤ s) :
    (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t ≤
      ENNReal.ofReal (2 ^ (d * q)) * (F s / ENNReal.ofReal s ^ d) ^ q /
        ENNReal.ofReal (s / 2) := by
  have hs2 : 0 < s / 2 := by positivity
  have hc0 : ENNReal.ofReal (2 ^ d) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hsplit : ENNReal.ofReal s ^ d = ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (s / 2) ^ d := by
    rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos hs2,
      ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) hs2.le]
    congr 2
    ring
  have h1 : F t / ENNReal.ofReal t ^ d ≤ ENNReal.ofReal (2 ^ d) * (F s / ENNReal.ofReal s ^ d) := by
    calc F t / ENNReal.ofReal t ^ d ≤ F s / ENNReal.ofReal (s / 2) ^ d :=
          ENNReal.div_le_div (hF ht)
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hts.le) hd)
      _ = ENNReal.ofReal (2 ^ d) * (F s / ENNReal.ofReal s ^ d) := by
          rw [hsplit, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]
  calc (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t
      ≤ (ENNReal.ofReal (2 ^ d) * (F s / ENNReal.ofReal s ^ d)) ^ q / ENNReal.ofReal (s / 2) :=
        ENNReal.div_le_div (ENNReal.rpow_le_rpow h1 hq) (ENNReal.ofReal_le_ofReal hts.le)
    _ = ENNReal.ofReal (2 ^ (d * q)) * (F s / ENNReal.ofReal s ^ d) ^ q /
          ENNReal.ofReal (s / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← Real.rpow_mul (by norm_num)]

/-- Every `t ∈ (0, R)` lies in a dyadic piece `(R 2^{-i}/2, R 2^{-i}]`. -/
theorem WI2_Ioo_subset_iUnion {R : ℝ} (hR : 0 < R) :
    Set.Ioo 0 R ⊆ ⋃ i : ℕ, Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i) := by
  intro t ht
  have hex : ∃ k : ℕ, R / 2 ^ k < t := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos ht.1 hR) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨k, ?_⟩
    rw [lt_div_iff₀' hR] at hk
    rwa [one_div_pow, mul_one_div] at hk
  classical
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, div_one] at this
    exact absurd ht.2 (not_lt.2 this.le)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine Set.mem_iUnion.2 ⟨i, ?_, ?_⟩
  · have := Nat.find_spec hex
    rw [hi, pow_succ, ← div_div] at this
    exact this
  · have := Nat.find_min hex (show i < Nat.find hex by omega)
    exact not_lt.1 this

/-- The dyadic comparison of the Wolff integral: if each dyadic ratio
`(F(R 2^{-i}) / (R 2^{-i})^d)^q` is bounded by `K (f(i+1) - f(i))` for a monotone `f` with
`0 ≤ f 0` and `f ≤ M`, then the integral over `(0, R)` is at most `2^{dq} K M`. -/
theorem WI2_lintegral_le_of_dyadic {d q K M R : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hR : 0 < R) {F : ℝ → ENNReal} (hF : Monotone F) {f : ℕ → ℝ} (hf : Monotone f)
    (hf0 : 0 ≤ f 0) (hfM : ∀ i, f i ≤ M)
    (h : ∀ i : ℕ, (F (R / 2 ^ i) / ENNReal.ofReal (R / 2 ^ i) ^ d) ^ q ≤
      ENNReal.ofReal (K * (f (i + 1) - f i))) :
    ∫⁻ t in Set.Ioo 0 R, (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t ≤
      ENNReal.ofReal (2 ^ (d * q) * K * M) := by
  have hpiece : ∀ i : ℕ, ∫⁻ t in Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i),
      (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t ≤
      ENNReal.ofReal (2 ^ (d * q)) * ENNReal.ofReal (K * (f (i + 1) - f i)) := by
    intro i
    have hs : 0 < R / 2 ^ i := by positivity
    have hs2 : 0 < R / 2 ^ i / 2 := by positivity
    calc ∫⁻ t in Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i),
          (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t
        ≤ ∫⁻ _ in Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i),
          ENNReal.ofReal (2 ^ (d * q)) * (F (R / 2 ^ i) / ENNReal.ofReal (R / 2 ^ i) ^ d) ^ q /
            ENNReal.ofReal (R / 2 ^ i / 2) :=
          setLIntegral_mono measurable_const fun t ht =>
            WI2_integrand_le hd hq hF hs ht.1 ht.2
      _ = ENNReal.ofReal (2 ^ (d * q)) * (F (R / 2 ^ i) / ENNReal.ofReal (R / 2 ^ i) ^ d) ^ q := by
          rw [setLIntegral_const, Real.volume_Ioc,
            show R / 2 ^ i - R / 2 ^ i / 2 = R / 2 ^ i / 2 by ring,
            ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hs2) ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (d * q)) * ENNReal.ofReal (K * (f (i + 1) - f i)) :=
          mul_le_mul' le_rfl (h i)
  calc ∫⁻ t in Set.Ioo 0 R, (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t
      ≤ ∫⁻ t in ⋃ i : ℕ, Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i),
          (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t :=
        lintegral_mono_set (WI2_Ioo_subset_iUnion hR)
    _ ≤ ∑' i : ℕ, ∫⁻ t in Set.Ioc (R / 2 ^ i / 2) (R / 2 ^ i),
          (F t / ENNReal.ofReal t ^ d) ^ q / ENNReal.ofReal t :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (2 ^ (d * q)) * ENNReal.ofReal (K * (f (i + 1) - f i)) :=
        tsum_le_tsum hpiece
    _ ≤ ENNReal.ofReal (2 ^ (d * q) * K * M) := by
        refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
            (fun i _ => mul_nonneg hK (sub_nonneg.2 (hf (Nat.le_succ i)))),
          ← Finset.mul_sum, Finset.sum_range_sub (fun i => f i),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        linarith [hfM N]

/-- **Reduction of the lower Wolff estimate to the annular estimate.** If the annular estimate
`(r^{p-n} μ(B(x, r)))^{1/(p-1)} ≤ C₁ (m(r) - m(2r))`, with `m(s)` the essential infimum of `u`
on `B(x, s)`, holds with a constant chosen before the field and the ball, then the interior lower
Wolff estimate holds with `C = 2^{(n-p)/(p-1)} C₁`: sum the dyadic shells `r = R 2^{-i}`,
telescope, and bound the essential infima by `u(x)` (the essential lower envelope theorem). -/
theorem WI2_exists_wolff_le_of_annular {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν)
    (hann : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ 2 * r} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (((μ.map Subtype.val {y | len (y - x) < r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^
            (1 / (p - 1)) : ENNReal) : EReal) ≤
          (C₁ : EReal) * (essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) -
            essInf u (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)), Positive.StructureOn U p ν Λ b →
      (∀ᵐ x ∂(volume.restrict (U : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
        0 < dot (b x ξ - b x η) (ξ - η)) →
      ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → {y | len (y - x) ≤ 2 * R} ⊆ (U : Set (Fin n → ℝ)) →
      ∀ (u : (Fin n → ℝ) → EReal) (μ : Measure U), Positive.IsSuperharmonic U p b u →
        Positive.IsRieszMeasure U b u μ →
        (∀ y ∈ (euclidBall x (2 * R) : Set (Fin n → ℝ)), 0 ≤ u y) →
        (wolff p (by linarith) (μ.map Subtype.val) x R : EReal) ≤ (C : EReal) * u x := by
  obtain ⟨C₁, hC₁, hA⟩ := hann
  have hd : 0 ≤ (n : ℝ) - p := by linarith
  have hq : 0 ≤ 1 / (p - 1) := div_nonneg zero_le_one (by linarith)
  have h2 : 1 ≤ (2 : ℝ) ^ (((n : ℝ) - p) * (1 / (p - 1))) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hd hq)
  refine ⟨2 ^ (((n : ℝ) - p) * (1 / (p - 1))) * C₁, one_le_mul_of_one_le_of_one_le h2 hC₁, ?_⟩
  intro U b hb hm x R hR hsub u μ hu hμ hnn
  have hC0 : (0 : ℝ) < 2 ^ (((n : ℝ) - p) * (1 / (p - 1))) * C₁ := by positivity
  -- the balls of radius at most `2R`
  have hball_mono : ∀ s s' : ℝ, s ≤ s' →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (euclidBall x s' : Set (Fin n → ℝ)) :=
    fun s s' h y hy => lt_of_lt_of_le hy h
  have hball_sub : ∀ s : ℝ, s ≤ 2 * R →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ (U : Set (Fin n → ℝ)) :=
    fun s hs y hy => hsub (le_of_lt (lt_of_lt_of_le hy hs))
  have hlen0 : len (x - x) = 0 := by simp [len, dot]
  have hx0 : x ∈ (euclidBall x (2 * R) : Set (Fin n → ℝ)) := by
    change len (x - x) < 2 * R
    rw [hlen0]
    linarith
  have hxU : x ∈ (U : Set (Fin n → ℝ)) := hsub (show len (x - x) ≤ 2 * R by rw [hlen0]; linarith)
  have hux : 0 ≤ u x := hnn x hx0
  by_cases htop : u x = ⊤
  · rw [htop, EReal.coe_mul_top_of_pos hC0]
    exact le_top
  have hbot : u x ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero hux).ne'
  have huxM : u x = ((u x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  have hM0 : 0 ≤ (u x).toReal := EReal.toReal_nonneg hux
  -- the essential infima on the balls
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ → EReal,
      m = fun s => essInf u (volume.restrict (euclidBall x s : Set (Fin n → ℝ))) := ⟨_, rfl⟩
  have hm0 : ∀ s : ℝ, s ≤ 2 * R → 0 ≤ m s := by
    intro s hs
    rw [hmdef]
    refine le_essInf_of_ae_le 0 ?_
    filter_upwards [ae_restrict_mem (euclidBall x s).isOpen.measurableSet] with y hy
    exact hnn y (hball_mono s (2 * R) hs hy)
  have hrep := Positive.eq_lowerRep_of_bSuper (ν := ν) (Λ := max Λ ν) ⟨hp, hpn⟩
    ⟨hν, le_max_right _ _⟩ (WI2_structureOn_max hb) hm hu hxU
  have hmux : ∀ s : ℝ, 0 < s → s ≤ 2 * R → m s ≤ u x := by
    intro s hs hs2
    rw [hrep]
    refine le_iSup_of_le (⟨s, hs⟩ : {r : ℝ // 0 < r}) (le_of_eq ?_)
    rw [hmdef]
    simp only
    rw [Set.inter_eq_right.2 (hball_sub s hs2)]
  have hmanti : ∀ s s' : ℝ, s ≤ s' → m s' ≤ m s := by
    intro s s' h
    rw [hmdef]
    exact essInf_antitone_measure
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ (hball_mono s s' h)))
  have hmtop : ∀ s : ℝ, 0 < s → s ≤ 2 * R → m s ≠ ⊤ :=
    fun s hs hs2 => ne_top_of_le_ne_top htop (hmux s hs hs2)
  have hmbot : ∀ s : ℝ, s ≤ 2 * R → m s ≠ ⊥ :=
    fun s hs2 => (lt_of_lt_of_le EReal.bot_lt_zero (hm0 s hs2)).ne'
  -- the dyadic radii `2R 2^{-i}`
  have hrpos : ∀ i : ℕ, 0 < 2 * R / 2 ^ i := fun i => by positivity
  have hrle : ∀ i : ℕ, 2 * R / 2 ^ i ≤ 2 * R := fun i =>
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  set f : ℕ → ℝ := fun i => (m (2 * R / 2 ^ i)).toReal with hfdef
  have hfcoe : ∀ i : ℕ, (f i : EReal) = m (2 * R / 2 ^ i) := fun i =>
    EReal.coe_toReal (hmtop _ (hrpos i) (hrle i)) (hmbot _ (hrle i))
  have hf : Monotone f := by
    refine monotone_nat_of_le_succ fun i => ?_
    refine EReal.toReal_le_toReal (hmanti _ _ ?_) (hmbot _ (hrle i))
      (hmtop _ (hrpos (i + 1)) (hrle (i + 1)))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ i))
  have hf0 : 0 ≤ f 0 := EReal.toReal_nonneg (hm0 _ (hrle 0))
  have hfM : ∀ i, f i ≤ (u x).toReal := fun i =>
    EReal.toReal_le_toReal (hmux _ (hrpos i) (hrle i)) (hmbot _ (hrle i)) htop
  -- the annular estimate on each dyadic shell
  have hdy : ∀ i : ℕ,
      ((μ.map Subtype.val {y | len (y - x) < R / 2 ^ i} /
          ENNReal.ofReal (R / 2 ^ i) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) ≤
        ENNReal.ofReal (C₁ * (f (i + 1) - f i)) := by
    intro i
    have hr : 0 < R / 2 ^ i := by positivity
    have hr2 : 2 * (R / 2 ^ i) ≤ 2 * R := by
      have := div_le_self hR.le (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := i))
      linarith
    have h := hA U b hb hm x (R / 2 ^ i) hr
      (fun y hy => hsub (le_trans (show len (y - x) ≤ 2 * (R / 2 ^ i) from hy) hr2)) u μ hu hμ
      (fun y hy => hnn y (hball_mono _ _ hr2 hy))
    have e1 : R / 2 ^ i = 2 * R / 2 ^ (i + 1) := by
      rw [pow_succ]
      field_simp
    have e2 : 2 * (R / 2 ^ i) = 2 * R / 2 ^ i := by ring
    have hm1 : essInf u (volume.restrict (euclidBall x (R / 2 ^ i) : Set (Fin n → ℝ))) =
        (f (i + 1) : EReal) := by
      rw [hfcoe, hmdef, ← e1]
    have hm2 : essInf u (volume.restrict (euclidBall x (2 * (R / 2 ^ i)) : Set (Fin n → ℝ))) =
        (f i : EReal) := by
      rw [hfcoe, hmdef, ← e2]
    rw [hm1, hm2, ← EReal.coe_sub, ← EReal.coe_mul] at h
    have hy0 : 0 ≤ C₁ * (f (i + 1) - f i) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (hf (Nat.le_succ i)))
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hy0]
    exact h
  have hW := WI2_lintegral_le_of_dyadic hd hq (by linarith) hR
    (F := fun t => μ.map Subtype.val {y | len (y - x) < t})
    (fun s t hst => measure_mono fun y hy => lt_of_lt_of_le hy hst) hf hf0 hfM hdy
  calc (wolff p (by linarith) (μ.map Subtype.val) x R : EReal)
      ≤ ((ENNReal.ofReal (2 ^ (((n : ℝ) - p) * (1 / (p - 1))) * C₁ * (u x).toReal) : ENNReal) :
          EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hW
    _ = ((2 ^ (((n : ℝ) - p) * (1 / (p - 1))) * C₁ : ℝ) : EReal) * u x := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), huxM, EReal.toReal_coe,
          EReal.coe_mul]

end PLaplace

end
