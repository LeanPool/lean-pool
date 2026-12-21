/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAffineRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabLimit

/-! # Airy sheet terminal shift -/

@[expose] public section

open Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- The scale identities used to center the Brownian dilation in DOV
L:airy-facts, with the factor-two drift of `preliminaryAirySheet`. -/
theorem terminal_shift_scale_identities (N : ℕ+) :
    (2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) * rescaledMelonScale N ^ 2 = 2 ∧
    (2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) * Real.sqrt (N : ℝ) =
      2 * rescaledMelonScale N := by
  have hn : 0 < (N : ℝ) := by positivity
  have hs : rescaledMelonScale N ^ 2 = (N : ℝ) ^ (1 / 3 : ℝ) := by
    unfold rescaledMelonScale
    rw [sq, ← Real.rpow_add hn]
    norm_num
  have ht : (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  have hu : (N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (N : ℝ) =
      rescaledMelonScale N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    convert rfl using 2; norm_num [rescaledMelonScale]
  constructor
  · rw [hs]; nlinarith only [ht]
  · nlinarith only [hu]

/-- Exact cancellation of the centering terms for the positive Brownian
clock in DOV L:airy-facts. The factors `s`, `r`, and `e` are respectively
`rescaledMelonScale N`, `sqrt N`, and `2 * N ^ (-1/3)`. -/
theorem terminal_shift_centering_algebra (s r e q c x y v : ℝ)
    (hq : 0 < q) (hs : e * s ^ 2 = 2) (hr : e * r = 2 * s)
    (hclock : q ^ 2 = 1 + e * c) :
    s * (v / q - 2 * r - 2 * (y - x) * s) =
      (s * (v - 2 * r - 2 * ((q ^ 2 * y + c) - q ^ 2 * x) * s)) / q +
        ((2 * c / (q + 1)) ^ 2 / q) + (4 * c / (q + 1)) * (y - x) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hq1 : q + 1 ≠ 0 := by linarith
  field_simp
  linear_combination
    (2 * c * q * (q + 1) * (y - x) + 2 * c ^ 2) * hs -
      (2 * c * s * (q + 1)) * hr +
      (2 * s ^ 2 * q * (q + 1) * (y - x) - 2 * s * r * (q + 1) +
        2 * c * s ^ 2) * hclock

/-- The exact finite Brownian dilation comparison for the continuous
preliminary sheet in DOV L:airy-facts. Row offsets cancel from last passage,
and the maximum in `preliminarySheetInterval` preserves collapsed intervals. -/
theorem preliminaryAirySheet_terminal_dilation {n : ℕ} (f g : RowProfiles n)
    (c : ℝ) (hA : 0 < 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c)
    (offset : Fin (n + 1) → ℝ)
    (hg : ∀ i u, g i u = f i ((1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c) * u) /
      Real.sqrt (1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
        (-(1 / 3 : ℝ)) * c) - offset i)
    (x y : ℝ) :
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let A := 1 + 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) * c
    let q := Real.sqrt A
    preliminaryAirySheet g (x, y) =
      preliminaryAirySheet f (A * x, A * y + c) / q +
        ((2 * c / (q + 1)) ^ 2 / q) + (4 * c / (q + 1)) * (y - x) := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let e : ℝ := 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))
  let A : ℝ := 1 + e * c
  let q : ℝ := Real.sqrt A
  have hAp : 0 < A := hA
  have hqp : 0 < q := Real.sqrt_pos.mpr hAp
  have hq : q ^ 2 = A := Real.sq_sqrt hAp.le
  -- Dilation sends both endpoints, including their maximum, to the shifted clock.
  have hx : airySheetPhysicalStart N (A * x) = A * airySheetPhysicalStart N x := by
    dsimp [airySheetPhysicalStart, e]; ring
  have hy : rescaledMelonTime N (A * y + c) = A * rescaledMelonTime N y := by
    dsimp [rescaledMelonTime, A, e]; ring
  have hi : preliminarySheetInterval N (A * x, A * y + c) =
      ⟨(A * (preliminarySheetInterval N (x, y)).val.1,
        A * (preliminarySheetInterval N (x, y)).val.2),
        mul_le_mul_of_nonneg_left (preliminarySheetInterval N (x, y)).property hAp.le⟩ := by
    apply Subtype.ext
    simp only [preliminarySheetInterval, hx, hy, Prod.mk.injEq, true_and]
    exact (mul_max_of_nonneg _ _ hAp.le).symm
  -- The affine passage identity holds on this ordered, possibly collapsed interval.
  have hp := brownian_fixed_slab_lastPassage_affine f g 0 A
    (preliminarySheetInterval N (x, y)).val.1
    (preliminarySheetInterval N (x, y)).val.2 q hAp hqp
    (preliminarySheetInterval N (x, y)).property offset (by
      intro i u
      simpa only [zero_add, A, e, q, N, PNat.mk_coe] using hg i u)
  have hp' : lastPassage f (preliminarySheetInterval N (A * x, A * y + c)) =
      q * lastPassage g (preliminarySheetInterval N (x, y)) := by
    rw [hi]
    simpa only [zero_add] using hp
  have hp'' : lastPassage g (preliminarySheetInterval N (x, y)) =
      lastPassage f (preliminarySheetInterval N (A * x, A * y + c)) / q := by
    rw [hp']; field_simp
  -- Apply the checked centering cancellation to the actual last-passage value.
  obtain ⟨hs, hr⟩ := terminal_shift_scale_identities N
  change e * rescaledMelonScale N ^ 2 = 2 at hs
  change e * Real.sqrt (N : ℝ) = 2 * rescaledMelonScale N at hr
  have ha := terminal_shift_centering_algebra (rescaledMelonScale N)
    (Real.sqrt (N : ℝ)) e q c x y
    (lastPassage f (preliminarySheetInterval N (A * x, A * y + c)))
    hqp hs hr (by simpa only [A] using hq)
  change rescaledMelonScale N * (lastPassage g (preliminarySheetInterval N (x, y)) -
    2 * Real.sqrt (N : ℝ) - 2 * (y - x) * rescaledMelonScale N) =
    (rescaledMelonScale N * (lastPassage f (preliminarySheetInterval N (A * x, A * y + c)) -
      2 * Real.sqrt (N : ℝ) - 2 * ((A * y + c) - A * x) * rescaledMelonScale N)) / q +
      ((2 * c / (q + 1)) ^ 2 / q) + (4 * c / (q + 1)) * (y - x)
  rw [hp'']
  simpa only [hq] using ha


/-- The finite affine field correction in the Brownian scaling argument for
DOV L:airy-facts. -/
noncomputable def terminalShiftFiniteField (A q c : ℝ) (f : C(ℝ × ℝ, ℝ)) :
    C(ℝ × ℝ, ℝ) :=
  ⟨fun p => f (A * p.1, A * p.2 + c) / q +
    ((2 * c / (q + 1)) ^ 2 / q) + (4 * c / (q + 1)) * (p.2 - p.1), by
      fun_prop⟩

/-- The correction is continuous in the field, by compact-open precomposition,
as used in DOV L:airy-facts. -/
theorem continuous_terminalShiftFiniteField (A q c : ℝ) :
    Continuous (terminalShiftFiniteField A q c) := by
  let U : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (A * p.1, A * p.2 + c), by fun_prop⟩
  let D : C(ℝ × ℝ, ℝ) := ⟨fun p => ((2 * c / (q + 1)) ^ 2 / q) +
    (4 * c / (q + 1)) * (p.2 - p.1), by fun_prop⟩
  have h : terminalShiftFiniteField A q c =
      fun f => q⁻¹ • f.comp U + D := by
    funext f
    ext p
    simp only [terminalShiftFiniteField, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.comp_apply, smul_eq_mul, U, D]
    rw [div_eq_mul_inv, mul_comm]
    ring
  rw [h]
  exact ((ContinuousMap.continuous_precomp U).const_smul q⁻¹).add continuous_const

/-- The full preliminary Brownian field law obeys the exact finite dilation
comparison from DOV L:airy-facts, by `brownianAffineRows_joint_law` and
`preliminaryAirySheet_terminal_dilation`. -/
theorem preliminaryAirySheet_terminal_dilation_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : ProbabilityTheory.iIndepFun B μ) (n : ℕ) (c : ℝ)
    (hA : 0 < 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c) :
    let A := 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c
    let S := fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
    μ.map S = (μ.map S).map (terminalShiftFiniteField A (Real.sqrt A) c) := by
  let A : ℝ := 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c
  let R := fun ω j => brownianAffinePath 0 A hA (B j ω)
  let T := fun ω j => B j ω
  let F := fun W : ℤ → C(ℝ, ℝ) => preliminaryAirySheet
    (fun i : Fin (n + 1) => W (-(i.val : ℤ)))
  have hF : Measurable F := continuous_preliminaryAirySheet.measurable.comp
    (continuous_pi fun i => continuous_apply (-(i.val : ℤ))).measurable
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun j =>
    (continuous_brownianAffinePath 0 A hA).measurable.comp_aemeasurable
      ((hB j).aemeasurable_and_zero_provider.1)
  have hT : AEMeasurable T μ := AEMeasurable.of_eval fun j =>
    (hB j).aemeasurable_and_zero_provider.1
  -- The affine row law transfers through the measurable sheet readout.
  have hlaw : μ.map (F ∘ R) = μ.map (F ∘ T) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR,
      ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hT]
    simpa only [R, T, add_zero] using
      congrArg (MeasureTheory.Measure.map F) (brownianAffineRows_joint_law μ B hB hind 0 A hA 0)
  -- The deterministic dilation applies simultaneously at every point.
  have hfield (ω : Ω) : F (R ω) = terminalShiftFiniteField A (Real.sqrt A) c (F (T ω)) := by
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    have h := preliminaryAirySheet_terminal_dilation
      (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)
      (fun i : Fin (n + 1) => brownianAffinePath 0 A hA (B (-(i.val : ℤ)) ω))
      c hA (fun i => B (-(i.val : ℤ)) ω 0 / Real.sqrt A) (by
        intro i u
        change brownianAffinePath 0 A hA (B (-(i.val : ℤ)) ω) u =
          B (-(i.val : ℤ)) ω (A * u) / Real.sqrt A -
            B (-(i.val : ℤ)) ω 0 / Real.sqrt A
        simp only [brownianAffinePath, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
          smul_eq_mul, reanchorPath, ContinuousMap.coe_mk, div_eq_mul_inv, mul_sub, mul_comm,
            add_zero]) x y
    exact h
  change μ.map (F ∘ T) = (μ.map (F ∘ T)).map (terminalShiftFiniteField A (Real.sqrt A) c)
  rw [AEMeasurable.map_map_of_aemeasurable
    (continuous_terminalShiftFiniteField A (Real.sqrt A) c).measurable.aemeasurable
    (hF.comp_aemeasurable hT)]
  have he : (fun ω => terminalShiftFiniteField A (Real.sqrt A) c (F (T ω))) = F ∘ R := by
    funext ω
    exact (hfield ω).symm
  change μ.map (F ∘ T) = μ.map (fun ω => terminalShiftFiniteField A (Real.sqrt A) c (F (T ω)))
  rw [he, hlaw]


/-- The finite dilation clock tends to one and is eventually positive in
DOV L:airy-facts, since the negative one-third power of the row count vanishes. -/
theorem terminal_shift_clock_tendsto (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c) Filter.atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in Filter.atTop, 0 < 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c := by
  have hn : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by norm_num) tendsto_natCast_atTop_atTop
  have hp : Filter.Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hA : Filter.Tendsto (fun n : ℕ => 1 + 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^
      (-(1 / 3 : ℝ)) * c) Filter.atTop (𝓝 1) := by
    simpa only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, mul_zero, zero_mul, add_zero] using
      (tendsto_const_nhds.add ((tendsto_const_nhds.mul hp).mul tendsto_const_nhds) :
        Filter.Tendsto (fun n : ℕ => 1 + 2 * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) * c)
          Filter.atTop (𝓝 (1 + 2 * 0 * c)))
  exact ⟨hA, hA.eventually (isOpen_Ioi.mem_nhds (by norm_num))⟩

/-- Joint continuity of the moving field correction in DOV L:airy-facts,
using joint evaluation and positive denominators. -/
theorem continuous_terminalShiftFiniteField_joint (c : ℝ) :
    Continuous (fun p : C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q}) =>
      terminalShiftFiniteField p.2.1 p.2.2.val c p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Continuous (fun z : (C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q})) × (ℝ × ℝ) =>
      z.1.1 (z.1.2.1 * z.2.1, z.1.2.1 * z.2.2 + c)) := by
    exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))
  have hq : Continuous (fun z : (C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q})) × (ℝ × ℝ) =>
      z.1.2.2.val) := by fun_prop
  change Continuous (fun z : (C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q})) × (ℝ × ℝ) =>
    z.1.1 (z.1.2.1 * z.2.1, z.1.2.1 * z.2.2 + c) / z.1.2.2.val +
      ((2 * c / (z.1.2.2.val + 1)) ^ 2 / z.1.2.2.val) +
        (4 * c / (z.1.2.2.val + 1)) * (z.2.2 - z.2.1))
  have hne : ∀ z : (C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q})) × (ℝ × ℝ),
      z.1.2.2.val ≠ 0 := fun z => ne_of_gt z.1.2.2.property
  have hne1 : ∀ z : (C(ℝ × ℝ, ℝ) × (ℝ × {q : ℝ // 0 < q})) × (ℝ × ℝ),
      z.1.2.2.val + 1 ≠ 0 := fun z => ne_of_gt (by linarith [z.1.2.2.property])
  exact ((he.div hq hne).add (((continuous_const.div (hq.add continuous_const) hne1).pow 2).div hq
    hne)).add
    ((continuous_const.div (hq.add continuous_const) hne1).mul (by fun_prop))

/-- Moving positive clock parameters preserve weak convergence through the
terminal-shift correction, by `brownian_fixed_slab_pair_deterministic` (DOV L:airy-facts). -/
theorem terminalShiftFiniteField_varying_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (U : ℕ → Ω → C(ℝ × ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (p : ℕ → ℝ × {q : ℝ // 0 < q}) (q : ℝ × {q : ℝ // 0 < q}) (c : ℝ)
    (hU : TendstoInDistribution U atTop V (fun _ => μ) ν)
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoInDistribution (fun n ω => terminalShiftFiniteField (p n).1 (p n).2.val c (U n ω))
      atTop (fun ω => terminalShiftFiniteField q.1 q.2.val c (V ω)) (fun _ => μ) ν := by
  exact (brownian_fixed_slab_pair_deterministic μ ν U V p q hU hp).continuous_comp
    (continuous_terminalShiftFiniteField_joint c)

/-- Every weak subsequential limit has the parabolically corrected terminal
shift symmetry of DOV L:airy-facts, by `preliminaryAirySheet_terminal_dilation_law`. -/
theorem preliminaryAirySheet_terminal_shift_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : iIndepFun B μ) (V : Ω' → C(ℝ × ℝ, ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => μ) ν) :
    ∀ c : ℝ, ν.map V = (ν.map V).map (terminalShiftFiniteField 1 1 c) ∧
      ∀ (f : C(ℝ × ℝ, ℝ)) (x y : ℝ),
        terminalShiftFiniteField 1 1 c f (x, y) = f (x, y + c) + 2 * c * (y - x) + c ^ 2 := by
  intro c
  let A : ℕ → ℝ := fun n => 1 + 2 * ((⟨φ n + 1, Nat.succ_pos (φ n)⟩ : ℕ+) : ℝ) ^
    (-(1 / 3 : ℝ)) * c
  let p : ℕ → ℝ × {q : ℝ // 0 < q} := fun n =>
    (A n, ⟨max (1 / 2) (Real.sqrt (A n)), by positivity⟩)
  let q : ℝ × {q : ℝ // 0 < q} := (1, ⟨1, by norm_num⟩)
  -- The clocks and their square roots converge; the clamp supplies positivity at every index.
  have hA : Tendsto A atTop (𝓝 1) := (terminal_shift_clock_tendsto c).1.comp hφ.tendsto_atTop
  have hs : Tendsto (fun n => Real.sqrt (A n)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hA
  have hp : Tendsto p atTop (𝓝 q) := by
    apply hA.prodMk_nhds
    apply tendsto_subtype_rng.mpr
    simpa only [max_eq_right (show (1 / 2 : ℝ) ≤ 1 by norm_num)] using
      (tendsto_const_nhds.max hs : Tendsto (fun n => max (1 / 2 : ℝ) (Real.sqrt (A n)))
        atTop (𝓝 (max (1 / 2 : ℝ) 1)))
  have hm := terminalShiftFiniteField_varying_limit μ ν _ V p q c hlim hp
  -- Eventually the original clock is positive and the clamp is inactive.
  have hpos : ∀ᶠ n in atTop, 0 < A n := hA.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ Real.sqrt (A n) :=
    (hs.eventually (isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).mono fun _ h => h.le
  have heq : ∀ᶠ n in atTop,
      (⟨μ.map (fun ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω)),
        inferInstance⟩ :
        ProbabilityMeasure C(ℝ × ℝ, ℝ)) =
      ⟨μ.map (fun ω => terminalShiftFiniteField (p n).1 (p n).2.val c
        (preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))), inferInstance⟩ := by
    filter_upwards [hpos, hhalf] with n hn hh
    apply Subtype.ext
    have hl := preliminaryAirySheet_terminal_dilation_law μ B hB hind (φ n) c hn
    change μ.map (fun ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω)) =
      (μ.map (fun ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))).map
        (terminalShiftFiniteField (A n) (Real.sqrt (A n)) c) at hl
    rw [AEMeasurable.map_map_of_aemeasurable
      (continuous_terminalShiftFiniteField (A n) (Real.sqrt (A n)) c).measurable.aemeasurable
      (hlim.forall_aemeasurable n)] at hl
    simpa only [p, max_eq_right hh, Function.comp_def] using hl
  constructor
  · -- The finite laws agree eventually, so uniqueness identifies the two limit laws.
    have hu := tendsto_nhds_unique_of_eventuallyEq hlim.tendsto hm.tendsto heq
    have hu' := congrArg ProbabilityMeasure.toMeasure hu
    change ν.map V = ν.map (fun ω => terminalShiftFiniteField 1 1 c (V ω)) at hu'
    calc
      ν.map V = ν.map (fun ω => terminalShiftFiniteField 1 1 c (V ω)) := hu'
      _ = (ν.map V).map (terminalShiftFiniteField 1 1 c) :=
        (AEMeasurable.map_map_of_aemeasurable
          (continuous_terminalShiftFiniteField 1 1 c).measurable.aemeasurable
            hlim.aemeasurable_limit).symm
  · intro f x y
    simp only [terminalShiftFiniteField, ContinuousMap.coe_mk, one_mul]
    ring

end PathLaws.DL
