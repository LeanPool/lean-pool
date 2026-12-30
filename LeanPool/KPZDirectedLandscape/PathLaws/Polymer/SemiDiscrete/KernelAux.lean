/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ZBoundary
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.BoundaryPathDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ExponentialLeftBound
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SublinearLeft
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.IsCompactSimplex
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.ContinuousSimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.IntegrableOnSimplexWeight

/-! # Kernel aux -/

@[expose] public section

/-!
# Finite-layer semi-discrete polymer kernels

Provider definitions and elementary finite-layer kernel results.

Source: Groathouse--Rassoul-Agha--Seppäläinen--Sorensen,
*Jointly invariant measures for the KPZ equation*, arXiv:2309.17276v3,
`sec:OCYSHE`, `OCYpart`, `Zcomp`, `Zf`; analytic interfaces for `prop:OCYinvar`.
Pinned source SHA-256: 41b337b75288df419a72a3629a2280bc43c1e8d67cbb1481fc4ac1cc133d77de.

The environment consists of arbitrary continuous real paths on integer levels.
Levels are inclusive. There are `n - m` integration coordinates, including none
when `m = n`. The zero-dimensional Lebesgue integral gives the exponential
increment in this case. Ordered endpoints and positive temperature are subtypes.
Each partition value retains its integrability certificate and defining equation.
Integration on a subtype of the real line uses the pullback of Lebesgue measure;
thus no kernel is extended to unordered endpoints.

KH-E36 supplies the absolute-integrability domain of the boundary integral.
KH-E52 supplies integer levels and the analytic well-definedness interfaces used
later in `prop:OCYinvar`. No queue map, probability law, or invariance assertion
is drafted here. There are no additional erratum candidates or open conventions.
-/

open MeasureTheory Set Filter Topology

namespace PathLaws.Polymer.SemiDiscrete

/-- H `OCYpart`, equal levels: the kernel is the exponential of one path increment. -/
theorem zSd_same_level_provider (B : Environment) (β : InverseTemperature) (m : ℤ)
    (xy : OrderedEndpoints) :
    (zSd B β ⟨(m, m), le_rfl⟩ xy).val =
      Real.exp (β.val * (B m xy.val.2 - B m xy.val.1)) := by
  -- In dimension zero the simplex is the singleton empty tuple, of mass one.
  have hs : simplex 0 xy.val.1 xy.val.2 = Set.univ := by
    ext w
    simp only [simplex, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i⟩
  change (∫ w in simplex (m - m).toNat xy.val.1 xy.val.2,
    simplexWeight B β m (m - m).toNat xy.val.1 xy.val.2 w) = _
  have hd : (m - m).toNat = 0 := by omega
  rw [hd, hs]
  simp [simplexWeight, Fin.snoc, MeasureTheory.measureReal_def, volume_pi, Measure.pi_empty_univ]

/-- H `OCYpart`, several levels and zero horizontal length: the simplex has zero volume. -/
theorem zSd_same_endpoint_provider (B : Environment) (β : InverseTemperature)
    (m n : ℤ) (hmn : m < n) (x : ℝ) :
    (zSd B β ⟨(m, n), hmn.le⟩ ⟨(x, x), le_rfl⟩).val = 0 := by
  -- A positive-dimensional simplex with equal endpoints is a null singleton.
  have hd : 0 < (n - m).toNat := by omega
  have : Nonempty (Fin (n - m).toNat) := ⟨⟨0, hd⟩⟩
  have hs : simplex (n - m).toNat x x = {fun _ => x} := by
    simp [simplex, monotone_const]
  change (∫ w in simplex (n - m).toNat x x,
    simplexWeight B β m (n - m).toNat x x w) = 0
  rw [hs]
  simp

/-- H `OCYpart`: every valid finite-layer partition function is nonnegative. -/
theorem zSd_nonneg_provider (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) : 0 ≤ (zSd B β mn xy).val := by
  -- Integrate the pointwise positive exponential weight.
  exact integral_nonneg (fun _ => (Real.exp_pos _).le)

/-- H `OCYpart`: a simplex with distinct endpoints has positive Lebesgue volume. -/
theorem volume_simplex_pos (d : ℕ) (x y : ℝ) (hxy : x < y) :
    0 < volume (simplex d x y) := by
  -- Strictly ordered interior tuples form a nonempty open subset of the simplex.
  let U : Set (Fin d → ℝ) := {w | (∀ i, x < w i ∧ w i < y) ∧ StrictMono w}
  have ho : IsOpen U := by
    simp only [U, StrictMono, Set.ofPred_and, Set.ofPred_forall]
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply i)).inter
          (isOpen_lt (continuous_apply i) continuous_const)
    · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let δ : ℝ := (y - x) / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hxy) hden
  have hδeq : δ * ((d : ℝ) + 1) = y - x := div_mul_cancel₀ _ hden.ne'
  have hne : U.Nonempty := by
    refine ⟨fun i => x + δ * ((i.val : ℝ) + 1), ?_, ?_⟩
    · intro i
      have hi : (i.val : ℝ) < (d : ℝ) := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
      constructor
      · nlinarith only [hδ, hi0]
      · nlinarith only [mul_lt_mul_of_pos_left (add_lt_add_right hi 1) hδ, hδeq]
    · intro i j hij
      have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      dsimp only
      nlinarith only [mul_lt_mul_of_pos_left (add_lt_add_right hij' 1) hδ]
  have hsub : U ⊆ simplex d x y := by
    intro w hw
    exact ⟨⟨fun i => (hw.1 i).1.le, fun i => (hw.1 i).2.le⟩, hw.2.monotone⟩
  exact lt_of_lt_of_le (ho.measure_pos volume hne) (measure_mono hsub)

/-- H `OCYpart`: strict positivity holds exactly for equal levels or positive horizontal length. -/
theorem zSd_pos_iff_provider (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) :
    0 < (zSd B β mn xy).val ↔ mn.val.1 = mn.val.2 ∨ xy.val.1 < xy.val.2 := by
  constructor
  · intro hp
    by_contra h
    have hmn : mn.val.1 < mn.val.2 := lt_of_le_of_ne mn.property (fun he => h (Or.inl he))
    have he : xy.val.1 = xy.val.2 := le_antisymm xy.property (not_lt.mp (fun he => h (Or.inr he)))
    have hz := zSd_same_endpoint_provider B β mn.val.1 mn.val.2 hmn xy.val.1
    have hexy : xy = ⟨(xy.val.1, xy.val.1), le_rfl⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl he.symm
    rw [hexy] at hp
    exact (ne_of_gt hp) hz
  · rintro (hmn | hxy)
    · have hemn : mn = ⟨(mn.val.1, mn.val.1), le_rfl⟩ := by
        apply Subtype.ext
        exact Prod.ext rfl hmn.symm
      rw [hemn, zSd_same_level_provider]
      exact Real.exp_pos _
    · have hv := volume_simplex_pos (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2 hxy
      have : NeZero (volume.restrict (simplex (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2)) :=
        ⟨fun he => hv.ne' (by simpa [he] using
          (Measure.restrict_apply_univ (μ := volume)
            (s := simplex (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2)).symm)⟩
      exact integral_exp_pos (integrableOn_simplexWeight B β _ _ _ _)

/-- Joint continuity of the exponential integrand of H `OCYpart`. -/
theorem continuous_simplexWeight_joint (m : ℤ) (d : ℕ) :
    Continuous (fun q : (Environment × InverseTemperature × OrderedEndpoints) × (Fin d → ℝ) =>
      simplexWeight q.1.1 q.1.2.1 m d q.1.2.2.val.1 q.1.2.2.val.2 q.2) := by
  exact (continuous_simplexWeight_joint_real m d).comp
    (show Continuous (fun q : (Environment × InverseTemperature × OrderedEndpoints) ×
      (Fin d → ℝ) => ((q.1.1, (q.1.2.1, q.1.2.2.val)), q.2)) from by fun_prop)

/-- Fixed-simplex change of variables for H `OCYpart`. -/
theorem integral_simplex_affine (d : ℕ) (x y : ℝ) (hxy : x < y)
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    IntegrableOn f (simplex d x y) volume ∧
    IntegrableOn (fun w => f (fun i => x + (y - x) * w i)) (simplex d 0 1) volume ∧
    (∫ w in simplex d x y, f w) =
      (y - x) ^ d * ∫ w in simplex d 0 1, f (fun i => x + (y - x) * w i) := by
  have ha : 0 < y - x := sub_pos.mpr hxy
  have hmem (w : Fin d → ℝ) :
      (fun i => x + (y - x) * w i) ∈ simplex d x y ↔ w ∈ simplex d 0 1 := by
    constructor
    · rintro ⟨⟨hl, hr⟩, hm⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        have := hl i
        change 0 ≤ w i
        nlinarith only [this, ha]
      · intro i
        have := hr i
        change w i ≤ 1
        nlinarith only [this, ha]
      · intro i j hij
        have := hm hij
        nlinarith only [this, ha]
    · rintro ⟨⟨hl, hr⟩, hm⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        have := hl i
        change x ≤ x + (y - x) * w i
        nlinarith only [this, ha]
      · intro i
        have := hr i
        change x + (y - x) * w i ≤ y
        nlinarith only [this, ha]
      · intro i j hij
        have := hm hij
        nlinarith only [this, ha]
  refine ⟨hf.continuousOn.integrableOn_compact (isCompact_simplex d x y),
    (hf.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_simplex d 0 1), ?_⟩
  let F := (simplex d x y).indicator f
  have hchange : (∫ w, F ((fun _ => x) + (y - x) • w)) =
      ((y - x) ^ d)⁻¹ * ∫ w, F w := by
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) (fun w => F ((fun _ => x) + w))
      (y - x) (hR := ha.le)]
    rw [integral_add_left_eq_self]
    simp only [Module.finrank_pi,
      Fintype.card_fin, smul_eq_mul]
  have heq : (fun w => F ((fun _ => x) + (y - x) • w)) =
      (simplex d 0 1).indicator (fun w => f (fun i => x + (y - x) * w i)) := by
    funext w
    have hid : ((fun _ => x) + (y - x) • w) = fun i => x + (y - x) * w i := rfl
    rw [hid]
    by_cases hw : w ∈ simplex d 0 1
    · simp only [F, Set.indicator_of_mem hw, Set.indicator_of_mem (hmem w |>.2 hw)]
    · simp only [F, Set.indicator_of_notMem hw,
        Set.indicator_of_notMem (fun h => hw (hmem w |>.1 h))]
  rw [heq, integral_indicator (isCompact_simplex d 0 1).measurableSet,
    integral_indicator (isCompact_simplex d x y).measurableSet] at hchange
  have hpow : (y - x) ^ d ≠ 0 := pow_ne_zero _ ha.ne'
  calc
    _ = (y - x) ^ d * (((y - x) ^ d)⁻¹ * ∫ w in simplex d x y, f w) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
    _ = _ := by rw [hchange]

/-- Continuity of a compactly restricted parameter integral, used for H `OCYpart`. -/
theorem continuous_integral_compact {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (d : ℕ) (f : X × (Fin d → ℝ) → ℝ)
    (hf : Continuous f) (K : Set (Fin d → ℝ)) (hK : IsCompact K) :
    (∀ q, IntegrableOn (fun w => f (q, w)) K volume) ∧
    Continuous (fun q => ∫ w in K, f (q, w)) := by
  refine ⟨fun q => (hf.comp (continuous_const.prodMk
    continuous_id)).continuousOn.integrableOn_compact hK, ?_⟩
  rw [continuous_iff_continuousAt]
  intro q₀
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (hf.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
  have he : ∀ᶠ q in 𝓝 q₀, ∀ w ∈ K, ‖f (q, w)‖ ≤ C + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    have hlt : ‖f (q₀, w)‖ < C + 1 := lt_of_le_of_lt
      (hC (Set.mem_image_of_mem _ hw)) (lt_add_one C)
    exact ((hf.norm.continuousAt).eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  apply continuousAt_of_dominated (bound := fun _ => C + 1)
  · exact Filter.Eventually.of_forall fun q =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [he] with q hq
    exact (ae_restrict_mem hK.measurableSet).mono fun w hw => hq w hw
  · exact integrableOn_const hK.measure_ne_top
  · exact Filter.Eventually.of_forall fun w =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The fixed-simplex formula of H `OCYpart`, including coincident endpoints. -/
theorem integral_simplex_affine_of_le (d : ℕ) (x y : ℝ) (hxy : x ≤ y)
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    IntegrableOn f (simplex d x y) volume ∧
    IntegrableOn (fun w => f (fun i => x + (y - x) * w i)) (simplex d 0 1) volume ∧
    (∫ w in simplex d x y, f w) =
      (y - x) ^ d * ∫ w in simplex d 0 1, f (fun i => x + (y - x) * w i) := by
  refine ⟨hf.continuousOn.integrableOn_compact (isCompact_simplex d x y),
    (hf.comp (by fun_prop)).continuousOn.integrableOn_compact (isCompact_simplex d 0 1), ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · cases d with
    | zero =>
      have hs (a b : ℝ) : simplex 0 a b = Set.univ := by
        ext w
        simp [simplex, Monotone]
      have he : (fun w : Fin 0 → ℝ => f (fun i => x + (x - x) * w i)) = f := by
        funext w
        congr 1
        funext i
        exact Fin.elim0 i
      rw [he, hs, hs]
      simp
    | succ d =>
      have hs : simplex (d + 1) x x = {fun _ => x} := by
        simp [simplex, monotone_const]
      rw [hs]
      simp
  · exact (integral_simplex_affine d x y hlt f hf).2.2

/-- H `OCYpart`: joint continuity in the continuous environment, temperature and endpoints. -/
theorem continuous_zSd_joint (mn : LevelInterval) :
    Continuous (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (zSd q.1 q.2.1 mn q.2.2).val) := by
  -- Rescale the ordered integration region to the fixed unit simplex.
  let d := (mn.val.2 - mn.val.1).toNat
  have hc : Continuous (fun p : (Environment × InverseTemperature × OrderedEndpoints) ×
      (Fin d → ℝ) => simplexWeight p.1.1 p.1.2.1 mn.val.1 d p.1.2.2.val.1 p.1.2.2.val.2
        (fun i => p.1.2.2.val.1 + (p.1.2.2.val.2 - p.1.2.2.val.1) * p.2 i)) := by
    have ht : Continuous (fun p : (Environment × InverseTemperature × OrderedEndpoints) ×
        (Fin d → ℝ) => (p.1, fun i =>
          p.1.2.2.val.1 + (p.1.2.2.val.2 - p.1.2.2.val.1) * p.2 i)) := by fun_prop
    exact (continuous_simplexWeight_joint mn.val.1 d).comp ht
  have hi := continuous_integral_compact d _ hc (simplex d 0 1) (isCompact_simplex d 0 1)
  have hp : Continuous (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (q.2.2.val.2 - q.2.2.val.1) ^ d) := by fun_prop
  convert hp.mul hi.2 using 1
  funext q
  exact (integral_simplex_affine_of_le d q.2.2.val.1 q.2.2.val.2 q.2.2.property
    (simplexWeight q.1 q.2.1 mn.val.1 d q.2.2.val.1 q.2.2.val.2)
    (continuous_simplexWeight q.1 q.2.1 _ _ _ _)).2.2

/-- H `OCYpart`: joint Borel measurability needed for random continuous environments. -/
theorem measurable_zSd_provider (mn : LevelInterval) :
    Measurable (fun q : Environment × InverseTemperature × OrderedEndpoints =>
      (zSd q.1 q.2.1 mn q.2.2).val) :=
  (continuous_zSd_joint mn).measurable

/-- Changing only the terminal endpoint in the weight of H `OCYpart`. -/
theorem simplexWeight_change_right (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y R : ℝ) (w : Fin d → ℝ) :
    simplexWeight B β m d x y w =
      Real.exp (β.val * (B (m + (d : ℤ)) y - B (m + (d : ℤ)) R)) *
        simplexWeight B β m d x R w := by
  unfold simplexWeight
  rw [← Real.exp_add]
  congr 1
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_last]
  ring

/-- Endpoint domination for H `OCYpart`, used to dominate boundary integrals. -/
theorem zSd_le_right (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (x y R : ℝ) (hxy : x ≤ y) (hyR : y ≤ R) :
    (zSd B β mn ⟨(x, y), hxy⟩).val ≤
      Real.exp (β.val * (B mn.val.2 y - B mn.val.2 R)) *
        (zSd B β mn ⟨(x, R), hxy.trans hyR⟩).val := by
  let d := (mn.val.2 - mn.val.1).toNat
  have hlevel : mn.val.1 + (d : ℤ) = mn.val.2 := by
    dsimp [d]
    omega
  have hs : simplex d x y ⊆ simplex d x R := by
    intro w hw
    exact ⟨⟨hw.1.1, fun i => (hw.1.2 i).trans hyR⟩, hw.2⟩
  change (∫ w in simplex d x y, simplexWeight B β mn.val.1 d x y w) ≤
    _ * ∫ w in simplex d x R, simplexWeight B β mn.val.1 d x R w
  simp_rw [simplexWeight_change_right B β mn.val.1 d x y R, hlevel]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact setIntegral_mono_set (integrableOn_simplexWeight B β _ _ _ _)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hs)

/-- The first-step factorization of the weight in H `OCYpart`. -/
theorem simplexWeight_cons (B : Environment) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y w : ℝ) (u : Fin d → ℝ) :
    simplexWeight B β m (d + 1) x y (Fin.cons w u) =
      Real.exp (β.val * (B m w - B m x)) * simplexWeight B β (m + 1) d w y u := by
  unfold simplexWeight
  rw [← Real.exp_add]
  congr 1
  simp only [← Fin.cons_snoc_eq_snoc_cons, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  simp only [add_assoc, add_comm, add_left_comm]
  ring_nf

/-- First-coordinate slicing of the ordered simplex in H `OCYpart`. -/
theorem cons_mem_simplex_iff (d : ℕ) (x y w : ℝ) (u : Fin d → ℝ) :
    Fin.cons w u ∈ simplex (d + 1) x y ↔ w ∈ Set.Icc x y ∧ u ∈ simplex d w y := by
  constructor
  · rintro ⟨⟨hl, hr⟩, hm⟩
    refine ⟨⟨hl 0, hr 0⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i
      exact hm (show (0 : Fin (d + 1)) ≤ i.succ from Fin.zero_le _)
    · intro i
      exact hr i.succ
    · intro i j hij
      exact hm (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨hw, ⟨⟨hl, hr⟩, hm⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hw.1
      | succ i => exact hw.1.trans (hl i)
    · intro i
      cases i using Fin.cases with
      | zero => exact hw.2
      | succ i => exact hr i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact hl j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have hi : (i.val + 1 : ℕ) ≤ 0 := hij
          omega
        | succ j => exact hm (Fin.succ_le_succ_iff.mp hij)

/-- Sublinear left slopes give an affine envelope on every left half-line in H `Zf`. -/
theorem sublinear_affine_envelope (b : C(ℝ, ℝ))
    (hb : Tendsto (fun t : ℝ => b t / t) atBot (𝓝 0)) (ε y : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ y, |b t| ≤ C - ε * t := by
  have he : ∀ᶠ t : ℝ in atBot, |b t / t| < ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      hb.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp he
  let R := min L (min y (-1))
  have hRL : R ≤ L := min_le_left _ _
  have hRy : R ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have hRn : R < 0 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc R y)).bddAbove_image
    ((b.continuous.abs).add (continuous_const.mul continuous_id)).continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro t hty
  by_cases ht : t ≤ R
  · have htn : t < 0 := lt_of_le_of_lt ht hRn
    have hv := (hL t (ht.trans hRL)).le
    rw [abs_div, abs_of_neg htn] at hv
    have hv' : |b t| ≤ ε * (-t) := (div_le_iff₀ (neg_pos.mpr htn)).mp hv
    nlinarith only [hv', le_max_right M 0]
  · have hv := hM (Set.mem_image_of_mem _ (show t ∈ Set.Icc R y from ⟨(not_le.mp ht).le, hty⟩))
    have hv' : |b t| + ε * t ≤ max M 0 := hv.trans (le_max_left _ _)
    linarith only [hv']

end PathLaws.Polymer.SemiDiscrete
