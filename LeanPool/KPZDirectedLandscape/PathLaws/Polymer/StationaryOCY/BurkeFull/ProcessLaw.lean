/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerInduction
public import Mathlib.Probability.Independence.Process.Basic

/-! # Process law -/

@[expose] public section

/-!
# Continuous horizontal outputs

Measurability and the common continuity event in Z, `cor:Burke`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.BF.Burke

/-- Zero is in every horizontal parameter interval, including a middle
interval of length zero; Z, `cor:Burke`. -/
theorem zero_mem_interval {n : ℕ+} (x : DownRightPath n) (k : Fin (n.val + 1)) :
    (0 : ℝ≥0) ∈ horizontalInterval x k := by
  unfold horizontalInterval
  split
  · rename_i hk
    exact sub_nonneg.mpr (x.property (show
      (⟨k.val - 1, by omega⟩ : Fin n.val) ≤ ⟨k.val, hk.2⟩ from by
        change k.val - 1 ≤ k.val
        omega))
  · exact mem_univ _

/-- Every horizontal output is pinned to zero at the beginning of its
parameter interval; Z, `cor:Burke`. -/
theorem horizontal_zero {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (x : DownRightPath n) (k : Fin (n.val + 1)) :
    horizontal M x k ⟨0, zero_mem_interval x k⟩ = 0 := by
  unfold horizontal horizontalAlong
  split
  · norm_num
  · split
    · norm_num
    · norm_num

/-- A horizontal evaluation is measurable on the guarded model;
Z, `cor:Burke`, finite-dimensional passage. -/
theorem measurable_horizontal {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (k : Fin (n.val + 1)) (s : horizontalInterval x k) :
    Measurable (fun M : Model β n.val => horizontal M x k s) := by
  have hf (u : ℝ) (j : Fin (n.val + 1)) :
      Measurable (fun M : Model β n.val => F M u j) :=
    (measurable_Z_F j).2.comp (measurable_id.prodMk measurable_const)
  unfold horizontal horizontalAlong
  split
  · exact (hf _ _).sub (hf _ _)
  · split <;> exact (hf _ _).sub (hf _ _)

/-- A vertical ratio is measurable on the actual positive integral domain;
Z, `eq:gamma-law`. -/
theorem measurable_ratio {β : PositiveReal} {n : ℕ} (u : ℝ) (i : Fin n) :
    Measurable (fun M : Model β n => G M u i) := by
  exact ((measurable_Z_F i.succ).1.comp
    (measurable_id.prodMk measurable_const)).div
    ((measurable_Z_F i.castSucc).1.comp
      (measurable_id.prodMk measurable_const))

/-- The common polynomial envelope gives continuity of every horizontal
output on one event; Z, `cor:Burke`, using the cited continuity input R. -/
theorem horizontal_continuous_ae {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (x : DownRightPath n) :
    ∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k) := by
  have he := (polynomial_brownian_envelope_moments_provider
    (⟨3 / 4, by norm_num, by norm_num⟩ : BrownianGrowthExponent)
    P (fun i M => M.val i) hB).1
  filter_upwards [he] with M hM
  obtain ⟨hA, hb⟩ := polynomialBrownianEnvelope_bound_provider _ M.val hM
  have hf (k : Fin (n.val + 1)) : Continuous (fun u => F M u k) :=
    ((continuous_Z_of_polynomial M _ (zero_le_one.trans hA) hb k).log
      (fun u => (M.property u k).2.ne')).const_mul _
  intro k
  have hs : Continuous (fun s : horizontalInterval x k => (s.val : ℝ)) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  unfold horizontal horizontalAlong
  split
  · exact ((hf _).comp (continuous_const.add hs)).sub continuous_const
  · split
    · exact continuous_const.sub ((hf _).comp (continuous_const.sub hs))
    · exact ((hf _).comp (continuous_const.add hs)).sub continuous_const

private theorem bottom_sub {β : PositiveReal} {n : ℕ+} (M : Model β n.val)
    (x : DownRightPath n) (s t : horizontalInterval x 0) :
    horizontal M x 0 t - horizontal M x 0 s =
      F M (x.val 0 + (t.val : ℝ)) 0 - F M (x.val 0 + (s.val : ℝ)) 0 := by
  change (F M (x.val 0 + (t.val : ℝ)) 0 - F M (x.val 0) 0) -
    (F M (x.val 0 + (s.val : ℝ)) 0 - F M (x.val 0) 0) = _
  ring

section CornerLaw

variable (h_corner_product_law : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0),
    HasLaw
      (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0)))
      ((P.map (fun M => U M x k s t ℓ)).prod
        ((Measure.pi (fun j : Fin m =>
          gaussianReal 0
            ⟨a j.succ - a j.castSucc,
              (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)).prod
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))) P)

include h_corner_product_law

/-- Arbitrary strictly ordered horizontal meshes at the lowest level have
independent Gaussian increments; Z, `cor:Burke`, finite meshes. -/
theorem lowest_horizontal_mesh_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n)
    (m : ℕ) (t : Fin (m + 1) → horizontalInterval x 0)
    (ht : StrictMono (fun j => (t j).val)) :
    iIndepFun (fun j : Fin m => fun M =>
      horizontal M x 0 (t j.succ) - horizontal M x 0 (t j.castSucc)) P ∧
      ∀ j : Fin m, HasLaw (fun M =>
        horizontal M x 0 (t j.succ) - horizontal M x 0 (t j.castSucc))
        (gaussianReal 0 ((t j.succ).val - (t j.castSucc).val)) P := by
  have ht' : StrictMono (fun j => ((t j).val : ℝ)) := ht
  by_cases hz : (t 0).val = 0
  · let a : Fin (m + 1) → ℝ := fun j => x.val 0 + ((t j).val : ℝ)
    have ha : StrictMono a := by
      intro i j hij
      dsimp only [a]
      linarith only [ht' hij]
    have ha0 : a 0 = x.val 0 := by simp only [a, hz, NNReal.coe_zero, add_zero]
    obtain ⟨hi, hg, _⟩ := lowest_mesh_properties_of_deps
      h_corner_product_law P hB hind x a ha ha0
    have he (j : Fin m) (M : Model β n.val) : X M a j =
        horizontal M x 0 (t j.succ) - horizontal M x 0 (t j.castSucc) :=
      (bottom_sub M x _ _).symm
    refine ⟨by simpa only [he] using hi, fun j => ?_⟩
    convert hg j using 1
    · funext M
      exact (he j M).symm
    · congr 1
      apply NNReal.eq
      rw [NNReal.coe_sub (ht.monotone j.castSucc_le_succ)]
      change ((t j.succ).val : ℝ) - ((t j.castSucc).val : ℝ) =
        (x.val 0 + ((t j.succ).val : ℝ)) - (x.val 0 + ((t j.castSucc).val : ℝ))
      ring
  · have hpos : 0 < ((t 0).val : ℝ) := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hz)
    let a : Fin (m + 2) → ℝ :=
      Fin.cons (x.val 0) (fun j => x.val 0 + ((t j).val : ℝ))
    have ha : StrictMono a := Fin.strictMono_cons.mpr ⟨fun j => by
      have hj := ht'.monotone (Fin.zero_le j)
      linarith only [hpos, hj], by
        intro i j hij
        linarith only [ht' hij]⟩
    have ha0 : a 0 = x.val 0 := rfl
    obtain ⟨hi, hg, _⟩ := lowest_mesh_properties_of_deps
      h_corner_product_law P hB hind x a ha ha0
    have he (j : Fin m) (M : Model β n.val) : X M a j.succ =
        horizontal M x 0 (t j.succ) - horizontal M x 0 (t j.castSucc) := by
      rw [bottom_sub]
      simp only [X, a, Fin.cons_succ, ← Fin.succ_castSucc]
    refine ⟨?_, fun j => ?_⟩
    · simpa only [he] using hi.precomp (Fin.succ_injective m)
    · convert hg j.succ using 1
      · funext M
        exact (he j M).symm
      · congr 1
        apply NNReal.eq
        rw [NNReal.coe_sub (ht.monotone j.castSucc_le_succ)]
        change ((t j.succ).val : ℝ) - ((t j.castSucc).val : ℝ) =
          (x.val 0 + ((t j.succ).val : ℝ)) - (x.val 0 + ((t j.castSucc).val : ℝ))
        ring

/-- Each lowest horizontal evaluation has the Brownian marginal law;
Z, `cor:Burke`, with the zero-time evaluation treated directly. -/
theorem lowest_horizontal_eval_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n)
    (t : horizontalInterval x 0) :
    HasLaw (fun M => horizontal M x 0 t) (gaussianReal 0 t.val) P := by
  by_cases hz : t.val = 0
  · have ht : t = ⟨0, zero_mem_interval x 0⟩ := Subtype.ext hz
    rw [ht]
    simpa only [gaussianReal_zero_var, horizontal_zero] using
      (hasLaw_dirac_of_ae_eq (P := P) (x := (0 : ℝ)) (Filter.Eventually.of_forall
        fun M : Model β n.val => horizontal_zero M x 0))
  · let a : Fin (1 + 1) → ℝ := ![x.val 0, x.val 0 + (t.val : ℝ)]
    have ha : StrictMono a := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      fin_cases j
      change x.val 0 < x.val 0 + (t.val : ℝ)
      have hp : 0 < (t.val : ℝ) := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hz)
      linarith only [hp]
    have ha0 : a 0 = x.val 0 := rfl
    have hl := (lowest_mesh_properties_of_deps h_corner_product_law P hB hind x a ha ha0).2.1 0
    convert hl using 1
    · funext M
      change (F M (x.val 0 + (t.val : ℝ)) 0 - F M (x.val 0) 0) =
        (F M (x.val 0 + (t.val : ℝ)) 0 - F M (x.val 0) 0)
      rfl
    · congr 1
      apply NNReal.eq
      change (t.val : ℝ) = (x.val 0 + (t.val : ℝ)) - x.val 0
      ring

/-- The lowest horizontal output is Brownian on its parameter interval;
Z, `cor:Burke`, finite-dimensional laws and the common continuity event. -/
theorem lowest_horizontal_brownian_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n) :
    is_standard_brownian_on (horizontalInterval x 0)
      (fun s M => horizontal M x 0 s) P := by
  refine ⟨zero_mem_interval x 0,
    lowest_horizontal_eval_of_deps h_corner_product_law P hB hind x,
    lowest_horizontal_mesh_of_deps h_corner_product_law P hB hind x, ?_⟩
  filter_upwards [horizontal_continuous_ae P hB x] with M hM
  exact hM 0

end CornerLaw

/-- Restricting a Brownian output to a smaller interval containing zero
preserves its laws, including singleton intervals; Z, `cor:Burke`. -/
theorem brownian_restrict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I J : Set ℝ≥0} (X : I → Ω → ℝ) (hX : is_standard_brownian_on I X P)
    (hJI : J ⊆ I) (hJ0 : 0 ∈ J) :
    is_standard_brownian_on J (fun t => X ⟨t.val, hJI t.property⟩) P := by
  refine ⟨hJ0, fun t => hX.2.1 ⟨t.val, hJI t.property⟩, ?_, ?_⟩
  · intro m t ht
    exact hX.2.2.1 m (fun j => ⟨(t j).val, hJI (t j).property⟩) ht
  · filter_upwards [hX.2.2.2] with ω hω
    exact hω.comp (continuous_subtype_val.subtype_mk (fun t => hJI t.property))

/-- Brownian finite-dimensional laws and the continuous-path event pull
back along the upper-model projection; Z, `cor:Burke`. -/
theorem brownian_pullback {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (d : Ω → Ω') (md : Measurable d)
    {I : Set ℝ≥0} (X : I → Ω' → ℝ)
    (hX : is_standard_brownian_on I X (P.map d)) :
    is_standard_brownian_on I (fun t ω => X t (d ω)) P := by
  refine ⟨hX.1, fun t => (hX.2.1 t).fun_comp (hasLaw_map md.aemeasurable), ?_, ?_⟩
  · intro m t ht
    obtain ⟨hi, hl⟩ := hX.2.2.1 m t ht
    exact ⟨pullback_independent P d md _ (fun j => (hl j).aemeasurable) hi,
      fun j => (hl j).fun_comp (hasLaw_map md.aemeasurable)⟩
  · exact ae_of_ae_map md.aemeasurable hX.2.2.2

/-- The terminal horizontal output is the reversed Brownian input;
Z, `eq:top-process` and the base case of `cor:Burke`. -/
theorem terminal_horizontal_brownian {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) (x : DownRightPath n) :
    is_standard_brownian_on (horizontalInterval x (Fin.last n.val))
      (fun s M => horizontal M x (Fin.last n.val) s) P := by
  let c := x.val ⟨n.val - 1, by have := n.pos; omega⟩
  let W : ℝ≥0 → Model β n.val → ℝ := fun t M =>
    -(reanchorPath c (M.val (Fin.last n.val)) (-(t : ℝ)))
  have hW : IsBrownianReal W P := ((hB (Fin.last n.val)).reanchor_provider c).1.2.1.neg
  have hr := brownian_restrict P (fun t : (univ : Set ℝ≥0) => W t.val)
    ((is_standard_brownian_on_univ_iff_provider W P).mpr hW)
    (J := horizontalInterval x (Fin.last n.val)) (subset_univ _)
    (zero_mem_interval x (Fin.last n.val))
  have he (s : horizontalInterval x (Fin.last n.val)) (M : Model β n.val) :
      horizontal M x (Fin.last n.val) s = W s.val M := by
    unfold horizontal horizontalAlong
    split
    · rename_i hz
      have hh := congrArg Fin.val hz
      change n.val = 0 at hh
      exact (n.pos.ne' hh).elim
    · split
      · change F M c (Fin.last n.val) - F M (c - (s.val : ℝ)) (Fin.last n.val) = W s.val M
        rw [(terminal_level_provider M c).2.1, (terminal_level_provider M (c - (s.val : ℝ))).2.1]
        change M.val (Fin.last n.val) c - M.val (Fin.last n.val) (c - (s.val : ℝ)) =
          -(M.val (Fin.last n.val) (-(s.val : ℝ) + c) - M.val (Fin.last n.val) c)
        rw [show -(s.val : ℝ) + c = c - (s.val : ℝ) by ring]
        ring
      · rename_i hnot
        exact (hnot rfl).elim
  have hf : (fun s M => horizontal M x (Fin.last n.val) s) =
      (fun s M => W s.val M) := funext (fun s => funext (he s))
  rw [hf]
  exact hr

end PathLaws.StationaryOCY.BF.Burke
