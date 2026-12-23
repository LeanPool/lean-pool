/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop
public import LeanPool.SolaUnique.Paper.Ratio.Localprop.PositiveReduction
public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Casea
public import LeanPool.SolaUnique.Paper.Ratio.Localprop.Stepb4

import LeanPool.SolaUnique.Paper.Flux.Super
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Finite.Local
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-!
# Local comparison (`localprop`)

"Assume (L) with `I ≥ 2`, where `b = A + E`
is a centered field with recession rate. Suppose that there exists a sign `σ ∈ {-1, 1}` with the
following two properties: (a) for every open set `D ⋐ Q` there exists `j_D ∈ ℕ` such that
`σ m_{i,j} ≥ 0` holds on `D` for `i ∈ {1,2}` and all `j ≥ j_D`; (b) the (nonnegative) measure `σm`
is either carried by a polar set or does not charge polar sets. Let `w := v₁ - v₂` and
`F₁₂ := b(x, Dv₁) - b(x, Dv₂)`. Then
`∫_Q η 𝟙_{|w|<k} F₁₂·Dw dx + ∫_Q T_k(w) F₁₂·Dη dx ≤ 0`
holds for every `k > 0` and every nonnegative Lipschitz function `η` with compact support in `Q`."
The paper continues: "the first integrand … is nonnegative, … the second one is integrable … In
particular, the proposition asserts that `η 𝟙_{|w|<k} |Dw|^p` is integrable."

Reading in Lean.
* (L) is `SatisfiesLocalFluxAssumptions` with `I ≥ 2`; the recession rate is
  `IsCenteredFieldWithRecessionRate`; `m` is the measure of (L2) (`IsLocalFluxLimitMeasure`); `v₁`,
  `v₂` with weak gradients `H₁`, `H₂` are the limits of (L3) for the first two indices
  (`IsLocalFluxLimit`, as in `IsRatioSetting`).
* `σ ∈ {-1, 1}` is a real number. "`σ m_{i,j} ≥ 0` on `D`": the negative Jordan part of `σ m_{i,j}`
  vanishes on `D`, i.e. `m_{i,j}⁻(D) = 0` for `σ = 1` and `m_{i,j}⁺(D) = 0` for `σ = -1`.
  `D ⋐ Q`: `D` open, `D̄` compact and contained in `Q`. The indices `i ∈ {1, 2}` are `i.val < 2`.
* (b): `|σm| = |m|`; "carried by a polar set": `|m|` vanishes off a polar Borel set; "does not
charge
  polar sets": `|m|` vanishes on every polar Borel set. "(nonnegative)" is a remark (it follows
  from (a) and (L2)), not a hypothesis.
* `T_k` is the frozen `trunc`; `Dw = H₁ - H₂`; `Dη` is the a.e. gradient `smoothGradient η`.
* The conclusion states, in this order, the integrability of the first integrand (its finiteness
  is what Fatou's lemma gives) and of the second, the
  inequality `(eq:local-comp)`, and the integrability of `η 𝟙_{|w|<k} |Dw|^p`.
-/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

private theorem real_lower_bound_on_compact {n : ℕ} {u : (Fin n → ℝ) → EReal}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hu : LowerSemicontinuousOn u K)
    (hbot : ∀ x ∈ K, u x ≠ ⊥) : ∃ c : ℝ, ∀ x ∈ K, (c : EReal) ≤ u x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn h hK hu
  by_cases ht : u x = ⊤
  · exact ⟨0, fun y hy => (le_top.trans_eq ht.symm).trans (hmin hy)⟩
  · refine ⟨(u x).toReal, fun y hy => ?_⟩
    rw [EReal.coe_toReal ht (hbot x hx)]
    exact hmin hy

private theorem shifted_ratio_setting {n : ℕ}
    (Q Q' : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hpos : ∀ i j, (mSeq i j).neg = 0) (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v : Fin 2 → (Fin n → ℝ) → ℝ) (H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hv : ∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (H i))
    (hQc : IsCompact (closure (Q' : Set (Fin n → ℝ)))) (hQ' : closure (Q' : Set (Fin n → ℝ)) ⊆ Q) :
    ∃ (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ),
      IsRatioSetting Q p hp hpn b 2 (by omega) mSeq vSeq (v 0) (v 1) (H 0) (H 1) Q' u₁ u₂ cStar
          := by
  have hs i := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos m hm
    i (v i) (H i) (hv i)).2.2
  obtain ⟨u₁, hu₁, hae₁, _⟩ := hs 0
  obtain ⟨u₂, hu₂, hae₂, _⟩ := hs 1
  obtain ⟨c₁, hc₁⟩ := real_lower_bound_on_compact hQc (hu₁.2.1.mono hQ') (fun x hx => hu₁.1 x
      (hQ' hx))
  obtain ⟨c₂, hc₂⟩ := real_lower_bound_on_compact hQc (hu₂.2.1.mono hQ') (fun x hx => hu₂.1 x
      (hQ' hx))
  let c := max (1 - c₁) (1 - c₂)
  have hc : 1 - c₁ ≤ c ∧ 1 - c₂ ≤ c := ⟨le_max_left _ _, le_max_right _ _⟩
  refine ⟨u₁, u₂, c, ⟨hL, hpos, hrec, hv 0, hv 1, hQc, hQ', hu₁, hae₁, hu₂, hae₂, ?_⟩⟩
  intro x hx
  constructor
  · calc
      (1 : EReal) ≤ ((c₁ + c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [hc.1])
      _ ≤ _ := by rw [EReal.coe_add]; exact add_le_add_left (hc₁ x hx) _
  · calc
      (1 : EReal) ≤ ((c₂ + c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith [hc.2])
      _ ≤ _ := by rw [EReal.coe_add]; exact add_le_add_left (hc₂ x hx) _

private theorem exists_limit_representative {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (mSeq : Fin 2 → ℕ → Radon.LocalSigned Q) (vSeq : Fin 2 → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b 2 (by omega) mSeq vSeq)
    (hpos : ∀ i j, (mSeq i j).neg = 0) (m : Radon.LocalSigned Q)
    (hm : IsLocalFluxLimitMeasure Q mSeq m) (i : Fin 2) (v : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H) :
    ∃ vt : (Fin n → ℝ) → EReal,
      ∀ (k : ℝ) (hk : 0 < k) (f : (Fin n → ℝ) → ℝ),
        IsLocalQuasiContinuousRep Q p (fun x => trunc k hk (v x)) f →
        QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
          (fun x => f x = (max ((-k : ℝ) : EReal) (min (k : EReal) (vt x))).toReal) := by
  have hv1 := (hv.choose_spec.2.1 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
  let G := fun (k : ℝ) x => if |v x| < k then H x else 0
  have ht (k : ℝ) (hk : 0 < k) :
      MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (v x)) (G k) := by
    have hW := trunc_locJet le_rfl k hk hv1
    refine ⟨?_, ?_, hW.2.2⟩
    · intro V hVc hVQ
      have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
        isFiniteMeasure_restrict.2 ((measure_mono
          (subset_closure : (V : Set (Fin n → ℝ)) ⊆ closure (V : Set (Fin n → ℝ)))).trans_lt
            hVc.measure_lt_top).ne
      exact MemLp.of_bound (hW.1 V hVc hVQ).aestronglyMeasurable k
        (ae_of_all _ fun x => abs_trunc_le_height k hk (v x))
    · intro V hVc hVQ
      obtain ⟨_, _, hlin⟩ := (lem_super Q p hp hpn b 2 (by omega) mSeq vSeq hL hpos m hm
        i v H hv).2.1 _ hVc hVQ
      have hm := (hW.2.1 V hVc hVQ).aestronglyMeasurable
      refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.2 (by linarith)).ne'
        ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
      refine (((hlin k hk (G k) hW).1).mono_set subset_closure).mono'
        (hm.norm.aemeasurable.pow_const p).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) (by linarith)
  obtain ⟨vt, hvt, _⟩ := lem_finite.local p hp hpn Q v hv1.1 (fun k hk => ⟨G k, ht k hk⟩)
  refine ⟨vt, fun k hk f hf => ?_⟩
  obtain ⟨a, ha, hae, hu⟩ := (lem_qc (n := n) p hp hpn).2.2.1 Q _ _ (ht k hk)
  have hc := hu _ (hvt k hk).1 (hvt k hk).2
  have hfa := hu f hf.1 hf.2
  unfold QuasiEverywhereOn at hc hfa ⊢
  apply isPolar_mono _ (isPolar_union (by linarith) hc hfa)
  rintro x ⟨hx, hbad⟩
  by_cases h : a x = f x
  · exact Or.inl ⟨hx, fun he => hbad (h.symm.trans he)⟩
  · exact Or.inr ⟨hx, h⟩

/-- `localprop`: under (L) with `I ≥ 2`, the recession rate, and a sign
`σ ∈ {-1, 1}` with (a) and (b), the local comparison inequality `(eq:local-comp)` holds for every
`k > 0` and every nonnegative Lipschitz `η` with compact support in `Q`, with integrable integrands,
and `η 𝟙_{|w|<k} |Dw|^p` is integrable. -/
theorem localprop {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 2 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I (by omega) mSeq vSeq)
    (hrec : IsCenteredFieldWithRecessionRate Q p hp hpn b)
    (m : Radon.LocalSigned Q) (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (hv₁ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨0, by omega⟩) v₁ H₁)
    (hv₂ : IsLocalFluxLimit Q p hp hpn (vSeq ⟨1, by omega⟩) v₂ H₂) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      -- (a)
      (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
        closure (D : Set (Fin n → ℝ)) ⊆ Q →
        ∃ jD : ℕ, ∀ i : Fin I, i.val < 2 → ∀ j : ℕ, jD ≤ j →
          (σ = 1 → (mSeq i j).neg (Subtype.val ⁻¹' (D : Set (Fin n → ℝ))) = 0) ∧
          (σ = -1 → (mSeq i j).pos (Subtype.val ⁻¹' (D : Set (Fin n → ℝ))) = 0)) ∧
      -- (b)
      ((∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
          m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
        (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          m.pos E = 0 ∧ m.neg E = 0))) →
    ∀ (k : ℝ) (hk : 0 < k) (η : (Fin n → ℝ) → ℝ), (∀ x, 0 ≤ η x) →
      (∃ K : NNReal, LipschitzWith K η) → HasCompactSupport η →
      tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun x => η x *
            (if |v₁ x - v₂ x| < k then
              dot (b x (H₁ x) - b x (H₂ x)) (H₁ x - H₂ x) else 0))
          (Q : Set (Fin n → ℝ)) ∧
        IntegrableOn (fun x => trunc k hk (v₁ x - v₂ x) *
            dot (b x (H₁ x) - b x (H₂ x)) (WithLp.ofLp (smoothGradient η x)))
          (Q : Set (Fin n → ℝ)) ∧
        -- `(eq:local-comp)`
        (∫ x in (Q : Set (Fin n → ℝ)), η x *
            (if |v₁ x - v₂ x| < k then
              dot (b x (H₁ x) - b x (H₂ x)) (H₁ x - H₂ x) else 0)) +
          (∫ x in (Q : Set (Fin n → ℝ)), trunc k hk (v₁ x - v₂ x) *
            dot (b x (H₁ x) - b x (H₂ x)) (WithLp.ofLp (smoothGradient η x))) ≤ 0 ∧
        IntegrableOn (fun x => η x * (if |v₁ x - v₂ x| < k then len (H₁ x - H₂ x) ^ p else 0))
          (Q : Set (Fin n → ℝ)) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro ⟨σ, hσ, ht, ha⟩ k hk η hη₀ hη hηc hηQ
  let v : Fin 2 → (Fin n → ℝ) → ℝ := ![v₁, v₂]
  let H : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ) := ![H₁, H₂]
  have hv (i : Fin 2) : IsLocalFluxLimit Q p hp hpn (vSeq ⟨i.val, by omega⟩) (v i) (H i) := by
    fin_cases i
    · exact hv₁
    · exact hv₂
  obtain ⟨Q', D, hKQ', hQ'c, hQ'D, _, hDQ, j₀, ms', m', _, _, _, hL', hrec', hm', hv',
    hpos', hmpos', hAlt, hInv⟩ :=
    localprop.positive_reduction Q p hp hpn b I hI mSeq vSeq hL hrec m hm v H hv
      k hk η hηc hηQ σ hσ ht ha
  let b' := if σ = 1 then b else conjugateField b
  let vs' : Fin 2 → ℕ → (Fin n → ℝ) → ℝ :=
    fun i j x => σ * vSeq ⟨i.val, by omega⟩ (j + j₀) x
  let v' := fun i x => σ * v i x
  let H' := fun i x => σ • H i x
  let first' := fun x => η x * (if |v' 0 x - v' 1 x| < k then
    dot (b' x (H' 0 x) - b' x (H' 1 x)) (H' 0 x - H' 1 x) else 0)
  let second' := fun x => trunc k hk (v' 0 x - v' 1 x) *
    dot (b' x (H' 0 x) - b' x (H' 1 x)) (WithLp.ofLp (smoothGradient η x))
  have hK_D : tsupport η ⊆ D := hKQ'.trans (subset_closure.trans hQ'D)
  have hD_Q : (D : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hDQ
  have hcomp : IntegrableOn first' (D : Set (Fin n → ℝ)) ∧ IntegrableOn second' (D : Set (Fin n
      → ℝ)) ∧
      (∫ x in (D : Set (Fin n → ℝ)), first' x) + (∫ x in (D : Set (Fin n → ℝ)), second' x) ≤ 0 := by
    rcases hAlt with hpolar | hdiff
    · obtain ⟨u₁, u₂, cStar, hs⟩ :=
        shifted_ratio_setting D Q' p hp hpn b' ms' vs' hL' hpos' hrec' m' hm' v' H' hv' hQ'c hQ'D
      obtain ⟨A, E, hAE⟩ := (isCenteredFieldWithRecessionRate_iff D p hp hpn b').1 hrec'
      exact (localprop.casea D p hp hpn b' A E ms' vs' (v' 0) (v' 1) (H' 0) (H' 1)
        Q' u₁ u₂ cStar hs hAE m' hm' hpolar k hk η hη₀ hη hηc hKQ').2.2
    · have hd : ∀ E : Set D, MeasurableSet E → IsPolar p (Subtype.val '' E) → m'.pos E = 0 :=
        fun E hEm hEp => (hdiff E hEm hEp).1
      have hdec : IsLocalCapacitaryDecomposition p m'.pos m'.pos 0 :=
        ⟨by simp, hd, ∅, MeasurableSet.empty,
          by simpa using (isPolar_empty (n := n) (p := p) (by linarith)), by simp⟩
      choose vt hvt using fun i => exists_limit_representative D p hp hpn b' ms' vs' hL' hpos' m'
        hm' i (v' i) (H' i) (hv' i)
      have hr (i : Fin 2) := (localprop.caseb D p hp hpn b' ms' vs' hL' hpos' m' hm' v' H'
        hv' hd m'.pos 0 hdec).2.2.2 i (vt i) (hvt i)
      exact (localprop.stepb4 D p hp hpn b' ms' vs' hL' hpos' hrec' m' hm' v' H' hv' hd
        (fun i x => (vt i x).toReal) (fun i => (hr i).2) k hk η hη₀ hη hηc hK_D).2
  let first := fun x => η x * (if |v₁ x - v₂ x| < k then
    dot (b x (H₁ x) - b x (H₂ x)) (H₁ x - H₂ x) else 0)
  let second := fun x => trunc k hk (v₁ x - v₂ x) *
    dot (b x (H₁ x) - b x (H₂ x)) (WithLp.ofLp (smoothGradient η x))
  have hf : first' = first := funext fun x => (hInv x).2.2.1
  have hs : second' = second := funext fun x => (hInv x).2.2.2
  rw [hf, hs] at hcomp
  have hzero₁ (x) (hx : x ∉ (D : Set (Fin n → ℝ))) : first x = 0 := by
    simp [first, image_eq_zero_of_notMem_tsupport (fun h => hx (hK_D h))]
  have hzero₂ (x) (hx : x ∉ (D : Set (Fin n → ℝ))) : second x = 0 := by
    have hg : WithLp.ofLp (smoothGradient η x) = 0 := by
      funext j
      change fderiv ℝ η x (Pi.single j 1) = 0
      rw [fderiv_eq_zero_of_notMem hK_D hx]
      rfl
    simp [second, hg, dot]
  have hI₁ := hcomp.1.of_forall_sdiff_eq_zero Q.isOpen.measurableSet (fun x hx => hzero₁ x hx.2)
  have hI₂ := hcomp.2.1.of_forall_sdiff_eq_zero Q.isOpen.measurableSet (fun x hx => hzero₂ x hx.2)
  refine ⟨hI₁, hI₂, ?_, ?_⟩
  · change (∫ x in (Q : Set (Fin n → ℝ)), first x) + (∫ x in (Q : Set (Fin n → ℝ)), second x) ≤ 0
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hD_Q (fun x hx
        => hzero₁ x hx.2),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hD_Q (fun x hx =>
          hzero₂ x hx.2)]
    exact hcomp.2.2
  · obtain ⟨ν, Λ, hb⟩ := hL.1
    let μ := volume.restrict (Q : Set (Fin n → ℝ))
    let g := fun x => η x * (if |v₁ x - v₂ x| < k then len (H₁ x - H₂ x) ^ p else 0)
    have hν := hb.2.1
    change Integrable g μ
    refine (hI₁.const_mul ν⁻¹).mono' ?_ ?_
    · have hv₁m := (locallyIntegrableOn_of_memLpLoc ((hv₁.choose_spec.2.1 1 le_rfl
          (by linarith [(sStar_spec n p hp hpn).1])).1.1)).aestronglyMeasurable
      have hv₂m := (locallyIntegrableOn_of_memLpLoc ((hv₂.choose_spec.2.1 1 le_rfl
          (by linarith [(sStar_spec n p hp hpn).1])).1.1)).aestronglyMeasurable
      have hH₁m := (locallyIntegrableOn_of_memLpLoc ((hv₁.choose_spec.2.1 1 le_rfl
          (by linarith [(sStar_spec n p hp hpn).1])).1.2.1)).aestronglyMeasurable
      have hH₂m := (locallyIntegrableOn_of_memLpLoc ((hv₂.choose_spec.2.1 1 le_rfl
          (by linarith [(sStar_spec n p hp hpn).1])).1.2.1)).aestronglyMeasurable
      have hband := nullMeasurableSet_lt
        (continuous_abs.comp_aestronglyMeasurable (hv₁m.sub hv₂m)).aemeasurable
        (aemeasurable_const (b := k))
      have hlen := (continuous_len.comp_aestronglyMeasurable (hH₁m.sub
          hH₂m)).aemeasurable.pow_const p
      have hηm := hη.choose_spec.continuous.aestronglyMeasurable (μ := μ)
      refine (hηm.mul (hlen.aestronglyMeasurable.indicator₀ hband)).congr (ae_of_all _ fun x => ?_)
      change η x * {y | |v₁ y - v₂ y| < k}.indicator (fun y => len (H₁ y - H₂ y) ^ p) x = g x
      by_cases hx : |v₁ x - v₂ x| < k
      · have hm : x ∈ {y | |v₁ y - v₂ y| < k} := hx
        rw [Set.indicator_of_mem hm]
        exact congrArg (η x * ·) (ite_eq_left hx).symm
      · have hm : x ∉ {y | |v₁ y - v₂ y| < k} := hx
        rw [Set.indicator_of_notMem hm]
        exact congrArg (η x * ·) (ite_eq_right hx).symm
    · filter_upwards [hb.2.2.2.2] with x hx
      have hg₀ : 0 ≤ g x := mul_nonneg (hη₀ x) (by
        split_ifs
        · exact Real.rpow_nonneg (len_nonneg _) _
        · exact le_rfl)
      rw [Real.norm_of_nonneg hg₀, le_inv_mul_iff₀ hν]
      simp only [first, g]
      split_ifs
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hx 0 (H₁ x) (H₂ x)).2 (hη₀ x)
      · simp

end PLaplace.Paper

end
