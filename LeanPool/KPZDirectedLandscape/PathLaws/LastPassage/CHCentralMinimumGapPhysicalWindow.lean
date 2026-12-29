/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralMinimumGapFullLaw

/-! # CH central minimum gap physical window -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

/-- The clock translation in `ch_gap_map_shiftRows` is a measurable equivalence. -/
def chGapShiftRowsEquiv {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (n : ℕ) :
    (Fin n → C(Icc c d, ℝ)) ≃ᵐ (Fin n → C(Icc a b, ℝ)) := by
  have ha' : -e + c = a := by linarith
  have hb' : -e + d = b := by linarith
  refine ⟨⟨chGapShiftRows e ha hb, chGapShiftRows (-e) ha' hb', ?_, ?_⟩, ?_, ?_⟩
  · intro p
    funext i
    apply ContinuousMap.ext
    intro u
    change p i (chGapShiftTime e ha hb (chGapShiftTime (-e) ha' hb' u)) = p i u
    congr 1
    apply Subtype.ext
    change e + (-e + (u : ℝ)) = u
    ring
  · intro p
    funext i
    apply ContinuousMap.ext
    intro u
    change p i (chGapShiftTime (-e) ha' hb' (chGapShiftTime e ha hb u)) = p i u
    congr 1
    apply Subtype.ext
    change -e + (e + (u : ℝ)) = u
    ring
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (chGapShiftTime e ha hb u)).comp (measurable_pi_apply i)
  · apply Measurable.of_eval
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (chGapShiftTime (-e) ha' hb' u)).comp
      (measurable_pi_apply i)

/-- Conditioning commutes with the clock equivalence for arbitrary events,
using `MeasurableEquiv.restrict_map` and `MeasurableEquiv.map_apply`. -/
theorem ch_gap_shift_cond_all_sets {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (n : ℕ)
    (μ : Measure (Fin n → C(Icc c d, ℝ))) (D : Set (Fin n → C(Icc a b, ℝ))) :
    (cond μ (chGapShiftRows e ha hb ⁻¹' D)).map (chGapShiftRows e ha hb) =
      cond (μ.map (chGapShiftRows e ha hb)) D := by
  let E := chGapShiftRowsEquiv e ha hb n
  change (cond μ (E ⁻¹' D)).map E = cond (μ.map E) D
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ E.measurable.aemeasurable,
    E.restrict_map, E.map_apply]

/-- Translate a physical least-concave-majorant certificate on `[a,b]` to
elapsed time `[0,b-a]`.  The affine identity preserves concavity, translating
any elapsed-time competitor back gives the physical envelope comparison, and
the translation is an isometry for the subtype distances. -/
theorem ch_translate_leastConcaveMajorant_certificate {a b : ℝ}
    (f g : ℝ → ℝ) (K : NNReal)
    (hcert : ConcaveOn ℝ (Icc a b) g ∧
      (∀ t ∈ Icc a b, f t ≤ g t) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc a b) v →
        (∀ t ∈ Icc a b, f t ≤ v t) →
        ∀ t ∈ Icc a b, g t ≤ v t) ∧
      LipschitzWith K (fun t : Icc a b => g t)) :
    ConcaveOn ℝ (Icc 0 (b - a)) (fun u => g (a + u)) ∧
      (∀ u ∈ Icc 0 (b - a), f (a + u) ≤ g (a + u)) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 (b - a)) v →
        (∀ u ∈ Icc 0 (b - a), f (a + u) ≤ v u) →
        ∀ u ∈ Icc 0 (b - a), g (a + u) ≤ v u) ∧
      LipschitzWith K (fun u : Icc 0 (b - a) => g (a + u)) := by
  rcases hcert with ⟨hconc, hmajor, hleast, hlip⟩
  have hshift (u : ℝ) (hu : u ∈ Icc 0 (b - a)) : a + u ∈ Icc a b := by
    constructor <;> simp only [mem_Icc] at hu ⊢ <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Icc 0 (b - a), ?_⟩
    intro x hx y hy c d hc hd hcd
    have hx' : a + x ∈ Icc a b := hshift x hx
    have hy' : a + y ∈ Icc a b := hshift y hy
    have hcomb : a + (c * x + d * y) = c * (a + x) + d * (a + y) := by
      calc
        a + (c * x + d * y) = (c + d) * a + (c * x + d * y) := by rw [hcd]; ring
        _ = c * (a + x) + d * (a + y) := by ring
    have h := hconc.2 hx' hy' hc hd hcd
    simpa only [smul_eq_mul, hcomb] using h
  · intro u hu
    exact hmajor (a + u) (hshift u hu)
  · intro v hvc hvm u hu
    let w : ℝ → ℝ := fun t => v (t - a)
    have hwc : ConcaveOn ℝ (Icc a b) w := by
      refine ⟨hconc.1, ?_⟩
      intro x hx y hy c d hc hd hcd
      have hx₀ : x - a ∈ Icc 0 (b - a) := by
        constructor <;> simp only [mem_Icc] at hx ⊢ <;> linarith
      have hy₀ : y - a ∈ Icc 0 (b - a) := by
        constructor <;> simp only [mem_Icc] at hy ⊢ <;> linarith
      have h := hvc.2 hx₀ hy₀ hc hd hcd
      have heq : (c * x + d * y) - a = c * (x - a) + d * (y - a) := by
        calc
          (c * x + d * y) - a = c * x + d * y - (c + d) * a := by rw [hcd]; ring
          _ = c * (x - a) + d * (y - a) := by ring
      simpa only [w, smul_eq_mul, heq] using h
    have hwm : ∀ t ∈ Icc a b, f t ≤ w t := by
      intro t ht
      have ht' : t - a ∈ Icc 0 (b - a) := by
        constructor <;> simp only [mem_Icc] at ht ⊢ <;> linarith
      have h := hvm (t - a) ht'
      have ht_eq : a + (t - a) = t := by ring
      rw [ht_eq] at h
      simpa only [w, add_sub_cancel_left] using h
    have := hleast w hwc hwm (a + u) (hshift u hu)
    convert this using 1
    congr 1
    ring
  · rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    have h := hlip.dist_le_mul ⟨a + u, hshift u u.property⟩ ⟨a + v, hshift v v.property⟩
    have hd : dist (⟨a + (u : ℝ), hshift u u.property⟩ : Icc a b)
        ⟨a + (v : ℝ), hshift v v.property⟩ = dist u v := by
      change dist (a + (u : ℝ)) (a + (v : ℝ)) = dist (u : ℝ) (v : ℝ)
      simp only [dist_eq_norm]
      congr 1
      ring
    rw [hd] at h
    exact h

-- Subtracting the clock origin recovers every physical time.
private theorem shift_time_surjective {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) :
    Function.Surjective (chGapShiftTime e ha hb) := by
  intro u
  have hl : a ≤ (u : ℝ) - e := by linarith [u.property.1]
  have hr : (u : ℝ) - e ≤ b := by linarith [u.property.2]
  refine ⟨⟨(u : ℝ) - e, hl, hr⟩, ?_⟩
  apply Subtype.ext
  change e + ((u : ℝ) - e) = u
  ring

/-- The strict clear-wall event in Corwin–Hammond Proposition 5.6 is the
preimage of the elapsed-time event under `chGapShiftRows`. -/
theorem ch_gap_shift_clear_wall_preimage {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (n : ℕ) (f : ℝ → ℝ) :
    chGapShiftRows (n := n + 1) e ha hb ⁻¹'
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc a b, f (e + u) < p 0 u} =
    {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc c d, f u < p 0 u} := by
  ext p
  simp only [mem_preimage, mem_ofPred_eq, chGapShiftRows, ContinuousMap.comp_apply]
  constructor
  · rintro ⟨ho, hw⟩
    constructor
    · intro u
      obtain ⟨v, rfl⟩ := shift_time_surjective e ha hb u
      exact ho v
    · intro u
      obtain ⟨v, rfl⟩ := shift_time_surjective e ha hb u
      exact hw v
  · rintro ⟨ho, hw⟩
    refine ⟨fun u => ho _, ?_⟩
    intro u
    simpa only [chGapShiftTime, ContinuousMap.coe_mk] using hw (chGapShiftTime e ha hb u)

/-- The full avoiding bridge law is carried to elapsed time by the clock
shift, using `ch_gap_map_shiftRows` and the strict-wall preimage identity. -/
theorem ch_gap_shift_avoiding_law {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    (cond (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i)
      standardWienerPathLaw : Measure C(Icc c d, ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc c d, f u < p 0 u}).map
        (chGapShiftRows e ha hb) =
    cond (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      standardWienerPathLaw : Measure C(Icc a b, ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc a b, f (e + u) < p 0 u} := by
  have h := ch_gap_shift_cond_all_sets e ha hb (n + 1)
    (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i)
      standardWienerPathLaw : Measure C(Icc c d, ℝ)))
    {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc a b, f (e + u) < p 0 u}
  rw [ch_gap_shift_clear_wall_preimage e ha hb n f,
    ch_gap_map_shiftRows hab hcd e ha hb (n + 1) x y] at h
  exact h

/-- The central adjacent-gap event in Corwin–Hammond Proposition 5.6 (32)
pulls back under the same time translation as the whole path. -/
theorem ch_gap_shift_central_preimage {a b c d s t v w : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d)
    (hs : e + s = v) (ht : e + t = w)
    (hsub : Icc s t ⊆ Icc a b) (hsub' : Icc v w ⊆ Icc c d)
    (n : ℕ) (δ : ℝ) :
    chGapShiftRows (n := n + 1) e ha hb ⁻¹'
      {p | ∃ i : Fin n, ∃ u : Icc s t,
        p i.succ ⟨u, hsub u.property⟩ - p i.castSucc ⟨u, hsub u.property⟩ < δ} =
    {p | ∃ i : Fin n, ∃ u : Icc v w,
        p i.succ ⟨u, hsub' u.property⟩ - p i.castSucc ⟨u, hsub' u.property⟩ < δ} := by
  ext p
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨i, u, hu⟩
    refine ⟨i, chGapShiftTime e hs ht u, ?_⟩
    simpa only [chGapShiftRows, ContinuousMap.comp_apply, chGapShiftTime,
      ContinuousMap.coe_mk] using hu
  · rintro ⟨i, u, hu⟩
    obtain ⟨v, hv⟩ := shift_time_surjective e hs ht u
    refine ⟨i, v, ?_⟩
    have hv' : e + (v : ℝ) = (u : ℝ) := congrArg Subtype.val hv
    simpa only [chGapShiftRows, ContinuousMap.comp_apply, chGapShiftTime,
      ContinuousMap.coe_mk, hv'] using hu

/-- The shifted central bridge product has the same clear-wall acceptance
as the physical product (Corwin–Hammond Proposition 5.6, (31)). -/
theorem ch_gap_shift_central_acceptance {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (e : ℝ) (ha : e + a = c) (hb : e + b = d) (n : ℕ)
    (x y : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i)
      standardWienerPathLaw : Measure C(Icc c d, ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc c d, f u < p 0 u} =
    (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      standardWienerPathLaw : Measure C(Icc a b, ℝ)))
      {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc a b, f (e + u) < p 0 u} := by
  have hlaw := ch_gap_map_shiftRows hab hcd e ha hb (n + 1) x y
  let D : Set (Fin (n + 1) → C(Icc a b, ℝ)) :=
    {p | (∀ u, StrictMono (fun i => p i u)) ∧ ∀ u : Icc a b, f (e + u) < p 0 u}
  have hm := (chGapShiftRowsEquiv e ha hb (n + 1)).map_apply
    (μ := Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i)
      standardWienerPathLaw : Measure C(Icc c d, ℝ))) D
  change (Measure.pi fun i => (brownianBridgeLaw hcd (x i) (y i)
      standardWienerPathLaw : Measure C(Icc c d, ℝ))).map (chGapShiftRows e ha hb) D =
    _ at hm
  rw [hlaw] at hm
  rw [← ch_gap_shift_clear_wall_preimage e ha hb n f]
  exact hm.symm

/-- The two cut values used in Corwin–Hammond Proposition 5.6 (31) are
preserved by the unit-scale clock translation. -/
theorem ch_gap_shift_cut_evaluation {a b c d : ℝ} (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (n : ℕ)
    (p : Fin n → C(Icc c d, ℝ)) (u : Icc a b) (v : Icc c d)
    (huv : e + (u : ℝ) = v) (i : Fin n) :
    chGapShiftRows e ha hb p i u = p i v := by
  have htime : chGapShiftTime e ha hb u = v := by
    apply Subtype.ext
    exact huv
  change p i (chGapShiftTime e ha hb u) = p i v
  rw [htime]

/-- The central acceptance weights agree at corresponding cut values, by
`ch_gap_shift_cut_evaluation` and `ch_gap_shift_central_acceptance`. -/
theorem ch_gap_shift_cut_acceptance {a b c d s t v w : ℝ}
    (hst : s < t) (hvw : v < w) (e : ℝ)
    (ha : e + a = c) (hb : e + b = d) (hs : e + s = v) (ht : e + t = w)
    (n : ℕ) (f : ℝ → ℝ) (p : Fin (n + 1) → C(Icc c d, ℝ))
    (u₁ u₂ : Icc a b) (v₁ v₂ : Icc c d)
    (hu₁ : e + (u₁ : ℝ) = v₁) (hu₂ : e + (u₂ : ℝ) = v₂) :
    (Measure.pi fun i => (brownianBridgeLaw hvw (p i v₁) (p i v₂)
      standardWienerPathLaw : Measure C(Icc v w, ℝ)))
      {q | (∀ u, StrictMono (fun i => q i u)) ∧ ∀ u : Icc v w, f u < q 0 u} =
    (Measure.pi fun i => (brownianBridgeLaw hst
      (chGapShiftRows e ha hb p i u₁) (chGapShiftRows e ha hb p i u₂)
      standardWienerPathLaw : Measure C(Icc s t, ℝ)))
      {q | (∀ u, StrictMono (fun i => q i u)) ∧ ∀ u : Icc s t, f (e + u) < q 0 u} := by
  simp only [ch_gap_shift_cut_evaluation e ha hb (n + 1) p u₁ v₁ hu₁,
    ch_gap_shift_cut_evaluation e ha hb (n + 1) p u₂ v₂ hu₂]
  exact ch_gap_shift_central_acceptance hst hvw e hs ht n
    (fun i => p i v₁) (fun i => p i v₂) f

/-- Corwin–Hammond Proposition 5.6 (31)–(32) on an arbitrary window of duration
between 3 and (U). One cutoff controls both the low acceptance event and the
small attained central gap under the full avoiding law. For one row the
adjacent-gap event is empty. -/
theorem ch_central_acceptance_and_gap_uniform_threshold_physical
    (n : ℕ) (K : NNReal) (M U : ℝ) (hK : 0 < K) (hM : 0 < M) (hU : 3 ≤ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a b : ℝ) (hab : 3 ≤ b - a), b - a ≤ U →
      ∀ (f : ℝ → ℝ), Measurable (fun u : Icc a b => f u) →
      (∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc a b) g ∧
        (∀ u ∈ Icc a b, f u ≤ g u) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc a b) v →
          (∀ u ∈ Icc a b, f u ≤ v u) → ∀ u ∈ Icc a b, g u ≤ v u) ∧
        LipschitzWith K (fun u : Icc a b => g u)) →
      ∀ (x y : Fin (n + 1) → ℝ), StrictMono x → StrictMono y →
      f a < x 0 → f b < y 0 →
      (-M ≤ min (x 0) (y 0) ∧
        min (x 0) (y 0) < max (x (Fin.last n)) (y (Fin.last n)) ∧
        max (x (Fin.last n)) (y (Fin.last n)) ≤ M) →
      let I := Icc a b
      let J := Icc (a + 1) (b - 1)
      let hmid : a + 1 < b - 1 := by linarith
      let inc : J → I := fun u => ⟨u, by constructor <;> linarith [u.property.1, u.property.2]⟩
      let s : I := inc ⟨a + 1, le_rfl, hmid.le⟩
      let t : I := inc ⟨b - 1, hmid.le, le_rfl⟩
      let μ := Measure.pi fun i =>
        (brownianBridgeLaw (by linarith : a < b) (x i) (y i)
          standardWienerPathLaw : Measure C(I, ℝ))
      let D : Set (Fin (n + 1) → C(I, ℝ)) :=
        {p | (∀ u : I, StrictMono (fun i => p i u)) ∧ ∀ u : I, f u < p 0 u}
      let A : Set (Fin (n + 1) → C(I, ℝ)) := {p |
        (Measure.pi fun i => (brownianBridgeLaw hmid (p i s) (p i t)
          standardWienerPathLaw : Measure C(J, ℝ)))
          {q | (∀ u : J, StrictMono (fun i => q i u)) ∧ ∀ u : J, f u < q 0 u} <
          ENNReal.ofReal δ}
      let B : Set (Fin (n + 1) → C(I, ℝ)) := {p |
        ∃ i : Fin n, ∃ u : J,
          (∀ j : Fin n, ∀ v : J,
            p i.succ (inc u) - p i.castSucc (inc u) ≤
              p j.succ (inc v) - p j.castSucc (inc v)) ∧
          p i.succ (inc u) - p i.castSucc (inc u) < δ}
      (cond μ D) A < ENNReal.ofReal ε ∧ (cond μ D) B < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, huniform⟩ :=
    ch_central_acceptance_and_gap_uniform_threshold n K M U hK hM hU ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a b hab hupper f hf hcert x y hx hy hfx hfy hxy I J hmid inc s t μ D A B
  -- Translate the wall certificate and pin clearance at duration b - a.
  let T : NNReal := ⟨b - a, by linarith⟩
  have hT : 3 ≤ (T : ℝ) := hab
  have hleft : a + 0 = a := add_zero a
  have hright : a + (T : ℝ) = b := by change a + (b - a) = b; ring
  have hcutRight : a + ((T : ℝ) - 1) = b - 1 := by linarith
  let E := chGapShiftRowsEquiv a hleft hright (n + 1)
  let I₀ := Icc (0 : ℝ) (T : ℝ)
  let J₀ := Icc (1 : ℝ) ((T : ℝ) - 1)
  let f₀ : ℝ → ℝ := fun u => f (a + u)
  have hf₀ : Measurable (fun u : I₀ => f₀ u) :=
    hf.comp (chGapShiftTime a hleft hright).continuous.measurable
  have hcert₀ : ∃ g : ℝ → ℝ, ConcaveOn ℝ I₀ g ∧
      (∀ u ∈ I₀, f₀ u ≤ g u) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ I₀ v →
        (∀ u ∈ I₀, f₀ u ≤ v u) → ∀ u ∈ I₀, g u ≤ v u) ∧
      LipschitzWith K (fun u : I₀ => g u) := by
    obtain ⟨g, hg⟩ := hcert
    exact ⟨fun u => g (a + u), ch_translate_leastConcaveMajorant_certificate f g K hg⟩
  have hfx₀ : f₀ 0 < x 0 := by simpa only [f₀, hleft] using hfx
  have hfy₀ : f₀ T < y 0 := by simpa only [f₀, hright] using hfy
  have hmid₀ : (1 : ℝ) < (T : ℝ) - 1 := by linarith
  have sub₀ : J₀ ⊆ I₀ := fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let s₀ : I₀ := ⟨1, by constructor <;> linarith⟩
  let t₀ : I₀ := ⟨(T : ℝ) - 1, by constructor <;> linarith⟩
  let μ₀ := Measure.pi fun i =>
    (brownianBridgeLaw (by linarith : (0 : ℝ) < T) (x i) (y i)
      standardWienerPathLaw : Measure C(I₀, ℝ))
  let D₀ : Set (Fin (n + 1) → C(I₀, ℝ)) :=
    {p | (∀ u : I₀, StrictMono (fun i => p i u)) ∧ ∀ u : I₀, f₀ u < p 0 u}
  let A₀ : Set (Fin (n + 1) → C(I₀, ℝ)) := {p |
    (Measure.pi fun i => (brownianBridgeLaw hmid₀ (p i s₀) (p i t₀)
      standardWienerPathLaw : Measure C(J₀, ℝ)))
      {q | (∀ u : J₀, StrictMono (fun i => q i u)) ∧ ∀ u : J₀, f₀ u < q 0 u} <
      ENNReal.ofReal δ}
  let B₀ : Set (Fin (n + 1) → C(I₀, ℝ)) := {p | ∃ i : Fin n, ∃ u : J₀,
    p i.succ ⟨u, sub₀ u.property⟩ - p i.castSucc ⟨u, sub₀ u.property⟩ < δ}
  -- The cut-pinned bridge products have the same acceptance weight.
  have hA : E ⁻¹' A₀ = A := by
    ext p
    have hweight := ch_gap_shift_cut_acceptance hmid₀ hmid a hleft hright rfl hcutRight
      n f p s₀ t₀ s t rfl hcutRight
    exact Iff.of_eq (congrArg (fun weight => weight < ENNReal.ofReal δ) hweight.symm)
  -- Compact attainment identifies the minimum test with the gap-witness test.
  have sub : J ⊆ I := fun _ hu => (inc ⟨_, hu⟩).property
  let B' : Set (Fin (n + 1) → C(I, ℝ)) := {p | ∃ i : Fin n, ∃ u : J,
    p i.succ (inc u) - p i.castSucc (inc u) < δ}
  have hmin : B' = B := by
    ext p
    change (∃ i : Fin n, ∃ u : J, p i.succ (inc u) - p i.castSucc (inc u) < δ) ↔ _
    constructor
    · rintro ⟨i, u, hu⟩
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        let q : Fin (m + 2) → C(J, ℝ) :=
          fun j => (p j).comp ⟨inc, continuous_subtypeVal.subtype_mk _⟩
        obtain ⟨j, v, hleast, htest⟩ := ch_adjacent_gap_compact_minimum hmid.le m q δ
        exact ⟨j, v, hleast, htest.mpr ⟨i, u, hu⟩⟩
    · rintro ⟨i, u, _, hu⟩
      exact ⟨i, u, hu⟩
  have hB : E ⁻¹' B₀ = B :=
    (ch_gap_shift_central_preimage a hleft hright rfl hcutRight sub₀ sub n δ).trans hmin
  -- Translate the full conditioned law and evaluate it on both preimages.
  let law := cond μ D
  let law₀ := cond μ₀ D₀
  have hD : E ⁻¹' D₀ = D := ch_gap_shift_clear_wall_preimage a hleft hright n f
  have hμ : μ.map E = μ₀ :=
    ch_gap_map_shiftRows (by linarith : (0 : ℝ) < T) (by linarith : a < b)
      a hleft hright (n + 1) x y
  have hlaw : law.map E = law₀ := by
    have hmap : (cond μ (E ⁻¹' D₀)).map E = cond (μ.map E) D₀ :=
      ch_gap_shift_cond_all_sets a hleft hright (n + 1) μ D₀
    rw [hD, hμ] at hmap
    exact hmap
  have hprobA : law A = law₀ A₀ := by
    rw [← hlaw, E.map_apply, hA]
  have hprobB : law B = law₀ B₀ := by
    rw [← hlaw, E.map_apply, hB]
  -- Apply both elapsed bounds at the same cutoff.
  have hbounds : law₀ A₀ < ENNReal.ofReal ε ∧ law₀ B₀ < ENNReal.ofReal ε :=
    huniform T hT hupper f₀ hf₀ hcert₀ x y hx hy hfx₀ hfy₀ hxy
  exact ⟨hprobA.trans_lt hbounds.1, hprobB.trans_lt hbounds.2⟩

end PathLaws.DL
