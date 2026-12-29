/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Geometry
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Simultaneous cheap crossings at long record scales, as in
`intrinsic.tex`, lines 564–574 and 590–601. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem intTest_scale_le_envelope (μ : PtNorm 1) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t := by
  simpa only [scaleRA_one] using scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10)
    zero_lt_one hs t

private theorem intTest_scale_tendsto (μ : PtNorm 1) {n : ℕ → ℕ} {t : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop := by
  obtain ⟨k, _, hk, _, henv⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hfloor : ∀ᶠ j in atTop, (k / 2) * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ (n j) (t j) := by
    filter_upwards [hnear, hn.eventually_ge_atTop 1] with j hj hn'
    have h := (henv (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl (by exact_mod_cast hn')).1
    rw [one_pow, mul_one] at h
    linarith only [h, hj]
  exact tendsto_atTop_mono' _ hfloor
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop (by
      positivity))

private theorem intTest_width_lower (μ : PtNorm 1) {n L t q Q w f : ℝ}
    (hn : 0 < n) (hf : 0 < f) (hfL : f ≤ L) (hq : 0 < q) (hw : 0 < w)
    (hbase : n * secondDiff μ t (q ^ 2 / n) = q)
    (hlong : (L * n) * secondDiff μ t (w / (L * n)) = Q) (hQ : f * q ≤ Q) :
    f * q ^ 2 ≤ w := by
  have hL : 0 < L := hf.trans_le hfL
  have hN := mul_pos hL hn
  have htest := secondDiff_div_le μ t (div_nonneg (sq_nonneg q) hn.le)
    ((le_div_iff₀ hf).mpr (by simpa only [one_mul] using hfL))
  rw [show q ^ 2 / n / (L / f) = f * q ^ 2 / (L * n) by field_simp] at htest
  have htest' := mul_le_mul_of_nonneg_left htest hN.le
  rw [show L * n * (secondDiff μ t (q ^ 2 / n) / (L / f)) =
    f * (n * secondDiff μ t (q ^ 2 / n)) by field_simp, hbase] at htest'
  by_contra! hlt
  have hratio : 1 < (f * q ^ 2) / w := (lt_div_iff₀ hw).2 (by simpa only [one_mul] using hlt)
  have hc := secondDiff_div_le μ t (div_nonneg (mul_nonneg hf.le (sq_nonneg q)) hN.le) hratio.le
  rw [show f * q ^ 2 / (L * n) / (f * q ^ 2 / w) = w / (L * n) by
    field_simp [hq.ne']] at hc
  have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ (one_pos.trans hratio)).mp hc) hN.le
  rw [← mul_assoc, hlong] at hh
  have hQpos : 0 < Q := (mul_pos hf hq).trans_le hQ
  have hstrict : Q < Q * (f * q ^ 2 / w) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hratio hQpos
  exact hstrict.not_ge (hh.trans (htest'.trans hQ))

private theorem intTest_subgradient (μ : PtNorm 1) (t : ℝ) :
    ∃ b : ℝ, ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s := by
  let b := derivWithin (slopeCost μ) (Ioi t) t
  refine ⟨b, fun s => ?_⟩
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by rw [interior_univ]; exact mem_univ _
  rcases lt_trichotomy t s with hs | rfl | hs
  · have hh := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ s) hs
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hs)] at hh
    change b * (s - t) ≤ _ at hh
    linarith only [hh]
  · simp
  · have hh := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ s) ht hs).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hs)] at hh
    change _ ≤ b * (t - s) at hh
    linarith only [hh, show b * (t - s) = -(b * (s - t)) by ring]

private theorem intTest_secant_change (μ : PtNorm 1) {n N t q Q w f : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hq : 0 < q) (hw : 0 < w)
    (hbase : n * secondDiff μ t (q ^ 2 / n) = q)
    (hlong : N * secondDiff μ t (w / N) = Q)
    (hwlo : f * q ^ 2 ≤ w) (hQhi : Q ≤ 2 * f * q) :
    |symmSecant μ t (q ^ 2 / n) - symmSecant μ t (w / N)| ≤ 3 / q := by
  obtain ⟨b, hb⟩ := intTest_subgradient μ t
  have hb₁ := abs_symmSecant_sub_le μ (div_pos (sq_pos_of_pos hq) hn) hb
  have hb₂ := abs_symmSecant_sub_le μ (div_pos hw hN) hb
  rw [div_div_eq_mul_div, mul_comm _ n, hbase,
    show q / q ^ 2 = 1 / q by field_simp [hq.ne']] at hb₁
  rw [div_div_eq_mul_div, mul_comm _ N, hlong] at hb₂
  have hquot : Q / w ≤ 2 / q := by
    rw [div_le_div_iff₀ hw hq]
    calc
      Q * q ≤ (2 * f * q) * q := mul_le_mul_of_nonneg_right hQhi hq.le
      _ = 2 * (f * q ^ 2) := by ring
      _ ≤ 2 * w := mul_le_mul_of_nonneg_left hwlo (by norm_num)
  have h := abs_sub_le (symmSecant μ t (q ^ 2 / n)) b (symmSecant μ t (w / N))
  rw [abs_sub_comm b] at h
  linarith only [h, hb₁, hb₂, hquot, show (1 : ℝ) / q + 2 / q = 3 / q by ring]

private theorem intTest_duration {h : ℚ} (hh : 0 < (h : ℝ)) (n : ℕ) :
    (intDuration h n : ℝ) ≤ (h : ℝ) * n ∧
      (h : ℝ) * n - 1 < (intDuration h n : ℝ) := by
  have hf : 0 ≤ ⌊(h : ℝ) * n⌋ := Int.floor_nonneg.mpr (mul_nonneg hh.le (Nat.cast_nonneg _))
  have hm : (intDuration h n : ℤ) = ⌊(h : ℝ) * n⌋ := Int.toNat_of_nonneg hf
  have hm' : (intDuration h n : ℝ) = (⌊(h : ℝ) * n⌋ : ℤ) := by exact_mod_cast hm
  rw [hm']
  exact ⟨Int.floor_le _, by linarith only [Int.lt_floor_add_one ((h : ℝ) * n)]⟩

private theorem intTest_round_displacement (x y : ℝ) :
    |round (x + y) - round x - round y| ≤ (1 : ℤ) := by
  have ha := abs_sub_round (x + y)
  have hb := abs_sub_round x
  have hc := abs_sub_round y
  have h : |((round (x + y) : ℤ) : ℝ) - (round x : ℤ) - (round y : ℤ)| < 2 := by
    apply abs_lt.mpr
    rw [abs_le] at ha hb hc
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have h' : |round (x + y) - round x - round y| < (2 : ℤ) := by exact_mod_cast h
  omega

private theorem intTest_split {n L m : ℕ} {D H : ℝ} (hn : 1 ≤ n)
    (hH : 0 < H) (hD : H + 1 ≤ D) (hL : 8 * D ≤ (L : ℝ))
    (hmlo : H * n / 2 ≤ (m : ℝ)) (hmhi : (m : ℝ) ≤ H * n) :
    ∃ c d k : ℕ, L * n = c + k * m + d ∧
      D * n ≤ (c : ℝ) ∧ (c : ℝ) ≤ 2 * D * n ∧
      D * n ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * D * n ∧
      (L : ℝ) / (4 * H) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * L / H := by
  -- Reserve two minimal caps and give the remainder of the division to the last cap.
  let c := ⌈D * (n : ℝ)⌉₊
  let r := L * n - 2 * c
  let k := r / m
  let d := c + r % m
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hD₀ : 0 ≤ D := by linarith only [hD, hH]
  have hc₁ : D * n ≤ (c : ℝ) := Nat.le_ceil _
  have hc₂ : (c : ℝ) < D * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcap : (c : ℝ) + m ≤ 2 * D * n := by
    have hh := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)
    linarith only [hc₂, hmhi, hh, hn']
  have hc₃ : (c : ℝ) ≤ 2 * D * n := by linarith only [hcap, Nat.cast_nonneg (α := ℝ) m]
  have hlen : 8 * D * n ≤ (L : ℝ) * n := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg n)
  have hreserve : 2 * c ≤ L * n := by
    exact_mod_cast (show 2 * (c : ℝ) ≤ (L : ℝ) * n by
      linarith only [hc₃, hlen, mul_nonneg hD₀ (Nat.cast_nonneg (α := ℝ) n)])
  have hm : 0 < m := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < H * (n : ℝ) / 2) hmlo)
  have hrem : r % m < m := Nat.mod_lt _ hm
  have hdiv : k * m + r % m = r := by simpa only [k, mul_comm, add_comm] using Nat.mod_add_div r m
  have hrfull : r + 2 * c = L * n := Nat.sub_add_cancel hreserve
  have htotal : L * n = c + k * m + d := by dsimp only [d]; omega
  have htotal' : (L : ℝ) * n = c + (k : ℝ) * m + d := by exact_mod_cast htotal
  have hd₁ : (c : ℝ) ≤ d := by exact_mod_cast (show c ≤ d by dsimp only [d]; omega)
  have hd₂ : (d : ℝ) ≤ (c : ℝ) + m := by
    exact_mod_cast (show d ≤ c + m from Nat.add_le_add_left hrem.le c)
  have hkn : (L : ℝ) * n / 4 ≤ (k : ℝ) * m := by
    linarith only [htotal', hc₃, hd₂.trans hcap, hlen, mul_nonneg hD₀ (Nat.cast_nonneg (α := ℝ) n)]
  have hkn' : (k : ℝ) * m ≤ (L : ℝ) * n := by
    linarith only [htotal', Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) d]
  refine ⟨c, d, k, htotal, hc₁, hc₃, hc₁.trans hd₁, hd₂.trans hcap, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hn')
    have hh := hkn.trans (mul_le_mul_of_nonneg_left hmhi (Nat.cast_nonneg k))
    calc
      (L : ℝ) * n ≤ 4 * ((k : ℝ) * (H * n)) := by linarith only [hh]
      _ = (k : ℝ) * (4 * H) * n := by ring
  · apply (le_div_iff₀ hH).mpr
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hn')
    have hh := (mul_le_mul_of_nonneg_left hmlo (Nat.cast_nonneg k)).trans hkn'
    calc
      (k : ℝ) * H * n = 2 * ((k : ℝ) * (H * n / 2)) := by ring
      _ ≤ (2 * (L : ℝ)) * n := by rw [mul_assoc]; linarith only [hh]

private theorem intTest_link_mono {μ : PtNorm 1} {t b w s s' R R' H : ℝ} {hw : 0 < w}
    {a c : ℤ} {U V : Set ℤ} (hR : R + |s - s'| ≤ R') :
    intWindowLinks μ t b w hw a c s R H U V ⊆ intWindowLinks μ t b w hw a c s' R' H U V := by
  intro ω hω u hu v hv
  obtain ⟨p, hp, ⟨hs, hrad⟩, hc⟩ := hω u hu v hv
  refine ⟨p, hp, ⟨hs, fun z hz => ?_⟩, hc⟩
  exact (abs_sub_le _ s s').trans ((add_le_add_left (hrad z hz) _).trans hR)

private theorem intTest_link_inter {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {μ : PtNorm 1} {t b w s R H₁ H₂ : ℝ} {hw : 0 < w} {a c d j : ℤ} {U V : Set ℤ}
    (hac : a ≤ c) (hcd : c ≤ d) :
    P (intWindowLinks μ t b w hw a c s R H₁ U {j}) *
      P (intWindowLinks μ t b w hw c d s R H₂ {j} V) ≤
      P (intWindowLinks μ t b w hw a d s R (H₁ + H₂) U V) := by
  have h₁ := int_measurableSet_windowLinks μ t b w hw a c s R H₁ U {j}
  have h₂ := int_measurableSet_windowLinks μ t b w hw c d s R H₂ {j} V
  refine (measure_mul_measure_le_measure_inter_of_isLowerSet hP h₁.2 h₂.2 h₁.1 h₂.1).trans
    (measure_mono ?_)
  intro ω hω u hu v hv
  have hleft : ω ∈ intWindowLinks μ t b w hw a c s R H₁ {u} {j} := by
    intro x hx y hy
    rw [mem_singleton_iff.mp hx]
    exact hω.1 u hu y hy
  have hright : ω ∈ intWindowLinks μ t b w hw c d s R H₂ {j} {v} := by
    intro x hx y hy
    rw [mem_singleton_iff.mp hy]
    exact hω.2 x hx v hv
  exact intCaps_join hac hcd le_rfl hleft hright u rfl v rfl

private theorem intTest_middle {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {μ : PtNorm 1} {t b w s R Rm H : ℝ} {hw : 0 < w} (hw₁ : 1 ≤ w)
    (hR : Rm + 1 ≤ R) (hRm : 0 ≤ Rm) {p : ℝ≥0∞}
    {m : ℕ}
    (hmid : ∀ a i v : ℤ, |v - i - round ((m : ℝ) * t)| ≤ 1 →
      p ≤ P (intWindowLinks μ t b w hw a (a + m) (intSpace t w hw a i) Rm H {i} {v}))
    (a : ℤ) (k : ℕ) :
    let J := fun d : ℤ => round (s * w + t * d)
    p ^ k ≤ P (intWindowLinks μ t b w hw a (a + (k * m : ℕ)) s R ((k : ℝ) * H)
      {J a} {J (a + (k * m : ℕ))}) := by
  let J := fun d : ℤ => round (s * w + t * d)
  have hJ (d : ℤ) : |intSpace t w hw d (J d) - s| ≤ 1 :=
    (intCaps_round t w hw d s).trans ((div_le_iff₀ hw).mpr (by linarith only [hw₁]))
  change p ^ k ≤ P (intWindowLinks μ t b w hw a (a + (k * m : ℕ)) s R ((k : ℝ) * H)
    {J a} {J (a + (k * m : ℕ))})
  induction k with
  | zero =>
    simp only [zero_mul, Nat.cast_zero, add_zero, pow_zero]
    have heq : intWindowLinks μ t b w hw a a s R 0 {J a} {J a} = univ := by
      apply eq_univ_of_forall
      intro ω u hu v hv
      rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        simp at he
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst z
        exact (hJ a).trans (by linarith only [hR, hRm])
      · simp [scLinear, walkCost]
    rw [heq, measure_univ]
  | succ k ih =>
    let d := a + (k * m : ℕ)
    have hround : |J (d + m) - J d - round ((m : ℝ) * t)| ≤ 1 := by
      have heq : s * w + t * ((d + m : ℤ) : ℝ) =
          (s * w + t * d) + (m : ℝ) * t := by push_cast; ring
      simpa only [J, heq] using intTest_round_displacement (s * w + t * d) ((m : ℝ) * t)
    have hnext := (hmid d (J d) (J (d + m)) hround).trans
      (measure_mono (intTest_link_mono (s' := s) (R' := R)
        ((add_le_add_right (hJ d) Rm).trans hR)))
    have hh := (mul_le_mul' ih hnext).trans (intTest_link_inter hP
      (a := a) (c := d) (d := d + m) (by dsimp only [d]; omega) (by omega))
    have hend : d + m = a + ((k + 1) * m : ℕ) := by
      simp only [d, Nat.add_mul, one_mul, Nat.cast_add, add_assoc]
    rw [hend] at hh
    simpa only [Nat.succ_eq_add_one, pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      hh

private theorem intTest_large_length (A B H η : ℝ) (hH : 0 < H) (hη : 0 < η) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      8 * (A * (L : ℝ) ^ (1 / 5 : ℝ)) ≤ L ∧
      B * (L : ℝ) ^ (1 / 5 : ℝ) ≤ η / (16 * H) * L := by
  let c := η / (16 * H)
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun L : ℕ => (L : ℝ) ^ (4 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  have hev := ht.eventually_ge_atTop (max (8 * A) (B / c))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  refine ⟨max 1 L₁, le_max_left _ _, fun L hL => ?_⟩
  have h₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (le_max_left 1 L₁).trans hL
  have h := hL₁ L ((le_max_right 1 L₁).trans hL)
  have heq : (L : ℝ) ^ (1 / 5 : ℝ) * (L : ℝ) ^ (4 / 5 : ℝ) = L := by
    rw [← Real.rpow_add (zero_lt_one.trans_le h₁),
      show (1 / 5 + 4 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hg : 0 ≤ (L : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hleft := mul_le_mul_of_nonneg_left ((le_max_left _ (B / c)).trans h) hg
  rw [heq] at hleft
  have hright := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hc).mp ((le_max_right (8 * A) _).trans h)) hg
  rw [← mul_assoc, heq, mul_comm _ c] at hright
  exact ⟨by linarith only [hleft], by simpa only [c, mul_comm B] using hright⟩

private theorem intTest_coord_scale (t W w : ℝ) (hW : 0 < W) (hw : 0 < w) (a i : ℤ) :
    intSpace t W hW a i = w / W * intSpace t w hw a i := by
  rw [intCaps_space, intCaps_space]
  field_simp

private theorem intTest_linear_change (μ : PtNorm 1) {t b B w M q g : ℝ}
    (hw : 0 < w) (hq : 0 < q) (hM : 0 ≤ M) (hwidth : w ≤ 4 * g * q ^ 2)
    (hb : |b - B| ≤ 3 / q) {a c u v : ℤ}
    (hpair : |intSpace t w hw c v - intSpace t w hw a u| ≤ M) :
    scLinear μ t b (vtx c v - vtx a u) ≤
      scLinear μ t B (vtx c v - vtx a u) + (12 * M * g) * q := by
  have hdis := hpair
  rw [intCaps_space_sub, abs_div, abs_of_pos hw, div_le_iff₀ hw] at hdis
  let x := ((v : ℝ) - u) - t * ((c : ℝ) - a)
  change |x| ≤ M * w at hdis
  have heq : scLinear μ t b (vtx c v - vtx a u) -
      scLinear μ t B (vtx c v - vtx a u) = (b - B) * x := by
    simp only [scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, vtx, x]
    ring
  have hprod : (b - B) * x ≤ (12 * M * g) * q := calc
    _ ≤ |b - B| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (3 / q) * (M * w) := mul_le_mul hb hdis (abs_nonneg _) (by positivity)
    _ ≤ (3 / q) * (M * (4 * g * q ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwidth hM) (by positivity)
    _ = _ := by field_simp [hq.ne']; ring
  linarith only [heq, hprod]

/-- The statement assumed as `h_int_measure_windowed_cheap_crossing` in
`int_local_variance_tests_of_inputs`. -/
private abbrev IntMeasureWindowedCheapCrossingInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
      (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
      (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)),
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
        let m := intDuration h (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        ∃ hw : 0 < w, ∀ a i v : ℤ,
          |v - i - round ((m : ℝ) * t j)| ≤ 1 →
          ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
            a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v})

/-- The statement assumed as `h_int_measure_windowed_caps` in
`int_local_variance_tests_of_inputs`. -/
private abbrev IntMeasureWindowedCapsInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℝ) (_hK : 1 ≤ K),
      ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
        ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
          envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
          let q := scaleR μ n t
          let w := q ^ 2
          let b := symmSecant μ t (w / n)
          ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
            D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
            (|intSpace t w hw (a + m) v - s| ≤ 1 →
              ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
            (|intSpace t w hw a u - s| ≤ 1 →
              ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4}))

/-- The conclusion of `int_local_variance_tests_of_inputs`. -/
private abbrev IntLocalVarianceTestsOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ) (M : ℝ) : Prop :=
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
        ∀ᶠ j in atTop, ∀ a i : ℤ,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          ∃ w : ℝ, ∃ hw : 0 < w,
            (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
            ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
              (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i)

private theorem int_local_variance_tests_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ)
    (t : ℕ → ℝ) (h : ℚ) (η : ℝ) (hη : (0 : ℝ) < η) (M : ℝ) (hM : (0 : ℝ) < M) (Rm C : ℝ) :
    let H : ℝ := (↑h : ℝ)
    let A : ℝ := max ((12 : ℝ) + H) ((16 : ℝ) * (M + (1 : ℝ)))
    let B : ℝ := (2 : ℝ) * C * A + (12 : ℝ) * M + (2 : ℝ) * (M + (2 : ℝ))
    ∀ (_hAr : (16 : ℝ) * (M + (1 : ℝ)) ≤ max ((12 : ℝ) + H) ((16 : ℝ) * (M + (1 : ℝ)))) (L₀ : ℕ)
      (_hL₀ : (1 : ℕ) ≤ L₀)
      (_hlarge : ∀ (L : ℕ), L₀ ≤ L → (8 : ℝ) * (A * (↑L : ℝ) ^ (1 / 5 : ℝ)) ≤ (↑L : ℝ) ∧ B * (↑L :
          ℝ) ^ (1 / 5 : ℝ) ≤ η / ((16 : ℝ) * H) * (↑L : ℝ)) (L : ℕ) (_hL : L₀ ≤ L)
      (_hL₁ : (1 : ℕ) ≤ L) (_hLR : (1 : ℝ) ≤ (↑L : ℝ)),
    let f : ℝ := (↑L : ℝ) ^ (1 / 10 : ℝ)
    let g : ℝ := (↑L : ℝ) ^ (1 / 5 : ℝ)
    let D : ℝ := A * g
    ∀ (_hf₁ : (1 : ℝ) ≤ f) (_hfL : f ≤ (↑L : ℝ)) (_hg₁ : (1 : ℝ) ≤ g) (_hf₂ : f ^ (2 : ℕ) = g)
      (_hfg : f ≤ g) (Rc : ℝ) (n₀ : ℕ) (_hn₀ : (1 : ℕ) ≤ n₀),
    let R : ℝ := max Rc (Rm + (1 : ℝ))
    ∀ (j : ℕ)
      (_hnear' : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t j) ≤ (2 : ℝ) * scaleR μ (↑(n j) :
          ℝ) (t j))
      (_hrecord : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) ((↑L : ℝ) * (↑(n j) : ℝ)) (t j) = (↑L : ℝ) ^ (1
          / 10 : ℝ) * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t j)) (_hn' : n₀ ≤ n j)
      (_hq' : max (1 : ℝ) ((1 : ℝ) / M) ≤ scaleR μ (↑(n j) : ℝ) (t j)),
    let n' : ℕ := n j
    let t' : ℝ := t j
    let N : ℕ := L * n'
    let q : ℝ := scaleR μ (↑n' : ℝ) t'
    let W : ℝ := q ^ (2 : ℕ)
    let Q : ℝ := envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) t'
    ∀ (_hn₁ : (1 : ℕ) ≤ n') (_hn₁R : (1 : ℝ) ≤ (↑n' : ℝ)) (_hnpos : (0 : ℝ) < (↑n' : ℝ))
      (_hcast : (↑N : ℝ) = (↑L : ℝ) * (↑n' : ℝ)) (_hN₁ : (1 : ℝ) ≤ (↑N : ℝ))
      (_hNpos : (0 : ℝ) < (↑N : ℝ)) (_hq₁ : (1 : ℝ) ≤ q) (_hq : (0 : ℝ) < q)
      (hW : (0 : ℝ) < scaleR μ (↑(n j) : ℝ) (t j) ^ (2 : ℕ))
      (_hrecord' : Q = f * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑n' : ℝ) t') (_hQlo : f * q ≤ Q)
      (_hQhi : Q ≤ (2 : ℝ) * f * q) (_hQ : (0 : ℝ) < Q),
    let w : ℝ := scWidth μ (↑N : ℝ) t' Q
    ∀ (hw : (0 : ℝ) < scWidth μ (↑N : ℝ) t' Q)
      (_hweq : (↑N : ℝ) * secondDiff μ t' (scWidth μ (↑N : ℝ) t' Q / (↑N : ℝ)) = Q)
      (_hbase : (↑n' : ℝ) * secondDiff μ t' (scaleR μ (↑n' : ℝ) t' ^ (2 : ℕ) / (↑n' : ℝ)) = scaleR
          μ (↑n' : ℝ) t') (_hwlo : f * W ≤ w) (_hWw : W ≤ w)
      (_hwidth : scaleR μ (↑N : ℝ) t' ^ (2 : ℕ) ≤ scWidth μ (↑N : ℝ) t' Q ∧ scWidth μ (↑N : ℝ) t' Q
          ≤ envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) t' * scaleR μ (↑N : ℝ) t' ∧ envelopeB μ (1 /
          10 : ℝ) (1 : ℝ) (↑N : ℝ) t' * scaleR μ (↑N : ℝ) t' ≤ envelopeB μ (1 / 10 : ℝ) (1 : ℝ)
          (↑N : ℝ) t' ^ (2 : ℕ)) (_hwhi : w ≤ (4 : ℝ) * g * W)
      (_hsecant : |symmSecant μ t' (q ^ (2 : ℕ) / (↑n' : ℝ)) - symmSecant μ t' (scWidth μ (↑N : ℝ)
          t' Q / (↑N : ℝ))| ≤ (3 : ℝ) / q) (k : ℕ) (_hk₁ : (↑L : ℝ) / ((4 : ℝ) * H) ≤ (↑k : ℝ))
      (a : ℤ) (i : ℤ),
    let b : ℝ := symmSecant μ t' (W / (↑n' : ℝ))
    let _b' : ℝ := symmSecant μ t' (w / (↑N : ℝ))
    let z : ℝ := (↑i : ℝ) + (1 / 2 : ℝ)
    let s : ℝ := w / W * z
    let a₃ : ℤ := a + (↑N : ℤ)
    let U : Set ℤ := {u : ℤ | |intSpace t' W hW a u - s| ≤ D / (4 : ℝ)}
    let V : Set ℤ := {v : ℤ | |intSpace t' W hW a₃ v - s| ≤ D / (4 : ℝ)}
    intWindowLinks μ t' b W hW a a₃ s R (C * D * q + (↑k : ℝ) * (-(η / (4 : ℝ)) * q) + C * D * q)
        U V ⊆ intLocalTest μ (t j) (symmSecant μ (t j) (w / (↑(L * n j) : ℝ))) (envelopeB μ (1 /
        10 : ℝ) (1 : ℝ) (↑(L * n j) : ℝ) (t j)) w M R hw a (a + (↑(L * n j) : ℤ)) i := by
  intro H A B hAr L₀ hL₀ hlarge L hL hL₁ hLR f g D hf₁ hfL hg₁ hf₂ hfg Rc n₀ hn₀ R j hnear'
    hrecord hn' hq' n' t' N q W Q hn₁ hn₁R hnpos hcast hN₁ hNpos hq₁ hq hW hrecord' hQlo hQhi hQ w
      hw hweq hbase hwlo hWw hwidth hwhi hsecant k hk₁ a i b b' z s a₃ U V ω hω u v hu hv
  have huz : |intSpace t' w hw a u - z| ≤ 1 / 2 := by
    exact abs_le.mpr ⟨by dsimp [z]; linarith only [hu.1], by dsimp [z]; linarith only [hu.2]⟩
  have hvz : |intSpace t' w hw a₃ v - z| ≤ M + 1 / 2 :=
    (abs_sub_le _ (intSpace t' w hw a u) z).trans (add_le_add hv huz)
  have hband (x y : ℤ) (hxy : |intSpace t' w hw x y - z| ≤ M + 1 / 2) :
      |intSpace t' W hW x y - s| ≤ D / 4 := by
    have hratio : w / W ≤ 4 * g := (div_le_iff₀ hW).mpr hwhi
    rw [intTest_coord_scale t' W w hW hw, show s = w / W * z from rfl, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg hw.le hW.le)]
    calc
      _ ≤ (4 * g) * (M + 1 / 2) := mul_le_mul hratio hxy (abs_nonneg _) (by positivity)
      _ ≤ D / 4 := by
        have hh := mul_le_mul_of_nonneg_right hAr (zero_lt_one.trans_le hg₁).le
        change 16 * (M + 1) * g ≤ D at hh
        linarith only [hh, hg₁]
  obtain ⟨γ, hγ, ⟨hstrip, hwindow⟩, hcost⟩ := hω u
    (hband a u (huz.trans (by linarith only [hM]))) v (hband a₃ v hvz)
  have htilt := intTest_linear_change μ hw hq hM.le hwhi hsecant hv
  -- The linear number of cheap pieces pays for both caps and the change of secant.
  have hsave₁ : η / (16 * H) * L ≤ (k : ℝ) * (η / 4) := calc
    _ = ((L : ℝ) / (4 * H)) * (η / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk₁ (by positivity)
  have hsave₂ : 2 * (C * D * q) + (12 * M * g) * q + (M + 2) * Q ≤
      (k : ℝ) * (η / 4) * q := calc
    _ ≤ 2 * (C * D * q) + (12 * M * g) * q + (M + 2) * (2 * g * q) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfg (by norm_num : (0 : ℝ) ≤
        2)) hq.le
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hQhi.trans hh)
        (show 0 ≤ M + 2 by positivity)) _
    _ = B * g * q := by dsimp only [B, D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hlarge L hL).2.trans hsave₁) hq.le
  refine ⟨γ, hγ, ⟨hstrip, ?_⟩, ?_⟩
  · intro x hx
    have hh := hwindow x hx
    rw [intTest_coord_scale t' W w hW hw, show s = w / W * z from rfl, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg hw.le hW.le)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) ((le_div_iff₀ hW).mpr (by simpa using hWw))).trans
      hh
  · change (walkCost ω γ : ℝ) ≤
      scLinear μ t' b' (vtx a₃ v - vtx a u) - (M + 2) * Q
    linarith only [hcost, htilt, hsave₂]

/-- The proof of `int_local_variance_tests_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem int_local_variance_tests_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_measure_windowed_cheap_crossing : IntMeasureWindowedCheapCrossingInput Adm)
    (h_int_measure_windowed_caps : IntMeasureWindowedCapsInput Adm) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j)) (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)) (M : ℝ)
    (hM : 0 < M) :
    IntLocalVarianceTestsOfInputsConclusion P μ n t M := by
  unfold IntLocalVarianceTestsOfInputsConclusion
  obtain ⟨Rm, pm, hRm, hpm, hmiddle⟩ :=
    h_int_measure_windowed_cheap_crossing F hexp hatom P hP μ hμ n t hn ht hnear h hh η hη hcheap
  obtain ⟨C, hC, hcaps⟩ := h_int_measure_windowed_caps F hexp hatom P hP μ hμ 2 (by norm_num)
  let H := (h : ℝ)
  have hH : 0 < H := by change 0 < (h : ℝ); exact_mod_cast hh
  let A := max (12 + H) (16 * (M + 1))
  let B := 2 * C * A + 12 * M + 2 * (M + 2)
  have hAl := le_max_left (12 + H) (16 * (M + 1))
  have hAr := le_max_right (12 + H) (16 * (M + 1))
  have hA : 0 < A := by dsimp [A]; linarith only [hAl, hH]
  obtain ⟨L₀, hL₀, hlarge⟩ := intTest_large_length A B H η hH hη
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL₁ : 1 ≤ L := hL₀.trans hL
  have hLR : 1 ≤ (L : ℝ) := by exact_mod_cast hL₁
  let f := (L : ℝ) ^ (1 / 10 : ℝ)
  let g := (L : ℝ) ^ (1 / 5 : ℝ)
  let D := A * g
  have hf₁ : 1 ≤ f := Real.one_le_rpow hLR (by norm_num)
  have hfL : f ≤ (L : ℝ) := by
    calc
      f ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLR (by norm_num)
      _ = _ := Real.rpow_one _
  have hg₁ : 1 ≤ g := Real.one_le_rpow hLR (by norm_num)
  have hf₂ : f ^ 2 = g := by
    dsimp only [f, g]
    rw [pow_two, ← Real.rpow_add (zero_lt_one.trans_le hLR)]
    norm_num
  have hfg : f ≤ g := by rw [← hf₂]; nlinarith only [hf₁, sq_nonneg (f - 1)]
  have hAD : A ≤ D := le_mul_of_one_le_right hA.le hg₁
  have hD₁ : 12 ≤ D := by linarith only [hAD, hAl, hH]
  have hD₂ : H + 1 ≤ D := by linarith only [hAD, hAl]
  obtain ⟨Rc, pc, hRc, hpc, n₀, hn₀, hcap⟩ := hcaps D hD₁
  let R := max Rc (Rm + 1)
  let r := min 1 (min pc pm)
  let K := ⌈2 * (L : ℝ) / H⌉₊
  have hr : 0 < r := lt_min zero_lt_one (lt_min hpc hpm)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr_c : r ≤ pc := (min_le_right _ _).trans (min_le_left _ _)
  have hr_m : r ≤ pm := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, r ^ (K + 2), hRc.trans_le (le_max_left _ _), pow_pos hr _, ?_⟩
  have hqT := intTest_scale_tendsto μ hn ht hnear
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlongn := (hnR.const_mul_atTop hH).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hmiddle, hnear, hplateau L hLR, hn.eventually_ge_atTop n₀, hlongn,
    hqT.eventually_ge_atTop (max 1 (1 / M))] with j hmid hnear' hrecord hn' hlen hq'
  let n' := n j
  let t' := t j
  let m := intDuration h n'
  let N := L * n'
  let q := scaleR μ n' t'
  let W := q ^ 2
  let Q := envelopeB μ (1 / 10) 1 N t'
  have hn₁ : 1 ≤ n' := hn₀.trans hn'
  have hn₁R : 1 ≤ (n' : ℝ) := by exact_mod_cast hn₁
  have hnpos : 0 < (n' : ℝ) := zero_lt_one.trans_le hn₁R
  have hcast : (N : ℝ) = (L : ℝ) * n' := Nat.cast_mul _ _
  have hN₁ : 1 ≤ (N : ℝ) := by rw [hcast]; exact one_le_mul_of_one_le_of_one_le hLR hn₁R
  have hNpos := zero_lt_one.trans_le hN₁
  have hq₁ : 1 ≤ q := (le_max_left _ _).trans hq'
  have hqM : 1 / M ≤ q := (le_max_right _ _).trans hq'
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  have hW₁ : 1 ≤ W := one_le_pow₀ hq₁
  obtain ⟨hW, hmid⟩ := hmid
  have hrecord' : Q = f * envelopeB μ (1 / 10) 1 n' t' := by
    dsimp only [Q]
    rw [hcast]
    exact hrecord
  have hQlo : f * q ≤ Q := by
    rw [hrecord']
    exact mul_le_mul_of_nonneg_left (intTest_scale_le_envelope μ hn₁R t') (zero_lt_one.trans_le
      hf₁).le
  have hQhi : Q ≤ 2 * f * q := by
    rw [hrecord']
    calc
      _ ≤ f * (2 * q) := mul_le_mul_of_nonneg_left hnear' (zero_lt_one.trans_le hf₁).le
      _ = _ := by ring
  have hQ : 0 < Q := (mul_pos (zero_lt_one.trans_le hf₁) hq).trans_le hQlo
  let w := scWidth μ N t' Q
  obtain ⟨hw, hweq⟩ := scWidth_spec μ hNpos hQ t'
  have hbase := (scaleR_spec μ hnpos t').2
  have hwlo : f * W ≤ w := by
    apply intTest_width_lower μ hnpos (zero_lt_one.trans_le hf₁) hfL hq hw hbase _ hQlo
    rw [← hcast]
    exact hweq
  have hWw : W ≤ w := (le_mul_of_one_le_left hW.le hf₁).trans hwlo
  have hwidth := int_width_bounds μ hNpos hw t' (intTest_scale_le_envelope μ hN₁ t') hweq
  have hwhi : w ≤ 4 * g * W := calc
    _ ≤ Q ^ 2 := hwidth.2.1.trans hwidth.2.2
    _ ≤ (2 * f * q) ^ 2 := pow_le_pow_left₀ hQ.le hQhi 2
    _ = 4 * g * W := by rw [← hf₂]; dsimp only [W]; ring
  have hsecant := intTest_secant_change μ hnpos hNpos hq hw hbase hweq hwlo hQhi
  have hm := intTest_duration hH n'
  have hmlo : H * n' / 2 ≤ (m : ℝ) := by linarith only [hm.2, hlen]
  obtain ⟨c, d, k, hsplit, hc₁, hc₂, hd₁, hd₂, hk₁, hk₂⟩ :=
    intTest_split hn₁ hH hD₂ (hlarge L hL).1 hmlo hm.1
  have hkK : k ≤ K := by
    have hkR : (k : ℝ) ≤ (K : ℝ) := hk₂.trans (Nat.le_ceil _)
    exact_mod_cast hkR
  obtain ⟨_, hcaps'⟩ := hcap n' hn' t' (ht j) hnear'
  intro a i
  refine ⟨w, hw, hweq, ?_⟩
  have hqw : q ≤ w := (by simpa only [W, pow_two] using le_mul_of_one_le_right hq.le hq₁ : q ≤
    W).trans hWw
  have hw₁ : 1 ≤ w := hq₁.trans hqw
  have hwM : 1 / w ≤ M := by
    have hh := (div_le_iff₀ hM).mp (hqM.trans hqw)
    exact (div_le_iff₀ hw).mpr (by simpa only [mul_comm M] using hh)
  have _hnonempty := intLocalTest_exists_admissible_pair t' w M hw a (a + N) i
    ((div_le_iff₀ hw).mpr (by simpa only [one_mul] using hw₁)) hwM
  let b := symmSecant μ t' (W / n')
  let b' := symmSecant μ t' (w / N)
  -- Express the long-scale cell center and its rounded joins in the original chart.
  let z : ℝ := i + 1 / 2
  let s := w / W * z
  let J := fun x : ℤ => round (s * W + t' * x)
  let a₁ := a + (c : ℤ)
  let a₂ := a₁ + (k * m : ℕ)
  let a₃ := a + (N : ℤ)
  have ha₃ : a₂ + d = a₃ := by
    dsimp only [a₂, a₁, a₃]
    rw [show N = c + k * m + d from hsplit]
    push_cast
    ring
  have hJ (x : ℤ) : |intSpace t' W hW x (J x) - s| ≤ 1 :=
    (intCaps_round t' W hW x s).trans ((div_le_iff₀ hW).mpr (by linarith only [hW₁]))
  let U := {u : ℤ | |intSpace t' W hW a u - s| ≤ D / 4}
  let V := {v : ℤ | |intSpace t' W hW a₃ v - s| ≤ D / 4}
  have hl := (hcaps' a (J a) (J a₁) c s hc₁ hc₂).1 (hJ a₁)
  have hr' := (hcaps' a₂ (J a₂) (J (a₂ + d)) d s hd₁ hd₂).2 (hJ a₂)
  rw [ha₃] at hr'
  have hl' : ENNReal.ofReal r ≤ P (intWindowLinks μ t' b W hW a a₁ s R (C * D * q) U {J a₁}) :=
    ((ENNReal.ofReal_le_ofReal hr_c).trans hl).trans
      (measure_mono (intTest_link_mono (by
        simpa only [sub_self, abs_zero, add_zero] using le_max_left Rc (Rm + 1))))
  have hr'' : ENNReal.ofReal r ≤ P (intWindowLinks μ t' b W hW a₂ a₃ s R (C * D * q) {J a₂} V) :=
    ((ENNReal.ofReal_le_ofReal hr_c).trans hr').trans
      (measure_mono (intTest_link_mono (by
        simpa only [sub_self, abs_zero, add_zero] using le_max_left Rc (Rm + 1))))
  have hm' := intTest_middle hP hW₁ (le_max_right Rc (Rm + 1)) hRm.le
    (p := ENNReal.ofReal r) (s := s)
    (fun x u v huv => (ENNReal.ofReal_le_ofReal hr_m).trans (hmid x u v huv)) a₁ k
  have ha₁ : a ≤ a₁ := Int.le_add_of_nonneg_right (Int.natCast_nonneg c)
  have ha₂ : a₁ ≤ a₂ := Int.le_add_of_nonneg_right (Int.natCast_nonneg (k * m))
  have ha₃' : a₂ ≤ a₃ := ha₃ ▸ Int.le_add_of_nonneg_right (Int.natCast_nonneg d)
  have hjoin := (mul_le_mul' ((mul_le_mul' hl' hm').trans (intTest_link_inter hP ha₁ ha₂))
    hr'').trans
    (intTest_link_inter hP (ha₁.trans ha₂) ha₃')
  have hp :
      ENNReal.ofReal (r ^ (K + 2)) ≤
        P (intWindowLinks μ t' b W hW a a₃ s R
          (C * D * q + (k : ℝ) * (-(η / 4) * q) + C * D * q) U V) := by
    rw [ENNReal.ofReal_pow hr.le]
    refine (pow_le_pow_right_of_le_one (by simpa using ENNReal.ofReal_le_ofReal hr₁)
      (Nat.add_le_add_right hkK 2)).trans ?_
    rw [pow_succ, pow_succ, mul_comm ((ENNReal.ofReal r) ^ k) (ENNReal.ofReal r)]
    exact hjoin
  refine hp.trans (measure_mono ?_)
  exact int_local_variance_tests_of_inputs_core_part1 μ n t h η hη M hM Rm C hAr L₀ hL₀ hlarge L
    hL hL₁ hLR hf₁ hfL hg₁ hf₂ hfg Rc n₀ hn₀ j hnear' hrecord hn' hq' hn₁ hn₁R hnpos hcast hN₁
    hNpos hq₁ hq hW hrecord' hQlo hQhi hQ hw hweq hbase hwlo hWw hwidth hwhi hsecant k hk₁ a i

theorem int_local_variance_tests_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_measure_windowed_cheap_crossing : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
      (_hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
      (h : ℚ) (_hh : 0 < h) (η : ℝ) (_hη : 0 < η)
      (_hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η)),
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∀ᶠ j in atTop,
        let m := intDuration h (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        ∃ hw : 0 < w, ∀ a i v : ℤ,
          |v - i - round ((m : ℝ) * t j)| ≤ 1 →
          ENNReal.ofReal p ≤ P (intWindowLinks μ (t j) (symmSecant μ (t j) (w / n j)) w hw
            a (a + m) (intSpace (t j) w hw a i) R (-(η / 4) * q) {i} {v})
    )
    (h_int_measure_windowed_caps : ∀
      (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℝ) (_hK : 1 ≤ K),
      ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 12 ≤ D →
        ∃ R p : ℝ, 0 < R ∧ 0 < p ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
          envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
          let q := scaleR μ n t
          let w := q ^ 2
          let b := symmSecant μ t (w / n)
          ∃ hw : 0 < w, ∀ (a u v : ℤ) (m : ℕ) (s : ℝ),
            D * n ≤ (m : ℝ) → (m : ℝ) ≤ 2 * D * n →
            (|intSpace t w hw (a + m) v - s| ≤ 1 →
              ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                {i | |intSpace t w hw a i - s| ≤ D / 4} {v})) ∧
            (|intSpace t w hw a u - s| ≤ 1 →
              ENNReal.ofReal p ≤ P (intWindowLinks μ t b w hw a (a + m) s R (C * D * q)
                {u} {i | |intSpace t w hw (a + m) i - s| ≤ D / 4}))
    )
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j))
    (h : ℚ) (hh : 0 < h) (η : ℝ) (hη : 0 < η)
    (hcheap : ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n j) (t j) h η))
    (M : ℝ) (hM : 0 < M) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ R p : ℝ, 0 < R ∧ 0 < p ∧
        ∀ᶠ j in atTop, ∀ a i : ℤ,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          ∃ w : ℝ, ∃ hw : 0 < w,
            (N : ℝ) * secondDiff μ (t j) (w / N) = Q ∧
            ENNReal.ofReal p ≤ P (intLocalTest μ (t j)
              (symmSecant μ (t j) (w / N)) Q w M R hw a (a + N) i) :=
  int_local_variance_tests_of_inputs_core h_int_measure_windowed_cheap_crossing
    h_int_measure_windowed_caps F hexp hatom P hP μ hμ n t hn ht hplateau hnear h hh η hη hcheap M
    hM

end FPPLattice

end
