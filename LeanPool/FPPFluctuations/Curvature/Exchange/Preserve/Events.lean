/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Arrays
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Interval
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Locality of the decision and opportunity events under a change at a smaller radius. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem preserve_pairRegion_mono {R S : Set RCoord} {a : Vertex 1} (h : R ⊆ S) :
    pairRegion R a ⊆ pairRegion S a := by
  rintro c (⟨he, hc⟩ | ⟨he, hc⟩)
  · exact Or.inl ⟨he, h hc⟩
  · exact Or.inr ⟨he, h hc⟩

private theorem preserve_pairRegion_disjoint {R S : Set RCoord} {a : Vertex 1}
    (h : Disjoint R S) : Disjoint (pairRegion R a) (pairRegion S a) := by
  rw [Set.disjoint_left] at h ⊢
  rintro c (⟨he, hc⟩ | ⟨he, hc⟩) (⟨he', hc'⟩ | ⟨he', hc'⟩)
  · exact h hc hc'
  · exact Bool.false_ne_true (he.symm.trans he')
  · exact Bool.false_ne_true (he'.symm.trans he)
  · exact h hc hc'

variable {μ : PtNorm 1} {t h₀ B₀ c₁ uStar ε Cε lam Z D h b pstar : ℝ} {k r s : ℕ}
  {B : ℕ} {o ō : Site} {pr : LayerProblem}

/-- The support in both samples of the change at one marked radius. -/
noncomputable abbrev preserveSupport (μ : PtNorm 1) (t : ℝ) (k : ℕ) (D : ℝ)
    (o ō : Site) (r : ℕ) : Set (Bool × RCoord) :=
  pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō)

private theorem preserve_interval_eq (hk : 0 < k) {I : ℤ × ℤ} {x y : PairSample}
    (hxy : EqOn x y (pairRegion
      {c : RCoord | c.2 ∈ layerBand (k ^ 19) ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)}
      (siteShift (k ^ 19) (respShift μ k t) o ō))) :
    x ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r ↔
      y ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r :=
  isDeterminedOutside_intervalTest_layerBand μ t k hk h₀ c₁ uStar ε Cε lam Z D o ō I r
    x y (fun _ hc => hxy (not_not.mp hc))

private theorem preserve_interval_exterior (hk : 0 < k) {I : ℤ × ℤ}
    (hI : (I.2 : ℝ) * (k ^ 19 : ℕ) ≤ -(h * s) ∨ h * s ≤ (I.1 : ℝ) * (k ^ 19 : ℕ)) :
    IsDeterminedOutside (holeRegion μ t k D h o ō s)
      (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r) := by
  intro x y hxy
  apply preserve_interval_eq hk
  intro c hc
  apply hxy
  refine Set.disjoint_left.mp (preserve_pairRegion_disjoint (Set.disjoint_left.mpr ?_)) hc
  intro f hf hbox
  have hm := preserve_midpoint_in_band (d := respShift μ k t) (pow_pos hk 19) hf
  have hb := abs_le.mp hbox.1
  rcases hI with hi | hi
  · exact (not_lt_of_ge hb.1) (hm.2.trans_le hi)
  · exact (not_lt_of_ge hb.2) (hi.trans_lt hm.1)

private theorem preserve_guard_exterior (hk : 0 < k) (hh : h ≤ 1 / 2)
    {a : ℕ} (hrs : s = 2 ^ (a + 1) * k ^ 19) :
    IsDeterminedOutside (holeRegion μ t k D h o ō s)
      (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō s) := by
  intro x y hxy
  have hs : h * (s : ℝ) ≤ s / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) s)]
  unfold guardTest
  refine forall_congr' fun l => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_congr' fun I => imp_congr_right fun hI => ?_
  apply preserve_interval_exterior hk _ x y hxy
  rcases preserve_fourShells_exterior (pow_pos hk 19) hrs hI with hl | hr
  · exact Or.inl (hl.trans (by linarith only [hs]))
  · exact Or.inr (hs.trans hr)

private theorem preserve_outer_exterior (hk : 0 < k) {v : ℕ}
    (hv : (2 : ℝ) ^ v * (k ^ 19 : ℕ) = h * s) :
    IsDeterminedOutside (holeRegion μ t k D h o ō s)
      (outerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō s) := by
  intro x y hxy
  unfold outerTest
  refine forall_congr' fun I => imp_congr_right fun hI => imp_congr_right fun hOut => ?_
  exact preserve_interval_exterior hk
    (preserve_outer_shell (show I ∈ shellIntervals _ from hI) hv hOut) x y hxy

/-- At the changed radius all inner shell tests have their old values. -/
theorem preserve_inner_at_change (hk : 0 < k) (hr : 0 < r) (hh : h < 1 / 2)
    {x y : PairSample} (hxy : EqOn x y (preserveSupport μ t k D o ō r)ᶜ) :
    x ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r ↔
      y ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r := by
  unfold innerTest
  refine forall_congr' fun I => imp_congr_right fun _ => imp_congr_right fun hI => ?_
  apply preserve_interval_eq hk
  intro c hc
  apply hxy
  refine Set.disjoint_left.mp (preserve_pairRegion_disjoint (Set.disjoint_left.mpr ?_)) hc
  intro f hf hs
  have hm := preserve_midpoint_in_band (d := respShift μ k t) (pow_pos hk 19) hf
  have hb := (preserve_change_time hs).1
  have hL : (0 : ℝ) ≤ (k ^ 19 : ℕ) := Nat.cast_nonneg _
  have hlo : |(I.1 : ℝ) * (k ^ 19 : ℕ)| ≤ h * r := by
    simpa only [abs_mul, abs_of_nonneg hL] using hI.1
  have hhi : |(I.2 : ℝ) * (k ^ 19 : ℕ)| ≤ h * r := by
    simpa only [abs_mul, abs_of_nonneg hL] using hI.2
  have hlo' := (abs_le.mp hlo).1
  have hhi' := (abs_le.mp hhi).2
  have hx := abs_lt.mpr ⟨by linarith only [hlo', hm.1], hm.2.trans_le hhi'⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  linarith only [hx, hb, mul_lt_mul_of_pos_right hh hr']

/-- The window arrays and guard make every fresh section of the success event an exterior event. -/
theorem preserve_changeSuccess_exterior (F : Measure ℝ≥0)
    (hk : 0 < k) (hh : h < 1 / 2) {a v : ℕ} (hs : s = 2 ^ (a + 1) * k ^ 19)
    (hv : (2 : ℝ) ^ v * (k ^ 19 : ℕ) = h * s)
    (hq : ⌊h * s / (k ^ 19 : ℕ)⌋₊ = 2 ^ v)
    {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (preserveSupport μ t k D o ō s) CT)
    (hreads : T.ReadsOutside (preserveSupport μ t k D o ō s)ᶜ) (u : Fresh) :
    IsDeterminedOutside (holeRegion μ t k D h o ō s)
      {z | (z, u) ∈ changeSuccess F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B o ō s T} := by
  intro x y hxy
  have hs' : (0 : ℝ) < s := by rw [hs]; norm_cast; positivity
  have hdis : Disjoint (preserveSupport μ t k D o ō s) (holeRegion μ t k D h o ō s) :=
    preserve_pairRegion_disjoint (disjoint_changeRegion_scaledBox hh hs')
  have hout : EqOn (T.toFun (x, u)) (T.toFun (y, u)) (holeRegion μ t k D h o ō s)ᶜ := by
    intro c hc
    by_cases hmem : c ∈ preserveSupport μ t k D o ō s
    · exact hreads (x, u) (y, u) rfl (fun i hi => hxy i (fun hh' =>
        Set.disjoint_left.mp hdis (not_not.mp hi) hh')) c hmem
    · rw [T.apply_of_notMem _ c hmem, T.apply_of_notMem _ c hmem]
      exact hxy c hc
  have halign : (⌊h * s / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) = h * s := by
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, hv]
  exact (isDeterminedOutside_decisionExterior F _ _ _ _ _ hout).and
    ((preserve_guard_exterior hk hh.le hs _ _ hout).and (preserve_arraysKept_congr hk halign hxy
      hout))

/-- The changed region at a separated smaller radius lies inside the larger hole. -/
theorem preserve_change_subset_hole (hD : 1 ≤ D) (hh : 0 < h) (hr : 0 < r)
    (hB : (2 : ℝ) ^ (1 - (B : ℤ)) ≤ h) (hrs : 2 ^ B * r ≤ s) :
    preserveSupport μ t k D o ō r ⊆ holeRegion μ t k D h o ō s := by
  have htwo : 2 / (2 : ℝ) ^ B ≤ h := by simpa only [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one, zpow_natCast] using hB
  have hprod : 2 ≤ h * (2 : ℝ) ^ B := (div_le_iff₀ (by positivity)).mp htwo
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrs' : (2 : ℝ) ^ B * r ≤ s := by exact_mod_cast hrs
  have htime : 2 * (r : ℝ) ≤ h * s := calc
    _ ≤ (h * (2 : ℝ) ^ B) * r := mul_le_mul_of_nonneg_right hprod hr'.le
    _ = h * ((2 : ℝ) ^ B * r) := mul_assoc _ _ _
    _ ≤ h * s := mul_le_mul_of_nonneg_left hrs' hh.le
  have hrle : (r : ℝ) ≤ s := (le_mul_of_one_le_left hr'.le (one_le_pow₀ (by norm_num))).trans hrs'
  have hW : scaleW μ r t ≤ scaleW μ s t :=
    pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hr' t).1.le (scaleR_mono μ hr' hrle t) 2
  exact preserve_pairRegion_mono (changeRegion_subset_scaledBox hD htime hW (sq_nonneg _))

/-- A separated larger radius keeps both decisions when its exterior is fixed and the protected
tests pass on both inputs at the changed radius. -/
theorem preserve_events_at_larger (F : Measure ℝ≥0)
    (hk : 0 < k) (hh : h < 1 / 2) {ar as' v : ℕ} (hr : r = 2 ^ (ar + 1) * k ^ 19)
    (hs : s = 2 ^ (as' + 1) * k ^ 19) (hv : (2 : ℝ) ^ v * (k ^ 19 : ℕ) = h * s)
    (hq : ⌊h * s / (k ^ 19 : ℕ)⌋₊ = 2 ^ v)
    {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) (preserveSupport μ t k D o ō s) CT)
    (hreads : T.ReadsOutside (preserveSupport μ t k D o ō s)ᶜ)
    {x y : PairSample} (hxy : EqOn x y (preserveSupport μ t k D o ō r)ᶜ)
    (hExt : EqOn x y (holeRegion μ t k D h o ō s)ᶜ)
    (hx : x ∈ guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r)
    (hy : y ∈ guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r)
    (hsMark : s ∈ markRadii h₀ k) (hrs : 2 ^ B * r ≤ s) :
    (x ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō s T ↔
      y ∈ exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō s T) ∧
    (x ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō s ↔
      y ∈ exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō s) := by
  have hInner : x ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō s ↔
      y ∈ innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō s := by
    unfold innerTest
    refine forall_congr' fun I => imp_congr_right fun hI => imp_congr_right fun _ => ?_
    by_cases hFour : I ∈ fourShells (k ^ 19) r
    · exact ⟨fun _ => hy s hsMark hrs I hFour, fun _ => hx s hsMark hrs I hFour⟩
    · apply preserve_interval_eq hk
      intro c hc
      apply hxy
      refine Set.disjoint_left.mp (preserve_pairRegion_disjoint (Set.disjoint_left.mpr ?_)) hc
      exact fun _ hf => preserve_shell_avoids_change (pow_pos hk 19) hr hI hFour hf
  have hOuter := preserve_outer_exterior (μ := μ) (t := t) (D := D) (o := o) (ō := ō)
    (h₀ := h₀) (c₁ := c₁) (uStar := uStar) (ε := ε) (Cε := Cε) (lam := lam) (Z := Z)
    hk hv x y hExt
  have hGuard := preserve_guard_exterior (μ := μ) (t := t) (D := D) (o := o) (ō := ō)
    (h₀ := h₀) (c₁ := c₁) (uStar := uStar) (ε := ε) (Cε := Cε) (lam := lam) (Z := Z)
    (B := B) hk hh.le hs x y hExt
  refine ⟨((hInner.and hOuter).and hGuard).and ?_, hInner.and ?_⟩
  · exact isDeterminedOutside_freshLaw_section _
      (preserve_changeSuccess_exterior (h₀ := h₀) (B₀ := B₀) (pr := pr) (c₁ := c₁)
        (uStar := uStar) (ε := ε) (Cε := Cε) (lam := lam) (Z := Z) (B := B) (b := b)
        F hk hh hs hv hq T hreads) (ENNReal.ofReal pstar / 2) x y hExt
  · exact isDeterminedOutside_decisionExterior F _ _ _ x y hExt

end FPPCurvature
