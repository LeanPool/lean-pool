/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PortionExcessGe
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowRawLeAuxAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Cuts

/-!
# Auxiliary lemmas for `windowRaw_le_aux`

The marked cuts `copyCut k` of one copy split its walk into the periods `[copyCut k, copyCut (k +
1)]`. An occurrence
with nominal level in `[k, k + 1)` lies in the period `k`. If every forward subinterval of the
window has excess at least
`-Kr` (which is `portionExcess_ge`, with `Kr` the lower deficit), the gauge at an occurrence of the
period `k`
is at most `2|ψ_k| + |ψ_{k+1}| + 2|q_k| + 2 Kr` (`abs_gaugeAt_le`) and the signed excess between two
occurrences of the
window at most `∑_k (|q_k| + 2 Kr)` over the periods of the window (`abs_signedExcess_le_sum`). The
final statement
`windowRaw_le_aux_main` assembles these pathwise bounds in `[0, ∞]`, the deficit possibly being
infinite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.WindowRawLeAuxAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-! ### The cuts of a copy -/

/-- The nominal clock of a copy takes the value `t` at the first cut of level `t`. -/
theorem clock_copyCut (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (t : ℝ) :
    (copyWalk π c x).val.2 (copyCut π c x t) = t :=
  Roads.clock_cutParameter _ _

/-- The first cut of the level `t` is at or before every occurrence of nominal level at least `t`.
-/
theorem copyCut_le_of_le_clock (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {t u : ℝ}
    (h : t ≤ (copyWalk π c x).val.2 u) : copyCut π c x t ≤ u :=
  (Roads.cutParameter_le_iff _ _ _).2 h

/-- Every occurrence of nominal level below `t` is before the first cut of the level `t`. -/
theorem lt_copyCut_of_clock_lt (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {t u : ℝ}
    (h : (copyWalk π c x).val.2 u < t) : u < copyCut π c x t := by
  by_contra hcon
  have := (Roads.cutParameter_le_iff _ _ _).1 (not_lt.1 hcon)
  linarith only [this, h]

/-- The first cuts of a copy are monotone in the level. -/
theorem monotone_copyCut (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Monotone (copyCut π c x) :=
  Roads.monotone_cutParameter _

/-- The nominal clock of a copy is monotone. -/
theorem monotone_clock (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Monotone (copyWalk π c x).val.2 :=
  (copyWalk π c x).property.2.1

/-- The marked cuts of the integer levels. -/
noncomputable def cutSeq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (k : ℤ) : ℝ :=
  copyCut π c x (k : ℝ)

theorem monotone_cutSeq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) :
    Monotone (cutSeq π c x) := fun _ _ hab => monotone_copyCut π c x (by exact_mod_cast hab)

theorem clock_cutSeq (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (k : ℤ) :
    (copyWalk π c x).val.2 (cutSeq π c x k) = k :=
  clock_copyCut π c x _

/-- The excess of the period `k` is `copyForward π c x k 1`. -/
theorem excess_period (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (k : ℤ) :
    forwardExcess f.h n x.1 (copyWalk π c x) (cutSeq π c x k) (cutSeq π c x (k + 1)) =
      copyForward π c x k 1 := by
  simp [cutSeq, copyForward]

/-- An occurrence of nominal level in `[k, k + 1)` is after the cut `k`. -/
theorem cutSeq_le_of_floor (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u : ℝ) :
    cutSeq π c x ⌊(copyWalk π c x).val.2 u⌋ ≤ u :=
  copyCut_le_of_le_clock π c x (Int.floor_le _)

/-- An occurrence of nominal level in `[k, k + 1)` is before the cut `k + 1`. -/
theorem le_cutSeq_of_floor (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (u : ℝ) :
    u ≤ cutSeq π c x (⌊(copyWalk π c x).val.2 u⌋ + 1) := by
  refine (lt_copyCut_of_clock_lt π c x ?_).le
  push_cast
  exact Int.lt_floor_add_one _

/-! ### The bounds inside a window of periods -/

section Window

variable (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) {G : ℝ → Prop} {Kr : ℝ}
  {L H : ℤ}

/-- The gauge at an occurrence of the period `k = ⌊t⌋` is at most `2|ψ_k| + |ψ_{k+1}| + 2|q_k| + 2
Kr`.
-/
theorem abs_gaugeAt_le (hKr : 0 ≤ Kr)
    (hK : ∀ a b, G a → G b → a ≤ b → -Kr ≤ forwardExcess f.h n x.1 (copyWalk π c x) a b)
    (hG : ∀ k, L ≤ k → k ≤ H → ∀ y, cutSeq π c x k ≤ y → y ≤ cutSeq π c x (k + 1) → G y)
    {u : ℝ} (hL : L ≤ ⌊(copyWalk π c x).val.2 u⌋) (hH : ⌊(copyWalk π c x).val.2 u⌋ ≤ H) :
    |gaugeAt π c x u| ≤
      2 * |markedGauge π c x ⌊(copyWalk π c x).val.2 u⌋| +
        |markedGauge π c x (⌊(copyWalk π c x).val.2 u⌋ + 1)| +
        2 * |copyForward π c x ⌊(copyWalk π c x).val.2 u⌋ 1| + 2 * Kr := by
  set t := (copyWalk π c x).val.2 u with ht
  set i := ⌊t⌋ with hi
  have hu1 : cutSeq π c x i ≤ u := cutSeq_le_of_floor π c x u
  have hu2 : u ≤ cutSeq π c x (i + 1) := le_cutSeq_of_floor π c x u
  have hper := abs_forwardExcess_le_period f.h n x.1 (copyWalk π c x) hKr hK (G := G)
    (s := cutSeq π c x i) (a := cutSeq π c x i) (b := u) (t := cutSeq π c x (i + 1))
    le_rfl hu1 hu2
    (hG i hL hH _ le_rfl (monotone_cutSeq π c x (by omega))) (hG i hL hH _ le_rfl
      (monotone_cutSeq π c x (by omega)))
    (hG i hL hH u hu1 hu2) (hG i hL hH _ (monotone_cutSeq π c x (by omega)) le_rfl)
  rw [excess_period] at hper
  have hgauge : gaugeAt π c x u =
      markedGauge π c x i + forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x i) u -
        (t - i) * periodSlope π c x i := rfl
  have hslope : periodSlope π c x i =
      copyForward π c x i 1 - markedGauge π c x (i + 1) + markedGauge π c x i := rfl
  have ht0 : 0 ≤ t - i := sub_nonneg.2 (Int.floor_le _)
  have ht1 : t - i ≤ 1 := by linarith only [Int.lt_floor_add_one t]
  have hprod : |(t - i) * periodSlope π c x i| ≤ |periodSlope π c x i| := by
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (abs_nonneg _) ht1
  have hF : forwardExcess f.h n x.1 (copyWalk π c x) (copyCut π c x i) u =
      forwardExcess f.h n x.1 (copyWalk π c x) (cutSeq π c x i) u := rfl
  rw [hF] at hgauge
  rw [hgauge]
  have a1 := le_abs_self (markedGauge π c x i)
  have a2 := neg_abs_le (markedGauge π c x i)
  have b1 := le_abs_self (markedGauge π c x (i + 1))
  have b2 := neg_abs_le (markedGauge π c x (i + 1))
  have c1 := le_abs_self (copyForward π c x i 1)
  have c2 := neg_abs_le (copyForward π c x i 1)
  have d1 := le_abs_self (forwardExcess f.h n x.1 (copyWalk π c x) (cutSeq π c x i) u)
  have d2 := neg_abs_le (forwardExcess f.h n x.1 (copyWalk π c x) (cutSeq π c x i) u)
  have e1 := le_abs_self ((t - i) * periodSlope π c x i)
  have e2 := neg_abs_le ((t - i) * periodSlope π c x i)
  have s1 := le_abs_self (periodSlope π c x i)
  have s2 := neg_abs_le (periodSlope π c x i)
  have hCbound : |periodSlope π c x i| ≤
      |copyForward π c x i 1| + |markedGauge π c x (i + 1)| + |markedGauge π c x i| := by
    rw [hslope, abs_le]
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith

/-- The signed excess between two occurrences of the periods of a window is at most `∑_k (|q_k| + 2
Kr)` over the
periods `L, …, H` of the window. -/
theorem abs_signedExcess_le_sum (hKr : 0 ≤ Kr)
    (hK : ∀ a b, G a → G b → a ≤ b → -Kr ≤ forwardExcess f.h n x.1 (copyWalk π c x) a b)
    (hG : ∀ k, L ≤ k → k ≤ H → ∀ y, cutSeq π c x k ≤ y → y ≤ cutSeq π c x (k + 1) → G y)
    {u u' : ℝ} (hL : L ≤ ⌊(copyWalk π c x).val.2 u⌋) (hH : ⌊(copyWalk π c x).val.2 u⌋ ≤ H)
    (hL' : L ≤ ⌊(copyWalk π c x).val.2 u'⌋) (hH' : ⌊(copyWalk π c x).val.2 u'⌋ ≤ H) :
    |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤
      ∑ k ∈ Finset.Icc L H, (|copyForward π c x k 1| + 2 * Kr) := by
  have key : ∀ {a b : ℝ}, a ≤ b → L ≤ ⌊(copyWalk π c x).val.2 a⌋ → ⌊(copyWalk π c x).val.2 b⌋ ≤ H →
      |forwardExcess f.h n x.1 (copyWalk π c x) a b| ≤
        ∑ k ∈ Finset.Icc L H, (|copyForward π c x k 1| + 2 * Kr) := by
    intro a b hab haL hbH
    have hij : ⌊(copyWalk π c x).val.2 a⌋ ≤ ⌊(copyWalk π c x).val.2 b⌋ :=
      Int.floor_mono (monotone_clock π c x hab)
    have hmain := abs_forwardExcess_le_sum f.h n x.1 (copyWalk π c x) hKr hK (G := G)
      (cutSeq π c x) (monotone_cutSeq π c x) hG haL (cutSeq_le_of_floor π c x a)
      (le_cutSeq_of_floor π c x a) _ hij hbH b (cutSeq_le_of_floor π c x b)
      (le_cutSeq_of_floor π c x b) hab
    refine hmain.trans ?_
    simp only [excess_period]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc haL hbH) ?_
    intro k _ _
    positivity
  rw [abs_signedExcess_eq]
  rcases le_total u u' with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact key h hL hH'
  · rw [min_eq_right h, max_eq_left h]
    exact key h hL' hH

end Window

/-! ### Assembly in `[0, ∞]` -/

theorem ofReal_two_mul (y : ℝ) : ENNReal.ofReal (2 * y) = 2 * ENNReal.ofReal y := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem ofReal_add_four_le (a b c d : ℝ) :
    ENNReal.ofReal (a + b + c + d) ≤
      ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d := by
  calc ENNReal.ofReal (a + b + c + d) ≤ ENNReal.ofReal (a + b + c) + ENNReal.ofReal d :=
        ENNReal.ofReal_add_le
    _ ≤ (ENNReal.ofReal (a + b) + ENNReal.ofReal c) + ENNReal.ofReal d := by
        gcongr
        exact ENNReal.ofReal_add_le
    _ ≤ ((ENNReal.ofReal a + ENNReal.ofReal b) + ENNReal.ofReal c) + ENNReal.ofReal d := by
        gcongr
        exact ENNReal.ofReal_add_le

/-- The summand of the auxiliary sum for the period `i` of the copy `c`, with the lower deficit
`Kx`.
-/
noncomputable def periodTerm (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (Kx : ℝ≥0∞) (i
: ℤ) :
    ℝ≥0∞ :=
  2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
    2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * Kx

/-- The auxiliary sum over the copies and periods of the windows. -/
noncomputable def auxSum (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (Kx : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, periodTerm π c x Kx i

theorem periodTerm_le_auxSum (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (x : World π.U Λ) (Kx : ℝ≥0∞) {c : RoadCopy Λ} (hc : c ∈ S) {i : ℤ}
    (hik : i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋) : periodTerm π c x Kx i ≤ auxSum π S lo hi x Kx :=
  (Finset.single_le_sum (f := fun i => periodTerm π c x Kx i) (fun _ _ => zero_le) hik).trans
    (Finset.single_le_sum (f := fun c => ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, periodTerm π c x Kx i)
      (fun _ _ => zero_le) hc)

theorem sum_periodTerm_le_auxSum (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ
→ ℝ)
    (x : World π.U Λ) (Kx : ℝ≥0∞) {c : RoadCopy Λ} (hc : c ∈ S) :
    ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, periodTerm π c x Kx i ≤ auxSum π S lo hi x Kx :=
  Finset.single_le_sum (f := fun c => ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, periodTerm π c x Kx i)
    (fun _ _ => zero_le) hc

/-- A period term is at least `|q_k|` plus twice the deficit. -/
theorem ofReal_period_le_periodTerm (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (Kr : ℝ)
    (k : ℤ) :
    ENNReal.ofReal (|copyForward π c x k 1| + 2 * Kr) ≤
      periodTerm π c x (ENNReal.ofReal Kr) k := by
  unfold periodTerm
  calc ENNReal.ofReal (|copyForward π c x k 1| + 2 * Kr)
      ≤ ENNReal.ofReal |copyForward π c x k 1| + ENNReal.ofReal (2 * Kr) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal |copyForward π c x k 1| + 2 * ENNReal.ofReal Kr := by rw [ofReal_two_mul]
    _ ≤ 2 * ENNReal.ofReal |copyForward π c x k 1| + 2 * ENNReal.ofReal Kr := by
        gcongr
        rw [two_mul]
        exact le_self_add
    _ ≤ _ := by
        generalize 2 * ENNReal.ofReal Kr = d
        generalize 2 * ENNReal.ofReal |markedGauge π c x k| = e
        generalize ENNReal.ofReal |markedGauge π c x (k + 1)| = e'
        generalize 2 * ENNReal.ofReal |copyForward π c x k 1| = q
        calc q + d ≤ (e + e') + q + d := by gcongr; exact le_add_self
          _ = _ := rfl

/-- Pathwise bounds of the gauges and raw signed excesses on the windows of the copies by the
auxiliary sum, for
a lower deficit `Kx` of the forward excess of every subinterval of the windows. -/
theorem windowRaw_le_auxSum (π : RoadPair P g n) (S : Finset (RoadCopy Λ))
    (lo hi : RoadCopy Λ → ℝ) (x : World π.U Λ) (Kx : ℝ≥0∞)
    (hK : ∀ c ∈ S, ∀ y y' : ℝ, lo c - 1 ≤ (copyWalk π c x).val.2 y → (copyWalk π c x).val.2 y ≤
        hi c + 1
    →
      lo c - 1 ≤ (copyWalk π c x).val.2 y' → (copyWalk π c x).val.2 y' ≤ hi c + 1 → y ≤ y' →
      ENNReal.ofReal (-forwardExcess f.h n x.1 (copyWalk π c x) y y') ≤ Kx) :
    (∀ c ∈ S, ∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      ENNReal.ofReal |gaugeAt π c x u| ≤ auxSum π S lo hi x Kx) ∧
    (∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
      lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
      ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ auxSum π S lo hi x Kx) := by
  -- if the deficit is infinite, so is every summand
  have hA_top : ∀ c ∈ S, ∀ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, Kx = ⊤ → auxSum π S lo hi x Kx = ⊤ := by
    intro c hc i hik hKt
    have := periodTerm_le_auxSum π S lo hi x Kx hc hik
    subst hKt
    simpa [periodTerm] using this
  -- a single copy of the window with a finite deficit
  have hcopy : ∀ c ∈ S, Kx ≠ ⊤ →
      (∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        ENNReal.ofReal |gaugeAt π c x u| ≤ auxSum π S lo hi x Kx) ∧
      (∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ auxSum π S lo hi x Kx) := by
    intro c hc hKt
    obtain ⟨Kr, hKr, rfl⟩ : ∃ Kr : ℝ, 0 ≤ Kr ∧ ENNReal.ofReal Kr = Kx :=
      ⟨Kx.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKt⟩
    let G : ℝ → Prop := fun y =>
      lo c - 1 ≤ (copyWalk π c x).val.2 y ∧ (copyWalk π c x).val.2 y ≤ hi c + 1
    have hK' : ∀ y y' : ℝ, G y → G y' → y ≤ y' →
        -Kr ≤ forwardExcess f.h n x.1 (copyWalk π c x) y y' := by
      intro y y' hy hy' hyy'
      have h2 := hK c hc y y' hy.1 hy.2 hy'.1 hy'.2 hyy'
      have h3 := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).1 h2
      rw [ENNReal.toReal_ofReal hKr] at h3
      linarith only [h3]
    have hG : ∀ k : ℤ, ⌊lo c⌋ ≤ k → k ≤ ⌊hi c⌋ → ∀ y, cutSeq π c x k ≤ y →
        y ≤ cutSeq π c x (k + 1) → G y := by
      intro k hk1 hk2 y hy1 hy2
      have c1 := monotone_clock π c x hy1
      have c2 := monotone_clock π c x hy2
      rw [clock_cutSeq] at c1 c2
      have e1 : ((⌊lo c⌋ : ℤ) : ℝ) ≤ k := by exact_mod_cast hk1
      have e2 : (k : ℝ) ≤ ((⌊hi c⌋ : ℤ) : ℝ) := by exact_mod_cast hk2
      push_cast at c2
      constructor
      · linarith only [c1, e1, Int.sub_one_lt_floor (lo c)]
      · linarith only [c2, e2, Int.floor_le (hi c)]
    constructor
    · intro u hu1 hu2
      have hiL : ⌊lo c⌋ ≤ ⌊(copyWalk π c x).val.2 u⌋ := Int.floor_mono hu1
      have hiH : ⌊(copyWalk π c x).val.2 u⌋ ≤ ⌊hi c⌋ := Int.floor_mono hu2
      have hb := abs_gaugeAt_le π c x hKr hK' hG hiL hiH
      refine le_trans ?_ (periodTerm_le_auxSum π S lo hi x _ hc (Finset.mem_Icc.2 ⟨hiL, hiH⟩))
      refine (ENNReal.ofReal_le_ofReal hb).trans ?_
      refine (ofReal_add_four_le _ _ _ _).trans (le_of_eq ?_)
      unfold periodTerm
      rw [ofReal_two_mul, ofReal_two_mul, ofReal_two_mul]
    · intro u u' hu1 hu2 hu1' hu2'
      have hb := abs_signedExcess_le_sum π c x hKr hK' hG (Int.floor_mono hu1) (Int.floor_mono hu2)
        (Int.floor_mono hu1') (Int.floor_mono hu2')
      refine le_trans ?_ (sum_periodTerm_le_auxSum π S lo hi x _ hc)
      refine (ENNReal.ofReal_le_ofReal hb).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
      exact Finset.sum_le_sum fun k _ => ofReal_period_le_periodTerm π c x Kr k
  refine ⟨fun c hc u hu1 hu2 => ?_, fun c hc u u' hu1 hu2 hu1' hu2' => ?_⟩
  · by_cases hKt : Kx = ⊤
    · rw [hA_top c hc ⌊(copyWalk π c x).val.2 u⌋
        (Finset.mem_Icc.2 ⟨Int.floor_mono hu1, Int.floor_mono hu2⟩) hKt]
      exact le_top
    · exact (hcopy c hc hKt).1 u hu1 hu2
  · by_cases hKt : Kx = ⊤
    · rw [hA_top c hc ⌊(copyWalk π c x).val.2 u⌋
        (Finset.mem_Icc.2 ⟨Int.floor_mono hu1, Int.floor_mono hu2⟩) hKt]
      exact le_top
    · exact (hcopy c hc hKt).2 u u' hu1 hu2 hu1' hu2'

/-- Gauges and raw signed excesses on windows are bounded by the auxiliary sum with the lower
deficit (Part V, Section 4.3).
-/
theorem windowRaw_le_aux_main
    (π : RoadPair P g n) (S : Finset (RoadCopy Λ))
    (lo hi : RoadCopy Λ → ℝ) (a : Plane) (C₁ : ℝ) :
    let K : Config → ℝ≥0∞ := fun ω =>
      ⨆ xy : {xy : MetricGraphPoint × MetricGraphPoint //
              (∀ i : Fin 2, |xy.1.val i - a i| ≤ C₁ * (n : ℝ)) ∧ (∀ i : Fin 2, |xy.2.val i - a i| ≤
              C₁ * (n : ℝ))},
            ENNReal.ofReal (μ.val (xy.val.2.val - xy.val.1.val) -
                (metricGraphPassageTime ω xy.val.1 xy.val.2
            : ℝ))
    let A' : World π.U Λ → ℝ≥0∞ := fun x =>
        ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
          (2 * ENNReal.ofReal |markedGauge π c x i| + ENNReal.ofReal |markedGauge π c x (i + 1)| +
            2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * K x.1)
    ∀ x : World π.U Λ,
      (∀ c ∈ S, ∀ u : ℝ, lo c - 1 ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c + 1 →
        ∀ i : Fin 2, |walkPoint (copyWalk π c x) u i - a i| ≤ C₁ * (n : ℝ)) →
      (∀ c ∈ S, ∀ u : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        ENNReal.ofReal |gaugeAt π c x u| ≤ A' x) ∧
      (∀ c ∈ S, ∀ u u' : ℝ, lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
        lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
        ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ A' x) := by
  intro K A' x hbox
  exact windowRaw_le_auxSum π S lo hi x (K x.1) fun c hc y y' hy1 hy2 hy1' hy2' hyy' =>
    portionExcess_ge f n x.1 (copyWalk π c x) y y' hyy' a C₁ (hbox c hc y hy1 hy2)
      (hbox c hc y' hy1' hy2')

end AhlbergHoffman.Strict.Improvement.WindowRawLeAuxAux
