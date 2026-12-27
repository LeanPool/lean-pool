/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Evolution
public import LeanPool.InterfaceAveragedSelection.Interval

/-! # Attainment

Every tolerance is attained, existence only: wide
width drives effective fitness within any tolerance
of the interface fitness, narrow width returns it
within any tolerance of sharp, width below critical
drives effective fitness within any tolerance above
the rival while selection still favors type one,
mixing drives average fitness within any tolerance
of the derived uniform-density effective fitness in
finite steps, and finite replicator steps drive the
losing share and the rival share below any
tolerance in their regimes. Driven effective
fitness, ratio, balance, and width-margin targets
are attained inside their true feasible ranges with
uniqueness stated separately. Exact finite arrival
is obstructed: the losing share never reaches zero
and the winning share never reaches one in finite
steps from a positive interior share, nonuniform
mixing average fitness never equals the uniform
value in finite steps before full mixing, sharp
fitness holds exactly at zero width, neutrality
exactly at critical width, and interface fitness
is never reached at finite width. Candidate only,
no added numbers, declared inputs only.
-/

namespace LeanPool.InterfaceAveragedSelection

public section

theorem effFit_near_interface {a c H eps : Rat}
    (_hca : c < a) (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma, 0 ≤ sigma ∧ effFit a c H sigma < c + eps := by
  obtain ⟨n, hn⟩ := exists_nat_gt (H * (a - c) / eps)
  refine ⟨n, nat_cast_nonneg n, ?_⟩
  rw [effFit_eq (by
    have := nat_cast_nonneg n; grind : H + (n : Rat) ≠ 0),
    div_lt_iff_of_pos (by
      have := nat_cast_nonneg n; grind :
      (0:Rat) < H + n)]
  have hn2 : H * (a - c) < n * eps :=
    (Rat.div_lt_iff he).mp hn
  have h1 : (0:Rat) < eps * H := Rat.mul_pos he hH
  grind

theorem effFit_near_sharp {a c H eps : Rat} (hca : c < a)
    (hH : 0 < H) (he : 0 < eps) :
    ∃ sigma, 0 < sigma ∧ a - eps < effFit a c H sigma := by
  refine ⟨H * eps / (2 * (a - c)), by
    exact div_pos_of_pos (Rat.mul_pos hH he) (by grind), ?_⟩
  have hs : (0:Rat) < H * eps / (2 * (a - c)) :=
    div_pos_of_pos (Rat.mul_pos hH he) (by grind)
  rw [effFit_eq (by grind : H + H * eps / (2 * (a - c)) ≠ 0),
    lt_div_iff_of_pos (by grind :
      (0:Rat) < H + H * eps / (2 * (a - c)))]
  have h1 : (H * eps / (2 * (a - c))) * (a - c)
      = H * eps / 2 := by grind
  have h2 : (0:Rat) < eps * H := Rat.mul_pos he hH
  have h3 : (0:Rat) < eps * (H * eps / (2 * (a - c))) :=
    Rat.mul_pos he hs
  grind

theorem effFit_near_rival_below_crit {a b c H eps : Rat}
    (hcb : c < b) (hab : b < a) (hH : 0 < H)
    (he : 0 < eps) :
    ∃ sigma, 0 ≤ sigma ∧ sigma < critSigma a b c H ∧
      b < effFit a c H sigma ∧
      effFit a c H sigma < b + eps := by
  obtain ⟨t, ht⟩ : ∃ t : Rat,
      t = (a - b) * eps / ((a - b) + eps) := ⟨_, rfl⟩
  have ht0 : (0:Rat) < t := by
    rw [ht]
    exact div_pos_of_pos
      (Rat.mul_pos (by grind) he) (by grind)
  have ht1 : t < a - b := by
    rw [ht, div_lt_iff_of_pos (by grind :
      (0:Rat) < (a - b) + eps)]
    have h1 : (0:Rat) < (a - b) * (a - b) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  have ht2 : t < eps := by
    rw [ht, div_lt_iff_of_pos (by grind :
      (0:Rat) < (a - b) + eps)]
    have h1 : (0:Rat) < eps * eps := Rat.mul_pos he he
    grind
  refine ⟨recSigma a c H (b + t), ?_, ?_, ?_, ?_⟩
  · exact (recSigma_nonneg_iff hH (by grind)).mpr (by grind)
  · have heff : effFit a c H (recSigma a c H (b + t))
        = b + t := by
      apply effFit_recSigma (by grind)
      have hnn : (0:Rat) ≤ recSigma a c H (b + t) :=
        (recSigma_nonneg_iff hH (by grind)).mpr (by grind)
      grind
    have hnn : (0:Rat) ≤ recSigma a c H (b + t) :=
      (recSigma_nonneg_iff hH (by grind)).mpr (by grind)
    have h := (rival_lt_eff_iff (a := a) (b := b) (c := c)
      (H := H) (sigma := recSigma a c H (b + t)) hcb hH hnn).mp
    apply h
    rw [heff]; grind
  · have heff : effFit a c H (recSigma a c H (b + t))
        = b + t := by
      apply effFit_recSigma (by grind)
      have hnn : (0:Rat) ≤ recSigma a c H (b + t) :=
        (recSigma_nonneg_iff hH (by grind)).mpr (by grind)
      grind
    rw [heff]; grind
  · have heff : effFit a c H (recSigma a c H (b + t))
        = b + t := by
      apply effFit_recSigma (by grind)
      have hnn : (0:Rat) ≤ recSigma a c H (b + t) :=
        (recSigma_nonneg_iff hH (by grind)).mpr (by grind)
      grind
    rw [heff]; grind

theorem mix_avg_near_eff {H sigma lam a c u0 v0 eps : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hca : c < a) (huv : v0 < u0)
    (hP : 0 < H * u0 + sigma * v0) (he : 0 < eps) :
    ∃ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma < eps ∧
      0 ≤ avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma := by
  obtain ⟨K, hK⟩ : ∃ K : Rat, K = H * sigma * (a - c)
      / ((H + sigma) * (H * u0 + sigma * v0)) * (u0 - v0) :=
    ⟨_, rfl⟩
  have hK0 : (0:Rat) < K := by
    rw [hK]
    apply Rat.mul_pos _ (by grind)
    exact div_pos_of_pos
      (Rat.mul_pos (Rat.mul_pos hH hs) (by grind))
      (Rat.mul_pos (by grind) hP)
  obtain ⟨n, hn⟩ := pow_lt_eps (show (0:Rat) ≤ 1 - lam
      by grind) (by grind)
    (show (0:Rat) < eps / K from div_pos_of_pos he hK0)
  have hdev : ∀ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma = K * (1 - lam) ^ n := by
    intro n
    rw [mix_avg_closed (by grind) (by grind) n, hK]
    grind
  refine ⟨n, ?_, ?_⟩
  · rw [hdev n]
    have hmul : (1 - lam) ^ n * K < eps := by
      have h2 := Rat.mul_lt_mul_of_pos_right hn hK0
      have e : eps / K * K = eps := by grind
      grind
    grind
  · rw [hdev n]
    have hpow : (0:Rat) ≤ (1 - lam) ^ n :=
      pow_nonneg (by grind) n
    exact Rat.mul_nonneg (by grind : (0:Rat) ≤ K) hpow

theorem losing_share_below_eps {a b c H sigma x0 eps : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hlose : effFit a c H sigma < b) (he : 0 < eps) :
    ∃ n : Nat, shareAt (effFit a c H sigma) b x0 n < eps := by
  have heff : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have hq0 : (0:Rat) ≤ effFit a c H sigma / b :=
    div_nonneg_of_nonneg (by grind) (by grind)
  have hq1 : effFit a c H sigma / b < 1 := by
    rw [div_lt_iff_of_pos hb]; grind
  have hratio : (0:Rat) < shareRatio x0 := by
    unfold shareRatio
    exact div_pos_of_pos hx0 (by grind)
  obtain ⟨n, hn⟩ := pow_lt_eps hq0 hq1
    (show (0:Rat) < eps / shareRatio x0 from
      div_pos_of_pos he hratio)
  refine ⟨n, ?_⟩
  have hdecay := losing_share_decay heff hb (by grind) hx1 n
  have hmul : shareRatio x0 * (effFit a c H sigma / b) ^ n
      < eps := by
    have h2 := Rat.mul_lt_mul_of_pos_left hn hratio
    have e : shareRatio x0 * (eps / shareRatio x0) = eps := by
      grind
    grind
  grind

theorem rival_share_below_eps {a b c H sigma x0 eps : Rat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hwin : b < effFit a c H sigma) (he : 0 < eps) :
    ∃ n : Nat,
      1 - shareAt (effFit a c H sigma) b x0 n < eps := by
  have heff : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have hq0 : (0:Rat) ≤ b / effFit a c H sigma :=
    div_nonneg_of_nonneg (by grind) (by grind)
  have hq1 : b / effFit a c H sigma < 1 := by
    rw [div_lt_iff_of_pos heff]; grind
  have hcoef : (0:Rat) < (1 - x0) / x0 :=
    div_pos_of_pos (by grind) hx0
  obtain ⟨n, hn⟩ := pow_lt_eps hq0 hq1
    (show (0:Rat) < eps / ((1 - x0) / x0) from
      div_pos_of_pos he hcoef)
  refine ⟨n, ?_⟩
  have hdecay := rival_share_decay heff hb hx0 (by grind) n
  have hmul : (1 - x0) / x0 * (b / effFit a c H sigma) ^ n
      < eps := by
    have h2 := Rat.mul_lt_mul_of_pos_left hn hcoef
    have e : (1 - x0) / x0 * (eps / ((1 - x0) / x0)) = eps := by
      grind
    grind
  grind

/-! ## Main declarations -/

theorem tolerance_attainment :
    ∀ {a b c H sigma lam u0 v0 x0 eps : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    (_huv : v0 < u0) (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1) (_he : 0 < eps),
    (∃ w, 0 ≤ w ∧ effFit a c H w < c + eps) ∧
    (∃ w, 0 < w ∧ a - eps < effFit a c H w) ∧
    (∃ w, 0 ≤ w ∧ w < critSigma a b c H ∧
      b < effFit a c H w ∧ effFit a c H w < b + eps) ∧
    (∃ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma < eps ∧
      0 ≤ avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma) ∧
    (effFit a c H sigma < b → ∃ n : Nat,
      shareAt (effFit a c H sigma) b x0 n < eps) ∧
    (b < effFit a c H sigma → ∃ n : Nat,
      1 - shareAt (effFit a c H sigma) b x0 n < eps) := by
  intro a b c H sigma lam u0 v0 x0 eps ha hb hc hcb hab hH
    hs hlam0 hlam1 huv hP hx0 hx1 he
  exact ⟨effFit_near_interface (by grind) hH he,
    effFit_near_sharp (by grind) hH he,
    effFit_near_rival_below_crit hcb hab hH he,
    mix_avg_near_eff hH hs hlam0 hlam1 (by grind) huv hP he,
    fun hlose => losing_share_below_eps ha hb hc hH
      (by grind) hx0 hx1 hlose he,
    fun hwin => rival_share_below_eps ha hb hc hH
      (by grind) hx0 hx1 hwin he⟩

theorem finite_arrival_obstruction :
    ∀ {a b c H sigma lam u0 v0 x0 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam < 1)
    (_huv : v0 < u0) (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n ≠ 0) ∧
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n ≠ 1) ∧
    (∀ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        ≠ effFit a c H sigma) ∧
    c < effFit a c H sigma ∧
    (effFit a c H sigma = a ↔ sigma = 0) ∧
    (balanceShare a b c H sigma = sharpBalance a b
      ↔ sigma = 0) ∧
    (effFit a c H sigma = b ↔ sigma = critSigma a b c H) ∧
    (fitRatio a b c H sigma = 1
      ↔ sigma = critSigma a b c H) ∧
    (balanceShare a b c H sigma = 1 / 2
      ↔ sigma = critSigma a b c H) := by
  intro a b c H sigma lam u0 v0 x0 ha hb hc hcb hab hH hs
    hlam0 hlam1 huv hP hx0 hx1
  have heff : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH (by grind)
  refine ⟨fun n => by
      have := shareAt_pos heff hb hx0 (by grind) n; grind,
    fun n => by
      have := shareAt_lt_one heff hb (by grind) hx1 n; grind,
    fun n => ?_,
    effFit_gt_interface (by grind) hH (by grind), ?_, ?_,
    eff_eq_rival_iff hcb hH (by grind),
    ratio_eq_one_iff hb hcb hH (by grind),
    balance_eq_half_iff ha hb hc hcb hH (by grind)⟩
  · rw [mix_avg_closed (by grind) (by grind) n]
    intro hcon
    have hK : (0:Rat) < H * sigma * (a - c)
        / ((H + sigma) * (H * u0 + sigma * v0)) :=
      div_pos_of_pos
        (Rat.mul_pos (Rat.mul_pos hH hs) (by grind))
        (Rat.mul_pos (by grind) hP)
    have hpow : (0:Rat) < (1 - lam) ^ n :=
      pow_pos_of_pos (by grind) n
    have hprod : (0:Rat) < H * sigma * (a - c)
          / ((H + sigma) * (H * u0 + sigma * v0))
        * ((1 - lam) ^ n * (u0 - v0)) :=
      Rat.mul_pos hK (Rat.mul_pos hpow (by grind))
    grind
  · constructor <;> intro h
    · apply Classical.byContradiction; intro hcon
      have hlt := effFit_lt_sharp (by grind : c < a) hH
        (show (0:Rat) < sigma by grind)
      grind
    · rw [h]; exact effFit_zero_width a c H (by grind)
  · constructor <;> intro h
    · apply Classical.byContradiction; intro hcon
      have hlt : balanceShare a b c H sigma
          < balanceShare a b c H 0 :=
        balance_antitone ha hb hc (by grind) hH (by grind)
          (show (0:Rat) < sigma by grind)
      rw [balance_zero_width (by grind)] at hlt
      grind
    · rw [h]; exact balance_zero_width (by grind)

theorem driven_attainment :
    ∀ {a b c H r q p m : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hr1 : c < r) (_hr2 : r ≤ a)
    (_hq1 : c / b < q) (_hq2 : q ≤ a / b)
    (_hp1 : c / (c + b) < p) (_hp2 : p ≤ sharpBalance a b),
    (∃ sigma, 0 ≤ sigma ∧ effFit a c H sigma = r ∧
      ∀ s, 0 ≤ s → effFit a c H s = r → s = sigma) ∧
    (∃ sigma, 0 ≤ sigma ∧ fitRatio a b c H sigma = q ∧
      ∀ s, 0 ≤ s → fitRatio a b c H s = q → s = sigma) ∧
    (∃ sigma, 0 ≤ sigma ∧ balanceShare a b c H sigma = p ∧
      ∀ s, 0 ≤ s → balanceShare a b c H s = p → s = sigma) ∧
    (∃ sigma, widthMargin a b c H sigma = m ∧
      ∀ s, widthMargin a b c H s = m → s = sigma) ∧
    (m ≤ critSigma a b c H →
      ∃ sigma, 0 ≤ sigma ∧ widthMargin a b c H sigma = m) := by
  intro a b c H r q p m ha hb hc hcb hab hH hr1 hr2 hq1 hq2
    hp1 hp2
  have hqpos : (0:Rat) < q := by
    have h1 : (0:Rat) ≤ c / b :=
      div_nonneg_of_nonneg hc (by grind)
    grind
  have hppos : (0:Rat) < p := by
    have h1 : (0:Rat) ≤ c / (c + b) :=
      div_nonneg_of_nonneg hc (by grind)
    grind
  have hp1' : p < 1 := by
    have hsharp : sharpBalance a b < 1 := by
      unfold sharpBalance
      rw [div_lt_iff_of_pos (by grind : (0:Rat) < a + b)]
      grind
    grind
  have hq1b : c < b * q := by
    have h1 := hq1
    rw [div_lt_iff_of_pos hb] at h1; grind
  have hq2b : b * q ≤ a := by
    have h1 := hq2
    rw [le_div_iff_of_pos hb] at h1; grind
  have hp2b : p * (a + b) ≤ a := by
    have h1 := hp2
    unfold sharpBalance at h1
    rw [le_div_iff_of_pos (by grind : (0:Rat) < a + b)] at h1
    grind
  have hdenp : (0:Rat) < b * p - c * (1 - p) := by
    have h1 : c / (c + b) < p := hp1
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < c + b)] at h1
    grind
  refine ⟨⟨recSigma a c H r,
      (recSigma_nonneg_iff hH hr1).mpr hr2,
      effFit_recSigma (by grind) (by
        have hnn : (0:Rat) ≤ recSigma a c H r :=
          (recSigma_nonneg_iff hH hr1).mpr hr2
        grind), ?_⟩,
    ⟨recSigmaRatio a b c H q, ?_,
      fitRatio_recSigmaRatio (by grind) (by grind) (by
        have hnn : (0:Rat) ≤ recSigmaRatio a b c H q := by
          unfold recSigmaRatio
          apply div_nonneg_of_nonneg _ (by grind)
          apply Rat.mul_nonneg (by grind) (by grind)
        grind), ?_⟩,
    ⟨recSigmaBalance a b c H p, ?_,
      balance_recSigmaBalance (by grind) (by grind)
        (by grind) (by grind) (by
        have hnn : (0:Rat) ≤ recSigmaBalance a b c H p := by
          unfold recSigmaBalance
          apply div_nonneg_of_nonneg _ (by grind)
          apply Rat.mul_nonneg (by grind) (by grind)
        grind), ?_⟩,
    ⟨critSigma a b c H - m, by unfold widthMargin; grind,
      ?_⟩,
    fun hm => ⟨critSigma a b c H - m, by grind, by
      unfold widthMargin; grind⟩⟩
  · intro s hs hseq
    have e : recSigma a c H (effFit a c H s) = s :=
      recSigma_effFit (by grind) (by grind) (by grind)
    rw [hseq] at e; exact e.symm
  · unfold recSigmaRatio
    apply div_nonneg_of_nonneg _ (by grind)
    apply Rat.mul_nonneg (by grind) (by grind)
  · intro s hs hseq
    have e : recSigmaRatio a b c H (fitRatio a b c H s)
        = s :=
      recSigmaRatio_fitRatio ha hb hc (by grind) hH hs
    rw [hseq] at e; exact e.symm
  · unfold recSigmaBalance
    apply div_nonneg_of_nonneg _ (by grind)
    apply Rat.mul_nonneg (by grind) (by grind)
  · intro s hs hseq
    have e : recSigmaBalance a b c H
        (balanceShare a b c H s) = s :=
      recSigmaBalance_balance ha hb hc (by grind) hH hs
    rw [hseq] at e; exact e.symm
  · intro s hseq
    unfold widthMargin at hseq; grind
