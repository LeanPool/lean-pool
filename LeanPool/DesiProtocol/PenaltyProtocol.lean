/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DesiProtocol.Basic

/-!
# Penalty selection protocol

Candidate model only. Claims only what is proved here.

A penalized comparison, score plus penalty per extra parameter,
decides something only if the penalty was selected before the
gain was seen. This module proves why: for any positive gain
there is a nonnegative penalty under which the larger model wins
and a nonnegative penalty under which it loses, so a penalty
chosen after seeing the gain can manufacture either verdict and
the comparison is vacuous. The protocol fix is to register the
penalty, or a penalty interval, in advance. Over a registered
interval the verdict is robust only outside an abstention zone
whose width in gain units is exactly the interval width times
the extra parameter count; inside the zone the protocol abstains
rather than letting the penalty choice decide.

This is deliberately not the numeric penalty threshold of the
declared fit, which is `DesiOscillation`'s result and is not
restated here. What is proved here is the selection protocol
that any such threshold needs in order to mean anything.

Declared inputs are chosen-fit and flagged: extra parameters are
counted, not derived. Sources: DESI DR2, arXiv:2503.14738 and
arXiv:2503.14739; Planck 2018, arXiv:1807.06209; Joseph Bolle,
DESI prediction note, https://doi.org/10.5281/zenodo.24614099
(CC BY), main paper https://doi.org/10.5281/zenodo.24525538
(CC BY); this code is Apache-2.0. Greg D. Partin's C19 work is
distinct context; no C19 result is used here.
-/

namespace LeanPool.DesiProtocol

public section

/-- Penalized score: raw score plus penalty per parameter.
Lower is better. The penalty is a protocol choice, not a fit
output. -/
@[expose] def penalizedScore (score penalty : Rat)
    (params : Nat) : Rat :=
  score + penalty * params

theorem penalizedScore_zero_penalty (score : Rat) (params : Nat) :
    penalizedScore score 0 params = score := by
  unfold penalizedScore; simp

theorem penalizedScore_zero_params (score penalty : Rat) :
    penalizedScore score penalty 0 = score := by
  unfold penalizedScore; simp

theorem penalizedScore_mono_penalty {score p p' : Rat}
    {params : Nat} (h : p ≤ p') :
    penalizedScore score p params
      ≤ penalizedScore score p' params := by
  unfold penalizedScore
  have hparams : (0 : Rat) ≤ params := by exact_mod_cast Nat.zero_le _
  have := Rat.mul_le_mul_of_nonneg_right h hparams
  linarith

theorem penalizedScore_mono_params {score penalty : Rat}
    {a b : Nat} (hp : 0 ≤ penalty) (h : a ≤ b) :
    penalizedScore score penalty a
      ≤ penalizedScore score penalty b := by
  unfold penalizedScore
  have hab : (a : Rat) ≤ b := by exact_mod_cast h
  have := Rat.mul_le_mul_of_nonneg_left hab hp
  linarith

/-- The larger model wins the penalized comparison iff its raw
gain exceeds penalty times the extra parameter count. `gain` is
the raw score improvement, `extra` the added parameters. -/
@[expose] def penaltyWin (gain penalty : Rat) (extra : Nat) :
    Prop :=
  penalty * extra < gain

theorem penaltyWin_iff {scoreBig scoreSmall penalty : Rat}
    {paramsBig paramsSmall : Nat}
    (hparams : paramsSmall ≤ paramsBig) :
    penalizedScore scoreBig penalty paramsBig
        < penalizedScore scoreSmall penalty paramsSmall
      ↔ penaltyWin (scoreSmall - scoreBig) penalty
          (paramsBig - paramsSmall) := by
  unfold penalizedScore penaltyWin
  have hcast : ((paramsBig - paramsSmall : Nat) : Rat)
      = paramsBig - paramsSmall := by
    rw [Nat.cast_sub hparams]
  rw [hcast]
  constructor <;> intro h <;> linarith [h]

theorem penaltyWin_mono_gain {gain gain' penalty : Rat}
    {extra : Nat} (h : gain ≤ gain')
    (hw : penaltyWin gain penalty extra) :
    penaltyWin gain' penalty extra := by
  unfold penaltyWin at hw ⊢; linarith

theorem penaltyWin_antimono_penalty {gain p p' : Rat}
    {extra : Nat} (h : p' ≤ p) (hextra : 0 ≤ (extra : Rat))
    (hw : penaltyWin gain p extra) :
    penaltyWin gain p' extra := by
  unfold penaltyWin at hw ⊢
  have := Rat.mul_le_mul_of_nonneg_right h hextra
  linarith

/-- MAIN. Post-hoc penalty vacuity: for any positive gain and
any positive extra parameter count, some nonnegative penalty
makes the larger model win and some nonnegative penalty makes
it lose. A penalty selected after seeing the gain therefore
decides nothing; the selection must be registered in advance. -/
theorem posthoc_penalty_vacuity {gain : Rat} {extra : Nat}
    (hgain : 0 < gain) (hextra : 0 < extra) :
    (∃ penalty : Rat, 0 ≤ penalty ∧ penaltyWin gain penalty extra)
      ∧ (∃ penalty : Rat, 0 ≤ penalty
          ∧ ¬ penaltyWin gain penalty extra) := by
  constructor
  · exact ⟨0, le_refl 0, by
      unfold penaltyWin; simp; exact hgain⟩
  · refine ⟨gain / extra + 1, ?_, ?_⟩
    · have he : (0 : Rat) < extra := by exact_mod_cast hextra
      have : 0 ≤ gain / extra := by positivity
      linarith
    · unfold penaltyWin
      have he : (0 : Rat) < extra := by exact_mod_cast hextra
      have hmul : (gain / extra + 1) * extra = gain + extra := by
        field_simp
      rw [hmul]
      intro hlt; linarith

/-- A data-dependent penalty selector can force a win at every
positive gain, and another can force a loss at every gain: the
selector, not the data, is doing the deciding. -/
theorem penalty_selector_forces_win {extra : Nat} :
    ∃ selector : Rat → Rat, ∀ gain : Rat, 0 < gain
      → penaltyWin gain (selector gain) extra :=
  ⟨fun _ => 0, fun gain hgain => by
    unfold penaltyWin; simp; exact hgain⟩

theorem penalty_selector_forces_loss {extra : Nat}
    (hextra : 0 < extra) :
    ∃ selector : Rat → Rat, ∀ gain : Rat,
      ¬ penaltyWin gain (selector gain) extra := by
  refine ⟨fun gain => gain / extra + 1, fun gain => ?_⟩
  unfold penaltyWin
  have he : (0 : Rat) < extra := by exact_mod_cast hextra
  have hmul : (gain / extra + 1) * extra = gain + extra := by
    field_simp
  rw [hmul]
  intro hlt; linarith

/-- The exact boundary penalty: at penalty `gain / extra` the
comparison ties, it does not win. Thresholds quoted without
their strictness are protocol errors. -/
theorem penalty_boundary_ties {gain : Rat} {extra : Nat}
    (hextra : 0 < extra) :
    ¬ penaltyWin gain (gain / extra) extra
      ∧ (gain / extra) * extra = gain := by
  have he : (0 : Rat) < extra := by exact_mod_cast hextra
  constructor
  · unfold penaltyWin
    rw [div_mul_cancel₀ gain (ne_of_gt he)]
    exact lt_irrefl gain
  · exact div_mul_cancel₀ gain (ne_of_gt he)

/-- Robust win over a registered penalty interval: the larger
model wins at every penalty in `[lo, hi]` iff it wins at `hi`.
Unanimity is an endpoint check. -/
theorem penalty_interval_robust_win {gain lo hi : Rat}
    {extra : Nat} (hextra : 0 ≤ (extra : Rat)) (hle : lo ≤ hi) :
    (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
        → penaltyWin gain penalty extra)
      ↔ penaltyWin gain hi extra := by
  constructor
  · intro h; exact h hi hle (le_refl hi)
  · intro h penalty _ hle'
    exact penaltyWin_antimono_penalty hle' hextra h

/-- Robust loss over a registered interval: the larger model
loses at every penalty in `[lo, hi]` iff it loses at `lo`. -/
theorem penalty_interval_robust_loss {gain lo hi : Rat}
    {extra : Nat} (hextra : 0 ≤ (extra : Rat)) (hle : lo ≤ hi) :
    (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
        → ¬ penaltyWin gain penalty extra)
      ↔ ¬ penaltyWin gain lo extra := by
  constructor
  · intro h; exact h lo (le_refl lo) hle
  · intro h penalty hge _ hw
    exact h (penaltyWin_antimono_penalty hge hextra hw)

/-- MAIN. The penalty-interval abstention zone: over a
registered interval `[lo, hi]`, gains in `(lo * extra,
hi * extra]` are decided by the penalty choice, not the data,
so the protocol abstains there. The zone width in gain units is
exactly `(hi - lo) * extra`: registering a wider interval buys
honesty at a exactly computable price. -/
theorem penalty_interval_abstain_zone {gain lo hi : Rat}
    {extra : Nat} (hextra : 0 ≤ (extra : Rat)) (hle : lo ≤ hi) :
    (¬ (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
          → penaltyWin gain penalty extra)
      ∧ ¬ (∀ penalty : Rat, lo ≤ penalty → penalty ≤ hi
          → ¬ penaltyWin gain penalty extra))
      ↔ lo * extra < gain ∧ gain ≤ hi * extra := by
  rw [penalty_interval_robust_win hextra hle,
    penalty_interval_robust_loss hextra hle]
  unfold penaltyWin
  constructor
  · intro h
    obtain ⟨hnotwin, hnotlose⟩ := h
    push Not at hnotwin hnotlose
    exact ⟨hnotlose, hnotwin⟩
  · intro h
    obtain ⟨hlo, hhi⟩ := h
    constructor
    · push Not; exact hhi
    · push Not; exact hlo

theorem penalty_zone_width (lo hi : Rat) (extra : Nat) :
    hi * extra - lo * extra = (hi - lo) * extra := by ring

/-- Concrete registered interval `[1, 2]` with three extra
parameters: the abstention zone in gain units is `(3, 6]`, width
three. A gain inside it must be reported as undecided under
this protocol, whichever endpoint a reader prefers. -/
theorem penalty_zone_one_to_two :
    (3 : Rat) < 9 / 2 ∧ 9 / 2 ≤ 6
      ∧ (2 : Rat) * 3 - 1 * 3 = 3
      ∧ ¬ penaltyWin (9 / 2) 2 3
      ∧ penaltyWin (9 / 2) 1 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · unfold penaltyWin; norm_num
  · unfold penaltyWin; norm_num

/-- Registering a single penalty is the zero-width case: the
abstention zone collapses and every gain is decided. Certainty
is available, but only by committing in advance. -/
theorem penalty_single_point_decides {gain penalty : Rat}
    {extra : Nat} :
    penaltyWin gain penalty extra
      ∨ ¬ penaltyWin gain penalty extra :=
  Classical.em _

/-- Penalty registered after the gain is seen is post-hoc by
time order alone, whatever its value. -/
theorem penalty_chosen_late_not_preregistered
    {penaltyTime gainTime : Nat} (h : gainTime ≤ penaltyTime) :
    ¬ pinnedBefore penaltyTime gainTime :=
  not_pinnedBefore_of_le h

/-- The penalty gate passes only when selection was registered
in advance and the gain lies outside the abstention zone. -/
theorem penalty_gate_pass_requires_all
    {registered outsideZone : Gate}
    (h : decisionOf [registered, outsideZone] = .accept) :
    registered = .pass ∧ outsideZone = .pass := by
  have hall := decisionOf_accept_iff.mp h
  exact ⟨hall registered (by simp), hall outsideZone (by simp)⟩

end

end LeanPool.DesiProtocol
