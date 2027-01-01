/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Meter.Dial
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Net
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Dice.Slide
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Dice.Path
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # The game and rails of a sweep configuration -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

open scoped Classical in
/-- Sweep configuration. Card speeds are `alpha`, activation probabilities
`2 * alpha * radius`. `stop` bounds the desired output; `wall i` bounds a
target; `bias i` is a cutoff used for forcing. -/
structure Sweep (k : Setup z) (I : Deck) where
  /-- The slot assigned to each index of the sweep. -/
  s : I → Slot
  /-- The map assigning to each index its group representative. -/
  group : I → I
  /-- The Boolean side of each index, distinguishing the two members of a group. -/
  side : I → Bool
  pair {i j} : group i = group j → side i = side j → i = j
  apart {i j} : group i ≠ group j → (s i).Apart (s j)
  good (i : I) : (s i).Good k.g

  /-- The live span `A`, bounding `stop` and walls plus radii with margin. -/
  A : ℝˢ
  /-- The live bound `stop` on the desired output, aligned to mesh `η`. -/
  stop : ℝˢ
  /-- The positive tiny mesh width `η` to which the sweep parameters are aligned. -/
  η : ℝˢ
  /-- The live bound on the target for each index. -/
  wall : I → ℝˢ
  /-- The live radius for each index. -/
  radius : I → ℝˢ
  fine : 0 < η ∧ k.g.Tiny η ∧ k.f.Mod η⁻¹
  span_ok : k.Live A
  stop_ok : k.Live stop
  wall_ok (i) : k.Live (wall i)
  radius_ok (i) : k.Live (radius i)
  room : stop + 2 ≤ A
  cover (i) : wall i + radius i + 2 ≤ A
  aligned : Mark η A
  stop_mark : Mark η stop
  wall_mark (i) : Mark η (wall i)
  radius_mark (i) : Mark η (radius i)

  /-- The live tilt parameter `kappa` of the sweep. -/
  kappa : ℝˢ
  /-- The live speed at each index, with `2 * alpha i * radius i` at most one third. -/
  alpha : I → ℝˢ
  tilt_ok : k.Live kappa
  speed_ok (i) : k.Live (alpha i)
  limit (i) : 2 * alpha i * radius i ≤ 1/3

  /-- The forcing cutoff at each index, aligned to `η` and bounded by the radius. -/
  bias : I → ℝˢ
  bias_mark (i) : Mark η (bias i)
  bias_bound (i) : |bias i| ≤ radius i
  trigger (i) : bias i = -(radius i) ∨ bias i + wall i ≤ stop
  force : 0 ≤ ∑ i, alpha i * (s i).nu * bias i

open scoped Classical in
/-- Uniform trial. -/
def Trial.uniform (D : NSA.Obj.{0}) [z.G.Small D] [Nonempty D]
    (sm : k.W.Small D) : Trial k :=
  letI := z.G.small_hFinite D
  { D
    dist := HDist.unif D
    robust := by
      let := sm
      have p := z.G.small_card_pos D
      refine ⟨_,p.le, (by xrtrop only [k.W.small_mod D]), fun f l h x => ?_⟩
      rw [rexpect_unif l, mul_div_cancel₀ _ p.ne']
      exact Scale.single_le_sum l h x }

open scoped Classical in
theorem Trial.uniform_avg (D : NSA.Obj.{0}) [z.G.Small D] [Nonempty D]
    (sm : k.W.Small D) (f : D → z.G.R) (l : Legal f := by legal) :
    (Trial.uniform D sm).avg f = Scale.sum f / z.G.res (hcard D) :=
  letI := z.G.small_hFinite D
  rexpect_unif (f := f) l

namespace Sweep

variable (q : Sweep k I)

open scoped Classical in
theorem good_f (i) : (q.s i).Good k.f := by xtrop only [q.good i]

open scoped Classical in
/-- The bank whose slots are those of the sweep, with their goodness. -/
def bank : Bank k I := ⟨q.s,q.good_f⟩

open scoped Classical in
/-- Finer step, for sliding. -/
def dt := q.η / hnceil (k.W.v ^ 2)

open scoped Classical in
theorem dt_ok :
    0 < q.dt ∧ k.g.Tiny q.dt ∧ k.W.Mod q.dt⁻¹ ∧ k.f.Tiny (q.dt * k.W.v) := by
  unfold dt; xtrop +cash only [q.fine]

open scoped Classical in
theorem refines : Mark q.dt q.η :=
  ⟨hnceil (k.W.v ^ 2),0,by unfold dt; xtrop +cash⟩

open scoped Classical in
/-- The rail of step `η` on the span `r`, built from a mark `m`. -/
def rail {r} (m : Mark q.η r) (h : k.Live r) : Rail z.G r q.η :=
  Rail.make m q.fine.1 h.1 (by xtrop only [h]) (by xtrop only [q.fine])

open scoped Classical in
/-- The rail of step `dt` on the span `r`, built from a mark of `η`. -/
def finer {r} (m : Mark q.η r) (h : k.Live r) : Rail z.G r q.dt :=
  Rail.make (q.refines.trans m) q.dt_ok.1 h.1 (by xtrop only [h]) (by xtrop only [q.dt_ok])

open scoped Classical in
/-- The rail of the aligned span with step `η`. -/
def tape := q.rail q.aligned q.span_ok
open scoped Classical in
/-- The finer rail of the aligned span with step `dt`. -/
def ticks := q.finer q.aligned q.span_ok
open scoped Classical in
/-- The finer rail of the radius of `i` with step `dt`. -/
def roll (i) := q.finer (q.radius_mark i) (q.radius_ok i)

open scoped Classical in
/-- Currency units, in residue. -/
def ε := z.G.res q.dt
open scoped Classical in
/-- The residue of the weight `alpha i`. -/
def α (i) := z.G.res (q.alpha i)
open scoped Classical in
/-- The residue of `kappa`. -/
def κ := z.G.res q.kappa
open scoped Classical in
/-- The residue of the radius of `i`. -/
def r (i) := z.G.res (q.radius i)
open scoped Classical in
/-- The probability `2 * α i * r i`. -/
def p (i) := 2 * q.α i * q.r i

open scoped Classical in
/-- The uniform trial over the cells of the roll of `i`. -/
def offset (i : I) : Trial k :=
  Trial.uniform (q.roll i).grid.cell
    ((q.roll i).small_cell (by xtrop only [q.radius_ok i]) q.dt_ok.2.2.1)

open scoped Classical in
/-- The game built from the bank, groups, sides, offset trials and probabilities of the sweep. -/
def game : Game k I where
  b := q.bank
  group := q.group
  side := q.side
  pair := q.pair
  apart := q.apart
  off := q.offset
  p := q.p
  ok i := by
    unfold p α r
    constructor <;> xrtrop only [q.speed_ok i,q.radius_ok i,q.limit i]

open scoped Classical in
theorem ε_ok :
    0 < q.ε ∧ k.g.Tiny q.ε ∧ k.W.Mod q.ε.val⁻¹ ∧ k.f.Tiny (q.ε.val * k.W.v) := by
  unfold ε; xrtrop only [q.dt_ok]

open scoped Classical in
/-- Unit at g, residue of numeric input. -/
@[trop_unfold]
def UnitOf (k : Setup z) (x : z.G.R) (u : ℝˢ) :=
  k.Live u ∧ x.val =ₐ[z.G.v] u

open scoped Classical in
theorem κ_ok : UnitOf k q.κ q.kappa := by
  unfold κ; xrtrop only [q.tilt_ok]

open scoped Classical in
theorem α_ok (i) : UnitOf k (q.α i) (q.alpha i) := by
  unfold α; xrtrop only [q.speed_ok i]

open scoped Classical in
theorem r_ok (i) : UnitOf k (q.r i) (q.radius i) := by
  unfold r; xrtrop only [q.radius_ok i]

open scoped Classical in
theorem p_ok (i) : UnitOf k (q.p i) (2 * q.alpha i * q.radius i) := by
  unfold p; xrtrop only [q.r_ok i,q.α_ok i]

open scoped Classical in
/-- The residue of the `mu` of slot `i`. -/
def μ (i) := z.G.res (q.s i).mu
open scoped Classical in
/-- The residue of the `nu` of slot `i`. -/
def ν (i) := z.G.res (q.s i).nu

open scoped Classical in
theorem μ_ok (i) : UnitOf k (q.μ i) (q.s i).mu := by
  unfold μ; xrtrop only [q.good i]

open scoped Classical in
theorem ν_ok (i) : UnitOf k (q.ν i) (q.s i).nu := by
  unfold ν; xrtrop only [q.good i]

open scoped Classical in
/-- The speeds of the game, with `κ` and `α` taken from the sweep. -/
def speeds : q.game.Speeds where
  κ := q.κ
  pos := by xrtrop only [q.κ_ok]
  small := by xrtrop only [q.κ_ok]
  live := by xrtrop only [q.κ_ok]
  α := q.α
  move i := by xrtrop only [q.α_ok i]

open scoped Classical in
@[legal] theorem legal_s : Legal q.s := legal_all _
open scoped Classical in
@[legal] theorem legal_group : Legal q.group := legal_all _
open scoped Classical in
@[legal] theorem legal_wall : Legal q.wall := legal_all _
open scoped Classical in
@[legal] theorem legal_radius : Legal q.radius := legal_all _
open scoped Classical in
@[legal] theorem legal_alpha : Legal q.alpha := legal_all _
open scoped Classical in
@[legal] theorem legal_bias : Legal q.bias := legal_all _
open scoped Classical in
@[legal] theorem legal_α : Legal q.α := legal_all _
open scoped Classical in
@[legal] theorem legal_r : Legal q.r := legal_all _
open scoped Classical in
@[legal] theorem legal_p : Legal q.p := legal_all _
open scoped Classical in
@[legal] theorem legal_μ : Legal q.μ := legal_all _
open scoped Classical in
@[legal] theorem legal_ν : Legal q.ν := legal_all _

open scoped Classical in
/-- Center tilt. -/
def H := q.game.total / 2

open scoped Classical in
theorem H_sum : q.H = (∑ i, q.p i * q.ν i) / 2 := rfl

open scoped Classical in
theorem H_ok : 0 ≤ q.H ∧ k.g.Mod q.H := by
  refine ⟨div_nonneg q.game.total_ok.1 (by cash), ?_⟩
  rw [H_sum]; vfocus_sum
  intro i; xrtrop only [q.p_ok i,q.ν_ok i]

open scoped Classical in
/-- Clock as residue; truncated outside sweep. -/
def clock (t : ℝˢ) := z.G.res (min (2*q.A) (max (-2*q.A) t))

open scoped Classical in
@[legal] theorem legal_clock : Legal q.clock :=
  Scale.legal_res_of_mod (by legal) (fun _ => by xtrop only [q.span_ok])

open scoped Classical in
/-- The quantity `H - κ * clock t`. -/
def tilt (t) := q.H - q.κ * q.clock t

open scoped Classical in
@[legal] theorem legal_tilt : Legal q.tilt := by unfold tilt; legal

open scoped Classical in
theorem clock_bound (t) :
    |q.clock t| ≤ 2*z.G.res q.A ∧ k.g.Mod (q.clock t) := by
  unfold clock; xrtrop only [q.span_ok]

open scoped Classical in
theorem clock_eq {t} (h : |t| ≤ 2 * q.A) : q.clock t = z.G.res t := by
  unfold clock; xrtrop only [q.span_ok,h]

open scoped Classical in
theorem clock_approx {t} (h : |t| ≤ 2 * q.A) : q.clock t =ₐ[z.G.v] t := by
  rw [q.clock_eq h]; xrtrop only [h,q.span_ok]

open scoped Classical in
theorem clock_mono : Monotone q.clock := fun _ _ le => by
  unfold clock; xrtrop only [q.span_ok,le]

open scoped Classical in
theorem tilt_anti : Antitone q.tilt := fun _ _ le =>
  sub_le_sub_left (mul_le_mul_of_nonneg_left (q.clock_mono le) q.speeds.pos.le) _

open scoped Classical in
theorem tilt_width (t) : |q.tilt t - q.H| ≤ 2 * q.κ * z.G.res q.A := by
  unfold tilt; xrtrop only [q.clock_bound t,q.κ_ok]

open scoped Classical in
theorem tilt_mod (t) : k.g.Mod (q.tilt t) := by
  unfold tilt; xrtrop only [q.H_ok,q.clock_bound t,q.κ_ok]

open scoped Classical in
theorem tilt_f (t) : k.f.Mod (q.tilt t) := by xrtrop only [q.tilt_mod t]

open scoped Classical in
theorem tilt_step {t} (h : Rail.In q.A t) :
    q.tilt t - q.tilt (t+q.dt) = q.ε * q.κ := by
  unfold tilt ε
  rw [q.clock_eq (by xtrop only [h]),
      q.clock_eq (by xtrop only [h,q.span_ok,q.dt_ok])]
  xrtrop only [h,q.span_ok,q.dt_ok]

open scoped Classical in
/-- Output regularity bound. -/
def cap := (2 * q.κ * z.G.res q.A + 3*q.H).val

open scoped Classical in
theorem cap_ok : 0 ≤ q.cap ∧ k.f.Mod q.cap := by
  unfold cap; xrtrop only [q.span_ok,q.κ_ok,q.H_ok]

open scoped Classical in
theorem regular
    {g t Z} (w : q.game.Win g (q.tilt t) Z) : k.Regular q.cap Z := by
  refine (w.regular (q.tilt_f t)).mono ?_ q.cap_ok.2
  unfold cap; xrtrop only [q.tilt_width t,q.H_ok,show q.H = q.game.total/2 from rfl]

end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
