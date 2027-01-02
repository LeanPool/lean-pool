/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rhythm
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.OuterMean
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Ticket
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.QRC

/-!
# Common raw quotes and volumes
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout
open OAI.NumberTheory.BSD.RADCOM.C02
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open scoped Classical in
/-- A real price for every rational card. -/
abbrev Cold (D : Decor τ) := ∀ {L : Layout τ}, Card ℚ D L → ℝ

open scoped Classical in
/-- For every rational card, the quotes of its image over `K` tend to the cold price. -/
def Spec.Common (s : Spec S) (cold : Cold D) : Prop :=
  ∀ {L : Layout τ} (g : Card ℚ D L),
    Tendsto (fun q => (D.quote q.2 (g.map (fun a => (a : K)))).unbotD 0)
      (s.u : Filter S.Pair) (𝓝 (cold g))

open scoped Classical in
/-- The cold price of the card at `H` minus `H * log` of the number of rows. -/
def QRC.raw (r : QRC D) (cold : Cold D) (H : ℝ) : ℝ :=
  cold (r.card ℚ H) - H * Real.log (Nat.card r.r)

open scoped Classical in
/-- The limit of the raw price as `H` tends to infinity. -/
def QRC.rawVol (r : QRC D) (cold : Cold D) : ℝ :=
  limUnder atTop (r.raw cold)

open scoped Classical in
/-- A tax for each layout and a value for each rational comparison card. -/
structure Book (D : Decor τ) where
  /-- The tax of each layout. -/
  tax : Layout τ → ℝ
  /-- The value of each rational comparison card. -/
  v : QRC D → ℝ

open scoped Classical in
/-- The value of the card plus the tax of its layout. -/
def Book.vol (b : Book D) (r : QRC D) := b.v r + b.tax r.L

open scoped Classical in
/-- The raw prices converge, their limits are dominated by book volumes, and equality holds on
contact cards. -/
structure Book.Sharp (b : Book D) (cold : Cold D) (c : Contact D) : Prop where
  tendsto_raw (r : QRC D) : Tendsto (r.raw cold) atTop (𝓝 (r.rawVol cold))
  dominates (r : QRC D) : r.rawVol cold ≤ b.vol r
  contact (t : τ) : (c.rc t).rawVol cold = b.vol (c.rc t)

open scoped Classical in
/-- The modified prices give this book of volumes. The `v` here is
the local valuation; `Book.vol` gives the volume with tax. -/
structure Ribbon.Matches (r : Ribbon s D) (b : Book D) : Prop where
  tax (J L) : (r.hand J).tax L = Money.cast s.u (b.tax L)
  v (x : QRC D) : ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 (b.v x)) ∧ ∀ J, 0 < J →
    (r.hand J).q J (origin K (fun _ => x.r)) (fun _ => x.box.toGen K) =
      ↑(Money.cast s.u (f J))

/-! ## Venue -/

open scoped Classical in
/-- The setup specification over the bound ultrafilter obtained by mixing `f a` along `u`. -/
def Spec.mix {A : Type*} (u : Ultrafilter A) (f : A → Spec S) : Spec S where
  u := u.bind (fun a => (f a).u)
  map := by
    ext q
    change (∀ᶠ a in u, q ∈ (f a).u.map Sigma.fst) ↔ q ∈ S.u
    simp only [Spec.map, eventually_const]

open scoped Classical in
/-- A chosen free ultrafilter on `ℕ`. -/
def far : Ultrafilter ℕ := Ultrafilter.of atTop

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν}

open scoped Classical in
/-- The rhythm whose samples are outer-mean fibres of the original samples over `far`. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.C02.Rhythm.outer (R : Rhythm ν) : Rhythm ν where
  Sample i v := OuterMean.Fiber (R.Sample i v) far
  mean i v := (OuterMean.exists_fatou far (fun _ => R.mean i v)).choose
  wt_pos := R.wt_pos
  rate := R.rate
  pos := R.pos
  fast := R.fast

open scoped Classical in
/-- A world fixes the coefficient field and inner filter. -/
structure World (I : Type 1) where
  /-- The coefficient field of the world. -/
  K : Type
  [field : Field K]
  [char : CharZero K]
  /-- The setup over the coefficient field. -/
  setup : Setup K I

open scoped Classical in
attribute [instance] World.field World.char

open scoped Classical in
/-- Worlds at each scale and place, setup specifications for each sample and a cold price. -/
structure Venue (R : Rhythm ν) (I : Type 1) (D : Decor τ) where
  /-- The world at each scale and place. -/
  w : ℕ → P → World I
  /-- The setup specification of each sample. -/
  spec : ∀ i v, R.Sample i v → Spec (w i v).setup
  /-- The cold price. -/
  cold : Cold D

open scoped Classical in
/-- Every specification of the venue is common with its cold price. -/
def Venue.Common (V : Venue R I D) : Prop :=
  ∀ i v j, (V.spec i v j).Common V.cold

open scoped Classical in
/-- The specification of an outer sample, mixing the inner specifications. -/
def Venue.outer (V : Venue R I D) (i : ℕ) (v : P) (j : R.outer.Sample i v) :
    Spec (V.w i v).setup :=
  Spec.mix j.val (fun p => V.spec i v p.2)

open scoped Classical in
/-- A ribbon for every outer specification. -/
def Venue.Towers (V : Venue R I D) :=
  ∀ i v j, Ribbon (V.outer i v j) D

variable {V : Venue R I D}

/-! ## Arithmetic patterns -/

open scoped Classical in
/-- The ticket over `K` of a rational comparison card at separation `H`. -/
def QRC.ticket (r : QRC D) (K : Type) [Field K] (I : Type 1) (H : ℝ) : Ticket D K I where
  L := r.L
  R := Rows.const I r.r
  H := H
  x := origin K _
  y := fun _ => r.box.toGen K

open scoped Classical in
/-- A price pattern: a fixed item with positive separation, or a move indexed by an edge and two
integers. -/
inductive Pattern (A E : Type 1)
  | fixed (a : A) (H : ℝ) (pos : 0 < H)
  | move (e : E) (t j : ℕ)

open scoped Classical in
/-- Schedule of comparisons. `budget i e` is the final cost for the
readout inequality on query `e` at scale change from i to i+1.
`penalty i e t j` is the cost for mixed comparison on this query
before taking the limit and before multiplying by the inverse temperature.
-/
structure Tour (V : Venue R I D) (A E : Type 1) where
  /-- The horizons used by the tour. -/
  clock : Clock
  /-- The rational comparison datum for each element of `A`. -/
  constRC : A → QRC D
  /-- The ride at each index and place for each element of `E`. -/
  ride : ∀ i v, E → Ride D (V.w i v).K I
  /-- The real budget for each natural index and element of `E`. -/
  budget : ℕ → E → ℝ
  /-- The real penalty for each index, element of `E` and pair of naturals. -/
  penalty : ℕ → E → ℕ → ℕ → ℝ

namespace Tour

variable {A E : Type 1} (T : Tour V A E)

open scoped Classical in
/-- The ticket of a pattern: the constant card for `fixed`, the ride ticket at the clock times for
`move`. -/
def ticket (long : Bool) (i : ℕ) (v : P) :
    Pattern A E → Ticket D (V.w i v).K I
  | .fixed a H _ => (T.constRC a).ticket _ I H
  | .move e t j => (T.ride i v e).ticket (T.clock.J j) (T.clock.horizon long t j)

open scoped Classical in
/-- The toll of a pattern: zero for fixed items, the tour penalty for moves. -/
def toll (i : ℕ) : Pattern A E → ℝ
  | .fixed .. => 0
  | .move e t j => T.penalty i e t j

open scoped Classical in
/-- The mixed ticket quantity `phi` of the pattern list at the beat `p`. -/
def phi (long : Bool) (a : ℝ) (l : List (Pattern A E)) (p : R.Beat) : ℝ :=
  Ticket.phi a (l.map (T.ticket long p.i p.v)) (V.spec p.i p.v p.j)

open scoped Classical in
/-- Readiness of a tour: constants cover all cards, rides have common layouts and uniform validity,
and penalties vanish suitably. -/
structure Ready [Fintype P] : Prop where
  covers (r : QRC D) :
    ∃ (b : QBox r.r (D.Let r.L)) (hb : b.Good), r.box ≤ b ∧ b ≤ r.box ∧
      ∃ a, T.constRC a = ⟨r.L, r.r, b, hb⟩
  same_layout (e : E) (i v i' v') : (T.ride i v e).L = (T.ride i' v' e).L
  valid (e : E) : ∃ b, 0 ≤ b ∧
    ∀ i v, (T.ride i v e).Valid (V.w i v).setup b
  pay (i : ℕ) (e : E) (t : ℕ) :
    Tendsto (fun j => T.clock.J j * T.penalty i e t j) atTop (𝓝 (T.budget i e))
  compare (a : ℝ) (ha : 0 < a) (l : List (Pattern A E)) (i v j) :
    T.phi true a l ⟨i+1,v,j⟩ ≤ R.avg i (T.phi false a l) + (l.map (T.toll i)).sum

/-! ## Readout -/

end Tour

open scoped Classical in
/-- A scale factor tending to `1` together with an additive correction. -/
structure Calibration where
  /-- The multiplicative factor at each `J`. -/
  factor : ℝ → ℝ
  tends : Tendsto factor atTop (𝓝 1)
  /-- The additive correction at each `J`. -/
  correction : ℝ → ℝ

open scoped Classical in
/-- The calibrated score `J * (factor J * x - correction J)`. -/
def Calibration.score (m : Calibration) (J x : ℝ) : ℝ :=
  J * (m.factor J * x - m.correction J)

open scoped Classical in
/-- The calibrated score of the ride ticket's adjusted price under the ribbon hand at `t * J`. -/
def Ribbon.response (rb : Ribbon s D) (r : Ride D K I)
    (m : Calibration) (J t : ℝ) : ℝ :=
  m.score J ((r.ticket J t).adjusted (rb.hand (t * J)))

open scoped Classical in
/-- Asymptotic response at short and long horizons reads out the negative
of the payoff. -/
structure Ribbon.Reading (rb : Ribbon s D) (r : Ride D K I)
    (m : Calibration) (payoff error : ℝ) (c : Clock) : Prop where
  short (t : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ j in atTop, rb.response r m (c.J j) (c.T t) + payoff ≤ error / c.T t + ε
  long (t : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ j in atTop, -ε ≤ rb.response r m (c.J j) (c.L t j) + payoff

namespace Tour

variable {A E : Type 1} (T : Tour V A E)

open scoped Classical in
/-- The bounded `payoff` is read by the towers along the edge `e` through a common calibration, with
uniform short-horizon bounds. -/
def Reads (tower : V.Towers) (e : E) (payoff : R.outer.Beat → ℝ) : Prop :=
  OAI.NumberTheory.RankCircuits.Mean.Bounded payoff ∧
  ∃ (m : Calibration) (error : ℝ),
    (∀ i v j, (tower i v j).Reading (T.ride i v e) m (payoff ⟨i,v,j⟩) error T.clock) ∧
    /- uniform upper bound at a fixed short horizon, to exchange limits with means -/
    (∀ t, ∃ B, ∀ᶠ n in atTop, ∀ i v j,
      (tower i v j).response (T.ride i v e) m (T.clock.J n) (T.clock.T t) ≤ B)

open scoped Classical in
/-- Every payoff read along an edge has outer differences bounded by the budget of the edge. -/
def Transfers [Fintype P] (tower : V.Towers) : Prop :=
  ∀ e payoff, T.Reads tower e payoff →
  ∀ i v j, R.outer.diff i v j payoff ≤ T.budget i e

end Tour

open scoped Classical in
/-- Goal: choose marked prices for comparison. -/
def Transfer : Prop :=
  ∀ {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {R : Rhythm ν}
    {I : Type 1} {τ : Type} {D : Decor τ}
    {V : Venue R I D}, V.Common →
    ∀ {A E : Type 1} {T : Tour V A E}, T.Ready →
      ∀ c : Contact D, ∃ (b : Book D) (tower : V.Towers),
        b.Sharp V.cold c ∧ (∀ i v j, (tower i v j).Matches b) ∧ T.Transfers tower

end OAI.NumberTheory.BSD.RADCOM.Stamp
