/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Sweep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.MixWrap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.DigitMove.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Fan.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Shear.Book
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Slice.Stage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Comparison
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Hub

/-!
# Raising marking length

Use arbitrary successful sweeps with marking lengths tending to infinity.
All sessions have uniformly bounded taxes by contact (and bounded right
costs). At the session marking length `a`, read the rational comparison
prices; these dominate the unmarked counterparts at that length, with
equality for contact cards. Take their ultralimits to get the sharp book.

At each outer sample mix sweep prices, then use shortening packages from
the individual prices, mixed also. For rational comparisons the limiting
price (tending the temperature to infinity) matches the book: compare to
the sweep readouts at marking lengths via the shear estimate with uniform
rate, then use the shortening error bound.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology
open OAI.NumberTheory.BSD.RADCOM.C02

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open scoped Classical in
/-- The raw cold price of the identity quest on `L`. -/
def rawTax (c : Cold D) (L : Layout τ) : ℝ := (Quest.ident D L).raw c

open scoped Classical in
/-- The book of a session: its taxes and the quotes at its marking length minus tax. -/
def Session.diary {c : Cold D} {k : Contact D} (z : Session c k) : Book D where
  tax := z.tax
  v r := z.quote ⟨r,z.a,z.pos⟩ - z.tax r.L

open scoped Classical in
/-- The sum over layout positions of the absolute raw tax of the one-tag layout plus twice the
contact box radius. -/
def Session.cap (c : Cold D) (k : Contact D) (L : Layout τ) : ℝ :=
  ∑ i, (|rawTax c (.one (L.tag i))| + 2 * (k.box (L.tag i)).radius)

variable {c : Cold D}

open scoped Classical in
lemma Spec.Common.raw (h : s.Common c) (r : QRC D) {J} (hJ : 0 < J) :
    r.raw c J = (r.reed S).adj (s.raw D) J + rawTax c r.L := by
  have tax : (s.raw D).tax r.L = Money.cast s.u (rawTax c r.L) := by
    rw [← Quest.ident_total]
    exact Quest.total_raw _ h
  rw [← Money.cast_inj (U := s.u), map_add, ←tax]
  exact (Quest.total_raw ⟨r,J,hJ⟩ h).symm

open scoped Classical in
lemma Spec.Common.tendsto_raw (h : s.Common c) (r : QRC D) :
    Tendsto (r.raw c) atTop (𝓝 (r.rawVol c)) := by
  have p := (((r.reed S).tendsto (s.raw D)).add_const (rawTax c r.L)).congr'
    ((eventually_gt_atTop 0).mono (fun _ hx => (h.raw r hx).symm))
  rwa [QRC.rawVol,p.limUnder_eq]

namespace Session.Holds

variable {k : Contact D} {z : Session c k} {F : Hand s D}

open scoped Classical in
lemma v (h : z.Holds F) (r : QRC D) :
    z.diary.v r = (r.reed S).adj F z.a :=
  sub_eq_of_eq_add ((h.adjusted ⟨r,z.a,z.pos⟩).symm)

open scoped Classical in
lemma raw_le (h : z.Holds F) (r : QRC D) : r.raw c z.a ≤ z.diary.vol r := by
  simp only [Book.vol,diary,sub_add_cancel]
  rw [← Money.cast_le (U := s.u), ←h.total]
  exact Quest.dominates ⟨r,z.a,z.pos⟩ h.common F

open scoped Classical in
lemma raw_contact (h : z.Holds F) (t : τ) :
    (k.rc t).raw c z.a = z.diary.vol (k.rc t) := by
  simp only [Book.vol,diary,sub_add_cancel]
  exact (h.contact_quote t).symm

open scoped Classical in
lemma v_bound (h : z.Holds F) (r : QRC D) : |z.diary.v r| ≤ r.box.radius := by
  rw [h.v]; exact (r.reed S).bound F z.pos

open scoped Classical in
lemma slot_bound (h : z.Holds F) (t : τ) :
    |z.tax (.one t)| ≤ |rawTax c (.one t)| + 2 * (k.box t).radius := by
  let r := k.rc t
  have e : (r.reed S).adj (s.raw D) z.a + rawTax c (.one t) =
      z.diary.v r + z.tax (.one t) :=
    (Spec.Common.raw h.common r z.pos).symm.trans (h.raw_contact t)
  have p : |(r.reed S).adj (s.raw D) z.a| ≤ (k.box t).radius :=
    (r.reed S).bound _ z.pos
  have q : |z.diary.v r| ≤ (k.box t).radius := h.v_bound r
  apply abs_le.mpr
  rw [abs_le] at p q
  constructor <;> linarith [(abs_le.mp (le_refl |rawTax c (.one t)|))]

open scoped Classical in
lemma tax_bound (h : z.Holds F) (L : Layout τ) :
    |z.diary.tax L| ≤ cap c k L := by
  have e := F.tax_slots L
  simp_rw [h.tax] at e
  rw [← map_sum, Money.cast_inj] at e
  change |z.tax L| ≤ _
  rw [e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h.slot_bound _)

end Session.Holds

variable {P : Type} [Fintype P] {ν : P → ℝ} {R : Rhythm ν}
  {V : Venue R I D} {k : Contact D}
  {A E : Type 1} {T : Tour V A E}

open scoped Classical in
/-- A sequence of sweeps whose marking lengths tend to infinity. -/
structure Rise (T : Tour V A E) (k : Contact D) where
  /-- The sweep at each stage of the sequence. -/
  sweep : ℕ → Sweep T k
  tends : Tendsto (fun n => (sweep n).z.a) far atTop

namespace Rise

variable (g : Rise T k)

open scoped Classical in
/-- The book of the `n`-th sweep's session. -/
def stage (n : ℕ) := (g.sweep n).z.diary

open scoped Classical in
/-- The book whose values and taxes are the limits along `far` of those of the stages. -/
def book : Book D where
  v r := limUnder far (fun n => (g.stage n).v r)
  tax L := limUnder far (fun n => (g.stage n).tax L)

variable [Nonempty P]

open scoped Classical in
lemma make (hc : V.Common) (h : T.Ready) (k : Contact D) :
    Nonempty (Rise T k) := by
  choose f e using fun n : ℕ => Sweep.make hc h k (show 0 < (n:ℝ)+1 by positivity)
  refine ⟨⟨f,?_⟩⟩
  simp_rw [e]
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left
    (Ultrafilter.of_le _)

open scoped Classical in
/-- An arbitrarily chosen beat of the rhythm. -/
noncomputable def here (R : Rhythm ν) : R.Beat :=
  let v := Classical.arbitrary P
  ⟨0, v, (R.mean 0 v).nonempty.some⟩

open scoped Classical in
lemma holds (n) :
    (g.sweep n).z.Holds (((g.sweep n).band (here R).i).hand (here R).v (here R).j) :=
  ((g.sweep n).band _).holds _ (here R).j

open scoped Classical in
lemma tendsto_tax (L : Layout τ) :
    Tendsto (fun n => (g.stage n).tax L) far (𝓝 (g.book.tax L)) := by
  obtain ⟨x,p⟩ := exists_real_limit (u := far) (f := fun n => (g.stage n).tax L)
    (lo := -Session.cap V.cold k L) (hi := Session.cap V.cold k L)
    (Eventually.of_forall fun n => abs_le.mp ((g.holds n).tax_bound L))
  simpa only [book,p.limUnder_eq]

open scoped Classical in
lemma tendsto_v (r : QRC D) :
    Tendsto (fun n => (g.stage n).v r) far (𝓝 (g.book.v r)) := by
  obtain ⟨x,p⟩ := exists_real_limit (u := far) (f := fun n => (g.stage n).v r)
    (lo := -r.box.radius) (hi := r.box.radius)
    (Eventually.of_forall fun n => abs_le.mp ((g.holds n).v_bound r))
  simpa only [book,p.limUnder_eq]

open scoped Classical in
lemma sharp : g.book.Sharp V.cold k := by
  have raw := Spec.Common.tendsto_raw (g.holds 0).common
  have lim (r : QRC D) :
      Tendsto (fun n => (g.stage n).vol r) far (𝓝 (g.book.vol r)) :=
    (g.tendsto_v r).add (g.tendsto_tax r.L)
  refine ⟨raw,fun r => le_of_tendsto_of_tendsto' ((raw r).comp g.tends) (lim r)
    (fun n => (g.holds n).raw_le r),?_⟩
  intro t
  exact tendsto_nhds_unique
    (((raw (k.rc t)).comp g.tends).congr (fun n => (g.holds n).raw_contact t)) (lim _)

end Rise

namespace Rise

variable (g : Rise T k)

open scoped Classical in
/-- The hand of the `p.1`-th sweep's band at sample `p.2`. -/
abbrev hands (i : ℕ) (v : P) (p : ℕ × R.Sample i v) :=
  ((g.sweep p.1).band i).hand v p.2

open scoped Classical in
/-- A wrapped hand on the outer sample obtained by mixing the sweep hands. -/
structure Post (i : ℕ) (v : P) (j : R.outer.Sample i v) where
  /-- The hand on the outer sample obtained by mixing the sweep hands. -/
  hand : Hand (V.outer i v j) D
  mixes : Hand.Mixes (g.hands i v) hand
  /-- The wrap of the mixed hand, giving hands at every separation. -/
  wrap : Wrap hand

open scoped Classical in
lemma post (i v j) : Nonempty (g.Post i v j) := by
  have b : Hand.TaxBounded (g.hands i v) := by
    intro L
    use Session.cap V.cold k L
    rintro ⟨n,l⟩
    have h := ((g.sweep n).band i).holds v l
    exact (h.tax L).le.trans (Money.cast_le.mpr (abs_le.mp (h.tax_bound L)).2)
  obtain ⟨f,h⟩ := Hand.mix_exists j.val _ b
  obtain ⟨w⟩ := h.wrap b (fun p => ((g.sweep p.1).band i |>.holds v p.2).sealed.wrap)
  exact ⟨⟨f,h,w⟩⟩

variable {g} {i : ℕ} {v : P} {j : R.outer.Sample i v}

open scoped Classical in
omit [Fintype P] in
lemma fst_tendsto (j : R.outer.Sample i v) : Tendsto (Prod.fst : ℕ × R.Sample i v → ℕ) j.val far :=
    by
  exact (congrArg (fun u : Ultrafilter ℕ => (u : Filter ℕ)) j.property).le

namespace Post

variable [Nonempty P] (p : g.Post i v j)

open scoped Classical in
lemma tax (L : Layout τ) : p.hand.tax L = Money.cast (V.outer i v j).u (g.book.tax L) := by
  apply WithBot.coe_injective
  exact (Hand.Mixes.tax p.mixes L).eq (flow_cast ((g.tendsto_tax L).comp (fst_tendsto j)))
    (Eventually.of_forall fun a => WithBot.coe_eq_coe.mpr
      (((g.sweep a.1).band i).holds v a.2 |>.tax L))

open scoped Classical in
lemma adj (r : QRC D) {J : ℝ} (hJ : 0 < J) :
    g.book.v r ≤ (r.reed _).adj p.hand J ∧
    (r.reed _).adj p.hand J ≤ g.book.v r + 8*r.box.radius^2/J := by
  let x := r.reed (V.w i v).setup
  have ev : ∀ᶠ a in j.val,
      (g.stage a.1).v r ≤ x.adj (g.hands i v a) J ∧
      x.adj (g.hands i v a) J ≤ (g.stage a.1).v r + 8*r.box.radius^2/J := by
    filter_upwards [(g.tends.comp (fst_tendsto j)).eventually (eventually_ge_atTop J)] with a ha
    rw [stage,(((g.sweep a.1).band i).holds v a.2).v]
    exact x.shear _ hJ ha
  have lim : Tendsto (fun a => x.adj (g.hands i v a) J) j.val (𝓝 (x.adj p.hand J)) :=
    Hand.Mixes.adjusted p.mixes (x.valid hJ)
  have q := (g.tendsto_v r).comp (fst_tendsto j)
  exact ⟨le_of_tendsto_of_tendsto q lim (ev.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto lim (q.add_const _) (ev.mono fun _ h => h.2)⟩

open scoped Classical in
lemma agrees : p.wrap.ribbon.Matches g.book := by
  refine ⟨fun J L => (p.wrap.tax J L).trans (p.tax L), fun r => ?_⟩
  let x := r.reed (V.w i v).setup
  refine ⟨fun J => x.adj (p.wrap.hand J) J, ?_, fun J hJ => x.q _ hJ⟩
  have hi : Tendsto (fun J => g.book.v r + 8*r.box.radius^2/J +
      4 * cutLoss x.lay x.b J) atTop (𝓝 (g.book.v r)) := by
    rw [show 𝓝 (g.book.v r) = 𝓝 (g.book.v r + 0 + 4 * 0) from by simp]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_id))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · exact (eventually_gt_atTop 0).mono fun J hJ => (p.adj r hJ).1.trans
      (p.wrap.adj hJ x.nonneg (x.valid hJ)).1
  · exact (eventually_gt_atTop 0).mono fun J hJ =>
      (p.wrap.adj hJ x.nonneg (x.valid hJ)).2.trans (add_le_add (p.adj r hJ).2 le_rfl)

end Post
end Rise
end OAI.NumberTheory.BSD.RADCOM.Stamp
