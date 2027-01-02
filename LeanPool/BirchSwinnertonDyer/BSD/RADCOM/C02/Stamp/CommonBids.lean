/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.ContactSeed
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Tour
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Fan.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Slice.Stage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Comparison
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Hub

/-!
# Common bids

For rational comparison cards at fixed positive separations, bids
are measured in real currency, as the raw prices are real.
Mixed-list admissibility for these bids depends only on the common cold quote.
Maximize a set of these bids (including contact bids) subject to admissibility.
Any hand extension respecting the bids must hit all threshold prices exactly.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open scoped Classical in
/-- The generator with its rational coefficients mapped into the field `K`. -/
abbrev toField (K : Type) [Field K] {R : Type} (g : Gen ℚ R) :=
  g.map (fun a => (a : K))

section baseChange

variable (K) {R : Type}

open scoped Classical in
omit [CharZero K] in
lemma toField_eq (g : Gen ℚ R) (M : Matrix R g.X K)
    (h : ∀ r x, ↑(g.mat r x) = M r x) :
    toField K g = {(toField K g) with mat := M} := by
  have p : (toField K g).mat = M := Matrix.ext h
  subst M; rfl

open scoped Classical in
lemma toField_prod {N : Layout τ} (g : Card ℚ D L) (h : Card ℚ D N) :
    toField K (D.prod g h) = D.prod (toField K g) (toField K h) := by
  refine toField_eq K (D.prod g h) (D.prod (toField K g) (toField K h)).mat ?_
  exact fun _ _ => Rat.cast_mul ..

open scoped Classical in
omit [CharZero K] in
lemma toField_one (D : Decor τ) (L : Layout τ) :
    toField K (D.idCard ℚ L) = D.idCard K L := by
  refine toField_eq K (D.idCard ℚ L) (D.idCard K L).mat ?_
  intro r x
  change (((if r = x then 1 else 0 : ℚ)) : K) = if r = x then 1 else 0
  split_ifs <;> simp

open scoped Classical in
omit [CharZero K] in
lemma toField_card (r : QRC D) (H : ℝ) :
    toField K (r.card ℚ H) = r.card K H := by
  refine toField_eq K (r.card ℚ H) (r.card K H).mat ?_
  rintro u ⟨a,c⟩
  refine (congrArg (Rat.cast (K := K)) (QRC.card_val ..)).trans (Eq.trans ?_ (QRC.card_val ..).symm)
  simp

end baseChange

variable {c : Cold D}

open scoped Classical in
lemma Spec.Common.ordinary (h : s.Common c) (g : Card ℚ D L)
    (p : Live S.u (fun _ => toField K g)) :
    s.ordinary D (fun _ => toField K g) = ↑(Money.cast s.u (c g)) := by
  rw [← Money.mk_cast.mpr (h g)]
  exact Money.bill_of_coe ((s.eventually_fst.mpr p).mono fun q hq =>
    (coe_unbotD ((D.quote_ne_bot ..).mpr hq) _).symm)

open scoped Classical in
/-- A layout, a rational card on it and a real value. -/
structure Tile (D : Decor τ) where
  /-- The layout. -/
  L : Layout τ
  /-- The rational card. -/
  g : Card ℚ D L
  /-- The real value. -/
  v : ℝ

namespace Tile

open scoped Classical in
/-- The unit tile: the identity card on the empty layout with value `0`. -/
def one : Tile D := ⟨empty, D.idCard ℚ empty, 0⟩

open scoped Classical in
/-- The product of two tiles, adding values. -/
def mul (x y : Tile D) : Tile D := ⟨_, D.prod x.g y.g, x.v + y.v⟩

open scoped Classical in
/-- The bid for the tile's card over `K` with its value as constant money. -/
def bid (x : Tile D) (s : Spec S) : Bid s D :=
  ⟨(caged_const (toField K x.g)).pile,Money.cast s.u x.v⟩

open scoped Classical in
lemma bid_one (s : Spec S) : (one (D := D)).bid s = 1 := by
  unfold bid; simp only [one,toField_one,map_zero]; rfl

open scoped Classical in
lemma bid_mul (x y : Tile D) (s : Spec S) :
    (x.mul y).bid s = x.bid s * y.bid s := by
  unfold bid; simp only [mul,toField_prod,map_add]; rfl

open scoped Classical in
/-- The cold quote of the tile's card minus the rent is at most its value. -/
def Safe (x : Tile D) (c : Cold D) (a : ℝ) : Prop :=
  c (D.fan a id x.g) - rent a x.L ≤ x.v

open scoped Classical in
lemma safe_iff (h : s.Common c) (x : Tile D) (a : ℝ) (p : (x.bid s).pile.Live) :
    (s.raw D).Safe a (x.bid s) ↔ x.Safe c a := by
  have q := h.ordinary (D.fan a id x.g) (show ((x.bid s).pile.tag a).Live from
    (Pile.live_tag ..).mpr p)
  change s.ordinary D (fun _ => toField K (D.fan a id x.g)) +
      ↑(-(Money.cast s.u) (rent a x.L)) ≤ ↑(Money.cast s.u x.v) ↔ _
  rw [q, ← WithBot.coe_add, WithBot.coe_le_coe, ← sub_eq_add_neg, ← map_sub, Money.cast_le]
  rfl

end Tile

open scoped Classical in
/-- The reed obtained from the rational comparison box of `r`. -/
@[instance_reducible] def QRC.reed (r : QRC D) (S : Setup K I) : Reed S D where
  lay := r.L
  rows := Rows.const I r.r
  y _ := r.box.toGen K
  b := r.box.radius
  nonneg := r.box.radius_nonneg
  close := QBox.seqClose_origin S r.good

open scoped Classical in
/-- A rational comparison card with a positive separation `H`. -/
structure Quest (D : Decor τ) where
  /-- The rational comparison card. -/
  r : QRC D
  /-- The separation. -/
  H : ℝ
  pos : 0 < H

open scoped Classical in
/-- The quest of the identity card at separation `1`. -/
def Quest.ident (D : Decor τ) (L : Layout τ) : Quest D := ⟨.identity D L, 1, one_pos⟩

namespace Quest

variable (q : Quest D)

open scoped Classical in
/-- The ticket of the quest over `K` at its separation. -/
abbrev ticket (K : Type) [Field K] (I : Type 1) := q.r.ticket K I q.H

open scoped Classical in
lemma valid (S : Setup K I) : (q.ticket K I).Valid S q.r.box.radius :=
  (q.r.reed S).valid q.pos

open scoped Classical in
/-- The quantity `H * log` of the number of rows. -/
def base : ℝ := q.H * Real.log (Nat.card q.r.r)
open scoped Classical in
/-- The raw cold price of the card at separation `H`. -/
def raw (c : Cold D) : ℝ := q.r.raw c q.H

open scoped Classical in
/-- The tile of the quest's card with value `base + v`. -/
def tile (v : ℝ) : Tile D := ⟨_, q.r.card ℚ q.H, q.base + v⟩

open scoped Classical in
lemma base_eq (s : Spec S) :
    (q.ticket K I).baseCash s = Money.cast s.u q.base :=
  ((q.r.reed S).base q.pos).trans (s.mkMoney_const q.base)

open scoped Classical in
lemma tile_bid (s : Spec S) (v) :
    (q.tile v).bid s = (q.ticket K I).bid s v := by
  rw [Ticket.bid, (q.valid S).pile_eq, q.base_eq, ← map_add]
  unfold Tile.bid; simp only [tile,toField_card]
  rfl

open scoped Classical in
lemma price_raw (h : s.Common c) :
    (s.raw D).price ((q.ticket K I).pile S) =
      ↑((q.ticket K I).baseCash s + Money.cast s.u (q.raw c)) := by
  rw [q.base_eq, ← map_add, (q.valid S).pile_eq,
    show q.base + q.raw c = c (q.r.card ℚ q.H) from add_sub_cancel ..]
  change s.ordinary D (fun _ => q.r.card K q.H) = _
  rw [← toField_card]
  exact h.ordinary _ (by rw [toField_card]; exact q.r.live_card ..)

end Quest

open scoped Classical in
/-- The adjusted ticket price as money plus the tax of its layout. -/
def Ticket.total (t : Ticket D K I) (F : Hand s D) : Money s.u :=
  Money.cast s.u (t.adjusted F) + F.tax t.L

open scoped Classical in
/-- The hand's price of the bid's pile is at most the bid value. -/
def Bid.Accept (b : Bid s D) (F : Hand s D) : Prop :=
  F.price b.pile ≤ ↑b.val

open scoped Classical in
/-- The total of the quest's ticket under the hand `F`. -/
abbrev Quest.total (q : Quest D) (F : Hand s D) := (q.ticket K I).total F

section

open scoped Classical in
lemma Ticket.Valid.price_total {t : Ticket D K I} {b} (p : t.Valid S b) (F : Hand s D) :
    F.price (t.pile S) = ↑(t.baseCash s + t.total F) := p.price F

open scoped Classical in
lemma Ticket.Valid.accept {t : Ticket D K I} {b} (p : t.Valid S b) (F : Hand s D) (v : ℝ) :
    (t.bid s v).Accept F ↔ t.total F ≤ Money.cast s.u v := by
  simp only [Bid.Accept,bid,p.price_total, WithBot.coe_le_coe, add_le_add_iff_left]

open scoped Classical in
lemma Quest.total_raw (q : Quest D) (h : s.Common c) :
    q.total (s.raw D) = Money.cast s.u (q.raw c) := by
  simpa only [(q.valid S).price_total, WithBot.coe_eq_coe, add_right_inj] using q.price_raw h

open scoped Classical in
lemma Quest.dominates (q : Quest D) (h : s.Common c) (F : Hand s D) :
    Money.cast s.u (q.raw c) ≤ q.total F := by
  have p : (s.raw D).price ((q.ticket K I).pile S) ≤ F.price ((q.ticket K I).pile S) := by
    rw [(q.valid S).pile_eq]; exact F.dominates (q.valid S).card_caged
  rwa [q.price_raw h, (q.valid S).price_total, WithBot.coe_le_coe, add_le_add_iff_left] at p

open scoped Classical in
lemma Quest.ident_total (F : Hand s D) (L : Layout τ) :
    (Quest.ident D L).total F = F.tax L := by
  have h := ((Quest.ident D L).valid S).abs_adjusted F
  have he : (Quest.ident D L).r.box.radius = 0 := QBox.radius_units
  rw [he, abs_nonpos_iff] at h
  unfold Quest.total Ticket.total
  rw [h,map_zero,zero_add]
  rfl

end

open scoped Classical in
/-- A quest together with a proposed real value. -/
structure Offer (D : Decor τ) where
  /-- The quest offered. -/
  q : Quest D
  /-- The proposed value. -/
  v : ℝ

namespace Offer

open scoped Classical in
/-- The product of the tiles of a list of offers. -/
def aggregate : List (Offer D) → Tile D
  | [] => Tile.one
  | o :: l => (o.q.tile o.v).mul (aggregate l)

open scoped Classical in
/-- Every finite product of offers from `m` yields a safe tile. -/
def Fair (c : Cold D) (a : ℝ) (m : Set (Offer D)) : Prop :=
  ∀ l, (∀ o ∈ l, o ∈ m) → (aggregate l).Safe c a

variable {a : ℝ} {m : Set (Offer D)}

open scoped Classical in
lemma Fair.maximize (h : Fair c a m) :
    ∃ n, m ⊆ n ∧ Maximal (Fair c a) n := by
  refine zorn_subset_nonempty {n | Fair c a n} ?_ m h
  intro d hd ch ne
  refine ⟨⋃₀ d, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
  intro l hl
  have : ∀ o : {o // o ∈ l}, ∃ t : d, o.val ∈ t.val := by
    intro o
    obtain ⟨t,ht,ho⟩ := hl o.val o.property
    exact ⟨⟨t,ht⟩,ho⟩
  choose f p using this
  have := ne.coe_sort
  obtain ⟨t,ht⟩ := ch.directedOn.directed_val.finite_le f
  exact hd t.property l fun o ho => ht ⟨o,ho⟩ (p ⟨o,ho⟩)

open scoped Classical in
/-- The bid of the offer's ticket at value `v`. -/
def bid (s : Spec S) (o : Offer D) := (o.q.ticket K I).bid s o.v

open scoped Classical in
lemma safe_iff (h : s.Common c) (l : List (Offer D)) (a : ℝ) :
    (s.raw D).Safe a (l.map (bid s)).prod ↔ (aggregate l).Safe c a := by
  have eq : (aggregate l).bid s = (l.map (bid s)).prod := by
    induction l <;> simp_all [aggregate,bid,Tile.bid_one,Tile.bid_mul,Quest.tile_bid]
  rw [← eq]
  apply Tile.safe_iff h
  rw [eq]
  clear eq
  induction l with
  | nil => exact Pile.live_one
  | cons o _ ih => exact (Pile.live_mul ..).mpr ⟨(o.q.valid S).pile_live, ih⟩

open scoped Classical in
lemma fair_iff (h : s.Common c) :
    Fair c a m ↔ (s.raw D).Admissible a (bid s '' m) := by
  constructor
  · intro p
    rw [Set.image_eq_range]
    rw [Hand.admissible_range]
    intro l
    have q := p (l.map Subtype.val) (by
      intro o ho; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho; exact x.property)
    rw [← safe_iff h, List.map_map] at q
    exact q
  · intro adm l hl
    rw [← safe_iff h]
    refine adm _ fun b hb => ?_
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
    exact ⟨o,hl _ ho,rfl⟩

end Offer

open scoped Classical in
/-- The quest of the contact card for `t` at separation `a`. -/
def Contact.quest (k : Contact D) {a : ℝ} (ha : 0 < a) (t : τ) : Quest D :=
  ⟨k.rc t,a,ha⟩

open scoped Classical in
/-- The offer of the contact quest at its raw cold price. -/
def Contact.offer (k : Contact D) (c : Cold D) {a : ℝ} (ha : 0 < a) (t : τ) : Offer D :=
  ⟨k.quest ha t, (k.quest ha t).raw c⟩

open scoped Classical in
/-- Fixed marking distance; maximal fair menu. -/
structure Session (c : Cold D) (k : Contact D) where
  /-- The positive fixed marking distance. -/
  a : ℝ
  pos : 0 < a
  /-- The maximal fair menu of offers. -/
  m : Set (Offer D)
  max : Maximal (Offer.Fair c a) m
  seed (t : τ) : k.offer c pos t ∈ m

namespace Session

open scoped Classical in
lemma make (h : s.Common c) (k : Contact D)
    {a : ℝ} (ha : 0 < a) : ∃ z : Session c k, z.a = a := by
  have seed : Offer.Fair c a (Set.range (k.offer c ha)) := by
    rw [Offer.fair_iff h, ← Set.range_comp]
    refine Wreath.admissible (fun t => (k.rc t).card K a) _ ha ?_ _ ?_ ?_
    · intro t p hp
      rcases (k.rc t).card_supp K a hp with e | e
      · simp [e]
      · exact .inl e
    · intro t
      exact ((k.quest ha t).valid S).pile_eq
    · intro t
      exact le_of_eq ((k.quest ha t).price_raw h)
  obtain ⟨m,p,mx⟩ := seed.maximize
  exact ⟨⟨a,ha,m,mx,fun t => p (Set.mem_range_self t)⟩, rfl⟩

variable {k : Contact D}

open scoped Classical in
/-- The infimum of the values offered for `q` in the session. -/
def quote (z : Session c k) (q : Quest D) : ℝ :=
  sInf {v : ℝ | ⟨q,v⟩ ∈ z.m}

open scoped Classical in
/-- The quote of the identity quest on the layout `L`. -/
def tax (z : Session c k) (L : Layout τ) := z.quote (.ident D L)

open scoped Classical in
/-- An acceptable marking step for this session. -/
structure Holds (z : Session c k) (F : Hand s D) : Prop where
  common : s.Common c
  step : (s.raw D).Step z.a F
  upper (o) : o ∈ z.m → o.q.total F ≤ Money.cast s.u o.v

open scoped Classical in
lemma first (z : Session c k) (h : s.Common c) :
    ∃ F : Hand s D, z.Holds F := by
  have adm := (Offer.fair_iff h).mp z.max.1
  obtain ⟨F,step,ok⟩ := adm.extend (Hand.stage_raw s D z.pos) (by
    intro n sub full
    refine full.funded_one (fun t => ?_)
    exact ((k.quest z.pos t).valid S).fund full
      (sub (show (k.offer c z.pos t).bid s ∈ _ from ⟨_,z.seed t,rfl⟩)))
  exact ⟨F,h,step,fun o ho => ((o.q.valid S).accept F o.v).mp
    (ok (o.bid s) ⟨o,ho,rfl⟩)⟩

variable {z : Session c k} {F : Hand s D}

open scoped Classical in
lemma Holds.contact (h : z.Holds F) (t : τ) :
    (k.quest z.pos t).total F = Money.cast s.u ((k.quest z.pos t).raw c) :=
  le_antisymm (h.upper (k.offer c z.pos t) (z.seed t)) ((k.quest z.pos t).dominates h.common F)

open scoped Classical in
lemma Holds.real_tax (h : z.Holds F) (L : Layout τ) : ∃ r, F.tax L = Money.cast s.u r := by
  let q := k.quest z.pos
  use ∑ i, ((q (L.tag i)).raw c - ((q (L.tag i)).ticket K I).adjusted F)
  rw [map_sum,F.tax_slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,eq_sub_iff_add_eq,add_comm]
  exact h.contact _

open scoped Classical in
lemma Holds.threshold (h : z.Holds F) :
    z.m = {o | o.q.total F ≤ Money.cast s.u o.v} := by
  have p : z.m ⊆ {o | o.q.total F ≤ Money.cast s.u o.v} := fun o ho => h.upper o ho
  refine Set.Subset.antisymm p (z.max.2 ?_ p)
  rw [Offer.fair_iff h.common]
  refine h.step.admissible ?_
  rintro _ ⟨o,ho,rfl⟩
  exact ((o.q.valid S).accept F o.v).mpr ho

open scoped Classical in
lemma Holds.total (h : z.Holds F) (q : Quest D) :
    q.total F = Money.cast s.u (z.quote q) := by
  obtain ⟨r,hr⟩ : ∃ r, q.total F = Money.cast s.u r := by
    obtain ⟨t,ht⟩ := h.real_tax (q.ticket K I).L
    exact ⟨(q.ticket K I).adjusted F + t, by rw [map_add,←ht]; rfl⟩
  rw [quote,h.threshold]
  change _ = Money.cast s.u (sInf {v : ℝ | q.total F ≤ Money.cast s.u v})
  rw [hr]
  simp only [Money.cast_le]
  rw [show {v | r ≤ v} = Set.Ici r from rfl, csInf_Ici]

open scoped Classical in
lemma Holds.tax (h : z.Holds F) (L : Layout τ) :
    F.tax L = Money.cast s.u (z.tax L) :=
  (Quest.ident_total F L).symm.trans (h.total _)

open scoped Classical in
lemma Holds.sealed (h : z.Holds F) : F.Sealed z.a z.tax :=
  ⟨z.pos,h.step.relay,h.step.picker,h.tax⟩

open scoped Classical in
lemma Holds.adjusted (h : z.Holds F) (q : Quest D) :
    (q.ticket K I).adjusted F + z.tax q.r.L = z.quote q := by
  apply (Money.cast_strictMono s.u).injective
  rw [map_add, ← h.tax]
  exact h.total q

open scoped Classical in
lemma Holds.contact_quote (h : z.Holds F) (t : τ) :
    z.quote (k.quest z.pos t) = (k.quest z.pos t).raw c := by
  apply (Money.cast_strictMono s.u).injective
  rw [← h.total, h.contact]

open scoped Classical in
lemma Holds.mem (h : z.Holds F) (o : Offer D) :
    o ∈ z.m ↔ z.quote o.q ≤ o.v := by
  rw [h.threshold, Set.mem_ofPred_eq, h.total, Money.cast_le]

end Session
end OAI.NumberTheory.BSD.RADCOM.Stamp
