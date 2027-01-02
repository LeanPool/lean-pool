/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Ticket
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Center
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.PushesGets
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Comparison
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Hub

/-!
# Single tickets

Wire contraction. Ticket.adjusted is the actual excess over the base and tax.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

open scoped Classical in
lemma Pushes.cheaper
    [Finite R] {g h : Gen K R} {c : ℝ} (p : Pushes C h g c) (na : ¬ C.arch) :
    Cheaper C g h c :=
  let : C.Full := ⟨fun h => (na h).elim⟩
  (p.gets na).cheaper

open scoped Classical in
lemma Pushes.contract_cheaper
    [Fintype R] [Finite A] {y z : Gen K (R × A)} {c : ℝ}
    (p : Pushes C z y c) (na : ¬ C.arch) (dir : Plane) (J : ℝ) (x : Gen K R) :
    Cheaper C (contract dir J x y) (contract dir J x z) c := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  simpa using (Cheaper.refl x).contract (p.cheaper na) na dir J

open scoped Classical in
/-- Expose row at zero. -/
@[instance_reducible] def peel [Finite R] (dir : Plane) (J : ℝ) (x : Gen K R) : Gen K Unit :=
  socket (View.separates_atom 0 _) (x.move (· - J • dir))

open scoped Classical in
lemma peel_ne_iff [Finite R] (dir : Plane) (J : ℝ) (x : Gen K R) :
    (peel dir J x).mat ≠ 0 ↔ x.mat ≠ 0 :=
  socket_ne_iff _ _

open scoped Classical in
lemma exposed_eq [Finite R] (P : Price Site C) (dir : Plane) (J : ℝ) (x : Gen K R) :
    exposed P dir J x = ask P (peel dir J x) := rfl

open scoped Classical in
lemma contract_wire [Fintype R] [Finite A] (dir : Plane) (J : ℝ) (x : Gen K R) :
    ∃ e, Iso (contract dir J x (wire K _ 0)) (attach (peel dir J x) (wire K A 0)) e := by
  let e : x.X × (R × A) ≃ (R × x.X) × A :=
    ⟨fun p => ((p.2.1,p.1),p.2.2), fun p => (p.1.2,p.1.1,p.2), fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, ?_, fun _ => rfl, ?_⟩
  · rintro p ⟨i,r,a⟩ ⟨j,s,b⟩
    let h := (x.move (· - J • dir)).view.rel p i j
    change (h ∧ (p = 0 → (r,a) = (s,b))) ↔ (((p = 0 → r = s) ∧ h) ∧ (p = 0 → a = b))
    rw [Prod.mk.injEq, forall_and, ← and_assoc, @and_comm h]
  · rintro u ⟨i,r,a⟩
    change (∑ s : R, x.mat s i * (wire K _ 0).mat (s,u) (r,a)) =
      x.mat r i * (wire K _ 0).mat u a
    simp [wire_apply, ite_and]

open scoped Classical in
lemma Pushes.contract_ne [Fintype R] [Finite A] [Nonempty A]
    {y : Gen K (R × A)} {c : ℝ} (p : Pushes C y (wire K _ 0) c)
    (dir : Plane) (J : ℝ) {x : Gen K R} (hx : x.mat ≠ 0) :
    (contract dir J x y).mat ≠ 0 := by
  obtain ⟨r,i,hri⟩ := exists_ne_T hx
  let a := Classical.arbitrary A
  obtain ⟨M, _, act⟩ := p.extract
  let := Fintype.ofFinite y.X
  simp only [finsum_eq_sum_of_fintype] at act
  intro h
  have row (j : y.X) : ∑ s, x.mat s i * y.mat (s,a) j = 0 :=
    congrArg (fun m => m a (i,j)) h
  have h0 : ∑ j, M (r,a) j * ∑ s, x.mat s i * y.mat (s,a) j = 0 := by simp [row]
  simp only [Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  simp_rw [mul_left_comm (M _ _) (x.mat _ _), ← Finset.mul_sum, act] at h0
  simp [hri] at h0

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

open scoped Classical in
lemma Ride.Valid.ticket {r : Ride D K I} {b J t : ℝ}
    (p : r.Valid S b) (hJ : 0 < J) (ht : 0 < t) :
    (r.ticket J t).Valid S b :=
  ⟨mul_pos ht hJ, p.caged ht, p.live ht, p.close⟩

section
variable {R : I → Type} {x : ∀ i, Gen K (R i)}

open scoped Classical in
lemma SeqClose.caged {z : ∀ i, Gen K (R i)} {b : ℝ} (p : SeqClose S x z b) :
    Caged S.u x := by
  obtain ⟨c,hc⟩ := exists_gt b
  refine ⟨0, (p c hc).mono fun i hi v hv => ?_⟩
  have := hi.fwd.left hv
  simp at this
  simp [this]

variable [∀ i, Fintype (R i)]

open scoped Classical in
omit [CharZero K] [∀ i, Fintype (R i)] in
lemma Caged.peel [∀ i, Finite (R i)] {u : Ultrafilter I} (p : Caged u x) (dir : Plane) (J : ℝ) :
    Caged u (fun i => Gen.peel dir J (x i)) :=
  have _ (i : I) : Fintype (R i) := Fintype.ofFinite (R i)
  (caged_wire K u R 0).prod (p.translate (J • dir))

open scoped Classical in
lemma Hand.val_origin_right (F : Hand s D) (L : Layout τ) (hx : Caged S.u x) (J : ℝ) :
    F.val (D.joint J x (origin K (fun i => R i × D.Let L))) =
      s.ask (fun i => Gen.peel D.dir J (x i)) + ↑(F.tax L) := by
  rw [← F.val_tax, ← F.val_attach (hx.peel ..) (caged_idCard ..)]
  exact F.val_iso (hx.joint caged_origin _)
    ((hx.peel ..).prod (caged_idCard ..))
    (Eventually.of_forall fun i => Gen.contract_wire ..)

end

namespace Ticket

variable {t : Ticket D K I} {b : ℝ}

open scoped Classical in
lemma Valid.card_caged (p : t.Valid S b) : Caged S.u t.card :=
  p.caged.joint p.close.caged _

open scoped Classical in
lemma Valid.card_live (p : t.Valid S b) : Live S.u t.card := by
  obtain ⟨c,hc⟩ := exists_gt b
  exact ((p.close c hc).and p.live).mono fun _ hi => hi.1.fwd.contract_ne _ _ hi.2

open scoped Classical in
/-- The single-row generators obtained by peeling `t.x i` at separation `t.H`. -/
def peel (t : Ticket D K I) : I → Gen K Unit :=
  fun i => Gen.peel D.dir t.H (t.x i)

open scoped Classical in
lemma Valid.peel_caged (p : t.Valid S b) : Caged S.u t.peel := p.caged.peel ..

open scoped Classical in
lemma Valid.ask_peel (p : t.Valid S b) (s : Spec S) :
    s.ask t.peel = ↑(t.baseCash s) :=
  Money.bill_of_coe ((s.eventually_fst.mpr p.live).mono fun _ hi =>
    (coe_unbotD (by rw [Ne, Gen.ask_eq_bot]; exact (Gen.peel_ne_iff ..).mpr hi) _).symm)

open scoped Classical in
lemma Valid.val_origin (p : t.Valid S b) (F : Hand s D) :
    F.val (D.joint t.H t.x (origin K (fun i => t.R i × D.Let t.L))) =
      ↑(t.baseCash s) + ↑(F.tax t.L) := by
  rw [← p.ask_peel]
  exact F.val_origin_right _ p.caged _

open scoped Classical in
lemma Valid.bound (p : t.Valid S b) (F : Hand s D) :
    |F.cash t.card - t.baseCash s - F.tax t.L| ≤ Money.cast s.u b := by
  apply Money.le_of_eps
  intro ε hε
  rw [← map_add, sub_sub]
  have he := p.close (b+ε) (lt_add_of_pos_right _ hε)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
      ← p.val_origin F, ← F.val_cash p.card_caged p.card_live]
    exact F.cheaper (c := fun _ => b+ε) p.card_caged (p.caged.joint caged_origin _)
      (he.mono fun i hi => hi.rev.contract_cheaper (S.na i) _ _ _)
  · rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
      ← p.val_origin F, ← F.val_cash p.card_caged p.card_live]
    exact F.cheaper (c := fun _ => b+ε) (p.caged.joint caged_origin _) p.card_caged
      (he.mono fun i hi => hi.fwd.contract_cheaper (S.na i) _ _ _)

open scoped Classical in
lemma Valid.cast_adjusted (p : t.Valid S b) (F : Hand s D) :
    Money.cast s.u (t.adjusted F) = F.cash t.card - t.baseCash s - F.tax t.L :=
  Function.invFun_eq (by obtain ⟨r,h⟩ := Money.st_exists (p.bound F); exact ⟨r,h.symm⟩)

open scoped Classical in
lemma Valid.abs_adjusted (p : t.Valid S b) (F : Hand s D) :
    |t.adjusted F| ≤ b := by
  rw [abs_le, ← Money.cast_le (U := s.u), ← Money.cast_le (U := s.u)
    (r := t.adjusted F), map_neg, p.cast_adjusted, ← abs_le]
  exact p.bound F

open scoped Classical in
lemma Valid.val (p : t.Valid S b) (F : Hand s D) :
    F.val t.card = ↑(Money.cast s.u (t.adjusted F) + t.baseCash s + F.tax t.L) := by
  rw [F.val_cash p.card_caged p.card_live, p.cast_adjusted]
  congr 1; abel

open scoped Classical in
lemma Valid.q_eq (p : t.Valid S b) (F : Hand s D) :
    F.q t.H t.x t.y =
      F.q t.H t.x (origin K (fun i => t.R i × D.Let t.L))
        + ↑(Money.cast s.u (t.adjusted F)) := by
  unfold Hand.q Hand.m
  rw [← card, p.val, p.val_origin]
  simp only [← WithBot.coe_add]
  congr 1; abel

end Ticket
end OAI.NumberTheory.BSD.RADCOM.Stamp
