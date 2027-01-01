/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Branch

/-! # Staffing, gates and correctness of one layer -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

open scoped Classical in
/-- Verification job indices. -/
@[oom_inline] abbrev Tests := f.B ⊕ t.Boxes ⊕ t.Cells

open scoped Classical in
/-- Validators for the three checks. -/
structure Staff where
  /-- The validator for the surveyor check. -/
  surveyor : t.Surveyor
  /-- The validator for the cashier check. -/
  cashier : t.Cashier
  /-- The validator for the builder check. -/
  builder : t.Builder

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)
variable (v : t.Staff)

open scoped Classical in
/-- Dictionary obligations for the checks. -/
def need (d : c.Dictionary) : Prop :=
  v.surveyor.Need (t.census s) d ∧ v.cashier.Need m.inspect d ∧ v.builder.Need m.construct d

open scoped Classical in
lemma staff : ∃ v : t.Staff, Reserved m.n (m.n + 3) (m.need v) := by
  obtain ⟨u, hu⟩ := t.surveyor s m.n (by have := m.room; omega)
  obtain ⟨j, hj⟩ := m.cashier
  obtain ⟨k, hk⟩ := m.builder
  exact ⟨⟨u, j, k⟩, hu.and (hj.and hk)⟩

open scoped Classical in
/-- Public filter (window and cut) and all verification jobs. -/
def jobs (a : Header f) (r : t.Seed) : Prop × (t.Tests → c.Job) :=
  let p := t.pattern a r.1
  (P.window a ∧ t.within P r.2.1,
    concat (t.survey s v.surveyor r.1) (concat
      (m.sell v.cashier p (t.vote r.1) r.2.1)
      (m.build v.builder p (t.pick r.2.1) r.2.2)))

open scoped Classical in
lemma gates :
    Gates (fun z : Header f × t.Seed => (t.update z.1 z.2, m.jobs v z.1 z.2))
      (3 * Press.charge c - 1) := by
  unfold jobs Protocol.window within roll
  wire; oom

open scoped Classical in
/-- Page budget on legal branches: for builder use that pattern is the intended one. -/
lemma uses (x : Point P s) (b) (h : x.legal m b) (a) :
    (∑ k, ((m.jobs v x.a b.1).2 k).uses a) ≤ 3 * rent c := by
  have e : b.1.1 = x.summary := congrArg (fun z => z.1.1) h.2.2
  simp only [jobs, e]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact le_trans (Nat.add_le_add (t.survey_uses s _ _ _)
    (Nat.add_le_add (m.sell_uses _ _ _ _ _) (x.build_uses m _ _ _ _))) (by omega)

open scoped Classical in
private lemma guard {A B : Prop} {q : ℚ} (h : A → q = yes B) :
    yes A * q = yes (A ∧ B) := by
  by_cases a : A
  · rw [h a, yes_and]
  · simp [yes, a]

open scoped Classical in
/-- Combined verification: survey forces true summary and thus pattern; then cashier forces
valid tickets, true invoice and box file; then builder forces cell file and returns. -/
lemma correct (x : Point P s) (d e u)
    (hv : m.need v d) (see : x.b = s.tape.get u)
    (r : t.Seed) (sb : t.BoxFile) (sc : t.CellFile)
    (hb : m.saved.get u = sb) (hc : m.cell.tape.get u = sc) :
    audit d e u (m.jobs v x.a r) = yes (x.legal m (r, sb, sc)) := by
  let z := m.tickets sb
  let j := m.digits sc
  let sellOK := x.auction.accepts z ∧ r.2.1 = x.invoice z ∧ sb = x.boxes m z
  let builtOK := sc = x.cells m z j ∧ r.2.2 = t.returns j
  have eq : x.legal m (r, sb, sc) ↔
      (P.window x.a ∧ t.within P r.2.1) ∧
      (r.1 = x.summary ∧ sellOK ∧ builtOK) := by
    change P.window x.a ∧ x.wins z ∧
      (r, sb, sc) = ((x.summary, x.invoice z, t.returns j), x.boxes m z, x.cells m z j) ↔ _
    rcases r with ⟨q, i, k⟩
    simp only [Prod.mk.injEq, sellOK, builtOK, ← x.within]
    constructor
    · rintro ⟨w, ⟨a, b⟩, ⟨qv, iv, kv⟩, bv, cv⟩
      exact ⟨⟨w, by rw [iv]; exact b⟩, qv, ⟨a, iv, bv⟩, cv, kv⟩
    · rintro ⟨⟨w, b⟩, qv, ⟨a, iv, bv⟩, cv, kv⟩
      exact ⟨w, ⟨a, by rw [← iv]; exact b⟩, ⟨qv, iv, kv⟩, bv, cv⟩
  rw [eq, jobs, audit_eq, verdict_concat, verdict_concat,
    x.verified _ _ _ _ hv.1 see]
  refine guard fun _ => guard fun h => ?_
  rw [h]
  change verdict d e u (m.sell _ x.net x.i _) *
    verdict d e u (m.build _ x.net _ _) = _
  rw [x.sold m _ _ _ _ hv.2.1 see sb hb z rfl]
  refine guard fun ok => ?_
  rw [ok.2.1, x.pick]
  exact x.built m _ _ _ _ hv.2.2 z (hb.trans ok.2.2) sc hc j rfl _

instance readySummary : Ready t.Summary := inferInstance

instance readyInvoice : Ready t.Invoice := inferInstance

instance readyReturns : Ready t.Returns := inferInstance

instance readySeed : Ready t.Seed := inferInstance

open scoped Classical in
/-- Package: validity as legality (only matters on valid parents). -/
def draft :
    Draft (s.stage P.before P.limit) (m.cell.stage P.after P.next) where
  Seed := t.Seed
  Secret := t.Secret
  Index := t.Tests
  tape := m.tape
  need := m.need v
  valid a b i j := ∀ h, Point.legal ⟨a, b, h⟩ m (i, j)
  info := t.update
  hide _ j := j.2
  jobs := m.jobs v

open scoped Classical in
lemma valid_iff (x : Point P s) (i j) :
    (m.draft v).valid x.a x.b i j ↔ x.legal m (i, j) :=
  ⟨fun h => h x.ok, fun h _ => h⟩

open scoped Classical in
lemma sound (res : Reserved m.n (m.n + 3) (m.need v)) :
    (m.draft v).Sound m.n 3 (aim c) where
  width_le := by change width t.Seed ≤ _; oom
  count := by change Nat.card t.Tests ≤ _; oom
  before := m.before
  after := m.after
  dict := res
  gates := m.gates v
  view _ := rfl
  ok a b i j h k := Point.legal_ok ⟨a, b, h⟩ m (i, j) (k h)
  load a b i j p h k := m.uses v ⟨a, b, h⟩ (i, j) (k h) p
  test a u i d e h need := by
    let x : Point P s := ⟨a, s.tape.get u, h⟩
    change audit d e u (m.jobs v a i) = yes ((m.draft v).valid x.a x.b i _)
    rw [m.valid_iff]
    exact m.correct v x d e u need rfl i _ _ rfl rfl
  near a b e h := by
    let x : Point P s := ⟨a, b, h⟩
    have g := x.near_all m e
    rw [Fintype.sum_prod_type] at g
    refine Eq.mp (congrArg (Near _ _) (sum_congr rfl fun i _ => sum_congr rfl ?_)) g
    intro j _
    change _ = (m.draft v).pay x.a x.b e i j
    by_cases q : x.legal m (i, j)
    · rw [Draft.pay, ite_eq_left ((m.valid_iff v x i j).mpr q), ite_eq_left q]
      rfl
    · rw [Draft.pay, ite_eq_right (mt (m.valid_iff v x i j).mp q), ite_eq_right q]

end Memory

open scoped Classical in
/-- Protocol parameters suffice to advance (three slots) between stock stages. -/
theorem layer (P : t.Protocol) (s : Stock f) (n : ℕ) (room : n + 3 ≤ c.p) :
    ∃ s' : Stock t.next,
      Advance (s.stage P.before P.limit) (s'.stage P.after P.next) n 3 := by
  obtain ⟨m, rfl⟩ := memory P s n room
  obtain ⟨v, hv⟩ := m.staff
  exact ⟨m.cell, m.draft v, m.sound v hv⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
