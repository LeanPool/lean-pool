/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Kiln.Grade

/-! # Primitive bundles and lots of batches -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

section

private theorem bundle_ext {g : Grid} {C : Catalog g} {a : Shape g} {ι : Type} [Fintype ι]
    (s t : ι → C.Key)
    (e : a.Iso ((SlotList.ofFamily s).bundle C))
    (f : a.Iso ((SlotList.ofFamily t).bundle C))
    (st : ∀ i, s i = t i)
    (h : ∀ u i, HEq (e u i) (f u i)) :
    (⟨_,e⟩ : Bundle C a) = ⟨_,f⟩ := by
  obtain rfl := funext st
  have : e = f := LinearEquiv.ext (fun u => funext fun i => eq_of_heq (h u i))
  rw [this]

variable (F : Frame) {a b : Shape F.g}

/-- The bundle of tokens obtained by replacing each token of `x` by its seed token, with the same
coordinates. -/
abbrev prim (x : Bundle F.C a) : Bundle F.C.tokens a :=
  ⟨x.l.map Catalog.Tok.seed,x.coords⟩

theorem prim_prod (x : Bundle F.C a) (y : Bundle F.C b) :
    prim F (x.prod y) = (prim F x).prod (prim F y) := by
  refine bundle_ext _ _ (prim F (x.prod y)).coords ((prim F x).prod (prim F y)).coords ?_ ?_
  · rintro (_|_) <;> rfl
  · rintro _ (_|_) <;> rfl

/-- The reindexing of `(prim F x).ctx.prod (prim F x).ctx` onto the offer context of `x.ctx.prod
x.ctx`. -/
def offerTwo (x : Bundle F.C a) :
    Ctx.Reindex ((prim F x).ctx.prod (prim F x).ctx) (F.C.offer.ctx (x.ctx.prod x.ctx)) :=
  ⟨.refl _,.refl _,by rintro (_|_) <;> rfl, by rintro (_|_) _ <;> rfl⟩

theorem prim_ctx (x : Bundle F.C a) : (prim F x).ctx = F.C.offer.ctx x.ctx := rfl

theorem prim_project {x : Bundle F.C a} {y : Bundle F.C b} {f : a.Hom b}
    (h : Projects x y f) :
    (prim F x).ctx.Project (prim F y).ctx (liftHom f) := by
  obtain ⟨i,s,e⟩ := h
  let slot (k : F.C.Key) : F.C.tokens.Slot := .key (.seed k)
  refine ⟨i,fun j => congrArg slot (s j).symm,?_⟩
  have cell {k l} (h : k = l) (p : (F.C.shape k).Label) (q : (F.C.shape l).Label)
      (g : ∀ r, cast (congrArg (fun k => (F.C.shape k).Sig) h) (p r) = q r) :
      (⟨slot k,p⟩ : Sigma F.C.tokens.Sym) = ⟨slot l,q⟩ := by
    subst k; rw [show p = q from funext g]
  exact fun u j => (cell (s j) (fun r => x.coords (u r) (i j))
    (fun r => y.coords (f (u r)) j) (fun r => e (u r) j)).symm

end

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pairShape
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

/-- Primitive bundle considered as batch. -/
@[internal] def stockpile (x : z.Ore a) : Batch a := ★[F := z.f](prim F x)

theorem stock_prod (x : z.Ore a) (y : z.Ore b) :
    stockpile (z.prodOre x y) = (stockpile x).pair (stockpile y) := by
  standardize; exact prim_prod ..

variable {x : z.Ore a}

theorem stock_count : (stockpile x).count = z.countOre x := by standardize; rfl

theorem stock_ready (h : z.Fine x) : (stockpile x).Ready := by
  refine Batch.ready _ (stock_count.symm ▸ h) ?_ ?_
  · have : (stockpile x).depth ≤ 0 := by
      standardize
      exact (dmax_le ..).mpr ⟨le_rfl,fun _ => le_of_eq (Nat.cast_zero)⟩
    trop
  · fqstd; exact fun _ => F.vol_le _

theorem stock_fine (h : (stockpile x).Ready) : z.Fine x := by
  rw [Input.Fine, ← stock_count]; exact h.count

theorem stock_reads (ω : Oracle.Eye) (h : z.Fine x) :
    Reads z ω (iconst _ (z.normOre x)) ((stockpile x).rate ω) := by
  refine ((stock_ready h).rate_reads ω).pull (Oracle.bounded_const _) on_true ?_
  intro w _
  have : |(stockpile x).stage.rateRead w - z.normOre x| ≤ z.countOre x * z.M⁻¹ := by
    fqstd
    change |(∑ i, (F.reader.table w).rate (F.C.offer.slot (.key (x.l.slot i)))) -
        ∑ i, F.rate (.key (x.l.slot i))| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun _ _ => (F.reader.blanket w).fresh _).trans_eq ?_)
    simp [SlotList.size]
  rw [iconst_apply]; trop

theorem stock_rate (ω : Oracle.Eye) (h : z.Fine x) :
    z.normOre x =ₐ[z.G.v] ((stockpile x).rate ω).val := by
  simpa using (stock_reads ω h).approx

theorem stock_joint (ω : Oracle.Eye) (h : z.Fine x) (r : z.Voices a) :
    Reads z ω (z.joint x r) (((stockpile x).duet r).h ω) := by
  rw [show z.joint x r = ((stockpile x).duet r).one.reader from ?_]
  · exact (Scan.recOne ω _ (Stage.Sound.prod (stock_ready h) (stock_ready h))).reads
  · fqstd; funext w
    exact ((Block.Same.tap (offerTwo F x) 1 (fun u => r.code u.1 - r.code u.2)
      (fun u => r.code u.1 - r.code u.2) (fun _ _ => Iff.rfl)).cost (v:=none)
        (F.reader.blanket w).toInvariant).symm

theorem stock_clear {r : z.Voices a} : z.Clear x r ↔ (stockpile x).Clear r := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨stock_ready h, fun ω => by rtrop [k ω, stock_rate ω h,(stock_joint ω h r).approx]⟩
  · rintro ⟨s,k⟩
    have h := stock_fine s
    exact ⟨h, fun ω => by rtrop [k ω, stock_rate ω h,(stock_joint ω h r).approx]⟩

theorem clear_prod {y : z.Ore b} {r s} (hr : z.Clear x r) (hs : z.Clear y s) :
    z.Clear (z.prodOre x y) (z.prodVoice r s) := by
  rw [stock_clear,stock_prod]
  exact (stock_clear.mp hr).pair (stock_clear.mp hs)

open scoped Classical in
/-- The zone of the batch `x` if it is ready, else `⊥`. -/
def lot (x : Batch a) : (C z).Zone a :=
  if h : x.Ready then x.zone h else ⊥

open scoped Classical in
theorem lot_eq {x : Batch a} (h : x.Ready) : lot x = x.zone h := dite_eq_left h

open scoped Classical in
/-- Thus cold zone. -/
def ingot (x : z.Ore a) := lot (stockpile x)

open scoped Classical in
theorem ingot_eq (h : z.Fine x) : ingot x = (stockpile x).zone (stock_ready h) := lot_eq _

open scoped Classical in
theorem legal_ingot (z : Input) :
    Legal (fun (a : z.Reg) (x : z.Ore a) (_ : z.Fine x) => ingot x) := by
  simp +contextual only [ingot_eq]
  legal

open scoped Classical in
theorem prod_ingot {y : z.Ore b} (hx : z.Fine x) (hy : z.Fine y) :
    ingot (z.prodOre x y) = (ingot x).prod (ingot y) := by
  rw [ingot, stock_prod,lot_eq ((stock_ready hx).pair (stock_ready hy)),
    ingot_eq hx,ingot_eq hy]
  exact Batch.zone_pair ..

open scoped Classical in
theorem proj_ingot {y : z.Ore b} (hx : z.Fine x) (f : z.Map a b) (h : ★(Projects x y f)) :
    (ingot x).image f = ingot y := by
  have p : (stockpile x).Project (stockpile y) f := by
    standardize with h; exact prim_project _ h
  rw [ingot_eq hx, ingot, lot_eq (p.ready (stock_ready hx))]
  exact p.image _ _

open scoped Classical in
theorem dim_ingot (h : z.Fine x) :
    z.normOre x =ₐ[z.G.v] (ingot x).dim.val := by
  rw [ingot_eq h,Batch.zone,Batch.sale_dim]
  exact stock_rate _ h

open scoped Classical in
theorem reads_cap {ω : Oracle.Eye} {r : Oracle.Read} {y : z.G.R} {p : Oracle.Worlds → Prop}
    {b : ℝˢ} (h : Reads z ω r y) (hp : On z p)
    (g : ∀ w, p w → r w ≤ₐ[z.G.v] b) : y.val ≤ₐ[z.G.v] b := by
  have k := hp.eval_ale ω h.bounded (Oracle.bounded_const b)
    fun w t => by rw [iconst_apply]; exact g w t
  rw [Oracle.Observer.eval_const] at k
  trop [h.approx]

open scoped Classical in
theorem ht_ingot (h : z.Fine x) :
    (ht (ingot x)).val ≤ₐ[z.G.v] z.feeOre x := by
  rw [ingot_eq h]
  apply reads_cap (Batch.ht_reads ..) on_true
  intro w _
  have : (stockpile x).wallet w ≤ z.feeOre x := by
    fqstd; exact Finset.sum_le_sum fun _ _ => (F.reader.cap w).offer _
  trop

open scoped Classical in
theorem fee_ingot (h : z.Fine x) (f : z.Map a b) :
    Oracle.master.eval (z.feeMap x f) =ₐ[z.G.v] ((ingot x).image f).dim.val := by
  rw [ingot_eq h,show z.feeMap x f = ((stockpile x).scan f).one.reader from by standardize; rfl]
  exact (Batch.sale_record ..).reads.approx

end OAI.NumberTheory.EllipticRank.Forge
