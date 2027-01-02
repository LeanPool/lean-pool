/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Fabric
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Ledger
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Capacity.Spot

/-!
# Contracting a network with new-site kernels

For resource duality of EllipticRank.Star.Capacity type. Here many new sites.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Tile

variable {K S I : Type} [Field K] [Fintype I]

open scoped Classical in
lemma expose_payload [Finite S] {X Y A J : Type} [Fintype A] [Fintype X]
    {L : Layout (S ⊕ I) A} {T : A → K} (L' : Layout S X) (T' : X → K)
    {M : Layout S Y} {U : Y → K} (r : L.Res T (M.map Sum.inl) U)
    (e : X → A) (h : ∀ (g : A → K), ∑ a, T a * g a = ∑ x, T' x * g (e x))
    (hl : ∀ s x y, L'.rel s x y → L.rel (.inl s) (e x) (e y))
    (j : X → I → J)
    (hr : ∀ i x y, j x i = j y i → L.rel (.inr i) (e x) (e y)) :
    ∃ v : I → J → K, L'.Res (fun x => T' x * ∏ i, v i (j x i)) M U := by
  cases nonempty_fintype S
  obtain ⟨k,hk,r⟩ := (Layout.res_iff ..).mp r
  obtain ⟨c,g,hg,eq⟩ := hk.factor Finset.univ (by simp)
  have fac (i) : Function.FactorsThrough (fun xy : X × Y => g (.inr i) (e xy.1,xy.2))
      (fun xy => j xy.1 i) := fun _ _ h => hg _ _ _ ⟨hr i _ _ h,by simp⟩
  choose v hv using fun i => (Function.factorsThrough_iff _).mp (fac i)
  let ker (xy : X × Y) := c * ∏ s, g (.inl s) (e xy.1,xy.2)
  refine ⟨v,(Layout.res_iff ..).mpr ⟨ker, ?_,fun y => ?_⟩⟩
  · refine ⟨Finset.univ,c,_,?_,fun _ => rfl⟩
    exact fun s _ _ h => hg _ _ _ ⟨hl s _ _ h.1, by simpa using h.2⟩
  rw [r,h (fun a => k (a,y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e' (i) : g (.inr i) (e x,y) = v i (j x i) := congrFun (hv i) (x,y)
  simp only [eq,Fintype.prod_sum_type,e',ker]
  ring

open scoped Classical in
/-- The placement sending `none` to `o` on the old sites and `some i` to the new site `i`. -/
@[expose] public def star (o : S) : Option I → S ⊕ I := Option.elim' (.inl o) Sum.inr

open scoped Classical in
/-- The object with a shared `C` label on a star times `D` edges from each old site `f i` to new
site `i`. -/
def resource (K : Type) [Field K] (o : S) (f : I → S)
    (C D : Type) [Finite C] [Finite D] : Obj K (S ⊕ I) :=
  (Raw.label K (star o) C).obj * ∏ i, (Raw.edge K (.inl (f i)) (.inr i) D).obj

variable (K) (o : S) (f : I → S)

open scoped Classical in
lemma resource_pow (C D : Type) [Finite C] [Finite D] (k : ℕ) :
    resource K o f C D ^ k = resource K o f (Fin k → C) (Fin k → D) := by
  unfold resource
  simp_rw [mul_pow, ← Finset.prod_pow, Raw.label_pow, Raw.edge_pow]

open scoped Classical in
/-- Index data for the resource network: a `C` value on the star and a pair of `D` values for each
edge. -/
abbrev Cells (I C D : Type) := (Option I → C) × (I → D × D)

variable {C D : Type}

open scoped Classical in
/-- The tensor of the shared label times the wires. -/
def net : Cells I C D → K :=
  tmul (shared _ _ _) (tpi fun _ => wire _ _)

open scoped Classical in
/-- The diagonal cell determined by `x`. -/
def mark (x : C × (I → D)) : Cells I C D :=
  (fun _ => x.1, fun i => (x.2 i,x.2 i))

variable [Fintype C] [Fintype D]

open scoped Classical in
lemma net_sum (g : Cells I C D → K) :
    ∑ a, net K a * g a = ∑ x, g (mark x) := by
  symm
  refine Fintype.sum_of_injective mark ?_ _ _ ?_ ?_
  · exact Function.LeftInverse.injective
      (g := fun a => (a.1 none, fun i => (a.2 i).1)) (fun _ => rfl)
  · intro a ha
    suffices net K a = 0 by rw [this,zero_mul]
    simp only [net, tmul_apply, shared, tpi_apply, wire, Finset.prod_boole, Finset.mem_univ,
        forall_const, mul_ite, mul_one, mul_zero, ite_eq_right_iff, one_ne_zero, imp_false,
        not_forall]
    intro hd
    by_contra! hc
    exact ha ⟨(a.1 none, fun i => (a.2 i).1),
      Prod.ext (funext fun _ => hc ..) (funext fun i => Prod.ext rfl (hd i))⟩
  · simp [net,shared,wire,mark]

open scoped Classical in
/-- The layout of the network: the shared star times a wire for each `i`. -/
abbrev cellLay (C D : Type) : Layout (S ⊕ I) (Cells I C D) :=
  (Layout.shared (star o) C).prod
    (.pi fun i => .wire (.inl (f i)) (.inr i) D)

omit [Fintype C] [Fintype D] in
open scoped Classical in
lemma resource_entry [Finite C] [Finite D] :
    resource K o f C D = entry (cellLay o f C D) (net K) := by
  cases nonempty_fintype C
  cases nonempty_fintype D
  rw [net,cellLay,entry_mul,entry_pi]
  rfl

omit [Fintype C] [Fintype D] in
open scoped Classical in
lemma resource_contract [Finite C] [Finite D] [Finite S] {x y : Obj K S}
    (r : (Obj.map Sum.inl x * resource K o f C D).Res (Obj.map Sum.inl y)) :
    ∃ v, (x * entry (loom o f C D) (fabric v)).Res y := by
  cases nonempty_fintype C
  cases nonempty_fintype D
  cases nonempty_fintype S
  obtain ⟨X,rfl⟩ := x.exists_rep
  obtain ⟨Y,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite X.X
  change (Obj.map Sum.inl (entry _ _) * _).Res (Obj.map Sum.inl (entry _ _)) at r
  rw [← entry_map, ← entry_map, resource_entry, ← entry_mul,entry_res] at r
  refine (expose_payload (X.lay.prod (loom o f C D)) (fun x => X.val x.1) r
    (fun x => (x.1, mark x.2)) ?_ ?_ (fun x i => (x.2.1,x.2.2 i)) ?_).elim fun v hv =>
      ⟨fun i c d => v i (c,d),hv⟩
  · intro g
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [tmul_apply, mul_assoc, ← Finset.mul_sum]
    rw [net_sum _ (fun a => g (x,a))]
  · intro s x y h
    simpa [loom,cellLay,mark,star,Layout.shared,Layout.wire,Option.forall] using h
  · intro i x y h
    simpa [cellLay,mark,star,Layout.shared,Layout.wire,Option.forall] using h

open OAI.NumberTheory.EllipticRank.Star.Capacity
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

open scoped Classical in
theorem extend {S T : Type} (p : Spot S) (g : S → T) (w : Obj ℚ T)
    (d : ℝ) (dpos : 0 < d)
    (h : ∀ (k : ℕ) x y, (Obj.map g x * w ^ k).Res (Obj.map g y) → p.q y ≤ p.q x * d ^ k) :
    ∃ q : Spot T, (∀ x, q.q (Obj.map g x) = p.q x) ∧ q.q w ≤ d := by
  let offer : Offers p g := {
    cheap z a := ∃ (k : ℕ) (x : Obj ℚ S), x ≠ 0 ∧ z = Obj.map g x * w^k ∧ a = p.q x * d^k
    pos := by
      rintro _ _ ⟨k,x,hx,-,rfl⟩; exact mul_pos (p.pos hx) (pow_pos dpos _)
    mul := by
      rintro _ _ _ _ ⟨k,x,hx,rfl,rfl⟩ ⟨l,y,hy,rfl,rfl⟩
      refine ⟨k+l,x*y,mul_ne_zero hx hy, ?_, ?_⟩ <;> rw [map_mul,pow_add,mul_mul_mul_comm]
    old {_} hx := ⟨0,_,hx, by simp⟩
    sound := by rintro _ _ _ ⟨k,x,-,rfl,rfl⟩; exact h k x _
  }
  obtain ⟨q,e,c⟩ := offer.extend
  exact ⟨q,e,c _ _ ⟨1,1,one_ne_zero,by simp⟩⟩

open scoped Classical in
/-- The ice obtained from the rate price of a spot. -/
def quoteIce {S : Type} (q : Spot S) : Ice S ℚ := Ice.ofPrice q.rate

open scoped Classical in
lemma quoteIce_entry {S X : Type} [Finite X] (q : Spot S) (L : Layout S X) (T) :
    q.q (entry L T) = expBot ((quoteIce q).val L T) := q.lot_q L T

open scoped Classical in
lemma quoteIce_edge {S : Type} (q : Spot S) (x y : S) (D : Type) [Finite D] [Nonempty D] :
    q.q (Raw.edge ℚ x y D).obj =
      Real.exp ((quoteIce q).dist x y * Real.log (Nat.card D)) := by
  change q.q (entry _ _) = _
  rw [quoteIce_entry, QPrice.val_wire, expBot_coe]

open scoped Classical in
lemma quoteIce_label {S I : Type} [Fintype I] [Nonempty I] (q : Spot S)
    (g : I → S) (C : Type) [Finite C] [Nonempty C] :
    q.q (Raw.label ℚ g C).obj =
      Real.exp (((quoteIce q).pull g).width Finset.univ * Real.log (Nat.card C)) := by
  change q.q (entry _ _) = _
  rw [quoteIce_entry, ← Ice.price_val, (quoteIce q).price.val_shared, expBot_coe,
    QPrice.pull_width]

open scoped Classical in
/-- Boolean strings of length `n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

open scoped Classical in
lemma log_bits (n : ℕ) : Real.log (Nat.card (Bits n)) = n * Real.log 2 := by
  simp [Bits]

open scoped Classical in
lemma card_bits (k n : ℕ) : Nat.card (Fin k → Bits n) = 2 ^ (k * n) := by
  simp [Bits,pow_mul']

open scoped Classical in
/-- The quantity `log 2` times `a` star widths plus `b` times the sum of the edge distances. -/
@[expose] public def bill (q : Ice (S ⊕ I) ℚ) (a b : ℕ) : ℝ :=
  (a * (q.pull (star o)).width Finset.univ +
    b * ∑ i, q.dist (.inl (f i)) (.inr i)) * Real.log 2

open scoped Classical in
lemma resource_bill (q : Spot (S ⊕ I)) (a b : ℕ) :
    q.q (resource ℚ o f (Bits a) (Bits b)) = Real.exp (bill o f (quoteIce q) a b) := by
  rw [resource,map_mul,map_prod,quoteIce_label]
  simp_rw [quoteIce_edge, log_bits]
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_mul, bill]
  congr 1
  ring

open scoped Classical in
public lemma finite_dual [Finite S] (p : Ice S ℚ) (a b : ℕ) (c : ℝ)
    (h : ∀ k : ℕ, Cap p o f (k*a) (k*b) (k*c)) :
    ∃ q : Ice (S ⊕ I) ℚ, (∀ x y, q.dist (.inl x) (.inl y) = p.dist x y) ∧
      bill o f q a b ≤ c := by
  cases nonempty_fintype S
  have : Nonempty S := ⟨o⟩
  refine (extend (bank p.price) Sum.inl (resource ℚ o f (Bits a) (Bits b))
    _ (Real.exp_pos c) ?_).elim ?_
  · intro k x y r
    rw [resource_pow] at r
    obtain ⟨v,hv⟩ := resource_contract ℚ o f r
    refine ((bank p.price).res hv).trans ?_
    rw [map_mul, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left ?_ ((bank p.price).nonneg _)
    rw [← expBot_coe]
    exact expBot_le_expBot.mpr ((p.val_le_real ..).trans (WithBot.coe_le_coe.mpr
      (h k _ _ (card_bits ..) (card_bits ..) v)))
  · rintro q ⟨e,cheap⟩
    rw [resource_bill, Real.exp_le_exp] at cheap
    have ext {X : Type} [Finite X] (L : Layout S X) (T) :
        ((quoteIce q).pull Sum.inl).val L T = p.val L T := by
      rw [QPrice.pull_val]
      apply expBot_injective
      rw [← quoteIce_entry, entry_map,e]
      rfl
    refine ⟨_,fun x y => ?_,cheap⟩
    rw [← QPrice.pull_dist]
    simp only [QPrice.dist,QPrice.width,QPrice.real,ext]

end OAI.NumberTheory.BSD.RADCOM.TPM.Tile
