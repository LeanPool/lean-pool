/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureSigns
public import LeanPool.SignedJoinRepair.ClosureMobius

/-!
# Inverting the signed block transform on ordinary bag vertices

The full row masks P,Q identify a fiber. A legal first mask is forced
to Q on their symmetric difference. Its free part is denoted by X.
The same triple P,Q,X labels the block with D = (P △ Q) ∪ X.

This is an index bijection. At that block the transform actually sums
over all the smaller free parts, with the sign of ClosureSigns.phase.
The array inverse uses integer subset inversion in each fiber.
-/

@[expose] public section
namespace ClosureInverse

open ClosureExample ClosureSigns
open ClosureMobius (Included equalRows freePart domain firstSet firstSets)

variable {n : Nat}

/-- Integer tables on all bags, including bags with illegal local states. -/
abbrev Source (n : Nat) := Bag n → Int
/-- Integer tables on all pairs of a domain mask and a block. -/
abbrev Target (n : Nat) := Mask n → Block n → Int

/-! ## Legal source indices -/

/-- The mask of positions where the first bit of the bag is set. -/
def rowsA (x : Bag n) : Mask n := fun i => A (x i)

/-- The bag with first mask U and row masks P and Q. -/
def pack (P Q U : Mask n) : Bag n := fun i => word (U i) (P i) (Q i)

private theorem bits (a b c : Bool) :
    A (word a b c) = a ∧ B (word a b c) = b ∧ C (word a b c) = c := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem pack_A (P Q U : Mask n) : rowsA (pack P Q U) = U :=
  funext fun i => (bits (U i) (P i) (Q i)).1

theorem pack_B (P Q U : Mask n) : rowsB (pack P Q U) = P :=
  funext fun i => (bits (U i) (P i) (Q i)).2.1

theorem pack_C (P Q U : Mask n) : rowsC (pack P Q U) = Q :=
  funext fun i => (bits (U i) (P i) (Q i)).2.2

theorem pack_rows (x : Bag n) : pack (rowsB x) (rowsC x) (rowsA x) = x :=
  funext fun i => coordinates (x i)

theorem legal_iff (x : Bag n) :
    legal x = true ↔ ∀ i, rowsB x i ≠ rowsC x i → rowsA x i = rowsC x i := by
  have test (a b c : Bool) : (a && (b != c)) = (c && !b) ↔ (b ≠ c → a = c) := by
    cases b <;> cases c <;> simp
  rw [legal, every_iff]
  constructor
  · intro h i
    exact (test (A (x i)) (B (x i)) (C (x i))).mp ((allowed_iff (x i)).mp (h i))
  · intro h i
    exact (allowed_iff (x i)).mpr ((test (A (x i)) (B (x i)) (C (x i))).mpr (h i))

theorem legal_pack (P Q U : Mask n) :
    legal (pack P Q U) = true ↔ ∀ i, P i ≠ Q i → U i = Q i := by
  rw [legal_iff, pack_A, pack_B, pack_C]

/-- The full row masks together with the free part of the first mask. -/
def sourceX (x : Bag n) := freePart (equalRows (rowsB x) (rowsC x)) (rowsA x)

theorem sourceX_sub (x : Bag n) : Included (sourceX x) (equalRows (rowsB x) (rowsC x)) :=
  ClosureMobius.freePart_sub _ _

/-- The bag with rows P and Q and first mask given by the union of Q minus P with X. -/
def sourceAt (P Q X : Mask n) : Bag n := pack P Q (firstSet P Q X)

theorem sourceAt_legal {P Q X : Mask n} (hx : Included X (equalRows P Q)) :
    legal (sourceAt P Q X) = true := by
  rw [sourceAt, legal_pack, ← ClosureMobius.legal_face, ClosureMobius.firstSet_eq]
  exact ClosureMobius.attach_face Q hx

theorem sourceX_at {P Q X : Mask n} (hx : Included X (equalRows P Q)) :
    sourceX (sourceAt P Q X) = X := by
  rw [sourceX, sourceAt, pack_B, pack_C, pack_A, ClosureMobius.firstSet_free hx]

theorem sourceAt_rows {x : Bag n} (hx : legal x = true) :
    sourceAt (rowsB x) (rowsC x) (sourceX x) = x := by
  have face := (ClosureMobius.legal_face (rowsB x) (rowsC x) (rowsA x)).mpr
    ((legal_iff x).mp hx)
  rw [sourceAt, sourceX, ClosureMobius.firstSet_eq,
    ClosureMobius.attach_freePart face, pack_rows]

/-! ## Legal target indices and recovery of the full masks -/

/-- The first full row mask obtained by adjoining the exterior mask to the first row. -/
def fullP (p : Block n) := cup p.b p.e
/-- The second full row mask obtained by adjoining the exterior mask to the second row. -/
def fullQ (p : Block n) := cup p.c p.e

/-- The part of the domain where the two reconstructed full rows agree. -/
def blockX (D : Mask n) (p : Block n) : Mask n :=
  freePart (equalRows (fullP p) (fullQ p)) D

theorem blockX_sub (D : Mask n) (p : Block n) :
    Included (blockX D p) (equalRows (fullP p) (fullQ p)) :=
  ClosureMobius.freePart_sub _ _

/-- The block with exterior row P outside D and interior rows P and Q inside D. -/
def makeBlock (D P Q : Mask n) : Block n :=
  ⟨outside D P, inside D P, inside D Q⟩

/-- The block for rows P and Q on their symmetric difference enlarged by X. -/
def blockAt (P Q X : Mask n) := makeBlock (domain P Q X) P Q

theorem project_pack (D P Q U : Mask n) : project D (pack P Q U) = makeBlock D P Q := by
  simp only [project, pack_B, pack_C, makeBlock]

theorem blockAt_valid (P Q X : Mask n) : InBlock (domain P Q X) (blockAt P Q X) := by
  rw [blockAt, ← project_pack (domain P Q X) P Q X]
  exact project_valid _ _

theorem fullP_at (P Q X : Mask n) : fullP (blockAt P Q X) = P := by
  rw [blockAt, ← project_pack (domain P Q X) P Q X]
  exact (split_B (domain P Q X) (pack P Q X)).symm.trans (pack_B P Q X)

theorem agree_outside {P Q X : Mask n} {i : Fin n} (h : domain P Q X i = false) :
    P i = Q i := by
  have aux (a b x : Bool) : (!(a == b) || x) = false → a = b := by
    cases a <;> cases b <;> simp
  exact aux (P i) (Q i) (X i) h

theorem fullQ_at (P Q X : Mask n) : fullQ (blockAt P Q X) = Q := by
  funext i
  cases e : domain P Q X i with
  | false =>
    have agree := agree_outside e
    simp [fullQ, cup, blockAt, makeBlock, inside, outside, e, agree]
  | true => simp [fullQ, cup, blockAt, makeBlock, inside, outside, e]

theorem blockX_at {P Q X : Mask n} (hx : Included X (equalRows P Q)) :
    blockX (domain P Q X) (blockAt P Q X) = X := by
  rw [blockX, fullP_at, fullQ_at]
  funext i
  have aux (a x : Bool) (h : x = true → a = true) : (a && (!a || x)) = x := by
    cases x with
    | false => cases a <;> rfl
    | true => rw [h rfl] <;> rfl
  exact aux (equalRows P Q i) (X i) (hx i)

theorem full_agree {D : Mask n} {p : Block n} (hp : InBlock D p)
    (i : Fin n) (hi : D i = false) : fullP p i = fullQ p i := by
  have hb : p.b i = false := by simpa [hi] using (hp i).2.1
  have hc : p.c i = false := by simpa [hi] using (hp i).2.2
  simp [fullP, fullQ, cup, hb, hc]

theorem domain_back {D : Mask n} {p : Block n} (hp : InBlock D p) :
    domain (fullP p) (fullQ p) (blockX D p) = D := by
  funext i
  cases d : D i with
  | false =>
    have eq := full_agree hp i d
    simp [domain, blockX, freePart, equalRows, eq, d]
  | true =>
    cases h : equalRows (fullP p) (fullQ p) i <;>
      simp [domain, blockX, freePart, h, d]

theorem makeBlock_back {D : Mask n} {p : Block n} (hp : InBlock D p) :
    makeBlock D (fullP p) (fullQ p) = p := by
  have site (i : Fin n) :
      (!(D i) && (p.b i || p.e i)) = p.e i ∧
      (D i && (p.b i || p.e i)) = p.b i ∧
      (D i && (p.c i || p.e i)) = p.c i := by
    cases d : D i with
    | false =>
      have hb : p.b i = false := by simpa [d] using (hp i).2.1
      have hc : p.c i = false := by simpa [d] using (hp i).2.2
      simp [hb, hc]
    | true =>
      have he : p.e i = false := by simpa [d] using (hp i).1
      simp [he]
  exact block_ext (funext fun i => (site i).1) (funext fun i => (site i).2.1)
    (funext fun i => (site i).2.2)

theorem blockAt_back {D : Mask n} {p : Block n} (hp : InBlock D p) :
    blockAt (fullP p) (fullQ p) (blockX D p) = p := by
  rw [blockAt, domain_back hp, makeBlock_back hp]

/-! ## Bijection of index sets, independently of the summation -/

/-- The subtype of bags with a legal state at every position. -/
abbrev Input (n : Nat) := {x : Bag n // legal x = true}
/-- The subtype of pairs whose block is valid for the given domain. -/
abbrev Output (n : Nat) := {v : Mask n × Block n // InBlock v.1 v.2}

/-- The valid output index determined by row masks P and Q and the extra mask X. -/
def label (P Q X : Mask n) : Output n :=
  ⟨(domain P Q X, blockAt P Q X), blockAt_valid P Q X⟩

/-- The output index with the same full rows and free first mask as the legal bag. -/
def toOutput (x : Input n) : Output n := label (rowsB x.val) (rowsC x.val) (sourceX x.val)

/-- The legal bag recovered from the full rows and free mask of an output index. -/
def toInput (v : Output n) : Input n :=
  ⟨sourceAt (fullP v.val.2) (fullQ v.val.2) (blockX v.val.1 v.val.2),
    sourceAt_legal (blockX_sub v.val.1 v.val.2)⟩

theorem toInput_toOutput (x : Input n) : toInput (toOutput x) = x := by
  apply Subtype.ext
  change sourceAt (fullP (blockAt (rowsB x.val) (rowsC x.val) (sourceX x.val)))
    (fullQ (blockAt (rowsB x.val) (rowsC x.val) (sourceX x.val)))
    (blockX (domain (rowsB x.val) (rowsC x.val) (sourceX x.val))
      (blockAt (rowsB x.val) (rowsC x.val) (sourceX x.val))) = x.val
  rw [fullP_at, fullQ_at, blockX_at (sourceX_sub x.val), sourceAt_rows x.property]

theorem toOutput_toInput (v : Output n) : toOutput (toInput v) = v := by
  have hX : sourceX (toInput v).val = blockX v.val.1 v.val.2 :=
    sourceX_at (blockX_sub v.val.1 v.val.2)
  apply Subtype.ext
  apply Prod.ext
  · change domain (rowsB (toInput v).val) (rowsC (toInput v).val)
      (sourceX (toInput v).val) = v.val.1
    rw [hX]
    simp only [toInput, sourceAt, pack_B, pack_C]
    exact domain_back v.property
  · change blockAt (rowsB (toInput v).val) (rowsC (toInput v).val)
      (sourceX (toInput v).val) = v.val.2
    rw [hX]
    simp only [toInput, sourceAt, pack_B, pack_C]
    exact blockAt_back v.property

/-! ## The exact preimage at a valid block coordinate -/

/-- The candidate first masks obtained from subsets of the free part of the domain. -/
def candidates (D : Mask n) (p : Block n) : List (Mask n) :=
  firstSets (fullP p) (fullQ p) (blockX D p)

/-- The bags formed from the reconstructed rows and all candidate first masks. -/
def inputs (D : Mask n) (p : Block n) : List (Bag n) :=
  (candidates D p).map (pack (fullP p) (fullQ p))

theorem mem_candidates {D : Mask n} {p : Block n} (hp : InBlock D p) (U : Mask n) :
    U ∈ candidates D p ↔ legal (pack (fullP p) (fullQ p) U) = true ∧ Included U D := by
  rw [candidates, ClosureMobius.mem_firstSets (blockX_sub D p), domain_back hp, legal_pack]

theorem inputs_nodup (D : Mask n) (p : Block n) : (inputs D p).Nodup := by
  have aux (P Q : Mask n) (us : List (Mask n)) (hu : us.Nodup) :
      (us.map (pack P Q)).Nodup := by
    induction us with
    | nil => exact List.nodup_nil
    | cons u us ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hu
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih tail⟩
      intro hit
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp hit
      have same := congrArg rowsA eq
      rw [pack_A, pack_A] at same
      exact fresh (same ▸ hv)
  exact aux (fullP p) (fullQ p) (candidates D p)
    (ClosureMobius.firstSets_nodup (blockX_sub D p))

theorem visible_iff (D : Mask n) (x : Bag n) :
    visible D x = true ↔ Included (rowsA x) D ∧
      ∀ i, D i = false → rowsB x i = rowsC x i := by
  have site (d : Bool) (w : Word) : shows d w = true ↔
      (A w = true → d = true) ∧ (d = false → B w = C w) := by
    cases d <;> simp [shows]
  rw [visible, every_iff]
  constructor
  · intro h
    exact ⟨fun i => ((site _ _).mp (h i)).1, fun i => ((site _ _).mp (h i)).2⟩
  · rintro ⟨ha, same⟩ i
    exact (site _ _).mpr ⟨ha i, same i⟩

/-- This connects the explicit first-mask summation to the visibility
test and projection used in ClosureSigns.image. -/
theorem mem_inputs {D : Mask n} {p : Block n} (hp : InBlock D p) (x : Bag n) :
    x ∈ inputs D p ↔ legal x = true ∧ visible D x = true ∧ project D x = p := by
  rw [inputs, List.mem_map]
  constructor
  · rintro ⟨U, hu, rfl⟩
    obtain ⟨leg, sub⟩ := (mem_candidates hp U).mp hu
    refine ⟨leg, (visible_iff _ _).mpr ?_, ?_⟩
    · rw [pack_A, pack_B, pack_C]
      exact ⟨sub, full_agree hp⟩
    · rw [project_pack, makeBlock_back hp]
  · rintro ⟨leg, vis, eq⟩
    have hb : rowsB x = fullP p := by
      rw [← eq]
      exact split_B D x
    have hc : rowsC x = fullQ p := by
      rw [← eq]
      exact split_C vis
    have same : pack (fullP p) (fullQ p) (rowsA x) = x := by
      rw [← hb, ← hc, pack_rows]
    refine ⟨rowsA x, (mem_candidates hp _).mpr ⟨?_, ((visible_iff D x).mp vis).1⟩, same⟩
    rw [same]
    exact leg

/-! ## Forward and inverse transforms on tables with ambient domains -/

/-- The source table as a function of the first mask with both row masks fixed. -/
def fiber (f : Source n) (P Q : Mask n) : ClosureMobius.Table n :=
  fun U => f (pack P Q U)

/-- The sign of each block indexed by the extra mask for fixed rows P and Q. -/
def rowPhase (P Q : Mask n) : ClosureMobius.Table n :=
  fun X => phase (blockAt P Q X)

/-- The target values indexed by the extra mask with both full row masks fixed. -/
def collect (g : Target n) (P Q : Mask n) : ClosureMobius.Table n :=
  fun X => g (domain P Q X) (blockAt P Q X)

theorem rowPhase_unit (P Q X : Mask n) (_ : Included X (equalRows P Q)) :
    rowPhase P Q X * rowPhase P Q X = 1 :=
  phase_square (blockAt P Q X)

/-- Formula (14) at D,p, summing only the allowed first masks. -/
def transform (f : Source n) : Target n := fun D p =>
  phase p * ClosureMobius.total (candidates D p) (fiber f (fullP p) (fullQ p))

/-- Recover a bag entry by removing the phase and inverting the subset
sum over the complement of the symmetric difference of its two rows. -/
def inverse (g : Target n) : Source n := fun x =>
  ClosureMobius.signedDecode (rowsB x) (rowsC x) (rowPhase (rowsB x) (rowsC x))
    (collect g (rowsB x) (rowsC x)) (rowsA x)

theorem transform_sum (f : Source n) (D : Mask n) (p : Block n) :
    transform f D p = phase p * ((inputs D p).map f).sum := by
  simp only [transform, ClosureMobius.total, inputs, List.map_map, Function.comp_def]
  rfl

theorem transform_congr {f g : Source n} (h : ∀ x, legal x = true → f x = g x) :
    transform f = transform g := by
  funext D p
  unfold transform
  apply congrArg (fun t : Int => phase p * t)
  apply ClosureMobius.total_congr
  intro U hU
  have good := (ClosureMobius.mem_firstSets (blockX_sub D p) U).mp hU
  exact h _ ((legal_pack _ _ _).mpr good.1)

theorem inverse_congr {g h : Target n} (eq : ∀ D p, InBlock D p → g D p = h D p) :
    inverse g = inverse h := by
  have same : collect g = collect h := by
    funext P Q X
    exact eq _ _ (blockAt_valid P Q X)
  funext x
  simp only [inverse, same]

/-- The forward transform at the actual block belonging to a fiber.
This equation only requires X to be supported on the free sites. -/
theorem collect_transform (f : Source n) {P Q X : Mask n} (hx : Included X (equalRows P Q)) :
    collect (transform f) P Q X =
      ClosureMobius.signedEncode P Q (rowPhase P Q) (fiber f P Q) X := by
  simp only [collect, transform, candidates, fullP_at, fullQ_at, blockX_at hx,
    ClosureMobius.signedEncode, rowPhase]

theorem transform_at (f : Source n) {D : Mask n} {p : Block n} (hp : InBlock D p) :
    transform f D p = ClosureMobius.signedEncode (fullP p) (fullQ p)
      (rowPhase (fullP p) (fullQ p)) (fiber f (fullP p) (fullQ p)) (blockX D p) := by
  rw [← collect_transform f (blockX_sub D p), collect, domain_back hp, blockAt_back hp]

theorem fiber_inverse (g : Target n) (P Q : Mask n) :
    fiber (inverse g) P Q = ClosureMobius.signedDecode P Q (rowPhase P Q) (collect g P Q) := by
  funext U
  rw [fiber, inverse, pack_A, pack_B, pack_C]

theorem inverse_transform (f : Source n) {x : Bag n} (hx : legal x = true) :
    inverse (transform f) x = f x := by
  have table (P Q X : Mask n) (hX : Included X (equalRows P Q)) :
      collect (transform f) P Q X = rowPhase P Q X *
        ClosureMobius.total (ClosureMobius.subsets X)
          (fun Y => fiber f P Q (firstSet P Q Y)) := by
    rw [collect_transform f hX]
    simp only [ClosureMobius.signedEncode, firstSets, ClosureMobius.total,
      List.map_map, Function.comp_def]
  have recovered := ClosureMobius.recover_signed (rowsB x) (rowsC x)
    (fiber f (rowsB x) (rowsC x)) (collect (transform f) (rowsB x) (rowsC x))
    (rowPhase (rowsB x) (rowsC x)) (rowPhase_unit (rowsB x) (rowsC x))
    (table (rowsB x) (rowsC x))
    (rowsA x) ((legal_iff x).mp hx)
  exact recovered.trans (congrArg f (pack_rows x))

theorem transform_inverse (g : Target n) {D : Mask n} {p : Block n} (hp : InBlock D p) :
    transform (inverse g) D p = g D p := by
  rw [transform_at (inverse g) hp, fiber_inverse,
    ClosureMobius.signed_right (fullP p) (fullQ p) (rowPhase (fullP p) (fullQ p))
      (collect g (fullP p) (fullQ p)) (rowPhase_unit (fullP p) (fullQ p))
      (blockX D p) (blockX_sub D p),
    collect, domain_back hp, blockAt_back hp]

/-! ## Integer functions on just the two legal index types -/

/-- Complete a function to the ambient type by choosing a legal index
with the same full rows and free mask. Values at illegal indices are
never queried in a valid summation. -/
def extendInput (f : Input n → Int) : Source n := fun x =>
  f ⟨sourceAt (rowsB x) (rowsC x) (sourceX x), sourceAt_legal (sourceX_sub x)⟩

/-- The ambient extension formed by rebuilding a valid index from the rows and free mask. -/
def extendOutput (g : Output n → Int) : Target n := fun D p =>
  g (label (fullP p) (fullQ p) (blockX D p))

theorem extendInput_at (f : Input n → Int) {x : Bag n} (hx : legal x = true) :
    extendInput f x = f ⟨x, hx⟩ :=
  congrArg f (Subtype.ext (sourceAt_rows hx))

theorem extendOutput_at (g : Output n → Int) {D : Mask n} {p : Block n}
    (hp : InBlock D p) : extendOutput g D p = g ⟨(D, p), hp⟩ := by
  unfold extendOutput
  apply congrArg g
  apply Subtype.ext
  exact Prod.ext (domain_back hp) (blockAt_back hp)

/-- The signed subset transform from legal bags to valid block coordinates. -/
def forward (f : Input n → Int) (v : Output n) : Int :=
  transform (extendInput f) v.val.1 v.val.2

/-- The inverse signed subset transform from valid block data to legal bags. -/
def backward (g : Output n → Int) (x : Input n) : Int :=
  inverse (extendOutput g) x.val

theorem backward_forward (f : Input n → Int) : backward (forward f) = f := by
  have h : inverse (extendOutput (forward f)) = inverse (transform (extendInput f)) := by
    apply inverse_congr
    intro D p hp
    exact extendOutput_at (forward f) hp
  funext x
  exact (congrFun h x.val).trans
    ((inverse_transform (extendInput f) x.property).trans (extendInput_at f x.property))

theorem forward_backward (g : Output n → Int) : forward (backward g) = g := by
  have h : transform (extendInput (backward g)) = transform (inverse (extendOutput g)) := by
    apply transform_congr
    intro x hx
    exact extendInput_at (backward g) hx
  funext v
  exact (congrFun (congrFun h v.val.1) v.val.2).trans
    ((transform_inverse (extendOutput g) v.property).trans (extendOutput_at g v.property))

/-- A two-sided inverse for every integer table, with no support or
homogeneity hypotheses on these legal index types. -/
theorem two_sided (n : Nat) :
    (∀ f : Input n → Int, backward (forward f) = f) ∧
    (∀ g : Output n → Int, forward (backward g) = g) :=
  ⟨backward_forward, forward_backward⟩

/-! ## A single supported coefficient in the summation formula -/

private theorem sum_zero (us : List (Bag n)) (f : Source n) (h : ∀ y ∈ us, f y = 0) :
    (us.map f).sum = 0 := by
  induction us with
  | nil => rfl
  | cons y us ih =>
    rw [List.map_cons, List.sum_cons, h y (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), Int.zero_add]

private theorem sum_one (us : List (Bag n)) (x : Bag n) (f : Source n)
    (nd : us.Nodup) (hx : x ∈ us) (away : ∀ y, y ≠ x → f y = 0) :
    (us.map f).sum = f x := by
  induction us with
  | nil => cases hx
  | cons y us ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    by_cases eq : y = x
    · subst y
      have no : ∀ z ∈ us, f z = 0 := by
        intro z hz
        exact away z (fun e => fresh (e ▸ hz))
      rw [sum_zero us f no, Int.add_zero]
    · have hit := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      rw [away y eq, Int.zero_add, ih rest hit]

/-- At a point, the coefficient in the visible block is exactly the
weight used by ClosureSigns.image. All other valid entries vanish. -/
theorem transform_point {x : Bag n} (hx : legal x = true) (f : Source n)
    (away : ∀ y, y ≠ x → f y = 0) {D : Mask n} {p : Block n} (hp : InBlock D p) :
    ((visible D x = true ∧ project D x = p) → transform f D p = f x * phase p) ∧
    (¬ (visible D x = true ∧ project D x = p) → transform f D p = 0) := by
  constructor
  · intro hit
    have mem := (mem_inputs hp x).mpr ⟨hx, hit⟩
    rw [transform_sum, sum_one _ x f (inputs_nodup D p) mem away, Int.mul_comm]
  · intro miss
    have no : ∀ y ∈ inputs D p, f y = 0 := by
      intro y hy
      apply away y
      intro e
      subst y
      exact miss ((mem_inputs hp x).mp hy).2
    rw [transform_sum, sum_zero _ f no, Int.mul_zero]

end ClosureInverse
end
