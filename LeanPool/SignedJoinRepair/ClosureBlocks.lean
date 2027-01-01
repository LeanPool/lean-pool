/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureSigns
public import LeanPool.SignedJoinRepair.ClosureArrays

/-!
# The signed block transform on integer arrays

The source and target presentations below are finite addition trees.
Block labels are encoded by the three bits e,b,c solely to reuse the
tree type and the enumeration. Their multiplication uses the exterior
crossing of ClosureSigns.blockSign, not the source multiplication.
The array operations are separate finite sums over labels. The bridge
theorems are unconditional with respect to cancellation in either tree.
-/

@[expose] public section
namespace ClosureBlocks
open ClosureExample ClosureArrays ClosureSigns

variable {n : Nat}

/-- An integer coefficient for every block label on n sites. -/
abbrev BlockTable (n : Nat) := Block n → Int

/-- The bag encoding the three masks e, b and c as the bits of each word. -/
def pack (u : Block n) : Bag n := fun i => word (u.e i) (u.b i) (u.c i)
/-- The block whose masks e, b and c are the A, B and C bits of the bag. -/
def unpack (x : Bag n) : Block n := ⟨fun i => A (x i), rowsB x, rowsC x⟩

theorem pack_unpack (x : Bag n) : pack (unpack x) = x :=
  funext fun i => coordinates (x i)

theorem unpack_pack (u : Block n) : unpack (pack u) = u := by
  have bits : ∀ a b c : Bool, A (word a b c) = a ∧ B (word a b c) = b ∧ C (word a b c) = c := by
    intro a b c
    cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl, rfl⟩
  have site (i : Fin n) := bits (u.e i) (u.b i) (u.c i)
  exact block_ext (funext fun i => (site i).1) (funext fun i => (site i).2.1)
    (funext fun i => (site i).2.2)

theorem pack_inj {u v : Block n} (h : pack u = pack v) : u = v :=
  (unpack_pack u).symm.trans ((congrArg unpack h).trans (unpack_pack v))

theorem unpack_inj {x y : Bag n} (h : unpack x = unpack y) : x = y :=
  (pack_unpack x).symm.trans ((congrArg pack h).trans (pack_unpack y))

/-- The list of all block labels on m sites, each appearing exactly once. -/
def blocks (m : Nat) := (bags m).map unpack

theorem blocks_full (u : Block n) : u ∈ blocks n :=
  List.mem_map.mpr ⟨pack u, bags_full _, unpack_pack u⟩

theorem blocks_nodup (m : Nat) : (blocks m).Nodup := by
  have aux : ∀ xs : List (Bag m), xs.Nodup → (xs.map unpack).Nodup := by
    intro xs
    induction xs with
    | nil => exact fun _ => List.nodup_nil
    | cons x xs ih =>
      intro hn
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih ht⟩
      intro h
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
      exact hx (unpack_inj eq ▸ hy)
  exact aux _ (bags_nodup m)

/-- The Boolean equality test for block labels via their packed bags. -/
def blockHit (p q : Block n) := hit (pack p) (pack q)

theorem blockHit_iff (p q : Block n) : blockHit p q = true ↔ p = q := by
  rw [blockHit, hit_iff]
  exact ⟨pack_inj, congrArg pack⟩

/-- The block table with coefficient w at p and zero elsewhere. -/
def blockPoint (w : Int) (p : Block n) : BlockTable n := fun u => if blockHit p u then w else 0
/-- The table with zero coefficient at every block label on m sites. -/
def blockZero (m : Nat) : BlockTable m := fun _ => 0
/-- Pointwise addition of integer tables on block labels. -/
def blockPlus (f g : BlockTable n) : BlockTable n := fun p => f p + g p
/-- Multiplication of each block coefficient by the integer a. -/
def blockScale (a : Int) (f : BlockTable n) : BlockTable n := fun p => a * f p
/-- The block table equal to one at the triple of empty masks and zero elsewhere. -/
def blockOne (m : Nat) := blockPoint 1 (unitBlock m)
/-- Every nonzero coefficient has e supported outside D and b and c supported inside D. -/
def InScope (D : Mask n) (f : BlockTable n) : Prop := ∀ p, f p ≠ 0 → InBlock D p

theorem blockPoint_here (w : Int) (p : Block n) : blockPoint w p p = w :=
  point_here w (pack p)

theorem blockPoint_away (w : Int) {p q : Block n} (h : p ≠ q) : blockPoint w p q = 0 :=
  point_away w (fun e => h (pack_inj e))

/-! ## Target presentations and their evaluation -/

/-- The encoding of a block term by packing its label and leaving the zero term fixed. -/
def encode : BlockTerm n → Term n
  | .zero => .zero
  | .basis w p => .basis w (pack p)

/-- The decoding of a term by unpacking its bag and leaving the zero term fixed. -/
def decode : Term n → BlockTerm n
  | .zero => .zero
  | .basis w x => .basis w (unpack x)

theorem decode_encode (t : BlockTerm n) : decode (encode t) = t := by
  cases t with
  | zero => rfl
  | basis w p => rw [encode, decode, unpack_pack]

theorem encode_decode (t : Term n) : encode (decode t) = t := by
  cases t with
  | zero => rfl
  | basis w x => rw [decode, encode, pack_unpack]

/-- The signed block product of two packed terms, returned in packed form. -/
def blockOp (s t : Term n) := encode (times (decode s) (decode t))
/-- The expansion of two addition trees using the signed block product on leaves. -/
def blockExpand (p q : Poly n) := expand blockOp p q
/-- The net coefficient of an addition tree at each packed block label. -/
def blockValue (p : Poly n) : BlockTable n := fun u => value p (pack u)
/-- The canonical addition tree of a block table using packed labels. -/
def blockPresent (f : BlockTable n) := present (fun x => f (unpack x))

theorem blockValue_add (p q : Poly n) :
    blockValue (.add p q) = blockPlus (blockValue p) (blockValue q) := rfl

theorem blockValue_zero : blockValue (.atom (.zero : Term n)) = blockZero n := rfl

theorem blockValue_encoded (w : Int) (u : Block n) :
    blockValue (.atom (encode (.basis w u))) = blockPoint w u := rfl

theorem blockValue_basis (w : Int) (x : Bag n) :
    blockValue (.atom (.basis w x)) = blockPoint w (unpack x) := by
  funext u
  change point w x (pack u) = point w (pack (unpack x)) (pack u)
  rw [pack_unpack]

theorem blockValue_present (f : BlockTable n) : blockValue (blockPresent f) = f := by
  funext u
  unfold blockValue blockPresent
  rw [value_present, unpack_pack]

theorem blockValue_iff (p q : Poly n) : blockValue p = blockValue q ↔ value p = value q := by
  constructor
  · intro h
    funext x
    have e := congrFun h (unpack x)
    unfold blockValue at e
    rw [pack_unpack] at e
    exact e
  · intro h
    exact funext fun u => congrFun h (pack u)

/-! ## The target product, defined directly by its signed coefficients -/

/-- The signed contribution at u of the block pair p and q with weights a and b. -/
def blockSummand (u p q : Block n) (a b : Int) : Int :=
  if can p q && blockHit (merge p q) u then a * b * blockSign p q else 0

/-- The signed convolution over block pairs with disjoint corresponding masks. -/
def blockMul (f g : BlockTable n) : BlockTable n := fun u =>
  isum (blocks n) (fun p => isum (blocks n) (fun q => blockSummand u p q (f p) (g q)))

theorem summand_left_zero (u p q : Block n) (b : Int) :
    blockSummand u p q 0 b = 0 := by simp [blockSummand]

theorem summand_right_zero (u p q : Block n) (a : Int) :
    blockSummand u p q a 0 = 0 := by simp [blockSummand]

theorem blockMul_zero_left (g : BlockTable n) : blockMul (blockZero n) g = blockZero n := by
  funext u
  unfold blockMul blockZero
  apply isum_zero
  intro p _
  apply isum_zero
  intro q _
  exact summand_left_zero u p q (g q)

theorem blockMul_zero_right (f : BlockTable n) : blockMul f (blockZero n) = blockZero n := by
  funext u
  unfold blockMul blockZero
  apply isum_zero
  intro p _
  apply isum_zero
  intro q _
  exact summand_right_zero u p q (f p)

theorem blockMul_add_left (f g h : BlockTable n) :
    blockMul (blockPlus f g) h = blockPlus (blockMul f h) (blockMul g h) := by
  funext u
  unfold blockMul blockPlus
  rw [← isum_add]
  apply isum_congr
  intro p
  rw [← isum_add]
  apply isum_congr
  intro q
  unfold blockSummand
  cases (can p q && blockHit (merge p q) u) <;> simp [Int.add_mul]

theorem blockMul_add_right (f g h : BlockTable n) :
    blockMul f (blockPlus g h) = blockPlus (blockMul f g) (blockMul f h) := by
  funext u
  unfold blockMul blockPlus
  rw [← isum_add]
  apply isum_congr
  intro p
  rw [← isum_add]
  apply isum_congr
  intro q
  unfold blockSummand
  cases (can p q && blockHit (merge p q) u) <;> simp [Int.mul_add, Int.add_mul]

theorem blockMul_point (u p q : Block n) (a b : Int) :
    blockMul (blockPoint a p) (blockPoint b q) u = blockSummand u p q a b := by
  let H := fun x y => blockSummand u x y (blockPoint a p x) (blockPoint b q y)
  have outer (x : Block n) (e : x ≠ p) : isum (blocks n) (H x) = 0 := by
    apply isum_zero
    intro y _
    unfold H
    rw [blockPoint_away a (Ne.symm e), summand_left_zero]
  have inner (y : Block n) (e : y ≠ q) : H p y = 0 := by
    unfold H
    rw [blockPoint_away b (Ne.symm e), summand_right_zero]
  change isum (blocks n) (fun x => isum (blocks n) (H x)) = _
  rw [isum_single _ p (blocks_nodup n) (blocks_full p) (fun x => isum (blocks n) (H x)) outer,
    isum_single _ q (blocks_nodup n) (blocks_full q) (H p) inner]
  unfold H
  rw [blockPoint_here, blockPoint_here]

theorem blockValue_times (u p q : Block n) (a b : Int) :
    blockValue (.atom (encode (times (.basis a p) (.basis b q)))) u =
      blockSummand u p q a b := by
  rw [times, blockSummand]
  cases can p q <;> rfl

theorem blockValue_expand (p q : Poly n) :
    blockValue (blockExpand p q) = blockMul (blockValue p) (blockValue q) := by
  unfold blockExpand
  induction p with
  | add p r hp hr =>
    rw [expand, blockValue_add, hp, hr, blockValue_add, blockMul_add_left]
  | atom a =>
    induction q with
    | add q r hq hr =>
      change blockValue (.add (expand blockOp (.atom a) q) (expand blockOp (.atom a) r)) = _
      rw [blockValue_add, hq, hr, blockValue_add, blockMul_add_right]
    | atom b =>
      cases a with
      | zero =>
        rw [blockValue_zero, blockMul_zero_left] <;> cases b <;> rfl
      | basis w x =>
        cases b with
        | zero => rw [blockValue_zero, blockMul_zero_right] <;> rfl
        | basis v y =>
          rw [blockValue_basis, blockValue_basis]
          funext u
          exact (blockValue_times u (unpack x) (unpack y) w v).trans
            (blockMul_point u (unpack x) (unpack y) w v).symm

theorem blockExpand_congr {p p' q q' : Poly n}
    (hp : blockValue p = blockValue p') (hq : blockValue q = blockValue q') :
    blockValue (blockExpand p q) = blockValue (blockExpand p' q') := by
  rw [blockValue_expand, blockValue_expand, hp, hq]

theorem blockMul_valid {D : Mask n} {f g : BlockTable n} (hf : InScope D f) (hg : InScope D g) :
    InScope D (blockMul f g) := by
  intro u hu
  apply Classical.byContradiction
  intro bad
  apply hu
  unfold blockMul
  apply isum_zero
  intro p _
  apply isum_zero
  intro q _
  by_cases hp : f p = 0
  · rw [hp, summand_left_zero]
  by_cases hq : g q = 0
  · rw [hq, summand_right_zero]
  have no : ¬ (can p q && blockHit (merge p q) u) = true := by
    intro h
    simp only [Bool.and_eq_true] at h
    have eq := (blockHit_iff _ _).mp h.2
    exact bad (eq ▸ merge_valid (hf p hp) (hg q hq))
  rw [blockSummand, ite_eq_right no]

/-! ## Transform coefficients and linearity -/

/-- The test that x is visible for D and projects to the block label u. -/
def fiber (D : Mask n) (u : Block n) (x : Bag n) :=
  visible D x && blockHit (project D x) u

theorem fiber_iff (D : Mask n) (u : Block n) (x : Bag n) :
    fiber D u x = true ↔ visible D x = true ∧ project D x = u := by
  rw [fiber, Bool.and_eq_true, blockHit_iff]

/-- The sum over each visible projection fiber multiplied by the phase of its block. -/
def tau (D : Mask n) (f : Table n) : BlockTable n := fun u =>
  phase u * isum (bags n) (fun x => if fiber D u x then f x else 0)

theorem tau_formula (D : Mask n) (f : Table n) (u : Block n) :
    tau D f u = phase u * isum (bags n)
      (fun x => if visible D x && blockHit (project D x) u then f x else 0) := rfl

theorem tau_valid (D : Mask n) (f : Table n) : InScope D (tau D f) := by
  intro u hu
  apply Classical.byContradiction
  intro bad
  apply hu
  have vanish (x : Bag n) (_ : x ∈ bags n) : (if fiber D u x then f x else 0) = 0 := by
    have no : ¬ fiber D u x = true := by
      intro h
      have e := ((fiber_iff D u x).mp h).2
      exact bad (e ▸ project_valid D x)
    exact ite_eq_right no
  rw [tau, isum_zero (bags n) (fun x => if fiber D u x then f x else 0) vanish, Int.mul_zero]

theorem tau_zero (D : Mask n) : tau D (nullTable n) = blockZero n := by
  funext u
  have vanish (x : Bag n) (_ : x ∈ bags n) : (if fiber D u x then nullTable n x else 0) = 0 :=
    by simp [nullTable]
  rw [tau, isum_zero (bags n) (fun x => if fiber D u x then nullTable n x else 0) vanish,
    Int.mul_zero] <;> rfl

theorem tau_plus (D : Mask n) (f g : Table n) :
    tau D (plus f g) = blockPlus (tau D f) (tau D g) := by
  funext u
  unfold tau plus blockPlus
  rw [← Int.mul_add, ← isum_add]
  apply congrArg (fun z : Int => phase u * z)
  apply isum_congr
  intro x
  cases fiber D u x <;> simp

/-- Multiplication of each bag coefficient by the integer a. -/
def scale (a : Int) (f : Table n) : Table n := fun x => a * f x

theorem isum_scale {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    isum xs (fun x => a * f x) = a * isum xs f := by
  induction xs with
  | nil =>
    change (0 : Int) = a * 0
    rw [Int.mul_zero]
  | cons x xs ih => rw [isum_cons, isum_cons, Int.mul_add, ih]

theorem tau_scale (D : Mask n) (a : Int) (f : Table n) :
    tau D (scale a f) = blockScale a (tau D f) := by
  funext u
  unfold tau scale blockScale
  rw [Int.mul_left_comm a (phase u), ← isum_scale (bags n) a]
  apply congrArg (fun z : Int => phase u * z)
  apply isum_congr
  intro x
  cases fiber D u x <;> simp

theorem tau_point_coeff (D : Mask n) (w : Int) (x : Bag n) (u : Block n) :
    tau D (point w x) u = phase u * (if fiber D u x then w else 0) := by
  let h := fun y => if fiber D u y then point w x y else 0
  have off (y : Bag n) (e : y ≠ x) : h y = 0 := by
    unfold h
    rw [point_away w (Ne.symm e)] <;> simp
  change phase u * isum (bags n) h = _
  rw [isum_single _ x (bags_nodup n) (bags_full x) h off]
  unfold h
  rw [point_here]

theorem tau_point (D : Mask n) (w : Int) (x : Bag n) :
    tau D (point w x) = blockValue (.atom (encode (image D (.basis w x)))) := by
  funext u
  rw [tau_point_coeff, fiber]
  cases hv : visible D x with
  | false =>
    rw [image, hv] <;> simp [encode, blockValue, value, coeff]
  | true =>
    rw [image, ite_eq_left hv, blockValue_encoded]
    by_cases e : project D x = u
    · subst u
      have he := (blockHit_iff (project D x) (project D x)).mpr rfl
      rw [blockPoint_here]
      simp [he, Int.mul_comm]
    · have ne : ¬ blockHit (project D x) u = true := fun he => e ((blockHit_iff _ _).mp he)
      rw [blockPoint_away _ e]
      simp [ne]

theorem tau_one (D : Mask n) : tau D (point 1 (emptyBag n)) = blockOne n := by
  rw [tau_point, image_unit] <;> rfl

/-! ## Simultaneous induction over both presentations -/

/-- The packed projection of a visible term with its phase factor, and zero otherwise. -/
def transfer (D : Mask n) (t : Term n) := encode (image D t)
/-- The addition tree obtained by applying the masked block transform to every leaf. -/
def polyTau (D : Mask n) (p : Poly n) := mapTerms (transfer D) p

theorem blockValue_tau (D : Mask n) (p : Poly n) :
    blockValue (polyTau D p) = tau D (value p) := by
  unfold polyTau
  induction p with
  | add p q hp hq => rw [mapTerms, blockValue_add, hp, hq, value_add, tau_plus]
  | atom t =>
    cases t with
    | zero => exact (tau_zero D).symm
    | basis w x => exact (tau_point D w x).symm

theorem polyTau_congr (D : Mask n) {p q : Poly n} (h : value p = value q) :
    blockValue (polyTau D p) = blockValue (polyTau D q) := by
  rw [blockValue_tau, blockValue_tau, h]

theorem polyTau_fold (D : Mask n) (p : Poly n) :
    polyTau D (mapTerms foldTerm p) = polyTau D p := by
  unfold polyTau
  induction p with
  | add p q hp hq => exact add_congr hp hq
  | atom t =>
    change Poly.atom (encode (image D (foldTerm t))) = Poly.atom (encode (image D t))
    rw [image_fold]

theorem polyTau_expand (D : Mask n) (P : Term n → Prop) (op : Term n → Term n → Term n)
    (hom : ∀ s t, P s → P t → image D (op s t) = times (image D s) (image D t))
    {p q : Poly n} (hp : All P p) (hq : All P q) :
    polyTau D (expand op p q) = blockExpand (polyTau D p) (polyTau D q) := by
  unfold polyTau blockExpand
  induction p with
  | add p r ip ir => exact add_congr (ip hp.1) (ir hp.2)
  | atom x =>
    induction q with
    | add q r iq ir => exact add_congr (iq hq.1) (ir hq.2)
    | atom y =>
      change Poly.atom (encode (image D (op x y))) =
        Poly.atom (encode (times (decode (encode (image D x))) (decode (encode (image D y)))))
      rw [decode_encode, decode_encode, hom x y hp hq]

theorem polyTau_raw (D : Mask n) {p q : Poly n} (hp : All OnSeven p) (hq : All OnSeven q) :
    polyTau D (expand source13 p q) = blockExpand (polyTau D p) (polyTau D q) :=
  polyTau_expand D OnSeven source13 (fun _ _ hs ht => image_source13 D hs ht) hp hq

theorem polyTau_star (D : Mask n) {p q : Poly n} (hp : All Supported p) (hq : All Supported q) :
    polyTau D (expand product p q) = blockExpand (polyTau D p) (polyTau D q) :=
  polyTau_expand D Supported product (fun _ _ hs ht => image_product D hs ht) hp hq

/-! ## Net support only. The input presentations may have cancelling leaves. -/

/-- Every bag with nonzero coefficient avoids word 1, while word 6 is allowed. -/
def Seven (f : Table n) : Prop := ∀ x, f x ≠ 0 → sevenBag x = true

theorem clean_seven {f : Table n} (hf : Clean f) : Seven f :=
  fun x hx => legal_seven (hf x hx)

theorem present_seven {f : Table n} (hf : Seven f) : All OnSeven (present f) :=
  all_present OnSeven f True.intro (fun x hx => hf x hx)

theorem tau_push (D : Mask n) (f : Table n) : tau D (push f) = tau D f := by
  have h := congrArg blockValue (polyTau_fold D (present f))
  simpa only [blockValue_tau, value_fold, value_present] using h

theorem tau_raw (D : Mask n) {f g : Table n} (hf : Seven f) (hg : Seven g) :
    tau D (raw f g) = blockMul (tau D f) (tau D g) := by
  have h := congrArg blockValue (polyTau_raw D (present_seven hf) (present_seven hg))
  simpa only [blockValue_tau, blockValue_expand, value_raw, value_present] using h

theorem tau_star_seven (D : Mask n) {f g : Table n} (hf : Seven f) (hg : Seven g) :
    tau D (star f g) = blockMul (tau D f) (tau D g) := by
  rw [star_is_push, tau_push, tau_raw D hf hg]

theorem tau_star (D : Mask n) {f g : Table n} (hf : Clean f) (hg : Clean g) :
    tau D (star f g) = blockMul (tau D f) (tau D g) :=
  tau_star_seven D (clean_seven hf) (clean_seven hg)

theorem net_raw (D : Mask n) {p q : Poly n} (hp : Seven (value p)) (hq : Seven (value q)) :
    blockValue (polyTau D (expand source13 p q)) =
      blockValue (blockExpand (polyTau D p) (polyTau D q)) := by
  simp only [blockValue_tau, blockValue_expand, value_raw]
  exact tau_raw D hp hq

theorem net_product (D : Mask n) {p q : Poly n} (hp : Clean (value p)) (hq : Clean (value q)) :
    blockValue (polyTau D (expand product p q)) =
      blockValue (blockExpand (polyTau D p) (polyTau D q)) := by
  simp only [blockValue_tau, blockValue_expand, value_star]
  exact tau_star D hp hq

/-- The two sides may use unrelated trees representing the same arrays.
    No leafwise property is imposed on any of the four presentations. -/
theorem net_replace (D : Mask n) {p q p' q' : Poly n}
    (hp : Clean (value p)) (hq : Clean (value q))
    (ep : value p = value p') (eq : value q = value q') :
    blockValue (polyTau D (expand product p q)) =
      blockValue (blockExpand (polyTau D p') (polyTau D q')) :=
  (net_product D hp hq).trans (blockExpand_congr (polyTau_congr D ep) (polyTau_congr D eq))

theorem net_coefficient (D : Mask n) {p q : Poly n} (hp : Clean (value p)) (hq : Clean (value q))
    (u : Block n) :
    coeff (pack u) (polyTau D (expand product p q)) =
      coeff (pack u) (blockExpand (polyTau D p) (polyTau D q)) :=
  congrFun (net_product D hp hq) u

/-! ## Associativity and the unit in the target arrays -/

theorem blockOp_assoc (a b c : Term n) :
    blockOp (blockOp a b) c = blockOp a (blockOp b c) := by
  unfold blockOp
  rw [decode_encode, decode_encode, times_assoc]

theorem blockExpand_assoc (p q r : Poly n) :
    blockExpand (blockExpand p q) r = blockExpand p (blockExpand q r) := by
  unfold blockExpand
  induction p with
  | add p s hp hs => exact add_congr hp hs
  | atom x =>
    induction q with
    | add q s hq hs => exact add_congr hq hs
    | atom y =>
      induction r with
      | add r s hr hs => exact add_congr hr hs
      | atom z => exact congrArg Poly.atom (blockOp_assoc x y z)

theorem blockMul_assoc (f g h : BlockTable n) :
    blockMul (blockMul f g) h = blockMul f (blockMul g h) := by
  have e := congrArg blockValue
    (blockExpand_assoc (blockPresent f) (blockPresent g) (blockPresent h))
  simpa only [blockValue_expand, blockValue_present] using e

/-- The single-leaf presentation of the multiplicative unit for block tables. -/
def blockUnitPoly (m : Nat) : Poly m := .atom (encode (unitTerm m))

theorem blockValue_unit : blockValue (blockUnitPoly n) = blockOne n := rfl

theorem blockOp_unit_left (t : Term n) : blockOp (encode (unitTerm n)) t = t := by
  rw [blockOp, decode_encode, times_unit_left, encode_decode]

theorem blockOp_unit_right (t : Term n) : blockOp t (encode (unitTerm n)) = t := by
  rw [blockOp, decode_encode, times_unit_right, encode_decode]

theorem blockExpand_unit_left (p : Poly n) : blockExpand (blockUnitPoly n) p = p := by
  induction p with
  | add p q hp hq => exact add_congr hp hq
  | atom x => exact congrArg Poly.atom (blockOp_unit_left x)

theorem blockExpand_unit_right (p : Poly n) : blockExpand p (blockUnitPoly n) = p := by
  induction p with
  | add p q hp hq => exact add_congr hp hq
  | atom x => exact congrArg Poly.atom (blockOp_unit_right x)

theorem blockMul_unit_left (f : BlockTable n) : blockMul (blockOne n) f = f := by
  have h := congrArg blockValue (blockExpand_unit_left (blockPresent f))
  simpa only [blockValue_expand, blockValue_unit, blockValue_present] using h

theorem blockMul_unit_right (f : BlockTable n) : blockMul f (blockOne n) = f := by
  have h := congrArg blockValue (blockExpand_unit_right (blockPresent f))
  simpa only [blockValue_expand, blockValue_unit, blockValue_present] using h

theorem blockMul_scale_left (a : Int) (f g : BlockTable n) :
    blockMul (blockScale a f) g = blockScale a (blockMul f g) := by
  funext u
  unfold blockMul blockScale
  rw [← isum_scale]
  apply isum_congr
  intro p
  rw [← isum_scale]
  apply isum_congr
  intro q
  unfold blockSummand
  cases (can p q && blockHit (merge p q) u) <;> simp [Int.mul_assoc]

theorem blockMul_scale_right (a : Int) (f g : BlockTable n) :
    blockMul f (blockScale a g) = blockScale a (blockMul f g) := by
  funext u
  unfold blockMul blockScale
  rw [← isum_scale]
  apply isum_congr
  intro p
  rw [← isum_scale]
  apply isum_congr
  intro q
  unfold blockSummand
  cases (can p q && blockHit (merge p q) u) <;>
    simp [Int.mul_left_comm, Int.mul_comm]

/-! ## Identifying the fiber in the direct subset-sum formula -/

/-- The A bit of x is set only at sites belonging to D. -/
def FirstInside (D : Mask n) (x : Bag n) : Prop :=
  ∀ i, D i = false → A (x i) = false

theorem fiber_rows {D : Mask n} {u : Block n} (hu : InBlock D u) (x : Bag n) :
    fiber D u x = true ↔
      FirstInside D x ∧ rowsB x = cup u.b u.e ∧ rowsC x = cup u.c u.e := by
  rw [fiber_iff]
  constructor
  · rintro ⟨hv, rfl⟩
    refine ⟨?_, split_B D x, split_C hv⟩
    intro i hi
    have h : shows (D i) (x i) = true := (every_iff _).mp hv i
    cases ha : A (x i) with
    | false => rfl
    | true => simp [shows, hi, ha] at h
  · rintro ⟨ha, hb, hc⟩
    have exterior (i : Fin n) (hi : D i = false) : u.b i = false ∧ u.c i = false := by
      have h := (hu i).2
      simpa [hi] using h
    have interior (i : Fin n) (hi : D i = true) : u.e i = false := by
      have h := (hu i).1
      simpa [hi] using h
    constructor
    · apply (every_iff _).mpr
      intro i
      change shows (D i) (x i) = true
      cases hi : D i with
      | true => rfl
      | false =>
        have b : B (x i) = (u.b i || u.e i) := congrFun hb i
        have c : C (x i) = (u.c i || u.e i) := congrFun hc i
        obtain ⟨eb, ec⟩ := exterior i hi
        simp [shows, ha i hi, b, c, eb, ec]
    · apply block_ext
      · change outside D (rowsB x) = u.e
        rw [hb]
        funext i
        cases hi : D i with
        | true => simp [outside, cup, hi, interior i hi]
        | false => simp [outside, cup, hi, (exterior i hi).1]
      · change inside D (rowsB x) = u.b
        rw [hb]
        funext i
        cases hi : D i with
        | true => simp [inside, cup, hi, interior i hi]
        | false => simp [inside, cup, hi, (exterior i hi).1]
      · change inside D (rowsC x) = u.c
        rw [hc]
        funext i
        cases hi : D i with
        | true => simp [inside, cup, hi, interior i hi]
        | false => simp [inside, cup, hi, (exterior i hi).2]

theorem phase_readout (D : Mask n) (f : Table n) (u : Block n) :
    phase u * tau D f u = isum (bags n) (fun x => if fiber D u x then f x else 0) := by
  rw [tau, ← Int.mul_assoc, phase_square, Int.one_mul]

/-- Any ordering of the fiber suffices. The list and the test need
    agree only on legal labels, because the other net coefficients vanish. -/
theorem tau_on_list (D : Mask n) (u : Block n) (xs : List (Bag n)) (hn : xs.Nodup)
    (sites : ∀ x, legal x = true → (x ∈ xs ↔ fiber D u x = true))
    {f : Table n} (hf : Clean f) :
    tau D f u = phase u * isum xs f := by
  have aux : ∀ p : Poly n, All Supported p →
      tau D (value p) u = phase u * isum xs (value p) := by
    intro p
    induction p with
    | add p q ip iq =>
      intro h
      rw [value_add, tau_plus, blockPlus, ip h.1, iq h.2, ← Int.mul_add, ← isum_add] <;> rfl
    | atom t =>
      intro h
      cases t with
      | zero =>
        rw [value_zero, tau_zero, isum_zero xs (nullTable n) (fun _ _ => rfl), Int.mul_zero] <;>
          rfl
      | basis w x =>
        have hs := sites x h
        rw [value_basis, tau_point_coeff]
        by_cases hx : x ∈ xs
        · have off (y : Bag n) (he : y ≠ x) : point w x y = 0 :=
            point_away w (Ne.symm he)
          rw [ite_eq_left (hs.mp hx), isum_single xs x hn hx (point w x) off, point_here]
        · have no : ¬ fiber D u x = true := fun e => hx (hs.mpr e)
          have zero (y : Bag n) (hy : y ∈ xs) : point w x y = 0 :=
            point_away (x := x) (y := y) w (fun eq => hx (eq.symm ▸ hy))
          rw [ite_eq_right no, isum_zero xs (point w x) zero]
  have eq := aux (present f) (present_clean hf)
  rw [value_present] at eq
  exact eq

/-- Direct bridge for an explicit list of legal preimages at a valid block.
    No choice of value outside the valid blocks is required of that formula. -/
theorem tau_on_inputs (D : Mask n) (u : Block n) (xs : List (Bag n)) (hn : xs.Nodup)
    (sites : ∀ x, x ∈ xs ↔ legal x = true ∧ visible D x = true ∧ project D x = u)
    {f : Table n} (hf : Clean f) :
    tau D f u = phase u * (xs.map f).sum := by
  refine tau_on_list D u xs hn ?_ hf
  intro x hx
  rw [sites x, fiber_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem tau_on_map {α : Type} (D : Mask n) (u : Block n) (xs : List α) (label : α → Bag n)
    (hn : (xs.map label).Nodup)
    (sites : ∀ x, legal x = true → (x ∈ xs.map label ↔ fiber D u x = true))
    {f : Table n} (hf : Clean f) :
    tau D f u = phase u * isum xs (fun a => f (label a)) := by
  rw [tau_on_list D u (xs.map label) hn sites hf]
  simp only [isum, List.map_map, Function.comp_def]

/-! ## Simultaneous transform over all masks -/

/-- A family of block tables indexed by the masks on m sites. -/
abbrev Family (m : Nat) := Mask m → BlockTable m
/-- Each table in the family is supported on blocks valid for its indexing mask. -/
def Admissible (F : Family n) : Prop := ∀ D, InScope D (F D)
/-- The family of signed block transforms of f over all masks. -/
def transform (f : Table n) : Family n := fun D => tau D f
/-- The family obtained by multiplying the two block tables at each mask. -/
def familyMul (F G : Family n) : Family n := fun D => blockMul (F D) (G D)

theorem transform_valid (f : Table n) : Admissible (transform f) :=
  fun D => tau_valid D f

theorem familyMul_valid {F G : Family n} (hf : Admissible F) (hg : Admissible G) :
    Admissible (familyMul F G) := fun D => blockMul_valid (hf D) (hg D)

theorem familyMul_assoc (F G H : Family n) :
    familyMul (familyMul F G) H = familyMul F (familyMul G H) :=
  funext fun D => blockMul_assoc (F D) (G D) (H D)

theorem transform_zero : transform (nullTable n) = fun _ => blockZero n :=
  funext fun D => tau_zero D

theorem transform_one : transform (point 1 (emptyBag n)) = fun _ => blockOne n :=
  funext fun D => tau_one D

theorem transform_add (f g : Table n) :
    transform (plus f g) = fun D => blockPlus (transform f D) (transform g D) :=
  funext fun D => tau_plus D f g

theorem transform_scale (a : Int) (f : Table n) :
    transform (scale a f) = fun D => blockScale a (transform f D) :=
  funext fun D => tau_scale D a f

theorem transform_push (f : Table n) : transform (push f) = transform f :=
  funext fun D => tau_push D f

theorem transform_raw {f g : Table n} (hf : Seven f) (hg : Seven g) :
    transform (raw f g) = familyMul (transform f) (transform g) :=
  funext fun D => tau_raw D hf hg

theorem transform_star {f g : Table n} (hf : Clean f) (hg : Clean g) :
    transform (star f g) = familyMul (transform f) (transform g) :=
  funext fun D => tau_star D hf hg

end ClosureBlocks
end
