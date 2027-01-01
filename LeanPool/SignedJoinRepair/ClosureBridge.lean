/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureBlocks
public import LeanPool.SignedJoinRepair.ClosureInverse

/-!
# Multiplication through the actual six-state transform

The functions Six and Components have only legal indices. The ambient
source arrays used for convolution are extended by zero. The ambient
targets in the two constructions need agree only at valid block indices.
This distinction matters when multiplying arbitrary extensions.

The unfiltered inverse product recovers the folded union. The separate
ranked calculation inverts each pair of layers before extracting the
sum of their ranks. The latter recovers the requested disjoint product.
-/

@[expose] public section
namespace ClosureBridge
open ClosureExample ClosureArrays ClosureSigns ClosureBlocks
open ClosureInverse (Input Output forward backward)

variable {n : Nat}

/-- Integer coefficients indexed by legal bags with six local states. -/
abbrev Six (m : Nat) := Input m → Int
/-- Integer coefficients indexed by valid pairs of a domain and a block. -/
abbrev Components (m : Nat) := Output m → Int

/-- The restriction of an ambient coefficient table to legal bags. -/
def restrict (f : Table n) : Six n := fun x => f x.val
/-- The ambient table obtained by assigning zero to every illegal bag. -/
def zeroExtend (f : Six n) : Table n := fun x =>
  if legal x then ClosureInverse.extendInput f x else 0
/-- The restriction of a block family to valid block coordinates. -/
def observe (F : Family n) : Components n := fun u => F u.val.1 u.val.2

theorem zeroExtend_at (f : Six n) {x : Bag n} (hx : legal x = true) :
    zeroExtend f x = f ⟨x, hx⟩ := by
  rw [zeroExtend, ite_eq_left hx, ClosureInverse.extendInput_at f hx]

theorem zeroExtend_clean (f : Six n) : Clean (zeroExtend f) := by
  intro x h
  by_cases hx : legal x = true
  · exact hx
  · exact False.elim (h (by rw [zeroExtend, ite_eq_right hx]))

theorem restrict_extend (f : Six n) : restrict (zeroExtend f) = f :=
  funext fun x => zeroExtend_at f x.property

theorem extend_restrict {f : Table n} (hf : Clean f) : zeroExtend (restrict f) = f := by
  funext x
  by_cases hx : legal x = true
  · exact zeroExtend_at (restrict f) hx
  · have e : f x = 0 := Classical.byContradiction (fun ne => hx (hf x ne))
    rw [zeroExtend, ite_eq_right hx, e]

theorem restrict_inj {f g : Table n} (hf : Clean f) (hg : Clean g)
    (h : restrict f = restrict g) : f = g :=
  (extend_restrict hf).symm.trans ((congrArg zeroExtend h).trans (extend_restrict hg))

theorem observe_extend (F : Components n) : observe (ClosureInverse.extendOutput F) = F :=
  funext fun u => ClosureInverse.extendOutput_at F u.property

theorem observe_iff (F G : Family n) :
    observe F = observe G ↔ ∀ D p, InBlock D p → F D p = G D p := by
  constructor
  · intro h D p hp
    exact congrFun h ⟨(D, p), hp⟩
  · intro h
    exact funext fun u => h _ _ u.property

theorem observe_inj {F G : Family n} (hf : Admissible F) (hg : Admissible G)
    (h : observe F = observe G) : F = G := by
  funext D p
  by_cases hp : InBlock D p
  · exact (observe_iff F G).mp h D p hp
  · have a : F D p = 0 := Classical.byContradiction (fun ne => hp (hf D p ne))
    have b : G D p = 0 := Classical.byContradiction (fun ne => hp (hg D p ne))
    exact a.trans b.symm

/-! ## Matching the two formulas at every valid block coordinate -/

theorem aligned {f : Table n} (hf : Clean f) {D : Mask n} {p : Block n}
    (hp : InBlock D p) :
    tau D f p = ClosureInverse.transform f D p := by
  rw [ClosureInverse.transform_sum]
  exact tau_on_inputs D p (ClosureInverse.inputs D p)
    (ClosureInverse.inputs_nodup D p) (ClosureInverse.mem_inputs hp) hf

theorem observed_alignment {f : Table n} (hf : Clean f) :
    observe (transform f) = observe (ClosureInverse.transform f) :=
  (observe_iff (transform f) (ClosureInverse.transform f)).mpr (fun _ _ h => aligned hf h)

theorem forward_restrict {f : Table n} (hf : Clean f) :
    forward (restrict f) = observe (transform f) := by
  have h : ClosureInverse.transform (ClosureInverse.extendInput (restrict f)) =
      ClosureInverse.transform f := by
    apply ClosureInverse.transform_congr
    intro x hx
    exact ClosureInverse.extendInput_at (restrict f) hx
  change observe (ClosureInverse.transform (ClosureInverse.extendInput (restrict f))) = _
  rw [h]
  exact (observed_alignment hf).symm

theorem forward_as_blocks (f : Six n) : forward f = observe (transform (zeroExtend f)) := by
  have h := forward_restrict (zeroExtend_clean f)
  rw [restrict_extend] at h
  exact h

theorem backward_observe (F : Family n) :
    backward (observe F) = restrict (ClosureInverse.inverse F) := by
  have h : ClosureInverse.inverse (ClosureInverse.extendOutput (observe F)) =
      ClosureInverse.inverse F := by
    apply ClosureInverse.inverse_congr
    intro D p hp
    exact ClosureInverse.extendOutput_at (observe F) hp
  exact congrArg restrict h

theorem inverse_on_support {f : Table n} (hf : Clean f) {x : Bag n} (hx : legal x = true) :
    ClosureInverse.inverse (transform f) x = f x := by
  have h : ClosureInverse.inverse (transform f) =
      ClosureInverse.inverse (ClosureInverse.transform f) :=
    ClosureInverse.inverse_congr ((observe_iff _ _).mp (observed_alignment hf))
  exact (congrFun h x).trans (ClosureInverse.inverse_transform f hx)

/-- The inverse of the observed block data, extended by zero on illegal bags. -/
def restore (F : Family n) : Table n := zeroExtend (backward (observe F))

theorem restore_at (F : Family n) (x : Bag n) :
    restore F x = if legal x then ClosureInverse.inverse F x else 0 := by
  rw [restore, backward_observe]
  by_cases h : legal x = true
  · rw [ite_eq_left h, zeroExtend_at (restrict (ClosureInverse.inverse F)) h] <;> rfl
  · simp only [zeroExtend, ite_eq_right h]

theorem restore_transform {f : Table n} (hf : Clean f) : restore (transform f) = f := by
  rw [restore, ← forward_restrict hf, ClosureInverse.backward_forward, extend_restrict hf]

theorem transform_restore {F : Family n} (hF : Admissible F) : transform (restore F) = F := by
  apply observe_inj (transform_valid (restore F)) hF
  rw [restore, ← forward_as_blocks, ClosureInverse.forward_backward]

theorem forward_inj {f g : Six n} (h : forward f = forward g) : f = g :=
  (ClosureInverse.backward_forward f).symm.trans
    ((congrArg backward h).trans (ClosureInverse.backward_forward g))

/-! ## A valid output cannot use a block entry outside its domain -/

theorem valid_factors {D : Mask n} {p q : Block n} (h : InBlock D (merge p q)) :
    InBlock D p ∧ InBlock D q := by
  have splitBits (d a b : Bool) (hc : (d && (a || b)) = false) :
      (d && a) = false ∧ (d && b) = false := by
    cases d with
    | false => exact ⟨rfl, rfl⟩
    | true =>
      cases a with
      | false => exact ⟨rfl, hc⟩
      | true => cases hc
  have e (i : Fin n) := splitBits (D i) (p.e i) (q.e i) (h i).1
  have b (i : Fin n) := splitBits (!(D i)) (p.b i) (q.b i) (h i).2.1
  have c (i : Fin n) := splitBits (!(D i)) (p.c i) (q.c i) (h i).2.2
  exact ⟨fun i => ⟨(e i).1, (b i).1, (c i).1⟩, fun i => ⟨(e i).2, (b i).2, (c i).2⟩⟩

theorem mul_observe_congr {F G F' G' : Family n}
    (hf : observe F = observe F') (hg : observe G = observe G') :
    observe (familyMul F G) = observe (familyMul F' G') := by
  apply (observe_iff (familyMul F G) (familyMul F' G')).mpr
  intro D u hu
  unfold familyMul blockMul
  apply isum_congr
  intro p
  apply isum_congr
  intro q
  by_cases h : (can p q && blockHit (merge p q) u) = true
  · simp only [Bool.and_eq_true] at h
    have he := (blockHit_iff _ _).mp h.2
    have hm : InBlock D (merge p q) := he.symm ▸ hu
    obtain ⟨hp, hq⟩ := valid_factors hm
    rw [(observe_iff F F').mp hf D p hp, (observe_iff G G').mp hg D q hq]
  · simp only [blockSummand, ite_eq_right h]

/-- The product of two block families restricted to valid output coordinates. -/
def mulBlocks (F G : Components n) : Components n :=
  observe (familyMul (ClosureInverse.extendOutput F) (ClosureInverse.extendOutput G))

theorem mulBlocks_observe (F G : Family n) :
    mulBlocks (observe F) (observe G) = observe (familyMul F G) :=
  mul_observe_congr (observe_extend (observe F)) (observe_extend (observe G))

theorem mulBlocks_assoc (F G H : Components n) :
    mulBlocks (mulBlocks F G) H = mulBlocks F (mulBlocks G H) := by
  let A := ClosureInverse.extendOutput F
  let B := ClosureInverse.extendOutput G
  let C := ClosureInverse.extendOutput H
  have h : mulBlocks (mulBlocks (observe A) (observe B)) (observe C) =
      mulBlocks (observe A) (mulBlocks (observe B) (observe C)) := by
    simp only [mulBlocks_observe, familyMul_assoc]
  simpa only [A, B, C, observe_extend] using h

/-! ## Direct multiplication on the legal coefficient types -/

/-- The folded union product of two tables on legal bags. -/
def foldedProduct (f g : Six n) : Six n :=
  restrict (star (zeroExtend f) (zeroExtend g))

/-- The product on legal bags that requires disjoint first sets. -/
def disjointProduct (f g : Six n) : Six n :=
  restrict (want (zeroExtend f) (zeroExtend g))

/-- The inverse transform of the product of the two transformed tables. -/
def viaBlocks (f g : Six n) : Six n :=
  backward (mulBlocks (forward f) (forward g))

theorem extend_folded (f g : Six n) :
    zeroExtend (foldedProduct f g) = star (zeroExtend f) (zeroExtend g) :=
  extend_restrict (star_closed (zeroExtend_clean f) (zeroExtend_clean g))

theorem want_clean (f g : Table n) : Clean (want f g) := by
  intro u hu
  by_cases h : legal u = true
  · exact h
  · apply False.elim
    apply hu
    unfold want convolution
    apply isum_zero
    intro x _
    apply isum_zero
    intro y _
    have no : ¬ ((wantRule n).test x y && hit ((wantRule n).output x y) u) = true := by
      intro e
      change ((compatible x y && (disjointA x y && legal (joined x y))) &&
        hit (joined x y) u) = true at e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨_, _, ok⟩, same⟩ := e
      exact h ((hit_iff _ _).mp same ▸ ok)
    rw [summand, ite_eq_right no]

theorem extend_disjoint (f g : Six n) :
    zeroExtend (disjointProduct f g) = want (zeroExtend f) (zeroExtend g) :=
  extend_restrict (want_clean (zeroExtend f) (zeroExtend g))

theorem forward_mul (f g : Six n) :
    forward (foldedProduct f g) = mulBlocks (forward f) (forward g) := by
  rw [forward_as_blocks (foldedProduct f g), extend_folded,
    transform_star (zeroExtend_clean f) (zeroExtend_clean g),
    forward_as_blocks f, forward_as_blocks g, mulBlocks_observe]

theorem backward_mul (F G : Components n) :
    backward (mulBlocks F G) = foldedProduct (backward F) (backward G) := by
  apply forward_inj
  rw [ClosureInverse.forward_backward, forward_mul,
    ClosureInverse.forward_backward, ClosureInverse.forward_backward]

/-- All coefficients are indexed by legal source and target labels.
    Neither homogeneity nor a condition on a sparse representation is required. -/
theorem recover_product (f g : Six n) :
    backward (mulBlocks (forward f) (forward g)) = foldedProduct f g := by
  rw [← forward_mul, ClosureInverse.backward_forward]

theorem recover_coefficient (f g : Six n) (x : Input n) :
    backward (mulBlocks (forward f) (forward g)) x =
      star (zeroExtend f) (zeroExtend g) x.val :=
  congrFun (recover_product f g) x

theorem six_assoc (f g h : Six n) :
    foldedProduct (foldedProduct f g) h = foldedProduct f (foldedProduct g h) := by
  apply forward_inj
  simp only [forward_mul, mulBlocks_assoc]

theorem unique_product (m : Six n → Six n → Six n)
    (hom : ∀ f g, forward (m f g) = mulBlocks (forward f) (forward g)) :
    m = foldedProduct := by
  funext f g
  exact forward_inj ((hom f g).trans (forward_mul f g).symm)

/-- This version actually uses the two unrestricted target extensions
    from ClosureInverse. The inverse reads only valid block coordinates. -/
theorem inverse_mul_at {f g : Table n} (hf : Clean f) (hg : Clean g)
    {x : Bag n} (hx : legal x = true) :
    ClosureInverse.inverse (fun D => blockMul (ClosureInverse.transform f D)
      (ClosureInverse.transform g D)) x = star f g x := by
  have eq : ClosureInverse.inverse (familyMul (ClosureInverse.transform f)
      (ClosureInverse.transform g)) = ClosureInverse.inverse (transform (star f g)) := by
    apply ClosureInverse.inverse_congr
    apply (observe_iff (familyMul (ClosureInverse.transform f) (ClosureInverse.transform g))
      (transform (star f g))).mp
    rw [transform_star hf hg]
    exact mul_observe_congr (observed_alignment hf).symm (observed_alignment hg).symm
  exact (congrFun eq x).trans (inverse_on_support (star_closed hf hg) hx)

theorem restore_mul {f g : Table n} (hf : Clean f) (hg : Clean g) :
    restore (familyMul (transform f) (transform g)) = star f g := by
  rw [← transform_star hf hg]
  exact restore_transform (star_closed hf hg)

theorem recover_full (f g : Six n) :
    zeroExtend (viaBlocks f g) = star (zeroExtend f) (zeroExtend g) := by
  rw [viaBlocks, recover_product, extend_folded]

/-! ## The rank restriction is applied after each inverse transform -/

/-- The projection onto bags whose first set has size i. -/
def cutSix (i : Nat) (f : Six n) : Six n :=
  fun x => if sizeA x.val = i then f x else 0

theorem restrict_cut (i : Nat) (f : Table n) :
    restrict (cut i f) = cutSix i (restrict f) := rfl

theorem extend_cut (i : Nat) (f : Six n) :
    zeroExtend (cutSix i f) = cut i (zeroExtend f) := by
  have h := extend_restrict (cut_clean (zeroExtend_clean f) i)
  rw [restrict_cut, restrict_extend] at h
  exact h

theorem cut_same (i : Nat) (f : Six n) : cutSix i (cutSix i f) = cutSix i f := by
  funext x
  by_cases h : sizeA x.val = i <;> simp [cutSix, h]

theorem cut_apart {i j : Nat} (h : i ≠ j) (f : Six n) :
    cutSix i (cutSix j f) = fun _ => 0 := by
  funext x
  by_cases hi : sizeA x.val = i
  · have hj : sizeA x.val ≠ j := fun e => h (hi.symm.trans e)
    rw [cutSix, ite_eq_left hi, cutSix, ite_eq_right hj]
  · rw [cutSix, ite_eq_right hi]

theorem rank_of_nonzero {i : Nat} {f : Six n} {x : Input n} (h : cutSix i f x ≠ 0) :
    sizeA x.val = i := by
  by_cases e : sizeA x.val = i
  · exact e
  · exact False.elim (h (by rw [cutSix, ite_eq_right e]))

/-- This is uniqueness of the input rank pair for a fixed pair of
    contributing labels. Several distinct label pairs may have the same
    output label, in which case their integer contributions are added. -/
theorem unique_rank_pair {i j k l : Nat} {f g : Six n} {x y : Input n}
    (hi : cutSix i f x ≠ 0) (hj : cutSix j g y ≠ 0)
    (hk : cutSix k f x ≠ 0) (hl : cutSix l g y ≠ 0) :
    i = k ∧ j = l :=
  ⟨(rank_of_nonzero hi).symm.trans (rank_of_nonzero hk),
    (rank_of_nonzero hj).symm.trans (rank_of_nonzero hl)⟩

/-- The inverse block product for input ranks i and j projected to output rank i plus j. -/
def layer (i j : Nat) (f g : Six n) : Six n :=
  cutSix (i+j) (viaBlocks (cutSix i f) (cutSix j g))

theorem layer_unfold (i j : Nat) (f g : Six n) :
    layer i j f g =
      restrict (cut (i+j) (star (cut i (zeroExtend f)) (cut j (zeroExtend g)))) := by
  rw [layer, viaBlocks, recover_product, foldedProduct, extend_cut, extend_cut, restrict_cut]

theorem layer_correct (i j : Nat) (f g : Six n) :
    layer i j f g = disjointProduct (cutSix i f) (cutSix j g) := by
  rw [layer_unfold, cut_layer (zeroExtend_clean f) (zeroExtend_clean g),
    disjointProduct, extend_cut, extend_cut]

theorem layer_rejected (i j : Nat) (f g : Six n) (x : Input n)
    (h : sizeA x.val ≠ i+j) : layer i j f g x = 0 := by
  rw [layer, cutSix, ite_eq_right h]

/-- The sum over input rank pairs after projecting each inverse to the sum of the ranks. -/
def rankedViaBlocks (f g : Six n) : Six n := fun x =>
  isum (List.finRange (n+1)) (fun i => isum (List.finRange (n+1)) (fun j =>
    layer i.val j.val f g x))

theorem ranked_correct (f g : Six n) : rankedViaBlocks f g = disjointProduct f g := by
  funext x
  unfold rankedViaBlocks
  simp only [layer_unfold]
  exact congrFun (mixed_layer (zeroExtend_clean f) (zeroExtend_clean g)) x.val

theorem ranked_full (f g : Six n) :
    zeroExtend (rankedViaBlocks f g) = want (zeroExtend f) (zeroExtend g) := by
  rw [ranked_correct, extend_disjoint]

/-- For the empty bag the only rank is zero. In every dimension the
    rank is the size of the original source first set. -/
theorem ranked_coefficient (f g : Six n) (x : Input n) :
    isum (List.finRange (n+1)) (fun i => isum (List.finRange (n+1)) (fun j =>
      if sizeA x.val = i.val + j.val then
        backward (mulBlocks (forward (cutSix i.val f)) (forward (cutSix j.val g))) x
      else 0)) = want (zeroExtend f) (zeroExtend g) x.val :=
  congrFun (ranked_correct f g) x

/-! ## Sparse presentations modulo equality of the net coefficients

The subtype constraint is applied to value p. In particular nonzero
leaves at forbidden labels may cancel. Equal classes agree at every
ambient label, including the two forbidden local states.
-/

/-- Sparse expressions whose net coefficients vanish at all illegal bags. -/
abbrev Sparse (m : Nat) := {p : Poly m // Clean (value p)}

/-- Equivalence of sparse expressions by equality of all ambient coefficients. -/
def sameNet (m : Nat) : Setoid (Sparse m) where
  r p q := value p.val = value q.val
  iseqv := by
    constructor
    · intro p
      rfl
    · intro p q e
      exact Eq.symm e
    · intro p q r e h
      exact Eq.trans e h

/-- Sparse expressions modulo equality of their net coefficient tables. -/
abbrev SparseClass (m : Nat) := Quotient (sameNet m)
/-- The equivalence class of a sparse expression. -/
def classOf (p : Sparse n) : SparseClass n := Quotient.mk (sameNet n) p

theorem classOf_eq (p q : Sparse n) :
    classOf p = classOf q ↔ value p.val = value q.val :=
  ⟨Quotient.exact (s := sameNet n) (a := p) (b := q),
    Quotient.sound (s := sameNet n) (a := p) (b := q)⟩

/-- The table of net coefficients on legal bags represented by a sparse class. -/
def net : SparseClass n → Six n :=
  Quotient.lift (s := sameNet n) (fun p => restrict (value p.val))
    (fun p q h => by
      change value p.val = value q.val at h
      exact congrArg restrict h)

theorem net_class (p : Sparse n) : net (classOf p) = restrict (value p.val) := rfl

theorem extend_net_class (p : Sparse n) : zeroExtend (net (classOf p)) = value p.val :=
  extend_restrict p.property

theorem net_inj (a b : SparseClass n) : net a = net b → a = b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  intro h
  exact (classOf_eq p q).mpr (restrict_inj p.property q.property h)

/-- The sparse presentation of a legal table obtained from its zero extension. -/
def canonical (f : Six n) : Sparse n :=
  ⟨present (zeroExtend f), clean_value (present_clean (zeroExtend_clean f))⟩

/-- The sparse class represented by the canonical presentation of a legal table. -/
def asClass (f : Six n) : SparseClass n := classOf (canonical f)

theorem net_asClass (f : Six n) : net (asClass f) = f := by
  change restrict (value (present (zeroExtend f))) = f
  rw [value_present, restrict_extend]

theorem asClass_net (a : SparseClass n) : asClass (net a) = a :=
  net_inj _ _ (net_asClass (net a))

/-- The forward block transform of the net table of a sparse class. -/
def classForward (a : SparseClass n) : Components n := forward (net a)
/-- The sparse class of the inverse transform of valid block data. -/
def classBackward (F : Components n) : SparseClass n := asClass (backward F)

theorem classBackward_forward (a : SparseClass n) : classBackward (classForward a) = a := by
  rw [classBackward, classForward, ClosureInverse.backward_forward, asClass_net]

theorem classForward_backward (F : Components n) : classForward (classBackward F) = F := by
  rw [classForward, classBackward, net_asClass, ClosureInverse.forward_backward]

theorem classForward_iff (p q : Sparse n) :
    classForward (classOf p) = classForward (classOf q) ↔
      ∀ x, coeff x p.val = coeff x q.val := by
  constructor
  · intro h
    have same : classOf p = classOf q :=
      (classBackward_forward (classOf p)).symm.trans
        ((congrArg classBackward h).trans (classBackward_forward (classOf q)))
    have eq := (classOf_eq p q).mp same
    exact fun x => congrFun eq x
  · intro h
    exact congrArg classForward ((classOf_eq p q).mpr (funext h))

theorem classForward_poly (p : Sparse n) (u : Output n) :
    classForward (classOf p) u =
      blockValue (polyTau u.val.1 p.val) u.val.2 := by
  rw [classForward, net_class, forward_restrict p.property, blockValue_tau] <;> rfl

/-- The sparse expression from weighted bags whose net values vanish at illegal bags. -/
def sparseRows (xs : List (Int × Bag n)) (h : Clean (value (rows xs))) : Sparse n :=
  ⟨rows xs, h⟩

theorem rows_quotient (xs ys : List (Int × Bag n))
    (hx : Clean (value (rows xs))) (hy : Clean (value (rows ys))) :
    classOf (sparseRows xs hx) = classOf (sparseRows ys hy) ↔
      ∀ x, coeff x (rows xs) = coeff x (rows ys) := by
  rw [classOf_eq]
  exact ⟨fun h x => congrFun h x, fun h => funext h⟩

theorem cancelled_class :
    classOf (⟨cancellation, strict_extension.1⟩ : Sparse 1) =
      classOf (⟨.atom .zero, fun _ h => False.elim (h rfl)⟩ : Sparse 1) :=
  (classOf_eq _ _).mpr cancellation_zero

/-! ## Product, rank projection and the filtered product descend separately -/

/-- The sparse expansion of the folded union product. -/
def sparseProduct (p q : Sparse n) : Sparse n :=
  ⟨expand product p.val q.val, net_closed (p := p.val) (q := q.val) p.property q.property⟩

/-- The sparse expansion of the product with disjoint first sets. -/
def sparseDisjoint (p q : Sparse n) : Sparse n :=
  ⟨expand target12 p.val q.val, by
    rw [value_want]
    exact want_clean _ _⟩

/-- The sparse projection onto terms whose first set has size i. -/
def sparseCut (i : Nat) (p : Sparse n) : Sparse n :=
  ⟨mapTerms (slice i) p.val, by
    rw [value_slice]
    exact cut_clean p.property i⟩

/-- Multiplication of sparse classes by transforming, multiplying blocks and inverting. -/
def classMul (a b : SparseClass n) : SparseClass n :=
  classBackward (mulBlocks (classForward a) (classForward b))

/-- The projection of a sparse class onto first sets of size i. -/
def classCut (i : Nat) (a : SparseClass n) : SparseClass n := asClass (cutSix i (net a))

/-- The sparse class of the product computed by filtering each pair of input ranks. -/
def classRanked (a b : SparseClass n) : SparseClass n :=
  asClass (rankedViaBlocks (net a) (net b))

theorem net_classMul (a b : SparseClass n) :
    net (classMul a b) = foldedProduct (net a) (net b) := by
  simp only [classMul, classBackward, net_asClass, classForward, recover_product]

theorem net_classCut (i : Nat) (a : SparseClass n) :
    net (classCut i a) = cutSix i (net a) := net_asClass _

theorem net_classRanked (a b : SparseClass n) :
    net (classRanked a b) = disjointProduct (net a) (net b) := by
  rw [classRanked, net_asClass, ranked_correct]

theorem classMul_mk (p q : Sparse n) :
    classMul (classOf p) (classOf q) = classOf (sparseProduct p q) := by
  apply net_inj
  rw [net_classMul, foldedProduct, extend_net_class, extend_net_class, net_class]
  change restrict (star (value p.val) (value q.val)) =
    restrict (value (expand product p.val q.val))
  rw [value_star]

theorem classCut_mk (i : Nat) (p : Sparse n) :
    classCut i (classOf p) = classOf (sparseCut i p) := by
  apply net_inj
  rw [net_classCut, net_class, net_class]
  change cutSix i (restrict (value p.val)) = restrict (value (mapTerms (slice i) p.val))
  rw [value_slice, restrict_cut]

theorem classRanked_mk (p q : Sparse n) :
    classRanked (classOf p) (classOf q) = classOf (sparseDisjoint p q) := by
  apply net_inj
  rw [net_classRanked, disjointProduct, extend_net_class, extend_net_class, net_class]
  change restrict (want (value p.val) (value q.val)) =
    restrict (value (expand target12 p.val q.val))
  rw [value_want]

theorem classMul_assoc (a b c : SparseClass n) :
    classMul (classMul a b) c = classMul a (classMul b c) := by
  apply net_inj
  simp only [net_classMul, six_assoc]

theorem classCut_same (i : Nat) (a : SparseClass n) : classCut i (classCut i a) = classCut i a := by
  apply net_inj
  simp only [net_classCut, cut_same]

theorem classCut_apart {i j : Nat} (h : i ≠ j) (a : SparseClass n) :
    classCut i (classCut j a) = asClass (fun _ => 0) := by
  apply net_inj
  rw [net_classCut, net_classCut, cut_apart h, net_asClass]

theorem classMul_forward (a b : SparseClass n) :
    classForward (classMul a b) = mulBlocks (classForward a) (classForward b) :=
  classForward_backward (mulBlocks (classForward a) (classForward b))

/-! ## Integer linearity and the unit on the two legal index types -/

/-- The unit table with coefficient one at the empty bag and zero elsewhere. -/
def oneSix (m : Nat) : Six m := restrict (point 1 (emptyBag m))
/-- The block unit in every domain, restricted to valid coordinates. -/
def oneBlocks (m : Nat) : Components m := observe (fun _ => blockOne m)

theorem empty_clean (m : Nat) : Clean (point 1 (emptyBag m)) := by
  intro x hx
  by_cases e : emptyBag m = x
  · subst x
    apply (every_iff _).mpr
    intro i
    rfl
  · exact False.elim (hx (point_away 1 e))

theorem extend_zero (m : Nat) :
    zeroExtend (fun _ : Input m => (0 : Int)) = nullTable m := by
  have h : Clean (nullTable m) := fun _ ne => False.elim (ne rfl)
  exact extend_restrict h

theorem extend_add (f g : Six n) :
    zeroExtend (fun x => f x + g x) = plus (zeroExtend f) (zeroExtend g) := by
  funext x
  by_cases hx : legal x = true
  · rw [plus, zeroExtend_at (fun y => f y + g y) hx, zeroExtend_at f hx, zeroExtend_at g hx]
  · simp only [plus, zeroExtend, ite_eq_right hx, Int.zero_add]

theorem extend_scale (a : Int) (f : Six n) :
    zeroExtend (fun x => a * f x) = scale a (zeroExtend f) := by
  funext x
  by_cases hx : legal x = true
  · rw [scale, zeroExtend_at (fun y => a * f y) hx, zeroExtend_at f hx]
  · simp only [scale, zeroExtend, ite_eq_right hx, Int.mul_zero]

theorem forward_zero (m : Nat) :
    forward (fun _ : Input m => (0 : Int)) = fun _ => 0 := by
  rw [forward_as_blocks, extend_zero, transform_zero] <;> rfl

theorem forward_one (m : Nat) : forward (oneSix m) = oneBlocks m := by
  rw [oneSix, forward_restrict (empty_clean m), transform_one] <;> rfl

theorem forward_add (f g : Six n) :
    forward (fun x => f x + g x) = fun u => forward f u + forward g u := by
  rw [forward_as_blocks, extend_add, transform_add]
  funext u
  rw [forward_as_blocks f, forward_as_blocks g] <;> rfl

theorem forward_scale (a : Int) (f : Six n) :
    forward (fun x => a * f x) = fun u => a * forward f u := by
  rw [forward_as_blocks, extend_scale, transform_scale]
  funext u
  rw [forward_as_blocks f] <;> rfl

theorem backward_add (F G : Components n) :
    backward (fun u => F u + G u) = fun x => backward F x + backward G x := by
  apply forward_inj
  simp only [forward_add, ClosureInverse.forward_backward]

theorem backward_scale (a : Int) (F : Components n) :
    backward (fun u => a * F u) = fun x => a * backward F x := by
  apply forward_inj
  simp only [forward_scale, ClosureInverse.forward_backward]

theorem mulBlocks_unit_left (F : Components n) : mulBlocks (oneBlocks n) F = F := by
  have h := mulBlocks_observe (fun _ => blockOne n) (ClosureInverse.extendOutput F)
  rw [observe_extend] at h
  have e : familyMul (fun _ => blockOne n) (ClosureInverse.extendOutput F) =
      ClosureInverse.extendOutput F :=
    funext fun D => blockMul_unit_left (ClosureInverse.extendOutput F D)
  exact h.trans ((congrArg observe e).trans (observe_extend F))

theorem mulBlocks_unit_right (F : Components n) : mulBlocks F (oneBlocks n) = F := by
  have h := mulBlocks_observe (ClosureInverse.extendOutput F) (fun _ => blockOne n)
  rw [observe_extend] at h
  have e : familyMul (ClosureInverse.extendOutput F) (fun _ => blockOne n) =
      ClosureInverse.extendOutput F :=
    funext fun D => blockMul_unit_right (ClosureInverse.extendOutput F D)
  exact h.trans ((congrArg observe e).trans (observe_extend F))

theorem product_unit_left (f : Six n) : foldedProduct (oneSix n) f = f := by
  apply forward_inj
  rw [forward_mul, forward_one, mulBlocks_unit_left]

theorem product_unit_right (f : Six n) : foldedProduct f (oneSix n) = f := by
  apply forward_inj
  rw [forward_mul, forward_one, mulBlocks_unit_right]

/-- The two conversions, the block product, and both legal carriers
    are fixed before this statement. Only the input functions vary. -/
structure IntegralIso (m : Nat) : Prop where
  /-- Applying the inverse after the forward transform recovers every legal input table. -/
  left : ∀ f : Six m, backward (forward f) = f
  /-- Applying the forward transform after the inverse recovers every valid block table. -/
  right : ∀ F : Components m, forward (backward F) = F
  /-- The forward transform sends the zero input table to the zero block table. -/
  zero : forward (fun _ : Input m => (0 : Int)) = fun _ => 0
  /-- The forward transform sends the empty bag unit to the block unit. -/
  unit : forward (oneSix m) = oneBlocks m
  /-- The forward transform preserves pointwise addition. -/
  add : ∀ f g : Six m, forward (fun x => f x + g x) = fun u => forward f u + forward g u
  /-- The forward transform commutes with multiplication by any integer. -/
  scalar : ∀ (a : Int) (f : Six m), forward (fun x => a * f x) = fun u => a * forward f u
  /-- The forward transform sends the folded union product to block multiplication. -/
  mul : ∀ f g : Six m, forward (foldedProduct f g) = mulBlocks (forward f) (forward g)
  /-- Inverting the block product recovers the folded union product. -/
  recover : ∀ f g : Six m, viaBlocks f g = foldedProduct f g

theorem integral_iso (m : Nat) : IntegralIso m :=
  ⟨ClosureInverse.backward_forward, ClosureInverse.forward_backward, forward_zero m,
    forward_one m, forward_add, forward_scale, forward_mul, recover_product⟩

end ClosureBridge
end
