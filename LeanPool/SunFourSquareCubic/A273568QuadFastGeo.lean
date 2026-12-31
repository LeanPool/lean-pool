/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadBridge
public import LeanPool.SunFourSquareCubic.A273568BTree

/-! # Quad Fast Geo -/

@[expose] public section

namespace Sun273568.Quad
open Geo Panels Strips Sun273568.Field


/-! ### Precomputed Mask Tables -/

/-- Packed masks for the arithmetic conditions used by the geometry checker. -/
structure MaskTable where
  /-- The tab l component of the mask table data. -/
  tabL : BTree Nat
  /-- The tab k component of the mask table data. -/
  tabK : BTree Nat
  /-- The tab ij component of the mask table data. -/
  tabIJ : BTree Nat
  /-- The tab bar component of the mask table data. -/
  tabBar : BTree Nat
  /-- The full mask component of the mask table data. -/
  fullMask : Nat

/-- Check the valid mask table condition in the quad fast geo reduction. -/
def validMaskTable (P Q : Nat) (mt : MaskTable) : Bool :=
  let w := 24 * P
  (List.range (Q + 1)).all (fun l => mt.tabL.get 5 l == lane w Q l) &&
  (List.range (P + 1)).all (fun k => mt.tabK.get 5 k == repeatBits w (lane 24 P k) 5) &&
  (List.range 7).all (fun j =>
    (List.range 5).all (fun i =>
      mt.tabIJ.get 6 (j * 5 + i) ==
        repeatBits 24 (lane 4 6 j &&& repeatBits 4 (lane 1 4 i) 3) 10)) &&
  (List.range (P - 1)).all (fun j =>
    mt.tabBar.get 5 (j + 1) == repeatBits w (low (24 * (P - (j + 1)))) 5) &&
  (mt.fullMask == low (w * Q))

lemma validMaskTable_eq {D E : List Vec} {mt : MaskTable}
    (hv : validMaskTable D.length E.length mt = true)
    {M : Mat} {i j k l : Nat}
    (hi : i ≤ 4) (hj : j ≤ 6) (hk : k ≤ D.length) (hl : l ≤ E.length) :
    mt.tabL.get 5 l &&& mt.tabK.get 5 k &&& mt.tabIJ.get 6 (j * 5 + i) =
      mask D E ⟨M, i, j, k, l⟩ := by
  simp only [validMaskTable, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hL, hK⟩, hIJ⟩, _⟩, _⟩ := hv
  have eL := hL l (by omega)
  have eK := hK k (by omega)
  have eIJ := hIJ j (by omega) i (by omega)
  rw [mask, eL, eK, eIJ]

/-- Check the valid flag tab condition in the quad fast geo reduction. -/
def validFlagTab (P Q : Nat) (B : Exceptions) (ft : BTree Nat) : Bool :=
  (List.range (P - 1)).all fun a0 =>
    (List.range (Q - 1)).all fun b0 =>
      ft.get 10 (a0 * 32 + b0) == flags (bucket B (a0 + 1) (b0 + 1))

/-- Check the fast check row condition in the quad fast geo reduction. -/
def fastCheckRow (P Q m : Nat) (mt : MaskTable) (ft : BTree Nat) (a : Nat) : Bool :=
  let w := 24 * P
  let h := m &&& (m >>> (24 * a)) &&& mt.tabBar.get 5 a
  (h &&& down w (h >>> w) 5 == 0) ||
    (List.range (Q - 1)).all (fun t =>
      let c := h &&& (h >>> (w * (t + 1)))
      c == 0 || (c &&& ft.get 10 ((a - 1) * 32 + t)) == c)

/-- Check the fast sparse condition in the quad fast geo reduction. -/
def fastSparse (P Q mask : Nat) (mt : MaskTable) (ft : BTree Nat) : Bool :=
  let m := mt.fullMask ^^^ mask
  (List.range (P - 1)).all (fun j => fastCheckRow P Q m mt ft (j + 1))

lemma fastSparse_eq {P Q mask : Nat} {B : Exceptions} {mt : MaskTable} {ft : BTree Nat}
    (hmt : validMaskTable P Q mt = true) (hft : validFlagTab P Q B ft = true) :
    fastSparse P Q mask mt ft = sparse P Q mask B := by
  simp only [validMaskTable, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hmt
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hBar⟩, hFull⟩ := hmt
  simp only [validFlagTab, List.all_eq_true, List.mem_range, beq_iff_eq] at hft
  unfold fastSparse sparse
  rw [hFull]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  unfold fastCheckRow checkRow bars
  rw [hBar j hj]
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range]
  refine or_congr_right (forall_congr' fun t => imp_congr_right fun ht => ?_)
  rw [Nat.add_sub_cancel, hft j hj t ht]

/-! ### Signed Row Permutations Preserving Orthogonality, Mod-2, and Divisibility -/

/-- The neg v data for the quad fast geo construction. -/
def negV (v : Vec) : Vec := (-v.1, -v.2.1, -v.2.2)

/-- The apply sign data for the quad fast geo construction. -/
def applySign (s : Nat) (M : Mat) : Mat :=
  let r0 := if s.testBit 0 then negV M.1 else M.1
  let r1 := if s.testBit 1 then M.2.2 else M.2.1
  let r2 := if s.testBit 1 then M.2.1 else M.2.2
  let r1' := if s.testBit 2 then negV r1 else r1
  let r2' := if s.testBit 3 then negV r2 else r2
  (r0, r1', r2')

lemma right_act_eq (r0 r1 r2 v : Vec) :
    right (act (r0, r1, r2) v) (r0, r1, r2) =
      (dot r0 v * r0.1 + dot r1 v * r1.1 + dot r2 v * r2.1,
       dot r0 v * r0.2.1 + dot r1 v * r1.2.1 + dot r2 v * r2.2.1,
       dot r0 v * r0.2.2 + dot r1 v * r1.2.2 + dot r2 v * r2.2.2) := rfl

lemma dot_negV (r v : Vec) : dot (negV r) v = -dot r v := by
  simp only [negV, dot, Int.neg_mul, Int.neg_add]

lemma right_act_applySign (s : Nat) (M : Mat) (v : Vec) :
    right (act (applySign s M) v) (applySign s M) = right (act M v) M := by
  rcases M with ⟨r0, r1, r2⟩
  unfold applySign
  dsimp only
  have hterm : ∀ (b : Bool) (r : Vec),
      let r' := if b then negV r else r
      dot r' v * r'.1 = dot r v * r.1 ∧
      dot r' v * r'.2.1 = dot r v * r.2.1 ∧
      dot r' v * r'.2.2 = dot r v * r.2.2 := by
    intro b r
    cases b
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte, dot_negV]
      simp only [negV, Int.neg_mul, Int.mul_neg, Int.neg_neg, and_self]
  have h0 := hterm (s.testBit 0) r0
  have h1 := hterm (s.testBit 2) (if s.testBit 1 then r2 else r1)
  have h2 := hterm (s.testBit 3) (if s.testBit 1 then r1 else r2)
  rw [right_act_eq, right_act_eq, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  cases s.testBit 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

lemma orth_applySign (s : Nat) (M : Mat) (H : Int) :
    orth (applySign s M) H = orth M H := by
  simp only [orth, right_act_applySign]

lemma neg_mod_two (a : Int) : (-a) % 2 = a % 2 := by omega

lemma dot_negV_mod2 (b : Bool) (r : Vec) :
    dot (if b then negV r else r) (0, 1, 1) % 2 = dot r (0, 1, 1) % 2 := by
  cases b
  · rfl
  · simp only [↓reduceIte]
    rw [dot_negV, neg_mod_two]

lemma cut2_applySign {s : Nat} {M : Mat} {H : Int}
    (h : cut 2 (act M (0, 1, 1)) = cut 2 (scale H (0, 1, 1))) :
    cut 2 (act (applySign s M) (0, 1, 1)) = cut 2 (scale H (0, 1, 1)) := by
  rcases M with ⟨r0, r1, r2⟩
  simp only [cut, act, scale, Prod.mk.injEq] at h ⊢
  obtain ⟨h0, h1, h2⟩ := h
  unfold applySign
  dsimp only
  rw [dot_negV_mod2, dot_negV_mod2, dot_negV_mod2]
  cases s.testBit 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨h0, h1, h2⟩
  · exact ⟨h0, h2, h1⟩

lemma cut_neg_eq {q : Int} {u v : Vec} (h : cut q u = cut q v) :
    cut q (negV u) = cut q (negV v) := by
  simp only [cut, negV, Prod.mk.injEq] at h ⊢
  have aux : ∀ a b : Int, a % q = b % q → (-a) % q = (-b) % q := by
    intro a b hab
    have hd : (a - b) % q = 0 := by rw [Int.sub_emod, hab, Int.sub_self, Int.zero_emod]
    have hq : q ∣ (a - b) := Int.dvd_of_emod_eq_zero hd
    have hq' : q ∣ (-a - -b) := by
      have : -a - -b = -(a - b) := by omega
      rw [this]; exact Int.dvd_neg.mpr hq
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hq')
  exact ⟨aux _ _ h.1, aux _ _ h.2.1, aux _ _ h.2.2⟩

lemma scalar_negV (r d : Vec) : Mark.scalar (negV r) d = -Mark.scalar r d := by
  unfold Mark.scalar negV
  split <;> [rfl; (split <;> rfl)]

lemma scale_neg (k : Int) (d : Vec) : scale (-k) d = negV (scale k d) := by
  simp only [scale, negV, Int.neg_mul]

lemma row_neg {q : Int} {r d : Vec} (h : cut q r = cut q (scale (Mark.scalar r d) d)) :
    cut q (negV r) = cut q (scale (Mark.scalar (negV r) d) d) := by
  rw [scalar_negV, scale_neg]
  exact cut_neg_eq h

lemma row_cond_neg {q : Int} (b : Bool) {r d : Vec}
    (h : cut q r = cut q (scale (Mark.scalar r d) d)) :
    let r' := if b then negV r else r
    cut q r' = cut q (scale (Mark.scalar r' d) d) := by
  cases b
  · exact h
  · exact row_neg h

lemma multiple_applySign {q : Int} {s : Nat} {M : Mat} {d : Vec}
    (h : multiple q M d = true) : multiple q (applySign s M) d = true := by
  rcases M with ⟨r0, r1, r2⟩
  simp only [multiple, rows, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  unfold applySign
  dsimp only
  refine ⟨⟨row_cond_neg _ h0, row_cond_neg _ ?_⟩, row_cond_neg _ ?_⟩
  · cases s.testBit 1
    · exact h1
    · exact h2
  · cases s.testBit 1
    · exact h2
    · exact h1

/-! ### Base Pool and Fast Box Accumulator -/

/-- A geometric coverage entry with the bounds used in the checker. -/
structure BaseEntry where
  /-- The integer matrix implementing the rotation. -/
  mat : Mat
  /-- The index of the first direction in the certificate. -/
  i : Nat
  /-- The index of the second direction in the certificate. -/
  j : Nat
  /-- The index of the remaining direction in the certificate. -/
  k : Nat
  /-- The l component of the base entry data. -/
  l : Nat

/-- The base pool data for the quad fast geo construction. -/
abbrev BasePool := BTree BaseEntry

/-- Check the base ok condition in the quad fast geo reduction. -/
def baseOk (p q : Nat) (D E : List Vec) (e : BaseEntry) : Bool :=
  let H : Int := 15 * (p : Int) * (q : Int)
  decide (e.i ≤ 4) && decide (e.j ≤ 6) && decide (e.k ≤ D.length) && decide (e.l ≤ E.length) &&
  orth e.mat H &&
  (cut 2 (act e.mat (0, 1, 1)) == cut 2 (scale H (0, 1, 1))) &&
  multiple 3 e.mat (dir dirs3 e.i) &&
  multiple 5 e.mat (dir dirs5 e.j) &&
  multiple p e.mat (dir D e.k) &&
  multiple q e.mat (dir E e.l)

/-- The pool valid data for the quad fast geo construction. -/
def poolValid (p q : Nat) (D E : List Vec) : BasePool → Bool
  | .leaf e => baseOk p q D E e
  | .node l r => poolValid p q D E l && poolValid p q D E r

lemma poolValid_get {p q : Nat} {D E : List Vec} {pool : BasePool}
    (hv : poolValid p q D E pool = true) (d idx : Nat) :
    baseOk p q D E (pool.get d idx) = true := by
  induction pool generalizing d idx with
  | leaf e => simpa [BTree.get, poolValid] using hv
  | node l r ihl ihr =>
    simp only [poolValid, Bool.and_eq_true] at hv
    cases d with
    | zero => exact ihl hv.1 0 0
    | succ d' =>
      rw [BTree.get]
      split
      · exact ihr hv.2 d' idx
      · exact ihl hv.1 d' idx

/-- The decode entry data for the quad fast geo construction. -/
def decodeEntry (depth : Nat) (pool : BasePool) (code : Nat) : Cell :=
  let e := pool.get depth (code >>> 4)
  ⟨applySign (code &&& 15) e.mat, e.i, e.j, e.k, e.l⟩

/-- Check the box hit fast condition in the quad fast geo reduction. -/
def boxHitFast (H rhs : Int) (x b r : Vec) (M : Mat) : Bool :=
  let f := right (-1, -2, 4) M
  let g := right (1, -4, -2) M
  let j := right (4, 1, 1) M
  let u := right (2, -1, 1) M
  let lu := lo u b r
  ((dot f x + H) % 11 == 0) && ((dot g x + H) % 11 == 0) &&
  (decide (0 ≤ lo f b r) || decide (0 ≤ lo g b r)) &&
  decide (0 ≤ lo j b r) && decide (0 ≤ lu) &&
  decide (rhs ≤ (8 * lu) ^ 2)

/-- The numerical fast mask parameter for the quad fast geo construction. -/
def fastMask (mt : MaskTable) (e : BaseEntry) : Nat :=
  mt.tabL.get 5 e.l &&& mt.tabK.get 5 e.k &&& mt.tabIJ.get 6 (e.j * 5 + e.i)

/-- The fast accum go data for the quad fast geo construction. -/
def fastAccumGo (H rhs : Int) (mt : MaskTable) (depth : Nat) (pool : BasePool) (x b r : Vec) :
  List Nat → Nat
  | [] => 0
  | code :: rest =>
    let e := pool.get depth (code >>> 4)
    let M := applySign (code &&& 15) e.mat
    (if boxHitFast H rhs x b r M then fastMask mt e else 0) ||| fastAccumGo H rhs mt depth pool x
      b r rest

/-- The fast accum data for the quad fast geo construction. -/
def fastAccum (H : Int) (mt : MaskTable) (depth : Nat) (pool : BasePool) (x b r : Vec) (codes :
  List Nat) : Nat :=
  fastAccumGo H (16 * H ^ 2 * hi b r) mt depth pool x b r codes

lemma fastAccum_append (H : Int) (mt : MaskTable) (depth : Nat) (pool : BasePool) (x b r : Vec)
    (a b' : List Nat) :
    fastAccum H mt depth pool x b r (a ++ b') =
      fastAccum H mt depth pool x b r a ||| fastAccum H mt depth pool x b r b' := by
  unfold fastAccum
  induction a with
  | nil => simp [fastAccumGo]
  | cons code rest ih =>
    simp only [List.cons_append, fastAccumGo, ih, Nat.or_assoc]

lemma hit_of_baseOk {p q : Nat} {D E : List Vec}
    {x b r : Vec} {e : BaseEntry} {s : Nat}
    (hb : baseOk p q D E e = true) :
    hit p q D E x b r ⟨applySign s e.mat, e.i, e.j, e.k, e.l⟩ =
      boxHitFast (15 * (p : Int) * (q : Int)) (16 * (15 * (p : Int) * (q : Int)) ^ 2 * hi b r) x b
        r (applySign s e.mat) := by
  simp only [baseOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, horth⟩, hcut2⟩, hm3⟩, hm5⟩, hmp⟩, hmq⟩ := hb
  unfold hit boxHitFast
  have h1 : decide (e.j ≤ 6) = true := decide_eq_true hj
  have h2 : orth (applySign s e.mat) (15 * (p : Int) * (q : Int)) = true := by
    rw [orth_applySign]; exact horth
  have h3 : (cut 2 (act (applySign s e.mat) (0, 1, 1)) ==
      cut 2 (scale (15 * (p : Int) * (q : Int)) (0, 1, 1))) = true :=
    beq_iff_eq.mpr (cut2_applySign hcut2)
  have h4 : multiple 3 (applySign s e.mat) (dir dirs3 e.i) = true := multiple_applySign hm3
  have h5 : multiple 5 (applySign s e.mat) (dir dirs5 e.j) = true := multiple_applySign hm5
  have h6 : multiple p (applySign s e.mat) (dir D e.k) = true := multiple_applySign hmp
  have h7 : multiple q (applySign s e.mat) (dir E e.l) = true := multiple_applySign hmq
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.true_and]

lemma mask_of_baseOk {p q : Nat} {D E : List Vec} {mt : MaskTable} {e : BaseEntry} {s : Nat}
    (hmt : validMaskTable D.length E.length mt = true)
    (hb : baseOk p q D E e = true) :
    fastMask mt e = mask D E ⟨applySign s e.mat, e.i, e.j, e.k, e.l⟩ := by
  simp only [baseOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hl⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hb
  exact validMaskTable_eq hmt hi hj hk hl

theorem fastAccum_eq {p q : Nat} {D E : List Vec} {mt : MaskTable}
    {depth : Nat} {pool : BasePool} {x b r : Vec}
    (hmt : validMaskTable D.length E.length mt = true)
    (hp : poolValid p q D E pool = true)
    (codes : List Nat) :
    fastAccum (15 * (p : Int) * (q : Int)) mt depth pool x b r codes =
      score p q D E x b r (codes.map (decodeEntry depth pool)) := by
  unfold fastAccum
  induction codes with
  | nil => rfl
  | cons code rest ih =>
    simp only [fastAccumGo, List.map_cons, score, decodeEntry, ih]
    have hb := poolValid_get hp depth (code >>> 4)
    rw [hit_of_baseOk hb, mask_of_baseOk hmt hb]

theorem fastTerminal {p q P Q : Nat} {H : Int} {D E : List Vec} {mt : MaskTable} {ft : BTree Nat}
    {depth : Nat} {pool : BasePool} {x b r : Vec} {B : Exceptions}
    {prev post : Nat} {codes : List Nat}
    (hH : H = 15 * (p : Int) * (q : Int)) (hP : P = D.length) (hQ : Q = E.length)
    (hmt : validMaskTable P Q mt = true)
    (hp : poolValid p q D E pool = true)
    (hft : validFlagTab P Q B ft = true)
    (h : prev ||| fastAccum H mt depth pool x b r codes = post)
    (e : fastSparse P Q post mt ft = true) :
    Certified p q D E x b r B prev := by
  subst hH; subst hP; subst hQ
  refine ⟨.leaf (codes.map (decodeEntry depth pool)), ?_⟩
  rw [verify, ← fastAccum_eq hmt hp, h, ← fastSparse_eq hmt hft, e]

theorem fastBranch {p q P Q : Nat} {H : Int} {D E : List Vec} {mt : MaskTable}
    {depth : Nat} {pool : BasePool} {x b r : Vec} {B : Exceptions}
    {prev post : Nat} {codes : List Nat}
    (hH : H = 15 * (p : Int) * (q : Int)) (hP : P = D.length) (hQ : Q = E.length)
    (hmt : validMaskTable P Q mt = true)
    (hp : poolValid p q D E pool = true)
    (h : prev ||| fastAccum H mt depth pool x b r codes = post)
    (ha : Certified p q D E x (child b r 1 1 1) r B post)
    (hc : Certified p q D E x (child b r 1 (-1) (-1)) r B post)
    (hd : Certified p q D E x (child b r (-1) 1 (-1)) r B post)
    (he : Certified p q D E x (child b r (-1) (-1) 1) r B post) :
    Certified p q D E x b r B prev := by
  subst hH; subst hP; subst hQ
  obtain ⟨a, ha⟩ := ha
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  obtain ⟨e, he⟩ := he
  refine ⟨.split (codes.map (decodeEntry depth pool)) a c d e, ?_⟩
  rw [verify]
  dsimp
  rw [← fastAccum_eq hmt hp, h, ha, hc, hd, he]
  rfl

theorem fastChain {H : Int} {mt : MaskTable} {depth : Nat} {pool : BasePool} {x b r : Vec}
    {u v w : Nat} {a c : List Nat}
    (h1 : u ||| fastAccum H mt depth pool x b r a = v)
    (h2 : v ||| fastAccum H mt depth pool x b r c = w) :
    u ||| fastAccum H mt depth pool x b r (a ++ c) = w := by
  rw [fastAccum_append, ← Nat.or_assoc, h1, h2]

end Sun273568.Quad
