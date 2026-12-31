/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bruhat.FloorGroups

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Size filtrations; size bounds for minors, heads and group elements near two frames.
Q_j is `Shape.Form.unitriGroup`, 𝒩_{<j} is `Shape.Form.unipotentBelow`, w_p is `weylElem`. -/

@[expose] public section

namespace GRH

open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}

/-- A size: sets B_i ∋ 0, 1 of A, stable under − and involution, B_iB_j ⊂ B_{i+j}, sums of ≤
rank+1 terms of B_i in B_{i+1}, Gram matrix and inverse in B₁. -/
structure Size where
  /-- The scalars whose size is bounded at the given index. -/
  ofSize : ℕ → Set A
  mul_mem_ofSize {i j x y} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  sum_mem_ofSize {i} {n : Type} [Fintype n] {f : n → A} :
    card n ≤ 𝔰.r + 1 → (∀ a, f a ∈ ofSize i) → ∑ a, f a ∈ ofSize (i + 1)
  neg_star_mem_ofSize {i x} : (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)
  zero_one_mem_ofSize i : 0 ∈ ofSize i ∧ 1 ∈ ofSize i
  gram_mem_ofSize : (∀ i j, T.splitGram i j ∈ ofSize 1) ∧ ∀ i j, T.splitGram⁻¹ i j ∈ ofSize 1

variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}

/-- The element w_q⁻¹w_p of the unitary group of V over A, for the Weyl elements w_p, w_q of
length j. -/
noncomputable def weylRatio j p q := (weylElem j q)⁻¹ * (weylElem j p : T.G)

lemma coe_weylRatio : (weylRatio j p q : T.G).val.val = diagonal fun i ↦
    ite (floorOf i < j ⊓ 𝔰.ϱ) (ite
    (level i < 𝔰.ϱ) (p (floorOf i) / q (floorOf i)).val (star (q (floorOf i) / p (floorOf i)).val))
  1 := by
  ext i k
  change (((weylElem j q : T.G)⁻¹).val.val * (weylElem j p : T.G).val.val) i k = _
  rw [Matrix.mul_apply]
  obtain ⟨involution, sameFloor, levelSum⟩ := oppositeIndex_spec k
  by_cases active : floorOf k < j ∧ floorOf k < 𝔰.ϱ
  · have swapLevel : level (oppositeIndex k) < 𝔰.ϱ ↔ ¬level k < 𝔰.ϱ := by
      grind [floorOf_level_cases k]
    obtain rfl | different := eq_or_ne i k
    · by_cases firstHalf : level i < 𝔰.ϱ
      · rw [diagonal_apply_eq, div_eq_inv_mul]
        simp [weylElem, weylOn, active, involution, sameFloor, swapLevel,
          firstHalf]
      · simp [weylElem, weylOn, active, involution, sameFloor, swapLevel,
          firstHalf, division_def]
    · simp [weylElem, weylOn, active, involution, sameFloor, different,
        diagonal]
  · obtain rfl | different := eq_or_ne i k
    · simp [weylElem, weylOn, active]
    · simp [weylElem, weylOn, active, different, diagonal]

lemma weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := rfl

/-- For a < ϱ, the number of basis indices of floor (`floorOf`) at least a + 1 is k + 1
+ 2(ϱ − (a + 1)), the rank of the orthogonal complement of the first a + 1 hyperbolic
planes. -/
lemma card_succ_le_floorOf : card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 *
  (𝔰.ϱ - (a + 1)) := by simp [card_congr .subtypeSum, Fintype.card_subtype, filter_lt_eq_Ioi]; lia

namespace Size

/-- The vector v has size i: all its entries lie in B_i. -/
def vecsOfSize i := {v : n → A | ∀ a, v a ∈ S.ofSize i}

/-- The matrix X has size i: all its entries lie in B_i. -/
def HasMatSize i (X : Matrix l n A) := ∀ a b, X a b ∈ S.ofSize i

/-- The units p form a head of length j for the size S: the inverse of every product D_l =
p₁⋯p_l, l ≤ j, has size 1. -/
def IsHead j (p : ℕ → Aˣ) := ∀ l ≤ j, (∏ a ∈ .range l, p a)⁻¹.val ∈ S.ofSize 1

attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

lemma IsHead.star_head : S.IsHead j p → S.IsHead j (star p) := by simp [IsHead, ← star_prod]

lemma mem_ofSize_mono (h : α ∈ S.ofSize i) (e : i ≤ j := by lia) :
  α ∈ S.ofSize j := by grind [S.mul_mem_ofSize h (S.zero_one_mem_ofSize (j - i)).2]

lemma sub_mem_ofSize : α ∈ S.ofSize i → β ∈ S.ofSize i → α - β ∈ S.ofSize (i + 1) := by
  simpa [sub_eq_add_neg] using S.sum_mem_ofSize (f := ![α, -β]) (by simp +arith)

lemma HasMatSize.mono (h : S.HasMatSize i X) (e : i ≤ j := by lia) : S.HasMatSize j X :=
  (S.mem_ofSize_mono <| h · ·)

lemma HasMatSize.one : S.HasMatSize i (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) := by simp

lemma HasMatSize.sub : S.HasMatSize i X → S.HasMatSize i Z →
  S.HasMatSize (i + 1) (X - Z) := by simp_all [sub_mem_ofSize]

lemma dotProduct_mem_ofSize (h : ∀ a, v a ≠ 0 → w a ∈ S.ofSize i) (k : v ∈ S.vecsOfSize j) :
  w ⬝ᵥ v ∈ S.ofSize (i + j + 1) :=
  S.sum_mem_ofSize le_self_add (by grind [mul_mem_ofSize, zero_one_mem_ofSize, vecsOfSize])

lemma HasMatSize.mulVec : S.HasMatSize i X → v ∈ S.vecsOfSize j →
  X *ᵥ v ∈ S.vecsOfSize (i + j + 1) := fun h k _ ↦ dotProduct_mem_ofSize (by tauto) k

lemma HasMatSize.mul {Y : Matrix 𝔰.BesselIndex n A} : S.HasMatSize i X → S.HasMatSize j Y →
  S.HasMatSize (i + j + 1) (X * Y) := fun h k _ b ↦ h.mulVec (k · b) _

lemma det_mem_ofSize : ∀ Z : Matrix (Fin j) _ A, j ≤ 𝔰.ϱ → S.HasMatSize 7 Z →
  Z.det ∈ S.ofSize (8 * j) := j.rec (by simp) fun _ k Z _ h ↦
  det_succ_row_zero' Z ▸ mem_ofSize_mono (S.sum_mem_ofSize (by simp; lia) fun _ ↦
  S.mul_mem_ofSize (i := 7) (by simp_all [neg_one_pow_eq_ite]) (k _ (by lia) (by tauto)))

/-- Let JX = YᴴJ, J the Gram matrix of V. If every row n of Y with J_{nb} ≠ 0 has size i, then
the entry X_{ab} has size i + 4. -/
lemma adjoint_apply_mem_ofSize [IsHermUnit T.splitGram]
    {X Y} (e : T.splitGram * X = Yᴴ * T.splitGram) a b (h : ∀ n,
  T.splitGram n b ≠ 0 → Y n ∈ S.vecsOfSize i) : X a b ∈ S.ofSize (i + 4) :=
  nonsing_inv_mul_cancel_left _ X (‹IsHermUnit _›.isUnit.map detMonoidHom) ▸ e ▸ mem_ofSize_mono
  (HasMatSize.mulVec S.gram_mem_ofSize.2 (fun m ↦
  dotProduct_mem_ofSize (by simpa using h · · m) (S.gram_mem_ofSize.1 · b)) a)

lemma HasMatSize.inv [IsHermUnit T.splitGram]
    (h : S.HasMatSize i x.val.val) : S.HasMatSize (i + 4) x⁻¹.val.val :=
  (adjoint_apply_mem_ofSize (U.form_mul_inv_eq _) · · (by tauto))

lemma row_mem_ofSize_of_dual_frame m (h : ∀ a, a.val < j → ∃ w,
  (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧ X *ᵥ w ∈ S.vecsOfSize d) (z : ∀ k,
  j ≤ floorOf k ∨ level k ≤ 𝔰.ϱ → X m k ∈ S.ofSize d) i : ∀ k, j ≤ floorOf k + i ∨ level k ≤ 𝔰.ϱ →
  X m k ∈ S.ofSize (d + (c + 3) * i) := i.rec z fun i ih k l ↦ by_cases (mem_ofSize_mono <|
  ih k ·) fun _ ↦ (h ⟨floorOf k, by grind⟩ (by lia)).rec fun w ⟨_, hw, e⟩ ↦ mem_ofSize_mono
  (by simpa [entrywise] using sub_mem_ofSize (mem_ofSize_mono (e m)) (dotProduct_mem_ofSize
  (fun k l ↦ ih k (by grind [level_le_or_exists_dual, Matrix.one_apply, -Sum])) fun l ↦
  sub_mem_ofSize (hw l) (HasMatSize.one l k)))

/-- Back substitution. Let u ∈ 𝒩_{<j} and r = rBar be a unit of size 1. If for each a ≤ min(j, ϱ)
some w ∈ e*_a + ⟨e₁, …, e_a⟩^⊥ has w and (w − uw)/r of size c, then (1 − u⁻¹)/r has size c +
4 + (2c + 8)j. -/
lemma hasMatSize_one_sub_inv [IsHermUnit T.splitGram]
    (hu : u ∈ unipotentBelow j) (hr : star r.val = r ∧ ↑r ∈ S.ofSize 1) (h :
  ∀ a : Fin 𝔰.ϱ, a.val < j → ∃ w, (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧
  (r⁻¹.val • (1 - u.val.val)) *ᵥ w ∈ S.vecsOfSize c) : S.HasMatSize (c + 4 + (2 * c + 8) *
  j) (r⁻¹.val •
  (1 - u⁻¹.val.val)) := fun i k ↦ mem_ofSize_mono (row_mem_ofSize_of_dual_frame i (h · · |>.elim
  fun w ⟨e, m, n⟩ ↦ ⟨u *ᵥ w, by grind [unitriGroup_mulVec_dual (unipotentBelow_le_unitriGroup hu)
  .refl], fun k ↦ by
  simpa using (sub_mem_ofSize (mem_ofSize_mono (m k)) (S.mul_mem_ofSize hr.2 (n k))),
  (mem_ofSize_mono <| by simpa using S.neg_star_mem_ofSize.1.2 <| n ·)⟩) (fun k e ↦
  adjoint_apply_mem_ofSize
  (by simp [*, ← inverse_star_unit, ← U.form_mul_inv_eq]) i k fun n l ↦
  (row_mem_ofSize_of_dual_frame n h (fun m _ ↦ by simp [mem_unipotentBelow.1 hu n m (by grind
  [splitGram_eq_ite_oppositeIndex, oppositeIndex_spec, -Sum])]) j · (by lia))) j k (by lia))

variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.val.val) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h

/-- Let K consist of elements of size 1, j ≤ ϱ, s ∈ Q_j, sg ∈ K, and let Q_j w_p⁻¹g meet K. For
a ≤ j, every entry of the column D_a·s e*_a, D_a = p₁⋯p_a, has size 9(ϱ+1). -/
lemma minor_mul_dual_mem_ofSize [IsHermUnit T.splitGram]
    (ha : a < j) i : (∏ b ∈ .range (a + 1), p b).val * s.val.val i (eStar a) ∈
    S.ofSize (9 * 𝔰.n) := by
  obtain ⟨η, hη, hηK⟩ := h'
  let c : Fin (a + 1) → Fin 𝔰.ϱ := Fin.castLE a.is_lt
  let R (b : Fin (a + 1)) : 𝔰.BesselIndex := if b = .last a then i else eStar (c b)
  let Z : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    (s * weylElem j p * η⁻¹).val.val.submatrix R fun d ↦ inl (c d)
  have Z_size : S.HasMatSize 7 Z := fun b d ↦ by
    simpa [Z, Matrix.mul_assoc] using (o h.2).mul (o hηK).inv (R b) (inl (c d))
  -- Z = L C, where L is the same block of s w_p (w_p sends e_d to p d e*_d) and C is the block of
  -- η⁻¹ on e_0, …, e_a. L is lower triangular, C is unitriangular since η⁻¹ ∈ R^(j).
  let L : Matrix (Fin (a + 1)) (Fin (a + 1)) A := of fun b d ↦ s.val.val (R b) (eStar (c d)) * p d
  let C : Matrix (Fin (a + 1)) (Fin (a + 1)) A :=
    η⁻¹.val.val.submatrix (fun b ↦ inl (c b)) fun d ↦ inl (c d)
  have column (m : 𝔰.BesselIndex) (d : Fin (a + 1)) (hm : d ≤ level m) :
      η⁻¹.val.val m (inl (c d)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) m (inl (c d)) :=
    mem_unitriGroup.mp (inv_mem hη) m _ hm (.inl (by
      simpa [c, floorOf, level] using (Nat.le_of_lt_succ d.is_lt).trans_lt ha))
  have det_C : C.det = 1 := det_eq_one_of_unitriangular (lev := id) fun b d hbd ↦
    (column (inl (c b)) d hbd).trans (by simp [c, Matrix.one_apply])
  have Z_eq : Z = L * C := by
    ext b d
    -- Rows other than e_0, …, e_a have level at least d, so the column e_d of η⁻¹ vanishes there.
    have h_zero (m : 𝔰.BesselIndex) (hm : m ∉ Set.range fun e ↦ inl (c e)) :
        η⁻¹.val.val m (inl (c d)) = 0 := by
      have h_level : ↑d ≤ level m := by
        obtain e | (e | e) := m
        · exact le_of_not_gt fun he ↦ hm ⟨⟨e, Nat.lt_trans he d.is_lt⟩, rfl⟩
        · exact (c d).is_lt.le
        · exact (c d).is_lt.le.trans ((by simp [level]; omega))
      rw [column m d h_level, one_apply_ne fun h_eq ↦ hm ⟨d, h_eq.symm⟩]
    have h_weyl (e : Fin (a + 1)) : (s * weylElem j p).val.val (R b) (inl (c e)) = L b e := by
      have he_lt : e.val < j ∧ e.val < 𝔰.ϱ := by lia
      simp [L, Matrix.mul_apply, c, he_lt, weylElem, weylOn, level]
    calc Z b d = ∑ m, (s * weylElem j p).val.val (R b) m * η⁻¹.val.val m (inl (c d)) := by
          simp only [Z, submatrix_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
      _ = ∑ e, (s * weylElem j p).val.val (R b) (inl (c e)) * C e d :=
          (sum_of_injective _ (inl_injective.comp (Fin.castLE_injective _)) _ _
            (fun m hm ↦ by rw [h_zero m hm, mul_zero]) fun _ ↦ rfl).symm
      _ = (L * C) b d := by simp only [h_weyl, Matrix.mul_apply]
  -- The row of s at e*_b agrees with that of 1 outside the columns e*_d, d < b; so L is lower
  -- triangular, with p b on the diagonal for b < a.
  have s_row (b d : Fin (a + 1)) (hbd : b ≤ d) :
      s.val.val (eStar (c b)) (eStar (c d)) = if b = d then 1 else 0 := by
    have hb : (c b).val < j := (Nat.le_of_lt_succ b.is_lt).trans_lt ha
    have h_ne (e : Fin 𝔰.ϱ) (he : e < c b) : (eStar (c d) : 𝔰.BesselIndex) ≠ eStar e := by
      simpa using (he.trans_le (show c b ≤ c d from hbd)).ne'
    rw [unitriGroup_dual_row h.1 hb _ h_ne]
    simp [c, Matrix.one_apply]
  have L_lower : L.BlockTriangular OrderDual.toDual := fun b d (hbd : b < d) ↦ by
    simp [L, R, Fin.ne_last_of_lt hbd, s_row b d hbd.le, hbd.ne]
  have L_diag (b : Fin a) : L b.castSucc b.castSucc = p b := by simp [L, R, s_row]
  have L_last : L (.last a) (.last a) = s.val.val i (eStar a) * p a := by simp [L, R, c, castLE]
  have det_Z : Z.det = (∏ b ∈ Finset.range (a + 1), p b).val * s.val.val i (eStar a) := by
    rw [det_eq_of_eq_mul_det_one C det_C Z_eq, det_of_isLowerTriangular _ L_lower,
      prod_univ_castSucc, L_last, prod_range_succ, prod_range]
    simp only [L_diag, Units.val_mul, Units.coe_prod]
    ring
  rw [← det_Z]
  exact mem_ofSize_mono (det_mem_ofSize Z a.is_lt Z_size)

/-- Let K consist of elements of size 1 and j ≤ ϱ. If sg ∈ K for an s in Q_j and Q_j w_p⁻¹g
meets K, then every product D_l = p₁⋯p_l, l ≤ j, has size 9(ϱ+1). -/
lemma minors_mem_ofSize [IsHermUnit T.splitGram] :
    ∀ l ≤ j, (∏ a ∈ .range l, p a).val ∈ S.ofSize (9 * 𝔰.n) := by
  rintro (_ | l) e
  · simp
  lift l to Fin 𝔰.ϱ using by lia
  simpa +contextual [unitriGroup_dual_row h.1 e] using
    minor_mul_dual_mem_ofSize o hj h' h e (eStar l)

/-- Let K consist of elements of size 1, j ≤ ϱ, s ∈ Q_j, sg ∈ K, and let Q_j w_p⁻¹g meet K. If p
is a head, then p_a, p_a⁻¹ and the column s e*_a, a ≤ j, have size 10(ϱ+1). -/
lemma head_entries_mem_ofSize [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (ha : a < j) : let N := S.ofSize (10 * 𝔰.n)
  (p a).val ∈ N ∧ (p a)⁻¹.val ∈ N ∧ ∀ i, s.val.val i (eStar a) ∈ N := by
  let P (l : ℕ) : Aˣ := ∏ b ∈ range l, p b
  have quotient {l m : ℕ} (hl : l ≤ j) (hm : m ≤ j) : ((P l)⁻¹ * P m).val ∈ S.ofSize (10 * 𝔰.n) :=
    mem_ofSize_mono (S.mul_mem_ofSize (hp l hl) (minors_mem_ofSize o hj h' h m hm))
  have successor : P (a + 1) = P a * p a := prod_range_succ p a
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simpa only [successor, inv_mul_cancel_left] using quotient ha.le ha
  · simpa only [successor, _root_.mul_inv_rev, inv_mul_cancel_right] using quotient ha ha.le
  · have entry : s.val.val i (eStar a) = (P (a + 1))⁻¹.val *
      ((P (a + 1)).val * s.val.val i (eStar a)) := by
      simp [← mul_assoc]
    rw [entry]
    exact mem_ofSize_mono (S.mul_mem_ofSize (hp _ ha) (minor_mul_dual_mem_ofSize o hj h' h ha i))

/-- Let K consist of elements of size 1, j ≤ ϱ, s ∈ 𝒩_{<j}, sg ∈ K, and let Q_j w_p⁻¹g meet K.
If p is a head, then g has size 60(ϱ+1)² and w_p⁻¹g has size 99(ϱ+1)². -/
lemma hasMatSize_of_isHead [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (hν : s ∈ unipotentBelow j) :
  S.HasMatSize (60 * 𝔰.n ^ 2) g.val.val ∧ S.HasMatSize (99 * 𝔰.n ^ 2) ((weylElem j p)⁻¹ *
      g).val.val := by
  let c := 10 * 𝔰.n + 1
  have column (a : Fin 𝔰.ϱ) (ha : a < j) (i : 𝔰.BesselIndex) :
      s.val.val i (eStar a) ∈ S.ofSize (10 * 𝔰.n) :=
    (head_entries_mem_ofSize o hj h' h hp ha).2.2 i
  have back : S.HasMatSize (c + 4 + (2 * c + 8) * j) (1 - s⁻¹.val.val) := by
    have step := hasMatSize_one_sub_inv (S := S) (r := 1) (c := c) hν (by simp) ?_
    · simpa only [inv_one, Units.val_one, one_smul] using step
    intro a ha
    refine ⟨Pi.single (eStar a) 1, ?_, ?_, ?_⟩
    · intro b _
      simp [Pi.single_apply]
    · simp [vecsOfSize, Pi.single_apply]
    · intro i
      simp only [inv_one, Units.val_one, one_smul, Matrix.mulVec_single_one]
      exact sub_mem_ofSize (by simp) (column a ha i)
  have invSize : S.HasMatSize (c + 4 + (2 * c + 8) * j + 1) s⁻¹.val.val := by
    simpa only [sub_sub_cancel] using HasMatSize.one.sub back
  have numeric : c + 4 + (2 * c + 8) * j + 1 + 1 + 1 ≤ 60 * 𝔰.n ^ 2 := by
    have product := Nat.mul_le_mul_left (2 * c + 8) hj
    dsimp [c] at product ⊢
    change (10 * (𝔰.ϱ + 1) + 1) + 4 + (2 * (10 * (𝔰.ϱ + 1) + 1) + 8) * j + 1 + 1 + 1 ≤
      60 * (𝔰.ϱ + 1) ^ 2
    change (2 * (10 * (𝔰.ϱ + 1) + 1) + 8) * j ≤
      (2 * (10 * (𝔰.ϱ + 1) + 1) + 8) * 𝔰.ϱ at product
    nlinarith
  have gSize : S.HasMatSize (60 * 𝔰.n ^ 2) g.val.val := by
    refine HasMatSize.mono (e := numeric) ?_
    simpa [Matrix.mul_assoc] using invSize.mul (o h.2)
  have weylSize : S.HasMatSize (10 * 𝔰.n) ((weylElem j p : T.G)⁻¹).val.val := by
    intro i k
    by_cases active : floorOf k < j ∧ floorOf k < 𝔰.ϱ
    · have entries := head_entries_mem_ofSize o hj h' h hp (a := ⟨floorOf k, active.2⟩) active.1
      simp [weylElem, active, entries.1, entries.2.1]
    · simp [weylElem, active]
  exact ⟨gSize, (weylSize.mul gSize).mono (by
    change 10 * (𝔰.ϱ + 1) + 60 * (𝔰.ϱ + 1) ^ 2 + 1 ≤ 99 * (𝔰.ϱ + 1) ^ 2
    nlinarith)⟩

end Size

end GRH
