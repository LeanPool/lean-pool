/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Blocks

/-! # Affine center for the selected conjugates

Set c equal to the image of zero under the selected product.
Each selected average nearly fixes F_a(c). The whole product
therefore moves F_a(c) by little. Replacing its linear part by
the rounded projection shows F_a(c)-c is close to the subspace.
-/

@[expose] public section

namespace BabaiDiameter

-- HexRotationCenter.lean
section

namespace HexRotation.Source
open RotationWord Module Scale
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : List J} {n P m : ℕ}
    {L : List (Index J P)} {Q : Submodule ℝ E}
    (s : Source A w n P m) (q : Selected A w m L Q)
include q

lemma length_bound : (L.length : ℝ) * (P : ℝ) ^ 5 ≤ (P : ℝ) ^ 6 := by
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.size)
    (by positivity : 0 ≤ (P : ℝ) ^ 5)).trans_eq (pow_succ' (P : ℝ) 5).symm

include s

theorem origin_bound :
    ‖origin (average A w m) (translate A w m) L‖ ≤ (P : ℝ) ^ 6 :=
  (origin_norm s.contracts s.centers L).trans (length_bound q)

theorem fixes_center (i : Index J P) (hi : i.val.length ≤ L.length) :
    let c := origin (average A w m) (translate A w m) L
    ‖translate A w m i + average A w m i c - c‖ ≤ cost P := by
  exact (fixes_origin s.contracts s.centers (by positivity) (Scale.positive s.large 1600).le
    i (s.stable i) (s.averaged_translation i) (s.swaps i) (s.centers_swap i)
    L (length_bound q) q.close (q.fixed i hi)).trans (center_cost s.large q.size)

theorem fixes_image (a : J) (i : Index J P) (hi : i ∈ L) :
    let c := origin (average A w m) (translate A w m) L
    let y := A.step a + A.letter a c
    ‖translate A w m i + average A w m i y - y‖ ≤ tau P 700 + cost P := by
  let c := origin (average A w m) (translate A w m) L
  have hd : (A.rev a :: i.val).length ≤ L.length := q.shallow i hi
  let j : Index J P := ⟨A.rev a :: i.val, hd.trans q.size⟩
  have hn : 0 < n := (by decide : 0 < 2).trans_le s.degree
  have h := affine_transport A hn s.powers (spun A w i) (spun A w j) a
    (conjugated_swap A w i.val a) s.pos (s.valid i).1 (s.valid j).1 c
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (A.step a + A.letter a (translate A w m j + average A w m j c)) _).trans
    (add_le_add (h.trans (drift s.large)) ?_)
  rw [add_sub_add_left_eq_sub, norm_difference]
  exact s.fixes_center q j hd

theorem residual (a : J) :
    let c := origin (average A w m) (translate A w m) L
    ‖(A.step a + A.letter a c - c) - Q.starProjection (A.step a + A.letter a c - c)‖ ≤
      tau P 16 := by
  let c := origin (average A w m) (translate A w m) L
  let y := A.step a + A.letter a c
  have hb : ‖y‖ ≤ (P : ℝ) ^ 7 := by
    refine (norm_add_le _ _).trans (le_trans ?_ (image_bound s.large))
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add (s.jump a) (s.origin_bound q)
  have hx := affine_fixes s.contracts L y (fun i hi => s.fixes_image q a i hi)
  have hc := (q.close y).trans (mul_le_mul_of_nonneg_left hb (Scale.positive s.large _).le)
  exact (from_fixed_point _ y c hx hc).trans (final_center s.large q.size)

end
end HexRotation.Source

end

-- HexRotationGeometry.lean
section

/-! # The rank reduction in Lemma 16

Average the powers of the conjugates themselves. Rounding the product
of these averages once gives both a proper subspace and an affine
center. The original shifts may fail to satisfy the inverse rule.
-/
namespace HexRotation
open RotationWord Module

theorem geometry {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (hp : 100 ≤ P) (hn : 2 ≤ n) (hnp : n ≤ P)
    (hr : finrank ℝ E ≤ P) (hj : ∀ a, ‖A.step a‖ ≤ (P : ℝ))
    (hP : A.PowerBound ((P ^ 4) ^ 10) n (error (P ^ 4)))
    (hR : ∀ u v : List J, u.length ≤ 4 * P → v.length ≤ 4 * P →
      gap (A.rot u) 1 ≤ 1 / 10 → gap (A.rot v) 1 ≤ 1 / 10 →
      gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 1 / (P : ℝ) ^ 1700)
    (w : List J) (hw : w.length ≤ 2 * P) (hlo : cutoff n ≤ gap (A.rot w) 1)
    (hhi : gap (A.rot w) 1 ≤ 1 / 10) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n ^ 2)
    (hpw : gap (A.rot w ^ m) 1 ≤ 1 / (P : ℝ) ^ 1700) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P : ℝ) ^ 10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1 / (P : ℝ) ^ 1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1 / (P : ℝ) ^ 16 := by
  have s : Source A w n P m := ⟨hp, hn, hnp, hj, hP, hR, hw, hlo, hhi, hm, hm', hpw⟩
  obtain ⟨L, Q, q⟩ := s.select hr
  exact ⟨Q, origin (average A w m) (translate A w m) L, q.rank,
    (s.origin_bound q).trans (pow_le_pow_right₀ (Scale.one hp) (by decide)),
    s.almost_commutes q, s.residual q⟩

theorem verified_geometry : Hexagon.Geometry := @geometry

end HexRotation

end

-- HexVarianceAbsorb.lean
section

/-! # A bound for each prefix separately -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}

theorem per_prefix (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hn : 100 ≤ Fintype.card V) (hu : (r : ℝ) + 3 ≤ Fintype.card V / 10 ^ 60)
    (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    defect H a b ≤ 200 * dist H (f X) + 100 / (Fintype.card V : ℝ) * lines G +
       kernelMass G / 10 ^ 55 + 4 * bad X G := by
  have hn' : (100 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hru : 2 * (r + 3) ≤ Fintype.card V := by
    exact_mod_cast (show 2 * ((r : ℝ) + 3) ≤ Fintype.card V by linarith only [hu, hn'])
  have hx := defect_aux hi hd X hru h hz
  have hy := Sparse.bad_model X a b
  have hm := (mass_compare G H a b h).2
  rw [model_mass] at hm
  refine Sparse.absorb hn' (Nat.cast_nonneg _) hu ?_ ?_ ?_ ?_ hm ?_
  · unfold kernelMass
    positivity
  · unfold dist
    positivity
  · unfold bad
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  · unfold lines
    positivity
  · rw [← invalid_eq] at hy
    linarith only [hx, hy]

end
end Hexagon.Variance

end

-- HexBlockTrace.lean
section

/-! # Accounting for the entire sequence of blocks

The probability of a wrong label-set image is controlled in expected
symmetric difference. Size loss is measured just by its expectation.
-/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

/-- The err given by `1000 * i * a ^ 9 * t`. -/
def err (i : ℕ) (a t : ℝ) := 1000 * i * a ^ 9 * t
/-- The loss given by `20 * a * i * t + 22 * t ^ 2 / n`. -/
def loss (n : ℝ) (i : ℕ) (a t : ℝ) := 20 * a * i * t + 22 * t ^ 2 / n

lemma err_small {m : ℝ} {i : ℕ} (hm : 1 ≤ m) (hi : (i : ℝ) ≤ 5 * m)
    (ht : 0 ≤ t) : err i (tolerance m) t ≤ 5 * tolerance m * t := by
  let b := tolerance m
  have h : 0 < b := tolerance_pos hm
  have h' : b ≤ 1 := (tiny hm).trans (by norm_num)
  have he : b * m ≤ 1 / 10 ^ 200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4)) h.le
  have h₁ : (i : ℝ) * b ≤ 1 / 1000 := by
    linarith only [he, mul_le_mul_of_nonneg_right hi h.le]
  unfold err
  apply mul_le_mul_of_nonneg_right _ ht
  have hu : b ^ 8 ≤ b := pow_le_of_le_one h.le h' (by decide)
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) i)
  change 1000 * i * b ^ 9 ≤ 5 * b
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (hv.trans h₁) h.le, h]

lemma loss_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 2 ≤ d)
    (hy : t - loss n i a t ≤ y) (he : e ≤ 5 * a * t)
    (hz : y * d - bill n d t a ≤ z + 2 * d * e) :
    t * d-loss n (i + 1) a (t * d) ≤ z := by
  have hd₀ : 0 ≤ d := by linarith
  have h₀ : 0 ≤ t ^ 2 / n := by positivity
  have hx : 2 * d * (t ^ 2 / n) ≤ d ^ 2 * (t ^ 2 / n) := mul_le_mul_of_nonneg_right (by nlinarith)
    h₀
  unfold loss at hy ⊢
  unfold bill at hz
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  push_cast
  linarith only [hz, mul_le_mul_of_nonneg_right hy hd₀,
    mul_le_mul_of_nonneg_left he hd₀, hx]

lemma err_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hy : y ≤ err i a t) (he : e ≤ 1000 * a ^ 9 * n * d)
    (hz : z ≤ t / n * e + d * y) : z ≤ err (i + 1) a (t * d) := by
  have h₁ := mul_le_mul_of_nonneg_left he (div_nonneg ht hn.le)
  rw [show t / n * (1000 * a ^ 9 * n * d) = 1000 * a ^ 9 * t * d by field_simp] at h₁
  unfold err at hy ⊢
  push_cast
  linarith only [hz, h₁, mul_le_mul_of_nonneg_left hy hd]

/-- The built data used by `Block`, carrying `labels`, `size`, `point`, `low`, `high`. -/
structure Built (S : Scheme V) (ξ ν : Prob V) (ℓ i : ℕ) (a t : ℝ) : Prop where
  labels : Fintype.card S.K = 1 + i * (ℓ * 16)
  size : ∀ j, ((S.U j).card : ℝ) ≤ t
  point : ∀ x, S.marginal x ≤ t / (Fintype.card V : ℝ)
  low : S.transport ξ ≤ err i a t
  high : S.transport ν ≤ err i a t
  mean : t-loss (Fintype.card V) i a t ≤ amount S

lemma start (ℓ : ℕ) (hn : 0 < Fintype.card V) : Built (Scheme.first hn) ξ ν ℓ 0 a 1 := by
  have am : amount (Scheme.first hn) = 1 := by
    have h (i : (Scheme.first hn).I) : (((Scheme.first hn).U i).card : ℝ) = 1 := by
      exact (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) i)).trans Nat.cast_one
    simp only [amount, h, mul_one, Scheme.total]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card Unit = _
    simp
  · intro j
    exact ((congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) j)).trans Nat.cast_one).le
  · intro x
    rw [Scheme.first_marginal, one_div]
  · simp [Scheme.first_transport, err]
  · simp [Scheme.first_transport, err]
  · rw [am]
    simp only [loss, CharP.cast_eq_zero, mul_zero, mul_one, one_pow, zero_add, tsub_le_iff_right,
      le_add_iff_nonneg_right]
    positivity

end
end Hexagon.Block

end

end BabaiDiameter

namespace BabaiDiameter

-- HexCutLists.lean
section

/-! # Working on independent lists, including repetitions

Extend the relation by zero to all lists. For each coordinate we
mark the tuples whose fibre in the original relation is small.
Replacing a prescribed entry then has an exact counting bound. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

/-- The lists functions of type `E.image (fun z : Tuple V k => (z : Fin k → V))`. -/
def lists (E : Finset (Tuple V k)) : Finset (Fin k → V) :=
  E.image (fun z : Tuple V k => (z : Fin k → V))

omit [Fintype V] in
lemma lists_card (E : Finset (Tuple V k)) : (lists E).card = E.card :=
  card_image_of_injective E (f:=fun z : Tuple V k => (z : Fin k → V)) (fun _ _ h =>
    Function.Embedding.ext (congrFun h))

omit [Fintype V] in
lemma lists_mem {E : Finset (Tuple V k)} {z : Tuple V k} :
    (z : Fin k → V) ∈ lists E ↔ z ∈ E := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    exact (show u = z from Function.Embedding.ext (congrFun he)) ▸ hu
  · exact fun h => mem_image_of_mem _ h

omit [Fintype V] in
lemma bit_lists (E : Finset (Tuple V k)) (z : Tuple V k) :
    bit (lists E) z = bit E z := by simp only [bit, lists_mem]

lemma sum_lists (E : Finset (Tuple V k)) : ∑ z, bit (lists E) z = E.card := by
  rw [bit_sum, lists_card]

theorem change_lists (E : Finset (Tuple V k)) (g : Equiv.Perm V) :
    ∑ z, |bit (lists E) z - bit (lists E) (g ∘ z)| = changeSum E g := by
  let e : Tuple V k ↪ (Fin k → V) := ⟨fun z => z, fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  let f (z : Fin k → V) := |bit (lists E) z - bit (lists E) (g ∘ z)|
  have hh : ∑ z, f z = ∑ z ∈ univ.map e, f z := by
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have h : ¬ Function.Injective z := fun h => hz (mem_map.mpr ⟨⟨z, h⟩, mem_univ _, rfl⟩)
    have h₁ : z ∉ lists E := by
      intro h'
      obtain ⟨x, _, rfl⟩ := mem_image.mp h'
      exact h x.injective
    have h₂ : (g ∘ z) ∉ lists E := by
      intro h'
      obtain ⟨x, _, he⟩ := mem_image.mp h'
      exact h fun i j hij => x.injective (by rw [congrFun he, congrFun he]; exact congrArg g hij)
    simp [f, bit, h₁, h₂]
  rw [sum_map] at hh
  refine hh.trans (sum_congr rfl fun z _ => ?_)
  change |bit (lists E) z - bit (lists E) (onTuple k g z)| = _
  rw [bit_lists, bit_lists]

/-- The line given by `i.succAboveEmb`. -/
def line (i : Fin (k + 1)) : Fin k ↪ Fin (k + 1) := i.succAboveEmb

lemma replace_le (F : Finset (Tuple V (k + 1))) (i : Fin (k + 1)) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ x, completions F (line i) x ≤ D) (w : Fin (k + 1) → V) :
    ∑ v : V, bit (lists F) (Function.update w i v) ≤ D := by
  let T := univ.filter fun v => Function.update w i v ∈ lists F
  have he : (∑ v, bit (lists F) (Function.update w i v)) = (T.card : ℝ) := by
    simp [T, bit]
  rw [he]
  by_cases ht : T.Nonempty
  · obtain ⟨u, hu⟩ := ht
    obtain ⟨x, _, hx⟩ := mem_image.mp (mem_filter.mp hu).2
    let B := F.filter (fun y => (line i).trans y = (line i).trans x)
    have hh : T ⊆ B.image (fun z => z i) := by
      intro v hv
      obtain ⟨y, hy, hy'⟩ := mem_image.mp (mem_filter.mp hv).2
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,?_⟩,?_⟩
      · apply Function.Embedding.ext
        intro j
        change y (i.succAbove j) = x (i.succAbove j)
        rw [congrFun hy', congrFun hx]
        simp only [Function.update_of_ne (i.succAbove_ne j)]
      · rw [congrFun hy', Function.update_self]
    exact le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)) (h ((line i).trans x))
  · simpa [not_nonempty_iff_eq_empty.mp ht] using hd

/-- The marked given by `F \ discard E a (line i)`. -/
def marked (E F : Finset (Tuple V (k + 1))) (a : ℝ) (i : Fin (k + 1)) :=
  F \ discard E a (line i)

theorem marked_cap {E F : Finset (Tuple V (k + 1))} (h : F ⊆ E) {a : ℝ} (ha : 0 ≤ a)
    (i : Fin (k + 1)) (w : Fin (k + 1) → V) :
    ∑ v, bit (lists (marked E F a i)) (Function.update w i v) ≤ (1 + a) * meanDegree E k := by
  refine replace_le _ _ _ (by unfold meanDegree; positivity) ?_ _
  exact degree_cap ha (sdiff_subset.trans h) fun _ hz => (mem_sdiff.mp hz).2

end
end Hexagon.Start

end

-- HexLastDecay.lean
section

/-! # The sharper layer decay at a nearly optimal retained degree

Keeping the factor (m-D+1)/m intact yields a power of log n for
each missing position, in place of a fixed constant contraction.
-/
namespace Hexagon.Early
open Real

theorem half_log {a : ℝ} (ha : 100000 ≤ a) :
    2 * a ^ 2 ≤ exp (a / 2) := by
  have hp : 0 < a := by linarith only [ha]
  calc
    _ ≤ (a / 8) ^ 4 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a)
      linarith only [h, sq_nonneg a]
    _ ≤ exp (a / 8) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (a /
      8)]) _
    _ = _ := by rw [← exp_natCast_mul, show (↑(4 : ℕ) : ℝ) * (a / 8) = a / 2 by push_cast; ring]

variable {L T : ℝ} {m D i : ℕ}

theorem retained_lower (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10 ^ 30 * L ≤ T) (hd : (T - D) * L ≤ T * (log L) ^ 2) :
    2 ≤ D ∧ L ≤ (D : ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < T := by linarith only [hT, hl]
  have hx : (log L) ^ 2 ≤ L / 2 := by
    linarith only [logs_small hl ha, hl]
  have hh := hd.trans (mul_le_mul_of_nonneg_left hx hp.le)
  have hh' : T / 2 ≤ (D : ℝ) :=
    (mul_le_mul_iff_left₀ hl).mp (by linarith only [hh])
  exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ D by linarith only [hT, hL, hh']),
    by linarith only [hT, hL, hh']⟩

theorem layer (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10 ^ 30 * L ≤ T) (hd : (T - D) * L ≤ T * (log L) ^ 2)
    (hm : m = ⌊T - 1⌋₊) (hi : i < cutoff T L) :
    (max (2 * exp (-10 * D)) (LayerNorm.beta m i (D-2))) ^ 2 ≤ 1 / (cap L) ^ 13 := by
  have hl : 0 < L := by linarith only [hL]
  have ha' : 0 ≤ log L := by linarith only [ha]
  obtain ⟨hd', hdL⟩ := retained_lower hL ha hT hd
  have hm' : (m : ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hL, hT])
  have hmu : T-1 < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hmp : 0 < (m : ℝ) := by linarith only [hmu, hT, hL]
  have hgap : 200000 * log L ≤ ((m-i : ℕ) : ℝ) := by
    unfold cutoff at hi
    rw [← hm, log_pow, Nat.cast_ofNat] at hi
    rw [show (200000 : ℝ) * log L = 10000 * (20 * log L) by ring]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have heq : 1 / (cap L) ^ 13 = exp (-(13 * (log L) ^ 2)) := by
    unfold cap
    rw [exp_neg, one_div,← exp_natCast_mul, Nat.cast_ofNat]
  rw [heq]
  rcases max_choice (2 * exp (-10 * D)) (LayerNorm.beta m i (D-2)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10 * D)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_natCast_mul, exp_le_exp, Nat.cast_ofNat]
        linarith only [hdL, hL, logs_small hl ha]
  rw [he, LayerNorm.beta_sq]
  have hstep : max (1-(((D-2 + 1 : ℕ) : ℝ)) / m) 0 ≤ exp (-(log L / 2)) := by
    refine max_le ?_ (exp_pos _).le
    have hd1 : ((D-2 + 1 : ℕ) : ℝ) = (D : ℝ)-1 := by
      rw [Nat.cast_add, Nat.cast_sub hd']
      push_cast
      ring
    rw [hd1]
    calc
      _ ≤ 2 * (log L) ^ 2 / L := by
        apply (le_div_iff₀ hl).mpr
        apply (mul_le_mul_iff_right₀ hmp).mp
        rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hmp.ne']
        have hu : T ≤ 2 * (m : ℝ) := by linarith only [hmu, hT, hL]
        have hx := mul_le_mul_of_nonneg_right hm' hl.le
        linarith only [hx, hd, mul_le_mul_of_nonneg_right hu (sq_nonneg (log L))]
      _ ≤ exp (log L / 2) / L := div_le_div_of_nonneg_right (half_log ha) hl.le
      _ = _ := by rw [show -(log L / 2) = log L / 2 - log L by ring, exp_sub, exp_log hl]
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hgap ha', sq_nonneg (log L)]

end Hexagon.Early

end

-- HexLastInit.lean
section

/-! # The first stopping time and the reduction to a constant-radius growth step -/
namespace Hexagon.Early
open Induct Real Equiv WordBall Sixteen

theorem first {H : ℝ} (hH : 10 ^ 30 ≤ H) (fast : Fast) : First H (10 ^ 28) := by
  intro V _ _ S n h W hw hT hr
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd, hb, _, _⟩ := mark_bounds h
  obtain ⟨hm, _, _⟩ := threshold n hL
  have hbu : (base n : ℝ) ≤ 5 * L ^ 4 := by
    refine le_trans (Nat.cast_le.mpr hb) ?_
    change 4 * (mark n : ℝ) ≤ 5 * L ^ 4 at hm
    linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hinit : Good S W (base n) := ⟨le_rfl, hbu, hr⟩
  have hT' (R : ℕ) (hw' : W ≤ R) := hT.trans (exp_mono S hL hw')
  have bound (R d : ℕ) (hw' : W ≤ R) (hg : Good S R d) (hn : ¬ Done S H R) :
      1 ≤ exponent S R ∧ 1 ≤ d ∧ log (exponent S R) + log d ≤ 10 * log L := by
    have ht : exponent S R ≤ 5 * L ^ 4 :=
      (le_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))).trans hm
    have h₁ : 1 ≤ exponent S R :=
      ((show (1 : ℝ) ≤ 10 ^ 30 * L by linarith only [hL]).trans (mul_le_mul_of_nonneg_right hH
        hl.le)).trans
        (hT' R hw')
    have h₂ : (1 : ℝ) ≤ d := (show (1 : ℝ) ≤ L by linarith only [hL]).trans
      (hd.trans (Nat.cast_le.mpr hg.1))
    have hs := poly_log hL (zero_lt_one.trans_le h₁) ht
    have hs' := poly_log hL (zero_lt_one.trans_le h₂) hg.2.1
    exact ⟨h₁, by exact_mod_cast h₂, by linarith only [hs, hs']⟩
  obtain ⟨R, hR, hcost, hend⟩ := loop (exponent S) (Good S) (Done S H) hL hw hinit bound
    (fun R _ hwr => improve fast h (hw.trans hwr) hH (hT' R hwr))
  rcases hend with hs | ht
  · have hp := hw.trans hR
    have hc := log_le_log (Nat.cast_pos.mpr (show 0 < 2 * R by omega) : 0 < ((2 * R : ℕ) : ℝ))
        (Nat.cast_le.mpr (show 2 * R ≤ 4000000 * R by omega))
    refine ⟨2 * R, by omega,?_, Or.inl hs⟩
    change log _ ≤ log W + 10 ^ 28 * L
    linarith only [hc, hcost, constant_cost R hp, hL]
  refine ⟨R, hR,?_, Or.inr ht⟩
  change log R ≤ log W + 10 ^ 28 * L
  linarith only [hcost, hL]

end Hexagon.Early

end

-- HexLastPathBound.lean
section

/-! # A single estimate for the two moments

While the first path is held fixed, the second earns an extra payoff
for reaching the terminal vertex of the first. The extra term for
hitting its vertex set decays geometrically. -/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
    {A B : Path V} {c : Costs (Fintype.card V) (N P)} {j : ℕ}

/-- The room given by `B.Ok (outside P) (2 * c.L-j)`. -/
def Room (c : Costs (Fintype.card V) (N P)) (B : Path V) (j : ℕ) :=
  B.Ok (outside P) (2 * c.L-j)

theorem room_start {x : V} (hx : x ∈ outside P) (c : Costs (Fintype.card V) (N P)) :
    Room c (start x) c.r := initial hx (by linarith only [c.len])

theorem Room.active (h : Room c B j) : Path.active c B :=
  ⟨h.mem, h.sub, h.len.trans (sub_le_self _ (Nat.cast_nonneg _)), h.small, h.fresh, h.uniq⟩

theorem Room.step (h : Room c B (j + 1)) (k : Shade) {y : V}
    (hy : y ∈ outside P \ B.used) : Room c (B.next k y) j := by
  have hh := h.next k hy
  rwa [Nat.cast_succ, show 2 * c.L-((j : ℝ) + 1) + 1 = 2 * c.L-j by ring] at hh

/-- The game given by `run w.κ (outside P) (factor w) A B j f`. -/
def game (w : Witness S R P) (A B : Path V)
    (j : ℕ) (f : Board V → V → ℝ) :=
  run w.κ (outside P) (factor w) A B j f

/-- The reward given by `1 + if z = x then c.bonus else 0`. -/
def reward (c : Costs (Fintype.card V) (N P)) (x z : V) : ℝ :=
  1 + if z = x then c.bonus else 0

theorem second (w : Witness S R P) (ha : active c A) {y : V} (hy : y ∈ A.used)
    (hb : Room c B j) (hj : j ≤ c.r) :
    game w A B j (fun _ => reward c y) ≤
      (c.a j + (if B.x ∈ A.used then c.b j else 0)) * (mass w.κ A B + c.toll j) := by
  induction j generalizing B with
  | zero =>
    rw [game, run_zero]
    have hm := mass_nn w.κ A B
    have hv : reward c y B.x ≤ c.a 0 + (if B.x ∈ A.used then c.b 0 else 0) := by
      by_cases he : B.x = y
      · rw [reward, ite_eq_left he, ite_eq_left (show B.x ∈ A.used from he.symm ▸ hy),
          Costs.b, pow_zero]
        linarith only [(c.pos 0).1]
      rw [reward, ite_eq_right he, add_zero]
      split
      · linarith only [(c.pos 0).1, (c.pos 0).2.1]
      · linarith only [(c.pos 0).1]
    have hp : 0 ≤ reward c y B.x := by unfold reward; split <;> linarith only [c.start]
    rw [mul_comm (mass _ _ _)]
    exact mul_le_mul hv (le_add_of_nonneg_right (c.toll_nn _)) hm (hp.trans hv)
  | succ j ih =>
    rw [game, run_succ]
    refine le_trans ?_ (branches w c A B ha hb.active j (by omega))
    apply mul_le_mul_of_nonneg_left _ (factor_nn w)
    refine sum_le_sum fun k _ => sum_le_sum fun z hz => ?_
    exact ih (hb.step k hz) (by omega)

theorem first_upper (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) (f : Board V → V → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hbase : ∀ B : Path V, active c B → game w (start x) B 0 f ≤
      K * (mass w.κ (start x) B + c.toll c.r)) :
    game w (start x) B j f ≤ K * c.up j * (mass w.κ (start x) B + c.toll (c.r + j)) := by
  induction j generalizing B with
  | zero => simpa [Costs.up] using hbase B hb.active
  | succ j ih =>
    let M := mass w.κ (start x) B + c.toll (c.r + j.succ)
    have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
    have ha := (room_start hx c).active
    have hstep := aggregate w c (start x) B ha hb.active ∅
      (by intro k; simp [start, Trace.nil]) (c.r + j) (outside P \ B.used) sdiff_subset
      (fun h => (mem_sdiff.mp h).2 hb.mem) 1 (Or.inr ⟨rfl, rfl⟩)
    rw [penalty, ite_eq_right (notMem_empty _), add_zero] at hstep
    let F k z := mass w.κ (start x) (B.next k z) + c.toll (c.r + j)
    change factor w * (∑ k, ∑ z ∈ outside P \ B.used, F k z) ≤ (1 + c.u) * M at hstep
    rw [game, run_succ]
    calc
      _ ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, K * c.up j * F k z := by
        apply mul_le_mul_of_nonneg_left _ (factor_nn w)
        exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
      _ = K * c.up j * (factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
        simp only [← mul_sum]
        ring
      _ ≤ K * c.up j * ((1 + c.u) * M) := mul_le_mul_of_nonneg_left hstep
        (mul_nonneg hk (c.pos j).2.2)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.recurrence j (by omega)).2.2.1 hk) hm
        change _ ≤ K * c.up (j + 1) * M
        linarith only [h]

theorem first_lower (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) :
    c.down j * (mass w.κ (start x) B - c.toll (c.r + j)) ≤
      game w (start x) B j (fun _ _ => 1) := by
  induction j generalizing B with
  | zero =>
    rw [game, run_zero, mul_one, Costs.down, Nat.cast_zero, zero_mul, sub_zero, one_mul]
    exact sub_le_self _ (c.toll_nn _)
  | succ j ih =>
    let M := mass w.κ (start x) B - c.toll (c.r + j.succ)
    have hstep := lesser w c x hx B hb.active (c.r + j)
    let F k z := mass w.κ (start x) (B.next k z) - c.toll (c.r + j)
    change (1-c.u) * M ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z at hstep
    have hpos : 0 ≤ c.down j := by linarith only [(c.limits j (by omega)).2.2]
    rw [game, run_succ]
    by_cases hm : 0 ≤ M
    · calc
        _ ≤ (1-c.u) * c.down j * M := mul_le_mul_of_nonneg_right
          (c.recurrence j (by omega)).2.2.2 hm
        _ ≤ c.down j * (factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
          linarith only [mul_le_mul_of_nonneg_left hstep hpos]
        _ = factor w * ∑ k, ∑ z ∈ outside P \ B.used, c.down j * F k z := by
          simp only [← mul_sum]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (factor_nn w)
          exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
    have ht (l : ℕ) (C : Path V) (b : Board V) :
        0 ≤ travel (outside P) (factor w) b (fun _ => 1) l C := by
      induction l generalizing C with
      | zero => exact zero_le_one
      | succ l h =>
        rw [travel]
        refine mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
        split
        · exact h _
        exact le_rfl
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [(c.limits (j + 1) hj).2.2]) (le_of_not_ge hm))
      (mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun b _ => mul_nonneg (dens_nn _ _ _ b) (ht _ _ _)))

end
end Hexagon.Route.Path

end

-- HexLastRate.lean
section

/-! # Numerical costs of averaging over the initial last point -/
namespace Hexagon.Early
open Real

theorem cap_size (n : ℕ) (hn : 0 < (n : ℝ)) (hL : 100000000 ≤ log n)
    (ha : 100000 ≤ log (log n)) :
    let L := log n
    100 ≤ cap L ∧ cap L ^ 8 ≤ (n : ℝ) ∧ 5 * L ^ 4 * (6 / cap L) ≤ 1 / 16 := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hu : L ^ 20 ≤ cap L := (cap_bounds n hn hl ha).1
  have hp : 0 < cap L := exp_pos _
  have h1 : 1 ≤ L := by linarith only [hL]
  have h5 : L ^ 5 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 5 ≤ 20)).trans hu
  have h' : L ^ 1 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)).trans h5
  rw [pow_one] at h'
  refine ⟨by linarith only [h', hL],?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hn, log_pow, Nat.cast_ofNat, cap, log_exp]
    change 8 * (log L) ^ 2 ≤ L
    linarith only [logs_small hl ha, sq_nonneg (log L)]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    rw [pow_succ L 4] at h5
    linarith only [h5, mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L ^ 4),
      show 0 ≤ L ^ 4 by positivity]

variable {n i m : ℕ} {F T X : ℝ}

theorem fee {a B N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (ha : N / 2 ≤ a)
    (hb : B ≤ 2 * F) :
    1 / F + ((N / F ^ 2) * B / a + (1 / F ^ 2 * sqrt N) ^ 2 / (N / F ^ 2)) ≤ 6 / F := by
  have hf : 0 < F := by linarith only [hF]
  have ha' : 0 < a := by linarith only [ha, hn]
  have h1 : N / F ^ 2 * B / a ≤ 4 / F := calc
    _ ≤ N / F ^ 2 * (2 * F) / a := by gcongr
    _ ≤ N / F ^ 2 * (2 * F) / (N / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by field_simp; ring
  have h2 : (1 / F ^ 2 * sqrt N) ^ 2 / (N / F ^ 2) ≤ 1 / F := calc
    _ = 1 / F ^ 2 := by rw [mul_pow, sq_sqrt hn.le]; field_simp
    _ ≤ _ := one_div_le_one_div_of_le hf (by nlinarith only [hF])
  calc
    _ ≤ 1 / F + (4 / F + 1 / F) := add_le_add le_rfl (add_le_add h1 h2)
    _ = _ := by ring

theorem rate {a b N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (hg : F ^ 8 ≤ N)
    (ha : N / 3 ≤ a) (hb : b ≤ 2 * F) :
    b / a + 1 / N + 1 / F ^ 5 ≤ (1 / F ^ 2) ^ 2 := by
  have hf : 0 < F := by linarith only [hF]
  have h1 : b / a ≤ 6 * F / N := calc
    _ ≤ 2 * F / a := div_le_div_of_nonneg_right hb (by linarith only [ha, hn])
    _ ≤ 2 * F / (N / 3) := div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by ring
  have h2 : 6 * F / N + 1 / N ≤ 1 / F ^ 5 := by
    rw [← add_div, div_le_div_iff₀ hn (by positivity), one_mul]
    refine le_trans ?_ hg
    have hh : 6 * F + 1 ≤ F ^ 3 := by
      have h := pow_le_pow_right₀ (show 1 ≤ F by linarith only [hF]) (by decide : 2 ≤ 3)
      nlinarith only [h, hF]
    rw [show F ^ 8 = F ^ 3 * F ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have h3 : 1 / F ^ 5 + 1 / F ^ 5 ≤ (1 / F ^ 2) ^ 2 := by
    rw [← add_div, div_pow, one_pow,← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 2 * 2 = 4 by rfl]
    linarith only [mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ F ^ 4),
      show 0 ≤ F ^ 4 by positivity]
  exact (add_le_add (le_trans (add_le_add h1 le_rfl) h2) le_rfl).trans h3

theorem numeric (hn : (1000 : ℝ) ≤ n) (hF : 100 ≤ F) (hg : F ^ 8 ≤ (n : ℝ))
    (hi : i ≤ m) (hmn : (m : ℝ) ≤ 49 / 100 * (n : ℝ)) (hmt : (m : ℝ) ≤ T - 1)
    (hX : X ^ 2 ≤ 1 / F ^ 13) :
    let B := (⌊F⌋₊:ℝ) + (n : ℝ) ^ ((1 : ℝ) + m-T)
    ((((⌊F⌋₊-i : ℕ) : ℝ) + 1) / (((n-i : ℕ) : ℝ)-1) + (n : ℝ) ^ ((m : ℝ)-T) + 1 / F ^ 5 ≤
      (1 / F ^ 2) ^ 2) ∧
    X ^ 2 * B ≤ 1 / F * (1 / F ^ 5) ^ 2 ∧
    1 / F + ((n : ℝ) / F ^ 2 * B / ((n-i : ℕ) : ℝ) + (1 / F ^ 2 * sqrt n) ^ 2 / ((n : ℝ) / F ^ 2))
      ≤ 6 / F := by
  intro B
  have hn0 : 0 < (n : ℝ) := by linarith only [hn]
  have hn1 : 1 ≤ (n : ℝ) := by linarith only [hn]
  have hf : 0 < F := by linarith only [hF]
  have hmn' := (Nat.cast_le.mpr hi).trans hmn
  have hin : i ≤ n := Nat.cast_le.mp (show (i : ℝ) ≤ n by linarith only [hmn', hn])
  have hB : B ≤ 2 * F := by
    have h := rpow_le_rpow_of_exponent_le hn1
      (show (1 : ℝ) + m-T ≤ 0 by linarith only [hmt])
    rw [rpow_zero] at h
    unfold B
    linarith only [Nat.floor_le hf.le, h, hF]
  refine ⟨?_,?_, fee hn0 hF (by rw [Nat.cast_sub hin]; linarith only [hmn', hn]) hB⟩
  · have hp := rpow_le_rpow_of_exponent_le hn1 (show (m : ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hp
    refine le_trans (add_le_add (add_le_add le_rfl hp) le_rfl) (rate hn0 hF hg ?_ ?_)
    · rw [Nat.cast_sub hin]
      linarith only [hmn', hn]
    have hl : ((⌊F⌋₊-i : ℕ) : ℝ) ≤ F :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hf.le)
    linarith only [hl, hF]
  · calc
      _ ≤ 1 / F ^ 13 * F ^ 2 := mul_le_mul hX (hB.trans (by nlinarith only [hF]))
        (by unfold B; positivity) (by positivity)
      _ = _ := by field_simp

end Hexagon.Early

end

-- HexPrefixEstimate.lean
section

/-! # Reducing the gain to the three conditional matrix estimates

Working with full transition matrices lets the off-diagonal estimate
be a first moment of a quotient of two words. No entrywise cutoff is
needed for any of the estimates.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (μ σ : Prob V) (j : Fin k)

omit [Fintype V] in
lemma pre_perm (X : Tuple V k) (b : Perm V) :
    pre (onTuple k b X) j = (pre X j).image b := by
  rw [pre, pre, image_image]
  rfl

lemma sum_perm (f : Finset V → ℝ) :
    (∑ X : Tuple V k, μ.E (fun b => f ((pre X j).image b))) =
      ∑ X : Tuple V k, f (pre X j) := by
  unfold Prob.E
  rw [sum_comm]
  have he (b : Perm V) :
      (∑ X, f ((pre X j).image b)) = ∑ X, f (pre X j) := by
    simp_rw [← pre_perm]
    exact Equiv.sum_comp (onTuple k b) (fun X => f (pre X j))
  simp only [← mul_sum, he,← sum_mul, μ.total, one_mul]

/-- The numerical input used in the hex prefix estimate. -/
def Input (a : ℝ) :=
  (∑ X, μ.E (fun b => loss (Fintype.card V) (row μ (pre X j) b (X j)))) ≤
    size V k * (a * log (Fintype.card V))

/-- The estimate data used by `HexPrefix`, carrying `D`, `e`, `nn`, `small`, `rows`. -/
structure Estimate (a : ℝ) where
  /-- The `D` component of `Estimate`, of type `Extend V`. -/
  D : Extend V
  /-- The `e` component of `Estimate`, of type `Finset V → ℝ`. -/
  e : Finset V → ℝ
  nn : ∀ Y, 0 ≤ e Y
  small : ∑ X, e (pre X j) * (log (Fintype.card V) + 1) ≤ size V k
  rows : ∀ X x, x ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * loss (Fintype.card V) (trans μ t x)
      ≤ (a + e (pre X j)) * log (Fintype.card V)
  pair : ∀ X x z, x ≠ z → x ∉ pre X j → z ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * collision (Fintype.card V) (trans μ t x) (trans μ t z)
      ≤ 4 + e (pre X j)

/-- The actual data in the hex prefix construction. -/
def actual {a : ℝ} (hin : Input μ j a) (E : Estimate μ σ j a) :
    View ((μ.thenP σ).thenP μ) j a (Tuple V k × Perm V) (Trial V) where
  X := Prod.fst
  w i := μ.w i.2
  p i := row μ (pre i.1 j) i.2 (i.1 j)
  h i := draw μ σ E.D ((pre i.1 j).image i.2)
  B _ := trans μ
  g i := output i.2
  e i := E.e ((pre i.1 j).image i.2)
  wn _ := μ.nonneg _
  wt := by simp only [Fintype.sum_prod_type, μ.total, sum_const, card_univ, nsmul_eq_mul, mul_one,
    size]
  pn _ _ := row_nn _ _ _ _ _
  pt _ := row_one _ _ _ _
  hn _ t := mul_nonneg (σ.nonneg _) (mul_nonneg (E.D.nn _ _) (μ.nonneg _))
  ht _ := draw_one _ _ _ _
  bn _ _ _ _ := row_nn _ _ _ _ _
  bu _ _ _ _ := row_le _ _ _ _ _
  en _ := E.nn _
  et := by
    rw [Fintype.sum_prod_type]
    exact (sum_perm μ j (fun y => E.e y * (log (Fintype.card V) + 1))).trans_le E.small
  input := by rw [Fintype.sum_prod_type]; exact hin
  rows i x hx := by
    rw [← pre_perm]
    exact E.rows _ x (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
  pair i x z hne hx hz := by
    rw [← pre_perm]
    exact E.pair _ x z hne (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
      (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hz)
  split f hf := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun X _ => split_product μ σ E.D X j (f X) (hf X)

theorem of_estimates {S : Finset (Perm V)} {R : ℕ} {η T : ℝ}
    (hμ : μ.Supported S R) (hσ : σ.Supported S R)
    (h : ∀ i : Fin k, Input μ i (rate η T i.val) ∧
      Nonempty (Estimate μ σ i (rate η T i.val))) :
    ∃ ν : Prob V, ν.Supported S (3 * R) ∧ Product ν k η T := by
  refine ⟨(μ.thenP σ).thenP μ,?_,?_⟩
  · rw [show 3 * R = R + R + R by omega]
    exact (hμ.thenP hσ).thenP hμ
  · intro i
    obtain ⟨hi, ⟨E⟩⟩ := h i
    exact ⟨Tuple V k × Perm V, Trial V, inferInstance, inferInstance, ⟨actual μ σ i hi E⟩⟩

end
end HexPrefix

end

-- HexPrefixSampling.lean
section

/-! # Averaging over extensions of a prefix

We draw m-sets containing the observed prefix. The distribution
agrees with the superset operator in the field contraction theorem.
-/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}

/-- The numerical fill used in the hex prefix estimate. -/
def fill (V : Type) [Fintype V] [DecidableEq V] {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) : Extend V where
  d Y q := if Y.card = i then
       (if q.card = m ∧ Y ⊆ q then 1 / ((Fintype.card V-i).choose (m-i) : ℝ) else 0)
    else if Y = q then 1 else 0
  nn _ _ := by split_ifs <;> positivity
  one Y := by
    by_cases hy : Y.card = i
    · have he : (univ.filter fun q : Finset V => q.card = m ∧ Y ⊆ q) =
          ((univ : Finset V).powersetCard m).filter (fun q => Y ⊆ q) := by
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      have hp : 0 < ((Fintype.card V-i).choose (m-i) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [hy,↓reduceIte]
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, SupersetMap.count_supersets hi
        (⟨Y, hy⟩ : Layer V i), mul_div_cancel₀ _ hp.ne']
    · simp [hy]
  sub Y q h := by
    by_cases e : Y ⊆ q
    · exact e
    have he : Y ≠ q := fun h => e h.subset
    simp [e, he] at h

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)

lemma fill_card {Y q : Finset V} (hy : Y.card = i) (h : (fill V hi hm).d Y q ≠ 0) : q.card = m := by
  by_contra he
  simp [fill, hy, he] at h

lemma sum_fill {Y : Finset V} (hy : Y.card = i) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d Y q * f q) =
      1 / ((Fintype.card V-i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if Y ⊆ Q.val then f Q.val else 0 := by
  rw [mul_sum]
  let U := univ.filter fun q : Finset V => q.card = m
  refine Eq.trans (b := ∑ q ∈ U, (fill V hi hm).d Y q * f q) ?_ ?_
  · symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    have he : q.card ≠ m := fun e => hq (mem_filter.mpr ⟨mem_univ _, e⟩)
    simp [fill, hy, he]
  symm
  refine sum_bij (fun Q _ => Q.val) (fun Q _ => mem_filter.mpr ⟨mem_univ _, Q.property⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun q h => ⟨⟨q, (mem_filter.mp h).2⟩, mem_univ _, rfl⟩) ?_
  intro Q _
  simp only [fill, hy, Q.property,↓reduceIte, true_and]
  split <;> simp

lemma fill_move (h : Perm V) (Y q : Finset V) :
    (fill V hi hm).d (Y.image h) (q.image h) = (fill V hi hm).d Y q := by
  have he : Y.image h ⊆ q.image h ↔ Y ⊆ q := by
    refine ⟨fun h₀ y hy => ?_, fun h₀ z hz => ?_⟩
    · obtain ⟨u, hu, hu'⟩ := mem_image.mp (h₀ (mem_image_of_mem h hy))
      exact h.injective hu' ▸ hu
    · obtain ⟨u, hu, hu'⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨u, h₀ hu, hu'⟩
  have hq : Y.image h = q.image h ↔ Y = q := by
    refine ⟨fun e => Subset.antisymm (he.mp e.le) ?_, fun e => by rw [e]⟩
    intro y hy
    obtain ⟨u, hu, hu'⟩ := mem_image.mp (e.ge (mem_image_of_mem h hy))
    exact h.injective hu' ▸ hu
  simp only [fill, card_image_of_injective _ h.injective, he, hq]

/-- The average rel given by `σ.E (fun h => ∑ q, D.d (Y.image h) q * F q (h x) (h z))`. -/
def avgRel (Y : Finset V) (x z : V) :=
  σ.E (fun h => ∑ q, D.d (Y.image h) q * F q (h x) (h z))

/-- The fields given by `WithLp.toLp 2 fun e => F e.1.val (e.2.1 0) (e.2.2 0)`. -/
def fields (F : Finset V → V → V → ℝ) (m : ℕ) : Rows (Entry V m 1) :=
  WithLp.toLp 2 fun e => F e.1.val (e.2.1 0) (e.2.2 0)

theorem avg_entry (P : Tuple V i) (x z : V) :
    avgRel (fill V hi hm) σ F (univ.image P) x z =
      relabel i σ.w (fields F m) (index P, single x, single z) := by
  rw [avgRel, Prob.E, relabel, walk_apply]
  refine sum_congr rfl fun h _ => congrArg (σ.w h * ·) ?_
  change _ = 1 / ((Fintype.card V-i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then F Q.val (h x) (h z) else 0
  have hh : (onLayer i h (index P)).val = (univ.image P).image h := by
    change h.finsetCongr (index P).val = _
    rw [index_val, Equiv.finsetCongr_apply, map_eq_image]
    rfl
  rw [hh]
  exact sum_fill hi hm (by rw [card_image_of_injective _ h.injective,
    card_image_of_injective _ P.injective, card_univ, Fintype.card_fin]) _

lemma fill_samples (Y : Finset V) (h : Perm V) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d (Y.image h) q * f q) =
    ∑ q, (fill V hi hm).d Y q * f (q.image h) := by
  refine (Equiv.sum_comp h.finsetCongr
    (fun q => (fill V hi hm).d (Y.image h) q * f q)).symm.trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.finsetCongr_apply, map_eq_image]
  exact congrArg (· * f (q.image h)) (fill_move hi hm h Y q)

lemma avg_swap {Y : Finset V} {x z : V} (b : Perm V) (hb : Y.image b = Y) :
    avgRel D (Prob.unif V) F Y (b x) (b z) = avgRel D (Prob.unif V) F Y x z := by
  unfold avgRel
  let f (h : Perm V) := ∑ q, D.d (Y.image h) q * F q (h x) (h z)
  refine Eq.trans (b := (Prob.unif V).E (fun h => f (h * b))) ?_ ?_
  · apply congr_E
    intro h _
    have he : Y.image (h * b) = Y.image h := by
      rw [show Y.image (h * b) = (Y.image b).image h by rw [image_image]; rfl, hb]
    unfold f
    rw [he]
    rfl
  · simp only [Prob.E, Prob.unif, uniformWeight,← mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

variable (μ : Prob V)

lemma col_one (q : Finset V) (g : Perm V) (y : V) : ∑ x, row μ q g x y = 1 := by
  unfold row
  rw [sum_comm]
  have he (a : Perm V) : (∑ x, if a x = y then (fresh μ q g).w a else 0) = (fresh μ q g).w a := by
    rw [Equiv.sum_comp a (fun z => if z = y then (fresh μ q g).w a else 0)]
    simp
  simp only [he, Prob.total]

/-- The sum over `y` of `row μ q g x y * row μ q g z y`. -/
def overlap (q : Finset V) (g : Perm V) (x z : V) :=
  ∑ y, row μ q g x y * row μ q g z y

lemma overlap_nn (q : Finset V) (g : Perm V) (x z : V) : 0 ≤ overlap μ q g x z :=
  sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (row_nn _ _ _ _ _)

lemma overlap_one (q : Finset V) (g : Perm V) (x : V) : ∑ z, overlap μ q g x z = 1 := by
  unfold overlap
  rw [sum_comm]
  simp only [← mul_sum, col_one, mul_one, row_one]

/-- The g given by `μ.E (fun g => overlap μ q g x z)`. -/
def G (q : Finset V) (x z : V) := μ.E (fun g => overlap μ q g x z)
/-- The j given by `μ.E (fun g => loss (Fintype.card V) (row μ q g x) / log (Fintype.card V))`. -/
def J (q : Finset V) (x _z : V) :=
  μ.E (fun g => loss (Fintype.card V) (row μ q g x) / log (Fintype.card V))

lemma G_nn (q : Finset V) (x z : V) : 0 ≤ G μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g) (overlap_nn _ _ _ _ _)

lemma G_one (q : Finset V) (x : V) : ∑ z, G μ q x z = 1 := by
  unfold G Prob.E
  rw [sum_comm]
  simp only [← mul_sum, overlap_one, mul_one, μ.total]

lemma G_le (q : Finset V) (x z : V) : G μ q x z ≤ 1 :=
  (single_le_sum (fun y _ => G_nn μ q x y) (mem_univ z)).trans_eq (G_one μ q x)

lemma J_nn (hn : 1 < (Fintype.card V : ℝ)) (q : Finset V) (x z : V) : 0 ≤ J μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g)
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (excess_nonneg _ _))
      (log_pos hn).le)

lemma J_le (hn : 1 < (Fintype.card V : ℝ)) (q : Finset V) (x z : V) : J μ q x z ≤ 1 := by
  refine le_trans ?_ (μ.E_const 1).le
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ((div_le_one (log_pos hn)).mpr
    (loss_le hn (row_nn μ q g x) (row_one μ q g x))) (μ.nonneg g)

lemma G_draw (Y : Finset V) (x z : V) :
    (∑ t, draw μ σ D Y t * collision (Fintype.card V) (trans μ t x) (trans μ t z)) =
    Fintype.card V * avgRel D σ (G μ) Y x z := by
  rw [draw_sum]
  simp only [avgRel, G, collision, overlap, trans, Prob.E, mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun q _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun y _ => by ring

lemma J_draw (hn : 1 < (Fintype.card V : ℝ)) (Y : Finset V) (x : V) :
    (∑ t, draw μ σ D Y t * loss (Fintype.card V) (trans μ t x)) =
    avgRel D σ (J μ) Y x x * log (Fintype.card V) := by
  rw [draw_sum]
  simp only [avgRel, J, Prob.E,← mul_div_assoc,← sum_div, div_mul_cancel₀ _ (log_pos hn).ne']
  rfl

end
end HexPrefix

end

-- HexPrefixWeights.lean
section

/-! # Detecting large conditional loss by one large restriction class -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : Prob V} {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α : ℝ}

lemma fresh_eq {q : Finset V} {g b : Perm V} (hg : p.w g ≠ 0)
    (hb : same q g b) : fresh p q g = fresh p q b := by
  have he (u : Perm V) : same q g u ↔ same q b u :=
    ⟨fun h x hx => (hb x hx).symm.trans (h x hx), fun h x hx => (hb x hx).trans (h x hx)⟩
  have ht : part p q g = part p q b := by simp only [part, he]
  have hp : 0 < part p q g := part_pos p q g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  apply Prob.ext
  intro u
  simp only [fresh,← ht, hp, he,↓reduceIte]

/-- The points given by `univ.image P`. -/
def points (P : Tuple V i) := univ.image P

/--
The log weight given by `excess (Fintype.card V) (row p (points P) g x y) / log (Fintype.card
V)`.
-/
def logWeight (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :=
  excess (Fintype.card V) (row p (points P) g x y) / log (Fintype.card V)

/-- The sum over `x ∈ outside P` of `logWeight p P g x (g x)`. -/
def grade (p : Prob V) (P : Tuple V i) (g : Perm V) :=
  ∑ x ∈ outside P, logWeight p P g x (g x)

/--
The sum over `x ∈ outside P` of `p.E (fun g => loss (Fintype.card V) (row p (points P) g
x))`.
-/
def meanLoss (p : Prob V) (P : Tuple V i) :=
  ∑ x ∈ outside P, p.E (fun g => loss (Fintype.card V) (row p (points P) g x))

variable (hn : 1 < (Fintype.card V : ℝ))

include hn in
lemma weight_range (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :
    0 ≤ logWeight p P g x y ∧ logWeight p P g x y ≤ 1 := by
  have hl := log_pos hn
  exact ⟨div_nonneg (excess_nonneg _ _) hl.le,
    (div_le_one hl).mpr (excess_le hn (row_nn _ _ _ _ _) (row_le _ _ _ _ _))⟩

include hn in
lemma weight_sum (p : Prob V) (P : Tuple V i) (g : Perm V) (x : V) :
    ∑ y, exp (log (Fintype.card V) * logWeight p P g x y) ≤ 2 * (Fintype.card V : ℝ) := by
  let n := (Fintype.card V : ℝ)
  have he (y : V) : exp (log (Fintype.card V) * logWeight p P g x y) ≤
      1 + n * row p (points P) g x y := by
    let a := n * row p (points P) g x y
    have ha := mul_nonneg (zero_lt_one.trans hn).le (row_nn p (points P) g x y)
    unfold logWeight
    rw [mul_div_cancel₀ _ (log_pos hn).ne']
    change exp (max 0 (log a)) ≤ 1 + a
    rcases le_total (log a) 0 with h|h
    · rw [max_eq_left h, exp_zero]; exact le_add_of_nonneg_right ha
    · rw [max_eq_right h]
      rcases ha.eq_or_lt with e|e
      · change 0 = a at e
        rw [← e, log_zero, exp_zero, add_zero]
      · rw [exp_log e]; exact le_add_of_nonneg_left zero_le_one
  refine (sum_le_sum (s := univ) fun y _ => he y).trans_eq ?_
  unfold n
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,← mul_sum, row_one, mul_one, two_mul]

lemma weight_identity (p : Prob V) (P : Tuple V i) (x : V) :
    p.E (fun g => logWeight p P g x (g x)) =
      p.E (fun g => loss (Fintype.card V) (row p (points P) g x)) / log (Fintype.card V) := by
  let L := log (Fintype.card V)
  have he (g : Perm V) (hg : p.w g ≠ 0) :
      (fresh p (points P) g).E (fun b => logWeight p P b x (b x)) =
      loss (Fintype.card V) (row p (points P) g x) / L := by
    calc
      _ = (fresh p (points P) g).E (fun b => logWeight p P g x (b x)) := by
        apply congr_E
        intro b hb
        unfold logWeight row
        rw [fresh_eq hg (fresh_same p (points P) g b hb)]
      _ = _ := by
        rw [← row_sum p (points P) g x (logWeight p P g x)]
        simp only [loss, phi, logWeight, L,← mul_div_assoc,← sum_div]
  rw [resample p (points P)]
  refine (congr_E p _ _ he).trans ?_
  simp only [Prob.E,← mul_div_assoc,← sum_div, L]

lemma mean_identity (p : Prob V) (P : Tuple V i) :
    p.E (grade p P) = meanLoss p P / log (Fintype.card V) := by
  unfold grade Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  unfold meanLoss
  rw [sum_div]
  exact sum_congr rfl fun x _ => weight_identity p P x

lemma average_ball (S : Finset (Perm V)) (R : ℕ) (f : Perm V → ℝ) :
    (ballLaw S R).E f = ((ball S R).card : ℝ)⁻¹ * ∑ g ∈ ball S R, f g := by
  simp only [Prob.E, ballLaw, ite_mul, zero_mul,← sum_filter, filter_mem_eq_inter, univ_inter,
    mul_sum]

include hn in
lemma large_grade (hα : 0 ≤ α) (hN : 0 < ((outside P).card : ℝ)) (H : 2 * α * log (Fintype.card V)
  * (outside P).card <
      meanLoss (ballLaw S R) P) :
    α * (ball S R).card ≤
      (((ball S R).filter fun g => α * (outside P).card ≤ grade (ballLaw S R) P g).card : ℝ) := by
  let A := ball S R
  let f := grade (ballLaw S R) P
  let N := ((outside P).card : ℝ)
  have h₁ : 2 * α * N < (ballLaw S R).E f := by
    unfold f
    rw [mean_identity, lt_div_iff₀ (log_pos hn)]
    unfold N
    linarith only [H]
  rw [average_ball] at h₁
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem _ _⟩)
  have h₂ := (lt_inv_mul_iff₀ hp).mp h₁
  have hh (g : Perm V) : f g ≤ α * N + (if α * N ≤ f g then N else 0) := by
    split
    · have hu : f g ≤ N :=
        (sum_le_sum (s := outside P) fun x _ =>
          (weight_range hn (ballLaw S R) P g x (g x)).2).trans_eq
            (by rw [sum_const, nsmul_eq_mul, mul_one])
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have ht := sum_le_sum (s := A) fun g _ => hh g
  rw [sum_add_distrib,← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ht
  change α * A.card ≤ ((A.filter (fun g => α * N ≤ f g)).card : ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < N from hN)
  unfold A at *
  linarith only [ht, h₂]

theorem class_pick (H : Finset (Perm V)) (hs : H ⊆ ball S R) (hh : α * (ball S R).card ≤ H.card)
    (P : Tuple V i) (hα : 0 < α) :
    ∃ b ∈ H, ∃ F : Finset (Perm V), F ⊆ H ∧
      (∀ g ∈ F, onTuple i g P = onTuple i b P) ∧
      α * (ball S R).card ≤ (imagesOf S R P).card * (F.card : ℝ) := by
  let Y := imagesOf S R P
  let f (g : Perm V) := onTuple i g P
  let G (y : Tuple V i) := H.filter (fun g => f g = y)
  have hY : Y.Nonempty := ⟨_, mem_image.mpr ⟨_, WordBall.one_mem S R, rfl⟩⟩
  obtain ⟨z, hz, hmax⟩ := exists_max_image Y (fun y => (G y).card) hY
  have he : ∑ y ∈ Y, (G y).card = H.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter H Y f, filter_eq_self.mpr]
    exact fun g hg => mem_image.mpr ⟨g, hs hg, rfl⟩
  have hb : H.card ≤ Y.card * (G z).card := by
    rw [← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum hmax
  have ht : α * (ball S R).card ≤ (Y.card : ℝ) * (G z).card := hh.trans (by exact_mod_cast hb)
  have hp : 0 < (ball S R).card := card_pos.mpr ⟨_, WordBall.one_mem _ _⟩
  have hn : 0 < (G z).card := by
    have h := lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr hp)) ht
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg _))
  obtain ⟨b, hb'⟩ := card_pos.mp hn
  exact ⟨b, (mem_filter.mp hb').1, G z, filter_subset _ _, fun g hg =>
    (mem_filter.mp hg).2.trans (mem_filter.mp hb').2.symm, ht⟩

end
end HexPrefix

/-! # Uniform averages over an initial segment and the next label

Right multiplication by a transposition switches any two possible
next points without changing the preceding tuple.
-/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k i m : ℕ}

/-- The first given by `(Fin.castLEEmb j.isLt.le).trans X`. -/
def first (X : Tuple V k) (j : Fin k) : Tuple V j.val :=
  (Fin.castLEEmb j.isLt.le).trans X

omit [Fintype V] in
lemma first_set (X : Tuple V k) (j : Fin k) :
    univ.image (first X j) = pre X j := by
  ext x
  simp only [pre, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE j.isLt.le i, i.isLt, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i.val, h⟩, rfl⟩

omit [DecidableEq V] in
lemma size_pos (hk : k ≤ Fintype.card V) : 0 < size V k := by
  have h : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)

/-- The av given by `(size V k)⁻¹ * ∑ X, f X`. -/
def av (f : Tuple V k → ℝ) := (size V k)⁻¹ * ∑ X, f X

lemma av_unif (X : Tuple V k) (f : Tuple V k → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple k g X)) = av f := by
  rw [Prob.E_unif,← mul_sum]
  rfl

omit [DecidableEq V] in
lemma av_prefix (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → ℝ) :
    av (fun X => f (first X j)) = av f := by
  classical
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  rw [← av_unif X,← av_unif (first X j)]
  rfl

lemma unif_right (b : Perm V) (f : Perm V → ℝ) :
    (Prob.unif V).E (fun g => f (g * b)) = (Prob.unif V).E f := by
  simp only [Prob.E, Prob.unif, uniformWeight,← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

lemma av_swap (X : Tuple V k) (j : Fin k) (x : V) (hx : x ∈ outside (first X j))
    (f : Tuple V j.val → V → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple _ g (first X j)) (g x)) =
      av (fun Y => f (first Y j) (Y j)) := by
  have hnext : X j ∈ outside (first X j) := by
    rw [outside, first_set, mem_compl]
    exact pre_next _ _
  let b := swap (X j) x
  rw [← av_unif X,← unif_right b (fun g => f (first (onTuple k g X) j) (onTuple k g X j))]
  apply congr_E
  intro g _
  have He : onTuple j.val (g * b) (first X j) = onTuple j.val g (first X j) := by
    refine Function.Embedding.ext fun i => ?_
    change g (b (first X j i)) = g _
    rw [show b (first X j i) = first X j i from swap_apply_of_ne_of_ne
      (mem_outside.mp hnext i).symm (mem_outside.mp hx i).symm]
    rfl
  change _ = f (onTuple j.val (g * b) (first X j)) (g (b (X j)))
  rw [He, show b (X j) = x from swap_apply_left _ _]

lemma outside_perm (P : Tuple V i) (g : Perm V) :
    outside (onTuple _ g P) = (outside P).image g := by
  ext x
  rw [mem_image, mem_outside]
  constructor
  · intro hx
    refine ⟨g.symm x, mem_outside.mpr ?_, g.apply_symm_apply _⟩
    intro j he
    exact hx j (show x = g (P j) from g.symm_apply_eq.mp he)
  · rintro ⟨y, hy, rfl⟩ j he
    exact mem_outside.mp hy j (g.injective he)

theorem av_next (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → V → ℝ) :
    ((Fintype.card V-j.val : ℕ) : ℝ) * av (fun X => f (first X j) (X j)) =
      av (fun P => ∑ x ∈ outside P, f P x) := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  let P := first X j
  have he : (outside P).card = Fintype.card V - j.val := by
    rw [← Fintype.card_coe, Complement.card]
  rw [← he,← nsmul_eq_mul,← sum_const,← av_unif P]
  refine Eq.trans (sum_congr rfl fun x hx => (av_swap X j x hx f).symm) ?_
  have hm (g : Perm V) :
      (∑ x ∈ outside (onTuple j.val g P), f (onTuple j.val g P) x) =
      ∑ x ∈ outside P, f (onTuple j.val g P) (g x) := by
    rw [outside_perm, sum_image]
    exact fun _ _ _ _ h => g.injective h
  simp only [hm, Prob.E, mul_sum]
  rw [sum_comm]

end
end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

-- HexBlockRun.lean
section

/-! # Reaching the target scale

A block may use an arbitrary number of the available lists. The
bounds in the induction do not depend on how the list count was
chosen. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V} {i ℓ : ℕ} {m D : ℝ}

theorem Built.step [Nonempty V] {S : Scheme V}
    (b : Built S ξ ν ℓ i (tolerance m) t)
    (h : Quality A (tolerance m) d ξ ν) (hj : Fintype.card J = ℓ * 16)
    (hn : 100 ≤ Fintype.card V) (hξ : Close ξ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)))
    (hm : 1 ≤ m) (hi : (i : ℝ) ≤ 5 * m) (ht : 1 ≤ t) (hd : 2 ≤ d) :
    Built (advance S A) ξ ν ℓ (i + 1) (tolerance m) (t * d) := by
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : 0 ≤ t := by linarith
  have hd' : 0 ≤ d := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card (S.K ⊕ J) = _
    rw [Fintype.card_sum, b.labels, hj]
    ring
  · intro j
    change ((nb (S.U j.1) (A j.2)).card : ℝ) ≤ _
    exact (nb_size _ (h.row j.2)).trans (mul_le_mul_of_nonneg_right (b.size j.1) hd')
  · intro x
    exact (Block.point S (by positivity : 0 ≤ t / (Fintype.card V : ℝ)) b.point h.col x).trans_eq
      (by ring)
  · exact err_step hp hd' ht' b.low h.low (transfer S b.point h.row ξ)
  · exact err_step hp hd' ht' b.high h.high (transfer S b.point h.row ν)
  · exact loss_step hp hd b.mean (b.low.trans (err_small hm hi ht'))
      (gain h hn (by linarith) ht (tolerance_pos hm).le hξ S b.size)

theorem run (hn : 10 ^ 16 ≤ Fintype.card V) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (hξ : Strong ξ 6) (he : m = scale (log (Fintype.card V)) (ℓ + 1))
    (hA : ∀ q : ℕ, 2 ≤ q → q ≤ 2 ^ ℓ →
      ∃ A : (J → V) → Finset (V × V), Quality A (tolerance m) (q * D) ξ ν)
    (hj : Fintype.card J = ℓ * 16) :
    ∃ (S : Scheme V) (i : ℕ) (t : ℝ), (i : ℝ) ≤ 5 * m ∧ 1 ≤ t ∧
      t ≤ (Fintype.card V : ℝ) / 10 ^ 9 ∧ (Fintype.card V : ℝ) / 10 ^ 10 ≤ t * D ∧
      Built S ξ ν ℓ i (tolerance m) t := by
  have h₀ : 0 < Fintype.card V := by omega
  have hp : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V from h₀)
  have : Nonempty V := Fintype.card_pos_iff.mp h₀
  have hh : Close ξ 6 ((Fintype.card V : ℝ) ^ (-50 : ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (rpow_le_rpow_of_exponent_le hp (by norm_num))
  have hm : 1 ≤ m := by
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (log_nonneg hp) (Nat.cast_nonneg _))
  let P (j : ℕ) (r : ℝ) := ∃ S : Scheme V, Built S ξ ν ℓ j (tolerance m) r
  have hP : P 0 1 := ⟨_, start ℓ h₀⟩
  have hs (i : ℕ) (t : ℝ) (hi : (i : ℝ) + 1 ≤ 5 * scale (log (Fintype.card V)) (ℓ + 1))
      (ht : 1 ≤ t) (h : P i t) (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 2 ^ ℓ)
      (_ : t * (q * D) ≤ (Fintype.card V : ℝ) / 10 ^ 9) : P (i + 1) (t * (q * D)) := by
    obtain ⟨S, b⟩ := h
    obtain ⟨A, ha⟩ := hA q hq hq'
    have hq₀ : 2 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [← he] at hi
    exact ⟨_, b.step ha hj (by omega) hh hm (by linarith only [hi]) ht
      (hq₀.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd))⟩
  obtain ⟨i, t, hi, ht, hu, hd', S, hS⟩ := schedule hn hl hd P hP hs
  rw [← he] at hi
  exact ⟨S, i, t, hi, ht, hu, hd', hS⟩

end
end Hexagon.Block

end

-- HexBlockTarget.lean
section

/-! # Numerical bounds on the final set

All indices give sets of size at most t. This removes the positive
part in the expected shortfall. -/
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

/-- The target data used by `Block`, carrying `labels`, `size`, `mean`, `low`, `high`. -/
structure Target (S : Scheme V) (ξ ν : Prob V) (t θ : ℝ) : Prop where
  labels : (Fintype.card S.K : ℝ) ≤ 10 ^ 25 * log (Fintype.card V)
  size : ∀ j, ((S.U j).card : ℝ) ≤ t
  mean : t-amount S ≤ t / 10 ^ 6
  low : S.transport ξ ≤ t / 10 ^ 1500
  high : S.transport ν ≤ t / 10 ^ 1500
  h₁ : 1 ≤ t
  h₂ : t ≤ (Fintype.card V : ℝ) / 10 ^ 9
  θ₀ : 0 < θ
  θ₁ : θ ≤ 1 / 2
  scale : 1 / 10 ^ 12 ≤ t * θ

variable {m L : ℝ} {ℓ i : ℕ}

lemma times_small (hm : 1 ≤ m) (hi : (i : ℝ) ≤ 5 * m) :
    tolerance m * i ≤ 5 / 10 ^ 200 := by
  have h₀ : tolerance m * m ≤ 1 / 10 ^ 200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4))
      (tolerance_pos hm).le
  linarith only [h₀, mul_le_mul_of_nonneg_left hi (tolerance_pos hm).le]

lemma transport_price (hm : 1 ≤ m) (hi : (i : ℝ) ≤ 5 * m) (ht : 1 ≤ t) :
    err i (tolerance m) t ≤ t / 10 ^ 1500 := by
  have h₁ := times_small hm hi
  have hp := tolerance_pos hm
  have h₂ : tolerance m ^ 8 ≤ (1 / 10 ^ 200 : ℝ) ^ 8 := pow_le_pow_left₀ hp.le (tiny hm) _
  have h₃ : 1000 * (tolerance m * i) * tolerance m ^ 8 ≤ (1 : ℝ) / 10 ^ 1500 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 1000))
      h₂ (by positivity) (by norm_num)).trans ?_
    have hpower : (1 / (10 : ℝ) ^ 200) ^ 8 ≤ 1 / (10 : ℝ) ^ 1500 := by
      rw [div_pow, one_pow, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide : 1500 ≤ 200 * 8))
    calc
      _ ≤ 1 * (1 / (10 : ℝ) ^ 200) ^ 8 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by simpa only [one_mul] using hpower
  unfold err
  calc
    _ = (1000 * (tolerance m * i) * tolerance m ^ 8) * t := by ring
    _ ≤ ((1 : ℝ) / 10 ^ 1500) * t := mul_le_mul_of_nonneg_right h₃ (by linarith)
    _ = _ := by rw [div_mul_eq_mul_div, one_mul]

lemma mean_price {n : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hi : (i : ℝ) ≤ 5 * m)
    (ht : 1 ≤ t) (hu : t ≤ n / 10 ^ 9) :
    loss n i (tolerance m) t ≤ t / 10 ^ 6 := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : t ^ 2 / n ≤ t / 10 ^ 9 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hu h₀]
  unfold loss
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right (times_small hm hi) h₀, h₁, h₀]

lemma labels_price (_hl : 1 ≤ L) (hk : (ℓ : ℝ) + 1 ≤ 10 ^ 21 * L)
    (hi : (i : ℝ) ≤ 5 * scale L (ℓ + 1)) :
    1 + (i : ℝ) * (ℓ * 16) ≤ 10 ^ 25 * L := by
  unfold scale at hi
  push_cast at hi
  have h₀ := mul_le_mul_of_nonneg_right hi (show 0 ≤ (ℓ : ℝ) + 1 by positivity)
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity)] at h₀
  linarith only [h₀, hk, _hl, Nat.cast_nonneg (α:=ℝ) i]

theorem finish {S : Scheme V} {ξ ν : Prob V}
    (hn : 0 < Fintype.card V) (hL : 1 ≤ log (Fintype.card V))
    (hk : (ℓ : ℝ) + 1 ≤ 10 ^ 21 * log (Fintype.card V))
    (hm : 1 ≤ m) (he : m = scale (log (Fintype.card V)) (ℓ + 1))
    (b : Built S ξ ν ℓ i (tolerance m) t) (hi : (i : ℝ) ≤ 5 * m)
    (ht : 1 ≤ t) (hu : t ≤ (Fintype.card V : ℝ) / 10 ^ 9)
    (hd : 0 ≤ d) (hd' : 2 * d ≤ Fintype.card V)
    (hh : (Fintype.card V : ℝ) / 10 ^ 10 ≤ t * ((1 + tolerance m) * d)) :
    Target S ξ ν t (d / Fintype.card V) := by
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < t := by linarith
  have h₁ : (Fintype.card V : ℝ) / 10 ^ 10 ≤ t * (2 * d) :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [tiny hm]) hd) ht'.le)
  have h₂ : 0 < d := by
    by_contra! hl
    linarith only [hp, h₁, mul_nonpos_of_nonneg_of_nonpos ht'.le hl]
  refine ⟨?_, b.size,?_, b.low.trans (transport_price hm hi ht),
    b.high.trans (transport_price hm hi ht), ht, hu, by positivity,?_,?_⟩
  · rw [b.labels]
    push_cast
    exact labels_price hL hk (by rwa [← he])
  · linarith only [b.mean, mean_price hp hm hi ht hu]
  · rw [div_le_iff₀ hp]
    linarith only [hd']
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [h₁, hp]

end
end Hexagon.Block

end

-- HexCutGraph.lean
section

/-! # Graphs indexed by independent labels

Use the first two entries for the endpoints and the remaining
entries for the labels. All graph estimates use the original
relation to set the scale for degrees and boundary errors. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- The pack given by `Fin.cons z (Fin.cons x u)`. -/
def pack (u : Fin ℓ → V) (z x : V) : Fin (ℓ + 2) → V := Fin.cons z (Fin.cons x u)

/-- The graph given by `bit (lists F) (pack u z x)`. -/
def graph (F : Finset (Tuple V (ℓ + 2))) (u : Fin ℓ → V) (z x : V) :=
  bit (lists F) (pack u z x)

/-- The sites given by `line i.succ.succ`. -/
def sites (ℓ : ℕ) (i : Fin ℓ) : Fin (ℓ + 1) ↪ Fin (ℓ + 2) := line i.succ.succ

/-- The edges given by `cleaned E a (line 0) (line (Fin.succ 0)) (sites ℓ)`. -/
def edges (E : Finset (Tuple V (ℓ + 2))) (a : ℝ) : Finset (Tuple V (ℓ + 2)) :=
  cleaned E a (line 0) (line (Fin.succ 0)) (sites ℓ)

/-- The good edge given by `graph (marked E (edges E a) a i.succ.succ)`. -/
def goodEdge (E : Finset (Tuple V (ℓ + 2))) (a : ℝ) (i : Fin ℓ) :=
  graph (marked E (edges E a) a i.succ.succ)

omit [Fintype V] [DecidableEq V] in
lemma pack_zero (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) 0 v = pack u v x := by
  unfold pack
  rw [Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
lemma pack_one (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) (Fin.succ 0) v = pack u z v := by
  unfold pack
  rw [← Fin.cons_update, Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
lemma pack_site (u : Fin ℓ → V) (z x v : V) (i : Fin ℓ) :
    update (pack u z x) i.succ.succ v = pack (update u i v) z x := by
  unfold pack
  rw [Fin.cons_update, Fin.cons_update]

variable {E : Finset (Tuple V (ℓ + 2))} {a : ℝ}

theorem graph_degrees (ha : 0 ≤ a) (u : Fin ℓ → V) (y : V) :
    (∑ z, graph (edges E a) u z y) ≤ (1 + a) * meanDegree E (ℓ + 1) ∧
    (∑ x, graph (edges E a) u y x) ≤ (1 + a) * meanDegree E (ℓ + 1) := by
  have hp : ∀ z ∈ edges E a, z ∈ E ∧ z ∉ discard E a (line 0) ∧
      z ∉ discard E a (line (Fin.succ 0)) :=
    fun _ hz => ⟨(cleaned_structure _ _ _ _ _ hz).1, (cleaned_structure _ _ _ _ _ hz).2.1,
      (cleaned_structure _ _ _ _ _ hz).2.2.1⟩
  have hs : edges E a ⊆ E := fun z hz => (hp z hz).1
  have hd : 0 ≤ (1 + a) * meanDegree E (ℓ + 1) := by unfold meanDegree; positivity
  constructor
  · simpa only [pack_zero, graph] using replace_le (edges E a) 0 _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.1)) (pack u y y)
  · simpa only [pack_one, graph] using replace_le (edges E a) (Fin.succ 0) _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.2)) (pack u y y)

theorem label_cap (ha : 0 ≤ a) (i : Fin ℓ) (u : Fin ℓ → V) (z x : V) :
    (∑ v, goodEdge E a i (update u i v) z x) ≤ (1 + a) * meanDegree E (ℓ + 1) := by
  have hs : edges E a ⊆ E := sdiff_subset
  simpa only [pack_site, goodEdge, graph] using marked_cap hs ha i.succ.succ (pack u z x)

omit [Fintype V] in
lemma graph_pos (F : Finset (Tuple V (ℓ + 2))) (u : Fin ℓ → V) (z x : V) :
    0 ≤ graph F u z x := by unfold graph bit; split <;> norm_num

theorem many_sites (u : Fin ℓ → V) (z x : V) (J : Finset (Fin ℓ))
    (hJ : ℓ < 2 * J.card) :
    (ℓ : ℝ) * graph (edges E a) u z x ≤ 4*∑ i ∈ J, goodEdge E a i u z x := by
  by_cases he : pack u z x ∈ lists (edges E a)
  · obtain ⟨y, hy, hw⟩ := mem_image.mp he
    let B := exceptional (fun i => discard E a (sites ℓ i)) y
    have hB : 10 * B.card ≤ ℓ := by
      simpa only [Fintype.card_fin] using (cleaned_structure _ _ _ _ _ hy).2.2.2
    have hc : ℓ ≤ 4 * (J \ B).card := by
      have h : J.card ≤ (J \ B).card + B.card := by
        exact
          (card_le_card (show J ⊆ (J \ B) ∪ B by
            intro i hi
            by_cases h : i ∈ B
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩))).trans (card_union_le _ _)
      omega
    have hm : (∑ i ∈ J, goodEdge E a i u z x) = ((J \ B).card : ℝ) := by
      have h₁ (i : Fin ℓ) : goodEdge E a i u z x = if i ∉ B then 1 else 0 := by
        have hi : i ∈ B ↔ y ∈ discard E a (line i.succ.succ) :=
          (mem_filter.trans (and_iff_right (mem_univ _)))
        by_cases h : i ∈ B
        · simp [goodEdge, graph, bit,← hw, lists_mem, marked, hi.mp h, h]
        · simp [goodEdge, graph, bit,← hw, lists_mem, marked, hy, mt hi.mpr h, h]
      simp only [h₁,← sum_filter, sum_const, nsmul_eq_mul, mul_one, sdiff_eq_filter]
    rw [hm, show graph (edges E a) u z x = 1 by simp [graph, bit, he], mul_one]
    exact_mod_cast hc
  · rw [show graph (edges E a) u z x = 0 by simp [graph, bit, he], mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => graph_pos _ _ _ _)

end
end Hexagon.Start

end

-- HexCutRegular.lean
section

/-! # From an almost invariant relation to regular graphs

The degree cap D is also the multiplier used for a single graph.
All estimates refer to the original relation, before trimming. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

open Real

/-- The cap given by `(1 + a) * meanDegree E (ℓ + 1)`. -/
def cap (E : Finset (Tuple V (ℓ + 2))) (a : ℝ) := (1 + a) * meanDegree E (ℓ + 1)

/-- The regular data used by `Start`, carrying `enough`, `frac`, `loss`, `full`, `bound`. -/
structure Regular (E : Finset (Tuple V (ℓ + 2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  enough : 1 ≤ cap E a
  frac : 2 * meanDegree E (ℓ + 1) ≤ Fintype.card V
  loss : (E.card : ℝ)-(edges E a).card ≤ 192 * a ^ 9 * E.card
  full : (1-10 * a) * Fintype.card V * cap E a ≤
    ((edges E a).card : ℝ) / (Fintype.card V : ℝ) ^ ℓ
  bound : ∀ ρ, ρ = σ ∨ ρ = ξ ∨ ρ = ν →
    boundary ρ (edges E a) / (Fintype.card V : ℝ) ^ ℓ ≤
      1000 * a ^ 9 * Fintype.card V * cap E a

variable {E : Finset (Tuple V (ℓ + 2))} {a : ℝ} {σ ξ ν : Prob V}

lemma trim_cost [Nonempty (Fin ℓ)] (ha : 0 < a) (ha' : a ≤ 1)
    (h : Cut σ ξ ν E (a ^ 10)) :
    (E.card : ℝ)-(edges E a).card ≤ 192 * a ^ 9 * E.card := by
  have hb (i : Fin (ℓ + 1) ↪ Fin (ℓ + 2)) : ((discard E a i).card : ℝ) ≤ 16 * a ^ 9 * E.card := by
    apply (mul_le_mul_iff_right₀ ha).mp
    refine (omitted_bound E i h.expands ha.le).trans ?_
    calc
      _ ≤ 2 * (8 * (a ^ 10 * E.card)) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left h.drift (by norm_num))
        (mul_nonneg (by norm_num) (boundary_nonneg _ _)) (by norm_num)
      _ = _ := by ring
  refine le_trans (cleaned_loss E a (line 0) (line (Fin.succ 0)) (sites ℓ) hb) ?_
  exact le_of_eq (by ring)

lemma degree_budget (hk : ℓ + 1 ≤ Fintype.card V) (h : Cut σ ξ ν E (a ^ 10)) :
    2 * meanDegree E (ℓ + 1) ≤ Fintype.card V := by
  let n := Fintype.card V
  have h₀ : 0 < n.descFactorial (ℓ + 1) := Nat.descFactorial_pos.mpr hk
  have hb : 2 * E.card ≤ n * n.descFactorial (ℓ + 1) := by
    have hh := h.half
    rw [label_card, Nat.descFactorial_succ] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [meanDegree, label_card,← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr h₀)]
  exact_mod_cast hb

lemma cap_ge (hp : 0 < (edges E a).card) : 1 ≤ cap E a := by
  obtain ⟨x, hx⟩ := card_pos.mp hp
  let i := line (0 : Fin (ℓ + 2))
  have h := cleaned_structure _ _ _ _ _ hx
  have hb : completions E i (i.trans x) ≤ cap E a := by
    rw [cap, meanDegree,← mul_div_assoc]
    exact le_of_not_gt fun he => h.2.1
      (mem_filter.mpr ⟨h.1, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  refine le_trans ?_ hb
  unfold completions
  exact_mod_cast (card_pos.mpr ⟨x, mem_filter.mpr ⟨h.1, rfl⟩⟩ :
    1 ≤ (E.filter fun z => i.trans z = i.trans x).card)

lemma regular_mass {d n u v : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 1000) (hu : (1 - a) * n * d ≤ u)
    (hv : u - v ≤ 192 * a ^ 9 * u) (hp : 0 ≤ u) :
    (1-10 * a) * n * ((1 + a) * d) ≤ v := by
  have h₁ : 192 * a ^ 9 ≤ a := by
    have h₂ : a ^ 8 ≤ (1 / 1000 : ℝ) ^ 8 := by gcongr
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h₂ ha, ha]
  have h₂ : (1-10 * a) * (1 + a) ≤ (1-a) ^ 2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-a by linarith)
  linarith only [h₃, hv, mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn hd)]

theorem regular [Nonempty (Fin ℓ)] (hn : 0 < Fintype.card V)
    (hk : ℓ + 1 ≤ Fintype.card V) (hk' : ((ℓ : ℝ) + 1) ^ 2 ≤ a * Fintype.card V)
    (ha : 0 < a) (ha' : a ≤ 1 / 1000) (h : Cut σ ξ ν E (a ^ 10)) :
    Regular E a σ ξ ν := by
  let n : ℝ := Fintype.card V
  let d := meanDegree E (ℓ + 1)
  let F := edges E a
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hd : 0 < d := by
    unfold d meanDegree
    rw [label_card]
    exact div_pos (Nat.cast_pos.mpr h.pos) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))
  have he : (E.card : ℝ) = (Fintype.card (Tuple V (ℓ + 1)) : ℝ) * d := by
    have hpos : 0 < (Fintype.card (Tuple V (ℓ + 1)) : ℝ) := by
      rw [label_card]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
    unfold d meanDegree
    field_simp
  have hl : (1-a) * n ^ (ℓ + 1) * d ≤ (E.card : ℝ) := by
    rw [he, label_card]
    exact mul_le_mul_of_nonneg_right (tuple_mass hn hk (by push_cast; exact hk')) hd.le
  have hu : (E.card : ℝ) ≤ n ^ (ℓ + 1) * d := by
    rw [he, label_card]
    exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast Nat.descFactorial_le_pow _ _)
      hd.le
  have hcost := trim_cost ha (by linarith) h
  have hh := regular_mass (by positivity : 0 ≤ n ^ (ℓ + 1)) hd.le ha.le ha' hl hcost
    (Nat.cast_nonneg _)
  have hf : 0 < (F.card : ℝ) := lt_of_lt_of_le (by
    have : 0 < 1-10 * a := by linarith
    positivity) hh
  refine ⟨cap_ge (Nat.cast_pos.mp hf), degree_budget hk h, hcost,?_,?_⟩
  · change (1-10 * a) * n * ((1 + a) * d) ≤ F.card / n ^ ℓ
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hh
    linarith only [hh]
  · intro ρ hρ
    have hi : boundary ρ E ≤ a ^ 10 * E.card := by
      rcases hρ with rfl|rfl|rfl
      · exact h.drift
      · exact h.low
      · exact h.high
    have ht := trim_boundary (show F ⊆ E from sdiff_subset) ρ
    have h₁ : a ^ 10 ≤ a ^ 9 := pow_le_pow_of_le_one ha.le (by linarith) (by decide)
    have h₂ : boundary ρ F ≤ 385 * a ^ 9 * E.card := by
      change (E.card : ℝ)-F.card ≤ _ at hcost
      linarith only [ht, hcost, hi, mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) E.card)]
    change boundary ρ F / n ^ ℓ ≤ 1000 * a ^ 9 * n * ((1 + a) * d)
    rw [div_le_iff₀ (by positivity)]
    exact h₂.trans (calc
      _ ≤ 1000 * a ^ 9 * (n ^ (ℓ + 1) * ((1 + a) * d)) := by
        have h₃ : d ≤ (1 + a) * d := le_mul_of_one_le_left hd.le (by linarith)
        have h₄ := hu.trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ n ^ (ℓ + 1)))
        exact mul_le_mul (by gcongr; norm_num) h₄ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring)

end
end Hexagon.Start

end

end BabaiDiameter

namespace BabaiDiameter

-- HexLastFast.lean
section

/-! # The first range with polynomial radius cost

Two steps give enough images of a tuple for counting. In particular
one can keep the number of steps independent of both the degree and
the exponent of the ball. -/
namespace Hexagon.Early
open Real Induct Equiv WordBall Sixteen BoundaryDecay Law StepBridge

theorem fast : Fast := by
  intro V _ _ S W D L T h _ hb ht hdn hd hr hno hf
  let n := Fintype.card V
  let F := cap L
  let j := cutoff T L
  let m := ⌊T-1⌋₊
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hn : (1000 : ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1000 ≤ 10 ^ 16) h.degree)
  have hnp : 0 < (n : ℝ) := by linarith only [hn]
  obtain ⟨hF, hg, hfee⟩ := cap_size n hnp hL ha
  have hfp : 0 < F := exp_pos _
  have hd' := (retained_lower hL ha hb hd).1
  have hjm : j ≤ m := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hmt : (m : ℝ) ≤ T-1 := Nat.floor_le (by linarith only [hb, hL])
  obtain ⟨hm, hhalf, _, _⟩ := Ten.sizes h.symm hno (Sixteen.two_le n hL)
    (show 2 ≤ T by linarith only [hb, hL]) m rfl
  have h2 : 2 * m ≤ n := by
    change (m : ℝ) ≤ 49 / 100 * (n : ℝ) at hhalf
    exact_mod_cast (show 2 * (m : ℝ) ≤ n by linarith only [hhalf, hn])
  have hfix : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hmem he => Nat.le_floor (hf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hmem) he)
  obtain ⟨σ, hσ, hi, hmix⟩ := hr
  let u := chunk S W σ 2
  have hstep (i : ℕ) (hij : i < j) :
      Ten.meanTV u (i + 1) ≤ Ten.meanTV u i + 6 / F := by
    have him := hij.le.trans hjm
    have h₀ := layer hL ha hb hd (rfl : m = ⌊T-1⌋₊) hij
    obtain ⟨h₁, h₂, h₃⟩ := numeric hn hF hg him hhalf hmt h₀
    have hni : 2 ≤ Fintype.card V - i := by change 2 ≤ n-i; omega
    exact (Pairing.one_point h.symm hfix him hm hni hd' hdn σ hi hmix (1 / F) (1 / F ^ 5)
      (1 / F ^ 2) (by positivity) h₁ h₂ (n / F ^ 2) (by positivity)).trans (add_le_add le_rfl h₃)
  have hu : u.Supported S (4 * W) := by
    rw [show 4 * W = 2 * (W + W) by omega]
    exact Ten.length_bound hσ W 2
  refine growth h hb ht hf u hu ?_
  have hprefix (k : ℕ) (hk : k ≤ j) : Ten.meanTV u k ≤ k * (6 / F) := by
    induction k with
    | zero =>
      simp only [Ten.meanTV, Ten.av, Ten.dist_zero, Finset.sum_const_zero, mul_zero,
        Nat.cast_zero, zero_mul, le_refl]
    | succ i ih =>
      refine (hstep i hk).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) le_rfl
  have hj : (j : ℝ) ≤ 5 * L ^ 4 :=
    (Nat.cast_le.mpr hjm).trans (hmt.trans ((sub_le_self T zero_le_one).trans ht))
  exact ((hprefix j le_rfl).trans (mul_le_mul_of_nonneg_right hj (by positivity))).trans hfee

end Hexagon.Early

namespace Hexagon.Induct
open Real

theorem first_range {H : ℝ} (hH : 10 ^ 30 ≤ H) : First H (10 ^ 28) :=
  Early.first hH Early.fast

end Hexagon.Induct

end

-- HexLastMany.lean
section

/-! # Most outside points lie in few orbits

The same calculation controls mass lost to repeated vertices and the
second moment of the endpoint distribution. The number of permutations
used in all the paths together is independent of the degree.
-/
namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

theorem expectation (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) :
    ∑ b : Board V, wt w.κ b *
      score c.bonus (row (outside P) (factor w) b c.r (start x)) ≤ 1 / 200 := by
  let F (b : Board V) (y : V) := travel (outside P) (factor w) b (reward c y) c.r (start x)
  have hp := room_start hx c
  let K := c.a c.r + c.b c.r
  have hk : 0 ≤ K := add_nonneg (zero_le_one.trans (c.pos _).1) (c.pos _).2.1
  have hbase (A : Path V) (ha : active c A) :
      game w (start x) A 0 F ≤ K * (mass w.κ (start x) A + c.toll c.r) := by
    have ht := second w ha ha.mem hp le_rfl
    have he : mass w.κ A (start x) = mass w.κ (start x) A :=
      sum_congr rfl fun b _ => dens_swap _ _ _ _
    rw [he] at ht
    rw [game]
    unfold F reward
    rw [both]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mass_nn _ _ _) (c.toll_nn _)))
    split
    · exact le_rfl
    exact add_le_add le_rfl (c.pos _).2.1
  have h₂ := first_upper w hx hp le_rfl F hk hbase
  have h₁ := first_lower w hx hp le_rfl
  rw [mass_start,←two_mul] at h₁ h₂
  have hu := h₂.trans c.combined.1
  have hl := c.combined.2.trans h₁
  have he :
      (∑ b : Board V, wt w.κ b *
        score c.bonus (row (outside P) (factor w) b c.r (start x))) =
      game w (start x) (start x) c.r F -
        2 * game w (start x) (start x) c.r (fun _ _ => 1) + 1 := by
    unfold game F reward
    rw [paired, run, mul_sum,← sum_sub_distrib]
    conv_rhs => arg 2; rw [← weight_one w.κ]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [score, row_sum, wt_start, total]
    ring
  rw [he]
  linarith only [hu, hl]

theorem orbit_cover (h : Induct.Frame S) (w : Witness S R P) :
    Last.ShortOrbits S R P := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V : ℝ) ≤ 2 * w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2 * w.d by omega)
  have hn' : (Fintype.card V : ℝ) ≤ 2 * N P := by linarith only [hd, (speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact choose w (factor w) c.bonus c.r c.start c.count (expectation w c)

theorem orbits :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Induct.Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2 * (Fintype.card V-k) →
        ∀ P : Tuple V k, Witness S R P → Last.ShortOrbits S R P := by
  intro V _ _ S h R _ k _ P w
  exact orbit_cover h w

end
end Hexagon.Route.Path

end

-- HexObserveRaw.lean
section

/-! # Centered matrices of the trimmed graph -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Four Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

/-- The density given by `meanDegree E (r + 3 + 1) / (Fintype.card V : ℝ)`. -/
def density (E : Finset (Tuple V (r + 3 + 2))) :=
  meanDegree E (r + 3 + 1) / (Fintype.card V : ℝ)

/-- The array given by `fun x p z => graph F (Fin.append Y p) z x`. -/
def array (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) : Kernel V :=
  fun x p z => graph F (Fin.append Y p) z x

/-- The raw given by `center (array (edges E a) Y)`. -/
def raw (E : Finset (Tuple V (r + 3 + 2))) (a : ℝ) (Y : Fin r → V) : Kernel V :=
  center (array (edges E a) Y)

/--
The raw input data used by `Observe`, carrying `regular`, `positive`, `small`, `degree`,
`room`.
-/
structure RawInput (E : Finset (Tuple V (r + 3 + 2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  regular : Regular E a σ ξ ν
  positive : 0 < a
  small : a ≤ 1 / 10 ^ 100
  degree : 100 ≤ Fintype.card V
  room : r + 3 + 1 ≤ Fintype.card V
  square : ((r + 3 + 1 : ℕ) : ℝ) ^ 2 ≤ a * Fintype.card V

theorem raw_input (hn : 10 ^ 16 ≤ Fintype.card V) (hl : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V))) (hk : 6 ≤ r + 3 + 1)
    (hk' : r + 3 + 1 < Induct.base (Fintype.card V))
    (ha : a = tolerance (scale (log (Fintype.card V)) (r + 3 + 1)))
    (h : Regular E a σ ξ ν) : RawInput E a σ ξ ν := by
  subst a
  obtain ⟨h₁, h₂, h₃, _⟩ := allowance hn hl hll hk hk'
  exact ⟨h, tolerance_pos h₁, (tiny h₁).trans (by norm_num), by omega, h₂, h₃⟩

omit [Fintype V] in
lemma binary (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) (x z : V) (p : Test V) :
    array F Y x p z = 0 ∨ array F Y x p z = 1 := by
  unfold array graph Five.bit
  split <;> simp

lemma entries (E : Finset (Tuple V (r + 3 + 2))) (a : ℝ)
    (Y : Fin r → V) (x : V) (p : Test V) (z : V) : |raw E a Y x p z| ≤ 1 := by
  let f := array (edges E a) Y x p
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    unfold f
    rcases binary (edges E a) Y x v p with he|he <;> rw [he] <;> norm_num
  have hl : 0 ≤ mean f := mul_nonneg (by positivity) (sum_nonneg fun v _ => (h v).1)
  have hu : mean f ≤ 1 := by
    unfold mean
    rw [inv_mul_le_iff₀ hn, mul_one]
    exact (sum_le_sum fun v _ => (h v).2).trans_eq (by simp)
  change |f z - mean f| ≤ 1
  exact abs_le.mpr (by constructor <;> linarith only [hl, hu, (h z).1, (h z).2])

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma npos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)

lemma cap_eq : cap E a = (1 + a) * Fintype.card V * density E := by
  unfold cap density
  have h := D.npos
  field_simp

lemma cap_upper : cap E a ≤ 51 / 100 * Fintype.card V := by
  have h : 0 ≤ meanDegree E (r + 3 + 1) := by unfold meanDegree; positivity
  unfold cap
  linarith only [D.regular.frac, mul_le_mul_of_nonneg_right D.small h, h]

lemma density_pos : 0 < density E := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1 + a) * Fintype.card V by have := D.positive; positivity) hh
  rw [← D.cap_eq] at h
  exact (not_le_of_gt (zero_lt_one.trans_le D.regular.enough)) h

lemma cap_le : cap E a ≤ 2 * Fintype.card V * density E := by
  rw [D.cap_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [D.small]) (Nat.cast_nonneg _))
    D.density_pos.le

lemma squares (Y : Fin r → V) (x : V) (p : Test V) :
    ∑ z, raw E a Y x p z ^ 2 ≤ 10 * (Fintype.card V : ℝ) * density E := by
  refine (center_squares (array (edges E a) Y) x p).trans ?_
  have he (z : V) : array (edges E a) Y x p z ^ 2 = array (edges E a) Y x p z := by
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  simp_rw [he]
  refine ((graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1).trans ?_
  change cap E a ≤ _
  linarith only [D.cap_le, mul_pos D.npos D.density_pos]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawLists.lean
section

/-! # Counting graph entries by concatenating lists

Extend the trimmed relation by zero to all lists. A nonzero entry
forces the prefix to be injective, so restricting the first average to
injective prefixes loses no mass.
-/
namespace Hexagon.Observe
open Finset Equiv LowDegree Start Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The packed given by `Start.pack (Fin.append Y p) z x`. -/
def packed (Y : Fin r → V) (p : Test V) (x z : V) :=
  Start.pack (Fin.append Y p) z x

/-- The cons last given by `(Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => V))`. -/
def consLast (V : Type) (k : ℕ) : ((Fin k → V) × V) ≃ (Fin (k + 1) → V) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => V))

omit [DecidableEq V] in
lemma sum_packed (f : (Fin (r + 3 + 2) → V) → ℝ) :
    (∑ Y : Fin r → V, ∑ p : Test V, ∑ x, ∑ z, f (packed Y p x z)) = ∑ L, f L := by
  let e := ((Fin.appendEquiv (α := V) r 3).prodCongr (Equiv.refl V)).trans
    (consLast V (r + 3))
  let d := (e.prodCongr (Equiv.refl V)).trans (consLast V (r + 3 + 1))
  have h := Equiv.sum_comp d f
  simp only [Fintype.sum_prod_type] at h
  exact h

omit [Fintype V] [DecidableEq V] in
lemma packed_image (Y : Fin r → V) (p : Test V) (x z : V) (g : Perm V) :
    packed (g ∘ Y) (g ∘ p) (g x) (g z) = g ∘ packed Y p x z := by
  have h : g ∘ Fin.append Y p = Fin.append (g ∘ Y) (g ∘ p) := by
    funext i
    cases i using Fin.addCases <;> simp
  unfold packed Start.pack
  rw [Fin.comp_cons, Fin.comp_cons, h]

omit [Fintype V] in
lemma packed_valid {F : Finset (Tuple V (r + 3 + 2))} {Y : Fin r → V}
    {p : Test V} {x z : V} (h : packed Y p x z ∈ lists F) :
    Function.Injective Y ∧ x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
  obtain ⟨t, _, he⟩ := mem_image.mp h
  have hi : Function.Injective (packed Y p x z) := by rw [← he]; exact t.injective
  unfold packed Start.pack at hi
  obtain ⟨hz, hh⟩ := Fin.cons_injective_iff.mp hi
  obtain ⟨hx, ht⟩ := Fin.cons_injective_iff.mp hh
  refine ⟨(Fin.append_injective_iff.mp ht).1, fun e => hz ⟨0, by simp [e]⟩,?_,?_⟩
  · rintro ⟨i, rfl⟩
    exact hx ⟨Fin.castAdd 3 i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact hz ⟨(Fin.castAdd 3 i).succ, by simp⟩

omit [DecidableEq V] in
lemma sum_restricted (f : (Fin r → V) → ℝ) (hf : ∀ Y, ¬ Function.Injective Y → f Y = 0) :
    (∑ X : Tuple V r, f X) = ∑ Y, f Y := by
  let e : Tuple V r ↪ (Fin r → V) := ⟨fun x => x, fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  have h : ∑ Y ∈ univ.map e, f Y = ∑ Y, f Y := by
    refine sum_subset (subset_univ _) fun Y _ hY => hf Y ?_
    exact fun h => hY (mem_map.mpr ⟨⟨Y, h⟩, mem_univ _, rfl⟩)
  rw [sum_map] at h
  exact h

lemma count_graph (F : Finset (Tuple V (r + 3 + 2))) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z, array F X x p z) = F.card := by
  have hh (Y : Fin r → V) (hy : ¬ Function.Injective Y) :
      ∑ p, ∑ x, ∑ z, array F Y x p z = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have hh : packed Y p x z ∉ lists F := fun h => hy (packed_valid h).1
    exact ite_eq_right hh
  rw [sum_restricted _ hh]
  exact (sum_packed (bit (lists F))).trans (sum_lists F)

lemma count_changed (F : Finset (Tuple V (r + 3 + 2))) (g : Perm V) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z,
      |array F X x p z - array F (g ∘ X) (g x) (g ∘ p) (g z)|) = changeSum F g := by
  let f (L : Fin (r + 3 + 2) → V) := |bit (lists F) L - bit (lists F) (g ∘ L)|
  let d (Y : Fin r → V) := ∑ p, ∑ x, ∑ z, f (packed Y p x z)
  have h (Y : Fin r → V) (hy : ¬ Function.Injective Y) : d Y = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have h₁ : packed Y p x z ∉ lists F := fun h' => hy (packed_valid h').1
    have h₂ : packed (g ∘ Y) (g ∘ p) (g x) (g z) ∉ lists F :=
      fun h' => hy (fun _ _ he => (packed_valid h').1 (congrArg g he))
    rw [packed_image] at h₂
    simp only [f, bit, h₁, h₂,↓reduceIte, sub_self, abs_zero]
  have he : (∑ X : Tuple V r, d X) = changeSum F g :=
    (sum_restricted _ h).trans ((sum_packed f).trans (change_lists F g))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun X _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  change |bit (lists F) (packed X p x z) -
    bit (lists F) (packed (g ∘ X) (g ∘ p) (g x) (g z))| = _
  rw [packed_image]

end
end Hexagon.Observe

end

-- HexObserveRawNums.lean
section

/-! # Normalizing graph counts at the injective prefix -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma fits : r ≤ Fintype.card V := le_trans (by omega) D.room

lemma tuple_pos : 0 < (Fintype.card (Tuple V r) : ℝ) := by
  rw [label_card]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr D.fits)

lemma tuple_lower : (Fintype.card V : ℝ) ^ r / 2 ≤ Fintype.card (Tuple V r) := by
  have h : (r : ℝ) ^ 2 ≤ a * Fintype.card V :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by omega : r ≤ r + 3 + 1)) 2).trans D.square
  rw [label_card]
  have h' := tuple_mass (Nat.cast_pos.mp D.npos) D.fits h
  linarith only [h', mul_le_mul_of_nonneg_right D.small
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r]

lemma affine : (1-10 * a) * (Fintype.card V : ℝ) ^ 4 * cap E a ≤
    (Fintype.card (Tuple V r) : ℝ)⁻¹ * (edges E a).card := by
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := D.npos
  have hu : (Fintype.card (Tuple V r) : ℝ) ≤ n ^ r := by
    rw [label_card]
    unfold n
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) r
  rw [le_inv_mul_iff₀ D.tuple_pos]
  have hpos : 0 ≤ (1-10 * a) * n ^ 4 * cap E a :=
    mul_nonneg (mul_nonneg (by linarith only [D.small]) (by positivity))
      (zero_le_one.trans D.regular.enough)
  refine (mul_le_mul_of_nonneg_right hu hpos).trans ?_
  have hf := (le_div_iff₀ (pow_pos hn (r + 3))).mp D.regular.full
  rw [pow_add] at hf
  exact le_trans (le_of_eq (by unfold n; ring)) hf

lemma many : 9 / 10 * (Fintype.card V : ℝ) ^ 5 * density E ≤
    (Fintype.card (Tuple V r) : ℝ)⁻¹ * (edges E a).card := by
  refine le_trans ?_ D.affine
  rw [D.cap_eq]
  have h : 9 / 10 ≤ (1-10 * a) * (1 + a) :=
    (show (9 : ℝ) / 10 ≤ 1-10 * a by linarith only [D.small]).trans
      (le_mul_of_one_le_right (by linarith only [D.small]) (by linarith only [D.positive]))
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le)]

lemma little_move (ρ : Prob V) (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (Fintype.card (Tuple V r) : ℝ)⁻¹ * boundary ρ (edges E a) ≤
      (Fintype.card V : ℝ) ^ 5 * density E / 10 ^ 60 := by
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := D.npos
  have hd := D.density_pos
  have ha := D.positive
  have h₁ : a ^ 9 ≤ 1 / 10 ^ 100 :=
    (pow_le_pow_of_le_one ha.le (by linarith only [D.small]) (by decide : 1 ≤ 9) |>.trans
      (by linarith only [D.small] : a ^ 1 ≤ 1 / 10 ^ 100))
  have h := (div_le_iff₀ (pow_pos hn (r + 3))).mp (D.regular.bound ρ hρ)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le)).trans ?_
  rw [inv_mul_le_iff₀ D.tuple_pos]
  have h₂ : 1000 * a ^ 9 * n * cap E a ≤ 1000 * (1 / 10 ^ 100) * n * (2 * n * density E) := by
    have hc := D.cap_le
    have hd' : 0 ≤ cap E a := zero_le_one.trans D.regular.enough
    change cap E a ≤ 2 * n * density E at hc
    gcongr
  refine (mul_le_mul_of_nonneg_right h₂ (pow_pos hn _).le).trans ?_
  change _ ≤ (Fintype.card (Tuple V r) : ℝ) * (n ^ 5 * density E / 10 ^ 60)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.tuple_lower (by positivity))
  rw [pow_add]
  unfold n
  linarith only [mul_nonneg
    (mul_nonneg (pow_nonneg D.npos.le r) (pow_nonneg D.npos.le 5)) hd.le]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawPoint.lean
section

/-! # Slice estimates for the centered graph

Binary rows of weight q have centered squared norm q(1−q/n).
The sum of the squared column discrepancies is bounded by the degree
cap times the number of missing edges relative to this cap.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

/-- The sum over `z` of `array F Y x p z`. -/
def rowCount (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) (p : Test V) (x : V) :=
  ∑ z, array F Y x p z

/-- The sum over `x` of `array F Y x p z`. -/
def colCount (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) (p : Test V) (z : V) :=
  ∑ x, array F Y x p z

/-- The sum over `p` of `∑ x, rowCount F Y p x`. -/
def edgeCount (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) :=
  ∑ p, ∑ x, rowCount F Y p x

omit [DecidableEq V] in
lemma shift_sq (f : V → ℝ) (m : ℝ) :
    (∑ z, (f z - m) ^ 2) = (∑ z, f z ^ 2) - 2 * m * (∑ z, f z) + Fintype.card V * m ^ 2 := by
  have h (z : V) : (f z - m) ^ 2 = f z ^ 2 - 2 * m * f z + m ^ 2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,← mul_sum]

omit [DecidableEq V] in
lemma least_sq (hn : 0 < (Fintype.card V : ℝ)) (f : V → ℝ) (D : ℝ) :
    (∑ z, (f z - mean f) ^ 2) ≤ ∑ z, (f z - D) ^ 2 := by
  have h : (Fintype.card V : ℝ) * mean f = ∑ z, f z := mul_inv_cancel_left₀ hn.ne' _
  rw [shift_sq, shift_sq,← h]
  linarith only [mul_nonneg hn.le (sq_nonneg (D-mean f))]

lemma row_positive (F : Finset (Tuple V (r + 3 + 2))) (Y : Fin r → V) (p : Test V) (x : V) :
    0 ≤ rowCount F Y p x := sum_nonneg fun _ _ => graph_pos _ _ _ _

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

lemma row_le (Y : Fin r → V) (p : Test V) (x : V) :
    rowCount (edges E a) Y p x ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1

lemma col_le (Y : Fin r → V) (p : Test V) (z : V) :
    colCount (edges E a) Y p z ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) z).2

lemma mean_le (Y : Fin r → V) (p : Test V) (x : V) :
    mean (array (edges E a) Y x p) ≤ 51 / 100 := by
  rw [mean, inv_mul_le_iff₀ D.npos, mul_comm]
  exact (D.row_le Y p x).trans D.cap_upper

lemma row_mass (Y : Fin r → V) (p : Test V) (x : V) :
    49 / 100 * rowCount (edges E a) Y p x ≤ ∑ z, raw E a Y x p z ^ 2 := by
  let f := array (edges E a) Y x p
  have hq : (Fintype.card V : ℝ) * mean f = ∑ z, f z := mul_inv_cancel_left₀ D.npos.ne' _
  have he (z : V) : f z ^ 2 = f z := by
    rcases binary (edges E a) Y x z p with h|h <;> unfold f <;> rw [h] <;> norm_num
  have hm : mean f ≤ 51 / 100 := D.mean_le _ _ _
  have hp : 0 ≤ ∑ z, f z := row_positive _ _ _ _
  change 49 / 100 * (∑ z, f z) ≤ ∑ z, (f z - mean f) ^ 2
  rw [shift_sq]
  simp_rw [he]
  linarith only [mul_le_mul_of_nonneg_right hm hp, congrArg (fun a => mean f * a) hq]

lemma low (Y : Fin r → V) :
    49 / 100 * edgeCount (edges E a) Y ≤ kernelMass (raw E a Y) := by
  unfold edgeCount kernelMass
  simp only [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.row_mass _ _ _

lemma high (Y : Fin r → V) :
    kernelMass (raw E a Y) ≤ (Fintype.card V : ℝ) ^ 4 * cap E a := by
  have h (x : V) (p : Test V) : (∑ z, raw E a Y x p z ^ 2) ≤ cap E a := by
    refine (center_squares (array (edges E a) Y) x p).trans ?_
    refine le_trans ?_ (D.row_le Y p x)
    refine sum_le_sum fun z _ => ?_
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  refine (sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ)
    fun x _ => h x p).trans_eq ?_
  simp [Test]
  ring

lemma column_slice (Y : Fin r → V) (p : Test V) :
    (∑ z, (∑ x, raw E a Y x p z) ^ 2) ≤
      cap E a * (Fintype.card V * cap E a - ∑ x, rowCount (edges E a) Y p x) := by
  let f := colCount (edges E a) Y p
  have h (z : V) : (∑ x, raw E a Y x p z) = f z - mean f := by
    unfold raw center f colCount mean
    rw [sum_sub_distrib,← mul_sum]
    congr 2
    rw [sum_comm]
  have h₁ (z : V) : (f z-cap E a) ^ 2 ≤ cap E a * (cap E a-f z) := by
    have hl : 0 ≤ f z := sum_nonneg fun _ _ => graph_pos _ _ _ _
    have hu : f z ≤ cap E a := D.col_le _ _ _
    linarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
  simp_rw [h]
  refine ((least_sq D.npos f _).trans (sum_le_sum fun z _ => h₁ z)).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  unfold f colCount rowCount
  rw [sum_comm]

lemma column_mass (Y : Fin r → V) :
    (∑ p, ∑ z, (∑ x, raw E a Y x p z) ^ 2) ≤
      cap E a * ((Fintype.card V : ℝ) ^ 4 * cap E a - edgeCount (edges E a) Y) := by
  refine (sum_le_sum fun p _ => D.column_slice Y p).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  unfold edgeCount
  rw [show Fintype.card (Test V) = (Fintype.card V) ^ 3 by simp [Test], Nat.cast_pow]
  ring

end RawInput
end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

-- HexBatchLists.lean
section

/-! # A sampled graph for each word

Each graph has the same mean size and the same boundary cost.
Two distinct words give a small expected intersection even though
they draw their labels from a common pool. -/
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

open Start Code
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ + 2))} {a d : ℝ} {ρ : Prob V}

/--
The filtered set `univ.filter fun e => pack (Code.select P w) e.1 e.2 ∈ lists F` used by
`Batch`.
-/
def sampled (F : Finset (Tuple V (ℓ + 2))) (w : Word ℓ) (P : Pool V ℓ) : Edges V :=
  univ.filter fun e => pack (Code.select P w) e.1 e.2 ∈ lists F

lemma sampled_bit (F : Finset (Tuple V (ℓ + 2))) (w : Word ℓ) (P : Pool V ℓ) (z x : V) :
    bit (sampled F w P) (z, x) = graph F (Code.select P w) z x := by
  simp [sampled, graph, bit]

lemma degrees (ha : 0 ≤ a) (w : Word ℓ) (P : Pool V ℓ) :
    rowBound (sampled (edges E a) w P) ((1 + a) * meanDegree E (ℓ + 1)) ∧
    ∀ x, col (sampled (edges E a) w P) x ≤ (1 + a) * meanDegree E (ℓ + 1) := by
  constructor
  · intro z
    have h := (graph_degrees (E:=E) ha (Code.select P w) z).2
    simp_rw [← sampled_bit] at h
    simpa [bit] using h
  · intro x
    simp only [col, sampled_bit]
    exact (graph_degrees ha _ _).1

omit [DecidableEq V] in
lemma read_mean [Nonempty V] (w : Word ℓ) (f : (Fin ℓ → V) → ℝ) :
    avg (fun P => f (Code.select P w)) = (∑ u, f u) / (Fintype.card V : ℝ) ^ ℓ := by
  have h : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : 0 < (Fintype.card (Pool V ℓ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, inv_mul_eq_div, div_eq_div_iff (by positivity) (by positivity), mul_comm,
    mul_comm _ (Fintype.card (Pool V ℓ) : ℝ)]
  exact Code.uniform w f

theorem number [Nonempty V] (F : Finset (Tuple V (ℓ + 2))) (w : Word ℓ) :
    avg (fun P => ((sampled F w P).card : ℝ)) = (F.card : ℝ) / (Fintype.card V : ℝ) ^ ℓ := by
  have he (P : Pool V ℓ) :
      ((sampled F w P).card : ℝ) = ∑ z, ∑ x, graph F (Code.select P w) z x := by
    rw [← bit_sum, Fintype.sum_prod_type]
    simp only [sampled_bit]
  simp_rw [he]
  rw [read_mean w (fun u => ∑ z, ∑ x, graph F u z x)]
  have hh := Code.pair_sum (bit (lists F))
  rw [sum_lists] at hh
  exact congrArg (· / (Fintype.card V : ℝ) ^ ℓ) hh.symm

omit [Fintype V] [DecidableEq V] in
lemma pack_map (u : Fin ℓ → V) (z x : V) (g : Perm V) :
    g ∘ pack u z x = pack (g ∘ u) (g z) (g x) := by
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;> rfl

lemma moved_mean [Nonempty V] (F : Finset (Tuple V (ℓ + 2))) (w : Word ℓ) (g : Perm V) :
    avg (fun P => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z) =
      changeSum F g / (Fintype.card V : ℝ) ^ ℓ := by
  let B (u : Fin ℓ → V) := ∑ z, ∑ x, |graph F u z x - graph F (g ∘ u) (g z) (g x)|
  simp only [rowChange, sampled_bit]
  change avg (fun P => B (Code.select P w)) = _
  rw [read_mean,← change_lists, Code.pair_sum]
  change (∑ u, B u) / _ = (∑ u, ∑ z, ∑ x,
    |bit (lists F) (pack u z x) - bit (lists F) (g ∘ pack u z x)|) / _
  simp only [B, graph, pack_map]

theorem expense [Nonempty V] (F : Finset (Tuple V (ℓ + 2))) (w : Word ℓ) (p : Prob V) :
    disturbance (sampled F w) p = boundary p F / (Fintype.card V : ℝ) ^ ℓ := by
  unfold disturbance
  have he {I : Type} [Fintype I] (f : I → Perm V → ℝ) :
      avg (fun i => p.E (f i)) = p.E (fun g => avg (fun i => f i g)) := by
    simp only [avg, Prob.E, mul_sum]
    rw [sum_comm (f:=fun i g => (Fintype.card I : ℝ)⁻¹ * (p.w g * f i g))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he (fun P g => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z)]
  simp_rw [moved_mean]
  simp only [boundary, Prob.E, sum_div, mul_div_assoc]

theorem intersect_cost [Nonempty V] (ha : 0 ≤ a) (x y : Word ℓ)
    (hxy : ℓ < 2 * (diff x y).card) :
    let d := (1 + a) * meanDegree E (ℓ + 1)
    avg (fun P => hit (sampled (edges E a) x P) (sampled (edges E a) y P)) ≤ 4 * d ^ 2 := by
  intro d
  let F := edges E a
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ d := by unfold d meanDegree; positivity
  have h (e : V × V) :
      n * (∑ P, bit (sampled F x P) e * bit (sampled F y P) e) ≤
        4 * d*∑ P, bit (sampled F x P) e := by
    rcases e with ⟨z, v⟩
    simp only [sampled_bit]
    exact joint x y hxy (fun u => graph F u z v) (fun i u => goodEdge E a i u z v)
      d hd (fun _ => graph_pos _ _ _ _) (fun i u => label_cap ha i u z v)
      (fun u => many_sites u z v _ hxy)
  have hh := sum_le_sum (s:=univ) fun e _ => h e
  rw [← mul_sum,← mul_sum, sum_comm, sum_comm (f:=fun e P => bit (sampled F x P) e)] at hh
  have hi (P : Pool V ℓ) : ((sampled F x P).card : ℝ) ≤ n * d := by
    rw [← bit_sum, Fintype.sum_prod_type]
    have hr := (degrees (E:=E) ha x P).1
    exact (sum_le_sum (s:=univ) fun z _ => row_total hr 1 z).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
  simp only [bit_sum] at hh
  have h₁ := sum_le_sum (s:=univ) fun P _ => hi P
  rw [sum_const, card_univ, nsmul_eq_mul] at h₁
  apply avg_upper
  apply (mul_le_mul_iff_right₀ hn).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * d)).trans_eq (by ring))

end
end Hexagon.Batch

end

-- HexBatchSet.lean
section

/-! # The set with few labels

This gives the output of Section 3 for the same relation and laws
as in the expansion argument. The cap on completions enters both
the minimum scale and the budget for graph errors. -/
namespace Hexagon.Batch
open Finset Equiv Law LowDegree Five Four Code Start Block Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ + 2))} {a d : ℝ} {ρ : Prob V}

variable {σ ξ ν : Prob V}

theorem quality [Nonempty V] (h : Regular E a σ ξ ν) (ha : 0 ≤ a)
    (hq : q ≤ 2 ^ ℓ) :
    ∃ A : Pool V ℓ → Edges V, Quality A a (q * cap E a) ξ ν := by
  obtain ⟨f, hf⟩ := family hq
  let G (i : Fin q) := sampled (edges E a) (f i)
  refine ⟨batch G, assemble ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i P => (degrees ha (f i) P).1
  · exact fun i P => (degrees ha (f i) P).2
  · intro i
    unfold G
    rw [number]
    exact h.full
  · exact fun i j hne => intersect_cost ha _ _ (hf _ _ hne)
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inl rfl))
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inr rfl))

theorem make_set (hn : 10 ^ 16 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V)))
    (hk : 6 ≤ ℓ + 1) (hu : ℓ + 1 < Induct.base (Fintype.card V))
    (h : Cut σ ξ ν E (1 / price startConstant (log (Fintype.card V)) (ℓ + 1))) :
    let n := Fintype.card V
    let a := tolerance (scale (log n) (ℓ + 1))
    Regular E a σ ξ ν ∧ ∃ (S : Scheme V) (t : ℝ),
      Target S ξ ν t (meanDegree E (ℓ + 1) / n) := by
  intro n a
  let m := scale (log n) (ℓ + 1)
  have hn' : 0 < n := by change 10 ^ 16 ≤ n at hn; omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn'
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hm, hd, hk', hl⟩ := allowance hn hL hll hk hu
  rw [tolerance_eq] at h
  change Cut σ ξ ν E (a ^ 10) at h
  change 1 ≤ m at hm
  have ha : 0 < a := tolerance_pos hm
  have ha' : a ≤ 1 / 1000 := (tiny hm).trans (by norm_num)
  have hr := regular hn' hd (by simpa only [Nat.cast_add, Nat.cast_one] using hk') ha ha' h
  have hj : Fintype.card (Fin ℓ × Letter) = ℓ * 16 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨S, i, t, hi, ht, h₁, h₂, b⟩ := run (J:=Fin ℓ × Letter) (ν:=ν) (m:=m)
    hn (by omega : 1 ≤ ℓ) hr.enough h.close rfl
    (fun q _ hq => quality hr ha.le hq) hj
  refine ⟨hr, S, t, finish hn' (by linarith only [hL])
    (by simpa only [Nat.cast_add, Nat.cast_one] using hl)
    hm rfl b hi ht h₁ ?_ hr.frac h₂⟩
  unfold meanDegree
  positivity

end
end Hexagon.Batch

end

-- HexObserveRawMass.lean
section

/-! # Average squared Frobenius norms and the column bound -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

theorem mass_lower : 2 / 5 * (Fintype.card V : ℝ) ^ 5 * density E ≤
    ∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X) := by
  unfold prefixWeight
  rw [← mul_sum]
  have h := sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => D.low X
  rw [← mul_sum, show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card
    from count_graph _] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le))
  linarith only [D.many, mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le]

theorem mass_upper : (∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X)) ≤
    2 * (Fintype.card V : ℝ) ^ 5 * density E := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.high X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul, prefix_total D.fits, one_mul]
  linarith only [mul_le_mul_of_nonneg_left D.cap_le (pow_nonneg D.npos.le 4)]

theorem columns :
    (∑ X : Tuple V r, prefixWeight X * ∑ p, ∑ z, (∑ x, raw E a X x p z) ^ 2) ≤
      (Fintype.card V : ℝ) ^ 6 * density E / 10 ^ 60 := by
  let n := (Fintype.card V : ℝ)
  let C := cap E a
  have hn : 0 < n := D.npos
  have hc : 0 < C := zero_lt_one.trans_le D.regular.enough
  have ha := D.positive
  have hd := D.density_pos
  have he : C ^ 2 ≤ 2 * n ^ 2 * density E := by
    have he₁ : C ≤ n := by
      have h : C ≤ 51 / 100 * n := D.cap_upper
      linarith only [h, hn]
    have he₂ : C ≤ 2 * n * density E := D.cap_le
    linarith only [mul_le_mul he₁ he₂ hc.le hn.le]
  have hf : (1-10 * a) * n ^ 4 * C ≤ (Fintype.card (Tuple V r) : ℝ)⁻¹ * (edges E a).card :=
    D.affine
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.column_mass X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  have heq : (∑ X : Tuple V r, prefixWeight X * (C * (n ^ 4 * C-edgeCount (edges E a) X))) =
      C * (n ^ 4 * C - (Fintype.card (Tuple V r) : ℝ)⁻¹ * (edges E a).card) := by
    unfold prefixWeight
    rw [← mul_sum,← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card from count_graph _]
    rw [mul_left_comm _ C, mul_sub, inv_mul_cancel_left₀ D.tuple_pos.ne']
  change (∑ X : Tuple V r, prefixWeight X * (C * (n ^ 4 * C-edgeCount (edges E a) X))) ≤
    n ^ 6 * density E / 10 ^ 60
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hf hc.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a * n ^ 4),
    mul_le_mul_of_nonneg_right D.small (by positivity : 0 ≤ n ^ 6 * density E),
    mul_nonneg (pow_nonneg hn.le 6) hd.le]

end RawInput
end
end Hexagon.Observe

end

-- HexObserveRawMove.lean
section

/-! # Relabelling the graph changes the centered matrix by little -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

lemma moved_slice (E : Finset (Tuple V (r + 3 + 2))) (a : ℝ)
    (Y : Fin r → V) (g : Perm V) (p : Test V) (x : V) :
    (∑ z, (raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z)) ^ 2) ≤
      ∑ z, |array (edges E a) Y x p z -
        array (edges E a) (g ∘ Y) (g x) (g ∘ p) (g z)| := by
  let F := edges E a
  let B : Kernel V := fun i b z =>
    array F Y i b z - array F (g ∘ Y) (g i) (g ∘ b) (g z)
  have he (z : V) :
      raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z) = center B x p z := by
    unfold raw center B mean F
    rw [sum_sub_distrib, Equiv.sum_comp g (array (edges E a) (g ∘ Y) (g x) (g ∘ p))]
    ring
  simp_rw [he]
  refine (center_squares B x p).trans ?_
  refine sum_le_sum fun z _ => ?_
  unfold B F
  rcases binary (edges E a) Y x z p with h|h <;>
    rcases binary (edges E a) (g ∘ Y) (g x) (g z) (g ∘ p) with hh|hh <;>
    rw [h, hh] <;> norm_num

theorem RawInput.moved (D : RawInput E a σ ξ ν) (ρ : Prob V)
    (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (∑ X : Tuple V r, prefixWeight X * ρ.E (fun g =>
      frob (raw E a X) (pull (raw E a (g ∘ X)) g))) ≤
      (Fintype.card V : ℝ) ^ 5 * density E / 10 ^ 60 := by
  let f (X : Tuple V r) (g : Perm V) := frob (raw E a X) (pull (raw E a (g ∘ X)) g)
  have h (g : Perm V) : (∑ X, prefixWeight X * f X g) ≤
      (Fintype.card (Tuple V r) : ℝ)⁻¹ * changeSum (edges E a) g := by
    unfold prefixWeight
    rw [← mul_sum,← count_changed]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum fun X _ => sum_le_sum fun p _ => sum_le_sum fun x _ =>
      moved_slice E a X g p x
  rw [← avg_weights ρ prefixWeight f]
  refine (e_mono ρ h).trans ?_
  rw [ρ.E_mul]
  exact D.little_move ρ hρ

end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

-- HexObserveRawBad.lean
section

/-! # Rows containing an invalid pair

A bad row of the graph is zero. Centering introduces only its row
mean, and if the first point occurs in the prefix even that mean
vanishes.
-/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {a : ℝ} {σ ξ ν : Prob V}

omit [Fintype V] in
open scoped Classical in
lemma forbidden {F : Finset (Tuple V (r + 3 + 2))} {Y : Fin r → V} {x z : V}
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) (p : Test V) :
    array F Y x p z = 0 := by
  have hh : packed Y p x z ∉ lists F := fun he => h (packed_valid he).2
  exact ite_eq_right hh

open scoped Classical in
lemma invalid_row {Y : Fin r → V} {x : V} (hx : x ∈ Set.range Y) (p : Test V) (z : V) :
    raw E a Y x p z = 0 := by
  have h (z : V) : array (edges E a) Y x p z = 0 :=
    forbidden (fun hh => hh.2.1 hx) p
  simp only [raw, center, mean, h, sum_const_zero, mul_zero, sub_zero]

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

open scoped Classical in
lemma invalid_cost (Y : Fin r → V) (x z : V)
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) :
    (∑ p, (raw E a Y x p z) ^ 2) ≤ (Fintype.card V : ℝ) ^ 3 * (2 * density E) := by
  have h₁ (p : Test V) : raw E a Y x p z ^ 2 ≤ 2 * density E := by
    let m := mean (array (edges E a) Y x p)
    have h₀ : 0 ≤ m := mul_nonneg (inv_nonneg.mpr D.npos.le) (row_positive _ _ _ _)
    have hm : m ≤ 1 := (D.mean_le Y p x).trans (by norm_num)
    have hu : m ≤ 2 * density E := by
      unfold m mean
      rw [inv_mul_le_iff₀ D.npos]
      exact ((D.row_le Y p x).trans D.cap_le).trans_eq (by ring)
    unfold raw center
    rw [forbidden h p, zero_sub, neg_sq]
    rw [sq]
    exact (mul_le_of_le_one_right h₀ hm).trans hu
  exact (sum_le_sum (s := univ) fun p _ => h₁ p).trans_eq (by
    rw [sum_const, card_univ, nsmul_eq_mul,
      show Fintype.card (Test V) = (Fintype.card V) ^ 3 by simp [Test], Nat.cast_pow])

open scoped Classical in
lemma bad_row (Y : Fin r → V) (x : V) :
    (∑ z, if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z) ^ 2) ≤
      a * Fintype.card V * ((Fintype.card V : ℝ) ^ 3 * (2 * density E)) := by
  let B := insert x (univ.image Y)
  let c := (Fintype.card V : ℝ) ^ 3 * (2 * density E)
  have hc : 0 ≤ c := by have := D.density_pos; unfold c; positivity
  have hb : (B.card : ℝ) ≤ a * Fintype.card V := by
    have h : (univ.image Y).card ≤ r := card_image_le.trans (by simp)
    have h' := card_insert_le x (univ.image Y)
    have h₀ : B.card ≤ r + 3 + 1 := by unfold B; omega
    refine (Nat.cast_le.mpr h₀).trans (le_trans ?_ D.square)
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r + 3 + 1)) (by decide)
  have h (z : V) : (if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z) ^ 2) ≤ if z ∈ B then c else 0 := by
    by_cases hz : z ∈ B
    · rw [ite_eq_left hz]
      split
      · exact hc
      rename_i he
      exact D.invalid_cost Y x z he
    rw [ite_eq_right hz]
    by_cases hx : x ∈ Set.range Y
    · simp [hx, invalid_row hx]
    have hgood : x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
      refine ⟨fun e => hz (mem_insert.mpr (Or.inl e.symm)), hx,?_⟩
      rintro ⟨i, rfl⟩
      exact hz (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
    rw [ite_eq_left hgood]
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb hc

open scoped Classical in
theorem bad :
    (∑ X : Tuple V r, prefixWeight X * ∑ x, ∑ z,
      if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0
      else ∑ p, (raw E a X x p z) ^ 2) ≤ (Fintype.card V : ℝ) ^ 5 * density E / 10 ^ 60 := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun x _ => D.bad_row X x)
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul, prefix_total D.fits, one_mul, sum_const, nsmul_eq_mul, card_univ]
  have h := mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le
  linarith only [h, mul_le_mul_of_nonneg_right D.small h]

end RawInput
end
end Hexagon.Observe

end

-- HexVarianceMean.lean
section

/-! # Numerical estimate after averaging over all prefixes -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section

lemma total {I : Type} [Fintype I] (w E D C M B : I → ℝ)
    {n θ : ℝ} (hn : 0 < n) (ht : 0 ≤ θ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, E i ≤ 200 * D i + 100 / n * C i + M i / 10 ^ 55 + 4 * B i)
    (hd : ∑ i, w i * D i ≤ 1600 * (n ^ 5 * θ / 10 ^ 60))
    (hc : ∑ i, w i * C i ≤ n ^ 6 * θ / 10 ^ 60)
    (hm : ∑ i, w i * M i ≤ 2 * n ^ 5 * θ)
    (hb : ∑ i, w i * B i ≤ n ^ 5 * θ / 10 ^ 60) :
    ∑ i, w i * E i ≤ n ^ 5 * θ / 10 ^ 27 := by
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have he (a : ℝ) (F : I → ℝ) :
      (∑ i, w i * (a * F i)) = a*∑ i, w i * F i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add, sum_add_distrib,← mul_div_assoc,← sum_div] at hh
  rw [he 200 D, he (100 / n) C, he 4 B] at hh
  have hy := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 100 / n)
  rw [show 100 / n * (n ^ 6 * θ / 10 ^ 60) = 100 * (n ^ 5 * θ / 10 ^ 60) by field_simp] at hy
  linarith only [hh, hd, hy, hm, hb, mul_nonneg (pow_nonneg hn.le 5) ht]

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r + 3 + 2))} {δ : ℝ} {σ ξ ν : Law.Prob V}

lemma room (D : RawInput E δ σ ξ ν) : (r : ℝ) + 3 ≤ Fintype.card V / 10 ^ 60 := by
  have he := D.square
  push_cast at he
  linarith only [he, mul_le_mul_of_nonneg_right D.small D.npos.le,
    sq_nonneg (r : ℝ), Nat.cast_nonneg (α:=ℝ) r, D.npos]

end
end Hexagon.Variance

end

-- HexObserveEstimates.lean
section

/-! # The graph estimates reduce the matrix input to one approximation -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r + 3 + 2))} {δ a b : ℝ} {σ ξ ν : Prob V}

theorem RawInput.of_approximation (D : RawInput E δ σ ξ ν)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V : ℝ) ^ 5 * density E / 10 ^ 27) :
    MatrixInput ν (density E) a b (raw E δ)
      (fun Y => center (Factor.candidate (raw E δ Y) a b))
      (fun X => Factor.root (raw E δ X)) := by
  have hd := D.density_pos
  obtain ⟨hl, hu⟩ := coefficient_bound (raw E δ) (fun X => Factor.root (raw E δ X))
    D.degree D.fits hd.le (fun X => Factor.root_rep _) D.mass_lower D.mass_upper he
  refine Factor.matrix_input _ hd.le (entries E δ) D.squares
    (fun Y => sum_center (array (edges E δ) Y)) ?_ hl hu he
  refine (D.moved ν (Or.inr (Or.inr rfl))).trans ?_
  linarith only [mul_nonneg (pow_nonneg D.npos.le 5) hd.le]

end
end Hexagon.Observe

end

-- HexVarianceComplete.lean
section

/-! # Approximation by the identity and reversal on ordered pairs

We take the positive square root on the entire space of ordered pairs.
Only the loss on invalid input pairs needs to be paid. No deletion of
eigenvectors, choice of irreducible summands or exceptional prefixes
enters the construction.
-/
namespace Hexagon.Variance
open Finset LowDegree Observe Law Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r + 3 + 2))} {δ : ℝ} {σ ξ ν : Prob V}

theorem approximation (D : RawInput E δ σ ξ ν) (hs : Expands σ (r + 3 + 1)) :
    ∃ a b : ℝ, (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V : ℝ) ^ 5 * density E / 10 ^ 27 := by
  let G := raw E δ
  let H := fun X : Tuple V r => Factor.root (G X)
  have hi := symm_invariant H
  obtain ⟨a, b, hd⟩ := hi.diagonals
  refine ⟨a, b, total prefixWeight (fun X : Tuple V r => defect (H X) a b)
    (fun X => dist (H X) (symm H X)) (fun X => lines (G X))
    (fun X => kernelMass (G X)) (fun X => bad X (G X))
    D.npos D.density_pos.le (fun _ => by unfold prefixWeight; positivity) ?_ ?_
    D.columns D.mass_upper D.bad⟩
  · intro X
    exact per_prefix hi hd X D.degree (room D) (Factor.root_rep _)
      (sum_center (array (edges E δ) X))
  · exact (variance D.room hs G).trans
      (mul_le_mul_of_nonneg_left (D.moved σ (Or.inl rfl)) (by norm_num))

end
end Hexagon.Variance

end

end BabaiDiameter

namespace BabaiDiameter

/-! # Compression errors for a word

Insert the orbit of the compressed word after each letter. The error
on a vector in the subspace is quadratic. On the difference of the
two orbits the linear error already gains a second small factor.
-/
namespace Hexagon
open RotationWord Real
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The cut data used by `Hexagon`, carrying `nonneg`, `step`, `down`, `up`, `sharp`. -/
structure Cut (A : Action J E) (U : Submodule ℝ E) (B : Action J U) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  step : ∀ a, B.step a = U.orthogonalProjectionOnto (A.step a)
  down : ∀ a x, ‖B.letter a (U.orthogonalProjectionOnto x) -
    U.orthogonalProjectionOnto (A.letter a x)‖ ≤ δ * ‖x‖
  up : ∀ a (x : U), ‖(B.letter a x).val - A.letter a x.val‖ ≤ δ * ‖x‖
  sharp : ∀ a (x : U), ‖B.letter a x -
    U.orthogonalProjectionOnto (A.letter a x.val)‖ ≤ δ ^ 2 * ‖x‖

namespace Cut
variable {A : Action J E} {U : Submodule ℝ E} {B : Action J U} {δ u : ℝ} (c : Cut A U B δ)
include c

theorem lift_word (v : List J) (x : U) :
    ‖(B.rot v x).val - A.rot v x.val‖ ≤ (v.length : ℝ) * δ* ‖x‖ := by
  induction v with
  | nil => simp [Action.rot, rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul, rot_mul, List.length_cons, Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x)).val
      (A.letter a (B.rot v x).val) (A.letter a (A.rot v x.val))
    simp only [dist_eq_norm, norm_difference] at ht
    have h := c.up a (B.rot v x)
    rw [LinearIsometryEquiv.norm_map] at h
    linarith only [ht, ih, h]

theorem projected_letter (a : J) (x : E) (y : U) :
    ‖B.letter a (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (A.letter a x)‖ ≤
      δ ^ 2 * ‖y‖ + δ * ‖x-y.val‖ := by
  let e := fun t => B.letter a (U.orthogonalProjectionOnto t) - U.orthogonalProjectionOnto
    (A.letter a t)
  have h : e x = e y.val + e (x-y.val) := by
    simp only [e, map_sub]
    abel
  change ‖e x‖ ≤ _
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (c.down a _))
  unfold e
  rw [U.orthogonalProjectionOnto_mem_subspace_eq_self y]
  exact c.sharp a y

theorem projected_word (v : List J) (x : U) :
    ‖B.rot v x - U.orthogonalProjectionOnto (A.rot v x.val)‖ ≤ (v.length : ℝ) ^ 2 * δ ^ 2* ‖x‖ := by
  induction v with
  | nil => simp [Action.rot, rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul, rot_mul, List.length_cons, Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x))
      (B.letter a (U.orthogonalProjectionOnto (A.rot v x.val)))
      (U.orthogonalProjectionOnto (A.letter a (A.rot v x.val)))
    simp only [dist_eq_norm, norm_difference] at ht
    have h := c.projected_letter a (A.rot v x.val) (B.rot v x)
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev (A.rot v x.val)] at h
    have hl := mul_le_mul_of_nonneg_left (c.lift_word v x) c.nonneg
    have hn : 0 ≤ (v.length : ℝ) * δ ^ 2* ‖x‖ := by positivity
    linarith only [ht, ih, h, hl, hn]

theorem shifted_word (hu : 0 ≤ u) (hj : ∀ a, ‖A.step a‖ ≤ u) (v : List J) :
    ‖B.shift v - U.orthogonalProjectionOnto (A.shift v)‖ ≤ (v.length : ℝ) ^ 2 * δ * u := by
  have he := c.nonneg
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift, Action.shift, c.step, map_add, add_sub_add_left_eq_sub,
      List.length_cons, Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.shift v))
      (B.letter a (U.orthogonalProjectionOnto (A.shift v)))
      (U.orthogonalProjectionOnto (A.letter a (A.shift v)))
    simp only [dist_eq_norm, norm_difference] at ht
    have h := (c.down a (A.shift v)).trans (mul_le_mul_of_nonneg_left (A.shift_bound hj v) he)
    have hn : 0 ≤ (v.length : ℝ) * δ * u := by positivity
    linarith only [ht, ih, h, hn, mul_nonneg he hu]

end Cut
end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Compressing a law on its original alphabet

The norm loss of projecting a unit vector is at most the squared
distance to the subspace. This is the quadratic estimate needed in
a long relation. The polar factor commutes with taking transposes.
-/
namespace Hexagon
open RotationWord Module
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε δ : ℝ}

theorem norm_split (Q : Submodule ℝ E) (x : E) :
    ‖x‖^2 = ‖Q.orthogonalProjectionOnto x‖^2 + ‖x-Q.starProjection x‖^2 := by
  have he : x-Q.starProjection x = Qᗮ.starProjection x := by
    rw [sub_eq_iff_eq_add, add_comm, Q.starProjection_add_starProjection_orthogonal]
  rw [he]
  exact Q.norm_sq_eq_add_norm_sq_projection x

namespace Polar

/--
The restricted given by `Q.orthogonalProjectionOnto.toLinearMap.comp
(V.toLinearEquiv.toLinearMap.comp Q.subtype)`.
-/
def restricted (Q : Submodule ℝ E) (V : Rot E) : Q →ₗ[ℝ] Q :=
  Q.orthogonalProjectionOnto.toLinearMap.comp (V.toLinearEquiv.toLinearMap.comp Q.subtype)

lemma transpose_restricted (Q : Submodule ℝ E) (V : Rot E) (x y : Q) :
    ⟪restricted Q V x, y⟫ = ⟪x, restricted Q V⁻¹ y⟫ := by
  change ⟪Q.orthogonalProjectionOnto (V x.val), y⟫ =
    ⟪x, Q.orthogonalProjectionOnto (V⁻¹ y.val)⟫
  rw [Q.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Q.inner_orthogonalProjectionOnto_eq_of_mem_left,← V.inner_map_map x.val (V⁻¹ y.val),
    ← rot_mul, mul_inv_cancel, rot_one]

lemma restricted_le (Q : Submodule ℝ E) (V : Rot E) (x : Q) :
    ‖restricted Q V x‖ ≤ ‖x‖ :=
  (Q.norm_orthogonalProjectionOnto_apply_le (V x.val)).trans_eq (V.norm_map _)

lemma restricted_lower (Q : Submodule ℝ E) (V : Rot E)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (x : Q) : (1-ε ^ 2)* ‖x‖ ≤ ‖restricted Q V x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  apply le_of_mul_le_mul_right _ hpos
  have h := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property, norm_sub_rev] at h
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h₂
  have hp := norm_split Q (V x.val)
  rw [V.norm_map] at hp
  have h₃ := mul_le_mul_of_nonneg_left (restricted_le Q V x) (norm_nonneg (restricted Q V x))
  change (1-ε ^ 2)*‖x.val‖*‖x.val‖ ≤ ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖
  change ‖Q.orthogonalProjectionOnto (V x.val)‖*‖Q.orthogonalProjectionOnto (V x.val)‖ ≤
    ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖ at h₃
  linarith only [hp, h₂, h₃]

lemma upward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε ^ 2 * ‖x‖) (x : Q) :
    ‖(R x).val - V x.val‖ ≤ (ε ^ 2 + ε)* ‖x‖ := by
  have hs := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property] at hs
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q.starProjection (V x.val)) _).trans
    (add_le_add (hr x) hs)

lemma downward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε ^ 2 * ‖x‖) (x : E) :
    ‖R (Q.orthogonalProjectionOnto x) - Q.orthogonalProjectionOnto (V x)‖ ≤
      (ε ^ 2 + ε)* ‖x‖ := by
  let y := Q.orthogonalProjectionOnto x
  have h := Q.norm_orthogonalProjectionOnto_apply_le (Q.starProjection (V x) - V (Q.starProjection
    x))
  have he : Q.orthogonalProjectionOnto (Q.starProjection (V x)) = Q.orthogonalProjectionOnto (V x)
    :=
    Q.orthogonalProjectionOnto_mem_subspace_eq_self (Q.orthogonalProjectionOnto (V x))
  have hs := h.trans (hc x)
  rw [map_sub, he, norm_sub_rev] at hs
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (restricted Q V y) _).trans (add_le_add ?_ hs)
  exact (hr _).trans (mul_le_mul_of_nonneg_left (Q.norm_orthogonalProjectionOnto_apply_le x)
    (sq_nonneg _))

theorem make_cut (A : Action J E) (Q : Submodule ℝ E)
    (he : 0 ≤ ε) (he' : ε < 1) (hd : 2 * ε ≤ δ)
    (hc : ∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
      ε * ‖x‖) :
    ∃ B : Action J Q, Cut A Q B δ := by
  have hl := mul_le_of_le_one_right he he'.le
  have hq : ε ^ 2 < 1 := by linarith only [he', hl]
  have hδ : ε ≤ δ := by linarith only [he, hd]
  have hs : ε ^ 2 + ε ≤ δ := by linarith only [hl, hd]
  choose R hR hB using fun a => exists_factor (restricted Q (A.letter a))
    (sq_nonneg ε) hq (restricted_lower _ _ (hc a)) (restricted_le _ _)
  have inv (a : J) : R (A.rev a) = (R a)⁻¹ := by
    have hr := hR (A.rev a)
    rw [A.undo] at hr
    exact transpose (transpose_restricted Q (A.letter a)) (hR a) hr
  let B : Action J Q := ⟨R, fun a => Q.orthogonalProjectionOnto (A.step a), A.rev, inv⟩
  refine ⟨B, he.trans hδ, fun _ => rfl,?_,?_,?_⟩
  · intro a x
    exact (downward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (upward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (hB a x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hδ _) (norm_nonneg _))

end Polar
end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Energy lost on the orthogonal complement

Put z = c − Q c. On the complement the affine steps are close to
z − V z. Expanding the square about z makes the linear term the
original drift, which is already small. No symmetry of the letter
law is used.
-/
namespace Hexagon
open RotationWord Finset Module Real
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The remainder given by `c - Q.starProjection c`. -/
def remainder (Q : Submodule ℝ E) (c : E) := c - Q.starProjection c

lemma remainder_norm (Q : Submodule ℝ E) (c : E) : ‖remainder Q c‖ ≤ ‖c‖ := by
  unfold remainder
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (norm_split Q c).symm.le

lemma remainder_inner (Q : Submodule ℝ E) (c v : E) :
    ⟪remainder Q c, remainder Q v⟫ = ⟪remainder Q c, v⟫ := by
  have hz : Q.starProjection (remainder Q c) = 0 := by
    rw [remainder, map_sub, Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem c),
      sub_self]
  change ⟪remainder Q c, v-Q.starProjection v⟫ = _
  rw [inner_sub_right,← Q.inner_starProjection_left_eq_right, hz, inner_zero_left, sub_zero]

lemma affine_remainder (Q : Submodule ℝ E) (c v : E) (V : Rot E)
    {ε δ : ℝ}
    (hc : ‖Q.starProjection (V c) - V (Q.starProjection c)‖ ≤ ε)
    (hv : ‖remainder Q (v + V c - c)‖ ≤ δ) :
    ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + (δ + ε) := by
  have he : remainder Q v - remainder Q c =
      -(V (remainder Q c)) + (remainder Q (v + V c-c) +
        (Q.starProjection (V c)-V (Q.starProjection c))) := by
    simp only [remainder, map_add, map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add hv hc)))
  rw [norm_neg, V.norm_map]

theorem one_energy (Q : Submodule ℝ E) (c v : E) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M)
    (hv : ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    ‖v‖^2 ≤ ‖Q.orthogonalProjectionOnto v‖^2 + 2 * ⟪remainder Q c, v⟫ + (2 * M * δ + δ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [norm_sub_rev, norm_sub_sq_real, remainder_inner] at h
  have hm := mul_le_mul_of_nonneg_right ((remainder_norm Q c).trans hc) hδ
  have hs : ‖v‖^2 = ‖Q.orthogonalProjectionOnto v‖^2 + ‖remainder Q v‖^2 := norm_split Q v
  linarith only [hs, h, hm]

variable [Fintype J]

theorem mean_energy (Q : Submodule ℝ E) (c : E) (v : J → E) (w : J → ℝ)
    {δ M μ : ℝ} (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ‖∑ i, w i • v i‖ ≤ μ)
    (hv : ∀ i, ‖remainder Q (v i) - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    (∑ i, w i * ‖v i‖^2) ≤ (∑ i, w i * ‖Q.orthogonalProjectionOnto (v i)‖^2) +
      (2 * M * μ + 2 * M * δ + δ ^ 2) := by
  have he (i : J) : w i * ‖v i‖^2 ≤ w i * ‖Q.orthogonalProjectionOnto (v i)‖^2 +
      2 * ⟪remainder Q c, w i • v i⟫ + w i * (2 * M * δ + δ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (one_energy Q c (v i) hδ hc (hv i)) (hw i)).trans_eq ?_
    rw [real_inner_smul_right]
    ring
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib, sum_add_distrib,← mul_sum,← inner_sum,← sum_mul, ht, one_mul] at h
  have ha := (le_abs_self ⟪remainder Q c,∑ i, w i • v i⟫).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((remainder_norm Q c).trans hc) hm (norm_nonneg _) ((norm_nonneg _).trans hc)))
  linarith only [h, ha]

end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Passing to a smaller subspace, with no change of alphabet -/
namespace Hexagon
open RotationWord Module Real Finset
open scoped RealInnerProductSpace
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {U : Submodule ℝ E}
    {B : Action J U} {w : J → ℝ} {n P d : ℕ} {u h : ℝ}

omit [Fintype J] in
theorem Cut.rotation_bound {δ q : ℝ} (c : Cut A U B δ)
    (v : List J) (hq : gap (A.rot v) 1 ≤ q) :
    gap (B.rot v) 1 ≤ (v.length : ℝ) ^ 2 * δ ^ 2 + q := by
  have hq' := (gap_nonneg _ _).trans hq
  refine gap_le (by positivity) fun x => ?_
  rw [rot_one, add_mul]
  have ha := dist_triangle (B.rot v x) (U.orthogonalProjectionOnto (A.rot v x.val)) x
  simp only [dist_eq_norm] at ha
  refine ha.trans (add_le_add (c.projected_word v x) ?_)
  have hb := (U.norm_orthogonalProjectionOnto_apply_le (A.rot v x.val - x.val)).trans
    ((apply_gap (A.rot v) 1 x.val).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
  rw [map_sub, U.orthogonalProjectionOnto_mem_subspace_eq_self x] at hb
  exact hb

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Graph and word forms of the improved bound -/
namespace Hexagon
open Real Diameter WordBall Equiv
open scoped Pointwise

/-- The existence condition on graph bound used in the hexagon argument. -/
def GraphBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * log n * log (2 + log (log n)))

/-- The existence condition on word bound used in the hexagon argument. -/
def WordBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Perm (Fin n)),
        Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
      ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Perm (Fin n)),
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length : ℝ) ≤ exp (C * log n * log (2 + log (log n))) ∧ w.prod = g

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Conditional diameter theorem for the Hexagon extension -/
namespace Hexagon
open Equiv Real SimpleGraph

/-- The existence condition on symmetric graph bound used in the hexagon argument. -/
def SymmetricGraphBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ →
      (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤
        exp (C * log n * log (2 + log (log n)))

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

-- HexSlice.lean
section

/-! # A geometric sufficient condition for the remaining rank drop -/
namespace Hexagon
open RotationWord Module Real

/-- It suffices to find a proper compression with small energy loss.
All bounds on words in the smaller law follow from the letter estimates. -/
def Slice : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n ^ 100000000000 → u = (n : ℝ) ^ 1000000000 →
    1 ≤ d → 1 / log n ≤ h → (d : ℝ) ≤ 2 / h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Cut A U B (1 / (P : ℝ) ^ 1200) ∧
        (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h / 10

end Hexagon

end

end BabaiDiameter

namespace BabaiDiameter

/-! # The geometric statement implies the bounded-order alternative

Only the conjugate averages remain in the geometric input. The choice
of the shorter period, polar compression, the energy estimate and
preservation of all the bounds for the next rank are internal.
-/
namespace Hexagon
open RotationWord Real Module
variable {n P : ℕ} {x h : ℝ}

theorem polar_prices (hp : 100 ≤ x) :
    1 / x ^ 1202 < 1 ∧ 2 * (1 / x ^ 1202) ≤ 1 / x ^ 1200 ∧
    1 / x ^ 1202 * x ^ 10 ≤ 1 / x ^ 16 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  refine ⟨(div_lt_one (by positivity : 0 < x ^ 1202)).mpr
    ((by linarith only [hp] : 1 < x).trans_le (le_self_pow₀ h₁ (by decide))),?_,?_⟩
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h₂ : 2 ≤ x ^ 2 := le_trans (by linarith only [hp] : 2 ≤ x) (le_self_pow₀ h₁ (by decide))
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by rw [← pow_add])
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)

theorem energy_price (hp : 100 ≤ x) (hh : 1 / x ≤ h) :
    2 * x ^ 10 * (1 / x ^ 16) + 2 * x ^ 10 * (1 / x ^ 16 + 1 / x ^ 16) + (1 / x ^ 16 + 1 / x ^ 16)
      ^ 2 ≤ h / 10 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  have hb : 1 / x ^ 16 ≤ x ^ 10 := ((div_le_one (by positivity : 0 < x ^ 16)).mpr
    (one_le_pow₀ h₁)).trans (one_le_pow₀ h₁)
  have he : 10 * x ^ 10 * (1 / x ^ 16) ≤ 1 / x / 10 := by
    rw [← mul_div_assoc, mul_one, show 1 / x / 10 = 1 / (x * 10) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have ht := hp.trans (le_self_pow₀ h₁ (by decide : 5 ≠ 0))
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x ^ 11)]
  linarith only [he, hh, mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1 / x ^ 16)]

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

/-! # Reduction to the growth estimates

Both order alternatives are unconditional. The only input to the
first theorem is the growth assertion at a single large constant.
The second theorem splits this into estimates on ordered tuples.
-/
namespace Hexagon
open Real Induct Start

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

-- HexPrefixNine.lean
section

/-! # Lemma 9 from a two-point witness and the actual word ball -/
namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five Hexagon
  Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

lemma out_image {c : Perm V} (hf : fixes P c) :
    (outside P).image c = outside P :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => maps_out hf h)
    (card_image_of_injective _ c.injective).symm.le

lemma translate_weight (hn : 1 < (Fintype.card V : ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hα : 0 < α) (hN : 0 < ((outside P).card : ℝ))
    (H : 2 * α * log (Fintype.card V) * (outside P).card < meanLoss (ballLaw S R) P) :
    ∃ C : Finset (Perm V), C ⊆ fixball S (2 * R) P ∧
      α * (ball S R).card ≤ (imagesOf S R P).card * (C.card : ℝ) ∧
      ∃ u : V → V → ℝ, Weights P C u α := by
  let p := ballLaw S R
  let A := (ball S R).filter (fun g => α * (outside P).card ≤ grade p P g)
  obtain ⟨b, hb, F, hF, hP, hM⟩ := class_pick A (filter_subset _ _)
    (large_grade hn hα.le hN H) P hα
  have hb' := (mem_filter.mp hb).1
  have hbp : p.w b ≠ 0 := by
    have hf : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b, hb'⟩)
    simp only [p, ballLaw, hb',↓reduceIte]
    exact inv_ne_zero hf.ne'
  let C := F.image (fun g => b⁻¹ * g)
  let u (x y : V) := logWeight p P b x (b y)
  have agreeF (g : Perm V) (hg : g ∈ F) : same (points P) b g := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact congrArg (fun X : Tuple V i => X j) (hP g hg).symm
  have hC : C ⊆ fixball S (2 * R) P := by
    intro c hc
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hc
    refine mem_fixball.mpr ⟨quotient_mem hs (mem_filter.mp (hF hg)).1 hb', fun j => ?_⟩
    change b.symm (g (P j)) = P j
    rw [← agreeF g hg (P j) (mem_image_of_mem _ (mem_univ _)), b.symm_apply_apply]
  refine ⟨C, hC,?_, u, fun x y => (weight_range hn p P b x (b y)).1,
    fun x y => (weight_range hn p P b x (b y)).2,?_,?_⟩
  · unfold C
    rw [card_image_of_injective _ (mul_right_injective b⁻¹)]
    exact hM
  · intro x
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (exp_pos _).le)).trans ?_
    exact (Equiv.sum_comp b (fun y => exp (log (Fintype.card V) *
      logWeight p P b x y))).trans_le (weight_sum hn p P b x)
  · intro c hc
    have hf := (mem_fixball.mp (hC hc)).2
    have hem : (∑ v ∈ outside P, u (c⁻¹ v) v) =
        ∑ x ∈ outside P, u (c⁻¹ (c x)) (c x) := by
      refine Eq.trans (b := ∑ v ∈ (outside P).image c, u (c⁻¹ v) v) (by rw [out_image hf]) ?_
      rw [sum_image (fun _ _ _ _ h => c.injective h)]
    rw [hem]
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hc
    have hw : logWeight p P b = logWeight p P g := by
      funext x y
      unfold logWeight row
      rw [fresh_eq hbp (agreeF g hg)]
    refine (mem_filter.mp (hF hg)).2.trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    change logWeight p P g x (g x) = logWeight p P b ((b⁻¹ * g)⁻¹ ((b⁻¹ * g) x)) (b ((b⁻¹ * g) x))
    rw [hw, show (b⁻¹ * g)⁻¹ ((b⁻¹ * g) x) = x from (b⁻¹ * g).symm_apply_apply x,
      ← Perm.mul_apply, mul_inv_cancel_left]

theorem count_translate (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :
    (imagesOf S R P).card * (fixball S (8 * R) P).card ≤ (ball S (9 * R)).card := by
  let Y := imagesOf S R P
  let B := fixball S (8 * R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S R, onTuple i g P = y.val := mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥B → ↥(ball S (9 * R)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : R + 8 * R ≤ 9 * R)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥B) : onTuple i (f a).val P = a.1.val := by
    change onTuple i (g a.1 * a.2.val) P = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y, a⟩ ⟨z, b⟩ e
    have hyz : y = z := Subtype.ext ((hf (y, a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) e).trans (hf (z, b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val e
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

theorem lemma_nine (W : Witness S R P)
    (hn : 1 < (Fintype.card V : ℝ))
    (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 100000 ≤ log (log (Fintype.card V)))
    (ht : Middle.target (Fintype.card V) ≤ T) (he : η = (log T / log (Fintype.card V)) / 100000000)
    (hT : T = exponent S R)
    (hi : (i : ℝ) ≤ (1 - η / 4) * T) (hX : Fintype.card V + 12 ≤ 3 * (outside P).card)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12 * R))
    (hv : ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + growth * η)) :
    meanLoss (ballLaw S R) P ≤
      2 * price η T i * log (Fintype.card V) * (outside P).card := by
  let α := price η T i
  let b := rounds α
  have hN : 0 < ((outside P).card : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hα, _, hal, hb, hba, hb', hg⟩ := trials_scale hL ha ht he hi (show α = _ from rfl)
    (show b = _ from rfl)
  have hαN : 20 ≤ α * (outside P).card := by
    have hX' : (Fintype.card V : ℝ) + 12 ≤ 3 * (outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le, hal, hα]
  by_contra! H
  obtain ⟨C, hc, hcl, u, hu⟩ := translate_weight hn hs hα hN H
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem S r⟩)
  have hC : 0 < (C.card : ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8 * R) P).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1, mem_fixball.mpr ⟨WordBall.one_mem _ _, fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T * log (Fintype.card V) := by
    rw [hT, exponent, div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i * log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9 * R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)

end
end HexPrefix

namespace HexPrefix
open Real Finset Equiv Law LowDegree _root_.BabaiDiameter.Complement WordBall Eleven Five Hexagon
  Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

open Induct

/-- The scene data used by `HexPrefix`, carrying `H`, `hR`, `ht`, `he`, `hT`. -/
structure Scene (S : Finset (Perm V)) (R : ℕ) (η T : ℝ) : Prop where
  H : Frame S
  hR : 1 ≤ R
  ht : Middle.target (Fintype.card V) ≤ T
  he : η = (log T / log (Fintype.card V)) / 100000000
  hT : T = exponent S R
  small : ¬ Small S (12 * R)
  hv : ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + growth * η)
  law : ∀ i : ℕ, (i : ℝ) ≤ (1-η / 4) * T → Anchor.law S R i

variable (H : Scene S R η T) (hi : (i : ℝ) ≤ (1 - η / 4) * T)

include H in
lemma Scene.hn : 1 < (Fintype.card V : ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)

include H in
lemma Scene.hη : 0 < η := by
  have h := large_scale H.H.large H.H.logs H.ht H.he
  exact pos_of_mul_pos_left (by linarith only [h] :
    0 < η * log (Fintype.card V)) H.H.pos.le

include H hi in
lemma Scene.space : Fintype.card V + 12 ≤ 3 * (Fintype.card V-i) ∧
    i ≤ Fintype.card V ∧ Fintype.card V + 3 ≤ 3 * (Fintype.card V-i-1) := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have ht : 0 < T := (exp_pos _).trans_le H.ht
  have hh : (i : ℝ) ≤ T := by linarith only [hi, mul_pos H.hη ht]
  rw [H.hT] at hh
  have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
  omega

lemma loss_trivial (hn : 1 < (Fintype.card V : ℝ)) (p : Prob V) (Y : Tuple V i) :
    meanLoss p Y ≤ log (Fintype.card V) * (Fintype.card V-i : ℕ) := by
  have h (x : V) (_ : x ∈ outside Y) :
      p.E (fun g => loss (Fintype.card V) (row p (points Y) g x)) ≤ log (Fintype.card V) :=
    (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (loss_le hn (row_nn p (points Y) g x) (row_one p (points Y) g x)) (p.nonneg g)).trans_eq
      (p.E_const _)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, nsmul_eq_mul,← Fintype.card_coe, Complement.card, mul_comm]

include H hi in
theorem Scene.mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3 * price η T i * log (Fintype.card V) * (Fintype.card V-i : ℕ) := by
  let N := ((Fintype.card V-i : ℕ) : ℝ)
  let L := log (Fintype.card V)
  let c := price η T i
  let p := ballLaw S R
  obtain ⟨hX, hkn, _⟩ := H.space hi
  obtain ⟨G, hG, hgood⟩ := H.law i hi
  obtain ⟨hc, _, hbig, _⟩ := trials_scale H.H.large H.H.logs H.ht H.he hi (show c = _ from rfl)
    (show rounds c = _ from rfl)
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2 * c * L * N + (if P ∈ B then L * N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe, Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact lemma_nine W H.hn H.H.large H.H.logs H.ht H.he H.hT hi
        (by rw [he]; exact hX) H.H.symm H.small H.hv
  have hb : (B.card : ℝ) ≤ c * size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he, hbig, mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le, hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul]
  change size V i * (2 * c * L * N) + (B.card : ℝ) * (L * N) ≤ size V i * (3 * c * L * N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]

include H in
theorem Scene.input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val : ℝ) ≤ (1 - η / 4) * T) : Input (ballLaw S R) j (rate η T j.val) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  obtain ⟨hc, _, _⟩ := trials_scale H.H.large H.H.logs H.ht H.he hj
    (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
  have he : av (fun X => f (first X j) (X j)) ≤ rate η T j.val * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    unfold price at *
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f, points, first_set] at h
  exact h

end
end HexPrefix

end

-- HexPrefixUniform.lean
section

/-! # The two entries after uniform relabelling -/
namespace HexPrefix
open Real Equiv LowDegree Finset Law _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}
    {Y : Finset V} (D : Extend V) (μ : Prob V)

omit [Fintype V] in
lemma swap_fixed {a b : V} (ha : a ∉ Y) (hb : b ∉ Y) : Y.image (swap a b) = Y := by
  refine Eq.trans (b := Y.image id) (image_congr fun y hy => ?_) image_id
  exact swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))

lemma avgG_nn (Y : Finset V) (x z : V) : 0 ≤ avgRel D (Prob.unif V) (G μ) Y x z :=
  sum_nonneg fun h _ => mul_nonneg ((Prob.unif V).nonneg h)
    (sum_nonneg fun _ _ => mul_nonneg (D.nn _ _) (G_nn _ _ _ _))

lemma avgG_row (Y : Finset V) (x : V) : ∑ z, avgRel D (Prob.unif V) (G μ) Y x z = 1 := by
  simp only [avgRel, Prob.E, mul_sum]
  rw [sum_comm]
  refine Eq.trans (b := ∑ h, (Prob.unif V).w h * 1) ?_ (Prob.E_const _ _)
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  have he (q : Finset V) : (∑ z, G μ q (h x) (h z)) = 1 :=
    (Equiv.sum_comp h (G μ q (h x))).trans (G_one _ _ _)
  simp only [← mul_sum, he, mul_one, D.one]

theorem uniform_G (hY : Y.card = i)
    (hn : Fintype.card V ≤ 3 * (Fintype.card V - i - 1)) {x z : V} (hne : x ≠ z)
    (hx : x ∉ Y) (hz : z ∉ Y) :
    (Fintype.card V : ℝ) * avgRel D (Prob.unif V) (G μ) Y x z ≤ 3 := by
  let f := avgRel D (Prob.unif V) (G μ) Y x
  let U := Yᶜ.erase x
  have he (r : V) (hr : r ∈ U) : f r = f z := by
    have hh := avg_swap D (G μ) (x:=x) (z:=z) (swap z r)
      (swap_fixed hz (mem_compl.mp (mem_erase.mp hr).2))
    rw [swap_apply_left, swap_apply_of_ne_of_ne hne (mem_erase.mp hr).1.symm] at hh
    exact hh
  have hu : (U.card : ℝ) * f z ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_congr rfl fun r hr => (he r hr).symm).le.trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun y _ _ => avgG_nn D μ Y x y)).trans_eq (avgG_row D μ Y x)
  have hc : U.card = Fintype.card V-i-1 := by
    unfold U
    rw [card_erase_of_mem (mem_compl.mpr hx), card_compl, hY]
  have h₁ : (Fintype.card V : ℝ) ≤ 3 * U.card := by rw [hc]; exact_mod_cast hn
  have h₂ : 0 ≤ f z := avgG_nn _ _ _ _ _
  change _ * f z ≤ 3
  linarith only [hu, mul_le_mul_of_nonneg_right h₁ h₂]

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)

omit [Fintype V] in
lemma any_points (q : Finset V) (hq : q.card = m) :
    ∃ P : Tuple V m, points P = q := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥q = m by rwa [Fintype.card_coe])).symm
  let P : Tuple V m := ⟨fun x => (e x).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨P,?_⟩
  ext x
  rw [points, mem_image]
  constructor
  · rintro ⟨u, _, rfl⟩
    exact (e u).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

lemma average_set (q : Finset V) (hq : q.card = m) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => f (q.image g)) =
      av (fun P : Tuple V m => f (points P)) := by
  obtain ⟨P, rfl⟩ := any_points q hq
  rw [← av_unif P]
  apply congr_E
  intro g _
  rw [points, image_image]
  rfl

lemma fill_average (hY : Y.card = i) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => ∑ q, (fill V hi hm).d (Y.image g) q * f q) =
      av (fun P : Tuple V m => f (points P)) := by
  simp_rw [fill_samples hi hm Y _ f]
  let A := av (fun P : Tuple V m => f (points P))
  let D := fill V hi hm
  calc
    _ = ∑ q, D.d Y q * (Prob.unif V).E (fun g => f (q.image g)) := by
      simp only [Prob.E, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ = ∑ q, D.d Y q * A := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : D.d Y q = 0
      · rw [hq, zero_mul, zero_mul]
      exact congrArg (D.d Y q * ·) (average_set q (fill_card hi hm hY hq) f)
    _ = _ := by rw [← sum_mul, D.one, one_mul]

/-- The sum over `x ∈ qᶜ` of `μ.E (fun g => loss (Fintype.card V) (row μ q g x))`. -/
def traceLoss (μ : Prob V) (q : Finset V) :=
  ∑ x ∈ qᶜ, μ.E (fun g => loss (Fintype.card V) (row μ q g x))

lemma sumJ (hn : 1 < (Fintype.card V : ℝ)) (hY : Y.card = i)
    {q : Finset V} (h : Perm V) (hq : (fill V hi hm).d (Y.image h) q ≠ 0) :
    (∑ x ∈ Yᶜ, J μ q (h x) (h x)) * log (Fintype.card V) ≤
      traceLoss μ q + ((m-i : ℕ) : ℝ) * log (Fintype.card V) := by
  have ht : (Y.image h).card = i := by rw [card_image_of_injective _ h.injective, hY]
  have hs := (fill V hi hm).sub _ _ hq
  have hc : (q \ Y.image h).card = m-i := by
    rw [card_sdiff_of_subset hs, ht, fill_card hi hm ht hq]
  have he : (Yᶜ.image h) = qᶜ ∪ (q \ Y.image h) := by
    ext z
    obtain ⟨x, rfl⟩ := h.surjective z
    have hx : h x ∈ Y.image h ↔ x ∈ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u, hu, e⟩ => h.injective e ▸ hu, fun u => ⟨x, u, rfl⟩⟩
    have ht' : h x ∈ Yᶜ.image h ↔ x ∉ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u, hu, e⟩ => h.injective e ▸ mem_compl.mp hu,
        fun u => ⟨x, mem_compl.mpr u, rfl⟩⟩
    have hh : x ∈ Y → h x ∈ q := fun u => hs (hx.mpr u)
    rw [ht', mem_union, mem_compl, mem_sdiff, hx]
    tauto
  have hd : Disjoint qᶜ (q \ Y.image h) :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_sdiff.mp hy).1
  have hid : (∑ x ∈ Yᶜ, J μ q (h x) (h x)) =
      ∑ x ∈ qᶜ ∪ (q \ Y.image h), J μ q x x := by
    rw [← he, sum_image]
    exact fun _ _ _ _ e => h.injective e
  rw [hid, sum_union hd, add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [J, Prob.E,← mul_div_assoc,← sum_div, div_mul_cancel₀ _ (log_pos hn).ne', traceLoss]
  · apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    exact (sum_le_sum (s := q \ Y.image h) fun x _ => J_le μ hn q x x).trans_eq
      (by rw [sum_const, nsmul_eq_mul, mul_one, hc])

theorem uniform_J (hn : 1 < (Fintype.card V : ℝ)) (hY : Y.card = i) {x : V} (hx : x ∉ Y) :
    ((Fintype.card V-i : ℕ) : ℝ) * avgRel (fill V hi hm) (Prob.unif V) (J μ) Y x x *
      log (Fintype.card V) ≤ av (fun P : Tuple V m => meanLoss μ P) +
      ((m-i : ℕ) : ℝ) * log (Fintype.card V) := by
  let d := fill V hi hm
  let p := Prob.unif V
  let L := log (Fintype.card V)
  let A := traceLoss μ
  let b := ((m-i : ℕ) : ℝ) * L
  have he : (Yᶜ.card : ℝ) * avgRel d p (J μ) Y x x =
      ∑ z ∈ Yᶜ, avgRel d p (J μ) Y z z := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have hu := avg_swap d (J μ) (x:=x) (z:=x) (swap x z) (swap_fixed hx (mem_compl.mp hz))
    rw [swap_apply_left] at hu
    exact hu.symm
  rw [card_compl, hY] at he
  rw [he]
  have hf : av (fun P : Tuple V m => meanLoss μ P) = p.E
      (fun h => ∑ q, d.d (Y.image h) q * A q) := (fill_average hi hm hY A).symm
  rw [hf]
  calc
    _ = p.E (fun h => ∑ q, d.d (Y.image h) q * ((∑ z ∈ Yᶜ, J μ q (h z) (h z)) * L)) := by
      simp only [avgRel, Prob.E, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => by unfold L; ring
    _ ≤ p.E (fun h => ∑ q, d.d (Y.image h) q * (A q + b)) := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (p.nonneg h)
      by_cases hq : d.d (Y.image h) q = 0
      · simp [hq]
      exact mul_le_mul_of_nonneg_left (sumJ μ hi hm hn hY h hq) (d.nn _ _)
    _ = _ := by
      simp only [Prob.E, mul_add, sum_add_distrib,← sum_mul, d.one, one_mul, p.total]
      rfl

end
end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

/-! # The extension length and the two error allowances

Taking an extra ceiling of T/L is sufficient for a single suffix
point. The ratio (T−m)/(T−i) stays above one half throughout.
-/
namespace HexPrefix
open Real Hexagon Hexagon.Induct Hexagon.Anchor
noncomputable section
variable {n m i : ℕ} {η T L : ℝ}

theorem window (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L / log L) ≤ T) (hn : T ≤ n)
    (he : η = (log T / L) / 100000000)
    (hi : (i : ℝ) ≤ (1 - η) * T) (hm : m = i + ⌈T / L⌉₊) :
    i ≤ m ∧ m ≤ n ∧ 0 < (m : ℝ) ∧ (m : ℝ) ≤ 10 ^ 9 * L * ((m-i : ℕ) : ℝ) ∧
    (m : ℝ) ≤ (1-η / 4) * T ∧ price η T m ≤ 2 * price η T i ∧
    ((m-i : ℕ) : ℝ) * L ≤ 2 * (n : ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hT := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η * L) hl.le
  have h₁ : L ≤ T :=
    (by simpa using (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 1 ≤ 4)).trans (Last.threshold hL ht).2)
  have hi' : i ≤ m := by omega
  have h₂ : T ≤ ((m : ℝ)-i) * L := by
    rw [hm, Nat.cast_add, add_sub_cancel_left]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h₃ : ((m : ℝ)-i) * L ≤ 2 * T := by
    rw [hm, Nat.cast_add, add_sub_cancel_left]
    have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ T / L)) hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hu
    linarith only [hu, h₁]
  have h₄ : 2 * ((m : ℝ)-i) ≤ η * T := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [h₃, mul_le_mul_of_nonneg_right hη hT.le, hT]
  have h₅ : (m : ℝ) ≤ (1-η / 4) * T := by linarith only [h₄, hi, mul_pos hηp hT]
  have h₆ : (m : ℝ) < T := by linarith only [h₅, mul_pos hηp hT]
  have h₇ : (i : ℝ) < T := by linarith only [hi, mul_pos hηp hT]
  refine ⟨hi', Nat.cast_le.mp (h₆.le.trans hn),?_,?_, h₅,?_,?_⟩
  · have hp := pos_of_mul_pos_left (hT.trans_le h₂) hl.le
    linarith only [hp, Nat.cast_nonneg (α:=ℝ) i]
  · rw [Nat.cast_sub hi']
    linarith only [h₂, h₆, hT]
  · have h₈ : 0 < T-i := sub_pos.mpr h₇
    have h₉ : 0 < T-m := sub_pos.mpr h₆
    unfold price rate
    field_simp
    linarith only [hi, h₄]
  · rw [Nat.cast_sub hi']
    linarith only [h₃, hn]

theorem tiny (hn : 1 < (n : ℝ)) (hL : 100000000 ≤ log n) :
    error n * ((n : ℝ) * (log n + 1)) ≤ 1 ∧ (n : ℝ) * error n ^ 2 ≤ 1 ∧ error n ^ 2 * log n ≤ 1 :=
      by
  have h := zero_lt_one.trans hn
  have he : ((n : ℝ) ^ 2) * error n ≤ 1 := by
    rw [error,← exp_log h, log_exp,← exp_natCast_mul,← exp_add, exp_le_one_iff, Nat.cast_ofNat]
    nlinarith only [hL]
  have hl := log_le_sub_one_of_pos h
  have he0 : 0 < error n := exp_pos _
  have hu : error n ≤ 1 := by
    rw [error, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hh : (n : ℝ) * error n ^ 2 ≤ 1 := by
    have h₂ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn]
    exact (mul_le_mul h₂ (by nlinarith only [he0, hu] : error n ^ 2 ≤ error n)
      (sq_nonneg _) (sq_nonneg _)).trans he
  refine ⟨?_, hh,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hl] : log n + 1 ≤ n) h.le
    linarith only [mul_le_mul_of_nonneg_left h₂ he0.le, he]
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (error n)), hh, sq_nonneg (error n)]

theorem row_budget {U W : ℝ} (hn : 1 < (n : ℝ)) (hL : 100000000 ≤ log n)
    (hi : i ≤ m) (hd : n ≤ 3 * (n - i))
    (hc : 1000000 ≤ price η T i * log n) (he : price η T m ≤ 2 * price η T i)
    (hgap : ((m - i : ℕ) : ℝ) * log n ≤ 2 * n)
    (hu : ((n - i : ℕ) : ℝ) * U * log n ≤ 3 * price η T m * log n * (n - m : ℕ) +
      ((m - i : ℕ) : ℝ) * log n) (hw : |W - U| ≤ error n ^ 2) :
    W ≤ rate η T i := by
  let N := ((n-i : ℕ) : ℝ)
  let M := ((n-m : ℕ) : ℝ)
  have hn' : (n : ℝ) ≤ 3 * N := by unfold N; exact_mod_cast hd
  have hN : 0 < N := by linarith only [hn', hn]
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hs : M ≤ N := Nat.cast_le.mpr (Nat.sub_le_sub_left hi n)
  have hl := log_pos hn
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (mul_pos hN hl).le
  have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).2.2 hN.le
  have h₃ := mul_le_mul_of_nonneg_right hc hN.le
  have h₄ := mul_le_mul_of_nonneg_right he (mul_nonneg hl.le hM)
  have h₅ := mul_le_mul_of_nonneg_left hs (by linarith only [hc] : 0 ≤ price η T i * log n)
  apply le_of_mul_le_mul_right _ (mul_pos hN hl)
  change N * U * log n ≤ 3 * price η T m * log n * M + _ at hu
  unfold price at *
  linarith only [h₁, h₂, h₃, h₄, h₅, hgap, hu, hn', hN]

end
end HexPrefix

end BabaiDiameter

namespace BabaiDiameter

-- HexPrefixJoin.lean
section

/-! # Charging exceptional prefixes and transferring the two matrices -/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {a : ℝ} {σ μ : Prob V} {D : Extend V}

lemma avg_le_one (D : Extend V) (σ : Prob V) {F : Finset V → V → V → ℝ}
    (h : ∀ q x z, F q x z ≤ 1) (Y : Finset V) (x z : V) :
    avgRel D σ F Y x z ≤ 1 := by
  refine le_trans ?_ (σ.E_const 1).le
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  refine (sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_left (h q (g x) (g z)) (D.nn (Y.image g) q)).trans_eq ?_
  rw [← sum_mul, D.one, one_mul]

/-- The penalty given by `if Y ∈ A.image points then (0 : ℝ) else Fintype.card V`. -/
def penalty (A : Finset (Tuple V i)) (Y : Finset V) :=
  if Y ∈ A.image points then (0 : ℝ) else Fintype.card V

lemma penalty_small (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V : ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card : ℝ) ≤ Anchor.error (Fintype.card V) * size V j.val) :
    ∑ X, penalty A (pre X j) * (log (Fintype.card V) + 1) ≤ size V k := by
  let n := (Fintype.card V : ℝ)
  let c := n * (log n + 1)
  let f (P : Tuple V j.val) := penalty A (points P) * (log n + 1)
  have hh (P : Tuple V j.val) : f P ≤ if P ∈ univ \ A then c else 0 := by
    by_cases h : P ∈ A
    · have hp := mem_image_of_mem points h
      simp only [f, penalty, hp,↓reduceIte, zero_mul]
      simp [h]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    simp only [f, penalty, h, mem_sdiff, mem_univ, not_false_eq_true, and_self,↓reduceIte]
    split
    · rw [zero_mul]
      exact hc
    · exact le_rfl
  have hf : av f ≤ 1 := by
    unfold av
    rw [inv_mul_le_iff₀ (size_pos (j.isLt.le.trans hk)), mul_one]
    refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    have h₁ := mul_le_mul_of_nonneg_right hA hc
    have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).1 (size_pos (j.isLt.le.trans hk)).le
    unfold c n at *
    linarith only [h₁, h₂]
  rw [← av_prefix hk j f, av, inv_mul_le_iff₀ (size_pos hk), mul_one] at hf
  simp only [f, n, points, first_set] at hf
  exact hf

/-- The regular data used by `HexPrefix`, carrying `row`, `pair`. -/
structure Regular (D : Extend V) (μ σ : Prob V) (a : ℝ) (P : Tuple V i) : Prop where
  row : ∀ x, x ∉ points P → avgRel D σ (J μ) (points P) x x ≤ a
  pair : ∀ x z, x ≠ z → x ∉ points P → z ∉ points P →
    (Fintype.card V : ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4

theorem from_regular (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V : ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 0 ≤ a)
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card : ℝ) ≤ Anchor.error (Fintype.card V) * size V j.val)
    (hgood : ∀ P ∈ A, Regular D μ σ a P) :
    Nonempty (Estimate μ σ j a) := by
  refine ⟨D, penalty A,?_, penalty_small hk j hn hL A hA,?_,?_⟩
  · intro Y
    unfold penalty
    split <;> positivity
  · intro X x hx
    rw [J_draw D σ μ hn]
    apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    unfold penalty
    split
    · rename_i h
      obtain ⟨P, hP, he⟩ := mem_image.mp h
      rw [← he, add_zero]
      exact (hgood P hP).row x (he.symm ▸ hx)
    exact (avg_le_one D σ (J_le μ hn) _ _ _).trans (hn.le.trans (le_add_of_nonneg_left ha))
  · intro X x z hne hx hz
    rw [G_draw D σ μ]
    unfold penalty
    split
    · rename_i h
      obtain ⟨P, hP, he⟩ := mem_image.mp h
      rw [← he, add_zero]
      exact (hgood P hP).pair x z hne (he.symm ▸ hx) (he.symm ▸ hz)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (avg_le_one D σ (G_le μ) _ _ _)).trans (le_add_of_nonneg_left (by norm_num))

/-- The uniform condition on matches used in the hex prefix argument. -/
def Matches (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)
    (P : Tuple V i) :=
  ∀ x z : V, |avgRel D σ F (points P) x z -
      avgRel D (Prob.unif V) F (points P) x z| ≤ Anchor.error (Fintype.card V) ^ 2

theorem transfer (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hmp : 0 < (m : ℝ)) (hg : (m : ℝ) ≤ 10 ^ 9 * log (Fintype.card V) * ((m - i : ℕ) : ℝ))
    (H : Frame S) (μ σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    ∃ A : Finset (Tuple V i),
      ((univ \ A).card : ℝ) ≤ Anchor.error (Fintype.card V) * size V i ∧
      ∀ P ∈ A, Matches (fill V hi hm) σ (J μ) P ∧ Matches (fill V hi hm) σ (G μ) P := by
  let n := Fintype.card V
  let L := log n
  let D := mark n
  have hn : 1 < (n : ℝ) := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) H.nine_le)
  have hdn : D ≤ n := (mark_bounds H).2.2.1
  have hl : 100000000 ≤ L := H.large
  have hbig := Anchor.long_log H.pos H.logs
  have hs : ((1 : ℕ) : ℝ) ≤ 11 * L := by rw [Nat.cast_one]; linarith only [hl]
  obtain ⟨hsd, hdec⟩ := Anchor.decay hbig hs (show L ^ 4 ≤ (D : ℝ) from Nat.le_ceil _) hmp hg
  obtain ⟨hcost, _⟩ := Anchor.costs (zero_lt_one.trans hn) hbig hs (by positivity) hdec
  let B (d : ℕ) := if d = 0 then fields (J μ) m else fields (G μ) m
  have hb (d : ℕ) (e : Entry V m 1) : |B d e| ≤ 1 := by
    unfold B
    split
    · exact (abs_of_nonneg (J_nn μ hn e.1.val (e.2.1 0) (e.2.2 0))).trans_le (J_le _ hn _ _ _)
    · exact (abs_of_nonneg (G_nn μ e.1.val (e.2.1 0) (e.2.2 0))).trans_le (G_le _ _ _ _)
  obtain ⟨A, hA, h⟩ := Anchor.concentration hi hm hsd hdn σ hinv hmix B hb (Anchor.error n)
    (Anchor.error n ^ 2) (pow_pos (exp_pos _) _) hcost
  refine ⟨A, hA, fun P hp => ⟨?_,?_⟩⟩
  · intro x z
    unfold points
    rw [avg_entry, avg_entry]
    exact h P hp 0 (Nat.zero_le _) (single x) (single z)
  · intro x z
    unfold points
    rw [avg_entry, avg_entry]
    exact h P hp 1 (le_trans (by decide) H.nine_le) (single x) (single z)

end
end HexPrefix

/-! # The two independent words in Proposition 4

The law consists of a uniformly chosen word, one draw from the
retained accurate law and an independent uniform word. Averaging
over an auxiliary restriction is used only in the proof.

For a path through x ending at y put cₓ = pₓ Rₓᵧ and t = ∑ₓ cₓ.
The proof of `mean_product` uses two inequalities for L = log n.

* log⁺(nt) ≤ log⁺(n cₓ) + n(t − cₓ).
* L log⁺(n cₓ) ≤ log⁺(n pₓ) log⁺(n Rₓᵧ).

Multiply by cₓ and sum over paths. The first inequality costs only
the coincidence probability for two distinct inputs. The second
produces the product of the one-point losses from Lemma 9.
Consequently the only two fields to transfer are the normalized
row losses and the full matrix of coincidence probabilities.

For a particular tuple, predict the next image from the final
prefix. The log scores telescope to kL plus the log probability
of the tuple. Conditioning on the two stages
of the word bounds each score by the corresponding loss plus one.
This proves the image count without invoking a theory of entropy.
-/
namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall Eleven Five Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {η T : ℝ} {σ : Prob V}

variable (H : Scene S R η T)

include H in
lemma Scene.space' (hi : (i : ℝ) ≤ (1 - η) * T) : (i : ℝ) ≤ (1-η / 4) * T := by
  have hT : 0 < T := (exp_pos _).trans_le H.ht
  linarith only [hi, mul_pos H.hη hT]

include H in
lemma Scene.upper : T ≤ Fintype.card V := by
  rw [H.hT]
  exact Sixteen.exp_upper S R H.H.nine_le

include H in
lemma Scene.regular (hi : (i : ℝ) ≤ (1 - η) * T) (P : Tuple V i)
    (him : i ≤ m) (hmn : m ≤ Fintype.card V) (hm : (m : ℝ) ≤ (1 - η / 4) * T)
    (hc : price η T m ≤ 2 * price η T i)
    (hg : ((m - i : ℕ) : ℝ) * log (Fintype.card V) ≤ 2 * (Fintype.card V : ℝ))
    (hJ : Matches (fill V him hmn) σ (J (ballLaw S R)) P)
    (hG : Matches (fill V him hmn) σ (G (ballLaw S R)) P) :
    Regular (fill V him hmn) (ballLaw S R) σ (rate η T i) P := by
  let n := Fintype.card V
  let μ := ballLaw S R
  let D := fill V him hmn
  have hY : (points P).card = i := by
    rw [points, card_image_of_injective _ P.injective, card_univ, Fintype.card_fin]
  obtain ⟨h₁, _, h₃⟩ := H.space (H.space' hi)
  constructor
  · intro x hx
    have hu := uniform_J μ him hmn H.hn hY hx
    obtain ⟨_, _, hb, _⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hi)
      (show price η T i = _ from rfl) (show rounds (price η T i) = _ from rfl)
    exact row_budget H.hn H.H.large him (by omega) hb hc hg
      (hu.trans (add_le_add (H.mean hm) le_rfl)) (hJ x x)
  · intro x z hne hx hz
    have hu := uniform_G D μ hY (by omega) hne hx hz
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (hG x z)).2 (Nat.cast_nonneg n)
    have ht := (tiny H.hn H.H.large).2.1
    unfold n at *
    change (Fintype.card V : ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4
    unfold D μ at *
    linarith only [hu, he, ht]

include H in
theorem Scene.estimate (hk : k ≤ Fintype.card V) (j : Fin k) (hj : (j.val : ℝ) ≤ (1 - η) * T)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    Nonempty (Estimate (ballLaw S R) σ j (rate η T j.val)) := by
  let m := j.val + ⌈T / log (Fintype.card V)⌉₊
  obtain ⟨him, hmn, hmp, hgap, hm, hc, hg⟩ := window H.H.large H.H.logs H.ht H.upper H.he hj
    (show m = _ from rfl)
  obtain ⟨A, hA, hh⟩ := transfer him hmn hmp hgap H.H (ballLaw S R) σ hinv hmix
  have ha : 0 ≤ rate η T j.val := by
    obtain ⟨h, _, _⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hj)
      (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
    unfold price at h
    linarith only [h]
  exact from_regular hk j H.hn H.H.large ha A hA fun P hP =>
    H.regular hj P him hmn hm hc hg (hh P hP).1 (hh P hP).2

include H in
theorem Scene.product (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hk : (k : ℝ) ≤ (1 - η) * T) :
    ∃ ν : Prob V, ν.Supported S (3 * R) ∧ Product ν k η T := by
  obtain ⟨σ, hσ, hinv, hmix⟩ := hr
  have hμ : (ballLaw S R).Supported S R := by
    intro g hg
    by_contra h
    simp [ballLaw, h] at hg
  refine of_estimates _ _ hμ hσ fun j => ?_
  have hj : (j.val : ℝ) ≤ (1-η) * T := (Nat.cast_le.mpr j.isLt.le).trans hk
  have hkn := (H.space (H.space' hk)).2.1
  exact ⟨H.input hkn j (H.space' hj), H.estimate hkn j hj hinv hmix⟩

theorem scene (F : Frame S) (hR : 1 ≤ R) (ht : Middle.target (Fintype.card V) ≤ T)
    (he : η = (log T / log (Fintype.card V)) / 100000000) (hT : T = exponent S R)
    (hs : ¬ Small S (12 * R)) (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hv : ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + growth * η)) :
    Scene S R η T := by
  refine ⟨F, hR, ht, he, hT, hs, hv, fun i hi => ?_⟩
  subst T
  rw [he] at hi
  exact Anchor.seven S F R hR ht hr hs i hi

/-- All that remains of the orbit argument here is the implication on
the prefixes already carrying one of the laws of Lemma 7. -/
def OrbitSource : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2 * (Fintype.card V-k) →
      ∀ P : Tuple V k, Anchor.Witness S R P → Last.ShortOrbits S R P

include H in
theorem Scene.many (o : OrbitSource) (hk : (k : ℝ) ≤ (1 - η) * T) : Many S R k := by
  have hp := H.space' hk
  obtain ⟨A, hA, ho⟩ := H.law k hp
  refine ⟨A,?_, fun P hP => ?_⟩
  · have hn : (2 : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) H.H.nine_le)
    have hb := (mul_le_mul_of_nonneg_right hn
      (show 0 ≤ Anchor.error (Fintype.card V) from (exp_pos _).le)).trans
        (small_error (zero_lt_one.trans H.hn) H.H.large)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ A)] at hA
    unfold size
    linarith only [hA, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tuple
      V k)))]
  · obtain ⟨W⟩ := ho P hP
    have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
    have ht : 0 < T := (exp_pos _).trans_le H.ht
    have hh : (k : ℝ) ≤ T := by linarith only [hk, mul_pos H.hη ht]
    rw [H.hT] at hh
    have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
    exact o S H.H R H.hR k (by omega) P W

theorem prefix_of_orbits (o : OrbitSource) : Induct.Prefix growth := by
  apply prefix_of_evidence
  intro V _ _ S n F W hw _ hr R hWR hT hs T η k hv
  have hd : 9 ≤ n := F.nine_le
  have hn : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have ht : Middle.target n ≤ T := by
    rw [rpow_def_of_pos hne, mul_one_div] at hT
    exact hT
  have hr' := hr.mono hWR le_rfl (mark_bounds F).2.2.1
  have H := scene F (hw.trans hWR) ht (show η = _ from rfl) rfl hs hr' hv
  have hu : T ≤ exp (log n) := by rw [exp_log hne]; exact H.upper
  have hk := (parameters F.large F.logs ht hu (show η = _ from rfl) (show k = _ from rfl)).2.2.2.2
  exact ⟨H.product hr' hk, H.many o hk⟩

end
end HexPrefix

end

-- HexPrefixVerified.lean
section

/-! # The prefix required in the final growth argument -/
namespace HexPrefix

theorem growth_pos : 0 < growth := by norm_num [growth]

theorem verified : Hexagon.Induct.Prefix growth :=
  prefix_of_orbits Hexagon.Route.Path.orbits

open Equiv Real WordBall Hexagon Hexagon.Last Hexagon.Induct Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {δ : ℝ}

/-- The final expansion estimate for every admissible starting exponent. -/
theorem proposition_five (h : Frame S) (hw : 1 ≤ W)
    (hr : Sixteen.Ready S W (mark (Fintype.card V)))
    (hd : 1 / log (log (Fintype.card V)) ≤ δ) (hd' : δ ≤ 1 / 2)
    (ht : (Fintype.card V : ℝ) ^ δ ≤ exponent S W) :
    Covers S ⌊(W : ℝ) * exp (cost (coefficient growth) * log (Fintype.card V) * log (1 / δ))⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.nine_le)
  have hp := rpow_le_rpow_of_exponent_le hn hd
  have hm : Middle.target n ≤ exponent S W := by
    have hi := hp.trans ht
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn), mul_one_div] at hi
    exact hi
  have hf := verified S h W hw hm hr
  have hu : PrefixInput S W δ growth := fun R hR hT => hf R hR (hp.trans hT)
  have hh : 1 < log n := by linarith only [show 100000000 ≤ log n from h.large]
  have hδ := (one_div_pos.mpr (log_pos hh)).trans_le hd
  exact of_gain_exp h.symm h.nine h.degree hw (coefficient_pos growth_pos) hδ hd' ht
    (gain_from_counts h hd (counts_of_input h hd hu))

end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

-- HexMatrixGoal.lean
section

/-! # From the matrix estimates to the initial expansion law -/
namespace Hexagon
open Law LowDegree Start Observe Real

/-- The uniform condition on matrices used in the hexagon argument. -/
def Matrices : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (σ ξ ν : Prob V) (E : Finset (Tuple V (r + 3 + 2))) (δ : ℝ),
    Start.Cut σ ξ ν E (δ ^ 10) → RawInput E δ σ ξ ν →
      ∃ (a b : ℝ) (G K : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V),
        MatrixInput ν (density E) a b G K H

theorem separation (hm : Matrices) : Separation ((10 : ℝ) ^ 66) startConstant := by
  intro V _ _ k n L hn hl hll hk hu
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 + 1 := ⟨k-4, by omega⟩
  intro σ ξ ν E cut
  obtain ⟨reg, S, t, h⟩ := Batch.make_set hn hl hll hk hu cut
  rw [tolerance_eq] at cut
  have D := raw_input hn hl hll hk hu rfl reg
  obtain ⟨a, b, G, K, H, hdata⟩ := hm σ ξ ν E _ cut D
  obtain ⟨_, hr, _, hr'⟩ := allowance hn hl hll hk hu
  have hl' : 100000000 ≤ log (Fintype.card V) := hl
  refine relation_atom S hdata D.degree (by linarith only [hl']) (by have := D.room; omega)
    cut.close cut.separate h.h₁ h.θ₀ h.scale h.h₂ h.size h.mean h.low h.high h.labels ?_
  change (((r + 3 + 1 : ℕ) : ℝ)) ≤ 10 ^ 21 * log (Fintype.card V) at hr'
  push_cast at hr'
  linarith only [hr', hl']

end Hexagon

end

end BabaiDiameter

namespace BabaiDiameter

/-! # The improved bound in Mathlib notation

This module imports no part of the proof. Its proposition requires
one constant uniform over generators, over all degrees at least three,
and over the two groups. The word bound is for the alternating group.
-/
namespace HexagonSpecification

/-- The existence condition on claim used in the hexagon specification argument. -/
def claim : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) ∧
      (∀ S : Finset (Equiv.Perm (Fin n)),
        Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
        ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) ∧
          w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))))

end HexagonSpecification

end BabaiDiameter

namespace BabaiDiameter

-- HexImproved.lean
section

/-!
# An improved diameter bound for alternating groups

The three conclusions use a single absolute constant. Both graph
statements refer to the undirected Cayley graph in Mathlib. The word
statement uses arbitrary generators together with their inverses.
-/
namespace Hexagon

theorem matrices : Matrices := by
  intro V _ _ r σ ξ ν E δ cut D
  obtain ⟨a, b, h⟩ := Variance.approximation D cut.expands
  exact ⟨a, b, _, _, _, D.of_approximation h⟩

theorem lemma_two : Start.Separation ((10 : ℝ) ^ 66) Start.startConstant := separation matrices

end Hexagon

end

end BabaiDiameter
