/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxStep1
public import LeanPool.RareDistances.MoricAux

/-!
Lemma 5.1 (Few layers), auxiliary file 4: Steps 2 and 3.

* `no_cross_pair`: two arcs facing each other form a convex polygon, so by the fact of
  Morić and Pritchard two top-`J` edges `x y`, `x' y'` between them cannot have `x'` at least
  `2 J - 1` places after `x` and `y` at least `2 J - 1` places after `y'`;
* `IsArc.not_collinear`: no three points of an arc are collinear.
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

/-! ### The polygon -/

open scoped Classical in
theorem rank_mono {P A : Finset ℂ} (hPA : P ⊆ A) (d : ℝ) : rank P d ≤ rank A d := by
  unfold rank
  refine card_le_card fun δ hδ => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hδ
  obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_distSet.1 h1
  exact mem_filter.2 ⟨mem_distSet.2 ⟨x, hPA hx, y, hPA hy, hne, rfl⟩, h2⟩

open scoped Classical in
theorem cross_cyclic (a b c : ℂ) : cross (b - a) (c - a) = cross (c - b) (a - b) := by
  simp only [cross, Complex.sub_re, Complex.sub_im]
  ring

open scoped Classical in
theorem real_cross_pos {a b c d : ℝ} (ha : 0 < a) (hb : |b| ≤ 1 / 10 * a)
    (hcd : 1 / 10 * |c| < d) : 0 < a * d - b * c := by
  have h1 : |b * c| ≤ 1 / 10 * a * |c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg c)
  have h2 := mul_pos ha (sub_pos.2 hcd)
  have h3 := le_abs_self (b * c)
  linarith

open scoped Classical in
/-- The fact of Morić and Pritchard for a polygon listed as two sequences. -/
theorem mp_idx {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) (m m' : ℕ) (eX eY : ℕ → ℂ)
    (hXA : ∀ k < m, eX k ∈ A) (hYA : ∀ k < m', eY k ∈ A)
    (hXXX : ∀ i j k, i < j → j < k → k < m → 0 < cross (eX j - eX i) (eX k - eX i))
    (hXXY : ∀ i j k, i < j → j < m → k < m' → 0 < cross (eX j - eX i) (eY k - eX i))
    (hXYY : ∀ i j k, i < m → j < k → k < m' → 0 < cross (eY j - eX i) (eY k - eX i))
    (hYYY : ∀ i j k, i < j → j < k → k < m' → 0 < cross (eY j - eY i) (eY k - eY i))
    {a b c d : ℕ} (hab : a + (2 * J - 1) ≤ b) (hb : b < m) (hcd : c + (2 * J - 1) ≤ d)
    (hd : d < m') (h1 : dist (eX a) (eY d) ∈ topSet A J)
    (h2 : dist (eX b) (eY c) ∈ topSet A J) : False := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (m + m') → ℂ,
      ∀ k, v k = if (k : ℕ) < m then eX k else eY (k - m) := ⟨_, fun _ => rfl⟩
  have hpoly : IsConvexPolygon v := by
    intro i j k hij hjk
    have hij' : (i : ℕ) < j := hij
    have hjk' : (j : ℕ) < k := hjk
    have hk := k.isLt
    rw [hv i, hv j, hv k]
    by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> by_cases hk' : (k : ℕ) < m <;>
      simp only [hi, hj, hk', ↓reduceIte]
    · exact hXXX i j k hij' hjk' hk'
    · exact hXXY i j (k - m) hij' hj (by omega)
    · exfalso; omega
    · exact hXYY i (j - m) (k - m) hi (by omega) (by omega)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact hYYY (i - m) (j - m) (k - m) (by omega) (by omega) (by omega)
  have hsub : univ.image v ⊆ A := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    rw [hv k]
    split_ifs with hk
    · exact hXA _ hk
    · exact hYA _ (by have := k.isLt; omega)
  have ha : a < m + m' := by omega
  have hb' : b < m + m' := by omega
  have hc' : m + c < m + m' := by omega
  have hd' : m + d < m + m' := by omega
  have va : v ⟨a, ha⟩ = eX a := by
    rw [hv]
    simp only [show a < m by omega, ↓reduceIte]
  have vb : v ⟨b, hb'⟩ = eX b := by
    rw [hv]
    simp only [hb, ↓reduceIte]
  have vc : v ⟨m + c, hc'⟩ = eY c := by
    rw [hv]
    simp only [show ¬ m + c < m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have vd : v ⟨m + d, hd'⟩ = eY d := by
    rw [hv]
    simp only [show ¬ m + d < m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have r1 : rank (univ.image v) (dist (v ⟨b, hb'⟩) (v ⟨m + c, hc'⟩)) < J := by
    rw [vb, vc]
    exact lt_of_le_of_lt (rank_mono hsub _) (mem_topSet.1 h2).2
  have r2 : rank (univ.image v) (dist (v ⟨a, ha⟩) (v ⟨m + d, hd'⟩)) < J := by
    rw [va, vd]
    exact lt_of_le_of_lt (rank_mono hsub _) (mem_topSet.1 h1).2
  have key := MoricAux.moricPritchard (m + m') v hpoly ⟨a, ha⟩ ⟨b, hb'⟩
    ⟨m + c, hc'⟩ ⟨m + d, hd'⟩ J J
    (Fin.mk_le_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_le_mk.2 (by omega)) hJ hJ
    r1 r2
  simp only at key
  omega

open scoped Classical in
/-- **Steps 2 and 3.** Two top-`J` edges between arcs facing each other cannot be nested
with `2 J - 1` places between their ends on both arcs. -/
theorem no_cross_pair {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ}
    (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) {X Y : Finset ℂ} (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hX : IsArc t X) (hY : IsArc t' Y) (hsep : Sep t t' X Y) {x x' y y' : ℂ} (hx : x ∈ X)
    (hx' : x' ∈ X) (hy : y ∈ Y) (hy' : y' ∈ Y) (h1 : dist x y ∈ topSet A J)
    (h2 : dist x' y' ∈ topSet A J)
    (hxx : pos X (U t) x + (2 * J - 1) ≤ pos X (U t) x')
    (hyy : pos Y (U t') y' + (2 * J - 1) ≤ pos Y (U t') y) : False := by
  have hinjX := hX.U_injOn ht
  have hinjY := hY.U_injOn ht'
  have hexX : ∀ k : ℕ, ∃ z, k < #X → (z ∈ X ∧ pos X (U t) z = k) := by
    intro k
    by_cases hk : k < #X
    · obtain ⟨z, hz, hzk⟩ := exists_pos_eq hinjX hk
      exact ⟨z, fun _ => ⟨hz, hzk⟩⟩
    · exact ⟨0, fun hk' => absurd hk' hk⟩
  have hexY : ∀ k : ℕ, ∃ z, k < #Y → (z ∈ Y ∧ pos Y (U t') z = k) := by
    intro k
    by_cases hk : k < #Y
    · obtain ⟨z, hz, hzk⟩ := exists_pos_eq hinjY hk
      exact ⟨z, fun _ => ⟨hz, hzk⟩⟩
    · exact ⟨0, fun hk' => absurd hk' hk⟩
  choose eX heX using hexX
  choose eY heY using hexY
  have ordX : ∀ i j, i < j → j < #X → U t (eX i) < U t (eX j) := by
    intro i j hij hj
    apply lt_of_pos_lt (X := X)
    rw [(heX i (hij.trans hj)).2, (heX j hj).2]
    exact hij
  have ordY : ∀ i j, i < j → j < #Y → U t' (eY i) < U t' (eY j) := by
    intro i j hij hj
    apply lt_of_pos_lt (X := Y)
    rw [(heY i (hij.trans hj)).2, (heY j hj).2]
    exact hij
  have eqX : ∀ z ∈ X, eX (pos X (U t) z) = z := fun z hz =>
    pos_injOn hinjX (heX _ (pos_lt_card hz)).1 hz (heX _ (pos_lt_card hz)).2
  have eqY : ∀ z ∈ Y, eY (pos Y (U t') z) = z := fun z hz =>
    pos_injOn hinjY (heY _ (pos_lt_card hz)).1 hz (heY _ (pos_lt_card hz)).2
  refine mp_idx hJ #X #Y eX eY (fun k hk => hXA (heX k hk).1) (fun k hk => hYA (heY k hk).1)
    ?_ ?_ ?_ ?_ hxx (pos_lt_card hx') hyy (pos_lt_card hy) ?_ ?_
  · intro i j k hij hjk hk
    rw [cross_UV ht]
    exact hX.conv _ (heX i (by omega)).1 _ (heX j (by omega)).1 _ (heX k hk).1
      (ordX i j hij (by omega)) (ordX j k hjk hk)
  · intro i j k hij hj hk
    rw [cross_UV ht]
    have hi : i < #X := by omega
    have hlip := hX.lip _ (heX i hi).1 _ (heX j hj).1
    have hord := ordX i j hij hj
    rw [abs_of_pos (sub_pos.2 hord)] at hlip
    exact real_cross_pos (sub_pos.2 hord) hlip (hsep.1 _ (heX i hi).1 _ (heY k hk).1)
  · intro i j k hi hjk hk
    rw [cross_cyclic, cross_UV ht']
    have hj : j < #Y := by omega
    have hlip := hY.lip _ (heY j hj).1 _ (heY k hk).1
    have hord := ordY j k hjk hk
    rw [abs_of_pos (sub_pos.2 hord)] at hlip
    exact real_cross_pos (sub_pos.2 hord) hlip (hsep.2 _ (heX i hi).1 _ (heY j hj).1)
  · intro i j k hij hjk hk
    rw [cross_UV ht']
    exact hY.conv _ (heY i (by omega)).1 _ (heY j (by omega)).1 _ (heY k hk).1
      (ordY i j hij (by omega)) (ordY j k hjk hk)
  · rw [eqX x hx, eqY y hy]
    exact h1
  · rw [eqX x' hx', eqY y' hy']
    exact h2

/-! ### No three points of an arc are collinear -/

open scoped Classical in
/-- No three points of an arc are collinear. -/
theorem IsArc.not_collinear {t : ℂ} (ht : ‖t‖ = 1) {X : Finset ℂ} (hX : IsArc t X) {a b c : ℂ}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross (b - a) (c - a) ≠ 0 := by
  rw [cross_UV ht]
  intro h0
  have hinj := hX.U_injOn ht
  have hab' : U t a ≠ U t b := fun h => hab (hinj ha hb h)
  have hac' : U t a ≠ U t c := fun h => hac (hinj ha hc h)
  have hbc' : U t b ≠ U t c := fun h => hbc (hinj hb hc h)
  rcases lt_or_gt_of_ne hab' with h1 | h1 <;> rcases lt_or_gt_of_ne hac' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc' with h3 | h3
  · have := hX.conv a ha b hb c hc h1 h3
    linarith
  · have := hX.conv a ha c hc b hb h2 h3
    linarith
  · linarith
  · have := hX.conv c hc a ha b hb h2 h1
    linarith
  · have := hX.conv b hb a ha c hc h1 h2
    linarith
  · linarith
  · have := hX.conv b hb c hc a ha h3 h2
    linarith
  · have := hX.conv c hc b hb a ha h3 h1
    linarith

end RareDistances.FewAux
