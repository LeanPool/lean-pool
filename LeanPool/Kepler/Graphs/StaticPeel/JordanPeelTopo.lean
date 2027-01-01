/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.JordanPeelBase

/-!
# Jordan Peel Topo

Kepler 2.0 Route B2 — Stage M3.2 Part 2: Topological Heart of `StaticPeel`
(`Kepler.Text.Tame.Static.JordanPeelTopo`).

Uses `Hypermap.not_exists_isMoebiusContour_of_planar` (`Part01.lean:4939`) and
`Hypermap.not_exists_face_step_contour_meeting_node` (`Part01.lean:5792`) to prove
the 4 core topological theorems of static face-peeling:
1. `contradiction_escape_loop`: master Jordan-separation hammer for any `CyclicContour` loop.
2. `contact_in_sector`: every dart `q_j` of the newly peeled face `F` whose source vertex
   lies in `φ(V(P))` MUST lie in the current hole's unplaced-side loop `L_C`!
3. `contacts_strictly_increasing`: the contact vertices of `F` along the rotated hole `C`
   appear in strictly increasing cyclic order `0 = i_0 < 1 = i_1 < i_2 < ... < i_s < m`!
4. `no_duplicate_chord`: any 0-fresh chord `(C[i_t], C[i_{t+1}])` with `i_{t+1} > i_t + 1`
   is NOT already an edge of `P`!
5. `other_hole_blocks_disjoint`: any sector block of any other hole `h' ≠ h` is disjoint
   from `L_C` (hence untouched by placing `F`).

True Standard Three: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.Tame.Static

open Kepler.Text (Hypermap Loop orbitMap mem_orbitMap_self orbitMap_finite)
open Kepler.Graphs (fgraph cong)
open Kepler.Assembly (listPairs listOfDarts GoodList)
open Kepler.Graphs.StaticCert

private theorem getElem_eq_of_eq' {α : Type*} {l : List α} {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

/-! ## §1 Contour Concatenation & Master Escape-Loop Hammer -/

theorem isContour_concat {α : Type*} [DecidableEq α] {H : Hypermap α}
    {p q : ℕ → α} {a b : ℕ} (hp : H.isContour p a) (hq : H.isContour q b)
    (hlink : p a = q 0) :
    let r : ℕ → α := fun i => if i ≤ a then p i else q (i - a)
    H.isContour r (a + b) ∧ r 0 = p 0 ∧ r (a + b) = q b ∧
    (∀ i ≤ a, r i = p i) ∧ (∀ j ≤ b, r (a + j) = q j) := by
  dsimp only
  refine ⟨?_, by simp, ?_, fun i hi => by simp [hi], fun j _ => ?_⟩
  · rw [H.isContour_iff]; intro i hi
    by_cases hia : i < a
    · simp only [Nat.le_of_lt hia, show i + 1 ≤ a by omega, ↓reduceIte]
      exact (H.isContour_iff p a).mp hp i hia
    · by_cases hieq : i = a
      · subst hieq
        simp only [le_refl, show ¬(i + 1 ≤ i) by omega, ↓reduceIte,
          show i + 1 - i = 1 by omega, hlink]
        exact (H.isContour_iff q b).mp hq 0 (by omega)
      · simp only [show ¬(i ≤ a) by omega, show ¬(i + 1 ≤ a) by omega, ↓reduceIte,
          show i + 1 - a = (i - a) + 1 by omega]
        exact (H.isContour_iff q b).mp hq (i - a) (by omega)
  · by_cases hb : b = 0
    · subst hb; simp [hlink]
    · simp [show ¬(a + b ≤ a) by omega]
  · by_cases hj : j = 0
    · subst hj; simp [hlink]
    · simp [show ¬(a + j ≤ a) by omega]

/-- **Master Topological Hammer (`contradiction_escape_loop`)**:
If a face-contour `q_0, q_1, ..., q_j` (`q_{i+1} = f(q_i)`) starts inside a cyclic contour
loop `xs ⊆ D_rem`, ends at `q_j ∉ xs`, has a contour from `q_j` into `D_placed` staying
outside `xs`, and `xs` contains two darts at distinct vertices that both meet `D_placed`,
then planarity (`not_exists_isMoebiusContour_of_planar`) gives `False`! -/
theorem contradiction_escape_loop
    {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {xs : List (ℕ × ℕ)} (hcyc : CyclicContour (HL L hL) xs)
    (hxs_rem : ∀ d ∈ xs, d ∉ placedDarts P φ)
    (hxs_darts : ∀ d ∈ xs, d ∈ listOfDarts L)
    {q : ℕ → ℕ × ℕ} {j : ℕ}
    (hq_step : ∀ i < j, q (i + 1) = (HL L hL).faceMap (q i))
    (hq0 : q 0 ∈ xs) (hqj : q j ∉ xs)
    (hwalk : ∃ (p2 : ℕ → ℕ × ℕ) (k2 : ℕ),
      (HL L hL).isContour p2 k2 ∧ p2 0 = q j ∧ p2 k2 ∈ placedDarts P φ ∧
      ∀ i ≤ k2, p2 i ∉ xs)
    (hdw : ∃ (d₁ d₂ : ℕ × ℕ), d₁ ∈ xs ∧ d₂ ∈ xs ∧ d₁.1 ≠ d₂.1 ∧
      (∃ y₁ ∈ placedDarts P φ, y₁.1 = d₁.1) ∧ (∃ y₂ ∈ placedDarts P φ, y₂.1 = d₂.1)) :
    False := by
  classical
  -- 1. Find largest `t < j` with `q t ∈ xs` (by finding smallest `u ≤ j` such that `∀ i, j - u < i
  -- ≤ j → q i ∉ xs`)
  have hex_t : ∃ t < j, q t ∈ xs ∧ ∀ i, t < i → i ≤ j → q i ∉ xs := by
    have haux : ∀ d : ℕ, ∀ m ≤ j, j - m = d → q m ∈ xs →
        ∃ t, m ≤ t ∧ t < j ∧ q t ∈ xs ∧ ∀ i, t < i → i ≤ j → q i ∉ xs := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro m hm hd hqm
        by_cases hre : ∃ r, m < r ∧ r ≤ j ∧ q r ∈ xs
        · obtain ⟨r, hmr, hrj, hqr⟩ := hre
          have hlt : j - r < d := by omega
          obtain ⟨t, hrt, htj, hqt, hout⟩ := ih (j - r) hlt r hrj rfl hqr
          exact ⟨t, by omega, htj, hqt, hout⟩
        · have hmj : m < j := by
            rcases Nat.lt_or_eq_of_le hm with h | rfl
            · exact h
            · exact absurd hqm hqj
          exact ⟨m, le_rfl, hmj, hqm, fun i hi1 hi2 him => hre ⟨i, hi1, hi2, him⟩⟩
    obtain ⟨t, _, htj, hqt, hout⟩ := haux (j - 0) 0 (Nat.zero_le j) rfl hq0
    exact ⟨t, htj, hqt, hout⟩
  obtain ⟨t, htj, hqt, hq_out⟩ := hex_t
  -- 2. Choose `(dw, y_p)` with `dw ∈ xs`, `y_p ∈ placedDarts P φ`, `y_p.1 = dw.1`, and `dw.1 ≠ (q
  -- t).1`
  obtain ⟨d₁, d₂, hd1, hd2, hne12, ⟨y₁, hy1, hy1f⟩, ⟨y₂, hy2, hy2f⟩⟩ := hdw
  obtain ⟨dw, hdw_xs, yp, hyp_p, hyp_fst, hdw_ne⟩ :
      ∃ dw ∈ xs, ∃ yp ∈ placedDarts P φ, yp.1 = dw.1 ∧ dw.1 ≠ (q t).1 := by
    by_cases h1 : d₁.1 ≠ (q t).1
    · exact ⟨d₁, hd1, y₁, hy1, hy1f, h1⟩
    · exact ⟨d₂, hd2, y₂, hy2, hy2f, fun h2 => hne12 ((not_not.mp h1).trans h2.symm)⟩
  -- 3. Segment 1: face-contour from `q t` to `q j` (length `len1 = j - t ≥ 1`)
  let len1 := j - t
  let p1 : ℕ → ℕ × ℕ := fun i => q (t + i)
  have hp1_cont : (HL L hL).isContour p1 len1 := by
    rw [(HL L hL).isContour_iff]; intro i hi
    left; exact hq_step (t + i) (by omega)
  -- 4. Segment 2: contour `p2` from `q j` to `x_p ∈ placedDarts P φ`, staying outside `xs`
  obtain ⟨p2, k2, hp2_cont, hp2_0, hp2_end, hp2_out⟩ := hwalk
  -- 5. Segment 3: contour `p3` inside `placedDarts P φ` from `p2 k2` to `yp`
  obtain ⟨p3, k3, hp3_cont, hp3_0, hp3_end, hp3_in⟩ := hemb.placed_conn (p2 k2) hp2_end yp hyp_p
  -- 6. Concatenate `p1 ++ p2 ++ p3`
  have h12 := isContour_concat hp1_cont hp2_cont (by
    simp only [p1, len1, Nat.add_sub_cancel' (Nat.le_of_lt htj)]
    exact hp2_0.symm)
  set r12 := fun i => if i ≤ len1 then p1 i else p2 (i - len1)
  have h123 := isContour_concat h12.1 hp3_cont (h12.2.2.1.trans hp3_0.symm)
  set r := fun i => if i ≤ len1 + k2 then r12 i else p3 (i - (len1 + k2))
  let Lloop := loopOfList (HL L hL) xs hcyc
  have hmoeb : ∀ (p : ℕ → ℕ × ℕ) (m : ℕ), ¬ (HL L hL).IsMoebiusContour p m :=
    fun p m hm => Hypermap.not_exists_isMoebiusContour_of_planar (HL L hL) hRest.planar ⟨p, m, hm⟩
  refine Hypermap.not_exists_face_step_contour_meeting_node (HL L hL) Lloop
    (loopOfList_isLoopOf (HL L hL) xs hcyc) hmoeb ?_
  refine ⟨r, len1 + k2 + k3, by omega, h123.1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `r 0 ∈ Lloop.darts`
    rw [mem_loopOfList_iff, h123.2.1, h12.2.1]
    simpa [p1] using hqt
  · -- `∀ i, 0 < i → i ≤ len1 + k2 + k3 → r i ∉ Lloop.darts`
    intro i hi1 hi2
    rw [mem_loopOfList_iff]
    by_cases h1 : i ≤ len1
    · rw [h123.2.2.2.1 i (by omega), h12.2.2.2.1 i h1]
      exact hq_out (t + i) (by omega) (by omega)
    · by_cases h2 : i ≤ len1 + k2
      · rw [h123.2.2.2.1 i h2]
        have heq : r12 i = p2 (i - len1) := by dsimp only [r12]; simp only [h1, ↓reduceIte]
        rw [heq]; exact hp2_out (i - len1) (by omega)
      · have heq : r i = p3 (i - (len1 + k2)) := by dsimp only [r]; simp only [h2, ↓reduceIte]
        rw [heq]
        exact fun hmem => hxs_rem _ hmem (hp3_in (i - (len1 + k2)) (by omega))
  · -- `r 1 = HL.faceMap (r 0)`
    rw [h123.2.2.2.1 1 (by omega), h12.2.2.2.1 1 (by omega),
      h123.2.1, h12.2.1]
    exact hq_step t htj
  · -- `HL.node (r 0) ≠ HL.node (r (len1 + k2 + k3))`
    rw [h123.2.1, h12.2.1, h123.2.2.1, hp3_end]
    intro heq
    have hqt0 : p1 0 = q t := by simp [p1]
    rw [hqt0] at heq
    have hqtL : q t ∈ listOfDarts L := hxs_darts _ hqt
    have hmem : yp ∈ (HL L hL).node (q t) := by
      rw [heq]; exact (HL L hL).mem_node_self yp
    have hfst : yp.1 = (q t).1 := node_fst_eq hL hGN hqtL hmem
    exact hdw_ne (hyp_fst.symm.trans hfst)
  · -- `∃ y, y ∈ HL.node (r (len1 + k2 + k3)) ∧ y ∈ Lloop.darts`
    refine ⟨dw, ?_, (mem_loopOfList_iff (HL L hL) xs hcyc dw).mpr hdw_xs⟩
    rw [h123.2.2.1, hp3_end, node_HL_eq_fiber hL hGN (placedDarts_subset_listOfDarts hemb hyp_p)]
    exact ⟨hxs_darts dw hdw_xs, hyp_fst.symm⟩

/-! ## §2 Hole Rotation & Block Properties -/

theorem rotateList_eq_rotate (l : List ℕ) (r : ℕ) :
    rotateList l r = l.rotate r := by
  unfold rotateList
  by_cases h0 : l.length = 0
  · have : l = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simp
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    rw [List.rotate_eq_drop_append_take_mod]

theorem holeValid_rotate {L : fgraph ℕ} {hL : GoodList L} {D_placed : List (ℕ × ℕ)}
    {hc : List ℕ} (hv : HoleValid L hL D_placed hc) (r : ℕ) :
    HoleValid L hL D_placed (hc.rotate r) := by
  obtain ⟨hlen, hnd, hblk⟩ := hv
  have hlenR : (hc.rotate r).length = hc.length := List.length_rotate hc r
  refine ⟨by omega, List.nodup_rotate.mpr hnd, fun i => ?_⟩
  have hpos : 0 < hc.length := by omega
  let iv := i.val
  have hiv : iv < hc.length := hlenR ▸ i.isLt
  let j := (iv + r) % hc.length
  have hj : j < hc.length := Nat.mod_lt _ hpos
  obtain ⟨B, hB⟩ := hblk ⟨j, hj⟩
  have hcur : (hc.rotate r)[i.val]'i.isLt = hc[j]'hj := List.getElem_rotate hc r i.val i.isLt
  have hprev : (hc.rotate r)[(i.val + (hc.rotate r).length - 1) % (hc.rotate r).length]'(Nat.mod_lt
    _ (by omega)) =
      hc[(j + hc.length - 1) % hc.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    refine getElem_eq_of_eq' _ _ ?_
    have hlen_eq : (i.val + (hc.rotate r).length - 1) % (hc.rotate r).length =
        (iv + hc.length - 1) % hc.length :=
      congrArg (fun m => (i.val + m - 1) % m) hlenR
    rw [hlen_eq]
    have h1 : (((iv + hc.length - 1) % hc.length) + r) % hc.length =
        (iv + hc.length - 1 + r) % hc.length := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod]
    have h2 : (((iv + r) % hc.length) + hc.length - 1) % hc.length =
        (iv + r + hc.length - 1) % hc.length := by
      have ha : (iv + r) % hc.length + hc.length - 1 = (iv + r) % hc.length + (hc.length - 1) := by
        omega
      have hb : iv + r + hc.length - 1 = (iv + r) + (hc.length - 1) := by omega
      rw [ha, hb]
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod]
    rw [h1, h2]; congr 1; omega
  have hnext : (hc.rotate r)[(i.val + 1) % (hc.rotate r).length]'(Nat.mod_lt _ (by omega)) =
      hc[(j + 1) % hc.length]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]
    refine getElem_eq_of_eq' _ _ ?_
    have hlen_eq : (i.val + 1) % (hc.rotate r).length = (iv + 1) % hc.length :=
      congrArg (fun m => (i.val + 1) % m) hlenR
    rw [hlen_eq]
    have h1 : (((iv + 1) % hc.length) + r) % hc.length = (iv + 1 + r) % hc.length := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod]
    have h2 : (((iv + r) % hc.length) + 1) % hc.length = (iv + r + 1) % hc.length := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod]
    rw [h1, h2]; congr 1; omega
  refine ⟨B, ?_⟩
  rw [hcur, hprev, hnext]; exact hB

/-- In any `BlockValid` block `B`, every dart `z ∈ B` has `HL.nodeMap z ∈ D_placed ∪ B`
(provided `e(d_in) ∈ D_placed`). -/
theorem block_nodeMap_mem {L : fgraph ℕ} {hL : GoodList L} {D_placed : List (ℕ × ℕ)}
    {u : ℕ} {d_in d_out : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hbv : BlockValid L hL D_placed u d_in d_out B)
    (hdin_L : d_in ∈ listOfDarts L) (hdin_rev : (d_in.2, d_in.1) ∈ D_placed)
    {z : ℕ × ℕ} (hz : z ∈ B) :
    (HL L hL).nodeMap z ∈ D_placed ∨ (HL L hL).nodeMap z ∈ B := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  cases k with
  | zero =>
    left
    have h0 : B[0]'hk = (HL L hL).faceMap d_in := by
      have := hbv.head_eq; rwa [List.head_eq_getElem_zero] at this
    rw [h0, nodeMap_faceMap_eq_edgeMap_HL hL, edgeMap_HL hL hdin_L]
    exact hdin_rev
  | succ k' =>
    right
    rw [hbv.step k' hk, Equiv.apply_symm_apply]
    exact List.getElem_mem (by omega)

/-- In any `BlockValid` block `B`, every dart `x ∈ B` EXCEPT `d_out` has `e(x) ∉ D_placed`
(provided `D_placed` is `faceMap`-closed). -/
theorem block_not_bdry_of_ne_last {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {u : ℕ} {d_in d_out : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hbv : BlockValid L hL (placedDarts P φ) u d_in d_out B)
    {x : ℕ × ℕ} (hx : x ∈ B) (hne : x ≠ d_out) :
    (x.2, x.1) ∉ placedDarts P φ := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk1 : k + 1 < B.length := by
    by_contra hge
    have hkeq : k = B.length - 1 := by omega
    have hlast := hbv.last_eq
    rw [List.getLast_eq_getElem] at hlast
    exact hne ((getElem_eq_of_eq' hk (by omega) hkeq).trans hlast)
  intro hrev
  have hnext_in : B[k + 1]'hk1 ∈ B := List.getElem_mem hk1
  have hnext_not : B[k + 1]'hk1 ∉ placedDarts P φ := (hbv.in_rem _ hnext_in).2.1
  have hstep := hbv.step k hk1
  rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL (hbv.in_rem _ (List.getElem_mem hk)).1]
    at hstep
  exact hnext_not (hstep ▸ placedDarts_faceMap_closed hUniq hemb hrev)

/-- Any two `BlockValid` blocks `B₁`, `B₂` with DIFFERENT `d_out₁ ≠ d_out₂` are disjoint! -/
theorem blocks_disjoint_of_ne_last {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {u₁ u₂ : ℕ} {d_in₁ d_out₁ d_in₂ d_out₂ : ℕ × ℕ} {B₁ B₂ : List (ℕ × ℕ)}
    (hbv₁ : BlockValid L hL (placedDarts P φ) u₁ d_in₁ d_out₁ B₁)
    (hbv₂ : BlockValid L hL (placedDarts P φ) u₂ d_in₂ d_out₂ B₂)
    (hrev₁ : (d_out₁.2, d_out₁.1) ∈ placedDarts P φ)
    (hrev₂ : (d_out₂.2, d_out₂.1) ∈ placedDarts P φ)
    (hne : d_out₁ ≠ d_out₂) :
    ∀ x ∈ B₁, x ∉ B₂ := by
  intro x hx1 hx2
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hx1
  obtain ⟨k₂, hk₂, heq⟩ := List.mem_iff_getElem.mp hx2
  -- Walk forward from `k₁` and `k₂` in lockstep until one hits the end!
  have hlock : ∀ t (h1 : k₁ + t < B₁.length) (h2 : k₂ + t < B₂.length),
      B₁[k₁ + t]'h1 = B₂[k₂ + t]'h2 := by
    intro t; induction t with
    | zero => intro h1 h2; simpa using heq.symm
    | succ t ih =>
      intro h1 h2
      have h1' : (k₁ + t) + 1 < B₁.length := by omega
      have h2' : (k₂ + t) + 1 < B₂.length := by omega
      rw [getElem_eq_of_eq' h1 h1' (by omega), getElem_eq_of_eq' h2 h2' (by omega),
        hbv₁.step (k₁ + t) h1', hbv₂.step (k₂ + t) h2', ih (by omega) (by omega)]
  let d₁ := B₁.length - 1 - k₁
  let d₂ := B₂.length - 1 - k₂
  rcases Nat.lt_trichotomy d₁ d₂ with hlt | heqd | hgt
  · have hm := hlock d₁ (by omega) (by omega)
    have hlast1 : B₁[k₁ + d₁]'(by omega) = d_out₁ := by
      have := hbv₁.last_eq; rw [List.getLast_eq_getElem] at this
      exact (getElem_eq_of_eq' _ _ (by omega)).trans this
    have hmem2 : d_out₁ ∈ B₂ := by rw [← hlast1, hm]; exact List.getElem_mem _
    exact block_not_bdry_of_ne_last hUniq hemb hbv₂ hmem2 hne hrev₁
  · have hm := hlock d₁ (by omega) (by omega)
    have hlast1 : B₁[k₁ + d₁]'(by omega) = d_out₁ := by
      have := hbv₁.last_eq; rw [List.getLast_eq_getElem] at this
      exact (getElem_eq_of_eq' _ _ (by omega)).trans this
    have hlast2 : B₂[k₂ + d₁]'(by omega) = d_out₂ := by
      have := hbv₂.last_eq; rw [List.getLast_eq_getElem] at this
      exact (getElem_eq_of_eq' _ _ (by omega)).trans this
    exact hne (hlast1.symm.trans (hm.trans hlast2))
  · have hm := hlock d₂ (by omega) (by omega)
    have hlast2 : B₂[k₂ + d₂]'(by omega) = d_out₂ := by
      have := hbv₂.last_eq; rw [List.getLast_eq_getElem] at this
      exact (getElem_eq_of_eq' _ _ (by omega)).trans this
    have hmem1 : d_out₂ ∈ B₁ := by rw [← hlast2, ← hm]; exact List.getElem_mem _
    exact block_not_bdry_of_ne_last hUniq hemb hbv₁ hmem1 hne.symm hrev₂

/-! ## §3 Goal 1 (`contact_in_sector`) & Goal 2 (`contacts_strictly_increasing`) -/

private theorem prev_pair_mem_listPairs {hc : List ℕ} {i : ℕ} (hi : i < hc.length) :
    (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi) ∈ listPairs hc := by
  have h1 := listPairs_getElem (Nat.mod_lt (i + hc.length - 1) (by omega : 0 < hc.length))
  have hmod : ((i + hc.length - 1) % hc.length + 1) % hc.length = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + hc.length - 1 + 1 = i + hc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [show (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi) =
      (listPairs hc)[(i + hc.length - 1) % hc.length]'(by
        rw [listPairs_length]
        exact Nat.mod_lt _ (by omega)) by
    rw [h1]; exact Prod.ext rfl (getElem_eq_of_eq' hi _ hmod.symm)]
  exact List.getElem_mem _

/-- **Goal 1 (`contact_in_sector`)**:
Given a rotated hole `hc = C.map φ` with blocks `Bs` (`L_C = Bs.flatten`), and a face-contour
`q_0, ..., q_j` (`q_{i+1} = f(q_i)`) starting at `q_0 = d_0 ∈ Bs.flatten` with `q_j ∈ listOfDarts L
\ placedDarts P φ`:
if `(q j).1` already belongs to `φ(V(P))` (i.e., `∃ x_p ∈ placedDarts P φ, x_p.1 = (q j).1`),
then **`q j ∈ Bs.flatten`**! -/
theorem contact_in_sector
    {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {hc : List ℕ} (hhc_len : 3 ≤ hc.length) (hhc_nd : hc.Nodup)
    (hhc_bdry : ∀ d ∈ listPairs hc, d ∈ holeDarts P φ)
    {Bs : List (List (ℕ × ℕ))} (hBs_len : Bs.length = hc.length)
    (hBs_bv : ∀ (i : ℕ) (hi : i < hc.length),
      let d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
      let d_out := (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
      BlockValid L hL (placedDarts P φ) (hc[i]'hi) d_in d_out (Bs[i]'(hBs_len ▸ hi)))
    (hcyc : CyclicContour (HL L hL) Bs.flatten)
    {q : ℕ → ℕ × ℕ} {j : ℕ}
    (hq_step : ∀ i < j, q (i + 1) = (HL L hL).faceMap (q i))
    (hq0 : q 0 ∈ Bs.flatten)
    (hqj_L : q j ∈ listOfDarts L) (_hqj_rem : q j ∉ placedDarts P φ)
    (hex_p : ∃ x_p ∈ placedDarts P φ, x_p.1 = (q j).1) :
    q j ∈ Bs.flatten := by
  classical
  by_contra hqj_out
  -- Entry-closure of `Bs.flatten`: `z ∈ Bs.flatten → n(z) ∈ D_placed ∪ Bs.flatten`
  have hentry : ∀ z ∈ Bs.flatten,
      (HL L hL).nodeMap z ∈ placedDarts P φ ∨ (HL L hL).nodeMap z ∈ Bs.flatten := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := List.mem_flatten.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hi_hc : i < hc.length := by omega
    have hbv := hBs_bv i hi_hc
    set d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi_hc)
    have hdin_bdry := (hemb.holes_eq_bdry d_in).mp (hhc_bdry d_in (prev_pair_mem_listPairs hi_hc))
    rcases block_nodeMap_mem hbv hdin_bdry.1 hdin_bdry.2.2 hzb with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_flatten.mpr ⟨Bs[i]'hi, List.getElem_mem hi, h2⟩)
  -- Build `n⁻¹`-walk from `q j` to first dart in `placedDarts P φ`, staying outside `Bs.flatten`
  have hwalk : ∃ (p2 : ℕ → ℕ × ℕ) (k2 : ℕ),
      (HL L hL).isContour p2 k2 ∧ p2 0 = q j ∧ p2 k2 ∈ placedDarts P φ ∧
      ∀ i ≤ k2, p2 i ∉ Bs.flatten := by
    obtain ⟨xp, hxp_p, hxp_fst⟩ := hex_p
    have hxp_node : xp ∈ orbitMap (HL L hL).nodeMap.symm (q j) := by
      rw [(HL L hL).nodeMap_permutes.orbitMap_symm (q j)]
      change xp ∈ (HL L hL).node (q j)
      rw [node_HL_eq_fiber hL hGN hqj_L]
      exact ⟨placedDarts_subset_listOfDarts hemb hxp_p, hxp_fst⟩
    obtain ⟨r0, hr0⟩ := hxp_node
    have hex_r : ∃ r : ℕ, ((HL L hL).nodeMap.symm ^ r) (q j) ∈ placedDarts P φ :=
      ⟨r0, hr0.symm ▸ hxp_p⟩
    let r := Nat.find hex_r
    have hr_in : ((HL L hL).nodeMap.symm ^ r) (q j) ∈ placedDarts P φ := Nat.find_spec hex_r
    have hr_min : ∀ a < r, ((HL L hL).nodeMap.symm ^ a) (q j) ∉ placedDarts P φ :=
      fun a ha => Nat.find_min hex_r ha
    have hout : ∀ a ≤ r, ((HL L hL).nodeMap.symm ^ a) (q j) ∉ Bs.flatten := by
      intro a; induction a with
      | zero => intro _; simpa using hqj_out
      | succ a ih =>
        intro ha hmem
        rcases hentry _ hmem with h1 | h2
        · have hstep : (HL L hL).nodeMap (((HL L hL).nodeMap.symm ^ (a + 1)) (q j)) =
              ((HL L hL).nodeMap.symm ^ a) (q j) := by
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
          rw [hstep] at h1
          exact hr_min a (by omega) h1
        · have hstep : (HL L hL).nodeMap (((HL L hL).nodeMap.symm ^ (a + 1)) (q j)) =
              ((HL L hL).nodeMap.symm ^ a) (q j) := by
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
          rw [hstep] at h2
          exact ih (by omega) h2
    refine ⟨fun i => ((HL L hL).nodeMap.symm ^ i) (q j), r, ?_, by simp, hr_in, hout⟩
    rw [(HL L hL).isContour_iff]; intro i _
    right; rw [pow_succ', Equiv.Perm.mul_apply]
  -- Two distinct vertices on `Bs.flatten`: `d_0` (at `hc[0]`) and `d_1` (at `hc[1]`)
  have hxs_rem : ∀ d ∈ Bs.flatten, d ∉ placedDarts P φ := by
    intro d hd; obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    exact (hBs_bv i (by omega)).in_rem d hdb |>.2.1
  have hxs_darts : ∀ d ∈ Bs.flatten, d ∈ listOfDarts L := by
    intro d hd; obtain ⟨b, hb, hdb⟩ := List.mem_flatten.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    exact (hBs_bv i (by omega)).in_rem d hdb |>.1
  have hdw : ∃ (d₁ d₂ : ℕ × ℕ), d₁ ∈ Bs.flatten ∧ d₂ ∈ Bs.flatten ∧ d₁.1 ≠ d₂.1 ∧
      (∃ y₁ ∈ placedDarts P φ, y₁.1 = d₁.1) ∧ (∃ y₂ ∈ placedDarts P φ, y₂.1 = d₂.1) := by
    let d₀ := (hc[0]'(by omega), hc[1 % hc.length]'(Nat.mod_lt _ (by omega)))
    let d₁ := (hc[1]'(by omega), hc[2 % hc.length]'(Nat.mod_lt _ (by omega)))
    have hd0_in : d₀ ∈ Bs.flatten := by
      have hbv0 := hBs_bv 0 (by omega)
      exact List.mem_flatten.mpr ⟨Bs[0]'(by omega), List.getElem_mem _, hbv0.last_eq ▸
        List.getLast_mem hbv0.ne_nil⟩
    have hd1_in : d₁ ∈ Bs.flatten := by
      have hbv1 := hBs_bv 1 (by omega)
      exact List.mem_flatten.mpr ⟨Bs[1]'(by omega), List.getElem_mem _, hbv1.last_eq ▸
        List.getLast_mem hbv1.ne_nil⟩
    have hne01 : d₀.1 ≠ d₁.1 := fun h => by
      have := (List.Nodup.getElem_inj_iff hhc_nd).mp h; omega
    have hlp0 : d₀ ∈ listPairs hc := by
      have := listPairs_getElem (by omega : 0 < hc.length)
      rw [show d₀ = (listPairs hc)[0]'(by rw [listPairs_length]; omega) from this.symm]
      exact List.getElem_mem _
    have hlp1 : d₁ ∈ listPairs hc := by
      have := listPairs_getElem (by omega : 1 < hc.length)
      rw [show d₁ = (listPairs hc)[1]'(by rw [listPairs_length]; omega) from this.symm]
      exact List.getElem_mem _
    have hrev0 : (d₀.2, d₀.1) ∈ placedDarts P φ := ((hemb.holes_eq_bdry d₀).mp (hhc_bdry d₀
      hlp0)).2.2
    have hrev1 : (d₁.2, d₁.1) ∈ placedDarts P φ := ((hemb.holes_eq_bdry d₁).mp (hhc_bdry d₁
      hlp1)).2.2
    -- Note `f(d₀.2, d₀.1) ∈ placedDarts P φ` starts at `d₀.1`!Wait: `(d₀.2, d₀.1)` has `.2 = d₀.1`,
    -- so `f(d₀.2, d₀.1)` has `.1 = d₀.1`!
    -- Even simpler: `d_{m-1} = (hc[m-1], hc[0])` has reverse `(hc[0], hc[m-1]) ∈ placedDarts P φ`
    -- with `.1 = hc[0] = d₀.1`!
    -- And `d₀ = (hc[0], hc[1])` has reverse `(hc[1], hc[0]) ∈ placedDarts P φ` with `.1 = hc[1] =
    -- d₁.1`!
    let dm := (hc[hc.length - 1]'(by omega), hc[0]'(by omega))
    have hlpm : dm ∈ listPairs hc := by
      have hlp := listPairs_getElem (by omega : hc.length - 1 < hc.length)
      have hmod : (hc.length - 1 + 1) % hc.length = 0 := by
        rw [show hc.length - 1 + 1 = hc.length by omega, Nat.mod_self]
      rw [show dm = (listPairs hc)[hc.length - 1]'(by rw [listPairs_length]; omega) by
        rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eq' _ _ hmod.symm)]
      exact List.getElem_mem _
    have hrevm : (dm.2, dm.1) ∈ placedDarts P φ := ((hemb.holes_eq_bdry dm).mp (hhc_bdry dm
      hlpm)).2.2
    have hd0_snd : d₀.2 = hc[1]'(by omega) := getElem_eq_of_eq' _ _ (Nat.mod_eq_of_lt (by omega))
    exact ⟨d₀, d₁, hd0_in, hd1_in, hne01, ⟨(dm.2, dm.1), hrevm, rfl⟩, ⟨(d₀.2, d₀.1), hrev0,
      hd0_snd⟩⟩
  exact contradiction_escape_loop hGN hRest hemb hcyc hxs_rem hxs_darts hq_step hq0 hqj_out hwalk
    hdw

/-- Helper: in `Bs.flatten` (where every element of `Bs[i]` has `.1 = hc[i]`), if `a ∈ Bs[i_a]`
and `b ∈ Bs[i_b]` with `i_b < i_mid < i_a < hc.length`, then `cyclicArcBetween Bs.flatten a b`
contains NO dart with `.1 = hc[i_mid]`! -/
theorem cyclicArcBetween_blocks_avoids_middle
    {hc : List ℕ} (hhc_nd : hc.Nodup)
    {Bs : List (List (ℕ × ℕ))} (hBs_len : Bs.length = hc.length)
    (hBs_fst : ∀ (i : ℕ) (hi : i < hc.length), ∀ x ∈ Bs[i]'(hBs_len ▸ hi), x.1 = hc[i]'hi)
    (hflat_nd : Bs.flatten.Nodup)
    {i_b i_mid i_a : ℕ} (hb_lt : i_b < i_mid) (hmid_lt : i_mid < i_a) (ha_lt : i_a < hc.length)
    {a b : ℕ × ℕ} (ha : a ∈ Bs[i_a]'(by omega)) (hb : b ∈ Bs[i_b]'(by omega)) :
    ∀ d ∈ cyclicArcBetween Bs.flatten a b, d.1 ≠ hc[i_mid]'(by omega) := by
  -- Track flat index of any element in `Bs[i]`: elements of `Bs[i_b]` appear strictly BEFORE
  -- elements of `Bs[i_mid]`, which appear strictly BEFORE elements of `Bs[i_a]` in `Bs.flatten`!
  have hidx_order : ∀ {i₁ i₂ : ℕ} (h1 : i₁ < Bs.length) (h2 : i₂ < Bs.length), i₁ < i₂ →
      ∀ x ∈ Bs[i₁]'h1, ∀ y ∈ Bs[i₂]'h2, Bs.flatten.idxOf x < Bs.flatten.idxOf y := by
    have haux : ∀ (xs : List (List (ℕ × ℕ))), xs.flatten.Nodup →
        ∀ {i₁ i₂ : ℕ} (h1 : i₁ < xs.length) (h2 : i₂ < xs.length), i₁ < i₂ →
        ∀ x ∈ xs[i₁]'h1, ∀ y ∈ xs[i₂]'h2, xs.flatten.idxOf x < xs.flatten.idxOf y := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h1; simp at h1
      | cons hd tl ih =>
        intro hnd i₁ i₂ h1 h2 hlt x hx y hy
        rw [List.flatten_cons] at hnd ⊢
        have hdisj : ∀ u ∈ hd, u ∉ tl.flatten := fun u hu hut =>
          (List.nodup_append.mp hnd).2.2 u hu u hut rfl
        have hidx_append_left : ∀ {u : ℕ × ℕ}, u ∈ hd → (hd ++ tl.flatten).idxOf u = hd.idxOf u :=
          by
          intro u hu
          have hlt' : hd.idxOf u < hd.length := List.idxOf_lt_length_iff.mpr hu
          have hlt_app : hd.idxOf u < (hd ++ tl.flatten).length := by rw [List.length_append]; omega
          have hget : (hd ++ tl.flatten)[hd.idxOf u]'hlt_app = u := by
            rw [List.getElem_append_left hlt', List.getElem_idxOf hlt']
          have h1 := List.Nodup.idxOf_getElem hnd (hd.idxOf u) hlt_app
          rwa [hget] at h1
        have hidx_append_right : ∀ {v : ℕ × ℕ}, v ∈ tl.flatten →
            (hd ++ tl.flatten).idxOf v = hd.length + tl.flatten.idxOf v := by
          intro v hv
          have hlt' : tl.flatten.idxOf v < tl.flatten.length := List.idxOf_lt_length_iff.mpr hv
          have hlt_app : hd.length + tl.flatten.idxOf v < (hd ++ tl.flatten).length := by
            rw [List.length_append]; omega
          have hget : (hd ++ tl.flatten)[hd.length + tl.flatten.idxOf v]'hlt_app = v := by
            rw [List.getElem_append_right (Nat.le_add_right ..),
              getElem_eq_of_eq' _ hlt' (Nat.add_sub_cancel_left ..), List.getElem_idxOf hlt']
          have h1 := List.Nodup.idxOf_getElem hnd (hd.length + tl.flatten.idxOf v) hlt_app
          rwa [hget] at h1
        cases i₁ with
        | zero =>
          cases i₂ with
          | zero => omega
          | succ j₂ =>
            have hx' : x ∈ hd := hx
            have hy_tl : y ∈ tl.flatten := List.mem_flatten.mpr ⟨tl[j₂]'(by simpa using h2),
              List.getElem_mem _, hy⟩
            rw [hidx_append_left hx', hidx_append_right hy_tl]
            have : hd.idxOf x < hd.length := List.idxOf_lt_length_iff.mpr hx'
            omega
        | succ j₁ =>
          cases i₂ with
          | zero => omega
          | succ j₂ =>
            have hx_tl : x ∈ tl.flatten := List.mem_flatten.mpr ⟨tl[j₁]'(by simpa using h1),
              List.getElem_mem _, hx⟩
            have hy_tl : y ∈ tl.flatten := List.mem_flatten.mpr ⟨tl[j₂]'(by simpa using h2),
              List.getElem_mem _, hy⟩
            rw [hidx_append_right hx_tl, hidx_append_right hy_tl]
            have hih := ih (List.nodup_append.mp hnd).2.1 (by simpa using h1) (by simpa using h2)
              (by omega) x hx y hy
            omega
    exact fun {i₁ i₂} h1 h2 hlt x hx y hy => haux Bs hflat_nd h1 h2 hlt x hx y hy
  intro d hd hfst
  unfold cyclicArcBetween at hd
  dsimp only at hd
  -- `cyclicArcBetween` uses `instBEqOfDecidableEq`, bridge it to default `idxOf`!
  have hidx_beq : ∀ (u : ℕ × ℕ) (l : List (ℕ × ℕ)),
      @List.idxOf (ℕ × ℕ) instBEqOfDecidableEq u l = l.idxOf u := by
    intro u l; induction l with
    | nil => rfl
    | cons x t ih => simp [List.idxOf_cons, ih]
  rw [hidx_beq, hidx_beq] at hd
  set xs := Bs.flatten
  set r := xs.idxOf a
  set rot := xs.rotate r
  have ha_xs : a ∈ xs := List.mem_flatten.mpr ⟨Bs[i_a]'(by omega), List.getElem_mem _, ha⟩
  have hb_xs : b ∈ xs := List.mem_flatten.mpr ⟨Bs[i_b]'(by omega), List.getElem_mem _, hb⟩
  have hrot_len : rot.length = xs.length := List.length_rotate xs r
  have hrot_nd : rot.Nodup := List.nodup_rotate.mpr hflat_nd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have htake_len : (rot.take (rot.idxOf b)).length ≤ rot.idxOf b := List.length_take_le _ _
  have hj_lt_kb : j < rot.idxOf b := by omega
  have hb_rot : b ∈ rot := List.mem_rotate.mpr hb_xs
  have hj_rot : j < rot.length := by
    have := List.idxOf_lt_length_iff.mpr hb_rot; omega
  have hd_eq : (rot.take (rot.idxOf b))[j]'hj = rot[j]'hj_rot := List.getElem_take
  have hd_xs : rot[j]'hj_rot ∈ xs := List.mem_rotate.mp (List.getElem_mem hj_rot)
  obtain ⟨blk, hblk, hd_blk⟩ := List.mem_flatten.mp hd_xs
  obtain ⟨i_d, hi_d, rfl⟩ := List.mem_iff_getElem.mp hblk
  have hi_d_hc : i_d < hc.length := by omega
  have hfst_d : (rot[j]'hj_rot).1 = hc[i_d]'hi_d_hc := hBs_fst i_d hi_d_hc _ hd_blk
  rw [hd_eq] at hfst
  have hid_eq : i_d = i_mid := (List.Nodup.getElem_inj_iff hhc_nd).mp (hfst_d.symm.trans hfst)
  subst hid_eq
  -- Now `b ∈ Bs[i_b]`, `d ∈ Bs[i_mid]`, `a ∈ Bs[i_a]` with `i_b < i_mid < i_a`,
  -- so `xs.idxOf b < xs.idxOf d < xs.idxOf a = r`!
  have hbd : xs.idxOf b < xs.idxOf (rot[j]'hj_rot) := hidx_order (by omega) hi_d hb_lt b hb _ hd_blk
  have hda : xs.idxOf (rot[j]'hj_rot) < r := hidx_order hi_d (by omega) hmid_lt _ hd_blk a ha
  have hr_lt : r < xs.length := List.idxOf_lt_length_iff.mpr ha_xs
  have hkb_eq : rot.idxOf b = xs.length - r + xs.idxOf b := by
    have hpos_r : xs.length - r + xs.idxOf b < rot.length := by omega
    have hget : rot[xs.length - r + xs.idxOf b]'hpos_r = b := by
      change (xs.rotate r)[xs.length - r + xs.idxOf b]'hpos_r = b
      rw [List.getElem_rotate]
      have hmod : (xs.length - r + xs.idxOf b + r) % xs.length = xs.idxOf b := by
        rw [show xs.length - r + xs.idxOf b + r = xs.idxOf b + xs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [getElem_eq_of_eq' _ (by omega : xs.idxOf b < xs.length) hmod]
      exact List.getElem_idxOf (by omega)
    have h1 := List.Nodup.idxOf_getElem hrot_nd (xs.length - r + xs.idxOf b) hpos_r
    rwa [hget] at h1
  have hjd_eq : j = xs.length - r + xs.idxOf (rot[j]'hj_rot) := by
    have hpos_d : xs.length - r + xs.idxOf (rot[j]'hj_rot) < rot.length := by omega
    have hget : rot[xs.length - r + xs.idxOf (rot[j]'hj_rot)]'hpos_d = rot[j]'hj_rot := by
      change (xs.rotate r)[xs.length - r + xs.idxOf (rot[j]'hj_rot)]'hpos_d = _
      rw [List.getElem_rotate]
      have hmod : (xs.length - r + xs.idxOf (rot[j]'hj_rot) + r) % xs.length = xs.idxOf
        (rot[j]'hj_rot) := by
        rw [show xs.length - r + xs.idxOf (rot[j]'hj_rot) + r = xs.idxOf (rot[j]'hj_rot) + xs.length
          by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [getElem_eq_of_eq' _ (by omega : xs.idxOf (rot[j]'hj_rot) < xs.length) hmod]
      exact List.getElem_idxOf (by omega)
    exact (List.Nodup.getElem_inj_iff hrot_nd).mp hget.symm
  omega

/-- **Goal 2 (`no_crossing_contacts`)**:
If face `F` leaves `C` along an arc `q_{j_t} → ... → q_{j_{t+1}}` (`j_t < j_{t+1} < j_end < k`,
all intermediate `q_j` (`j_t < j < j_{t+1}`) having fresh `.1 ∉ {d.1 | d ∈ placedDarts P φ}`)
connecting `hc[i_t]` to `hc[i_{t+1}]`, and later visits `hc[i_mid]` at `q_{j_end}` with
`i_t < i_mid < i_{t+1} < hc.length`, then planarity gives **`False`**! -/
theorem no_crossing_contacts
    {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (_hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {hc : List ℕ} (hhc_len : 3 ≤ hc.length) (hhc_nd : hc.Nodup)
    (hhc_bdry : ∀ d ∈ listPairs hc, d ∈ holeDarts P φ)
    {Bs : List (List (ℕ × ℕ))} (hBs_len : Bs.length = hc.length)
    (hBs_bv : ∀ (i : ℕ) (hi : i < hc.length),
      let d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
      let d_out := (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
      BlockValid L hL (placedDarts P φ) (hc[i]'hi) d_in d_out (Bs[i]'(hBs_len ▸ hi)))
    (hcyc : CyclicContour (HL L hL) Bs.flatten)
    {F : List ℕ} (hFL : F ∈ L) (hF_rem : ∀ d ∈ listPairs F, d ∉ placedDarts P φ)
    {q : ℕ → ℕ × ℕ} {jt jt1 jend : ℕ}
    (hjt_lt : jt < jt1) (hjt1_lt : jt1 < jend) (hjend_lt : jend < F.length)
    (hq_inF : ∀ i < F.length, q i ∈ listPairs F)
    (hq_inj : ∀ i₁ < F.length, ∀ i₂ < F.length, q i₁ = q i₂ → i₁ = i₂)
    (hq_step : ∀ i < jend, q (i + 1) = (HL L hL).faceMap (q i))
    {it imid it1 : ℕ} (hit_lt : it < imid) (hmid_lt : imid < it1) (hit1_lt : it1 < hc.length)
    (hqt_blk : q jt ∈ Bs[it]'(by omega))
    (hqt1_blk : q jt1 ∈ Bs[it1]'(by omega))
    (hfresh : ∀ j, jt < j → j < jt1 → ∀ x ∈ placedDarts P φ, x.1 ≠ (q j).1)
    (hqend_fst : (q jend).1 = hc[imid]'(by omega)) :
    False := by
  have hBs_fst : ∀ (i : ℕ) (hi : i < hc.length), ∀ x ∈ Bs[i]'(hBs_len ▸ hi), x.1 = hc[i]'hi :=
    fun i hi x hx => (hBs_bv i hi).in_rem x hx |>.2.2
  -- Build shortcut loop `shortList = F_arc ++ arc`
  let F_arc : List (ℕ × ℕ) := (List.range (jt1 - jt)).map fun d => q (jt + d)
  have hFarc_len : F_arc.length = jt1 - jt := by simp [F_arc]
  have hqt_xs : q jt ∈ Bs.flatten := List.mem_flatten.mpr ⟨Bs[it]'(by omega), List.getElem_mem _,
    hqt_blk⟩
  have hqt1_xs : q jt1 ∈ Bs.flatten := List.mem_flatten.mpr ⟨Bs[it1]'(by omega), List.getElem_mem _,
    hqt1_blk⟩
  have hqt_ne_qt1 : q jt1 ≠ q jt := fun h => by have := hq_inj jt1 (by omega) jt (by omega) h; omega
  set arc := cyclicArcBetween Bs.flatten (q jt1) (q jt)
  obtain ⟨harc_ne, harc_nd, harc_head, harc_step, harc_last, harc_sub⟩ :=
    cyclicArcBetween_spec hcyc hqt1_xs hqt_xs hqt_ne_qt1
  let shortList := F_arc ++ arc
  -- Prove `shortList` avoids `hc[imid]`!
  have harc_avoids : ∀ d ∈ arc, d.1 ≠ hc[imid]'(by omega) :=
    cyclicArcBetween_blocks_avoids_middle hhc_nd hBs_len hBs_fst hcyc.nodup
      hit_lt hmid_lt hit1_lt hqt1_blk hqt_blk
  -- Helper: every `hc[i]` has a dart in `placedDarts P φ` with `.1 = hc[i]`!
  have hhc_placed : ∀ (i : ℕ) (hi : i < hc.length), ∃ y ∈ placedDarts P φ, y.1 = hc[i]'hi := fun i
    hi =>
    let d_in := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
    ⟨(d_in.2, d_in.1), ((hemb.holes_eq_bdry d_in).mp (hhc_bdry d_in (prev_pair_mem_listPairs
      hi))).2.2, rfl⟩
  have hshort_avoids : ∀ d ∈ shortList, d.1 ≠ hc[imid]'(by omega) := by
    intro d hd
    rcases List.mem_append.mp hd with hdF | hdA
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hdF
      have ht' : t < jt1 - jt := List.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0; rw [Nat.add_zero, hBs_fst it (by omega) _ hqt_blk]
        intro h; have := (List.Nodup.getElem_inj_iff hhc_nd).mp h; omega
      · obtain ⟨y, hy, hyf⟩ := hhc_placed imid (by omega)
        exact fun h => hfresh (jt + t) (by omega) (by omega) y hy (hyf.trans h.symm)
    · exact harc_avoids d hdA
  -- Prove `CyclicContour (HL L hL) shortList`!
  have hFarc_nd : F_arc.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    have := hq_inj (jt + a) (by have := List.mem_range.mp ha; omega)
      (jt + b) (by have := List.mem_range.mp hb; omega) heq
    omega
  have hdisj : ∀ x ∈ F_arc, x ∉ arc := by
    intro x hxF hxA
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hxF
    have ht' : t < jt1 - jt := List.mem_range.mp ht
    by_cases ht0 : t = 0
    · subst ht0; rw [Nat.add_zero] at hxA
      exact (harc_sub _ hxA).2 rfl
    · have hxs := (harc_sub _ hxA).1
      obtain ⟨blk, hblk, hxblk⟩ := List.mem_flatten.mp hxs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hblk
      obtain ⟨y, hy, hyf⟩ := hhc_placed i (by omega)
      exact hfresh (jt + t) (by omega) (by omega) y hy (hyf.trans (hBs_fst i (by omega) _
        hxblk).symm)
  have hshort_cyc : CyclicContour (HL L hL) shortList := by
    refine ⟨by intro h; have := List.append_eq_nil_iff.mp h; exact harc_ne this.2,
      List.nodup_append.mpr ⟨hFarc_nd, harc_nd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩, ?_⟩
    intro i hi
    have hlen_s : shortList.length = F_arc.length + arc.length := List.length_append
    have harc_pos : 0 < arc.length := List.length_pos_iff_ne_nil.mpr harc_ne
    by_cases hi1 : i + 1 < F_arc.length
    · have hm : (i + 1) % shortList.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [getElem_eq_of_eq' (Nat.mod_lt _ (by omega)) (by omega : i + 1 < shortList.length) hm]
      simp only [shortList, List.getElem_append_left (by omega : i < F_arc.length),
        List.getElem_append_left hi1, F_arc, List.getElem_map, List.getElem_range]
      left; rw [show jt + (i + 1) = (jt + i) + 1 by omega]; exact hq_step (jt + i) (by omega)
    · by_cases hiF : i < F_arc.length
      · have hm : (i + 1) % shortList.length = F_arc.length := by
          rw [show i + 1 = F_arc.length by omega, Nat.mod_eq_of_lt (by omega)]
        rw [getElem_eq_of_eq' (Nat.mod_lt _ (by omega)) (by omega : F_arc.length < shortList.length)
          hm]
        simp only [shortList, List.getElem_append_left hiF, List.getElem_append_right le_rfl,
          Nat.sub_self, F_arc, List.getElem_map, List.getElem_range]
        have h0 : arc[0]'harc_pos = q jt1 := by rw [← List.head_eq_getElem_zero]; exact harc_head
        rw [h0]; left
        have heq_idx : jt + i + 1 = jt1 := by omega
        rw [← heq_idx]; exact hq_step (jt + i) (by omega)
      · by_cases hi2 : i + 1 < shortList.length
        · have hm : (i + 1) % shortList.length = i + 1 := Nat.mod_eq_of_lt hi2
          rw [getElem_eq_of_eq' (Nat.mod_lt _ (by omega)) hi2 hm]
          simp only [shortList, List.getElem_append_right (by omega : F_arc.length ≤ i),
            List.getElem_append_right (by omega : F_arc.length ≤ i + 1)]
          have hsub : i + 1 - F_arc.length = (i - F_arc.length) + 1 := by omega
          have hlt_a : (i - F_arc.length) + 1 < arc.length := by omega
          rw [getElem_eq_of_eq' _ hlt_a hsub]
          exact harc_step (i - F_arc.length) hlt_a
        · have hm : (i + 1) % shortList.length = 0 := by
            rw [show i + 1 = shortList.length by omega, Nat.mod_self]
          rw [getElem_eq_of_eq' (Nat.mod_lt _ (by omega)) (by omega : 0 < shortList.length) hm]
          simp only [shortList, List.getElem_append_right (by omega : F_arc.length ≤ i),
            List.getElem_append_left (by omega : 0 < F_arc.length), F_arc, List.getElem_map,
            List.getElem_range, Nat.add_zero]
          have hlast_idx : i - F_arc.length = arc.length - 1 := by omega
          rw [getElem_eq_of_eq' _ (Nat.sub_lt harc_pos Nat.one_pos) hlast_idx]
          exact harc_last
  -- Apply `contradiction_escape_loop` to `shortList` and `q' := fun i => q (jt1 + i)` (length `jend
  -- - jt1`)!
  have hshort_rem : ∀ d ∈ shortList, d ∉ placedDarts P φ := by
    intro d hd; rcases List.mem_append.mp hd with hdF | hdA
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hdF
      exact hF_rem _ (hq_inF (jt + t) (by have := List.mem_range.mp ht; omega))
    · obtain ⟨blk, hblk, hdblk⟩ := List.mem_flatten.mp (harc_sub d hdA).1
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hblk
      exact (hBs_bv i (by omega)).in_rem d hdblk |>.2.1
  have hshort_darts : ∀ d ∈ shortList, d ∈ listOfDarts L := by
    intro d hd; rcases List.mem_append.mp hd with hdF | hdA
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hdF
      exact rxMemListDarts.mpr ⟨F, hFL, hq_inF (jt + t) (by have := List.mem_range.mp ht; omega)⟩
    · obtain ⟨blk, hblk, hdblk⟩ := List.mem_flatten.mp (harc_sub d hdA).1
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hblk
      exact (hBs_bv i (by omega)).in_rem d hdblk |>.1
  have hqend_not : q jend ∉ shortList := fun hm => hshort_avoids _ hm hqend_fst
  have hwalk_end : ∃ (p2 : ℕ → ℕ × ℕ) (k2 : ℕ),
      (HL L hL).isContour p2 k2 ∧ p2 0 = q jend ∧ p2 k2 ∈ placedDarts P φ ∧
      ∀ i ≤ k2, p2 i ∉ shortList := by
    obtain ⟨yp, hyp_p, hyp_fst⟩ := hhc_placed imid (by omega)
    have hqend_L : q jend ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, hq_inF jend hjend_lt⟩
    have hyp_orb : yp ∈ orbitMap (HL L hL).nodeMap.symm (q jend) := by
      rw [(HL L hL).nodeMap_permutes.orbitMap_symm (q jend)]
      change yp ∈ (HL L hL).node (q jend)
      rw [node_HL_eq_fiber hL hGN hqend_L]
      exact ⟨placedDarts_subset_listOfDarts hemb hyp_p, hyp_fst.trans hqend_fst.symm⟩
    obtain ⟨r, hr⟩ := hyp_orb
    refine ⟨fun i => ((HL L hL).nodeMap.symm ^ i) (q jend), r, ?_, by simp, by dsimp only; rwa [hr],
      fun i _ hm => ?_⟩
    · rw [(HL L hL).isContour_iff]; intro i _; right; rw [pow_succ', Equiv.Perm.mul_apply]
    · have hmem_node : ((HL L hL).nodeMap.symm ^ i) (q jend) ∈ (HL L hL).node (q jend) := by
        change _ ∈ orbitMap (HL L hL).nodeMap (q jend)
        rw [← (HL L hL).nodeMap_permutes.orbitMap_symm (q jend)]; exact ⟨i, rfl⟩
      exact hshort_avoids _ hm ((node_fst_eq hL hGN hqend_L hmem_node).trans hqend_fst)
  have hqt_in_short : q jt ∈ shortList :=
    List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩)
  have hqt1_in_short : q jt1 ∈ shortList :=
    List.mem_append_right _ (harc_head ▸ List.head_mem harc_ne)
  have hdw_short : ∃ (d₁ d₂ : ℕ × ℕ), d₁ ∈ shortList ∧ d₂ ∈ shortList ∧ d₁.1 ≠ d₂.1 ∧
      (∃ y₁ ∈ placedDarts P φ, y₁.1 = d₁.1) ∧ (∃ y₂ ∈ placedDarts P φ, y₂.1 = d₂.1) := by
    have h1 := hBs_fst it (by omega) _ hqt_blk
    have h2 := hBs_fst it1 (by omega) _ hqt1_blk
    have hne : (q jt).1 ≠ (q jt1).1 := by
      rw [h1, h2]; intro h; have := (List.Nodup.getElem_inj_iff hhc_nd).mp h; omega
    obtain ⟨y₁, hy₁, hy₁f⟩ := hhc_placed it (by omega)
    obtain ⟨y₂, hy₂, hy₂f⟩ := hhc_placed it1 (by omega)
    exact ⟨q jt, q jt1, hqt_in_short, hqt1_in_short, hne,
      ⟨y₁, hy₁, hy₁f.trans h1.symm⟩, ⟨y₂, hy₂, hy₂f.trans h2.symm⟩⟩
  exact contradiction_escape_loop hGN hRest hemb hshort_cyc hshort_rem hshort_darts
    (q := fun i => q (jt1 + i)) (j := jend - jt1)
    (fun i hi => by rw [show jt1 + (i + 1) = (jt1 + i) + 1 by omega]; exact hq_step (jt1 + i) (by
      omega))
    (by simpa using hqt1_in_short)
    (by rwa [Nat.add_sub_cancel' (Nat.le_of_lt hjt1_lt)])
    (by rwa [Nat.add_sub_cancel' (Nat.le_of_lt hjt1_lt)])
    hdw_short

/-! ## §4 Goal 3 (`no_duplicate_chord`) -/

/-- If a dart `d = (φ u, φ v)` of the new face `F` lies in block `B_i` of hole `C`
(at vertex `φ C[i] = φ u`), and `φ v ≠ φ C[(i + 1) % m]`, then `hasEdge P u v = false`! -/
theorem no_duplicate_chord
    {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {hc : List ℕ} (hhc_len : 3 ≤ hc.length)
    {i : ℕ} (hi : i < hc.length)
    {B : List (ℕ × ℕ)}
    (hbv : BlockValid L hL (placedDarts P φ) (hc[i]'hi)
      (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
      (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) B)
    {u v : ℕ} (hu : u < P.nv) (hv : v < P.nv)
    (hd_in : (φ u, φ v) ∈ B)
    (hne_next : φ v ≠ hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) :
    hasEdge P u v = false := by
  by_contra htrue
  have he : hasEdge P u v = true := by cases h : hasEdge P u v <;> simp_all
  unfold hasEdge at he
  obtain ⟨f, hf, hfe⟩ := List.any_eq_true.mp he
  unfold faceHasEdge at hfe
  obtain ⟨e, he_lp, he_eq⟩ := List.any_eq_true.mp hfe
  have he_map : (φ e.1, φ e.2) ∈ placedDarts P φ :=
    List.mem_flatten.mpr ⟨listPairs (f.map φ), List.mem_map.mpr ⟨f, hf, rfl⟩,
      by rw [listPairs_map]; exact List.mem_map.mpr ⟨e, he_lp, rfl⟩⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_eq
  rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hbv.in_rem _ hd_in).2.1 he_map
  · have hne_last : (φ e.2, φ e.1) ≠ (hc[i]'hi, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)))
    :=
      fun h => hne_next (congrArg Prod.snd h)
    exact block_not_bdry_of_ne_last hUniq hemb hbv hd_in hne_last he_map

end Kepler.Text.Tame.Static
