/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GrA
public import LeanPool.MandelbrotLocalConnectivity.RgI
public import LeanPool.MandelbrotLocalConnectivity.RgG
public import LeanPool.MandelbrotLocalConnectivity.TnOF
public import LeanPool.MandelbrotLocalConnectivity.TnID

/-! # Outer and inner centers of a chain: package T10 of `notes-review/AL-blueprint-B.md`, V

`Nc.Chain c N n t t' ρ y`: levels `1, …, N`; the centers are the orbits of `y 1, …, y (N - 1)`,
and `p = n (N - 1)`.
* `outer`: at a center of a level `k < N - 1` the return map fixes all rays at a time `n k < p`.
  This is the hypothesis of `growth`.
* `exists_nest`: the hypotheses can be met. For the parameter of period doubling there is a chain
  of every length, and so a nest of `2 ^ N` flowers with `2` petals.
* `inner`: **no point besides `z` that is ever mapped to a center separates a center `z` of the
  level `N - 1` from a flower that it faces** (`AL-proof.md`, 3.5(b)).

*Proof of `inner`.* The flower and `z` are in one little Julia set `L` of the level `N - 1`
(`inner_petal`): in the gap at `z` that contains the flower there is a flower `C'` in a strip at
`z`, and if it is another one, its cusp separates `z` from the first one (`Lv.sep_gap`), so `z`
does not face it.
A point `w` that separates `z` from the flower is a cut point of `L`. But `w` is mapped to a
center in `L`, that is, of the level `N - 1`; and such points are no cut points (`cut_pre`). -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Gr
open MLC.StarRot MLC.Prim MLC.Nc MLC.Rg MLC.Tun MLC.Btt

/-- a connected set off `y` is on one side of `y` -/
lemma conn_no_sep {r : ℝ → ℝ → ℂ} {F : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r F P g)
    {Q : Set ℂ} (hQ : IsPreconnected Q) (hQF : Q ⊆ F) {y z w : ℂ} (hy : y ∈ F) (hyQ : y ∉ Q)
    (hz : z ∈ Q) (hw : w ∈ Q) {x α : ℝ} (hx : Ld r x z) (hα : Ld r α w) :
    ¬SepA r y (An r z) (An r w) :=
  by
  rintro ⟨u, v, u1, v1, huv, hvu, h1, h2⟩
  obtain ⟨k, hk⟩ := h1 x hx
  have hT : IsPreconnected (ry r z x ∪ Q ∪ ry r w α) :=
    ((X.ry_conn hx).union z (Or.inl rfl) hz hQ).union w (Or.inr hw) (Or.inl rfl)
      (X.ry_conn hα)
  have dis : ∀ s, Ld r s y → Disjoint (ry r z x ∪ Q ∪ ry r w α) (ry r y s) := fun s hs =>
    ((X.ry_disj (hQF hz) hy hx hs fun h => hyQ (h ▸ hz)).union_left
          (disjoint_left.2 fun b hb hb' => hyQ (X.mem_K_ry (hQF hb) hb' ▸ hb))).union_left
      (X.ry_disj (hQF hw) hy hα hs fun h => hyQ (h ▸ hw))
  have h3 :=
    Rg.arc_of X.toEx RayL.janiszewski hy u1 v1 huv hvu hT (dis u u1) (dis v v1) one_pos
      one_pos hk
      (Or.inl
        (Or.inl (by rw [X.toEx.add _ _ one_pos]; exact Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)))
      (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  exact
    InA.not (A := { α }) (singleton_nonempty _)
      (fun s hs => by rw [mem_singleton_iff.1 hs]; exact h3) fun s hs => by
      rw [mem_singleton_iff.1 hs]; exact h2 α hα

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the hypothesis of `growth` holds at the outer centers -/
theorem outer (C : Chain c N n t t' ρ y) {p : ℕ} (hp : p = n (N - 1)) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k + 1 < N) (i : ℕ) :
    ∃ m,
      0 < m ∧
        m < p ∧
          m ∣ p ∧
            (f c)^[m] ((f c)^[i] (y k)) = (f c)^[i] (y k) ∧
              ∀ x, Ld (Btt.Rb c) x ((f c)^[i] (y k)) → ∃ l : ℤ, 2 ^ m * x = x + l :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv k h1 (by omega)
  have hdvd : ∀ d, k + d ≤ N → n k ∣ n (k + d) := fun d => by
    induction d with
    | zero => exact fun _ => dvd_rfl
    | succ d ih => exact fun h => (ih (by omega)).trans (C.lt (k + d) (by omega)).2
  refine ⟨n k, L.hn, hp ▸ S.mono (by omega) (by omega), ?_, ?_, fun x hx => ?_⟩
  · have := hdvd (N - 1 - k) (by omega)
    rwa [show k + (N - 1 - k) = N - 1 by omega, ← hp] at this
  · rw [iter_add, Nat.add_comm, ← iter_add, L.fix]
  · obtain ⟨j, -, ⟨l, rfl⟩, -⟩ := L.rays (S.sat k h1 (by omega)) hx
    obtain ⟨l', hl'⟩ :=
      LitRen.pow_eq_mod L.A.C.perAng (i := n k + j) (j := j) (by rw [Nat.add_mod_left])
    exact
      ⟨l' + 2 ^ n k * l - l, by rw [mul_add, ← mul_assoc, ← pow_add, hl']; push_cast; ring⟩

/-- no center is in a little Julia set of the last level -/
lemma cen_off (C : Chain c N n t t' ρ y) {z : ℂ} (hz : z ∈ Cen c N y) (k : ℕ) :
    z ∉ (f c)^[k] '' Kn c (n N) := fun h =>
  by
  obtain ⟨hp, hd, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  obtain ⟨q, hq⟩ := hd
  have : NeZero (n (N - 1)) := ⟨hp.ne'⟩
  have : NeZero q := ⟨fun h => by rw [h, mul_zero] at hq; omega⟩
  have hqm : q * n (N - 1) = n N := by rw [hq, mul_comm]
  obtain ⟨θ, H⟩ := nestEx c _ n t t' ρ y C (n (N - 1)) q rfl hqm
  refine H.z_off _ hz ((k : ℕ) : Nc.Pt (n (N - 1)) q) ?_
  rw [ZMod.val_natCast, congrArg (Kn c) hqm, congrArg (k % ·) hqm, ← image_mod T.cyc];
  exact h

/--
an inner center and a flower that it faces are in one little Julia set of the level `N - 1`
-/
theorem inner_petal (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {i e : ℕ}
    (hz :
      ∃ x α,
        Ld (Btt.Rb c) x ((f c)^[i] (y (N - 1))) ∧
          Ld (Btt.Rb c) α ((f c)^[e] (y N)) ∧
            ∀ s, (∃ e, Ld (Btt.Rb c) s ((f c)^[e] (y N))) → s ∉ Ioo (min x α) (max x α)) :
    ∃ l < n (N - 1),
      (f c)^[i] (y (N - 1)) ∈ (f c)^[l] '' Kn c (n (N - 1)) ∧
        (f c)^[e] (y N) ∈ (f c)^[l] '' Kn c (n (N - 1)) :=
  by
  obtain ⟨x, α, hx, hα, hn⟩ := hz
  obtain ⟨y', K, S⟩ := exists_nst C
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hx ⊢
  have L := S.lv M (by omega) (by omega)
  have L₂ := S.lv (M + 1) (by omega) le_rfl
  have hlt := S.mono (Nat.lt_succ_self M) le_rfl
  have hfix := S.fix (Nat.lt_succ_self M)
  have T : Pet c (n M) (y M) (K M) :=
    by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    exact exists_pet (C.po M' (by omega)) (C.mem M' (by omega)).1 (C.mem M' (by omega)).2 L
  obtain ⟨l, hl, e1, e2⟩ :=
    L.exists_gap (S.sat M (by omega) (by omega)) (i₀ := i) (S.y_fill (by omega) le_rfl e)
      (L.orb_ne L₂ hlt e i)
      ⟨α, hα⟩
        -- the flower in the strip `l` is the given one
  have key : e % n M = l := by
    by_contra hne
    have h1 := L.in_strip L₂ hlt e
    have h2 : (f c)^[e] (y (M + 1)) ∉ Sp c (n M) (t M) (t' M) (y M) (y' M) l := fun h =>
      disjoint_left.1 (L.strip_disj hne (Nat.mod_lt _ L.hn) hl) h1 h
    have h3 : (f c)^[e] (y (M + 1)) ≠ (f c)^[l] (y' M) := fun h =>
      by
      have h4 := congrArg (f c)^[n M - l] h
      rw [iter_add, iter_add, Nat.sub_add_cancel hl.le, L.map'] at h4
      exact L.orb_ne L₂ hlt _ 0 h4
    obtain ⟨s, s1, s2⟩ :=
      sep_btw L.dyn.toEx (L.sep_gap L₂ hlt hfix hl (S.y_fill (by omega) le_rfl e) h2 h3 e2)
        (s := α) (t := x) hα (by rw [e1]; exact hx)
    exact hn s ⟨l, s1⟩ (by rw [min_comm, max_comm]; exact s2)
  have h1 : (f c)^[e] (y (M + 1)) = (f c)^[l] (y (M + 1)) := by
    rw [S.eq_iff (Nat.lt_succ_self M), key, Nat.mod_eq_of_lt hl]
  have h2 : (f c)^[(l + 1) % n M] '' Kn c (n M) = (f c)^[l] '' K M := by
    rw [← image_mod T.cyc, T.succ]
  refine ⟨(l + 1) % n M, Nat.mod_lt _ L.hn, ?_, ?_⟩
  · rw [h2, ← e1]; exact mem_image_of_mem _ L.I.ymem
  · rw [h2, h1]; exact mem_image_of_mem _ ((L.K_sub L₂ hlt).1 L₂.I.ymem)

/-- **no preimage of a center separates an inner center from a flower that it faces** -/
theorem inner (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p = n (N - 1)) {K : Pt p q → Set ℂ} {θ : Pt p q → ℝ}
    (H : Nest c (Btt.Rb c) p q K (fun j => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)) {i : ℕ}
    {j : ZMod p}
    (hj :
      Adj (Btt.Rb c) (fun j : ZMod p => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)
        ((f c)^[i] (y (N - 1))) j)
    {w : ℂ} (hw : w ≠ (f c)^[i] (y (N - 1))) {s : ℕ} (hs : (f c)^[s] w ∈ Cen c N y) :
    ¬SepA (Btt.Rb c) w (An (Btt.Rb c) ((f c)^[i] (y (N - 1))))
        (An (Btt.Rb c) ((f c)^[(j - 1).val] (y N))) :=
  by
  obtain ⟨g, X⟩ := H.dyn
  obtain ⟨x, l, hx, rfl, m, hm⟩ := hj
  have hα := X.ld_add m (H.land l)
  have C' := chain_pred C hN
  obtain ⟨y', K', S⟩ := exists_nst C
  have L := S.lv (N - 1) (by omega) (by omega)
  obtain ⟨l', hl', z1, z2⟩ :=
    inner_petal C hN (i := i) (e := (fl l - 1).val)
      ⟨x, _, hx, hα, fun s ⟨e, he⟩ =>
        hm s
          (Or.inl
            ⟨(e : ZMod p) + 1,
              by
              obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
              have h1 :
                (f c)^[((e : ZMod p) + 1 - 1).val] (y (M + 1)) = (f c)^[e] (y (M + 1)) := by
                rw [S.cast_iff hp, ZMod.natCast_zmod_val]; ring
              beta_reduce; rw [h1]; exact he⟩)⟩
  set P := (f c)^[l'] '' Kn c (n (N - 1)) with hP
  have hPF : P ⊆ fill c := by
    rintro _ ⟨u, hu, rfl⟩
    rw [L.kn] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact X.mem_iter (X.mem_iter (L.I.sub hv) _) _
  have hwF : w ∈ fill c := fill_iter s (H.z_sub hs)
  have hwa : (f c)^[(fl l - 1).val] (y N) ≠ w := fun e => off_petal H s hs l (e ▸ H.mem l)
  by_cases hwP : w ∈ P
  · have hc : IsPreconnected (P \ { w }) :=
      by
      obtain ⟨k, h1, h2, e, he⟩ := id hs
      rcases Nat.lt_or_ge k (N - 1) with h3 | h3
      · refine absurd ?_ (cen_off C' (z := (f c)^[s] w) ⟨k, h1, h3, e, he⟩ (s + l'))
        obtain ⟨u, hu, rfl⟩ := hwP
        exact ⟨u, hu, by rw [iter_add]⟩
      · obtain rfl : k = N - 1 := by omega
        exact cut_pre C hN s hl' hwP ⟨e, he⟩
    exact
      conn_no_sep X hc (sdiff_subset.trans hPF) hwF (fun h => h.2 rfl) ⟨z1, hw.symm⟩
        ⟨z2, hwa⟩ hx hα
  · obtain ⟨-, -, -, ⟨K₂, T⟩, -⟩ := lvl_facts C'
    exact conn_no_sep X (T.conn_i l').isPreconnected hPF hwF hwP z1 z2 hx hα

end MLC.Gr
