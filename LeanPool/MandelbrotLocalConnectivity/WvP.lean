/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvE
public import LeanPool.MandelbrotLocalConnectivity.WuA

/-!
# Waves, VIII: a fan of rays at a full continuum, and boxes

Package W4, E4 (`notes-review/WaveBd-blueprint.md`), the part without towers. `E` is a full
continuum in the filled Julia set, `α m`, `m : ℤ`, are the angles of rays that end in `E`,
increasing, with `α (m + N) = α m + 1`.
`F.R a b` is the region at `E` between the rays `α a` and `α b`.

* `Fan.meets`: a connected set off `E` and off finitely many rays is in a larger one that contains
  a point of a ray; `Fan.loc`: if it meets at most one class of the rays `α m`, it is in `R a
  (a+1)` or in `R (m-1) (m+1)`;
* `Fan.R_mono`, `Fan.R_meet`: regions in regions, regions that meet;
* **`Fan.boxes`**: let `G` be a map of a low strip into the complement of `E`, such that the
  points that `G` maps to the rays `α m` are near the points `a₀ + n`, `n : ℤ`, and only one class
  of rays occurs for each `n`; for `n = 0` it is that of `α 0`.
  Then `G` maps the box around `a₀ + n`, `|n| ≤ j`, into `R (-(j+1)) (j+1)`. (Neighbouring boxes
  overlap. So neither the order nor the number of the lifts of the rays is needed, and also not
  the orientation.)
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- a full continuum in the filled Julia set with a periodic family of rays -/
structure Fan (c : ℂ) (E : Set ℂ) (N : ℤ) (α : ℤ → ℝ) (z : ℤ → ℂ) : Prop where
  hc : c ∈ M
  cpt : IsCompact E
  conn : IsPreconnected E
  full : IsPreconnected Eᶜ
  sub : E ⊆ fill c
  mono : StrictMono α
  per : ∀ m k : ℤ, α (m + k * N) = α m + k
  mem : ∀ m, z m ∈ E
  land : ∀ m, Ld (Rb c) (α m) (z m)

namespace Fan
variable {c : ℂ} {E : Set ℂ} {N : ℤ} {α : ℤ → ℝ} {z : ℤ → ℂ} (F : Fan c E N α z)

/-- the region between the rays `α a`, `α b` -/
def R (_F : Fan c E N α z) (a b : ℤ) : Set ℂ := Rgn c E (z a) (z b) (α a) (α b)

include F

lemma rg {a b : ℤ} (h : a < b) (h' : b < a + N) : Rg2 c E (z a) (z b) (α a) (α b) :=
  ⟨F.hc, F.cpt, F.conn, F.full, F.sub, F.mem a, F.mem b, F.land a, F.land b, F.mono h, by
    have := F.mono h'; have h2 := F.per a 1; rw [one_mul] at h2; rw [h2] at this;
    simpa using this⟩

/-- an angle `α i + k` in the arc `(α a, α b)` -/
lemma ang_in {a b i k : ℤ} (h : α i + k ∈ Ioo (α a) (α b)) : a < i + k * N ∧ i + k * N < b := by
  rw [← F.per] at h; exact ⟨F.mono.lt_iff_lt.1 h.1, F.mono.lt_iff_lt.1 h.2⟩

/--
a connected set with a point of a ray of the arc, off `E` and the two rays, is in the region
-/
lemma in_R {a b : ℤ} (h : a < b) (h' : b < a + N) {Q : Set ℂ} (hQ : IsPreconnected Q)
    (h1 : Disjoint Q E) (h2 : Disjoint Q (ry (Rb c) (z a) (α a)))
    (h3 : Disjoint Q (ry (Rb c) (z b) (α b))) {θ v : ℝ} {k : ℤ} (hv : 0 < v)
    (hθ : θ + k ∈ Ioo (α a) (α b)) (hp : Rb c θ v ∈ Q) : Q ⊆ F.R a b :=
  by
  have h4 := (F.rg h h').ray_in hθ hv
  rw [(dynM F.hc).add _ _ hv] at h4
  unfold R; unfold Rgn at h4 ⊢
  rw [connectedComponentIn_eq h4]
  exact
    hQ.subset_connectedComponentIn hp fun w hw hw' =>
      hw'.elim (disjoint_left.1 h1 hw) fun h =>
        h.elim (disjoint_left.1 h2 hw) (disjoint_left.1 h3 hw)

lemma R_conn (a b : ℤ) : IsPreconnected (F.R a b) := isPreconnected_connectedComponentIn

lemma R_off (a b : ℤ) : Disjoint (F.R a b) E :=
  disjoint_left.2 fun _ hw hw' => connectedComponentIn_subset _ _ hw (Or.inl hw')

/-- the region does not meet the rays whose index is not between, modulo `N` -/
lemma R_ry {a b i : ℤ} (h : a < b) (h' : b < a + N)
    (hi : ∀ k : ℤ, ¬(a < i + k * N ∧ i + k * N < b)) :
    Disjoint (F.R a b) (ry (Rb c) (z i) (α i)) :=
  (F.rg h h').rys (F.land i) fun k hk => hi k (F.ang_in hk)

/-- the middle ray -/
lemma R_mid {a b : ℤ} (h : a < b) (h' : b < a + N) : Rb c ((α a + α b) / 2) 1 ∈ F.R a b :=
  (F.rg h h').mid

/-- **a region in a larger one**, with a shift by a multiple of `N` -/
lemma R_mono {a b a' b' k : ℤ} (h : a < b) (h1 : a' ≤ a + k * N) (h2 : b + k * N ≤ b')
    (h' : b' < a' + N) : F.R a b ⊆ F.R a' b' :=
  by
  have no : ∀ i, i = a' ∨ i = b' → ∀ k' : ℤ, ¬(a < i + k' * N ∧ i + k' * N < b) :=
    fun i hi k' ⟨g1, g2⟩ =>
    by
    have g3 : a' < i + (k' + k) * N := by rw [add_mul]; linarith
    have g4 : i + (k' + k) * N < b' := by rw [add_mul]; linarith
    have hN : 0 < N := by linarith
    rcases hi with rfl | rfl
    · have : 0 < (k' + k) * N := by linarith
      have : 0 < k' + k := by by_contra! h0; nlinarith
      nlinarith
    · have : (k' + k) * N < 0 := by linarith
      have : k' + k < 0 := by by_contra! h0; nlinarith
      nlinarith
  have ho : b < a + N := by linarith
  refine
    F.in_R (by linarith) h' (F.R_conn a b) (F.R_off a b) (F.R_ry h ho (no _ (Or.inl rfl)))
      (F.R_ry h ho (no _ (Or.inr rfl))) one_pos (k := k) ?_ (F.R_mid h ho)
  have g1 := F.mono.monotone h1; have g2 := F.mono.monotone h2; have g3 := F.mono h
  rw [F.per] at g1 g2
  constructor <;> linarith

/-- **regions that meet**: the arcs meet -/
lemma R_meet {a b a' b' : ℤ} (h : a < b) (h1 : b < a + N) (h' : a' < b') (h1' : b' < a' + N)
    (hm : (F.R a b ∩ F.R a' b').Nonempty) : ∃ k : ℤ, a + k * N < b' ∧ a' < b + k * N :=
  by
  by_contra hcon
  push Not at hcon
  have no : ∀ i, i = a ∨ i = b → ∀ k : ℤ, ¬(a' < i + k * N ∧ i + k * N < b') :=
    fun i hi k ⟨g1, g2⟩ => by
    have := hcon k
    rcases hi with rfl | rfl
    · linarith [this g2]
    · linarith [this (by linarith)]
  obtain ⟨p, p1, p2⟩ := hm
  have d1 := F.R_ry h' h1' (no _ (Or.inl rfl));
  have d2 := F.R_ry h' h1' (no _ (Or.inr rfl)); have d0 := F.R_off a' b'
  have h2 : F.R a' b' ⊆ F.R a b := by
    unfold R Rgn at p1
    change F.R a' b' ⊆ connectedComponentIn _ _
    rw [connectedComponentIn_eq p1]
    exact
      (F.R_conn a' b').subset_connectedComponentIn p2 fun w hw hw' =>
        hw'.elim (disjoint_left.1 d0 hw) fun h =>
          h.elim (disjoint_left.1 d1 hw) (disjoint_left.1 d2 hw)
  have h3 := h2 (F.R_mid h' h1')
  have h4 : ∃ k : ℤ, (α a' + α b') / 2 + k ∈ Ioo (α a) (α b) :=
    by
    by_contra h4; push Not at h4
    exact (F.rg h h1).ray h4 one_pos h3
  obtain ⟨k, k1, k2⟩ := h4
  have g := F.mono h'
  have e1 : α (a + -k * N) < α b' := by rw [F.per]; push_cast; linarith
  have e2 : α a' < α (b + -k * N) := by rw [F.per]; push_cast; linarith
  exact absurd (hcon (-k) (F.mono.lt_iff_lt.1 e1)) (not_le.2 (F.mono.lt_iff_lt.1 e2))

/--
**A connected set off `E` and off finitely many rays is in a larger one that contains a point of a
ray.**
-/
theorem meets (s : Finset ℤ) {Q : Set ℂ} (hQ : IsPreconnected Q) (hne : Q.Nonempty)
    (h1 : Disjoint Q E) (h2 : ∀ m ∈ s, Disjoint Q (ry (Rb c) (z m) (α m))) :
    ∃ V,
      IsPreconnected V ∧
        Q ⊆ V ∧
          Disjoint V E ∧
            (∀ m ∈ s, Disjoint V (ry (Rb c) (z m) (α m))) ∧ ∃ θ v, 0 < v ∧ Rb c θ v ∈ V :=
  by
  have X := dynM F.hc
  obtain ⟨p, hp⟩ := hne
  set W : Set ℂ := E ∪ ⋃ m ∈ s, ry (Rb c) (z m) (α m) with hW
  have hWc : IsClosed W :=
    F.cpt.isClosed.union (s.finite_toSet.isClosed_biUnion fun m _ => X.ry_closed (F.land m))
  have hQW : Q ⊆ Wᶜ := fun w hw hw' =>
    by
    rcases hw' with h | h
    · exact disjoint_left.1 h1 hw h
    · obtain ⟨m, hm, h⟩ := mem_iUnion₂.1 h; exact disjoint_left.1 (h2 m hm) hw h
  have hVW : connectedComponentIn Wᶜ p ⊆ Wᶜ := connectedComponentIn_subset _ _
  refine
    ⟨connectedComponentIn Wᶜ p, isPreconnected_connectedComponentIn,
      hQ.subset_connectedComponentIn hp hQW,
      disjoint_left.2 fun w hw h => hVW hw (Or.inl h), fun m hm =>
      disjoint_left.2 fun w hw h => hVW hw (Or.inr (mem_iUnion₂.2 ⟨m, hm, h⟩)), ?_⟩
  set V := connectedComponentIn Wᶜ p with hV
  by_contra hcon
  have hpV : p ∈ V := mem_connectedComponentIn (hQW hp)
  have hVf : V ⊆ fill c := fun w hw => by
    by_contra h
    obtain ⟨θ, u, hu, rfl⟩ := ray_pt F.hc h
    exact hcon ⟨θ, u, hu, hw⟩
  have h3 : Eᶜ ⊆ V :=
    by
    refine
      F.full.subset_of_closure_inter_subset hWc.isOpen_compl.connectedComponentIn
        ⟨p, disjoint_left.1 h1 hp, hpV⟩ ?_
    rintro w ⟨hw, hwE⟩
    rcases clos_comp W p hw with h | h | h
    · exact h
    · exact absurd h hwE
    · obtain ⟨m, hm, rfl | ⟨v, hv, rfl⟩⟩ := mem_iUnion₂.1 h
      · exact absurd (F.mem m) hwE
      · exact absurd (closure_minimal hVf (Tn.fill_compact F.hc).isClosed hw) (X.esc _ _ hv)
  exact X.esc 0 1 one_pos (hVf (h3 fun h => X.esc 0 1 one_pos (F.sub h)))

/-- every angle is between two neighbours -/
lemma between (θ : ℝ) : ∃ m : ℤ, θ ∈ Ico (α m) (α (m + 1)) := by
  have hb : ∃ b : ℤ, ∀ m : ℤ, α m ≤ θ → m ≤ b := by
    refine ⟨(⌊θ - α 0⌋ + 1) * N, fun m hm => ?_⟩
    by_contra! h
    have h1 := F.mono h
    have h2 := F.per 0 (⌊θ - α 0⌋ + 1)
    rw [zero_add] at h2; rw [h2] at h1
    have := Int.lt_floor_add_one (θ - α 0)
    push_cast at h1; linarith
  have hi : ∃ m : ℤ, α m ≤ θ := by
    refine ⟨⌊θ - α 0⌋ * N, ?_⟩
    have h2 := F.per 0 ⌊θ - α 0⌋
    rw [zero_add] at h2; rw [h2]
    linarith [Int.floor_le (θ - α 0)]
  obtain ⟨m, h1, h2⟩ := Int.exists_greatest_of_bdd hb hi
  exact ⟨m, h1, lt_of_not_ge fun h => by linarith [h2 (m + 1) h]⟩

/--
**A connected set that meets at most one class of the rays** is between two neighbours, or in the
region around that ray.
-/
theorem loc (hN : 2 < N) {Q : Set ℂ} (hQ : IsPreconnected Q) (hne : Q.Nonempty)
    (h1 : Disjoint Q E) {m₀ : ℤ}
    (h2 : ∀ m, ¬m ≡ m₀ [ZMOD N] → Disjoint Q (ry (Rb c) (z m) (α m))) :
    ∃ a b, a < b ∧ b ≤ a + 2 ∧ Q ⊆ F.R a b := by
  classical
  have X := dynM F.hc
  obtain ⟨V, v1, v2, v3, v4', θ, v, hv, hp⟩ :=
    F.meets ((Finset.Icc (-1) (N + 1)).filter fun m => ¬m ≡ m₀ [ZMOD N]) hQ hne h1
      fun m hm => h2 m (Finset.mem_filter.1 hm).2
  have v4 :
    ∀ m ∈ Finset.Icc (-1) (N + 1), ¬m ≡ m₀ [ZMOD N] → Disjoint V (ry (Rb c) (z m) (α m)) :=
    fun m hm h =>
    v4' m
      (Finset.mem_filter.2 ⟨hm, h⟩)
        -- move the angle to the first period
  obtain ⟨m, hm⟩ := F.between θ
  set k := -(m / N) with hk
  set m' := m + k * N with hm'
  have e0 : m' = m % N := by rw [hm', hk]; have :=
        Int.mul_ediv_add_emod m N; linarith [mul_comm N (m / N)]
  have r1 : 0 ≤ m' := e0 ▸ Int.emod_nonneg _ (by linarith)
  have r2 : m' < N := e0 ▸ Int.emod_lt_of_pos _ (by linarith)
  have hθ : θ + k ∈ Ico (α m') (α (m' + 1)) :=
    by
    have e1 : m' + 1 = (m + 1) + k * N := by rw [hm']; ring
    rw [e1, hm', F.per, F.per]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have mem : ∀ i, m' - 1 ≤ i → i ≤ m' + 2 → i ∈ Finset.Icc (-1) (N + 1) := fun i g1 g2 =>
    Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
  have nc : ∀ i j : ℤ, i ≡ m₀ [ZMOD N] → j ≡ m₀ [ZMOD N] → |i - j| < N → i = j :=
    fun i j g1 g2 g3 =>
    by
    have := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd (g2.trans g1.symm)) g3
    linarith
  by_cases c1 : m' ≡ m₀ [ZMOD N]
  · refine
      ⟨m' - 1, m' + 1, by linarith, by linarith,
        v2.trans
          (F.in_R (by linarith) (by linarith) v1 v3
            (v4 _ (mem _ le_rfl (by linarith)) fun h => ?_)
            (v4 _ (mem _ (by linarith) (by linarith)) fun h => ?_) hv (k := k)
            ⟨(F.mono (by linarith : m' - 1 < m')).trans_le hθ.1, hθ.2⟩ hp)⟩
    · have := nc _ _ h c1 (by rw [abs_lt]; constructor <;> linarith); linarith
    · have := nc _ _ h c1 (by rw [abs_lt]; constructor <;> linarith); linarith
  · have d1 := v4 _ (mem m' (by linarith) (by linarith)) c1
    have hθ1 : α m' < θ + k :=
      lt_of_le_of_ne hθ.1 fun e =>
        by
        refine disjoint_left.1 d1 hp (Or.inr ⟨v, hv, ?_⟩)
        show Rb c (α m') v = _
        rw [e, X.add _ _ hv]
    by_cases c2 : m' + 1 ≡ m₀ [ZMOD N]
    · refine
        ⟨m', m' + 2, by linarith, le_rfl,
          v2.trans
            (F.in_R (by linarith) (by linarith) v1 v3 d1
              (v4 _ (mem _ (by linarith) le_rfl) fun h => ?_) hv (k := k)
              ⟨hθ1, hθ.2.trans (F.mono (by linarith))⟩ hp)⟩
      have := nc _ _ h c2 (by rw [abs_lt]; constructor <;> linarith); linarith
    · exact
        ⟨m', m' + 1, by linarith, by linarith,
          v2.trans
            (F.in_R (by linarith) (by linarith) v1 v3 d1
              (v4 _ (mem _ (by linarith) (by linarith)) c2) hv (k := k) ⟨hθ1, hθ.2⟩ hp)⟩

/-- the box at `a₀ + n` in the strip of height `δ` -/
def Bo (a₀ δ : ℝ) (n : ℤ) : Set ℂ := Ioo (a₀ + n - 9 / 10) (a₀ + n + 9 / 10) ×ℂ Ioo 0 δ

omit F in
lemma bo_conn (a₀ δ : ℝ) (n : ℤ) : IsPreconnected (Bo a₀ δ n) :=
  (((convex_Ioo _ _).linear_preimage reLm).inter
      ((convex_Ioo _ _).linear_preimage imLm)).isPreconnected

/-- **The boxes.** -/
theorem boxes {G : ℂ → ℂ} {a₀ δ : ℝ} (hδ : 0 < δ) (hG : ContinuousOn G {w | w.im ∈ Ioo 0 δ})
    (hE : ∀ w, w.im ∈ Ioo 0 δ → G w ∉ E)
    (near :
      ∀ w,
        w.im ∈ Ioo 0 δ →
          ∀ m v, 0 < v → G w = Rb c (α m) v → ∃ n : ℤ, |w.re - (a₀ + n)| < 1 / 10)
    (one :
      ∀ w w',
        w.im ∈ Ioo 0 δ →
          w'.im ∈ Ioo 0 δ →
            ∀ m m' v v',
              0 < v →
                0 < v' →
                  G w = Rb c (α m) v →
                    G w' = Rb c (α m') v' →
                      ∀ n : ℤ,
                        |w.re - (a₀ + n)| < 1 / 10 →
                          |w'.re - (a₀ + n)| < 1 / 10 → m ≡ m' [ZMOD N])
    (zero : ∃ w v, w.im ∈ Ioo 0 δ ∧ |w.re - a₀| < 1 / 10 ∧ 0 < v ∧ G w = Rb c (α 0) v)
    (j : ℕ) :
    2 * (j + 1 : ℤ) < N → ∀ n : ℤ, |n| ≤ j → G '' Bo a₀ δ n ⊆ F.R (-(j + 1)) (j + 1) :=
  by
  have low : ∀ n : ℤ, ∀ w ∈ Bo a₀ δ n, w.im ∈ Ioo 0 δ := fun n w hw => (mem_reProdIm.1 hw).2
  have conn : ∀ n : ℤ, IsPreconnected (G '' Bo a₀ δ n) := fun n =>
    (bo_conn a₀ δ n).image _ (hG.mono (low n))
  have offE : ∀ n : ℤ, Disjoint (G '' Bo a₀ δ n) E := fun n =>
    disjoint_left.2
      (by rintro _ ⟨w, hw, rfl⟩; exact hE w (low n w hw))
        -- the hits in a box are near its center
  have cen :
    ∀ n : ℤ,
      ∀ w ∈ Bo a₀ δ n, ∀ m v, 0 < v → G w = Rb c (α m) v → |w.re - (a₀ + n)| < 1 / 10 :=
    fun n w hw m v hv e =>
    by
    obtain ⟨n', h'⟩ := near w (low n w hw) m v hv e
    have h1 := (mem_reProdIm.1 hw).1
    have h2 := abs_lt.1 h'
    have h3 : (-1 : ℝ) < ((n' - n : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have h4 : ((n' - n : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.2, h2.1]
    have h3 : (-1 : ℤ) < n' - n := by exact_mod_cast h3
    have h4 : n' - n < (1 : ℤ) := by exact_mod_cast h4
    obtain rfl : n' = n := by omega
    exact h'
  have ryoff :
    ∀ n m : ℤ,
      (∀ w ∈ Bo a₀ δ n, ∀ v, 0 < v → G w ≠ Rb c (α m) v) →
        Disjoint (G '' Bo a₀ δ n) (ry (Rb c) (z m) (α m)) :=
    fun n m h =>
    disjoint_left.2
      (by
        rintro _ ⟨w, hw, rfl⟩ (h' | ⟨v, hv, h'⟩)
        · exact hE w (low n w hw) (h' ▸ F.mem m)
        · exact h w hw v hv h'.symm)
  intro hj
  induction j with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by simpa using hn
    obtain ⟨w, v, w1, w2, hv, w3⟩ := zero
    have hwB : w ∈ Bo a₀ δ 0 :=
      mem_reProdIm.2 ⟨by have := abs_lt.1 w2; push_cast; constructor <;> linarith, w1⟩
    have off :
      ∀ m : ℤ, m = -1 ∨ m = 1 → Disjoint (G '' Bo a₀ δ 0) (ry (Rb c) (z m) (α m)) :=
      fun m hm =>
      ryoff 0 m fun w' hw' v' hv' e =>
        by
        have h1 :=
          one w w' w1 (low 0 w' hw') 0 m v v' hv hv' w3 e 0 (by simpa using w2)
            (cen 0 w' hw' m v' hv' e)
        have h2 :=
          Int.eq_zero_of_abs_lt_dvd h1.dvd
            (by push_cast at hj; rcases hm with rfl | rfl <;> simp <;> linarith)
        rcases hm with rfl | rfl <;> simp at h2
    have :=
      F.in_R (a := -1) (b := 1) (by norm_num) (by push_cast at hj; linarith) (conn 0)
        (offE 0) (off _ (Or.inl rfl)) (off _ (Or.inr rfl)) hv (k := 0) (θ := α 0)
        (by rw [Int.cast_zero, add_zero]; exact ⟨F.mono (by norm_num), F.mono (by norm_num)⟩)
        (w3 ▸ mem_image_of_mem G hwB)
    simpa using this
  | succ j ih =>
    have hj' : 2 * (j + 1 : ℤ) < N := by push_cast at hj; linarith
    have ih := ih hj'
    intro n hn
    by_cases hn' : |n| ≤ j
    · refine (ih n hn').trans (F.R_mono (k := 0) (by linarith) ?_ ?_ ?_) <;>
          push_cast at hj ⊢ <;>
        linarith
          -- the neighbour towards 0
    obtain ⟨n₁, h1, h2⟩ : ∃ n₁ : ℤ, |n₁| ≤ j ∧ (n = n₁ + 1 ∨ n = n₁ - 1) :=
      by
      push_cast at hn
      rcases le_or_gt 0 n with h | h
      · rw [abs_of_nonneg h] at hn hn';
        exact ⟨n - 1, by rw [abs_of_nonneg] <;> omega, Or.inl (by ring)⟩
      · rw [abs_of_neg h] at hn hn'; exact ⟨n + 1, by rw [abs_le]; omega, Or.inr (by ring)⟩
    have hov : (Bo a₀ δ n₁ ∩ Bo a₀ δ n).Nonempty :=
      by
      refine
        ⟨⟨a₀ + (n₁ + n) / 2, δ / 2⟩, mem_reProdIm.2 ⟨?_, ?_, ?_⟩,
          mem_reProdIm.2 ⟨?_, ?_, ?_⟩⟩
      · rcases h2 with rfl | rfl <;> push_cast <;> constructor <;> linarith
      · simp only; linarith
      · simp only; linarith
      · rcases h2 with rfl | rfl <;> push_cast <;> constructor <;> linarith
      · simp only; linarith
      · simp only; linarith
    obtain ⟨p, p1, p2⟩ := hov
    obtain ⟨m₀, hm₀⟩ :
      ∃ m₀ : ℤ, ∀ m, ¬m ≡ m₀ [ZMOD N] → ∀ w ∈ Bo a₀ δ n, ∀ v, 0 < v → G w ≠ Rb c (α m) v :=
      by
      by_cases hh : ∃ m, ∃ w ∈ Bo a₀ δ n, ∃ v, 0 < v ∧ G w = Rb c (α m) v
      · obtain ⟨m₀, w, hw, v, hv, e⟩ := hh
        exact
          ⟨m₀, fun m hm w' hw' v' hv' e' =>
            hm
              (one w' w (low n w' hw') (low n w hw) m m₀ v' v hv' hv e' e n
                (cen n w' hw' m v' hv' e') (cen n w hw m₀ v hv e))⟩
      · exact ⟨0, fun m _ w hw v hv e => hh ⟨m, w, hw, v, hv, e⟩⟩
    obtain ⟨a, b, hab, hab', hR⟩ :=
      F.loc (by push_cast at hj; linarith) (conn n) ⟨_, mem_image_of_mem G p2⟩ (offE n)
        fun m hm => ryoff n m (hm₀ m hm)
    obtain ⟨k, k1, k2⟩ :=
      F.R_meet hab (by push_cast at hj; linarith) (by linarith) (by linarith)
        ⟨G p, hR (mem_image_of_mem G p2), ih n₁ h1 (mem_image_of_mem G p1)⟩
    refine hR.trans (F.R_mono (k := k) hab ?_ ?_ ?_) <;> push_cast at hj ⊢ <;> linarith
end Fan

end MLC.Wv
