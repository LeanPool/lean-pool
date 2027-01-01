/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZB
public import LeanPool.MandelbrotLocalConnectivity.NcG

/-! # True arcs, I: the arc in the plane and the disks around it

For a chain with the levels `N + 1`, `N + 2` (`N ≥ 0`), `p = n N`, `m = n (N + 1)`, `m' = n (N +
2)`: the bush `X = Bsh c p m 1` at the critical value with the base point `α = y (N + 1)`, and in
it the bush `Y₀ = Bsh c m m' 1` with the base point `v = y (N + 2)`.
The *true arc* of the ray `θ ∈ (t, t')` at `v`: up the ray `t = t (N + 1)` from `α`, along an
equipotential to `θ`, down to `v`.

* `ang_off`: a ray that lands outside the sector of `α` has no angle in `[t, t')`;
* `base_off`: the base points of the other bushes in `X` are outside the sector;
* `earc`: the arc; `ODk`, `WDk`: the plane less the other bushes with one ray at each; the
  components of `α` are simply connected and contain the arc. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Pt MLC.Rg
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Bus

/-! ## 1. Angles -/

section lv
variable {c α α' : ℂ} {m : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c m t t' α α' K)
include L

/-- another strip at `α` is outside the sector -/
lemma strip_sec {i : ℕ} (h0 : 0 < i) (hi : i < m) (hα : (f c)^[i] α = α) : Disjoint (Sp c m t t' α
    α' i) (Sec (Rb c) α t t') := by
  have X := L.dyn
  have C := L.A.C
  have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
  rw [disjoint_left]
  intro z hz hz'
  have h1 : Sp c m t t' α α' i ⊆ Sec (Rb c) α t t' := by
    refine comp_sub (X.avoid C.mem (by linarith) (θ := (t + t') / 2) ⟨by linarith, by linarith⟩
        one_pos) (Lv.strip_conn i) (fun w hw h2 => ?_) hz hz'
    have a1 := L.star_strip hi.le (j := 0) C.land
    have a2 := L.star_strip hi.le (j := 0) C.land'
    rcases h2 with h2 | h2
    · exact disjoint_left.1 a1 hw h2
    · exact disjoint_left.1 a2 hw h2
  have hd := L.δ_pos i
  -- the angles `2^i t + x` are in `(t, t')` modulo 1, for all small `x > 0`
  have h3 : ∀ x, 0 < x → x < 2 ^ i * ((t' - t) / 2 ^ m) → ∃ k : ℤ, 2 ^ i * t + x + k ∈ Ioo t t' :=
      fun x a b =>
    X.angle_sec Tn.hyps.jan C.mem p2 (by linarith) C.land C.land' one_pos (h1 (L.near a b one_pos))
  have hl : Ld (Rb c) (2 ^ i * t) α := by have := L.ld_u i; rwa [hα] at this
  set u := (2 : ℝ) ^ i * t with hu
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, t ≤ u + k ∧ u + k < t + 1 := by
    obtain ⟨k, ⟨h4, h5⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos u t
    exact ⟨k, by simpa using h4, by simpa using h5⟩
  have hlk : Ld (Rb c) (u + k) α := X.ld_add k hl
  have hne : u + k ≠ t := fun e => C.exact i h0 hi (-k) (by push_cast; linarith)
  have k3 : t < u + k := lt_of_le_of_ne k1 (Ne.symm hne)
  have k4 : t' ≤ u + k := not_lt.1 fun h => C.none _ ⟨k3, h⟩ hlk
  obtain ⟨x, x1, x2, x3⟩ : ∃ x : ℝ, 0 < x ∧ x < 2 ^ i * ((t' - t) / 2 ^ m)
        ∧ x < t + 1 - (u + k) := ⟨min (2 ^ i * ((t' - t) / 2 ^ m)) (t + 1 - (u + k))
        / 2, by have := lt_min hd (by linarith : 0 < t + 1 - (u + k)); linarith,
        by have := min_le_left (2 ^ i * ((t' - t) / 2 ^ m)) (t + 1 - (u + k)); linarith,
        by have := min_le_right (2 ^ i * ((t' - t) / 2 ^ m)) (t + 1 - (u + k)); linarith⟩
  obtain ⟨l, l1, l2⟩ := h3 x x1 x2
  have e1 : (l : ℝ) - k < 0 := by linarith
  have e2 : (-1 : ℝ) < l - k := by linarith
  have e1 : l - k < 0 := by exact_mod_cast e1
  have e2 : -1 < l - k := by exact_mod_cast e2
  omega

end lv

/-! ## 2. The arc -/

/-! ## 3. The plane less sets with a ray at each -/

section slit
variable {ι : Type*} [Finite ι] {c : ℂ} {A : ι → Set ℂ} {z : ι → ℂ} {φ : ι → ℝ}

/-- the points of potential `≥ 1`, the sets `A i`, and a ray at each of them -/
def SltR (c : ℂ) (A : ι → Set ℂ) (z : ι → ℂ) (φ : ι → ℝ) : Set ℂ :=
  {w | 1 ≤ Gr c w} ∪ ⋃ i, (A i ∪ ry (Rb c) (z i) (φ i))

/-- Compact sets and their landing rays in the slit construction. -/
structure SltD (c : ℂ) (A : ι → Set ℂ) (z : ι → ℂ) (φ : ι → ℝ) : Prop where
  X : Dyn (Rb c) (fill c) (f c) (Gr c)
  cpt : ∀ i, IsCompact (A i)
  conn : ∀ i, IsPreconnected (A i)
  mem : ∀ i, z i ∈ A i
  land : ∀ i, Ld (Rb c) (φ i) (z i)

variable (H : SltD c A z φ)
include H

omit [Finite ι] in
lemma SltD.unb (i : ι) : ¬Bornology.IsBounded (ry (Rb c) (z i) (φ i)) := fun hb =>
  by
  obtain ⟨T, hT⟩ := H.X.inf _ hb
  exact
    hT (φ i) (max T 1) (le_max_left _ _) (lt_of_lt_of_le one_pos (le_max_right _ _))
      (Or.inr ⟨_, mem_Ioi.2 (lt_of_lt_of_le one_pos (le_max_right _ _)), rfl⟩)

lemma SltD.closed : IsClosed (SltR c A z φ) :=
  (isClosed_le continuous_const H.X.gc).union
    (isClosed_iUnion_of_finite fun i => (H.cpt i).isClosed.union (H.X.ry_closed (H.land i)))

lemma SltD.nd (hc : c ∈ M) {x : ℂ} (hx : x ∉ SltR c A z φ) :
    Nd (connectedComponentIn (SltR c A z φ)ᶜ x) :=
  by
  refine
    ⟨H.closed.isOpen_compl.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hx,
      (Btt.level_bdd c 1).subset ((connectedComponentIn_subset _ _).trans fun w hw => ?_),
      Nc.sc_comp H.closed (fun w hw => ?_) hx⟩
  · exact le_of_lt (not_le.1 fun h => hw (Or.inl (show 1 ≤ Gr c w from h)))
  · rcases hw with hw | hw
    · have hw : 1 ≤ Gr c w := hw
      obtain ⟨θ, hθ⟩ := RayL.exists_ray (Btt.boett hc) (z := w) (by linarith)
      have hθ : Rb c θ (Gr c w) = w := hθ.symm
      refine
        ⟨(fun s => Rb c θ s) '' Ici (Gr c w), ?_, ⟨_, self_mem_Ici, hθ⟩,
          isPreconnected_Ici.image _ ?_, fun hb => ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        have hs : Gr c w ≤ s := hs
        refine Or.inl ?_
        change 1 ≤ Gr c (Rb c θ s)
        rw [H.X.gr _ _ (by linarith)]; linarith
      · exact
          H.X.cont.comp (f := fun s : ℝ => (θ, s)) (by fun_prop) fun s hs =>
            ⟨mem_univ _, mem_Ioi.2 (by have : Gr c w ≤ s := hs; linarith)⟩
      · obtain ⟨T, hT⟩ := H.X.inf _ hb
        exact
          hT θ (max T (Gr c w)) (le_max_left _ _)
            (lt_of_lt_of_le (by linarith) (le_max_right _ _))
            ⟨_, mem_Ici.2 (le_max_right _ _), rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact
        ⟨A i ∪ ry (Rb c) (z i) (φ i),
          (subset_iUnion (fun i => A i ∪ ry (Rb c) (z i) (φ i)) i).trans subset_union_right,
          hi, (H.conn i).union (z i) (H.mem i) (Or.inl rfl) (H.X.ry_conn (H.land i)),
          fun hb => H.unb i (hb.subset subset_union_right)⟩

omit [Finite ι] in
/-- a set of `fill c` that avoids the `A i` avoids `SltR` -/
lemma SltD.off {w : ℂ} (hw : w ∈ fill c) (h : ∀ i, w ∉ A i) : w ∉ SltR c A z φ := by
  rintro (h1 | h1)
  · have h1 : 1 ≤ Gr c w := h1
    rw [H.X.gK w hw] at h1; linarith
  · obtain ⟨i, h2 | h2 | ⟨u, hu, h2⟩⟩ := mem_iUnion.1 h1
    · exact h i h2
    · exact h i (mem_singleton_iff.1 h2 ▸ H.mem i)
    · exact H.X.esc _ _ hu (h2 ▸ hw)

end slit

/-! ## 4. The two domains for a chain -/

section chain
variable {c : ℂ} {n : ℕ → ℕ} {N : ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the bushes of level `N` other than that of the critical value -/
abbrev I₁ (n : ℕ → ℕ) (N : ℕ) := {i : ℕ // i < n N ∧ i % n N ≠ 1 % n N}
/-- the holes other than `k`: bushes of level `N + 1` in the bush `1` -/
abbrev I₂ {q : ℕ} (k : ZMod q) := {j : ZMod q // j ≠ k}

instance (n : ℕ → ℕ) (N : ℕ) : Finite (I₁ n N) :=
  Finite.of_injective (fun i => (⟨i.val, i.property.1⟩ : Fin (n N))) fun i j h =>
    Subtype.ext (by simpa using h)

section data
variable (c n N t y)
/-- The bush of the first level excluded by the slit. -/
def a₁ (i : I₁ n N) : Set ℂ := Bsh c (n N) (n (N + 1)) i
/-- The cusp of the first-level bush. -/
def z₁ (i : I₁ n N) : ℂ := cu c (n (N + 1)) (y (N + 1)) i
/-- The angle of the slit ray landing at the first-level cusp. -/
def f₁ (i : I₁ n N) : ℝ := 2 ^ (i.val + (n (N + 1) - 1)) * t (N + 1)
/-- The next-level bush corresponding to an excluded hole. -/
def a₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : Set ℂ := Yp c (n N) (n (N + 1)) (n (N + 2)) 1 j.val
/-- The cusp of the bush at the excluded hole. -/
def z₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : ℂ := cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j.val)
/-- The angle of the slit ray landing at the next-level cusp. -/
def f₂ {q : ℕ} {k : ZMod q} (j : I₂ k) : ℝ := 2 ^ (kap (n N) 1 j.val + (n (N + 2) - 1)) * t (N + 2)
end data

lemma lit_fill {N : ℕ} (C : Chain c N n t t' ρ y) {z : ℂ} (hz : z ∈ Lit c (n N)) : z ∈ fill c := by
  by_contra h; exact (Gr_pos h).ne' (lit_gr C hz)

variable (C : Chain c (N + 2) n t t' ρ y)
include C

/-- the bases of the sector: `y (N + 1)` is the cusp of the bush `1` -/
lemma cu_one :
    cu c (n (N + 1)) (y (N + 1)) 1 = y (N + 1) ∧
      cu c (n (N + 2)) (y (N + 2)) 1 = y (N + 2) :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have h : ∀ k, 1 ≤ k → k ≤ N + 2 → cu c (n k) (y k) 1 = y k := fun k h1 h2 =>
    by
    have L := S.lv k h1 h2
    rw [cu, ← Function.iterate_add_apply, Nat.add_sub_cancel' L.hn]; exact L.fix
  exact ⟨h _ (by omega) (by omega), h _ (by omega) le_rfl⟩

lemma y_mem :
    y (N + 1) ∈ Bsh c (n N) (n (N + 1)) 1 ∧ y (N + 2) ∈ Bsh c (n (N + 1)) (n (N + 2)) 1 :=
  by
  have h1 := cu_mem (pred' C (by omega) : Chain c (N + 1) n t t' ρ y) 1
  have h2 := cu_mem C 1
  rw [(cu_one C).1] at h1; rw [(cu_one C).2] at h2
  exact ⟨h1, h2⟩

lemma slt₁ : SltD c (a₁ c n N) (z₁ c n N y) (f₁ n N t) :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 1) (by omega) (by omega)
  exact
    ⟨L.dyn, fun i => (bsh_c C' i.val).cpt, fun i => (bsh_c C' i.val).conn.isPreconnected,
      fun i => cu_mem C' i.val, fun i =>
      by
      have := L.ld_u (i.val + (n (N + 1) - 1))
      rwa [Function.iterate_add_apply] at this⟩

variable {q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)

omit [NeZero q] in
lemma slt₂ (k : ZMod q) :
    SltD c (Sum.elim (a₁ c n N) (a₂ c n N (k := k))) (Sum.elim (z₁ c n N y) (z₂ c n N y))
      (Sum.elim (f₁ n N t) (f₂ n N t)) :=
  by
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (N + 2) (by omega) le_rfl
  have H := slt₁ C
  refine ⟨H.X, ?_, ?_, ?_, ?_⟩ <;> rintro (i | j)
  · exact H.cpt i
  · exact (bsh_c C _).cpt
  · exact H.conn i
  · exact (bsh_c C _).conn.isPreconnected
  · exact H.mem i
  · exact cu_mem C _
  · exact H.land i
  · have := L.ld_u (kap (n N) 1 j.val + (n (N + 2) - 1))
    rwa [Function.iterate_add_apply] at this

omit C in
include hq in
/-- the base point of the hole `j` is in the strip `p j` -/
lemma z_strip {y' : ℕ → ℂ} {K : ℕ → Set ℂ} (S : Nst c (N + 2) n t t' y y' K) (j : ZMod q) :
    n N * j.val < n (N + 1) ∧
      cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j) ∈
          Sp c (n (N + 1)) (t (N + 1)) (t' (N + 1)) (y (N + 1)) (y' (N + 1)) (n N * j.val) ∧
        cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j) ∈ fill c ∧
          cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j) ≠ y (N + 1) :=
  by
  have L := S.lv (N + 1) (by omega) (by omega)
  have L₂ := S.lv (N + 2) (by omega) le_rfl
  have hp : 0 < n N := S.n_pos (by omega)
  have hlt : n (N + 1) < n (N + 2) := S.lt (N + 1) (by omega)
  obtain ⟨e, he⟩ := S.dvd (N + 1) (by omega)
  have he : n (N + 2) = n (N + 1) * e := he
  have hi : n N * j.val < n (N + 1) := by
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp
  have h1 :
    cu c (n (N + 2)) (y (N + 2)) (kap (n N) 1 j) =
      (f c)^[kap (n N) 1 j + (n (N + 2) - 1)] (y (N + 2)) :=
    by rw [cu, Function.iterate_add_apply]
  have h2 : (kap (n N) 1 j + (n (N + 2) - 1)) % n (N + 1) = n N * j.val := by
    rw [kap, show 1 + n N * j.val + (n (N + 2) - 1) = n N * j.val + n (N + 1) * e by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h3 := L.in_strip L₂ hlt (kap (n N) 1 j + (n (N + 2) - 1))
  rw [h2, ← h1] at h3
  refine ⟨hi, h3, h1 ▸ S.y_fill (by omega) le_rfl _, ?_⟩
  rw [h1]; exact L.orb_ne L₂ hlt _ 0

omit [NeZero q] in
lemma iter_α (j : ℕ) : (f c)^[n N * j] (y (N + 1)) = y (N + 1) := by
  obtain ⟨y', K, S⟩ := exists_nst C
  exact (S.eq_iff (by omega) (n N * j) 0).2 (by simp)

/-! ## 5. The disks `O` and `W` -/

/--
the component of the base point in the plane less the other bushes of level `N`, with rays
-/
def ODk (c : ℂ) (n : ℕ → ℕ) (N : ℕ) (t : ℕ → ℝ) (y : ℕ → ℂ) : Set ℂ :=
  connectedComponentIn (SltR c (a₁ c n N) (z₁ c n N y) (f₁ n N t))ᶜ (y (N + 1))
/-- the same without the holes other than `k` -/
def WDk (c : ℂ) (n : ℕ → ℕ) (N : ℕ) (t : ℕ → ℝ) (y : ℕ → ℂ) {q : ℕ} (k : ZMod q) : Set ℂ :=
  connectedComponentIn
    (SltR c (Sum.elim (a₁ c n N) (a₂ c n N (k := k))) (Sum.elim (z₁ c n N y) (z₂ c n N y))
        (Sum.elim (f₁ n N t) (f₂ n N t)))ᶜ
    (y (N + 1))

omit C [NeZero q] in
lemma slt_sub (k : ZMod q) :
    SltR c (a₁ c n N) (z₁ c n N y) (f₁ n N t) ⊆
      SltR c (Sum.elim (a₁ c n N) (a₂ c n N (k := k))) (Sum.elim (z₁ c n N y) (z₂ c n N y))
        (Sum.elim (f₁ n N t) (f₂ n N t)) :=
  by
  refine union_subset_union_right _ (iUnion_subset fun i => ?_)
  exact
    subset_iUnion
      (fun i : I₁ n N ⊕ I₂ k =>
        Sum.elim (a₁ c n N) (a₂ c n N) i ∪
          ry (Rb c) (Sum.elim (z₁ c n N y) (z₂ c n N y) i)
            (Sum.elim (f₁ n N t) (f₂ n N t) i))
      (Sum.inl i)

omit C [NeZero q] in
lemma w_sub_o (k : ZMod q) : WDk c n N t y k ⊆ ODk c n N t y :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (slt_sub k))

omit [NeZero q] in
lemma bsh_fill (i : ℕ) : Bsh c (n N) (n (N + 1)) i ⊆ fill c := fun z hz => by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  exact lit_fill C' (bsh_lit C' i hz)

omit [NeZero q] in
/-- the bush `1` avoids the first set -/
lemma x_off {z : ℂ} (hz : z ∈ Bsh c (n N) (n (N + 1)) 1) :
    z ∉ SltR c (a₁ c n N) (z₁ c n N y) (f₁ n N t) :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  exact (slt₁ C).off (bsh_fill C 1 hz) fun i h => i.property.2 ((bsh_mem C' h).1 hz)

include hq in
/-- the petal `k` avoids the second set -/
lemma q_off {k : ZMod q} {z : ℂ} (hz : z ∈ Qp c (n N) (n (N + 1)) 1 k) :
    z ∉
      SltR c (Sum.elim (a₁ c n N) (a₂ c n N (k := k))) (Sum.elim (z₁ c n N y) (z₂ c n N y))
        (Sum.elim (f₁ n N t) (f₂ n N t)) :=
  by
  have hz1 := qp_sub (N := N + 1) C (by omega) (i := 1) k hz
  refine (slt₂ C k).off (bsh_fill C 1 hz1) ?_
  rintro (i | j) h
  · exact x_off C hz1 (Or.inr (mem_iUnion.2 ⟨i, Or.inl h⟩))
  · have h2 := yp_sub (N := N + 1) C (by omega) (i := 1) j.val h
    have h3 := qp_meet (N := N + 1) C (by omega) hq (i := 1) (Ne.symm j.property) ⟨hz, h2⟩
    have h4 : z = cu c (n (N + 1)) (y (N + 1)) 1 := h3
    exact cu_off C (by omega) 1 (h4 ▸ yp_lit C _ h)

omit [NeZero q] in
lemma o_nd : Nd (ODk c n N t y) := (slt₁ C).nd (c_mem C) (x_off C (y_mem C).1)

omit [NeZero q] in
lemma x_sub_o : Bsh c (n N) (n (N + 1)) 1 ⊆ ODk c n N t y :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  exact
    (bsh_c C' 1).conn.isPreconnected.subset_connectedComponentIn (y_mem C).1 fun z hz =>
      x_off C hz

omit C [NeZero q] in
lemma o_sub_om : ODk c n N t y ⊆ Om c 0 := fun z hz =>
  by
  have h := connectedComponentIn_subset _ _ hz
  rw [Delay.mem_Om, neg_zero, Real.rpow_zero];
  exact not_le.1 fun h1 => h (Or.inl (show 1 ≤ Gr c z from h1))

omit [NeZero q] in
lemma o_lit : ODk c n N t y ∩ Lit c (n (N + 1)) = Bsh c (n N) (n (N + 1)) 1 :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨x_sub_o C hz, bsh_lit C' 1 hz⟩
  obtain ⟨i, hi, h⟩ := (lit_iff C').1 hz.2
  have hi : i < n N := hi
  by_cases h1 : i % n N = 1 % n N
  · exact (bsh_mem C' h).2 h1
  · exact
      absurd (Or.inr (mem_iUnion.2 ⟨⟨i, hi, h1⟩, Or.inl h⟩))
        (connectedComponentIn_subset _ _ hz.1)

omit [NeZero q] in
lemma α_mem (k : ZMod q) : y (N + 1) ∈ Qp c (n N) (n (N + 1)) 1 k := by
  have h1 := cu_qp (N := N + 1) C (by omega) (i := 1) k
  rwa [(cu_one C).1] at h1

include hq

lemma w_nd (k : ZMod q) : Nd (WDk c n N t y k) := (slt₂ C k).nd (c_mem C) (q_off C hq (α_mem C k))

lemma q_sub_w (k : ZMod q) : Qp c (n N) (n (N + 1)) 1 k ⊆ WDk c n N t y k :=
  (qp_c (N := N + 1) C (by omega) (i := 1)
        k).conn.isPreconnected.subset_connectedComponentIn
    (α_mem C k) fun _ hz => q_off C hq hz

omit C hq [NeZero q] in
lemma w_yp {j k : ZMod q} (hj : j ≠ k) :
    Disjoint (WDk c n N t y k) (Yp c (n N) (n (N + 1)) (n (N + 2)) 1 j) :=
  disjoint_left.2 fun _ h1 h2 =>
    connectedComponentIn_subset _ _ h1 (Or.inr (mem_iUnion.2 ⟨Sum.inr ⟨j, hj⟩, Or.inl h2⟩))

/-! ## 6. The sheets

`shp x u` = the point of angle `t + x` and potential `u`, for `0 ≤ x < (t' - t) / 2 ^ m`, `0 < u <
2 ^ (-m)`; the sheet `j` is `F ^ j (shp x u)`, `j = 0, …, q`. For a fixed access `t + x` this
contains the arc `F ^ j δ` from `α` to the hole `j`.
-/

omit C hq [NeZero q] in
lemma ray_ray {z w : ℂ} (X : Dyn (Rb c) (fill c) (f c) (Gr c)) (hz : z ∈ fill c)
    (hne : z ≠ w) {φ ψ s : ℝ} (h1 : Ld (Rb c) φ z) (h2 : Ld (Rb c) ψ w) (hs : 0 < s) :
    Rb c ψ s ∉ ry (Rb c) z φ := by
  rintro (h | ⟨u, hu, h⟩)
  · exact X.esc _ _ hs (mem_singleton_iff.1 h ▸ hz)
  · obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ hu hs).1 h
    exact hne (tendsto_nhds_unique (hk ▸ X.ld_add k h1) h2)

end chain

end MLC.Bus
