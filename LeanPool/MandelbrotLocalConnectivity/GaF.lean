/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaE
public import LeanPool.MandelbrotLocalConnectivity.NcF
public import LeanPool.MandelbrotLocalConnectivity.Fibers

/-! # Gates: package T7 of `notes-review/AL-blueprint-B.md`

* `halve` (V1): the two lifts of a curve have together as many crossings with the rays in play as
  the curve.
* `align0`: from a vertical arc with finitely many crossings (`startV`) to one at the petal `1`
  without crossings.
* `gates` (V2), `gates_real`: **next to every ray at a cusp ends a vertical arc of the same flower
  that does not cross `A`.**

*Proof of `gates`.* By `char` the arc at the petal `1` ends in a sector of a star that contains
all rays of the flower `1` and no other ray in play. Then lift. If nothing in play is between `x`
and `θ (l + 1)`, then nothing is between the halves (`nb_half`). So the lift
ends next to the ray `l` or next to the opposite ray. At the petal `0` there are two lifts, and
one of them is right. At another flower the petal, its ray, the lift and an arc at infinity form a
connected set that `f` maps off the petal `1` and its ray.
So it is in one half of the plane, and cannot contain a point with its opposite. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot MLC.Prim MLC.Nc

section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} (N : Nest c r p q K a θ Z)
include N

/-! ## 1. Angles -/

lemma cusp_cen {x : ℝ} {j : ZMod p} {z : ℂ} (h : Ld r x (a j)) (hz : z ∈ Z)
    (h' : Ld r x z) : False :=
  by
  obtain ⟨i, rfl⟩ := fl_surj (p := p) (q := q) j
  exact N.z_off z hz i (tendsto_nhds_unique h' h ▸ N.mem i)

lemma cusp_inj {j j' : ZMod p} (h : a j = a j') : j = j' := by
  obtain ⟨i, rfl⟩ := fl_surj (p := p) (q := q) j
  obtain ⟨i', rfl⟩ := fl_surj (p := p) (q := q) j'
  by_contra hne
  exact disjoint_left.1 (N.disj i i' hne) (N.mem i) (h ▸ N.mem i')

lemma ld_two {x : ℝ} {j : ZMod p} (h : Ld r x (a j)) : Ld r (2 * x) (a (j + 1)) := by
  obtain ⟨g, X⟩ := N.dyn; have := X.ld_step h; rwa [N.cyc] at this

lemma ld_twoZ {x : ℝ} {z : ℂ} (h : Ld r x z) : Ld r (2 * x) (f c z) := by
  obtain ⟨g, X⟩ := N.dyn; exact X.ld_step h

lemma th_add {x : ℝ} (h : x ∈ Th r a Z) (n : ℤ) : x + n ∈ Th r a Z := by
  rcases h with ⟨j, h⟩ | ⟨z, hz, h⟩
  exacts [Or.inl ⟨j, N.ex.ld_add n h⟩, Or.inr ⟨z, hz, N.ex.ld_add n h⟩]

lemma th_two {x : ℝ} (h : x ∈ Th r a Z) : 2 * x ∈ Th r a Z := by
  rcases h with ⟨j, h⟩ | ⟨z, hz, h⟩
  exacts [Or.inl ⟨_, ld_two N h⟩, Or.inr ⟨_, N.z_map hz, ld_twoZ N h⟩]

/-- of the two halves of an angle in play exactly one is in play -/
lemma th_half {x : ℝ} (hx : x ∈ Th r a Z) : x / 2 ∈ Th r a Z ↔ x / 2 + 1 / 2 ∉ Th r a Z := by
  have E := N.ex
  have e2 {z : ℂ} (h : Ld r (2 * (x / 2 + 1 / 2)) z) : Ld r x z := by
    have := E.ld_add (-1) h
    rwa [show 2 * (x / 2 + 1 / 2) + ((-1 : ℤ) : ℝ) = x by push_cast; ring] at this
  have e1 {z : ℂ} (h : Ld r (2 * (x / 2)) z) : Ld r x z := by rwa [mul_div_cancel₀ x
      two_ne_zero] at h
  rcases hx with ⟨j, hj⟩ | ⟨z, hz, h⟩
  · obtain ⟨i, -, m, hm⟩ := N.all x j hj
    obtain ⟨n, hn⟩ := N.dbl (i - 1)
    rw [sub_add_cancel] at hn
    -- half angles in play are angles at cusps
    have k1 {y : ℝ} (hy : ∀ z, Ld r (2 * y) z → Ld r x z) (h : y ∈ Th r a Z) : ∃ i' : Pt p q,
        ∃ n : ℤ, y = θ i' + n := by
      rcases h with ⟨j', h⟩ | ⟨z, hz, h⟩
      · obtain ⟨i', -, h⟩ := N.all y j' h; exact ⟨i', h⟩
      · exact (cusp_cen N hj (N.z_map hz) (hy _ (ld_twoZ N h))).elim
    have k2 (i' : Pt p q) (n : ℤ) : θ i' + n ∈ Th r a Z := Or.inl ⟨_, E.ld_add n (N.land i')⟩
    constructor
    · intro h h'
      obtain ⟨i₁, n₁, h1⟩ := k1 (fun _ => e1) h
      obtain ⟨i₂, n₂, h2⟩ := k1 (fun _ => e2) h'
      obtain ⟨m₁, h3⟩ := N.dbl i₁
      obtain ⟨m₂, h4⟩ := N.dbl i₂
      have h5 : i₁ + 1 = i₂ + 1 := N.ang_inj _ _ (m₁ - 2 * n₁ - m₂ + 2 * n₂ - 1)
          (by push_cast; linarith)
      obtain rfl := add_right_cancel h5
      have h6 : (2 * (n₂ - n₁) : ℝ) = 1 := by linarith
      have h7 : 2 * (n₂ - n₁) = 1 := by exact_mod_cast h6
      omega
    · intro h
      rcases Int.even_or_odd' (n + m) with ⟨k, hk | hk⟩
      · have hk' : (n + m : ℝ) = 2 * k := by exact_mod_cast hk
        have := k2 (i - 1) k
        rwa [show θ (i - 1) + k = x / 2 by linarith] at this
      · have hk' : (n + m : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        have := k2 (i - 1) (k + 1)
        rw [show θ (i - 1) + ((k + 1 : ℤ) : ℝ) = x / 2 + 1 / 2 by push_cast; linarith] at this
        exact absurd this h
  · have k1 {y : ℝ} (hy : ∀ z, Ld r (2 * y) z → Ld r x z) : y ∈ Th r a Z ↔ ∃ w ∈ Z, Ld r y w :=
      ⟨fun h' => h'.resolve_left fun ⟨j, h'⟩ => cusp_cen N (hy _ (ld_two N h')) hz h, Or.inr⟩
    rw [k1 fun _ => e1, k1 fun _ => e2]
    exact N.z_one z hz x h

/-! ## 2. V1 -/

lemma rays_f {w : ℂ} (h : w ∈ Rays r a Z) : f c w ∈ Rays r a Z := by
  obtain ⟨x, hx, t, ht, rfl⟩ := h
  exact ⟨2 * x, th_two N hx, 2 * t, by positivity, N.step x ht⟩

lemma rays_neg {w : ℂ} (h : f c w ∈ Rays r a Z) : w ∈ Rays r a Z ↔ -w ∉ Rays r a Z :=
  by
  have E := N.ex
  obtain ⟨x, hx, t, ht, e⟩ := h
  have ht' : 0 < t / 2 := half_pos ht
  have h1 (y : ℝ) : r y (t / 2) ∈ Rays r a Z ↔ y ∈ Th r a Z :=
    by
    refine ⟨?_, fun h => ⟨y, h, _, ht', rfl⟩⟩
    rintro ⟨y', hy', s, hs, e⟩
    obtain ⟨-, n, rfl⟩ := (E.inj _ _ _ _ ht' hs).1 e
    have := th_add N hy' (-n)
    rwa [show y + n + ((-n : ℤ) : ℝ) = y by push_cast; ring] at this
  have h2 := th_half N hx
  have h3 : f c w = f c (r (x / 2) (t / 2)) := by
    rw [e, N.step _ ht', mul_div_cancel₀ x two_ne_zero, mul_div_cancel₀ t two_ne_zero]
  rcases Nc.f_eq h3 with h | h
  · rw [h, ← N.rneg _ ht', h1, h1]; exact h2
  · rw [h, neg_neg, ← N.rneg _ ht', h1, h1];
    exact ⟨fun h h' => h2.1 h' h, fun h => by_contra fun h' => h (h2.2 h')⟩

/-- **V1**: the two lifts have together as many crossings as the curve. -/
theorem halve {v v' : ℝ → ℂ} (h : ∀ t, 0 ≤ t → f c (v' t) = v (2 * t)) :
    cr r a Z v' + cr r a Z (fun t => -v' t) = cr r a Z v :=
  by
  have hd : Disjoint {t | 0 < t ∧ v' t ∈ Rays r a Z} {t | 0 < t ∧ -v' t ∈ Rays r a Z} :=
    disjoint_left.2 fun t h1 h2 => (rays_neg N (rays_f N h1.2)).1 h1.2 h2.2
  rw [cr, cr, cr, ← encard_union_eq hd, ←
    (mul_right_injective₀ (two_ne_zero' ℝ)).encard_image]
  congr 1; ext t; constructor
  · rintro ⟨s, h1 | h1, rfl⟩
    · exact ⟨mul_pos two_pos h1.1, by simp only; rw [← h s h1.1.le]; exact rays_f N h1.2⟩
    · exact
        ⟨mul_pos two_pos h1.1, by simp only; rw [← h s h1.1.le, ← fz]; exact rays_f N h1.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : 0 < t / 2 := half_pos h1
    have h4 : f c (v' (t / 2)) ∈ Rays r a Z := by
      rw [h _ h3.le, mul_div_cancel₀ t two_ne_zero]; exact h2
    refine ⟨t / 2, ?_, mul_div_cancel₀ t two_ne_zero⟩
    by_cases h5 : v' (t / 2) ∈ Rays r a Z
    · exact Or.inl ⟨h3, h5⟩
    · exact Or.inr ⟨h3, by_contra fun h6 => h5 ((rays_neg N h4).2 h6)⟩

lemma off_Z {v v' : ℝ → ℂ} (h : ∀ t, 0 ≤ t → f c (v' t) = v (2 * t))
    (hv : ∀ t, 0 ≤ t → v t ∉ Z) : (∀ t, 0 ≤ t → v' t ∉ Z) ∧ ∀ t, 0 ≤ t → -v' t ∉ Z :=
  by
  refine
      ⟨fun t ht hz => hv (2 * t) (by positivity) ?_, fun t ht hz =>
        hv (2 * t) (by positivity) ?_⟩ <;>
    rw [← h t ht]
  exacts [N.z_map hz, fz (c := c) (v' t) ▸ N.z_map hz]

/-! ## 3. To the petal `1`, without crossings -/

/-- **From an arc with finitely many crossings to one at the petal `1` without crossings.** -/
theorem align0 {A : Set (Cl p q)} (hT : ∀ σ ∈ A, ¬ σ.Triv) (hA : ∀ σ ∈ A, Rz c r K a θ A σ)
    (h : ∃ k x v, Vrt r K a Z k x v ∧ cr r a Z v ≠ ⊤ ∧ (∀ t, 0 ≤ t → v t ∉ Z) ∧ ∀ σ ∈ A,
    NC r K a θ v σ) :
    ∃ x v, Vrt r K a Z 1 x v ∧ cr r a Z v = 0 ∧ (∀ t, 0 ≤ t → v t ∉ Z) ∧ ∀ σ ∈ A,
        NC r K a θ v σ := by
  have H := N.toNestP
  -- down to the petal `1`
  have h1 : ∀ i : ℕ, ∀ x v, Vrt r K a Z (1 + (i : Pt p q)) x v → (∀ t, 0 ≤ t → v t ∉ Z)
      → (∀ σ ∈ A, NC r K a θ v σ) → ∃ x' v', Vrt r K a Z 1 x' v' ∧ cr r a Z v' ≤ cr r a Z v ∧ (∀
      t, 0 ≤ t → v' t ∉ Z) ∧ ∀ σ ∈ A, NC r K a θ v' σ := by
    intro i; induction i with
    | zero => intro x v h1 h2 h3; exact ⟨x, v, by simpa using h1, le_rfl, h2, h3⟩
    | succ i ih =>
      intro x v h1 h2 h3
      rw [show (1 + ((i + 1 : ℕ) : Pt p q)) = 1 + (i : Pt p q) + 1 by push_cast; ring] at h1
      obtain ⟨x', v', h4, h5, -⟩ := liftV H N.z_map h1
      obtain ⟨x'', v'', h6, h7, h8, h9⟩ := ih x' v' h4 (off_Z N h5 h2).1 (stepNC H hT hA h1 h4 h5
          h3)
      exact ⟨x'', v'', h6, h7.trans ((halve N h5).le.trans' le_self_add), h8, h9⟩
  have h2 (k : Pt p q) : ∃ i : ℕ, k = 1 + (i : Pt p q) := ⟨(k - 1).val,
      by rw [ZMod.natCast_zmod_val]; ring⟩
  obtain ⟨k, x, v, a1, a2, a3, a4⟩ := h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 a2
  induction n using Nat.strong_induction_on generalizing k x v with
  | _ n ih =>
    obtain ⟨i, rfl⟩ := h2 k
    obtain ⟨x₁, v₁, b1, b2, b3, b4⟩ := h1 i x v a1 a3 a4
    rcases eq_or_ne (cr r a Z v₁) 0 with h0 | h0
    · exact ⟨x₁, v₁, b1, h0, b3, b4⟩
    have b1' : Vrt r K a Z (0 + 1) x₁ v₁ := by rwa [zero_add]
    obtain ⟨x', g, d1, d2, d3⟩ := liftV H N.z_map b1'
    obtain ⟨x'', d3⟩ := d3 rfl
    have d4 := halve N d2
    have d5 : ∀ t, 0 ≤ t → f c (-g t) = v₁ (2 * t) := fun t ht => by rw [fz]; exact d2 t ht
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top a2 b2)
    obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (hm ▸ ENat.natCast_ne_top m)
        (d4 ▸ le_self_add : cr r a Z g ≤ cr r a Z v₁))
    obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (hm ▸ ENat.natCast_ne_top m)
        (d4 ▸ le_add_self : cr r a Z (fun t => -g t) ≤ cr r a Z v₁))
    rw [← hm, ← hn] at b2
    rw [← hm₁, ← hm₂, ← hm] at d4
    rw [← hm] at h0
    norm_cast at b2 d4 h0
    by_cases h5 : m₁ < n
    · exact ih m₁ h5 0 x' g d1 (hm₁ ▸ ENat.natCast_ne_top _) (off_Z N d2 b3).1 (stepNC H hT hA b1'
        d1 d2 b4) hm₁
    · exact ih m₂ (by omega) 0 x'' _ d3 (hm₂ ▸ ENat.natCast_ne_top _) (off_Z N d2 b3).2 (stepNC H
        hT hA b1' d3 d5 b4) hm₂

/-! ## 4. Gates -/

omit N in
/-- the angles in play that are not at the flower `j` -/
def Tf (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (Z : Set ℂ) (j : ZMod p) : Set ℝ :=
  {y | y ∈ Th r a Z ∧ ¬Ld r y (a j)}

omit N in
/--
**a gate**: beside the ray `l`, with no other ray in play between, ends a vertical arc of the same
flower that does not cross `A`
-/
def Gate (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ)
    (A : Set (Cl p q)) (l : Pt p q) : Prop :=
  ∃ k x v,
    fl k = fl l ∧
      Vrt r K a Z k x v ∧
        cr r a Z v = 0 ∧
          (∀ t, 0 ≤ t → v t ∉ Z) ∧
            (∃ n : ℤ, Nb (Tf r a Z (fl l)) x (θ l + n)) ∧ ∀ σ ∈ A, NC r K a θ v σ

omit N [NeZero p] [NeZero q] in
lemma fl_succ (l : Pt p q) : fl (l + 1) = fl l + 1 := by simp [fl]

lemma tf_add {j : ZMod p} {s : ℝ} (hs : s ∈ Tf r a Z j) (n : ℤ) : s + n ∈ Tf r a Z j :=
  ⟨th_add N hs.1 n, fun h =>
    hs.2
      (by
        have := N.ex.ld_add (-n) h
        rwa [show s + n + ((-n : ℤ) : ℝ) = s by push_cast; ring] at this)⟩

/-- the doubled angle is at the next flower only if the angle is at the flower -/
lemma tf_two {j : ZMod p} {s : ℝ} (hs : s ∈ Tf r a Z j) : 2 * s ∈ Tf r a Z (j + 1) := by
  refine ⟨th_two N hs.1, fun h => ?_⟩
  rcases hs.1 with ⟨i, h'⟩ | ⟨z, hz, h'⟩
  · obtain rfl := add_right_cancel (cusp_inj N (tendsto_nhds_unique (ld_two N h') h)); exact hs.2 h'
  · exact cusp_cen N h (N.z_map hz) (ld_twoZ N h')

/-- halves of neighbours are neighbours -/
lemma nb_half {l : Pt p q} {x x' : ℝ} {n m : ℤ} (hx : x = 2 * x' + n)
    (h : Nb (Tf r a Z (fl (l + 1))) x (θ (l + 1) + m)) :
    ∃ M : ℤ,
      Nb (Tf r a Z (fl l)) x' (θ l + M / 2) ∧
        (∃ m' : ℤ, 2 * (θ l + M / 2) = θ (l + 1) + m') ∧
          ∀ s ∈ Ioo (min x' (θ l + M / 2)) (max x' (θ l + M / 2)),
            2 * s + n ∉ Tf r a Z (fl (l + 1)) :=
  by
  obtain ⟨n₂, h2⟩ := N.dbl l
  have e : θ (l + 1) + m = 2 * (θ l + ((n₂ + m - n : ℤ) : ℝ) / 2) + n := by push_cast; linarith
  have key :
    ∀
      s ∈
        Ioo (min x' (θ l + ((n₂ + m - n : ℤ) : ℝ) / 2))
          (max x' (θ l + ((n₂ + m - n : ℤ) : ℝ) / 2)),
      2 * s + n ∉ Tf r a Z (fl (l + 1)) :=
    fun s hs h' => by
    refine h _ h' ?_
    rw [hx, e, min_add_add_right, max_add_add_right, ← mul_min_of_nonneg _ _ zero_le_two, ←
      mul_max_of_nonneg _ _ zero_le_two]
    constructor <;> linarith [hs.1, hs.2]
  exact
    ⟨n₂ + m - n, fun s hs h' => key s h' (fl_succ l ▸ tf_add N (tf_two N hs) n),
      ⟨m - n, by push_cast at e ⊢; linarith⟩, key⟩

/-- the end of a lift -/
lemma ang_lift {k k' : Pt p q} {x x' : ℝ} {v v' : ℝ → ℂ} (h : Vrt r K a Z k x v)
    (h' : Vrt r K a Z k' x' v') (e : ∀ t, 0 ≤ t → f c (v' t) = v (2 * t)) :
    ∃ n : ℤ, x = 2 * x' + n := by
  obtain ⟨T, hT, h1⟩ := h.far
  obtain ⟨T', hT', h2⟩ := h'.far
  have h3 : 0 < max T T' := hT.trans_le (le_max_left _ _)
  have h4 := e _ h3.le
  rw [h2 _ (le_max_right _ _), N.step _ h3, h1 _ (by linarith [le_max_left T T'])] at h4
  exact ((N.ex.inj _ _ _ _ (by positivity) (by positivity)).1 h4).2

lemma lift_zero {v v' : ℝ → ℂ} (e : ∀ t, 0 ≤ t → f c (v' t) = v (2 * t))
    (h : cr r a Z v = 0) : cr r a Z v' = 0 ∧ cr r a Z (fun t => -v' t) = 0 := by
  have := halve N e; rw [h] at this; exact add_eq_zero.1 this

/-- **from the flower `1` to the flower `0`**: one of the two lifts is right -/
lemma gate_zero {A : Set (Cl p q)} (hT : ∀ σ ∈ A, ¬σ.Triv) (hA : ∀ σ ∈ A, Rz c r K a θ A σ)
    {x : ℝ} {v : ℝ → ℂ} (hv : Vrt r K a Z 1 x v) (h0 : cr r a Z v = 0)
    (hvZ : ∀ t, 0 ≤ t → v t ∉ Z) (hNC : ∀ σ ∈ A, NC r K a θ v σ) {l : Pt p q}
    (hl : fl l = 0) {m : ℤ} (hm : Nb (Tf r a Z (fl (l + 1))) x (θ (l + 1) + m)) :
    Gate r K a θ Z A l := by
  have H := N.toNestP
  have hv' : Vrt r K a Z (0 + 1) x v := by rwa [zero_add]
  obtain ⟨x', g, d1, d2, d3⟩ := liftV H N.z_map hv'
  obtain ⟨x'', d3⟩ := d3 rfl
  have d5 : ∀ t, 0 ≤ t → f c (-g t) = v (2 * t) := fun t ht => by rw [fz]; exact d2 t ht
  have hk : fl (0 : Pt p q) = fl l := by rw [hl]; simp [fl]
  obtain ⟨n, hn⟩ := ang_lift N hv d1 d2
  obtain ⟨M, h1, -, h2⟩ := nb_half N hn hm
  rcases Int.even_or_odd' M with ⟨M, rfl | rfl⟩
  · refine
      ⟨0, x', g, hk, d1, (lift_zero N d2 h0).1, (off_Z N d2 hvZ).1, ⟨M, ?_⟩,
        stepNC H hT hA hv' d1 d2 hNC⟩
    rwa [show ((2 * M : ℤ) : ℝ) / 2 = M by push_cast; ring] at h1
  · -- the end of the opposite lift
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, x'' = x' + 1 / 2 + n' :=
      by
      obtain ⟨T, hT, h1⟩ := d1.far
      obtain ⟨T', hT', h2⟩ := d3.far
      have h3 : 0 < max T T' := hT.trans_le (le_max_left _ _)
      have h4 := h2 _ (le_max_right T T')
      rw [h1 _ (le_max_left _ _), ← N.rneg _ h3] at h4
      exact ((N.ex.inj _ _ _ _ h3 h3).1 h4).2
    refine
      ⟨0, x'', _, hk, d3, (lift_zero N d2 h0).2, (off_Z N d2 hvZ).2,
        ⟨M + 1 + n', fun s hs h8 => ?_⟩, stepNC H hT hA hv' d3 d5 hNC⟩
    have h9 := tf_add N (tf_two N hs) (n - 1 - 2 * n')
    rw [← fl_succ] at h9
    refine h2 (s - 1 / 2 - n') ?_ (by convert h9 using 1; push_cast; ring)
    rw [hn',
      show θ l + ((M + 1 + n' : ℤ) : ℝ) = θ l + ((2 * M + 1 : ℤ) : ℝ) / 2 + 1 / 2 + n' by
        push_cast; ring,
      min_add_add_right, max_add_add_right, min_add_add_right, max_add_add_right] at h8
    constructor <;> linarith [h8.1, h8.2]

/-- **from the flower `j + 1` to the flower `j`**, `j ≠ 0` -/
lemma gate_step {A : Set (Cl p q)} (hT : ∀ σ ∈ A, ¬ σ.Triv) (hA : ∀ σ ∈ A, Rz c r K a θ A σ)
    {l : Pt p q} (hl : fl l ≠ 0) (h : Gate r K a θ Z A (l + 1)) : Gate r K a θ Z A l := by
  have H := N.toNestP
  have E := N.ex
  obtain ⟨k, x, v, hk, hv, h0, hvZ, ⟨m, hm⟩, hNC⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by ring⟩
  have hk' : fl k = fl l := by rw [fl_succ, fl_succ] at hk; exact add_right_cancel hk
  obtain ⟨x', g, d1, d2, -⟩ := liftV H N.z_map hv
  obtain ⟨n, hn⟩ := ang_lift N hv d1 d2
  obtain ⟨M, h1, ⟨m', hm'⟩, h2⟩ := nb_half N hn hm
  have e1 : fl (1 : Pt p q) = 1 := by simp [fl]
  have hne : fl (l + 1) ≠ fl (1 : Pt p q) := by rw [fl_succ, e1]; exact fun h => hl (by simpa
      using h)
  rcases Int.even_or_odd' M with ⟨M, rfl | rfl⟩
  · refine ⟨k, x', g, hk', d1, (lift_zero N d2 h0).1, (off_Z N d2 hvZ).1, ⟨M, ?_⟩,
      stepNC H hT hA hv d1 d2 hNC⟩
    rwa [show ((2 * M : ℤ) : ℝ) / 2 = M by push_cast; ring] at h1
  exfalso
  set y : ℝ := θ l + ((2 * M + 1 : ℤ) : ℝ) / 2 with hy
  obtain ⟨T, hT0, hT⟩ := d1.far
  set F := K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1) with hF
  -- points outside the slit
  have hKF : ∀ z ∈ K (k + 1), z ∉ F := fun z hz h => by
    have h3 : fl (k + 1) ≠ fl (1 : Pt p q) := hk ▸ hne
    rcases h with h | h | ⟨t, ht, h⟩
    · exact disjoint_left.1 (N.disj _ _ h3) hz h
    · exact disjoint_left.1 (N.disj _ _ h3) hz (h ▸ N.mem 1)
    · exact E.esc _ t ht (h ▸ N.sub _ hz)
  have hrF : ∀ s t : ℝ, 0 < t → s ∉ range (fun n : ℤ => θ 1 + n) → r s t ∉ F :=
      fun s t ht hs h => by
    rcases h with h | h | ⟨t', ht', h⟩
    · exact E.esc s t ht (N.sub _ h)
    · exact E.esc s t ht (h ▸ N.sub _ (N.mem 1))
    · obtain ⟨-, n, hn⟩ := (E.inj _ _ _ _ ht' ht).1 h; exact hs ⟨n, hn.symm⟩
  have hθ : ∀ n : ℤ, θ (l + 1) + n ∉ range (fun n : ℤ => θ 1 + n) := fun n ⟨n', h⟩ => hne (by
    rw [N.ang_inj (l + 1) 1 (n' - n) (by push_cast; simp only at h; linarith)])
  have hx1 : ∀ n : ℤ, x + n ∉ range (fun n : ℤ => θ 1 + n) := fun n ⟨n', h⟩ => hv.ang (by
    have := th_add N (Or.inl ⟨_, N.land 1⟩ : θ 1 ∈ Th r a Z) (n' - n)
    rwa [show θ 1 + ((n' - n : ℤ) : ℝ) = x by push_cast; simp only at h; linarith] at this)
  -- the connected set
  set D := (g '' Ici 0 ∪ (K k ∪ ry r (a (fl k)) (θ l))) ∪ (fun s => r s T) '' uIcc x' y with hD
  have hl' : Ld r (θ l) (a (fl k)) := hk' ▸ N.land l
  have c1 : IsPreconnected (g '' Ici 0 ∪ (K k ∪ ry r (a (fl k)) (θ l))) :=
    (isPreconnected_Ici.image _ d1.cont).union (g 0) ⟨0, self_mem_Ici, rfl⟩ (Or.inl d1.start)
        ((N.conn k).isPreconnected.union _ (N.mem k) (Or.inl rfl) (E.ry_conn hl'))
  have c2 : IsPreconnected ((fun s => r s T) '' uIcc x' y) := isPreconnected_uIcc.image _
      (E.cont.comp (f := fun s : ℝ => (s, T)) (by fun_prop) fun s _ => ⟨mem_univ _, hT0⟩)
  have c3 : IsPreconnected D := c1.union (g T) (Or.inl ⟨T, hT0.le, rfl⟩) ⟨x', left_mem_uIcc,
      (hT T le_rfl).symm⟩ c2
  have hDF : ∀ z ∈ D, f c z ∉ F := by
    rintro z ((⟨t, ht, rfl⟩ | h | h) | ⟨s, hs, rfl⟩)
    · rw [d2 t ht]
      rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
      · rw [mul_zero]; exact hKF _ hv.start
      · rintro (h | h | ⟨t', ht', h⟩)
        · exact hv.off _ (by positivity) 1 h
        · exact hv.off (2 * t) (by positivity) 1 (h ▸ N.mem 1)
        · have h3 : 2 * t ∈ {t | 0 < t ∧ v t ∈ Rays r a Z} := ⟨by positivity, θ 1, Or.inl ⟨_,
            N.land 1⟩, t', ht', h.symm⟩
          rw [encard_eq_zero.1 h0] at h3; exact h3
    · exact hKF _ (H.pre_iff.2 (Or.inl h))
    · rcases h with h | ⟨t, ht, rfl⟩
      · exact hKF _ (H.pre_iff.2 (Or.inl (h ▸ N.mem k)))
      · obtain ⟨n₂, h3⟩ := N.dbl l
        rw [N.step _ ht]
        refine hrF _ _ (mul_pos two_pos ht) ?_
        have := hθ (-n₂)
        rwa [show θ (l + 1) + ((-n₂ : ℤ) : ℝ) = 2 * θ l by push_cast; linarith] at this
    · simp only
      rw [N.step _ hT0]
      refine hrF _ _ (mul_pos two_pos hT0) fun h => ?_
      by_cases hs' : s ∈ Ioo (min x' y) (max x' y)
      · refine h2 s hs' ?_
        obtain ⟨n₁, h⟩ := h
        simp only at h
        rw [← h, add_assoc]
        have h3 : θ 1 ∈ Tf r a Z (fl (l + 1)) := ⟨Or.inl ⟨_, N.land 1⟩, fun h => hne (cusp_inj
            N (tendsto_nhds_unique h (N.land 1)))⟩
        have := tf_add N h3 (n₁ + n)
        push_cast at this; exact this
      · have h3 : s = x' ∨ s = y := by
          rw [uIcc, mem_Icc] at hs
          rcases le_total x' y with h4 | h4
          · simp only [min_eq_left h4, max_eq_right h4, mem_Ioo, not_and_or, not_lt] at hs hs'
            rcases hs' with h5 | h5
            exacts [Or.inl (le_antisymm h5 hs.1), Or.inr (le_antisymm hs.2 h5)]
          · simp only [min_eq_right h4, max_eq_left h4, mem_Ioo, not_and_or, not_lt] at hs hs'
            rcases hs' with h5 | h5
            exacts [Or.inr (le_antisymm h5 hs.1), Or.inl (le_antisymm hs.2 h5)]
        rcases h3 with rfl | rfl
        · refine hx1 (-n) ?_
          rwa [show x + ((-n : ℤ) : ℝ) = 2 * s by push_cast; linarith]
        · rw [hm'] at h; exact hθ _ h
  obtain ⟨st, sg, sk, S⟩ := H.halfE
  obtain ⟨b, hb⟩ := NestP.const_on S.loc c3 fun z hz => H.off_slit.1 (hDF z hz)
  have h3 : r (θ l) T ∈ D := Or.inl (Or.inr (Or.inr (Or.inr ⟨T, hT0, rfl⟩)))
  have h4 : -r (θ l) T ∈ D := by
    refine Or.inr ⟨y, right_mem_uIcc, ?_⟩
    simp only
    rw [← N.rneg _ hT0, hy, show θ l + ((2 * M + 1 : ℤ) : ℝ) / 2 = θ l + 1 / 2 + M by
        push_cast; ring, E.add _ M hT0]
  have h5 := S.neg _ (H.off_slit.1 (hDF _ h3)).1
  rw [hb _ h3, hb _ h4] at h5
  cases b <;> simp at h5

/-- **the flower `1`**: the arc ends beside every ray of the flower -/
lemma gate_one (hp : p = 1 → Z = ∅) {x : ℝ} {v : ℝ → ℂ} (hv : Vrt r K a Z 1 x v) (h0 : cr r a Z v
    = 0) (hvZ : ∀ t, 0 ≤ t → v t ∉ Z) {l : Pt p q} (hl : fl l = 1) : ∃ m : ℤ, Nb (Tf r a Z (fl l))
    x (θ l + m) := by
  have E := N.ex
  have e1 : fl (1 : Pt p q) = 1 := by simp [fl]
  rcases Nat.lt_or_ge p 2 with h2 | h2
  · have hp1 : p = 1 := by have := NeZero.pos p; omega
    refine ⟨0, fun s hs _ => ?_⟩
    rcases hs.1 with ⟨j, h⟩ | ⟨z, hz, h⟩
    · subst hp1; exact hs.2 (Subsingleton.elim j (fl l) ▸ h)
    · rw [hp hp1] at hz; exact hz
  obtain ⟨z, hz, u, w, hu, hw, huw, hwu, hin, hno⟩ := N.char h2
  have hK1 : z ∉ K 1 := N.z_off z hz 1
  have hθ1 : θ 1 ∈ An r (a 1) := e1 ▸ N.land 1
  have hyz : ∀ s t : ℝ, 0 < t → r s t ≠ z := fun s t ht h => E.esc s t ht (h ▸ N.z_sub hz)
  -- the end of the arc is in the sector
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x + n ∈ Ioo u w := by
    set n : ℤ := -⌊x - u⌋ with hn
    have h3 : u ≤ x + n := by rw [hn]; push_cast; linarith [Int.floor_le (x - u)]
    have h4 : x + n < u + 1 := by rw [hn]; push_cast; linarith [Int.lt_floor_add_one (x - u)]
    have h5 {y : ℝ} (hy : Ld r y z) : y ≠ x + n := fun h => hv.ang (by
      have := th_add N (Or.inr ⟨z, hz, hy⟩ : y ∈ Th r a Z) (-n)
      rwa [show y + ((-n : ℤ) : ℝ) = x by push_cast; linarith] at this)
    refine ⟨n, h3.lt_of_ne (h5 hu), lt_of_not_ge fun h6 => ?_⟩
    obtain ⟨n₁, hn₁⟩ := hin _ hθ1
    obtain ⟨T, hT0, hT⟩ := hv.far
    have hray {y : ℝ} (hy : Ld r y z) : (v '' Ici 0 ∪ (K 1 ∪ ry r (a 1) (θ 1))) ⊆ (ry r z y)ᶜ := by
      have hyT : y ∈ Th r a Z := Or.inr ⟨z, hz, hy⟩
      rintro _ (⟨t, ht, rfl⟩ | h | h) (h' | ⟨t', ht', h'⟩)
      · exact hvZ t ht (h' ▸ hz)
      · rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
        · exact E.esc y t' ht' (h' ▸ N.sub _ hv.start)
        · have h7 : t ∈ {t | 0 < t ∧ v t ∈ Rays r a Z} := ⟨ht, y, hyT, t', ht', h'.symm⟩
          rw [encard_eq_zero.1 h0] at h7; exact h7
      · exact hK1 (h' ▸ h)
      · exact E.esc y t' ht' (h' ▸ N.sub _ h)
      · rcases h with h | ⟨t, ht, h⟩
        · exact hK1 (h' ▸ h ▸ e1 ▸ N.mem 1)
        · exact hyz _ t ht (h.trans h')
      · rcases h with h | ⟨t, ht, h⟩
        · exact E.esc y t' ht' (h' ▸ h ▸ N.sub 1 (e1 ▸ N.mem 1))
        · obtain ⟨-, k, rfl⟩ := (E.inj _ _ _ _ ht ht').1 (h.trans h'.symm)
          exact cusp_cen N (E.ld_add k hθ1) hz hy
    refine E.sep RayL.janiszewski hu hw hyz huw hwu hn₁ ⟨h6.lt_of_ne (h5 hw), h4⟩
        one_pos hT0 (C := v '' Ici 0 ∪ (K 1 ∪ ry r (a 1) (θ 1)))
      ((isPreconnected_Ici.image _ hv.cont).union (v 0) ⟨0, self_mem_Ici, rfl⟩ (Or.inl hv.start)
          ((N.conn 1).isPreconnected.union (a 1) (e1 ▸ N.mem 1) (Or.inl rfl) (E.ry_conn hθ1)))
          ?_ ?_ ?_
    · exact Or.inr (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, (E.add _ _ one_pos).symm⟩))
    · exact Or.inl ⟨T, hT0.le, by rw [hT T le_rfl, E.add _ _ hT0]⟩
    · rw [compl_union]; exact subset_inter (hray hu) (hray hw)
  obtain ⟨m, hm⟩ := hin (θ l) (hl ▸ N.land l)
  -- no other ray in the sector
  have key : ∀ s ∈ Tf r a Z 1, s ∉ Ioo u w := fun s hs hs' => by
    rcases hs.1 with ⟨j, h⟩ | ⟨z', hz', h⟩
    swap
    · exact hno z' hz' s h hs'
    have hj : j ≠ 1 := fun e => hs.2 (e ▸ h)
    obtain ⟨z', hz', u', w', hu', hw', h3, h4, h5, h6⟩ := N.sepF 1 j hj.symm
    obtain ⟨n₁, h7⟩ := h5 (θ l) (hl ▸ N.land l)
    obtain ⟨n₂, h8⟩ := h6 s h
    -- the interval `(u, w)`, moved by `n₁ - m`, is in `[u', w']`
    have h9 : u' ≤ u + (n₁ - m) := le_of_not_gt fun h => hno z' hz' _ (E.ld_add (m - n₁) hu')
        ⟨by push_cast; linarith, by push_cast; linarith [h7.1, hm.2]⟩
    have h10 : w + (n₁ - m) ≤ w' := le_of_not_gt fun h => hno z' hz' _ (E.ld_add (m - n₁) hw')
        ⟨by push_cast; linarith [h7.2, hm.1], by push_cast; linarith⟩
    have h11 : ((n₁ - m : ℤ) : ℝ) < n₂ := by push_cast; linarith [h8.1, hs'.2]
    have h12 : (n₂ : ℝ) < ((n₁ - m + 1 : ℤ) : ℝ) := by push_cast; linarith [h8.2, hs'.1]
    have h13 : n₁ - m < n₂ := by exact_mod_cast h11
    have h14 : n₂ < n₁ - m + 1 := by exact_mod_cast h12
    omega
  refine ⟨m - n, fun s hs h => ?_⟩
  rw [hl] at hs
  refine key _ (tf_add N hs n) ⟨?_, ?_⟩
  · have := lt_min hn.1 hm.1
    rcases min_choice x (θ l + ((m - n : ℤ) : ℝ)) with e | e <;> rw [e] at h <;> push_cast at h
        <;> linarith [h.1, hn.1, hm.1]
  · rcases max_choice x (θ l + ((m - n : ℤ) : ℝ)) with e | e <;> rw [e] at h <;> push_cast at h
      <;> linarith [h.2, hn.2, hm.2]

/-- **T7**: every ray at a cusp has a gate. -/
theorem gates (hp : p = 1 → Z = ∅) {A : Set (Cl p q)} (hT : ∀ σ ∈ A, ¬σ.Triv)
    (hA : ∀ σ ∈ A, Rz c r K a θ A σ)
    (h :
      ∃ x v,
        Vrt r K a Z 1 x v ∧
          cr r a Z v = 0 ∧ (∀ t, 0 ≤ t → v t ∉ Z) ∧ ∀ σ ∈ A, NC r K a θ v σ)
    (l : Pt p q) : Gate r K a θ Z A l :=
  by
  obtain ⟨x, v, h1, h2, h3, h4⟩ := h
  have key : ∀ i : ℕ, i < p → ∀ l : Pt p q, fl l = -(i : ZMod p) → Gate r K a θ Z A l := by
    intro i;
    induction i with
    | zero =>
      intro _ l hl
      have hl : fl l = 0 := by simpa using hl
      obtain ⟨m, hm⟩ := gate_one N hp h1 h2 h3 (l := l + 1) (by rw [fl_succ, hl, zero_add])
      exact gate_zero N hT hA h1 h2 h3 h4 hl hm
    | succ i ih =>
      intro hi l hl
      refine
        gate_step N hT hA (fun h => ?_)
          (ih (by omega) (l + 1) (by rw [fl_succ, hl]; push_cast; ring))
      rw [hl, neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact key (-fl l).val (ZMod.val_lt _) l (by rw [ZMod.natCast_zmod_val, neg_neg])

/-- **From disjoint rectangles to gates at every ray.** -/
theorem gates_real (hp : p = 1 → Z = ∅) {A : Set (Cl p q)} (ι : Type) [Finite ι]
    [Nonempty ι] (W : ι → ℝ) (Q : ι → ℂ → ℂ) (σ : ι → Cl p q) (R : Real r K a θ ι W Q σ)
    (hAσ : A ⊆ range σ) (hT : ∀ τ ∈ A, ¬τ.Triv) (hA : ∀ τ ∈ A, Rz c r K a θ A τ)
    (l : Pt p q) : Gate r K a θ Z A l :=
  by
  obtain ⟨k, x, v, h1, h2, h3, h4⟩ := startV N ι W Q σ R
  exact
    gates N hp hT hA
      (align0 N hT hA
        ⟨k, x, v, h1, h2, h3, fun τ hτ => by obtain ⟨i, rfl⟩ := hAσ hτ; exact h4 i⟩)
      l
end
end MLC.Ga
