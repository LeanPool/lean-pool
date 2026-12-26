/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Audit.OwnTheoremB
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Counting edges gives the inside: Jordan's theorem for polygons

`inside_iff_enclosed`: a point `x` is `Inside` the polygon `p` (the ray to the right crosses an
odd number of
edges) if and only if `x` is not on `p` and the connected component of the plane without `p` that
contains `x`
is bounded. `statement_jordan`: version B of the theorem with this second definition of the inside.

In the comments of this file, a set is *in one piece* if it is connected or empty (Mathlib's
`IsPreconnected`). The bounding-box argument draws on `Audit/OwnTheoremB.lean` from the earlier
orthogonal-polygon formalization credited in `formalization.yaml`. -/

@[expose] public section

namespace VertexGuards.InteriorForm
open VertexGuards.PolygonCoordinates Set Filter Topology Relation

/-! ## The plane near a point where two segments start -/

theorem D_comb (a b x y : ℝ × ℝ) {s t : ℝ} (h : s + t = 1) : D a b (s • x + t • y) = s * D a b x +
  t * D a b y := by
  obtain rfl : s = 1 - t := by linarith
  simp only [D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem half_pos (a b : ℝ × ℝ) : Convex ℝ {x | 0 < D a b x} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at *
  rw [D_comb a b x y hst]
  rcases hs.eq_or_lt with h | h
  · obtain rfl : t = 1 := by linarith
    subst h; linarith
  · have := mul_pos h hx; have := mul_nonneg ht hy.le; linarith

theorem half_neg (a b : ℝ × ℝ) : Convex ℝ {x | D a b x < 0} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq] at *
  rw [D_comb a b x y hst]
  rcases hs.eq_or_lt with h | h
  · obtain rfl : t = 1 := by linarith
    subst h; linarith
  · have := mul_pos h (neg_pos.2 hx); have := mul_nonneg ht (neg_pos.2 hy).le; linarith

/-- the point `z + s (a - z)` -/
def ray (z a : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (z.1 + s * (a.1 - z.1), z.2 + s * (a.2 - z.2))

theorem mem_ray {z a x : ℝ × ℝ} : x ∈ between z a ↔ ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = ray z a s := by
  unfold between ray
  constructor
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, h0, h1, by ext <;> simp only <;> ring⟩
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, h0, h1, by ext <;> simp only <;> ring⟩

theorem param {z a x : ℝ × ℝ} (h : a ≠ z) (h0 : D z a x = 0) : ∃ s, x = ray z a s := by
  unfold D at h0
  by_cases h1 : a.1 - z.1 = 0
  · have h2 : a.2 - z.2 ≠ 0 := fun h2 => h (Prod.ext (by linarith) (by linarith))
    refine ⟨(x.2 - z.2) / (a.2 - z.2), Prod.ext ?_ ?_⟩
    · have : (a.2 - z.2) * (x.1 - z.1) = 0 := by rw [h1] at h0; linarith
      have := (mul_eq_zero.1 this).resolve_left h2
      simp only [ray, h1]; linarith
    · simp only [ray]; field_simp; ring
  · refine ⟨(x.1 - z.1) / (a.1 - z.1), Prod.ext ?_ ?_⟩
    · simp only [ray]; field_simp; ring
    · simp only [ray]; field_simp; linarith

/-- a convex set that contains `z` but not `a` meets the ray from `z` through `a` only between `z`
and `a` -/
theorem in_ray {O : Set (ℝ × ℝ)} (cO : Convex ℝ O) {z a : ℝ × ℝ} (hz : z ∈ O) (ha : a ∉ O) {s : ℝ}
  (hs : 0 ≤ s)
    (hx : ray z a s ∈ O) : ray z a s ∈ between z a := by
  refine mem_ray.2 ⟨s, hs, ?_, rfl⟩
  by_contra h
  push Not at h
  have hs' : s ≠ 0 := by linarith
  refine ha (cO.segment_subset hz hx ?_)
  rw [← between_eq]
  refine ⟨1 / s, by positivity, (div_le_one (by linarith)).2 h.le, ?_⟩
  ext <;> simp only [ray] <;> field_simp <;> ring

/-- **Two segments from `z` cut a small convex neighborhood into two pieces.** If the segments
from `z` to `a`
and to `b` meet only in `z`, and `a` and `b` lie outside the convex open set `O`, then `O` without
the two
segments is the union of two sets in one piece each. -/
theorem two_pieces {O : Set (ℝ × ℝ)} (cO : Convex ℝ O) (oO : IsOpen O) {z a b : ℝ × ℝ} (hz : z ∈
  O) (ha : a ∉ O)
    (hb : b ∉ O) (hab : ∀ x, x ∈ between z a → x ∈ between z b → x = z) :
    ∃ A B : Set (ℝ × ℝ), IsPreconnected A ∧ IsPreconnected B ∧ O \ (between z a ∪ between z b) = A
      ∪ B := by
  -- two different lines
  have key : ∀ {a b : ℝ × ℝ}, a ∉ O → b ∉ O → 0 < D z a b →
      ∃ A B : Set (ℝ × ℝ), IsPreconnected A ∧ IsPreconnected B ∧ O \ (between z a ∪ between z b) =
        A ∪ B := by
    intro a b ha hb hd
    have az : a ≠ z := by rintro rfl; exact ha hz
    have bz : b ≠ z := by rintro rfl; exact hb hz
    have ea : ∀ s, D z a (ray z a s) = 0 ∧ D z b (ray z a s) = - (s * D z a b) := by
      intro s; constructor <;> simp only [D, ray] <;> ring
    have eb : ∀ s, D z b (ray z b s) = 0 ∧ D z a (ray z b s) = s * D z a b := by
      intro s; constructor <;> simp only [D, ray] <;> ring
    refine ⟨O ∩ ({x | 0 < D z a x} ∩ {x | D z b x < 0}), O ∩ {x | D z a x < 0} ∪ O ∩ {x | 0 < D z
      b x},
      (cO.inter ((half_pos z a).inter (half_neg z b))).isPreconnected, ?_, ?_⟩
    · -- a point on the far side of both
      have T : Tendsto (fun e : ℝ => ((z.1 - e * (a.1 - z.1 + (b.1 - z.1)), z.2 - e * (a.2 - z.2 +
        (b.2 - z.2))) : ℝ × ℝ))
          (𝓝[>] 0) (𝓝 z) := by
        have : Continuous (fun e : ℝ => ((z.1 - e * (a.1 - z.1 + (b.1 - z.1)), z.2 - e * (a.2 -
          z.2 + (b.2 - z.2))) :
          ℝ × ℝ)) := by fun_prop
        have := this.tendsto 0
        simp only [zero_mul, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨e, h1, h2⟩ := ((T.eventually (oO.mem_nhds hz)).and self_mem_nhdsWithin).exists
      have h2 : 0 < e := h2
      have := mul_pos h2 hd
      refine IsPreconnected.union _ ⟨h1, ?_⟩ ⟨h1, ?_⟩ (cO.inter (half_neg z a)).isPreconnected
        (cO.inter (half_pos z b)).isPreconnected
      · simp only [mem_ofPred_eq, D] at *; linarith
      · simp only [mem_ofPred_eq, D] at *; linarith
    · ext x
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : D z a x < 0
        · exact .inr (.inl ⟨h1, h3⟩)
        by_cases h4 : 0 < D z b x
        · exact .inr (.inr ⟨h1, h4⟩)
        push Not at h3 h4
        rcases h3.eq_or_lt with h5 | h5
        · exfalso
          obtain ⟨s, rfl⟩ := param az h5.symm
          rw [(ea s).2] at h4
          have : 0 ≤ s := by by_contra h6; push Not at h6; nlinarith
          exact h2 (.inl (in_ray cO hz ha this h1))
        rcases h4.eq_or_lt with h6 | h6
        · exfalso
          obtain ⟨s, rfl⟩ := param bz h6
          rw [(eb s).2] at h3
          have : 0 ≤ s := by by_contra h6; push Not at h6; nlinarith
          exact h2 (.inr (in_ray cO hz hb this h1))
        · exact .inl ⟨h1, h5, h6⟩
      · intro h1
        have h2 : x ∈ O := by rcases h1 with h1 | h1 | h1 <;> exact h1.1
        have h3 : (0 < D z a x ∧ D z b x < 0) ∨ D z a x < 0 ∨ 0 < D z b x := by
          rcases h1 with h1 | h1 | h1
          · exact .inl h1.2
          · exact .inr (.inl h1.2)
          · exact .inr (.inr h1.2)
        refine ⟨h2, ?_⟩
        rintro (h4 | h4) <;> obtain ⟨s, s0, _, rfl⟩ := mem_ray.1 h4 <;> have := mul_nonneg s0 hd.le
        · rw [(ea s).1, (ea s).2] at h3
          rcases h3 with h3 | h3 | h3 <;> linarith [h3]
        · rw [(eb s).1, (eb s).2] at h3
          rcases h3 with h3 | h3 | h3 <;> linarith [h3]
  have az : a ≠ z := by rintro rfl; exact ha hz
  have bz : b ≠ z := by rintro rfl; exact hb hz
  have sw : D z b a = - D z a b := by unfold D; ring
  rcases lt_trichotomy (D z a b) 0 with hd | hd | hd
  · obtain ⟨A, B, h1, h2, h3⟩ := key hb ha (by rw [sw]; linarith)
    exact ⟨A, B, h1, h2, by rw [union_comm (between z a)]; exact h3⟩
  · -- one line: `b` lies opposite to `a`
    obtain ⟨l, hl⟩ := param az hd
    have l0 : l < 0 := by
      by_contra h
      push Not at h
      have h1 : l ≠ 0 := by rintro rfl; exact bz (by rw [hl]; ext <;> simp [ray])
      have h2 : 0 < l := lt_of_le_of_ne h h1.symm
      have m0 : 0 < min 1 l := lt_min one_pos h2
      have h3 := hab (ray z a (min 1 l)) (mem_ray.2 ⟨_, m0.le, min_le_left _ _, rfl⟩)
        (mem_ray.2 ⟨min 1 l / l, by positivity, (div_le_one h2).2 (min_le_right _ _), by
          rw [hl]; ext <;> simp only [ray] <;> field_simp <;> ring⟩)
      have e1 := congrArg Prod.fst h3
      have e2 := congrArg Prod.snd h3
      simp only [ray] at e1 e2
      have e3 : min 1 l * (a.1 - z.1) = 0 := by linarith
      have e4 : min 1 l * (a.2 - z.2) = 0 := by linarith
      have e3 := (mul_eq_zero.1 e3).resolve_left m0.ne'
      have e4 := (mul_eq_zero.1 e4).resolve_left m0.ne'
      exact az (Prod.ext (by linarith) (by linarith))
    have ea : ∀ s, D z a (ray z a s) = 0 := by intro s; simp only [D, ray]; ring
    have eb : ∀ s, ray z b s = ray z a (s * l) := by
      intro s; rw [hl]; ext <;> simp only [ray] <;> ring
    refine ⟨O ∩ {x | 0 < D z a x}, O ∩ {x | D z a x < 0}, (cO.inter (half_pos z a)).isPreconnected,
      (cO.inter (half_neg z a)).isPreconnected, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy (D z a x) 0 with h3 | h3 | h3
      · exact .inr ⟨h1, h3⟩
      · exfalso
        obtain ⟨s, rfl⟩ := param az h3
        rcases le_or_gt 0 s with h4 | h4
        · exact h2 (.inl (in_ray cO hz ha h4 h1))
        · have h5 : ray z a s = ray z b (s / l) := by rw [eb, div_mul_cancel₀ _ l0.ne]
          rw [h5] at h1 h2
          exact h2 (.inr (in_ray cO hz hb (div_nonneg_of_nonpos h4.le l0.le) h1))
      · exact .inl ⟨h1, h3⟩
    · intro h1
      have h2 : D z a x ≠ 0 := by
        rcases h1 with h1 | h1
        · exact ne_of_gt h1.2
        · exact ne_of_lt h1.2
      refine ⟨by rcases h1 with h1 | h1 <;> exact h1.1, ?_⟩
      rintro (h4 | h4) <;> obtain ⟨s, s0, _, rfl⟩ := mem_ray.1 h4
      · exact h2 (ea s)
      · exact h2 (by rw [eb]; exact ea _)
  · exact key ha hb hd

/-- a point of a segment that is not one of its ends cuts it into two segments that meet only
there -/
theorem split {a b z : ℝ × ℝ} (hz : z ∈ between a b) (h1 : z ≠ a) (h2 : z ≠ b) :
    (∀ x, x ∈ between a b ↔ x ∈ between z a ∨ x ∈ between z b) ∧
      ∀ x, x ∈ between z a → x ∈ between z b → x = z := by
  obtain ⟨t, t0, t1, rfl⟩ := id hz
  have t2 : 0 < t := lt_of_le_of_ne t0 fun h => h1 (by subst h; ext <;> simp)
  have t3 : t < 1 := lt_of_le_of_ne t1 fun h => h2 (by subst h; ext <;> simp)
  have hab : a ≠ b := by rintro rfl; exact h1 (by ext <;> simp only <;> ring)
  have t4 : (1 - t) ≠ 0 := by linarith
  constructor
  · intro x
    constructor
    · rintro ⟨s, s0, s1, rfl⟩
      rcases le_total s t with h | h
      · refine .inl (mem_ray.2 ⟨1 - s / t, by have := (div_le_one t2).2 h; linarith,
          by have := div_nonneg s0 t2.le; linarith, ?_⟩)
        ext <;> simp only [ray] <;> field_simp <;> ring
      · refine .inr (mem_ray.2 ⟨(s - t) / (1 - t), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith), ?_⟩)
        ext <;> simp only [ray] <;> field_simp <;> ring
    · rw [between_eq] at hz
      rw [between_eq, between_eq, between_eq]
      rintro (h | h)
      · exact (convex_segment a b).segment_subset hz (left_mem_segment _ _ _) h
      · exact (convex_segment a b).segment_subset hz (right_mem_segment _ _ _) h
  · intro x h3 h4
    obtain ⟨u, u0, _, rfl⟩ := mem_ray.1 h3
    obtain ⟨w, w0, _, e⟩ := mem_ray.1 h4
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [ray] at e1 e2
    have h5 : (u * t + w * (1 - t)) * (b.1 - a.1) = 0 := by linarith
    have h6 : (u * t + w * (1 - t)) * (b.2 - a.2) = 0 := by linarith
    have h7 : u * t + w * (1 - t) = 0 := by
      by_contra h7
      have h5 := (mul_eq_zero.1 h5).resolve_left h7
      have h6 := (mul_eq_zero.1 h6).resolve_left h7
      exact hab (Prod.ext (by linarith) (by linarith))
    have h8 : 0 ≤ w * (1 - t) := mul_nonneg w0 (by linarith)
    have h9 : 0 ≤ u * t := mul_nonneg u0 t0
    have h10 : u = 0 := (mul_eq_zero.1 (by linarith : u * t = 0)).resolve_right t2.ne'
    subst h10
    ext <;> simp [ray]

section
variable {n : ℕ} {p : Poly n}

theorem nxt_inj {i j : Fin n} (h : nxt i = nxt j) : i = j := by
  rw [nxt_rot, nxt_rot] at h; exact (finRotate n).injective h

/-- near each of its points a polygon consists of two segments that start there and meet only
there -/
theorem two_rays {z : ℝ × ℝ} (hz : p.On z) : ∃ a b, a ≠ z ∧ b ≠ z ∧
    (∀ x, x ∈ between z a → x ∈ between z b → x = z) ∧
    ∀ᶠ y in 𝓝 z, (p.On y ↔ y ∈ between z a ∨ y ∈ between z b) := by
  by_cases hc : ∃ i, z = p.v i
  · -- a corner
    obtain ⟨i, rfl⟩ := hc
    obtain ⟨j, rfl⟩ : ∃ j, nxt j = i := by
      obtain ⟨j, hj⟩ := (finRotate n).surjective i
      exact ⟨j, by rw [nxt_rot]; exact hj⟩
    refine ⟨p.v j, p.v (nxt (nxt j)), next_ne j, (next_ne (nxt j)).symm, fun x h1 h2 => ?_, ?_⟩
    · rw [between_symm] at h1; exact p.consecutive j x h1 h2
    · have far : ∀ k, k ≠ j → k ≠ nxt j → p.v (nxt j) ∉ between (p.v k) (p.v (nxt k)) := by
        intro k h1 h2 h3
        have h4 : p.v (nxt j) ∈ between (p.v (nxt j)) (p.v (nxt (nxt j))) := left_mem _ _
        by_cases h5 : nxt (nxt j) = k
        · subst h5; exact next_ne (nxt j) (p.consecutive (nxt j) _ h4 h3)
        · exact p.others (nxt j) k h2.symm h5 (fun h => h1 (nxt_inj h)) _ h4 h3
      have E : ∀ᶠ y in 𝓝 (p.v (nxt j)), ∀ k, k ≠ j → k ≠ nxt j → y ∉ between (p.v k) (p.v (nxt k))
        := by
        refine eventually_all.2 fun k => ?_
        by_cases h : k ≠ j ∧ k ≠ nxt j
        · filter_upwards [(between_closed _ _).isOpen_compl.mem_nhds (far k h.1 h.2)] with y hy _
            _ using hy
        · exact .of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
      filter_upwards [E] with y hy
      constructor
      · rintro ⟨k, hk⟩
        by_cases h1 : k = j
        · subst h1; rw [between_symm] at hk; exact .inl hk
        by_cases h2 : k = nxt j
        · subst h2; exact .inr hk
        · exact absurd hk (hy k h1 h2)
      · rintro (h | h)
        · exact ⟨j, by rwa [between_symm]⟩
        · exact ⟨nxt j, h⟩
  · -- a point of an edge that is not a corner
    push Not at hc
    obtain ⟨i, hi⟩ := hz
    obtain ⟨h1, h2⟩ := split hi (hc i) (hc (nxt i))
    refine ⟨p.v i, p.v (nxt i), (hc i).symm, (hc (nxt i)).symm, h2, ?_⟩
    have E : ∀ᶠ y in 𝓝 z, ∀ k, k ≠ i → y ∉ between (p.v k) (p.v (nxt k)) := by
      refine eventually_all.2 fun k => ?_
      by_cases h : k = i
      · exact .of_forall fun y h1 => absurd h h1
      · filter_upwards [(between_closed _ _).isOpen_compl.mem_nhds
          fun h3 => h (only_side hi (hc i) (hc (nxt i)) h3)] with y hy _ using hy
    filter_upwards [E] with y hy
    rw [← h1 y]
    refine ⟨?_, fun h => ⟨i, h⟩⟩
    rintro ⟨k, hk⟩
    by_cases h : k = i
    · subst h; exact hk
    · exact absurd hk (hy k h)

/-- near each of its points a polygon has two sides, each in one piece; the neighborhood `O` can
be chosen in
any given one -/
theorem local_two {z : ℝ × ℝ} (hz : p.On z) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 z) : ∃ O ⊆ W, IsOpen O ∧
  z ∈ O ∧
    ∃ A B : Set (ℝ × ℝ), IsPreconnected A ∧ IsPreconnected B ∧ O \ {x | p.On x} = A ∪ B := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := two_rays hz
  have h5 : {a}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds fun h => h1 (mem_singleton_iff.1 h).symm
  have h6 : {b}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds fun h => h2 (mem_singleton_iff.1 h).symm
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (inter_mem h4 (inter_mem h5 h6)))
  have hzr := Metric.mem_ball_self (x := z) r0
  obtain ⟨A, B, h7, h8, h9⟩ := two_pieces (convex_ball z r) Metric.isOpen_ball hzr
    (fun h => (hr h).2.2.1 rfl) (fun h => (hr h).2.2.2 rfl) h3
  refine ⟨_, fun x hx => (hr hx).1, Metric.isOpen_ball, hzr, A, B, h7, h8, ?_⟩
  rw [← h9]
  ext x
  constructor
  · exact fun h => ⟨h.1, fun h' => h.2 ((hr h.1).2.1.2 h')⟩
  · exact fun h => ⟨h.1, fun h' => h.2 ((hr h.1).2.1.1 h')⟩

/-- on a set in one piece that does not meet the polygon the parity is constant -/
theorem par_eq_on {A : Set (ℝ × ℝ)} (hA : IsPreconnected A) (hU : A ⊆ {x | p.On x}ᶜ) {x y : ℝ × ℝ}
  (hx : x ∈ A)
    (hy : y ∈ A) : par p x = par p y := by
  have hd : Disjoint {x | ¬ p.On x ∧ par p x = 0} {x | ¬ p.On x ∧ par p x = 1} := by
    rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  have hs : A ⊆ {x | ¬ p.On x ∧ par p x = 0} ∪ {x | ¬ p.On x ∧ par p x = 1} := by
    intro z hz
    by_cases h2 : par p z = 1
    · exact .inr ⟨hU hz, h2⟩
    · exact .inl ⟨hU hz, (z01 _).1 h2⟩
  rcases hA.subset_or_subset (isOpen_par 0) (isOpen_par 1) hd hs with h | h <;> rw [(h hx).2, (h
    hy).2]

/-- near a point of the polygon all points of the same parity lie together in a set in one piece
of this
parity -/
theorem local_sides {z : ℝ × ℝ} (hz : p.On z) (a : ZMod 2) : ∃ O, IsOpen O ∧ z ∈ O ∧
    ∃ E, IsPreconnected E ∧ E ⊆ {x | ¬ p.On x ∧ par p x = a} ∧ O ∩ {x | ¬ p.On x ∧ par p x = a} ⊆
      E := by
  obtain ⟨O, _, oO, hzO, A, B, hA, hB, hAB⟩ := local_two hz univ_mem
  have A1 : A ⊆ {x | p.On x}ᶜ := fun x hx => (hAB ▸ .inl hx : x ∈ O \ {x | p.On x}).2
  have B1 : B ⊆ {x | p.On x}ᶜ := fun x hx => (hAB ▸ .inr hx : x ∈ O \ {x | p.On x}).2
  obtain ⟨q, q1, q2, q3⟩ := mem_closure_iff_nhds.1 (touches a hz) O (oO.mem_nhds hzO)
  obtain ⟨r, r1, r2, r3⟩ := mem_closure_iff_nhds.1 (touches (a + 1) hz) O (oO.mem_nhds hzO)
  have ne : a + 1 ≠ a := (by decide : ∀ a : ZMod 2, a + 1 ≠ a) a
  have key : ∀ {A B : Set (ℝ × ℝ)}, IsPreconnected A → IsPreconnected B → A ⊆ {x | p.On x}ᶜ → B ⊆
    {x | p.On x}ᶜ →
      O \ {x | p.On x} = A ∪ B → q ∈ A → ∃ E, IsPreconnected E ∧ E ⊆ {x | ¬ p.On x ∧ par p x = a} ∧
        O ∩ {x | ¬ p.On x ∧ par p x = a} ⊆ E := by
    intro A B hA hB A1 B1 hAB hq
    have pA : ∀ x ∈ A, par p x = a := fun x hx => (par_eq_on hA A1 hx hq).trans q3
    have hr : r ∈ B := by
      have : r ∈ A ∪ B := hAB ▸ ⟨r1, r2⟩
      exact this.resolve_left fun h => ne (r3.symm.trans (pA r h))
    refine ⟨A, hA, fun x hx => ⟨A1 hx, pA x hx⟩, ?_⟩
    rintro x ⟨h1, h2, h3⟩
    have : x ∈ A ∪ B := hAB ▸ ⟨h1, h2⟩
    exact this.resolve_right fun h => ne (r3.symm.trans ((par_eq_on hB B1 hr h).trans h3))
  refine ⟨O, oO, hzO, ?_⟩
  have hq : q ∈ A ∪ B := hAB ▸ ⟨q1, q2⟩
  rcases hq with hq | hq
  · exact key hA hB A1 B1 hAB hq
  · exact key hB hA B1 A1 (hAB.trans (union_comm _ _)) hq

theorem on_connected : IsPreconnected {x | p.On x} := by
  have : {x | p.On x} = ⋃ i, between (p.v i) (p.v (nxt i)) := by ext x; simp [Poly.On]
  rw [this]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => ?_) fun i j => ?_
  · rw [between_eq]; exact (convex_segment _ _).isPreconnected
  · exact round (A := fun j => ReflTransGen (fun i j : Fin n =>
      (between (p.v i) (p.v (nxt i)) ∩ between (p.v j) (p.v (nxt j))).Nonempty) i j)
      (fun k hk => hk.tail ⟨p.v (nxt k), right_mem _ _, left_mem _ _⟩) ReflTransGen.refl j

/-- every point of the polygon lies in the closure of every connected component of the plane
without the
polygon -/
theorem reaches {x : ℝ × ℝ} (hx : ¬ p.On x) : {z | p.On z} ⊆ closure (connectedComponentIn {y |
  p.On y}ᶜ x) := by
  set W := connectedComponentIn {y | p.On y}ᶜ x with hW
  have oU : IsOpen {y | p.On y}ᶜ := on_closed.isOpen_compl
  have WU : W ⊆ {y | p.On y}ᶜ := connectedComponentIn_subset _ _
  have xW : x ∈ W := mem_connectedComponentIn hx
  have pW : ∀ w ∈ W, par p w = par p x := fun w hw => par_eq_on
    isPreconnected_connectedComponentIn WU hw xW
  let V : Set (ℝ × ℝ) := interior {z | p.On z → z ∈ closure W}
  have good : ∀ z, p.On z → z ∈ closure W → z ∈ V := by
    intro z h1 h2
    obtain ⟨O, oO, hzO, E, hE, E1, E2⟩ := local_sides h1 (par p x)
    obtain ⟨w, w1, w2⟩ := mem_closure_iff_nhds.1 h2 O (oO.mem_nhds hzO)
    have w3 : w ∈ E := E2 ⟨w1, WU w2, pW w w2⟩
    have EW : E ⊆ W := by
      rw [hW, connectedComponentIn_eq w2]
      exact hE.subset_connectedComponentIn w3 fun y hy => (E1 hy).1
    refine mem_interior.2 ⟨O, fun z' h3 h4 => ?_, oO, hzO⟩
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨q, q1, q2⟩ := mem_closure_iff_nhds.1 (touches (par p x) h4) (N ∩ O) (inter_mem hN
      (oO.mem_nhds h3))
    exact ⟨q, q1.1, EW (E2 ⟨q1.2, q2⟩)⟩
  -- the closure of the component meets the polygon
  have some : ∃ z, p.On z ∧ z ∈ closure W := by
    by_contra h; push Not at h
    have cl : closure W ⊆ W := by
      intro y hy
      have h1 : y ∈ {y | p.On y}ᶜ := fun h2 => h y h2 hy
      have h2 : IsOpen (connectedComponentIn {y | p.On y}ᶜ y) := oU.connectedComponentIn
      obtain ⟨w, w1, w2⟩ := mem_closure_iff_nhds.1 hy _ (h2.mem_nhds (mem_connectedComponentIn h1))
      rw [hW, connectedComponentIn_eq w2, ← connectedComponentIn_eq w1]
      exact mem_connectedComponentIn h1
    have h3 : IsClopen W := ⟨isClosed_of_closure_subset cl, oU.connectedComponentIn⟩
    have h4 := h3.eq_univ ⟨x, xW⟩
    have i : Fin n := ⟨0, by have := p.three; omega⟩
    exact WU (h4 ▸ mem_univ (p.v i)) ⟨i, left_mem _ _⟩
  by_contra h
  obtain ⟨z, h1, h2⟩ := not_subset.1 h
  obtain ⟨z', h3, h4⟩ := some
  obtain ⟨y, y1, y2, y3⟩ := on_connected (p := p) (closure W)ᶜ V isClosed_closure.isOpen_compl
    isOpen_interior
    (fun y hy => by
      by_cases h5 : y ∈ closure W
      · exact .inr (good y hy h5)
      · exact .inl h5)
    ⟨z, h1, h2⟩ ⟨z', h3, good z' h3 h4⟩
  exact y2 (interior_subset y3 y1)

/-- **Two points that are not on the polygon and have the same parity lie in the same component.**
-/
theorem same_piece {x y : ℝ × ℝ} (hx : ¬ p.On x) (hy : ¬ p.On y) (h : par p x = par p y) :
    connectedComponentIn {y | p.On y}ᶜ x = connectedComponentIn {y | p.On y}ᶜ y := by
  have i : Fin n := ⟨0, by have := p.three; omega⟩
  have hz : p.On (p.v i) := ⟨i, left_mem _ _⟩
  obtain ⟨O, oO, hzO, E, hE, E1, E2⟩ := local_sides hz (par p x)
  have key : ∀ {y : ℝ × ℝ}, ¬ p.On y → par p x = par p y → ∃ w ∈ connectedComponentIn {y | p.On
    y}ᶜ y, w ∈ E := by
    intro y hy h
    obtain ⟨w, w1, w2⟩ := mem_closure_iff_nhds.1 (reaches hy hz) O (oO.mem_nhds hzO)
    refine ⟨w, w2, E2 ⟨w1, connectedComponentIn_subset _ _ w2, ?_⟩⟩
    rw [h]
    exact par_eq_on isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) w2
      (mem_connectedComponentIn hy)
  obtain ⟨w, w1, w2⟩ := key hx rfl
  obtain ⟨w', w3, w4⟩ := key hy h
  rw [connectedComponentIn_eq w1, connectedComponentIn_eq w3]
  exact connectedComponentIn_eq (hE.subset_connectedComponentIn w2 (fun y hy => (E1 hy).1) w4)

end

/-! ## The result -/

/-- `x` is enclosed by the polygon `p`: it is not on `p`, and the connected component of the plane
without `p`
that contains `x` is bounded -/
def Enclosed {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : Prop :=
  ¬ p.On x ∧ Bornology.IsBounded (connectedComponentIn {y | p.On y}ᶜ x)

/-- **Jordan's theorem for polygons**: the ray to the right crosses an odd number of edges exactly
for the
points in a bounded component of the plane without the polygon -/
theorem inside_iff_enclosed {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : Inside p x ↔ Enclosed p x := by
  have : Nonempty (Fin n) := ⟨⟨0, by have := p.three; omega⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_min fun i => (p.v i).1
  obtain ⟨b, hb⟩ := Finite.exists_max fun i => (p.v i).1
  obtain ⟨a', ha'⟩ := Finite.exists_min fun i => (p.v i).2
  obtain ⟨b', hb'⟩ := Finite.exists_max fun i => (p.v i).2
  rw [inside_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (p.v a).1 (p.v b).1 ×ˢ Icc (p.v a').2 (p.v b').2)).isBounded.subset fun y hy
        => ?_⟩
    have h3 : par p y = 1 := (par_eq_on isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hy
      (mem_connectedComponentIn h1)).trans h2
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, l, hl⟩ := box h3
    exact ⟨⟨(ha j).trans hj, hi.le.trans (hb i)⟩, (ha' l).trans hl, hk.le.trans (hb' k)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h3
    have h3 := (z01 _).1 h3
    -- a half line to the right of the polygon
    let L : Set (ℝ × ℝ) := Ioi (p.v b).1 ×ˢ {0}
    have hL : IsPreconnected L := isPreconnected_Ioi.prod isPreconnected_singleton
    have LU : L ⊆ {y | p.On y}ᶜ := by
      rintro y ⟨y1, _⟩ ⟨i, t, t0, t1, rfl⟩
      have := hb i; have := hb (nxt i)
      simp only [mem_Ioi] at *
      nlinarith
    have m : ∀ r, 0 < r → ((p.v b).1 + r, (0 : ℝ)) ∈ L := by
      intro r hr
      exact ⟨lt_add_of_pos_right _ hr, rfl⟩
    have p0 : par p ((p.v b).1 + 1, 0) = 0 := by
      refine (z01 _).1 fun h4 => ?_
      obtain ⟨⟨i, hi⟩, _⟩ := box h4
      have := hb i; simp only at hi this; linarith
    rw [same_piece h1 (LU (m 1 one_pos)) (h3.trans p0.symm)] at h2
    obtain ⟨R, hR⟩ := (h2.subset (hL.subset_connectedComponentIn (m 1 one_pos)
      LU)).subset_closedBall (0, 0)
    have h4 := Metric.mem_closedBall.1 (hR (m (|R| + |(p.v b).1| + 1) (by positivity)))
    rw [Prod.dist_eq, Real.dist_eq] at h4
    have h5 := (le_max_left _ _).trans h4
    simp only [sub_zero] at h5
    have h6 := (le_abs_self _).trans h5
    have h7 := neg_abs_le (p.v b).1
    have h8 := le_abs_self R
    linarith

/-! ## Version B with this definition -/

/-- a polygon with holes as in `Room`, with `Enclosed` in place of `Inside` -/
structure RoomJ (n₀ h : ℕ) (n : Fin h → ℕ) where
  /-- The polygon forming the outer boundary. -/
  outer : Poly n₀
  /-- The boundary polygon of the indexed hole. -/
  hole : ∀ k, Poly (n k)
  hole_inside : ∀ k x, (hole k).On x → Enclosed outer x
  holes_apart : ∀ k l, k ≠ l → ∀ x, (hole k).On x → ¬ (hole l).On x ∧ ¬ Enclosed (hole l) x

/-- the closed region: everything on the outer polygon or enclosed by it that is not enclosed by a
hole -/
def RoomJ.floor {n₀ h : ℕ} {n : Fin h → ℕ} (A : RoomJ n₀ h n) : Set (ℝ × ℝ) :=
  {x | (A.outer.On x ∨ Enclosed A.outer x) ∧ ∀ k, ¬ Enclosed (A.hole k) x}

/-- The vertex-guard bound for a room given by an outer polygon and disjoint holes. -/
def StatementJ : Prop :=
  ∀ (n₀ h : ℕ) (n : Fin h → ℕ) (A : RoomJ n₀ h n),
    ∃ (G₀ : Finset (Fin n₀)) (G₁ : Finset (Σ k, Fin (n k))),
      G₀.card + G₁.card ≤ (n₀ + ∑ k, n k + h) / 3 ∧
      ∀ x ∈ A.floor, (∃ i ∈ G₀, between (A.outer.v i) x ⊆ A.floor) ∨
        ∃ g ∈ G₁, between ((A.hole g.1).v g.2) x ⊆ A.floor

/-- **The theorem, version B, with this definition of the inside** -/
theorem statement_jordan : StatementJ := by
  intro n₀ h n A
  let B : Room n₀ h n :=
    { outer := A.outer
      hole := A.hole
      hole_inside := fun k x hx => (inside_iff_enclosed _ _).2 (A.hole_inside k x hx)
      holes_apart := fun k l hkl x hx => by
        rw [inside_iff_enclosed]; exact A.holes_apart k l hkl x hx }
  have : A.floor = B.floor := by
    ext x; simp only [RoomJ.floor, Room.floor, inside_iff_enclosed, B]
  rw [this]
  exact statement_true n₀ h n B

end VertexGuards.InteriorForm
