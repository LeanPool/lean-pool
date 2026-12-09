/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Layers
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
Lemma 4.1(c): `B_j` is covered by at most `6 j` chains.

The chains are described without a cyclic ordering of the vertices: for a direction `μ`,
`arc T μ` is the set of hull vertices `p` of `T` that maximise `⟨ν, ·⟩` over `T` for some unit `ν`
within `π/6` of `μ` (a supporting line at `p`
with outward normal near `μ`). For two points `a, b` of an arc, `b - a` is orthogonal to
some `ν` in the sector, hence within `π/6` of `± τ`, where `τ ⊥ μ`. So the projection onto
`τ` is injective on the arc, and listing the arc in increasing order of that projection
gives a chain. Every hull vertex has a supporting normal (Hahn–Banach), and every unit
vector is within `π/6` of one of six directions.

Every point of `B_j` lies on a chain, so the set of further points in the statement is
empty.
-/

@[expose] public section

open Finset

namespace RareDistances.ChainCover

open scoped Real

open scoped Classical in
theorem inner_eq (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

open scoped Classical in
theorem sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

open scoped Classical in
theorem sqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)

/-! ### Six directions -/

open scoped Classical in
/-- The real parts of the six directions `exp (i k π / 3)`. -/
noncomputable def d6re : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => -(1 / 2)
  | 3 => -1
  | 4 => -(1 / 2)
  | _ => 1 / 2

open scoped Classical in
/-- The imaginary parts of the six directions `exp (i k π / 3)`. -/
noncomputable def d6im : ℕ → ℝ
  | 0 => 0
  | 1 => √3 / 2
  | 2 => √3 / 2
  | 3 => 0
  | 4 => -(√3 / 2)
  | _ => -(√3 / 2)

open scoped Classical in
theorem d6_unit : ∀ k : ℕ, d6re k ^ 2 + d6im k ^ 2 = 1
  | 0 => by simp [d6re, d6im]
  | 1 => by have h := sqrt3_sq; simp only [d6re, d6im]; nlinarith
  | 2 => by have h := sqrt3_sq; simp only [d6re, d6im]; nlinarith
  | 3 => by simp [d6re, d6im]
  | 4 => by have h := sqrt3_sq; simp only [d6re, d6im]; nlinarith
  | (k + 5) => by have h := sqrt3_sq; simp only [d6re, d6im]; nlinarith

open scoped Classical in
/-- Every unit vector is within `π/6` of one of the six directions. -/
theorem d6_cover (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ k < 6, √3 / 2 ≤ d6re k * a + d6im k * b := by
  have h3 := sqrt3_sq
  have h3p := sqrt3_pos
  have key : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A ^ 2 + B ^ 2 = 1 → A ≤ √3 / 2 →
      √3 / 2 ≤ A / 2 + √3 / 2 * B := by
    intro A B hA hB hAB hle
    have h4 : (√3 * B) ^ 2 = 3 * B ^ 2 := by rw [mul_pow, h3]
    have h1 : (√3 - A) ^ 2 ≤ (√3 * B) ^ 2 := by
      rw [h4]
      linarith [mul_nonneg hA (sub_nonneg.2 hle)]
    have h2 := abs_le_of_sq_le_sq' h1 (mul_nonneg h3p.le hB)
    linarith [h2.2]
  by_cases h1 : √3 / 2 ≤ a
  · exact ⟨0, by norm_num, by simp only [d6re, d6im]; linarith⟩
  by_cases h2 : √3 / 2 ≤ -a
  · exact ⟨3, by norm_num, by simp only [d6re, d6im]; linarith⟩
  rw [not_le] at h1 h2
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · have := key a b ha hb hab h1.le
    exact ⟨1, by norm_num, by simp only [d6re, d6im]; linarith⟩
  · have := key a (-b) ha (by linarith) (by rw [neg_sq]; exact hab) h1.le
    exact ⟨5, by norm_num, by simp only [d6re, d6im]; linarith⟩
  · have := key (-a) b (by linarith) hb (by rw [neg_sq]; exact hab) h2.le
    exact ⟨2, by norm_num, by simp only [d6re, d6im]; linarith⟩
  · have := key (-a) (-b) (by linarith) (by linarith) (by rw [neg_sq, neg_sq]; exact hab) h2.le
    exact ⟨4, by norm_num, by simp only [d6re, d6im]; linarith⟩

/-! ### Vectors orthogonal to a direction of a sector -/

open scoped Classical in
/-- If `(α, β)` has non-positive product with one unit vector `(ca, sa)` of the sector
`c ≥ √3/2` and non-negative product with another, then `3 α² ≤ β²`. -/
theorem sector_perp {α β ca sa cb sb : ℝ} (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1)
    (hca : √3 / 2 ≤ ca) (hcb : √3 / 2 ≤ cb) (h1 : ca * α + sa * β ≤ 0)
    (h2 : 0 ≤ cb * α + sb * β) : 3 * α ^ 2 ≤ β ^ 2 := by
  have h3 := sqrt3_sq
  have h3p := sqrt3_pos
  have hsq : ∀ c : ℝ, √3 / 2 ≤ c → 3 / 4 ≤ c ^ 2 := by
    intro c hc
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ √3 / 2) hc 2
    rw [div_pow, h3] at this
    linarith
  have hca2 := hsq ca hca
  have hcb2 := hsq cb hcb
  rcases le_or_gt 0 α with hα | hα
  · have e1 : 0 ≤ ca * α := mul_nonneg (by linarith) hα
    have e2 : (ca * α) ^ 2 ≤ (sa * β) ^ 2 := by
      have := sq_le_sq' (by linarith : -(-(sa * β)) ≤ ca * α) (by linarith : ca * α ≤ -(sa * β))
      rwa [neg_sq] at this
    have e3 := mul_le_mul_of_nonneg_right hca2 (sq_nonneg α)
    have e4 : sa ^ 2 * β ^ 2 ≤ 1 / 4 * β ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg β)
    rw [mul_pow, mul_pow] at e2
    linarith
  · have e1 : 0 ≤ -(cb * α) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ cb) (by linarith : (0 : ℝ) ≤ -α)
      linarith
    have e2 : (cb * α) ^ 2 ≤ (sb * β) ^ 2 := by
      have := sq_le_sq' (by linarith : -(sb * β) ≤ -(cb * α)) (by linarith : -(cb * α) ≤ sb * β)
      rwa [neg_sq] at this
    have e3 := mul_le_mul_of_nonneg_right hcb2 (sq_nonneg α)
    have e4 : sb ^ 2 * β ^ 2 ≤ 1 / 4 * β ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg β)
    rw [mul_pow, mul_pow] at e2
    linarith

open scoped Classical in
/-- Coordinate form: `w` has component along `τ = (-m2, m1)` at least `√3/2 · |w|`. -/
theorem key_sq {m1 m2 a1 a2 b1 b2 w1 w2 : ℝ} (hm : m1 ^ 2 + m2 ^ 2 = 1)
    (ha : a1 ^ 2 + a2 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 = 1)
    (hca : √3 / 2 ≤ m1 * a1 + m2 * a2) (hcb : √3 / 2 ≤ m1 * b1 + m2 * b2)
    (h1 : a1 * w1 + a2 * w2 ≤ 0) (h2 : 0 ≤ b1 * w1 + b2 * w2) :
    3 / 4 * (w1 ^ 2 + w2 ^ 2) ≤ (-m2 * w1 + m1 * w2) ^ 2 := by
  have ea : (m1 * a1 + m2 * a2) ^ 2 + (-m2 * a1 + m1 * a2) ^ 2 = 1 := by
    have : (m1 * a1 + m2 * a2) ^ 2 + (-m2 * a1 + m1 * a2) ^ 2 =
        (m1 ^ 2 + m2 ^ 2) * (a1 ^ 2 + a2 ^ 2) := by ring
    rw [this, hm, ha, one_mul]
  have eb : (m1 * b1 + m2 * b2) ^ 2 + (-m2 * b1 + m1 * b2) ^ 2 = 1 := by
    have : (m1 * b1 + m2 * b2) ^ 2 + (-m2 * b1 + m1 * b2) ^ 2 =
        (m1 ^ 2 + m2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
    rw [this, hm, hb, one_mul]
  have e1 : (m1 * a1 + m2 * a2) * (m1 * w1 + m2 * w2) +
      (-m2 * a1 + m1 * a2) * (-m2 * w1 + m1 * w2) ≤ 0 := by
    have : (m1 * a1 + m2 * a2) * (m1 * w1 + m2 * w2) +
        (-m2 * a1 + m1 * a2) * (-m2 * w1 + m1 * w2) = (m1 ^ 2 + m2 ^ 2) * (a1 * w1 + a2 * w2) := by
      ring
    rw [this, hm, one_mul]
    exact h1
  have e2 : 0 ≤ (m1 * b1 + m2 * b2) * (m1 * w1 + m2 * w2) +
      (-m2 * b1 + m1 * b2) * (-m2 * w1 + m1 * w2) := by
    have : (m1 * b1 + m2 * b2) * (m1 * w1 + m2 * w2) +
        (-m2 * b1 + m1 * b2) * (-m2 * w1 + m1 * w2) = (m1 ^ 2 + m2 ^ 2) * (b1 * w1 + b2 * w2) := by
      ring
    rw [this, hm, one_mul]
    exact h2
  have key := sector_perp ea eb hca hcb e1 e2
  have e3 : (m1 * w1 + m2 * w2) ^ 2 + (-m2 * w1 + m1 * w2) ^ 2 = w1 ^ 2 + w2 ^ 2 := by
    have : (m1 * w1 + m2 * w2) ^ 2 + (-m2 * w1 + m1 * w2) ^ 2 =
        (m1 ^ 2 + m2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
    rw [this, hm, one_mul]
  linarith

/-! ### Supporting directions -/

open scoped Classical in
/-- A vertex of the convex hull of `T` maximises some non-zero linear functional over `T`. -/
theorem exists_support {T : Finset ℂ} {p : ℂ} (hp : p ∈ hullVertices T) :
    ∃ n1 n2 : ℝ, n1 ^ 2 + n2 ^ 2 = 1 ∧
      ∀ q ∈ T, n1 * q.re + n2 * q.im ≤ n1 * p.re + n2 * p.im := by
  obtain ⟨-, hpc⟩ := mem_filter.1 hp
  by_cases hne : (T.erase p).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hconv : Convex ℝ (convexHull ℝ (↑(T.erase p) : Set ℂ)) := convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (↑(T.erase p) : Set ℂ)) :=
      ((T.erase p).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hpc
    have hlt : ∀ q ∈ T.erase p, f q < f p :=
      fun q hq => (hf q (subset_convexHull ℝ _ (mem_coe.2 hq))).trans hu
    have hfz : ∀ z : ℂ, f z = f 1 * z.re + f Complex.I * z.im := by
      intro z
      have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    have hab : 0 < f 1 ^ 2 + f Complex.I ^ 2 := by
      by_contra hcon
      have ha0 : f 1 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1
          (by linarith [sq_nonneg (f 1), sq_nonneg (f Complex.I)])
      have hb0 : f Complex.I = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1
          (by linarith [sq_nonneg (f 1), sq_nonneg (f Complex.I)])
      have := hlt q₀ hq₀
      rw [hfz q₀, hfz p, ha0, hb0] at this
      simp at this
    have hNpos : 0 < √(f 1 ^ 2 + f Complex.I ^ 2) := Real.sqrt_pos.2 hab
    have hNsq : √(f 1 ^ 2 + f Complex.I ^ 2) ^ 2 = f 1 ^ 2 + f Complex.I ^ 2 :=
      Real.sq_sqrt hab.le
    refine ⟨f 1 / √(f 1 ^ 2 + f Complex.I ^ 2), f Complex.I / √(f 1 ^ 2 + f Complex.I ^ 2),
      ?_, fun q hq => ?_⟩
    · rw [div_pow, div_pow, ← add_div, hNsq]
      exact div_self hab.ne'
    · by_cases hqp : q = p
      · rw [hqp]
      · have := hlt q (mem_erase.2 ⟨hqp, hq⟩)
        rw [hfz q, hfz p] at this
        have h1 : f 1 / √(f 1 ^ 2 + f Complex.I ^ 2) * q.re +
            f Complex.I / √(f 1 ^ 2 + f Complex.I ^ 2) * q.im =
            (f 1 * q.re + f Complex.I * q.im) / √(f 1 ^ 2 + f Complex.I ^ 2) := by ring
        have h2 : f 1 / √(f 1 ^ 2 + f Complex.I ^ 2) * p.re +
            f Complex.I / √(f 1 ^ 2 + f Complex.I ^ 2) * p.im =
            (f 1 * p.re + f Complex.I * p.im) / √(f 1 ^ 2 + f Complex.I ^ 2) := by ring
        rw [h1, h2]
        exact (div_le_div_iff_of_pos_right hNpos).2 this.le
  · refine ⟨1, 0, by norm_num, fun q hq => ?_⟩
    have : q = p := by
      by_contra hqp
      exact hne ⟨q, mem_erase.2 ⟨hqp, hq⟩⟩
    rw [this]

/-! ### Arcs -/

open scoped Classical in
/-- The hull vertices of `T` that have a supporting line with outward unit normal within
`π/6` of the unit vector `(m1, m2)`. -/
noncomputable def arc (T : Finset ℂ) (m1 m2 : ℝ) : Finset ℂ :=
  (hullVertices T).filter fun p => ∃ n1 n2 : ℝ, n1 ^ 2 + n2 ^ 2 = 1 ∧
    √3 / 2 ≤ m1 * n1 + m2 * n2 ∧ ∀ q ∈ T, n1 * q.re + n2 * q.im ≤ n1 * p.re + n2 * p.im

open scoped Classical in
theorem mem_arc_cover {T : Finset ℂ} {p : ℂ} (hp : p ∈ hullVertices T) :
    ∃ k < 6, p ∈ arc T (d6re k) (d6im k) := by
  obtain ⟨n1, n2, hn, hmax⟩ := exists_support hp
  obtain ⟨k, hk, hck⟩ := d6_cover n1 n2 hn
  exact ⟨k, hk, mem_filter.2 ⟨hp, n1, n2, hn, hck, hmax⟩⟩

open scoped Classical in
/-- On an arc, the difference of two points has component along `τ = (-m2, m1)` at least
`√3/2` times its length. -/
theorem arc_key_sq {T : Finset ℂ} {m1 m2 : ℝ} (hm : m1 ^ 2 + m2 ^ 2 = 1) {a b : ℂ}
    (ha : a ∈ arc T m1 m2) (hb : b ∈ arc T m1 m2) :
    3 / 4 * dist a b ^ 2 ≤ ((-m2 * b.re + m1 * b.im) - (-m2 * a.re + m1 * a.im)) ^ 2 := by
  obtain ⟨haV, a1, a2, hau, hac, hamax⟩ := mem_filter.1 ha
  obtain ⟨hbV, b1, b2, hbu, hbc, hbmax⟩ := mem_filter.1 hb
  have haT : a ∈ T := hullVertices_subset T haV
  have hbT : b ∈ T := hullVertices_subset T hbV
  have h1 : a1 * (b.re - a.re) + a2 * (b.im - a.im) ≤ 0 := by linarith [hamax b hbT]
  have h2 : 0 ≤ b1 * (b.re - a.re) + b2 * (b.im - a.im) := by linarith [hbmax a haT]
  have key := key_sq hm hau hbu hac hbc h1 h2
  rw [dist_sq_eq]
  linarith

open scoped Classical in
/-- A finite set on which a real key is injective can be listed in increasing order of
the key. -/
theorem exists_sorted_enum (T : Finset ℂ) (key : ℂ → ℝ) (hinj : Set.InjOn key T) :
    ∃ x : ℕ → ℂ, (∀ i < #T, x i ∈ T) ∧ (∀ p ∈ T, ∃ i < #T, x i = p) ∧
      ∀ i j, i < j → j < #T → key (x i) < key (x j) := by
  have hcard : #(T.image key) = #T := card_image_of_injOn hinj
  have hmem : ∀ i : Fin #T, ∃ p ∈ T, key p = (T.image key).orderEmbOfFin hcard i := fun i => by
    obtain ⟨p, hp, hpe⟩ := mem_image.1 ((T.image key).orderEmbOfFin_mem hcard i)
    exact ⟨p, hp, hpe⟩
  choose g hgT hgkey using hmem
  refine ⟨fun i => if h : i < #T then g ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact hgT _
  · intro p hp
    have hk : key p ∈ Set.range ((T.image key).orderEmbOfFin hcard) := by
      rw [range_orderEmbOfFin]
      exact mem_coe.2 (mem_image_of_mem _ hp)
    obtain ⟨i, hi⟩ := hk
    refine ⟨i, i.2, ?_⟩
    simp only [i.2, ↓reduceDIte]
    exact hinj (hgT _) hp ((hgkey _).trans hi)
  · intro i j hij hj
    have hi : i < #T := hij.trans hj
    simp only [hi, hj, ↓reduceDIte]
    rw [hgkey, hgkey]
    exact ((T.image key).orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.2 hij)

open scoped Classical in
private theorem eq_one_of_sq {t : ℝ} (h0 : 0 ≤ t) (h : t ^ 2 = 1) : t = 1 := by
  have h1 : (t - 1) * (t + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · linarith

open scoped Classical in
/-- An arc, listed in increasing order of the projection onto `τ = (-m2, m1)`, is a chain. -/
theorem arc_chain (T : Finset ℂ) {m1 m2 : ℝ} (hm : m1 ^ 2 + m2 ^ 2 = 1) :
    ∃ x : ℕ → ℂ, IsChain #(arc T m1 m2) x ∧
      ∀ p, p ∈ arc T m1 m2 ↔ ∃ i < #(arc T m1 m2), x i = p := by
  have hkey : ∀ a ∈ arc T m1 m2, ∀ b ∈ arc T m1 m2, 3 / 4 * dist a b ^ 2 ≤
      ((-m2 * b.re + m1 * b.im) - (-m2 * a.re + m1 * a.im)) ^ 2 :=
    fun a ha b hb => arc_key_sq hm ha hb
  have hinj : Set.InjOn (fun p : ℂ => -m2 * p.re + m1 * p.im) (arc T m1 m2) := by
    intro a ha b hb hab
    have h1 := hkey a (mem_coe.1 ha) b (mem_coe.1 hb)
    have h2 : (-m2 * b.re + m1 * b.im) - (-m2 * a.re + m1 * a.im) = 0 := by
      have : -m2 * a.re + m1 * a.im = -m2 * b.re + m1 * b.im := hab
      linarith
    rw [h2] at h1
    have h3 : dist a b ^ 2 = 0 := by
      have := sq_nonneg (dist a b)
      linarith
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  obtain ⟨x, hxS, hsurj, hmono⟩ := exists_sorted_enum (arc T m1 m2) _ hinj
  refine ⟨x, ⟨?_, ?_, ?_⟩, fun p => ⟨fun hp => hsurj p hp, ?_⟩⟩
  · -- injectivity
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (congrArg (fun p : ℂ => -m2 * p.re + m1 * p.im) hij) (ne_of_lt (hmono i j h hj))
    · exact absurd (congrArg (fun p : ℂ => -m2 * p.re + m1 * p.im) hij).symm
        (ne_of_lt (hmono j i h hi))
  · -- strictly convex position
    rintro p ⟨i, hi, rfl⟩ hmem
    have hpV : x i ∈ hullVertices T := (mem_filter.1 (hxS i hi)).1
    have hnot : x i ∉ convexHull ℝ (↑(T.erase (x i)) : Set ℂ) := (mem_filter.1 hpV).2
    apply hnot
    refine convexHull_mono ?_ hmem
    rintro q ⟨⟨k, hk, rfl⟩, hqne⟩
    have hqT : x k ∈ T := hullVertices_subset T (mem_filter.1 (hxS k hk)).1
    exact mem_coe.2 (mem_erase.2 ⟨fun h => hqne (Set.mem_singleton_iff.2 h), hqT⟩)
  · -- directions
    refine ⟨⟨-m2, m1⟩, ?_, fun i hi => ?_⟩
    · apply eq_one_of_sq (norm_nonneg _)
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith
    · have hlt := hmono i (i + 1) (Nat.lt_succ_self i) hi
      have hsq := hkey (x i) (hxS i (Nat.lt_of_succ_lt hi)) (x (i + 1)) (hxS (i + 1) hi)
      rw [Real.cos_pi_div_six, inner_eq]
      simp only [Complex.sub_re, Complex.sub_im]
      have h3 := sqrt3_sq
      have hle : (√3 / 2 * dist (x i) (x (i + 1))) ^ 2 ≤
          ((-m2 * (x (i + 1)).re + m1 * (x (i + 1)).im) -
            (-m2 * (x i).re + m1 * (x i).im)) ^ 2 := by
        rw [mul_pow, div_pow, h3]
        linarith
      have hβ : 0 ≤ (-m2 * (x (i + 1)).re + m1 * (x (i + 1)).im) -
          (-m2 * (x i).re + m1 * (x i).im) := by
        have : -m2 * (x i).re + m1 * (x i).im <
            -m2 * (x (i + 1)).re + m1 * (x (i + 1)).im := hlt
        linarith
      have := (abs_le_of_sq_le_sq' hle hβ).2
      linarith
  · rintro ⟨i, hi, rfl⟩
    exact hxS i hi

/-! ### Lemma 4.1(c) -/

open scoped Classical in
theorem mem_outer_iff_layer (A : Finset ℂ) (j : ℕ) (p : ℂ) :
    p ∈ outer A j ↔ ∃ l < j, p ∈ hullVertices (rest A l) := by
  induction j with
  | zero => simp [outer]
  | succ j ih =>
    constructor
    · intro hp
      obtain ⟨hpA, hpr⟩ := mem_outer.1 hp
      by_cases h : p ∈ rest A j
      · refine ⟨j, Nat.lt_succ_self j, ?_⟩
        by_contra hv
        exact hpr (by rw [rest_succ]; exact mem_sdiff.2 ⟨h, hv⟩)
      · obtain ⟨l, hl, hpl⟩ := ih.1 (mem_outer.2 ⟨hpA, h⟩)
        exact ⟨l, Nat.lt_succ_of_lt hl, hpl⟩
    · rintro ⟨l, hl, hpl⟩
      have hpl' : p ∈ rest A l := hullVertices_subset _ hpl
      refine mem_outer.2 ⟨rest_subset A l hpl', fun hcon => ?_⟩
      have : p ∈ rest A (l + 1) := rest_anti A (Nat.succ_le_of_lt hl) hcon
      rw [rest_succ] at this
      exact (mem_sdiff.1 this).2 hpl

open scoped Classical in
/-- **Lemma 4.1(c).** `B_j` is the union of at most `6 j` chains (and no further points). -/
theorem outer_eq_chains (A : Finset ℂ) (j : ℕ) :
    ∃ (t : ℕ) (m : Fin t → ℕ) (x : Fin t → ℕ → ℂ) (E : Finset ℂ),
      t ≤ 6 * j ∧ #E ≤ 2 * j ∧ (∀ a, IsChain (m a) (x a)) ∧
      ∀ p, p ∈ outer A j ↔ p ∈ E ∨ ∃ a, ∃ i < m a, x a i = p := by
  have hch : ∀ l k : ℕ, ∃ x : ℕ → ℂ, IsChain #(arc (rest A l) (d6re k) (d6im k)) x ∧
      ∀ p, p ∈ arc (rest A l) (d6re k) (d6im k) ↔
        ∃ i < #(arc (rest A l) (d6re k) (d6im k)), x i = p :=
    fun l k => arc_chain _ (d6_unit k)
  choose X hX hXmem using hch
  refine ⟨6 * j, fun a => #(arc (rest A ((a : ℕ) / 6)) (d6re ((a : ℕ) % 6)) (d6im ((a : ℕ) % 6))),
    fun a => X ((a : ℕ) / 6) ((a : ℕ) % 6), ∅, le_rfl, by simp, fun a => hX _ _, fun p => ?_⟩
  rw [mem_outer_iff_layer]
  constructor
  · rintro ⟨l, hl, hpl⟩
    obtain ⟨k, hk, hpk⟩ := mem_arc_cover hpl
    right
    have ha : 6 * l + k < 6 * j := by omega
    have e1 : (6 * l + k) / 6 = l := by omega
    have e2 : (6 * l + k) % 6 = k := by omega
    obtain ⟨i, hi, hxi⟩ := (hXmem l k p).1 hpk
    refine ⟨⟨6 * l + k, ha⟩, i, ?_, ?_⟩
    · simp only [e1, e2]
      exact hi
    · simp only [e1, e2]
      exact hxi
  · rintro (h | ⟨a, i, hi, hxi⟩)
    · exact absurd h (notMem_empty p)
    · have hp := (hXmem _ _ p).2 ⟨i, hi, hxi⟩
      exact ⟨(a : ℕ) / 6, Nat.div_lt_of_lt_mul a.2, (mem_filter.1 hp).1⟩

end RareDistances.ChainCover
