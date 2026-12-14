/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.QuantitativeSupport

/-! The area alternative for a finite polygon of localized contact points. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets Set
open scoped Pointwise

/-- Twice the signed area in the fixed orthonormal coordinates of the plane. -/
def signedTriangle (a b c : Space 2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem tri_cycle (a b c : Space 2) : signedTriangle a b c = signedTriangle b c a := by
  unfold signedTriangle; ring

private theorem tri_swap (a b c : Space 2) : |signedTriangle a b c| = |signedTriangle b a c| := by
  rw [show signedTriangle a b c = -signedTriangle b a c by unfold signedTriangle; ring, abs_neg]

private theorem convex_area_sublevel (b c : Space 2) (L : ℝ) :
    Convex ℝ {x : Space 2 | |signedTriangle x b c| ≤ L} := by
  intro x hx y hy r s hr hs hrs
  change |signedTriangle x b c| ≤ L at hx
  change |signedTriangle y b c| ≤ L at hy
  change |signedTriangle (r • x + s • y) b c| ≤ L
  have hh : signedTriangle (r • x + s • y) b c =
      r * signedTriangle x b c + s * signedTriangle y b c := by
    have he : s = 1 - r := by linarith
    rw [he]
    simp only [signedTriangle, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [hh]
  calc
    _ ≤ |r * signedTriangle x b c| + |s * signedTriangle y b c| := abs_add_le ..
    _ ≤ r * L + s * L := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
      gcongr
    _ = L := by rw [← add_mul, hrs, one_mul]

private theorem max_contact_triangle {S : Finset (Space 2)} (hn : S.Nonempty)
    (hin : Metric.closedBall (0 : Space 2) (99 / 100) ⊆ convexHull ℝ (S : Set (Space 2))) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, 2 < |signedTriangle a b c| ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, |signedTriangle x y z| ≤ |signedTriangle a b c| := by
  classical
  let : Nonempty (↑S : Type _) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  let f (w : (↑S : Type _) × (↑S : Type _) × (↑S : Type _)) : ℝ :=
    |signedTriangle w.1.val w.2.1.val w.2.2.val|
  obtain ⟨w, _, hmax⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  let M := f w
  have hm (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S) :
      |signedTriangle x y z| ≤ M := hmax (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) (Finset.mem_univ _)
  let C := convexHull ℝ (S : Set (Space 2))
  have extend (b c : Space 2) (h : ∀ x ∈ S, |signedTriangle x b c| ≤ M) :
      ∀ x ∈ C, |signedTriangle x b c| ≤ M :=
    fun _ hx => convexHull_min (fun x hx => h x hx) (convex_area_sublevel b c M) hx
  have h1 {x y z : Space 2} (hx : x ∈ C) (hy : y ∈ S) (hz : z ∈ S) :
      |signedTriangle x y z| ≤ M := extend y z (fun u hu => hm u hu y hy z hz) x hx
  have h2 {x y z : Space 2} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ S) :
      |signedTriangle x y z| ≤ M := by
    rw [tri_cycle x y z]
    apply extend z x _ y hy
    intro u hu
    rw [← tri_cycle x u z]
    exact h1 hx hu hz
  have h3 {x y z : Space 2} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
      |signedTriangle x y z| ≤ M := by
    rw [← tri_cycle z x y]
    apply extend x y _ z hz
    intro u hu
    rw [tri_cycle u x y]
    exact h2 hx hy hu
  have hball (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ (99 / 100 : ℝ) ^ 2) : mkE2 a b ∈ C := by
    apply hin
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := norm_sq_eq (mkE2 a b)
    simp only [mkE2_zero, mkE2_one] at hn
    nlinarith [norm_nonneg (mkE2 a b)]
  have H := h3 (hball 0 (98 / 100) (by norm_num)) (hball (-84 / 100) (-49 / 100) (by norm_num))
    (hball (84 / 100) (-49 / 100) (by norm_num))
  have hM : 2 < M := by norm_num [signedTriangle] at H; linarith
  exact ⟨w.1, w.1.property, w.2.1, w.2.1.property, w.2.2, w.2.2.property, hM, hm⟩

/-- With all barycentric coordinates at most one, a small absolute first
coordinate puts the point close to an edge of the triangle. In the case
of a negative second coordinate, use the opposite incident edge. -/
private theorem barycentric_far {a b c z : Space 2} {A B C t : ℝ} {T : Set (Space 2)}
    (hc : Convex ℝ T) (ha : a ∈ T) (hb : b ∈ T) (hc' : c ∈ T)
    (hac : dist a c ≤ 4) (hbc : dist b c ≤ 4)
    (hA : A ≤ 1) (hB : B ≤ 1) (hC : C ≤ 1) (hs : A + B + C = 1)
    (hz : z = A • a + B • b + C • c) (hfar : ∀ y ∈ T, t < dist z y) : t / 4 < |A| := by
  have hnorm (l : ℝ) (u v : Space 2) : ‖l • (u - v)‖ = |l| * dist u v := by
    rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
  have hcoef : C = 1 - A - B := by linarith
  by_cases hB0 : 0 ≤ B
  · let y := B • b + (1 - B) • c
    have hy : y ∈ T := hc hb hc' hB0 (by linarith) (by ring)
    have he : z - y = A • (a - c) := by
      rw [hz, hcoef]; dsimp only [y]; module
    have hd := hfar y hy
    rw [dist_eq_norm, he, hnorm] at hd
    linarith [mul_le_mul_of_nonneg_left hac (abs_nonneg A)]
  · have hA0 : 0 ≤ A := by linarith
    let y := A • a + (1 - A) • c
    have hy : y ∈ T := hc ha hc' hA0 (by linarith) (by ring)
    have he : z - y = B • (b - c) := by
      rw [hz, hcoef]; dsimp only [y]; module
    have hd := hfar y hy
    rw [dist_eq_norm, he, hnorm] at hd
    have hsa : |B| ≤ |A| := by rw [abs_of_nonpos (by linarith : B ≤ 0), abs_of_nonneg hA0]; linarith
    linarith [mul_le_mul_of_nonneg_left hbc (abs_nonneg B)]

/-- A normalized body either lies close to an inscribed triangle of area
greater than one, or has four localized contacts with quantitative area
separation for all their triples. -/
theorem quantitative_contact_dichotomy {K : Set (Space 2)} (hK : IsCompact K)
    (hin : Metric.closedBall (0 : Space 2) 1 ⊆ K)
    (hout : K ⊆ Metric.closedBall (0 : Space 2) 2) :
    (∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, 2 < |signedTriangle a b c| ∧
      ∀ x ∈ K, ∃ y ∈ convexHull ℝ ({a, b, c} : Set (Space 2)),
        dist x y ≤ contactScale + 5 * contactScale ^ 2) ∨
    ∃ x : Fin 4 → Space 2, (∀ i, LocalizedContact K (contactScale ^ 10) (contactScale ^ 3) (x i)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → contactScale / 2 ≤ |signedTriangle (x i) (x j) (x k)| := by
  classical
  obtain ⟨S, hn, hloc, hnet, hdisk⟩ := finite_localized_contacts hK hin hout
  obtain ⟨a, ha, b, hb, c, hc', hD, hm⟩ := max_contact_triangle hn hdisk
  let T := convexHull ℝ ({a, b, c} : Set (Space 2))
  have hT : Convex ℝ T := convex_convexHull ℝ _
  have haT : a ∈ T := subset_convexHull ℝ _ (by simp)
  have hbT : b ∈ T := subset_convexHull ℝ _ (by simp)
  have hcT : c ∈ T := subset_convexHull ℝ _ (by simp)
  have haK := (hloc a ha).1
  have hbK := (hloc b hb).1
  have hcK := (hloc c hc').1
  let U := T + Metric.closedBall (0 : Space 2) contactScale
  by_cases hsub : (S : Set (Space 2)) ⊆ U
  · left
    refine ⟨a, haK, b, hbK, c, hcK, hD,?_⟩
    intro x hx
    obtain ⟨z, hz, hxz⟩ := hnet x hx
    obtain ⟨y, hy, e, he, hye⟩ := convexHull_min hsub (hT.add (convex_closedBall _ _)) hz
    have he' : ‖e‖ ≤ contactScale := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using he
    have hzy : dist z y = ‖e‖ := by
      change y + e = z at hye
      rw [dist_eq_norm, ← hye, add_sub_cancel_left]
    exact ⟨y, hy, by linarith [dist_triangle x z y]⟩
  right
  obtain ⟨z, hz, hzu⟩ := Set.not_subset.mp hsub
  have hfar (y) (hy : y ∈ T) : contactScale < dist z y := by
    by_contra! hh
    apply hzu
    refine ⟨y, hy, z - y, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] using hh
    · change y + (z - y) = z
      rw [add_comm, sub_add_cancel]
  have hdiam {x y : Space 2} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 4 := by
    have hx' := Metric.mem_closedBall.mp (hout hx)
    have hy' := Metric.mem_closedBall.mp (hout hy)
    linarith [dist_triangle x 0 y, dist_comm 0 y]
  let d := signedTriangle a b c
  have hd : d ≠ 0 := by
    intro h
    change 2 < |d| at hD
    norm_num [h] at hD
  let A := signedTriangle z b c / d
  let B := signedTriangle a z c / d
  let C := signedTriangle a b z / d
  have hs : A + B + C = 1 := by
    dsimp only [A, B, C]; field_simp [hd]; unfold d signedTriangle; ring
  have he : z = A • a + B • b + C • c := by
    ext i
    fin_cases i <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    · change z 0 = A * a 0 + B * b 0 + C * c 0
      dsimp only [A, B, C]
      field_simp [hd]
      unfold d signedTriangle
      ring
    · change z 1 = A * a 1 + B * b 1 + C * c 1
      dsimp only [A, B, C]
      field_simp [hd]
      unfold d signedTriangle
      ring
  have hbound {s : ℝ} (h : |s| ≤ |d|) : s / d ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_div]; exact (div_le_one (abs_pos.mpr hd)).mpr h)
  have hA : A ≤ 1 := hbound (hm z hz b hb c hc')
  have hB : B ≤ 1 := hbound (hm a ha z hz c hc')
  have hC : C ≤ 1 := hbound (hm a ha b hb z hz)
  have hfa := barycentric_far hT haT hbT hcT (hdiam haK hcK) (hdiam hbK hcK)
    hA hB hC hs he hfar
  have hfb := barycentric_far hT hbT haT hcT (hdiam hbK hcK) (hdiam haK hcK)
    hB hA hC (by linarith : B + A + C = 1) (he.trans (by abel)) hfar
  have hfc := barycentric_far hT hcT hbT haT (hdiam hcK haK) (hdiam hbK haK)
    hC hB hA (by linarith : C + B + A = 1) (he.trans (by abel)) hfar
  have hscale : 0 < contactScale ∧ contactScale < 1 := by norm_num [contactScale]
  have triple {y : ℝ} (h : contactScale / 4 < |y / d|) : contactScale / 2 ≤ |y| := by
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hd)] at h
    change 2 < |d| at hD
    nlinarith [mul_pos hscale.1 (sub_pos.mpr hD)]
  have forms (x y w : Space 2) (h : contactScale / 2 ≤ |signedTriangle x y w|) :
      contactScale / 2 ≤ |signedTriangle y w x| ∧ contactScale / 2 ≤ |signedTriangle w x y| ∧
      contactScale / 2 ≤ |signedTriangle y x w| ∧ contactScale / 2 ≤ |signedTriangle x w y| ∧
      contactScale / 2 ≤ |signedTriangle w y x| := by
    have h1 := h; rw [tri_cycle x y w] at h1
    have h2 := h1; rw [tri_cycle y w x] at h2
    exact ⟨h1, h2, (tri_swap x y w) ▸ h, (tri_swap w x y) ▸ h2, (tri_swap y w x) ▸ h1⟩
  have h0 : contactScale / 2 ≤ |signedTriangle a b c| := by linarith [hscale.2]
  have h1 := triple hfa
  have h2 := triple hfb
  have h3 := triple hfc
  obtain ⟨h01, h02, h03, h04, h05⟩ := forms _ _ _ h0
  obtain ⟨h11, h12, h13, h14, h15⟩ := forms _ _ _ h1
  obtain ⟨h21, h22, h23, h24, h25⟩ := forms _ _ _ h2
  obtain ⟨h31, h32, h33, h34, h35⟩ := forms _ _ _ h3
  let x : Fin 4 → Space 2 := ![a, b, c, z]
  refine ⟨x,?_,?_⟩
  · intro i; fin_cases i
    · exact hloc a ha
    · exact hloc b hb
    · exact hloc c hc'
    · exact hloc z hz
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | assumption

end OpaqueSets
