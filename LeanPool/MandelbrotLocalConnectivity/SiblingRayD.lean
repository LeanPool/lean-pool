/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmWire

/-!
# The shortest arc is the arc of the critical value

`crit_arc`: at an actual center, let `(a, b)` be a shortest arc between two angles of rays that
land at a common vertex, over all vertices. Then the vertex is that of `D₁`, no ray between lands
there, and the critical
value lies in the sector of `(a, b)` ([Mil00b, Theorem 1.1] at the center). The proof uses only
the fields of `ArmLoop.Rays.Portrait` (Lemma 5.2 of [Jas26b] and the Jordan curve theorem for two
rays):
the preimages of the two rays bound a strip of width `(b - a)/2` that contains the critical point.
No new hypothesis.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.ArmLoop (Dyn Rays ex norm_ex ex_add ex_int ex_zero ex_half ex_eq ex_pow)
open MLC.ArmLoop.Rays (exp_ray_norm exp_ray_zero)

variable {C p : ℝ} (G : Rays C p)

/--
the point of height `s ≥ 0` on the ray of angle `θ` is not on a ray that lands at `v`, if the ray
of angle `θ` does not land there
-/
lemma pt_notMem {θ a s : ℝ} (hs : 0 ≤ s) (h : G.ψ (ex θ) ≠ G.ψ (ex a)) :
    G.ψ (exp (s + 2 * π * θ * I)) ∉ G.Ray a :=
  by
  rintro ⟨s', hs', he⟩
  have hn : ∀ {s : ℝ} (θ : ℝ), 0 < s → 1 < ‖exp (s + 2 * π * θ * I : ℂ)‖ := fun θ h0 => by
    rw [exp_ray_norm]; exact Real.one_lt_exp_iff.2 h0
  rcases hs.eq_or_lt with h0 | h0 <;> rcases hs'.eq_or_lt with h1 | h1
  · rw [← h0, ← h1, exp_ray_zero, exp_ray_zero] at he; exact h he
  · rw [← h0, exp_ray_zero] at he; exact (G.ψ_out _ (hn a h1)).1 _ (norm_ex θ) he.symm
  · rw [← h1, exp_ray_zero] at he; exact (G.ψ_out _ (hn θ h0)).1 _ (norm_ex a) he
  · have h2 := G.ψ_inj (hn θ h0) (hn a h1) he
    have h3 := congrArg norm h2
    rw [exp_ray_norm, exp_ray_norm, Real.exp_eq_exp] at h3
    rw [h3, ArmLoop.exp_ray, ArmLoop.exp_ray] at h2
    exact h (by rw [mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s').ne') h2])

/-- a point of a closed basin that is not the vertex is not on a ray of the vertex -/
lemma β_notMem {i v : ℤ} {b : ℂ} (hb : ‖b‖ ≤ 1) (h : G.β i b ≠ G.β v 1) {a : ℝ}
    (ha : G.ψ (ex a) = G.β v 1) : G.β i b ∉ G.Ray a :=
  by
  rintro ⟨s', hs', he⟩
  rcases hs'.eq_or_lt with h1 | h1
  · rw [← h1, exp_ray_zero, ha] at he; exact h he
  · exact
      (G.ψ_out _ (by rw [exp_ray_norm]; exact Real.one_lt_exp_iff.2 h1)).2 i b hb he.symm

/-- the rays between, with their landing points, are in the sector -/
lemma pt_mem {v : ℤ} {a b ϑ : ℝ} (hc : G.Cons v a b) (hϑ : ϑ ∈ Ioo a b) {s : ℝ}
    (hs : 0 ≤ s) : G.ψ (exp (s + 2 * π * ϑ * I)) ∈ G.Sec a b :=
  by
  have h1 := ArmWire.arc_sub hc hϑ
  have h2 := hc.no ϑ hϑ
  have hP : IsPreconnected ((fun s : ℝ => G.ψ (exp (s + 2 * π * ϑ * I))) '' Ici 0) :=
    isPreconnected_Ici.image _
      (G.ψ_cont.comp (by fun_prop) fun s hs => by
        rw [mem_ofPred_eq, exp_ray_norm]
        exact Real.one_le_exp hs)
  have hS : (fun s : ℝ => G.ψ (exp (s + 2 * π * ϑ * I))) '' Ici 0 ⊆ (G.Ray a ∪ G.Ray b)ᶜ :=
    by
    rintro _ ⟨s, hs, rfl⟩ (h | h)
    · exact pt_notMem G hs (by rw [hc.land_a]; exact h2) h
    · exact pt_notMem G hs (by rw [hc.land_b]; exact h2) h
  have h3 :=
    hP.subset_connectedComponentIn (x := G.ψ (exp ((1 : ℝ) + 2 * π * ϑ * I)))
      ⟨1, by simp, rfl⟩ hS
  rw [ArmLoop.Rays.Sec, connectedComponentIn_eq h1]
  exact h3 ⟨s, hs, rfl⟩

lemma land_mem {v : ℤ} {a b ϑ : ℝ} (hc : G.Cons v a b) (hϑ : ϑ ∈ Ioo a b) :
    G.ψ (ex ϑ) ∈ G.Sec a b :=
  by
  have h1 := pt_mem G hc hϑ le_rfl
  rwa [exp_ray_zero] at h1

/-- a connected part of a closed basin that does not contain the vertex stays in one sector
-/
lemma part_mem {i v : ℤ} {a b : ℝ} (hc : G.Cons v a b) {A : Set ℂ} (hA : IsPreconnected A)
    (hA1 : A ⊆ closedBall 0 1) (hAv : ∀ z ∈ A, G.β i z ≠ G.β v 1) {x y : ℂ} (hx : x ∈ A)
    (hy : y ∈ A) (h : G.β i x ∈ G.Sec a b) : G.β i y ∈ G.Sec a b :=
  by
  have hS : G.β i '' A ⊆ (G.Ray a ∪ G.Ray b)ᶜ :=
    by
    rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact β_notMem G (mem_closedBall_zero_iff.1 (hA1 hz)) (hAv z hz) hc.land_a h
    · exact β_notMem G (mem_closedBall_zero_iff.1 (hA1 hz)) (hAv z hz) hc.land_b h
  have h3 :=
    (hA.image _ ((G.β_cont i).mono hA1)).subset_connectedComponentIn (mem_image_of_mem _ hx)
      hS
  rw [ArmLoop.Rays.Sec, connectedComponentIn_eq h]
  exact h3 (mem_image_of_mem _ hy)

/-- the rays of angles `θ`, `θ + 1/2` are symmetric -/
lemma ψ_half (θ : ℝ) : G.ψ (ex (θ + 1 / 2)) = -G.ψ (ex θ) :=
  by
  have h1 : ∀ z : ℂ, 1 ≤ ‖z‖ → G.ψ (-z) = -G.ψ z :=
    by
    refine
      ArmWire.ext_eq
        (G.ψ_cont.comp (by fun_prop) fun z hz => by rw [mem_ofPred_eq, norm_neg]; exact hz)
        G.ψ_cont.neg fun z hz => ?_
    have h2 := G.ψ_f (-z) (by rw [norm_neg]; exact hz.le)
    rw [neg_sq, G.ψ_f z hz.le] at h2
    have h3 : (G.ψ (-z) - G.ψ z) * (G.ψ (-z) + G.ψ z) = 0 :=
      by
      have : G.ψ z ^ 2 + G.c = G.ψ (-z) ^ 2 + G.c := h2
      linear_combination -this
    rcases mul_eq_zero.1 h3 with h | h
    · have h4 := G.ψ_inj (show 1 < ‖-z‖ by rw [norm_neg]; exact hz) hz (sub_eq_zero.1 h)
      have h5 : z = 0 := by linear_combination -h4 / 2
      rw [h5, norm_zero] at hz; linarith
    · linear_combination h
  rw [ex_add, ex_half, mul_neg_one, h1 _ (norm_ex θ).ge]

lemma ψ_int (θ : ℝ) (m : ℤ) : G.ψ (ex (θ + m)) = G.ψ (ex θ) := by rw [ex_add, ex_int, mul_one]

lemma ψ_dbl (θ : ℝ) : G.ψ (ex (2 * θ)) = ArmLoop.f G.c (G.ψ (ex θ)) := by
  rw [← G.ψ_f _ (norm_ex θ).ge, ex_pow]; norm_num

lemma f_two {x y : ℂ} {c : ℂ} (h : ArmLoop.f c x = ArmLoop.f c y) : x = y ∨ x = -y := by
  have h1 : (x - y) * (x + y) = 0 := by
    have : x ^ 2 + c = y ^ 2 + c := h
    linear_combination this
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- an angle of a preimage at a given vertex -/
lemma half_at {i : ℤ} (hf : ArmLoop.f G.c (G.β i 1) = G.β (i + 1) 1) {a : ℝ}
    (ha : G.ψ (ex a) = G.β (i + 1) 1) :
    G.ψ (ex (a / 2)) = G.β i 1 ∨ G.ψ (ex (a / 2 + 1 / 2)) = G.β i 1 :=
  by
  have h1 := ψ_dbl G (a / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ha, ← hf] at h1
  rcases f_two h1.symm with h | h
  · exact Or.inl h
  · right; rw [ψ_half, h, neg_neg]

/-- an angle between two angles of a vertex is between two consecutive ones -/
lemma exists_cons {v : ℤ} {a b y : ℝ} (hab : b < a + 1) (ha : G.ψ (ex a) = G.β v 1)
    (hb : G.ψ (ex b) = G.β v 1) (hy : y ∈ Ioo a b) (hyv : G.ψ (ex y) ≠ G.β v 1) :
    ∃ s t, G.Cons v s t ∧ y ∈ Ioo s t ∧ a ≤ s ∧ t ≤ b :=
  by
  have hcont : Continuous fun θ : ℝ => G.ψ (ex θ) :=
    G.ψ_cont.comp_continuous ArmLoop.ex_cont fun θ => (norm_ex θ).ge
  have hcl : IsClosed {θ : ℝ | G.ψ (ex θ) = G.β v 1} := isClosed_eq hcont continuous_const
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    (isCompact_Icc.inter_right hcl).exists_isGreatest
      (⟨a, ⟨le_rfl, hy.1.le⟩, ha⟩ : (Icc a y ∩ {θ : ℝ | G.ψ (ex θ) = G.β v 1}).Nonempty)
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ :=
    (isCompact_Icc.inter_right hcl).exists_isLeast
      (⟨b, ⟨hy.2.le, le_rfl⟩, hb⟩ : (Icc y b ∩ {θ : ℝ | G.ψ (ex θ) = G.β v 1}).Nonempty)
  have h1 : s < y := lt_of_le_of_ne hs1.2 fun h => hyv (h ▸ hs2)
  have h2 : y < t := lt_of_le_of_ne ht1.1 fun h => hyv (h ▸ ht2)
  refine
    ⟨s, t, ⟨h1.trans h2, by linarith [hs1.1, ht1.2], hs2, ht2, fun θ hθ h => ?_⟩, ⟨h1, h2⟩,
      hs1.1, ht1.2⟩
  rcases le_total θ y with h3 | h3
  · exact absurd (hs3 ⟨⟨hs1.1.trans hθ.1.le, h3⟩, h⟩) (not_le.2 hθ.1)
  · exact absurd (ht3 ⟨⟨h3, hθ.2.le.trans ht1.2⟩, h⟩) (not_le.2 hθ.2)

/-- **the shortest arc is the arc of the critical value** -/
theorem crit_arc (P : G.Portrait) (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ArmLoop.f G.c (G.β 0 z) =
    G.β 1 (z ^ 2)) {j : ℤ} {a b : ℝ} (hab : a < b) (hab' : b < a + 1) (ha : G.ψ (ex a) = G.β j 1)
    (hb : G.ψ (ex b) = G.β j 1) (hmin : ∀ v x y, x < y → y < x + 1 → G.ψ (ex x) =
        G.β v 1 → G.ψ (ex y) = G.β v 1 → b - a ≤ y - x) :
    G.Cons j a b ∧ G.w 1 ∈ G.Sec a b ∧ G.β j 1 = G.β 1 1 := by
  have hc : G.Cons j a b := ⟨hab, hab', ha, hb,
    fun θ hθ h => by have := hmin j a θ hθ.1 (by linarith [hθ.2]) ha h; linarith [hθ.2]⟩
  have hf := P.β_f (j - 1)
  rw [sub_add_cancel] at hf
  have hj : j - 1 + 1 = j := by ring
  -- the two preimages at the vertex `j - 1`
  obtain ⟨a', ha', ha2⟩ : ∃ a', G.ψ (ex a') = G.β (j - 1) 1 ∧ ∃ m : ℤ, 2 * a' = a + m := by
    rcases half_at G (i := j - 1) (by rw [hj]; exact hf) (by rw [hj]; exact ha) with h | h
    · exact ⟨_, h, 0, by push_cast; ring⟩
    · exact ⟨_, h, 1, by push_cast; ring⟩
  obtain ⟨m, ha2⟩ := ha2
  have hb' : G.ψ (ex (a' + (b - a) / 2 + 1 / 2)) = G.β (j - 1) 1 := by
    have h1 : G.ψ (ex (b + m)) = G.β (j - 1 + 1) 1 := by rw [ψ_int, hj]; exact hb
    have e : (b + m) / 2 = a' + (b - a) / 2 := by linarith
    rcases half_at G (i := j - 1) (by rw [hj]; exact hf) h1 with h | h
    · rw [e] at h
      have := hmin (j - 1) a' _ (by linarith) (by linarith) ha' h; linarith
    · rwa [e] at h
  -- a ray that lands at the middle of `∂D₁`, and its preimages
  obtain ⟨ϑ, hϑ⟩ := G.land 1 (1 / 2)
  rw [ex_half] at hϑ
  have hβI : G.β 0 (-I) = -G.β 0 I := by
    rcases f_two (c := G.c) (x := G.β 0 (-I)) (y := G.β 0 I)
      (by rw [h0 _ (by simp), h0 _ (by simp)]; simp) with h | h
    · have := G.β_inj 0 (by simp) (by simp) h
      have h1 := congrArg im this; simp at h1; norm_num at h1
    · exact h
  have hpre : ∀ y : ℝ, (∃ m : ℤ, 2 * y = ϑ + m) → ∃ z : ℂ, (z = I ∨ z = -I) ∧ G.ψ (ex y) =
      G.β 0 z ∧ G.ψ (ex (y - 1 / 2)) = G.β 0 (-z) := fun y ⟨m, hm⟩ => by
    have h1 := ψ_dbl G y
    rw [hm, ψ_int, hϑ, show (-1 : ℂ) = I ^ 2 by simp, ← h0 I (by simp)] at h1
    have h2 : G.ψ (ex (y - 1 / 2)) = -G.ψ (ex y) := by
      have := ψ_half G (y - 1 / 2); rw [sub_add_cancel] at this; rw [this, neg_neg]
    rcases f_two h1.symm with h | h
    · exact ⟨I, Or.inl rfl, h, by rw [h2, h, hβI]⟩
    · exact ⟨-I, Or.inr rfl, by rw [h, hβI], by rw [h2, h, neg_neg, neg_neg]⟩
  have hvo : ∀ i v : ℤ, ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → G.β i z ≠ G.β v 1 := fun i v z hz h1 h => h1
      (P.vertex_only i v z hz h)
  -- the angle `ϑ` is in the arc
  have hin : ∃ ϑ' ∈ Ioo a b, ex ϑ' = ex ϑ := by
    by_contra hcon
    push Not at hcon
    have hno : ∀ x : ℝ, (∃ m : ℤ, x = ϑ + m) → x ∉ Icc a b := fun x ⟨m, hm⟩ hx => by
      have h1 : ex x = ex ϑ := ex_eq.2 ⟨m, hm⟩
      have h2 : G.ψ (ex x) ≠ G.β j 1 := by rw [h1, hϑ]; exact hvo 1 j (-1) (by simp) (by norm_num)
      rcases hx.1.eq_or_lt with h | h
      · exact h2 (h ▸ ha)
      · rcases hx.2.eq_or_lt with h' | h'
        · exact h2 (h' ▸ hb)
        · exact hcon x ⟨h, h'⟩ h1
    -- a preimage `y` in the outer arc between the two rays of the vertex `j - 1`
    obtain ⟨y, ⟨m', hy1⟩, hy2⟩ : ∃ y : ℝ, (∃ m : ℤ, 2 * y = ϑ + m) ∧ y ∈ Ioo (a' + (b - a)
        / 2 + 1 / 2) (a' + 1) := by
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (one_pos : (0 : ℝ) < 1) (ϑ - 2 * a') 0
      rw [zsmul_eq_mul, mul_one, zero_add] at hn
      have h1 := hno (ϑ + ((n + -m : ℤ) : ℝ)) ⟨_, rfl⟩
      push_cast at h1
      have h2 : b - a < ϑ - 2 * a' + n := by
        by_contra! h; exact h1 ⟨by linarith [hn.1], by linarith⟩
      exact ⟨a' + 1 / 2 + (ϑ - 2 * a' + n) / 2, ⟨n + 1, by push_cast; ring⟩, by linarith,
          by linarith [hn.2]⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hpre y ⟨m', hy1⟩
    have hzn : ‖z‖ ≤ 1 := by rcases hz with rfl | rfl <;> simp
    have hzr : z.re = 0 := by rcases hz with rfl | rfl <;> simp
    have hz3 : z ≠ 1 := fun h => by rw [h] at hzr; simp at hzr
    have ha1 : G.ψ (ex (a' + 1)) = G.β (j - 1) 1 := by have := ψ_int G a' 1; push_cast at this; rw
        [this, ha']
    obtain ⟨s, t, hst, hyst, hs, ht⟩ := exists_cons G (v := j - 1) (by linarith) hb' ha1 hy2 (by
        rw [hz1]; exact hvo 0 _ z hzn hz3)
    have h4 := land_mem G hst hyst
    rw [hz1] at h4
    have h5 := part_mem G (i := 0) hst (A := {u | ‖u‖ ≤ 1 ∧ u.re = 0}) (x := z) (y := -z) (by
        refine Convex.isPreconnected ?_
        have e : {u : ℂ | ‖u‖ ≤ 1 ∧ u.re = 0} = closedBall 0 1 ∩ {u : ℂ | u.re = 0} :=
            by ext u; simp
        rw [e]; exact (convex_closedBall _ _).inter (convex_hyperplane reLm.isLinear 0))
      (fun u hu => mem_closedBall_zero_iff.2 hu.1) (fun u hu => hvo 0 _ u hu.1 fun h => by
          have := hu.2; rw [h] at this; simp at this) ⟨hzn, hzr⟩
      ⟨by rw [norm_neg]; exact hzn, by rw [neg_re, hzr, neg_zero]⟩ h4
    rw [← hz2] at h5
    obtain ⟨θ', hθ', he⟩ := P.sec_ray (j - 1) s t hst (y - 1 / 2)
        0 le_rfl (by rw [exp_ray_zero]; exact h5)
    obtain ⟨n, hn⟩ := ex_eq.1 he
    have b1 : |((2 * n - 1 : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]; push_cast
      constructor <;> linarith [hθ'.1, hθ'.2, hyst.1, hyst.2, hs, ht, hab]
    have b2 : |2 * n - 1| < 1 := by exact_mod_cast b1
    rw [abs_lt] at b2; omega
  obtain ⟨ϑ', hϑ'1, hϑ'2⟩ := hin
  have h1 := land_mem G hc hϑ'1
  rw [hϑ'2, hϑ] at h1
  have hreal : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → ‖(x : ℂ)‖ ≤ 1 :=
      fun hx => by rw [norm_real, Real.norm_eq_abs, abs_le]; exact hx
  have hA : ∀ y : ℝ, IsPreconnected ((fun x : ℝ => (x : ℂ)) '' Icc (-1 : ℝ) y) :=
      fun y => isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  refine ⟨hc, ?_, ?_⟩
  · have h2 := part_mem G (i := 1) hc (hA 0) (x := -1) (y := 0)
      (by rintro _ ⟨x, hx, rfl⟩; exact mem_closedBall_zero_iff.2 (hreal ⟨hx.1, by linarith [hx.2]⟩))
      (by
        rintro _ ⟨x, hx, rfl⟩
        refine hvo 1 j _ (hreal ⟨hx.1, by linarith [hx.2]⟩) fun h => ?_
        have h3 : (x : ℂ) = 1 := h
        have h3 : x = 1 := by exact_mod_cast h3
        linarith [hx.2]) ⟨-1, by simp, by simp⟩ ⟨0, by simp, by simp⟩ h1
    rwa [G.β_zero] at h2
  · by_contra hne
    have h2 := part_mem G (i := 1) hc (hA 1) (x := -1) (y := 1)
        (by rintro _ ⟨x, hx, rfl⟩; exact mem_closedBall_zero_iff.2 (hreal hx))
      (by
        rintro _ ⟨x, hx, rfl⟩ h
        have h3 := P.vertex_only 1 j _ (hreal hx) h
        change G.β 1 (x : ℂ) = _ at h
        rw [show (x : ℂ) = 1 from h3] at h
        exact hne h.symm) ⟨-1, by simp, by simp⟩ ⟨1, by simp, by simp⟩ h1
    obtain ⟨θ, hθ⟩ := G.land 1 0
    rw [ex_zero] at hθ
    obtain ⟨θ', hθ'1, hθ'2⟩ := P.two 1 θ hθ
    have key : ∀ x : ℝ, G.ψ (ex x) = G.β 1 1 → ∃ y ∈ Ioo a b, ex y = ex x := fun x hx => P.sec_ray
        j a b hc x 0 le_rfl (by rw [exp_ray_zero, hx]; exact h2)
    obtain ⟨x, hx1, hx2⟩ := key θ hθ
    obtain ⟨y, hy1, hy2⟩ := key θ' hθ'2
    have hxy : x ≠ y := fun h => by
      have h3 : ex θ' = ex θ := by rw [← hy2, ← h, hx2]
      have h4 := OuterB.ex_inj (a := θ) ⟨hθ'1.1.le, hθ'1.2⟩ ⟨le_rfl, by linarith⟩ h3
      linarith [hθ'1.1]
    have hx3 : G.ψ (ex x) = G.β 1 1 := by rw [hx2, hθ]
    have hy3 : G.ψ (ex y) = G.β 1 1 := by rw [hy2, hθ'2]
    rcases lt_or_gt_of_ne hxy with h | h
    · have := hmin 1 x y h (by linarith [hx1.1, hy1.2]) hx3 hy3; linarith [hx1.1, hy1.2]
    · have := hmin 1 y x h (by linarith [hy1.1, hx1.2]) hy3 hx3; linarith [hy1.1, hx1.2]

end MLC.SibRay
