/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.ENRElem
public import LeanPool.RareDistances.CircleAuxConvex
public import LeanPool.RareDistances.CircleAuxAngle

/-!
Lemma 3.1 (No heavy circle), part 4: two sets `Λ(p, ρ)`, `Λ(p', ρ')` share few distances.

If `#A_ρ, #A_ρ' ≥ ε n` and `{|p - o|, ρ} ≠ {|p' - o|, ρ'}`, then for every `δ > 0` and
large `n` the sets `Λ(p, ρ)` and `Λ(p', ρ')` have at most `δ n` common elements.

A common distance gives angles `x, y ∈ [0, π]` with `cos y = C + B cos x`, where `x` lies in
`±X` and `y` in `±Y` for the angle sets `X`, `Y` of the two rings. Apart from five values
of `cos x`, the point `x` lies in one of two intervals on which `y = F B C x` is strictly
convex or concave, and the incidence bound applies with `U = ∓X`, `V = ∓Y`.
-/

@[expose] public section

open Finset

namespace RareDistances.CircleAux

open scoped Real

/-! ### Numerical lemmas -/

open scoped Classical in
theorem rpow_two_thirds_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 3) :
    x ^ ((2 : ℝ) / 3) ≤ y := by
  have h1 : x ^ ((2 : ℝ) / 3) = (x ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h2 : (y ^ 3) ^ ((1 : ℝ) / 3) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  calc x ^ ((2 : ℝ) / 3) = (x ^ 2) ^ ((1 : ℝ) / 3) := h1
    _ ≤ (y ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = y := h2

open scoped Classical in
/-- From the incidence bound to `T ≤ η n`. -/
theorem numeric {c ε η : ℝ} (hc : 0 < c) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℝ, ∀ n T a a' P : ℝ, N ≤ n → 0 ≤ T → ε * n ≤ a → a ≤ n → ε * n ≤ a' → a' ≤ n →
      0 ≤ P → P ≤ 9 * n ^ 2 →
      T * (a * a') ≤ c * ((P * (a * a')) ^ ((2 : ℝ) / 3) + P + a * a') → T ≤ η * n := by
  have hη₁pos : 0 < η * ε ^ 2 / (2 * c) := by positivity
  set η₁ := η * ε ^ 2 / (2 * c) with hη₁
  refine ⟨max 1 (max (81 / η₁ ^ 3) (10 / η₁)), ?_⟩
  intro n T a a' P hN hT ha ha' hb hb' hP hP' hmain
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hN
  have hn2 : 81 / η₁ ^ 3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hn3 : 10 / η₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hn0 : 0 < n := by linarith
  have hεn : 0 ≤ ε * n := by positivity
  have ha0 : 0 ≤ a := hεn.trans ha
  have hb0 : 0 ≤ a' := hεn.trans hb
  have haa0 : 0 ≤ a * a' := mul_nonneg ha0 hb0
  have haa : a * a' ≤ n ^ 2 := by
    calc a * a' ≤ n * n := mul_le_mul ha' hb' hb0 hn0.le
      _ = n ^ 2 := by ring
  have hPaa : P * (a * a') ≤ 9 * n ^ 4 := by
    calc P * (a * a') ≤ (9 * n ^ 2) * n ^ 2 := mul_le_mul hP' haa haa0 (by positivity)
      _ = 9 * n ^ 4 := by ring
  have h81 : 81 ≤ n * η₁ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hn2
  have h10 : 10 ≤ n * η₁ := by rwa [div_le_iff₀ hη₁pos] at hn3
  have hr : (P * (a * a')) ^ ((2 : ℝ) / 3) ≤ η₁ * n ^ 3 := by
    apply rpow_two_thirds_le (mul_nonneg hP haa0) (by positivity)
    calc (P * (a * a')) ^ 2 ≤ (9 * n ^ 4) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hP haa0) hPaa 2
      _ = 81 * n ^ 8 := by ring
      _ ≤ (n * η₁ ^ 3) * n ^ 8 := mul_le_mul_of_nonneg_right h81 (by positivity)
      _ = (η₁ * n ^ 3) ^ 3 := by ring
  have hP2 : P + a * a' ≤ η₁ * n ^ 3 := by
    calc P + a * a' ≤ 10 * n ^ 2 := by linarith
      _ ≤ (n * η₁) * n ^ 2 := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = η₁ * n ^ 3 := by ring
  have h1 : T * (a * a') ≤ c * (2 * η₁ * n ^ 3) :=
    hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  have h2 : c * (2 * η₁ * n ^ 3) = η * n * (ε * n * (ε * n)) := by
    rw [hη₁]; field_simp
  have h3 : T * (ε * n * (ε * n)) ≤ T * (a * a') :=
    mul_le_mul_of_nonneg_left (mul_le_mul ha hb hεn ha0) hT
  have h4 : T * (ε * n * (ε * n)) ≤ η * n * (ε * n * (ε * n)) := by linarith
  exact le_of_mul_le_mul_right h4 (by positivity)

open scoped Classical in
/-- `(B, C) = (1, 0)` only if `{σ, ρ} = {σ', ρ'}`. -/
theorem nondeg {σ ρ σ' ρ' : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hσ' : 0 < σ') (hρ' : 0 < ρ')
    (h1 : ¬ (σ = σ' ∧ ρ = ρ')) (h2 : ¬ (σ = ρ' ∧ ρ = σ')) :
    ¬ (σ * ρ / (σ' * ρ') = 1 ∧ (σ' ^ 2 + ρ' ^ 2 - σ ^ 2 - ρ ^ 2) / (2 * σ' * ρ') = 0) := by
  rintro ⟨hB, hC⟩
  have hprod : σ * ρ = σ' * ρ' := by
    rwa [div_eq_one_iff_eq (by positivity)] at hB
  have hsq : σ' ^ 2 + ρ' ^ 2 - σ ^ 2 - ρ ^ 2 = 0 := by
    rcases div_eq_zero_iff.1 hC with h | h
    · exact h
    · exact absurd h (by positivity)
  have hsum : σ + ρ = σ' + ρ' := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    linear_combination 2 * hprod - hsq
  have hfac : (σ - σ') * (σ - ρ') = 0 := by
    linear_combination σ * hsum - hprod
  rcases mul_eq_zero.1 hfac with h | h
  · exact h1 ⟨by linarith, by linarith⟩
  · exact h2 ⟨by linarith, by linarith⟩

/-! ### The relation between the two angles -/

open scoped Classical in
/-- `B = σρ / (σ'ρ')`. -/
noncomputable def Bc (σ ρ σ' ρ' : ℝ) : ℝ := σ * ρ / (σ' * ρ')

open scoped Classical in
/-- `C = (σ'² + ρ'² - σ² - ρ²) / (2σ'ρ')`. -/
noncomputable def Cc (σ ρ σ' ρ' : ℝ) : ℝ := (σ' ^ 2 + ρ' ^ 2 - σ ^ 2 - ρ ^ 2) / (2 * σ' * ρ')

open scoped Classical in
theorem cos_rel {σ ρ σ' ρ' d cx cy : ℝ} (hσ' : 0 < σ') (hρ' : 0 < ρ')
    (h1 : d ^ 2 = σ ^ 2 + ρ ^ 2 - 2 * σ * ρ * cx)
    (h2 : d ^ 2 = σ' ^ 2 + ρ' ^ 2 - 2 * σ' * ρ' * cy) :
    cy = Cc σ ρ σ' ρ' + Bc σ ρ σ' ρ' * cx := by
  unfold Cc Bc
  field_simp
  linarith

open scoped Classical in
theorem abs_ang_mem {A : Finset ℂ} {o p q : ℂ} {ρ : ℝ} (hq : q ∈ ring A o ρ) :
    |ang o p q| ∈ angSet A o p ρ ∪ negSet (angSet A o p ρ) := by
  have hmem : ang o p q ∈ angSet A o p ρ := mem_image_of_mem _ hq
  rcases abs_choice (ang o p q) with h | h
  · rw [h]; exact mem_union_left _ hmem
  · rw [h]; exact mem_union_right _ (mem_image_of_mem _ hmem)

open scoped Classical in
theorem abs_ang_le_pi (o p q : ℂ) : |ang o p q| ≤ π :=
  abs_le.2 ⟨(neg_pi_lt_ang o p q).le, ang_le_pi o p q⟩

open scoped Classical in
/-- The candidate angles `x ∈ [0, π]`: those in `±X` whose image under `F B C` is in `±Y`. -/
noncomputable def cand (X Y : Finset ℝ) (B C : ℝ) : Finset ℝ :=
  (X ∪ negSet X).filter fun x => 0 ≤ x ∧ x ≤ π ∧ -1 ≤ C + B * Real.cos x ∧
    C + B * Real.cos x ≤ 1 ∧ F B C x ∈ Y ∪ negSet Y

open scoped Classical in
/-- Every common distance of `Λ(p, ρ)` and `Λ(p', ρ')` comes from a candidate angle. -/
theorem lam_inter_subset (A : Finset ℂ) {o p p' : ℂ} {ρ ρ' : ℝ} (hp : p ≠ o) (hp' : p' ≠ o)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    lam A o p ρ ∩ lam A o p' ρ' ⊆
      (cand (angSet A o p ρ) (angSet A o p' ρ') (Bc (dist p o) ρ (dist p' o) ρ')
        (Cc (dist p o) ρ (dist p' o) ρ')).image
        fun x => √(dist p o ^ 2 + ρ ^ 2 - 2 * dist p o * ρ * Real.cos x) := by
  intro d hd
  obtain ⟨hd1, hd2⟩ := mem_inter.1 hd
  obtain ⟨q, hq, -, rfl⟩ := mem_lam.1 hd1
  obtain ⟨q', hq', -, e⟩ := mem_lam.1 hd2
  have hqρ := (mem_ring.1 hq).2
  have hqρ' := (mem_ring.1 hq').2
  have hqo : q ≠ o := by
    intro h; rw [h, dist_self] at hqρ; linarith
  have hqo' : q' ≠ o := by
    intro h; rw [h, dist_self] at hqρ'; linarith
  have hx := dist_sq_eq_cos hp hqo
  have hy := dist_sq_eq_cos hp' hqo'
  rw [hqρ, ← Real.cos_abs] at hx
  rw [hqρ', ← Real.cos_abs, e] at hy
  have hrel := cos_rel (dist_pos.2 hp') hρ' hx hy
  refine mem_image.2 ⟨|ang o p q|, mem_filter.2 ⟨abs_ang_mem hq, abs_nonneg _,
    abs_ang_le_pi o p q, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hrel]; exact Real.neg_one_le_cos _
  · rw [← hrel]; exact Real.cos_le_one _
  · unfold F
    rw [← hrel, Real.arccos_cos (abs_nonneg _) (abs_ang_le_pi o p' q')]
    exact abs_ang_mem hq'
  · rw [← hx, Real.sqrt_sq dist_nonneg]

/-! ### Splitting the candidates -/

open scoped Classical in
/-- `X` or `-X`. -/
noncomputable def sg : Bool → Finset ℝ → Finset ℝ
  | true, X => X
  | false, X => negSet X

open scoped Classical in
theorem card_sg (b : Bool) (X : Finset ℝ) : #(sg b X) = #X := by
  cases b
  · exact card_negSet X
  · rfl

open scoped Classical in
theorem add_mem_diffSet {b : Bool} {X : Finset ℝ} {x u : ℝ} (hx : x ∈ sg b X)
    (hu : u ∈ sg (!b) X) : x + u ∈ diffSet X := by
  cases b
  · obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
    have : -x' + u = u - x' := by ring
    rw [this]
    exact sub_mem_diffSet hu hx'
  · obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    have : x + -u' = x - u' := by ring
    rw [this]
    exact sub_mem_diffSet hx hu'

open scoped Classical in
/-- The two pieces `cos x < r` and `r < cos x` of the open domain of `F B C`. -/
def pc (B C r : ℝ) : Bool → Set ℝ
  | true => piece B C (-2) r
  | false => piece B C r 2

open scoped Classical in
/-- The candidates in one piece, with a choice of signs. -/
noncomputable def part (X Y : Finset ℝ) (B C r : ℝ) (i : Bool × Bool × Bool) : Finset ℝ :=
  (sg i.2.1 X).filter fun x => x ∈ pc B C r i.1 ∧ F B C x ∈ sg i.2.2 Y

open scoped Classical in
theorem card_cand_le (X Y : Finset ℝ) {B : ℝ} (hB : 0 < B) (C r : ℝ) :
    #(cand X Y B C) ≤ 5 + ∑ i : Bool × Bool × Bool, #(part X Y B C r i) := by
  set E₅ : Finset ℝ := {1, -1, r, (1 - C) / B, (-1 - C) / B} with hE
  have e := card_filter_add_card_filter_not (s := cand X Y B C) (fun x => Real.cos x ∈ E₅)
  have h1 : #((cand X Y B C).filter fun x => Real.cos x ∈ E₅) ≤ 5 := by
    refine (card_le_card_of_injOn Real.cos (fun x hx => (mem_filter.1 hx).2) ?_).trans
      card_le_five
    intro a ha b hb h
    have ha' := (mem_filter.1 (mem_filter.1 (mem_coe.1 ha)).1).2
    have hb' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hb)).1).2
    exact Real.injOn_cos ⟨ha'.1, ha'.2.1⟩ ⟨hb'.1, hb'.2.1⟩ h
  have h2 : #((cand X Y B C).filter fun x => ¬ Real.cos x ∈ E₅) ≤
      ∑ i : Bool × Bool × Bool, #(part X Y B C r i) := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hxX, h0, hπ, hm1, hp1, hFY⟩ := mem_filter.1 hx1
    simp only [hE, mem_insert, mem_singleton, not_or] at hx2
    obtain ⟨n1, n2, n3, n4, n5⟩ := hx2
    have hx0 : 0 < x := lt_of_le_of_ne h0 fun h => n1 (by rw [← h, Real.cos_zero])
    have hxπ : x < π := lt_of_le_of_ne hπ fun h => n2 (by rw [h, Real.cos_pi])
    have hlt1 : C + B * Real.cos x < 1 :=
      lt_of_le_of_ne hp1 fun h => n4 (by rw [eq_div_iff hB.ne']; linarith)
    have hgt1 : -1 < C + B * Real.cos x :=
      lt_of_le_of_ne hm1 fun h => n5 (by rw [eq_div_iff hB.ne']; linarith)
    have hcos := cos_mem_Ioo hx0 hxπ
    obtain ⟨b₂, hb₂⟩ : ∃ b, x ∈ sg b X := by
      rcases mem_union.1 hxX with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨b₃, hb₃⟩ : ∃ b, F B C x ∈ sg b Y := by
      rcases mem_union.1 hFY with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨b₁, hb₁⟩ : ∃ b, x ∈ pc B C r b := by
      rcases lt_or_gt_of_ne n3 with h | h
      · exact ⟨true, hx0, hxπ, hgt1, hlt1, by linarith [hcos.1], h⟩
      · exact ⟨false, hx0, hxπ, hgt1, hlt1, h, by linarith [hcos.2]⟩
    exact mem_biUnion.2 ⟨(b₁, b₂, b₃), mem_univ _, mem_filter.2 ⟨hb₂, hb₁, hb₃⟩⟩
  omega

open scoped Classical in
/-- The conclusion of the incidence bound, with constant `c`. -/
def ENRWith (c : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (s : Set ℝ),
    (StrictConvexOn ℝ s f ∨ StrictConcaveOn ℝ s f) → ContinuousOn f s →
    ∀ X Y U V SX SY : Finset ℝ, (∀ x ∈ X, ∀ u ∈ U, x + u ∈ SX) →
    (∀ y ∈ Y, ∀ v ∈ V, y + v ∈ SY) →
    (#(X.filter fun x => x ∈ s ∧ f x ∈ Y) : ℝ) * (#U * #V) ≤
      c * (((#SX * #SY : ℝ) * (#U * #V)) ^ ((2 : ℝ) / 3) + #SX * #SY + #U * #V)

open scoped Classical in
theorem part_bound {c : ℝ} (henr : ENRWith c) (X Y : Finset ℝ) {B C r : ℝ}
    (hpc : ∀ b, StrictConvexOn ℝ (pc B C r b) (F B C) ∨ StrictConcaveOn ℝ (pc B C r b) (F B C))
    (i : Bool × Bool × Bool) :
    (#(part X Y B C r i) : ℝ) * (#X * #Y) ≤
      c * (((#(diffSet X) * #(diffSet Y) : ℝ) * (#X * #Y)) ^ ((2 : ℝ) / 3) +
        #(diffSet X) * #(diffSet Y) + #X * #Y) := by
  have key := henr (F B C) (pc B C r i.1) (hpc i.1) (continuous_F B C).continuousOn
    (sg i.2.1 X) (sg i.2.2 Y) (sg (!i.2.1) X) (sg (!i.2.2) Y) (diffSet X) (diffSet Y)
    (fun x hx u hu => add_mem_diffSet hx hu) (fun y hy v hv => add_mem_diffSet hy hv)
  rw [card_sg, card_sg] at key
  exact key

/-! ### Few common distances -/

open scoped Classical in
/-- **Two sets `Λ` share few distances.** -/
theorem card_lam_inter_le (K : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (o p p' : ℂ) (ρ ρ' : ℝ), p ≠ o → p' ≠ o → 0 < ρ → 0 < ρ' →
      ε * #A ≤ #(ring A o ρ) → ε * #A ≤ #(ring A o ρ') →
      ¬ (dist p o = dist p' o ∧ ρ = ρ') → ¬ (dist p o = ρ' ∧ ρ = dist p' o) →
      (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ δ * #A := by
  obtain ⟨c, hc, henr⟩ := ENRElem.enr
  have henr' : ENRWith c := henr
  obtain ⟨N, hN⟩ := numeric hc hε (η := δ / 16) (by positivity)
  refine ⟨max (4 * K + 4) (max ⌈N⌉₊ ⌈10 / δ⌉₊), ?_⟩
  intro A hA hK o p p' ρ ρ' hp hp' hρ hρ' hr hr' hnd1 hnd2
  have hA1 : 4 * K + 4 ≤ #A := (le_max_left _ _).trans hA
  have hA2 : N ≤ #A :=
    (Nat.le_ceil N).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hA)
  have hA3 : 10 / δ ≤ #A :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hA)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hD := two_mul_card_distSet_lt hAne
  have hσ : 0 < dist p o := dist_pos.2 hp
  have hσ' : 0 < dist p' o := dist_pos.2 hp'
  set B := Bc (dist p o) ρ (dist p' o) ρ' with hBdef
  set C := Cc (dist p o) ρ (dist p' o) ρ' with hCdef
  set X := angSet A o p ρ with hX
  set Y := angSet A o p' ρ' with hY
  have hB : 0 < B := by rw [hBdef]; unfold Bc; positivity
  have hdeg : ¬ (B = 1 ∧ C = 0) := nondeg hσ hρ hσ' hρ' hnd1 hnd2
  obtain ⟨r, hL, hR⟩ := exists_split hB hdeg
  have hpc : ∀ b, StrictConvexOn ℝ (pc B C r b) (F B C) ∨
      StrictConcaveOn ℝ (pc B C r b) (F B C) := by
    intro b
    cases b
    · exact hR
    · exact hL
  -- sizes
  have cX : #X = #(ring A o ρ) := card_angSet A hp ρ
  have cY : #Y = #(ring A o ρ') := card_angSet A hp' ρ'
  have cX' : #X ≤ #A := cX ▸ card_le_card (ring_subset A o ρ)
  have cY' : #Y ≤ #A := cY ▸ card_le_card (ring_subset A o ρ')
  have dX : #(diffSet X) ≤ 3 * #A := by
    have : #(diffSet X) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp hρ
    omega
  have dY : #(diffSet Y) ≤ 3 * #A := by
    have : #(diffSet Y) ≤ 4 * (#(distSet A) + 1) := card_diffSet_angSet_le A hp' hρ'
    omega
  have hP : (#(diffSet X) : ℝ) * #(diffSet Y) ≤ 9 * (#A : ℝ) ^ 2 := by
    have h1 : (#(diffSet X) : ℝ) ≤ 3 * #A := by exact_mod_cast dX
    have h2 : (#(diffSet Y) : ℝ) ≤ 3 * #A := by exact_mod_cast dY
    calc (#(diffSet X) : ℝ) * #(diffSet Y) ≤ (3 * #A) * (3 * #A) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 9 * (#A : ℝ) ^ 2 := by ring
  -- each part is small
  have hpart : ∀ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ) ≤ δ / 16 * #A := by
    intro i
    refine hN #A _ #X #Y (#(diffSet X) * #(diffSet Y)) hA2 (by positivity) ?_ ?_ ?_ ?_
      (by positivity) hP (part_bound henr' X Y hpc i)
    · rw [cX]; exact hr
    · exact_mod_cast cX'
    · rw [cY]; exact hr'
    · exact_mod_cast cY'
  have hsum : ((∑ i : Bool × Bool × Bool, #(part X Y B C r i) : ℕ) : ℝ) ≤ δ / 2 * #A := by
    push_cast
    calc ∑ i : Bool × Bool × Bool, (#(part X Y B C r i) : ℝ)
        ≤ ∑ _i : Bool × Bool × Bool, δ / 16 * #A := sum_le_sum fun i _ => hpart i
      _ = δ / 2 * #A := by
        rw [sum_const, card_univ]
        simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
  have h5 : (5 : ℝ) ≤ δ / 2 * #A := by
    rw [div_le_iff₀ hδ] at hA3
    linarith
  have hcand : (#(cand X Y B C) : ℝ) ≤ 5 + δ / 2 * #A := by
    have := card_cand_le X Y hB C r
    have h' : (#(cand X Y B C) : ℝ) ≤
        ((5 + ∑ i : Bool × Bool × Bool, #(part X Y B C r i) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' hsum
    linarith
  have hfinal : (#(lam A o p ρ ∩ lam A o p' ρ') : ℝ) ≤ #(cand X Y B C) := by
    exact_mod_cast (card_le_card (lam_inter_subset A hp hp' hρ hρ')).trans card_image_le
  linarith

end RareDistances.CircleAux
