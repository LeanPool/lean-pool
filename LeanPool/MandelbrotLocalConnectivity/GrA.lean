/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgF
public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.GaE

/-! # Growth: package T10 of `notes-review/AL-blueprint-B.md`, I

`Adj z j`: the center `z` faces the flower `j`: some ray at `z` and some ray at the cusp `j` are
neighbours among the rays in play.
* `half_ld`: a preimage of a landing ray lands. `half_pair`: two rays at `w`, on one side of the
  ray `1`, have halves that land at one point.
* `pull`: **a point that separates two sets of angles has a preimage that separates given halves
  of them.**
* `adj_no`: no other center separates `z` from the flower `j`, if `Adj z j`.
* `growth`: **if a period `n < p` of `z` fixes all rays at `z`, then for each `m` there are `m`
  points `y` with `f^{mp}(y) ∈ Z` that separate `z` from the flower `j`** (`AL-proof.md`, 3.5(a)).

*Proof of `growth`.* Going back `p` times along the orbits of `z` and of the cusp gives from each
separator `y` one with `f^p(y') = y` (`back`). A first one: a center `w` separates the flowers `j`
and `j + n`. An angle `ζ` very near to a ray at `z`
stays beside the flower `j` for the time `n`, so going back `n` times along `ζ` and the cusps
gives `y` with `f^n(y) = w` between `ζ` and the flower `j`. No ordering of the separators is used.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Gr
open MLC.StarRot MLC.Prim MLC.Nc

/-! ## 1. Angles -/
section
variable {r : ℝ → ℝ → ℂ} {F : Set ℂ} {A B : Set ℝ} {y z : ℂ}

/-- a ray at `y` lies strictly between two angles that `y` separates -/
lemma sep_btw (E : Ex r F) (h : SepA r y A B) {s t : ℝ} (hs : s ∈ A) (ht : t ∈ B) :
    ∃ x, Ld r x y ∧ x ∈ Ioo (min s t) (max s t) :=
  by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k, k1, k2⟩ := h5 s hs
  obtain ⟨l, l1, l2⟩ := h6 t ht
  rcases lt_or_ge s t with h | h
  · refine ⟨v - k, by simpa [sub_eq_add_neg] using E.ld_add (-k) h2, ?_⟩
    rw [min_eq_left h.le, max_eq_right h.le]
    refine ⟨by linarith, ?_⟩
    by_contra! h7
    have : (k : ℝ) < l := by linarith
    have : (k : ℝ) + 1 ≤ l := by exact_mod_cast this
    linarith
  · refine ⟨u - k, by simpa [sub_eq_add_neg] using E.ld_add (-k) h1, ?_⟩
    rw [min_eq_right h, max_eq_left h]
    refine ⟨?_, by linarith⟩
    by_contra! h7
    have : (l : ℝ) < k + 1 := by linarith
    have : (l : ℝ) ≤ k := by exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    linarith

/-- a set of angles that no two rays at `y` divide -/
def Coh (r : ℝ → ℝ → ℂ) (A : Set ℝ) (y : ℂ) : Prop :=
  ∀ u v, Ld r u y → Ld r v y → u < v → v < u + 1 → InA A u v ∨ InA A v (u + 1)

lemma coh_one (E : Ex r F) {ζ : ℝ} (h : ¬Ld r ζ y) : Coh r { ζ } y := fun u v hu hv h1 h2 =>
  by
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos ζ u
  rw [zsmul_eq_mul, mul_one] at hk1 hk2
  have key : ∀ x, Ld r x y → ζ + k ≠ x := fun x hx e =>
    h
      (by have := E.ld_add (-k) hx; rwa [← e, show ζ + k + ((-k : ℤ) : ℝ) = ζ by push_cast; ring]
          at this)
  rcases lt_or_ge (ζ + k) v with h3 | h3
  · exact
      Or.inl fun x hx =>
        ⟨k, by rw [mem_singleton_iff.1 hx]; exact ⟨lt_of_le_of_ne hk1 (key _ hu).symm, h3⟩⟩
  · exact
      Or.inr fun x hx =>
        ⟨k, by rw [mem_singleton_iff.1 hx]; exact ⟨lt_of_le_of_ne h3 (key _ hv).symm, hk2⟩⟩

lemma coh_an {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r F P g) (hz : z ∈ F) (hy : y ∈ F)
    (hne : z ≠ y) : Coh r (An r z) y := fun u v hu hv h1 h2 =>
  by
  rcases (An r z).eq_empty_or_nonempty with h0 | ⟨x₀, h0⟩
  · exact Or.inl fun x hx => absurd (h0 ▸ hx : x ∈ (∅ : Set ℝ)) (notMem_empty x)
  rcases
    coh_one X.toEx (ζ := x₀) (fun h => hne (tendsto_nhds_unique h0 h)) u v hu hv h1 h2 with
    h | h
  · obtain ⟨k, hk⟩ := h x₀ rfl
    refine Or.inl fun x hx => ?_
    refine
      Rg.arc_of X.toEx RayL.janiszewski hy hu hv h1 h2 (X.pair_conn (X.ld_add k h0) hx) ?_
        ?_ one_pos one_pos hk (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
        (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
    · exact (X.ry_disj hz hy (X.ld_add k h0) hu hne).union_left (X.ry_disj hz hy hx hu hne)
    · exact (X.ry_disj hz hy (X.ld_add k h0) hv hne).union_left (X.ry_disj hz hy hx hv hne)
  · obtain ⟨k, hk⟩ := h x₀ rfl
    refine Or.inr fun x hx => ?_
    have hu' : Ld r (u + 1) y := by simpa using X.ld_add 1 hu
    refine
      Rg.arc_of X.toEx RayL.janiszewski hy hv hu' h2 (by linarith)
        (X.pair_conn (X.ld_add k h0) hx) ?_ ?_ one_pos one_pos hk
        (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
        (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
    · exact (X.ry_disj hz hy (X.ld_add k h0) hv hne).union_left (X.ry_disj hz hy hx hv hne)
    · exact
        (X.ry_disj hz hy (X.ld_add k h0) hu' hne).union_left (X.ry_disj hz hy hx hu' hne)

/-- no two rays at `y` have all rays at `y` in one arc -/
lemma ina_self {u v : ℝ} (hu : Ld r u y) (h2 : v < u + 1) : ¬ InA (An r y) u v := fun h => by
  obtain ⟨k, k1, k2⟩ := h u hu
  have h1 : (0 : ℝ) < k := by linarith
  have h3 : (k : ℝ) < 1 := by linarith
  have h1 : 0 < k := by exact_mod_cast h1
  have h3 : k < 1 := by exact_mod_cast h3
  omega

lemma sep_ne_left (h : SepA r y (An r z) B) : y ≠ z := by
  rintro rfl; obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h; exact ina_self h1 h4 h5
lemma sep_ne_right (h : SepA r y A (An r z)) : y ≠ z := by
  rintro rfl; obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h; exact ina_self h2 (by linarith) h6
end

/-! ## 2. Preimages of rays and of separators -/
section
variable {c : ℂ} {r : ℝ → ℝ → ℂ}

lemma fill_back {z : ℂ} (h : f c z ∈ fill c) : z ∈ fill c := by
  refine (Bornology.isBounded_insert (x := z).2 h).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases n with _ | n
  · exact Or.inl rfl
  · exact Or.inr ⟨n, (Function.iterate_succ_apply _ _ _).symm⟩

lemma fill_iter {z : ℂ} : ∀ n : ℕ, (f c)^[n] z ∈ fill c → z ∈ fill c
  | 0, h => h
  | n + 1, h => fill_back (fill_iter n (by rwa [Function.iterate_succ_apply] at h))

/-- **a preimage of a landing ray lands** -/
lemma half_ld {F : Set ℂ} {g : ℂ → ℝ} (X : Dyn r F (f c) g) {u : ℝ} {w : ℂ} (h : Ld r u w) :
    ∃ y, f c y = w ∧ Ld r (u / 2) y :=
  by
  obtain ⟨s, hs⟩ := Rg.f_surj (c := c) w
  have hc : Continuous fun x : ℝ => r (u / 2) (Real.exp x) :=
    (X.cray (u / 2)).comp_continuous Real.continuous_exp fun x => Real.exp_pos x
  have hfin : ({s, -s} : Set ℂ).Finite := toFinite _
  obtain ⟨y, hy, h1⟩ :=
    RayL.tendsto_of_finite hc hfin fun ε hε =>
      by
      have h2 : Tendsto (fun x : ℝ => f c (r (u / 2) (Real.exp x))) atBot (𝓝 w) :=
        by
        have h3 : Tendsto (fun x : ℝ => 2 * Real.exp x) atBot (𝓝[>] 0) := by
          refine
            tendsto_nhdsWithin_iff.2
              ⟨by simpa using Real.tendsto_exp_atBot.const_mul 2,
                Eventually.of_forall fun x => by
                  have := Real.exp_pos x
                  simp only [mem_Ioi]
                  positivity⟩
        refine (h.comp h3).congr fun x => ?_
        rw [Function.comp, X.step _ _ (Real.exp_pos x)]; congr 1; ring
      filter_upwards [(Metric.tendsto_nhds.1 h2) (ε ^ 2) (by positivity)] with x hx
      by_contra! h3
      have h4 := h3 s (Or.inl rfl)
      have h5 := h3 (-s) (Or.inr rfl)
      set z := r (u / 2) (Real.exp x)
      have h6 : f c z - w = (z - s) * (z - -s) := by rw [← hs]; simp only [f]; ring
      rw [dist_eq_norm, h6, norm_mul] at hx
      nlinarith [mul_le_mul h4 h5 hε.le (norm_nonneg _)]
  refine ⟨y, ?_, ?_⟩
  · rcases hy with rfl | rfl
    exacts [hs, by rw [Rg.f_neg]; exact hs]
  · have h2 : Tendsto (fun t : ℝ => r (u / 2) (Real.exp (Real.log t))) (𝓝[>] 0) (𝓝 y) :=
      h1.comp Real.tendsto_log_nhdsGT_zero
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.exp_log ht]

variable {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ} {a : ZMod p → ℂ}
  {θ : Pt p q → ℝ} (H : NestP c r p q K a θ)
include H

lemma petal_f {i : Pt p q} {z : ℂ} (h : z ∈ K i) : f c z ∈ K (i + 1) := (H.pre i).ge (Or.inl h)

/--
**Two rays at one point `w` outside of the petal `1`, on one side of the ray `1`, have halves that
land at one point.** Otherwise the petal `0` with its two rays would join the sectors at the two
preimages of `w`.
-/
lemma half_pair {u v : ℝ} {w : ℂ} (hw : w ∈ fill c) (hwK : w ∉ K 1) (hu : Ld r u w)
    (hv : Ld r v w) (h1 : u < v) {k : ℤ} (hk : θ 1 + k ∈ Ioo v (u + 1)) :
    ∃ y, f c y = w ∧ y ∈ fill c ∧ Ld r (u / 2) y ∧ Ld r (v / 2) y :=
  by
  obtain ⟨g, X⟩ := H.dyn
  obtain ⟨y, hy, hyu⟩ := half_ld X hu
  obtain ⟨y', hy', hyv⟩ := half_ld X hv
  have hyF : y ∈ fill c := fill_back (hy ▸ hw)
  rcases Rg.f_sq.1 (hy'.trans hy.symm) with rfl | rfl
  · exact ⟨y', hy, hyF, hyu, hyv⟩
  exfalso
  have hy0 : y ∉ K 0 := fun h =>
    hwK
      (by have := petal_f H h; rwa [zero_add, hy] at this)
        -- the two rays at the petal `0`
  obtain ⟨n, hn⟩ := H.dbl 0
  rw [zero_add] at hn
  set α := (θ 1 + k) / 2 with hα
  obtain ⟨e, he, l1, l2⟩ : ∃ e ∈ K 0, Ld r α e ∧ Ld r (α + 1 / 2) (-e) :=
    by
    have h0 := H.land 0
    have h0m := H.mem 0
    rcases Int.even_or_odd (n + k) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have e1 : α = θ 0 + m :=
        by
        have : (n : ℝ) + k = m + m := by exact_mod_cast hm
        rw [hα, hn]; linarith
      have := X.ld_add m h0
      rw [← e1] at this
      exact ⟨_, h0m, this, X.ld_neg this⟩
    · have e1 : α = θ 0 + 1 / 2 + m :=
        by
        have : (n : ℝ) + k = 2 * m + 1 := by exact_mod_cast hm
        rw [hα, hn]; linarith
      have := X.ld_add m (X.ld_neg h0)
      rw [← e1] at this
      exact ⟨_, H.sym _ h0m, this, X.ld_neg this⟩
  have he' : -e ∈ K 0 := H.sym _ he
  have hT : IsPreconnected (ry r e α ∪ K 0 ∪ ry r (-e) (α + 1 / 2)) :=
    ((X.ry_conn l1).union e (Or.inl rfl) he (H.conn 0).isPreconnected).union (-e)
      (Or.inr he') (Or.inl rfl) (X.ry_conn l2)
  have r1 : Ld r (v / 2 + 1 / 2) y := by have := X.ld_neg hyv; rwa [neg_neg] at this
  have r2 : Ld r (u / 2 + 1) y := by simpa using X.ld_add 1 hyu
  have dis : ∀ x, Ld r x y → Disjoint (ry r e α ∪ K 0 ∪ ry r (-e) (α + 1 / 2)) (ry r y x) :=
    fun x hx =>
    ((X.ry_disj (H.sub 0 he) hyF l1 hx fun h => hy0 (h ▸ he)).union_left
          (disjoint_left.2 fun z hz hz' =>
            hy0 (X.mem_K_ry (H.sub 0 hz) hz' ▸ hz))).union_left
      (X.ry_disj (H.sub 0 he') hyF l2 hx fun h => hy0 (h ▸ he'))
  obtain ⟨m, m1, m2⟩ :=
    Rg.arc_of X.toEx RayL.janiszewski hyF r1 r2 (by linarith [hk.1, hk.2]) (by linarith) hT
      (dis _ r1) (dis _ r2) one_pos one_pos (θ₁ := α + 1 / 2) (θ := α)
      ⟨by rw [hα]; linarith [hk.1], by rw [hα]; linarith [hk.2]⟩
      (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
      (Or.inl (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)))
  have h3 : (0 : ℝ) < m := by linarith [hk.1, hk.2]
  have h4 : (m : ℝ) < 1 := by linarith [hk.1, hk.2]
  have h3 : 0 < m := by exact_mod_cast h3
  have h4 : m < 1 := by exact_mod_cast h4
  omega

/-- half of `pull` -/
lemma pull₁ {A B A' B' : Set ℝ} {w : ℂ} {u v : ℝ} (hw : w ∈ fill c) (hwK : w ∉ K 1)
    (hu : Ld r u w) (hv : Ld r v w) (h1 : u < v) (h2 : v < u + 1) (hA' : InA A' u v)
    (hB' : InA B' v (u + 1)) (hA : ∀ x ∈ A, 2 * x ∈ A') (hB : ∀ x ∈ B, 2 * x ∈ B')
    (cA : ∀ y, f c y = w → Coh r A y) (cB : ∀ y, f c y = w → Coh r B y) (nA : A.Nonempty)
        (nB : B.Nonempty) {k : ℤ} (hk : θ 1 + k ∈ Ioo v (u + 1)) : ∃ y, f c y = w ∧ SepA r y A B
        := by
  obtain ⟨g, X⟩ := H.dyn
  obtain ⟨y₁, hy, -, l1, l2⟩ := half_pair H hw hwK hu hv h1 hk
  -- one of the two short arcs contains `A`
  have key : ∀ y u₀ v₀, f c y = w → Ld r u₀ y → Ld r v₀ y → v₀ - u₀ = (v - u) / 2 → (∃ m : ℤ,
      2 * u₀ = u + m) → (∃ x ∈ A, ∃ m : ℤ, x + m ∈ Ioo u₀ v₀) → SepA r y A B := by
    rintro y u₀ v₀ hy h3 h4 h5 ⟨m, hm⟩ ⟨x, hx, n, hn⟩
    refine ⟨u₀, v₀, h3, h4, by linarith, by linarith, (cA y hy u₀ v₀ h3 h4 (by linarith)
        (by linarith)).resolve_right fun h => ?_, (cB y hy u₀ v₀ h3 h4 (by linarith)
        (by linarith)).resolve_left fun h => ?_⟩
    · exact InA.not (A := {x}) (singleton_nonempty _)
        (fun z hz => ⟨n, by rw [mem_singleton_iff.1 hz]; exact
        hn⟩) fun z hz => by rw [mem_singleton_iff.1 hz]; exact h x hx
    · obtain ⟨b, hb⟩ := nB
      obtain ⟨l, l3, l4⟩ := h b hb
      refine InA.not (A := {2 * b}) (singleton_nonempty _) (u := u) (v := v) (fun z hz => ⟨2 * l -
          m, ?_⟩) fun z hz => by rw [mem_singleton_iff.1 hz]; exact hB' _ (hB b hb)
      rw [mem_singleton_iff.1 hz]; push_cast; constructor <;> linarith
  obtain ⟨x, hx⟩ := nA
  obtain ⟨n, n1, n2⟩ := hA' _ (hA x hx)
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨y₁, hy, key y₁ _ _ hy l1 l2 (by ring) ⟨0, by push_cast; ring⟩ ⟨x, hx, m,
      by push_cast at n1 n2; constructor <;> linarith⟩⟩
  · exact ⟨-y₁, by rw [Rg.f_neg]; exact hy, key (-y₁) _ _ (by rw [Rg.f_neg]; exact hy)
      (X.ld_neg l1) (X.ld_neg l2) (by ring) ⟨1, by push_cast; ring⟩ ⟨x, hx, m + 1,
      by push_cast at n1 n2 ⊢; constructor <;> linarith⟩⟩

/--
**A point `w` that separates `A'` from `B'` has a preimage that separates `A` from `B`**, where
`2A ⊆ A'`, `2B ⊆ B'`
-/
theorem pull {A B A' B' : Set ℝ} {w : ℂ} (hw : w ∈ fill c) (hwK : w ∉ K 1)
    (h : SepA r w A' B') (hA : ∀ x ∈ A, 2 * x ∈ A') (hB : ∀ x ∈ B, 2 * x ∈ B')
    (cA : ∀ y, f c y = w → Coh r A y) (cB : ∀ y, f c y = w → Coh r B y) (nA : A.Nonempty)
    (nB : B.Nonempty) : ∃ y, f c y = w ∧ SepA r y A B :=
  by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  have E := H.ex
  have h7 : ¬Ld r (θ 1) w := fun h => hwK (tendsto_nhds_unique (H.land 1) h ▸ H.mem 1)
  rcases coh_one E h7 u v h1 h2 h3 h4 with h | h
  · obtain ⟨k, k1, k2⟩ := h _ rfl
    have h8 : Ld r (u + 1) w := by simpa using E.ld_add 1 h1
    obtain ⟨y, y1, y2⟩ :=
      pull₁ H hw hwK h2 h8 h4 (by linarith) h6 (by simpa using h5.shift 1) hB hA cB cA nB nA
        (k := k + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    exact ⟨y, y1, y2.symm fun θ n y => E.ld_add n⟩
  · obtain ⟨k, hk⟩ := h _ rfl
    exact pull₁ H hw hwK h1 h2 h3 h4 h5 h6 hA hB cA cB nA nB hk
end

/-! ## 3. Growth -/
section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- `z` faces the flower `j` -/
def Adj (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ) (z : ℂ) (j : ZMod p) :
    Prop :=
  ∃ x l, Ld r x z ∧ fl l = j ∧ ∃ n : ℤ, Nb (Th r a Z) x (θ l + n)

variable (N : Nest c r p q K a θ Z)
include N

/-- **no other center separates `z` from a flower that it faces** -/
lemma adj_no {z z' : ℂ} {j : ZMod p} (h : Adj r a θ Z z j) (hz' : z' ∈ Z) :
    ¬SepA r z' (An r z) (An r (a j)) := fun h1 =>
  by
  obtain ⟨x, l, hx, rfl, n, hn⟩ := h
  obtain ⟨s, h2, h3⟩ :=
    sep_btw N.ex h1 (s := x) (t := θ l + n) hx (N.ex.ld_add n (N.land l))
  exact hn s (Or.inr ⟨z', hz', h2⟩) h3

lemma z_iter {z : ℂ} (h : z ∈ Z) (n : ℕ) : (f c)^[n] z ∈ Z := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact N.z_map ih

/-- a point on the way to a center is in no petal -/
lemma off_petal {z : ℂ} : ∀ (n : ℕ), (f c)^[n] z ∈ Z → ∀ i, z ∉ K i
  | 0, h, i => N.z_off z h i
  | n + 1, h, i => fun hi =>
    off_petal n (z := f c z) (by rwa [Function.iterate_succ_apply] at h) _
      (petal_f N.toNestP hi)

lemma cusp_iter (j : ZMod p) (n : ℕ) : (f c)^[n] (a j) = a (j + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, N.cyc]; congr 1; push_cast; ring

/-- **Going back along two orbits of sets of angles.** `m`: number of steps to a center -/
lemma back {A B : ℕ → Set ℝ} (hA : ∀ i, ∀ x ∈ A i, 2 * x ∈ A (i + 1))
    (hB : ∀ i, ∀ x ∈ B i, 2 * x ∈ B (i + 1)) (nA : ∀ i, (A i).Nonempty)
    (nB : ∀ i, (B i).Nonempty) (m : ℕ) :
    ∀ (k : ℕ) (w : ℂ),
      (f c)^[m] w ∈ Z →
        SepA r w (A k) (B k) →
          (∀ i < k,
              ∀ y,
                (f c)^[k - i] y = w →
                  SepA r (f c y) (A (i + 1)) (B (i + 1)) → Coh r (A i) y ∧ Coh r (B i) y) →
            ∃ y, (f c)^[k] y = w ∧ SepA r y (A 0) (B 0)
  | 0, w, _, h, _ => ⟨w, rfl, h⟩
  | k + 1, w, hw, h, hc =>
    by
    obtain ⟨y, y1, y2⟩ :=
      pull N.toNestP (fill_iter m (N.z_sub hw)) (off_petal N m hw 1) h (hA k) (hB k)
        (fun y hy =>
          (hc k (by omega) y (by rw [Nat.add_sub_cancel_left]; exact hy)
              (by rw [hy]; exact h)).1)
        (fun y hy =>
          (hc k (by omega) y (by rw [Nat.add_sub_cancel_left]; exact hy)
              (by rw [hy]; exact h)).2)
        (nA k) (nB k)
    obtain ⟨u, u1, u2⟩ :=
      back hA hB nA nB (m + 1) k y (by rw [Function.iterate_succ_apply, y1]; exact hw) y2
        fun i hi v hv hv' =>
        hc i (by omega) v
          (by
            rw [show k + 1 - i = (k - i) + 1 by omega, Function.iterate_succ_apply', hv,
              y1])
          hv'
    exact ⟨u, by rw [Function.iterate_succ_apply', u1, y1], u2⟩

/-- **one period back** -/
lemma back_p {z y : ℂ} {j : ZMod p} {m : ℕ} (hz : z ∈ Z) (hx : (An r z).Nonempty)
    (hp : (f c)^[p] z = z) (hy : (f c)^[m] y ∈ Z) (h : SepA r y (An r z) (An r (a j))) :
    ∃ y', (f c)^[p] y' = y ∧ SepA r y' (An r z) (An r (a j)) :=
  by
  obtain ⟨g, X⟩ := N.dyn
  obtain ⟨x, hx⟩ := hx
  obtain ⟨l, hl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
  have aF : ∀ j, a j ∈ fill c := fun j =>
    by
    obtain ⟨i, rfl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
    exact N.sub i (N.mem i)
  obtain ⟨y', h1, h2⟩ :=
    back N (A := fun i => An r ((f c)^[i] z)) (B := fun i => An r ((f c)^[i] (a j)))
      (fun i x hx => by rw [Function.iterate_succ_apply']; exact X.ld_step hx)
      (fun i x hx => by rw [Function.iterate_succ_apply']; exact X.ld_step hx)
      (fun i => ⟨_, X.ld_iter hx i⟩) (fun i => ⟨_, X.ld_iter (hl ▸ N.land l) i⟩) m p y hy
      (by simp only [hp, cusp_iter N, ZMod.natCast_self, add_zero]; exact h)
      fun i hi v hv hv' =>
      by
      have hvF : v ∈ fill c :=
        fill_iter (p - i) (by rw [hv]; exact fill_iter m (N.z_sub hy))
      simp only [Function.iterate_succ_apply'] at hv'
      exact
        ⟨coh_an X (X.mem_iter (N.z_sub hz) i) hvF fun e => sep_ne_left hv' (by rw [e]),
          coh_an X (by rw [cusp_iter N]; exact aF _) hvF fun e =>
            sep_ne_right hv' (by rw [e])⟩
  exact ⟨y', h1, h2⟩

/-- the angles that land at centers after `n` steps are discrete -/
lemma ang_fin (n : ℕ) (A B : ℝ) : {x | (∃ w ∈ Z, Ld r (2 ^ n * x) w) ∧ x ∈ Icc A B}.Finite := by
  refine ((Ga.th_fin N (2 ^ n * A) (2 ^ n * B)).image fun x => x / 2 ^ n).subset ?_
  rintro x ⟨⟨w, h1, h2⟩, h3, h4⟩
  exact ⟨2 ^ n * x, ⟨Or.inr ⟨w, h1, h2⟩, by gcongr, by gcongr⟩, by field_simp⟩

/-- **the first separator** -/
lemma first {z : ℂ} {j : ZMod p} {n : ℕ} (hz : z ∈ Z) (hj : Adj r a θ Z z j) (h0 : 0 < n)
    (hn : n < p) (hf : (f c)^[n] z = z) (hr : ∀ x, Ld r x z → ∃ m : ℤ, 2 ^ n * x = x + m) :
    ∃ y, y ≠ z ∧ (f c)^[n] y ∈ Z ∧ SepA r y (An r z) (An r (a j)) :=
  by
  obtain ⟨g, X⟩ := N.dyn
  have hj' := hj
  obtain ⟨x, l, hx, rfl, i, hi⟩ := hj
  set y₀ := θ l + i with hy₀
  have hy : Ld r y₀ (a (fl l)) := X.ld_add i (N.land l)
  have aF : a (fl l) ∈ fill c := N.sub l (N.mem l)
  have hza : z ≠ a (fl l) := fun e => N.z_off z hz l (e ▸ N.mem l)
  have hxy : x ≠ y₀ := fun e =>
    hza
      (tendsto_nhds_unique hx (e ▸ hy))
        -- a center between the flowers `j`, `j + n`
  obtain ⟨w, hw, u, v, w1, w2, w3, w4, w5, w6⟩ :
    ∃ w ∈ Z, SepA r w (An r (a (fl l))) (An r (a (fl l + n))) :=
    by
    obtain ⟨l', hl'⟩ : ∃ l' : Pt p q, fl l' = fl l + n := Ga.fl_surj _
    have h1 : ((n : ℕ) : ZMod p) ≠ 0 := fun h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd h0 h) (not_le.2 hn)
    exact N.sepF _ _ fun h => h1 (by simpa using h.symm)
  have P : (0 : ℝ) < 2 ^ n := by
    positivity
      -- the angle `ζ`
  obtain ⟨τ, t0, t1, tE⟩ :
    ∃ τ : ℝ,
      0 < τ ∧
        2 ^ n * τ < 1 ∧
          ∀ s, (∃ w ∈ Z, Ld r (2 ^ n * s) w) → s ∈ uIcc x (x + τ * (y₀ - x)) → s = x :=
    by
    have h1 :
      ({s | (∃ w ∈ Z, Ld r (2 ^ n * s) w) ∧ s ∈ Icc (x - 1) (x + 1)} \ { x }).Finite :=
      (ang_fin N n _ _).sdiff
    obtain ⟨ε, hε, h2⟩ :=
      Metric.mem_nhds_iff.1 (h1.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl : x ∈ _))
    have hd : 0 < |y₀ - x| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hxy))
    obtain ⟨τ, t0, t1⟩ : ∃ τ, 0 < τ ∧ τ < min (1 / 2 ^ n) (min ε 1 / |y₀ - x|) :=
      exists_between (by positivity)
    obtain ⟨t1, t2⟩ := lt_min_iff.1 t1
    rw [lt_div_iff₀ hd] at t2
    refine ⟨τ, t0, by rwa [lt_div_iff₀ P, mul_comm] at t1, fun s hs hs' => ?_⟩
    have h3 := abs_sub_left_of_mem_uIcc hs'
    rw [add_sub_cancel_left, abs_mul, abs_of_pos t0] at h3
    have h4 : |s - x| < min ε 1 := h3.trans_lt t2
    obtain ⟨h5, h6⟩ := lt_min_iff.1 h4
    by_contra h7
    exact
      h2 (by rwa [mem_ball, Real.dist_eq])
        ⟨⟨hs, by obtain ⟨h8, h9⟩ := abs_lt.1 h6; constructor <;> linarith⟩, h7⟩
  set ζ := x + τ * (y₀ - x) with hζ
  have hζx : ζ ≠ x := fun h =>
    by
    have : τ * (y₀ - x) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    exacts [t0.ne' h, hxy (by linarith)]
  have hζE : ∀ w' ∈ Z, ¬Ld r (2 ^ n * ζ) w' := fun w' h1 h2 =>
    hζx
      (tE ζ ⟨w', h1, h2⟩ right_mem_uIcc)
        -- between `x` and `y₀` there is nothing
  have conv :
    ∀ σ u' v' : ℝ,
      0 < σ →
        σ < 1 →
          u' ∉ Ioo (min x y₀) (max x y₀) →
            v' ∉ Ioo (min x y₀) (max x y₀) →
              y₀ ∈ Ioo u' v' → x + σ * (y₀ - x) ∈ Ioo u' v' :=
    by
    rintro σ u' v' s0 s1 h1 h2 ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at h1
      have h5 : u' ≤ x := by by_contra! h5; exact h1 ⟨h5, h3⟩
      constructor <;> nlinarith
    · rw [min_eq_right h.le, max_eq_left h.le] at h2
      have h5 : x ≤ v' := by by_contra! h5; exact h2 ⟨h4, h5⟩
      constructor <;> nlinarith
  obtain ⟨m, hm⟩ := hr x hx
  obtain ⟨k, k1, k2⟩ := w5 _ hy
  have hs : SepA r w {2 ^ n * ζ} (An r (a (fl l + n))) :=
    ⟨u, v, w1, w2, w3, w4, fun s hs =>
      ⟨k - m,
        by
        have h1 :=
          conv (2 ^ n * τ) (u + ((-k : ℤ) : ℝ)) (v + ((-k : ℤ) : ℝ)) (by positivity) t1
            (hi _ (Or.inr ⟨w, hw, X.ld_add _ w1⟩)) (hi _ (Or.inr ⟨w, hw, X.ld_add _ w2⟩))
            (by push_cast; constructor <;> linarith)
        push_cast at h1 ⊢
        rw [mem_singleton_iff.1 hs,
          show 2 ^ n * ζ + (k - m) = x + 2 ^ n * τ * (y₀ - x) + k by rw [hζ, mul_add, hm]; ring]
        constructor <;> linarith [h1.1, h1.2]⟩,
      w6⟩
  obtain ⟨y, y1, y2⟩ :=
    back N (A := fun i => {2 ^ i * ζ}) (B := fun i => An r ((f c)^[i] (a (fl l))))
      (fun i x hx => by rw [mem_singleton_iff] at hx ⊢; rw [hx]; ring)
      (fun i x hx => by rw [Function.iterate_succ_apply']; exact X.ld_step hx)
      (fun i => singleton_nonempty _) (fun i => ⟨_, X.ld_iter (N.land l) i⟩) 0 n w hw
      (by simp only [cusp_iter N]; exact hs) fun i hi v hv hv' =>
      by
      have hvF : v ∈ fill c := fill_iter (n - i) (by rw [hv]; exact N.z_sub hw)
      simp only [Function.iterate_succ_apply'] at hv'
      refine
        ⟨coh_one X.toEx fun h => hζE w hw ?_,
          coh_an X (X.mem_iter aF i) hvF fun e => sep_ne_right hv' (by rw [e])⟩
      have := X.ld_iter h (n - i)
      rwa [hv, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le] at this
  have hyz : y ≠ z := by
    rintro rfl
    obtain ⟨s, s1, s2, s3⟩ := sep_btw X.toEx y2 (s := 2 ^ 0 * ζ) (t := y₀) rfl hy
    refine hi s (Or.inr ⟨y, hz, s1⟩) ?_
    have t2 : τ < 1 :=
      lt_of_le_of_lt (le_mul_of_one_le_left t0.le (one_le_pow₀ one_le_two)) t1
    rw [pow_zero, one_mul] at s2 s3
    rcases lt_or_gt_of_ne hxy with h | h
    · have h1 : x < ζ := by rw [hζ]; nlinarith
      have h2 : ζ < y₀ := by rw [hζ]; nlinarith
      rw [min_eq_left h2.le] at s2; rw [max_eq_right h2.le] at s3;
      rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨h1.trans s2, s3⟩
    · have h1 : ζ < x := by rw [hζ]; nlinarith
      have h2 : y₀ < ζ := by rw [hζ]; nlinarith
      rw [min_eq_right h2.le] at s2; rw [max_eq_left h2.le] at s3;
      rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨s2, s3.trans h1⟩
  have hyF : y ∈ fill c := fill_iter n (by rw [y1]; exact N.z_sub hw)
  refine ⟨y, hyz, by rw [y1]; exact hw, ?_⟩
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := y2
  refine
    ⟨u, v, h1, h2, h3, h4,
      (coh_an X (N.z_sub hz) hyF hyz.symm u v h1 h2 h3 h4).resolve_right fun h => ?_, h6⟩
  obtain ⟨k', k3, k4⟩ := h x hx
  obtain ⟨k'', k5, k6⟩ := h5 _ rfl
  rw [pow_zero, one_mul] at k5 k6
  have key : ∀ s, Ld r s y → s - k'' ∈ uIcc x ζ → s - k'' = x := fun s hs h =>
    tE _ ⟨w, hw, by
        have := X.ld_iter (X.ld_add (-k'') hs) n
        rw [y1] at this
        simpa [sub_eq_add_neg] using this⟩
      h
  have h7 : u ≤ x + k'' ∧ x + k'' ≤ v :=
    by
    rcases le_total x ζ with h | h
    · refine ⟨?_, by linarith⟩
      by_contra! h7
      have := key u h1 (by rw [uIcc_of_le h]; constructor <;> linarith)
      linarith
    · refine ⟨by linarith, ?_⟩
      by_contra! h7
      have := key v h2 (by rw [uIcc_of_ge h]; constructor <;> linarith)
      linarith
  have h8 : (k'' : ℝ) < k' := by linarith [h7.2]
  have h9 : (k' : ℝ) < k'' + 1 := by linarith [h7.1]
  have h8 : k'' < k' := by exact_mod_cast h8
  have h9 : k' < k'' + 1 := by exact_mod_cast h9
  omega

/-- **Growth** (`AL-proof.md`, 3.5(a)) -/
theorem growth {z : ℂ} {j : ZMod p} (hz : z ∈ Z) (hj : Adj r a θ Z z j)
    (h :
      ∃ n,
        0 < n ∧
          n < p ∧ n ∣ p ∧ (f c)^[n] z = z ∧ ∀ x, Ld r x z → ∃ m : ℤ, 2 ^ n * x = x + m)
    (m : ℕ) :
    ∃ Y : Finset ℂ,
      Y.card = m ∧ ∀ y ∈ Y, y ≠ z ∧ (f c)^[m * p] y ∈ Z ∧ SepA r y (An r z) (An r (a j)) :=
  by
  classical
  obtain ⟨n, h0, hn, ⟨e, he⟩, hf, hr⟩ := h
  have hp : (f c)^[p] z = z := by rw [he, Function.iterate_mul]; exact Function.iterate_fixed hf e
  obtain ⟨y₀, y1, y2, y3⟩ := first N hz hj h0 hn hf hr
  have y4 : (f c)^[p] y₀ ∈ Z := by
    rw [← Nat.sub_add_cancel hn.le, Function.iterate_add_apply]; exact z_iter N y2 _
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨Y, hY, h1⟩ := ih
    have h2 : ∀ y ∈ Y, ∃ y', (f c)^[p] y' = y ∧ SepA r y' (An r z) (An r (a j)) :=
      fun y hy =>
      back_p N hz (by obtain ⟨x, _, hx, _⟩ := hj; exact ⟨x, hx⟩) hp (h1 y hy).2.1
        (h1 y hy).2.2
    choose! φ h3 h4 using h2
    have hinj : InjOn φ Y := fun y hy y' hy' e => by rw [← h3 y hy, ← h3 y' hy', e]
    have hno : y₀ ∉ Y.image φ := fun h =>
      by
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      have h5 := h3 y hy
      rw [e] at h5
      exact adj_no N hj (h5 ▸ y4) (h1 y hy).2.2
    refine
      ⟨insert y₀ (Y.image φ), by
        rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injOn hinj, hY],
        fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨y1, by rw [Nat.succ_mul, Function.iterate_add_apply]; exact z_iter N y4 _, y3⟩
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact
        ⟨sep_ne_left (h4 y' hy'), by
          rw [Nat.succ_mul, Function.iterate_add_apply, h3 y' hy']; exact (h1 y' hy').2.1,
          h4 y' hy'⟩
end
end MLC.Gr
