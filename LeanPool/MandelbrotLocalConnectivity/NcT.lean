/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcL

/-!
# The squeeze: from stars to one arc

`notes-review/AL-blueprint-C.md`; `AL-proof.md`, 8.2, 9 and 10.1. The interface to the star
metrics is `Met`.

* `Strs`: the inner stars `I` of a nest. `SP`, `At`: star points of an arc at time `t`; a piece of
  a curve in the star `y`, with image arc `A a`.
* `Met`: the star metrics (package B7), with one measurable length `L` for each choice of weights.
* `outer_le` (8.2), `one_le` (9.2), `exc_le` (10.1).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof

/-! ## 1. Measures of sets of leaves -/
section
variable {m : ℕ} {X : Fin m → ℝ}

/-- `lm` of any set, measurable or not -/
lemma lm_out (E : Set (Fin m × ℝ)) : lm X E = ∑ a, volume (Prod.mk a ⁻¹' E ∩ Ioo 0 (X a)) :=
  by
  rw [lm, FunLike.coe_sum, Finset.sum_apply]
  exact
    Finset.sum_congr rfl fun a _ => by
      rw [(measurableEmbedding_prodMk_left a).map_apply,
        Measure.restrict_apply' measurableSet_Ioo]

/-- without the exceptional set -/
lemma lm_diff {E Ex : Set (Fin m × ℝ)} {κ : ℝ≥0∞} (h : lm X Ex ≤ κ) :
    lm X E ≤ lm X (E \ Ex) + κ :=
  (measure_mono fun ℓ hℓ => by by_cases h : ℓ ∈ Ex; exacts [.inr h, .inl ⟨hℓ, h⟩] :
        lm X E ≤ lm X (E \ Ex ∪ Ex)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl h))

/-- **(LA)**, for a measurable length -/
theorem la_lin {μ : Measure (Fin m × ℝ)} {L : Fin m × ℝ → ℝ≥0∞} (hL : Measurable L)
    {S : ℝ≥0∞} (hS : ∫⁻ ℓ, L ℓ ^ 2 ∂μ ≤ S) {θ : ℝ≥0∞} {E₁ E₂ : Set (Fin m × ℝ)}
    (h₁ : ∀ ℓ ∈ E₁, 1 ≤ L ℓ) (h₂ : ∀ ℓ ∈ E₂, 1 + θ ≤ L ℓ) : μ E₁ + 2 * θ * μ E₂ ≤ S :=
  by
  have m1 : MeasurableSet {ℓ | 1 ≤ L ℓ} := measurableSet_le measurable_const hL
  have m2 : MeasurableSet {ℓ | 1 + θ ≤ L ℓ} := measurableSet_le measurable_const hL
  refine le_trans ?_ hS
  calc
    μ E₁ + 2 * θ * μ E₂ ≤ μ {ℓ | 1 ≤ L ℓ} + 2 * θ * μ {ℓ | 1 + θ ≤ L ℓ} :=
      add_le_add (measure_mono h₁) (mul_le_mul' le_rfl (measure_mono h₂))
    _ =
        ∫⁻ ℓ,
          ({ℓ | 1 ≤ L ℓ}.indicator 1 ℓ +
            {ℓ | 1 + θ ≤ L ℓ}.indicator (fun _ => 2 * θ) ℓ) ∂μ :=
      by
      rw [lintegral_add_left (measurable_one.indicator m1), lintegral_indicator_one m1,
        lintegral_indicator_const m2]
    _ ≤ _ :=
      lintegral_mono fun ℓ => by
        by_cases h1 : 1 ≤ L ℓ
        · by_cases h2 : 1 + θ ≤ L ℓ
          · simp only [indicator_of_mem (show ℓ ∈ {ℓ | 1 ≤ L ℓ} from h1),
              indicator_of_mem (show ℓ ∈ {ℓ | 1 + θ ≤ L ℓ} from h2), Pi.one_apply]
            calc
              1 + 2 * θ ≤ (1 + θ) ^ 2 := by
                rw [show (1 + θ) ^ 2 = 1 + 2 * θ + θ ^ 2 by ring]; exact le_self_add
              _ ≤ _ := pow_le_pow_left' h2 2
          · simp only [indicator_of_mem (show ℓ ∈ {ℓ | 1 ≤ L ℓ} from h1),
              indicator_of_notMem (show ℓ ∉ {ℓ | 1 + θ ≤ L ℓ} from h2), Pi.one_apply,
              add_zero]
            exact one_le_pow₀ h1
        · have h2 : ¬1 + θ ≤ L ℓ := fun h => h1 (le_self_add.trans h)
          simp only [indicator_of_notMem (show ℓ ∉ {ℓ | 1 ≤ L ℓ} from h1),
            indicator_of_notMem (show ℓ ∉ {ℓ | 1 + θ ≤ L ℓ} from h2), add_zero]
          exact zero_le
end

/-! ## 2. The interface -/
section
variable {p q : ℕ} [NeZero p] [NeZero q]

/--
the flowers `i, i', j, j'` lie in this order around `z`, in different sectors: the pairs `i, j`
and `i', j'` are linked at `z`
-/
def Lnk (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (z : ℂ) (i j i' j' : ZMod p) : Prop :=
  ∃ u₁ u₂ u₃ u₄,
    Ld r u₁ z ∧
      Ld r u₂ z ∧
        Ld r u₃ z ∧
          Ld r u₄ z ∧
            u₁ < u₂ ∧
              u₂ < u₃ ∧
                u₃ < u₄ ∧
                  u₄ < u₁ + 1 ∧
                    InA (An r (a i)) u₁ u₂ ∧
                      InA (An r (a i')) u₂ u₃ ∧
                        InA (An r (a j)) u₃ u₄ ∧ InA (An r (a j')) u₄ (u₁ + 1)

/--
**The inner stars** `I`: each has `q₁` flowers, they divide the flowers among themselves, and
`f^t₀` turns each of them by one position. `AL-proof.md`, 9.1 and (S2, inner).
-/
structure Strs (c : ℂ) (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z I : Set ℂ)
    (b q₁ t₀ : ℕ) : Prop where
  one : 1 ≤ q₁
  le : q₁ ≤ b
  sub : I ⊆ Z
  out : ∀ z ∈ Z, z ∉ I → Outer c r p z
  deg : ∀ z ∈ Z, {j | Gr.Adj r a θ Z z j}.ncard ≤ b
  uni : ∀ j, ∃! z, z ∈ I ∧ Gr.Adj r a θ Z z j
  num : ∀ z ∈ I, {j | Gr.Adj r a θ Z z j}.ncard = q₁
  t_le : t₀ ≤ p
  fix : ∀ z ∈ I, (f c)^[t₀] z = z ∧ (f c)^[p] z = z
  sep :
    ∀ z ∈ I,
      ∀ j,
        Gr.Adj r a θ Z z j →
          ∀ (w : ℂ) (s : ℕ), (f c)^[s] w ∈ Z → w ≠ z → ¬SepA r w (An r z) (An r (a j))
  turn :
    ∀ z ∈ I,
      ∀ i j,
        Gr.Adj r a θ Z z i →
          Gr.Adj r a θ Z z j →
            i ≠ j → j = i + t₀ ∨ i = j + t₀ ∨ Lnk r a z i j (i + t₀) (j + t₀)

variable {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {m : ℕ}

/--
`y` is a star point of time `t` over the center of the arc `A a`, which joins two flowers. (`F =
𝐟^t : U' → U`; the diagram may contain loops at one flower, they have no good leaves)
-/
def SP (r : ℝ → ℝ → ℂ) (Z U' : Set ℂ) (Θ F : ℂ → ℂ) (A : Fin m → CanonProof.Arc P h) (y : ℂ)
    (a : Fin m) : Prop :=
  (A a).e ≠ (A a).f ∧ y ∈ U' ∧ Θ (F y) ∈ Z ∧ ∃ κ, StarPath r Z Θ (A a) (Θ (F y)) κ

/-- `(u, v)` is a piece of `γ` in the star `y`, with image arc `A a` -/
def At (r : ℝ → ℝ → ℂ) (Z U' : Set ℂ) (C : ZMod p → Set ℂ) (Θ F : ℂ → ℂ)
    (A : Fin m → CanonProof.Arc P h) (hp : ∀ e, 0 < h e) (γ : ℝ → ℂ) (w : ℝ × ℝ) (y : ℂ)
    (a : Fin m) : Prop :=
  PcF F C γ w.1 w.2 ∧
    Θ (F y) ∈ Z ∧
      ∃ e : CanonProof.Arc P h, e.e ≠ e.f ∧ AtStar r Z U' Θ F γ w.1 w.2 e y ∧ e.Rel hp (A a)

/--
**The star metrics at one time** (package B7; `AL-proof.md`, 8.1). `G` are the good leaves, `γ ℓ`
is the lift of `ℓ` to `U'`. Outside of a set of leaves of mass `κ`: the arc of each piece in a
star is one of the arcs `A a`; and for each finite set
`S` of star points with arcs, and weights `w`, there is a measurable function `L`, `∫ L² ≤ ∑ w²
X`, that is at least the sum of the weights of the pieces.
-/
def Met (r : ℝ → ℝ → ℂ) (Z U' : Set ℂ) (C : ZMod p → Set ℂ) (Θ F : ℂ → ℂ)
    (A : Fin m → CanonProof.Arc P h) (hp : ∀ e, 0 < h e) (X : Fin m → ℝ)
    (G : Set (Fin m × ℝ)) (γ : Fin m × ℝ → ℝ → ℂ) (κ : ℝ≥0∞) : Prop :=
  ∃ Ex : Set (Fin m × ℝ),
    lm X Ex ≤ κ ∧
      (∀ ℓ ∈ G,
          ℓ ∉ Ex →
            ∀ (w : ℝ × ℝ) (y : ℂ),
              PcF F C (γ ℓ) w.1 w.2 →
                Θ (F y) ∈ Z →
                  ∀ e : CanonProof.Arc P h,
                    e.e ≠ e.f →
                      AtStar r Z U' Θ F (γ ℓ) w.1 w.2 e y →
                        ∃ a, At r Z U' C Θ F A hp (γ ℓ) w y a) ∧
        ∀ S : Finset (ℂ × Fin m),
          (∀ k ∈ S, SP r Z U' Θ F A k.1 k.2) →
            ∀ w : ℂ × Fin m → ℝ≥0∞,
              ∃ L : Fin m × ℝ → ℝ≥0∞,
                Measurable L ∧
                  ∫⁻ ℓ, L ℓ ^ 2 ∂(lm X) ≤ ∑ k ∈ S, w k ^ 2 * ENNReal.ofReal (X k.2) ∧
                    ∀ ℓ ∈ G,
                      ℓ ∉ Ex →
                        ∀ (J : Finset (ℝ × ℝ)) (k : ℝ × ℝ → ℂ × Fin m),
                          (∀ j ∈ J,
                              k j ∈ S ∧ At r Z U' C Θ F A hp (γ ℓ) j (k j).1 (k j).2) →
                            ∑ j ∈ J, w (k j) ≤ L ℓ
end

/-! ## 3. The three estimates -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z I : Set ℂ} {U U' : Set ℂ} {C : ZMod p → Set ℂ}
  {Θ Θ' F : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ} {m : ℕ}
  {A : Fin m → CanonProof.Arc P h} {X : Fin m → ℝ} {G : Set (Fin m × ℝ)}
  {γ : Fin m × ℝ → ℝ → ℂ} {κ : ℝ≥0∞} {b q₁ t₀ : ℕ}

omit [NeZero p] [NeZero q] in
/-- a piece in the star `y` with arc `A a`: then `y` is a star point of this arc -/
lemma At.sp {w : ℝ × ℝ} {g : ℝ → ℂ}
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) {y : ℂ} {b : Fin m}
    (H : At r Z U' C Θ F A (fun j => (hA j).pos) g w y b) : SP r Z U' Θ F A y b :=
  by
  obtain ⟨-, h1, e, h0, h2, h3⟩ := H
  rcases h3 with h3 | h3
  · obtain ⟨g', κ, χ, -, -, -, -, X, hχ, -, e2⟩ := h2.eqv hA h3
    exact ⟨by rw [← h3.1, ← h3.2.1]; exact h0, e2 ▸ hχ.2.1 (X.maps half_mem), h1, κ, X⟩
  · obtain ⟨g', κ, χ, -, -, -, -, X, hχ, -, e2⟩ := h2.eqv hA h3
    exact ⟨by
      have e3 := h3.1
      have e4 := h3.2.1
      exact fun e5 => h0 (e3.trans (e5.symm.trans e4.symm)),
        e2 ▸ hχ.2.1 (X.maps half_mem), h1, _, X.rev fun j => (hA j).pos⟩

variable (N : Nest c r p q K a θ Z)
include N

/-- the arcs of a star have at most half of the weight at its flowers -/
theorem star_le (M : Mrk K U C Θ)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j))
    (X0 : ∀ a, 0 ≤ X a) {k : ℝ}
    (hk : ∀ j, (∑ a with (A a).e = j, X a) + ∑ a with (A a).f = j, X a ≤ 2 * k)
    {z : ℂ} (hz : z ∈ Z) {S : Finset (Fin m)}
    (hS : ∀ a ∈ S, (A a).e ≠ (A a).f ∧ ∃ κ, StarPath r Z Θ (A a) z κ) :
    ∑ a ∈ S, X a ≤ {j | Gr.Adj r a θ Z z j}.ncard * k := by
  classical
  set B : Finset (ZMod p) := Finset.univ.filter fun j => Gr.Adj r a θ Z z j with
    hB
  have hc : {j | Gr.Adj r a θ Z z j}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [hB]
  have h1 : ∀ a ∈ S, (A a).e ∈ B ∧ (A a).f ∈ B := fun a ha =>
    by
    obtain ⟨hne, κ, H⟩ := hS a ha
    have := adj_of_star N M hA hz H hne
    exact
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2⟩⟩
  have h2 :
    ∀ g : Fin m → ZMod p,
      (∀ a ∈ S, g a ∈ B) → ∑ a ∈ S, X a ≤ ∑ j ∈ B, ∑ a with g a = j, X a :=
    fun g hg => by
    rw [← Finset.sum_fiberwise_of_maps_to hg]
    exact
      Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun a _ _ =>
          X0 a
  have h3 := h2 (fun a => (A a).e) fun a ha => (h1 a ha).1
  have h4 := h2 (fun a => (A a).f) fun a ha => (h1 a ha).2
  have h5 :
    ∑ j ∈ B, ((∑ a with (A a).e = j, X a) + ∑ a with (A a).f = j, X a) ≤
      B.card * (2 * k) :=
    by rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun j _ => hk j
  rw [Finset.sum_add_distrib] at h5
  rw [hc]; linarith

/-- the arcs of the star over the star point `y` -/
theorem sp_le (M : Mrk K U C Θ)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (X0 : ∀ a, 0 ≤ X a)
    {k : ℝ} (hk0 : 0 ≤ k)
    (hk : ∀ j, (∑ a with (A a).e = j, X a) + ∑ a with (A a).f = j, X a ≤ 2 * k)
    (hd : ∀ z ∈ Z, {j | Gr.Adj r a θ Z z j}.ncard ≤ b) {y : ℂ} {S : Finset (Fin m)}
    (hS : ∀ a ∈ S, SP r Z U' Θ F A y a) :
    ∑ a ∈ S, ENNReal.ofReal (X a) ≤ ENNReal.ofReal (b * k) :=
  by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, h0⟩
  · simp
  · have hz := (hS a₀ h0).2.2.1
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => X0 a]
    exact
      ENNReal.ofReal_le_ofReal
        ((star_le N M hA X0 hk hz fun a ha => ⟨(hS a ha).1, (hS a ha).2.2.2⟩).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hd _ hz) hk0))
omit N

omit [NeZero p] in
/-- the last clause of `Met` for a family of different pieces -/
lemma sum_fam {ι : Type*} {hp : ∀ e, 0 < h e} {S : Finset (ℂ × Fin m)}
    {w : ℂ × Fin m → ℝ≥0∞} {g : ℝ → ℂ} {l : ℝ≥0∞}
    (H :
      ∀ (J : Finset (ℝ × ℝ)) (k : ℝ × ℝ → ℂ × Fin m),
        (∀ j ∈ J, k j ∈ S ∧ At r Z U' C Θ F A hp g j (k j).1 (k j).2) →
          ∑ j ∈ J, w (k j) ≤ l)
    (Y : Finset ι) (pc : ι → ℝ × ℝ) (k : ι → ℂ × Fin m) (hi : InjOn pc Y)
    (h : ∀ i ∈ Y, k i ∈ S ∧ At r Z U' C Θ F A hp g (pc i) (k i).1 (k i).2) :
    ∑ i ∈ Y, w (k i) ≤ l := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨i₀, h0⟩
  · simp
  have : Nonempty ι := ⟨i₀⟩
  have e : ∀ i ∈ Y, invFunOn pc Y (pc i) = i := fun i hi' => hi.leftInvOn_invFunOn hi'
  have h1 :=
    H (Y.image pc) (fun j => k (invFunOn pc Y j)) fun j hj =>
      by
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hj
      rw [e i hi']; exact h i hi'
  rw [Finset.sum_image hi] at h1
  exact (Finset.sum_congr rfl fun i hi' => by rw [e i hi']).trans_le h1

omit [NeZero p] in
/-- two different pieces -/
lemma sum_two {hp : ∀ e, 0 < h e} {S : Finset (ℂ × Fin m)} {w : ℂ × Fin m → ℝ≥0∞}
    {g : ℝ → ℂ} {l : ℝ≥0∞}
    (H :
      ∀ (J : Finset (ℝ × ℝ)) (k : ℝ × ℝ → ℂ × Fin m),
        (∀ j ∈ J, k j ∈ S ∧ At r Z U' C Θ F A hp g j (k j).1 (k j).2) →
          ∑ j ∈ J, w (k j) ≤ l)
    {v v' : ℝ × ℝ} {k k' : ℂ × Fin m} (hv : v ≠ v')
    (h1 : k ∈ S ∧ At r Z U' C Θ F A hp g v k.1 k.2)
    (h2 : k' ∈ S ∧ At r Z U' C Θ F A hp g v' k'.1 k'.2) : w k + w k' ≤ l :=
  by
  have h3 :=
    H { v, v' } (fun j => if j = v then k else k') fun j hj =>
      by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [ite_eq_left rfl]; exact h1
      · rw [Finset.mem_singleton.1 hj, ite_eq_right hv.symm]; exact h2
  rwa [Finset.sum_pair hv, ite_eq_left rfl, ite_eq_right hv.symm] at h3

omit [NeZero p] in
open Classical in
/-- the area for `n + 1` star points of equal weight -/
lemma area_out {Y : Finset ℂ} {n : ℕ} (hY : Y.card ≤ n + 1) {B : ℝ}
    (hB :
      ∀ y ∈ Y,
        ∀ S : Finset (Fin m),
          (∀ a ∈ S, SP r Z U' Θ F A y a) →
            ∑ a ∈ S, ENNReal.ofReal (X a) ≤ ENNReal.ofReal B) :
    ∑ k ∈ (Y ×ˢ Finset.univ).filter (fun k : ℂ × Fin m => SP r Z U' Θ F A k.1 k.2),
        (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ 2 * ENNReal.ofReal (X k.2) ≤
      ENNReal.ofReal (B / (n + 1)) :=
  by
  set c₁ : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ with hc₁
  have cn : ((n + 1 : ℕ) : ℝ≥0∞) * c₁ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)
  rw [Finset.sum_filter, Finset.sum_product]
  calc
    ∑ y ∈ Y, ∑ a, (if SP r Z U' Θ F A y a then c₁ ^ 2 * ENNReal.ofReal (X a) else 0) ≤
        ∑ y ∈ Y, c₁ ^ 2 * ENNReal.ofReal B :=
      Finset.sum_le_sum fun y hy =>
        by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        exact mul_le_mul' le_rfl (hB y hy _ fun a ha => (Finset.mem_filter.1 ha).2)
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (c₁ ^ 2 * ENNReal.ofReal B) := by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul' (by exact_mod_cast hY) le_rfl
    _ = c₁ * ENNReal.ofReal B := by rw [sq, mul_assoc c₁, ← mul_assoc, cn, one_mul]
    _ = ENNReal.ofReal (B / (n + 1)) :=
      by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul, hc₁]
      congr 2; rw [← Nat.cast_succ, ENNReal.ofReal_natCast]

omit [NeZero p] in
open Classical in
/-- the area for the star `x` with weight `1` and the set `Q` with weight `ϑ` -/
lemma area_in (X0 : ∀ a, 0 ≤ X a) {y₀ : ℂ} {Ax : Finset (Fin m)} {Q : Finset (ℂ × Fin m)}
    (hQ : ∀ k ∈ Q, k.1 = y₀ → k.2 ∈ Ax) (ϑ : ℝ≥0∞) :
    ∑ k ∈ ({ y₀ } ×ˢ Ax) ∪ Q, (if k.1 = y₀ then 1 else ϑ) ^ 2 * ENNReal.ofReal (X k.2) ≤
      ENNReal.ofReal (∑ a ∈ Ax, X a) + ϑ ^ 2 * ∑ k ∈ Q, ENNReal.ofReal (X k.2) :=
  by
  have e0 : ({ y₀ } ×ˢ Ax) ∪ Q = ({ y₀ } ×ˢ Ax) ∪ Q.filter fun k => k.1 ≠ y₀ :=
    by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim .inl fun h => ?_, fun h => h.elim .inl fun h => .inr h.1⟩
    by_cases h1 : k.1 = y₀
    · exact .inl (Finset.mem_product.2 ⟨Finset.mem_singleton.2 h1, hQ k h h1⟩)
    · exact .inr ⟨h, h1⟩
  rw [e0]
  refine
    (le_self_add.trans
          (Finset.sum_union_inter (s₁ := { y₀ } ×ˢ Ax) (s₂ := Q.filter fun k => k.1 ≠ y₀)
              (f := fun k : ℂ × Fin m =>
              (if k.1 = y₀ then (1 : ℝ≥0∞) else ϑ) ^ 2 * ENNReal.ofReal (X k.2))).le).trans
      (add_le_add (le_of_eq ?_) ?_)
  · rw [Finset.sum_product, Finset.sum_singleton,
      ENNReal.ofReal_sum_of_nonneg fun a _ => X0 a]
    exact Finset.sum_congr rfl fun a _ => by simp
  · rw [Finset.mul_sum]
    refine
      le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [ite_eq_right (Finset.mem_filter.1 hk).2]
include N

/-- **8.2, outer stars carry little.** `t = n p`. -/
theorem outer_le (T : Tm c K t U U' C Θ Θ' F) (hsur : Θ' '' U' = univ)
    (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (X0 : ∀ a, 0 ≤ X a)
    {k : ℝ} (hk0 : 0 ≤ k)
    (hk : ∀ j, (∑ a with (A a).e = j, X a) + ∑ a with (A a).f = j, X a ≤ 2 * k)
    (hd : ∀ z ∈ Z, {j | Gr.Adj r a θ Z z j}.ncard ≤ b)
    (Mt : Met r Z U' C Θ F A (fun j => (hA j).pos) X G γ κ)
    (hL : ∀ ℓ ∈ G, Leaf c r K a θ t U' C Θ Θ' F (γ ℓ) (A ℓ.1).e (A ℓ.1).f)
    (hU :
      ∀ ℓ ∈ G,
        ∀ w y y' b b',
          At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w y b →
            At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w y' b' → y = y')
    {n : ℕ} (ht : t = n * p) {a₀ : Fin m} {z : ℂ} (hz : z ∈ Z) (ho : Outer c r p z)
    (hne : (A a₀).e ≠ (A a₀).f) (hs : ∃ κ, StarPath r Z Θ (A a₀) z κ) :
    lm X (G ∩ {ℓ | ℓ.1 = a₀}) ≤ ENNReal.ofReal (b * k / (n + 1)) + κ := by
  classical
  obtain ⟨Ex, x1, x2, x3⟩ := Mt
  obtain ⟨κ₀, hs⟩ := hs
  obtain ⟨h1, h2⟩ := adj_of_star N T.m hA hz hs hne
  obtain ⟨Y, y1, -, y2⟩ := outerStars N hz ho hne h1 h2 n
  have hΛ : ∀ w, ∃ y ∈ U', Θ' y = w := fun w => by
    have : w ∈ Θ' '' U' := hsur ▸ mem_univ w
    exact this
  choose Λ l1 l2 using hΛ
  set S : Finset (ℂ × Fin m) :=
    (Y.image Λ ×ˢ Finset.univ).filter fun k => SP r Z U' Θ F A k.1 k.2 with hS
  set c₁ : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ with hc₁
  have cn : ((n + 1 : ℕ) : ℝ≥0∞) * c₁ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)
  obtain ⟨L, L1, L2, L3⟩ := x3 S (fun k hk => (Finset.mem_filter.1 hk).2) fun _ => c₁
  have area : ∑ k ∈ S, c₁ ^ 2 * ENNReal.ofReal (X k.2) ≤ ENNReal.ofReal (b * k / (n + 1)) :=
    area_out (y1 ▸ Finset.card_image_le) fun y _ S hS => sp_le N T.m hA X0 hk0 hk hd hS
  have h3 :=
    la_lin (E₁ := (G ∩ {ℓ | ℓ.1 = a₀}) \ Ex) (E₂ := ∅) (θ := 0) L1 (L2.trans area)
      (fun ℓ hℓ => ?_) (by simp)
  · rw [measure_empty, mul_zero, add_zero] at h3
    exact (lm_diff x1).trans (add_le_add h3 le_rfl)
  · obtain ⟨⟨hG, h4⟩, hE⟩ := hℓ
    have h4 : ℓ.1 = a₀ := h4
    have hLf := hL ℓ hG
    rw [h4] at hLf
    have h5 :
      ∀ w ∈ Y,
        ∃ (pc : ℝ × ℝ) (b : Fin m),
          At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) pc (Λ w) b :=
      fun w hw =>
      by
      have hZ : Θ (F (Λ w)) ∈ Z := by rw [← T.semi _ (l1 w), l2, ht]; exact (y2 w hw).1
      obtain ⟨s, u, e, k1, k2, k3⟩ :=
        visit N T hA hLf (l1 w) hZ (by rw [l2]; exact (y2 w hw).2)
      obtain ⟨b, hb⟩ := x2 ℓ hG hE (s, u) (Λ w) k1 hZ e k2 k3
      exact ⟨_, b, hb⟩
    have : Nonempty (Fin m) := ⟨a₀⟩
    choose! pc ar h6 using h5
    have hi : InjOn pc Y := fun w hw w' hw' e =>
      by
      have e1 := h6 w hw
      rw [e] at e1
      rw [← l2 w, hU ℓ hG _ _ _ _ _ e1 (h6 w' hw'), l2]
    have hm :
      ∀ w ∈ Y,
        (Λ w, ar w) ∈ S ∧
          At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) (pc w) (Λ w) (ar w) :=
      fun w hw =>
      ⟨Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hw, Finset.mem_univ _⟩,
            (h6 w hw).sp hA⟩,
        h6 w hw⟩
    have h7 := sum_fam (w := fun _ => c₁) (L3 ℓ hG hE) Y pc (fun w => (Λ w, ar w)) hi hm
    rw [Finset.sum_const, nsmul_eq_mul, y1, cn] at h7
    exact h7

section inner
variable (T : Tm c K t U U' C Θ Θ' F)
  (hA : ∀ j, Height.AnnularCover U (⋃ i, C i) (C j) (h j) (P j)) (X0 : ∀ a, 0 ≤ X a)
  (Mt : Met r Z U' C Θ F A (fun j => (hA j).pos) X G γ κ)
  (hL : ∀ ℓ ∈ G, Leaf c r K a θ t U' C Θ Θ' F (γ ℓ) (A ℓ.1).e (A ℓ.1).f)
  (hU :
    ∀ ℓ ∈ G,
      ∀ w y y' b b',
        At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w y b →
          At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w y' b' → y = y')
  {x y₀ : ℂ} (hx : x ∈ Z) (hf : (f c)^[t] x = x) (hy : y₀ ∈ U') (hy' : Θ' y₀ = x)
  {Ax : Finset (Fin m)}
  (hAx : ∀ a, a ∈ Ax ↔ (A a).e ≠ (A a).f ∧ ∃ κ, StarPath r Z Θ (A a) x κ)
include T X0 Mt hL hx hf hy hy' hAx hU

/-- **9.2 and 10.1 together.** `x` is a center with `f^t(x) = x`, `y₀` the star point over it,
`Ax` the arcs of its star; `Q` is a finite set of other star points with arcs. The leaves of the
star `x` have a piece at `y₀`; the mass of those with two pieces
at `y₀` (weight `1`), or with a piece in `Q` (weight `ϑ`), is bounded by the excess of area. -/
theorem inner_le (Q : Finset (ℂ × Fin m)) (hQ : ∀ k ∈ Q, SP r Z U' Θ F A k.1 k.2) (ϑ : ℝ≥0∞)
    (E₂ : Set (Fin m × ℝ)) (h2 : ∀ ℓ ∈ E₂, ℓ ∈ G ∧ ℓ.1 ∈ Ax ∧ ((ϑ ≤ 1 ∧ ∃ w w' b b',
    w ≠ w' ∧ At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w y₀ b ∧
      At r Z U' C Θ F A (fun j => (hA j).pos) (γ ℓ) w' y₀ b') ∨ ∃ w y b, At r Z U' C Θ F A (fun j
          => (hA j).pos) (γ ℓ) w y b ∧ y ≠ y₀ ∧ (y, b) ∈ Q)) :
    lm X (G ∩ {ℓ | ℓ.1 ∈ Ax}) + 2 * ϑ * lm X E₂ ≤ ENNReal.ofReal (∑ a ∈ Ax, X a) + ϑ ^ 2 * ∑ k ∈
        Q, ENNReal.ofReal (X k.2) + (1 + 2 * ϑ) * κ := by
  classical
  obtain ⟨Ex, x1, x2, x3⟩ := Mt
  have hF : Θ (F y₀) = x := by rw [← T.semi _ hy, hy', hf]
  have hSP : ∀ b, SP r Z U' Θ F A y₀ b ↔ b ∈ Ax := fun b => by rw [hAx, SP, hF]; exact ⟨fun h =>
      ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, hy, hx, h.2⟩⟩
  set S : Finset (ℂ × Fin m) := ({y₀} ×ˢ Ax) ∪ Q with hS
  set w : ℂ × Fin m → ℝ≥0∞ := fun k => if k.1 = y₀ then 1 else ϑ with hw
  have hSm : ∀ {b}, b ∈ Ax → (y₀, b) ∈ S := fun hb => Finset.mem_union_left _
      (Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hb⟩)
  obtain ⟨L, L1, L2, L3⟩ := x3 S (fun k hk => by
    rcases Finset.mem_union.1 hk with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 h; rw [Finset.mem_singleton.1 h1]; exact (hSP _).2 h2
    · exact hQ k h) w
  have area : ∑ k ∈ S, w k ^ 2 * ENNReal.ofReal (X k.2) ≤ ENNReal.ofReal (∑ a ∈ Ax, X a)
      + ϑ ^ 2 * ∑ k ∈ Q, ENNReal.ofReal (X k.2) :=
    area_in X0 (fun k hk e => (hSP _).1 (by have := hQ k hk; rwa [e] at this)) ϑ
  -- the piece at `y₀`
  have key : ∀ ℓ ∈ G, ℓ.1 ∈ Ax → ℓ ∉ Ex → ∃ (pc : ℝ × ℝ) (b : Fin m), At r Z U' C Θ F A (fun j =>
      (hA j).pos) (γ ℓ) pc y₀ b := fun ℓ hG hℓ hE => by
    obtain ⟨hne, κ₀, hs⟩ := (hAx _).1 hℓ
    obtain ⟨k1, k2⟩ := adj_of_star N T.m hA hx hs hne
    obtain ⟨s, u, e, k3, k4, k5⟩ := visit N T hA (hL ℓ hG) hy (by rw [hF]; exact hx)
        (by rw [hy']; exact sep_of_adj N hx hne k1 k2)
    obtain ⟨b, hb⟩ := x2 ℓ hG hE (s, u) y₀ k3 (by rw [hF]; exact hx) e k4 k5
    exact ⟨_, b, hb⟩
  have h3 := la_lin (E₁ := (G ∩ {ℓ | ℓ.1 ∈ Ax}) \ Ex) (E₂ := E₂ \ Ex) (θ := ϑ) L1 (L2.trans area)
      (fun ℓ hℓ => ?_) fun ℓ hℓ => ?_
  · have m1 := lm_diff (E := G ∩ {ℓ | ℓ.1 ∈ Ax}) x1
    have m2 := lm_diff (E := E₂) x1
    calc _ ≤ (lm X ((G ∩ {ℓ | ℓ.1 ∈ Ax}) \ Ex) + κ) + 2 * ϑ * (lm X (E₂ \ Ex) + κ) :=
        add_le_add m1 (mul_le_mul' le_rfl m2)
      _ = (lm X ((G ∩ {ℓ | ℓ.1 ∈ Ax}) \ Ex) + 2 * ϑ * lm X (E₂ \ Ex)) + (1 + 2 * ϑ) * κ := by ring
      _ ≤ _ := add_le_add h3 le_rfl
  · obtain ⟨pc, b, hb⟩ := key ℓ hℓ.1.1 hℓ.1.2 hℓ.2
    have := sum_fam (L3 ℓ hℓ.1.1 hℓ.2) {()} (fun _ => pc) (fun _ => (y₀, b)) (fun _ _ _ _ _ =>
        rfl) fun _ _ => ⟨hSm ((hSP _).1 (hb.sp hA)), hb⟩
    simpa [hw] using this
  · obtain ⟨hG, h4, h5⟩ := h2 ℓ hℓ.1
    rcases h5 with ⟨h6, v, v', b, b', hv, k1, k2⟩ | ⟨v', y, b', k2, hy1, hyQ⟩
    · have := sum_two (L3 ℓ hG hℓ.2) (k := (y₀, b)) (k' := (y₀, b')) hv ⟨hSm ((hSP _).1 (k1.sp
        hA)), k1⟩ ⟨hSm ((hSP _).1 (k2.sp hA)), k2⟩
      refine (add_le_add le_rfl h6).trans (le_trans (le_of_eq ?_) this)
      simp [hw]
    · obtain ⟨v, b, k1⟩ := key ℓ hG h4 hℓ.2
      have hv : v ≠ v' := fun e => hy1 (hU ℓ hG _ _ _ _ _ k2 (e ▸ k1))
      have := sum_two (L3 ℓ hG hℓ.2) (k := (y₀, b)) (k' := (y, b')) hv ⟨hSm ((hSP _).1 (k1.sp
          hA)), k1⟩ ⟨Finset.mem_union_right _ hyQ, k2⟩
      refine le_trans (le_of_eq ?_) this
      simp [hw, hy1]
end inner
end
end MLC.Nc
