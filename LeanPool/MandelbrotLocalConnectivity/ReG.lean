/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReC
public import LeanPool.MandelbrotLocalConnectivity.RdF

/-! # The end of Part B, VII: ends of lifts

* `En B p γ x y`: the lift of the path `γ` from `x` ends at `y`. With it, classes of paths are
  points of a covering: no associativity, no inverses.
* `dk`: deck transformations;
* `normal2`: `Rd.normal`, and the new lift commutes with deck transformations as the old one does.
  -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Re
open MLC.PBw MLC.Cusp MLC.Rd

variable {B B' X X' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

/-! ## 1. Ends of lifts -/

/-- the lift of `γ` from `x` ends at `y` -/
def En (B : Set ℂ) (p : ℂ → ℂ) (γ : ℝ → ℂ) (x y : ℂ) : Prop :=
  ∃ c, Lp (Icc 0 1) B p γ c ∧ c 0 = x ∧ c 1 = y

lemma i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

section
variable {γ δ : ℝ → ℂ} {x y z x' y' : ℂ}

lemma En.mem (h : En B p γ x y) : x ∈ B ∧ y ∈ B ∧ p x = γ 0 ∧ p y = γ 1 := by
  obtain ⟨c, h1, rfl, rfl⟩ := h
  exact ⟨(h1.2 0 i0).1, (h1.2 1 i1).1, (h1.2 0 i0).2, (h1.2 1 i1).2⟩

lemma En.ex (h : Cv B X p) (hX : IsOpen X) (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) X) (hx : x ∈ B) (e : p x = γ 0) : ∃ y, En B p γ x y := by
  obtain ⟨c, h1, h2⟩ := h.lp hX hγ hm i0 hx e; exact ⟨_, c, h1, h2, rfl⟩

lemma En.ex' (h : Cv B X p) (hX : IsOpen X) (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) X) (hy : y ∈ B) (e : p y = γ 1) : ∃ x, En B p γ x y := by
  obtain ⟨c, h1, h2⟩ := h.lp hX hγ hm i1 hy e; exact ⟨_, c, h1, rfl, h2⟩

lemma En.uniq (h : Cv B X p) (h1 : En B p γ x y) (h2 : En B p γ x y') : y = y' :=
  by
  obtain ⟨c, a1, a2, rfl⟩ := h1; obtain ⟨c', b1, b2, rfl⟩ := h2
  exact
    h.uniq isPreconnected_Icc a1.1 b1.1 (fun t ht => (a1.2 t ht).1)
      (fun t ht => by rw [(a1.2 t ht).2, (b1.2 t ht).2]) i0 (a2.trans b2.symm) 1 i1

lemma En.uniq' (h : Cv B X p) (h1 : En B p γ x y) (h2 : En B p γ x' y) : x = x' :=
  by
  obtain ⟨c, a1, rfl, a2⟩ := h1; obtain ⟨c', b1, rfl, b2⟩ := h2
  exact
    h.uniq isPreconnected_Icc a1.1 b1.1 (fun t ht => (a1.2 t ht).1)
      (fun t ht => by rw [(a1.2 t ht).2, (b1.2 t ht).2]) i1 (a2.trans b2.symm) 0 i0

lemma En.cat (h1 : En B p γ x y) (h2 : En B p δ y z) : En B p (cat γ δ) x z :=
  by
  obtain ⟨c, a1, a2, a3⟩ := h1; obtain ⟨c', b1, b2, b3⟩ := h2
  refine
    ⟨PBw.cat c c', ⟨catOn a1.1 b1.1 (a3.trans b2.symm), fun t ht => ?_⟩, by
      simp [PBw.cat, a2], by norm_num [PBw.cat, b3]⟩
  by_cases h1 : t ≤ 1 / 2
  · simp only [PBw.cat, h1, ite_true]; exact a1.2 _ ⟨by linarith [ht.1], by linarith⟩
  · simp only [PBw.cat, h1, ite_false]; exact b1.2 _ ⟨by linarith, by linarith [ht.2]⟩

lemma En.uncat (h : En B p (PBw.cat γ δ) x z) (e : γ 1 = δ 0) :
    ∃ y, En B p γ x y ∧ En B p δ y z :=
  by
  obtain ⟨c, a1, a2, a3⟩ := h
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Icc (0 : ℝ) 1 ∧ (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine
    ⟨c (1 / 2),
      ⟨fun t => c (t / 2),
        ⟨a1.1.comp (by fun_prop) fun t ht => (s1 t ht).1, fun t ht =>
          ⟨(a1.2 _ (s1 t ht).1).1, ?_⟩⟩,
        by simp [a2], rfl⟩,
      ⟨fun t => c ((t + 1) / 2),
        ⟨a1.1.comp (by fun_prop) fun t ht => (s1 t ht).2, fun t ht =>
          ⟨(a1.2 _ (s1 t ht).2).1, ?_⟩⟩,
        by simp, by norm_num [a3]⟩⟩
  · simp only
    rw [(a1.2 _ (s1 t ht).1).2, PBw.cat, ite_eq_left (by linarith [ht.2])]; congr 1; ring
  · simp only
    rw [(a1.2 _ (s1 t ht).2).2]
    rcases ht.1.eq_or_lt with rfl | h
    · rw [PBw.cat, ite_eq_left (by norm_num)]; norm_num; exact e
    · rw [PBw.cat, ite_eq_right (by linarith)]; congr 1; ring

lemma En.rev (h : En B p γ x y) : En B p (rev γ) y x :=
  by
  obtain ⟨c, a1, a2, a3⟩ := h
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact
    ⟨fun t => c (1 - t), ⟨a1.1.comp (by fun_prop) s1, fun t ht => a1.2 _ (s1 t ht)⟩, by
      simp [a3], by simp [a2]⟩

lemma En.map {F T : ℂ → ℂ} (h : En B p γ x y) (hT : Lft B B' p p' F T) :
    En B' p' (F ∘ γ) (T x) (T y) :=
  by
  obtain ⟨c, a1, a2, a3⟩ := h
  exact ⟨T ∘ c, a1.map hT, by rw [Function.comp_apply, a2], by rw [Function.comp_apply, a3]⟩

lemma En.congr (h : En B p γ x y) (e : EqOn γ δ (Icc 0 1)) : En B p δ x y := by
  obtain ⟨c, a1, a2, a3⟩ := h
  exact ⟨c, ⟨a1.1, fun t ht => ⟨(a1.2 t ht).1, (a1.2 t ht).2.trans (e ht)⟩⟩, a2, a3⟩

/-- homotopic paths -/
lemma En.lnd (h : Cv B X p) (hX : IsOpen X) (h1 : En B p γ x y) (hL : Lnd X γ δ) :
    En B p δ x y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := hL
  obtain ⟨hx, hy, ex, ey⟩ := h1.mem
  have k5 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ X := fun s hs t ht =>
    by
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [(k3 s hs).2, ← ey]; exact h.maps hy
    · exact k4 s hs t ⟨ht.1, h2⟩
  have c2 : ContinuousOn δ (Icc 0 1) :=
    (k1.comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨i1, ht⟩).congr
      fun t ht => (k2 t ht).2.symm
  obtain ⟨y', h2⟩ :=
    En.ex h hX (γ := δ) c2 (fun t ht => by rw [← (k2 t ht).2]; exact k5 1 i1 t ht) hx
      (by rw [ex, ← (k2 0 i0).2, (k3 1 i1).1])
  obtain ⟨c, a1, a2, rfl⟩ := h1
  obtain ⟨c', b1, b2, rfl⟩ := id h2
  have :=
    ends_eq h hX k1 k5 (fun s hs => by rw [(k3 s hs).1, (k3 0 i0).1])
      (fun s hs => by rw [(k3 s hs).2, (k3 0 i0).2]) a1.1 b1.1
      (fun t ht => ⟨(a1.2 t ht).1, by rw [(a1.2 t ht).2, (k2 t ht).1]⟩)
      (fun t ht => ⟨(b1.2 t ht).1, by rw [(b1.2 t ht).2, (k2 t ht).2]⟩) (a2.trans b2.symm)
  rw [this]; exact h2

/-- lifts with the same ends give homotopic paths -/
lemma En.toLnd (h : Cv B X p) (h1 : En B p γ x y) (h2 : En B p δ x y) : Lnd X γ δ := by
  obtain ⟨c, a1, a2, a3⟩ := h1; obtain ⟨c', b1, b2, b3⟩ := h2
  obtain ⟨k, k1, k2, k3, k4⟩ := lnd_of h a1 b1 (a2.trans b2.symm) (a3.trans b3.symm)
  exact ⟨k, k1, k2, k3, fun s hs t ht => k4 s hs t (Ico_subset_Icc_self ht)⟩

end

/-- **deck transformations** -/
lemma dk (h : Cv B X p) (hX : IsOpen X) {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B)
    (e : p y = p x) : ∃ g, Lft B B p p (fun z => z) g ∧ g x = y :=
  exists_lft h h hX (F := fun z => z) continuousOn_id (fun _ h => h) hx hy e

lemma En.dk {γ : ℝ → ℂ} {x y : ℂ} {g : ℂ → ℂ} (h : En B p γ x y)
    (hg : Lft B B p p (fun z => z) g) : En B p γ (g x) (g y) :=
  h.map hg

/--
two maps between coverings with the same map below agree everywhere if they agree at one point
-/
lemma lft_eq (h : Cv B X p) (h' : Cv B' X' p') {F T S : ℂ → ℂ} (hT : Lft B B' p p' F T)
    (hS : Lft B B' p p' F S) {x : ℂ} (hx : x ∈ B) (e : T x = S x) : ∀ u ∈ B, T u = S u :=
  h'.uniq h.cx.isPreconnected hT.cont hS.cont (fun _ hu => hT.maps hu)
    (fun u hu => by rw [hT.eq u hu, hS.eq u hu]) hx e

/-! ## 2. Normalization -/

/-- `Rd.normal`, and the new lift commutes with the deck transformations in the same way as the
old one -/
theorem normal2 {ι : Type*} [Finite ι] {D D' : ι → Set ℂ} {co co' e e' E E' : ι → ℂ → ℂ}
    (h : Cv B X p) (h' : Cv B' X' p') (hX : IsOpen X) (hX' : IsOpen X') (hr : 1 < r)
    (P : ∀ i, Ed X r (D i) (co i) (e i)) (P' : ∀ i, Ed X' r (D' i) (co' i) (e' i)) (dj : ∀ i j,
        i ≠ j → Disjoint (D i) (D j)) (dj' : ∀ i j, i ≠ j → Disjoint (D' i) (D' j))
    (hE : ∀ i, Lf B p r (e i) (E i)) (hE' : ∀ i, Lf B' p' r (e' i) (E' i)) {F : ℂ ≃ₜ ℂ}
        {T : ℂ → ℂ} (hF : Qc F) (hT : Lft B B' p p' F T) (hM : ∀ i, Mt r (e i) (e' i) (E i) (E' i)
        F T) :
    ∃ (H : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ), Qc H ∧ Lft B B' p p' H T₁ ∧ (∀ z, (∀ i, z ∉ D i ∧ F z ∉ D' i)
        → H z = F z) ∧ (∀ u ∈ B, (∀ i, p u ∉ D i ∧ F (p u) ∉ D' i) → T₁ u = T u) ∧
      (∀ i, ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E i ζ) = E' i ζ) ∧ (Nontrivial ι → ∀ g g' : ℂ → ℂ,
          Lft B B p p (fun z => z) g → Lft B' B' p' p' (fun z => z) g' → (∀ u ∈ B, T (g u) =
          g' (T u)) → ∀ u ∈ B, T₁ (g u) = g' (T₁ u)) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ (H : ℂ ≃ₜ ℂ) (T₁ : ℂ → ℂ), Qc H ∧ Lft B B' p p' H T₁ ∧ (∀ z, (∀ i,
      z ∉ D i ∧ F z ∉ D' i) → H z = F z) ∧ (∀ u ∈ B, (∀ i, p u ∉ D i ∧ F (p u) ∉ D' i) → T₁ u =
      T u) ∧
      (∀ i ∈ s, ∀ ζ : ℂ, ‖exp ζ‖ ≤ 1 → T₁ (E i ζ) = E' i ζ) ∧ (∀ i ∉ s, Mt r (e i) (e' i) (E i)
          (E' i) H T₁) ∧ (Nontrivial ι → ∀ g g' : ℂ → ℂ, Lft B B p p (fun z => z)
          g → Lft B' B' p' p' (fun z => z) g' → (∀ u ∈ B, T (g u) = g' (T u)) → ∀ u ∈ B, T₁ (g u)
          = g' (T₁ u)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨F, T, hF, hT, fun _ _ => rfl, fun _ _ _ => rfl, fun i hi => absurd hi
        (Finset.notMem_empty i), fun i _ => hM i, fun _ _ _ _ _ h => h⟩
    | insert j s hj ih =>
      obtain ⟨H, T₁, a1, a2, a3, a4, a5, a6, a7⟩ := ih
      obtain ⟨H₂, T₂, b1, b2, b3, b4, b5⟩ := step h h' hX hX' hr (P j) (P' j) (hE j) (hE' j)
          a1 a2 (a6 j hj)
      refine ⟨H₂, T₂, b1, b2, fun z hz => ?_, fun u hu hz => ?_, fun i hi ζ hζ => ?_,
          fun i hi => ?_, fun hι g g' hg hg' hT' => ?_⟩
      · have h1 := a3 z hz
        rw [b3 z (hz j).1 (by rw [h1]; exact (hz j).2), h1]
      · rw [b4 u hu (hz j).1 (by rw [a3 _ hz]; exact (hz j).2), a4 u hu hz]
      · rcases eq_or_ne i j with rfl | hij
        · exact b5 ζ hζ
        · have h1 := a5 i ((Finset.mem_insert.1 hi).resolve_left hij) ζ hζ
          have hl : ζ ∈ Lh r := lt_of_le_of_lt hζ hr
          have hm := (hE i).maps ζ hl
          have h2 : p (E i ζ) ∈ D i := by rw [(hE i).eq ζ hl]; exact (P i).e_m _ ez_ne hl
          have h3 : H (p (E i ζ)) ∈ D' i := by
            rw [← a2.eq _ hm, h1, (hE' i).eq ζ hl]
            exact (P' i).e_m _ ez_ne hl
          rw [b4 _ hm (disjoint_left.1 (dj i j hij) h2) (disjoint_left.1 (dj' i j hij) h3), h1]
      · obtain ⟨hij, his⟩ := not_or.1 (fun h1 => hi (Finset.mem_insert.2 h1))
        obtain ⟨Δ, c1, c2, δ, c3, c4, c5, c6⟩ := a6 i his
        have hD : ∀ w, w ≠ 0 → ‖w‖ < δ → e i w ∈ D i ∧ H (e i w) ∈ D' i := fun w h0 hw => by
          obtain ⟨d1, d2⟩ := c5 w h0 hw
          refine ⟨(P i).e_m w h0 (hw.trans_le c4), ?_⟩
          rw [d2]; exact (P' i).e_m _ (fun h1 => h0 (Δ.injective (h1.trans c2.symm))) d1
        refine ⟨Δ, c1, c2, δ, c3, c4, fun w h0 hw => ?_, fun ζ hζ => ?_⟩
        · obtain ⟨d1, d2⟩ := c5 w h0 hw
          obtain ⟨d3, d4⟩ := hD w h0 hw
          exact ⟨d1, by rw [b3 _ (disjoint_left.1 (dj i j hij) d3) (disjoint_left.1 (dj' i j hij)
              d4), d2]⟩
        · have hl : ζ ∈ Lh r := lt_of_lt_of_le hζ c4
          obtain ⟨d3, d4⟩ := hD (exp ζ) ez_ne hζ
          have e1 := (hE i).eq ζ hl
          rw [b4 _ ((hE i).maps ζ hl) (by rw [e1]; exact disjoint_left.1 (dj i j hij) d3)
              (by rw [e1]; exact disjoint_left.1 (dj' i j hij) d4)]
          exact c6 ζ hζ
      · obtain ⟨i, hij⟩ := exists_ne j
        -- a point outside the two disks number `j`
        obtain ⟨u₀, hu₀, d1, d2⟩ : ∃ u₀ ∈ B, p u₀ ∈ D i ∧ H (p u₀) ∈ D' i := by
          by_cases his : i ∈ s
          · have hl : (0 : ℂ) ∈ Lh r := by change ‖exp 0‖ < r; simpa using hr
            have hm := (hE i).maps 0 hl
            refine ⟨E i 0, hm, by rw [(hE i).eq 0 hl]; exact (P i).e_m _ ez_ne hl, ?_⟩
            rw [← a2.eq _ hm, a5 i his 0 (by simp), (hE' i).eq 0 hl]; exact (P' i).e_m _ ez_ne hl
          · obtain ⟨Δ, c1, c2, δ, c3, c4, c5, c6⟩ := a6 i his
            have h1 : ((Real.log (δ / 2) : ℝ) : ℂ) ∈ Lh δ :=
              by change ‖exp _‖ < δ; rw [← ofReal_exp, Real.exp_log (by
              linarith), norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            have hl : ((Real.log (δ / 2) : ℝ) : ℂ) ∈ Lh r := lt_of_lt_of_le h1 c4
            obtain ⟨d1, d2⟩ := c5 _ ez_ne h1
            refine ⟨_, (hE i).maps _ hl, by rw [(hE i).eq _ hl]; exact (P i).e_m _ ez_ne hl, ?_⟩
            rw [(hE i).eq _ hl, d2]; exact (P' i).e_m _ (fun h1 => ez_ne (Δ.injective (h1.trans
                c2.symm))) d1
        have n1 := disjoint_left.1 (dj i j hij) d1
        have n2 := disjoint_left.1 (dj' i j hij) d2
        have hgp := hg.eq u₀ hu₀
        exact h'.uniq h.cx.isPreconnected (b2.cont.comp hg.cont hg.maps) (hg'.cont.comp b2.cont
            b2.maps) (fun u hu => b2.maps (hg.maps hu)) (fun u hu => by rw [b2.eq _ (hg.maps hu),
            hg.eq u hu, hg'.eq _ (b2.maps hu), b2.eq u hu]) hu₀
          (by rw [b4 _ (hg.maps hu₀) (by rw [hgp]; exact n1) (by rw [hgp]; exact n2),
              b4 _ hu₀ n1 n2]; exact a7 hι g g' hg hg' hT' u₀ hu₀)
  obtain ⟨H, T₁, a1, a2, a3, a4, a5, -, a7⟩ := key Finset.univ
  exact ⟨H, T₁, a1, a2, a3, a4, fun i => a5 i (Finset.mem_univ i), a7⟩

end MLC.Re
