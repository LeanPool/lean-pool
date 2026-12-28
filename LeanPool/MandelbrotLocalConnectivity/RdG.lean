/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdF

/-! # The comparison map (package B12), VII: the pieces

* `squeeze`: a homotopy of the punctured plane that moves everything out of the holes and
  preserves the region between the holes;
* `sq_ends`: paths in the region that are homotopic in the punctured plane have lifts with the
  same ends in the covering of the region;
* `pcEx : PBw.PcEx`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Cusp

variable {B B' X X' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

/-! ## 1. The squeeze -/

/-- `w ↦ w (1 - t + t / min(1, |w|))` -/
def sq (t : ℝ) (w : ℂ) : ℂ := ((1 - t + t / min 1 ‖w‖ : ℝ) : ℂ) * w

lemma sq_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ≠ 0) :
    1 ≤ 1 - t + t / min 1 ‖w‖ :=
  by
  have h1 : 0 < min 1 ‖w‖ := lt_min one_pos (norm_pos_iff.2 hw)
  have h2 : t ≤ t / min 1 ‖w‖ := by
    rw [le_div_iff₀ h1]
    exact mul_le_of_le_one_right ht.1 (min_le_left _ _)
  linarith

lemma sq_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ≠ 0) :
    ‖sq t w‖ = (1 - t + t / min 1 ‖w‖) * ‖w‖ := by
  rw [sq, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [sq_ge ht hw])]

lemma sq_grow {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ≠ 0) : ‖w‖ ≤ ‖sq t w‖ := by
  rw [sq_norm ht hw]; exact le_mul_of_one_le_left (norm_nonneg _) (sq_ge ht hw)

lemma sq_out {t : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖) : sq t w = w := by simp [sq, min_eq_left hw]

lemma sq_one {w : ℂ} (hw : w ≠ 0) : 1 ≤ ‖sq 1 w‖ :=
  by
  rcases le_total 1 ‖w‖ with h | h
  · rwa [sq_out h]
  · rw [sq_norm ⟨zero_le_one, le_rfl⟩ hw, min_eq_right h, sub_self, zero_add, one_div,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

lemma sq_fam (hr : 1 < r) : Fam r 1 sq :=
  by
  refine
    ⟨hr, ?_, fun w _ => by simp [sq], fun t ht w hw h0 => ?_, fun t ht w hw hwr => ?_,
      fun t _ w hw => sq_out hw⟩
  · have h2 :
      ContinuousOn (fun q : ℝ × ℂ => q.1 / min 1 ‖q.2‖) (Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ)) :=
      by
      have g1 : ContinuousOn (fun q : ℝ × ℂ => q.1) (Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ)) := by
        fun_prop
      have g2 :
        ContinuousOn (fun q : ℝ × ℂ => min 1 ‖q.2‖) (Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ)) := by
        fun_prop
      have g3 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ), min 1 ‖q.2‖ ≠ 0 :=
        by
        rintro ⟨t, w⟩ ⟨-, hw⟩
        have hw' : w ≠ 0 := hw
        exact (lt_min one_pos (norm_pos_iff.2 hw')).ne'
      exact g1.div g2 g3
    have h3 : ContinuousOn (fun q : ℝ × ℂ => 1 - q.1) (Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ)) :=
      by fun_prop
    have h1 := h3.add h2
    have h4 :=
      (continuous_ofReal.comp_continuousOn h1).mul
        (continuous_snd.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ ({0}ᶜ : Set ℂ)))
    exact h4
  · have := sq_grow ht hw
    rw [h0, norm_zero] at this; exact hw (norm_le_zero_iff.1 this)
  · rcases le_total 1 ‖w‖ with h | h
    · rwa [sq_out h]
    · have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [sq_norm ht hw, min_eq_right h, add_mul, div_mul_cancel₀ _ h1.ne']
      nlinarith [ht.1, ht.2]

theorem squeeze {ι : Type*} [Finite ι] {D : ι → Set ℂ} {co e : ι → ℂ → ℂ} (hr : 1 < r)
    (P : ∀ i, Ed X r (D i) (co i) (e i)) (dj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) {ρ : ℝ}
    (hρ : ρ < 1) :
    ∃ C : ℝ → ℂ → ℂ,
      ContinuousOn (fun q : ℝ × ℂ => C q.1 q.2) (Icc 0 1 ×ˢ X) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ X, C t z ∈ X) ∧
          (∀ z ∈ X, C 0 z = z) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
                ∀ z ∈ X, ∀ i, (z ∈ D i → ρ < ‖co i z‖) → C t z ∈ D i → ρ < ‖co i (C t z)‖) ∧
              (∀ z ∈ X, ∀ i, C 1 z ∈ D i → ρ < ‖co i (C 1 z)‖) ∧
                ∀ z ∈ X, (∀ i, z ∈ D i → 1 ≤ ‖co i z‖) → ∀ t ∈ Icc (0 : ℝ) 1, C t z = z :=
  by
  classical
  have := Fintype.ofFinite ι
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key :
    ∀ s : Finset ι,
      ∃ C : ℝ → ℂ → ℂ,
        ContinuousOn (fun q : ℝ × ℂ => C q.1 q.2) (Icc 0 1 ×ˢ X) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ X, C t z ∈ X) ∧
            (∀ z ∈ X, C 0 z = z) ∧
              (∀ t ∈ Icc (0 : ℝ) 1,
                  ∀ z ∈ X,
                    ∀ i, (z ∈ D i → ρ < ‖co i z‖) → C t z ∈ D i → ρ < ‖co i (C t z)‖) ∧
                (∀ z ∈ X, ∀ i ∈ s, C 1 z ∈ D i → ρ < ‖co i (C 1 z)‖) ∧
                  ∀ z ∈ X, (∀ i, z ∈ D i → 1 ≤ ‖co i z‖) → ∀ t ∈ Icc (0 : ℝ) 1, C t z = z :=
    fun s => by
    induction s using Finset.induction_on with
    | empty =>
      exact
        ⟨fun _ z => z, continuousOn_snd, fun _ _ _ h => h, fun _ _ => rfl,
          fun _ _ _ _ _ h => h, fun _ _ i hi => absurd hi (Finset.notMem_empty i),
          fun _ _ _ _ _ => rfl⟩
    | insert j s hj ih =>
      obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := ih
      obtain ⟨A, a1, a2, a3, a4, a5⟩ := (P j).htp (sq_fam hr)
      have hin :
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D j, A t z ∈ D j ∧ co j (A t z) = sq t (co j z) :=
        fun t ht z hz =>
        by
        have n1 := (sq_fam hr).ne t ht _ ((P j).co_ne z hz)
        have n2 := (sq_fam hr).small t ht _ ((P j).co_ne z hz) ((P j).co_lt z hz)
        rw [a1 t z hz]; exact ⟨(P j).e_m _ n1 n2, (P j).co_e _ n1 n2⟩
      have b1 :
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ z ∈ X, ∀ i, (z ∈ D i → ρ < ‖co i z‖) → A t z ∈ D i → ρ < ‖co i (A t z)‖ :=
        fun t ht z _ i h1 h2 => by
        by_cases hz : z ∈ D j
        · obtain ⟨h3, h4⟩ := hin t ht z hz
          rcases eq_or_ne i j with rfl | hij
          · rw [h4]; exact (h1 hz).trans_le (sq_grow ht ((P i).co_ne z hz))
          · exact absurd h3 (disjoint_left.1 (dj i j hij) h2)
        · rw [a2 t z hz] at h2 ⊢; exact h1 h2
      refine
        ⟨fun t z => A t (C t z),
          a3.comp (f := fun q : ℝ × ℂ => (q.1, C q.1 q.2)) (continuousOn_fst.prodMk c1)
            fun q hq => ⟨hq.1, c2 _ hq.1 _ hq.2⟩,
          fun t ht z hz => a4 t ht _ (c2 t ht z hz), fun z hz => by
            simp only
            rw [c3 z hz, a5 z hz], fun t ht z hz i h1 =>
          b1 t ht _ (c2 t ht z hz) i (c4 t ht z hz i h1), fun z hz i hi => ?_,
          fun z hz h1 t ht => ?_⟩
      · have hC := c2 1 i1 z hz
        rcases eq_or_ne i j with rfl | hij
        · intro h1
          by_cases h2 : C 1 z ∈ D i
          · simp only; rw [(hin 1 i1 _ h2).2]; exact hρ.trans_le (sq_one ((P i).co_ne _ h2))
          · simp only [a2 1 _ h2] at h1; exact absurd h1 h2
        · exact b1 1 i1 _ hC i (c5 z hz i ((Finset.mem_insert.1 hi).resolve_left hij))
      · simp only; rw [c6 z hz h1 t ht]
        by_cases h2 : z ∈ D j
        · rw [a1 t z h2, sq_out (h1 j h2), (P j).e_co z h2]
        · exact a2 t z h2
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := key Finset.univ
  exact ⟨C, c1, c2, c3, c4, fun z hz i => c5 z hz i (Finset.mem_univ i), c6⟩

/--
**paths in the region that are homotopic in the punctured plane have lifts with the same ends**
-/
theorem sq_ends {O : Set ℂ} (h : Cv B O p) (hO : IsOpen O) {C : ℝ → ℂ → ℂ} (hOX : O ⊆ X)
    (c1 : ContinuousOn (fun q : ℝ × ℂ => C q.1 q.2) (Icc 0 1 ×ˢ X))
    (c3 : ∀ z ∈ X, C 0 z = z) (c4 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ O, C t z ∈ O)
    (c5 : ∀ z ∈ X, C 1 z ∈ O) {γ γ' c c' : ℝ → ℂ} (hc : Lp (Icc 0 1) B p γ c)
    (hc' : Lp (Icc 0 1) B p γ' c') (h0 : c 0 = c' 0)
    (f0 : ∀ t ∈ Icc (0 : ℝ) 1, C t (γ 0) = γ 0) (f1 : ∀ t ∈ Icc (0 : ℝ) 1, C t (γ 1) = γ 1)
    {k : ℝ × ℝ → ℂ} (k1 : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1))
    (k2 : ∀ t ∈ Icc (0 : ℝ) 1, k (0, t) = γ t ∧ k (1, t) = γ' t)
    (k3 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = γ 0 ∧ k (s, 1) = γ 1)
    (k4 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ X) : c 1 = c' 1 :=
  by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have cont :
    ∀ {γ c : ℝ → ℂ},
      Lp (Icc 0 1) B p γ c → ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) O :=
    fun {γ c} hc =>
    ⟨(h.diff.continuousOn.comp hc.1 fun t ht => (hc.2 t ht).1).congr fun t ht =>
        (hc.2 t ht).2.symm,
      fun t ht => by rw [← (hc.2 t ht).2]; exact h.maps (hc.2 t ht).1⟩
  have e0 : γ' 0 = γ 0 := by rw [← (k2 0 i0).2, (k3 1 i1).1]
  have e1 : γ' 1 = γ 1 := by
    rw [← (k2 1 i1).2, (k3 1 i1).2]
      -- a path in the region and the squeezed path
  have one :
    ∀ {γ c : ℝ → ℂ},
      Lp (Icc 0 1) B p γ c →
        (∀ t ∈ Icc (0 : ℝ) 1, C t (γ 0) = γ 0) →
          (∀ t ∈ Icc (0 : ℝ) 1, C t (γ 1) = γ 1) →
            ∃ d, Lp (Icc 0 1) B p (fun t => C 1 (γ t)) d ∧ d 0 = c 0 ∧ c 1 = d 1 :=
    fun {γ c} hc f0 f1 => by
    obtain ⟨g1, g2⟩ := cont hc
    obtain ⟨d, d1, d2⟩ :=
      h.lp hO (γ := fun t => C 1 (γ t))
        (c1.comp (f := fun t : ℝ => ((1 : ℝ), γ t)) (continuousOn_const.prodMk g1)
          fun t ht => ⟨i1, hOX (g2 ht)⟩)
        (fun t ht => c4 1 i1 _ (g2 ht)) i0 (hc.2 0 i0).1 (by rw [(hc.2 0 i0).2, f0 1 i1])
    refine
      ⟨d, d1, d2,
        ends_eq h hO (k := fun q => C q.1 (γ q.2))
          (c1.comp (f := fun q : ℝ × ℝ => (q.1, γ q.2))
            (continuousOn_fst.prodMk (g1.comp continuousOn_snd fun q hq => hq.2))
            fun q hq => ⟨hq.1, hOX (g2 hq.2)⟩)
          (fun s hs t ht => c4 s hs _ (g2 ht)) (fun s hs => by rw [f0 s hs, f0 0 i0])
          (fun s hs => by rw [f1 s hs, f1 0 i0]) hc.1 d1.1
          (fun t ht => ⟨(hc.2 t ht).1, by rw [(hc.2 t ht).2, c3 _ (hOX (g2 ht))]⟩) d1.2
          d2.symm⟩
  obtain ⟨d, d1, d2, d3⟩ := one hc f0 f1
  obtain ⟨d', d1', d2', d3'⟩ := one hc' (by rw [e0]; exact f0) (by rw [e1]; exact f1)
  rw [d3, d3']
  exact
    ends_eq h hO (k := fun q => C 1 (k q))
      (c1.comp (f := fun q : ℝ × ℝ => ((1 : ℝ), k q)) (continuousOn_const.prodMk k1)
        fun q hq => ⟨i1, k4 _ hq.1 _ hq.2⟩)
      (fun s hs t ht => c5 _ (k4 s hs t ht)) (fun s hs => by rw [(k3 s hs).1, (k3 0 i0).1])
      (fun s hs => by rw [(k3 s hs).2, (k3 0 i0).2]) d1.1 d1'.1
      (fun t ht => ⟨(d1.2 t ht).1, by rw [(d1.2 t ht).2, (k2 t ht).1]⟩)
      (fun t ht => ⟨(d1'.2 t ht).1, by rw [(d1'.2 t ht).2, (k2 t ht).2]⟩)
      (by rw [d2, d2', h0])

/-! ## 2. The punctured disks of a piece -/

variable {k : ℕ} {O : Set ℂ} {φ : Fin (k + 1) → ℂ → ℂ} {a : Fin k → ℂ} {χ₀ : ℂ ≃ₜ ℂ}
  {χ : Fin k → ℂ ≃ₜ ℂ}

/-- The indexed exterior and punctured disks of a piece. -/
def De (r : ℝ) (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Fin (k + 1) → Set ℂ :=
  Fin.cases (Di χ₀ r) fun i => Dn (χ i) r
/-- The coordinates of the punctured disks, using reciprocal coordinates at the exterior disk. -/
def Ce (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Fin (k + 1) → ℂ → ℂ :=
  Fin.cases (fun z => (χ₀ z)⁻¹) fun i => χ i
/-- The inverse coordinate maps of the punctured disks. -/
def Ee (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Fin (k + 1) → ℂ → ℂ :=
  Fin.cases (fun w => χ₀.symm w⁻¹) fun i => (χ i).symm

section
variable (C : Cts r O φ a χ₀ χ) (hr : 1 < r)
include C hr

omit hr in
lemma cts_ne (i : Fin k) : ∀ z ∈ (range a)ᶜ, χ i z ≠ 0 := fun _ hz h0 =>
  hz ⟨i, (χ i).injective ((C.zero i).trans h0.symm)⟩

lemma cts_ed : ∀ j, Ed (range a)ᶜ r (De r χ₀ χ j) (Ce χ₀ χ j) (Ee χ₀ χ j) := by
  have r0 : 0 < r := by linarith
  refine Fin.cases ?_ fun i => ?_
  · refine ed_inf C.qc₀ r0 ?_
    rintro z h1 ⟨i, rfl⟩
    exact absurd (C.disj₀ i (a i) (by rw [C.zero, norm_zero]; exact r0)) (not_le.2 h1)
  · refine ed_fin (C.qc i) ?_ (cts_ne C i)
    rintro z ⟨h1, h2⟩ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    · exact h1 (C.zero i)
    · have := C.disj i j hij _ h2
      rw [C.zero, norm_zero] at this; linarith

omit hr in
lemma cts_dj : ∀ i j, i ≠ j → Disjoint (De r χ₀ χ i) (De r χ₀ χ j) :=
  by
  have h0 : ∀ i, Disjoint (Di χ₀ r) (Dn (χ i) r) := fun i =>
    disjoint_left.2 fun z h1 h2 => absurd (C.disj₀ i z h2.2) (not_le.2 h1)
  refine
    Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => h0 j) fun i =>
      Fin.cases (fun _ => (h0 i).symm) fun j hij => ?_
  exact
    disjoint_left.2 fun z h1 h2 =>
      absurd h2.2 (not_lt.2 (C.disj i j (fun e => hij (by rw [e])) z h1.2))

/-- the region = the punctured plane without the inner parts of the disks -/
lemma cts_mem {z : ℂ} : z ∈ O ↔ z ∈ (range a)ᶜ ∧ ∀ j, z ∈ De r χ₀ χ j → 1 / r < ‖Ce χ₀ χ j z‖ := by
  have r0 : 0 < r := by linarith
  have ir : 0 < 1 / r := by positivity
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  rw [C.region]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Fin.cases (fun h3 => ?_) fun i _ => h2 i⟩
    · rintro ⟨i, rfl⟩
      have := h2 i
      rw [C.zero, norm_zero] at this; linarith
    · have h3 : 1 / r < ‖χ₀ z‖ := h3
      change 1 / r < ‖(χ₀ z)⁻¹‖
      rw [norm_inv, one_div]; exact inv_strictAnti₀ (ir.trans h3) h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i => ?_⟩
    · by_contra h3
      have h3 : r ≤ ‖χ₀ z‖ := not_lt.1 h3
      have h4 : 1 / r < ‖(χ₀ z)⁻¹‖ := h2 0 (show 1 / r < ‖χ₀ z‖ by linarith)
      rw [norm_inv, one_div] at h4
      exact absurd h3 (not_le.2 ((inv_lt_inv₀ r0 (by linarith)).1 h4))
    · by_cases h3 : ‖χ i z‖ < r
      · exact h2 i.succ ⟨cts_ne C i z h1, h3⟩
      · linarith [not_lt.1 h3]

/-- the points `φ j 1` are not moved by the squeeze -/
lemma cts_core (j : Fin (k + 1)) : ∀ i, φ j 1 ∈ De r χ₀ χ i → 1 ≤ ‖Ce χ₀ χ i (φ j 1)‖ :=
  by
  have r0 : 0 < r := by linarith
  have i1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  have n1 : 1 / r < ‖(1 : ℂ)‖ := by rw [norm_one]; exact i1
  have n2 : ‖(1 : ℂ)‖ < r := by rw [norm_one]; exact hr
  refine
    Fin.cases (Fin.cases (fun _ => ?_) fun i _ => ?_)
      (fun j => Fin.cases (fun h => ?_) fun i _ => ?_) j
  · change 1 ≤ ‖(χ₀ (φ 0 1))⁻¹‖
    rw [norm_inv, C.c0 n1 n2]; simp
  · exact hr.le.trans (C.o1 hr i n1 n2)
  · exact absurd (C.disj₀ j _ (by rw [C.ci n1 n2]; exact n2)) (not_le.2 h)
  · change 1 ≤ ‖χ i (φ j.succ 1)‖
    rcases eq_or_ne j i with rfl | hij
    · rw [C.ci n1 n2, norm_one]
    · exact hr.le.trans (C.disj j i hij _ (by rw [C.ci n1 n2]; exact n2))

end

/-! ## 3. There is a map in the class -/

end MLC.Rd
