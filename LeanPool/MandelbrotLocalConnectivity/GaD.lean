/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaB
public import LeanPool.MandelbrotLocalConnectivity.GaC

/-!
# Aligned classes that cross in the picture cross: package T13 of `notes-review/AL-blueprint-B.md`

`starCross`: two curves with aligned classes, from the flower 1 to the flower 3 and from 2 to 4,
where the flowers 1, 2, 3, 4 have rays in this cyclic order, have a common point.

*Proof.* If not, `γ s - γ' t` has a logarithm on the square, so its changes along the four sides
add up to `0`. A side is the change of `log (γ s - c)`, `c` in the flower 2 or 4. As the class is
aligned, `γ` crosses the rays of these
flowers algebraically `0` times (`turn`), so the change is that of a logarithm outside the flower
and ONE of its rays. Then only the four corners remain: values at pairs of points of two flowers
with their rays.
They do not change when both points go to infinity along the rays (`kap`). There they are values
of ONE logarithm `ℓ (φ, ψ)` of `r ψ - r φ`, `φ < ψ < φ + 1`, and the sum is `- 2 κ` with `κ = ℓ
(ψ, φ + 1) - ℓ (φ, ψ)`.
But `exp κ = -1`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot MLC.Prim MLC.Nc

section
variable {p q : ℕ} [NeZero p] [NeZero q] (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (θ : Pt p q → ℝ)
/-- a petal with its ray -/
def Pr (i : Pt p q) : Set ℂ := {z | z ∈ K i ∨ On r θ i z}
/-- the flower of `l` with the ray `l` -/
def Fw (l : Pt p q) : Set ℂ := {z | z ∈ Flw K (fl l) ∨ On r θ l z}
/-- the points on rays, off the ray `l` -/
def Sct (l : Pt p q) : Set ℂ := (fun x : ℝ × ℝ => r x.1 x.2) '' (Ioo (θ l) (θ l + 1) ×ˢ Ioi 0)
/-- the points on rays, off the ray `l`, and all other flowers -/
def Wf (l : Pt p q) : Set ℂ := Sct r θ l ∪ ⋃ i ∈ {i : Pt p q | fl i ≠ fl l}, Pr r K θ i
end

variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ}

omit [NeZero p] [NeZero q] in
lemma mem_wf {l : Pt p q} {z : ℂ} :
    z ∈ Wf r K θ l ↔ z ∈ Sct r θ l ∨ ∃ i, fl i ≠ fl l ∧ z ∈ Pr r K θ i := by simp [Wf]

section
variable (H : NestP c r p q K a θ)
include H

lemma ry_unb' (y : ℂ) (x : ℝ) : ¬Bornology.IsBounded (ry r y x) := fun hb =>
  by
  obtain ⟨T, hT⟩ := H.ex.inf _ hb
  exact
    hT x (max T 1) (le_max_left _ _) (by positivity)
      (Or.inr ⟨max T 1, mem_Ioi.2 (by positivity), rfl⟩)

lemma pr_eq (i : Pt p q) : Pr r K θ i = K i ∪ ry r (a (fl i)) (θ i) := by
  ext z; constructor
  · rintro (h | h)
    exacts [Or.inl h, Or.inr (on_ry h)]
  · rintro (h | rfl | ⟨t, ht, rfl⟩)
    exacts [Or.inl h, Or.inl (H.mem i), Or.inr ⟨t, ht, rfl⟩]

lemma fw_eq (l : Pt p q) : Fw r K θ l = Flw K (fl l) ∪ ry r (a (fl l)) (θ l) := by
  ext z; constructor
  · rintro (h | h)
    exacts [Or.inl h, Or.inr (on_ry h)]
  · rintro (h | rfl | ⟨t, ht, rfl⟩)
    exacts [Or.inl h, Or.inl (mem_flw.2 ⟨l, rfl, H.mem l⟩), Or.inr ⟨t, ht, rfl⟩]

lemma pr_closed (i : Pt p q) : IsClosed (Pr r K θ i) :=
  by rw [pr_eq H]; exact (H.cpt i).isClosed.union (H.closed i)
lemma pr_conn (i : Pt p q) : IsPreconnected (Pr r K θ i) := by
  rw [pr_eq H]; exact (H.conn i).isPreconnected.union _ (H.mem i) (Or.inl rfl) (H.ex.ry_conn
      (H.land i))
lemma pr_unb (i : Pt p q) : ¬Bornology.IsBounded (Pr r K θ i) := fun hb =>
  ry_unb' H _ _ (hb.subset (by rw [pr_eq H]; exact subset_union_right))

lemma fw_closed (l : Pt p q) : IsClosed (Fw r K θ l) :=
  by rw [fw_eq H]; exact (flw_cpt H _).isClosed.union (H.closed l)
lemma fw_conn (l : Pt p q) : IsPreconnected (Fw r K θ l) := by
  rw [fw_eq H]; exact
    (flw_conn H _).union _ (mem_flw.2 ⟨l, rfl, H.mem l⟩) (Or.inl rfl)
      (H.ex.ry_conn (H.land l))
lemma fw_unb (l : Pt p q) : ¬Bornology.IsBounded (Fw r K θ l) := fun hb =>
  ry_unb' H _ _ (hb.subset (by rw [fw_eq H]; exact subset_union_right))

lemma pr_fw {i l : Pt p q} (h : fl i ≠ fl l) : Disjoint (Pr r K θ i) (Fw r K θ l) := by
  refine disjoint_left.2 ?_
  rintro z (h1 | ⟨t, ht, rfl⟩) (h2 | h2)
  · exact flw_disj H h h1 h2
  · obtain ⟨t, ht, rfl⟩ := h2; exact ray_fill H _ ht (H.sub i h1)
  · exact ray_fill H _ ht (flw_sub H _ h2)
  · exact h (congrArg fl (H.on_inj ⟨t, ht, rfl⟩ h2))

/-- the outer part of a ray is closed -/
lemma tail_closed (x : ℝ) {t₀ : ℝ} (h0 : 0 < t₀) : IsClosed (r x '' Ici t₀) :=
  by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨T, hT⟩ := H.ex.inf (ball z 1) isBounded_ball
  have hc : IsClosed (r x '' Icc t₀ (max t₀ T)) :=
    (isCompact_Icc.image_of_continuousOn
        ((H.ex.cray x).mono fun t ht => h0.trans_le ht.1)).isClosed
  by_contra hcon
  obtain ⟨w, ⟨h2, h3⟩, t, ht, rfl⟩ :=
    _root_.mem_closure_iff.1 hz _ (isOpen_ball.inter hc.isOpen_compl)
      ⟨mem_ball_self one_pos, fun h => hcon (image_mono Icc_subset_Ici_self h)⟩
  rcases le_total t (max t₀ T) with h4 | h4
  · exact h3 ⟨t, ⟨ht, h4⟩, rfl⟩
  · exact hT x t ((le_max_right _ _).trans h4) (h0.trans_le ht) h2

lemma off_on {l : Pt p q} {φ t : ℝ} (hφ : φ ∈ Ioo (θ l) (θ l + 1)) (ht : 0 < t) :
    ¬On r θ l (r φ t) := fun h =>
  by
  obtain ⟨n, hn⟩ := (on_iff H.ex ht).1 h
  have := noint (x := θ l) (x' := φ) (abs_lt.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hn
  rw [this] at hn
  exact hφ.1.ne' (by simpa only [Int.cast_zero, add_zero] using hn)

/-- an angle of another ray, modulo `1` -/
lemma ang_sct {i l : Pt p q} (h : i ≠ l) : ∃ n : ℤ, θ i + n ∈ Ioo (θ l) (θ l + 1) := by
  refine ⟨-⌊θ i - θ l⌋, lt_of_le_of_ne ?_ fun e => h (H.ang_inj i l ⌊θ i - θ l⌋ ?_), ?_⟩
  · push_cast; linarith [Int.floor_le (θ i - θ l)]
  · push_cast at e; linarith
  · push_cast; linarith [Int.lt_floor_add_one (θ i - θ l)]

lemma wf_conn (l : Pt p q) : IsPreconnected (Wf r K θ l) :=
  by
  have h1 : IsPreconnected (Sct r θ l) :=
    H.ex.pre (isPreconnected_Ioo.prod isPreconnected_Ioi) (prod_mono_left (subset_univ _))
  have m0 : r (θ l + 1 / 2) 1 ∈ Sct r θ l :=
    ⟨(θ l + 1 / 2, 1), ⟨⟨by linarith, by linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
  refine isPreconnected_of_forall (r (θ l + 1 / 2) 1) fun z hz => ?_
  rcases mem_wf.1 hz with h | ⟨i, hi, h⟩
  · exact ⟨_, subset_union_left, m0, h, h1⟩
  · obtain ⟨n, hn⟩ := ang_sct H (i := i) (l := l) fun e => hi (congrArg fl e)
    refine
      ⟨Sct r θ l ∪ Pr r K θ i,
        union_subset subset_union_left fun w hw => mem_wf.2 (Or.inr ⟨i, hi, hw⟩), Or.inl m0,
        Or.inr h,
        h1.union (r (θ i) 1) ⟨(θ i + n, 1), ⟨hn, mem_Ioi.2 one_pos⟩, H.ex.add _ _ one_pos⟩
          (Or.inr ⟨1, one_pos, rfl⟩) (pr_conn H i)⟩

lemma wf_off {l : Pt p q} {z : ℂ} (hz : z ∈ Wf r K θ l) :
    ∃ G : Set ℂ,
      z ∈ G ∧
        IsClosed G ∧ IsPreconnected G ∧ ¬Bornology.IsBounded G ∧ Disjoint G (Fw r K θ l) :=
  by
  rcases mem_wf.1 hz with ⟨⟨φ, t⟩, ⟨hφ, ht⟩, rfl⟩ | ⟨i, hi, h⟩
  · replace ht : 0 < t := ht
    refine
      ⟨r φ '' Ici t, ⟨t, self_mem_Ici, rfl⟩, tail_closed H φ ht,
        isPreconnected_Ici.image _ ((H.ex.cray φ).mono fun u hu => ht.trans_le hu),
        fun hb => ?_, disjoint_left.2 ?_⟩
    · obtain ⟨T, hT⟩ := H.ex.inf _ hb
      exact
        hT φ (max T t) (le_max_left _ _) (ht.trans_le (le_max_right _ _))
          ⟨_, mem_Ici.2 (le_max_right _ _), rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ (h | h)
      · exact ray_fill H _ (ht.trans_le hu) (flw_sub H _ h)
      · exact off_on H hφ (ht.trans_le hu) h
  · exact ⟨_, h, pr_closed H i, pr_conn H i, pr_unb H i, pr_fw H hi⟩

omit [NeZero p] [NeZero q] H in
lemma fw_wf {l m : Pt p q} (h : fl m ≠ fl l) : Fw r K θ m ⊆ Wf r K θ l := by
  rintro z (hz | hz)
  · obtain ⟨i, hi, hz⟩ := mem_flw.1 hz; exact mem_wf.2 (Or.inr ⟨i, hi ▸ h, Or.inl hz⟩)
  · exact mem_wf.2 (Or.inr ⟨m, h, Or.inr hz⟩)

/-- the logarithms of `w - z`, `z` in the flower of `l` or on the ray `l` -/
lemma famL (l : Pt p q) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z ∈ Fw r K θ l, ContinuousOn (Φ z) (Wf r K θ l)) ∧
        (∀ w ∈ Wf r K θ l, ContinuousOn (fun z => Φ z w) (Fw r K θ l)) ∧
          ∀ z ∈ Fw r K θ l, ∀ w ∈ Wf r K θ l, exp (Φ z w) = w - z :=
  fam (fw_closed H l) (fw_conn H l) (fw_unb H l) (wf_conn H l) fun _ hw => wf_off H hw

/-- the values of the two logarithms at a pair of points of two flowers differ by a constant
-/
lemma kap {l m : Pt p q} (h : fl l ≠ fl m) {Φ Ψ : ℂ → ℂ → ℂ}
    (f1 : ∀ z ∈ Fw r K θ l, ContinuousOn (Φ z) (Wf r K θ l))
    (f2 : ∀ w ∈ Wf r K θ l, ContinuousOn (fun z => Φ z w) (Fw r K θ l))
    (f3 : ∀ z ∈ Fw r K θ l, ∀ w ∈ Wf r K θ l, exp (Φ z w) = w - z)
    (g1 : ∀ z ∈ Fw r K θ m, ContinuousOn (Ψ z) (Wf r K θ m))
    (g2 : ∀ w ∈ Wf r K θ m, ContinuousOn (fun z => Ψ z w) (Fw r K θ m))
    (g3 : ∀ z ∈ Fw r K θ m, ∀ w ∈ Wf r K θ m, exp (Ψ z w) = w - z) {z z' w w' : ℂ}
    (hz : z ∈ Fw r K θ l) (hz' : z' ∈ Fw r K θ l) (hw : w ∈ Fw r K θ m)
    (hw' : w' ∈ Fw r K θ m) : Φ z w - Ψ w z = Φ z' w' - Ψ w' z' :=
  by
  have s1 := fw_wf (r := r) (K := K) (θ := θ) h;
  have s2 := fw_wf (r := r) (K := K) (θ := θ) h.symm
  have e : ∀ z ∈ Fw r K θ l, ∀ w ∈ Fw r K θ m, exp (Φ z w - Ψ w z) = -1 := fun z hz w hw =>
    by
    have h1 := f3 z hz w (s2 hw); have h2 := g3 w hw z (s1 hz)
    have h3 : z - w ≠ 0 := h2 ▸ exp_ne_zero _
    rw [exp_sub, h1, h2, div_eq_iff h3]; ring
  have h1 :=
    int_const (fw_conn H m) (f := fun w => Φ z w - Ψ w z)
      (((f1 z hz).mono s2).sub (g2 z (s1 hz))) (-1) (e z hz) hw hw'
  have h2 :=
    int_const (fw_conn H l) (f := fun z => Φ z w' - Ψ w' z)
      ((f2 w' (s2 hw')).sub ((g1 w' hw').mono s1)) (-1) (fun z hz => e z hz w' hw') hz hz'
  exact h1.trans h2
end

/-! ## Counting a letter -/
/-- the exponent sum of the letter `l` -/
def ex {α : Type*} [DecidableEq α] (l : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = l then Multiplicative.ofAdd 1 else 1

omit [NeZero p] [NeZero q] in
lemma fl_surj : Function.Surjective (fl (p := p) (q := q)) := ZMod.castHom_surjective _

omit [NeZero p] [NeZero q] in
/-- an aligned curve crosses the rays of the other flowers `0` times -/
lemma okay_ex {σ : Cl p q} (h : Okay σ) {l : Pt p q} (h1 : fl σ.k ≠ fl l)
    (h2 : fl σ.k' ≠ fl l) : ex l σ.w = 1 :=
  by
  let s : ZMod p → Pt p q := fun j => if j = fl l then l else Function.surjInv fl_surj j
  have hs : ∀ j, fl (s j) = j := fun j =>
    by
    simp only [s]; split_ifs with h
    · exact h.symm
    · exact Function.surjInv_eq fl_surj j
  obtain ⟨m, n, e⟩ := h s hs
  have h3 : (ex (fl l)).comp (proj s) = ex l :=
    by
    ext i
    simp only [MonoidHom.comp_apply, proj, ex, FreeGroup.lift_apply_of]
    by_cases hi : i = l
    · subst hi; simp [s]
    · by_cases hj : fl i = fl l
      · have : s (fl i) ≠ i := by rw [hj]; simp only [s, ite_true]; exact fun e => hi e.symm
        simp [this, hi]
      · by_cases h4 : s (fl i) = i <;> simp [h4, hi, hj]
  rw [← h3, MonoidHom.comp_apply, e, map_mul, map_zpow, map_zpow]
  simp [ex, h1, h2]

section
variable (H : NestP c r p q K a θ)
include H

/--
**the change of a logarithm along a curve that crosses the ray `l` algebraically `0` times**
-/
theorem turn {l k k' : Pt p q} {γ : ℝ → ℂ} {w : FL p q} (hγ : Crv K a k k' γ)
    (hw : Wd r θ γ w) (hk : fl k ≠ fl l) (hk' : fl k' ≠ fl l) (h0 : ex l w = 1) {z : ℂ}
    (hz : z ∈ Flw K (fl l)) {Φ : ℂ → ℂ} (Φ1 : ContinuousOn Φ (Wf r K θ l))
    (Φ2 : ∀ w ∈ Wf r K θ l, exp (Φ w) = w - z) {M : ℝ → ℂ} (M1 : ContinuousOn M (Icc 0 1))
    (M2 : ∀ t ∈ Icc (0 : ℝ) 1, exp (M t) = γ t - z) : M 1 - M 0 = Φ (γ 1) - Φ (γ 0) :=
  by
  obtain ⟨L, d, -, L1, L2, L3⟩ :=
    cut' H.ex (flw_cpt H (fl l)) (flw_conn H _) (flw_sub H _) hz
      (mem_flw.2 ⟨l, rfl, H.mem l⟩) (H.land l)
  obtain ⟨W, hW, W0, W1⟩ := hw
  replace hW := (rdr_iff H.ex).1 hW
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have off : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Flw K (fl l) := fun t ht =>
    by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact flw_disj H hk hγ.start
    rcases ht.2.eq_or_lt with rfl | h2
    · exact flw_disj H hk' hγ.stop
    exact fun h => by obtain ⟨i, -, h⟩ := mem_flw.1 h; exact hγ.off t ⟨h1, h2⟩ i h
  let e : ℝ → ℤ := fun t => Multiplicative.toAdd (ex l (W t))
  have key :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ t' in 𝓝[Icc 0 1] t,
        M t - L (γ t) + e t * (d * (2 * π * I)) =
          M t' - L (γ t') + e t' * (d * (2 * π * I)) :=
    fun t ht => by
    have g1 := hW t ht
    have g2 : Tendsto γ (𝓝[Icc 0 1] t) (𝓝 (γ t)) := hγ.cont t ht
    by_cases ho : On r θ l (γ t)
    · obtain ⟨u, hu, hγu⟩ := ho
      obtain ⟨Λ, q1, q2⟩ := L3 u hu
      rw [← hγu] at q1 q2
      have h1 : L (γ t) = Λ (γ t) := q2.self_of_nhds.2.2 (on_npl H.ex ⟨u, hu, hγu⟩)
      have h2 :=
        int_locF (f := fun t' => M t' - Λ (γ t'))
          ((M1 t ht).tendsto.sub (q1.tendsto.comp g2))
          (exp_diff (by rw [M2 t ht, q2.self_of_nhds.1]))
          (by
            filter_upwards [self_mem_nhdsWithin, g2.eventually q2] with t' h3 h4 using
              exp_diff (by rw [M2 t' h3, h4.1]))
      filter_upwards [g1, h2, g2.eventually q2] with t' h3 h4 h5
      have h6 := h3.1 l ⟨u, hu, hγu⟩
      by_cases h7 : Pl r θ l (γ t')
      · have h8 : e t' = e t + 1 := by simp only [e]; rw [h6,
        ite_eq_left h7, map_mul, toAdd_mul]; simp [ex]
        rw [h8, h5.2.1 h7, h1]; push_cast; linear_combination -h4
      · have h8 : e t' = e t := by simp only [e]; rw [h6, ite_eq_right h7]
        rw [h8, h5.2.2 h7, h1]; linear_combination -h4
    · have q1 := L2 (γ t) (off t ht) fun ⟨u, hu, e⟩ => ho ⟨u, hu, e.symm⟩
      have h2 :=
        int_locF (f := fun t' => M t' - L (γ t'))
          ((M1 t ht).tendsto.sub (q1.tendsto.comp g2))
          (exp_diff (by rw [M2 t ht, L1 _ (off t ht)]))
          (by
            filter_upwards [self_mem_nhdsWithin] with t' h3 using
              exp_diff (by rw [M2 t' h3, L1 _ (off t' h3)]))
      filter_upwards [g1, h2] with t' h3 h4
      have h8 : e t' = e t := by
        simp only [e]
        by_cases hi : ∃ i, On r θ i (γ t)
        · obtain ⟨i, hi⟩ := hi
          have hil : i ≠ l := fun e => ho (e ▸ hi)
          rw [h3.1 i hi]; split_ifs
          · rw [map_mul]; simp [ex, hil]
          · rfl
        · push Not at hi; rw [h3.2 hi]
      rw [h8]; linear_combination -h4
  have h1 :=
    isPreconnected_Icc.induction₂
      (fun t t' =>
        M t - L (γ t) + e t * (d * (2 * π * I)) =
          M t' - L (γ t') + e t' * (d * (2 * π * I)))
      key (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) m0 m1
  have e0 : e 0 = 0 := by simp only [e]; rw [W0, map_one, toAdd_one]
  have e1 : e 1 = 0 := by simp only [e]; rw [W1, h0, toAdd_one]
  have w0 : γ 0 ∈ Wf r K θ l := mem_wf.2 (Or.inr ⟨k, hk, Or.inl hγ.start⟩)
  have w1 : γ 1 ∈ Wf r K θ l := mem_wf.2 (Or.inr ⟨k', hk', Or.inl hγ.stop⟩)
  have hWL : ∀ w ∈ Wf r K θ l, w ∉ Fw r K θ l := fun w hw => by
    obtain ⟨G, h1, -, -, -, h5⟩ := wf_off H hw; exact disjoint_left.1 h5 h1
  have h2 :=
    ArmLoop.log_unique (wf_conn H l) (L₁ := L) (L₂ := Φ)
      (fun w hw =>
        (L2 w (fun h => hWL w hw (Or.inl h)) fun ⟨u, hu, e⟩ =>
            hWL w hw (Or.inr ⟨u, hu, e.symm⟩)).continuousWithinAt)
      Φ1 (fun w hw => by rw [L1 w fun h => hWL w hw (Or.inl h), Φ2 w hw]) w0 w1
  rw [e0, e1] at h1; push_cast at h1
  linear_combination h2 - h1

/-- the logarithm at infinity -/
lemma ell :
    ∃ (l : ℝ × ℝ → ℂ) (κ : ℂ),
      ContinuousOn l {x | x.1 < x.2 ∧ x.2 < x.1 + 1} ∧
        (∀ x ∈ {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 < x.1 + 1}, exp (l x) = r x.2 1 - r x.1 1) ∧
          κ ≠ 0 ∧ ∀ φ ψ, φ < ψ → ψ < φ + 1 → l (ψ, φ + 1) = l (φ, ψ) + κ :=
  by
  set U : Set (ℝ × ℝ) := {x | x.1 < x.2 ∧ x.2 < x.1 + 1} with hU
  have cU : Convex ℝ U :=
    by
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h3, h4⟩ s t hs ht hst
    simp only at h1 h2 h3 h4
    have key : ∀ A B : ℝ, 0 < A → 0 < B → 0 < s * A + t * B := fun A B hA hB =>
      by
      rcases hs.eq_or_lt with rfl | hs'
      · have : t = 1 := by linarith
        subst this; linarith
      · have := mul_pos hs' hA; have := mul_nonneg ht hB.le; linarith
    constructor
    · have := key (y - x) (y' - x') (by linarith) (by linarith)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul];
      nlinarith
    · have := key (x + 1 - y) (x' + 1 - y') (by linarith) (by linarith)
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul];
      nlinarith
  have oU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_fst.add continuous_const))
  have cr : Continuous fun x : ℝ => r x 1 :=
    H.ex.cont.comp_continuous (f := fun x : ℝ => (x, (1 : ℝ))) (by fun_prop) fun x =>
      ⟨mem_univ _, mem_Ioi.2 one_pos⟩
  have hU0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ U := ⟨by norm_num, by norm_num⟩
  obtain ⟨l, l1, l2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (cU.isSimplyConnected ⟨_, hU0⟩) oU (g :=
      fun x : ℝ × ℝ => r x.2 1 - r x.1 1)
      ((cr.comp continuous_snd).sub (cr.comp continuous_fst)).continuousOn
      (by
        rintro ⟨x, hx, e⟩
        obtain ⟨-, n, hn⟩ := (H.ex.inj _ _ _ _ one_pos one_pos).1 (sub_eq_zero.1 e).symm
        have := noint (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hn
        rw [this] at hn; simp at hn; linarith [hx.1])
  replace l2 : ∀ x ∈ U, exp (l x) = r x.2 1 - r x.1 1 := fun x hx => l2 hx
  have m : MapsTo (fun x : ℝ × ℝ => (x.2, x.1 + 1)) U U := fun x hx =>
    ⟨hx.2, by have := hx.1; simp only; linarith⟩
  have e : ∀ x ∈ U, exp (l (x.2, x.1 + 1) - l x) = -1 := fun x hx =>
    by
    have h1 := l2 _ (m hx); have h2 := l2 x hx
    have h3 : r (x.1 + 1) 1 = r x.1 1 := by have := H.ex.add x.1 1 one_pos; push_cast at this; exact
      this
    have h4 : r x.2 1 - r x.1 1 ≠ 0 := h2 ▸ exp_ne_zero _
    simp only at h1; rw [exp_sub, h1, h2, h3, div_eq_iff h4]; ring
  refine
    ⟨l, l ((1 / 2 : ℝ), (0 : ℝ) + 1) - l ((0 : ℝ), (1 / 2 : ℝ)), l1, l2, fun h => ?_,
      fun φ ψ h1 h2 => ?_⟩
  · have := e _ hU0; simp only at this; rw [h, exp_zero] at this; norm_num at this
  · have :=
      int_const cU.isPreconnected (f := fun x : ℝ × ℝ => l (x.2, x.1 + 1) - l x)
        ((l1.comp (by fun_prop) m).sub l1) (-1) e (x := (φ, ψ)) ⟨h1, h2⟩ hU0
    simp only at this; linear_combination this

/-- the logarithm of the flower `l`, at infinity -/
lemma at_inf {l : Pt p q} {n : ℤ} {x ψ ψ' : ℝ} (hx : x = θ l + n) (h : ψ ∈ Ioo x (x + 1))
    (h' : ψ' ∈ Ioo x (x + 1)) {Φ : ℂ → ℂ → ℂ}
    (f1 : ∀ z ∈ Fw r K θ l, ContinuousOn (Φ z) (Wf r K θ l))
    (f3 : ∀ z ∈ Fw r K θ l, ∀ w ∈ Wf r K θ l, exp (Φ z w) = w - z) {e : ℝ × ℝ → ℂ}
    (e1 : ContinuousOn e {x | x.1 < x.2 ∧ x.2 < x.1 + 1})
    (e2 : ∀ x ∈ {x : ℝ × ℝ | x.1 < x.2 ∧ x.2 < x.1 + 1}, exp (e x) = r x.2 1 - r x.1 1) :
    Φ (r x 1) (r ψ' 1) - Φ (r x 1) (r ψ 1) = e (x, ψ') - e (x, ψ) :=
  by
  have cr : Continuous fun x : ℝ => r x 1 :=
    H.ex.cont.comp_continuous (f := fun x : ℝ => (x, (1 : ℝ))) (by fun_prop) fun x =>
      ⟨mem_univ _, mem_Ioi.2 one_pos⟩
  have hF : r x 1 ∈ Fw r K θ l := Or.inr ((on_iff H.ex one_pos).2 ⟨n, hx⟩)
  have hW : MapsTo (fun ψ : ℝ => r ψ 1) (Ioo x (x + 1)) (Wf r K θ l) := fun ψ hψ =>
    mem_wf.2
      (Or.inl
        ⟨(ψ + (-n : ℤ), 1),
          ⟨⟨by push_cast; linarith [hψ.1], by push_cast; linarith [hψ.2]⟩,
            mem_Ioi.2 one_pos⟩,
          H.ex.add _ _ one_pos⟩)
  exact
    ArmLoop.log_unique isPreconnected_Ioo (L₁ := fun ψ => Φ (r x 1) (r ψ 1)) (L₂ := fun ψ =>
      e (x, ψ)) ((f1 _ hF).comp cr.continuousOn hW)
      (e1.comp (by fun_prop) fun ψ hψ => ⟨hψ.1, hψ.2⟩)
      (fun ψ hψ => by rw [f3 _ hF _ (hW hψ), e2 (x, ψ) ⟨hψ.1, hψ.2⟩]) h h'

omit [NeZero p] [NeZero q] H in
/-- a logarithm on the square -/
lemma square {γ γ' : ℝ → ℂ} (h1 : ContinuousOn γ (Icc 0 1)) (h2 : ContinuousOn γ' (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ≠ γ' t) :
    ∃ Λ : ℝ × ℝ → ℂ,
      Continuous Λ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, exp (Λ (s, t)) = γ s - γ' t :=
  by
  let P : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hP : ∀ s, P s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).property
  have cP : Continuous P := continuous_subtypeVal.comp continuous_projIcc
  have eP : ∀ s ∈ Icc (0 : ℝ) 1, P s = s := fun s hs => by
    simp only [P]
    rw [projIcc_of_mem _ hs]
  obtain ⟨Λ, l1, l2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set (ℝ × ℝ)))
      (convex_univ.isSimplyConnected ⟨0, mem_univ _⟩) isOpen_univ (g := fun x : ℝ × ℝ =>
      γ (P x.1) - γ' (P x.2))
      (((h1.comp_continuous cP hP).comp continuous_fst).sub
          ((h2.comp_continuous cP hP).comp continuous_snd)).continuousOn
      (by rintro ⟨x, -, e⟩; exact h _ (hP _) _ (hP _) (sub_eq_zero.1 e))
  refine ⟨Λ, continuousOn_univ.1 l1, fun s hs t ht => ?_⟩
  have := l2 (mem_univ (s, t)); simp only [Function.comp_apply, eP s hs, eP t ht] at this;
  exact this

/-- **(S5).** Aligned classes that cross in the picture cross. `l₁, …, l₄` are rays of the four
flowers, in cyclic order. -/
theorem starCross {σ σ' : Cl p q} {γ γ' : ℝ → ℂ} (h : InC r K a θ γ σ) (h' : InC r K a θ γ' σ')
    (hσ : Okay σ) (hσ' : Okay σ') {l₁ l₂ l₃ l₄ : Pt p q} (f1 : fl l₁ = fl σ.k) (f2 : fl l₂ =
    fl σ'.k) (f3 : fl l₃ = fl σ.k')
    (f4 : fl l₄ = fl σ'.k') (hn : [fl σ.k, fl σ'.k, fl σ.k', fl σ'.k'].Nodup) {n₁ n₂ n₃ n₄ : ℤ}
        (h12 : θ l₁ + n₁ < θ l₂ + n₂) (h23 : θ l₂ + n₂ < θ l₃ + n₃) (h34 : θ l₃ + n₃ < θ l₄ + n₄)
        (h41 : θ l₄ + n₄ < θ l₁ + n₁ + 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = γ' t := by
  by_contra hcon
  push Not at hcon
  rw [← f1, ← f2, ← f3, ← f4] at hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := hn
  obtain ⟨Λ, Λ1, Λ2⟩ := square h.1.cont h'.1.cont hcon
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨A, A1, A2, A3⟩ := famL H l₁
  obtain ⟨C, C1, C2, C3⟩ := famL H l₂
  obtain ⟨B, B1, B2, B3⟩ := famL H l₃
  obtain ⟨D, D1, D2, D3⟩ := famL H l₄
  -- the ends
  have a0 : γ 0 ∈ Flw K (fl l₁) := mem_flw.2 ⟨σ.k, f1.symm, h.1.start⟩
  have b0 : γ 1 ∈ Flw K (fl l₃) := mem_flw.2 ⟨σ.k', f3.symm, h.1.stop⟩
  have c0 : γ' 0 ∈ Flw K (fl l₂) := mem_flw.2 ⟨σ'.k, f2.symm, h'.1.start⟩
  have d0 : γ' 1 ∈ Flw K (fl l₄) := mem_flw.2 ⟨σ'.k', f4.symm, h'.1.stop⟩
  -- the four sides
  have s1 := turn H h.1 h.2 (l := l₂) (by rwa [← f1]) (by rw [← f3]; exact Ne.symm d23)
      (okay_ex hσ (by rwa [← f1]) (by rw [← f3]; exact Ne.symm d23)) c0 (C1 _ (Or.inl c0))
      (C3 _ (Or.inl c0)) (M := fun s => Λ (s, 0))
    (by fun_prop) fun s hs => Λ2 s hs 0 m0
  have s2 := turn H h.1 h.2 (l := l₄) (by rwa [← f1]) (by rwa [← f3]) (okay_ex hσ (by rwa [← f1])
      (by rwa [← f3])) d0 (D1 _ (Or.inl d0)) (D3 _ (Or.inl d0)) (M := fun s => Λ (s, 1))
    (by fun_prop) fun s hs => Λ2 s hs 1 m1
  have s3 := turn H h'.1 h'.2 (l := l₁) (by rw [← f2]; exact Ne.symm d12)
      (by rw [← f4]; exact Ne.symm d14) (okay_ex hσ' (by rw [← f2]; exact Ne.symm d12)
      (by rw [← f4]; exact Ne.symm d14)) a0 (A1 _ (Or.inl a0)) (A3 _ (Or.inl a0))
    (M := fun t => Λ (0, t) + π * I) (by fun_prop)
      fun t ht => by rw [exp_add, Λ2 0 m0 t ht, exp_pi_mul_I]; ring
  have s4 := turn H h'.1 h'.2 (l := l₃) (by rwa [← f2]) (by rw [← f4]; exact Ne.symm d34)
      (okay_ex hσ' (by rwa [← f2]) (by rw [← f4]; exact Ne.symm d34)) b0 (B1 _ (Or.inl b0))
      (B3 _ (Or.inl b0))
    (M := fun t => Λ (1, t) + π * I) (by fun_prop)
      fun t ht => by rw [exp_add, Λ2 1 m1 t ht, exp_pi_mul_I]; ring
  -- the four corners go to infinity
  set x₁ := θ l₁ + n₁ with hx₁
  set x₂ := θ l₂ + n₂ with hx₂
  set x₃ := θ l₃ + n₃ with hx₃
  set x₄ := θ l₄ + n₄ with hx₄
  have p1 : r x₁ 1 ∈ Fw r K θ l₁ := Or.inr ((on_iff H.ex one_pos).2 ⟨n₁, rfl⟩)
  have p2 : r x₂ 1 ∈ Fw r K θ l₂ := Or.inr ((on_iff H.ex one_pos).2 ⟨n₂, rfl⟩)
  have p3 : r x₃ 1 ∈ Fw r K θ l₃ := Or.inr ((on_iff H.ex one_pos).2 ⟨n₃, rfl⟩)
  have p4 : r x₄ 1 ∈ Fw r K θ l₄ := Or.inr ((on_iff H.ex one_pos).2 ⟨n₄, rfl⟩)
  have k1 := kap H d12 A1 A2 A3 C1 C2 C3 (Or.inl a0) p1 (Or.inl c0) p2
  have k2 := kap H d14 A1 A2 A3 D1 D2 D3 (Or.inl a0) p1 (Or.inl d0) p4
  have k3 := kap H d23 C1 C2 C3 B1 B2 B3 (Or.inl c0) p2 (Or.inl b0) p3
  have k4 := kap H d34 B1 B2 B3 D1 D2 D3 (Or.inl b0) p3 (Or.inl d0) p4
  -- the logarithm at infinity
  obtain ⟨e, κ, e1, e2, hκ, e3⟩ := ell H
  have q1 := at_inf H (ψ := x₂) (ψ' := x₄) hx₁ ⟨h12, by linarith⟩ ⟨by linarith, h41⟩ A1 A3 e1 e2
  have q2 := at_inf H (ψ := x₁ + 1) (ψ' := x₃) hx₂ ⟨by linarith, by linarith⟩ ⟨h23, by linarith⟩
      C1 C3 e1 e2
  have q3 := at_inf H (ψ := x₂ + 1) (ψ' := x₄) hx₃ ⟨by linarith, by linarith⟩ ⟨h34, by linarith⟩
      B1 B3 e1 e2
  have q4 := at_inf H (ψ := x₁ + 1) (ψ' := x₃ + 1) hx₄ ⟨by linarith, by linarith⟩ ⟨by linarith,
      by linarith⟩ D1 D3 e1 e2
  have per : ∀ x : ℝ, r (x + 1) 1 = r x 1 := fun x => by
    have hper := H.ex.add x 1 one_pos
    push_cast at hper
    exact hper
  rw [per] at q2 q3; rw [per, per] at q4
  have t1 := e3 x₁ x₂ h12 (by linarith); have t2 := e3 x₂ x₃ h23 (by linarith)
  have t3 := e3 x₃ x₄ h34 (by linarith); have t4 := e3 x₁ x₄ (by linarith) h41
  rw [t1] at q2; rw [t2] at q3; rw [t3, t4] at q4
  refine hκ ?_
  have : 2 * κ = 0 := by linear_combination s1 - s2 - s3 + s4 + k1 - k2 + k3 + k4 - q1 + q2 + q3 -
      q4
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/--
`StarCross` as in the blueprint: the angles are only assumed to land at the cusps. (`all`: field
of `Nest`.)
-/
theorem starCross' {σ σ' : Cl p q} {γ γ' : ℝ → ℂ}
    (all : ∀ x j, Ld r x (a j) → ∃ i, fl i = j ∧ ∃ n : ℤ, x = θ i + n) (h : InC r K a θ γ σ)
    (h' : InC r K a θ γ' σ') (hσ : Okay σ) (hσ' : Okay σ')
    (hx :
      ∃ x₁ x₂ x₃ x₄ : ℝ,
        Ld r x₁ (a (fl σ.k)) ∧
          Ld r x₂ (a (fl σ'.k)) ∧
            Ld r x₃ (a (fl σ.k')) ∧
              Ld r x₄ (a (fl σ'.k')) ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₁ + 1)
    (hn : [fl σ.k, fl σ'.k, fl σ.k', fl σ'.k'].Nodup) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = γ' t :=
  by
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h12, h23, h34, h41⟩ := hx
  obtain ⟨l₁, f1, n₁, rfl⟩ := all _ _ h1
  obtain ⟨l₂, f2, n₂, rfl⟩ := all _ _ h2
  obtain ⟨l₃, f3, n₃, rfl⟩ := all _ _ h3
  obtain ⟨l₄, f4, n₄, rfl⟩ := all _ _ h4
  exact starCross H h h' hσ hσ' f1 f2 f3 f4 hn h12 h23 h34 h41
end
end MLC.Ga
