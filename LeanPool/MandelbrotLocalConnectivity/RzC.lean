/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzB
public import LeanPool.MandelbrotLocalConnectivity.ReM

/-! # `Re.Deliver`, III: paths made of rays

* `Rl c α θ u`: the ray `θ` with its landing point `α`, continuous in `u ∈ ℝ`; `dn` = down the ray
  to `α`; `sgm p q` = the straight segment in (angle, potential);
* `Lnd` calculus: `can_l`, `can_r`, `cat_const`, `Lnd.rv`, `rev_cat`;
* `hpl`: **two paths of rays with the same ends are homotopic**, if both have positive potential
  before the end and arrive along the last ray; `vert`: down to the landing point and up the same
  ray;
* `al`, `rr`, `dd'`, `DD`: the base points, the ray of an access, the path from the base point of
  one level to one of the next level, and `l` such paths in a row;
* `dd'_form`: `dd'` is `f^(k-1)` of a path in the sheet `Bus.shd`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)
open MLC.PBw (Lnd cat)
open MLC.Re (rev far i0 i1 cat0 cat1 cat_mem cat_mem' lnd_refl catOn)

noncomputable section
namespace MLC.Rz

/-! ## 1. Definitions -/

/-- the ray `θ` with the landing point `α` -/
def Rl (c α : ℂ) (θ u : ℝ) : ℂ := if u ≤ 0 then α else Rb c θ u
/-- down the ray `θ` from the potential `u` to the landing point `α` -/
def dn (c α : ℂ) (θ u t : ℝ) : ℂ := Rl c α θ ((1 - t) * u)
/-- the straight segment in (angle, potential) -/
def sgm (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))
/-- the base point of the petal `κ` of the level `N`, where the access `κ` lands -/
def al (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (N κ : ℕ) : ℂ := cu c (n (N + 1)) (y (N + 1)) κ
/-- the access `κ` of the level `N`, down from the potential `2^(κ-1) δ₀` -/
def rr (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (a : ℕ → ℕ → ℝ) (δ₀ : ℝ) (N κ : ℕ) : ℝ → ℂ :=
  dn c (al c n y N κ) (a N κ) (2 ^ (κ - 1) * δ₀)
/-- the height of the path `dd'` -/
def hh (n : ℕ → ℕ) (N lam : ℕ) : ℝ := 2 ^ (ptl (n (N + 1)) lam - 1) * (H₁ n N / 2)
/--
from the base point of the petal of `lam` in the level `N` to the base point of `lam` in the level
`N + 1`: up the ray of the access `pr N lam`, across, down the ray of the access `lam`
-/
def dd' (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (N lam : ℕ) :
    ℝ → ℂ :=
  cat (rev (dn c (al c n y N (pr N lam)) (a N (pr N lam)) (hh n N lam)))
    (cat (fun t => far c (sgm (a N (pr N lam), hh n N lam) (a (N + 1) lam, hh n N lam) t))
      (dn c (al c n y (N + 1) lam) (a (N + 1) lam) (hh n N lam)))
/--
`l` paths in a row: from the base point of `prs pr N l κ` in the level `N` to that of `κ` in the
level `N + l`
-/
def DD (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (N : ℕ) :
    ℕ → ℕ → ℝ → ℂ
  | 0, κ => fun _ => al c n y N κ
  | l + 1, κ => cat (DD c n y pr a N l (pr (N + l) κ)) (dd' c n y pr a (N + l) κ)

/-! ## 2. Calculus -/

section calculus
variable {P : Set ℂ} {α β γ δ : ℝ → ℂ}

lemma rev0 : rev γ 0 = γ 1 := by simp [rev]
lemma rev1 : rev γ 1 = γ 0 := by simp [rev]
lemma rev_cont (h : ContinuousOn γ (Icc 0 1)) : ContinuousOn (rev γ) (Icc 0 1) :=
  h.comp (f := fun t : ℝ => 1 - t) (by fun_prop) fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma rev_mem (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P) : ∀ t ∈ Icc (0 : ℝ) 1, rev γ t ∈ P :=
  fun t ht => h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma rev_rev : rev (rev γ) = γ := by funext t; simp [rev]
lemma ico {Q : ℝ → Prop} (h : ∀ t ∈ Icc (0 : ℝ) 1, Q t) : ∀ t ∈ Ico (0 : ℝ) 1, Q t :=
  fun t ht => h t (Ico_subset_Icc_self ht)

/-- `γ` along two functions of the parameter -/
lemma lnd_par {v v' : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P)
    (hc : ContinuousOn γ (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hv' : ContinuousOn v' (Icc 0 1)) (m : MapsTo v (Icc 0 1) (Icc 0 1))
    (m' : MapsTo v' (Icc 0 1) (Icc 0 1)) (e0 : v 0 = v' 0) (e1 : v 1 = v' 1) :
    Lnd P (γ ∘ v) (γ ∘ v') :=
  by
  have k :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) * v t + s * v' t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t ht => by
    have a := m ht; have b := m' ht
    exact ⟨by nlinarith [hs.1, hs.2, a.1, b.1], by nlinarith [hs.1, hs.2, a.2, b.2]⟩
  have c1 : ContinuousOn (fun q : ℝ × ℝ => v q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hv.comp continuousOn_snd fun q hq => hq.2
  have c2 : ContinuousOn (fun q : ℝ × ℝ => v' q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hv'.comp continuousOn_snd fun q hq => hq.2
  exact
    ⟨fun q => γ ((1 - q.1) * v q.2 + q.1 * v' q.2),
      hc.comp
        (((continuousOn_const.sub continuousOn_fst).mul c1).add (continuousOn_fst.mul c2))
        fun q hq => k _ hq.1 _ hq.2,
      fun t _ => by simp, fun s _ => by
        simp only [Function.comp_apply, ← e0, ← e1]
        exact ⟨congrArg γ (by ring), congrArg γ (by ring)⟩, fun s hs t ht =>
      h _ (k s hs t (Ico_subset_Icc_self ht))⟩

lemma cat_const (hc : ContinuousOn γ (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P) :
    Lnd P (cat γ fun _ => γ 1) γ :=
  by
  refine
    (lnd_par (v := fun t => min (2 * t) 1) (v' := id) h hc (by fun_prop) continuousOn_id
          (fun t ht => ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩)
          (fun t ht => ht) (by norm_num) (by norm_num)).congr
      (fun t ht => ?_) fun _ _ => rfl
  simp only [Function.comp_apply, PBw.cat]
  split_ifs with a
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

lemma const_cat (hc : ContinuousOn γ (Icc 0 1)) (h : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P) :
    Lnd P (cat (fun _ => γ 0) γ) γ :=
  by
  refine
    (Re.lnd_u (u := fun t => max 0 (2 * t - 1)) hc h (by fun_prop) (by norm_num)
          (by norm_num)
          (fun t ht => ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩)
          fun t ht => max_lt one_pos (by linarith [ht.2])).symm.congr
      (fun t ht => ?_) fun _ _ => rfl
  simp only [Function.comp_apply, PBw.cat]
  split_ifs with a
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

/-- the homotopy backwards -/
lemma rv (h : Lnd P α β) (h1 : α 1 ∈ P) : Lnd P (rev α) (rev β) :=
  by
  obtain ⟨k, k1, k2, k3, k4⟩ := h
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine
    ⟨fun q => k (q.1, 1 - q.2), k1.comp (by fun_prop) fun q hq => ⟨hq.1, hs _ hq.2⟩,
      fun t ht => k2 _ (hs t ht), fun s h => ?_, fun s h t ht => ?_⟩
  · simp only [sub_zero, sub_self, rev]; exact ⟨(k3 s h).2, (k3 s h).1⟩
  · rcases ht.1.eq_or_lt with a | a
    · rw [← a]; simp only [sub_zero]; rw [(k3 s h).2]; exact h1
    · exact k4 s h _ ⟨by linarith [ht.2], by linarith⟩

lemma rev_cat (e : α 1 = β 0) (t : ℝ) : rev (cat α β) t = cat (rev β) (rev α) t := by
  simp only [rev, PBw.cat]
  split_ifs with a b b
  · have : t = 1 / 2 := by linarith
    subst this; norm_num; exact e
  · congr 1; ring
  · congr 1; ring
  · linarith

/-- back and forth along `γ`, then `δ` -/
theorem can_r (h1 : ContinuousOn γ (Icc 0 1)) (h2 : ContinuousOn δ (Icc 0 1))
    (e : γ 0 = δ 0) (m1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P)
    (m2 : ∀ t ∈ Ico (0 : ℝ) 1, δ t ∈ P) : Lnd P (cat γ (cat (rev γ) δ)) δ :=
  by
  have a1 : Lnd P (cat γ (rev γ)) (fun _ => γ 0) :=
    by
    refine
      (lnd_par (v := fun t => min (2 * t) (2 - 2 * t)) (v' := fun _ => 0) m1 h1
            (by fun_prop) (by fun_prop)
            (fun t ht => ⟨le_min (by linarith [ht.1]) (by linarith [ht.2]), ?_⟩)
            (fun t _ => i0) (by norm_num) (by norm_num)).congr
        (fun t ht => ?_) fun _ _ => rfl
    · rcases le_total t (1 / 2) with a | a
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    · simp only [Function.comp_apply, PBw.cat, rev]
      split_ifs with a
      · rw [min_eq_left (by linarith)]
      · rw [min_eq_right (by linarith)]; congr 1; ring
  have r1 := rev_cont h1
  refine (Re.assoc h1 r1 h2 rev0.symm (rev1.trans e) m1 (rev_mem m1) m2).symm.trans ?_
  refine
    (a1.cat (lnd_refl h2 m2) (by rw [cat1, rev1, e])
          (by rw [cat1, rev1]; exact m1 0 i0)).trans
      ?_
  rw [e]; exact const_cat h2 m2

theorem can_l (h1 : ContinuousOn γ (Icc 0 1)) (h2 : ContinuousOn δ (Icc 0 1))
    (e : γ 1 = δ 0) (m1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P)
    (m2 : ∀ t ∈ Ico (0 : ℝ) 1, δ t ∈ P) : Lnd P (cat (rev γ) (cat γ δ)) δ :=
  by
  have := can_r (P := P) (rev_cont h1) h2 (rev0.trans e) (rev_mem m1) m2
  rwa [rev_rev] at this

end calculus

/-! ## 3. Rays -/

section rays
variable {c α : ℂ} {θ : ℝ}

lemma rl_pos {u : ℝ} (hu : 0 < u) : Rl c α θ u = Rb c θ u := ite_eq_right (not_le.2 hu)
lemma rl_zero : Rl c α θ 0 = α := ite_eq_left le_rfl

/-- the ray with the landing point is continuous -/
lemma rl_cont {S : Set ℂ} (X : Ex (Rb c) S) (h : Ld (Rb c) θ α) : Continuous (Rl c α θ) :=
  by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · exact
      continuousAt_const.congr
        (by
          filter_upwards [Iio_mem_nhds hu] with v hv using (ite_eq_left (le_of_lt hv)).symm)
  · rw [ContinuousAt, rl_zero, ← nhdsLE_sup_nhdsGT]
    refine
      Tendsto.sup
        (tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with v hv using (ite_eq_left hv).symm))
        (h.congr'
          (by filter_upwards [self_mem_nhdsWithin] with v hv using (rl_pos hv).symm))
  · exact
      ((X.cray θ).continuousAt (Ioi_mem_nhds hu)).congr
        (by filter_upwards [Ioi_mem_nhds hu] with v hv using (rl_pos hv).symm)

lemma dn_cont {S : Set ℂ} (X : Ex (Rb c) S) (h : Ld (Rb c) θ α) (u : ℝ) :
    Continuous (dn c α θ u) :=
  (rl_cont X h).comp (by fun_prop)
lemma dn0 {u : ℝ} (hu : 0 < u) : dn c α θ u 0 = Rb c θ u := by rw [dn, sub_zero, one_mul, rl_pos hu]
lemma dn1 {u : ℝ} : dn c α θ u 1 = α := by rw [dn, sub_self, zero_mul, rl_zero]
lemma dn_mem {P : Set ℂ} (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P) {u : ℝ} (hu : 0 < u) :
    ∀ t ∈ Ico (0 : ℝ) 1, dn c α θ u t ∈ P := fun t ht => by
  rw [dn, rl_pos (mul_pos (by linarith [ht.2]) hu)];
  exact hP _ _ (mul_pos (by linarith [ht.2]) hu)
lemma dn_mem' {P : Set ℂ} (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P) (hα : α ∈ P) {u : ℝ}
    (hu : 0 < u) : ∀ t ∈ Icc (0 : ℝ) 1, dn c α θ u t ∈ P := fun t ht =>
  by
  rcases ht.2.eq_or_lt with rfl | h
  · rw [dn1]; exact hα
  · exact dn_mem hP hu t ⟨ht.1, h⟩

lemma sgm0 {p q : ℝ × ℝ} : sgm p q 0 = p := by simp [sgm]
lemma sgm1 {p q : ℝ × ℝ} : sgm p q 1 = q := by simp [sgm]
lemma sgm_cont (p q : ℝ × ℝ) : Continuous (sgm p q) := by unfold sgm; fun_prop
lemma sgm_ge {p q : ℝ × ℝ} {u t : ℝ} (hp : u ≤ p.2) (hq : u ≤ q.2) (ht : t ∈ Icc (0 : ℝ) 1)
    : u ≤ (sgm p q t).2 := by
  simp only [sgm]; nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.2 hq),
    mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)]
lemma sgm_pos {p q : ℝ × ℝ} {t : ℝ} (hp : 0 < p.2) (hq : 0 < q.2) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (sgm p q t).2 :=
  (lt_min hp hq).trans_le (sgm_ge (min_le_left _ _) (min_le_right _ _) ht)

/-- **paths of rays with the same ends are homotopic** -/
theorem hpl {S P : Set ℂ} (X : Ex (Rb c) S) (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P)
    (hα : Ld (Rb c) θ α) {A A' U U' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ < 1)
    (hA : ContinuousOn A (Icc 0 1)) (hA' : ContinuousOn A' (Icc 0 1))
    (hU : ContinuousOn U (Icc 0 1)) (hU' : ContinuousOn U' (Icc 0 1))
    (e : ∀ t ∈ Icc (0 : ℝ) 1, t₀ ≤ t → A t = θ ∧ A' t = θ)
    (pU : ∀ t ∈ Ico (0 : ℝ) 1, 0 < U t ∧ 0 < U' t) (a0 : A 0 = A' 0) (u0 : U 0 = U' 0)
    (u1 : U 1 = U' 1) : Lnd P (fun t => Rl c α (A t) (U t)) fun t => Rl c α (A' t) (U' t) :=
  by
  set B : ℝ × ℝ → ℝ := fun q => (1 - q.1) * A q.2 + q.1 * A' q.2 with hB
  set V : ℝ × ℝ → ℝ := fun q => (1 - q.1) * U q.2 + q.1 * U' q.2 with hV
  have cs :
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Icc 0 1) →
        ContinuousOn (fun q : ℝ × ℝ => f q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun hf => hf.comp continuousOn_snd fun q hq => hq.2
  have cB : ContinuousOn B (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_fst).mul (cs hA)).add
      (continuousOn_fst.mul (cs hA'))
  have cV : ContinuousOn V (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_fst).mul (cs hU)).add
      (continuousOn_fst.mul (cs hU'))
  have Vp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, 0 < V (s, t) := fun s hs t ht =>
    by
    obtain ⟨h1, h2⟩ := pU t ht
    simp only [hV]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]
  have Be : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, t₀ ≤ q.2 → B q = θ := fun q hq h =>
    by
    obtain ⟨h1, h2⟩ := e q.2 hq.2 h
    simp only [hB, h1, h2]; ring
  refine
    ⟨fun q => Rl c α (B q) (V q), fun q hq => ?_, fun t _ => by simp [hB, hV], fun s _ =>
      ?_, fun s hs t ht => ?_⟩
  · rcases hq.2.2.eq_or_lt with h | h
    · have h1 : ContinuousWithinAt (fun q => Rl c α θ (V q)) (Icc 0 1 ×ˢ Icc 0 1) q :=
        (rl_cont X hα).continuousAt.comp_continuousWithinAt (cV q hq)
      refine h1.congr_of_eventuallyEq ?_ (by rw [Be q hq (h ▸ ht₀.le)])
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 1 ×ˢ Icc 0 1] q, t₀ < p.2 :=
        (continuous_snd.continuousAt.eventually (Ioi_mem_nhds (h ▸ ht₀))).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [h2, self_mem_nhdsWithin] with p hp hp' using by rw [Be p hp' hp.le]
    · have p0 := Vp q.1 hq.1 q.2 ⟨hq.2.1, h⟩
      have h1 : ContinuousWithinAt (fun q => Rb c (B q) (V q)) (Icc 0 1 ×ˢ Icc 0 1) q :=
        (X.cont.continuousAt
              ((isOpen_univ.prod isOpen_Ioi).mem_nhds
                (show (B q, V q) ∈ univ ×ˢ Ioi (0 : ℝ) from
                  ⟨mem_univ _, p0⟩))).comp_continuousWithinAt
          (f := fun q => (B q, V q)) ((cB q hq).prodMk (cV q hq))
      refine h1.congr_of_eventuallyEq ?_ (rl_pos p0)
      filter_upwards [(cV q hq).eventually (Ioi_mem_nhds p0)] with p hp using rl_pos hp
  · simp only [hB, hV, ← a0, ← u0, ← u1]
    refine ⟨by congr 1 <;> ring, ?_⟩
    obtain ⟨h1, h2⟩ := e 1 i1 ht₀.le
    rw [h1, h2]; congr 1 <;> ring
  · simp only [rl_pos (Vp s hs t ht)]; exact hP _ _ (Vp s hs t ht)

/-- down to the landing point and up again -/
theorem vert {S P : Set ℂ} (X : Ex (Rb c) S) (hP : ∀ θ u, 0 < u → Rb c θ u ∈ P)
    (hα : Ld (Rb c) θ α) (hm : α ∈ P) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Lnd P (cat (dn c α θ u) (rev (dn c α θ v))) fun t => far c (sgm (θ, u) (θ, v) t) :=
  by
  have mem : ∀ w, Rl c α θ w ∈ P := fun w =>
    by
    rcases le_or_gt w 0 with h | h
    · rw [Rl, ite_eq_left h]; exact hm
    · rw [rl_pos h]; exact hP _ _ h
  set U : ℝ → ℝ := fun t => max ((1 - 2 * t) * u) ((2 * t - 1) * v) with hU
  have h : Lnd P (fun t => Rl c α θ (U t)) fun t => Rl c α θ (u + t * (v - u)) :=
    ⟨fun q => Rl c α θ ((1 - q.1) * U q.2 + q.1 * (u + q.2 * (v - u))),
      ((rl_cont X hα).comp (by fun_prop)).continuousOn, fun t _ => by simp, fun s _ =>
      by
      have h0 : U 0 = u := by simp only [hU]; rw [max_eq_left (by linarith)]; ring
      have h1 : U 1 = v := by simp only [hU]; rw [max_eq_right (by linarith)]; ring
      simp only [h0, h1]; exact ⟨by congr 1; ring, by congr 1; ring⟩, fun _ _ _ _ => mem _⟩
  refine h.congr (fun t ht => ?_) fun t ht => ?_
  · simp only [PBw.cat, dn, rev, hU]
    split_ifs with a
    · rw [max_eq_left
          ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.le).trans
            (mul_nonneg (by linarith) hu.le))]
    · rw [max_eq_right
          ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le).trans
            (mul_nonneg (by linarith) hv.le))];
      congr 1; ring
  · have := sgm_pos (p := (θ, u)) (q := (θ, v)) hu hv ht
    simp only [sgm] at this
    simp only [far, sgm, sub_self, mul_zero, add_zero]
    exact rl_pos this

end rays
end MLC.Rz
