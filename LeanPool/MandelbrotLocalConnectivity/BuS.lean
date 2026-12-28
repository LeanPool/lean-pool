/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReG
public import LeanPool.MandelbrotLocalConnectivity.PtA
public import LeanPool.MandelbrotLocalConnectivity.PtL

/-! # Paths of bounded hyperbolic length class, I: calculus

* `Bp O L γ`: `γ` is a path in `O`, and the ends of each lift to the universal covering of `O`
  have distance `≤ L`; `Bp.cat`, `Bp.rev`, `bp_map`;
* `Br Φ O L a b`: the points `a`, `b` of the disk are joined by a path `g` with `Bp O L (Φ ∘ g)`;
  `Br.trans`, `Br.symm`, `br_of` (a holomorphic map of a disk), `br_chain`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Cusp MLC.Pt MLC.Rd MLC.PBw MLC.Re

noncomputable section
namespace MLC.Bus

variable {O O' : Set ℂ} {L L' : ℝ} {γ δ : ℝ → ℂ}

/-! ## 1. Bounded paths -/

/-- `γ` is a path in `O` whose lifts have ends of distance `≤ L` -/
def Bp (O : Set ℂ) (L : ℝ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    MapsTo γ (Icc 0 1) O ∧ ∀ p, Univ O p → ∀ x y, En (ball 0 1) p γ x y → dd x y ≤ L

lemma rev_rev (γ : ℝ → ℂ) : Re.rev (Re.rev γ) = γ := funext fun t => by simp [Re.rev]
lemma rev_cont (h : ContinuousOn γ (Icc 0 1)) : ContinuousOn (Re.rev γ) (Icc 0 1) :=
  h.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma rev_maps (h : MapsTo γ (Icc 0 1) O) : MapsTo (Re.rev γ) (Icc 0 1) O := fun t ht =>
  h ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma cat_maps (h : MapsTo γ (Icc 0 1) O) (h' : MapsTo δ (Icc 0 1) O) :
    MapsTo (cat γ δ) (Icc 0 1) O := fun t ht =>
  by
  by_cases h1 : t ≤ 1 / 2
  · simp only [PBw.cat, h1, ite_true]; exact h ⟨by linarith [ht.1], by linarith⟩
  · simp only [PBw.cat, h1, ite_false]; exact h' ⟨by linarith, by linarith [ht.2]⟩
lemma comp_cat (F : ℂ → ℂ) (γ δ : ℝ → ℂ) : F ∘ cat γ δ = cat (F ∘ γ) (F ∘ δ) :=
  funext fun t => by simp only [Function.comp, PBw.cat]; split_ifs <;> rfl
lemma cat_zero (γ δ : ℝ → ℂ) : cat γ δ 0 = γ 0 := by simp [PBw.cat]
lemma cat_one (γ δ : ℝ → ℂ) : cat γ δ 1 = δ 1 := by norm_num [PBw.cat]

lemma Bp.le (h : Bp O L γ) (hL : L ≤ L') : Bp O L' γ :=
  ⟨h.1, h.2.1, fun p hp x y e => (h.2.2 p hp x y e).trans hL⟩

lemma Bp.congr (h : Bp O L γ) (e : EqOn γ δ (Icc 0 1)) : Bp O L δ :=
  ⟨h.1.congr fun _ ht => (e ht).symm, fun _ ht => e ht ▸ h.2.1 ht, fun p hp x y h1 =>
    h.2.2 p hp x y (h1.congr e.symm)⟩

lemma Bp.cat (h : Bp O L γ) (h' : Bp O L' δ) (e : γ 1 = δ 0) : Bp O (L + L') (cat γ δ) :=
  ⟨catOn h.1 h'.1 e, cat_maps h.2.1 h'.2.1, fun p hp x y h1 =>
    by
    obtain ⟨z, h2, h3⟩ := h1.uncat e
    exact
      (dd_tri (mem_ball1.1 h2.mem.1) (mem_ball1.1 h2.mem.2.1)
            (mem_ball1.1 h3.mem.2.1)).trans
        (add_le_add (h.2.2 p hp x z h2) (h'.2.2 p hp z y h3))⟩

lemma Bp.rev (h : Bp O L γ) : Bp O L (Re.rev γ) := ⟨rev_cont h.1, rev_maps h.2.1,
    fun p hp x y h1 => by
  have := h1.rev; rw [rev_rev] at this; rw [dd_comm]; exact h.2.2 p hp y x this⟩

/-- **images of short paths in the disk are bounded** -/
theorem bp_map {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hm : MapsTo G (ball 0 1) O) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hgm : MapsTo g (Icc 0 1) (ball 0 1)) (hL : dd (g 0) (g 1) ≤ L) : Bp O L (G ∘ g) :=
  ⟨hG.continuousOn.comp hg hgm, hm.comp hgm, fun p hp x y h1 =>
    by
    obtain ⟨F, f1, f2, f3, f4⟩ := hp.lift G hG hm (g 0) (hgm i0) x h1.mem.1 h1.mem.2.2.1
    have h2 : En (ball 0 1) p (G ∘ g) x (F (g 1)) :=
      ⟨F ∘ g, ⟨f1.continuousOn.comp hg hgm, fun t ht => ⟨f2 (hgm ht), f3 _ (hgm ht)⟩⟩, f4,
        rfl⟩
    rw [h1.uniq (cv_univ hp) h2, ← f4]
    exact (dd_map f1 f2 (mem_ball1.1 (hgm i0)) (mem_ball1.1 (hgm i1))).trans hL⟩

/-- the bound does not get worse in a larger domain, or under a holomorphic map -/
theorem Bp.map (h : Bp O L γ) (hO : IsOpen O) {q : ℂ → ℂ} (hq : Univ O q) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hx' : q x = γ 0) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G O)
    (hm : MapsTo G O O') : Bp O' L (G ∘ γ) :=
  by
  obtain ⟨y, c, h1, h2, h3⟩ := En.ex (cv_univ hq) hO h.1 h.2.1 hx hx'
  have h4 :=
    bp_map (L := L) (G := G ∘ q) (hG.comp hq.diff hq.maps) (hm.comp hq.maps) (g := c) h1.1
      (fun t ht => (h1.2 t ht).1) (by rw [h2, h3]; exact h.2.2 q hq x y ⟨c, h1, h2, h3⟩)
  exact h4.congr fun t ht => by simp only [Function.comp]; rw [(h1.2 t ht).2]

/-- **from bounded paths to `Bdd`** -/
theorem bdd_of {ι : Type*} {a : ℂ} {C : ℝ} {I : Set ι} {τ : ι → ℝ → ℂ} (hO : IsOpen O)
    (hc : IsPreconnected O) (hn : Oᶜ.Nontrivial) (ha : a ∈ O)
    (h : ∀ κ ∈ I, Bp O C (τ κ) ∧ τ κ 0 = a) : Bdd O a C I τ :=
  by
  obtain ⟨p, hp, p0⟩ := exists_base hO hc hn ha
  refine ⟨p, hp, p0, fun κ hκ => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h κ hκ
  obtain ⟨y, c, c1, c2, c3⟩ :=
    En.ex (cv_univ hp) hO h1 h2 (mem_ball_self one_pos) (by rw [p0, h4])
  exact ⟨c, ⟨c1.1, fun t ht => (c1.2 t ht).1, c2, rfl⟩, fun t ht => (c1.2 t ht).2, by
    rw [c3]
    exact h3 p hp 0 y ⟨c, c1, c2, c3⟩⟩

/-! ## 2. Bridges -/

/-- `a`, `b` are joined by a path `g` in the disk such that `Φ ∘ g` is bounded in `O` -/
def Br (Φ : ℂ → ℂ) (O : Set ℂ) (L : ℝ) (a b : ℂ) : Prop :=
  ∃ g, Pth (ball 0 1) a b g ∧ Bp O L (Φ ∘ g)

variable {Φ : ℂ → ℂ} {a b x y : ℂ}

lemma Br.le (h : Br Φ O L a b) (hL : L ≤ L') : Br Φ O L' a b := by
  obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, h2.le hL⟩
lemma Br.symm (h : Br Φ O L a b) : Br Φ O L b a := by
  obtain ⟨g, ⟨h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨Re.rev g, ⟨rev_cont h1, rev_maps h2, by simp [Re.rev, h4], by simp [Re.rev, h3]⟩, h5.rev⟩
lemma Br.trans (h : Br Φ O L a b) (h' : Br Φ O L' b x) : Br Φ O (L + L') a x :=
  by
  obtain ⟨g, ⟨h1, h2, h3, h4⟩, h5⟩ := h; obtain ⟨g', ⟨h1', h2', h3', h4'⟩, h5'⟩ := h'
  exact
    ⟨cat g g',
      ⟨catOn h1 h1' (h4.trans h3'.symm), cat_maps h2 h2', by rw [cat_zero, h3], by
        rw [cat_one, h4']⟩,
      by rw [comp_cat]; exact h5.cat h5' (by simp only [Function.comp, h4, h3'])⟩

lemma seg_ball {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x + t * (y - x)‖ < r :=
  by
  have h :=
    (convex_ball (0 : ℂ) r) (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  rw [mem_ball_zero_iff] at h
  convert h using 2
  simp only [Complex.real_smul]; push_cast; ring

lemma seg_path (hx : ‖x‖ < 1) :
    ∃ g : ℝ → ℂ, Continuous g ∧ MapsTo g (Icc 0 1) (ball 0 1) ∧ g 0 = 0 ∧ g 1 = x :=
  ⟨fun t => (0 : ℂ) + t * (x - 0), by fun_prop, fun _ ht =>
    mem_ball1.2 (seg_ball (by simp) hx ht), by simp, by simp⟩

/--
**a holomorphic disk around two points gives a bridge**: `A` maps the part `dd a · < D + ε` of the
disk into the good part
-/
theorem br_of (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ (0 : ℝ),
      ∀ (Φ : ℂ → ℂ) (O : Set ℂ),
        DifferentiableOn ℂ Φ (ball 0 1) →
          ∀ A : ℂ → ℂ,
            Self A →
              ∀ a b : ℂ,
                ‖a‖ < 1 →
                  ‖b‖ < 1 →
                    dd a b ≤ D →
                      (∀ z, ‖z‖ < 1 → dd a z < D + ε → Φ (A z) ∈ O) →
                        Br Φ O L (A a) (A b) :=
  by
  rcases lt_or_ge D 0 with hD | hD
  · exact
      ⟨0, le_rfl, fun Φ O _ A _ a b ha hb h _ =>
        absurd (dd_nonneg ha hb) (by linarith)⟩
  set E := Real.exp D with hE
  have E1 : 1 ≤ E := Real.one_le_exp hD
  set E' := Real.exp (D + ε) with hE'
  have EE : E < E' := Real.exp_lt_exp.2 (by linarith)
  set r := (E - 1) / (E + 1) with hr
  set s := (E' - 1) / (E' + 1) with hs
  have r0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have rs : r < s := by
    rw [hr, hs, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have s0 : 0 < s := r0.trans_lt rs
  have s1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have q1 : r / s < 1 := (div_lt_one s0).2 rs
  have q0 : 0 ≤ r / s := div_nonneg r0 s0.le
  refine
    ⟨Real.log ((1 + r / s) / (1 - r / s)),
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith),
      fun Φ O hΦ A hA a b ha hb hab hz => ?_⟩
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  set b' := mob (-a) b with hb'
  have b1 : ‖b'‖ < 1 := norm_mob_lt ha' hb
  have b2 : ‖b'‖ ≤ r :=
    by
    have h1 := Real.exp_le_exp.2 (show dd 0 b' ≤ D by rw [← dd_mob]; exact hab)
    rw [exp_dd_zero b1, Pick.E, div_le_iff₀ (by linarith)] at h1
    rw [hr, le_div_iff₀ (by linarith)]; nlinarith
  have s2 : ∀ z : ℂ, ‖z‖ < 1 → ‖(s : ℂ) * z‖ < s := fun z hz => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg s0.le]; nlinarith
  have s3 : ∀ z : ℂ, ‖z‖ < 1 → dd a (mob a (s * z)) < D + ε := fun z hz =>
    by
    have h1 := s2 z hz
    have h2 : ‖(s : ℂ) * z‖ < 1 := h1.trans s1
    have h3 : dd a (mob a (s * z)) = dd 0 (s * z) :=
      by
      have := dd_mob_mob ha (x := 0) (y := s * z) (by simp) h2
      rwa [mob_zero] at this
    rw [h3, ← Real.exp_lt_exp, exp_dd_zero h2, Pick.E,
      div_lt_iff₀ (by linarith)]
    have h4 := h1
    rw [hs, lt_div_iff₀ (by linarith)] at h4
    change 1 + ‖(s : ℂ) * z‖ < E' * (1 - ‖(s : ℂ) * z‖)
    rw [← hs] at h4; nlinarith
  have mm : Self fun z => A (mob a (s * z)) :=
    by
    have h1 : Self fun z : ℂ => (s : ℂ) * z :=
      ⟨by fun_prop, fun z hz => mem_ball1.2 ((s2 z (mem_ball1.1 hz)).trans s1)⟩
    exact
      hA.comp
        (Self.comp (G := mob a)
          ⟨differentiableOn_mob ha, fun z hz =>
            mem_ball1.2 (norm_mob_lt ha (mem_ball1.1 hz))⟩
          h1)
  have nb : ‖b' / s‖ ≤ r / s := by
    rw [norm_div, norm_real, Real.norm_of_nonneg s0.le];
    exact div_le_div_of_nonneg_right b2 s0.le
  have nb1 : ‖b' / s‖ < 1 := nb.trans_lt q1
  obtain ⟨g, gc, gm, g0, g1⟩ := seg_path nb1
  have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => A (mob a (s * z)) := ⟨_, rfl⟩
  rw [← hF] at mm
  have F0 : F 0 = A a := by rw [hF]; simp only [mul_zero, mob_zero]
  have F1 : F (b' / s) = A b := by
    rw [hF]; beta_reduce
    rw [mul_div_cancel₀ _ sc, hb', mob_neg_mob ha hb]
  have F2 : ∀ z ∈ ball (0 : ℂ) 1, Φ (F z) ∈ O := fun z hz' => by
    rw [hF]
    exact hz _ (norm_mob_lt ha ((s2 z (mem_ball1.1 hz')).trans s1)) (s3 z (mem_ball1.1 hz'))
  refine
    ⟨F ∘ g,
      ⟨mm.1.continuousOn.comp gc.continuousOn gm, mm.2.comp gm, by
        rw [Function.comp_apply, g0, F0], by rw [Function.comp_apply, g1, F1]⟩,
      ?_⟩
  · refine bp_map (G := Φ ∘ F) (g := g) (hΦ.comp mm.1 mm.2) F2 gc.continuousOn gm ?_
    rw [g0, g1, ← Real.exp_le_exp, exp_dd_zero nb1, Pick.E,
      Real.exp_log (div_pos (by linarith) (by linarith)),
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- a chain of short steps. `R x x'` = `x'` is a position to which the point `x` is moved -/
theorem br_chain (C : ℝ) {c₀ : ℝ} (hc : 0 < c₀) :
    ∃ k : ℕ, ∀ (Φ : ℂ → ℂ) (O : Set ℂ) (R : ℂ → ℂ → Prop) (L : ℝ),
      0 ≤ L → (∀ x, ‖x‖ < 1 → ∃ x', R x x') →
      (∀ x y x' y', ‖x‖ < 1 → ‖y‖ < 1 → dd 0 x ≤ C → dd 0 y ≤ C → dd x y ≤ c₀ →
        R x x' → R y y' → Br Φ O L x' y') →
      ∀ a b a' b', ‖a‖ < 1 → ‖b‖ < 1 → dd 0 a ≤ C → dd 0 b ≤ C → R a a' → R b b' →
        Br Φ O (k * L) a' b' := by
  obtain ⟨r, r1, hr⟩ := norm_le_of_dd (R := 0) (S := C) one_pos
  -- short steps
  obtain ⟨T, T0, hT⟩ : ∃ T > 0, ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      ‖x‖ ≤ max r 0 → ‖y‖ ≤ max r 0 → ‖x - y‖ ≤ T → dd x y ≤ c₀ := by
    set r' := max r 0
    have r1' : r' < 1 := max_lt r1 one_pos
    have hK : IsCompact (closedBall (0 : ℂ) r' ×ˢ closedBall (0 : ℂ) r') :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball r1'
    have := hK.uniformContinuousOn_of_continuous (dd_continuousOn.mono (prod_mono hsub hsub))
    obtain ⟨δ, d0, hd⟩ := Metric.uniformContinuousOn_iff.1 this c₀ hc
    refine ⟨δ / 2, by positivity, fun x y _ _ hx hy hxy => ?_⟩
    have mx : x ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 hx
    have my : y ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 hy
    have := hd (x, y) ⟨mx, my⟩ (x, x) ⟨mx, mx⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
      linarith)
    rw [Real.dist_eq, dd_self, sub_zero] at this
    exact (le_abs_self _).trans this.le
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / T)
  have k0 : (0 : ℝ) < k := (by positivity : 0 < 2 / T).trans hk
  refine ⟨k, fun Φ O R L hL hR step a b a' b' ha hb hac hbc haa hbb => ?_⟩
  set x : ℕ → ℂ := fun i => a + ((i / k : ℝ) : ℂ) * (b - a) with hx
  have mi : ∀ i ≤ k, ((i / k : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    fun i hi => ⟨by positivity, (div_le_one k0).2 (by exact_mod_cast hi)⟩
  have xl : ∀ i ≤ k, ‖x i‖ < 1 := fun i hi => seg_ball ha hb (mi i hi)
  have nle : ∀ {z : ℂ}, ‖z‖ < 1 → dd 0 z ≤ C → ‖z‖ ≤ r := fun {z} h1 h2 => hr 0 z (by simp) h1 h2
  have xr : ∀ i ≤ k, ‖x i‖ ≤ max ‖a‖ ‖b‖ := fun i hi => by
    have h := (convex_closedBall (0 : ℂ) (max ‖a‖ ‖b‖))
      (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _))
      (sub_nonneg.2 (mi i hi).2) (mi i hi).1 (by ring)
    rw [mem_closedBall_zero_iff] at h
    convert h using 2
    simp only [x, Complex.real_smul]; push_cast; ring
  have mono0 : ∀ {z w : ℂ}, ‖z‖ < 1 → ‖w‖ < 1 → ‖z‖ ≤ ‖w‖ → dd 0 z ≤ dd 0 w := by
    intro z w h1 h2 h
    rw [← Real.exp_le_exp, exp_dd_zero h1, exp_dd_zero h2, Pick.E, Pick.E,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have xc : ∀ i ≤ k, dd 0 (x i) ≤ C := fun i hi => by
    rcases le_max_iff.1 (xr i hi) with h | h
    · exact (mono0 (xl i hi) ha h).trans hac
    · exact (mono0 (xl i hi) hb h).trans hbc
  have x0 : x 0 = a := by simp [x]
  have xk : x k = b := by simp only [x]; rw [div_self k0.ne']; simp
  have key : ∀ i ≤ k, 1 ≤ i → ∀ y, R (x i) y → Br Φ O (i * L) a' y := fun i => by
    have close : ∀ i, i + 1 ≤ k → dd (x i) (x (i + 1)) ≤ c₀ := fun i hi => by
      have hi' : i ≤ k := by omega
      refine hT _ _ (xl _ hi') (xl _ hi) ((nle (xl _ hi') (xc _ hi')).trans (le_max_left _ _))
        ((nle (xl _ hi) (xc _ hi)).trans (le_max_left _ _)) ?_
      have e : x i - x (i + 1) = -((1 / k : ℝ) : ℂ) * (b - a) := by
        simp only [x]
        push_cast
        field_simp
        ring
      rw [e, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖b - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h3 := (div_lt_iff₀ T0).1 hk
      calc 1 / (k : ℝ) * ‖b - a‖ ≤ 1 / k * 2 := by gcongr
        _ ≤ T := by rw [one_div, inv_mul_le_iff₀ k0]; linarith
    induction i with
    | zero => intro _ h; omega
    | succ i ih =>
      intro hi _ y hy
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · have := step _ _ _ _ (xl 0 (by omega)) (xl 1 hi) (xc 0 (by omega)) (xc 1 hi)
          (close 0 hi) (by rw [x0]; exact haa) hy
        exact this.le (by simp)
      · obtain ⟨z, hz⟩ := hR (x i) (xl i (by omega))
        have hstep := step _ _ _ _ (xl i (by omega)) (xl (i + 1) hi)
          (xc i (by omega)) (xc _ hi) (close i hi) hz hy
        refine ((ih (by omega) h0 z hz).trans hstep).le ?_
        push_cast; linarith
  exact key k le_rfl (by exact_mod_cast k0) b' (by rw [xk]; exact hbb)

end MLC.Bus
