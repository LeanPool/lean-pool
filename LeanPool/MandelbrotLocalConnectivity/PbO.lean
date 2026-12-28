/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzB
public import LeanPool.MandelbrotLocalConnectivity.RayLA
public import LeanPool.MandelbrotLocalConnectivity.ArmLoop
public import LeanPool.MandelbrotLocalConnectivity.StrD

/-!
# Tools for the pull-back argument (`Tun.PullBack`), III: logarithms in the critical value sector

Proof: `notes-review/PullBack-proof.md`, 4.1. Here only the plane of `f_c` occurs. `y`, `y'` are
the vertices of the sectors `S = Sec`, `S' = Sec'`; `g = f_c^n`.
* `log_off`: `z - x` has a logarithm outside a closed connected unbounded set that contains `x`;
* `log_S`, `log_S'`: logarithms of `z - y` on `SBar ∖ {y}` and of `z - y'` on `SBar' ∖ {y'}`;
* `jump`: **the orientation**. A logarithm of `z - y'` along the angles from `t` to `t'` grows by
  nearly `2πi`, at small potentials;
* `loc_in`: near `y` and near `y'` the points over `S` are in `S'`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.FinOrb MLC.MilS
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-! ## 1. Logarithms outside a ray -/

/-- a logarithm outside a closed connected unbounded set -/
theorem log_off {F : Set ℂ} (hF : IsClosed F) (hc : IsPreconnected F)
    (hu : ¬Bornology.IsBounded F) {x : ℂ} (hx : x ∈ F) :
    ∃ L : ℂ → ℂ, ContinuousOn L Fᶜ ∧ ∀ z ∈ Fᶜ, exp (L z) = z - x :=
  by
  have key :
    ∀ C : Set ℂ,
      ∃ G : ℂ → ℂ,
        (∃ w ∉ F, C = connectedComponentIn Fᶜ w) →
          ContinuousOn G C ∧ ∀ z ∈ C, exp (G z) = z - x :=
    fun C => by
    by_cases h : ∃ w ∉ F, C = connectedComponentIn Fᶜ w
    · obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨G, h1, h2⟩ :=
        RayL.exists_log (h := fun z => z - x)
          (hF.isOpen_compl.connectedComponentIn (x := w)) (Yoc.sc_comp hF hc hu hw)
          (by fun_prop) fun z hz e =>
          (connectedComponentIn_subset _ _ hz : z ∈ Fᶜ) (by rw [sub_eq_zero.1 e]; exact hx)
      exact ⟨G, fun _ => ⟨h1.continuousOn, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using key
  refine
    ⟨fun z => G (connectedComponentIn Fᶜ z) z, fun z hz => ?_, fun z hz =>
      (hG _ ⟨z, hz, rfl⟩).2 z (mem_connectedComponentIn hz)⟩
  have ho := hF.isOpen_compl.connectedComponentIn (x := z)
  have hm : z ∈ connectedComponentIn Fᶜ z := mem_connectedComponentIn hz
  refine (((hG _ ⟨z, hz, rfl⟩).1.continuousAt (ho.mem_nhds hm)).congr ?_).continuousWithinAt
  filter_upwards [ho.mem_nhds hm] with w hw
  rw [connectedComponentIn_eq hw]

/-- gluing two logarithms -/
lemma glue2 {E F₁ F₂ : Set ℂ} {q : ℂ → ℂ} (h1 : IsClosed F₁) (h2 : IsClosed F₂)
    (hd : ∀ z ∈ E, z ∈ F₁ → z ∈ F₂ → False) (hc : IsPreconnected (E \ (F₁ ∪ F₂)))
    (hl₁ : ∃ L : ℂ → ℂ, ContinuousOn L F₁ᶜ ∧ ∀ z ∈ F₁ᶜ, exp (L z) = q z)
    (hl₂ : ∃ L : ℂ → ℂ, ContinuousOn L F₂ᶜ ∧ ∀ z ∈ F₂ᶜ, exp (L z) = q z) :
    ∃ L : ℂ → ℂ, ContinuousOn L E ∧ ∀ z ∈ E, exp (L z) = q z := by
  classical
  obtain ⟨L₁, a1, a2⟩ := hl₁
  obtain ⟨L₂, b1, b2⟩ := hl₂
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℂ, exp κ = 1 ∧ ∀ z ∈ E \ (F₁ ∪ F₂), L₁ z = L₂ z + κ :=
    by
    rcases eq_empty_or_nonempty (E \ (F₁ ∪ F₂)) with he | ⟨x, hx⟩
    · exact ⟨0, exp_zero, fun z hz => by rw [he] at hz; exact hz.elim⟩
    · have e : ∀ z ∈ E \ (F₁ ∪ F₂), exp (L₁ z) = exp (L₂ z) := fun z hz => by
        rw [a2 z fun h => hz.2 (Or.inl h), b2 z fun h => hz.2 (Or.inr h)]
      refine
        ⟨L₁ x - L₂ x, by rw [exp_sub, e x hx, div_self (exp_ne_zero _)], fun z hz => ?_⟩
      have :=
        ArmLoop.log_unique hc (a1.mono fun z hz h => hz.2 (Or.inl h))
          (b1.mono fun z hz h => hz.2 (Or.inr h)) e hx hz
      linear_combination this
  refine ⟨fun z => if z ∈ F₁ then L₂ z + κ else L₁ z, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases h : z ∈ F₁
    · have h3 : z ∉ F₂ := fun h3 => hd z hz h h3
      refine
        (((b1.continuousAt (h2.isOpen_compl.mem_nhds h3)).add
                  continuousAt_const).continuousWithinAt
              (s := E)).congr_of_eventuallyEq
          ?_ (ite_eq_left h)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (h2.isOpen_compl.mem_nhds h3)] with w hw hw2
      split_ifs with h4
      · rfl
      · exact hκ' w ⟨hw, fun h => h.elim h4 hw2⟩
    · refine
        ((a1.continuousAt (h1.isOpen_compl.mem_nhds h)).continuousWithinAt (s :=
              E)).congr_of_eventuallyEq
          ?_ (ite_eq_right h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.isOpen_compl.mem_nhds h)] with w
        hw using ite_eq_right hw
  · simp only
    split_ifs with h
    · rw [exp_add, hκ, mul_one, b2 z fun h3 => hd z hz h h3]
    · exact a2 z h

/-! ## 2. The sectors -/

/-- the data of the sectors of `f_c` -/
abbrev SD (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) (y' : ℂ) : Prop :=
  Dat (Rb c) (fill c) (Gr c) c n y t t' y' y'

variable {n : ℕ} {t t' : ℝ} {c y y' : ℂ}

/-- the point of angle `θ` and potential `u` in the logarithmic coordinate -/
lemma rb_X (hc : c ∈ M) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    Rb c θ u = Str.X c (u + 2 * π * I * θ) :=
  itf.eq c hc θ u hu

lemma ry_unb (A : SD c n y t t' y') (x : ℂ) (θ : ℝ) :
    ¬Bornology.IsBounded (ry (Rb c) x θ) := fun h =>
  by
  obtain ⟨T, hT⟩ := A.X.inf _ h
  exact
    hT θ (max T 1) (le_max_left _ _) (by positivity)
      (Or.inr ⟨max T 1, mem_Ioi.2 (by positivity), rfl⟩)

lemma int_abs {k : ℤ} (h1 : (-1 : ℝ) < k) (h2 : (k : ℝ) < 1) : k = 0 := by
  have h1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2 : k < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- the numbers of the construction -/
lemma num (A : SD c n y t t' y') :
    0 < t ∧ t < t' ∧ t' < 1 ∧ 0 < (t' - t) / 2 ^ n ∧ 2 * ((t' - t) / 2 ^ n) < t' - t :=
  by
  obtain ⟨-, -, h3, h4⟩ := Dyn.num A.C
  have p1 := A.C.pos; have p2 := A.C.lt; have p3 := A.C.lt_one
  refine ⟨p1, p2, p3, h4, ?_⟩
  have hn : n ≠ 1 := by
    rintro rfl
    obtain ⟨m, hm⟩ := A.C.per
    have := int_abs (k := m) (by linarith) (by linarith)
    rw [this] at hm; push_cast at hm; linarith
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by have := A.C.hn; omega⟩
  have h5 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_add]; nlinarith

/-- two rays at `x` whose angles differ by less than `1` -/
lemma ry_meet (A : SD c n y t t' y') {x z : ℂ} (hx : x ∈ fill c) {a b : ℝ} (h0 : a < b)
    (h1 : b < a + 1) (h : z ∈ ry (Rb c) x a) (h' : z ∈ ry (Rb c) x b) : z = x :=
  by
  rcases h with h | ⟨s, hs, rfl⟩
  · exact h
  · obtain ⟨k, hk⟩ := A.X.ray_mem_ry hx hs h'
    have := int_abs (k := k) (by linarith) (by linarith)
    rw [this, Int.cast_zero, add_zero] at hk; linarith

/-- **a logarithm of `z - y` on the closed sector** -/
theorem log_S (A : SD c n y t t' y') :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (closure (Sec (Rb c) y t t') \ { y }) ∧
        ∀ z ∈ closure (Sec (Rb c) y t t') \ { y }, exp (L z) = z - y :=
  by
  obtain ⟨n1, n2, n3, -, -⟩ := num A
  have X := A.X
  have c1 := X.ry_closed A.C.land; have c2 := X.ry_closed A.C.land'
  refine
    glue2 c1 c2 (fun z hz h h' => hz.2 (ry_meet A A.C.mem n2 (by linarith) h h')) ?_
      (log_off c1 (X.ry_conn A.C.land) (ry_unb A _ _) (Or.inl rfl))
      (log_off c2 (X.ry_conn A.C.land') (ry_unb A _ _) (Or.inl rfl))
  have e :
    (closure (Sec (Rb c) y t t') \ { y }) \ (ry (Rb c) y t ∪ ry (Rb c) y t') =
      Sec (Rb c) y t t' :=
    by
    refine Subset.antisymm (fun z hz => (A.clos hz.1.1).resolve_right hz.2) fun z hz => ?_
    have h1 := Dat.not_pair hz
    exact ⟨⟨subset_closure hz, fun h => h1 (Or.inl (Or.inl h))⟩, h1⟩
  rw [e]; exact isPreconnected_connectedComponentIn

/-- **a logarithm of `z - y'` on the closed region between the pairs** -/
theorem log_S' (A : SD c n y t t' y') :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (closure (Sec' (Rb c) n y y' t t') \ { y' }) ∧
        ∀ z ∈ closure (Sec' (Rb c) n y y' t t') \ { y' }, exp (L z) = z - y' :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have X := A.X
  have c1 := X.ry_closed A.l₃; have c2 := X.ry_closed A.l₄
  have hy' := A.land_K A.l₃
  refine
    glue2 c1 c2 (fun z hz h h' => hz.2 (ry_meet A hy' (by linarith) (by linarith) h h')) ?_
      (log_off c1 (X.ry_conn A.l₃) (ry_unb A _ _) (Or.inl rfl))
      (log_off c2 (X.ry_conn A.l₄) (ry_unb A _ _) (Or.inl rfl))
  refine
    isPreconnected_connectedComponentIn.subset_closure (s := Sec' (Rb c) n y y' t t')
      (fun z hz => ?_) fun z hz => hz.1.1
  have h1 : z ∉ _ := connectedComponentIn_subset _ _ hz
  exact
    ⟨⟨subset_closure hz, fun h => h1 (Or.inr (Or.inl (Or.inl h)))⟩, fun h => h1 (Or.inr h)⟩

/--
**The orientation.** A logarithm of `z - y'` grows by nearly `2πi` from the angle `t` to the angle
`t'`, at small potentials.
-/
theorem jump (A : SD c n y t t' y') (hc : c ∈ M) {Λ : ℂ → ℂ}
    (h1 : ContinuousOn Λ {w | 0 < w.re}) (h2 : ∀ w, 0 < w.re → exp (Λ w) = Str.X c w - y')
    (h3 : ∀ w, 0 < w.re → Λ (w + 2 * π * I) = Λ w + 2 * π * I) :
    Tendsto (fun u : ℝ => Λ (u + 2 * π * I * t') - Λ (u + 2 * π * I * t)) (𝓝[>] 0)
      (𝓝 (2 * π * I)) :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have X := A.X
  have c1 := X.ry_closed A.l₃
  have hy' := A.land_K A.l₃
  obtain ⟨L, l1, l2⟩ := log_off c1 (X.ry_conn A.l₃) (ry_unb A _ _) (Or.inl rfl)
  set a := t + (t' - t) / 2 ^ n with ha
  have hpi := Real.pi_pos
  set P : Set ℂ :=
    {w | 0 < w.re} ∩ ({w | 2 * π * a < w.im} ∩ {w | w.im < 2 * π * (a + 1)}) with hP
  have hPc : IsPreconnected P :=
    ((convex_halfSpace_re_gt 0).inter
        ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).isPreconnected
  have hPX : ∀ w ∈ P, Str.X c w ∈ (ry (Rb c) y' a)ᶜ := fun w hw h =>
    by
    have e : Str.X c w = Rb c (w.im / (2 * π)) w.re :=
      by
      rw [rb_X hc _ hw.1]; congr 1
      have e2 : (2 * π * I * ((w.im / (2 * π) : ℝ) : ℂ) : ℂ) = w.im * I := by push_cast; field_simp
      rw [e2, re_add_im]
    rw [e] at h
    obtain ⟨k, hk⟩ := X.ray_mem_ry hy' hw.1 h
    have e1 : w.im = 2 * π * (w.im / (2 * π)) := by field_simp
    have b1 := hw.2.1; have b2 := hw.2.2
    simp only [mem_ofPred_eq] at b1 b2
    rw [e1] at b1 b2
    have b1 := lt_of_mul_lt_mul_left b1 (by positivity);
    have b2 := lt_of_mul_lt_mul_left b2 (by positivity)
    have := int_abs (k := k) (by linarith) (by linarith)
    rw [this, Int.cast_zero, add_zero] at hk; linarith
  have hm : ∀ u : ℝ, 0 < u → ∀ θ : ℝ, a < θ → θ < a + 1 → (u + 2 * π * I * θ : ℂ) ∈ P :=
    fun u hu θ h4 h5 => by refine ⟨by simpa using hu, ?_, ?_⟩ <;> simp <;> nlinarith
  have hy : y ∈ (ry (Rb c) y' a)ᶜ := fun h => A.ne (X.mem_K_ry A.C.mem h).symm
  have hL : ContinuousAt L y := l1.continuousAt (c1.isOpen_compl.mem_nhds hy)
  have key :
    ∀ u : ℝ,
      0 < u →
        Λ (u + 2 * π * I * t') - Λ (u + 2 * π * I * t) =
          2 * π * I + (L (Rb c t' u) - L (Rb c t u)) :=
    fun u hu => by
    have m1 := hm u hu t' (by linarith) (by linarith)
    have m2 := hm u hu (t + 1) (by linarith) (by linarith)
    have h4 :=
      ArmLoop.log_unique hPc (h1.mono fun w hw => hw.1)
        (l1.comp ((Str.X_hol hc).continuousOn.mono fun w hw => hw.1) hPX)
        (fun w hw => by rw [h2 w hw.1, Function.comp_apply, l2 _ (hPX w hw)]) m2 m1
    have e : (u + 2 * π * I * ((t + 1 : ℝ) : ℂ) : ℂ) = (u + 2 * π * I * t) + 2 * π * I := by
      push_cast; ring
    simp only [Function.comp_apply] at h4
    rw [e, h3 _ (by simpa using hu), Str.X_per, ← rb_X hc _ hu, ← rb_X hc _ hu] at h4
    linear_combination h4
  have h5 :
    Tendsto (fun u : ℝ => 2 * π * I + (L (Rb c t' u) - L (Rb c t u))) (𝓝[>] 0)
      (𝓝 (2 * π * I + (L y - L y))) :=
    tendsto_const_nhds.add ((hL.tendsto.comp A.C.land').sub (hL.tendsto.comp A.C.land))
  rw [sub_self, add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using (key u hu).symm

/-! ## 3. The points over the sector, near its vertices -/

/-- points near a ray of the pair have a preimage near the ray above -/
lemma cross (A : SD c n y t t' y') {a β η v : ℝ} {k : ℤ} (hβ : 2 ^ n * β = a + k)
    (hη : 0 < η)
    (hs :
      ∀ ξ v,
        |ξ| < η →
          0 < v →
            Rb c (a + ξ) v ∈ Sec (Rb c) y t t' →
              ∀ v', 0 < v' → Rb c (β + ξ / 2 ^ n) v' ∈ Sec' (Rb c) n y y' t t')
    {O : Set ℂ} (hO : IsOpen O) (hv : 0 < v) (hO' : Rb c β (v / 2 ^ n) ∈ O) {V : Set ℂ}
    (hV : V ⊆ Sec (Rb c) y t t') (hp : Rb c a v ∈ closure V) :
    ∃ q ∈ O, (f c)^[n] q ∈ V ∧ q ∈ Sec' (Rb c) n y y' t t' :=
  by
  have X := A.X
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 :
    ContinuousAt (fun x : ℝ × ℝ => Rb c (β + (x.1 - a) / 2 ^ n) (x.2 / 2 ^ n)) (a, v) :=
    by
    have h2 :
      ContinuousAt (fun q : ℝ × ℝ => Rb c q.1 q.2) (β + (a - a) / 2 ^ n, v / 2 ^ n) :=
      X.cont.continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, div_pos hv p⟩)
    exact
      ContinuousAt.comp (g := fun q : ℝ × ℝ => Rb c q.1 q.2) (f := fun x : ℝ × ℝ =>
        (β + (x.1 - a) / 2 ^ n, x.2 / 2 ^ n)) h2 (by fun_prop)
  have h3 :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (a, v),
      Rb c (β + (x.1 - a) / 2 ^ n) (x.2 / 2 ^ n) ∈ O ∧ |x.1 - a| < η ∧ 0 < x.2 :=
    by
    refine (h1.eventually (hO.mem_nhds (by simpa using hO'))).and (Eventually.and ?_ ?_)
    · have : ContinuousAt (fun x : ℝ × ℝ => |x.1 - a|) (a, v) := by fun_prop
      exact this.eventually (gt_mem_nhds (by simpa using hη))
    · have : ContinuousAt (fun x : ℝ × ℝ => x.2) (a, v) := by fun_prop
      exact this.eventually (lt_mem_nhds hv)
  obtain ⟨Q, hQ, hQo, hQm⟩ := _root_.eventually_nhds_iff.1 h3
  obtain ⟨_, ⟨x, hx, rfl⟩, hq⟩ :=
    mem_closure_iff.1 hp _ (X.opn Q (fun x hx => ⟨mem_univ _, (hQ x hx).2.2⟩) hQo)
      ⟨_, hQm, rfl⟩
  obtain ⟨b1, b2, b3⟩ := hQ x hx
  refine
    ⟨_, b1, ?_,
      hs (x.1 - a) x.2 b2 b3 (by rw [add_sub_cancel]; exact hV hq) _ (div_pos b3 p)⟩
  rw [X.step_iter _ _ _ (div_pos b3 p), mul_div_cancel₀ _ p.ne', mul_add,
    mul_div_cancel₀ _ p.ne', hβ, show a + (k : ℝ) + (x.1 - a) = x.1 + k by ring,
    X.add _ _ b3]
  exact hq

/-- **Near `x` over `y` the points over the sector are in `Sec'`**, if two rays land at `x`, over
`t` and `t'`, with `Sec'` on the corresponding sides -/
theorem loc_in (A : SD c n y t t' y') {x : ℂ} (hx : (f c)^[n] x = y) (hd : deriv (f c)^[n] x ≠ 0)
    {β β' : ℝ} {k k' : ℤ} (hβ : 2 ^ n * β = t + k) (hβ' : 2 ^ n * β' = t' + k') (hl : Ld (Rb c)
    β x) (hl' : Ld (Rb c) β' x)
    (hs : ∀ ξ v, 0 < ξ → ξ < (t' - t) / 2 ^ n → 0 < v → Rb c (β + ξ) v ∈ Sec' (Rb c) n y y' t t')
        (hs' : ∀ ξ v, 0 < ξ → ξ < (t' - t) / 2 ^ n → 0 < v → Rb c (β' - ξ) v ∈ Sec' (Rb c)
        n y y' t t') :
    ∀ᶠ z in 𝓝 x, (f c)^[n] z ∈ Sec (Rb c) y t t' → z ∈ Sec' (Rb c) n y y' t t' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num A
  have X := A.X
  have p : (0 : ℝ) < 2 ^ n := by positivity
  set g := (f c)^[n] with hg
  have hst : HasStrictDerivAt g (deriv g x) x := ((Pseudo.f_iter_diff c n).analyticAt
      x).hasStrictDerivAt
  set e := (hst.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph g with he
  have hex : x ∈ e.source := (hst.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  have heg : ∀ z, e z = g z := fun z => rfl
  have hyt : y ∈ e.target := by rw [← hx, ← heg]; exact e.map_source hex
  -- the size of the disk
  have hv : ∀ {b : ℝ}, Ld (Rb c) b x → ∃ v₀ > 0, ∀ v, 0 < v → v < v₀ → Rb c b (v / 2 ^ n)
      ∈ e.source := fun {b} hb => by
    obtain ⟨u₀, hu₀, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hb (e.open_source.mem_nhds hex))
    exact ⟨2 ^ n * u₀, mul_pos p hu₀, fun v h2 h3 => h1 ⟨div_pos h2 p, by rwa [div_lt_iff₀ p,
        mul_comm]⟩⟩
  obtain ⟨v₁, hv₁, w₁⟩ := hv hl
  obtain ⟨v₂, hv₂, w₂⟩ := hv hl'
  have hGy : Gr c y = 0 := X.gK y A.C.mem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds
      hyt) ((isOpen_lt X.gc continuous_const).mem_nhds (show Gr c y < min v₁ v₂ by
      rw [hGy]; exact lt_min hv₁ hv₂)))
  set pr := ry (Rb c) y t ∪ ry (Rb c) y t' with hpr
  have hprc : IsClosed pr := (X.ry_closed A.C.land).union (X.ry_closed A.C.land')
  have hgc : ContinuousAt g x := (f_cont c n).continuousAt
  filter_upwards [e.open_source.mem_nhds hex, hgc.preimage_mem_nhds
    (by rw [hx]; exact ball_mem_nhds y hρ)] with z hz hzb hzS
  set B := ball y ρ ∩ prᶜ with hB
  have hBo : IsOpen B := isOpen_ball.inter hprc.isOpen_compl
  have hwB : g z ∈ B := ⟨hzb, Dat.not_pair hzS⟩
  set V := connectedComponentIn B (g z) with hV
  have hVB : V ⊆ B := connectedComponentIn_subset _ _
  have hwV : g z ∈ V := mem_connectedComponentIn hwB
  have hVS : V ⊆ Sec (Rb c) y t t' := comp_sub (X.avoid A.C.mem (by linarith) ⟨by linarith,
      by linarith⟩ one_pos) isPreconnected_connectedComponentIn (hVB.trans inter_subset_right)
      hwV hzS
  -- a point of the pair in the closure
  obtain ⟨q₀, hq₀, hq₀V, hq₀y, hq₀n⟩ : ∃ q ∈ ball y ρ, q ∈ closure V ∧ q ≠ y ∧ q ∉ V := by
    by_contra! hcon
    have h1 : IsPreconnected (ball y ρ \ {y}) := MLC.Surf.isPreconnected_punct y hρ
    have hyV : y ∉ V := fun h => (hVB h).2 (Or.inl (Or.inl rfl))
    have h2 : ball y ρ \ {y} ⊆ V := h1.subset_of_closure_inter_subset hBo.connectedComponentIn ⟨g
        z, ⟨hzb, fun h => hyV (h ▸ hwV)⟩, hwV⟩ fun q hq => hcon q hq.2.1 hq.1 hq.2.2
    obtain ⟨u, hu, hu'⟩ := ((A.C.land.eventually (ball_mem_nhds y hρ)).and
        self_mem_nhdsWithin).exists
    exact (hVB (h2 ⟨hu, X.ray_ne A.C.mem t u hu'⟩)).2 (Or.inl (Or.inr ⟨u, hu', rfl⟩))
  have hq₀p : q₀ ∈ pr := by
    by_contra h
    have h1 : q₀ ∈ B := ⟨hq₀, h⟩
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hq₀V _ (hBo.connectedComponentIn (x := q₀))
        (mem_connectedComponentIn h1)
    exact hq₀n (comp_sub hwB isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        hv hv' (mem_connectedComponentIn h1))
  -- a point of `Sec'` over `V`
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q ∈ e.source, g q ∈ V ∧ q ∈ Sec' (Rb c) n y y' t t' := by
    have hη : 0 < min (t' - t) (1 - (t' - t)) := lt_min (by linarith) (by linarith)
    have hlow : ∀ {θ v : ℝ}, 0 < v → Rb c θ v ∈ ball y ρ → v < v₁ ∧ v < v₂ := fun {θ v} h1 h2 => by
      have := (hball h2).2; rw [mem_ofPred_eq, X.gr _ _ h1] at this; exact lt_min_iff.1 this
    rcases hq₀p with (h | ⟨v, hv, rfl⟩) | h | ⟨v, hv, rfl⟩
    · exact absurd h hq₀y
    · refine cross A hβ hη (fun ξ v h1 h2 h3 v' h4 => ?_) e.open_source hv (w₁ v hv (hlow hv
        hq₀).1) hVS hq₀V
      obtain ⟨j, j1, j2⟩ := X.angle_sec A.hJ A.C.mem n2 (by linarith) A.C.land A.C.land' h2 h3
      obtain ⟨h5, h6⟩ := lt_min_iff.1 h1
      obtain ⟨h7, h8⟩ := abs_lt.1 h5; obtain ⟨h9, h10⟩ := abs_lt.1 h6
      have := int_abs (k := j) (by linarith) (by linarith)
      rw [this, Int.cast_zero, add_zero] at j1
      exact hs _ _ (div_pos (by linarith) p) (by gcongr) h4
    · exact absurd h hq₀y
    · refine cross A hβ' hη (fun ξ v h1 h2 h3 v' h4 => ?_) e.open_source hv (w₂ v hv (hlow hv
        hq₀).2) hVS hq₀V
      obtain ⟨j, j1, j2⟩ := X.angle_sec A.hJ A.C.mem n2 (by linarith) A.C.land A.C.land' h2 h3
      obtain ⟨h5, h6⟩ := lt_min_iff.1 h1
      obtain ⟨h7, h8⟩ := abs_lt.1 h5; obtain ⟨h9, h10⟩ := abs_lt.1 h6
      have := int_abs (k := j) (by linarith) (by linarith)
      rw [this, Int.cast_zero, add_zero] at j2
      have h11 := hs' (-ξ / 2 ^ n) v' (div_pos (by linarith) p) (by gcongr; linarith) h4
      rwa [neg_div, sub_neg_eq_add] at h11
  have hVt : V ⊆ e.target := fun u hu => (hball (hVB hu).1).1
  have h1 : e.symm '' V ⊆ Sec' (Rb c) n y y' t t' := by
    refine comp_sub A.mid_mem (isPreconnected_connectedComponentIn.image _
        (e.symm.continuousOn.mono hVt)) ?_ ⟨g q, hq2, e.left_inv hq1⟩ hq3
    rintro _ ⟨u, hu, rfl⟩ h
    have := A.four_map h
    rw [← hg, ← heg, e.right_inv (hVt hu)] at this
    exact (hVB hu).2 this
  exact h1 ⟨g z, hwV, e.left_inv hz⟩

end MLC.Pb
