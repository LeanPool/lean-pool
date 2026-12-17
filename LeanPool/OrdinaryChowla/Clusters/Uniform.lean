/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Loss
public import LeanPool.OrdinaryChowla.Paths.Reaches

/-! # Uniform constants over the bounded family of radii and repeated lifts -/

@[expose] public section
noncomputable section

/-! ## Transport through the four strong and six weak graph steps -/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C σ θ ξ m m' : ℝ} {V S : Finset α} {E E' Es Ew : Edges α}
variable {T Ts Tw : α → α → ℝ} {i p q r n : ℕ} {x y : α}

omit [DecidableEq α] in
/-- A selected edge suffices for a matched pair of clusters, without
any restriction on the route used to reach the source. -/
theorem matched_at (h : F.Ready C σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hg : F.Gate E E' V r ξ (F.radii C i))
    (hξ : 0 ≤ ξ) (hm : F.N ^ ((99 : ℝ) / 100) ≤ m)
    (hm' : F.N ^ ((989 : ℝ) / 1000) ≤ m') (hstep : m' = ξ * m / 2)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p, q) ∈ E' x y)
    (hr : F.reached r (F.radii C i) m x) :
    F.Matched E r p q x y (F.radii C (i + 1)) m' := by
  classical
  obtain ⟨K, hK, hg⟩ := hg
  obtain ⟨hxy', hgood, huse⟩ := hg hx hy hxy
  obtain ⟨A, hA, hz, hsize⟩ := hr
  have hpos : 0 ≤ F.N ^ ((989 : ℝ) / 1000) := Real.rpow_nonneg h.pos.le _
  have hij : i ≤ 11 := by omega
  rw [hstep, radii_succ]
  exact F.step he (h.radius i) (h.small hij) h.big (h.width_lt hij) hxy'
    hgood hK huse hξ hm (by linarith) hA hz hsize

omit [DecidableEq α] in
/-- Propagation in a graph of positive transitions, allowing a vertex to
remain fixed at any step. -/
theorem propagate_segment {a : ℕ} {m : ℕ → ℝ}
    (h : F.Ready C σ θ) (he : F.Respects E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hlen : a + n ≤ 11)
    (hg : ∀ i < n, F.Gate E E' V r ξ (F.radii C (a + i)))
    (ht : ∀ ⦃x y⦄, 0 < T x y → Link E' V x y)
    (hl : ∀ i ≤ n, F.N ^ ((99 : ℝ) / 100) ≤ m i)
    (hm : ∀ i < n, m (i + 1) = ξ * m i / 2)
    (hstart : ∀ x ∈ S, F.reached r (F.radii C a) (m 0) x)
    (hx : Paths.Reaches T S n x) :
    F.reached r (F.radii C (a + n)) (m n) x := by
  classical
  induction n generalizing x with
  | zero => exact hstart x hx
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hprev : ∀ y, Paths.Reaches T S n y → F.reached r (F.radii C (a + n)) (m n) y :=
      fun _ hy => ih (by omega) (fun i hi => hg i (by omega))
        (fun i hi => hl i (by omega)) (fun i hi => hm i (by omega)) hy
    rcases hx with hx | ⟨y, hy, hxy⟩
    · obtain ⟨A, hA, hz, hsize⟩ := hprev x hx
      have hm0 := (Real.rpow_nonneg h.pos.le _).trans (hl n hn.le)
      have hdecr : m (n + 1) ≤ m n := by
        rw [hm n hn]
        linarith only [mul_le_mul_of_nonneg_right hξ' hm0, hm0]
      exact ⟨A, F.cluster_relax hA (F.radii_mono h.nonneg (by omega)), hz, hdecr.trans hsize⟩
    · obtain ⟨hyV, hxV, ⟨p, q⟩, hE⟩ := ht hxy
      have hlow := (Real.rpow_le_rpow_of_exponent_le h.hN
        (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)).trans (hl (n + 1) le_rfl)
      obtain ⟨_, B, _, hB, _, hz, _, hsize, _⟩ := F.matched_at h he (by omega : a + n ≤ 10)
        (hg n hn) hξ (hl n hn.le) hlow (hm n hn) hyV hxV hE (hprev y hy)
      exact ⟨B, hB, hz, hsize⟩

omit [DecidableEq α] in
/-- A four-step strong route followed by a six-step weak route. -/
theorem propagate (h : F.Ready C σ θ) (he : F.Respects E)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 6, F.Gate E Ew V r F.weak (F.radii C (4 + i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ * F.N) x)
    (hx : ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x) :
    F.reached r (F.radii C 10) (F.size σ θ 4 6) x := by
  classical
  obtain ⟨y, hy, hx⟩ := hx
  have hfirst : F.reached r (F.radii C 4) (F.size σ θ 4 0) y := by
    exact F.propagate_segment (a := 0) (m := fun i => F.size σ θ i 0) h he
      h.theta_pos.le h.upper (by decide) (fun i hi => by simpa using hgs i hi) hs
      (fun _ hi => h.large hi (by decide)) (fun _ _ => F.size_strong _ _ _ _)
      (fun z hz => by simpa using hstart z hz) hy
  exact F.propagate_segment (a := 4) (m := fun j => F.size σ θ 4 j) h he
    h.weak_pos.le h.weak_one (by decide) hgw hw
    (fun j hj => h.large le_rfl (by omega)) (fun _ _ => F.size_weak _ _ _ _)
    (fun z hz => (mem_singleton.mp hz).symm ▸ hfirst) hx

open scoped Classical in
omit [DecidableEq α] in
/-- The seventh weak step retains matching preimages for the comparison
of the two chosen roots. -/
theorem matched_last (h : F.Ready C σ θ) (he : F.Respects E)
    (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p, q) ∈ Ew x y)
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7) :=
  F.matched_at h he le_rfl hg h.weak_pos.le (h.large le_rfl (by decide))
    (h.sufficient le_rfl le_rfl) (F.size_weak σ θ 4 6) hx hy hxy hr

omit [DecidableEq α] [Fintype α] in
/-- Simultaneous root estimate against every terminal cluster. -/
theorem root_last [Finite α] (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x, r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : ℝ, Near ((r : ℝ) ^ F.d * β - F.φ x) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → (x, r) ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ) ^ F.d * β - F.φ v.1)
          (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q ^ F.d)) := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨S, hS, hs, hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  obtain ⟨β, hβ, ha⟩ := F.regular_root hreg h.hsmall h.width_threshold hS' hm hs
  refine ⟨β, hβ, ?_⟩
  intro T hT ht hz
  exact ha T hT (F.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.Clusters.Frame

end

/-! ## Exact compatibility of the lifted frequencies

A matched pair of clusters supplies a second label for each edge.
Coprimality then preserves the sharp original coefficient 1/10 while
raising the scale by the d-th power of the marked prime.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C σ θ : ℝ}
variable {p q r s : ℕ} {E Ew : Edges α} {x y : α}

/-- Lifted frame, with unchanged positions, labels and degree. -/
def lifted (r : ℕ) (hr : r ∈ F.P) (β : α → ℝ) : Frame α :=
  { F with H := (r : ℝ) ^ F.d * F.H, φ := β, hH := mul_pos (pow_pos (F.label_pos hr) _) F.hH }

lemma edge_zoom {b c ε : ℝ} (h : F.D (1 / 10) (x, p) (y, q))
    (hx : Near ((s : ℝ) ^ F.d * b - F.φ x) ε)
    (hy : Near ((s : ℝ) ^ F.d * c - F.φ y) ε) :
    Near ((s : ℝ) ^ F.d * ((q : ℝ) ^ F.d * b - (p : ℝ) ^ F.d * c))
      ((q : ℝ) ^ F.d * ε + (p : ℝ) ^ F.d * ε + (1 / 10) / F.H) := by
  have he := ((hx.pow_mul q F.d).sub (hy.pow_mul p F.d)).add h.2
  convert he using 1
  dsimp only
  ring

/-- Use an exact root at the marked label and an approximate root at a
second label, with no loss in the marked error after division. -/
lemma edge_compat {x' y' : α} {b c : ℝ} (he : F.Respects E)
    (hC : 1 / 10 ≤ C) (hs : F.Small C) (hr : r ∈ F.P) (hs' : s ∈ F.P) (hne : r ≠ s)
    (hxy : (p, q) ∈ E x y) (hxy' : (p, q) ∈ E x' y')
    (hx : Near ((r : ℝ) ^ F.d * b - F.φ x) 0)
    (hy : Near ((r : ℝ) ^ F.d * c - F.φ y) 0)
    (hx' : Near ((s : ℝ) ^ F.d * b - F.φ x') (C / (F.H * F.Q ^ F.d)))
    (hy' : Near ((s : ℝ) ^ F.d * c - F.φ y') (C / (F.H * F.Q ^ F.d))) :
    Near ((q : ℝ) ^ F.d * b - (p : ℝ) ^ F.d * c) (1 / (10 * ((r : ℝ) ^ F.d * F.H))) := by
  have hbase := F.edge_zoom (he hxy).2.2 hx hy
  rw [mul_zero, mul_zero, zero_add, zero_add] at hbase
  have hother := F.edge_zoom (he hxy').2.2 hx' hy'
  have h₁ : (1 / 10) / F.H ≤ F.scale * (C / F.H) :=
    (div_le_div_of_nonneg_right hC F.hH.le).trans
      (le_mul_of_one_le_left (div_nonneg (by linarith) F.hH.le) F.scale_ge)
  have h₂ (t : ℕ) (ht : t ∈ F.P) :
      (t : ℝ) ^ F.d * (C / (F.H * F.Q ^ F.d)) ≤ F.scale * (C / F.H) := by
    have hε : 0 ≤ C / F.H := div_nonneg (by linarith) F.hH.le
    rw [div_mul_eq_div_div]
    apply mul_le_mul (F.power_le ht) (div_le_self hε (one_le_pow₀ F.hQ))
      (div_nonneg hε (pow_pos F.Qpos _).le) (zero_le_one.trans F.scale_ge)
  have h₃ : 0 ≤ F.scale * (C / F.H) := hbase.nonneg.trans h₁
  have h₄ : (1 / 10) / F.H ≤ F.err C := by unfold err; linarith
  have h₅ := add_le_add (add_le_add (h₂ q (he hxy).2.1) (h₂ p (he hxy).1)) h₁
  have h₆ := F.unzoom hr hs' hne hs h₄
    (h₅.trans (le_of_eq (by unfold err; ring))) hbase hother
  convert h₆ using 1
  rw [mul_comm ((r : ℝ) ^ F.d) F.H, div_mul_eq_div_div, div_mul_eq_div_div]

/-- The chosen lift serves all final clusters through the point. -/
def Serves (C σ θ : ℝ) (r : ℕ) (x : α) (b : ℝ) : Prop :=
  ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
    F.size σ θ 4 7 ≤ (T.card : ℝ) → (x, r) ∈ T →
    ∀ v ∈ T, Near ((v.2 : ℝ) ^ F.d * b - F.φ v.1)
      (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q ^ F.d))

lemma matched_other (h : F.Ready C σ θ)
    (hm : F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7))
    {b c : ℝ} (hb : F.Serves C σ θ r x b) (hc : F.Serves C σ θ r y c) :
    ∃ s ∈ F.P, r ≠ s ∧ ∃ x' y', (p, q) ∈ E x' y' ∧
      Near ((s : ℝ) ^ F.d * b - F.φ x') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q ^ F.d)) ∧
      Near ((s : ℝ) ^ F.d * c - F.φ y') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q ^ F.d)) := by
  obtain ⟨A, B, hA, hB, hx, hy, ha, hb', hpre⟩ := hm
  have hsize := F.threshold_le.mpr ((h.large le_rfl le_rfl).trans hb')
  obtain ⟨u, hu, -, v, hv, -, hne⟩ := strong_iff.mp (F.strong_self hB h.width_threshold hsize)
  have hother : ∃ w ∈ B, r ≠ w.2 := by
    by_cases he : r = u.2
    · exact ⟨v, hv, he ▸ hne⟩
    exact ⟨u, hu, he⟩
  obtain ⟨w, hw, hr⟩ := hother
  obtain ⟨x', hx', he⟩ := hpre w hw
  exact ⟨w.2, hB.1 w hw, hr, x', w.1, he, hb A hA ha hx _ hx', hc B hB hb' hy w hw⟩

variable [Fintype α] [DecidableEq α] {V W : Finset α}

omit [DecidableEq α] in
/-- Frequency comparison on the reached subgraph. Outside W we may choose
any exact root, so the first identity holds at every vertex. -/
theorem frequency_lift (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x, r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ) ^ F.d * β x - F.φ x) 0) ∧
      ∀ ⦃x y p q⦄, x ∈ W → y ∈ W → (p, q) ∈ Ew x y →
        Near ((q : ℝ) ^ F.d * β x - (p : ℝ) ^ F.d * β y) (1 / (10 * ((r : ℝ) ^ F.d * F.H))) := by
  classical
  have hchoose (x : α) : ∃ b : ℝ, Near ((r : ℝ) ^ F.d * b - F.φ x) 0 ∧
      (x ∈ W → F.Serves C σ θ r x b) := by
    by_cases hx : x ∈ W
    · obtain ⟨b, hb, ht⟩ := F.root_last h (hreg _ hx) (hreach _ hx)
      exact ⟨b, hb, fun _ => ht⟩
    · refine ⟨F.φ x / (r : ℝ) ^ F.d, Near.of_eq 0 ?_, fun h' => (hx h').elim⟩
      rw [mul_div_cancel₀ _ (pow_pos (F.label_pos hr) _).ne', sub_self, Int.cast_zero]
  let β x := Classical.choose (hchoose x)
  have hβ (x) : Near ((r : ℝ) ^ F.d * β x - F.φ x) 0 ∧ (x ∈ W → F.Serves C σ θ r x (β x)) :=
    Classical.choose_spec (hchoose x)
  refine ⟨β, fun x => (hβ x).1, ?_⟩
  intro x y p q hx hy hxy
  have hm := F.matched_last h he hg (hw hx) (hw hy) hxy (hreach x hx)
  obtain ⟨s, hs, hne, x', y', hxy', hx', hy'⟩ :=
    F.matched_other h hm ((hβ x).2 hx) ((hβ y).2 hy)
  have h₁ := h.radius 11
  have h₂ := h₁.trans (F.le_outer (by linarith))
  have h₃ := h₂.trans (F.le_grow (by linarith))
  have hxy₀ := (hg.choose_spec.2 (hw hx) (hw hy) hxy).1
  exact F.edge_compat he h₃ h.hsmall hr hs hne hxy₀ hxy' (hβ x).1 (hβ y).1 hx' hy'

omit [DecidableEq α] in
/-- Any subgraph of the weak graph supported on the reached set admits
the next frame with its original positions and sharp edge bound. -/
theorem respects_lift {E' : Edges α} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x, r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p, q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p, q) ∈ Ew x y) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ) ^ F.d * β x - F.φ x) 0) ∧
      (F.lifted r hr β).Respects E' := by
  classical
  obtain ⟨β, hβ, hphase⟩ := F.frequency_lift h he hr hg hw hreg hreach
  refine ⟨β, hβ, ?_⟩
  intro x y p q hxy
  obtain ⟨hx, hy, hxy'⟩ := hsub hxy
  obtain ⟨hp, hq, hpos, -⟩ := he (hg.choose_spec.2 (hw hx) (hw hy) hxy').1
  refine ⟨hp, hq, hpos, ?_⟩
  have ha := hphase hx hy hxy'
  rw [div_mul_eq_div_div] at ha
  exact ha

end Chowla.Clusters.Frame

end

open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C R σ θ : ℝ} {i r : ℕ}

lemma packConst_mono (h : C ≤ R) : F.packConst C ≤ F.packConst R := by
  unfold packConst
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono h))
      (Nat.pow_le_pow_left (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono h)
        (by norm_num))) _)) (width_mono (F.outer_mono h))

lemma moveConst_mono (h : C ≤ R) : moveConst C ≤ moveConst R := by
  unfold moveConst
  exact Nat.mul_le_mul (width_mono (mul_le_mul_of_nonneg_left h (by norm_num)))
    (Nat.add_le_add (Nat.pow_le_pow_left (width_mono h) _) (Nat.pow_le_pow_left (width_mono h) _))

lemma width_lt_pack : 2 * width (F.outer C) < F.packConst C := by
  have he : 1 ≤ width C := width_pos C
  have ha : 1 ≤ width (2 * F.outer C) := width_pos _
  have h₁ : 4 ≤ 4 * width C := by omega
  have h₂ : 1 ≤ (width (2 * F.outer C)) ^ 2 := one_le_pow₀ ha
  have h₃ : 4 ≤ 4 * width C * (width (2 * F.outer C)) ^ 2 :=
    h₁.trans (Nat.le_mul_of_pos_right _ h₂)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (width_pos _)

/-- Width is automatic once the terminal packing bound fits the
available N^0.96 power. -/
theorem ready_of_height (hC : 1 / 10 ≤ C) (hN : 1 ≤ F.N)
    (hbig : 2 ≤ F.N ^ ((3 : ℝ) / 10000))
    (hH : F.Q ^ (3 * F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ) ^ F.d) ^ 2 * F.grow (F.outer (F.radii C 11)) < F.Q ^ F.d)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N ^ ((96 : ℝ) / 100))
    (hσ : F.weak ≤ σ) (hθ : F.weak ≤ θ) (hu : θ ≤ 1) : F.Ready C σ θ := by
  refine ⟨hC, hN, hbig, F.small_of_height hH hQ, ?_, hσ, hθ, hu⟩
  have ht : (2 : ℝ) * width (F.outer (F.radii C 11)) < F.packConst (F.radii C 11) := by
    exact_mod_cast F.width_lt_pack
  exact ht.trans_le (hk.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))

lemma lifted_radii (hr : r ∈ F.P) (β : α → ℝ) (C : ℝ) (i : ℕ) :
    (F.lifted r hr β).radii C i = F.radii C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ, radii_succ, ih]
    rfl

lemma lifted_height (hr : r ∈ F.P) (β : α → ℝ) :
    F.H ≤ (F.lifted r hr β).H :=
  le_mul_of_one_le_left F.hH.le (one_le_pow₀ (F.hQ.trans (F.band r hr).1))

lemma small_lifted (hr : r ∈ F.P) (β : α → ℝ) (hC : 0 ≤ C) (h : F.Small C) :
    (F.lifted r hr β).Small C := by
  have hq := F.Qpos
  change 2 * (2 * F.Q) ^ F.d * (3 * (2 * F.Q) ^ F.d * (C / (F.lifted r hr β).H)) < 1
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC F.hH (F.lifted_height hr β)) (by positivity)) (by positivity)

variable {F}

lemma Ready.lift (h : F.Ready C σ θ) (hr : r ∈ F.P) (β : α → ℝ) :
    (F.lifted r hr β).Ready C σ θ := by
  refine ⟨h.hC, h.hN, h.hbig, ?_, ?_, h.hσ, h.hθ, h.upper⟩
  · rw [lifted_radii]
    have hC := h.nonneg.trans (F.radii_ge h.nonneg 11)
    exact F.small_lifted hr β (F.grow_nonneg (hC.trans (F.le_outer hC))) h.hsmall
  · rw [lifted_radii]
    exact h.hwidth

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- One cover at each required radius, with an exceptional-point constant
independent of the round and of the index of that radius. -/
theorem Ready.cover (h : F.Ready C σ θ)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N ^ ((96 : ℝ) / 100)) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii C i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii C i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) * Fintype.card α * F.N ^
        ((4 : ℝ) / 100) := by
  classical
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.small hi)
  have hl : (F.packConst (F.radii C i) : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) :=
    Nat.cast_le.mpr (F.packConst_mono (F.radii_mono h.nonneg hi))
  have hw : (2 : ℝ) * width (F.radii C i) ≤ F.N ^ ((99 : ℝ) / 100) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      ((h.width_lt hi).le.trans (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)))
  obtain ⟨K, bad, hK, hb, hr, hsize, he⟩ := F.covering_power hc hs h.hN (hl.trans hk) hw
  exact ⟨K, bad, hK, hb, hr, hsize, he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Real.rpow_nonneg h.pos.le _))⟩

omit [DecidableEq α] in
/-- A single movement-exception constant is sufficient at all cover radii. -/
theorem Ready.exceptions (h : F.Ready C σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii C i)) r F.cutoff).card : ℝ) ≤
      2 * (moveConst (F.outer (F.radii C 11)) : ℝ) * Fintype.card α * F.N ^ ((105 : ℝ) / 100) := by
  classical
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hd := hc.trans (F.le_outer hc)
  have hs := F.small_mono (F.le_grow hd) (h.small hi)
  apply (F.exceptional_power hr hs hd).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (moveConst_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num)

end Chowla.Clusters.Frame
