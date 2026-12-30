/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverI
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverG

/-! ## 19. Pushing paths out of the collars of the disks -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
namespace Geo
variable {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl)

/-- heights: `f 0 = id`, `f 1 = t` below `2 t`, `f s = id` above `3 t` -/
def ht (t s y : ℝ) : ℝ := (1 - s) * y + s * max t (min y (2 * y - 3 * t))

/-- the deformation of the strip -/
def sq (t s : ℝ) (z : ℂ) : ℂ := (z.re : ℂ) + ((ht t s z.im : ℝ) : ℂ) * Complex.I

lemma sq_im (t s : ℝ) (z : ℂ) : (sq t s z).im = ht t s z.im := by simp [sq]
lemma sq_cont (t : ℝ) : Continuous fun q : ℝ × ℂ => sq t q.1 q.2 := by unfold sq ht; fun_prop
lemma sq_zero (t : ℝ) (z : ℂ) : sq t 0 z = z := by apply Complex.ext <;> simp [sq, ht]
lemma sq_add (t s : ℝ) (z : ℂ) (m : ℤ) : sq t s (z + m) = sq t s z + m := by simp [sq]; ring
lemma ht_high {t s y : ℝ} (ht0 : 0 < t) (hy : 3 * t ≤ y) : ht t s y = y := by
  rw [ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
lemma ht_t {t : ℝ} (s : ℝ) (ht0 : 0 < t) : ht t s t = t := by
  rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
lemma ht_one {t y : ℝ} (hy : y ≤ 2 * t) : ht t 1 y = t := by
  rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
lemma ht_one_ge (t y : ℝ) : t ≤ ht t 1 y := by rw [ht]; linarith [le_max_left t (min y (2 * y - 3
    * t))]
lemma ht_ge {t s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : t ≤ y) : t ≤ ht t s y := by
  rw [ht]; have := le_max_left t (min y (2 * y - 3 * t))
  nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left this hs.1]
lemma ht_mem {t t₀ s y : ℝ} (ht0 : 0 < t) (ht1 : t < t₀) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Ioo 0 t₀) : ht t s y ∈ Ioo 0 t₀ :=
  by
  have h1 := le_max_left t (min y (2 * y - 3 * t))
  have h2 : max t (min y (2 * y - 3 * t)) < t₀ :=
    max_lt ht1 ((min_le_left _ _).trans_lt hy.2)
  exact (convex_Ioo (0 : ℝ) t₀) hy ⟨ht0.trans_le h1, h2⟩ (sub_nonneg.2 hs.2) hs.1 (by ring)

/-- the regular part -/
def Reg : Set X := Y.G ⁻¹' (Y.U \ ⋃ j, Y.K j)

open scoped Classical in
/-- the deformation of the base -/
def bH (s : ℝ) (u : ℂ) : ℂ :=
  if h : ∃ q : ι × ℂ, q.2 ∈ S Y.t₀ ∧ Y.P q.1 q.2 = u then
    Y.P h.choose.1 (sq Y.t s h.choose.2)
  else u

lemma sq_S {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ S Y.t₀) : sq Y.t s z ∈ S Y.t₀ := by
  have := ht_mem Y.t_pos Y.t_lt' hs (y := z.im) hz
  exact ⟨by rw [sq_im]; exact this.1, by rw [sq_im]; exact this.2⟩

lemma bH_low {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i : ι} {z : ℂ} (hz : z ∈ S Y.t₀) :
    Y.bH s (Y.P i z) = Y.P i (sq Y.t s z) :=
  by
  classical
  have h : ∃ q : ι × ℂ, q.2 ∈ S Y.t₀ ∧ Y.P q.1 q.2 = Y.P i z := ⟨(i, z), hz, rfl⟩
  rw [bH, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  set q := h.choose
  obtain ⟨j, w⟩ := q
  simp only at h1 h2 ⊢
  obtain rfl := Y.W_disj _ _ _ (Y.V_W le_rfl j (Y.P_V h1)) (h2 ▸ Y.V_W le_rfl i (Y.P_V hz))
  obtain ⟨m, rfl⟩ := (Y.collar j).inj w (Y.S₀ j h1) z (Y.S₀ j hz) h2
  rw [sq_add, Y.P_int j _ (Y.S₂ j (Y.sq_S hs h1))]

lemma bH_high {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : ℂ} (h : ∀ i, u ∉ Y.V (3 * Y.t) i) :
    Y.bH s u = u :=
  by
  classical
  by_cases h' : ∃ q : ι × ℂ, q.2 ∈ S Y.t₀ ∧ Y.P q.1 q.2 = u
  · obtain ⟨⟨i, z⟩, hz, rfl⟩ := h'
    rw [Y.bH_low hs hz]
    have : 3 * Y.t ≤ z.im := not_lt.1 fun h1 => h i ((Y.low Y.t_lt.le hz).2 ⟨rfl, h1⟩)
    congr 1; apply Complex.ext
    · simp [sq]
    · rw [sq_im, ht_high Y.t_pos this]
  · rw [bH, dite_eq_right h']

lemma bH_cont :
    ContinuousOn (fun q : ℝ × ℂ => Y.bH q.1 q.2) (Icc 0 1 ×ˢ (Y.U \ ⋃ j, Y.K j)) :=
  by
  classical
  have := Y.finι
  rintro ⟨s, u⟩ ⟨hs, hu⟩
  by_cases h : ∃ i, u ∈ Y.V Y.t₀ i
  · obtain ⟨i, h1 | ⟨z, hz, rfl⟩⟩ := h
    · exact absurd (mem_iUnion.2 ⟨i, h1⟩) hu.2
    have h2 : map (Y.P i) (𝓝 z) = 𝓝 (Y.P i z) :=
      by
      refine
        le_antisymm ((Y.P_cont i).continuousAt ((isOpen_S _).mem_nhds (Y.S₂ i hz)))
          fun N hN => ?_
      obtain ⟨O, h3, h4, h5⟩ :=
        _root_.mem_nhds_iff.1 (inter_mem (mem_map.1 hN) ((isOpen_S _).mem_nhds (Y.S₂ i hz)))
      refine
        mem_of_superset ((Y.P_open i O (fun x hx => (h3 hx).2) h4).mem_nhds ⟨z, h5, rfl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; exact (h3 hx).1
    have h3 :
      𝓝[Icc 0 1 ×ˢ (Y.U \ ⋃ j, Y.K j)] (s, Y.P i z) ≤
        map (Prod.map id (Y.P i)) (𝓝[Icc 0 1] s ×ˢ 𝓝 z) :=
      by
      change _ ≤ map (fun q : ℝ × ℂ => (id q.1, Y.P i q.2)) _
      rw [← prod_map_map_eq, h2, map_id, nhdsWithin_prod_eq];
      exact prod_mono le_rfl nhdsWithin_le_nhds
    refine Tendsto.mono_left ?_ h3
    rw [tendsto_map'_iff]
    change Tendsto _ _ (𝓝 (Y.bH s (Y.P i z)))
    rw [Y.bH_low hs hz]
    have h4 : ContinuousAt (fun q : ℝ × ℂ => Y.P i (sq Y.t q.1 q.2)) (s, z) :=
      ContinuousAt.comp (g := Y.P i)
        ((Y.P_cont i).continuousAt ((isOpen_S _).mem_nhds (Y.S₂ i (Y.sq_S hs hz))))
        (sq_cont _).continuousAt
    have h5 : 𝓝[Icc 0 1] s ×ˢ 𝓝 z ≤ 𝓝 (s, z) :=
      by rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl
    refine (h4.tendsto.mono_left h5).congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin ((isOpen_S Y.t₀).mem_nhds hz)] with q
      hq
    exact (Y.bH_low hq.1 hq.2).symm
  · push Not at h
    have h1 : ∀ i, u ∉ Y.Vb (3 * Y.t) i := fun i h' => h i (Y.Vb_V Y.t_lt i h')
    have h2 : ∀ᶠ q in 𝓝[Icc 0 1 ×ˢ (Y.U \ ⋃ j, Y.K j)] (s, u), Y.bH q.1 q.2 = q.2 :=
      by
      have h3 : ∀ᶠ v in 𝓝 u, ∀ i, v ∉ Y.Vb (3 * Y.t) i :=
        eventually_all.2 fun i =>
          (Y.Vb_closed (by linarith [Y.t_pos]) Y.t_lt.le i).isOpen_compl.mem_nhds (h1 i)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds
          (continuousAt_snd.eventually (p := fun v : ℂ => ∀ i, v ∉ Y.Vb (3 * Y.t) i)
            h3)] with
        q hq h4
      exact Y.bH_high hq.1 fun i h' => h4 i (Y.V_Vb i h')
    refine
      (continuousAt_snd.continuousWithinAt).congr_of_eventuallyEq h2
        (Y.bH_high hs fun i h' => h1 i (Y.V_Vb i h'))

lemma bH_maps {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : ℂ} (hu : u ∈ Y.U \ ⋃ j, Y.K j) :
    Y.bH s u ∈ Y.U \ ⋃ j, Y.K j :=
  by
  classical
  by_cases h : ∃ i, u ∈ Y.V (3 * Y.t) i
  · obtain ⟨i, h1 | ⟨z, hz, rfl⟩⟩ := h
    · exact absurd (mem_iUnion.2 ⟨i, h1⟩) hu.2
    · have hz' : z ∈ S Y.t₀ := S_mono Y.t_lt.le hz
      rw [Y.bH_low hs hz']; exact Y.P_maps (Y.S₂ i (Y.sq_S hs hz'))
  · push Not at h; rwa [Y.bH_high hs h]

lemma exists_push' :
    ∃ L : C(unitInterval × ↥Y.Reg, ↥Y.Reg),
      (∀ a, L (0, a) = a) ∧ ∀ q, Y.G (L q) = Y.bH q.1 (Y.G q.2) :=
  by
  classical
  set B := Y.U \ ⋃ j, Y.K j
  have hc : IsCoveringMap (B.restrictPreimage Y.G) :=
    (Y.cov.mono fun u hu => Y.off_K hu).isCoveringMap_restrictPreimage
  let H : C(unitInterval × ↥(Y.G ⁻¹' B), B) :=
    ⟨fun q => ⟨Y.bH q.1 (Y.G q.2), Y.bH_maps q.1.property q.2.property⟩,
      by
      refine Continuous.subtype_mk ?_ _
      exact
        Y.bH_cont.comp_continuous (f := fun q : unitInterval × ↥(Y.G ⁻¹' B) =>
          ((q.1 : ℝ), Y.G q.2)) (by have := Y.cont; fun_prop) fun q => ⟨q.1.property, q.2.property⟩⟩
  have hH0 : ∀ a, H (0, a) = B.restrictPreimage Y.G ((ContinuousMap.id _) a) := fun a =>
    Subtype.ext
      (by
        change Y.bH ((0 : unitInterval) : ℝ) (Y.G a) = Y.G a
        by_cases h : ∃ i, Y.G a ∈ Y.V (3 * Y.t) i
        · obtain ⟨i, h1 | ⟨z, hz, e⟩⟩ := h
          · exact absurd (mem_iUnion.2 ⟨i, h1⟩) a.property.2
          · rw [← e, Y.bH_low (0 : unitInterval).property (S_mono Y.t_lt.le hz)]; simp [sq_zero]
        · push Not at h; exact Y.bH_high (0 : unitInterval).property h)
  exact
    ⟨hc.liftHomotopy H (ContinuousMap.id _) hH0, fun a => hc.liftHomotopy_zero H _ hH0 a,
      fun q => congrArg Subtype.val (congrFun (hc.liftHomotopy_lifts H _ hH0) q)⟩

/-- **The deformation on the surface**, by homotopy lifting. -/
theorem exists_push :
    ∃ R : unitInterval × X → X,
      ContinuousOn R (univ ×ˢ Y.Reg) ∧
        (∀ x ∈ Y.Reg, R (0, x) = x) ∧
          (∀ s, ∀ x ∈ Y.Reg, R (s, x) ∈ Y.Reg) ∧
            (∀ i φ, Y.Lf i φ → ∀ z ∈ S Y.t₀, ∀ s, R (s, φ z) = φ (sq Y.t s z)) ∧
              ∀ x ∈ Y.Reg, (∀ i, Y.G x ∉ Y.V (3 * Y.t) i) → ∀ s, R (s, x) = x :=
  by
  classical
  obtain ⟨L, hL0, hL⟩ := Y.exists_push'
  obtain ⟨R, hR⟩ :
    ∃ R : unitInterval × X → X, ∀ s x (h : x ∈ Y.Reg), R (s, x) = L (s, ⟨x, h⟩) :=
    ⟨fun q => if h : q.2 ∈ Y.Reg then L (q.1, ⟨q.2, h⟩) else q.2, fun s x h =>
      dite_eq_left h⟩
      -- uniqueness of lifted tracks
  have key :
    ∀ x ∈ Y.Reg,
      ∀ c : unitInterval → X,
        Continuous c → c 0 = x → (∀ s, Y.G (c s) = Y.bH s (Y.G x)) → ∀ s, R (s, x) = c s :=
    fun x hx c hc' h0 h1 s => by
    rw [hR s x hx]
    have c1 : Continuous fun s : unitInterval => (L (s, ⟨x, hx⟩) : X) :=
      continuous_subtypeVal.comp
        (L.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    exact
      Surf.lift_unique Y.cov (isPreconnected_univ (α := unitInterval)) (g₁ := fun s =>
        (L (s, ⟨x, hx⟩) : X)) (g₂ := c) c1.continuousOn hc'.continuousOn
        (fun a _ => (hL _).trans (h1 a).symm) (fun _ _ => Y.off _) (mem_univ 0)
        (by rw [hL0]; exact h0.symm) (mem_univ s)
  refine
    ⟨R, ?_, fun x hx => by rw [hR _ _ hx, hL0], fun s x hx => by
      rw [hR _ _ hx]
      exact (L _).property, fun i φ hφ z hz s => ?_, fun x hx h s => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      Continuous fun q : ↥((univ : Set unitInterval) ×ˢ Y.Reg) =>
        (L (q.val.1, ⟨q.val.2, q.property.2⟩) : X) :=
      by fun_prop
    exact this.congr fun q => (hR _ _ q.property.2).symm
  · have hz' := Y.S₂ i hz
    have hr : φ z ∈ Y.Reg := by
      change Y.G (φ z) ∈ Y.U \ ⋃ j, Y.K j
      rw [hφ.2 z hz']
      exact Y.P_maps hz'
    refine key (φ z) hr (fun s => φ (sq Y.t s z)) ?_ ?_ (fun s => ?_) s
    · have c3 : Continuous fun s : unitInterval => sq Y.t s z := by unfold sq ht; fun_prop
      exact hφ.1.comp_continuous c3 fun s => Y.S₂ i (Y.sq_S s.property hz)
    · simp [sq_zero]
    · rw [hφ.2 _ (Y.S₂ i (Y.sq_S s.property hz)), hφ.2 z hz', Y.bH_low s.property hz]
  · exact key x hx (fun _ => x) continuous_const rfl (fun s => (Y.bH_high s.property h).symm) s

/-- the deformation -/
def push : unitInterval × X → X := Y.exists_push.choose
lemma push_cont : ContinuousOn Y.push (univ ×ˢ Y.Reg) := Y.exists_push.choose_spec.1
lemma push_zero {x : X} (hx : x ∈ Y.Reg) : Y.push (0, x) = x := Y.exists_push.choose_spec.2.1 x hx
lemma push_lf {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {z : ℂ} (hz : z ∈ S Y.t₀)
    (s : unitInterval) : Y.push (s, φ z) = φ (sq Y.t s z) :=
  Y.exists_push.choose_spec.2.2.2.1 i φ h z hz s
lemma push_high {x : X} (hx : x ∈ Y.Reg) (h : ∀ i, Y.G x ∉ Y.V (3 * Y.t) i)
    (s : unitInterval) : Y.push (s, x) = x :=
  Y.exists_push.choose_spec.2.2.2.2 x hx h s

lemma S0_Reg : Y.arch.S ∅ ⊆ Y.Reg := fun _ h => Y.S0_base h

lemma Lf.reg {Y : Geo ι X Isl} {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {z : ℂ} (hz : z ∈ S (Y.h i))
    : φ z ∈ Y.Reg := by
  change Y.G (φ z) ∈ Y.U \ ⋃ j, Y.K j; rw [h.2 z hz]; exact Y.P_maps hz

/-- a point of the collar has a lift -/
lemma low_Lf {x : X} (hx : x ∈ Y.Reg) {s : ℝ} (hs : s ≤ Y.t₀) {i : ι}
    (h : Y.G x ∈ Y.V s i) : ∃ φ, Y.Lf i φ ∧ ∃ z ∈ S s, φ z = x :=
  by
  rcases h with h | ⟨z, hz, e⟩
  · exact absurd (mem_iUnion.2 ⟨i, h⟩) hx.2
  · obtain ⟨φ, h1, h2⟩ := Y.exists_Lf (Y.S₂ i (S_mono hs hz)) e.symm
    exact ⟨φ, h1, z, hz, h2⟩

lemma lf_S0 {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {z : ℂ} (hz : z ∈ S Y.t₀) :
    φ z ∈ Y.arch.S ∅ ↔ Y.t ≤ z.im :=
  by
  rw [Y.S0_iff, h.2 z (Y.S₂ i hz)]
  constructor
  · exact fun h1 => not_lt.1 fun h2 => h1.2 i ((Y.low Y.t_pos' hz).2 ⟨rfl, h2⟩)
  · exact fun h1 =>
      ⟨(Y.P_maps (Y.S₂ i hz)).1, fun j h2 => not_lt.2 h1 ((Y.low Y.t_pos' hz).1 h2).2⟩

lemma push_S0 {x : X} (hx : x ∈ Y.arch.S ∅) (s : unitInterval) : Y.push (s, x) ∈ Y.arch.S ∅ := by
  classical
  by_cases h : ∃ i, Y.G x ∈ Y.V (3 * Y.t) i
  · obtain ⟨i, h⟩ := h
    obtain ⟨φ, hφ, z, hz, rfl⟩ := Y.low_Lf (Y.S0_Reg hx) Y.t_lt.le h
    have hz' : z ∈ S Y.t₀ := S_mono Y.t_lt.le hz
    rw [Y.push_lf hφ hz', Y.lf_S0 hφ (Y.sq_S s.property hz'), sq_im]
    exact ht_ge s.property ((Y.lf_S0 hφ hz').1 hx)
  · push Not at h; rwa [Y.push_high (Y.S0_Reg hx) h]

lemma push_one_S0 {x : X} (hx : x ∈ Y.Reg) : Y.push (1, x) ∈ Y.arch.S ∅ := by
  classical
  by_cases h : ∃ i, Y.G x ∈ Y.V (3 * Y.t) i
  · obtain ⟨i, h⟩ := h
    obtain ⟨φ, hφ, z, hz, rfl⟩ := Y.low_Lf hx Y.t_lt.le h
    have hz' : z ∈ S Y.t₀ := S_mono Y.t_lt.le hz
    rw [Y.push_lf hφ hz', Y.lf_S0 hφ (Y.sq_S (1 : unitInterval).property hz'), sq_im]
    exact ht_one_ge _ _
  · push Not at h; rw [Y.push_high hx h]
    exact Y.S0_iff.2 ⟨hx.1, fun i h' => h i (Y.V_mono (by linarith [Y.t_pos]) i h')⟩

lemma push_line {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {z : ℂ} (hz : z.im = Y.t)
    (s : unitInterval) : Y.push (s, φ z) = φ z :=
  by
  rw [Y.push_lf h (Y.line_S hz)]; congr 1; apply Complex.ext
  · simp [sq]
  · rw [sq_im, hz, ht_t _ Y.t_pos]

lemma push_fix {I : Isl} {x : X} (h1 : x ∈ Y.arch.isle I) (h2 : x ∈ Y.arch.S ∅)
    (s : unitInterval) : Y.push (s, x) = x := by
  obtain ⟨φ, hφ, -, z, hz, rfl⟩ := Y.bdry_Lf h1 h2; exact Y.push_line hφ hz s

lemma push_one_isle {J : Isl} {x : X} (hx : x ∈ Y.Reg) (h1 : x ∈ Y.ile J)
    (h2 : Y.G x ∈ Y.V (2 * Y.t) (Y.own J)) : Y.push (1, x) ∈ Y.arch.isle J :=
  by
  have h3 : 2 * Y.t ≤ Y.t₀ := by linarith [Y.t_lt, Y.t_pos]
  obtain ⟨φ, hφ, z, hz, rfl⟩ := Y.low_Lf hx h3 h2
  have hz' : z ∈ S Y.t₀ := S_mono h3 hz
  rw [Y.push_lf hφ hz']
  have h4 : (sq Y.t ((1 : unitInterval) : ℝ) z).im = Y.t := by rw [sq_im]; exact ht_one hz.2.le
  obtain ⟨J', -, h6⟩ := hφ.isl
  obtain rfl := Y.ile_disj _ _ _ (h6 z hz') h1
  refine ⟨h6 _ (Y.line_S h4), ?_⟩
  change Y.G _ ∈ Y.Vb Y.t (Y.own J')
  rw [hφ.2 _ (Y.S₂ _ (Y.line_S h4))]; exact (Y.low_c Y.t_lt' (Y.line_S h4)).2 ⟨rfl, h4.le⟩

/-- a path in `Σ°` with ends in islands is homotopic to the pushed path, with fixed ends -/
lemma hom_push {a : unitInterval → X} (ha : Continuous a) (h : ∀ y, a y ∈ Y.arch.S ∅)
    {I J : Isl} (h0 : a 0 ∈ Y.arch.isle I) (h1 : a 1 ∈ Y.arch.isle J) :
    Hom (Y.arch.S ∅) {a 0} {a 1} a fun y => Y.push (1, a y) :=
  by
  have :=
    Hom.of_map (S := Y.arch.S ∅) (B := {a 0}) (B' := {a 1}) (H :=
      fun q : unitInterval × unitInterval => Y.push (q.1, a q.2))
      (Y.push_cont.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, Y.S0_Reg (h _)⟩)
      (fun q => Y.push_S0 (h _) _) (fun s => Y.push_fix h0 (h _) s) fun s =>
      Y.push_fix h1 (h _) s
  simpa only [Y.push_zero (Y.S0_Reg (h _))] using this

/-- the preimage of the thin disks in the strip -/
def Pr (i : ι) : Set ℂ := {z ∈ S (Y.h i) | ∃ j, Y.P i z ∈ Y.V (2 * Y.t) j}

lemma two_le : 2 * Y.t ≤ Y.t₀ := by linarith [Y.t_lt, Y.t_pos]

lemma Pr_open (i : ι) : IsOpen (Y.Pr i) :=
  by
  have : Y.Pr i = S (Y.h i) ∩ Y.P i ⁻¹' ⋃ j, Y.V (2 * Y.t) j := by ext z; simp [Pr]
  rw [this];
  exact
    (Y.P_cont i).isOpen_inter_preimage (isOpen_S _)
      (isOpen_iUnion fun j => Y.V_open (by linarith [Y.t_pos]) Y.two_le j)

/-- a component of the preimage of the thin disks is mapped into one island -/
lemma comp_isl {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {C : Set ℂ} (hC : IsPreconnected C)
    (hCP : C ⊆ Y.Pr i) {J : Isl} {z : ℂ} (hz : z ∈ C) (hJ : φ z ∈ Y.ile J) :
    ∀ w ∈ C, φ w ∈ Y.ile J ∧ Y.G (φ w) ∈ Y.V (2 * Y.t) (Y.own J) :=
  by
  classical
  have h1 : ∀ w ∈ C, ∃ J, φ w ∈ Y.ile J ∧ Y.G (φ w) ∈ Y.V (2 * Y.t) (Y.own J) := fun w hw =>
    by
    obtain ⟨hw1, j, hj⟩ := hCP hw
    rw [← h.2 w hw1] at hj
    obtain ⟨J, rfl, hJ⟩ := Y.ile_at _ _ (Y.V_W Y.two_le j hj)
    exact ⟨J, hJ, hj⟩
  have hc : IsPreconnected (φ '' C) := hC.image _ (h.1.mono fun w hw => (hCP hw).1)
  have h4 :=
    hc.subset_left_of_subset_union (Y.ile_open J)
      (isOpen_iUnion fun J' : { J' // J' ≠ J } => Y.ile_open J')
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨J', hJ'⟩ := mem_iUnion.1 hx'
        exact J'.property (Y.ile_disj _ _ _ hJ' hx))
      (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨J', h5, -⟩ := h1 w hw
        by_cases hJ' : J' = J
        · exact .inl (hJ' ▸ h5)
        · exact .inr (mem_iUnion.2 ⟨⟨J', hJ'⟩, h5⟩))
      ⟨φ z, mem_image_of_mem _ hz, hJ⟩
  intro w hw
  obtain ⟨J', h5, h6⟩ := h1 w hw
  obtain rfl := Y.ile_disj _ _ _ h5 (h4 ⟨w, hw, rfl⟩)
  exact ⟨h5, h6⟩

/-- **Paths with lifts under one lift of the annular cover that end in one component are in one
class** ([Jas26a, proof of Lemma 3.4(a)]). -/
theorem Lf.seq {Y : Geo ι X Isl} {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {ψ ψ' : unitInterval → ℂ}
    (hψ : Continuous ψ) (hψ' : Continuous ψ') (hS : ∀ y, ψ y ∈ S (Y.h i)) (hS' : ∀ y,
    ψ' y ∈ S (Y.h i))
    (h1 : ∀ y, φ (ψ y) ∈ Y.arch.S ∅) (h1' : ∀ y, φ (ψ' y) ∈ Y.arch.S ∅) (h0 : (ψ 0).im = Y.t)
        (h0' : (ψ' 0).im = Y.t) {J J' : Isl} (hJ : φ (ψ 1) ∈ Y.arch.isle J) (hJ' : φ (ψ' 1)
        ∈ Y.arch.isle J')
    (hC : ψ 1 ∈ Y.Pr i) (hC' : ψ' 1 ∈ connectedComponentIn (Y.Pr i) (ψ 1)) : Seq Y.arch (φ ∘ ψ)
        (φ ∘ ψ') := by
  set C := connectedComponentIn (Y.Pr i) (ψ 1)
  have hCo : IsOpen C := (Y.Pr_open i).connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hC
  have hCP : C ⊆ Y.Pr i := connectedComponentIn_subset _ _
  have hm : ψ 1 ∈ C := mem_connectedComponentIn hC
  have hCJ := Y.comp_isl h hCc.isPreconnected hCP hm hJ.1
  obtain ⟨β, hβ⟩ := ((hCo.isConnected_iff_isPathConnected).1 hCc).joinedIn _ hm _ hC'
  obtain ⟨I, hI, hI'⟩ := h.isl
  -- bounds for the heights
  have hb : ∀ f : unitInterval → ℂ, Continuous f → (∀ y, f y ∈ S (Y.h i)) → ∃ m M : ℝ,
      0 < m ∧ M < Y.h i ∧ ∀ y, m ≤ (f y).im ∧ (f y).im ≤ M := fun f hf hfS => by
    obtain ⟨y₁, -, h2⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set unitInterval))
        univ_nonempty (f := fun y => (f y).im) (by fun_prop)
    obtain ⟨y₂, -, h3⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set unitInterval))
        univ_nonempty (f := fun y => (f y).im) (by fun_prop)
    exact ⟨_, _, (hfS y₁).1, (hfS y₂).2, fun y => ⟨h2 (mem_univ y), h3 (mem_univ y)⟩⟩
  obtain ⟨m₁, M₁, a1, a2, a3⟩ := hb ψ hψ hS
  obtain ⟨m₂, M₂, b1, b2, b3⟩ := hb ψ' hψ' hS'
  obtain ⟨m₃, M₃, c1, c2, c3⟩ := hb β β.continuous fun y => (hCP (hβ y)).1
  let m := min m₁ (min m₂ m₃); let M := max M₁ (max M₂ M₃)
  have hm0 : 0 < m := lt_min a1 (lt_min b1 c1)
  have hM : M < Y.h i := max_lt a2 (max_lt b2 c2)
  let cl : ℂ → ℂ := fun z => (z.re : ℂ) + ((max m (min z.im M) : ℝ) : ℂ) * Complex.I
  have hcl : Continuous cl := by fun_prop
  have hmM : m ≤ M := (min_le_left _ _).trans (((a3 0).1.trans (a3 0).2).trans (le_max_left _ _))
  have hclS : ∀ z, cl z ∈ S (Y.h i) := fun z => by
    have e : (cl z).im = max m (min z.im M) := by simp [cl]
    exact ⟨by rw [e]; exact hm0.trans_le (le_max_left _ _),
      by rw [e]; exact (max_le hmM (min_le_right _ _)).trans_lt hM⟩
  have hcl' : ∀ z : ℂ, m ≤ z.im → z.im ≤ M → cl z = z := fun z h2 h3 => by apply Complex.ext <;>
      simp [cl, h2, h3]
  have eψ : ∀ y, cl (ψ y) = ψ y := fun y => hcl' _ ((min_le_left _ _).trans (a3 y).1)
      ((a3 y).2.trans (le_max_left _ _))
  have eψ' : ∀ y, cl (ψ' y) = ψ' y := fun y => hcl' _ (((min_le_right _ _).trans (min_le_left _
      _)).trans (b3 y).1) ((b3 y).2.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have eβ : ∀ y, cl (β y) = β y := fun y => hcl' _ (((min_le_right _ _).trans (min_le_right _
      _)).trans (c3 y).1) ((c3 y).2.trans ((le_max_right _ _).trans (le_max_right _ _)))
  let L : unitInterval × unitInterval → ℂ := fun q => cl (((1 - q.1 : ℝ) : ℂ) * ψ q.2 + ((q.1 : ℝ)
      : ℂ) * ψ' q.2 + ((q.2 : ℝ) : ℂ) * (β q.1 - ((1 - q.1 : ℝ) : ℂ) * ψ 1 - ((q.1 : ℝ) : ℂ)
      * ψ' 1))
  have hL : Continuous L := hcl.comp (by fun_prop)
  have hLS : ∀ q, L q ∈ S (Y.h i) := fun q => hclS _
  have hL0 : ∀ y, L (0, y) = ψ y := fun y => by simp [L, β.source, eψ]
  have hL1 : ∀ y, L (1, y) = ψ' y := fun y => by simp [L, β.target, eψ']
  have hLb : ∀ s, (L (s, 0)).im = Y.t := fun s => by
    have e : ((1 - (s : ℝ) : ℝ) : ℂ) * ψ 0 + ((s : ℝ) : ℂ) * ψ' 0 = (((1 - s) * (ψ 0).re + s * (ψ'
        0).re : ℝ) : ℂ) + (Y.t : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp [h0, h0']; ring
    have e2 : L (s, 0) = cl ((((1 - s) * (ψ 0).re + s * (ψ' 0).re : ℝ) : ℂ) + (Y.t : ℂ)
        * Complex.I) := by simp only [L]; rw [e]; simp
    have h2 := a3 0; rw [h0] at h2
    rw [e2, hcl' _ (le_of_le_of_eq ((min_le_left _ _).trans h2.1) (by simp)) (le_of_eq_of_le (by
        simp) (h2.2.trans (le_max_left _ _)))]; simp
  have hLt : ∀ s, L (s, 1) = β s := fun s => by
    simp only [L]
    refine Eq.trans ?_ (eβ s)
    congr 1
    push_cast
    simp
  let H : unitInterval × unitInterval → X := fun q => Y.push (1, φ (L q))
  have hH : Continuous H := Y.push_cont.comp_continuous (continuous_const.prodMk
      (h.1.comp_continuous hL hLS)) fun q => ⟨mem_univ _, h.reg (hLS q)⟩
  have hbot : ∀ s, H (s, 0) ∈ Y.arch.isle I := fun s => by
    have h2 := Y.line_S (hLb s)
    simp only [H]; rw [Y.push_line h (hLb s)]
    refine ⟨hI' _ h2, ?_⟩
    change Y.G _ ∈ Y.Vb Y.t (Y.own I)
    rw [h.2 _ (hLS _), hI]; exact (Y.low_c Y.t_lt' h2).2 ⟨rfl, (hLb s).le⟩
  have key := Hom.of_map (S := Y.arch.S ∅) (B := Y.arch.isle I) (B' := Y.arch.isle J)
      hH (fun q => Y.push_one_S0 (h.reg (hLS q))) hbot fun s => by
    simp only [H, hLt]
    have := hCJ _ (hβ s)
    exact Y.push_one_isle (h.reg (hCP (hβ s)).1) this.1 this.2
  simp only [H, hL0, hL1] at key
  have k0 : φ (ψ 0) ∈ Y.arch.isle I := by have := hbot 0; simp only [H, hL0] at this; rwa
      [Y.push_line h h0] at this
  have k0' : φ (ψ' 0) ∈ Y.arch.isle I := by have := hbot 1; simp only [H, hL1] at this; rwa
      [Y.push_line h h0'] at this
  have k1' : φ (ψ' 1) ∈ Y.arch.isle J := by
    obtain rfl := Y.ile_disj _ _ _ (hCJ _ hC').1 hJ'.1
    exact hJ'
  have ca : Continuous (φ ∘ ψ) := h.1.comp_continuous hψ hS
  have ca' : Continuous (φ ∘ ψ') := h.1.comp_continuous hψ' hS'
  refine ⟨I, J, ((Y.hom_push ca h1 k0 hJ).mono subset_rfl (by simpa using k0) (by simpa using
      hJ)).trans (key.trans ?_)⟩
  exact ((Y.hom_push ca' h1' k0' k1').mono subset_rfl (by simpa using k0') (by simpa using
      k1')).symm

/-- a path with a lift of height `t` at both ends can be pushed into the island -/
theorem Lf.exc {Y : Geo ι X Isl} {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {ψ : unitInterval → ℂ}
    (hψ : Continuous ψ) (hS : ∀ y, ψ y ∈ S (Y.h i)) (h1 : ∀ y, φ (ψ y) ∈ Y.arch.S ∅)
    (h0 : (ψ 0).im = Y.t) (h0' : (ψ 1).im = Y.t) {I : Isl} (hI : φ (ψ 0) ∈ Y.ile I) :
    ∃ b : unitInterval → X,
      Continuous b ∧ (∀ y, b y ∈ Y.ile I) ∧ Hom (Y.arch.S ∅) {b 0} {b 1} b (φ ∘ ψ) :=
  by
  obtain ⟨I', hi, h2⟩ := h.isl
  obtain rfl := Y.ile_disj _ _ _ (h2 _ (Y.line_S h0)) hI
  let q : unitInterval → ℂ := fun y => ((1 - y : ℝ) : ℂ) * ψ 0 + ((y : ℝ) : ℂ) * ψ 1
  have hq : Continuous q := by fun_prop
  have hqt : ∀ y, (q y).im = Y.t := fun y => by simp [q, h0, h0']; ring
  have hqS : ∀ y, q y ∈ S (Y.h i) := fun y => Y.S₂ i (Y.line_S (hqt y))
  have q0 : q 0 = ψ 0 := by simp [q]
  have q1 : q 1 = ψ 1 := by simp [q]
  have hg : ContinuousOn (fun z => Y.push (1, φ z)) (S (Y.h i)) :=
    Y.push_cont.comp (continuousOn_const.prodMk h.1) fun z hz => ⟨mem_univ _, h.reg hz⟩
  have key :=
    hom_convex (convex_S (Y.h i)) hg (S := Y.arch.S ∅)
      (fun z hz => Y.push_one_S0 (h.reg hz)) hq hψ hqS hS q0 q1
  have e1 : (fun z => Y.push (1, φ z)) ∘ q = φ ∘ q :=
    funext fun y => Y.push_line h (hqt y) 1
  rw [e1] at key
  have isl : ∀ z : ℂ, z.im = Y.t → φ z ∈ Y.arch.isle I' := fun z hz => ⟨h2 _ (Y.line_S hz), by
    change Y.G _ ∈ Y.Vb Y.t (Y.own I');
      rw [h.2 _ (Y.S₂ i (Y.line_S hz)), hi];
      exact (Y.low_c Y.t_lt' (Y.line_S hz)).2 ⟨rfl, hz.le⟩⟩
  have k2 := Y.hom_push (h.1.comp_continuous hψ hS) h1 (isl _ h0) (isl _ h0')
  refine
    ⟨φ ∘ q, h.1.comp_continuous hq hqS, fun y => h2 _ (Y.line_S (hqt y)),
      key.trans ?_ |>.mono subset_rfl ?_ ?_⟩
  · exact
      k2.symm.mono subset_rfl (by simp [q0, Y.push_line h h0])
        (by simp [q1, Y.push_line h h0'])
  · simp [q0, Y.push_line h h0]
  · simp [q1, Y.push_line h h0']

end Geo
end MLC.SCov
