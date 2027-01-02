/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfLeading

/-!
# Local degree on small circles around an isolated zero
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology unitInterval Real InnerProductSpace
open scoped ContDiff

variable {u v p q : Plane} {k l : ℕ} {C E : ℂ} {f : ℂ → ℂ} {D : ℤ}

/-- The map is nonzero in some punctured neighborhood of the origin. -/
def Isolated (f : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0

/-- The map is continuous throughout a neighborhood of the origin. -/
def ContinuousGerm (f : ℂ → ℂ) : Prop := ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z

lemma pair_cont (a : Smooth u) (b : Smooth v) : ContinuousGerm (couple u v) := by
  filter_upwards [a, b] with z h g
  have e : couple u v = fun z => (u z : ℂ) + (v z : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [couple]
  rw [e]
  exact (Complex.continuous_ofReal.continuousAt.comp h.continuousAt).add
    ((Complex.continuous_ofReal.continuousAt.comp g.continuousAt).mul continuousAt_const)

lemma ContinuousGerm.circles (c : ContinuousGerm f) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (fun t => f (ringPt r t)) := by
  filter_upwards [all_small_circles c] with r h
  have cr : Continuous (ringPt r) := by unfold ringPt rayPt phase;fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (h (2 * π * t)).comp (f := ringPt r) (x := t) cr.continuousAt

lemma unique_degree (c : ContinuousGerm f) {D' : ℤ} (d : LocalDegree f D)
    (e : LocalDegree f D') : D = D' := by
  obtain ⟨r, ⟨a, b⟩, g⟩ := ((Filter.Eventually.and d e).and c.circles).exists
  exact a.unique b g (congrArg f (ring_close r))

/-- The order-independent definition by all sufficiently small circles
is well posed on every isolated continuous germ. -/
theorem degree_exists (c : ContinuousGerm f) (h : Isolated f) :
    ∃! D : ℤ, LocalDegree f D := by
  unfold Isolated at h
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hd, H⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and c h)
  let a := δ / 2
  have ha : 0 < a := half_pos hd
  have hb : a < δ := half_lt_self hd
  have close (r : ℝ) (hr : 0 < r) (hr' : r < δ) (t : I) :
      ContinuousAt f (ringPt r t) ∧ f (ringPt r t) ≠ 0 := by
    have e : ‖ringPt r t‖ = r := rayPt_norm hr.le _
    have A := H (show dist (ringPt r t) 0 < δ by rwa [dist_zero_right, e])
    exact ⟨A.1, A.2 (norm_pos_iff.mp (e.symm ▸ hr))⟩
  have cr : Continuous (ringPt a) := by unfold ringPt rayPt phase;fun_prop
  let γ : Boundary := ⟨⟨fun t => f (ringPt a t),
    continuous_iff_continuousAt.mpr fun t =>
      (close a ha hb t).1.comp cr.continuousAt⟩,
    congrArg f (ring_close a), fun t => (close a ha hb t).2⟩
  have e : LocalDegree f γ.degree := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with r hr hs
    have rp : 0 < r := hr
    let b (s : I) := (1 - (s : ℝ)) * a + (s : ℝ) * r
    have B (s : I) : 0 < b s ∧ b s < δ := by
      unfold b
      have lo := s.property.1
      have hi := s.property.2
      constructor
      · rcases lo.eq_or_lt with he|h'
        · rw [←he];simpa
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos h' rp)
      rcases lo.eq_or_lt with he|h'
      · rw [← he];simpa
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hb.le),
        mul_pos h' (sub_pos.mpr hs)]
    let L (s t : I) := f (ringPt (b s) t)
    have lc : Continuous (Function.uncurry L) := by
      have zc : Continuous (fun p : I × I => ringPt (b p.1) p.2) := by
        unfold ringPt rayPt phase b;fun_prop
      exact continuous_iff_continuousAt.mpr fun p =>
        (close _ (B p.1).1 (B p.1).2 p.2).1.comp
          (f := fun p : I × I => ringPt (b p.1) p.2) (x := p) zc.continuousAt
    have W : Winds (fun t => f (ringPt a t)) γ.degree := Winds.of_boundary γ
    have W' : Winds (L 0) γ.degree := by simpa [L, b] using W
    have W'' := (winds_homotopy L lc (fun s => congrArg f (ring_close _))
      (fun s t => (close _ (B s).1 (B s).2 t).2)).mp W'
    simpa [L, b] using W''
  exact ⟨_, e, fun _ e' => unique_degree c e' e⟩

/-- A continuous family of pointed changes of coordinates with no other
preimage of zero preserves the local degree. Compactness makes the germ
condition uniform in the homotopy parameter. -/
theorem transport_degree (c : ContinuousGerm f) (h : LocalDegree f D)
    {T : I → ℂ → ℂ} (ht : Continuous (Function.uncurry T))
    (h0 : T 0 = id) (hz : ∀ s z, T s z = 0 ↔ z = 0) :
    LocalDegree (f ∘ T 1) D := by
  have nn := h.isolated
  rw [eventually_nhdsWithin_iff] at nn
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s : I,
      ContinuousAt f (T s z) ∧ (z ≠ 0 → f (T s z) ≠ 0) := by
    have H := Filter.Eventually.and c nn
    have k : Continuous (fun p : ℂ × I => T p.2 p.1) := ht.comp continuous_swap
    have b : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s ∈ Set.univ,
        ContinuousAt f (T s z) ∧ (T s z ≠ 0 → f (T s z) ≠ 0) := by
      apply uniform_compact isCompact_univ
      intro s _
      have t := k.continuousAt (x := (0, s))
      rw [ContinuousAt, show T s 0 = 0 from (hz s _).mpr rfl] at t
      exact t.eventually H
    filter_upwards [b] with z a s
    exact ⟨(a s trivial).1, fun zn => (a s trivial).2 (mt (hz s z).mp zn)⟩
  filter_upwards [h, all_small_circles near, self_mem_nhdsWithin] with r hw he hr
  have rp : 0 < r := hr
  let L (s t : I) := f (T s (ringPt r t))
  have lc : Continuous (Function.uncurry L) := by
    have zc : Continuous (fun p : I × I => T p.1 (ringPt r p.2)) :=
      ht.comp (continuous_fst.prodMk (show Continuous (fun p : I × I => ringPt r p.2) by
        unfold ringPt rayPt phase;fun_prop))
    exact continuous_iff_continuousAt.mpr fun p =>
      (he (2 * π * p.2) p.1).1.comp (f := fun p : I × I => T p.1 (ringPt r p.2))
        (x := p) zc.continuousAt
  have nz (s t : I) : L s t ≠ 0 := by
    apply (he (2 * π * t) s).2
    exact norm_pos_iff.mp (by rw [rayPt_norm rp.le];exact rp)
  exact (winds_homotopy L lc (fun s => by simp [L, ring_close]) nz).mp
    (by simpa [L, h0] using hw)

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
