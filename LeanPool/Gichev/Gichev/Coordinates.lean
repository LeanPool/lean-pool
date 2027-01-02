/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.SignedBound

/-!
# Vanishing orders in rotated spherical coordinates
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open Real
variable {f g : Form} {n : ℕ}

theorem powers_le {F G d : ℝ → ℝ} {a b : ℕ}
    (cf : ContinuousAt F 0) (cg : ContinuousAt G 0) (cd : ContinuousAt d 0)
    (hd : d 0 = 0) (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), d s ≠ 0 ∧ d s ^ a * F s = d s ^ b * G s)
    (hg : G 0 ≠ 0) : a ≤ b := by
  by_contra! hlt
  have he : (fun s => d s ^ (a - b) * F s) =ᶠ[𝓝[>] 0] G := by
    filter_upwards [h] with s hs
    apply mul_left_cancel₀ (pow_ne_zero b hs.1)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le, hs.2]
  have hc : ContinuousAt (fun s => d s ^ (a - b) * F s) 0 :=
    (cd.pow _).mul cf
  have hh := tendsto_nhds_unique
    ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' he)
    (cg.tendsto.mono_left nhdsWithin_le_nhds)
  simp [hd, zero_pow (Nat.sub_pos_of_lt hlt).ne', hg.symm] at hh

theorem blow_cont {X : Type} [TopologicalSpace X] {x : X} {r a b : X → ℝ}
    (P : Plane) (k : ℕ) (cr : ContinuousAt r x) (ca : ContinuousAt a x)
    (cb : ContinuousAt b x) : ContinuousAt (fun t => blow P k (r t) (a t) (b t)) x := by
  unfold blow
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_const_nhds.mul (cr.tendsto.pow _)).mul (ca.tendsto.pow _)).mul (cb.tendsto.pow _)

/-- The point in the real affine chart represented by a homogeneous vector. -/
def slope (v : Triple ℝ) : Point := (v 0 / v 2, v 1 / v 2)

/-- Projective coordinates along an arbitrary two-dimensional slice. -/
theorem along_slice (hf : f.IsHomogeneous n) {v : Triple ℝ} (hv : v 2 ≠ 0) (w : Triple ℝ)
    {c d : ℝ → ℝ} (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (hc0 : c 0 = 1) (hd0 : d 0 = 0) :
    ∃ B : ℝ → ℝ, ContinuousAt B 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
      eval (c s • v + d s • w) f = d s ^ orderAt (slope v) f * B s := by
  let p := slope v
  let z (s : ℝ) := c s * v 2 + d s * w 2
  let x (s : ℝ) := (w 0 - p.1 * w 2) / z s
  let y (s : ℝ) := (w 1 - p.2 * w 2) / z s
  let k := orderAt p f
  have hz : z 0 ≠ 0 := by simpa [z, hc0, hd0] using hv
  have cz : ContinuousAt z 0 := (hc.mul continuousAt_const).add (hd.mul continuousAt_const)
  refine ⟨fun s => z s ^ n * blow (translated p f) k (d s) (x s) (y s),
    (cz.pow _).mul (blow_cont _ _ hd (continuousAt_const.div cz hz)
      (continuousAt_const.div cz hz)), ?_⟩
  filter_upwards [cz.eventually_ne hz] with s hs
  have h : c s • v + d s • w = z s • affine (p.1 + d s * x s, p.2 + d s * y s) := by
    funext j
    fin_cases j <;> simp [affine, x, y, p, slope]
    · field_simp; unfold z; ring
    · field_simp; unfold z; ring
    · rfl
  rw [h, hf.eval_smul, mul_left_comm, blow_eq (starts_at p f), at_translate]
  rfl

theorem order_le_change (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n) (hgn : g ≠ 0)
    (L : Triple ℝ →ₗ[ℝ] Triple ℝ) (he : ∀ v, eval (L v) f = eval v g)
    {v : Triple ℝ} (hv : v 2 ≠ 0) (hv' : L v 2 ≠ 0) :
    orderAt (slope (L v)) f ≤ orderAt (slope v) g := by
  let p := slope v
  let k := orderAt p g
  obtain ⟨x, y, _, hxy⟩ := blow_not_zero (starts_at p g) (at_order hg hgn p)
  let w : Triple ℝ := v 2 • ![x, y, 0]
  obtain ⟨B, hB, hh⟩ := along_slice hf hv' (L w) (c := fun _ => 1) (d := id)
    continuousAt_const continuousAt_id rfl rfl
  let G (s : ℝ) := v 2 ^ n * blow (translated p g) k s x y
  have cG : ContinuousAt G 0 :=
    continuousAt_const.mul (blow_cont _ _ continuousAt_id continuousAt_const continuousAt_const)
  apply powers_le hB cG continuousAt_id rfl _ (mul_ne_zero (pow_ne_zero _ hv) hxy)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hpos
  refine ⟨(show 0 < s from hpos).ne', ?_⟩
  have ha : v + s • w = v 2 • affine (p.1 + s * x, p.2 + s * y) := by
    funext j
    fin_cases j <;> simp [w, affine, p, slope] <;> field_simp
  rw [← hs, one_smul, id_eq, ← map_smul, ← map_add, he, ha, hg.eval_smul]
  unfold G
  rw [mul_left_comm, blow_eq (starts_at p g), at_translate]
  rfl

open Angular.Cartesian

/-- Convert coordinates in the frame at `u` back to the original coordinate system. -/
def axesMap (T : Law.Frames) (u : Sphere) : Triple ℝ ≃ₗ[ℝ] Triple ℝ :=
  (coords.symm.toLinearEquiv.trans (axesRotation T u).symm.toLinearEquiv).trans coords.toLinearEquiv

theorem axes_eval (T : Law.Frames) (u : Sphere) (f : Form) (v : Triple ℝ) :
    eval (axesMap T u v) f = eval v (Law.inFrame T u f) := by
  let B := frameBasis _ (T.ortho u)
  have he := B.sum_repr_symm (coords.symm v)
  rw [show ⇑B = T.axis u from frameBasis_eq _ _] at he
  rw [Law.inFrame, eval_subst]
  congr 2
  funext i
  change B.repr.symm (coords.symm v) i = eval v (∑ j, C (T.axis u j i) * X j)
  rw [← he, map_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [coords, PiLp.add_apply, PiLp.smul_apply, mul_comm]

theorem axes_pole (T : Law.Frames) (u : Sphere) :
    axesMap T u (affine 0) = coords u.val := by
  funext i
  simpa [onChart, value, ← axes_eval, coords] using frame_value T u (X i)

theorem frame_ne (T : Law.Frames) (u : Sphere) (h : f ≠ 0) : Law.inFrame T u f ≠ 0 := by
  intro he
  apply h
  apply MvPolynomial.funext
  intro v
  obtain ⟨w, rfl⟩ := (axesMap T u).surjective v
  rw [axes_eval, he, map_zero, map_zero]

theorem axes_order (T : Law.Frames) (u : Sphere) (hf : Harmonic n f) (h : f ≠ 0)
    {v : Triple ℝ} (hv : v 2 ≠ 0) (hw : axesMap T u v 2 ≠ 0) :
    orderAt (slope v) (Law.inFrame T u f) = orderAt (slope (axesMap T u v)) f := by
  have hF := frame_harmonic T u hf
  let L := axesMap T u
  have hi (w : Triple ℝ) : eval (L.symm w) (Law.inFrame T u f) = eval w f := by
    rw [← axes_eval]; simp [L]
  have hv' : L.symm (L v) 2 ≠ 0 := by simpa using hv
  apply le_antisymm
  · have hh := order_le_change hF.1 hf.1 h L.symm.toLinearMap hi (v := L v) hw hv'
    change orderAt (slope (L.symm (L v))) _ ≤ _ at hh
    rw [LinearEquiv.symm_apply_apply] at hh
    exact hh
  · exact order_le_change hf.1 hF.1 (frame_ne _ _ h) L.toLinearMap (axes_eval T u f) hv hw

/-- Order of vanishing at the origin after centering the chart at `u`. -/
def localOrder (f : Form) (u : Sphere) := orderAt 0 (Law.inFrame frames u f)

theorem local_eq (hf : Harmonic n f) (h : f ≠ 0) {u : Sphere} (hu : coords u.val 2 ≠ 0) :
    localOrder f u = orderAt (pointOf u) f := by
  have he := axes_order frames u hf h (v := affine 0) one_ne_zero (by rwa [axes_pole])
  rw [axes_pole] at he
  rw [show slope (affine 0) = 0 by simp [slope, affine]] at he
  exact he

theorem local_rotate (T : Law.Frames) (u z : Sphere) (hf : Harmonic n f) (h : f ≠ 0) :
    localOrder f (move (axesRotation T u).symm z) = localOrder (Law.inFrame T u f) z := by
  let w := move (axesRotation T u).symm z
  let L := (axesMap frames z).trans (axesMap T u)
  let E := L.trans (axesMap frames w).symm
  have he (v : Triple ℝ) : eval (E v) (Law.inFrame frames w f) =
      eval v (Law.inFrame frames z (Law.inFrame T u f)) := by
    rw [← axes_eval]
    change eval (axesMap frames w ((axesMap frames w).symm (L v))) _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact (axes_eval T u f _).trans (axes_eval frames z _ _)
  have he0 : E (affine 0) = affine 0 := by
    apply (axesMap frames w).injective
    simp only [E, L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, axes_pole]
    change coords ((axesRotation T u).symm (coords.symm (coords z.val))) = _
    rw [coords.symm_apply_apply]
    rfl
  have hn := frame_harmonic frames w hf
  have hm := frame_harmonic frames z (frame_harmonic T u hf)
  have hh : E (affine 0) 2 ≠ 0 := by rw [he0]; exact one_ne_zero
  have hh' : E.symm (affine 0) 2 ≠ 0 := by rw [E.symm_apply_eq.mpr he0.symm]; exact one_ne_zero
  have he' (v : Triple ℝ) : eval (E.symm v) (Law.inFrame frames z (Law.inFrame T u f)) =
      eval v (Law.inFrame frames w f) := by rw [← he, LinearEquiv.apply_symm_apply]
  have h₁ := order_le_change hn.1 hm.1 (frame_ne _ _ (frame_ne _ _ h))
    E.toLinearMap he (v := affine 0) one_ne_zero hh
  have h₂ := order_le_change hm.1 hn.1 (frame_ne _ _ h)
    E.symm.toLinearMap he' (v := affine 0) one_ne_zero hh'
  have hs : slope (affine 0) = 0 := by simp [slope, affine]
  change orderAt (slope (E (affine 0))) _ ≤ _ at h₁
  change orderAt (slope (E.symm (affine 0))) _ ≤ _ at h₂
  rw [he0, hs] at h₁
  rw [E.symm_apply_eq.mpr he0.symm, hs] at h₂
  exact le_antisymm h₁ h₂

/-- Sphere count on the *original* sphere, in local orthonormal coordinates. -/
theorem sphere_order (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ ∑ᶠ z : SphereZero f g, localOrder f z.val * localOrder g z.val := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  obtain ⟨u, hF, hG, hi, hfin, he⟩ := theorem_six hn hf hg
  obtain ⟨_, D, _, _, _, hc⟩ := he.exists
  rw [← finsum_comp_equiv (rotateZeros frames u f g)]
  have heq (z : SphereZero (Law.inFrame frames u f) (Law.inFrame frames u g)) :
      localOrder f (rotateZeros frames u f g z).val * localOrder g
        (rotateZeros frames u f g z).val =
        multiplicity z := by
    change localOrder f (move (axesRotation frames u).symm z.val) *
      localOrder g (move (axesRotation frames u).symm z.val) = _
    rw [local_rotate _ _ _ hf hfn, local_rotate _ _ _ hg hgn,
      local_eq hF (frame_ne _ _ hfn) (hi z), local_eq hG (frame_ne _ _ hgn) (hi z)]
    rfl
  simp only [heq]
  exact hc.2.2.2.2

end ForgetDB.Harmonics.Signed.Gichev
