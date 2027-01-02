/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.EuclidWinding
public import LeanPool.Gichev.Gichev.Invariant

/-!
# From the polar winding estimate to the chart index
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Filter Topology unitInterval Real Angular.Cartesian
open Angular (Coeff mode q base_endpoint)

/-- Write a nonsingular linear change of coordinates about a lifted point
as a projective chart of the type used for local winding numbers. -/
private theorem axes_of_map (p : Point) (L : Triple ℝ ≃ₗ[ℝ] Triple ℝ)
    (h : ℝ) (hh : h ≠ 0) (he : L (affine 0) = h • affine p) :
    ∃ T : Axes, ∀ q, T.slice p q = L (affine q) := by
  let A := L ![1, 0, 0]
  let B := L ![0, 1, 0]
  let a := A 0 - p.1 * A 2
  let b := B 0 - p.1 * B 2
  let c := A 1 - p.2 * A 2
  let d := B 1 - p.2 * B 2
  have hex (x y z : ℝ) : L ![x, y, z] = x • A + y • B + z • (h • affine p) := by
    rw [← he]
    unfold A B
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    funext j; fin_cases j <;> simp [affine]
  have hi (x y : ℝ) (hx : a * x + b * y = 0) (hy : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
    let z := -(x * A 2 + y * B 2) / h
    have hz : z * h = -(x * A 2 + y * B 2) := div_mul_cancel₀ _ hh
    have ht : ![x, y, z] = (0 : Triple ℝ) := by
      apply L.injective
      rw [hex, map_zero, smul_smul, hz]
      unfold a b at hx
      unfold c d at hy
      funext i; fin_cases i <;> simp [affine] <;> linarith
    exact ⟨congrFun ht 0, congrFun ht 1⟩
  have hd : a * d - b * c ≠ 0 := by
    intro hdet
    obtain ⟨hd, hc⟩ := hi d (-c) (by linarith) (by ring)
    exact one_ne_zero (hi 0 1 (by
      have := hi b (-a) (by ring) (by linarith)
      simp [this.1]) (by simp [hd])).2
  refine ⟨⟨a, b, c, d, h, A 2, B 2, hd, hh⟩, fun q => ?_⟩
  rw [show affine q = ![q.1, q.2, 1] from rfl, hex]
  funext i
  fin_cases i <;> simp [Axes.slice, Axes.height, affine, a, b, c, d] <;> ring

private theorem pole_axes (p : Point) :
    ∃ T : Axes, ∀ q, T.slice p q = axesMap frames (liftPoint p true) (affine q) := by
  apply axes_of_map p _ (scale p true) (scale_ne_zero _ _)
  rw [axes_pole]
  simp [liftPoint]

variable {P : Type} {n : ℕ} {f g : Form}

private theorem from_pole (p : Point) (hf : Harmonic n f) (hn : f ≠ 0)
    (hz : onChart f p = 0) :
    0 < orderAt p f ∧ ∃ F : Signal, Tone F (orderAt p f) ∧
      ∀ s t, eval (polarPoint s t) (Law.inFrame frames (liftPoint p true) f) =
        sin s ^ orderAt p f * F s t := by
  let z := liftPoint p true
  have hF := frame_harmonic frames z hf
  have hfn := frame_ne frames z hn
  have hv : value f z = 0 := by rw [show z = _ from rfl, lift_value hf.1, hz, mul_zero]
  obtain ⟨A, hA⟩ := represents_of_zero hF (by rwa [frame_value])
  obtain ⟨j, hj⟩ := first_exists hF hfn hA
  have hcoord : coords z.val 2 ≠ 0 := by simp [z, liftPoint, affine, scale_ne_zero]
  have he : orderAt p f = j.val + 1 := by
    have he := local_eq hf hn hcoord
    rw [show pointOf z = p from pointOf_lift p true] at he
    exact he.symm.trans (order_first hF hfn hA hj)
  rw [he]
  refine ⟨Nat.succ_pos _, profile A j, ⟨profile_smooth A j, ?_, ?_⟩, profile_eq hA hj⟩
  · filter_upwards [(eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hπ hpos
    apply mul_left_cancel₀ (pow_ne_zero (j.val + 1) (sin_pos_of_pos_of_lt_pi hpos hπ).ne')
    rw [← profile_eq hA hj, ← profile_eq hA hj]
    simp [polarPoint]
  · refine ⟨(q j).eval 1 * ‖coefficient (A j)‖, (coefficient (A j)).arg,
      mul_ne_zero (base_endpoint _ _) (norm_ne_zero_iff.mpr (coefficient_ne hj.1)), fun t => ?_⟩
    rw [profile_zero hj, mode_phase, mul_assoc]

private theorem scale_winding {F G : Signal} {k l : ℕ} (hf : Tone F k) (hg : Tone G l)
    {s : ℝ} (hc : tracePair F G s 1 = tracePair F G s 0)
    {d : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : Winds (fun t : I => (⟨a * F s (2 * π * t), b * G s (2 * π * t)⟩ : ℂ)) d) :
    Winds (tracePair F G s) d := by
  refine hw.close (joined_cont (continuous_const.mul (hf.cont s))
    (continuous_const.mul (hg.cont s))) (joined_cont (hf.cont s) (hg.cont s)) ?_ hc ?_
  · exact Complex.ext (congrArg (a * ·) (congrArg Complex.re hc))
      (congrArg (b * ·) (congrArg Complex.im hc))
  intro t
  change 0 < F s (2 * π * t) * (a * F s (2 * π * t)) + G s (2 * π * t) * (b * G s (2 * π * t))
  rw [mul_left_comm _ a, mul_left_comm _ b, ← sq, ← sq]
  by_cases h : F s (2 * π * t) = 0
  · have hn : G s (2 * π * t) ≠ 0 := by
      intro h'
      exact hw.1 t (Complex.ext (by simp [h]) (by simp [h']))
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

private theorem from_chart (p : Point) (T : Axes)
    (ht : ∀ q, T.slice p q = axesMap frames (liftPoint p true) (affine q))
    (hf : Harmonic n f) {F : Signal}
    (hF : ∀ s t, eval (polarPoint s t) (Law.inFrame frames (liftPoint p true) f) =
      sin s ^ orderAt p f * F s t)
    {s : ℝ} (hs : 0 < cos s) (t : I) :
    eval (T.slice p (around 0 (sin s / cos s) t)) f =
      (sin s ^ orderAt p f / cos s ^ n) * F s (2 * π * t) := by
  rw [ht, axes_eval, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hs.ne'), mul_comm, ← hF]
  have he : polarPoint s (2 * π * t) = cos s • affine (around 0 (sin s / cos s) t) := by
    funext j; fin_cases j <;> simp [polarPoint, around, affine] <;> field_simp
  have hh : (Law.inFrame frames (liftPoint p true) f).IsHomogeneous n := by
    exact (frame_harmonic _ _ hf).1
  rw [he, hh.eval_smul]

/-- Every isolated chart zero satisfies a local gcd bound, in either orientation. -/
theorem degree_gcd (D : Chart P n f g) (i : P) (hf : Harmonic n f) (hg : Harmonic n g)
    (hfn : f ≠ 0) (hgn : g ≠ 0) :
    |D.degree i| ≤ (Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g) : ℤ) := by
  let p := D.center i
  obtain ⟨hu, hv⟩ := (D.roots p).mpr ⟨i, rfl⟩
  obtain ⟨hk, F, hF, eF⟩ := from_pole p hf hfn hu
  obtain ⟨hl, G, hG, eG⟩ := from_pole p hg hgn hv
  obtain ⟨T, ht⟩ := pole_axes p
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cos s :=
    continuous_cos.continuousAt.eventually (eventually_gt_nhds (by simp))
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < sin s := by
    filter_upwards [(eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hπ hpos
    exact sin_pos_of_pos_of_lt_pi hpos hπ
  have htend : Tendsto (fun s => sin s / cos s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s => sin s / cos s) (0 : ℝ) :=
        continuous_sin.continuousAt.div continuous_cos.continuousAt (by simp)
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [hs, hc.filter_mono nhdsWithin_le_nhds] with s a b
      exact div_pos a b
  obtain ⟨s, hpos, hcos, hloop, hb, hw⟩ := (hs.and ((hc.filter_mono nhdsWithin_le_nhds).and
    ((hF.loop hG).and ((winding_gcd _ _ _ _ hF hG hk hl).and
      (htend.eventually (orientation D i T hf.1 hg.1)))))).exists
  have he : (fun t => T.target p f g (around 0 (sin s / cos s) t)) =
      (fun t : I => (⟨(sin s ^ orderAt p f / cos s ^ n) * F s (2 * π * t),
        (sin s ^ orderAt p g / cos s ^ n) * G s (2 * π * t)⟩ : ℂ)) := by
    funext t
    exact Complex.ext (from_chart p T ht hf eF hcos t) (from_chart p T ht hg eG hcos t)
  change Winds (fun t => T.target p f g (around 0 (sin s / cos s) t)) _ at hw
  rw [he] at hw
  have h := hb _ (scale_winding hF hG hloop (by positivity) (by positivity) hw)
  rw [← (scalar_sign T.regular 0 (D.degree i)).1, ← Int.natCast_natAbs]
  exact_mod_cast h

end ForgetDB.Harmonics.Signed.Gichev
end
