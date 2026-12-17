/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Gauge.Charts
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible

/-! # No continuous global frame choice -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

/-- An odd, nonzero boundary value cannot extend across the disk without a zero.
We use the whole complex plane as the parameter space for the filling. -/
theorem odd_boundary (f : ℂ → ℂ) (hc : Continuous f) (hn : ∀ z, f z ≠ 0)
    (ho : ∀ z, Complex.normSq z = 1 → f (-z) = -f z) : False := by
  have sc : IsSimplyConnected (Set.univ : Set ℂ) := by
    let _ := (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_univ hc.continuousOn
    (by rintro ⟨z,_,e⟩; exact hn z e)
  have eg (z : ℂ) : Complex.exp (g z) = f z := he (Set.mem_univ z)
  let z : ℝ → ℂ := fun t => ⟨Real.cos t, Real.sin t⟩
  have cz : Continuous z := by
    exact ((Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
        (continuous_const (y := Complex.I)))).congr (fun t => Complex.re_add_im (z t))
  have hgc := continuousOn_univ.mp hg
  let u (t : ℝ) := (g (z t)).im
  let v (t : ℝ) := (g (-z t)).im
  have cu : Continuous u := Complex.continuous_im.comp (hgc.comp cz)
  have cv : Continuous v := Complex.continuous_im.comp (hgc.comp cz.neg)
  have pi : z Real.pi = -z 0 := by apply Complex.ext <;> simp [z]
  have hu : u Real.pi = v 0 := by simp [u, v, pi]
  have hv : v Real.pi = u 0 := by simp [u, v, pi]
  have ex : ∃ t, u t = v t := by
    rcases le_total (u 0) (v 0) with e|e
    · exact intermediate_value_univ₂ cu cv e (by rw [hu,hv]; exact e : v Real.pi ≤ u Real.pi)
    · exact intermediate_value_univ₂ cu cv (by rw [hu,hv]; exact e : u Real.pi ≤ v Real.pi) e
  obtain ⟨t,ht⟩ := ex
  have hs : Complex.normSq (z t) = 1 := by
    simpa [z, Complex.normSq_apply, sq, add_comm] using Real.sin_sq_add_cos_sq t
  have neg : Complex.exp (g (z t) - g (-z t)) = -1 := by
    rw [Complex.exp_sub, eg, eg, ho _ hs, div_neg, div_self (hn _)]
  have hreal : (g (z t) - g (-z t)).im = 0 := sub_eq_zero.mpr ht
  have er := congrArg Complex.re neg
  simp [Complex.exp_re, hreal] at er
  linarith [Real.exp_pos ((g (z t)).re - (g (-z t)).re)]

/-- A filling of the phase circle in the unit quaternions. -/
def disk (z : ℂ) : Q :=
  (z.re : Q) + (1 - Complex.normSq z) • seedA + z.im • north

theorem disk_coords (z : ℂ) :
    disk z = ⟨z.re, 1 - Complex.normSq z, z.im, 0⟩ := by
  apply Quaternion.ext <;> simp [disk, north, seedA, coords, CubeQuat.axisA, CubeQuat.axisK]

theorem disk_ne (z : ℂ) : disk z ≠ 0 := by
  rw [disk_coords]
  intro h
  have e := congrArg QuaternionAlgebra.re h
  have i := congrArg QuaternionAlgebra.imI h
  have j := congrArg QuaternionAlgebra.imJ h
  change z.re = 0 at e
  change z.im = 0 at j
  change 1 - Complex.normSq z = 0 at i
  simp [Complex.normSq_apply, e, j] at i

/-- Lift the complex disk parameter into unit frames. -/
def filling (z : ℂ) : Total :=
  ⟨‖disk z‖⁻¹ • disk z, by
    rw [UnitQ, Quaternion.normSq_eq_norm_mul_self, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (disk_ne z)), one_mul]⟩

theorem filling_cont : Continuous filling := by
  have d : Continuous disk := by
    unfold disk
    exact ((Quaternion.continuous_coe.comp Complex.continuous_re).add
      ((continuous_const.sub Complex.continuous_normSq).smul continuous_const)).add
        (Complex.continuous_im.smul continuous_const)
  exact ((d.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (disk_ne z))).smul d).subtype_mk _

/-- Any global section would induce an odd nonvanishing boundary function. -/
theorem no_section (s : Base → Total) (hc : Continuous s)
    (hs : ∀ j, project (s j) = j) : False := by
  let r (z : ℂ) := (s (project (filling z))).val⁻¹ * (filling z).val
  have cr : Continuous r :=
    ((continuous_subtype_val.comp (hc.comp (continuous_project.comp filling_cont))).inv₀
      (fun z => (s (project (filling z))).property.ne)).mul
        (continuous_subtype_val.comp filling_cont)
  have ph (z : ℂ) : Phase (r z) :=
    (hopf_fiber (s _).property (filling z).property).mp
      (congrArg Subtype.val (hs (project (filling z))))
  let f : ℂ → ℂ := fun z => ⟨(r z).re, (r z).imJ⟩
  apply odd_boundary f
  · exact Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp cr) |>.add
      ((Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp cr)).mul
        (continuous_const (y := Complex.I))) |>.congr (fun z => Complex.re_add_im (f z))
  · intro z e
    apply (ph z).1.ne
    apply Quaternion.ext
    · exact congrArg Complex.re e
    · exact (ph z).2.1
    · exact congrArg Complex.im e
    · exact (ph z).2.2
  · intro z hz
    have d : disk (-z) = -disk z := by
      rw [disk_coords, disk_coords]
      apply Quaternion.ext <;> simp [hz]
    have a : (filling (-z)).val = -(filling z).val := by simp [filling, d]
    have b : project (filling (-z)) = project (filling z) := by
      apply Subtype.ext
      change hopf (filling (-z)).val = hopf (filling z).val
      rw [a]
      simp [hopf]
    have c : r (-z) = -r z := by unfold r; rw [b, a, mul_neg]
    apply Complex.ext <;> simp [f, c]

end
end LeanGauge
