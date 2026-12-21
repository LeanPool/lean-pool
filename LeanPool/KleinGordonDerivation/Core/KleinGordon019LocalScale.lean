/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon018Shadow
public import LeanPool.KleinGordonDerivation.Core.KleinGordon003LatticeDispersion

/-! Two local material standards on a single free centered update. -/
@[expose] public section
namespace KleinGordonFormal.LocalScale
open Shadow TrivSqZeroExt Filter Topology
noncomputable section

/-- Polarized profile at uniform background radius nineteen. -/
def layer (p : Site → ℝ) := fields p (fun _ => 19)

private theorem local_test (p : ℝ) (v : Cell ℝ) :
    (onsite (inlHom ℝ ℝ) (jetCell (siteCell p 19) v)).snd =
    (361 + p ^ 2) * p * v.psi.b.1 + 19 * p ^ 2 * v.chi.a.1 := by
  norm_num [onsite,jetCell,jetVec,C3.zip,siteCell,polarization,vacuumCell,
    C3.zero,square,rho,pairNorm,chi0]
  ring

private theorem area_test (p q : ℝ) (v : Cell ℝ) (b : Bond) :
    (bondEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p 19) v)
      (constantCell (siteCell q 19))).snd =
    b.weight * (p - q) * (v.psi.b.1 + p * v.chi.a.1 / 19) := by
  simp [bondEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm,cross,cmul,csub,chi0]
  ring

private theorem spring_test (p q : ℝ) (v : Cell ℝ) (b : Bond) :
    (chiSpringEnergy (inlHom ℝ ℝ) b (jetCell (siteCell p 19) v)
      (constantCell (siteCell q 19))).snd = 0 := by
  simp [chiSpringEnergy,constantCell,jetCell,jetVec,C3.zip,C3.sub,siteCell,
    polarization,vacuumCell,Cell.zero,C3.zero,square,rho,pairNorm]

/-- Twice the weighted contrast with the neighboring matter samples. -/
def contrast (p : Site → ℝ) (x : Site) :=
  2*(directedBonds.map fun b => (b.weight : ℝ)*(p x - p (shift x b))).sum

/-- Coupled acceleration of the prepared layer. -/
def force (p : Site → ℝ) (x : Site) :=
  siteCell (-((361+p x^2)*p x + contrast p x))
    (-(19*p x^2 + contrast p x*p x/19))

theorem reciprocal (p : Site → ℝ) : nativeAcceleration (layer p) (force p) := by
  intro x v
  have aux (bs : List Bond) (k : ℝ) :
      (bs.map fun b => 2*((b.weight : ℝ)*(p x-p (shift x b))*k)).sum =
      2*(bs.map fun b => (b.weight : ℝ)*(p x-p (shift x b))).sum*k := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  unfold potentialVariation incidentPotential
  simp only [layer,fields,snd_add,snd_sum_eq,List.map_map,Function.comp_def,
    local_test,bondEnergy_swap _ _ (constantCell _),area_test,
    chiSpringEnergy_swap _ _ (constantCell _),spring_test,add_zero]
  simp only [← two_mul,aux]
  simp [cellPairing,force,siteCell,vacuumCell,polarization,contrast]
  ring

/-- Centered step of the prepared layer from the previous profile. -/
def nextLayer (h : ℝ) (prev : Field ℝ) (p : Site → ℝ) (x : Site) :=
  centeredCell h (prev x) (layer p x) (force p x)

theorem legal (h : ℝ) (prev : Field ℝ) (p : Site → ℝ) :
    nativeUpdate h prev (layer p) (nextLayer h prev p) :=
  ⟨force p,reciprocal p,fun _ => rfl⟩

/-- Second time difference normalized by the middle matter value. -/
def bend (prev cur next : Field ℝ) (x : Site) :=
  (2*(cur x).psi.b.1 - (prev x).psi.b.1 - (next x).psi.b.1)/(cur x).psi.b.1

/-- The identity applies to every legal successor, even if the previous
layer lies outside the real transverse sector. -/
theorem sample {prev next : Field ℝ} {p : Site → ℝ} {h : ℝ}
    (live : nativeUpdate h prev (layer p) next) (x : Site) (nz : p x ≠ 0) :
    bend prev (layer p) next x = h ^ 2 * (361 + p x ^ 2 + contrast p x / p x) := by
  obtain ⟨a,eq,upd⟩ := live
  have e := (eq x probe).trans ((reciprocal p x probe).symm)
  simp [cellPairing,probe,polarization,C3.zero] at e
  rw [bend,upd]
  simp [centeredCell,C3.zip,layer,fields,siteCell,polarization,e,force]
  field_simp
  ring

/-- Central probe location. -/
def probeSite : Site := (0, 0, 0)

/-- Comparison site displaced along the first axis. -/
def reference : Site := (3, 0, 0)

/-- Launch combining an axial mode patch with a constant region. -/
def patches (k : WaveVector) (b : ℝ) (s : Site) :=
  if s.1 ≤ 1 then b * mode k 0 s else b

private theorem patches_at (k : WaveVector) (b : ℝ) :
    patches k b probeSite = b ∧ patches k b reference = b ∧
    contrast (patches k b) reference = 0 ∧
    contrast (patches k b) probeSite = b * spaceSymbol k := by
  have q : mode k 0 probeSite = 1 := by simp [mode,dotSite,probeSite]
  have z : patches k b probeSite = b := by simp [patches,q,show probeSite.1 ≤ 1 by decide]
  have r : patches k b reference = b := by norm_num [patches,reference]
  have region : ∀ t ∈ directedBonds, -1 ≤ t.offset.1 ∧ t.offset.1 ≤ 1 := by decide
  refine ⟨z,r,?_,?_⟩
  · have aux (bs : List Bond) (h : ∀ t ∈ bs, -1 ≤ t.offset.1 ∧ t.offset.1 ≤ 1) :
        (bs.map fun t => (t.weight : ℝ) * (patches k b reference -
          patches k b (shift reference t))).sum = 0 := by
      induction bs with
      | nil => simp
      | cons t bs ih =>
        have lt : ¬(shift reference t).1 ≤ 1 := by
          simp only [shift,reference]; have := h t (by simp); omega
        rw [List.map_cons,List.sum_cons,ih (fun j hj => h j (by simp [hj])),r,
          show patches k b (shift reference t) = b from ite_eq_right lt]
        ring
    simp only [contrast,aux directedBonds region,mul_zero]
  · have aux (bs : List Bond) (h : ∀ t ∈ bs, -1 ≤ t.offset.1 ∧ t.offset.1 ≤ 1) :
        (bs.map fun t => (t.weight : ℝ) * (patches k b probeSite -
          patches k b (shift probeSite t))).sum =
        -b * (bs.map fun t => (t.weight : ℝ) *
          (mode k 0 (shift probeSite t) - mode k 0 probeSite)).sum := by
      induction bs with
      | nil => simp
      | cons t bs ih =>
        have lt : (shift probeSite t).1 ≤ 1 := by
          simpa [shift,probeSite] using (h t (by simp)).2
        simp only [List.map_cons,List.sum_cons]
        rw [ih (fun j hj => h j (by simp [hj])),z,
          show patches k b (shift probeSite t) = b*mode k 0 (shift probeSite t) from
            ite_eq_left lt, q]
        ring
    have e := native_mode_force chi0 k 0 probeSite
    rw [contrast,aux directedBonds region,q]
    norm_num [scalarForce,nativeModeEnergySq,square,chi0,q] at e
    linear_combination -b*e

/-- Operational ratio of discrete curvatures. This is a centered symbol
ratio, not a ratio of raw phase angles. -/
def ratio (prev cur next : Field ℝ) :=
  bend prev cur next probeSite / bend prev cur next reference

theorem two_patches {prev next : Field ℝ} {k : WaveVector} {b h : ℝ}
    (hb : b ≠ 0) (hh : h ≠ 0)
    (live : nativeUpdate h prev (layer (patches k b)) next) :
    bend prev (layer (patches k b)) next reference = h ^ 2 * (361 + b ^ 2) ∧
    ratio prev (layer (patches k b)) next = 1 + spaceSymbol k / (361 + b ^ 2) := by
  obtain ⟨z,r,c,s⟩ := patches_at k b
  have d := sample live reference (r.symm ▸ hb : patches k b reference ≠ 0)
  rw [r,c,zero_div,add_zero] at d
  refine ⟨d,?_⟩
  rw [ratio,d,sample live probeSite (by rw [z]; exact hb),z,s,mul_div_cancel_left₀ _ hb]
  have pos : 0 < 361+b^2 := by positivity
  field_simp

/-- Recover the spatial symbol from the two material curvatures and
the observed material amplitude in native units. -/
theorem recover_symbol {prev next : Field ℝ} {k : WaveVector} {b h : ℝ}
    (hb : b ≠ 0) (hh : h ≠ 0)
    (live : nativeUpdate h prev (layer (patches k b)) next) :
    let cur := layer (patches k b)
    (ratio prev cur next - 1) * (361 + (cur reference).psi.b.1^2) = spaceSymbol k := by
  intro cur
  have e : (cur reference).psi.b.1 = b := (patches_at k b).2.1
  rw [e,(two_patches hb hh live).2,add_sub_cancel_left,
    div_mul_cancel₀ _ (by positivity : (361 : ℝ)+b^2 ≠ 0)]

/-- A nonvacuous free-step witness. The receiver uses both actual local
samples. The reference chi changes on this same step from rest. -/
theorem live_pair (k : WaveVector) {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    let p := patches k b
    let q := layer p
    let u := nextLayer h q p
    nativeUpdate h q q u ∧ (u reference).chi.a.1 < 19 ∧
      ratio q q u = 1 + spaceSymbol k/(361+b^2) := by
  intro p q u
  have live := legal h q p
  refine ⟨live,?_,(two_patches hb hh live).2⟩
  obtain ⟨_,r,c,_⟩ := patches_at k b
  simp [u,nextLayer,q,p,centeredCell,C3.zip,layer,fields,force,siteCell,vacuumCell,c,r]
  nlinarith [mul_pos (sq_pos_of_ne_zero hh) (sq_pos_of_ne_zero hb)]

theorem weak_limit (k : WaveVector) {b h : ℕ → ℝ} {prev next : ℕ → Field ℝ}
    (weak : Tendsto b atTop (𝓝 0)) (nz : ∀ᶠ n in atTop, b n ≠ 0 ∧ h n ≠ 0)
    (live : ∀ n, nativeUpdate (h n) (prev n) (layer (patches k (b n))) (next n)) :
    Tendsto (fun n => ratio (prev n) (layer (patches k (b n))) (next n))
      atTop (𝓝 (nativeModeEnergySq chi0 k / 361)) := by
  have t := ((tendsto_const_nhds (x:=spaceSymbol k)).div
    ((weak.pow 2).const_add 361) (by norm_num)).const_add 1
  rw [show 1+spaceSymbol k/(361+0^2) = nativeModeEnergySq chi0 k/361 by
    unfold nativeModeEnergySq square chi0; ring] at t
  apply t.congr'
  filter_upwards [nz] with n ne
  exact (two_patches ne.1 ne.2 (live n)).2.symm

end
end KleinGordonFormal.LocalScale
