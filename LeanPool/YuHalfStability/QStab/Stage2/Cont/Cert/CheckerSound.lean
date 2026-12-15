/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Checker
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.IvSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.ElemSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.FSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.CertDefs
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.CertLemmas

/-!
# C-B5 certificate: soundness of the cell checker

`checkCell_sound`: if the J-table `t` passes the table check (`TabOK t`, `FSound.lean`) and
`checkCell t m₁ m₂ = true` (`Checker.lean`), then `CertAt ρ_a ρ_b ρ` holds for every `ρ` in the cell
`[ρ_a, ρ_b] = [contBreak m₁, contBreak m₂]` (`CertDefs.lean`; `(C)` Lemma `continuationcert`,
`refs/check/corrections_and_improvements.tex` l. 498–555; design `scratch/cb5/DESIGN.md`).

* `PD.Sound`, `XD.Sound`, `RD.Sound`: the real meaning of point data, x-data and ρ-data (every field
encloses
  the corresponding real function value, weak `Iv.mem` semantics of `IvSound.lean`).
* `pdOf_sound` (enclosures at exact points: `mem_FI`, elementary evaluators of `ElemSound.lean`),
  `boxXD_sound` (monotone hulls: `F_monoOn`, `phi_monoOn`, `dphi_monoOn`, `ddphi_monoOn`,
  `dF_monoOn`,
  `uAux_monoOn`, `vAux_monoOn`, `D_antitoneOn`), `tailXD_sound` (boxes `[l, 1)`: `F x ∈ [F l, F(1)]`
  by
  `F_monoOn`, `F_le_Fsup`, and `D x ∈ [D 1, D l] = [1, D l]`, valid for all `x < 1`).
* `centerRD_sound`, `cellRD_sound`, `refine_sound` (ρ-mean-value form with `hasDerivAt_M`,
`hasDerivAt_PhiM`,
  `hasDerivAt_pstar`, `hasDerivAt_lam`, `hasDerivAt_alpha`; `pstar_eq_vAux_div_dM`,
  `dpstar_eq_uAux`).
* `vt_sound`, `vtT_sound`: the value tests (`f(ρ, x) ∈ f(ρ_m, x_0) + ∂_x f · (x - x_0) + ∂_ρ f · (ρ
- ρ_m)`
  via `mvt_exists`), instantiated for `Γ`, `l_M`, `Q_w`, `P_0 - Φ(M)/π_0`, `Ξ_±` with the exact
  derivative
  lemmas of `Scalar.lean` and the algebraic forms of `CertLemmas.lean`; natural tests for `Q_w''`,
  `(Ξ_±)'`;
  `testGxx_sound` via `Gamma2_lower_bound_on_Icc`.
* `bis_sound`, `bisT_sound`: complete coverage of each x-range by the checker's bisection.
* `scalarOK_sound`: items (i) and the tail inequality of (ii).
-/

@[expose] public section

namespace QStab.Cont.Cert

open Set Real Iv

/-! ## Basics -/

theorem S_ne : (S : ℝ) ≠ 0 := S_pos.ne'

/-- The real number `n / S`. -/
noncomputable abbrev xr (n : ℕ) : ℝ := (n : ℝ) / (S : ℝ)

theorem xr_nonneg (n : ℕ) : 0 ≤ xr n := div_nonneg (Nat.cast_nonneg n) S_pos.le

theorem xr_lt_one {n : ℕ} (h : n < S) : xr n < 1 := by
  rw [xr, div_lt_one S_pos]; exact_mod_cast h

theorem xr_le_xr {m n : ℕ} (h : m ≤ n) : xr m ≤ xr n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

theorem xr_mem_Ico {n : ℕ} (h : n < S) : xr n ∈ Ico (0 : ℝ) 1 := ⟨xr_nonneg n, xr_lt_one h⟩

theorem abs_lt_one_of_Ico {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) : |x| < 1 := by
  rw [abs_of_nonneg h.1]; exact h.2

theorem xr_S : xr S = 1 := div_self S_ne

theorem xr_pos {n : ℕ} (h : 0 < n) : 0 < xr n := div_pos (by exact_mod_cast h) S_pos

/-- Membership in an interval with natural endpoints. -/
theorem mem_cst_nat {a b : ℕ} {x : ℝ} (h1 : xr a ≤ x) (h2 : x ≤ xr b) :
    (cst (Int.ofNat a) (Int.ofNat b)).mem x :=
  Iv.mem_cst (by simpa using h1) (by simpa using h2)

/-! ## Point data -/

/-- Soundness of point data at `x = n/S ∈ [0, 1)`. -/
structure PD.Sound (p : PD) : Prop where
  hlt : p.n < S
  hf : p.f.mem (F (xr p.n))
  hph : p.ph.mem (phi (xr p.n))
  hpp : p.pp.mem (dphi (xr p.n))
  hppp : p.ppp.mem (ddphi (xr p.n))
  hfp : p.fp.mem (dF (xr p.n))
  hdd : p.dd.mem (Spec.D (xr p.n))

theorem pdOf_sound {t : JT} (ht : TabOK t) {n : ℕ} (hn : n < S) : (pdOf t n).Sound := by
  have hx := xr_mem_Ico hn
  have hxa := abs_lt_one_of_Ico hx
  have hX : (pt n).mem (xr n) := Iv.mem_pt n
  have hσm : 0 ≤ sigmaM (xr n) := by unfold sigmaM; linarith [hx.2]
  have hσp : 0 ≤ sigmaP (xr n) := by unfold sigmaP; linarith [hx.1]
  have hA := mem_rs hσm (mem_sigM hX)
  have hB := mem_rs hσp (mem_sigP hX)
  have hpp := mem_dphiOf hxa hA hB
  exact ⟨hn, mem_FI ht hx hX, mem_phiOf hA hB, hpp, mem_ddphiOf hxa hA hB, Iv.mem_sqrt hpp, mem_DI
    hX⟩

theorem PD.Sound.hu {p : PD} (h : p.Sound) : p.u.mem (uAux (xr p.n)) :=
  Iv.mem_sub (Iv.mem_mul (Iv.mem_pt _) h.hfp) h.hf

theorem PD.Sound.hv {p : PD} (h : p.Sound) : p.v.mem (vAux (xr p.n)) := by
  have e : vAux (xr p.n) =
      phi (xr p.n) + xr p.n * dphi (xr p.n) - 2 * (F (xr p.n) * dF (xr p.n)) := by
    unfold vAux; ring
  rw [e]
  exact Iv.mem_sub (Iv.mem_add h.hph (Iv.mem_mul (Iv.mem_pt _) h.hpp)) (Iv.mem_dbl (Iv.mem_mul h.hf
    h.hfp))

theorem PD.Sound.hk {p : PD} (h : p.Sound) : p.k.mem (xr p.n * phi (xr p.n)) :=
  Iv.mem_mul (Iv.mem_pt _) h.hph

/-! ## x-data -/

/-- Soundness of x-data at the abscissa `x`. -/
structure XD.Sound (z : XD) (x : ℝ) : Prop where
  hx : z.x.mem x
  hf : z.f.mem (F x)
  hph : z.ph.mem (phi x)
  hpp : z.pp.mem (dphi x)
  hppp : z.ppp.mem (ddphi x)
  hfp : z.fp.mem (dF x)
  hdd : z.dd.mem (Spec.D x)
  hu : z.u.mem (uAux x)
  hv : z.v.mem (vAux x)

theorem PD.Sound.xd {p : PD} (h : p.Sound) : p.xd.Sound (xr p.n) :=
  ⟨Iv.mem_pt _, h.hf, h.hph, h.hpp, h.hppp, h.hfp, h.hdd, h.hu, h.hv⟩

theorem boxXD_sound {a b : PD} (ha : a.Sound) (hb : b.Sound) {x : ℝ}
    (hx : x ∈ Icc (xr a.n) (xr b.n)) : (boxXD a b).Sound x := by
  have hl := xr_mem_Ico ha.hlt
  have hh := xr_mem_Ico hb.hlt
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨(xr_nonneg _).trans hx.1, lt_of_le_of_lt hx.2 hh.2⟩
  have hl' : xr a.n ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.le⟩
  have hh' : xr b.n ∈ Icc (0 : ℝ) 1 := ⟨hh.1, hh.2.le⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
  exact ⟨mem_cst_nat hx.1 hx.2,
    Iv.mem_hullUp ha.hf hb.hf (F_monoOn hl hxI hx.1) (F_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hph hb.hph (phi_monoOn hl hxI hx.1) (phi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hpp hb.hpp (dphi_monoOn hl hxI hx.1) (dphi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hppp hb.hppp (ddphi_monoOn hl hxI hx.1) (ddphi_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hfp hb.hfp (dF_monoOn hl hxI hx.1) (dF_monoOn hxI hh hx.2),
    Iv.mem_hullDn ha.hdd hb.hdd (D_antitoneOn hx' hh' hx.2) (D_antitoneOn hl' hx' hx.1),
    Iv.mem_hullUp ha.hu hb.hu (uAux_monoOn hl hxI hx.1) (uAux_monoOn hxI hh hx.2),
    Iv.mem_hullUp ha.hv hb.hv (vAux_monoOn hl hxI hx.1) (vAux_monoOn hxI hh hx.2)⟩

theorem D_one : Spec.D 1 = 1 := by
  unfold Spec.D; norm_num

theorem tailXD_sound {a : PD} (ha : a.Sound) {fs : Iv} (hfs : fs.mem Fsup) {x : ℝ}
    (hx : x ∈ Ico (xr a.n) 1) : (tailXD a fs).Sound x := by
  have hl := xr_mem_Ico ha.hlt
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨(xr_nonneg _).trans hx.1, hx.2⟩
  have hl' : xr a.n ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.le⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨mem_cst_nat hx.1 (by rw [xr_S]; exact hx.2.le),
    Iv.mem_hullUp ha.hf hfs (F_monoOn hl hxI hx.1) (F_le_Fsup hxI),
    Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, ?_, Iv.mem_bad _, Iv.mem_bad _⟩
  intro hok
  have hD := ha.hdd hok
  have hD1 : Spec.D 1 ≤ Spec.D x := D_antitoneOn hx' h1 hx.2.le
  have hDl : Spec.D x ≤ Spec.D (xr a.n) := D_antitoneOn hl' hx' hx.1
  rw [D_one] at hD1
  refine ⟨?_, hDl.trans hD.2⟩
  change ((Int.ofNat S : ℤ) : ℝ) / (S : ℝ) ≤ Spec.D x
  have : ((Int.ofNat S : ℤ) : ℝ) / (S : ℝ) = 1 := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact div_self S_ne
  rw [this]; exact hD1

/-! ## Mean-value helper -/

theorem mvt_exists {g g' : ℝ → ℝ} {a b x x0 : ℝ} (hx : x ∈ Icc a b) (hx0 : x0 ∈ Icc a b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z) : ∃ ξ ∈ Icc a b, g x = g x0 + g' ξ * (x - x0) := by
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun z hz => (hd z ⟨hx.1.trans hz.1, hz.2.trans hx0.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hx0.2⟩)
    refine ⟨ξ, ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hx0.2⟩, ?_⟩
    have hne : x0 - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [hξd]; field_simp; ring
  · exact ⟨x0, hx0, by rw [heq]; ring⟩
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun z hz => (hd z ⟨hx0.1.trans hz.1, hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨hx0.1.trans hz.1.le, hz.2.le.trans hx.2⟩)
    refine ⟨ξ, ⟨hx0.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩, ?_⟩
    have hne : x - x0 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [hξd]; field_simp; ring

/-! ## Building blocks -/

theorem mem_MOf {f : Iv} {ρ : ℝ} (h : f.mem (F ρ)) : (MOf f).mem (M ρ) := Iv.mem_sq h

theorem mem_dMOf {f fp : Iv} {ρ : ℝ} (hf : f.mem (F ρ)) (hfp : fp.mem (dF ρ)) :
    (dMOf f fp).mem (dM ρ) := by
  have e : dM ρ = 2 * (F ρ * dF ρ) := by unfold dM; ring
  rw [e]; exact Iv.mem_dbl (Iv.mem_mul hf hfp)

theorem mem_psOf {v dMI : Iv} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hv : v.mem (vAux ρ))
    (hdM : dMI.mem (dM ρ)) : (psOf v dMI).mem (pstar ρ) := by
  rw [pstar_eq_vAux_div_dM hρ, div_eq_mul_inv]; exact Iv.mem_mul hv (Iv.mem_inv hdM)

theorem mem_lamOf {dMI ph : Iv} {ρ : ℝ} (hdM : dMI.mem (dM ρ)) (hph : ph.mem (phi ρ)) :
    (lamOf dMI ph).mem (lam ρ) := by
  unfold lam; rw [div_eq_mul_inv]; exact Iv.mem_mul hdM (Iv.mem_inv hph)

theorem mem_alOf {f r : Iv} {ρ : ℝ} (hf : f.mem (F ρ)) (hr : r.mem ρ) : (alOf f r).mem (alpha ρ)
  := by
  unfold alpha; rw [div_eq_mul_inv]; exact Iv.mem_mul hf (Iv.mem_inv hr)

theorem mem_ddFOf {ppp fp : Iv} {x : ℝ} (hppp : ppp.mem (ddphi x)) (hfp : fp.mem (dF x)) :
    (ddFOf ppp fp).mem (ddF x) := by
  unfold ddF; rw [div_eq_mul_inv]; exact Iv.mem_mul hppp (Iv.mem_inv (Iv.mem_dbl hfp))

theorem mem_dpsOf {ppp fp u ps f pp dMI : Iv} {ρ : ℝ} (hρ : |ρ| < 1) (hppp : ppp.mem (ddphi ρ))
    (hfp : fp.mem (dF ρ)) (hu : u.mem (uAux ρ)) (hps : ps.mem (pstar ρ)) (hf : f.mem (F ρ))
    (hpp : pp.mem (dphi ρ)) (hdM : dMI.mem (dM ρ)) : (dpsOf ppp fp u ps f pp dMI).mem (dpstar ρ) :=
      by
  rw [dpstar_eq_uAux hρ]
  have e : ((ddphi ρ / dF ρ) * (uAux ρ - pstar ρ * F ρ) - 2 * pstar ρ * dphi ρ) / dM ρ =
      ((ddphi ρ * (dF ρ)⁻¹) * (uAux ρ - pstar ρ * F ρ) - 2 * (pstar ρ * dphi ρ)) * (dM ρ)⁻¹ := by
    ring
  rw [e]
  exact Iv.mem_mul (Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hppp (Iv.mem_inv hfp))
    (Iv.mem_sub hu (Iv.mem_mul hps hf))) (Iv.mem_dbl (Iv.mem_mul hps hpp))) (Iv.mem_inv hdM)

theorem mem_dlamOf {pp f fpp ph lamI : Iv} {ρ : ℝ} (hpp : pp.mem (dphi ρ)) (hf : f.mem (F ρ))
    (hfpp : fpp.mem (ddF ρ)) (hph : ph.mem (phi ρ)) (hlam : lamI.mem (lam ρ)) :
    (dlamOf pp f fpp ph lamI).mem (dlam ρ) := by
  unfold dlam
  have e : (2 * dphi ρ + 2 * F ρ * ddF ρ) / phi ρ - lam ρ * dphi ρ / phi ρ =
      (2 * dphi ρ + 2 * (F ρ * ddF ρ)) * (phi ρ)⁻¹ - (lam ρ * dphi ρ) * (phi ρ)⁻¹ := by ring
  rw [e]
  exact Iv.mem_sub (Iv.mem_mul (Iv.mem_add (Iv.mem_dbl hpp) (Iv.mem_dbl (Iv.mem_mul hf hfpp)))
    (Iv.mem_inv hph)) (Iv.mem_mul (Iv.mem_mul hlam hpp) (Iv.mem_inv hph))

theorem mem_dalOf {u r : Iv} {ρ : ℝ} (hρ : ρ ≠ 0) (hu : u.mem (uAux ρ)) (hr : r.mem ρ) :
    (dalOf u r).mem (dalpha ρ) := by
  have e : dalpha ρ = uAux ρ * (ρ ^ 2)⁻¹ := by unfold dalpha uAux; field_simp
  rw [e]; exact Iv.mem_mul hu (Iv.mem_inv (Iv.mem_sq hr))

theorem mem_thOf {f MI : Iv} {ρ x : ℝ} (hf : f.mem (F x)) (hM : MI.mem (M ρ)) :
    (thOf f MI).mem (Theta ρ x) := Iv.mem_sub (Iv.mem_sq hf) hM

theorem mem_t1Of {f fp : Iv} {x : ℝ} (hf : f.mem (F x)) (hfp : fp.mem (dF x)) :
    (t1Of f fp).mem (Theta1 x) := by
  have e : Theta1 x = 2 * (F x * dF x) := by unfold Theta1; ring
  rw [e]; exact Iv.mem_dbl (Iv.mem_mul hf hfp)

theorem mem_ROf {f al X : Iv} {ρ x : ℝ} (hf : f.mem (F x)) (hal : al.mem (alpha ρ)) (hX : X.mem x) :
    (ROf f al X).mem (R ρ x) := Iv.mem_sub hf (Iv.mem_mul hal hX)

theorem mem_R1Of {fp al : Iv} {ρ x : ℝ} (hfp : fp.mem (dF x)) (hal : al.mem (alpha ρ)) :
    (R1Of fp al).mem (R1 ρ x) := Iv.mem_sub hfp hal

theorem mem_ZOf {lamI ddx ddr : Iv} {ρ x : ℝ} (hlam : lamI.mem (lam ρ)) (hx : ddx.mem (Spec.D x))
    (hr : ddr.mem (Spec.D ρ)) : (ZOf lamI ddx ddr).mem (Z ρ x) :=
  Iv.mem_mul hlam (Iv.mem_sub hx hr)

/-! ## ρ-data -/

/-- Soundness of ρ-data at the correlation `ρ`. -/
structure RD.Sound (r : RD) (ρ : ℝ) : Prop where
  hr : r.r.mem ρ
  hf : r.f.mem (F ρ)
  hM : r.M.mem (QStab.Cont.M ρ)
  hPM : r.PM.mem (PhiM ρ)
  hps : r.ps.mem (pstar ρ)
  hlam : r.lam.mem (QStab.Cont.lam ρ)
  hal : r.al.mem (alpha ρ)
  hdd : r.dd.mem (Spec.D ρ)
  hdM : r.dM.mem (QStab.Cont.dM ρ)
  hdPM : r.dPM.mem (dPhiM ρ)
  hdps : r.dps.mem (dpstar ρ)
  hdlam : r.dlam.mem (QStab.Cont.dlam ρ)
  hdal : r.dal.mem (dalpha ρ)

theorem centerRD_sound {p : PD} (hp : p.Sound) (hpos : 0 < p.n) : (centerRD p).Sound (xr p.n) := by
  have hρ : xr p.n ∈ Ioo (0 : ℝ) 1 := ⟨xr_pos hpos, xr_lt_one hp.hlt⟩
  have hM := mem_MOf hp.hf
  have hdM := mem_dMOf hp.hf hp.hfp
  exact ⟨Iv.mem_pt _, hp.hf, hM, Iv.mem_sub hp.hk hM, mem_psOf hρ hp.hv hdM, mem_lamOf hdM hp.hph,
    mem_alOf hp.hf (Iv.mem_pt _), hp.hdd, hdM, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad _, Iv.mem_bad
      _⟩

theorem cellRD_sound {a b : PD} (ha : a.Sound) (hb : b.Sound) (hpos : 0 < a.n) {ρ : ℝ}
    (hρ : ρ ∈ Icc (xr a.n) (xr b.n)) : (cellRD a b).Sound ρ := by
  have hz := boxXD_sound ha hb hρ
  have hρ01 : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (xr_pos hpos) hρ.1, lt_of_le_of_lt hρ.2 (xr_lt_one hb.hlt)⟩
  have hρa : |ρ| < 1 := by rw [abs_of_pos hρ01.1]; exact hρ01.2
  have hl := xr_mem_Ico ha.hlt
  have hh := xr_mem_Ico hb.hlt
  have hρI : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ01.1.le, hρ01.2⟩
  have hM := mem_MOf hz.hf
  have hdM := mem_dMOf hz.hf hz.hfp
  have hps := mem_psOf hρ01 hz.hv hdM
  have hlam := mem_lamOf hdM hz.hph
  have hK : (hullUp a.k b.k).mem (K ρ) :=
    Iv.mem_hullUp ha.hk hb.hk (mul_phi_monoOn hl hρI hρ.1) (mul_phi_monoOn hρI hh hρ.2)
  exact ⟨hz.hx, hz.hf, hM, Iv.mem_sub hK hM, hps, hlam, mem_alOf hz.hf hz.hx, hz.hdd, hdM,
    Iv.mem_mul hps hdM, mem_dpsOf hρa hz.hppp hz.hfp hz.hu hps hz.hf hz.hpp hdM,
    mem_dlamOf hz.hpp hz.hf (mem_ddFOf hz.hppp hz.hfp) hz.hph hlam, mem_dalOf hρ01.1.ne' hz.hu
      hz.hx⟩

/-- One refined component: `v(ρ) ∈ meet c (m + c' · d)`. -/
theorem mem_refine1 {g g' : ℝ → ℝ} {a b ρ ρm : ℝ} {C Cm D d : Iv} (hρ : ρ ∈ Icc a b)
    (hρm : ρm ∈ Icc a b) (hd : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z) (hC : C.mem (g ρ))
    (hCm : Cm.mem (g ρm)) (hD : ∀ z ∈ Icc a b, D.mem (g' z)) (hdd : d.mem (ρ - ρm)) :
    (meet C (add Cm (mul D d))).mem (g ρ) := by
  obtain ⟨ξ, hξ, e⟩ := mvt_exists hρ hρm hd
  refine Iv.mem_meet hC ?_
  rw [e]; exact Iv.mem_add hCm (Iv.mem_mul (hD ξ hξ) hdd)

theorem refine_sound {c m : RD} {d : Iv} {a b ρm : ℝ} (hab : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hc : ∀ ρ ∈ Icc a b, c.Sound ρ) (hρm : ρm ∈ Icc a b) (hm : m.Sound ρm)
    (hd : ∀ ρ ∈ Icc a b, d.mem (ρ - ρm)) : ∀ ρ ∈ Icc a b, (refine c m d).Sound ρ := by
  intro ρ hρ
  have hcρ := hc ρ hρ
  exact ⟨hcρ.hr, hcρ.hf,
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_M (hab hz)) hcρ.hM hm.hM (fun z hz => (hc z hz).hdM)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_PhiM (hab hz)) hcρ.hPM hm.hPM (fun z hz => (hc z
      hz).hdPM)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_pstar (hab hz)) hcρ.hps hm.hps (fun z hz => (hc z
      hz).hdps)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_lam (hab hz)) hcρ.hlam hm.hlam (fun z hz => (hc z
      hz).hdlam)
      (hd ρ hρ),
    mem_refine1 hρ hρm (fun z hz => hasDerivAt_alpha (hab hz)) hcρ.hal hm.hal (fun z hz => (hc z
      hz).hdal)
      (hd ρ hρ),
    hcρ.hdd, hcρ.hdM, hcρ.hdPM, hcρ.hdps, hcρ.hdlam, hcρ.hdal⟩

/-! ## Value tests -/

theorem Iv.mem_congr {I : Iv} {x y : ℝ} (h : I.mem x) (e : x = y) : I.mem y := e ▸ h

/-- The certified sign: `pos = true` means `0 < y`, `pos = false` means `y < 0`. -/
def SignOK (pos : Bool) (y : ℝ) : Prop := (pos = true → 0 < y) ∧ (pos = false → y < 0)

theorem signOK_of_good {pos : Bool} {v DR : Iv} {y z : ℝ}
    (h : cond pos (posB (add v DR)) (negB (add v DR)) = true) (hv : v.mem y) (hz : DR.mem z) :
    SignOK pos (y + z) := by
  have hm := Iv.mem_add hv hz
  cases pos with
  | true => exact ⟨fun _ => Iv.pos_of_posB h hm, fun h' => absurd h' (by decide)⟩
  | false => exact ⟨fun h' => absurd h' (by decide), fun _ => Iv.neg_of_negB h hm⟩

theorem cast_subNatNat_div (p q : ℕ) : ((Int.subNatNat p q : ℤ) : ℝ) / (S : ℝ) = xr p - xr q := by
  rw [Int.subNatNat_eq_coe]; push_cast; ring

theorem mem_shift_mid {a c b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst (Int.subNatNat a c) (Int.subNatNat b c)).mem (x - xr c) :=
  Iv.mem_cst (by rw [cast_subNatNat_div]; linarith [hx.1]) (by rw [cast_subNatNat_div]; linarith
    [hx.2])

theorem mem_shift_left {a b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst 0 (Int.subNatNat b a)).mem (x - xr a) :=
  Iv.mem_cst (by rw [Int.cast_zero, zero_div]; linarith [hx.1])
    (by rw [cast_subNatNat_div]; linarith [hx.2])

theorem mem_shift_right {a b : ℕ} {x : ℝ} (hx : x ∈ Icc (xr a) (xr b)) :
    (cst (Int.subNatNat a b) 0).mem (x - xr b) :=
  Iv.mem_cst (by rw [cast_subNatNat_div]; linarith [hx.1])
    (by rw [Int.cast_zero, zero_div]; linarith [hx.2])

/-- Soundness of the value test `vt` on a box inside `[0, 1)`. -/
theorem vt_sound {val dx dr : RD → XD → Iv} {f fx fr : ℝ → ℝ → ℝ}
    (hval : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (val r z).mem (f ρ x))
    (hdx : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dx r z).mem (fx ρ x))
    (hdr : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dr r z).mem (fr ρ x))
    (hfx : ∀ ρ x, |x| < 1 → HasDerivAt (f ρ) (fx ρ x) x)
    (hfr : ∀ ρ x, ρ ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun r => f r x) (fr ρ x) ρ)
    {pos : Bool} {cm cr : RD} {dR : Iv} {ra rb ρm : ℝ}
    (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
    {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound) (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n)
    (h : vt val dx dr pos cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), SignOK pos (f ρ x) := by
  intro ρ hρ x hx
  have hbx := boxXD_sound ha hb hx
  obtain ⟨ξ, hξ, eρ⟩ := mvt_exists (g := fun r => f r x) (g' := fun r => fr r x) hρ hρm
    (fun z hz => hfr z x (hcell hz))
  have hDR : (mul (dr cr (boxXD a b)) dR).mem (fr ξ x * (ρ - ρm)) :=
    Iv.mem_mul (hdr _ _ _ _ (hcr ξ hξ) hbx) (hdR ρ hρ)
  have hbnd : ∀ y ∈ Icc (xr a.n) (xr b.n), |y| < 1 := fun y hy =>
    abs_lt_one_of_Ico ⟨(xr_nonneg _).trans hy.1, lt_of_le_of_lt hy.2 (xr_lt_one hb.hlt)⟩
  have hbase : ∀ p : PD, p.Sound → xr p.n ∈ Icc (xr a.n) (xr b.n) → ∀ I : Iv, I.mem (x - xr p.n) →
      (add (val cm p.xd) (mul (dx cm (boxXD a b)) I)).mem (f ρm x) := by
    intro p hp hpx I hI
    obtain ⟨η, hη, ex⟩ := mvt_exists (g := f ρm) (g' := fx ρm) hx hpx
      (fun z hz => hfx ρm z (hbnd z hz))
    rw [ex]
    exact Iv.mem_add (hval _ _ _ _ hcm hp.xd) (Iv.mem_mul (hdx _ _ _ _ hcm (boxXD_sound ha hb hη))
      hI)
  have ha' : xr a.n ∈ Icc (xr a.n) (xr b.n) := ⟨le_rfl, xr_le_xr (ham.trans hmb)⟩
  have hm' : xr m.n ∈ Icc (xr a.n) (xr b.n) := ⟨xr_le_xr ham, xr_le_xr hmb⟩
  have hb' : xr b.n ∈ Icc (xr a.n) (xr b.n) := ⟨xr_le_xr (ham.trans hmb), le_rfl⟩
  rw [show f ρ x = f ρm x + fr ξ x * (ρ - ρm) from eρ]
  simp only [vt, Bool.or_eq_true] at h
  rcases h with h | (h | h) | h
  · exact signOK_of_good h (hval _ _ _ _ hcm hbx) hDR
  · exact signOK_of_good h (hbase m hm hm' _ (mem_shift_mid hx)) hDR
  · exact signOK_of_good h (hbase a ha ha' _ (mem_shift_left hx)) hDR
  · exact signOK_of_good h (hbase b hb hb' _ (mem_shift_right hx)) hDR

/-- Soundness of the tail value test `vtT` on `[l, 1)`. -/
theorem vtT_sound {val dr : RD → XD → Iv} {f fr : ℝ → ℝ → ℝ}
    (hval : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (val r z).mem (f ρ x))
    (hdr : ∀ r z ρ x, RD.Sound r ρ → XD.Sound z x → (dr r z).mem (fr ρ x))
    (hfr : ∀ ρ x, ρ ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun r => f r x) (fr ρ x) ρ)
    {pos : Bool} {cm cr : RD} {dR fs : Iv} {ra rb ρm : ℝ}
    (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
    (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound) (h : vtT val dr pos cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, SignOK pos (f ρ x) := by
  intro ρ hρ x hx
  have hbx := tailXD_sound ha hfs hx
  obtain ⟨ξ, hξ, eρ⟩ := mvt_exists (g := fun r => f r x) (g' := fun r => fr r x) hρ hρm
    (fun z hz => hfr z x (hcell hz))
  rw [show f ρ x = f ρm x + fr ξ x * (ρ - ρm) from eρ]
  simp only [vtT] at h
  exact signOK_of_good h (hval _ _ _ _ hcm hbx) (Iv.mem_mul (hdr _ _ _ _ (hcr ξ hξ) hbx) (hdR ρ hρ))

/-! ## The value-test formulas -/

theorem c54_mem : c54.mem (5 / 4) :=
  Iv.mem_congr (Iv.mem_pt 23058430092136939520) (by norm_num [S])

theorem c52_mem : c52.mem (5 / 2) :=
  Iv.mem_congr (Iv.mem_pt 46116860184273879040) (by norm_num [S])

theorem c2522_mem : c2522.mem (25 / 22) := Iv.mem_cst (by norm_num [S]) (by norm_num [S])

theorem c2544_mem : c2544.mem (25 / 44) := Iv.mem_cst (by norm_num [S]) (by norm_num [S])

theorem wmul_mem {a : Iv} {y : ℝ} (h : a.mem y) (wn wd : ℕ) (hwd : 0 < wd) :
    (wmul wn wd a).mem ((wn : ℝ) / (wd : ℝ) * y) :=
  Iv.mem_congr (Iv.mem_divNat (Iv.mem_mulNat h wn) hwd) (by ring)

section kinds

variable (r : RD) (z : XD) (ρ x : ℝ) (hr : r.Sound ρ) (hz : z.Sound x)
include hr hz

theorem valG_mem : (valG r z).mem (Gamma ρ x) :=
  Iv.mem_add (Iv.mem_sub (Iv.mem_sub (Iv.mem_mul hz.hx hz.hph)
    (Iv.mem_mul (Iv.mem_add Iv.mem_one hr.hps) (Iv.mem_sq hz.hf))) hr.hPM) (Iv.mem_mul hr.hps hr.hM)

theorem dxG_mem : (dxG r z).mem (Gamma1 ρ x) :=
  Iv.mem_congr (Iv.mem_sub hz.hv (Iv.mem_dbl (Iv.mem_mul hr.hps (Iv.mem_mul hz.hf hz.hfp))))
    (by rw [Gamma1_eq_vAux]; ring)

theorem drG_mem : (drG r z).mem (dGammaRho ρ x) :=
  Iv.mem_congr (Iv.mem_neg (Iv.mem_mul hr.hdps (mem_thOf hz.hf hr.hM))) (by unfold dGammaRho; ring)

theorem valL_mem : (valL r z).mem (lM ρ x) :=
  Iv.mem_add hr.hPM (Iv.mem_mul hr.hps (mem_thOf hz.hf hr.hM))

theorem dxL_mem : (dxL r z).mem (pstar ρ * Theta1 x) :=
  Iv.mem_mul hr.hps (mem_t1Of hz.hf hz.hfp)

theorem drL_mem : (drL r z).mem (dlMRho ρ x) :=
  Iv.mem_mul hr.hdps (mem_thOf hz.hf hr.hM)

theorem valQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (valQ wn wd r z).mem (Qw ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_sub (Iv.mem_sub c54_mem (Iv.mem_divNat (Iv.mem_sq
      (Iv.mem_sub (mem_thOf hz.hf hr.hM) c52_mem)) (by norm_num : 0 < 5)))
      (wmul_mem (Iv.mem_sq (mem_ROf hz.hf hr.hal hz.hx)) wn wd hwd)) (mem_ZOf hr.hlam hz.hdd
        hr.hdd))
    (by rw [Qw_eq_completed_sq]; push_cast; ring)

theorem dxQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (dxQ wn wd r z).mem (Qw1 ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (mem_t1Of hz.hf hz.hfp)
      (Iv.mem_dbl (wmul_mem (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) (mem_R1Of hz.hfp hr.hal)) wn
        wd hwd)))
      (Iv.mem_mul hr.hlam hz.hph))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_mul (mem_thOf hz.hf hr.hM) (mem_t1Of hz.hf hz.hfp)))
        (by norm_num : 0 < 5)))
    (by unfold Qw1 Z1 C0; push_cast; ring)

theorem drQ_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (drQ wn wd r z).mem (dQwRho ((wn : ℝ) / (wd : ℝ)) ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_add (Iv.mem_dbl (wmul_mem (Iv.mem_mul (Iv.mem_mul
      (mem_ROf hz.hf hr.hal hz.hx) hr.hdal) hz.hx) wn wd hwd))
      (Iv.mem_mul hr.hdlam (Iv.mem_sub hz.hdd hr.hdd)))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_mul (mem_thOf hz.hf hr.hM) hr.hdM)) (by norm_num : 0 < 5)))
    (by unfold dQwRho C0; push_cast; ring)

theorem valP_mem : (valP r z).mem (P0 ρ x - PhiM ρ / (pi0 : ℝ)) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_mul (Iv.mem_mul hr.hal hz.hx)
      (Iv.mem_sub (Iv.mem_dbl hz.hf) (Iv.mem_mul hr.hal hz.hx))) hr.hM) (mem_ZOf hr.hlam hz.hdd
        hr.hdd))
      (Iv.mem_divNat (Iv.mem_mulNat hr.hPM 250) (by norm_num : 0 < 3)))
    (by rw [P0_eq_cancel_F_sq]; unfold pi0; push_cast; ring)

theorem dxP_mem : (dxP r z).mem (P01 ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (mem_t1Of hz.hf hz.hfp)
      (Iv.mem_dbl (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) (mem_R1Of hz.hfp hr.hal))))
      (Iv.mem_mul hr.hlam hz.hph))
    (by unfold P01 Z1; ring)

theorem drP_mem : (drP r z).mem (dPRho ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_add (Iv.mem_dbl (Iv.mem_mul (Iv.mem_mul
      (mem_ROf hz.hf hr.hal hz.hx) hr.hdal) hz.hx)) (Iv.mem_mul hr.hdlam (Iv.mem_sub hz.hdd
        hr.hdd)))
      (Iv.mem_divNat (Iv.mem_mulNat hr.hdPM 250) (by norm_num : 0 < 3)))
    (by unfold dPRho pi0; push_cast; ring)

theorem valXm_mem : (valXm r z).mem (XiMinus ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_sub (Iv.mem_sub (wmul_mem (Iv.mem_sq (Iv.mem_sub hz.hf
    c2522_mem))
      11 25 (by norm_num)) c2544_mem) (wmul_mem hr.hM 11 25 (by norm_num))) (Iv.mem_mul hr.hal
        hz.hx))
    (by rw [XiMinus_eq_completed_sq]; push_cast; ring)

theorem dxXm_mem : (dxXm r z).mem (XiMinus1 ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_mul (Iv.mem_sub (wmul_mem hz.hf 22 25 (by norm_num)) Iv.mem_one)
      hz.hfp) hr.hal)
    (by rw [XiMinus1_eq_factored]; push_cast; ring)

theorem drXm_mem : (drXm r z).mem (dXiMinusRho ρ x) :=
  Iv.mem_congr (Iv.mem_add (Iv.mem_neg (wmul_mem hr.hdM 11 25 (by norm_num))) (Iv.mem_mul hr.hdal
    hz.hx))
    (by unfold dXiMinusRho k0; push_cast; ring)

theorem valXp_mem : (valXp r z).mem (XiPlus ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (wmul_mem (Iv.mem_sq (Iv.mem_add hz.hf
    c2522_mem))
      11 25 (by norm_num)) c2544_mem) (wmul_mem hr.hM 11 25 (by norm_num))) (Iv.mem_mul hr.hal
        hz.hx))
    (by rw [XiPlus_eq_completed_sq]; push_cast; ring)

theorem dxXp_mem : (dxXp r z).mem (XiPlus1 ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_mul (Iv.mem_add (wmul_mem hz.hf 22 25 (by norm_num)) Iv.mem_one)
      hz.hfp) hr.hal)
    (by rw [XiPlus1_eq_factored]; push_cast; ring)

theorem drXp_mem : (drXp r z).mem (dXiPlusRho ρ x) :=
  Iv.mem_congr (Iv.mem_sub (Iv.mem_neg (wmul_mem hr.hdM 11 25 (by norm_num))) (Iv.mem_mul hr.hdal
    hz.hx))
    (by unfold dXiPlusRho k0; push_cast; ring)

theorem valQxx_mem (wn wd : ℕ) (hwd : 0 < wd) :
    (valQxx wn wd r z).mem (Qw2 ((wn : ℝ) / (wd : ℝ)) ρ x) := by
  have hfpp := mem_ddFOf hz.hppp hz.hfp
  have ht2 : (add (dbl z.pp) (dbl (mul z.f (ddFOf z.ppp z.fp)))).mem (Theta2 x) :=
    Iv.mem_congr (Iv.mem_add (Iv.mem_dbl hz.hpp) (Iv.mem_dbl (Iv.mem_mul hz.hf hfpp)))
      (by unfold Theta2; ring)
  exact Iv.mem_congr (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub ht2 (Iv.mem_dbl (wmul_mem (Iv.mem_add
      (Iv.mem_sq (mem_R1Of hz.hfp hr.hal)) (Iv.mem_mul (mem_ROf hz.hf hr.hal hz.hx) hfpp)) wn wd
        hwd)))
      (Iv.mem_mul hr.hlam hz.hpp))
      (Iv.mem_divNat (Iv.mem_dbl (Iv.mem_add (Iv.mem_sq (mem_t1Of hz.hf hz.hfp))
        (Iv.mem_mul (mem_thOf hz.hf hr.hM) ht2))) (by norm_num : 0 < 5)))
    (by unfold Qw2 Z2 C0; push_cast; ring)

end kinds

/-! ## Coverage by bisection -/

theorem pdOf_n (t : JT) (n : ℕ) : (pdOf t n).n = n := rfl

theorem bis_sound {t : JT} (ht : TabOK t) {test : PD → PD → PD → Bool} {P : ℝ → Prop}
    (htest : ∀ a m b : PD, a.Sound → m.Sound → b.Sound → a.n ≤ m.n → m.n ≤ b.n →
      test a m b = true → ∀ x ∈ Icc (xr a.n) (xr b.n), P x) :
    ∀ (n : ℕ) (a b : PD), a.Sound → b.Sound → a.n ≤ b.n → bis t test n a b = true →
      ∀ x ∈ Icc (xr a.n) (xr b.n), P x := by
  intro n
  induction n with
  | zero => intro a b _ _ _ h; simp [bis] at h
  | succ n ih =>
    intro a b ha hb hab h x hx
    have e : Nat.div (Nat.add a.n b.n) 2 = (a.n + b.n) / 2 := rfl
    have hmn : (a.n + b.n) / 2 < S := lt_of_le_of_lt (by omega) hb.hlt
    have hm := pdOf_sound ht hmn
    have ham : a.n ≤ (pdOf t ((a.n + b.n) / 2)).n := by rw [pdOf_n]; omega
    have hmb : (pdOf t ((a.n + b.n) / 2)).n ≤ b.n := by rw [pdOf_n]; omega
    simp only [bis, Bool.or_eq_true, Bool.and_eq_true, e] at h
    rcases h with h | ⟨h1, h2⟩
    · exact htest a _ b ha hm hb ham hmb h x hx
    · rcases le_total x (xr (pdOf t ((a.n + b.n) / 2)).n) with hxm | hxm
      · exact ih a _ ha hm ham h1 x ⟨hx.1, hxm⟩
      · exact ih _ b hm hb hmb h2 x ⟨hxm, hx.2⟩

theorem bisT_sound {t : JT} (ht : TabOK t) {testT : PD → Bool} {test : PD → PD → PD → Bool}
    {P : ℝ → Prop} (htestT : ∀ a : PD, a.Sound → testT a = true → ∀ x ∈ Ico (xr a.n) 1, P x)
    (htest : ∀ a m b : PD, a.Sound → m.Sound → b.Sound → a.n ≤ m.n → m.n ≤ b.n →
      test a m b = true → ∀ x ∈ Icc (xr a.n) (xr b.n), P x) :
    ∀ (n : ℕ) (a : PD), a.Sound → bisT t testT test n a = true → ∀ x ∈ Ico (xr a.n) 1, P x := by
  intro n
  induction n with
  | zero => intro a _ h; simp [bisT] at h
  | succ n ih =>
    intro a ha h x hx
    have e : Nat.div (Nat.add a.n S) 2 = (a.n + S) / 2 := rfl
    have hlt := ha.hlt
    have hmn : (a.n + S) / 2 < S := by omega
    have hm := pdOf_sound ht hmn
    have ham : a.n ≤ (pdOf t ((a.n + S) / 2)).n := by rw [pdOf_n]; omega
    simp only [bisT, Bool.or_eq_true, Bool.and_eq_true, e] at h
    rcases h with h | ⟨h1, h2⟩
    · exact htestT a ha h x hx
    · rcases le_total x (xr (pdOf t ((a.n + S) / 2)).n) with hxm | hxm
      · exact bis_sound ht htest n a _ ha hm ham h1 x ⟨hx.1, hxm⟩
      · exact ih _ hm h2 x ⟨hxm, hx.2⟩

/-! ## The leaf tests -/

section tests

variable {cm cr : RD} {dR : Iv} {ra rb ρm : ℝ}
  (hcell : Icc ra rb ⊆ Ioo (0 : ℝ) 1) (hρm : ρm ∈ Icc ra rb) (hcm : cm.Sound ρm)
  (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hdR : ∀ ρ ∈ Icc ra rb, dR.mem (ρ - ρm))
include hcell hρm hcm hcr hdR

theorem testTPl_sound {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound) (ham : a.n ≤ m.n)
    (hmb : m.n ≤ b.n) (h : testTPl cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ y ∈ Icc (xr a.n) (xr b.n), 0 < Gamma ρ y ∨ lM ρ y < 0 := by
  intro ρ hρ y hy
  simp only [testTPl, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inr ((vt_sound (f := lM) (fx := fun ρ y => pstar ρ * Theta1 y) (fr := dlMRho)
      valL_mem dxL_mem drL_mem (fun ρ y hy => hasDerivAt_lM ρ hy) (fun ρ y hρ => hasDerivAt_lM_rho
        hρ y)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ y hy).2 rfl)
  · exact Or.inl ((vt_sound (f := Gamma) (fx := Gamma1) (fr := dGammaRho)
      valG_mem dxG_mem drG_mem (fun ρ y hy => hasDerivAt_Gamma ρ hy)
      (fun ρ y hρ => hasDerivAt_Gamma_rho hρ y)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ y hy).1 rfl)

theorem testQ_sound (wn wd : ℕ) (hwd : 0 < wd) {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb :
  b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : testQ wn wd cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < Qw ((wn : ℝ) / (wd : ℝ)) ρ x := by
  intro ρ hρ x hx
  exact (vt_sound (f := Qw ((wn : ℝ) / (wd : ℝ))) (fx := Qw1 ((wn : ℝ) / (wd : ℝ)))
    (fr := dQwRho ((wn : ℝ) / (wd : ℝ)))
    (fun r z ρ x hr hz => valQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => dxQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => drQ_mem r z ρ x hr hz wn wd hwd)
    (fun ρ x hx => hasDerivAt_Qw _ ρ hx) (fun ρ x hρ => hasDerivAt_Qw_rho _ hρ x)
    hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ x hx).1 rfl

theorem testQT_sound (wn wd : ℕ) (hwd : 0 < wd) {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha :
  a.Sound)
    (h : vtT (valQ wn wd) (drQ wn wd) true cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < Qw ((wn : ℝ) / (wd : ℝ)) ρ x := by
  intro ρ hρ x hx
  exact (vtT_sound (f := Qw ((wn : ℝ) / (wd : ℝ))) (fr := dQwRho ((wn : ℝ) / (wd : ℝ)))
    (fun r z ρ x hr hz => valQ_mem r z ρ x hr hz wn wd hwd)
    (fun r z ρ x hr hz => drQ_mem r z ρ x hr hz wn wd hwd)
    (fun ρ x hρ => hasDerivAt_Qw_rho _ hρ x)
    hcell hρm hcm hcr hdR hfs ha h ρ hρ x hx).1 rfl

theorem testP_sound {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : vt valP dxP drP true cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < P0 ρ x - PhiM ρ / (pi0 : ℝ) := by
  intro ρ hρ x hx
  exact (vt_sound (f := fun ρ x => P0 ρ x - PhiM ρ / (pi0 : ℝ)) (fx := P01) (fr := dPRho)
    valP_mem dxP_mem drP_mem (fun ρ x hx => (hasDerivAt_P0 ρ hx).sub_const _)
    (fun ρ x hρ => hasDerivAt_P_rho hρ x)
    hcell hρm hcm hcr hdR ha hm hb ham hmb h ρ hρ x hx).1 rfl

theorem testPT_sound {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound)
    (h : vtT valP drP true cm cr dR fs a = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < P0 ρ x - PhiM ρ / (pi0 : ℝ) := by
  intro ρ hρ x hx
  exact (vtT_sound (f := fun ρ x => P0 ρ x - PhiM ρ / (pi0 : ℝ)) (fr := dPRho)
    valP_mem drP_mem (fun ρ x hρ => hasDerivAt_P_rho hρ x)
    hcell hρm hcm hcr hdR hfs ha h ρ hρ x hx).1 rfl

theorem testKA_sound (pos : Bool) {a m b : PD} (ha : a.Sound) (hm : m.Sound) (hb : b.Sound)
    (ham : a.n ≤ m.n) (hmb : m.n ≤ b.n) (h : testKA pos cm cr dR a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), SignOK pos (XiMinus ρ x) ∧ SignOK pos (XiPlus ρ
      x) := by
  intro ρ hρ x hx
  simp only [testKA, Bool.and_eq_true] at h
  exact ⟨vt_sound (f := XiMinus) (fx := XiMinus1) (fr := dXiMinusRho) valXm_mem dxXm_mem drXm_mem
      (fun ρ x hx => hasDerivAt_XiMinus ρ hx) (fun ρ x hρ => hasDerivAt_XiMinus_rho hρ x)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h.1 ρ hρ x hx,
    vt_sound (f := XiPlus) (fx := XiPlus1) (fr := dXiPlusRho) valXp_mem dxXp_mem drXp_mem
      (fun ρ x hx => hasDerivAt_XiPlus ρ hx) (fun ρ x hρ => hasDerivAt_XiPlus_rho hρ x)
      hcell hρm hcm hcr hdR ha hm hb ham hmb h.2 ρ hρ x hx⟩

theorem testKAT_sound {fs : Iv} (hfs : fs.mem Fsup) {a : PD} (ha : a.Sound)
    (h : (vtT valXm drXm true cm cr dR fs a && vtT valXp drXp true cm cr dR fs a) = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Ico (xr a.n) 1, 0 < XiMinus ρ x ∧ 0 < XiPlus ρ x := by
  intro ρ hρ x hx
  simp only [Bool.and_eq_true] at h
  exact ⟨(vtT_sound (f := XiMinus) (fr := dXiMinusRho) valXm_mem drXm_mem
      (fun ρ x hρ => hasDerivAt_XiMinus_rho hρ x) hcell hρm hcm hcr hdR hfs ha h.1 ρ hρ x hx).1 rfl,
    (vtT_sound (f := XiPlus) (fr := dXiPlusRho) valXp_mem drXp_mem
      (fun ρ x hρ => hasDerivAt_XiPlus_rho hρ x) hcell hρm hcm hcr hdR hfs ha h.2 ρ hρ x hx).1 rfl⟩

end tests

theorem testQxx_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) {a m b : PD}
    (ha : a.Sound) (hb : b.Sound) (h : testQxx cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < Qw2 (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ρ x :=
  fun ρ hρ x hx => Iv.pos_of_posB h
    (valQxx_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx) 7 5 (by norm_num))

theorem testKAd_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) {a m b : PD}
    (ha : a.Sound) (hb : b.Sound) (h : testKAd cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ x ∈ Icc (xr a.n) (xr b.n), 0 < XiMinus1 ρ x ∧ 0 < XiPlus1 ρ x := by
  intro ρ hρ x hx
  simp only [testKAd, Bool.and_eq_true] at h
  exact ⟨Iv.pos_of_posB h.1 (dxXm_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx)),
    Iv.pos_of_posB h.2 (dxXp_mem cr _ ρ x (hcr ρ hρ) (boxXD_sound ha hb hx))⟩

theorem testGxx_sound {cr : RD} {ra rb : ℝ} (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ)
    (hps0 : ∀ ρ ∈ Icc ra rb, 0 ≤ pstar ρ) {a m b : PD} (ha : a.Sound) (hb : b.Sound)
    (h : testGxx cr a m b = true) :
    ∀ ρ ∈ Icc ra rb, ∀ y ∈ Icc (xr a.n) (xr b.n), 0 < Gamma2 ρ y := by
  intro ρ hρ y hy
  simp only [testGxx, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hU⟩, hV⟩ := h
  have hpsH : (cst cr.ps.hi cr.ps.hi).mem ((cr.ps.hi : ℝ) / S) := Iv.mem_cst le_rfl le_rfl
  have hps : pstar ρ ≤ (cr.ps.hi : ℝ) / S := ((hcr ρ hρ).hps hok).2
  have hUm := Iv.mem_sub ha.hu (Iv.mem_mul hpsH hb.hf)
  simp only [nonnegB, Bool.and_eq_true, ile_iff] at hU
  have hu0 : 0 ≤ ((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S :=
    div_nonneg (by exact_mod_cast hU.2) S_pos.le
  have hu := (hUm hU.1).1
  have hVm := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul ha.hppp (Iv.mem_inv hb.hfp))
    (Iv.mem_cst le_rfl le_rfl : (cst (sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo
      (sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo).mem
      (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S)))
    (Iv.mem_dbl (Iv.mem_mul hpsH hb.hpp))
  have hpos := Iv.pos_of_posB hV hVm
  have key := Gamma2_lower_bound_on_Icc (xr_nonneg _) (xr_lt_one hb.hlt) hy (hps0 ρ hρ) hps hu0 hu
  have e : ddphi (xr a.n) / dF (xr b.n) * (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) /
    S) -
      2 * ((cr.ps.hi : ℝ) / S) * dphi (xr b.n) =
      ddphi (xr a.n) * (dF (xr b.n))⁻¹ * (((sub a.u (mul (cst cr.ps.hi cr.ps.hi) b.f)).lo : ℝ) / S)
        -
      2 * ((cr.ps.hi : ℝ) / S * dphi (xr b.n)) := by ring
  linarith

/-! ## Scalar items -/

theorem c2_mem : c2.mem 2 := Iv.mem_congr (Iv.mem_pt 36893488147419103232) (by norm_num [S])
theorem c3_mem : c3.mem 3 := Iv.mem_congr (Iv.mem_pt 55340232221128654848) (by norm_num [S])
theorem c4_mem : c4.mem 4 := Iv.mem_congr (Iv.mem_pt 73786976294838206464) (by norm_num [S])

theorem scalarOK_sound {cr : RD} {fs : Iv} {y1a y1b : PD} {ra rb : ℝ}
    (hcr : ∀ ρ ∈ Icc ra rb, cr.Sound ρ) (hfs : fs.mem Fsup) (hya : y1a.Sound) (hyb : y1b.Sound)
    (hy1a : xr y1a.n ≤ 199 / 200) (hy1b : 199 / 200 ≤ xr y1b.n) (h : scalarOK cr fs y1a y1b = true)
      :
    ∀ ρ ∈ Icc ra rb, 0 < pstar ρ ∧ pstar ρ < 1 ∧ 0 < PhiM ρ ∧ 0 < qlo ρ ∧ t1 ρ + t2 ρ < 2 ∧
      0 < (199 / 200 : ℝ) * phi (199 / 200) - (1 + pstar ρ) * Fsup ^ 2 - PhiM ρ + pstar ρ * M ρ :=
        by
  intro ρ hρ
  have hr := hcr ρ hρ
  simp only [scalarOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hq : (sub cr.M cr.PM).mem (qlo ρ) := Iv.mem_sub hr.hM hr.hPM
  refine ⟨Iv.pos_of_posB h1 hr.hps, ?_, Iv.pos_of_posB h3 hr.hPM, Iv.pos_of_posB h4 hq, ?_, ?_⟩
  · have := Iv.pos_of_posB h2 (Iv.mem_sub Iv.mem_one hr.hps); linarith
  · have hmu : (wmul 11 25 (Iv.sqrt (mul cr.PM (inv (divNat (sub cr.M cr.PM) 5))))).mem (mubar ρ) :=
      Iv.mem_congr (wmul_mem (Iv.mem_sqrt (Iv.mem_mul hr.hPM (Iv.mem_inv (Iv.mem_divNat hq
        (by norm_num : 0 < 5))))) 11 25 (by norm_num))
        (by unfold mubar k0 C0; push_cast; congr 1; congr 1; ring)
    have hcb0 := Iv.mem_add (Iv.mem_dbl (Iv.mem_sqrt c3_mem)) (Iv.mem_dbl hmu)
    have hcb : _ := Iv.mem_divNat (Iv.mem_add hcb0 (Iv.mem_sqrt (Iv.mem_add (Iv.mem_sq hcb0)
      c4_mem)))
      (by norm_num : 0 < 2)
    have ht1 := Iv.mem_mul hr.hps (Iv.mem_inv (Iv.mem_divNat (Iv.mem_mul (Iv.mem_add Iv.mem_one
      hr.hps) hq)
      (by norm_num : 0 < 5)))
    have ht2 := Iv.mem_mul (Iv.mem_mul hr.hps (Iv.mem_sq hcb)) (Iv.mem_inv (Iv.mem_sub Iv.mem_one
      hr.hps))
    have := Iv.pos_of_posB h5 (Iv.mem_sub c2_mem (Iv.mem_add ht1 ht2))
    have e1 : t1 ρ = pstar ρ * ((1 + pstar ρ) * qlo ρ / ((5 : ℕ) : ℝ))⁻¹ := by
      unfold t1 C0; push_cast; field_simp
    have e2 : t2 ρ = pstar ρ * ((cbar0 ρ + Real.sqrt (cbar0 ρ ^ 2 + 4)) / ((2 : ℕ) : ℝ)) ^ 2 *
        (1 - pstar ρ)⁻¹ := by
      unfold t2 cbar; push_cast; ring
    have e3 : cbar0 ρ = 2 * Real.sqrt 3 + 2 * mubar ρ := rfl
    rw [e1, e2, e3]; linarith
  · have hK : (hullUp y1a.k y1b.k).mem ((199 / 200 : ℝ) * phi (199 / 200)) :=
      Iv.mem_hullUp hya.hk hyb.hk
        (mul_phi_monoOn (xr_mem_Ico hya.hlt) ⟨by norm_num, by norm_num⟩ hy1a)
        (mul_phi_monoOn ⟨by norm_num, by norm_num⟩ (xr_mem_Ico hyb.hlt) hy1b)
    exact Iv.pos_of_posB h6 (Iv.mem_add (Iv.mem_sub (Iv.mem_sub hK (Iv.mem_mul (Iv.mem_add
      Iv.mem_one hr.hps)
      (Iv.mem_sq hfs))) hr.hPM) (Iv.mem_mul hr.hps hr.hM))

/-! ## Rational endpoints -/

theorem xr_flS_le (p q : ℕ) (hq : 0 < q) : xr (flS p q) ≤ (p : ℝ) / q := by
  have h : p * S / q * q ≤ p * S := Nat.div_mul_le_self _ _
  change (((p * S / q : ℕ) : ℝ)) / S ≤ (p : ℝ) / q
  rw [div_le_div_iff₀ S_pos (by exact_mod_cast hq)]
  exact_mod_cast h

theorem le_xr_ceS (p q : ℕ) (hq : 0 < q) : (p : ℝ) / q ≤ xr (ceS p q) := by
  have h1 := Nat.lt_div_mul_add (a := p * S + (q - 1)) hq
  have h2 : p * S ≤ (p * S + (q - 1)) / q * q := by
    generalize (p * S + (q - 1)) / q * q = X at h1; omega
  change (p : ℝ) / q ≤ (((p * S + (q - 1)) / q : ℕ) : ℝ) / S
  rw [div_le_div_iff₀ (by exact_mod_cast hq) S_pos]
  exact_mod_cast h2

theorem flS_eq (p q : ℕ) : flS p q = p * S / q := rfl

theorem ceS_eq (p q : ℕ) : ceS p q = (p * S + (q - 1)) / q := rfl

theorem contBreak_real (m : ℕ) : ((contBreak m : ℚ) : ℝ) = ((6400 + 29 * m : ℕ) : ℝ) / ((25600 : ℕ)
  : ℝ) := by
  unfold contBreak; push_cast; ring

/-! ## The cell theorem -/

theorem checkCell_sound {t : JT} (ht : TabOK t) {m1 m2 : ℕ} (h12 : m1 < m2) (h2 : m2 ≤ 256)
    (h : checkCell t m1 m2 = true) :
    ∀ ρ ∈ Icc ((contBreak m1 : ℚ) : ℝ) ((contBreak m2 : ℚ) : ℝ),
      CertAt ((contBreak m1 : ℚ) : ℝ) ((contBreak m2 : ℚ) : ℝ) ρ := by
  intro ρ hρ
  -- the integer grid points
  have hS : (S : ℕ) = 18446744073709551616 := rfl
  have q0 : (0 : ℕ) < 25600 := by norm_num
  set rlo := flS (6400 + 29 * m1) 25600 with hrlo
  set rhi := ceS (6400 + 29 * m2) 25600 with hrhi
  set rm := (rlo + rhi) / 2 with hrm
  set bL := flS (5888 + 29 * m1) 25600 with hbL
  set bH := ceS (5888 + 29 * m1) 25600 with hbH
  set cL := flS (6912 + 29 * m2) 25600 with hcL
  set cH := ceS (6912 + 29 * m2) 25600 with hcH
  set xL := flS 23 25 with hxL
  set xH := ceS 23 25 with hxH
  set yL := flS 199 200 with hyL
  set yH := ceS 199 200 with hyH
  -- integer facts
  have hrlo_pos : 0 < rlo := by rw [hrlo, flS_eq, hS]; omega
  have hrlo_rhi : rlo ≤ rhi := by rw [hrlo, hrhi, flS_eq, ceS_eq, hS]; omega
  have hrhi_lt : rhi < S := by rw [hrhi, ceS_eq, hS]; omega
  have hbL_bH : bL ≤ bH := by rw [hbL, hbH, flS_eq, ceS_eq, hS]; omega
  have hbH_lt : bH < S := by rw [hbH, ceS_eq, hS]; omega
  have hbL_yH : bL ≤ yH := by rw [hbL, hyH, flS_eq, ceS_eq, hS]; omega
  have hyH_lt : yH < S := by rw [hyH, ceS_eq, hS]; omega
  have hyL_lt : yL < S := by rw [hyL, flS_eq, hS]; omega
  have hbL_cH : bL ≤ cH := by rw [hbL, hcH, flS_eq, ceS_eq, hS]; omega
  have hcH_lt : cH < S := by rw [hcH, ceS_eq, hS]; omega
  have hcL_xH : cL ≤ xH := by rw [hcL, hxH, flS_eq, ceS_eq, hS]; omega
  have hxH_lt : xH < S := by rw [hxH, ceS_eq, hS]; omega
  have hxL_lt : xL < S := by rw [hxL, flS_eq, hS]; omega
  have hcL_lt : cL < S := by rw [hcL, flS_eq, hS]; omega
  have hbL_lt : bL < S := lt_of_le_of_lt hbL_bH hbH_lt
  have hrlo_lt : rlo < S := lt_of_le_of_lt hrlo_rhi hrhi_lt
  have hrm_lt : rm < S := by omega
  have hrm_pos : 0 < rm := by omega
  -- real facts
  have ra_le : xr rlo ≤ ((contBreak m1 : ℚ) : ℝ) := by rw [contBreak_real]; exact xr_flS_le _ _ q0
  have le_rb : ((contBreak m2 : ℚ) : ℝ) ≤ xr rhi := by rw [contBreak_real]; exact le_xr_ceS _ _ q0
  have hρc : ρ ∈ Icc (xr rlo) (xr rhi) := ⟨ra_le.trans hρ.1, hρ.2.trans le_rb⟩
  have hcell : Icc (xr rlo) (xr rhi) ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le (xr_pos hrlo_pos) hz.1, lt_of_le_of_lt hz.2 (xr_lt_one hrhi_lt)⟩
  have hρm : xr rm ∈ Icc (xr rlo) (xr rhi) := ⟨xr_le_xr (by omega), xr_le_xr (by omega)⟩
  have hb_eq : ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) = ((5888 + 29 * m1 : ℕ) : ℝ) / ((25600 : ℕ)
    : ℝ) := by
    unfold contBreak etaCont; push_cast; ring
  have hc_eq : ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) = ((6912 + 29 * m2 : ℕ) : ℝ) / ((25600 : ℕ)
    : ℝ) := by
    unfold contBreak etaCont; push_cast; ring
  have hbL_le : xr bL ≤ ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) := by
    rw [hb_eq]
    exact xr_flS_le _ _ q0
  have hbH_ge : ((contBreak m1 : ℚ) : ℝ) - (etaCont : ℝ) ≤ xr bH := by
    rw [hb_eq]
    exact le_xr_ceS _ _ q0
  have hcL_le : xr cL ≤ ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) := by
    rw [hc_eq]
    exact xr_flS_le _ _ q0
  have hcH_ge : ((contBreak m2 : ℚ) : ℝ) + (etaCont : ℝ) ≤ xr cH := by
    rw [hc_eq]
    exact le_xr_ceS _ _ q0
  have hxs : (xstar : ℝ) = ((23 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by unfold xstar; push_cast; ring
  have hy1 : (y1Cont : ℝ) = ((199 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by unfold y1Cont; push_cast; ring
  have hxL_le : xr xL ≤ (xstar : ℝ) := by rw [hxs]; exact xr_flS_le _ _ (by norm_num)
  have hxH_ge : (xstar : ℝ) ≤ xr xH := by rw [hxs]; exact le_xr_ceS _ _ (by norm_num)
  have hyL_le : xr yL ≤ 199 / 200 := by
    have := xr_flS_le 199 200 (by norm_num); norm_num at this ⊢; exact this
  have hyH_ge : (199 / 200 : ℝ) ≤ xr yH := by
    have := le_xr_ceS 199 200 (by norm_num); norm_num at this ⊢; exact this
  -- the certificate data
  have hpa := pdOf_sound ht hrlo_lt
  have hpb := pdOf_sound ht hrhi_lt
  have hpm := pdOf_sound ht hrm_lt
  have hcm : (centerRD (pdOf t rm)).Sound (xr rm) := centerRD_sound hpm hrm_pos
  have hdR : ∀ z ∈ Icc (xr rlo) (xr rhi),
      (cst (Int.subNatNat rlo rm) (Int.subNatNat rhi rm)).mem (z - xr rm) := fun z hz =>
        mem_shift_mid hz
  have hcr := refine_sound hcell (fun z hz => cellRD_sound hpa hpb hrlo_pos hz) hρm hcm hdR
  have hfs := mem_FsupI ht
  have hp0 := pdOf_sound ht (n := 0) (by rw [hS]; norm_num)
  have hpbL := pdOf_sound ht hbL_lt
  have hpbH := pdOf_sound ht hbH_lt
  have hpcL := pdOf_sound ht hcL_lt
  have hpcH := pdOf_sound ht hcH_lt
  have hpxL := pdOf_sound ht hxL_lt
  have hpxH := pdOf_sound ht hxH_lt
  have hpyL := pdOf_sound ht hyL_lt
  have hpyH := pdOf_sound ht hyH_lt
  -- unpack the checker
  simp only [checkCell, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsc, hGxx⟩, hTPl⟩, hV1⟩, hQxx⟩, hQl⟩, hQm⟩, hQt⟩, hKAd⟩, hKAl⟩, hKAr⟩ := h
  have hscal := scalarOK_sound hcr hfs hpyL hpyH hyL_le hyH_ge hsc
  have hps0 : ∀ z ∈ Icc (xr rlo) (xr rhi), 0 ≤ pstar z := fun z hz => (hscal z hz).1.le
  obtain ⟨hps, hps1, hPM, hqlo, habs, htail⟩ := hscal ρ hρc
  have hxr0 : xr 0 = 0 := by simp [xr]
  have hw7 : (wMain : ℝ) = ((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by unfold wMain; push_cast; ring
  have hw21 : (wTail : ℝ) = ((21 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) := by unfold wTail; push_cast; ring
  -- the bisection results
  have rGxx := bis_sound ht (P := fun y => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Gamma2 z y)
    (fun a m b ha hm hb ham hmb htst y hy z hz => testGxx_sound hcr hps0 ha hb htst z hz y hy)
    depth _ _ hpbL hpyH hbL_yH hGxx
  have rTPl := bis_sound ht (P := fun y => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Gamma z y ∨ lM z y < 0)
    (fun a m b ha hm hb ham hmb htst y hy z hz =>
      testTPl_sound hcell hρm hcm hcr hdR ha hm hb ham hmb htst z hz y hy)
    depth _ _ hp0 hpbH (Nat.zero_le _) hTPl
  have rV1 := bisT_sound ht (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < P0 z x - PhiM z / (pi0
    : ℝ))
    (fun a ha htst x hx z hz => testPT_sound hcell hρm hcm hcr hdR hfs ha htst z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testP_sound hcell hρm hcm hcr hdR ha hm hb ham hmb htst z hz x hx)
    depth _ hpxL hV1
  have rQxx := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw2 (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz => testQxx_sound hcr ha hb htst z hz x hx)
    depth _ _ hpbL hpcH hbL_cH hQxx
  have rQl := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 7 5 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ _ hp0 hpbH (Nat.zero_le _) hQl
  have rQm := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((7 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 7 5 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ _ hpcL hpxH hcL_xH hQm
  have rQt := bisT_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < Qw (((21 : ℕ) : ℝ) / ((500 : ℕ) : ℝ)) z x)
    (fun a ha htst x hx z hz => testQT_sound hcell hρm hcm hcr hdR 21 500 (by norm_num) hfs ha htst
      z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testQ_sound hcell hρm hcm hcr hdR 21 500 (by norm_num) ha hm hb ham hmb htst z hz x hx)
    depth _ hpxL hQt
  have rKAd := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < XiMinus1 z x ∧ 0 < XiPlus1 z x)
    (fun a m b ha hm hb ham hmb htst x hx z hz => testKAd_sound hcr ha hb htst z hz x hx)
    depth _ _ hpbL hpcH hbL_cH hKAd
  have rKAl := bis_sound ht
    (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), SignOK false (XiMinus z x) ∧ SignOK false (XiPlus z
      x))
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      testKA_sound hcell hρm hcm hcr hdR false ha hm hb ham hmb htst z hz x hx)
    depth _ _ hp0 hpbH (Nat.zero_le _) hKAl
  have rKAr := bisT_sound ht (P := fun x => ∀ z ∈ Icc (xr rlo) (xr rhi), 0 < XiMinus z x ∧ 0 <
    XiPlus z x)
    (fun a ha htst x hx z hz => testKAT_sound hcell hρm hcm hcr hdR hfs ha htst z hz x hx)
    (fun a m b ha hm hb ham hmb htst x hx z hz =>
      let hh := testKA_sound hcell hρm hcm hcr hdR true ha hm hb ham hmb htst z hz x hx
      ⟨hh.1.1 rfl, hh.2.1 rfl⟩)
    depth _ hpcL hKAr
  -- assemble
  have e0 : xr (pdOf t 0).n = 0 := hxr0
  refine ⟨hps, hps1, hPM, hqlo, habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact rGxx y ⟨hbL_le.trans hy.1, hy.2.trans (by rw [hy1]; norm_num; exact hyH_ge)⟩ ρ hρc
  · intro y hy
    exact rTPl y ⟨by rw [e0]; exact hy.1, hy.2.trans hbH_ge⟩ ρ hρc
  · rw [show (y1Cont : ℝ) = 199 / 200 by unfold y1Cont; push_cast; ring]; exact htail
  · intro x hx
    have := rV1 x ⟨hxL_le.trans hx.1, hx.2⟩ ρ hρc
    linarith
  · intro x hx
    rw [hw7]; exact rQxx x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc
  · intro x hx
    rw [hw7]; exact rQl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc
  · intro x hx
    rw [hw7]; exact rQm x ⟨hcL_le.trans hx.1, hx.2.trans hxH_ge⟩ ρ hρc
  · intro x hx
    rw [hw21]; exact rQt x ⟨hxL_le.trans hx.1, hx.2⟩ ρ hρc
  · intro x hx
    exact (rKAd x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc).1
  · intro x hx
    exact (rKAd x ⟨hbL_le.trans hx.1, hx.2.trans hcH_ge⟩ ρ hρc).2
  · intro x hx
    exact (rKAl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc).1.2 rfl
  · intro x hx
    exact (rKAl x ⟨by rw [e0]; exact hx.1, hx.2.trans hbH_ge⟩ ρ hρc).2.2 rfl
  · intro x hx
    exact (rKAr x ⟨hcL_le.trans hx.1, hx.2⟩ ρ hρc).1
  · intro x hx
    exact (rKAr x ⟨hcL_le.trans hx.1, hx.2⟩ ρ hρc).2

end QStab.Cont.Cert
