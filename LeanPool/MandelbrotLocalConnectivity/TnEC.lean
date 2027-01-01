/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEB
public import LeanPool.MandelbrotLocalConnectivity.McLC
public import LeanPool.MandelbrotLocalConnectivity.StrF
public import LeanPool.MandelbrotLocalConnectivity.TnEA

/-! # Continuity of the straightening, III: pairs and their conjugacies

Paper proof: `notes-review/TunCont-proof.md`, 2.2 and 5.3.
* `Cj.compact`: `Kp p` is compact; `Cj.pull`: two conjugacies of one pair give a conjugacy of the
  two polynomials;
* `uniq`: hybrid conjugacies of one pair go to the same parameter;
* `front`, `hull'`: how a compact set is found to contain a filled Julia set;
* `rep`: a repelling fixed point of the polynomial gives a fixed point of the pair with multiplier
  `≠ 1`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit MLC.FinOrb NoWanderingDomains
open Function (invFunOn)

variable {p : ℂ → ℂ} {R ρ K K' : ℝ} {h h' : ℂ ≃ₜ ℂ} {y y' : ℂ}

/-- the disk of the coordinates `w` for which the conjugacies are stated -/
def Dk (ρ : ℝ) : Set ℂ := {w | ‖w‖ ^ 2 < (1 + ρ) / 2}

lemma isOpen_Dk : IsOpen (Dk ρ) := isOpen_lt (by fun_prop) continuous_const

lemma Pair.dk (P : Pair p R ρ) {w : ℂ} (hw : w ∈ Dk ρ) : ‖w‖ < 1 := by
  have h1 : ‖w‖ ^ 2 < (1 + ρ) / 2 := hw
  have := P.lt_one
  nlinarith [norm_nonneg w]

lemma Pair.dkR (P : Pair p R ρ) : Dk ρ ⊆ ball 0 R := fun _ hw =>
  mem_ball_zero_iff.2 ((P.dk hw).trans P.one_lt)

lemma Pair.dkc (P : Pair p R ρ) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (h : p a = b ^ 2) :
    b ∈ Dk ρ := by
  have h1 : ρ < (1 + ρ) / 2 := by linarith [P.lt_one]
  exact (P.code ha h).trans_lt h1

lemma Pair.zero_dk (P : Pair p R ρ) : (0 : ℂ) ∈ Dk ρ := by
  have h1 : (0 : ℝ) < (1 + ρ) / 2 := by linarith [P.nonneg]
  change ‖(0 : ℂ)‖ ^ 2 < _; rwa [norm_zero, zero_pow two_ne_zero]

lemma Pair.image_open (P : Pair p R ρ) {B : Set ℂ} (hB : IsOpen B) (hBR : B ⊆ ball 0 R) :
    IsOpen (p '' B) :=
  IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hB (P.diff.continuousOn.mono hBR)
    (P.inj.mono hBR) rfl

/-- the inverse of `p` -/
lemma Pair.inv (P : Pair p R ρ) :
    ∃ j : ℂ → ℂ, DifferentiableOn ℂ j (p '' ball 0 R) ∧ ∀ w ∈ ball (0 : ℂ) R, j (p w) = w :=
  by
  have hj : ∀ w ∈ ball (0 : ℂ) R, invFunOn p (ball 0 R) (p w) = w := fun w hw =>
    P.inj.leftInvOn_invFunOn hw
  refine ⟨_, ?_, hj⟩
  rintro _ ⟨w, hw, rfl⟩
  have ho := P.image_open isOpen_ball subset_rfl
  have hx := ho.mem_nhds (mem_image_of_mem p hw)
  refine
    (HasDerivAt.of_local_left_inverse (f := p) (f' := deriv p w) ?_ ?_
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball P.diff P.inj hw)
        ?_).differentiableAt.differentiableWithinAt
  · rw [ContinuousAt, hj w hw]
    refine tendsto_def.2 fun B hB => ?_
    obtain ⟨B', hB', hBo, hwB⟩ :=
      _root_.mem_nhds_iff.1 (inter_mem hB (isOpen_ball.mem_nhds hw))
    filter_upwards [(P.image_open hBo fun z hz => (hB' hz).2).mem_nhds ⟨w, hwB, rfl⟩] with y
      hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [mem_preimage, hj z (hB' hz).2]; exact (hB' hz).1
  · rw [hj w hw]; exact (P.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  · filter_upwards [hx] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hj z hz]

lemma Pair.kp_sub (P : Pair p R ρ) : Kp p ⊆ p '' Dk ρ := by
  rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem p (P.dkc (hw 1).1 (hw 0).2)

/-- preimages of points of the filled Julia set -/
lemma kp_back {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h : w ^ 2 ∈ Kp p) : p w ∈ Kp p := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨fun i => Nat.casesOn i w u, fun i => ?_, rfl⟩
  cases i with
  | zero => exact ⟨hw, e⟩
  | succ i => exact hu i

/-- a fixed point -/
lemma kp_fix {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h : p w = w ^ 2) : p w ∈ Kp p :=
  ⟨fun _ => w, fun _ => ⟨hw, h⟩, rfl⟩

lemma fj_fix {b : ℂ} (hb : f y b = b) : b ∈ FJ y := by
  refine (Bornology.isBounded_singleton (x := b)).subset ?_
  rintro _ ⟨n, rfl⟩; exact Function.iterate_fixed hb n

lemma fj_iff {z : ℂ} : f y z ∈ FJ y ↔ z ∈ FJ y := by
  rw [FJ_eq]; change Gr y (f y z) = 0 ↔ Gr y z = 0
  rw [Gr_f]; simp

lemma Cj.compact (C : Cj p ρ K h y) : IsCompact (Kp p) := by
  have h1 : Kp p = h.symm '' FJ y := by rw [← C.img, image_image]; simp
  rw [h1]; exact (RootActual.Kf_compact y).image h.symm.continuous

/-- the set on which `h` conjugates -/
lemma Cj.nb (P : Pair p R ρ) (C : Cj p ρ K h y) :
    IsOpen (h '' (p '' Dk ρ)) ∧ FJ y ⊆ h '' (p '' Dk ρ) :=
  ⟨h.isOpenMap _ (P.image_open isOpen_Dk P.dkR), by rw [← C.img]; exact image_mono P.kp_sub⟩

/-- two conjugacies of one pair -/
lemma Cj.pull (C : Cj p ρ K h y) (C' : Cj p ρ K' h' y') :
    IsQCGeometric (h.symm.trans h') (K' * K) ∧
      h.symm.trans h' 0 = 0 ∧
        ∀ z ∈ h '' (p '' Dk ρ), h.symm.trans h' (f y z) = f y' (h.symm.trans h' z) :=
  by
  refine ⟨C'.qc.comp (symm_geometric C.qc), ?_, ?_⟩
  · rw [Homeomorph.trans_apply,
      show h.symm 0 = p 0 by rw [Homeomorph.symm_apply_eq, C.zero], C'.zero]
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, ← C.dyn w hw, h.symm_apply_apply,
      h.symm_apply_apply, C'.dyn w hw]

/-- what holds almost everywhere holds almost everywhere at the preimage point -/
lemma ae_symm {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) {P : ℂ → Prop}
    (hP : ∀ᵐ x, P x) : ∀ᵐ z, P (D.symm z) :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  refine measure_mono_null ?_ (null_global hb (ae_iff.1 hP))
  intro z hz
  exact ⟨D.symm z, hz, D.apply_symm_apply z⟩

/--
a quasiconformal homeomorphism is differentiable with positive Jacobian almost everywhere -/
lemma ae_det {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) :
    ∀ᵐ z, DifferentiableAt ℝ D z ∧ 0 < (fderiv ℝ D z).det :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  filter_upwards [IsQCAnalytic.ae_differentiableAt hb, hb.1.2] with z a1 a2 using ⟨a1, a2⟩

/--
the inverse of `h` is conformal almost everywhere on the filled Julia set of the polynomial
-/
lemma Hl.symm (C : Cj p ρ K h y) (L : Hl p h) :
    ∀ᵐ z, z ∈ FJ y → DifferentiableAt ℂ h.symm z ∧ deriv h.symm z ≠ 0 :=
  by
  filter_upwards [ae_symm C.qc L, ae_symm C.qc (ae_det C.qc)] with z a1 a2 hz
  rw [← C.img] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [h.symm_apply_apply] at a1 a2
  have h1 := (a1 hx).hasDerivAt
  have h2 : deriv h x ≠ 0 := fun h0 =>
    by
    obtain ⟨-, -, t3⟩ := RingD.fderiv_hol h1
    rw [t3, h0, norm_zero] at a2
    simp at a2
  have h3 : HasDerivAt h.symm (deriv h x)⁻¹ (h x) :=
    HasDerivAt.of_local_left_inverse h.symm.continuous.continuousAt
      (by rwa [h.symm_apply_apply]) h2 (Eventually.of_forall h.apply_symm_apply)
  exact ⟨h3.differentiableAt, by rw [h3.deriv]; exact inv_ne_zero h2⟩

/-- **two hybrid conjugacies of one pair go to the same parameter** -/
theorem uniq (P : Pair p R ρ) (hy : y ∈ M) (hy' : y' ∈ M) (C : Cj p ρ K h y) (L : Hl p h)
    (C' : Cj p ρ K' h' y') (L' : Hl p h') : y = y' :=
  by
  obtain ⟨t1, t2, t3⟩ := C.pull C'
  obtain ⟨n1, n2⟩ := C.nb P
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric t1.1 t1
  obtain ⟨H, hH⟩ := mqc_global hb
  refine
    Trans.eq (Ω := h '' (p '' Dk ρ)) (T := h.symm.trans h') (H := H)
      ⟨mono hH n1 (subset_univ _), n2, (ae_det t1).mono fun z hz _ => hz, t3, ?_, ?_⟩ hy hy'
  · rw [← C.img, ← C'.img, image_image]; simp
  · filter_upwards [L.symm C, ae_symm C.qc L'] with z a1 a2 hz
    have hz' : h.symm z ∈ Kp p := by
      rw [← C.img] at hz; obtain ⟨x, hx, rfl⟩ := hz; rwa [h.symm_apply_apply]
    exact (a2 hz').comp z (a1 hz).1

/--
a set that contains a fixed point `≠ 0` and is backward invariant is dense in the frontier of the
filled Julia set
-/
lemma front {E : Set ℂ} {b : ℂ} (hb : f y b = b) (hb0 : b ≠ 0) (hbE : b ∈ E)
    (hE : ∀ z, f y z ∈ E → z ∈ E) : frontier (FJ y) ⊆ closure E :=
  by
  intro z hz
  have h1 : z ∈ FJ y := (RootActual.Kf_compact y).isClosed.frontier_subset hz
  have h2 : z ∉ interior (FJ y) := hz.2
  rw [FJ_eq] at h1 h2
  have h3 : ∀ (n : ℕ) (x : ℂ), (f y)^[n] x ∈ E → x ∈ E := fun n => by
    induction n with
    | zero => exact fun x h => h
    | succ n ih => exact fun x h => hE x (ih _ (by rwa [← Function.iterate_succ_apply]))
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨n, x, a1, a2⟩ :=
    McL.dense_pre (Near.schottky Uz.planeUnif) hb (fun h => hb0 (self_eq_neg.1 h)) h1 h2 hδ
  exact ⟨x, h3 n x (by rw [a2]; exact hbE), by rw [dist_comm, dist_eq_norm]; exact a1⟩

/-- a full compact set that contains the frontier of a compact set contains the set -/
lemma hull' {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hBc : IsPreconnected Bᶜ)
    (h : frontier A ⊆ B) : A ⊆ B :=
  by
  have h1 :=
    hull hA hBc
      (fun hb => by
        have h2 := hB.isBounded.union hb
        rw [union_compl_self] at h2
        exact NormedSpace.unbounded_univ ℝ ℂ h2)
      (disjoint_left.2 fun z hz hz' => hz (h hz'))
  exact fun z hz => by_contra fun hz' => disjoint_left.1 h1 hz' hz

/-- the filled Julia set of a pair is full -/
lemma Cj.full (C : Cj p ρ K h y) : IsPreconnected (Kp p)ᶜ := by
  have h1 : Kp p = h.symm '' FJ y := by rw [← C.img, image_image]; simp
  rw [h1, ← h.symm.image_compl]; exact (RootActual.Kf_full y).image _ h.symm.continuous.continuousOn

/--
**a repelling fixed point of the polynomial gives a fixed point of the pair, whose multiplier is
not `1`**
-/
theorem rep {b : ℂ} (P : Pair p R ρ) (C : Cj p ρ K h y) (hb : f y b = b)
    (hb1 : 1 < ‖2 * b‖) :
    ∃ w₀ : ℂ,
      ‖w₀‖ ^ 2 < (1 + ρ) / 2 ∧
        p w₀ = w₀ ^ 2 ∧ h (p w₀) = b ∧ w₀ ≠ 0 ∧ deriv p w₀ ≠ 2 * w₀ :=
  by
  have h1 : b ∈ h '' Kp p := by rw [C.img]; exact fj_fix hb
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨w₀, hw, rfl⟩ := P.kp_sub hx
  have e1 : p w₀ = w₀ ^ 2 := h.injective (by rw [C.dyn w₀ hw, hb])
  have hR := P.dkR hw
  have h0 : w₀ ≠ 0 := by
    rintro rfl
    rw [C.zero, mul_zero, norm_zero] at hb1; linarith
  refine ⟨w₀, hw, e1, rfl, h0, fun hd => ?_⟩
  obtain ⟨j, j1, j2⟩ := P.inv
  have hN' := P.image_open isOpen_ball subset_rfl
  have hm : p w₀ ∈ p '' ball 0 R := mem_image_of_mem p hR
  have h5 :=
    rep_top (F := f y) (G := fun z => j z ^ 2) (h := h.symm) isOpen_univ
      (mem_univ (h (p w₀))) (by unfold f; fun_prop) hN' (by rwa [h.symm_apply_apply])
      (j1.pow 2) h.symm.continuous.continuousOn h.symm.injective.injOn hb
      (by rw [show deriv (f y) (h (p w₀)) = 2 * h (p w₀) by unfold f; simp]; exact hb1)
      (by
        filter_upwards [(C.nb P).1.mem_nhds
            (mem_image_of_mem h (mem_image_of_mem p hw))] with
          z hz
        obtain ⟨_, ⟨w, hw', rfl⟩, rfl⟩ := hz
        rw [← C.dyn w hw', h.symm_apply_apply, h.symm_apply_apply, j2 w (P.dkR hw')])
  rw [h.symm_apply_apply] at h5
  have j3 := (j1.differentiableAt (hN'.mem_nhds hm)).hasDerivAt
  have p3 := (P.diff.differentiableAt (isOpen_ball.mem_nhds hR)).hasDerivAt
  have h6 : deriv j (p w₀) * deriv p w₀ = 1 :=
    (j3.comp w₀ p3).unique
      ((hasDerivAt_id w₀).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hR] with w hw using j2 w hw))
  have h7 := (j3.pow 2).deriv
  rw [j2 _ hR, hd] at *
  have h8 : deriv (fun z => j z ^ 2) (p w₀) = 1 :=
    by
    refine Eq.trans h7 ?_
    push_cast; linear_combination h6
  rw [h8, norm_one] at h5
  exact lt_irrefl _ h5

end MLC.TnE
