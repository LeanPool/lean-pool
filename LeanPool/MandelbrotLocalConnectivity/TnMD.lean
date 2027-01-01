/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LevB
public import LeanPool.MandelbrotLocalConnectivity.TnCB

/-! # The tuning data, package M, IV: hybrid data at one parameter, and their composition

Paper proof: `notes-review/TunPackages-proof.md`, M8 and M9.
* `HDat c n y …`: `Lev.Dat` with a quasiconformal conjugacy that is holomorphic a.e. on the little
  set;
* `exists_hdat`: such data at each point of a copy other than its root; the portrait is a
  satellite one iff the period of `β` is less than `n`;
* `hdat_comp`: **the composition**, with the type of the inner data. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.ParamFacts MLC.MilS MLC.FinOrb
open MLC.Tun (Po Co HRes)
open MLC.Prim (fill)
open MLC.Pseudo (Lands)
open MLC.Gehr (MQc)
open MLC.Btt (Phi Rb Yb)

variable {n q : ℕ} {t t' : ℝ} {r c x y β β' : ℂ} {U V N U' V' N₂ : Set ℂ} {ψ φ : ℂ → ℂ}

/-- Topological straightening data with measurable quasiconformality and holomorphy on the little
set. -/
structure HDat (c : ℂ) (n : ℕ) (y : ℂ) (U V N : Set ℂ) (ψ : ℂ → ℂ) (β : ℂ) : Prop where
  dat : Lev.Dat Rb c n y U V N ψ β
  mqc : ∃ H, MQc N ψ H
  pos : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ ψ z).det
  hol : ∀ᵐ z, z ∈ Kf (f c)^[n] U → DifferentiableAt ℂ ψ z

lemma HDat.hres (hn : 0 < n) {y : M} (D : HDat c n y U V N ψ β) : HRes c n y :=
  by
  obtain ⟨H, hH⟩ := D.mqc
  have A := D.dat
  have hQ := ql_of_top hyps.riem hn A.ql
  exact
    ⟨U, V, hQ, A.zero, A.conn, N, ψ, H, A.opN, A.sub, A.cont, A.inj, hH.met,
      (ae_restrict_iff' A.opN.measurableSet).2 D.pos, A.conj, A.img,
      (ae_restrict_iff' (K_compact hyps.riem hn A.ql).isClosed.measurableSet).2 D.hol⟩

/-- shrink the neighbourhood and change the map outside of it -/
lemma dat_congr {O : Set ℂ} {ψ' : ℂ → ℂ} (D : Lev.Dat Rb c n y U V N ψ β) (hO : IsOpen O)
    (hK : Kf (f c)^[n] U ⊆ O) (h : EqOn ψ' ψ (N ∩ O)) : Lev.Dat Rb c n y U V (N ∩ O) ψ' β
    where
  ql := D.ql
  zero := D.zero
  conn := D.conn
  opN := D.opN.inter hO
  sub := subset_inter D.sub hK
  cont := (D.cont.mono inter_subset_left).congr h
  inj := (D.inj.mono inter_subset_left).congr h.symm
  conj := fun z hz hz' => by rw [h hz, h hz']; exact D.conj z hz.1 hz'.1
  img := by rw [← D.img]; exact image_congr fun z hz => h ⟨D.sub hz, hK hz⟩
  mem := D.mem
  fix := D.fix
  land := by rw [h ⟨D.sub D.mem, hK D.mem⟩]; exact D.land
  rule := D.rule

lemma fill_ball {c : ℂ} (hc : c ∈ M) : fill c ⊆ ball 0 5 := fun z hz => by
  have h1 : f c (z ^ 2 + c - c) = f c (z ^ 2) := by ring_nf
  have h2 := fill_two hc (x := z) (by simpa using Prim.fill_iter hz 1)
  exact closedBall_subset_ball (by norm_num) h2

/-- the topological composition, with the position of the new neighbourhood -/
lemma dat_comp (hn : 0 < n) (hq : 2 ≤ q) (hx : x ∈ M) (hy : y ∈ M)
    (A : Lev.Dat Rb c n x U V N ψ β) (B : Lev.Dat Rb x q y U' V' N₂ φ β') :
    ∃ W W' N₃ γ,
      Lev.Dat Rb c (n * q) y W W' N₃ (φ ∘ ψ) γ ∧
        N₃ ⊆ N ∧
          MapsTo ψ N₃ N₂ ∧
            Kf (f c)^[n * q] W ⊆ Kf (f c)^[n] U ∧
              MapsTo ψ (Kf (f c)^[n * q] W) (Kf (f x)^[q] U') ∧ ψ γ = β' :=
  by
  classical
  have hq0 : 0 < q := by omega
  set N₀ := N₂ ∩ ball 0 5
  have hN₀ : N₀ ⊆ N₂ := inter_subset_left
  have h10 : (10 : ℂ) ∉ ball (0 : ℂ) 5 := by simp; norm_num
  set φ' : ℂ → ℂ := fun z => if z ∈ N₀ then φ z else 10
  set ψ' : ℂ → ℂ := fun z => if z ∈ N then ψ z else 10
  have eφ : EqOn φ' φ N₀ := fun z hz => ite_eq_left hz
  have eψ : EqOn ψ' ψ N := fun z hz => ite_eq_left hz
  have B' := dat_congr B isOpen_ball ((K_fill hq0 B.ql).trans (fill_ball hx)) eφ
  have A' :=
    dat_congr A isOpen_univ (subset_univ _) (ψ' := ψ') (by rw [inter_univ]; exact eψ)
  rw [inter_univ] at A'
  obtain ⟨W, W', N₃, γ, D⟩ := Lev.Dat.comp hyps.riem hn hq A' B'
  have hin : ∀ z, φ' (ψ' z) ∈ fill y → z ∈ N ∧ ψ z ∈ N₀ := fun z hz =>
    by
    have h1 : ψ' z ∈ N₀ := by
      by_contra h
      have h2 : φ' (ψ' z) = 10 := ite_eq_right h
      exact h10 (h2 ▸ fill_ball hy hz)
    have h2 : z ∈ N := by
      by_contra h
      have h3 : ψ' z = 10 := ite_eq_right h
      exact h10 (h3 ▸ h1.2)
    exact ⟨h2, eψ h2 ▸ h1⟩
  have hO : IsOpen (N ∩ ψ ⁻¹' N₀) :=
    A.cont.isOpen_inter_preimage A.opN (B.opN.inter isOpen_ball)
  have hKO : Kf (f c)^[n * q] W ⊆ N ∩ ψ ⁻¹' N₀ := fun z hz =>
    hin z (by rw [← D.img]; exact mem_image_of_mem _ hz)
  have hγ := hKO D.mem
  have e1 : ψ γ = β' :=
    by
    refine B.inj (hN₀ hγ.2) (B.sub B.mem) (tendsto_nhds_unique ?_ B.land)
    have h1 := D.land
    have h2 : (φ' ∘ ψ') γ = φ (ψ γ) := by change φ' (ψ' γ) = _; rw [eψ hγ.1, eφ hγ.2]
    rwa [h2] at h1
  have hKB : MapsTo ψ (Kf (f c)^[n * q] W) (Kf (f x)^[q] U') := fun z hz =>
    by
    have h1 : φ (ψ z) ∈ φ '' Kf (f x)^[q] U' := by
      rw [B.img, ← eφ (hKO hz).2, ← eψ (hKO hz).1, ← D.img]; exact mem_image_of_mem _ hz
    obtain ⟨w, hw, hw'⟩ := h1
    rwa [← B.inj (B.sub hw) (hN₀ (hKO hz).2) hw']
  refine
    ⟨W, W', N₃ ∩ (N ∩ ψ ⁻¹' N₀), γ, dat_congr D hO hKO fun z hz => ?_, fun z hz => hz.2.1,
      fun z hz => hN₀ hz.2.2, fun z hz => ?_, hKB, e1⟩
  · change φ (ψ z) = φ' (ψ' z); rw [eψ hz.2.1, eφ hz.2.2]
  · have h1 : ψ z ∈ ψ '' Kf (f c)^[n] U := by rw [A.img]; exact K_fill hq0 B.ql (hKB hz)
    obtain ⟨w, hw, hw'⟩ := h1
    rwa [← A.inj (A.sub hw) (hKO hz).1 hw']

lemma dat_iter (A : Lev.Dat Rb c n x U V N ψ β) {z : ℂ} (hz : z ∈ Kf (f c)^[n] U) (e : ℕ) :
    (f c)^[n * e] z ∈ Kf (f c)^[n] U ∧ ψ ((f c)^[n * e] z) = (f x)^[e] (ψ z) := by
  induction e with
  | zero => exact ⟨hz, rfl⟩
  | succ e
    ih =>
    have h1 : (f c)^[n * (e + 1)] z = (f c)^[n] ((f c)^[n * e] z) := by
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply]
    have h2 := Kf_maps ih.1
    rw [h1, Function.iterate_succ_apply', ← ih.2]
    exact ⟨h2, A.conj _ (A.sub ih.1) (A.sub h2)⟩

lemma per_lt {p : ℕ} (hp : 0 < p) (hf : (f c)^[p] β = β) :
    Function.minimalPeriod (f c) β < p ↔ ∃ d, 0 < d ∧ d < p ∧ (f c)^[d] β = β :=
  by
  have h1 : Function.IsPeriodicPt (f c) p β := hf
  exact
    ⟨fun h => ⟨_, h1.minimalPeriod_pos hp, h, Function.iterate_minimalPeriod⟩,
      fun ⟨d, h0, h2, h3⟩ => (Function.IsPeriodicPt.minimalPeriod_le h0 h3).trans_lt h2⟩

/-- the type of the composition is that of the inner data -/
lemma type_comp {W W' N₃ : Set ℂ} {χ : ℂ → ℂ} {γ : ℂ} (hn : 0 < n) (hq : 2 ≤ q)
    (A : Lev.Dat Rb c n x U V N ψ β) (B : Lev.Dat Rb x q y U' V' N₂ φ β')
    (D : Lev.Dat Rb c (n * q) y W W' N₃ χ γ) (hx : x ∈ M) (hγ : γ ∈ Kf (f c)^[n] U)
    (e : ψ γ = β') :
    Function.minimalPeriod (f c) γ < n * q ↔ Function.minimalPeriod (f x) β' < q :=
  by
  have hq0 : 0 < q := by omega
  rw [per_lt (Nat.mul_pos hn hq0) D.fix, per_lt hq0 B.fix]
  constructor
  · rintro ⟨d, h0, h1, h2⟩
    have h3 := Nat.div_add_mod d n
    by_cases h4 : d % n = 0
    · rw [h4, Nat.add_zero] at h3
      refine
        ⟨d / n, Nat.pos_of_ne_zero fun h => by rw [h] at h3; omega, Nat.div_lt_of_lt_mul h1,
          ?_⟩
      rw [← e, ← (dat_iter A hγ _).2, h3, h2]
    · have h5 : γ ∈ (f c)^[d % n] '' Kf (f c)^[n] U :=
        ⟨_, (dat_iter A hγ (d / n)).1, by
          rw [← Function.iterate_add_apply, Nat.add_comm, h3, h2]⟩
      have h6 : γ = β :=
        (A.rule 0 hn (d % n) (Nat.mod_lt _ hn) (Ne.symm h4) γ ⟨⟨γ, hγ, rfl⟩, h5⟩).1
      obtain ⟨w, w1, w2, -⟩ := itf.ray_zero hx
      refine ⟨1, one_pos, by omega, ?_⟩
      rw [← e, h6, tendsto_nhds_unique A.land w2]; exact w1
  · rintro ⟨d, h0, h1, h2⟩
    refine ⟨n * d, Nat.mul_pos hn h0, Nat.mul_lt_mul_of_pos_left h1 hn, ?_⟩
    have h3 := dat_iter A hγ d
    exact A.inj (A.sub h3.1) (A.sub hγ) (by rw [h3.2, e, h2])

/-- the preimage of a null set under a quasiconformal map is a null set -/
lemma pre_null {H : ℝ} (hH : MQc N ψ H) (hd : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ ψ z).det)
    {P : ℂ → Prop} (hP : ∀ᵐ w, P w) : ∀ᵐ z, z ∈ N → P (ψ z) :=
  by
  obtain ⟨g, L, g1, g2⟩ := Str.exists_inv hH hd
  have h1 : ∀ᵐ w, w ∈ ψ '' N → 0 < (fderiv ℝ g w).det :=
    by
    have h2 : ∀ᵐ z, z ∈ N → DifferentiableAt ℝ ψ z ∧ 0 < (fderiv ℝ ψ z).det := by
      filter_upwards [hH.ae_diff, hd] with z a b hz using ⟨a hz, b hz⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (Str.null_image hH hd (ae_iff.1 h2))] with
      w hw hwN
    obtain ⟨z, hz, rfl⟩ := hwN
    have h3 : DifferentiableAt ℝ ψ z ∧ 0 < (fderiv ℝ ψ z).det :=
      by
      by_contra h
      exact hw ⟨z, ⟨fun h' => h (h' hz), hz⟩, rfl⟩
    have e := g2 z hz
    have h4 :=
      Str.right_inv_at (f := ψ) (s := g) (w := ψ z) (by rw [e]; exact h3.1)
        (by rw [e]; exact h3.2.ne')
        (g1.cont.continuousAt (g1.isOpen.mem_nhds (mem_image_of_mem ψ hz)))
        (by
          filter_upwards [g1.isOpen.mem_nhds (mem_image_of_mem ψ hz)] with u hu
          obtain ⟨x, hx, rfl⟩ := hu
          rw [g2 x hx])
    have h5 := Str.det_symm (A := fderiv ℝ ψ (g (ψ z))) (by rw [e]; exact h3.2.ne')
    rw [h4.fderiv]
    have h6 : 0 < (fderiv ℝ ψ (g (ψ z))).det := by rw [e]; exact h3.2
    exact pos_of_mul_pos_left (h5 ▸ one_pos) h6.le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Str.null_image g1 h1 (ae_iff.1 hP))] with
    z hz hzN
  by_contra h
  exact hz ⟨ψ z, ⟨h, mem_image_of_mem ψ hzN⟩, g2 z hzN⟩

/-- **the composition of hybrid data** -/
theorem hdat_comp (hn : 0 < n) (hq : 2 ≤ q) (hx : x ∈ M) (hy : y ∈ M)
    (A : HDat c n x U V N ψ β) (B : HDat x q y U' V' N₂ φ β') :
    ∃ W W' N₃ γ,
      HDat c (n * q) y W W' N₃ (φ ∘ ψ) γ ∧
        (Function.minimalPeriod (f c) γ < n * q ↔ Function.minimalPeriod (f x) β' < q) :=
  by
  obtain ⟨W, W', N₃, γ, D, h1, h2, h3, h4, h5⟩ := dat_comp hn hq hx hy A.dat B.dat
  refine ⟨W, W', N₃, γ, ?_, type_comp hn hq A.dat B.dat D hx (h3 D.mem) h5⟩
  obtain ⟨H, hH⟩ := A.mqc
  obtain ⟨L, hL⟩ := B.mqc
  refine ⟨D, Str.comp (h := φ) (s := ψ) hL (Str.mono hH D.opN h1) h2, ?_, ?_⟩
  · filter_upwards [A.pos, hH.ae_diff, pre_null hH A.pos B.pos,
      pre_null hH A.pos hL.ae_diff] with z a1 a2 a3 a4 hz
    have hN := h1 hz
    have h6 := ((a4 hN (h2 hz)).hasFDerivAt.comp z (a2 hN).hasFDerivAt).fderiv
    rw [h6, Str.det_comp]
    exact mul_pos (a3 hN (h2 hz)) (a1 hN)
  · filter_upwards [A.hol, pre_null hH A.pos B.hol] with z a1 a2 hz
    exact (a2 (h1 (D.sub hz)) (h4 hz)).comp z (a1 (h3 hz))

/--
a ray fixed by `f_c^n` that lands on the little set lands at the point that corresponds to the
landing point of the ray `0` of `f_y`
-/
lemma ray_beta {y : M} {w a : ℂ} (hn : 0 < n) (hT : TopQL c n U V)
    (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U) (hN : IsOpen N) (hKN : Kf (f c)^[n] U ⊆ N)
    (hψ : ContinuousOn ψ N) (hψi : InjOn ψ N)
    (hconj : ∀ z ∈ N, (f c)^[n] z ∈ N → ψ ((f c)^[n] z) = f y (ψ z))
    (himg : ψ '' Kf (f c)^[n] U = fill (y : ℂ)) (hw : Lands Rb (y : ℂ) 0 w) {θ : ℝ}
    (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) (ha : a ∈ Kf (f c)^[n] U)
    (hl : Lands Rb c θ a) : ψ a = w :=
  by
  have hcM := mem_M_of hn hT h0
  have X := itf.dyn hcM
  obtain ⟨m, hm⟩ := hθ
  have hY0 : FinOrb.Gr (y : ℂ) 0 = 0 := Gr_fill (zero_fill y.property)
  have hb' : Tendsto (Crossing.rayG (fun w => Yb w y) 0) (𝓝[>] 0) (𝓝 w) :=
    by
    refine Tendsto.congr' ?_ hw
    filter_upwards [self_mem_nhdsWithin] with t ht using itf.eq y y.property 0 t ht
  obtain ⟨T, hT', hTN⟩ : ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, Rb c θ t ∈ N :=
    by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Rb c θ t ∈ N :=
      hl.eventually (hN.mem_nhds (hKN ha))
    obtain ⟨T, hT, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    exact ⟨T, hT, fun t ht => h2 ht⟩
  have hq : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
  refine
    arc_lands itf.boe hY0 hb' (γ := fun t => ψ (Rb c θ t)) hT' hq ?_ (fun t ht => ?_)
      (fun t ht h1 => ?_) ((hψ.continuousAt (hN.mem_nhds (hKN ha))).tendsto.comp hl)
  · exact hψ.comp ((X.cray θ).mono fun t ht => ht.1) fun t ht => hTN t ht
  · refine Gr_pos fun h1 => ?_
    rw [← himg] at h1
    obtain ⟨k, hk, he⟩ := h1
    exact X.esc θ t ht.1 (hψi (hKN hk) (hTN t ht) he ▸ K_fill hn hT hk)
  · have h2 : (f c)^[n] (Rb c θ t) = Rb c θ (2 ^ n * t) := by
      rw [X.step_iter n θ t ht, hm]; exact X.add _ _ (by positivity)
    have h3 : t ∈ Ioo 0 T := ⟨ht, by nlinarith⟩
    have h4 := hconj _ (hTN t h3) (by rw [h2]; exact hTN _ ⟨by positivity, h1⟩)
    rw [h2] at h4; exact h4.symm

/-- **hybrid data at the points of a copy**, with the type -/
theorem exists_hdat (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r) {y : M}
    (h : HRes c n y) :
    ∃ U V N ψ β,
      HDat c n y U V N ψ β ∧ (SameOrb t t' ↔ Function.minimalPeriod (f c) β < n) :=
  by
  have hn := npos P
  obtain ⟨U, V, β₀, hQ, h0, hK, -, -, -, -, hD, hB⟩ := resOff n t t' r P c hc hr
  obtain ⟨U₂, V₂, hQ₂, k0, kK, kH⟩ := h
  rw [← McL.mcM71 n c U V U₂ V₂ hn hQ hQ₂ h0 hK k0] at kH
  obtain ⟨N, ψ, H, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := kH
  have himg : ψ '' Kf (f c)^[n] U = fill (y : ℂ) := a8
  have hT := topQL hQ
  obtain ⟨w, w1, w2, -⟩ := itf.ray_zero y.property
  have hwK : w ∈ fill (y : ℂ) :=
    by
    refine (Bornology.isBounded_singleton (x := w)).subset ?_
    rintro _ ⟨k, rfl⟩; exact Function.iterate_fixed w1 k
  rw [← himg] at hwK
  obtain ⟨β, hβ, rfl⟩ := hwK
  have hf : (f c)^[n] β = β :=
    a4 (a2 (Kf_maps hβ)) (a2 hβ) (by rw [a7 _ (a2 hβ) (a2 (Kf_maps hβ)), w1])
  have key :
    (∀ i < n,
        ∀ j < n,
          i ≠ j →
            ∀ z ∈ (f c)^[i] '' Kf (f c)^[n] U ∩ (f c)^[j] '' Kf (f c)^[n] U,
              z = (f c)^[i] β ∧ z = (f c)^[j] β) ∧
      (SameOrb t t' ↔ Function.minimalPeriod (f c) β < n) :=
    by
    by_cases hs : SameOrb t t'
    · have B := hB hs
      obtain rfl : β₀ = β := by
        by_contra hne
        have h1 :=
          hyps.a_per hn hT hK (Or.inr ⟨β₀, B⟩) B.mem hβ hne B.fix fun θ hθ hl =>
            hne
              (a4 (a2 B.mem) (a2 hβ) (ray_beta hn hT h0 a1 a2 a3 a4 a7 himg w2 hθ B.mem hl))
        exact absurd B.per (by rw [h1]; exact lt_irrefl _)
      refine ⟨fun i hi j hj hij z hz => ?_, fun _ => B.per, fun _ => hs⟩
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact B.meet i j h1 hj z hz
      · exact (B.meet j i h1 hi z hz.symm).symm
    · have D := hD hs
      refine ⟨fun i hi j hj hij z hz => ?_, fun h => absurd h hs, fun h => ?_⟩
      · rcases lt_or_gt_of_ne hij with h1 | h1
        · exact (disjoint_left.1 (D i j h1 hj) hz.1 hz.2).elim
        · exact (disjoint_left.1 (D j i h1 hi) hz.2 hz.1).elim
      · obtain ⟨d, h1, h2, h3⟩ := (per_lt hn hf).1 h
        exact (disjoint_left.1 (D 0 d h1 h2) ⟨β, hβ, rfl⟩ ⟨β, hβ, h3⟩).elim
  exact
    ⟨U, V, N, ψ, β,
      ⟨⟨hT, h0, hK, a1, a2, a3, a4, a7, himg, hβ, hf, w2, key.1⟩, ⟨H, a1, a3, a4, a5⟩,
        (ae_restrict_iff' a1.measurableSet).1 a6,
        (ae_restrict_iff' (K_compact hyps.riem hn hT).isClosed.measurableSet).1 a9⟩,
      key.2⟩

end MLC.Tn
