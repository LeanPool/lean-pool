/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverH
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverE

/-! ## 18. The islands and their boundary circles -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
namespace Geo
variable {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl)

lemma t_pos' : Y.t ≤ Y.t₀ := Y.t_lt'.le

lemma line_S {z : ℂ} (hz : z.im = Y.t) : z ∈ S Y.t₀ := ⟨hz ▸ Y.t_pos, hz ▸ Y.t_lt'⟩

lemma ile_own {I : Isl} {x : X} (hx : x ∈ Y.ile I) {i : ι} (h : Y.G x ∈ Y.W i) :
    Y.own I = i :=
  Y.W_disj _ _ _ (Y.ile_W I x hx) h

/-- a boundary point of a disk is a point of height `t` -/
lemma bdry {i : ι} {u : ℂ} (h1 : u ∈ Y.Vb Y.t i) (h2 : u ∉ Y.V Y.t i) :
    ∃ z : ℂ, z.im = Y.t ∧ Y.P i z = u :=
  by
  rcases h1 with h1 | ⟨z, hz, rfl⟩
  · exact absurd (.inl h1) h2
  · refine ⟨z, le_antisymm hz.2 (not_lt.1 fun h => h2 (.inr ⟨z, ⟨hz.1, h⟩, rfl⟩)), rfl⟩

open scoped Classical in
/-- the islands: preimages of the closed thin disks -/
def arch : Arch X Isl
    where
  isle I := Y.ile I ∩ Y.G ⁻¹' Y.Vb Y.t (Y.own I)
  intr I := Y.ile I ∩ Y.G ⁻¹' Y.V Y.t (Y.own I)
  W := Y.G ⁻¹' Y.U
  fin := Y.fin
  closed
    I := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases h : Y.G x ∈ Y.Vb Y.t (Y.own I)
    · obtain ⟨J, h1, h2⟩ := Y.ile_at _ x (Y.Vb_W Y.t_lt' _ h)
      filter_upwards [(Y.ile_open J).mem_nhds h2] with y hy hy'
      obtain rfl := Y.ile_disj _ _ _ hy hy'.1
      exact hx ⟨h2, h⟩
    · filter_upwards [((Y.Vb_closed Y.t_pos Y.t_pos' (Y.own I)).isOpen_compl.preimage
              Y.cont).mem_nhds h] with y hy hy'
      exact hy hy'.2
  io I := (Y.ile_open I).inter ((Y.V_open Y.t_pos Y.t_pos' _).preimage Y.cont)
  disj I J x h h' := Y.ile_disj _ _ _ h.1 h'.1
  sub I := inter_subset_inter_right _ (preimage_mono (Y.V_Vb _))
  dense I x
    hx := by
    by_cases h : Y.G x ∈ Y.V Y.t (Y.own I)
    · exact subset_closure ⟨hx.1, h⟩
    obtain ⟨z, hz, e⟩ := Y.bdry hx.2 h
    have hzS := Y.line_S hz
    obtain ⟨φ, hφ, rfl⟩ := Y.exists_Lf (Y.S₂ _ hzS) e.symm
    have hc : ContinuousAt φ z := hφ.1.continuousAt ((isOpen_S _).mem_nhds (Y.S₂ _ hzS))
    have h1 : Tendsto (fun ε : ℝ => z - ε * Complex.I) (𝓝[>] 0) (𝓝 z) :=
      by
      have : Continuous fun ε : ℝ => z - ε * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (hc.tendsto.comp h1) ?_
    have h2 := (hc.tendsto.comp h1).eventually_mem ((Y.ile_open I).mem_nhds hx.1)
    filter_upwards [h2, Ioo_mem_nhdsGT Y.t_pos] with ε h3 h4
    have h5 : z - ε * Complex.I ∈ S Y.t₀ := by
      constructor <;> simp [hz] <;> linarith [h4.1, h4.2, Y.t_lt']
    refine ⟨h3, ?_⟩
    change Y.G (φ _) ∈ Y.V Y.t (Y.own I)
    rw [hφ.2 _ (Y.S₂ _ h5)]
    exact (Y.low Y.t_pos' h5).2 ⟨rfl, by simp [hz, h4.1]⟩

lemma mem_isle {I : Isl} {x : X} :
    x ∈ Y.arch.isle I ↔ x ∈ Y.ile I ∧ Y.G x ∈ Y.Vb Y.t (Y.own I) :=
  Iff.rfl

lemma S_iff {T : Set Isl} {x : X} :
    x ∈ Y.arch.S T ↔ Y.G x ∈ Y.U ∧ ∀ J ∉ T, x ∈ Y.ile J → Y.G x ∉ Y.V Y.t (Y.own J) :=
  Y.arch.mem_S.trans
    (and_congr_right fun _ =>
      forall₂_congr fun _J _ => ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h h1 => h h1.1 h1.2⟩)

lemma S0_iff {x : X} : x ∈ Y.arch.S ∅ ↔ Y.G x ∈ Y.U ∧ ∀ i, Y.G x ∉ Y.V Y.t i := by
  rw [Y.S_iff]
  refine and_congr_right fun _ => ⟨fun h i h1 => ?_, fun h _ _ _ => h _⟩
  obtain ⟨J, rfl, h2⟩ := Y.ile_at i x (Y.V_W Y.t_pos' i h1)
  exact h J (by simp) h2 h1

lemma S0_base {x : X} (h : x ∈ Y.arch.S ∅) : Y.G x ∈ Y.U \ ⋃ j, Y.K j :=
  ⟨(Y.S0_iff.1 h).1, fun h' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    exact (Y.S0_iff.1 h).2 j (.inl hj)⟩

lemma ile_S {I : Isl} {T : Set Isl} (hI : I ∈ T) : Y.ile I ⊆ Y.arch.S T := fun x hx =>
  Y.S_iff.2
    ⟨Y.W_U _ (Y.ile_W I x hx), fun _ hJ hx' => absurd (Y.ile_disj _ _ _ hx hx' ▸ hI) hJ⟩

/-- a boundary point of an island lies on a lifted circle -/
lemma bdry_Lf {I : Isl} {x : X} (h1 : x ∈ Y.arch.isle I) (h2 : x ∈ Y.arch.S ∅) :
    ∃ φ, Y.Lf (Y.own I) φ ∧ (∀ z ∈ S Y.t₀, φ z ∈ Y.ile I) ∧ ∃ z : ℂ, z.im = Y.t ∧ φ z = x :=
  by
  obtain ⟨z, hz, e⟩ := Y.bdry h1.2 ((Y.S0_iff.1 h2).2 _)
  obtain ⟨φ, hφ, rfl⟩ := Y.exists_Lf (Y.S₂ _ (Y.line_S hz)) e.symm
  obtain ⟨J, -, h4⟩ := hφ.isl
  obtain rfl := Y.ile_disj _ _ _ (h4 z (Y.line_S hz)) h1.1
  exact ⟨φ, hφ, h4, z, hz, rfl⟩

/-- the boundary circles of an island -/
def Cir (I : Isl) : Type :=
  { C : Set X //
    ∃ φ, Y.Lf (Y.own I) φ ∧ (∀ z ∈ S Y.t₀, φ z ∈ Y.ile I) ∧ C = φ '' {z : ℂ | z.im = Y.t} }

variable {Y}

/-- the lift of a circle -/
def Cir.φ {I : Isl} (κ : Y.Cir I) : ℂ → X := κ.property.choose
lemma Cir.lf {I : Isl} (κ : Y.Cir I) : Y.Lf (Y.own I) κ.φ := κ.property.choose_spec.1
lemma Cir.mem {I : Isl} (κ : Y.Cir I) : ∀ z ∈ S Y.t₀, κ.φ z ∈ Y.ile I := κ.property.choose_spec.2.1
lemma Cir.eq {I : Isl} (κ : Y.Cir I) : κ.val = κ.φ '' {z : ℂ | z.im = Y.t} :=
    κ.property.choose_spec.2.2
/-- its period -/
def Cir.k {I : Isl} (κ : Y.Cir I) : ℕ := κ.lf.per.choose
lemma Cir.k_pos {I : Isl} (κ : Y.Cir I) : 0 < κ.k := κ.lf.per.choose_spec.1
lemma Cir.per {I : Isl} (κ : Y.Cir I) :
    ∀ z ∈ S (Y.h (Y.own I)), ∀ m : ℤ, κ.φ (z + κ.k * m) = κ.φ z :=
  κ.lf.per.choose_spec.2.1
lemma Cir.inj {I : Isl} (κ : Y.Cir I) :
    ∀ z ∈ S (Y.h (Y.own I) / 2),
      ∀ w ∈ S (Y.h (Y.own I) / 2), κ.φ z = κ.φ w → ∃ m : ℤ, w = z + κ.k * m :=
  κ.lf.per.choose_spec.2.2

/-- lifts that meet at a point have the same circle -/
lemma line_eq {i : ι} {φ ψ : ℂ → X} (h : Y.Lf i φ) (h' : Y.Lf i ψ) {z w : ℂ}
    (hz : z ∈ S Y.t₀) (hw : w ∈ S Y.t₀) (e : φ z = ψ w) :
    φ '' {z : ℂ | z.im = Y.t} ⊆ ψ '' {z : ℂ | z.im = Y.t} :=
  by
  obtain ⟨m, -, h2⟩ := h.eq h' (Y.S₀ i hz) (Y.S₀ i hw) e
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u + m, by simpa using hu, (h2 u (Y.S₂ i (Y.line_S hu))).symm⟩

lemma Cir.ext {I : Isl} (κ κ' : Y.Cir I) {z w : ℂ} (hz : z ∈ S Y.t₀) (hw : w ∈ S Y.t₀)
    (e : κ.φ z = κ'.φ w) : κ = κ' :=
  Subtype.ext
    (by rw [κ.eq, κ'.eq]; exact Subset.antisymm (line_eq κ.lf κ'.lf hz hw e) (line_eq κ'.lf κ.lf
        hw hz e.symm))

lemma Cir.card (I : Isl) : Finite (Y.Cir I) ∧ Nat.card (Y.Cir I) ≤ Y.dg I :=
  by
  set z₀ : ℂ := (Y.t : ℂ) * Complex.I
  have h0 : z₀ ∈ S Y.t₀ := Y.line_S (by simp [z₀])
  have hf := Y.fib I (Y.P (Y.own I) z₀)
  have hfin := Set.finite_of_encard_le_coe hf
  let F : Y.Cir I → ↥(Y.ile I ∩ Y.G ⁻¹' {Y.P (Y.own I) z₀}) := fun κ =>
    ⟨κ.φ z₀, κ.mem _ h0, κ.lf.2 _ (Y.S₂ _ h0)⟩
  have hF : Injective F := fun κ κ' e => κ.ext κ' h0 h0 (congrArg Subtype.val e)
  have := hfin.to_subtype
  refine ⟨Finite.of_injective F hF, (Nat.card_le_card_of_injective F hF).trans ?_⟩
  rw [Nat.card_coe_set_eq]
  exact_mod_cast (hfin.cast_ncard_eq).le.trans hf

/-- the collar parameter -/
def arg (k : ℕ) (t : ℝ) (q : ℝ × ℝ) : ℂ := ⟨k * q.1, t * (1 + q.2)⟩

lemma arg_cont (k : ℕ) (t : ℝ) : Continuous (arg k t) :=
  by
  have :
    arg k t = fun q : ℝ × ℝ =>
      ((k * q.1 : ℝ) : ℂ) + ((t * (1 + q.2) : ℝ) : ℂ) * Complex.I :=
    by funext q; apply Complex.ext <;> simp [arg]
  rw [this]; fun_prop

lemma arg_S (k : ℕ) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 1) : arg k Y.t q ∈ S Y.t₀ := by
  have h1 := Y.t_pos; have h2 := Y.t_lt
  constructor
  · change 0 < Y.t * (1 + q.2); exact mul_pos h1 (by linarith [hq.1])
  · change Y.t * (1 + q.2) < Y.t₀; nlinarith [hq.2]

lemma arg_open {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    IsOpen (arg k t '' O) :=
  by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : arg k t '' O = (fun z : ℂ => (z.re / k, z.im / t - 1)) ⁻¹' O :=
    by
    ext z; constructor
    · rintro ⟨q, hq, rfl⟩
      change (k * q.1 / k, t * (1 + q.2) / t - 1) ∈ O
      rwa [mul_div_cancel_left₀ _ hk'.ne', mul_div_cancel_left₀ _ ht.ne',
        add_sub_cancel_left]
    · intro h
      refine ⟨_, h, ?_⟩
      apply Complex.ext <;> simp [arg] <;> field_simp
  rw [this]; exact hO.preimage (by fun_prop)

/-- the circles with their collars -/
def Cir.ring {I : Isl} (κ : Y.Cir I) : Ring X
    where
  E q := κ.φ (arg κ.k Y.t q)
  cont := κ.lf.1.comp (arg_cont _ _).continuousOn fun q hq => Y.S₂ _ (arg_S _ hq.2)
  opn O hO
    hO' := by
    rw [← image_image κ.φ]
    refine κ.lf.isOpen (arg_open κ.k_pos Y.t_pos hO') ?_
    rintro _ ⟨q, hq, rfl⟩; exact Y.S₂ _ (arg_S _ (hO hq).2)
  per s r
    hr := by
    have := κ.per _ (Y.S₂ _ (arg_S (Y := Y) κ.k (q := (s, r)) hr)) 1
    rw [← this]; congr 1; apply Complex.ext <;> simp [arg]; ring
  inj s s' r hr r' hr'
    e :=
    by
    obtain ⟨m, hm⟩ :=
      κ.inj _ (Y.S₀ _ (arg_S κ.k (q := (s, r)) hr)) _
        (Y.S₀ _ (arg_S κ.k (q := (s', r')) hr')) e
    have hk : (0 : ℝ) < κ.k := by exact_mod_cast κ.k_pos
    have h1 := congrArg Complex.re hm; have h2 := congrArg Complex.im hm
    simp only [arg, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h1 h2
    refine ⟨?_, m, ?_⟩
    · have := mul_left_cancel₀ Y.t_pos.ne' h2; linarith
    · exact mul_left_cancel₀ hk.ne' (by rw [h1]; ring)

lemma Cir.ring_c {I : Isl} (κ : Y.Cir I) (s : ℝ) : κ.ring.c s = κ.φ ⟨κ.k * s, Y.t⟩ := by
  change κ.φ (arg _ _ _) = _; congr 1; apply Complex.ext <;> simp [arg]

variable (Y)

/-- the boundary circles -/
def rim : Rim Y.arch where
  opn := Y.hU.preimage Y.cont
  Cir := Y.Cir
  ring _ κ := κ.ring
  side I κ T hI s r
    hr := by
    have hS := arg_S (Y := Y) κ.k (q := (s, r)) hr
    have h1 : Y.G (κ.ring.E (s, r)) = Y.P (Y.own I) (arg κ.k Y.t (s, r)) :=
      κ.lf.2 _ (Y.S₂ _ hS)
    have h2 : κ.ring.E (s, r) ∈ Y.ile I := κ.mem _ hS
    rw [Y.S_iff, h1]
    have h3 : (arg κ.k Y.t (s, r)).im < Y.t ↔ r < 0 :=
      by
      change Y.t * (1 + r) < Y.t ↔ _
      constructor <;> intro h <;> nlinarith [Y.t_pos]
    constructor
    · rintro ⟨-, h⟩
      by_contra hr0
      exact h I hI h2 ((Y.low Y.t_pos' hS).2 ⟨rfl, h3.2 (not_le.1 hr0)⟩)
    · refine fun hr0 => ⟨(Y.P_maps (Y.S₂ _ hS)).1, fun J _ hJ' h => ?_⟩
      exact absurd (h3.1 ((Y.low Y.t_pos' hS).1 h).2) (not_lt.2 hr0)
  sub I κ
    s := by
    rw [κ.ring_c]
    have h : (⟨κ.k * s, Y.t⟩ : ℂ) ∈ S Y.t₀ := Y.line_S rfl
    refine ⟨κ.mem _ h, ?_⟩
    change Y.G (κ.φ _) ∈ Y.Vb Y.t (Y.own I)
    rw [κ.lf.2 _ (Y.S₂ _ h)]; exact (Y.low_c Y.t_lt' h).2 ⟨rfl, le_rfl⟩
  cover I x h1
    h2 := by
    obtain ⟨φ, hφ, h3, z, hz, rfl⟩ := Y.bdry_Lf h1 h2
    let κ : Y.Cir I := ⟨_, φ, hφ, h3, rfl⟩
    have h4 : φ z ∈ κ.val := ⟨z, hz, rfl⟩
    rw [κ.eq] at h4
    obtain ⟨w, hw, e⟩ := h4
    have hk : (0 : ℝ) < κ.k := by exact_mod_cast κ.k_pos
    refine ⟨κ, Int.fract (w.re / κ.k), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [κ.ring_c, ← e, ← κ.per w (Y.S₂ _ (Y.line_S hw)) (-⌊w.re / κ.k⌋)]
    congr 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, neg_zero,
        Complex.neg_re, Complex.neg_im, Int.cast_neg, Int.fract]
      rw [mul_sub, mul_div_cancel₀ _ hk.ne']; ring
    · simpa using hw
  uniq I κ κ' s s'
    e := by
    rw [κ.ring_c, κ'.ring_c] at e
    exact κ.ext κ' (Y.line_S rfl) (Y.line_S rfl) e

/-- deck transformations are symmetries -/
lemma sym {σ : X ≃ₜ X} {τ : Isl ≃ Isl} (h1 : ∀ x, Y.G (σ x) = Y.G x)
    (h2 : ∀ I x, σ x ∈ Y.ile (τ I) ↔ x ∈ Y.ile I) (h3 : ∀ I, Y.own (τ I) = Y.own I) :
    Sym Y.arch σ τ
    where
  isle I x := by rw [mem_isle, mem_isle, h1, h2, h3]
  intr I
    x := by
    change
      (σ x ∈ Y.ile (τ I) ∧ Y.G (σ x) ∈ Y.V Y.t (Y.own (τ I))) ↔
        (x ∈ Y.ile I ∧ Y.G x ∈ Y.V Y.t (Y.own I));
    rw [h1, h2, h3]
  W x := by change Y.G (σ x) ∈ Y.U ↔ Y.G x ∈ Y.U; rw [h1]

end Geo
end MLC.SCov
