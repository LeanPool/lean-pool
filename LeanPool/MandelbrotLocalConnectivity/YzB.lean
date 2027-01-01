/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzItf

/-! # The puzzle of one map

Paper proof: `notes-review/Yoccoz-proof.md`, section 2.
* `sc_comp`: a component of the complement of a closed set in an unbounded connected set has no
  holes;
* `Pz Θ c α`: the angles at the repelling fixed point `α`; `Pz.pull_iter`: rays pull back, every
  point of `f^{-n}(α)` is a landing point;
* `H Θ c D n`: the skeleton: `{Gr ≥ 2^{-n}}` and the closed rays of depth `n` that land in `D`;
  closed, connected, unbounded;
* `P_eq`, `P_sc`, `P_anti`, `P_image`, `P_inj`, `P_crit`, `P_clos`: **the pieces**: simply
  connected, nested, `f` maps pieces onto pieces, injectively off the critical point.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-! ### Plane topology -/

/-- **no holes** -/
theorem sc_comp {F : Set ℂ} (hF : IsClosed F) (hFc : IsPreconnected F) (hu : ¬ Bornology.IsBounded
    F) {x : ℂ} (hx : x ∉ F) : IsSimplyConnected (connectedComponentIn Fᶜ x) := by
  set U := connectedComponentIn Fᶜ x with hU
  have hUo : IsOpen U := hF.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hFU : F ⊆ Uᶜ := fun w hw h => connectedComponentIn_subset _ _ h hw
  refine TauCeti.isSimplyConnected_of_filledHull_subset hUo ⟨⟨x, hxU⟩,
      isPreconnected_connectedComponentIn⟩ fun a ha => ?_
  by_contra haU
  have hb : Bornology.IsBounded (connectedComponentIn Uᶜ a) := TauCeti.mem_filledHull_iff.1 ha
  -- the component of `a` in `Uᶜ` meets `F`
  obtain ⟨p, hpF, hp⟩ : ∃ p ∈ F, p ∈ connectedComponentIn Uᶜ a := by
    by_cases haF : a ∈ F
    · exact ⟨a, haF, mem_connectedComponentIn haU⟩
    set V := connectedComponentIn Fᶜ a with hV
    have haV : a ∈ V := mem_connectedComponentIn haF
    have hVo : IsOpen V := hF.isOpen_compl.connectedComponentIn
    have hVU : Disjoint V U := by
      refine disjoint_left.2 fun w h1 h2 => haU ?_
      rw [hU, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]; exact haV
    have hcl : closure V ⊆ Uᶜ := closure_minimal (fun w h h' => disjoint_left.1 hVU h h')
        hUo.isClosed_compl
    obtain ⟨p, hp⟩ : (frontier V).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 h) with h | h
      · rw [h] at haV; exact haV
      · exact disjoint_left.1 hVU (h ▸ mem_univ x) hxU
    refine ⟨p, ?_, (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure haV) hcl (frontier_subset_closure hp)⟩
    by_contra hpF
    rw [hVo.frontier_eq] at hp
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hp.1 _ (hF.isOpen_compl.connectedComponentIn (x :=
        p)) (mem_connectedComponentIn hpF)
    exact hp.2 (by rw [hV, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]; exact
        mem_connectedComponentIn hpF)
  refine hu (hb.subset ?_)
  rw [connectedComponentIn_eq hp]
  exact hFc.subset_connectedComponentIn hpF hFU

lemma f_eq (c w : ℂ) : f c w = w ^ 2 + c := rfl
lemma f_cont (c : ℂ) : Continuous (f c) := by simpa using (Pseudo.f_iter_diff c 1).continuous
lemma f_open (c : ℂ) : IsOpenMap (f c) := by simpa using Pseudo.isOpenMap_iter c 1
lemma f_pm {c a b : ℂ} (h : f c a = f c b) : a = b ∨ a = -b :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h)

/-- `f` maps a bounded component of a preimage onto a component -/
lemma comp_image {c : ℂ} {B : Set ℂ} (hB : IsOpen B) {x : ℂ} (hx : f c x ∈ B)
    (hb : Bornology.IsBounded (connectedComponentIn (f c ⁻¹' B) x)) :
    f c '' connectedComponentIn (f c ⁻¹' B) x = connectedComponentIn B (f c x) :=
  by
  have hx' : x ∈ f c ⁻¹' B := hx
  have ho : IsOpen (connectedComponentIn (f c ⁻¹' B) x) :=
    (hB.preimage (f_cont c)).connectedComponentIn
  refine
    Subset.antisymm
      ((isPreconnected_connectedComponentIn.image _
            (f_cont c).continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx', rfl⟩ ?_)
      ?_
  · rintro _ ⟨w, hw, rfl⟩; exact connectedComponentIn_subset (f c ⁻¹' B) _ hw
  · refine
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (f_open c _ ho)
        ⟨f c x, mem_connectedComponentIn hx, ⟨x, mem_connectedComponentIn hx', rfl⟩⟩ ?_
    rintro y ⟨hy, hyB⟩
    have h1 :
      closure (f c '' connectedComponentIn (f c ⁻¹' B) x) ⊆
        f c '' closure (connectedComponentIn (f c ⁻¹' B) x) :=
      closure_minimal (image_mono subset_closure)
        (hb.isCompact_closure.image (f_cont c)).isClosed
    obtain ⟨a, ha, rfl⟩ := h1 hy
    have haB : a ∈ f c ⁻¹' B := connectedComponentIn_subset B _ hyB
    obtain ⟨w, hw1, hw2⟩ :=
      mem_closure_iff.1 ha _ ((hB.preimage (f_cont c)).connectedComponentIn (x := a))
        (mem_connectedComponentIn haB)
    refine ⟨a, ?_, rfl⟩
    rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn haB

/-- the branch of `√(w - c)` with a given value -/
lemma branch {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hs : IsSimplyConnected U) (hc : c ∉ U)
    {a : ℂ} (ha : f c a ∈ U) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ w ∈ U, f c (h w) = w) ∧ h (f c a) = a :=
  by
  obtain ⟨L, hL, he⟩ :=
    RayL.exists_log hU hs (h := fun w => w - c) (by fun_prop) fun w hw h =>
      hc (sub_eq_zero.1 h ▸ hw)
  have h1 : ∀ w ∈ U, f c (exp (L w / 2)) = w := fun w hw => by
    rw [f_eq, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (L w / 2) = L w by push_cast; ring, he w hw];
    ring
  have hd : DifferentiableOn ℂ (fun w => exp (L w / 2)) U := (hL.div_const 2).cexp
  rcases f_pm (h1 _ ha) with h | h
  · exact ⟨_, hd, h1, h⟩
  · refine ⟨fun w => -exp (L w / 2), hd.neg, fun w hw => ?_, by simp only [h, neg_neg]⟩
    rw [f_eq, neg_sq]; exact h1 w hw

/-- a branch along `f` is the identity -/
lemma branch_id {c : ℂ} {U C : Set ℂ} {h : ℂ → ℂ} (hd : ContinuousOn h U)
    (hh : ∀ w ∈ U, f c (h w) = w) (hc : c ∉ U) (hC : IsPreconnected C)
    (hm : MapsTo (f c) C U) {a : ℂ} (ha : a ∈ C) (h0 : h (f c a) = a) :
    ∀ w ∈ C, h (f c w) = w :=
  by
  have hne : ∀ w ∈ C, w ≠ 0 := fun w hw e =>
    hc (by have := hm hw; rwa [e, f_eq, zero_pow two_ne_zero, zero_add] at this)
  have h1 : ContinuousOn (fun w => h (f c w) / w) C :=
    (hd.comp (f_cont c).continuousOn hm).div continuousOn_id hne
  have h2 : ∀ w ∈ C, h (f c w) / w = 1 ∨ h (f c w) / w = -1 := fun w hw =>
    by
    rcases f_pm (hh _ (hm hw)) with e | e
    · left; rw [e, div_self (hne w hw)]
    · right; rw [e, neg_div, div_self (hne w hw)]
  have h3 : IsPreconnected ((fun w => h (f c w) / w) '' C) := hC.image _ h1
  have hfin : ((fun w => h (f c w) / w) '' C).Finite :=
    (toFinite ({1, -1} : Set ℂ)).subset (by rintro _ ⟨w, hw, rfl⟩; exact h2 w hw)
  intro w hw
  have h4 := hfin.countable.isTotallyDisconnected _ Subset.rfl h3 ⟨w, hw, rfl⟩ ⟨a, ha, rfl⟩
  simp only [h0, div_self (hne a ha)] at h4
  exact (div_eq_one_iff_eq (hne w hw)).1 h4

/-! ### The setting -/

/-- the angles `Θ` at the repelling fixed point `α` of `f_c`, `c ∈ M` -/
structure Pz (Θ : Finset ℝ) (c α : ℂ) : Prop where
  hc : c ∈ M
  fix : f c α = α
  rep : 1 < ‖deriv (f c) α‖
  two : 2 ≤ Θ.card
  mem : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 1
  dbl : ∀ θ ∈ Θ, ∃ θ' ∈ Θ, ∃ m : ℤ, 2 * θ = θ' + m
  land : ∀ θ ∈ Θ, Ld (Rb c) θ α

lemma Base.pz {Θ W α d} (B : Base Θ W α) (hd : d ∈ W) (hM : d ∈ M) : Pz Θ d (α d) :=
  ⟨hM, (B.fix d hd).1, (B.fix d hd).2, B.two, B.mem, B.dbl, fun θ hθ =>
    (lands_dyr hM).1 (B.land d hd θ hθ).2⟩

/-- the angles of depth `n` -/
def Ang (Θ : Finset ℝ) (n : ℕ) (φ : ℝ) : Prop := ∃ θ ∈ Θ, ∃ m : ℤ, 2 ^ n * φ = θ + m

/-- the skeleton of depth `n` with the rays that land in `D` -/
def H (Θ : Finset ℝ) (c : ℂ) (D : Set ℂ) (n : ℕ) : Set ℂ :=
  {w | (1 / 2) ^ n ≤ Gr c w ∨ ∃ φ, ∃ u ∈ D, Ang Θ n φ ∧ Ld (Rb c) φ u ∧ w ∈ ry (Rb c) u φ}

variable {Θ : Finset ℝ} {c α : ℂ} {n : ℕ} {D : Set ℂ}

lemma Ang.add {φ : ℝ} (h : Ang Θ n φ) (k : ℤ) : Ang Θ n (φ + k) := by
  obtain ⟨θ, hθ, m, hm⟩ := h
  exact ⟨θ, hθ, m + 2 ^ n * k, by push_cast; linear_combination hm⟩

lemma ang_finite (h : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 1) (n : ℕ) :
    {φ : ℝ | (0 ≤ φ ∧ φ < 1) ∧ Ang Θ n φ}.Finite :=
  by
  refine
    ((Θ ×ˢ Finset.Icc (-1 : ℤ) (2 ^ n)).finite_toSet.image
          (fun p : ℝ × ℤ => (p.1 + p.2) / 2 ^ n)).subset
      ?_
  rintro φ ⟨⟨h0, h1⟩, θ, hθ, m, hm⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 := h θ hθ
  refine ⟨(θ, m), ?_, by simp only [← hm]; field_simp⟩
  simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_Icc]
  refine ⟨hθ, ?_, ?_⟩
  · have : (-1 : ℝ) < m := by nlinarith
    exact_mod_cast this.le
  · have : (m : ℝ) ≤ 2 ^ n := by nlinarith
    exact_mod_cast this

lemma Gr_iter_eq (c w : ℂ) (n : ℕ) : Gr c ((f c)^[n] w) = 2 ^ n * Gr c w := by rw [Gr_iter]
lemma Gr_f (c w : ℂ) : Gr c (f c w) = 2 * Gr c w := by simpa using Gr_iter_eq c w 1

lemma fill_f {w : ℂ} (h : f c w ∈ fill c) : w ∈ fill c := by
  by_contra h1
  have h2 := Gr_pos h1
  have h3 := Gr_fill h
  rw [Gr_f] at h3; linarith

namespace Pz
variable (Z : Pz Θ c α)
include Z

lemma dyn : Dyn (Rb c) (fill c) (f c) (Gr c) := MilS.itf.dyn Z.hc

lemma αK : α ∈ fill c := by
  have h : ∀ n, (f c)^[n] α = α := fun n => Function.iterate_fixed Z.fix n
  change Bornology.IsBounded (range fun n : ℕ => (f c)^[n] α)
  simp only [h]; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨-, rfl⟩; rfl)

lemma α0 : α ≠ 0 := fun h => by
  have := Z.rep
  rw [(DynR.f_deriv c α).deriv, h] at this; norm_num at this

lemma surj {w : ℂ} (h : w ∉ fill c) : ∃ θ, w = Rb c θ (Gr c w) :=
  ray_surj MilS.itf.boe MilS.itf.eq Z.hc h

lemma pull_ld {φ : ℝ} {u : ℂ} (h : Ld (Rb c) (2 * φ) u) : ∃ z, Ld (Rb c) φ z ∧ f c z = u :=
  by
  obtain ⟨z, h1, h2⟩ :=
    DynR.lands_pull MilS.itf.boe (DynR.def_conn MilS.itf.boe (Gr_fill (zero_fill Z.hc)) φ)
      (l := 1) (x := u) ((lands_dyr Z.hc).2 (by rw [pow_one]; exact h))
  exact ⟨z, (lands_dyr Z.hc).1 h1, h2⟩

/-- rays pull back -/
lemma pull_ry {w u : ℂ} {φ : ℝ} (hu : u ∈ fill c) (h : Ld (Rb c) φ u)
    (hw : f c w ∈ ry (Rb c) u φ) :
    ∃ φ' u',
      (∃ m : ℤ, 2 * φ' = φ + m) ∧ Ld (Rb c) φ' u' ∧ f c u' = u ∧ w ∈ ry (Rb c) u' φ' :=
  by
  have X := Z.dyn
  by_cases hwK : w ∈ fill c
  · have e : f c w = u := X.mem_K_ry (X.PK w hwK) hw
    obtain ⟨z, h1, h2⟩ := Z.pull_ld (φ := φ / 2) (by rwa [mul_div_cancel₀ _ two_ne_zero])
    rcases f_pm (e.trans h2.symm) with rfl | rfl
    · exact ⟨φ / 2, w, ⟨0, by push_cast; ring⟩, h1, e, Or.inl rfl⟩
    · exact ⟨φ / 2 + 1 / 2, -z, ⟨1, by push_cast; ring⟩, X.ld_neg h1, e, Or.inl rfl⟩
  · obtain ⟨ψ, hψ⟩ := Z.surj hwK
    have ht := Gr_pos hwK
    rw [hψ, X.step _ _ ht] at hw
    obtain ⟨k, hk⟩ := X.ray_mem_ry hu (by linarith) hw
    obtain ⟨z, h1, h2⟩ :=
      Z.pull_ld (φ := ψ) (u := u)
        (by have := X.ld_add (-k) h; rwa [hk, Int.cast_neg, add_neg_cancel_right] at this)
    exact ⟨ψ, z, ⟨-k, by rw [hk]; push_cast; ring⟩, h1, h2, Or.inr ⟨Gr c w, ht, hψ.symm⟩⟩

lemma pull_iter (n : ℕ) :
    ∀ {w u : ℂ} {φ : ℝ},
      u ∈ fill c →
        Ld (Rb c) φ u →
          (f c)^[n] w ∈ ry (Rb c) u φ →
            ∃ φ' u',
              (∃ m : ℤ, 2 ^ n * φ' = φ + m) ∧
                Ld (Rb c) φ' u' ∧ (f c)^[n] u' = u ∧ u' ∈ fill c ∧ w ∈ ry (Rb c) u' φ' :=
  by
  induction n with
  | zero => exact fun {w u φ} hu h hw => ⟨φ, u, ⟨0, by simp⟩, h, rfl, hu, hw⟩
  | succ n ih =>
    intro w u φ hu h hw
    obtain ⟨φ₁, u₁, ⟨m₁, e₁⟩, h1, h2, h3, h4⟩ := ih (w := f c w) hu h hw
    obtain ⟨φ₂, u₂, ⟨m₂, e₂⟩, k1, k2, k3⟩ := Z.pull_ry h3 h1 h4
    refine
      ⟨φ₂, u₂, ⟨m₁ + 2 ^ n * m₂, ?_⟩, k1, by rw [Function.iterate_succ_apply, k2, h2],
        fill_f (k2 ▸ h3), k3⟩
    push_cast; rw [pow_succ]; linear_combination 2 ^ n * e₂ + e₁

/-- a ray of depth `n` lands in `f^{-n}(α)` -/
lemma ang_land {φ : ℝ} {u : ℂ} (h : Ang Θ n φ) (hl : Ld (Rb c) φ u) : (f c)^[n] u = α := by
  obtain ⟨θ, hθ, m, hm⟩ := h
  have h1 := Z.dyn.ld_iter hl n
  rw [hm] at h1
  exact Dyn.ld_unique h1 (Z.dyn.ld_add m (Z.land θ hθ))

omit Z in
lemma iter_K {u : ℂ} (n : ℕ) (h : (f c)^[n] u ∈ fill c) : u ∈ fill c := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih => exact fill_f (ih h)

lemma ang_K {φ : ℝ} {u : ℂ} (h : Ang Θ n φ) (hl : Ld (Rb c) φ u) : u ∈ fill c :=
  iter_K n (by rw [Z.ang_land h hl]; exact Z.αK)

lemma ang_succ {φ : ℝ} (h : Ang Θ n φ) : Ang Θ (n + 1) φ := by
  obtain ⟨θ, hθ, m, hm⟩ := h
  obtain ⟨θ', hθ', k, hk⟩ := Z.dbl θ hθ
  exact ⟨θ', hθ', k + 2 * m, by push_cast; rw [pow_succ]; linear_combination 2 * hm + hk⟩

/-! ### The skeleton -/

lemma H_closed : IsClosed (H Θ c D n) :=
  by
  have X := Z.dyn
  set A : Set (ℝ × ℂ) :=
    {p | ((0 ≤ p.1 ∧ p.1 < 1) ∧ Ang Θ n p.1) ∧ p.2 ∈ D ∧ Ld (Rb c) p.1 p.2}
  have hA : A.Finite :=
    by
    refine
      Finite.of_finite_image
        ((ang_finite Z.mem n).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.1) :
          (Prod.fst '' A).Finite)
        ?_
    rintro ⟨a, u⟩ h1 ⟨b, v⟩ h2 (rfl : a = b)
    exact Prod.ext rfl (Dyn.ld_unique h1.2.2 h2.2.2)
  have e : H Θ c D n = {w | (1 / 2) ^ n ≤ Gr c w} ∪ ⋃ p ∈ A, ry (Rb c) p.2 p.1 :=
    by
    ext w; constructor
    · rintro (h | ⟨φ, u, hu, h1, h2, h3⟩)
      · exact Or.inl h
      · refine
          Or.inr
            (mem_iUnion₂.2
              ⟨(φ + ((-⌊φ⌋ : ℤ) : ℝ), u), ⟨⟨⟨?_, ?_⟩, h1.add _⟩, hu, X.ld_add _ h2⟩, by
                simp only [X.ry_add]; exact h3⟩)
        · have := Int.floor_le φ; push_cast; linarith
        · have := Int.lt_floor_add_one φ; push_cast; linarith
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨⟨φ, u⟩, ⟨⟨-, h1⟩, hu, h2⟩, h3⟩ := mem_iUnion₂.1 h
        exact Or.inr ⟨φ, u, hu, h1, h2, h3⟩
  rw [e]
  exact
    (isClosed_le continuous_const X.gc).union
      (hA.isClosed_biUnion fun p hp => X.ry_closed hp.2.2)

lemma up_conn {s : ℝ} (hs : 0 < s) : IsPreconnected {w | s ≤ Gr c w} :=
  by
  have X := Z.dyn
  have e : {w | s ≤ Gr c w} = (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (univ ×ˢ Ici s) :=
    by
    ext w; constructor
    · intro h
      have h : s ≤ Gr c w := h
      obtain ⟨θ, e⟩ := Z.surj (w := w) fun h1 => by rw [Gr_fill h1] at h; linarith
      exact ⟨(θ, Gr c w), ⟨mem_univ _, h⟩, e.symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      change s ≤ Gr c _
      rw [X.gr _ _ (hs.trans_le hq)]; exact hq
  rw [e]
  exact
    X.pre (isPreconnected_univ.prod isPreconnected_Ici) fun q hq =>
      ⟨mem_univ _, hs.trans_le hq.2⟩

lemma H_conn : IsPreconnected (H Θ c D n) :=
  by
  have X := Z.dyn
  have hs : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hr : ∀ φ, Rb c φ ((1 / 2) ^ n) ∈ {w | (1 / 2) ^ n ≤ Gr c w} := fun φ =>
    (X.gr φ _ hs).ge
  refine isPreconnected_of_forall (Rb c 0 ((1 / 2) ^ n)) fun w hw => ?_
  rcases hw with h | ⟨φ, u, hu, h1, h2, h3⟩
  · exact ⟨_, fun v hv => Or.inl hv, hr 0, h, Z.up_conn hs⟩
  · refine
      ⟨{w | (1 / 2) ^ n ≤ Gr c w} ∪ ry (Rb c) u φ, ?_, Or.inl (hr 0), Or.inr h3,
        (Z.up_conn hs).union _ (hr φ) (Or.inr ⟨_, hs, rfl⟩) (X.ry_conn h2)⟩
    rintro v (hv | hv)
    · exact Or.inl hv
    · exact Or.inr ⟨φ, u, hu, h1, h2, hv⟩

lemma H_unb : ¬ Bornology.IsBounded (H Θ c D n) := fun h => by
  obtain ⟨T, hT⟩ := Z.dyn.inf _ h
  have h1 : 0 < max T 1 := lt_max_of_lt_right one_pos
  refine hT 0 (max T 1) (le_max_left _ _) h1 (Or.inl ?_)
  rw [Z.dyn.gr _ _ h1]
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_max_right _ _)

lemma H_mono : H Θ c D n ⊆ H Θ c D (n + 1) := by
  rintro w (h | ⟨φ, u, hu, h1, h2, h3⟩)
  · exact Or.inl ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans h)
  · exact Or.inr ⟨φ, u, hu, Z.ang_succ h1, h2, h3⟩

lemma H_anti {m : ℕ} (h : n ≤ m) : H Θ c D n ⊆ H Θ c D m := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Z.H_mono

omit Z in
lemma gr_lt {w : ℂ} (h : w ∉ H Θ c D n) : Gr c w < (1 / 2) ^ n := not_le.1 fun h1 => h (Or.inl h1)

omit Z in
lemma bdd (c : ℂ) : Bornology.IsBounded {w | Gr c w < 1} :=
  by
  obtain ⟨R, hR⟩ := LitRen.Gr_far c
  exact
    isBounded_iff_forall_norm_le.2
      ⟨R, fun w hw => by by_contra! h; exact absurd (hR w h.le) (not_le.2 hw)⟩

/-! ### Components of the complement of the skeleton -/

/-- the component of `x` off the skeleton -/
def _root_.MLC.Yoc.Cm (Θ : Finset ℝ) (c : ℂ) (D : Set ℂ) (n : ℕ) (x : ℂ) : Set ℂ :=
  connectedComponentIn (H Θ c D n)ᶜ x

variable {x : ℂ}

lemma cm_open : IsOpen (Cm Θ c D n x) := Z.H_closed.isOpen_compl.connectedComponentIn

lemma cm_sc (hx : x ∉ H Θ c D n) : IsSimplyConnected (Cm Θ c D n x) :=
  sc_comp Z.H_closed Z.H_conn Z.H_unb hx

omit Z in
lemma cm_gr {w : ℂ} (h : w ∈ Cm Θ c D n x) : Gr c w < (1 / 2) ^ n :=
  gr_lt (connectedComponentIn_subset _ _ h)

omit Z in
lemma cm_bdd : Bornology.IsBounded (Cm Θ c D n x) :=
  (bdd c).subset fun _ h => (cm_gr h).trans_le (pow_le_one₀ (by norm_num) (by norm_num))

lemma cm_anti {m : ℕ} (h : n ≤ m) : Cm Θ c D m x ⊆ Cm Θ c D n x :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (Z.H_anti h))

/-- a point of `K` on the skeleton -/
lemma K_H (hx : x ∈ fill c) : x ∈ H Θ c D n ↔ x ∈ D ∧ (f c)^[n] x = α :=
  by
  have X := Z.dyn
  constructor
  · rintro (h | ⟨φ, u, hu, h1, h2, h3⟩)
    · rw [Gr_fill hx] at h; exact absurd h (not_le.2 (by positivity))
    · obtain rfl := X.mem_K_ry hx h3
      exact ⟨hu, Z.ang_land h1 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hθ⟩ : Θ.Nonempty := Finset.card_pos.1 (by have := Z.two; omega)
    obtain ⟨φ, u, ⟨m, e⟩, k1, k2, k3, k4⟩ :=
      Z.pull_iter n (w := x) Z.αK (Z.land θ hθ) (by rw [h2]; exact Or.inl rfl)
    obtain rfl := X.mem_K_ry hx k4
    exact Or.inr ⟨φ, x, h1, ⟨θ, hθ, m, e⟩, k1, k4⟩

/-- `G` by the closed rays -/
lemma G_iff {w : ℂ} :
    w ∈ G Θ n c ↔
      Gr c w = (1 / 2) ^ n ∨
        (Gr c w ≤ (1 / 2) ^ n ∧ ∃ θ ∈ Θ, (f c)^[n] w ∈ ry (Rb c) α θ) :=
  by
  have X := Z.dyn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e1 : Gr c ((f c)^[n] w) = 1 ↔ Gr c w = (1 / 2) ^ n := by
    rw [Gr_iter_eq, one_div, inv_pow, ← mul_right_inj' h2.ne' (b := Gr c w),
      mul_inv_cancel₀ h2.ne']
  have e2 : Gr c ((f c)^[n] w) ≤ 1 ↔ Gr c w ≤ (1 / 2) ^ n := by
    rw [Gr_iter_eq, one_div, inv_pow, ← mul_le_mul_iff_right₀ h2 (b := Gr c w),
      mul_inv_cancel₀ h2.ne']
  change
    (Gr c ((f c)^[n] w) = 1 ∨
        ∃ θ ∈ Θ,
          (∃ t ∈ Ioc (0 : ℝ) 1, (f c)^[n] w = DynR.dyr Yb c θ t) ∨
            Lands (DynR.dyr Yb) c θ ((f c)^[n] w)) ↔
      _
  rw [e1]
  constructor
  · rintro (h | ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩)
    · exact Or.inl h
    · rw [dyr_eq Z.hc θ ht.1] at h
      exact
        Or.inr
          ⟨e2.1 (by rw [h, X.gr _ _ ht.1]; exact ht.2), θ, hθ, Or.inr ⟨t, ht.1, h.symm⟩⟩
    · have h1 : (f c)^[n] w = α := Dyn.ld_unique ((lands_dyr Z.hc).1 h) (Z.land θ hθ)
      exact Or.inr ⟨e2.1 (by rw [h1, Gr_fill Z.αK]; exact zero_le_one), θ, hθ, Or.inl h1⟩
  · rintro (h | ⟨h, θ, hθ, h1 | ⟨t, ht, h1⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨θ, hθ, Or.inr ((lands_dyr Z.hc).2 (by rw [h1]; exact Z.land θ hθ))⟩
    · refine Or.inr ⟨θ, hθ, Or.inl ⟨t, ⟨ht, ?_⟩, by rw [dyr_eq Z.hc θ ht]; exact h1.symm⟩⟩
      have := e2.2 h
      rwa [← h1, X.gr _ _ ht] at this

lemma G_sub : G Θ n c ⊆ H Θ c univ n := fun w hw => by
  rcases Z.G_iff.1 hw with h | ⟨-, θ, hθ, h⟩
  · exact Or.inl h.ge
  · obtain ⟨φ, u, ⟨m, e⟩, k1, k2, k3, k4⟩ := Z.pull_iter n Z.αK (Z.land θ hθ) h
    exact Or.inr ⟨φ, u, mem_univ _, ⟨θ, hθ, m, e⟩, k1, k4⟩

lemma H_sub {w : ℂ} (hw : w ∈ H Θ c univ n) (h : Gr c w < (1 / 2) ^ n) : w ∈ G Θ n c := by
  rcases hw with h1 | ⟨φ, u, -, h1, h2, h3⟩
  · exact absurd h1 (not_le.2 h)
  · refine Z.G_iff.2 (Or.inr ⟨h.le, ?_⟩)
    have h4 := Z.dyn.map_ry n h3
    rw [Z.ang_land h1 h2] at h4
    obtain ⟨θ, hθ, m, hm⟩ := h1
    exact ⟨θ, hθ, by rwa [hm, Z.dyn.ry_add] at h4⟩

/-- **the pieces are the components off the skeleton** -/
theorem P_eq' (h0 : Gr c x < (1 / 2) ^ n) : P Θ n c x = Cm Θ c univ n x :=
  by
  by_cases hxG : x ∈ G Θ n c
  · rw [P, Cm, connectedComponentIn_eq_empty (by simpa using hxG),
      connectedComponentIn_eq_empty (by simpa using Z.G_sub hxG)]
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ (compl_subset_compl.2 Z.G_sub))
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxG) fun w hw hwH => ?_
  have h1 : Gr c w < (1 / 2) ^ n := by
    by_contra! h
    obtain ⟨v, hv, h2⟩ :=
      (isPreconnected_connectedComponentIn (F := (G Θ n c)ᶜ) (x := x)).intermediate_value
        (mem_connectedComponentIn hxG) hw Z.dyn.gc.continuousOn ⟨h0.le, h⟩
    exact connectedComponentIn_subset _ _ hv (Z.G_iff.2 (Or.inl h2))
  exact connectedComponentIn_subset _ _ hw (Z.H_sub hwH h1)

lemma P_eq (hx : x ∈ fill c) : P Θ n c x = Cm Θ c univ n x :=
  Z.P_eq' (by rw [Gr_fill hx]; positivity)

lemma G_K (hx : x ∈ fill c) : x ∈ G Θ n c ↔ (f c)^[n] x = α := by
  constructor
  · intro h; exact ((Z.K_H hx).1 (Z.G_sub h)).2
  · intro h; exact Z.H_sub ((Z.K_H hx).2 ⟨mem_univ _, h⟩) (by rw [Gr_fill hx]; positivity)

lemma G_closed : IsClosed (G Θ n c) :=
  by
  have X := Z.dyn
  have e :
    G Θ n c =
      {w | Gr c w = (1 / 2) ^ n} ∪
        ({w | Gr c w ≤ (1 / 2) ^ n} ∩ ⋃ θ ∈ (Θ : Set ℝ), (f c)^[n] ⁻¹' ry (Rb c) α θ) :=
    by ext w; rw [Z.G_iff]; simp
  rw [e]
  exact
    (isClosed_eq X.gc continuous_const).union
      ((isClosed_le X.gc continuous_const).inter
        (Θ.finite_toSet.isClosed_biUnion fun θ hθ =>
          (X.ry_closed (Z.land θ hθ)).preimage ((f_cont c).iterate n)))

omit Z in
lemma P_mem (hxG : x ∉ G Θ n c) : x ∈ P Θ n c x := mem_connectedComponentIn hxG

lemma P_open : IsOpen (P Θ n c x) := Z.G_closed.isOpen_compl.connectedComponentIn

/-- **pieces are simply connected** -/
theorem P_sc (hx : x ∈ fill c) (hxG : x ∉ G Θ n c) : IsSimplyConnected (P Θ n c x) := by
  rw [Z.P_eq hx]
  exact Z.cm_sc fun h => hxG (Z.H_sub h (by rw [Gr_fill hx]; positivity))

lemma P_gr (hx : x ∈ fill c) {w : ℂ} (hw : w ∈ P Θ n c x) : Gr c w < (1 / 2) ^ n := by
  rw [Z.P_eq hx] at hw; exact cm_gr hw

lemma P_bdd (hx : x ∈ fill c) : Bornology.IsBounded (P Θ n c x) := by rw [Z.P_eq hx]; exact cm_bdd

lemma P_anti (hx : x ∈ fill c) {m : ℕ} (h : n ≤ m) : P Θ m c x ⊆ P Θ n c x := by
  rw [Z.P_eq hx, Z.P_eq hx]; exact Z.cm_anti h

omit Z in
lemma P_succ (Θ : Finset ℝ) (c : ℂ) (n : ℕ) (x : ℂ) :
    P Θ (n + 1) c x = connectedComponentIn (f c ⁻¹' (G Θ n c)ᶜ) x :=
  rfl

/-- **`f` maps pieces onto pieces** -/
theorem P_image (hx : x ∈ fill c) (hxG : x ∉ G Θ (n + 1) c) :
    f c '' P Θ (n + 1) c x = P Θ n c (f c x) :=
  by
  have h := Z.P_bdd (n := n + 1) hx
  rw [P_succ] at h ⊢
  exact comp_image Z.G_closed.isOpen_compl hxG h

/-- **the critical piece is the one over the critical value** -/
theorem P_crit (hx : x ∈ fill c) (hxG : x ∉ G Θ (n + 1) c) :
    (0 : ℂ) ∈ P Θ (n + 1) c x ↔ c ∈ P Θ n c (f c x) :=
  by
  have e : f c 0 = c := by rw [f_eq]; ring
  rw [← Z.P_image hx hxG]
  constructor
  · intro h; exact ⟨0, h, e⟩
  · rintro ⟨w, hw, h⟩
    rcases f_pm (h.trans e.symm) with rfl | rfl
    · exact hw
    · simpa using hw

/-- **`f` is injective on the pieces off the critical point** -/
theorem P_inj (hx : x ∈ fill c) (hxG : x ∉ G Θ (n + 1) c) (h0 : (0 : ℂ) ∉ P Θ (n + 1) c x) :
    InjOn (f c) (P Θ (n + 1) c x) :=
  by
  have hc : c ∉ P Θ n c (f c x) := fun h => h0 ((Z.P_crit hx hxG).2 h)
  have hfx : f c x ∈ P Θ n c (f c x) := mem_connectedComponentIn (F := (G Θ n c)ᶜ) hxG
  obtain ⟨h, h1, h2, h3⟩ := branch Z.P_open (Z.P_sc (Z.dyn.PK x hx) hxG) hc hfx
  have h4 :=
    branch_id h1.continuousOn h2 hc isPreconnected_connectedComponentIn (C :=
      P Θ (n + 1) c x) (fun w hw => (Z.P_image hx hxG).subset ⟨w, hw, rfl⟩) (P_mem hxG) h3
  intro a ha b hb e
  rw [← h4 a ha, ← h4 b hb, e]

/-- a point of `K` that is on the boundary of a piece is a preimage of `α` -/
lemma P_clos {w : ℂ} (hw : w ∈ closure (P Θ n c x)) (hwP : w ∉ P Θ n c x) : w ∈ G Θ n c :=
  by
  by_contra h
  obtain ⟨v, h1, h2⟩ := mem_closure_iff.1 hw _ (Z.P_open (n := n) (x := w)) (P_mem h)
  exact hwP (by
        rw [P, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
        exact mem_connectedComponentIn h)

omit Z in
lemma P_same {y : ℂ} (h : y ∈ P Θ n c x) : P Θ n c y = P Θ n c x := (connectedComponentIn_eq h).symm

end Pz
end MLC.Yoc
