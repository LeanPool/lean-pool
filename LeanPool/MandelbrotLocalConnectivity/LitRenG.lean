/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenF

/-! # Milnor's region `S'` and the pieces of `Fib`; quadratic-like maps with a critical point `e`

Sixth part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, 3.7 and 3.8).
* `QE.closed`, `QE.conn`, `QE.crit`: the domain is closed in the preimage of the range, and `e` is
  the only critical point;
* `Dyn.below`: the part of `Sec'` below the equipotential of level `1` lies in one component of
  the complement of the graph of `Fib.piece`;
* `closure_piece`: a point of `K(f_c)` in the closure of `Sec'` is in the closure of `Fib.piece`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands graph)
open MLC.Prim (fill)

section
variable {g : ℂ → ℂ} {U' U : Set ℂ} {e : ℂ}

lemma QE.closed (h : QE g U' U e) (hg : Continuous g) {z : ℂ} (hz : z ∈ closure U')
    (hz' : g z ∈ U) : z ∈ U' :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := h2.exists_inv
  have key : ∀ z ∈ U', χ z ^ 2 = χ' (g z) := fun z hz =>
    by
    have := h3 _ (hm hz); rw [hr z hz] at this
    rw [this, hl' _ (sq_mem_ball (hm hz))]
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (mem_ball_zero_iff.1 (hm' hz'))
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have hO : IsOpen (U ∩ χ' ⁻¹' ball 0 ρ) :=
    hχ'.continuousOn.isOpen_inter_preimage (isOpen_unif h2) isOpen_ball
  have hzO : z ∈ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ) := ⟨hz', mem_ball_zero_iff.2 hρ⟩
  have h4 : z ∈ closure (U' ∩ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ)) :=
    by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro N hN
    obtain ⟨x, ⟨h5, h6⟩, h7⟩ := hz _ (inter_mem hN ((hO.preimage hg).mem_nhds hzO))
    exact ⟨x, h5, h7, h6⟩
  have hs : closedBall (0 : ℂ) √ρ ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [Real.sqrt_lt' one_pos]; simpa using hρ1)
  have h5 : IsCompact (ψ '' closedBall 0 √ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (h1.diff.continuousOn.mono hs)
  have h6 : U' ∩ g ⁻¹' (U ∩ χ' ⁻¹' ball 0 ρ) ⊆ ψ '' closedBall 0 √ρ :=
    by
    rintro x ⟨hx, -, hx'⟩
    refine ⟨χ x, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), hr x hx⟩
    rw [← norm_pow, key x hx]; exact (mem_ball_zero_iff.1 hx').le
  obtain ⟨t, ht, rfl⟩ := closure_minimal h6 h5.isClosed h4
  exact h1.image ▸ mem_image_of_mem _ (hs ht)

lemma QE.isOpen (h : QE g U' U e) : IsOpen U' := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -, -⟩ := h; exact isOpen_unif h1

/-- a connected set that `g` maps into `U` and that meets `U'` lies in `U'` -/
lemma QE.conn (h : QE g U' U e) (hg : Continuous g) {A : Set ℂ} (hA : IsPreconnected A)
    (hAU : MapsTo g A U) (hne : (A ∩ U').Nonempty) : A ⊆ U' :=
  hA.subset_of_closure_inter_subset h.isOpen hne fun _ hw => h.closed hg hw.1 (hAU hw.2)

lemma QE.crit (h : QE g U' U e) (hg : Differentiable ℂ g) {z : ℂ} (hz : z ∈ U')
    (hd : deriv g z = 0) : z = e :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
  have ht := hm hz
  set t := χ z with htz
  have hzt : ψ t = z := hr z hz
  have d1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have d2 : HasDerivAt (fun s => g (ψ s)) (deriv g z * deriv ψ t) t :=
    by
    have : HasDerivAt g (deriv g z) (ψ t) := by rw [hzt]; exact (hg z).hasDerivAt
    exact this.comp t d1
  have d3 : HasDerivAt (fun s => φ (s ^ 2)) (deriv φ (t ^ 2) * (2 * t)) t :=
    by
    have h6 : HasDerivAt (fun s : ℂ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact
      HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t
        (h2.diff.differentiableAt (isOpen_ball.mem_nhds (sq_mem_ball ht))).hasDerivAt h6
  have d4 :=
    (d2.congr_of_eventuallyEq (f₁ := fun s => φ (s ^ 2))
          (by
            filter_upwards [isOpen_ball.mem_nhds ht] with s hs using (h3 s hs).symm)).unique
      d3
  rw [hd, zero_mul] at d4
  have h7 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj (sq_mem_ball ht)
  have h8 : t = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 d4.symm).resolve_left h7)).resolve_left two_ne_zero
  rw [← hzt, h8, h1.zero]

end

end MLC.LitRen

namespace MLC.StarRot.Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
  {y y' α c : ℂ} {n : ℕ} {t t' : ℝ}
include X

/-- **The part of `Sec'` below level `1`.** Let `G` be a closed set that contains the
equipotential of level `1` and does not cut `Sec'` below it: `G` does not meet `Sec' ∩ {g < 1}`.
Then `Sec' ∩ {g < 1}` lies in the component of `Gᶜ` of the point of height `1/2` on the middle ray
of the first arc. -/
lemma below (hJ : Fib.Janiszewski) (C : Crit r K P n c y t t') (Q : Pull r K P n y y' α t t')
    (hK : ∀ w, w ∉ K → ∃ θ u, 0 < u ∧ w = r θ u) {G : Set ℂ} (hG : IsClosed G)
    (hG1 : ∀ w, g w = 1 → w ∈ G) (hd : ∀ w ∈ Sec' r n y y' t t', g w < 1 → w ∉ G)
        : Sec' r n y y' t t' ∩ {w | g w < 1} ⊆ connectedComponentIn Gᶜ (r (t + (t' - t)
        / 2 ^ (n + 1)) (1 / 2)) := by
  obtain ⟨n1, n2, n3, n4⟩ := num C
  set S := Sec' r n y y' t t'
  set s := t + (t' - t) / 2 ^ (n + 1)
  set Z := connectedComponentIn Gᶜ (r s (1 / 2))
  set I₁ := Ioo t (t + (t' - t) / 2 ^ n)
  set I₂ := Ioo (t' - (t' - t) / 2 ^ n) t'
  have hSo : IsOpen S := (((X.ry_closed C.land).union (X.ry_closed C.land')).union ((X.ry_closed
      Q.land).union (X.ry_closed Q.land'))).isOpen_compl.connectedComponentIn
  have hSc : IsPreconnected S := isPreconnected_connectedComponentIn
  have hZo : IsOpen Z := hG.isOpen_compl.connectedComponentIn
  have hsI : s ∈ I₁ := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hlo : IsOpen {w | g w < 1} := isOpen_lt X.gc continuous_const
  -- the open boxes over an arc
  let box : Set ℝ → Set ℝ → Set ℂ := fun I J => (fun q : ℝ × ℝ => r q.1 q.2) '' (I ×ˢ J)
  have bo : ∀ {I : Set ℝ}, IsOpen I → IsOpen (box I (Ioi 0)) := fun hI => X.opn _ (prod_mono
      (subset_univ _) Subset.rfl) (hI.prod isOpen_Ioi)
  have hbS₁ : ∀ θ ∈ I₁, ∀ u, 0 < u → r θ u ∈ S := fun θ hθ u hu => X.mem_sec' C Q hθ hu
  -- a point of the complement of `Z` in `S`, below level `1`, has a neighbourhood of such points
  have hBo : IsOpen (S ∩ {w | g w < 1} ∩ Zᶜ) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨⟨h1, h2⟩, h3⟩
    have h4 : w ∈ Gᶜ := hd w h1 h2
    refine mem_of_superset (inter_mem (inter_mem (hSo.mem_nhds h1) (hlo.mem_nhds h2))
        (hG.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn h4))) ?_
    rintro v ⟨h5, h6⟩
    refine ⟨h5, fun h7 => h3 ?_⟩
    have e1 := connectedComponentIn_eq h6
    have e2 := connectedComponentIn_eq h7
    change w ∈ connectedComponentIn Gᶜ (r s (1 / 2))
    rw [e2, ← e1]; exact mem_connectedComponentIn h4
  -- the lower boxes are connected in `Gᶜ`, if they are in `S`
  have low : ∀ {a b : ℝ}, (∀ θ ∈ Ioo a b, ∀ u, 0 < u → r θ u ∈ S) → (∃ θ ∈ Ioo a b,
      ∃ u ∈ Ioo (0 : ℝ) 1, r θ u ∈ Z) → box (Ioo a b) (Ioo 0 1) ⊆ Z := by
    rintro a b h1 ⟨θ, hθ, u, hu, h2⟩
    have h3 : IsPreconnected (box (Ioo a b) (Ioo 0 1)) := X.pre (isPreconnected_Ioo.prod
        isPreconnected_Ioo) (prod_mono (subset_univ _) fun x hx => hx.1)
    have h4 : box (Ioo a b) (Ioo 0 1) ⊆ Gᶜ := by
      rintro _ ⟨q, hq, rfl⟩
      exact hd _ (h1 _ hq.1 _ hq.2.1) (by rw [X.gr _ _ hq.2.1]; exact hq.2.2)
    change _ ⊆ connectedComponentIn Gᶜ (r s (1 / 2))
    rw [connectedComponentIn_eq h2]
    exact h3.subset_connectedComponentIn ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩ h4
  have hsZ : r s (1 / 2) ∈ Z := mem_connectedComponentIn (hd _ (hbS₁ s hsI _ (by norm_num))
      (by rw [X.gr _ _ (by norm_num)]; norm_num))
  have L₁ : box I₁ (Ioo 0 1) ⊆ Z := low hbS₁ ⟨s, hsI, 1 / 2, ⟨by norm_num, by norm_num⟩, hsZ⟩
  -- the points of height `≥ 1`
  have hhigh : ∀ w ∈ S, 1 ≤ g w → w ∈ box I₁ (Ioi 0) ∨ w ∈ box I₂ (Ioi 0) := fun w hw h1 => by
    obtain ⟨θ, u, hu, rfl⟩ := hK w fun h => by rw [X.gK w h] at h1; linarith
    obtain ⟨k, hk⟩ := X.angle_sec' hJ C Q hu hw
    rcases hk with hk | hk
    · exact Or.inl ⟨(θ + k, u), ⟨hk, hu⟩, X.add θ k hu⟩
    · exact Or.inr ⟨(θ + k, u), ⟨hk, hu⟩, X.add θ k hu⟩
  have hZS : r s (1 / 2) ∈ S := hbS₁ s hsI _ (by norm_num)
  -- the points of a box, below level `1`
  have lowpt : ∀ {I : Set ℝ} {w : ℂ}, w ∈ box I (Ioi 0) → g w < 1 → w ∈ box I (Ioo 0 1) := by
    rintro I _ ⟨q, hq, rfl⟩ h1
    rw [X.gr _ _ hq.2] at h1
    exact ⟨q, ⟨hq.1, hq.2, h1⟩, rfl⟩
  -- the boxes do not meet
  have hdisj : ∀ w, w ∈ box I₁ (Ioi 0) → w ∉ box I₂ (Ioi 0) := by
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ hq'.2 hq.2).1 he
    have a1 := hq.1.1; have a2 := hq.1.2; have b1 := hq'.1.1; have b2 := hq'.1.2
    have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
    have c1 : (-1 : ℝ) < k := by linarith
    have c2 : (k : ℝ) < 0 := by linarith
    have : (-1 : ℤ) < k := by exact_mod_cast c1
    have : k < (0 : ℤ) := by exact_mod_cast c2
    omega
  -- a point of `S` in the second arc
  have hbS₂ : (∃ w ∈ S, w ∈ box I₂ (Ioi 0)) → ∀ θ ∈ I₂, ∀ u, 0 < u → r θ u ∈ S := by
    rintro ⟨w, hw, q, hq, rfl⟩ θ hθ u hu
    have h1 : IsPreconnected (box I₂ (Ioi 0)) := X.box_conn _ _
    refine comp_sub (X.mid_mem C Q) h1 ?_ (mem_image_of_mem _ hq) hw ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩
    rintro _ ⟨q', hq', rfl⟩ h2
    have a1 := hq'.1.1; have a2 := hq'.1.2
    have p1 := C.pos; have p2 := C.lt; have p3 := C.lt_one
    have key : ∀ x : ℝ, -1 < x - q'.1 → x - q'.1 < 1 → x ≠ q'.1 → ∀ k : ℤ, x ≠ q'.1 + k :=
        fun x h3 h4 h5 k hk => by
      have c1 : (-1 : ℝ) < k := by linarith
      have c2 : (k : ℝ) < 1 := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast c1
      have : k < (1 : ℤ) := by exact_mod_cast c2
      obtain rfl : k = 0 := by omega
      exact h5 (by simpa using hk)
    rcases h2 with (h2 | h2) | h2 | h2
    · obtain ⟨k, hk⟩ := X.ray_mem_ry C.mem hq'.2 h2; exact key _ (by linarith) (by linarith)
        (by linarith) k hk
    · obtain ⟨k, hk⟩ := X.ray_mem_ry C.mem hq'.2 h2; exact key _ (by linarith) (by linarith)
        (by linarith) k hk
    · obtain ⟨k, hk⟩ := X.ray_mem_ry Q.mem' hq'.2 h2; exact key _ (by linarith) (by linarith)
        (by linarith) k hk
    · obtain ⟨k, hk⟩ := X.ray_mem_ry Q.mem' hq'.2 h2; exact key _ (by linarith) (by linarith)
        (by linarith) k hk
  by_cases h2 : ∃ θ ∈ I₂, ∃ u ∈ Ioo (0 : ℝ) 1, r θ u ∈ Z
  · -- the second box is joined to `Z`
    have hcov : S ⊆ (S ∩ Z ∪ box I₁ (Ioi 0) ∪ box I₂ (Ioi 0)) ∪ (S ∩ {w | g w < 1} ∩ Zᶜ) :=
        fun w hw => by
      by_cases h1 : g w < 1
      · by_cases h3 : w ∈ Z
        · exact Or.inl (Or.inl (Or.inl ⟨hw, h3⟩))
        · exact Or.inr ⟨⟨hw, h1⟩, h3⟩
      · rcases hhigh w hw (not_lt.1 h1) with h3 | h3
        · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inl (Or.inr h3)
    have hsub := (isPreconnected_iff_subset_of_disjoint.1 hSc) _ _ (((hSo.inter hZo).union (bo
        isOpen_Ioo)).union (bo isOpen_Ioo)) hBo hcov (by
      rw [eq_empty_iff_forall_notMem]
      rintro w ⟨hw, ((h3 | h3) | h3), h4⟩
      · exact h4.2 h3.2
      · exact h4.2 (L₁ (lowpt h3 h4.1.2))
      · exact h4.2 (low (hbS₂ ⟨w, hw, h3⟩) h2 (lowpt h3 h4.1.2)))
    rcases hsub with h3 | h3
    · rintro w ⟨hw, h4⟩
      by_contra h5
      rcases h3 hw with (h6 | h6) | h6
      · exact h5 h6.2
      · exact h5 (L₁ (lowpt h6 h4))
      · exact h5 (low (hbS₂ ⟨w, hw, h6⟩) h2 (lowpt h6 h4))
    · exact absurd hsZ (h3 hZS).2
  · push Not at h2
    have hcov : S ⊆ (S ∩ Z ∪ box I₁ (Ioi 0)) ∪ (S ∩ {w | g w < 1} ∩ Zᶜ ∪ box I₂ (Ioi 0)) :=
        fun w hw => by
      by_cases h1 : g w < 1
      · by_cases h3 : w ∈ Z
        · exact Or.inl (Or.inl ⟨hw, h3⟩)
        · exact Or.inr (Or.inl ⟨⟨hw, h1⟩, h3⟩)
      · rcases hhigh w hw (not_lt.1 h1) with h3 | h3
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (Or.inr h3)
    -- a point of `Z ∩ S` in the second box: then its lower part meets `Z`
    have hZl : Z ⊆ {w | g w < 1} := by
      have h3 : IsPreconnected (g '' Z) := isPreconnected_connectedComponentIn.image _
          X.gc.continuousOn
      intro w hw
      change g w < 1
      by_contra! h4
      have h5 : g (r s (1 / 2)) ≤ 1 := by rw [X.gr _ _ (by norm_num)]; norm_num
      obtain ⟨v, hv, hv'⟩ := h3.ordConnected.out ⟨_, hsZ, rfl⟩ ⟨w, hw, rfl⟩ (show (1 : ℝ)
          ∈ Icc _ _ from ⟨h5, h4⟩)
      exact connectedComponentIn_subset _ _ hv (hG1 v hv')
    have hZ2 : ∀ w ∈ S, w ∈ Z → w ∉ box I₂ (Ioi 0) := fun w _ hw h3 => by
      obtain ⟨q, hq, rfl⟩ := lowpt h3 (hZl hw)
      exact h2 _ hq.1 _ hq.2 hw
    have hsub := (isPreconnected_iff_subset_of_disjoint.1 hSc) _ _ ((hSo.inter hZo).union (bo
        isOpen_Ioo)) (hBo.union (bo isOpen_Ioo)) hcov (by
      rw [eq_empty_iff_forall_notMem]
      rintro w ⟨hw, (h3 | h3), (h4 | h4)⟩
      · exact h4.2 h3.2
      · exact hZ2 w hw h3.2 h4
      · exact h4.2 (L₁ (lowpt h3 h4.1.2))
      · exact hdisj w h3 h4)
    rcases hsub with h3 | h3
    · rintro w ⟨hw, h4⟩
      rcases h3 hw with h6 | h6
      · exact h6.2
      · exact L₁ (lowpt h6 h4)
    · rcases h3 hZS with h4 | h4
      · exact absurd hsZ h4.2
      · exact absurd h4 (hdisj _ ⟨(s, 1 / 2), ⟨hsI, by change (0 : ℝ) < 1/2; norm_num⟩, rfl⟩)

end MLC.StarRot.Dyn

namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands graph)
open MLC.Prim (fill)
variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {n : ℕ} {y y' α : ℂ} {t t' : ℝ}

/--
**The closures of `Sec'` and of `Fib.piece` have the same points in `K(f_c)`** (one inclusion).
-/
theorem Hyps.closure_piece (H : Hyps Φ Y R) (hc : c ∈ M)
    (C : Crit (R c) (fill c) (f c) n c y t t') (Q : Pull (R c) (fill c) (f c) n y y' α t t')
    {x : ℂ} (hx : x ∈ fill c) (h : x ∈ closure (Sec' (R c) n y y' t t')) :
    x ∈ closure (piece R (four n t t') (mid n t t') c) :=
  by
  have X := H.dyn hc
  set E :=
    ry (R c) y t ∪ ry (R c) y t' ∪
      (ry (R c) y' (t + (t' - t) / 2 ^ n) ∪ ry (R c) y' (t' - (t' - t) / 2 ^ n))
  have hE : IsClosed E :=
    ((X.ry_closed C.land).union (X.ry_closed C.land')).union
      ((X.ry_closed Q.land).union (X.ry_closed Q.land'))
  have hsurj : ∀ w, w ∉ fill c → ∃ θ u, 0 < u ∧ w = R c θ u := fun w hw =>
    by
    obtain ⟨θ, h1⟩ := ray_surj H.boe H.eq hc hw
    exact
      ⟨θ, _, Gr_pos hw, h1⟩
        -- the graph
  have hg :
    graph R (four n t t') c = {w | FinOrb.Gr c w = 1} ∪ (E ∩ {w | FinOrb.Gr c w ≤ 1}) :=
    by
    have key :
      ∀ {θ : ℝ} {b : ℂ},
        b ∈ fill c →
          Lands R c θ b →
            ∀ w,
              ((∃ u, 0 < u ∧ u ≤ 1 ∧ w = R c θ u) ∨ Lands R c θ w) ↔
                w ∈ ry (R c) b θ ∧ FinOrb.Gr c w ≤ 1 :=
      by
      intro θ b hb hl w
      constructor
      · rintro (⟨u, hu, hu1, rfl⟩ | h1)
        · exact ⟨Or.inr ⟨u, hu, rfl⟩, by rw [X.gr _ _ hu]; exact hu1⟩
        · obtain rfl : w = b := tendsto_nhds_unique h1 hl
          exact ⟨Or.inl rfl, by rw [X.gK _ hb]; exact zero_le_one⟩
      · rintro ⟨h1 | ⟨u, hu, rfl⟩, h2⟩
        · obtain rfl : w = b := h1
          exact Or.inr hl
        · rw [X.gr _ _ hu] at h2; exact Or.inl ⟨u, hu, h2, rfl⟩
    ext w
    simp only [graph, four, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, mem_union, mem_inter_iff, mem_ofPred_eq, E]
    rw [key C.mem C.land, key C.mem C.land', key Q.mem' Q.land, key Q.mem' Q.land']
    have h1 : (∃ θ, w = R c θ 1) ↔ FinOrb.Gr c w = 1 :=
      by
      constructor
      · rintro ⟨θ, rfl⟩; exact X.gr _ _ one_pos
      · intro h2
        obtain ⟨θ, u, hu, rfl⟩ :=
          hsurj w fun h3 => by rw [X.gK w h3] at h2; exact zero_ne_one h2
        rw [X.gr _ _ hu] at h2; exact ⟨θ, by rw [h2]⟩
    rw [h1]; tauto
  have hcl : IsClosed (graph R (four n t t') c) := by
    rw [hg]; exact
      (isClosed_eq X.gc continuous_const).union
        (hE.inter (isClosed_le X.gc continuous_const))
  have h1 :=
    X.below H.jan C Q hsurj hcl (fun w hw => by rw [hg]; exact Or.inl hw) fun w hw h2 h3 =>
      by
      rw [hg] at h3
      rcases h3 with h3 | h3
      · exact absurd h3 h2.ne
      · exact connectedComponentIn_subset _ _ hw h3.1
  rw [mem_closure_iff_nhds] at h ⊢
  intro N hN
  have h2 : {w | FinOrb.Gr c w < 1} ∈ 𝓝 x :=
    (isOpen_lt X.gc continuous_const).mem_nhds
      (by change FinOrb.Gr c x < 1; rw [X.gK x hx]; exact one_pos)
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := h _ (inter_mem hN h2)
  exact ⟨w, h3, h1 ⟨h5, h4⟩⟩

end MLC.LitRen
