/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LtA
public import LeanPool.MandelbrotLocalConnectivity.QchA

/-! # Location and simplicity of the zeros along the curve of returns

Paper proof: `notes-review/Lyubich99-plan.md`, P11.
* `adm_near`: near a parameter with an admissible pair, the quadratic-like restrictions of the
  returns to a small disk come from admissible pairs;
* `near_pt`: so near `τ'(y₀)` a return of class `y` belongs to `τ'(y)`, for the given copy `τ'`;
* `simple_zero`: if `R_c + φ(c) e` has, for all `c` near `c₁`, the class of a center, and `φ(c₁) =
  0`, then `φ'(c₁) ≠ 0`. -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Ly
open MLC.HC

/--
**Admissible pairs are stable**: `S → Q` is a quadratic-like restriction of the rescaled return at
`c` near `x`, inside a disk that is relatively compact in the source at `x`
-/
lemma adm_near {p : ℕ} (hp : 1 ≤ p) {x : ℂ} {E V B : Set ℂ} (H : Adm p x E V)
    (hA : A p x ≠ 0) (hB : Bornology.IsBounded B) (hBE : closure B ⊆ pre (A p x)⁻¹ E) :
    ∀ᶠ c in 𝓝 x,
      ∀ S Q : Set ℂ,
        S ⊆ B →
          Q ⊆ B →
            QL (Ret p c) S Q →
              0 ∈ Kf (Ret p c) S → Adm p c (pre (A p c) S) (pre (A p c) Q) :=
  by
  have hC : IsCompact (closure B) := hB.isCompact_closure
  have hE : ∀ z ∈ closure B, z / A p x ∈ E := fun z hz => by
    rw [div_eq_inv_mul]
    exact hBE hz
  have hEV := H.ql.subset
  have im : ∀ i < p, ∀ u ∈ E, (f x)^[i] u ∈ ball (0 : ℂ) 8 := fun i hi u hu =>
    by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact H.sub (hEV hu)
    · exact H.im i (Finset.mem_Ico.2 ⟨h0, hi⟩) (mem_image_of_mem _ hu)
  have dj' : ∀ i < p, ∀ j < p, i < j → ∀ u ∈ E, ∀ v ∈ E, (f x)^[i] u ≠ (f x)^[j] v :=
    fun i hi j hj hij u hu v hv e =>
    by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact
        Set.disjoint_left.1 (H.disjV j (Finset.mem_Ico.2 ⟨by omega, hj⟩))
          (mem_image_of_mem _ hv) (by rw [← e]; exact hEV hu)
    · exact
        Set.disjoint_left.1
          (H.disj i (Finset.mem_Ico.2 ⟨h0, hi⟩) j (Finset.mem_Ico.2 ⟨by omega, hj⟩) hij.ne)
          (mem_image_of_mem _ hu) (by rw [e]; exact mem_image_of_mem _ hv)
  have dj : ∀ i < p, ∀ j < p, i ≠ j → ∀ u ∈ E, ∀ v ∈ E, (f x)^[i] u ≠ (f x)^[j] v :=
    fun i hi j hj hij u hu v hv =>
    by
    rcases lt_or_gt_of_ne hij with h | h
    · exact dj' i hi j hj h u hu v hv
    · exact (dj' j hj i hi h v hv u hu).symm
  have e1 :
    ∀ᶠ c in 𝓝 x,
      ∀ z ∈ closure B, ∀ i ∈ Finset.range p, (f c)^[i] (z / A p c) ∈ ball (0 : ℂ) 8 :=
    hC.eventually_forall_of_forall_eventually fun z hz =>
      (Filter.eventually_all_finset _).2 fun i hi =>
        (cont_div i hA z).eventually_mem
          (isOpen_ball.mem_nhds (im i (Finset.mem_range.1 hi) _ (hE z hz)))
  have e2 :
    ∀ᶠ c in 𝓝 x,
      ∀ z ∈ closure B ×ˢ closure B,
        ∀ i ∈ Finset.range p,
          ∀ j ∈ Finset.range p, i ≠ j → (f c)^[i] (z.1 / A p c) ≠ (f c)^[j] (z.2 / A p c) :=
    (hC.prod hC).eventually_forall_of_forall_eventually fun z hz =>
      (Filter.eventually_all_finset _).2 fun i hi =>
        (Filter.eventually_all_finset _).2 fun j hj =>
          by
          by_cases hij : i = j
          · exact Eventually.of_forall fun _ h => absurd hij h
          have c1 :
            ContinuousAt (fun q : ℂ × ℂ × ℂ => (f q.1)^[i] (q.2.1 / A p q.1)) (x, z) :=
            ContinuousAt.comp (g := fun q : ℂ × ℂ => (f q.1)^[i] (q.2 / A p q.1)) (f :=
              fun q : ℂ × ℂ × ℂ => (q.1, q.2.1)) (cont_div i hA z.1) (by fun_prop)
          have c2 :
            ContinuousAt (fun q : ℂ × ℂ × ℂ => (f q.1)^[j] (q.2.2 / A p q.1)) (x, z) :=
            ContinuousAt.comp (g := fun q : ℂ × ℂ => (f q.1)^[j] (q.2 / A p q.1)) (f :=
              fun q : ℂ × ℂ × ℂ => (q.1, q.2.2)) (cont_div j hA z.2) (by fun_prop)
          refine
            ((c1.prodMk c2).eventually_mem
                  (isClosed_diagonal.isOpen_compl.mem_nhds ?_)).mono
              fun q hq _ => hq
          exact
            dj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij _ (hE _ hz.1) _
              (hE _ hz.2)
  filter_upwards [e1, e2, (continuous_A p).continuousAt.eventually_ne hA] with c k1 k2 hAc S
    Q hS hQ hq h0
  have hfp : sc (A p c) (Ret p c) = (f c)^[p] :=
    by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hAc, inv_mul_cancel_left₀ hAc]
  have hdiv : ∀ {z : ℂ}, A p c * z / A p c = z := fun {z} => mul_div_cancel_left₀ z hAc
  have m1 : ∀ i < p, ∀ u, A p c * u ∈ B → (f c)^[i] u ∈ ball (0 : ℂ) 8 := fun i hi u hu =>
    by have := k1 _ (subset_closure hu) i (Finset.mem_range.2 hi); rwa [hdiv] at this
  have m2 :
    ∀ i < p,
      ∀ j < p,
        i ≠ j → ∀ u, A p c * u ∈ B → ∀ v, A p c * v ∈ B → (f c)^[i] u ≠ (f c)^[j] v :=
    fun i hi j hj hij u hu v hv =>
    by
    have :=
      k2 (_, _) ⟨subset_closure hu, subset_closure hv⟩ i (Finset.mem_range.2 hi) j
        (Finset.mem_range.2 hj) hij
    simp only [hdiv] at this; exact this
  refine
    ⟨by have := hq.sc hAc; rwa [hfp] at this, fun z hz => m1 0 (by omega) z (hQ hz), ?_,
      fun i hi j hj hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change A p c * (f c)^[p] 0 ∈ S
    have := h0 1
    rwa [Function.iterate_one, Ret_apply, zero_div] at this
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact
      m2 i (Finset.mem_Ico.1 hi).2 j (Finset.mem_Ico.1 hj).2 hij u (hS hu) v (hS hv) e.symm
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hv
    have h1 := Finset.mem_Ico.1 hi
    exact m2 i h1.2 0 (by omega) (by omega) u (hS hu) _ (hQ hv) rfl
  · rintro _ ⟨u, hu, rfl⟩
    exact m1 i (Finset.mem_Ico.1 hi).2 u (hS hu)

variable {T : TuningData}

/-- **near `τ'(y₀)` a return of class `y` belongs to `τ'(y)`** -/
lemma near_pt (hR : RenormCopy T) (hF : ∀ n, {i : T.P | T.period i = n}.Finite)
    {w : List T.P} {i : T.P} (hp : 3 ≤ per T w i) {y₀ : M} {E V : Set ℂ}
    (H : Adm (per T w i) (pt T w i y₀) E V) (hA : A (per T w i) (pt T w i y₀) ≠ 0)
    {U Q : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUE : closure U ⊆ pre (A (per T w i) (pt T w i y₀))⁻¹ E) (hQ : closure Q ⊆ U)
    {g ψ φ : ℂ → ℂ} {R : ℝ} (C : Collar g ψ φ R Q)
    (he : EqOn (fn (HC.hR (per T w i) U (pt T w i y₀))) g U) :
    ∀ᶠ c in 𝓝 (pt T w i y₀),
      ∀ y : M,
        Cls y (fn (HC.hR (per T w i) U c)) (cs (fn (HC.hR (per T w i) U c)) U Q) →
          c = pt T w i y :=
  by
  have hp1 : 1 ≤ per T w i := by omega
  filter_upwards [adm_near hp1 H hA hUb hUE, near_word hF w i y₀,
    (continuous_A _).continuousAt.eventually_ne hA,
    (hR_diff _ U hA).continuousAt.tendsto.eventually (C.continued hU hQ he one_lt_two)] with
    c k1 k2 hAc k3 y hy
  have hSU : cs (fn (HC.hR (per T w i) U c)) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have e :
    EqOn (fn (HC.hR (per T w i) U c)) (Ret (per T w i) c)
      (cs (fn (HC.hR (per T w i) U c)) U Q) :=
    fun z hz => fn_hR hp1 hUb hAc (subset_closure (hSU hz))
  have hq := k3.1.congr e
  have hcl : Cls y (Ret (per T w i) c) (cs (fn (HC.hR (per T w i) U c)) U Q) :=
    hy.transfer (Kf_congr e).symm k3.1.isOpen Kf_subset e
  have hadm := k1 _ _ hSU (subset_closure.trans hQ) hq hcl.1
  have hfp : sc (A (per T w i) c) (Ret (per T w i) c) = (f c)^[per T w i] :=
    by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hAc, inv_mul_cancel_left₀ hAc]
  have hcl' := hcl.sc hAc
  rw [hfp] at hcl'
  obtain ⟨w', i', -, h1, h2⟩ := hR _ c _ _ y hp hadm hcl'
  exact k2 w' i' y h1 h2

/-- the critical orbit of the return -/
lemma Ret_iter {p : ℕ} {c : ℂ} (hA : A p c ≠ 0) (n : ℕ) :
    (Ret p c)^[n] 0 = A p c * (f c)^[p * n] 0 := by
  rw [Ret, sc_iterate (inv_ne_zero hA), inv_inv, mul_zero, Function.iterate_mul]

lemma Ret_diff {p : ℕ} {c : ℂ} (hA : A p c ≠ 0) (z : ℂ) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => Ret p q.1 q.2) (c, z) :=
  by
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => A p q.1) (c, z) :=
    DifferentiableAt.comp (g := A p) (f := Prod.fst) (c, z) (A_diff p c)
      differentiableAt_fst
  have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ => (q.1, q.2 / A p q.1)) (c, z) :=
    by
    simp only [div_eq_mul_inv]
    have h4 : DifferentiableAt ℂ (fun q : ℂ × ℂ => (A p q.1)⁻¹) (c, z) :=
      DifferentiableAt.comp (g := fun a : ℂ => a⁻¹) (f := fun q : ℂ × ℂ => A p q.1) (c, z)
        (differentiableAt_inv hA) h1
    exact differentiableAt_fst.prodMk (differentiableAt_snd.mul h4)
  have h5 : Differentiable ℂ fun q : ℂ × ℂ => (f q.1)^[p] q.2 :=
    (contDiff_iterate p).differentiable (by simp)
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => (f q.1)^[p] (q.2 / A p q.1)) (c, z) :=
    DifferentiableAt.comp (g := fun q : ℂ × ℂ => (f q.1)^[p] q.2) (f := fun q : ℂ × ℂ =>
      (q.1, q.2 / A p q.1)) (c, z) (h5 _) h3
  simp only [Ret_apply]
  exact h1.mul h2

/-- **the zeros are simple**, by Gleason's lemma -/
lemma simple_zero {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {y c₁ : ℂ} (hy : (f y)^[n] 0 = 0)
    (hA : A p c₁ ≠ 0) {U Q : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {e : Tan U} {φ : ℂ → ℂ} (hφ : DifferentiableAt ℂ φ c₁) (h0 : φ c₁ = 0)
    (hq : ∀ᶠ c in 𝓝 c₁, QL (fn (hR p U c + φ c • e)) (cs (fn (hR p U c + φ c • e)) U Q) Q)
    (hc :
      ∀ᶠ c in 𝓝 c₁, Cls y (fn (hR p U c + φ c • e)) (cs (fn (hR p U c + φ c • e)) U Q)) :
    deriv φ c₁ ≠ 0 := fun hd =>
  by
  have h1 : HasDerivAt φ 0 c₁ := hd ▸ hφ.hasDerivAt
  have hfn :
    ∀ {c},
      A p c ≠ 0 →
        EqOn (fn (hR p U c + φ c • e)) (fun z => Ret p c z + φ c * (fn e z - z ^ 2)) U :=
    fun {c} hAc z hz => by
    have hz' := subset_closure hz
    have a1 :
      (hR p U c + φ c • e).val ⟨z, hz'⟩ = (hR p U c).val ⟨z, hz'⟩ + φ c * e.val ⟨z, hz'⟩ := rfl
    have a2 := fn_hR hp hUb hAc hz'
    rw [fn_of _ hz'] at a2
    simp only
    rw [fn_of _ hz', a1, fn_of e hz', ← a2]; ring
  have hit :
    ∀ᶠ c in 𝓝 c₁,
      ∀ k,
        (fun z => Ret p c z + φ c * (fn e z - z ^ 2))^[k] 0 =
            (fn (hR p U c + φ c • e))^[k] 0 ∧
          (fn (hR p U c + φ c • e))^[k] 0 ∈ U :=
    by
    filter_upwards [hc, (continuous_A p).continuousAt.eventually_ne hA] with c h2 h3 k
    have h4 : EqOn (fn (hR p U c + φ c • e)) _ (cs (fn (hR p U c + φ c • e)) U Q) :=
      (hfn h3).mono fun z hz => (cs_subset _ _ _ hz).1
    exact ⟨Kf_iterate_congr h4 h2.1 k, (cs_subset _ _ _ (h2.1 k)).1⟩
  have hR0 : ∀ k, (Ret p c₁)^[k] 0 ∈ U := fun k =>
    by
    have := hit.self_of_nhds k
    rw [← this.1] at this
    simpa only [h0, zero_mul, add_zero] using this.2
  obtain ⟨e1, d, d1, d2⟩ :=
    orb (R := Ret p) (e := fun z => fn e z - z ^ 2) h0 h1 (fun k => Ret_diff hA _)
      (fun k => ((fn_diff e).1.differentiableAt (hU.mem_nhds (hR0 k))).sub (by fun_prop)) n
  have hz : ∀ᶠ c in 𝓝 c₁, (fun z => Ret p c z + φ c * (fn e z - z ^ 2))^[n] 0 = 0 :=
    by
    filter_upwards [hq, hc, hit] with c a1 a2 a3
    rw [(a3 n).1]; exact iter_zero a1 a2 hy
  have hd0 : d = 0 := d1.unique ((hasDerivAt_const c₁ (0 : ℂ)).congr_of_eventuallyEq hz)
  subst hd0
  have hb0 : (Ret p c₁)^[n] 0 = 0 := by rw [← e1]; exact hz.self_of_nhds
  obtain ⟨m, hm⟩ : ∃ m, p * n = m + 1 := ⟨p * n - 1, by have := Nat.mul_pos hp hn; omega⟩
  have hf0 : (f c₁)^[m + 1] 0 = 0 := by
    rw [Ret_iter hA, hm] at hb0; exact (mul_eq_zero.1 hb0).resolve_left hA
  have h5 :
    HasDerivAt (fun c => (f c)^[m + 1] 0)
      (Polynomial.aeval c₁ (Polynomial.derivative (LitRen.Zz (m + 1)))) c₁ :=
    by
    have := Polynomial.hasDerivAt_aeval (LitRen.Zz (m + 1)) c₁
    simpa only [LitRen.Zz_eval] using this
  have h6 :=
    ((A_diff p c₁).hasDerivAt.mul h5).congr_of_eventuallyEq (f₁ := fun c => (Ret p c)^[n] 0)
      (((continuous_A p).continuousAt.eventually_ne hA).mono fun c hc => by
        simp only [Pi.mul_apply]; rw [Ret_iter hc, hm])
  have h7 := h6.unique d2
  rw [hf0, mul_zero, zero_add] at h7
  exact (mul_ne_zero hA (Qch.gleason m hf0)) h7

end MLC.Ly
