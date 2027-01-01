/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf
public import LeanPool.MandelbrotLocalConnectivity.LoopNil

/-!
# Transversality in the slices, from [Lyu99, Theorem 4.11 and Lemma 5.3]
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics

namespace MLC.PrimCopy
open MLC.Prim MLC.HC

/-- a holomorphic curve near the parameter `0` -/
def Hol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : ℂ → E) : Prop :=
  ∀ᶠ l in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ l

/--
**Implicit function theorem for one equation**: a vector in the kernel of `dΨ` is the velocity of
a holomorphic curve in `{Ψ = 0}`.
-/
lemma curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ψ : E → ℂ} {h u v : E}
    (hΨ : AnalyticAt ℂ Ψ h) (h0 : Ψ h = 0) (hu : fderiv ℂ Ψ h u = 0)
    (hv : fderiv ℂ Ψ h v ≠ 0) :
    ∃ η : ℂ → E, Hol η ∧ η 0 = h ∧ HasDerivAt η u 0 ∧ ∀ᶠ l in 𝓝 (0 : ℂ), Ψ (η l) = 0 :=
  by
  obtain ⟨L, hLa⟩ : ∃ L : ℂ × ℂ →L[ℂ] E, ∀ q, L q = q.1 • u + q.2 • v :=
    ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight u +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v,
      fun q => by simp⟩
  have e0 : h + L (0, 0) = h := by rw [hLa]; simp
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ → ℂ, ∀ q, G q = Ψ (h + L q) := ⟨_, fun _ => rfl⟩
  have hG' : G = Ψ ∘ fun q => h + L q := funext hG
  have hin : HasFDerivAt (fun q => h + L q) L (0, 0) := L.hasFDerivAt.const_add h
  have hinc : ContDiffAt ℂ 1 (fun q => h + L q) (0, 0) :=
    contDiffAt_const.add L.contDiff.contDiffAt
  have hGc : ContDiffAt ℂ 1 G (0, 0) := by
    rw [hG']
    refine ContDiffAt.comp (0, 0) ?_ hinc
    rw [e0]; exact hΨ.contDiffAt
  have hGd : fderiv ℂ G (0, 0) = (fderiv ℂ Ψ h).comp L :=
    by
    rw [hG']
    refine HasFDerivAt.fderiv (HasFDerivAt.comp (0, 0) ?_ hin)
    rw [e0]; exact hΨ.differentiableAt.hasFDerivAt
  have hinv : (fderiv ℂ G (0, 0) ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hv), ?_⟩
    ext
    simp [hGd, hLa]
  have h1 := hGc.implicitFunction_apply_self one_ne_zero hinv
  have h2 := hGc.eventually_apply_implicitFunction one_ne_zero hinv
  have h3 := hGc.contDiffAt_implicitFunction one_ne_zero hinv
  generalize hGc.implicitFunction one_ne_zero hinv = s at h1 h2 h3
  simp only at h1 h2 h3
  have hs : ∀ᶠ l in 𝓝 (0 : ℂ), DifferentiableAt ℂ s l :=
    (h3.eventually (by simp)).mono fun l hl => hl.differentiableAt one_ne_zero
  have hs0 := hs.self_of_nhds.hasDerivAt
  have hd :
    ∀ {l s'}, HasDerivAt s s' l → HasDerivAt (fun l => h + L (l, s l)) (u + s' • v) l :=
    fun {l s'} hl =>
    by
    have := (((hasDerivAt_id l).smul_const u).add (hl.smul_const v)).const_add h
    simp only [one_smul] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [hLa])
  have hz : ∀ᶠ l in 𝓝 (0 : ℂ), Ψ (h + L (l, s l)) = 0 :=
    h2.mono fun l hl => by rw [← hG, hl, hG, e0, h0]
  have hs' : deriv s 0 = 0 :=
    by
    have h4 : HasFDerivAt Ψ (fderiv ℂ Ψ h) (h + L (0, s 0)) := by rw [h1, e0]; exact
        hΨ.differentiableAt.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℂ) (hd hs0)
    have h6 : HasDerivAt (fun l => Ψ (h + L (l, s l))) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hz
    have h7 := h5.unique h6
    rw [map_add, hu, map_smul, zero_add, smul_eq_mul] at h7
    exact (mul_eq_zero.1 h7).resolve_right hv
  refine
    ⟨fun l => h + L (l, s l), hs.mono fun l hl => (hd hl.hasDerivAt).differentiableAt, by
      change h + L (0, s 0) = h; rw [h1]; exact e0, ?_, hz⟩
  have := hd hs0
  rwa [hs', zero_smul, add_zero] at this

/-- restriction to a smaller disk, as a continuous linear map of the slices -/
lemma exists_res {U U' : Set ℂ} (hU : U' ⊆ U) :
    ∃ r : Tan U →L[ℂ] Tan U', ∀ h, ∀ z ∈ closure U', fn (r h) z = fn h z :=
  by
  have hcl := closure_mono hU
  let ι : C(closure U', closure U) := ⟨fun z => ⟨z, hcl z.property⟩, by fun_prop⟩
  let r₀ : Tan U →ₗ[ℂ] Tan U' :=
    { toFun := fun h =>
        ⟨h.val.compContinuous ι, by
          obtain ⟨F, h1, h2, h3⟩ := h.property
          exact ⟨F, h1.mono hU, fun z => h2 _, h3⟩⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have ha : ∀ h, ∀ z ∈ closure U', fn (r₀ h) z = fn h z := fun h z hz => by
    rw [fn_of _ hz, fn_of h (hcl hz)]; rfl
  refine ⟨r₀.mkContinuous 1 fun h => ?_, ha⟩
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg h)).2 fun z => ?_
  exact h.val.norm_coe_le_norm (ι z)

/-! ## The quadratic map as a quadratic-like map -/

section
variable {x : ℂ}

lemma norm_two (hx : x ∈ M) : ‖x‖ ≤ 2 := by
  have := mem_M_iff.1 hx 1
  simpa [f] using this

lemma f_ql (hx : ‖x‖ ≤ 2) : QL (f x) (ball 0 8) (ball x 64) :=
  by
  have hb : ∀ {r : ℝ} (a : ℂ), 0 < r → Unif (fun t => a + r * t) (ball a r) a :=
    fun {r} a hr =>
    by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine
      ⟨by fun_prop, fun s _ t _ h => mul_left_cancel₀ hr' (add_left_cancel h), ?_, by simp⟩
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      nlinarith
    · intro hz
      rw [mem_ball_iff_norm] at hz
      refine ⟨(z - a) / r, ?_, by simp only [mul_div_cancel₀ _ hr']; ring⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_lt_one hr];
      exact hz
  have hcl : closure (ball (0 : ℂ) 8) = closedBall 0 8 := closure_ball _ (by norm_num)
  refine
    ⟨⟨fun t => 0 + ((8 : ℝ) : ℂ) * t, fun t => x + ((64 : ℝ) : ℂ) * t, hb 0 (by norm_num),
        ?_, fun t _ => ?_⟩,
      by rw [hcl]; exact isCompact_closedBall _ _, ?_⟩
  · have := hb x (r := 64) (by norm_num)
    rwa [show f x 0 = x by simp [f]]
  · simp only [f]; push_cast; ring
  · rw [hcl]
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_iff_norm]
    linarith [norm_sub_le z x]

lemma f_nrm : Nrm (f x) := (isBigO_zero _ _).congr_left fun z => by simp only [f]; ring

lemma f_Kf (hx : ‖x‖ ≤ 2) : Kf (f x) (ball 0 8) = FJ x := by
  ext z
  constructor
  · intro h
    change Bornology.IsBounded (range fun n : ℕ => (f x)^[n] z)
    refine isBounded_iff_forall_norm_le.2 ⟨8, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (mem_ball_zero_iff.1 (h n)).le
  · intro h n
    rw [mem_ball_zero_iff]
    by_contra hn
    push Not at hn
    have h : Bornology.IsBounded (range fun n : ℕ => (f x)^[n] z) := h
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
    have h1 := escape (c := x) (r := 2) one_le_two (hx.trans (by linarith)) (by linarith) k
    have h2 := hC _ ⟨k + n, rfl⟩
    simp only [Function.iterate_add_apply] at h2
    nlinarith [pow_pos (two_pos (α := ℝ)) k]

/-- `f_x` has class `x` -/
lemma f_cls (hx : x ∈ M) (hK : IsConnected (FJ x)) : Cls x (f x) (ball 0 8) :=
  by
  have h2 := norm_two hx
  refine
    ⟨by rw [f_Kf h2]; exact hx, by rw [f_Kf h2]; exact hK, univ, id, 1, isOpen_univ,
      subset_univ _, continuousOn_id, injOn_id _, fun z _ => ?_, ?_, fun _ _ _ => rfl, ?_,
      ?_⟩
  · exact
      Eventually.of_forall fun r a b ha hb => by simp only [id, ha, hb, one_mul, le_refl]
  · refine Eventually.of_forall fun z => ?_
    rw [fderiv_id]; simp [ContinuousLinearMap.det]
  · rw [image_id, f_Kf h2]; rfl
  · exact Eventually.of_forall fun z => differentiableAt_id

end

/-! ## Lyubich's two statements -/

/--
**Tangent vectors of the hybrid class** of `y` in the slice `B(U)` at `h₀`: the velocities at `0`
of the holomorphic curves in the class. The class of `h` near `h₀` is that of its restriction over
`Q`, as in `LyuLeaves`.
For a complex submanifold, which the class is by [Lyu99, Theorem 4.11], this is its tangent space.
A curve is transverse to the class (of codimension one) if its velocity is not tangent.
-/
def Tangent (y : ℂ) (U Q : Set ℂ) (h₀ u : Tan U) : Prop :=
  ∃ η : ℂ → Tan U,
    Hol η ∧
      η 0 = h₀ ∧ deriv η 0 = u ∧ ∀ᶠ l in 𝓝 (0 : ℂ), Cls y (fn (η l)) (cs (fn (η l)) U Q)

/--
**[Lyu99, Theorem 4.11], second sentence**: "Hybrid classes `H_c`, `c ∈ M`, are connected
codimension-one complex analytic submanifolds of `QG`. The quadratic family `Q ≡ {P_c(z) = z² +
c}` is a transversal to these submanifolds."
ACCEPTED. Here: `γ` is the quadratic family near `P_y` in a slice `B(U)`, and its velocity is not
tangent to the class of `P_y`. The first sentence is not part of this statement.
Differences: a slice in place of the space of germs `QG`, only for `U` close to the filled Julia
set, and tangent vectors by curves, see `Tangent`.
-/
def Lyu411 : Prop :=
  ∀ (y : M) (V' V : Set ℂ),
    QL (f y) V' V →
      Cls y (f y) V' →
        ∃ N₀ : Set ℂ,
          IsOpen N₀ ∧
            Kf (f y) V' ⊆ N₀ ∧
              ∀ (U Q : Set ℂ) (h₀ : Tan U),
                U ⊆ N₀ ∩ V' →
                  EqOn (fn h₀) (f y) U →
                    Slice y U Q h₀ →
                      ∀ γ : ℂ → Tan U,
                        Hol γ →
                          γ 0 = h₀ →
                            (∀ᶠ l in 𝓝 (0 : ℂ), EqOn (fn (γ l)) (f (y + l)) U) →
                              ¬Tangent y U Q h₀ (deriv γ 0)

/--
`g^p : E → E'` is a renormalization of `g : V' → V` of period `p` with disjoint little Julia sets,
of class `y`, and `a` is its rescaling factor: [Lyu99, §5.2], "the `p`-fold iterate of `f`
restricted to an appropriate neighborhood of the critical
point, up to rescaling", quadratic-like with connected Julia set. For primitive copies the little
Julia sets are disjoint.
-/
structure Renorm (p : ℕ) (g : ℂ → ℂ) (V' E E' : Set ℂ) (y a : ℂ) : Prop where
  ql : QL g^[p] E E'
  stay : ∀ k < p, MapsTo g^[k] E V'
  disj : ∀ j < p, ∀ k < p, j ≠ k → Disjoint (g^[j] '' Kf g^[p] E) (g^[k] '' Kf g^[p] E)
  cls : Cls y g^[p] E
  ne : a ≠ 0
  nrm : Nrm (sc a⁻¹ g^[p])

/-- **[Lyu99, Lemma 5.3] with its proof**, for the primitive copies. ACCEPTED. The definition:
"Let us pick a map `f ∈ T_M̂` and a complex tangent line `E^t ⊂ B(f)` transverse to the leaf
`H(f)` … We say that `R` is transversally nonsingular at `f` if the
restriction of the differential `DR_f` to `E^t` is nonsingular. (Since the foliation `F` is
`R`-invariant, this definition is independent of the choice of `E^t`.)" The lemma: "The
renormalization is transversally nonsingular at any `f ∈ T_M̂`." The proof: "Let `S` be a
one-dimensional local transversal to `F` through `f` … By Lemma 4.25, `R(S)` is transverse to `F`
at `Rf`."

Here `S` is the curve `γ` in a slice `B(U₁)` at `f = g`, `R(S)` is the curve `δ` in a slice
`B(U₂)` at `Rg`; `δ l` is the restricted iterate of `γ l`, rescaled. If `γ` is transverse to the
class of `g`, then `δ` is transverse to the class of `Rg`.

Differences: (1) only primitive copies `M`, so `M̂ = M` contains the root [Lyu99, §5.1]; Lyubich
has also the satellite copies without their roots. (2) The conclusion is the last sentence of the
proof, "`R(S)` is transverse", and not only "`DR_f` is not `0` on `E^t`";
the remark on the choice of `E^t` needs this reading. (3) Slices and curves in place of `QG` and
tangent lines; `U₁` is close to the filled Julia set of `g`, and `U₂` to that of `Rg`, depending
on `U₁`. -/
def Lyu53 (T : TuningData) : Prop :=
  ∀ w i, ¬ Attached T (w ++ [i]) → ∀ (y : M) (g : ℂ → ℂ) (V' V : Set ℂ), QL g V' V → Nrm g → Cls
      (pt T w i y) g V' →
    ∀ (E E' : Set ℂ) (a : ℂ), Renorm (per T w i) g V' E E' y a → ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V'
        ⊆ N₀ ∧
      ∀ (U₁ Q₁ : Set ℂ) (h₁ : Tan U₁), U₁ ⊆ N₀ ∩ V' → EqOn (fn h₁) g U₁ → Slice (pt T w i y)
          U₁ Q₁ h₁ →
        ∃ N₁ : Set ℂ, IsOpen N₁ ∧ Kf (sc a⁻¹ g^[per T w i]) (pre a⁻¹ E) ⊆ N₁ ∧
          ∀ (U₂ Q₂ : Set ℂ) (h₂ : Tan U₂), U₂ ⊆ N₁ ∩ pre a⁻¹ E → EqOn (fn h₂) (sc a⁻¹ g^[per T w
              i]) U₂ → Slice y U₂ Q₂ h₂ →
            ∀ (γ : ℂ → Tan U₁) (δ : ℂ → Tan U₂), Hol γ → Hol δ → γ 0 = h₁ → δ 0 = h₂ →
              (∀ᶠ l in 𝓝 (0 : ℂ), ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ U₂, (∀ j < per T w i, (fn (γ l))^[j]
                  (b⁻¹ * z) ∈ U₁) ∧ fn (δ l) z = sc b⁻¹ (fn (γ l))^[per T w i] z) →
              ¬ Tangent (pt T w i y) U₁ Q₁ h₁ (deriv γ 0) → ¬ Tangent y U₂ Q₂ h₂ (deriv δ 0)

/-! ## The derivation -/

/-- the little Julia sets lie in the filled Julia set -/
lemma Renorm.little {p : ℕ} {g : ℂ → ℂ} {V' E E' : Set ℂ} {y a : ℂ}
    (R : Renorm p g V' E E' y a) (hp : 1 ≤ p) {u : ℂ} (hu : u ∈ Kf g^[p] E) (j : ℕ) :
    g^[j] u ∈ Kf g V' := fun n =>
  by
  have h1 := hu ((n + j) / p)
  rw [← Function.iterate_mul] at h1
  have h2 := R.stay ((n + j) % p) (Nat.mod_lt _ hp) h1
  rwa [← Function.iterate_add_apply, Nat.mod_add_div, Function.iterate_add_apply] at h2

/-- an admissible pair is a renormalization of `f_x` -/
lemma renorm_of_adm {p : ℕ} (hp : 1 ≤ p) {x y : ℂ} {E V : Set ℂ} (H : Adm p x E V)
    (hA : A p x ≠ 0) (hy : Cls y (f x)^[p] E) : Renorm p (f x) (ball 0 8) E V y (A p x)
    where
  ql := H.ql
  stay k
    hk := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact fun z hz => H.sub (H.ql.subset hz)
    · exact mapsTo_iff_image_subset.2 (H.im k (Finset.mem_Ico.2 ⟨h0, hk⟩))
  disj :=
    by
    have key :
      ∀ j < p,
        ∀ k < p,
          j < k → Disjoint ((f x)^[j] '' Kf (f x)^[p] E) ((f x)^[k] '' Kf (f x)^[p] E) :=
      fun j hj k hk hjk => by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · refine
          ((H.disjV k (Finset.mem_Ico.2 ⟨by omega, hk⟩)).mono (image_mono Kf_subset)
              ?_).symm
        simpa using (Kf_subset (g := (f x)^[p]) (U' := E)).trans H.ql.subset
      · exact
          (H.disj j (Finset.mem_Ico.2 ⟨h0, hj⟩) k (Finset.mem_Ico.2 ⟨by omega, hk⟩)
                hjk.ne).mono
            (image_mono Kf_subset) (image_mono Kf_subset)
    intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key j hj k hk h
    · exact (key k hk j hj h).symm
  cls := hy
  ne := hA
  nrm := nrm_Ret hp hA

/-- iterates of two maps agree while the orbit stays in the set where the maps do -/
lemma iter_eq {g g' : ℂ → ℂ} {U : Set ℂ} (h : EqOn g g' U) {z : ℂ} {p : ℕ}
    (hz : ∀ j < p, g'^[j] z ∈ U) : ∀ j ≤ p, g^[j] z = g'^[j] z := fun j => by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    exact fun hj => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        h (hz j (by omega))]

/--
the restricted, rescaled iterates of the quadratic family stay in `U₁`, uniformly on a compact set
-/
lemma stay_near {p : ℕ} {x : ℂ} (hA : A p x ≠ 0) {U₁ C : Set ℂ} (hU : IsOpen U₁)
    (hC : IsCompact C) (h : ∀ z ∈ C, ∀ j < p, (f x)^[j] ((A p x)⁻¹ * z) ∈ U₁) :
    ∀ᶠ l in 𝓝 (0 : ℂ), ∀ z ∈ C, ∀ j < p, (f (x + l))^[j] ((A p (x + l))⁻¹ * z) ∈ U₁ :=
  by
  refine hC.eventually_forall_of_forall_eventually fun z hz => ?_
  have h1 :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (0, z),
      ∀ j ∈ Finset.range p, (f (x + q.1))^[j] ((A p (x + q.1))⁻¹ * q.2) ∈ U₁ :=
    by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have hA' : ContinuousAt (fun q : ℂ × ℂ => (A p (x + q.1))⁻¹ * q.2) (0, z) :=
      by
      refine ContinuousAt.mul (ContinuousAt.inv₀ ?_ (by simpa using hA)) continuousAt_snd
      exact ((continuous_A p).comp (continuous_const.add continuous_fst)).continuousAt
    have hc :
      ContinuousAt (fun q : ℂ × ℂ => (f (x + q.1))^[j] ((A p (x + q.1))⁻¹ * q.2)) (0, z) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => (f q.1)^[j] q.2) (f := fun q : ℂ × ℂ =>
        (x + q.1, (A p (x + q.1))⁻¹ * q.2)) (continuous_iter j).continuousAt
        ((continuousAt_const.add continuousAt_fst).prodMk hA')
    refine hc.eventually_mem (hU.mem_nhds ?_)
    simpa using h z hz j (Finset.mem_range.1 hj)
  exact h1.mono fun q hq j hj => hq j (Finset.mem_range.2 hj)

/--
**A tangent vector in a slice restricts to a tangent vector in a smaller slice** (compare [Jas26a,
Lemma 8.2]); the curve is taken in the zeros of an equation.
-/
lemma tangent_res (M5 : McM511) {y : M} {U Q Tc : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}
    (Eq : Eqn y U Q Tc W Ψ) {k : Tan U} (hk : k ∈ W) (h0 : Ψ k = 0) {u : Tan U}
    (hu : fderiv ℂ Ψ k u = 0) {U₂ Q₂ : Set ℂ} {h₂ : Tan U₂} {g ψ φ : ℂ → ℂ} {R : ℝ}
    (S : Slice y U₂ Q₂ h₂) (C : Collar g ψ φ R Q₂) (he : EqOn (fn h₂) g U₂)
    (hU₂ : closure U₂ ⊆ cs (fn k) U Q) {r : Tan U →L[ℂ] Tan U₂}
    (hr : ∀ h, ∀ z ∈ closure U₂, fn (r h) z = fn h z) (hrk : r k = h₂) :
    Tangent y U₂ Q₂ h₂ (r u) :=
  by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ Ψ k v ≠ 0 :=
    by
    by_contra h; push Not at h
    exact Eq.subm k hk (ContinuousLinearMap.ext h)
  obtain ⟨η, h1, h2, h3, h4⟩ := curve (Eq.an k hk) h0 hu hv
  have hU₂o : IsOpen U₂ := by obtain ⟨V, hV⟩ := S.src; exact hV.isOpen
  have hηc : Tendsto η (𝓝 0) (𝓝 k) := by have := h3.continuousAt.tendsto; rwa [h2] at this
  have hrc : Tendsto (fun l => r (η l)) (𝓝 0) (𝓝 h₂) := by
    have := (r.continuous.tendsto k).comp hηc; rwa [hrk] at this
  refine
    ⟨fun l => r (η l), h1.mono fun l hl => r.differentiableAt.comp l hl, by
      change r (η 0) = h₂; rw [h2, hrk], (r.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h3).deriv,
      ?_⟩
  filter_upwards [h4, hηc.eventually_mem (Eq.openW.mem_nhds hk),
    hrc.eventually (C.continued hU₂o S.subQ he one_lt_two)] with l hl hlW hlq
  have hql := hlq.1
  have hSU : cs (fn (r (η l))) U₂ Q₂ ⊆ U₂ := fun z hz => (cs_subset _ _ _ hz).1
  have hUU : U₂ ⊆ U := fun z hz => (cs_subset _ _ _ (hU₂ (subset_closure hz))).1
  have hS1 : cs (fn (r (η l))) U₂ Q₂ ⊆ cs (fn (η l)) U Q :=
    by
    refine
      hql.isPreconnected.subset_connectedComponentIn hql.zero_mem fun z hz =>
        ⟨hUU (hSU hz), ?_⟩
    rw [← hr _ z (subset_closure (hSU hz))]
    exact
      (Eq.ql k hk).subset (hU₂ (subset_closure (S.subQ (subset_closure (hql.mapsTo hz)))))
  have e1 : EqOn (fn (r (η l))) (fn (η l)) (cs (fn (r (η l))) U₂ Q₂) := fun z hz =>
    hr _ z (subset_closure (hSU hz))
  have k1 := M5 _ _ _ _ _ (Eq.ql _ hlW) (hql.congr e1) hS1
  rw [← Kf_congr e1] at k1
  exact
    ((Eq.zero _ hlW).1 hl).transfer k1 hU₂o (by rw [← k1]; exact Kf_subset.trans hSU)
      fun z hz => (hr _ z (subset_closure hz)).symm

variable {T : TuningData}

/-- **The last step of [Jas26a, Lemma 8.4], "The zero is simple"**: `HC.Transverse` for the
primitive copies, from [Lyu99, Theorem 4.11 and Lemma 5.3], [McM94, Theorem 5.11] (ACCEPTED) and
the connectedness of the filled Julia sets `K(f_y)`, `y ∈ M`. The equation
`Ψ` and the slice are arbitrary, as in `HC.Transverse`; the hypotheses speak of small slices only.
-/
theorem transverse (L11 : Lyu411) (L53 : Lyu53 T) (M5 : McM511) (hK : ∀ y : M, IsConnected (FJ y))
    {w : List T.P} {i : T.P} (hi : ¬ Attached T (w ++ [i])) (y : M) (E V : Set ℂ)
    (H : Adm (per T w i) (pt T w i y) E V) (hy : Cls y ((f (pt T w i y))^[per T w i]) E)
        (hA : A (per T w i) (pt T w i y) ≠ 0) :
    ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf (Ret (per T w i) (pt T w i y)) (pre (A (per T w i)
        (pt T w i y))⁻¹ E) ⊆ N₀ ∧
      ∀ (U Q Tc : Set ℂ) (W : Set (Tan U)) (Ψ : Tan U → ℂ), Eqn y U Q Tc W Ψ → hR (per T w i)
          U (pt T w i y) ∈ W → closure U ⊆ N₀ ∩ pre (A (per T w i) (pt T w i y))⁻¹ E →
        deriv (fun c => Ψ (hR (per T w i) U c)) (pt T w i y) ≠ 0 := by
  have hp : 1 ≤ per T w i := T.one_le_wordPeriod _
  have hxM : pt T w i y ∈ M := (T.comp (w ++ [i]) y).property
  have L53 := L53 w i hi y
  obtain ⟨m, hm⟩ : ∃ m : M, (m : ℂ) = pt T w i y := ⟨_, rfl⟩
  have L11 := L11 m
  have hKx := hK m
  rw [hm] at L11 hKx
  generalize per T w i = p at *
  generalize pt T w i y = x at *
  have q1 := f_ql (norm_two hxM)
  have q2 := f_cls hxM hKx
  have Rn := renorm_of_adm hp H hA hy
  obtain ⟨N₁, n1, n2, n3⟩ := L11 _ _ q1 q2
  obtain ⟨N₂, n4, n5, n6⟩ := L53 _ _ _ q1 f_nrm q2 _ _ _ Rn
  obtain ⟨U₁, Q₁, h₁, -, -, -, S₁, -, a1, a2, a3⟩ := exists_slice q1 f_nrm q2 (n1.inter n4)
      (subset_inter n2 n5)
  have hU₁o : IsOpen U₁ := by obtain ⟨V, hV⟩ := S₁.src; exact hV.isOpen
  have hU₁b : Bornology.IsBounded U₁ := isBounded_ball.subset fun z hz => (a1 (subset_closure hz)).2
  obtain ⟨N₃, n7, n8, n9⟩ := n6 U₁ Q₁ h₁ (fun z hz => ⟨(a1 (subset_closure hz)).1.2,
      (a1 (subset_closure hz)).2⟩) (fun z hz => a3 z (subset_closure hz)) S₁
  have hret : sc (A p x)⁻¹ (f x)^[p] = Ret p x := rfl
  rw [hret] at n8 n9
  have hKr : Kf (Ret p x) (pre (A p x)⁻¹ E) = pre (A p x)⁻¹ (Kf (f x)^[p] E) := Kf_sc (inv_ne_zero
      hA) _ _
  refine ⟨N₃ ∩ {z | ∀ j ∈ Finset.range p, (f x)^[j] ((A p x)⁻¹ * z) ∈ U₁}, n7.inter ?_,
      subset_inter n8 ?_, fun U Q Tc W Ψ Eq hW hU hd => ?_⟩
  · have : {z | ∀ j ∈ Finset.range p, (f x)^[j] ((A p x)⁻¹ * z) ∈ U₁} = ⋂ j ∈ Finset.range p,
      (fun z => (f x)^[j] ((A p x)⁻¹ * z)) ⁻¹' U₁ := by ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun j _ => hU₁o.preimage (((f_cont x).iterate j).comp
        (continuous_const.mul continuous_id))
  · intro z hz j _
    rw [hKr] at hz
    exact subset_closure.trans S₁.subQ (a2 (Rn.little hp hz j))
  have hUc : IsCompact (closure U) := Eq.bdd.isCompact_closure
  have hql : QL (Ret p x) (pre (A p x)⁻¹ E) (pre (A p x)⁻¹ V) := H.ql.sc (inv_ne_zero hA)
  have hcl : Cls y (Ret p x) (pre (A p x)⁻¹ E) := hy.sc (inv_ne_zero hA)
  have heq : ∀ z ∈ closure U, fn (hR p U x) z = Ret p x z := fun z hz => fn_hR hp Eq.bdd hA hz
  have heU : EqOn (fn (hR p U x)) (Ret p x) U := fun z hz => heq z (subset_closure hz)
  have hUE : U ⊆ pre (A p x)⁻¹ E := fun z hz => (hU (subset_closure hz)).2
  have h0 : Ψ (hR p U x) = 0 := (Eq.zero_iff M5 hW hql hUE heU).2 hcl
  have hd1 := (hR_diff p U hA).hasDerivAt
  have hu : fderiv ℂ Ψ (hR p U x) (deriv (hR p U) x) = 0 := by
    rw [← hd]; exact ((Eq.an _ hW).differentiableAt.hasFDerivAt.comp_hasDerivAt x hd1).deriv.symm
  -- a small slice at the renormalization
  obtain ⟨U₂, Q₂, h₂, ψ, φ, R, S₂, C₂, b1, -, b3⟩ := exists_slice hql (nrm_Ret hp hA)
    hcl (n7.inter (Eq.isOpen_cs hW)) (subset_inter n8 (by rw [← Eq.Kf_eq M5 hW hql hUE heU]; exact
    Kf_subset))
  have hU₂ : closure U₂ ⊆ cs (fn (hR p U x)) U Q := fun z hz => (b1 hz).1.2
  have hUU : U₂ ⊆ U := fun z hz => (cs_subset _ _ _ (hU₂ (subset_closure hz))).1
  obtain ⟨r, hr⟩ := exists_res hUU
  have hrk : r (hR p U x) = h₂ := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (tan_dist_le le_rfl fun z hz => ?_))
    rw [hr _ z hz, heq z (closure_mono hUU hz), b3 z hz, sub_self, norm_zero]
  have htan := tangent_res M5 Eq hW h0 hu S₂ C₂ (fun z hz => b3 z (subset_closure hz)) hU₂ hr hrk
  -- the quadratic family and its renormalizations, as curves in the slices
  have hγ : ∀ l, ∀ z ∈ closure U₁, fn (h₁ + l • mono U₁ 0) z = f (x + l) z := fun l z hz => by
    have h1 : (h₁ + l • mono U₁ 0).val ⟨z, hz⟩ = h₁.val ⟨z, hz⟩ + l * (mono U₁ 0).val ⟨z, hz⟩ := rfl
    have h2 := a3 z hz
    rw [fn_of _ hz] at h2
    rw [fn_of _ hz, h1, mono_apply hU₁b (.inl rfl), pow_zero, mul_one]
    simp only [f] at h2 ⊢
    linear_combination h2
  have hγd : Differentiable ℂ fun l : ℂ => h₁ + l • mono U₁ 0 := fun l =>
      ((differentiableAt_id).smul_const _).const_add _
  have hAn : ∀ᶠ l in 𝓝 (0 : ℂ), A p (x + l) ≠ 0 := by
    have : ContinuousAt (fun l => A p (x + l)) 0 := ((continuous_A p).comp (continuous_const.add
        continuous_id)).continuousAt
    exact this.eventually_ne (by simpa using hA)
  have hδd : ∀ {l}, A p (x + l) ≠ 0 → HasDerivAt (fun l => r (hR p U (x + l))) (r (deriv (hR p U)
      (x + l))) l := fun {l} hl => by
    exact r.hasFDerivAt.comp_hasDerivAt l ((hR_diff p U hl).hasDerivAt.comp_const_add x l)
  have hst := stay_near hA hU₁o (hUc.of_isClosed_subset isClosed_closure (closure_mono hUU))
      fun z hz j hj => (hU (closure_mono hUU hz)).1.2 j (Finset.mem_range.2 hj)
  refine n9 U₂ Q₂ h₂ (fun z hz => ⟨(b1 (subset_closure hz)).1.1, (b1 (subset_closure hz)).2⟩)
      (fun z hz => b3 z (subset_closure hz)) S₂ (fun l => h₁ + l • mono U₁ 0) (fun l => r (hR p U
      (x + l)))
    (Eventually.of_forall fun l => hγd l) (hAn.mono fun l hl => (hδd hl).differentiableAt)
        (by simp) (by simp only [add_zero]; exact hrk) ?_ ?_ ?_
  · filter_upwards [hAn, hst] with l hl hls
    refine ⟨A p (x + l), hl, fun z hz => ?_⟩
    have hzc := subset_closure hz
    have h1 := iter_eq (g := fn (h₁ + l • mono U₁ 0)) (g' := f (x + l)) (fun z hz => hγ l z
        (subset_closure hz)) (hls z hzc)
    refine ⟨fun j hj => by rw [h1 j hj.le]; exact hls z hzc j hj, ?_⟩
    rw [hr _ z hzc, fn_hR hp Eq.bdd hl (closure_mono hUU hzc)]
    simp only [Ret, sc]; rw [h1 p le_rfl]
  · exact n3 U₁ Q₁ h₁ (fun z hz => ⟨(a1 (subset_closure hz)).1.1, (a1 (subset_closure hz)).2⟩)
      (fun z hz => a3 z (subset_closure hz)) S₁ _ (Eventually.of_forall fun l => hγd l) (by simp)
      (Eventually.of_forall fun l z hz => hγ l z (subset_closure hz))
  · have := (hδd (l := 0) (by simpa using hA)).deriv
    rw [this]; simpa using htan

end MLC.PrimCopy
