/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzR
public import LeanPool.MandelbrotLocalConnectivity.YzF

/-! # The lifted motion (`Stg.exists_lift`)

Paper proof: `notes-review/Yoccoz-proof.md`, 10.1 and 10.2.
`Stg`: a time `k` of the family, `U = Q_{n+r}` with the motion `H` of depth `n + r + 1`, `V =
Q_{n+k}`, `closure V ⊆ U`. The points `x` of the ring `P_n ∖ closure P_{n+r}` move by `H`;
* `Stg.avoid`: a lift of `H_c(x)` by `f_c^{k-j}` over `V`, in the right piece, never has the value
  `c`: **`unb` and `tame` for all parameters in `V`**;
* `Stg.exists_lift`, `Stg.uniq`: so the points of the ring lift by `f_c^k` over `V`, uniquely. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

lemma iter_cont2 (n : ℕ) {S : Set ℂ} {p : ℂ → ℂ} (hp : ContinuousOn p S) :
    ContinuousOn (fun c => (f c)^[n] (p c)) S :=
  (continuous_iff_continuousAt.2 fun x => (iter_an n x).continuousAt).comp_continuousOn
    (f := fun c => (c, p c)) (continuousOn_id.prodMk hp)

/-- the stage of the time `k` -/
structure Stg (Θ : Finset ℝ) (W : Set ℂ) (α : ℂ → ℂ) (d : ℂ) (n r k : ℕ) (ψ : ℂ → ℂ)
    (N : Transport.Motion) : Prop where
  B : Base Θ W α
  hd : d ∈ W
  hm : d ∈ Mrep
  unb : ∀ i < k, (0 : ℂ) ∉ (f d)^[i] '' (P Θ (n + k) d d \ P Θ (n + r + k) d d)
  tame : ∀ i, i + 1 < r → (0 : ℂ) ∉ (f d)^[i] '' P Θ (n + k) d d
  cl : closure (Q Θ W (n + k) d) ⊆ Q Θ W (n + r) d
  X : Ext Θ α (Q Θ W (n + r) d) d (n + r + 1) ψ N

/-- the ring in the plane of `f_d` -/
def Rg (Θ : Finset ℝ) (d : ℂ) (n r k : ℕ) : Set ℂ :=
  P Θ n d ((f d)^[k] d) \ closure (P Θ (n + r) d ((f d)^[k] d))

namespace Stg
variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d : ℂ} {n r k j : ℕ} {ψ : ℂ → ℂ}
  {N : Transport.Motion} (T : Stg Θ W α d n r k ψ N)
include T

lemma sub : Q Θ W (n + k) d ⊆ Q Θ W (n + r) d := subset_closure.trans T.cl
lemma pz : Pz Θ d (α d) := T.B.pz T.hd T.hm.1
lemma fdi (i : ℕ) : (f d)^[i] d ∈ fill d := by
  by_contra h
  have h1 := Gr_pos h
  rw [Gr_iter, gr_self, Gr_eq_zero T.hm.1] at h1; simp at h1
lemma fd : d ∈ fill d := T.fdi 0
lemma orb (i : ℕ) : (f d)^[i] d ≠ α d := by rw [Pz.w_succ]; exact T.B.orb_ne T.hd T.hm _
lemma orb' (i m : ℕ) : (f d)^[i] d ∉ G Θ m d := T.pz.orb_off T.fd T.orb i m
/-- a point over the ring is not on the graph -/
lemma off {x : ℂ} (hx : x ∈ P Θ n d ((f d)^[k] d)) {c : ℂ} (hc : c ∈ Q Θ W (n + r) d) :
    N.H (ψ c) x ∉ G Θ n c := fun h =>
  connectedComponentIn_subset _ _ hx ((T.X.G_iff T.B (Base.Q_W _) hc (by omega)).1 h)

/-- **a lift never meets the critical value** -/
theorem avoid {x : ℂ} (hx : x ∈ Rg Θ d n r k) (hj : j ≤ k) {Y : ℂ → ℂ} (hY : ContinuousOn Y (Q Θ W
    (n + k) d)) (hYk : ∀ c ∈ Q Θ W (n + k) d, (f c)^[k - j] (Y c) = N.H (ψ c) x)
    {c₁ : ℂ} (h1 : c₁ ∈ Q Θ W (n + k) d) (hc₁ : Y c₁ ∈ P Θ (n + k - j) c₁ ((f c₁)^[j] c₁)) :
    (∀ c ∈ Q Θ W (n + k) d, Y c ∈ P Θ (n + k - j) c ((f c)^[j] c)) ∧ (1 ≤ j → ∀ c ∈ Q Θ W (n + k)
        d, Y c ≠ c) := by
  obtain ⟨ψ', N', X'⟩ := T.B.Q_ext T.hd T.hm (n + k)
  have hVc := X'.conn
  have hdV := X'.mem
  have e1 : n + k - j = n + (k - j) := by omega
  have a1 : ∀ c ∈ Q Θ W (n + k) d, Y c ∉ G Θ (n + k - j) c := fun c hc h => by
    rw [e1, Pz.G_add, hYk c hc] at h
    exact T.off hx.1 (T.sub hc) h
  have a2 : ∀ i m, m + i ≤ n + k → ∀ c ∈ Q Θ W (n + k) d, (f c)^[i] c ∉ G Θ m c :=
      fun i m h c hc h2 => by
    rw [← Pz.G_add] at h2
    exact T.B.Q_not T.hd T.hm hc h (G_sub_E h2)
  have a3 : ∀ i, ContinuousOn (fun c : ℂ => (f c)^[i] c) (Q Θ W (n + k) d) := fun i => (iter_cont'
      i continuous_id).continuousOn
  refine ⟨fun c hc => X'.trans_P T.B (Base.Q_W _) (by omega) Subset.rfl hVc hY (a3 j)
      a1 (a2 j _ (by omega)) h1 hc hc₁, fun hj1 c₂ hc₂ e => ?_⟩
  have h2 := X'.trans_P T.B (Base.Q_W _) (by omega) Subset.rfl hVc hY (a3 j) a1 (a2 j _ (by
      omega)) h1 hc₂ hc₁
  simp only [e] at h2
  -- the critical value is in the same piece, for all parameters
  have h3 : d ∈ P Θ (n + k - j) d ((f d)^[j] d) :=
    X'.trans_P (p := fun c => c) (q := fun c => (f c)^[j] c) T.B (Base.Q_W _) (by omega)
        Subset.rfl hVc continuousOn_id (a3 j) (a2 0 _ (by omega)) (a2 j _ (by omega)) hc₂ hdV h2
  -- so `0` is in the ring of the critical orbit
  have im : ∀ i ≤ k, ∀ m, (f d)^[i] '' P Θ (m + i) d d = P Θ m d ((f d)^[i] d) :=
      fun i _ m => T.pz.img_iter T.fd T.orb i m
  have h4 : (0 : ℂ) ∈ (f d)^[j - 1] '' P Θ (n + k) d d := by
    have := im (j - 1) (by omega) (n + k - j + 1)
    rw [show n + k - j + 1 + (j - 1) = n + k by omega] at this
    rw [this, T.pz.P_crit (T.fdi _) (T.orb' _ _), ← Function.iterate_succ_apply' (f d),
        Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
    exact h3
  have h5 : r ≤ j := by
    by_contra h
    exact T.tame (j - 1) (by omega) h4
  have h6 : (0 : ℂ) ∈ (f d)^[j - 1] '' P Θ (n + r + k) d d := by
    obtain ⟨y, hy, hy0⟩ := h4
    by_contra h
    exact T.unb (j - 1) (by omega) ⟨y, ⟨hy, fun h' => h ⟨y, h', hy0⟩⟩, hy0⟩
  have h7 : (f d)^[k - j] d ∈ P Θ (n + r) d ((f d)^[k] d) := by
    obtain ⟨y, hy, hy0⟩ := h6
    rw [← im k le_rfl (n + r)]
    refine ⟨y, hy, ?_⟩
    rw [show k = k - j + 1 + (j - 1) by omega, Function.iterate_add_apply, hy0,
        Function.iterate_succ_apply, show k - j + 1 + (j - 1) - j = k - j by omega]
    simp [f]
  -- and so is `f_c^{k-j}(c)` in the moving inner piece
  have h8 := T.X.pull_conn (A := G Θ (n + r)) (fun _ hc _ => T.X.G_iff T.B (Base.Q_W _)
      hc (by omega)) T.sub hVc (a3 (k - j)) (a2 (k - j) _ (by omega)) hdV hc₂
  have h9 := hYk c₂ hc₂
  rw [e] at h9
  rw [h9, Homeomorph.symm_apply_apply, show (N.H (ψ d)).symm ((f d)^[k - j] d) = (f d)^[k - j]
      d by rw [Homeomorph.symm_apply_eq]; exact (T.X.id_at _).symm] at h8
  have h10 : P Θ (n + r) d ((f d)^[k] d) = connectedComponentIn (G Θ (n + r) d)ᶜ x :=
      by rw [← h8]; exact connectedComponentIn_eq h7
  refine hx.2 (subset_closure (h10 ▸ mem_connectedComponentIn fun h => ?_))
  have h11 := connectedComponentIn_subset _ _ (h8 ▸ mem_connectedComponentIn (T.orb' _ _)
      : (f d)^[k - j] d ∈ connectedComponentIn (G Θ (n + r) d)ᶜ x)
  rw [connectedComponentIn_eq_empty (show x ∉ (G Θ (n + r) d)ᶜ from fun h' => h' h)] at h8
  exact (h8 ▸ mem_connectedComponentIn (T.orb' (k - j) (n + r)) : (f d)^[k - j] d ∈ (∅ : Set ℂ))

/-- the lifts of a point of the ring over the pieces of `c` -/
def Lft (_ : Stg Θ W α d n r k ψ N) (x : ℂ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Q Θ W (n + k) d) ∧
    (∀ c ∈ Q Θ W (n + k) d, (f c)^[k] (g c) = N.H (ψ c) x) ∧
      ∀ c ∈ Q Θ W (n + k) d, g c ∈ P Θ (n + k) c c

lemma lft_ne {x : ℂ} (hx : x ∈ Rg Θ d n r k) {g : ℂ → ℂ} (h : T.Lft x g) (hj : 1 ≤ j)
    (hjk : j ≤ k) {c : ℂ} (hc : c ∈ Q Θ W (n + k) d) : (f c)^[j] (g c) ≠ c :=
  by
  refine
    (T.avoid hx hjk (Y := fun c => (f c)^[j] (g c)) (iter_cont2 j h.1.continuousOn)
          (fun c hc => ?_) hc ?_).2
      hj c hc
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk]; exact h.2.1 c hc
  · have h1 := h.2.2 c hc
    have h2 : MapsTo (f c)^[j] (P Θ (n + k) c c) (P Θ (n + k - j) c ((f c)^[j] c)) :=
      by
      have h3 : c ∉ G Θ (n + k) c :=
        connectedComponentIn_subset _ _ (h.2.2 c hc) |> fun _ h4 =>
          T.B.Q_not T.hd T.hm hc le_rfl (G_sub_E h4)
      have h4 :=
        isPreconnected_connectedComponentIn (x := c) (F := (G Θ (n + k) c)ᶜ) |>.image _
          (iter_cont c j).continuousOn
      refine fun y hy =>
        h4.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn h3)) ?_
          (mem_image_of_mem _ hy)
      rintro _ ⟨y, hy, rfl⟩ h5
      refine connectedComponentIn_subset _ _ hy ?_
      rw [show n + k = n + k - j + j by omega, Pz.G_add]; exact h5
    exact h2 h1

/-- **uniqueness of the lifts** -/
theorem uniq {x : ℂ} (hx : x ∈ Rg Θ d n r k) {g g' : ℂ → ℂ} (h : T.Lft x g)
    (h' : T.Lft x g') {c₁ : ℂ} (h1 : c₁ ∈ Q Θ W (n + k) d) (e : g c₁ = g' c₁) :
    EqOn g g' (Q Θ W (n + k) d) :=
  by
  have hVc : IsPreconnected (Q Θ W (n + k) d) := isPreconnected_connectedComponentIn
  have key : ∀ i ≤ k, ∀ c ∈ Q Θ W (n + k) d, (f c)^[k - i] (g c) = (f c)^[k - i] (g' c) :=
    fun i => by
    induction i with
    | zero => intro _ c hc; rw [Nat.sub_zero, h.2.1 c hc, h'.2.1 c hc]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have e1 : k - i = k - (i + 1) + 1 := by omega
      have sq :
        ∀ {g : ℂ → ℂ} (c : ℂ), (f c)^[k - (i + 1)] (g c) ^ 2 = (f c)^[k - i] (g c) - c :=
        fun c => by rw [e1, Function.iterate_succ_apply', f_eq]; ring
      refine
        sqrt_uniq (g := fun c => (f c)^[k - i] (g c) - c) hVc
          (iter_cont2 _ h.1.continuousOn) (iter_cont2 _ h'.1.continuousOn) (fun c _ => sq c)
          (fun c hc => by rw [sq c, ih c hc])
          (fun c hc h0 => T.lft_ne hx h (by omega) (by omega) hc (sub_eq_zero.1 h0)) h1
          (by simp only [e])
  intro c hc
  simpa using key k le_rfl c hc

/-- **the lifts exist** -/
theorem exists_lift {x : ℂ} (hx : x ∈ Rg Θ d n r k) {c₁ x₀ : ℂ} (h1 : c₁ ∈ Q Θ W (n + k) d)
    (h0 : (f c₁)^[k] x₀ = N.H (ψ c₁) x) (hx0 : x₀ ∈ P Θ (n + k) c₁ c₁) :
    ∃ g, T.Lft x g ∧ g c₁ = x₀ :=
  by
  have hVs := T.B.Q_sc T.hd T.hm (n + k)
  have hVo := T.B.Q_open (d := d) (n + k)
  have hc₁G : c₁ ∉ G Θ (n + k) c₁ := fun h4 => T.B.Q_not T.hd T.hm h1 le_rfl (G_sub_E h4)
  have hP : ∀ j ≤ k, (f c₁)^[j] x₀ ∈ P Θ (n + k - j) c₁ ((f c₁)^[j] c₁) := fun j hj =>
    by
    have h4 :=
      isPreconnected_connectedComponentIn (x := c₁) (F := (G Θ (n + k) c₁)ᶜ) |>.image _
        (iter_cont c₁ j).continuousOn
    refine
      h4.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hc₁G)) ?_
        (mem_image_of_mem _ hx0)
    rintro _ ⟨y, hy, rfl⟩ h5
    refine connectedComponentIn_subset _ _ hy ?_
    rw [show n + k = n + k - j + j by omega, Pz.G_add]; exact h5
  have key :
    ∀ i ≤ k,
      ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (Q Θ W (n + k) d) ∧
          (∀ c ∈ Q Θ W (n + k) d, (f c)^[i] (g c) = N.H (ψ c) x) ∧
            g c₁ = (f c₁)^[k - i] x₀ :=
    fun i => by
    induction i with
    | zero =>
      intro _
      exact ⟨fun c => N.H (ψ c) x, (T.X.hol x).mono T.sub, fun c _ => rfl, by
        rw [Nat.sub_zero, h0]⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, g1, g2, g3⟩ := ih (by omega)
      have hne :=
        (T.avoid hx (j := k - i) (by omega) g1.continuousOn
              (fun c hc => by rw [show k - (k - i) = i by omega]; exact g2 c hc) h1
              (by rw [g3]; exact hP _ (by omega))).2
          (by omega)
      have e1 : k - i = k - (i + 1) + 1 := by omega
      obtain ⟨X, x1, x2, x3⟩ :=
        sqrt_on hVo hVs (g := fun c => g c - c) (g1.sub differentiableOn_id)
          (fun c hc h => hne c hc (sub_eq_zero.1 h)) h1 (z := (f c₁)^[k - (i + 1)] x₀)
          (by rw [g3, e1, Function.iterate_succ_apply', f_eq]; ring)
      refine ⟨X, x1, fun c hc => ?_, x3⟩
      rw [Function.iterate_succ_apply, f_eq, x2 c hc, sub_add_cancel]; exact g2 c hc
  obtain ⟨g, g1, g2, g3⟩ := key k le_rfl
  rw [Nat.sub_self] at g3
  refine ⟨g, ⟨g1, g2, fun c hc => ?_⟩, g3⟩
  exact
    (T.avoid hx (j := 0) (Nat.zero_le _) g1.continuousOn
          (fun c hc => by rw [Nat.sub_zero]; exact g2 c hc) h1 (by rw [g3]; exact hx0)).1
      c hc

end Stg
end MLC.Yoc
