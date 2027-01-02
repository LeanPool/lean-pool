/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Grid

/-!
# Control of common zeros under small perturbations
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

/-! Compactness at a parameter without common roots on the line at infinity.
The statement also applies to arbitrary tuples, including colliding points. -/

theorem uniform_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {t : X} {K : Set Y} (hc : IsCompact K) (P : X → Y → Prop)
    (h : ∀ y ∈ K, ∀ᶠ u in 𝓝 (t, y), P u.1 u.2) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ K, P s y := by
  have he : {u : X × Y | P u.1 u.2} ∈ 𝓝 t ×ˢ 𝓝ˢ K := by
    apply hc.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    exact h y hy
  obtain ⟨a, ha, b, hb, hsub⟩ := mem_prod_iff.mp he
  exact mem_of_superset ha fun s hs y hy => hsub (show (s, y) ∈ a ×ˢ b from
    ⟨hs, subset_of_mem_nhdsSet hb hy⟩)

variable {K : Type} [RCLike K]
/-- A homogeneous coordinate vector with three entries. -/
abbrev Triple (K : Type) := Fin 3 → K

/-- Divide the first two homogeneous coordinates by the third to obtain chart coordinates. -/
def flat (v : Triple K) : K × K := (v 0 / v 2, v 1 / v 2)

theorem flat_pt (p : K × K) : flat (pt p) = p := by simp [flat, pt]

theorem flat_scale (v : Triple K) (hv : v 2 ≠ 0) : pt (flat v) = (v 2)⁻¹ • v := by
  funext i
  fin_cases i <;> simp [flat, pt, div_eq_inv_mul, hv]

/-- Both homogenized evaluations vanish at the affine point `q`. -/
def zeroAt (f g : Poly K) (q : K × K) : Prop :=
  eval (pt q) f = 0 ∧ eval (pt q) g = 0

/-- No common projective zero lies on the line at infinity. -/
def stays (f g : Poly K) : Prop :=
  ∀ v : Triple K, v ≠ 0 → eval v f = 0 → eval v g = 0 → v 2 ≠ 0

theorem no_escape {ι : Type} {n : ℕ} (f g : K → Poly K)
    (hf : ∀ s, (f s).IsHomogeneous n) (hg : ∀ s, (g s).IsHomogeneous n)
    (cf : Continuous (fun p : K × Triple K => eval p.2 (f p.1)))
    (cg : Continuous (fun p : K × Triple K => eval p.2 (g p.1)))
    {t : K} (hs : stays (f t) (g t)) (P : K → (ι → K × K) → Prop)
    (h : ∀ q : ι → K × K, (∀ i, zeroAt (f t) (g t) (q i)) →
      ∀ᶠ w in 𝓝 (t, q), P w.1 w.2) :
    ∀ᶠ s in 𝓝 t, ∀ q : ι → K × K, (∀ i, zeroAt (f s) (g s) (q i)) → P s q := by
  let T : Set (ι → Triple K) := {v | ∀ i, v i ∈ Metric.sphere 0 1}
  have hc : IsCompact T := isCompact_pi_infinite fun _ => isCompact_sphere _ _
  let Q (s : K) (v : ι → Triple K) :=
    (∀ i, eval (v i) (f s) = 0 ∧ eval (v i) (g s) = 0) → P s (fun i => flat (v i))
  have hQ (v) (hv : v ∈ T) : ∀ᶠ w in 𝓝 (t, v), Q w.1 w.2 := by
    by_cases h0 : ∀ i, eval (v i) (f t) = 0 ∧ eval (v i) (g t) = 0
    · have h2 (i : ι) : v i 2 ≠ 0 := by
        apply hs _ _ (h0 i).1 (h0 i).2
        intro he
        have h1 := hv i
        simp [he] at h1
      have hh (i : ι) : zeroAt (f t) (g t) (flat (v i)) := by
        simp only [zeroAt, flat_scale (v i) (h2 i), (hf t).eval_smul, (hg t).eval_smul,
          (h0 i).1, (h0 i).2, mul_zero, and_self]
      have ht : Tendsto (fun u : K × (ι → Triple K) => (u.1, fun i => flat (u.2 i)))
          (𝓝 (t, v)) (𝓝 (t, fun i => flat (v i))) := by
        apply Tendsto.prodMk_nhds continuous_fst.continuousAt
        apply tendsto_pi_nhds.mpr
        intro i
        unfold flat
        have he := h2 i
        have c (j : Fin 3) : Tendsto (fun u : K × (ι → Triple K) => u.2 i j)
            (𝓝 (t, v)) (𝓝 (v i j)) :=
          (show Continuous (fun u : K × (ι → Triple K) => u.2 i j) by fun_prop).continuousAt
        exact ((c 0).div (c 2) he).prodMk_nhds ((c 1).div (c 2) he)
      exact (ht.eventually (h _ hh)).mono fun _ he _ => he
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      have hx : Continuous (fun w : K × (ι → Triple K) => (w.1, w.2 i)) := by fun_prop
      by_cases he : eval (v i) (f t) = 0
      · exact (((cg.comp hx).continuousAt (x := (t, v))).eventually_ne (hi he)).mono
          fun _ hne hh => False.elim (hne (hh i).2)
      · exact (((cf.comp hx).continuousAt (x := (t, v))).eventually_ne he).mono
          fun _ hne hh => False.elim (hne (hh i).1)
  filter_upwards [uniform_compact hc Q hQ] with s hq
  intro q hq'
  let a (i : ι) : K := (‖pt (q i)‖ : ℝ)⁻¹
  have hn (i : ι) : pt (q i) ≠ 0 := by
    intro he
    have := congrFun he 2
    simp [pt] at this
  have ha (i : ι) : a i ≠ 0 := by simp [a, hn]
  let v (i : ι) := a i • pt (q i)
  have hv : v ∈ T := by
    intro i
    simp [v, norm_smul, a, hn]
  have hqv := hq v hv fun i => by
    simp [v, (hf s).eval_smul, (hg s).eval_smul, (hq' i).1, (hq' i).2]
  have eq : (fun i => flat (v i)) = q := by
    funext i
    simp [flat, v, pt, ha]
  rwa [eq] at hqv

end ForgetDB.Harmonics.Signed.Gichev
