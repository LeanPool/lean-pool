/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Functionals

/-!
# The polar moment as a signature
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}
variable {F G : Form} {P : Type} [Fintype P] (D : Chart P n f g)

/-- The polar moment is the signature of one nonsingular form on the
*central*, possibly nonreduced section. -/
theorem moment_signature [DecidableEq P]
    (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (d : SectionData n f g a b)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red = R.reduce 0)
    (K : ProductData B (Plane a b) F G) :
    ∃ V : Dual ℝ (SpaceA n), HasSignature (form K V) (count D.moment D.degree) ∧
      Positive (form K V) (n * (n + 1) / 2) := by
  let M := R.interpolation hn hf.1 hg.1 hF hG D
  obtain ⟨L, hL⟩ := descend hf hg hn (M.reduce 0) M.kernel
  have hi : LinearIndependent ℝ (fun i => M.B 0 (D.center i)) := by
    simp only [M.agrees]
    exact D.independent_reduction d.fg d.g0 _ M.kernel
  have hm (i : P) : L (M.B 0 (D.center i)) = D.moment i := by
    rw [M.agrees, hL _ (D.rows i).homogeneous]
    rfl
  have hsc (u : Point) (c : ℝ) (x : Test n) : M.square u (c • x) = c ^ 2 • M.square u x := by
    rw [Interpolation.square, map_smul, smul_eq_C_mul, mul_pow, ← map_pow,
      ← smul_eq_C_mul, map_smul]
    rfl
  have hp (x : Test n) (hx : x ≠ 0) : 0 < L (M.square 0 x) := by
    rw [Interpolation.square, hL]
    · apply average_square_pos (M.test_degree _)
      exact fun he => hx (M.test_injective (he.trans (map_zero M.test).symm))
    · rw [sq]
      exact (M.test_degree _).mul (M.test_degree _)
  obtain ⟨U, hu, hp'⟩ := perturb _ D.degree L M.square hi M.continuous_Q hsc hp
  obtain ⟨V, hv⟩ := frobenius d rfl K
  obtain ⟨Z, hz, hs, hq⟩ := regularize D B K M U V hv
    (fun i => by rw [hu, hm]) hp'.self_of_nhds
  have hw (i : P) : sgn (weights D B Z i) = assigned (D.moment i) (D.degree i) := by
    rw [weights, hR, ← hs, M.agrees]
    rfl
  have hne (i : P) : weights D B Z i ≠ 0 := by
    intro he
    have hu' := hw i
    rw [he] at hu'
    exact assigned_ne _ _ (hu'.symm.trans (by simp [sgn]))
  refine ⟨Z, ?_, tests B (Plane a b) hn, ?_⟩
  · have hs' := elk_formula D hn hf.1 hg.1 hF hG near R B hR K Z hne hz
    rw [count_eq]
    simpa only [degreeSum, hw] using hs'
  · intro x hx
    rw [test_square K d.reg (plane_degree a b) hn rfl, hR]
    exact hq x hx

/-- Short proof by the signature of a single bilinear form. -/
theorem via_signature (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) : (n : ℤ) ≤ count D.moment D.degree := by
  classical
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ (D.liftEquiv hf.1 hg.1 hi)
  obtain ⟨ha, hb, hc⟩ := harmonic_coprime hf hg hn
  obtain ⟨a, b, hr⟩ := regular_plane hb hc
  let d : SectionData n f g a b := ⟨hn, hf.1, hg.1, ha, hb, hc, hr⟩
  have hF := dir_degree n 0
  have hG := dir_degree n 1
  obtain ⟨R⟩ := motion_nonempty hn (Or.inl rfl) hf.1 hg.1 hF hG ha hb hc
  obtain ⟨B, hR⟩ := Lift.exists_of_motion R hf.1 hg.1 hF hG
  obtain ⟨K⟩ := product_exists d rfl B hF hG
  obtain ⟨_, hs, hp⟩ := moment_signature D hn hf hg d hF hG (nearby D hn hf.1 hg.1 hi) R B hR K
  have hl := signature_lower hs hp
  rw [finrank_pi, Fintype.card_fin] at hl
  have he := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  conv_rhs at he => rw [Nat.mul_add, Nat.mul_one]
  omega

end ForgetDB.Harmonics.Signed.Gichev.ELK
