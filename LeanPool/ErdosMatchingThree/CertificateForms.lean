/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
Forms.lean — polynomials as lists of integers, and a positivity check that runs in the Lean kernel.

  The numerical inequalities assert polynomial nonnegativity on a triangle or a rectangle.
  They follow from Bernstein's criterion: written in barycentric coordinates and made homogeneous,
    all coefficients are ≥ 0.

  * `eB`, `eT`        values of a binary form (a list) and of a ternary form (a list of rows)
  * `mulT`            multiplication of a ternary form by a linear form
  * `comp`, `qpows`   Horner's rule for  ∑_k q_k L^k σ^(8-k)  with linear forms L, σ     (`eT_comp`)
  * `chkT`            all coefficients of  n P₁ + a P₂ + b P₃ + k P₄  are ≥ 0
    (`chkT_sound`)
  * `eP`, `mulV`, `compV`   the same for polynomials that are homogeneous in (a, b) and in (c,
    d) separately (rectangles)

  The programs are written with explicit recursors, because the kernel evaluates these twice as
    fast as pattern matching.
  Nothing in this file is specific to the certificate.
-/

@[expose] public section

namespace MatchingCertificate

noncomputable section

/-! ### The programs -/

/-- `a · r` -/
def smulR (a : ℤ) (r : List ℤ) : List ℤ := List.rec [] (fun x _ ih => Int.mul a x :: ih) r

/-- `r + s` -/
def addR (r : List ℤ) : List ℤ → List ℤ :=
  List.rec (motive := fun _ => List ℤ → List ℤ) (fun s => s)
    (fun x xs ih s => List.casesOn s (x :: xs) (fun y ys => Int.add x y :: ih ys)) r

/-- `(b m + c n) · r` (with the previous coefficient `p`, initially `0`) -/
def mulB (b c : ℤ) (r : List ℤ) : ℤ → List ℤ :=
  List.rec (motive := fun _ => ℤ → List ℤ) (fun p => [Int.mul b p])
    (fun x _ ih p => Int.add (Int.mul b p) (Int.mul c x) :: ih x) r

/-- `(a l + b m + c n) · P` (with the previous row `p`, initially `[]`) -/
def mulT (a b c : ℤ) (P : List (List ℤ)) : List ℤ → List (List ℤ) :=
  List.rec (motive := fun _ => List ℤ → List (List ℤ)) (fun p => [smulR a p])
    (fun r _ ih p => addR (smulR a p) (mulB b c r 0) :: ih r) P

/-- `q · P` -/
def smulT (q : ℤ) (P : List (List ℤ)) : List (List ℤ) := List.rec [] (fun r _ ih =>
    smulR q r :: ih) P

/-- `P + Q` -/
def addT (P : List (List ℤ)) : List (List ℤ) → List (List ℤ) :=
  List.rec (motive := fun _ => List (List ℤ) → List (List ℤ)) (fun s => s)
    (fun x xs ih s => List.casesOn s (x :: xs) (fun y ys => addR x y :: ih ys)) P

/-- The list `q₁ σ P, q₂ σ² P, …` for the linear form `σ = s₁ l + s₂ m + s₃ n`. -/
def qpows (s₁ s₂ s₃ : ℤ) (qs : List ℤ) : List (List ℤ) → List (List (List ℤ)) :=
  List.rec (motive := fun _ => List (List ℤ) → List (List (List ℤ))) (fun _ => [])
    (fun q _ ih P => smulT q (mulT s₁ s₂ s₃ P []) :: ih (mulT s₁ s₂ s₃ P [])) qs

/-- Horner's rule: `T ↦ L T + R` for all `R` in the list, `L = x₁ l + x₂ m + x₃ n`. -/
def comp (x₁ x₂ x₃ : ℤ) (Rs : List (List (List ℤ))) : List (List ℤ) → List (List ℤ) :=
  List.rec (motive := fun _ => List (List ℤ) → List (List ℤ)) (fun T => T)
    (fun R _ ih T => ih (addT (mulT x₁ x₂ x₃ T []) R)) Rs

/-- `(s₁ l + s₂ m + s₃ n)^k` -/
def powT (s₁ s₂ s₃ : ℤ) (k : ℕ) : List (List ℤ) := Nat.rec [[1]] (fun _ P => mulT s₁ s₂ s₃ P []) k

/-- All coefficients of `n r₁ + a r₂ + b r₃ + k r₄` are `≥ 0` (and the four lists have the same
  length). -/
def chkR (n a b k : ℤ) (r₁ : List ℤ) : List ℤ → List ℤ → List ℤ → Bool :=
  List.rec (motive := fun _ => List ℤ → List ℤ → List ℤ → Bool)
    (fun r₂ r₃ r₄ => List.casesOn r₂ (List.casesOn r₃ (List.casesOn r₄ true fun _ _ =>
      false) fun _ _ => false)
      fun _ _ => false)
    (fun x _ ih r₂ r₃ r₄ => List.casesOn r₂ false fun y r₂' => List.casesOn r₃ false fun z r₃' =>
      List.casesOn r₄ false fun w r₄' =>
        Int.casesOn (Int.add (Int.add (Int.mul n x) (Int.mul a y)) (Int.add (Int.mul b z) (Int.mul
          k w)))
          (fun _ => ih r₂' r₃' r₄') (fun _ => false)) r₁

/-- The same for lists of rows. -/
def chkT (n a b k : ℤ) (P₁ : List (List ℤ)) : List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
    :=
  List.rec (motive := fun _ => List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool)
    (fun P₂ P₃ P₄ => List.casesOn P₂ (List.casesOn P₃ (List.casesOn P₄ true fun _ _ =>
      false) fun _ _ => false)
      fun _ _ => false)
    (fun x _ ih P₂ P₃ P₄ => List.casesOn P₂ false fun y P₂' => List.casesOn P₃ false fun z P₃' =>
      List.casesOn P₄ false fun w P₄' => Bool.casesOn (chkR n a b k x y z w) false (ih P₂' P₃'
        P₄')) P₁

/-! ### Binary forms -/

/-- The value of the binary form `[r₀, …, r_d]`, that is `∑_j r_j n^(d-j) m^j`. -/
def eB (n m : ℝ) : List ℤ → ℝ
  | [] => 0
  | x :: xs => x * n ^ xs.length + m * eB n m xs

variable {n m l : ℝ}

lemma length_smulR (a : ℤ) (r : List ℤ) : (smulR a r).length = r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) ih

lemma eB_smulR (a : ℤ) (r : List ℤ) : eB n m (smulR a r) = a * eB n m r := by
  induction r with
  | nil => simp [smulR, eB]
  | cons x xs ih =>
    change ((a * x : ℤ) : ℝ) * n ^ (smulR a xs).length + m * eB n m (smulR a xs) = _
    rw [ih, length_smulR, eB]
    push_cast
    ring

lemma addR_nil_left (s : List ℤ) : addR [] s = s := rfl

lemma addR_nil_right (r : List ℤ) : addR r [] = r := by cases r <;> rfl

lemma length_addR {r s : List ℤ} (h : r.length = s.length) : (addR r s).length = r.length := by
  induction r generalizing s with
  | nil => rw [addR_nil_left, ← h]
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons y ys => exact congrArg (· + 1) (ih (by simpa using h))

lemma eB_addR {r s : List ℤ} (h : r.length = s.length) : eB n m (addR r s) = eB n m r + eB n m s
    := by
  induction r generalizing s with
  | nil =>
    have : s = [] := List.length_eq_zero_iff.mp h.symm
    subst this
    simp [addR, eB]
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      change ((x + y : ℤ) : ℝ) * n ^ (addR xs ys).length + m * eB n m (addR xs ys) = _
      rw [ih h', length_addR h', eB, eB, ← h']
      push_cast
      ring

lemma length_mulB (b c : ℤ) (r : List ℤ) (p : ℤ) : (mulB b c r p).length = r.length + 1 := by
  induction r generalizing p with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) (ih x)

lemma eB_mulB (b c : ℤ) (r : List ℤ) (p : ℤ) :
    eB n m (mulB b c r p) = b * p * n ^ r.length + (b * m + c * n) * eB n m r := by
  induction r generalizing p with
  | nil =>
    change ((b * p : ℤ) : ℝ) * n ^ 0 + m * 0 = _
    simp [eB]
  | cons x xs ih =>
    change ((b * p + c * x : ℤ) : ℝ) * n ^ (mulB b c xs x).length + m * eB n m (mulB b c xs x) = _
    rw [ih, length_mulB, eB, List.length_cons]
    push_cast
    ring

/-! ### Ternary forms -/

/-- The value of a ternary form: row `i` is a binary form in `(n, m)` and is multiplied by `l^i`. -/
def eT (l n m : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | r :: rs => eB n m r + l * eT l n m rs

/-- The rows have lengths `k, k-1, …, 1`. -/
def Tri : List (List ℤ) → ℕ → Prop
  | [], k => k = 0
  | _ :: _, 0 => False
  | r :: rs, k + 1 => r.length = k + 1 ∧ Tri rs k

lemma tri_mulT (a b c : ℤ) {P : List (List ℤ)} {k : ℕ} {p : List ℤ} (hP : Tri P k) (hp : p.length =
    k + 1) :
    Tri (mulT a b c P p) (k + 1) ∧
      eT l n m (mulT a b c P p) = a * eB n m p + (a * l + b * m + c * n) * eT l n m P := by
  induction P generalizing k p with
  | nil =>
    have hk : k = 0 := hP
    subst hk
    change Tri [smulR a p] 1 ∧ eB n m (smulR a p) + l * 0 = _
    refine ⟨⟨by rw [length_smulR, hp], rfl⟩, ?_⟩
    rw [eB_smulR, eT]
    ring
  | cons r rs ih =>
    cases k with
    | zero => exact hP.elim
    | succ k =>
      obtain ⟨hr, hrs⟩ := hP
      obtain ⟨h1, h2⟩ := ih hrs hr
      have hlen : (smulR a p).length = (mulB b c r 0).length
        := by rw [length_smulR, length_mulB, hp, hr]
      change Tri (addR (smulR a p) (mulB b c r 0) :: mulT a b c rs r) (k + 1 + 1) ∧
        eB n m (addR (smulR a p) (mulB b c r 0)) + l * eT l n m (mulT a b c rs r) = _
      refine ⟨⟨by rw [length_addR hlen, length_smulR, hp], h1⟩, ?_⟩
      rw [h2, eB_addR hlen, eB_smulR, eB_mulB, eT]
      push_cast
      ring

lemma tri_mulT_nil (a b c : ℤ) {P : List (List ℤ)} {k : ℕ} (hP : Tri P (k + 1)) :
    Tri (mulT a b c P []) (k + 2) ∧ eT l n m (mulT a b c P []) = (a * l + b * m + c * n) * eT l n m
      P := by
  cases P with
  | nil => exact absurd hP (by simp [Tri])
  | cons r rs =>
    obtain ⟨hr, hrs⟩ := hP
    obtain ⟨h1, h2⟩ := tri_mulT (l := l) (n := n) (m := m) a b c hrs hr
    change Tri (mulB b c r 0 :: mulT a b c rs r) (k + 1 + 1) ∧
      eB n m (mulB b c r 0) + l * eT l n m (mulT a b c rs r) = _
    refine ⟨⟨by rw [length_mulB, hr], h1⟩, ?_⟩
    rw [h2, eB_mulB, eT]
    push_cast
    ring

lemma tri_smulT (q : ℤ) {P : List (List ℤ)} {k : ℕ} (hP : Tri P k) :
    Tri (smulT q P) k ∧ eT l n m (smulT q P) = q * eT l n m P := by
  induction P generalizing k with
  | nil => exact ⟨hP, by simp [smulT, eT]⟩
  | cons r rs ih =>
    cases k with
    | zero => exact hP.elim
    | succ k =>
      obtain ⟨h1, h2⟩ := ih hP.2
      change Tri (smulR q r :: smulT q rs) (k + 1) ∧ eB n m (smulR q r) + l * eT l n m (smulT q rs)
        = _
      refine ⟨⟨by rw [length_smulR, hP.1], h1⟩, ?_⟩
      rw [h2, eB_smulR, eT]
      ring

lemma tri_addT {P R : List (List ℤ)} {k : ℕ} (hP : Tri P k) (hR : Tri R k) :
    Tri (addT P R) k ∧ eT l n m (addT P R) = eT l n m P + eT l n m R := by
  induction P generalizing k R with
  | nil =>
    have hk : k = 0 := hP
    subst hk
    cases R with
    | nil => exact ⟨rfl, by simp [addT, eT]⟩
    | cons r rs => exact hR.elim
  | cons r rs ih =>
    cases k with
    | zero => exact hP.elim
    | succ k =>
      cases R with
      | nil => exact absurd hR (by simp [Tri])
      | cons s ss =>
        obtain ⟨h1, h2⟩ := ih hP.2 hR.2
        have hlen : r.length = s.length := by rw [hP.1, hR.1]
        change Tri (addR r s :: addT rs ss) (k + 1) ∧ eB n m (addR r s) + l * eT l n m (addT rs ss)
          = _
        refine ⟨⟨by rw [length_addR hlen, hP.1], h1⟩, ?_⟩
        rw [h2, eB_addR hlen, eT, eT]
        ring

/-- The value computed by Horner's rule: `hv L σ [q₁, q₂, …] p t`. -/
def hv (L σ : ℝ) : List ℤ → ℝ → ℝ → ℝ
  | [], _, t => t
  | q :: qs, p, t => hv L σ qs (σ * p) (L * t + q * (σ * p))

lemma tri_comp (x₁ x₂ x₃ s₁ s₂ s₃ : ℤ) (qs : List ℤ) {P T : List (List ℤ)} {k : ℕ} (hP : Tri P (k +
    1))
    (hT : Tri T (k + 1)) :
    Tri (comp x₁ x₂ x₃ (qpows s₁ s₂ s₃ qs P) T) (k + 1 + qs.length) ∧
      eT l n m (comp x₁ x₂ x₃ (qpows s₁ s₂ s₃ qs P) T) =
        hv (x₁ * l + x₂ * m + x₃ * n) (s₁ * l + s₂ * m + s₃ * n) qs (eT l n m P) (eT l n m T) := by
  induction qs generalizing P T k with
  | nil => exact ⟨hT, rfl⟩
  | cons q qs ih =>
    obtain ⟨a1, a2⟩ := tri_mulT_nil (l := l) (n := n) (m := m) s₁ s₂ s₃ hP
    obtain ⟨b1, b2⟩ := tri_mulT_nil (l := l) (n := n) (m := m) x₁ x₂ x₃ hT
    obtain ⟨c1, c2⟩ := tri_smulT (l := l) (n := n) (m := m) q a1
    obtain ⟨d1, d2⟩ := tri_addT (l := l) (n := n) (m := m) b1 c1
    obtain ⟨e1, e2⟩ := ih a1 d1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, show k + 1 + (qs.length + 1) = k + 1 + 1 + qs.length by omega]
      exact e1
    · refine e2.trans ?_
      rw [d2, b2, c2, a2, hv]

lemma tri_powT (s₁ s₂ s₃ : ℤ) (k : ℕ) :
    Tri (powT s₁ s₂ s₃ k) (k + 1) ∧ eT l n m (powT s₁ s₂ s₃ k) = (s₁ * l + s₂ * m + s₃ * n) ^ k
      := by
  induction k with
  | zero => exact ⟨⟨rfl, rfl⟩, by simp [powT, eT, eB]⟩
  | succ k ih =>
    obtain ⟨a1, a2⟩ := tri_mulT_nil (l := l) (n := n) (m := m) s₁ s₂ s₃ ih.1
    exact ⟨a1, a2.trans (by rw [ih.2]; ring)⟩

/-! ### The positivity check -/

lemma chkR_sound {N a b k : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) {r₁ r₂ r₃ r₄ : List ℤ} (h : chkR N a b k
    r₁ r₂ r₃ r₄ = true) :
    0 ≤ N * eB n m r₁ + a * eB n m r₂ + b * eB n m r₃ + k * eB n m r₄ ∧ r₂.length = r₁.length ∧
      r₃.length = r₁.length ∧ r₄.length = r₁.length := by
  induction r₁ generalizing r₂ r₃ r₄ with
  | nil =>
    cases r₂ with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      cases r₃ with
      | cons => exact absurd h Bool.false_ne_true
      | nil =>
        cases r₄ with
        | cons => exact absurd h Bool.false_ne_true
        | nil => simp [eB]
  | cons x xs ih =>
    cases r₂ with
    | nil => exact absurd h Bool.false_ne_true
    | cons y ys =>
      cases r₃ with
      | nil => exact absurd h Bool.false_ne_true
      | cons z zs =>
        cases r₄ with
        | nil => exact absurd h Bool.false_ne_true
        | cons w ws =>
          change Int.casesOn (motive := fun _ => Bool) ((N * x + a * y) + (b * z + k * w))
            (fun _ => chkR N a b k xs ys zs ws) (fun _ => false) = true at h
          cases hc : (N * x + a * y) + (b * z + k * w) with
          | negSucc t => rw [hc] at h; exact absurd h Bool.false_ne_true
          | ofNat t =>
            rw [hc] at h
            obtain ⟨h1, h2, h3, h4⟩ := ih h
            have h0 : 0 ≤ (N * x + a * y) + (b * z + k * w)
              := by rw [hc]; exact Int.natCast_nonneg t
            have h0' : (0 : ℝ) ≤ (N * x + a * y) + (b * z + k * w) := by exact_mod_cast h0
            refine ⟨?_, by simp [h2], by simp [h3], by simp [h4]⟩
            rw [eB, eB, eB, eB, h2, h3, h4]
            have e1 := mul_nonneg h0' (pow_nonneg hn xs.length)
            have e2 := mul_nonneg hm h1
            linarith

lemma chkT_sound {N a b k : ℤ} (hl : 0 ≤ l) (hn : 0 ≤ n) (hm : 0 ≤ m) {P₁ P₂ P₃ P₄ : List (List ℤ)}
    (h : chkT N a b k P₁ P₂ P₃ P₄ = true) :
    0 ≤ N * eT l n m P₁ + a * eT l n m P₂ + b * eT l n m P₃ + k * eT l n m P₄ := by
  induction P₁ generalizing P₂ P₃ P₄ with
  | nil =>
    cases P₂ with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      cases P₃ with
      | cons => exact absurd h Bool.false_ne_true
      | nil =>
        cases P₄ with
        | cons => exact absurd h Bool.false_ne_true
        | nil => simp [eT]
  | cons x xs ih =>
    cases P₂ with
    | nil => exact absurd h Bool.false_ne_true
    | cons y ys =>
      cases P₃ with
      | nil => exact absurd h Bool.false_ne_true
      | cons z zs =>
        cases P₄ with
        | nil => exact absurd h Bool.false_ne_true
        | cons w ws =>
          change Bool.casesOn (motive := fun _ => Bool) (chkR N a b k x y z w) false (chkT N a b k
            xs ys zs ws) = true at h
          cases hc : chkR N a b k x y z w with
          | false => rw [hc] at h; exact absurd h Bool.false_ne_true
          | true =>
            rw [hc] at h
            have h1 := (chkR_sound hn hm hc).1
            have h2 := mul_nonneg hl (ih h)
            rw [eT, eT, eT, eT]
            linarith

/-! ### Polynomials on rectangles: homogeneous in `(a, b)` and in `(c, d)`

Row `i` of `P = [R₀, …, R_k]` is a binary form in `(a, b)` and is multiplied by `c^(k-i) d^i`.  An
empty row is zero. -/

/-- `(β b + α a) · P` -/
def mapB (β α : ℤ) (P : List (List ℤ)) : List (List ℤ) :=
  List.rec [] (fun r _ ih => List.casesOn (motive := fun _ => List ℤ) r [] (fun _ _ =>
    mulB β α r 0) :: ih) P

/-- `c · P` -/
def mulC (P : List (List ℤ)) : List (List ℤ) := List.rec [[]] (fun r _ ih => r :: ih) P

/-- `d · P` -/
def mulD (P : List (List ℤ)) : List (List ℤ) := [] :: P

/-- Multiplication by `c³ ℓ₀ + c² d ℓ₁ + c d² ℓ₂ + d³ ℓ₃` with `ℓ_j = β_j b + α_j a`. -/
def mulV (β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ : ℤ) (P : List (List ℤ)) : List (List ℤ) :=
  addT (mulC (mulC (mulC (mapB β₀ α₀ P)))) (mulD (addT (mulC (mulC (mapB β₁ α₁ P)))
    (mulD (addT (mulC (mapB β₂ α₂ P)) (mulD (mapB β₃ α₃ P))))))

/-- The value of such a polynomial. -/
def eP (a b c d : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | r :: rs => eB a b r * c ^ rs.length + d * eP a b c d rs

/-- Every row is empty or has length `k`. -/
def Rect (P : List (List ℤ)) (k : ℕ) : Prop := ∀ r ∈ P, r = [] ∨ r.length = k

variable {a b c d : ℝ}

lemma addR_rect {r s : List ℤ} {k : ℕ} (hr : r = [] ∨ r.length = k) (hs : s = [] ∨ s.length = k) :
    (addR r s = [] ∨ (addR r s).length = k) ∧ eB n m (addR r s) = eB n m r + eB n m s := by
  rcases hr with rfl | hr
  · exact ⟨hs, by rw [addR_nil_left, eB, zero_add]⟩
  · rcases hs with rfl | hs
    · exact ⟨by rw [addR_nil_right]; exact Or.inr hr, by rw [addR_nil_right]; simp [eB]⟩
    · have h : r.length = s.length := hr.trans hs.symm
      exact ⟨Or.inr ((length_addR h).trans hr), eB_addR h⟩

lemma rect_cons {r : List ℤ} {P : List (List ℤ)} {k : ℕ} :
    Rect (r :: P) k ↔ (r = [] ∨ r.length = k) ∧ Rect P k := by simp [Rect]

lemma rect_mapB (β α : ℤ) {P : List (List ℤ)} {k : ℕ} (hP : Rect P k) :
    Rect (mapB β α P) (k + 1) ∧ (mapB β α P).length = P.length ∧
      eP a b c d (mapB β α P) = (β * b + α * a) * eP a b c d P := by
  induction P with
  | nil => exact ⟨by simp [Rect, mapB], rfl, by simp [mapB, eP]⟩
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := rect_cons.mp hP
    obtain ⟨h1, h2, h3⟩ := ih hrs
    cases r with
    | nil =>
      change Rect ([] :: mapB β α rs) (k + 1) ∧ (mapB β α rs).length + 1 = rs.length + 1 ∧
        eB a b [] * c ^ (mapB β α rs).length + d * eP a b c d (mapB β α rs) = _
      refine ⟨rect_cons.mpr ⟨Or.inl rfl, h1⟩, by rw [h2], ?_⟩
      rw [h3, eP, eB]
      ring
    | cons x xs =>
      have hx : (x :: xs).length = k := by simpa using hr
      change Rect (mulB β α (x :: xs) 0 :: mapB β α rs) (k + 1) ∧ (mapB β α rs).length + 1 =
        rs.length + 1 ∧
        eB a b (mulB β α (x :: xs) 0) * c ^ (mapB β α rs).length + d * eP a b c d (mapB β α rs) = _
      refine ⟨rect_cons.mpr ⟨Or.inr (by rw [length_mulB, hx]), h1⟩, by rw [h2], ?_⟩
      rw [h3, h2, eB_mulB, eP]
      push_cast
      ring

lemma rect_mulC {P : List (List ℤ)} {k : ℕ} (hP : Rect P k) :
    Rect (mulC P) k ∧ (mulC P).length = P.length + 1 ∧ eP a b c d (mulC P) = c * eP a b c d P := by
  induction P with
  | nil => exact ⟨by simp [Rect, mulC], rfl, by simp [mulC, eP, eB]⟩
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := rect_cons.mp hP
    obtain ⟨h1, h2, h3⟩ := ih hrs
    change Rect (r :: mulC rs) k ∧ (mulC rs).length + 1 = rs.length + 1 + 1 ∧
      eB a b r * c ^ (mulC rs).length + d * eP a b c d (mulC rs) = _
    refine ⟨rect_cons.mpr ⟨hr, h1⟩, by rw [h2], ?_⟩
    rw [h3, h2, eP]
    ring

lemma rect_mulD {P : List (List ℤ)} {k : ℕ} (hP : Rect P k) :
    Rect (mulD P) k ∧ (mulD P).length = P.length + 1 ∧ eP a b c d (mulD P) = d * eP a b c d P :=
  ⟨rect_cons.mpr ⟨Or.inl rfl, hP⟩, rfl, by simp [mulD, eP, eB]⟩

lemma rect_addT {P R : List (List ℤ)} {k : ℕ} (hP : Rect P k) (hR : Rect R k) (h : P.length =
    R.length) :
    Rect (addT P R) k ∧ (addT P R).length = P.length ∧ eP a b c d (addT P R) = eP a b c d P + eP a
      b c d R := by
  induction P generalizing R with
  | nil =>
    have : R = [] := List.length_eq_zero_iff.mp h.symm
    subst this
    exact ⟨hR, rfl, by simp [addT, eP]⟩
  | cons r rs ih =>
    cases R with
    | nil => simp at h
    | cons s ss =>
      have h' : rs.length = ss.length := by simpa using h
      obtain ⟨hr, hrs⟩ := rect_cons.mp hP
      obtain ⟨hs, hss⟩ := rect_cons.mp hR
      obtain ⟨h1, h2, h3⟩ := ih hrs hss h'
      obtain ⟨h4, h5⟩ := addR_rect (n := a) (m := b) hr hs
      change Rect (addR r s :: addT rs ss) k ∧ (addT rs ss).length + 1 = rs.length + 1 ∧
        eB a b (addR r s) * c ^ (addT rs ss).length + d * eP a b c d (addT rs ss) = _
      refine ⟨rect_cons.mpr ⟨h4, h1⟩, by rw [h2], ?_⟩
      rw [h3, h2, h5, eP, eP, ← h']
      ring

lemma rect_smulT (q : ℤ) {P : List (List ℤ)} {k : ℕ} (hP : Rect P k) :
    Rect (smulT q P) k ∧ (smulT q P).length = P.length ∧ eP a b c d (smulT q P) = q * eP a b c d P
      := by
  induction P with
  | nil => exact ⟨hP, rfl, by simp [smulT, eP]⟩
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := rect_cons.mp hP
    obtain ⟨h1, h2, h3⟩ := ih hrs
    change Rect (smulR q r :: smulT q rs) k ∧ (smulT q rs).length + 1 = rs.length + 1 ∧
      eB a b (smulR q r) * c ^ (smulT q rs).length + d * eP a b c d (smulT q rs) = _
    refine ⟨rect_cons.mpr ⟨?_, h1⟩, by rw [h2], ?_⟩
    · rcases hr with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (by rw [length_smulR, hr])
    · rw [h3, h2, eB_smulR, eP]
      ring

/-- The value of the linear factor of `mulV`. -/
def lV (a b c d : ℝ) (β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ : ℤ) : ℝ :=
  c ^ 3 * (β₀ * b + α₀ * a) + c ^ 2 * d * (β₁ * b + α₁ * a) + c * d ^ 2 * (β₂ * b + α₂ * a) + d ^ 3
    * (β₃ * b + α₃ * a)

lemma rect_mulV (β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ : ℤ) {P : List (List ℤ)} {k : ℕ} (hP : Rect P k) :
    Rect (mulV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ P) (k + 1) ∧ (mulV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ P).length =
      P.length + 3 ∧
      eP a b c d (mulV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ P) = lV a b c d β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ * eP a b c d
        P := by
  obtain ⟨u1, u2, u3⟩ := rect_mapB (a := a) (b := b) (c := c) (d := d) β₀ α₀ hP
  obtain ⟨u1, v2, v3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) u1
  obtain ⟨u1, w2, w3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) u1
  obtain ⟨u1, x2, x3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) u1
  obtain ⟨p1, p2, p3⟩ := rect_mapB (a := a) (b := b) (c := c) (d := d) β₁ α₁ hP
  obtain ⟨p1, q2, q3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) p1
  obtain ⟨p1, r2, r3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) p1
  obtain ⟨s1, s2, s3⟩ := rect_mapB (a := a) (b := b) (c := c) (d := d) β₂ α₂ hP
  obtain ⟨s1, t2, t3⟩ := rect_mulC (a := a) (b := b) (c := c) (d := d) s1
  obtain ⟨f1, f2, f3⟩ := rect_mapB (a := a) (b := b) (c := c) (d := d) β₃ α₃ hP
  obtain ⟨f1, g2, g3⟩ := rect_mulD (a := a) (b := b) (c := c) (d := d) f1
  obtain ⟨h1, h2, h3⟩ := rect_addT (a := a) (b := b) (c := c) (d := d) s1 f1 (by omega)
  obtain ⟨h1, i2, i3⟩ := rect_mulD (a := a) (b := b) (c := c) (d := d) h1
  obtain ⟨j1, j2, j3⟩ := rect_addT (a := a) (b := b) (c := c) (d := d) p1 h1 (by omega)
  obtain ⟨j1, k2, k3⟩ := rect_mulD (a := a) (b := b) (c := c) (d := d) j1
  obtain ⟨l1, l2, l3⟩ := rect_addT (a := a) (b := b) (c := c) (d := d) u1 j1 (by omega)
  refine ⟨l1, l2.trans (by omega), l3.trans ?_⟩
  rw [x3, w3, v3, u3, k3, j3, r3, q3, p3, i3, h3, t3, s3, g3, f3, lV]
  ring

/-- `q₁ σ P, q₂ σ² P, …` for the factor `σ` of `mulV` with `ℓ_j = e_j (a + b)`. -/
def qpowsV (e₀ e₁ e₂ e₃ : ℤ) (qs : List ℤ) : List (List ℤ) → List (List (List ℤ)) :=
  List.rec (motive := fun _ => List (List ℤ) → List (List (List ℤ))) (fun _ => [])
    (fun q _ ih P => smulT q (mulV e₀ e₀ e₁ e₁ e₂ e₂ e₃ e₃ P) :: ih (mulV e₀ e₀ e₁ e₁ e₂ e₂ e₃ e₃
      P)) qs

/-- Horner's rule with the factor of `mulV`. -/
def compV (β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ : ℤ) (Rs : List (List (List ℤ))) : List (List ℤ) → List (List ℤ)
    :=
  List.rec (motive := fun _ => List (List ℤ) → List (List ℤ)) (fun T => T)
    (fun R _ ih T => ih (addT (mulV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ T) R)) Rs

lemma rect_compV (β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ e₀ e₁ e₂ e₃ : ℤ) (qs : List ℤ) {P T : List (List ℤ)} {k :
    ℕ} (hP : Rect P k)
    (hT : Rect T k) (h : P.length = T.length) :
    eP a b c d (compV β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ (qpowsV e₀ e₁ e₂ e₃ qs P) T) =
      hv (lV a b c d β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃) (lV a b c d e₀ e₀ e₁ e₁ e₂ e₂ e₃ e₃) qs (eP a b c d
        P) (eP a b c d T) := by
  induction qs generalizing P T k with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a1, a2, a3⟩ := rect_mulV (a := a) (b := b) (c := c) (d := d) e₀ e₀ e₁ e₁ e₂ e₂ e₃ e₃ hP
    obtain ⟨b1, b2, b3⟩ := rect_mulV (a := a) (b := b) (c := c) (d := d) β₀ α₀ β₁ α₁ β₂ α₂ β₃ α₃ hT
    obtain ⟨c1, c2, c3⟩ := rect_smulT (a := a) (b := b) (c := c) (d := d) q a1
    obtain ⟨d1, d2, d3⟩ := rect_addT (a := a) (b := b) (c := c) (d := d) b1 c1 (by omega)
    refine (ih a1 d1 (by omega)).trans ?_
    rw [d3, b3, c3, a3, hv]

lemma chkP_sound {N p q k : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) {P₁ P₂ P₃ P₄ :
    List (List ℤ)}
    (h : chkT N p q k P₁ P₂ P₃ P₄ = true) :
    0 ≤ N * eP a b c d P₁ + p * eP a b c d P₂ + q * eP a b c d P₃ + k * eP a b c d P₄ ∧ P₂.length =
      P₁.length ∧
      P₃.length = P₁.length ∧ P₄.length = P₁.length := by
  induction P₁ generalizing P₂ P₃ P₄ with
  | nil =>
    cases P₂ with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      cases P₃ with
      | cons => exact absurd h Bool.false_ne_true
      | nil =>
        cases P₄ with
        | cons => exact absurd h Bool.false_ne_true
        | nil => simp [eP]
  | cons x xs ih =>
    cases P₂ with
    | nil => exact absurd h Bool.false_ne_true
    | cons y ys =>
      cases P₃ with
      | nil => exact absurd h Bool.false_ne_true
      | cons z zs =>
        cases P₄ with
        | nil => exact absurd h Bool.false_ne_true
        | cons w ws =>
          change Bool.casesOn (motive := fun _ => Bool) (chkR N p q k x y z w) false (chkT N p q k
            xs ys zs ws) = true at h
          cases hcc : chkR N p q k x y z w with
          | false => rw [hcc] at h; exact absurd h Bool.false_ne_true
          | true =>
            rw [hcc] at h
            obtain ⟨h1, h2, h3, h4⟩ := ih h
            have h5 := mul_nonneg (chkR_sound ha hb hcc).1 (pow_nonneg hc xs.length)
            have h6 := mul_nonneg hd h1
            refine ⟨?_, by simp [h2], by simp [h3], by simp [h4]⟩
            rw [eP, eP, eP, eP, h2, h3, h4]
            linarith

end

end MatchingCertificate
