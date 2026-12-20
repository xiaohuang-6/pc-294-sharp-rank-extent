import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# PC-000294: Improved Upper Exponent for Exact Stabilizer Rank of Magic States

This self-contained Lean 4.35.0 proof establishes `PC000294.exactRank_improvedUpperExponent`:
there exists `a < log 3 / (4 * log 2)` such that for all sufficiently large `n`,
`hadamardMagicPower n` admits a stabilizer expansion of rank at most `2 ^ (a * n)`.

## Attribution

The proof formalizes the recursive polynomial-interpolation construction of:
Tang, Zhu, Bai, and Wang, *Improved upper bounds on stabilizer rank* (`arXiv:2612.26983v1`),
adapted with the following explicit rational / pure-tail parameter simplification:
- Magic/Pauli contraction factor `q = 19 / 25`, face slack `c = 17 / 1000` (`1 - c = 983 / 1000`),
  face expansion base `q_F = 760 / 983` (`1339 ≤ (983 / 760) ^ 28`, `C_F = 2 ^ 28`);
- Exponent threshold `b = log (25 / 19) / log 2 < log 3 / (4 * log 2)` (via `25 ^ 4 < 3 * 19 ^ 4`);
- Pure-tail density analysis with `η = 1 / 1000`, `k₀ = 9`, `ρ_tail = 7.9`, `K_cap = 2000`,
  `ε = 1 / 20000`, and `C_Z = 240 * 140000 ^ 5`;
- Formal power series (`PowerSeries ℂ`) branches for the trace/balanced interpolation lemma
  (avoiding complex-analytic branch cuts), and `Finset.exists_le_of_sum_le` for the probabilistic
  expectation bound over random mask layouts.
-/


namespace PC000294

open scoped BigOperators Matrix

set_option autoImplicit false

abbrev BitString (n : ℕ) := Fin n → Bool
abbrev QubitVector (n : ℕ) := BitString n → ℂ
abbrev QubitMatrix (n : ℕ) := Matrix (BitString n) (BitString n) ℂ

/-- The matrix of `i^phase X^flip Z^sign` in the computational basis. -/
noncomputable def pauliMatrix {n : ℕ} (phase : Fin 4) (flip sign : BitString n) :
    QubitMatrix n := fun row col =>
  if row = (fun q => col q ^^ flip q) then
    Complex.I ^ phase.val * ∏ q : Fin n, (if sign q && col q then (-1 : ℂ) else 1)
  else 0

def IsPauli {n : ℕ} (P : QubitMatrix n) : Prop :=
  ∃ (phase : Fin 4) (flip sign : BitString n), P = pauliMatrix phase flip sign

/-- A unitary normalizing the whole Pauli group by conjugation. -/
def IsClifford {n : ℕ} (U : QubitMatrix n) : Prop :=
  U ∈ Matrix.unitaryGroup (BitString n) ℂ ∧
    ∀ P : QubitMatrix n, IsPauli (U * P * Uᴴ) ↔ IsPauli P

def IsStabilizer {n : ℕ} (ψ : QubitVector n) : Prop :=
  ∃ U : QubitMatrix n, IsClifford U ∧ ψ = fun x => U x (fun _ => false)

/-- Existence of an exact expansion with `k` stabilizer summands and complex coefficients. -/
def HasStabilizerExpansion {n : ℕ} (ψ : QubitVector n) (k : ℕ) : Prop :=
  ∃ (coeff : Fin k → ℂ) (state : Fin k → QubitVector n),
    (∀ j, IsStabilizer (state j)) ∧
    ∀ x, ψ x = ∑ j : Fin k, coeff j * state j x

/-- The tensor power of the normalized Hadamard +1 eigenstate. -/
noncomputable def hadamardMagicPower (n : ℕ) : QubitVector n := fun x =>
  ↑(∏ q : Fin n, if x q then Real.sin (Real.pi / 8) else Real.cos (Real.pi / 8))

noncomputable def euclideanDistance {n : ℕ} (ψ φ : QubitVector n) : ℝ :=
  Real.sqrt (∑ x : BitString n, ‖ψ x - φ x‖ ^ 2)

end PC000294


-- ===== Part A: Stabilizer and Clifford algebra =====
section

namespace PC000294.Stab

open scoped BigOperators Matrix
open PC000294

set_option autoImplicit false

/-! ## Section 1: Pauli matrices and Clifford closure -/

lemma pauliMatrix_apply {n : ℕ} (phase : Fin 4) (flip sign : BitString n)
    (row col : BitString n) :
    pauliMatrix phase flip sign row col =
      if row = (fun q => col q ^^ flip q) then
        Complex.I ^ phase.val * ∏ q : Fin n, (if sign q && col q then (-1 : ℂ) else 1)
      else 0 := rfl

lemma pauliSign_mul {n : ℕ} (s₁ s₂ col : BitString n) :
    (∏ q : Fin n, (if s₁ q && col q then (-1 : ℂ) else 1)) *
    (∏ q : Fin n, (if s₂ q && col q then (-1 : ℂ) else 1)) =
    ∏ q : Fin n, (if (s₁ q ^^ s₂ q) && col q then (-1 : ℂ) else 1) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  cases s₁ q <;> cases s₂ q <;> cases col q <;> norm_num

lemma pauliSign_xor_col {n : ℕ} (s col f : BitString n) :
    (∏ q : Fin n, (if s q && (col q ^^ f q) then (-1 : ℂ) else 1)) =
    (∏ q : Fin n, (if s q && f q then (-1 : ℂ) else 1)) *
    (∏ q : Fin n, (if s q && col q then (-1 : ℂ) else 1)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  cases s q <;> cases col q <;> cases f q <;> norm_num

lemma pauliSign_eq_pow_neg_one {n : ℕ} (s f : BitString n) :
    (∏ q : Fin n, (if s q && f q then (-1 : ℂ) else 1)) =
      (-1 : ℂ) ^ (Finset.univ.filter (fun q => s q && f q)).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma neg_one_pow_eq_I_pow (k : ℕ) :
    (-1 : ℂ) ^ k = Complex.I ^ (2 * k) := by
  rw [show (-1 : ℂ) = Complex.I ^ 2 by simp [Complex.I_sq], ← pow_mul]

lemma I_pow_mod_four (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k :=
  (Complex.I_pow_eq_pow_mod k).symm

lemma pauliMatrix_mul {n : ℕ} (p₁ p₂ : Fin 4) (f₁ f₂ s₁ s₂ : BitString n) :
    ∃ p₃ : Fin 4,
      pauliMatrix p₁ f₁ s₁ * pauliMatrix p₂ f₂ s₂ =
        pauliMatrix p₃ (fun q => f₁ q ^^ f₂ q) (fun q => s₁ q ^^ s₂ q) := by
  let k := (Finset.univ.filter (fun q => s₁ q && f₂ q)).card
  refine ⟨⟨(p₁.val + p₂.val + 2 * k) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext row col
  simp only [Matrix.mul_apply, pauliMatrix_apply]
  have hsum :
      ∑ mid : BitString n,
        (if row = fun q => mid q ^^ f₁ q then
            Complex.I ^ p₁.val * ∏ q, if s₁ q && mid q then (-1 : ℂ) else 1 else 0) *
        (if mid = fun q => col q ^^ f₂ q then
            Complex.I ^ p₂.val * ∏ q, if s₂ q && col q then (-1 : ℂ) else 1 else 0) =
      (if row = fun q => (col q ^^ f₂ q) ^^ f₁ q then
          (Complex.I ^ p₁.val * ∏ q, if s₁ q && (col q ^^ f₂ q) then (-1 : ℂ) else 1) *
          (Complex.I ^ p₂.val * ∏ q, if s₂ q && col q then (-1 : ℂ) else 1)
       else 0) := by
    rw [Finset.sum_eq_single (fun q => col q ^^ f₂ q)]
    · simp
    · intro mid _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hfun : (fun q => (col q ^^ f₂ q) ^^ f₁ q) = (fun q => col q ^^ (f₁ q ^^ f₂ q)) := by
    funext q; cases col q <;> cases f₁ q <;> cases f₂ q <;> rfl
  rw [hfun]
  split_ifs with h
  · rw [pauliSign_xor_col s₁ col f₂, pauliSign_eq_pow_neg_one s₁ f₂, neg_one_pow_eq_I_pow k]
    calc (Complex.I ^ p₁.val * (Complex.I ^ (2 * k) *
            ∏ q, if s₁ q && col q then (-1 : ℂ) else 1)) *
          (Complex.I ^ p₂.val * ∏ q, if s₂ q && col q then (-1 : ℂ) else 1)
        = (Complex.I ^ p₁.val * Complex.I ^ p₂.val * Complex.I ^ (2 * k)) *
          ((∏ q, if s₁ q && col q then (-1 : ℂ) else 1) *
           (∏ q, if s₂ q && col q then (-1 : ℂ) else 1)) := by ring
      _ = Complex.I ^ ((p₁.val + p₂.val + 2 * k) % 4) *
          ∏ q, if (s₁ q ^^ s₂ q) && col q then (-1 : ℂ) else 1 := by
          rw [pauliSign_mul, ← pow_add, ← pow_add, I_pow_mod_four]
  · rfl

lemma isPauli_mul {n : ℕ} {P Q : QubitMatrix n} (hP : IsPauli P) (hQ : IsPauli Q) :
    IsPauli (P * Q) := by
  rcases hP with ⟨p₁, f₁, s₁, rfl⟩
  rcases hQ with ⟨p₂, f₂, s₂, rfl⟩
  rcases pauliMatrix_mul p₁ p₂ f₁ f₂ s₁ s₂ with ⟨p₃, h⟩
  exact ⟨p₃, _, _, h⟩

lemma isPauli_one {n : ℕ} : IsPauli (1 : QubitMatrix n) := by
  refine ⟨0, fun _ => false, fun _ => false, ?_⟩
  ext row col
  simp [Matrix.one_apply, pauliMatrix_apply]

lemma isPauli_I_smul {n : ℕ} {P : QubitMatrix n} (hP : IsPauli P) :
    IsPauli (Complex.I • P) := by
  rcases hP with ⟨p, f, s, rfl⟩
  refine ⟨⟨(p.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, f, s, ?_⟩
  ext row col
  simp only [Matrix.smul_apply, smul_eq_mul, pauliMatrix_apply]
  split_ifs
  · rw [← mul_assoc, mul_comm Complex.I (Complex.I ^ p.val), ← pow_succ, I_pow_mod_four]
  · simp

lemma isPauli_I_pow_smul {n : ℕ} (k : ℕ) {P : QubitMatrix n} (hP : IsPauli P) :
    IsPauli ((Complex.I ^ k) • P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ, mul_smul]
    rw [show Complex.I ^ k • Complex.I • P = Complex.I • (Complex.I ^ k • P) by
      rw [smul_smul, mul_comm, ← smul_smul]]
    exact isPauli_I_smul ih

/-- Single-qubit X on qubit `q`. -/
noncomputable def pauliX {n : ℕ} (q : Fin n) : QubitMatrix n :=
  pauliMatrix 0 (fun r => decide (r = q)) (fun _ => false)

/-- Single-qubit Z on qubit `q`. -/
noncomputable def pauliZ {n : ℕ} (q : Fin n) : QubitMatrix n :=
  pauliMatrix 0 (fun _ => false) (fun r => decide (r = q))

lemma isPauli_pauliX {n : ℕ} (q : Fin n) : IsPauli (pauliX q) := ⟨0, _, _, rfl⟩
lemma isPauli_pauliZ {n : ℕ} (q : Fin n) : IsPauli (pauliZ q) := ⟨0, _, _, rfl⟩

/-- Decomposition of any Pauli matrix into `i^phase * (∏ X_q) * (∏ Z_q)`. -/
lemma pauliMatrix_eq_I_mul_X_mul_Z {n : ℕ} (phase : Fin 4) (flip sign : BitString n) :
    pauliMatrix phase flip sign =
      Complex.I ^ phase.val •
        (pauliMatrix 0 flip (fun _ => false) * pauliMatrix 0 (fun _ => false) sign) := by
  ext row col
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, pauliMatrix_apply]
  rw [Finset.sum_eq_single col]
  · simp
  · intro mid _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliMatrix_flip_cons {n : ℕ} (f : BitString n) (q : Fin n) (hq : f q = false) :
    pauliX q * pauliMatrix 0 f (fun _ => false) =
      pauliMatrix 0 (fun r => f r || decide (r = q)) (fun _ => false) := by
  ext row col
  simp only [Matrix.mul_apply, pauliX, pauliMatrix_apply, Fin.val_zero, pow_zero, one_mul,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one]
  have hfun : (fun r => (col r ^^ f r) ^^ decide (r = q)) =
      (fun r => col r ^^ (f r || decide (r = q))) := by
    funext r
    by_cases hr : r = q
    · subst hr; simp [hq]
    · simp [hr]
  rw [Finset.sum_eq_single (fun r => col r ^^ f r)]
  · change (if row = fun r => (col r ^^ f r) ^^ decide (r = q) then (1 : ℂ) else 0) * _ = _
    rw [hfun]; simp
  · intro mid _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliMatrix_sign_cons {n : ℕ} (s : BitString n) (q : Fin n) (hq : s q = false) :
    pauliZ q * pauliMatrix 0 (fun _ => false) s =
      pauliMatrix 0 (fun _ => false) (fun r => s r || decide (r = q)) := by
  ext row col
  simp only [Matrix.mul_apply, pauliZ, pauliMatrix_apply, Fin.val_zero, pow_zero, one_mul,
    Bool.xor_false]
  rw [Finset.sum_eq_single col]
  · simp only [↓reduceIte]
    split_ifs with h
    · rw [Finset.prod_eq_single q (fun r _ hr => by simp [hr]) (by simp)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun r => if (s r || decide (r = q)) && col r then (-1 : ℂ) else 1) (Finset.mem_univ q)]
      conv_lhs =>
        arg 2
        rw [← Finset.mul_prod_erase Finset.univ
          (fun r => if s r && col r then (-1 : ℂ) else 1) (Finset.mem_univ q)]
      simp only [hq, decide_true, Bool.false_or, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ q := (Finset.mem_erase.mp hr).1
      simp [hne]
    · simp
  · intro mid _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pauliMatrix_zero_flip_eq_listProd {n : ℕ} (s : Finset (Fin n)) :
    pauliMatrix 0 (fun q => decide (q ∈ s)) (fun _ => false) =
      (s.toList.map pauliX).prod := by
  classical
  have haux : ∀ l : List (Fin n), l.Nodup →
      pauliMatrix 0 (fun q => decide (q ∈ l)) (fun _ => false) = (l.map pauliX).prod := by
    intro l hnd
    induction l with
    | nil =>
      simp only [List.not_mem_nil, decide_false, List.map_nil, List.prod_nil]
      ext row col; simp [Matrix.one_apply, pauliMatrix_apply]
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ← ih hnd.2]
      rw [pauliMatrix_flip_cons _ a (by simp [hnd.1])]
      congr 1; funext q; simp [Bool.or_comm]
  have h := haux s.toList s.nodup_toList
  convert h using 2
  funext q; simp [Finset.mem_toList]

lemma pauliMatrix_zero_sign_eq_listProd {n : ℕ} (s : Finset (Fin n)) :
    pauliMatrix 0 (fun _ => false) (fun q => decide (q ∈ s)) =
      (s.toList.map pauliZ).prod := by
  classical
  have haux : ∀ l : List (Fin n), l.Nodup →
      pauliMatrix 0 (fun _ => false) (fun q => decide (q ∈ l)) = (l.map pauliZ).prod := by
    intro l hnd
    induction l with
    | nil =>
      simp only [List.not_mem_nil, decide_false, List.map_nil, List.prod_nil]
      ext row col; simp [Matrix.one_apply, pauliMatrix_apply]
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ← ih hnd.2]
      rw [pauliMatrix_sign_cons _ a (by simp [hnd.1])]
      congr 1; funext q; simp [Bool.or_comm]
  have h := haux s.toList s.nodup_toList
  convert h using 2
  funext q; simp [Finset.mem_toList]

/-- Unitary matrix preserves Pauli group if it preserves all single-qubit X_q and Z_q. -/
lemma isPauli_conj_of_generators {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hX : ∀ q : Fin n, IsPauli (U * pauliX q * Uᴴ))
    (hZ : ∀ q : Fin n, IsPauli (U * pauliZ q * Uᴴ)) :
    ∀ P : QubitMatrix n, IsPauli P → IsPauli (U * P * Uᴴ) := by
  have hmul_inv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj_mul : ∀ A B : QubitMatrix n,
      U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := fun A B => by
    calc U * (A * B) * Uᴴ
        = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hmul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp [Matrix.mul_assoc]
  have hconj_one : U * 1 * Uᴴ = 1 := by
    rw [Matrix.mul_one]; exact Matrix.mem_unitaryGroup_iff.mp hU
  have hconj_list : ∀ l : List (QubitMatrix n),
      (∀ M ∈ l, IsPauli (U * M * Uᴴ)) → IsPauli (U * l.prod * Uᴴ) := by
    intro l hl
    induction l with
    | nil => rw [List.prod_nil, hconj_one]; exact isPauli_one
    | cons a t ih =>
      rw [List.prod_cons, hconj_mul]
      exact isPauli_mul (hl a (by simp)) (ih (fun M hM => hl M (by simp [hM])))
  intro P ⟨phase, flip, sign, hP⟩
  subst hP
  rw [pauliMatrix_eq_I_mul_X_mul_Z, Matrix.mul_smul, Matrix.smul_mul]
  apply isPauli_I_pow_smul
  rw [hconj_mul]
  apply isPauli_mul
  · have hflip : flip = fun q => decide (q ∈ Finset.univ.filter (fun q => flip q = true)) := by
      funext q; cases h : flip q <;> simp [h]
    rw [hflip, pauliMatrix_zero_flip_eq_listProd]
    exact hconj_list _ (fun M hM => by
      rcases List.mem_map.mp hM with ⟨q, _, rfl⟩; exact hX q)
  · have hsign : sign = fun q => decide (q ∈ Finset.univ.filter (fun q => sign q = true)) := by
      funext q; cases h : sign q <;> simp [h]
    rw [hsign, pauliMatrix_zero_sign_eq_listProd]
    exact hconj_list _ (fun M hM => by
      rcases List.mem_map.mp hM with ⟨q, _, rfl⟩; exact hZ q)

lemma isClifford_of_generators {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hX : ∀ q : Fin n, IsPauli (U * pauliX q * Uᴴ))
    (hZ : ∀ q : Fin n, IsPauli (U * pauliZ q * Uᴴ))
    (hX' : ∀ q : Fin n, IsPauli (Uᴴ * pauliX q * U))
    (hZ' : ∀ q : Fin n, IsPauli (Uᴴ * pauliZ q * U)) :
    IsClifford U := by
  refine ⟨hU, fun P => ⟨fun h => ?_, isPauli_conj_of_generators hU hX hZ P⟩⟩
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hrec := isPauli_conj_of_generators hU'
    (by simpa [Matrix.conjTranspose_conjTranspose] using hX')
    (by simpa [Matrix.conjTranspose_conjTranspose] using hZ')
    (U * P * Uᴴ) h
  have hmul : Uᴴ * (U * P * Uᴴ) * Uᴴᴴ = P := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hinv : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    calc Uᴴ * (U * P * Uᴴ) * U = (Uᴴ * U) * P * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = P := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
  rwa [hmul] at hrec

lemma isClifford_one {n : ℕ} : IsClifford (1 : QubitMatrix n) :=
  ⟨one_mem _, fun _ => by simp⟩

lemma isClifford_mul {n : ℕ} {U V : QubitMatrix n} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun P => ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc IsPauli ((U * V) * P * (Vᴴ * Uᴴ))
      ↔ IsPauli (U * (V * P * Vᴴ) * Uᴴ) := by simp [Matrix.mul_assoc]
    _ ↔ IsPauli (V * P * Vᴴ) := hU.2 _
    _ ↔ IsPauli P := hV.2 _

lemma isClifford_conjTranspose {n : ℕ} {U : QubitMatrix n} (hU : IsClifford U) :
    IsClifford Uᴴ := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
  refine ⟨hU', fun P => ?_⟩
  have hback : U * (Uᴴ * P * U) * Uᴴ = P := by
    have hinv : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
    calc U * (Uᴴ * P * U) * Uᴴ = (U * Uᴴ) * P * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = P := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.conjTranspose_conjTranspose, ← hU.2 (Uᴴ * P * U), hback]

/-! ## Section 2: Reindexing (qubit equivalences) and tensor products -/

def bitEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : BitString m ≃ BitString n where
  toFun x q := x (e.symm q)
  invFun y q := y (e q)
  left_inv x := by funext q; simp
  right_inv y := by funext q; simp

def qubitEquivMat {m n : ℕ} (e : Fin m ≃ Fin n) (U : QubitMatrix m) : QubitMatrix n :=
  Matrix.reindex (bitEquiv e) (bitEquiv e) U

def qubitEquivVec {m n : ℕ} (e : Fin m ≃ Fin n) (ψ : QubitVector m) : QubitVector n :=
  fun y => ψ (fun q => y (e q))

lemma isPauli_qubitEquivMat {m n : ℕ} (e : Fin m ≃ Fin n) {P : QubitMatrix m} (hP : IsPauli P) :
    IsPauli (qubitEquivMat e P) := by
  rcases hP with ⟨phase, flip, sign, rfl⟩
  refine ⟨phase, fun q => flip (e.symm q), fun q => sign (e.symm q), ?_⟩
  ext row col
  simp only [qubitEquivMat, Matrix.reindex_apply, Matrix.submatrix_apply, bitEquiv,
    Equiv.coe_fn_symm_mk, pauliMatrix_apply]
  have heq : ((fun q => row (e q)) = fun q => col (e q) ^^ flip q) ↔
      (row = fun q => col q ^^ flip (e.symm q)) := by
    constructor
    · intro h; funext q; have := congr_fun h (e.symm q); simpa using this
    · intro h; funext q; have := congr_fun h (e q); simpa using this
  have hprod : (∏ q : Fin m, if sign q && col (e q) then (-1 : ℂ) else 1) =
      ∏ q : Fin n, if sign (e.symm q) && col q then (-1 : ℂ) else 1 :=
    Fintype.prod_equiv e _ _ (fun q => by simp)
  rw [if_congr heq rfl rfl, hprod]

lemma qubitEquivMat_mul {m n : ℕ} (e : Fin m ≃ Fin n) (A B : QubitMatrix m) :
    qubitEquivMat e (A * B) = qubitEquivMat e A * qubitEquivMat e B := by
  ext row col
  simp only [qubitEquivMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (bitEquiv e) _ _ (fun _ => by simp)

lemma qubitEquivMat_conjTranspose {m n : ℕ} (e : Fin m ≃ Fin n) (A : QubitMatrix m) :
    qubitEquivMat e Aᴴ = (qubitEquivMat e A)ᴴ := by
  ext row col; simp [qubitEquivMat]

lemma isClifford_qubitEquivMat {m n : ℕ} (e : Fin m ≃ Fin n) {U : QubitMatrix m}
    (hU : IsClifford U) : IsClifford (qubitEquivMat e U) := by
  have hunit : qubitEquivMat e U ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← qubitEquivMat_conjTranspose,
      ← qubitEquivMat_mul, show U * Uᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1]
    ext row col; simp [qubitEquivMat, Matrix.one_apply]
  refine ⟨hunit, fun P => ?_⟩
  have hback : qubitEquivMat e (qubitEquivMat e.symm P) = P := by
    ext row col; simp [qubitEquivMat, bitEquiv]
  have hback' : ∀ Q : QubitMatrix m, qubitEquivMat e.symm (qubitEquivMat e Q) = Q := fun Q => by
    ext row col; simp [qubitEquivMat, bitEquiv]
  constructor
  · intro h
    have h1 : qubitEquivMat e.symm (qubitEquivMat e U * P * (qubitEquivMat e U)ᴴ) =
        U * qubitEquivMat e.symm P * Uᴴ := by
      rw [← qubitEquivMat_conjTranspose, qubitEquivMat_mul, qubitEquivMat_mul, hback', hback']
    have h2 := isPauli_qubitEquivMat e.symm h
    rw [h1, hU.2] at h2
    rw [← hback]; exact isPauli_qubitEquivMat e h2
  · intro h
    have h1 : qubitEquivMat e (U * qubitEquivMat e.symm P * Uᴴ) =
        qubitEquivMat e U * P * (qubitEquivMat e U)ᴴ := by
      rw [qubitEquivMat_mul, qubitEquivMat_mul, qubitEquivMat_conjTranspose, hback]
    rw [← h1]
    exact isPauli_qubitEquivMat e ((hU.2 _).mpr (isPauli_qubitEquivMat e.symm h))

lemma isStabilizer_qubitEquivVec {m n : ℕ} (e : Fin m ≃ Fin n) {ψ : QubitVector m}
    (hψ : IsStabilizer ψ) : IsStabilizer (qubitEquivVec e ψ) := by
  rcases hψ with ⟨U, hU, rfl⟩
  exact ⟨qubitEquivMat e U, isClifford_qubitEquivMat e hU, by
    funext y; simp [qubitEquivVec, qubitEquivMat, bitEquiv]⟩

/-- Splitting `BitString (m + n)` into `BitString m × BitString n`. -/
def bitSplit (m n : ℕ) : BitString (m + n) ≃ BitString m × BitString n where
  toFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by funext k; refine Fin.addCases ?_ ?_ k <;> simp
  right_inv p := by ext i <;> simp

/-- Tensor product of qubit matrices. -/
def qubitKron {m n : ℕ} (A : QubitMatrix m) (B : QubitMatrix n) : QubitMatrix (m + n) :=
  fun row col =>
    A (bitSplit m n row).1 (bitSplit m n col).1 *
    B (bitSplit m n row).2 (bitSplit m n col).2

/-- Tensor product of qubit vectors. -/
def vecKron {m n : ℕ} (ψ : QubitVector m) (φ : QubitVector n) : QubitVector (m + n) :=
  fun x => ψ (bitSplit m n x).1 * φ (bitSplit m n x).2

lemma qubitKron_mul {m n : ℕ} (A₁ A₂ : QubitMatrix m) (B₁ B₂ : QubitMatrix n) :
    qubitKron A₁ B₁ * qubitKron A₂ B₂ = qubitKron (A₁ * A₂) (B₁ * B₂) := by
  ext row col
  simp only [Matrix.mul_apply, qubitKron]
  rw [← Equiv.sum_comp (bitSplit m n).symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma qubitKron_conjTranspose {m n : ℕ} (A : QubitMatrix m) (B : QubitMatrix n) :
    (qubitKron A B)ᴴ = qubitKron Aᴴ Bᴴ := by
  ext row col; simp [qubitKron, Matrix.conjTranspose_apply, mul_comm]

lemma qubitKron_one {m n : ℕ} :
    qubitKron (1 : QubitMatrix m) (1 : QubitMatrix n) = 1 := by
  ext row col
  simp only [qubitKron, Matrix.one_apply]
  have heq : row = col ↔ (bitSplit m n row).1 = (bitSplit m n col).1 ∧
      (bitSplit m n row).2 = (bitSplit m n col).2 := by
    rw [← Prod.ext_iff]; exact (bitSplit m n).injective.eq_iff.symm
  rw [if_congr heq rfl rfl]
  by_cases h1 : (bitSplit m n row).1 = (bitSplit m n col).1 <;>
    by_cases h2 : (bitSplit m n row).2 = (bitSplit m n col).2 <;> simp [h1, h2]

lemma isPauli_qubitKron {m n : ℕ} {P : QubitMatrix m} {Q : QubitMatrix n}
    (hP : IsPauli P) (hQ : IsPauli Q) : IsPauli (qubitKron P Q) := by
  rcases hP with ⟨p₁, f₁, s₁, rfl⟩
  rcases hQ with ⟨p₂, f₂, s₂, rfl⟩
  refine ⟨⟨(p₁.val + p₂.val) % 4, Nat.mod_lt _ (by omega)⟩,
    Fin.append f₁ f₂, Fin.append s₁ s₂, ?_⟩
  ext row col
  simp only [qubitKron, pauliMatrix_apply]
  have hrow : row = (fun q => col q ^^ Fin.append f₁ f₂ q) ↔
      (bitSplit m n row).1 = (fun i => (bitSplit m n col).1 i ^^ f₁ i) ∧
      (bitSplit m n row).2 = (fun j => (bitSplit m n col).2 j ^^ f₂ j) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · have := congr_fun h (Fin.castAdd n i); simpa [bitSplit] using this
      · have := congr_fun h (Fin.natAdd m j); simpa [bitSplit] using this
    · rintro ⟨h1, h2⟩
      funext k; refine Fin.addCases ?_ ?_ k
      · intro i; have := congr_fun h1 i; simpa [bitSplit] using this
      · intro j; have := congr_fun h2 j; simpa [bitSplit] using this
  have hprod :
      (∏ q : Fin (m + n), if Fin.append s₁ s₂ q && col q then (-1 : ℂ) else 1) =
      (∏ i : Fin m, if s₁ i && (bitSplit m n col).1 i then (-1 : ℂ) else 1) *
      (∏ j : Fin n, if s₂ j && (bitSplit m n col).2 j then (-1 : ℂ) else 1) := by
    rw [Fin.prod_univ_add]; simp [bitSplit]
  rw [if_congr hrow rfl rfl, hprod]
  by_cases h1 : (bitSplit m n row).1 = fun i => (bitSplit m n col).1 i ^^ f₁ i <;>
    by_cases h2 : (bitSplit m n row).2 = fun j => (bitSplit m n col).2 j ^^ f₂ j
  · simp only [h1, h2, and_self, ↓reduceIte, I_pow_mod_four, pow_add]; ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma pauliX_castAdd {m n : ℕ} (i : Fin m) :
    pauliX (Fin.castAdd n i) = qubitKron (pauliX i) (1 : QubitMatrix n) := by
  ext row col
  simp only [pauliX, qubitKron, pauliMatrix_apply, Matrix.one_apply, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one, Fin.val_zero, pow_zero, one_mul]
  have hcond : (row = fun r => col r ^^ decide (r = Fin.castAdd n i)) ↔
      (bitSplit m n row).1 = (fun r => (bitSplit m n col).1 r ^^ decide (r = i)) ∧
      (bitSplit m n row).2 = (bitSplit m n col).2 := by
    constructor
    · intro h; refine ⟨funext fun a => ?_, funext fun b => ?_⟩
      · have := congr_fun h (Fin.castAdd n a); simpa [bitSplit] using this
      · have := congr_fun h (Fin.natAdd m b)
        have hne : Fin.natAdd m b ≠ Fin.castAdd n i := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simpa [bitSplit, hne] using this
    · rintro ⟨h1, h2⟩; funext k; refine Fin.addCases ?_ ?_ k
      · intro a; have := congr_fun h1 a; simpa [bitSplit] using this
      · intro b; have := congr_fun h2 b
        have hne : Fin.natAdd m b ≠ Fin.castAdd n i := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simpa [bitSplit, hne] using this
  rw [if_congr hcond rfl rfl]
  by_cases h1 : (bitSplit m n row).1 = fun r => (bitSplit m n col).1 r ^^ decide (r = i) <;>
    by_cases h2 : (bitSplit m n row).2 = (bitSplit m n col).2 <;> simp [h1, h2]

private lemma pauliX_natAdd {m n : ℕ} (j : Fin n) :
    pauliX (Fin.natAdd m j) = qubitKron (1 : QubitMatrix m) (pauliX j) := by
  ext row col
  simp only [pauliX, qubitKron, pauliMatrix_apply, Matrix.one_apply, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one, Fin.val_zero, pow_zero, one_mul]
  have hcond : (row = fun r => col r ^^ decide (r = Fin.natAdd m j)) ↔
      (bitSplit m n row).1 = (bitSplit m n col).1 ∧
      (bitSplit m n row).2 = (fun r => (bitSplit m n col).2 r ^^ decide (r = j)) := by
    constructor
    · intro h; refine ⟨funext fun a => ?_, funext fun b => ?_⟩
      · have := congr_fun h (Fin.castAdd n a)
        have hne : Fin.castAdd n a ≠ Fin.natAdd m j := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simpa [bitSplit, hne] using this
      · have := congr_fun h (Fin.natAdd m b); simpa [bitSplit] using this
    · rintro ⟨h1, h2⟩; funext k; refine Fin.addCases ?_ ?_ k
      · intro a; have := congr_fun h1 a
        have hne : Fin.castAdd n a ≠ Fin.natAdd m j := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simpa [bitSplit, hne] using this
      · intro b; have := congr_fun h2 b; simpa [bitSplit] using this
  rw [if_congr hcond rfl rfl]
  by_cases h1 : (bitSplit m n row).1 = (bitSplit m n col).1 <;>
    by_cases h2 : (bitSplit m n row).2 = fun r => (bitSplit m n col).2 r ^^ decide (r = j) <;>
    simp [h1, h2]

private lemma pauliZ_castAdd {m n : ℕ} (i : Fin m) :
    pauliZ (Fin.castAdd n i) = qubitKron (pauliZ i) (1 : QubitMatrix n) := by
  ext row col
  simp only [pauliZ, qubitKron, pauliMatrix_apply, Matrix.one_apply, Bool.xor_false,
    Fin.val_zero, pow_zero, one_mul]
  have hcond : row = col ↔ (bitSplit m n row).1 = (bitSplit m n col).1 ∧
      (bitSplit m n row).2 = (bitSplit m n col).2 := by
    rw [← Prod.ext_iff]; exact (bitSplit m n).injective.eq_iff.symm
  have hprod : (∏ r : Fin (m + n), if decide (r = Fin.castAdd n i) && col r then (-1 : ℂ) else 1) =
      ∏ a : Fin m, if decide (a = i) && (bitSplit m n col).1 a then (-1 : ℂ) else 1 := by
    rw [Fin.prod_univ_add]
    have h2 : (∏ b : Fin n, if decide (Fin.natAdd m b = Fin.castAdd n i) &&
        col (Fin.natAdd m b) then (-1 : ℂ) else 1) = 1 :=
      Finset.prod_eq_one fun b _ => by
        have hne : Fin.natAdd m b ≠ Fin.castAdd n i := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simp [hne]
    rw [h2, mul_one]; simp [bitSplit]
  rw [if_congr hcond rfl rfl, hprod]
  by_cases h1 : (bitSplit m n row).1 = (bitSplit m n col).1 <;>
    by_cases h2 : (bitSplit m n row).2 = (bitSplit m n col).2 <;> simp [h1, h2]

private lemma pauliZ_natAdd {m n : ℕ} (j : Fin n) :
    pauliZ (Fin.natAdd m j) = qubitKron (1 : QubitMatrix m) (pauliZ j) := by
  ext row col
  simp only [pauliZ, qubitKron, pauliMatrix_apply, Matrix.one_apply, Bool.xor_false,
    Fin.val_zero, pow_zero, one_mul]
  have hcond : row = col ↔ (bitSplit m n row).1 = (bitSplit m n col).1 ∧
      (bitSplit m n row).2 = (bitSplit m n col).2 := by
    rw [← Prod.ext_iff]; exact (bitSplit m n).injective.eq_iff.symm
  have hprod : (∏ r : Fin (m + n), if decide (r = Fin.natAdd m j) && col r then (-1 : ℂ) else 1) =
      ∏ b : Fin n, if decide (b = j) && (bitSplit m n col).2 b then (-1 : ℂ) else 1 := by
    rw [Fin.prod_univ_add]
    have h1 : (∏ a : Fin m, if decide (Fin.castAdd n a = Fin.natAdd m j) &&
        col (Fin.castAdd n a) then (-1 : ℂ) else 1) = 1 :=
      Finset.prod_eq_one fun a _ => by
        have hne : Fin.castAdd n a ≠ Fin.natAdd m j := fun heq => by
          have := congr_arg Fin.val heq; simp at this; omega
        simp [hne]
    rw [h1, one_mul]; simp [bitSplit]
  rw [if_congr hcond rfl rfl, hprod]
  by_cases h1 : (bitSplit m n row).1 = (bitSplit m n col).1 <;>
    by_cases h2 : (bitSplit m n row).2 = (bitSplit m n col).2 <;> simp [h1, h2]

private lemma isPauli_kron_conj_gen {m n : ℕ} {U : QubitMatrix m} {V : QubitMatrix n}
    (hU : IsClifford U) (hV : IsClifford V) (q : Fin (m + n)) :
    IsPauli (qubitKron U V * pauliX q * (qubitKron U V)ᴴ) ∧
    IsPauli (qubitKron U V * pauliZ q * (qubitKron U V)ᴴ) := by
  have hUu : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
  have hVu : V * Vᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV.1
  rw [qubitKron_conjTranspose]
  refine Fin.addCases ?_ ?_ q
  · intro i
    constructor
    · rw [pauliX_castAdd, qubitKron_mul, qubitKron_mul, Matrix.mul_one, hVu]
      exact isPauli_qubitKron ((hU.2 _).mpr (isPauli_pauliX i)) isPauli_one
    · rw [pauliZ_castAdd, qubitKron_mul, qubitKron_mul, Matrix.mul_one, hVu]
      exact isPauli_qubitKron ((hU.2 _).mpr (isPauli_pauliZ i)) isPauli_one
  · intro j
    constructor
    · rw [pauliX_natAdd, qubitKron_mul, qubitKron_mul, Matrix.mul_one, hUu]
      exact isPauli_qubitKron isPauli_one ((hV.2 _).mpr (isPauli_pauliX j))
    · rw [pauliZ_natAdd, qubitKron_mul, qubitKron_mul, Matrix.mul_one, hUu]
      exact isPauli_qubitKron isPauli_one ((hV.2 _).mpr (isPauli_pauliZ j))

lemma isClifford_qubitKron {m n : ℕ} {U : QubitMatrix m} {V : QubitMatrix n}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (qubitKron U V) := by
  have hunit : qubitKron U V ∈ Matrix.unitaryGroup (BitString (m + n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitKron_conjTranspose, qubitKron_mul,
      show U * Uᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1,
      show V * Vᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV.1,
      qubitKron_one]
  have hU' := isClifford_conjTranspose hU
  have hV' := isClifford_conjTranspose hV
  refine isClifford_of_generators hunit
    (fun q => (isPauli_kron_conj_gen hU hV q).1)
    (fun q => (isPauli_kron_conj_gen hU hV q).2)
    (fun q => by
      simpa [qubitKron_conjTranspose, Matrix.conjTranspose_conjTranspose] using
        (isPauli_kron_conj_gen hU' hV' q).1)
    (fun q => by
      simpa [qubitKron_conjTranspose, Matrix.conjTranspose_conjTranspose] using
        (isPauli_kron_conj_gen hU' hV' q).2)

lemma isStabilizer_vecKron {m n : ℕ} {ψ : QubitVector m} {φ : QubitVector n}
    (hψ : IsStabilizer ψ) (hφ : IsStabilizer φ) : IsStabilizer (vecKron ψ φ) := by
  rcases hψ with ⟨U, hU, rfl⟩
  rcases hφ with ⟨V, hV, rfl⟩
  exact ⟨qubitKron U V, isClifford_qubitKron hU hV, by funext x; simp [vecKron, qubitKron, bitSplit]⟩

lemma isStabilizer_applyClifford {n : ℕ} {U : QubitMatrix n} {ψ : QubitVector n}
    (hU : IsClifford U) (hψ : IsStabilizer ψ) :
    IsStabilizer (fun x => ∑ y, U x y * ψ y) := by
  rcases hψ with ⟨V, hV, rfl⟩
  exact ⟨U * V, isClifford_mul hU hV, by funext x; simp [Matrix.mul_apply]⟩

lemma isStabilizer_zero_state {n : ℕ} :
    IsStabilizer (fun x : BitString n => if x = fun _ => false then (1 : ℂ) else 0) :=
  ⟨1, isClifford_one, by funext x; simp [Matrix.one_apply]⟩

lemma isClifford_pauli {n : ℕ} {P : QubitMatrix n} (hP : IsPauli P) : IsClifford P := by
  rcases hP with ⟨phase, flip, sign, rfl⟩
  have hunit : pauliMatrix phase flip sign ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext row col
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliMatrix_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (fun q => row q ^^ flip q)]
    · have heq : (col = fun q => (row q ^^ flip q) ^^ flip q) ↔ row = col := by
        constructor
        · intro h; funext q; have := congr_fun h q; cases hr : row q <;> cases hf : flip q <;> cases hc : col q <;> simp_all
        · intro h; subst h; funext q; cases row q <;> cases flip q <;> simp
      have heq2 : row = fun q => (row q ^^ flip q) ^^ flip q := by
        funext q; cases row q <;> cases flip q <;> simp
      rw [if_pos heq2]
      simp only [Matrix.star_apply, pauliMatrix_apply, if_congr heq rfl rfl]
      split_ifs with h
      · have hnormI : Complex.I ^ phase.val * star (Complex.I ^ phase.val) = 1 := by
          change Complex.I ^ phase.val * starRingEnd ℂ (Complex.I ^ phase.val) = 1
          rw [map_pow, Complex.conj_I, ← mul_pow]; simp
        have hnormP : (∏ q : Fin n, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1) *
            star (∏ q : Fin n, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1) = 1 := by
          change _ * starRingEnd ℂ _ = 1
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun q _ => ?_
          cases sign q <;> cases row q <;> cases flip q <;> norm_num
        calc (Complex.I ^ phase.val * ∏ q, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1) *
              star (Complex.I ^ phase.val *
                ∏ q, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1)
            = (Complex.I ^ phase.val * star (Complex.I ^ phase.val)) *
              ((∏ q, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1) *
               star (∏ q, if sign q && (row q ^^ flip q) then (-1 : ℂ) else 1)) := by
              change _ * starRingEnd ℂ (_ * _) = (_ * starRingEnd ℂ _) * (_ * starRingEnd ℂ _)
              rw [map_mul]; ring
          _ = 1 := by rw [hnormI, hnormP, mul_one]
      · simp
    · intro mid _ hne
      have : ¬ (row = fun q => mid q ^^ flip q) := fun h => hne (by
        funext q; have := congr_fun h q; cases row q <;> cases mid q <;> cases flip q <;> simp_all)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconjT_pauli : IsPauli (pauliMatrix phase flip sign)ᴴ := by
    let k := (Finset.univ.filter (fun q => sign q && flip q)).card
    refine ⟨⟨((4 - phase.val) + 2 * k) % 4, Nat.mod_lt _ (by omega)⟩, flip, sign, ?_⟩
    ext row col
    simp only [Matrix.conjTranspose_apply, pauliMatrix_apply]
    have heq : (col = fun q => row q ^^ flip q) ↔ (row = fun q => col q ^^ flip q) := by
      constructor
      · intro h; funext q; have := congr_fun h q; cases hr : row q <;> cases hc : col q <;> cases hf : flip q <;> simp_all
      · intro h; funext q; have := congr_fun h q; cases hr : row q <;> cases hc : col q <;> cases hf : flip q <;> simp_all
    rw [if_congr heq rfl rfl]
    split_ifs with h
    · subst h
      change starRingEnd ℂ (Complex.I ^ phase.val *
        ∏ q, if sign q && (col q ^^ flip q) then (-1 : ℂ) else 1) = _
      rw [map_mul, map_pow, Complex.conj_I, map_prod]
      have hprod : (∏ q : Fin n, starRingEnd ℂ (if sign q && (col q ^^ flip q) then (-1 : ℂ) else 1)) =
          (∏ q : Fin n, if sign q && flip q then (-1 : ℂ) else 1) *
          (∏ q : Fin n, if sign q && col q then (-1 : ℂ) else 1) := by
        rw [← pauliSign_xor_col sign col flip]
        refine Finset.prod_congr rfl fun q _ => ?_
        cases sign q <;> cases col q <;> cases flip q <;> norm_num
      rw [hprod, pauliSign_eq_pow_neg_one sign flip, neg_one_pow_eq_I_pow k]
      have hnegI : (-Complex.I) ^ phase.val = Complex.I ^ (4 - phase.val) := by
        have hp : phase.val ≤ 4 := le_of_lt phase.isLt
        have : Complex.I ^ phase.val * (-Complex.I) ^ phase.val = 1 := by
          rw [← mul_pow]; simp
        have h4 : Complex.I ^ phase.val * Complex.I ^ (4 - phase.val) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le hp]; simp [Complex.I_pow_four]
        exact mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) (this.trans h4.symm)
      rw [hnegI, ← mul_assoc, ← pow_add, I_pow_mod_four]
    · simp
  refine isClifford_of_generators hunit
    (fun q => isPauli_mul (isPauli_mul ⟨phase, flip, sign, rfl⟩ (isPauli_pauliX q)) hconjT_pauli)
    (fun q => isPauli_mul (isPauli_mul ⟨phase, flip, sign, rfl⟩ (isPauli_pauliZ q)) hconjT_pauli)
    (fun q => isPauli_mul (isPauli_mul hconjT_pauli (isPauli_pauliX q)) ⟨phase, flip, sign, rfl⟩)
    (fun q => isPauli_mul (isPauli_mul hconjT_pauli (isPauli_pauliZ q)) ⟨phase, flip, sign, rfl⟩)

lemma isStabilizer_basis {n : ℕ} (x : BitString n) :
    IsStabilizer (fun y : BitString n => if y = x then (1 : ℂ) else 0) := by
  refine ⟨pauliMatrix 0 x (fun _ => false), isClifford_pauli ⟨0, x, _, rfl⟩, ?_⟩
  funext y; simp [pauliMatrix_apply]

/-! ## Section 3: Single-qubit Cliffords (I, X, Z, S, H) and orbits -/

private lemma fin1_bool_cases (x : BitString 1) :
    x = (fun _ => false) ∨ x = (fun _ => true) := by
  cases h : x 0
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

/-- Build a 1-qubit matrix from its 4 entries `(m00, m01, m10, m11)`. -/
def mat1 (m00 m01 m10 m11 : ℂ) : QubitMatrix 1 := fun row col =>
  if row 0 then
    if col 0 then m11 else m10
  else
    if col 0 then m01 else m00

lemma mat1_mul (a00 a01 a10 a11 b00 b01 b10 b11 : ℂ) :
    mat1 a00 a01 a10 a11 * mat1 b00 b01 b10 b11 =
    mat1 (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
         (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11) := by
  ext row col
  simp only [Matrix.mul_apply, mat1]
  rw [show (Finset.univ : Finset (BitString 1)) = {fun _ => false, fun _ => true} by
    ext x; simp [fin1_bool_cases x]]
  rw [Finset.sum_pair (by intro h; have := congr_fun h 0; simp at this)]
  cases row 0 <;> cases col 0 <;> simp

lemma mat1_conjTranspose (a00 a01 a10 a11 : ℂ) :
    (mat1 a00 a01 a10 a11)ᴴ =
    mat1 (starRingEnd ℂ a00) (starRingEnd ℂ a10)
         (starRingEnd ℂ a01) (starRingEnd ℂ a11) := by
  ext row col
  simp only [Matrix.conjTranspose_apply, mat1]
  cases row 0 <;> cases col 0 <;> simp

lemma mat1_eq_one_iff (a00 a01 a10 a11 : ℂ) :
    mat1 a00 a01 a10 a11 = 1 ↔ a00 = 1 ∧ a01 = 0 ∧ a10 = 0 ∧ a11 = 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congr_fun (congr_fun h (fun _ => false)) (fun _ => false); simpa [mat1] using this
    · have := congr_fun (congr_fun h (fun _ => false)) (fun _ => true)
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun he => by
        have := congr_fun he 0; simp at this
      simpa [mat1, Matrix.one_apply, hne] using this
    · have := congr_fun (congr_fun h (fun _ => true)) (fun _ => false)
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ => false) := fun he => by
        have := congr_fun he 0; simp at this
      simpa [mat1, Matrix.one_apply, hne] using this
    · have := congr_fun (congr_fun h (fun _ => true)) (fun _ => true); simpa [mat1] using this
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext row col
    simp only [mat1, Matrix.one_apply]
    have heq : row = col ↔ row 0 = col 0 := ⟨fun h => congr_fun h 0, fun h => by
      funext i; fin_cases i; exact h⟩
    rw [if_congr heq rfl rfl]
    cases h1 : row 0 <;> cases h2 : col 0 <;> simp [h1, h2]

lemma isPauli_mat1 (phase : Fin 4) (f s : Bool) :
    IsPauli (mat1
      (if f then 0 else Complex.I ^ phase.val)
      (if f then Complex.I ^ phase.val * (if s then -1 else 1) else 0)
      (if f then Complex.I ^ phase.val else 0)
      (if f then 0 else Complex.I ^ phase.val * (if s then -1 else 1))) := by
  refine ⟨phase, fun _ => f, fun _ => s, ?_⟩
  ext row col
  simp only [mat1, pauliMatrix_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  have heq : (row = fun q => col q ^^ f) ↔ (row 0 = (col 0 ^^ f)) :=
    ⟨fun h => congr_fun h 0, fun h => by funext i; fin_cases i; exact h⟩
  rw [if_congr heq rfl rfl]
  cases h1 : row 0 <;> cases h2 : col 0 <;> cases f <;> cases s <;> simp [h1, h2]

lemma pauliX_zero_eq_mat1 : pauliX (0 : Fin 1) = mat1 0 1 1 0 := by
  ext row col
  simp only [pauliX, pauliMatrix_apply, mat1, Fin.val_zero, pow_zero, one_mul,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one]
  have heq : (row = fun q => col q ^^ decide (q = 0)) ↔ (row 0 = !(col 0)) :=
    ⟨fun h => by simpa using congr_fun h 0, fun h => by funext i; fin_cases i; simpa using h⟩
  rw [if_congr heq rfl rfl]
  cases h1 : row 0 <;> cases h2 : col 0 <;> simp [h1, h2]

lemma pauliZ_zero_eq_mat1 : pauliZ (0 : Fin 1) = mat1 1 0 0 (-1) := by
  ext row col
  simp only [pauliZ, pauliMatrix_apply, mat1, Fin.val_zero, pow_zero, one_mul, Bool.xor_false,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  have heq : row = col ↔ row 0 = col 0 := ⟨fun h => congr_fun h 0, fun h => by
    funext i; fin_cases i; exact h⟩
  rw [if_congr heq rfl rfl]
  cases h1 : row 0 <;> cases h2 : col 0 <;> simp [h1, h2]

lemma isClifford_mat1_of_conj (U : QubitMatrix 1)
    (hU : U ∈ Matrix.unitaryGroup (BitString 1) ℂ)
    (hX : IsPauli (U * mat1 0 1 1 0 * Uᴴ))
    (hZ : IsPauli (U * mat1 1 0 0 (-1) * Uᴴ))
    (hX' : IsPauli (Uᴴ * mat1 0 1 1 0 * U))
    (hZ' : IsPauli (Uᴴ * mat1 1 0 0 (-1) * U)) :
    IsClifford U :=
  isClifford_of_generators hU
    (fun q => by fin_cases q; simpa [pauliX_zero_eq_mat1] using hX)
    (fun q => by fin_cases q; simpa [pauliZ_zero_eq_mat1] using hZ)
    (fun q => by fin_cases q; simpa [pauliX_zero_eq_mat1] using hX')
    (fun q => by fin_cases q; simpa [pauliZ_zero_eq_mat1] using hZ')

noncomputable def cliffordX : QubitMatrix 1 := mat1 0 1 1 0
noncomputable def cliffordZ : QubitMatrix 1 := mat1 1 0 0 (-1)
noncomputable def cliffordS : QubitMatrix 1 := mat1 1 0 0 Complex.I
noncomputable def cliffordH : QubitMatrix 1 :=
  mat1 (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))

lemma isClifford_X : IsClifford cliffordX := by
  rw [show cliffordX = pauliX 0 from pauliX_zero_eq_mat1.symm]
  exact isClifford_pauli (isPauli_pauliX 0)

lemma isClifford_Z : IsClifford cliffordZ := by
  rw [show cliffordZ = pauliZ 0 from pauliZ_zero_eq_mat1.symm]
  exact isClifford_pauli (isPauli_pauliZ 0)

lemma isClifford_S : IsClifford cliffordS := by
  have hunit : cliffordS ∈ Matrix.unitaryGroup (BitString 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cliffordS, mat1_conjTranspose, mat1_mul, mat1_eq_one_iff]
    simp [Complex.conj_I]
  apply isClifford_mat1_of_conj cliffordS hunit
  · rw [cliffordS, mat1_conjTranspose, mat1_mul, mat1_mul]
    have : IsPauli (mat1 0 (-Complex.I) Complex.I 0) := by
      simpa using isPauli_mat1 1 true true
    convert this using 1; simp [Complex.conj_I]
  · rw [cliffordS, mat1_conjTranspose, mat1_mul, mat1_mul]
    have : IsPauli (mat1 1 0 0 (-1)) := by simpa using isPauli_mat1 0 false true
    convert this using 1; simp [Complex.conj_I]
  · rw [cliffordS, mat1_conjTranspose, mat1_mul, mat1_mul]
    have : IsPauli (mat1 0 Complex.I (-Complex.I) 0) := by
      have h3 : (Complex.I ^ (3 : Fin 4).val : ℂ) = -Complex.I := by
        show Complex.I ^ 3 = -Complex.I; rw [pow_succ, Complex.I_sq]; ring
      simpa [h3] using isPauli_mat1 3 true true
    convert this using 1; simp [Complex.conj_I]
  · rw [cliffordS, mat1_conjTranspose, mat1_mul, mat1_mul]
    have : IsPauli (mat1 1 0 0 (-1)) := by simpa using isPauli_mat1 0 false true
    convert this using 1; simp [Complex.conj_I]

lemma isClifford_H : IsClifford cliffordH := by
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    field_simp [hs2_ne]; linear_combination -h2
  have hconj : starRingEnd ℂ ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hHadj : cliffordHᴴ = cliffordH := by
    rw [cliffordH, mat1_conjTranspose]; simp [hconj]
  have hHsq : cliffordH * cliffordH = 1 := by
    rw [cliffordH, mat1_mul, mat1_eq_one_iff]
    refine ⟨?_, by ring, by ring, ?_⟩
    · linear_combination 2 * hsq
    · linear_combination 2 * hsq
  have hunit : cliffordH ∈ Matrix.unitaryGroup (BitString 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hHadj, hHsq]
  have hHX : cliffordH * mat1 0 1 1 0 * cliffordH = mat1 1 0 0 (-1) := by
    rw [cliffordH, mat1_mul, mat1_mul]
    ext row col; simp only [mat1]
    cases row 0 <;> cases col 0 <;> simp
    · linear_combination 2 * hsq
    · linear_combination -2 * hsq
  have hHZ : cliffordH * mat1 1 0 0 (-1) * cliffordH = mat1 0 1 1 0 := by
    rw [cliffordH, mat1_mul, mat1_mul]
    ext row col; simp only [mat1]
    cases row 0 <;> cases col 0 <;> simp
    · linear_combination 2 * hsq
    · linear_combination 2 * hsq
  apply isClifford_mat1_of_conj cliffordH hunit
  · rw [hHadj, hHX]; exact pauliZ_zero_eq_mat1 ▸ isPauli_pauliZ 0
  · rw [hHadj, hHZ]; exact pauliX_zero_eq_mat1 ▸ isPauli_pauliX 0
  · rw [hHadj, hHX]; exact pauliZ_zero_eq_mat1 ▸ isPauli_pauliZ 0
  · rw [hHadj, hHZ]; exact pauliX_zero_eq_mat1 ▸ isPauli_pauliX 0

def singleVec (u v : ℂ) : QubitVector 1 := fun x => if x 0 then v else u

lemma singleVec_apply_mat1 (a00 a01 a10 a11 u v : ℂ) :
    (fun x : BitString 1 => ∑ y, mat1 a00 a01 a10 a11 x y * singleVec u v y) =
    singleVec (a00 * u + a01 * v) (a10 * u + a11 * v) := by
  funext x
  rw [show (Finset.univ : Finset (BitString 1)) = {fun _ => false, fun _ => true} by
    ext y; simp [fin1_bool_cases y]]
  rw [Finset.sum_pair (by intro h; have := congr_fun h 0; simp at this)]
  cases h : x 0 <;> simp [mat1, singleVec, h]

/-- Lift a product of `n` 1-qubit matrices to an `n`-qubit matrix. -/
noncomputable def tensorSingle {n : ℕ} (U : Fin n → QubitMatrix 1) : QubitMatrix n :=
  fun row col => ∏ q : Fin n, U q (fun _ => row q) (fun _ => col q)

lemma isClifford_tensorSingle : ∀ {n : ℕ} (U : Fin n → QubitMatrix 1),
    (∀ q, IsClifford (U q)) → IsClifford (tensorSingle U)
  | 0, U, _ => by
    have heq : tensorSingle U = 1 := by
      ext row col
      have h : row = col := funext fun q => q.elim0
      simp [tensorSingle, Matrix.one_apply, h]
    rw [heq]; exact isClifford_one
  | n + 1, U, hU => by
    let Uhead : QubitMatrix 1 := U ⟨n, Nat.lt_succ_self n⟩
    let Utail : Fin n → QubitMatrix 1 := fun q => U q.castSucc
    have hkron : tensorSingle U = qubitKron (tensorSingle Utail) Uhead := by
      ext row col
      simp only [tensorSingle, qubitKron, Fin.prod_univ_castSucc, bitSplit]
      congr 1
      change U (Fin.last n) (fun _ => row (Fin.last n)) (fun _ => col (Fin.last n)) =
        U ⟨n, Nat.lt_succ_self n⟩ (fun j => row (Fin.natAdd n j)) (fun j => col (Fin.natAdd n j))
      congr 1 <;> (funext j; fin_cases j; rfl)
    rw [hkron]
    exact isClifford_qubitKron
      (isClifford_tensorSingle Utail (fun q => hU q.castSucc))
      (hU ⟨n, Nat.lt_succ_self n⟩)

lemma tensorSingle_apply_prod {n : ℕ} (U : Fin n → QubitMatrix 1) (ψ : Fin n → QubitVector 1) :
    (fun x : BitString n => ∑ y : BitString n, tensorSingle U x y * ∏ q : Fin n, ψ q (fun _ => y q)) =
    fun x : BitString n => ∏ q : Fin n, (∑ b : Bool, U q (fun _ => x q) (fun _ => b) * ψ q (fun _ => b)) := by
  funext x
  simp only [tensorSingle, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun q b => U q (fun _ => x q) (fun _ => b) * ψ q (fun _ => b))).symm

lemma isStabilizer_local_single {n : ℕ} (U : Fin n → QubitMatrix 1) (ψ : Fin n → QubitVector 1)
    (hU : ∀ q, IsClifford (U q)) (hψ : ∀ q, IsStabilizer (ψ q)) :
    IsStabilizer (fun x : BitString n =>
      ∏ q : Fin n, (∑ y : BitString 1, U q (fun _ => x q) y * ψ q y)) := by
  have hprod : IsStabilizer (fun x : BitString n => ∏ q : Fin n, ψ q (fun _ => x q)) := by
    induction n with
    | zero =>
      refine ⟨1, isClifford_one, funext fun x => ?_⟩
      simp [Matrix.one_apply, show x = fun _ => false from funext fun q => q.elim0]
    | succ n ih =>
      have hk := isStabilizer_vecKron (ih (fun q => U q.castSucc) (fun q => ψ q.castSucc)
        (fun q => hU q.castSucc) (fun q => hψ q.castSucc)) (hψ ⟨n, Nat.lt_succ_self n⟩)
      convert hk using 1
      funext x
      rw [Fin.prod_univ_castSucc]
      simp only [vecKron, bitSplit]
      congr 1
      change ψ (Fin.last n) _ = ψ ⟨n, Nat.lt_succ_self n⟩ _
      congr 1; funext i; fin_cases i; rfl
  have happ := isStabilizer_applyClifford (isClifford_tensorSingle U hU) hprod
  convert happ using 1
  rw [tensorSingle_apply_prod]
  funext x
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [show (Finset.univ : Finset (BitString 1)) = {fun _ => false, fun _ => true} by
    ext y; simp [fin1_bool_cases y]]
  rw [Finset.sum_pair (by intro h; have := congr_fun h 0; simp at this)]
  simp [Fintype.sum_bool, add_comm]

/-! ## Section 4: The 6 Pauli rays and 8 face rays -/

noncomputable def faceAlpha : ℂ := (1 + Complex.I) / (1 + (Real.sqrt 3 : ℂ))

lemma isStabilizer_singleVec_zero : IsStabilizer (singleVec 1 0) := by
  convert isStabilizer_basis (n := 1) (fun _ => false) using 1
  funext x; cases h : x 0
  · have hx : x = fun _ => false := by funext i; fin_cases i; exact h
    simp [singleVec, hx, h]
  · have hx : x ≠ fun _ => false := fun he => by have := congr_fun he 0; simp [h] at this
    simp [singleVec, hx, h]

lemma isStabilizer_pauli_orbit (idx : Fin 6) :
    ∃ (c : ℂ) (ψ : QubitVector 1), c ≠ 0 ∧ IsStabilizer ψ ∧
      ∀ b : Bool, (match idx with
        | 0 => if b then 0 else 1
        | 1 => if b then 1 else 0
        | 2 => if b then 1 else 1
        | 3 => if b then -1 else 1
        | 4 => if b then Complex.I else 1
        | 5 => if b then -Complex.I else 1) = c * ψ (fun _ => b) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases idx
  · exact ⟨1, singleVec 1 0, one_ne_zero, isStabilizer_singleVec_zero, fun b => by cases b <;> simp [singleVec]⟩
  · refine ⟨1, fun x => ∑ y, cliffordX x y * singleVec 1 0 y, one_ne_zero,
      isStabilizer_applyClifford isClifford_X isStabilizer_singleVec_zero, ?_⟩
    rw [cliffordX, singleVec_apply_mat1]; intro b; cases b <;> simp [singleVec]
  · refine ⟨Real.sqrt 2, fun x => ∑ y, cliffordH x y * singleVec 1 0 y, hs2,
      isStabilizer_applyClifford isClifford_H isStabilizer_singleVec_zero, ?_⟩
    rw [cliffordH, singleVec_apply_mat1]; intro b; cases b <;> simp [singleVec, hs2]
  · refine ⟨Real.sqrt 2, fun x => ∑ y, (cliffordZ * cliffordH) x y * singleVec 1 0 y, hs2,
      isStabilizer_applyClifford (isClifford_mul isClifford_Z isClifford_H) isStabilizer_singleVec_zero, ?_⟩
    rw [cliffordZ, cliffordH, mat1_mul, singleVec_apply_mat1]; intro b; cases b <;> simp [singleVec, hs2]
  · refine ⟨Real.sqrt 2, fun x => ∑ y, (cliffordS * cliffordH) x y * singleVec 1 0 y, hs2,
      isStabilizer_applyClifford (isClifford_mul isClifford_S isClifford_H) isStabilizer_singleVec_zero, ?_⟩
    rw [cliffordS, cliffordH, mat1_mul, singleVec_apply_mat1]; intro b; cases b <;> simp [singleVec, hs2]
    field_simp [hs2]
  · refine ⟨Real.sqrt 2, fun x => ∑ y, (cliffordZ * (cliffordS * cliffordH)) x y * singleVec 1 0 y, hs2,
      isStabilizer_applyClifford (isClifford_mul isClifford_Z (isClifford_mul isClifford_S isClifford_H)) isStabilizer_singleVec_zero, ?_⟩
    rw [cliffordZ, cliffordS, cliffordH, mat1_mul, mat1_mul, singleVec_apply_mat1]
    intro b; cases b <;> simp [singleVec, hs2]
    field_simp [hs2]

/-- The 6 Pauli roots `x` of `P(1 - 2x, x) = 0`. -/
noncomputable def pauliRoot (idx : Fin 6) : ℂ :=
  match idx with
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 3
  | 3 => 1
  | 4 => (2 + Complex.I) / 5
  | 5 => (2 - Complex.I) / 5

lemma pauli_pair_is_stab (idx : Fin 6) :
    ∃ (c : ℂ) (ψ : QubitVector 1), c ≠ 0 ∧ IsStabilizer ψ ∧
      (∀ b : Bool, (if b then pauliRoot idx else 1 - 2 * pauliRoot idx) = c * ψ (fun _ => b)) := by
  have hmap : ∀ (idx : Fin 6), ∃ (d : ℂ), d ≠ 0 ∧
      (1 - 2 * pauliRoot idx) = d * (match idx with
        | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1) ∧
      pauliRoot idx = d * (match idx with
        | 0 => 0 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => Complex.I | 5 => -Complex.I) := by
    intro idx; fin_cases idx
    · exact ⟨1, one_ne_zero, by simp [pauliRoot], by simp [pauliRoot]⟩
    · exact ⟨1/2, by norm_num, by norm_num [pauliRoot], by norm_num [pauliRoot]⟩
    · exact ⟨1/3, by norm_num, by norm_num [pauliRoot], by norm_num [pauliRoot]⟩
    · exact ⟨-1, by norm_num, by norm_num [pauliRoot], by norm_num [pauliRoot]⟩
    · refine ⟨(1 - 2 * Complex.I) / 5, by
        intro h; have := congr_arg Complex.re h; norm_num at this, ?_, ?_⟩
      · simp only [pauliRoot]; ring
      · simp only [pauliRoot]; linear_combination (2 : ℂ) / 5 * Complex.I_sq
    · refine ⟨(1 + 2 * Complex.I) / 5, by
        intro h; have := congr_arg Complex.re h; norm_num at this, ?_, ?_⟩
      · simp only [pauliRoot]; ring
      · simp only [pauliRoot]; linear_combination (2 : ℂ) / 5 * Complex.I_sq
  let idx' : Fin 6 := match idx with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  rcases hmap idx with ⟨d, hd, h0, h1⟩
  rcases isStabilizer_pauli_orbit idx' with ⟨c, ψ, hc, hψ, heq⟩
  refine ⟨d * c, ψ, mul_ne_zero hd hc, hψ, fun b => ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, h0, mul_assoc]
    congr 1; fin_cases idx <;> simpa [idx'] using heq false
  · simp only [↓reduceIte, h1, mul_assoc]
    congr 1; fin_cases idx <;> simpa [idx'] using heq true

/-- The 8 single-qubit Clifford unitaries acting on `faceAlpha`. -/
noncomputable def faceClifford (idx : Fin 8) : QubitMatrix 1 :=
  match idx with
  | 0 => 1
  | 1 => cliffordZ
  | 2 => cliffordS
  | 3 => cliffordZ * cliffordS
  | 4 => cliffordX
  | 5 => cliffordX * cliffordZ
  | 6 => cliffordX * cliffordS
  | 7 => cliffordX * (cliffordZ * cliffordS)

lemma isClifford_faceClifford (idx : Fin 8) : IsClifford (faceClifford idx) := by
  fin_cases idx
  · exact isClifford_one
  · exact isClifford_Z
  · exact isClifford_S
  · exact isClifford_mul isClifford_Z isClifford_S
  · exact isClifford_X
  · exact isClifford_mul isClifford_X isClifford_Z
  · exact isClifford_mul isClifford_X isClifford_S
  · exact isClifford_mul isClifford_X (isClifford_mul isClifford_Z isClifford_S)

/-- The 8 face ratios `s` such that `s^8 + 14 s^4 + 1 = 0`. -/
noncomputable def faceSlope (idx : Fin 8) : ℂ :=
  match idx with
  | 0 => faceAlpha
  | 1 => -faceAlpha
  | 2 => Complex.I * faceAlpha
  | 3 => -Complex.I * faceAlpha
  | 4 => faceAlpha⁻¹
  | 5 => -faceAlpha⁻¹
  | 6 => -Complex.I * faceAlpha⁻¹
  | 7 => Complex.I * faceAlpha⁻¹

lemma faceAlpha_ne_zero : faceAlpha ≠ 0 := by
  unfold faceAlpha
  apply div_ne_zero
  · intro h; have := congr_arg Complex.re h; norm_num at this
  · intro h
    have hre : (1 : ℝ) + Real.sqrt 3 = 0 := by
      have := congr_arg Complex.re h; simpa using this
    linarith [Real.sqrt_nonneg 3]

lemma faceAlpha_pow_four : faceAlpha ^ 4 = -7 + 4 * (Real.sqrt 3 : ℂ) := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hd : (1 : ℂ) + (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro h
    have hre : (1 : ℝ) + Real.sqrt 3 = 0 := by
      have := congr_arg Complex.re h; simpa using this
    linarith [Real.sqrt_nonneg 3]
  unfold faceAlpha
  rw [div_pow]
  have hnum : (1 + Complex.I) ^ 4 = -4 := by
    calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by congr 1; ring_nf; simp [Complex.I_sq]
      _ = -4 := by ring_nf; simp [Complex.I_sq]
  have hden : (1 + (Real.sqrt 3 : ℂ)) ^ 4 = 28 + 16 * (Real.sqrt 3 : ℂ) := by
    calc (1 + (Real.sqrt 3 : ℂ)) ^ 4
        = (1 + 2 * (Real.sqrt 3 : ℂ) + (Real.sqrt 3 : ℂ) ^ 2) ^ 2 := by ring
      _ = (4 + 2 * (Real.sqrt 3 : ℂ)) ^ 2 := by rw [hs3]; ring
      _ = 16 + 16 * (Real.sqrt 3 : ℂ) + 4 * (Real.sqrt 3 : ℂ) ^ 2 := by ring
      _ = 28 + 16 * (Real.sqrt 3 : ℂ) := by rw [hs3]; ring
  rw [hnum, hden, div_eq_iff (by rw [← hden]; exact pow_ne_zero 4 hd)]
  linear_combination -64 * hs3

lemma faceSlope_poly (idx : Fin 8) :
    faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1 = 0 := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hα4 := faceAlpha_pow_four
  have hαinv4 : (faceAlpha⁻¹) ^ 4 = -7 - 4 * (Real.sqrt 3 : ℂ) := by
    rw [inv_pow, inv_eq_of_mul_eq_one_right]
    rw [hα4]; linear_combination -16 * hs3
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hmI4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, hI4]; norm_num
  have hs4 : faceSlope idx ^ 4 = -7 + 4 * (Real.sqrt 3 : ℂ) ∨
      faceSlope idx ^ 4 = -7 - 4 * (Real.sqrt 3 : ℂ) := by
    fin_cases idx
    · left; exact hα4
    · left; show (-faceAlpha) ^ 4 = _; rw [neg_pow, hα4]; norm_num
    · left; show (Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hI4, one_mul, hα4]
    · left; show (-Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hα4]
    · right; exact hαinv4
    · right; show (-faceAlpha⁻¹) ^ 4 = _; rw [neg_pow, hαinv4]; norm_num
    · right; show (-Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hαinv4]
    · right; show (Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hI4, one_mul, hαinv4]
  rcases hs4 with h | h
  · calc faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1
        = (faceSlope idx ^ 4) ^ 2 + 14 * faceSlope idx ^ 4 + 1 := by ring
      _ = (-7 + 4 * (Real.sqrt 3 : ℂ)) ^ 2 + 14 * (-7 + 4 * (Real.sqrt 3 : ℂ)) + 1 := by rw [h]
      _ = 0 := by linear_combination 16 * hs3
  · calc faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1
        = (faceSlope idx ^ 4) ^ 2 + 14 * faceSlope idx ^ 4 + 1 := by ring
      _ = (-7 - 4 * (Real.sqrt 3 : ℂ)) ^ 2 + 14 * (-7 - 4 * (Real.sqrt 3 : ℂ)) + 1 := by rw [h]
      _ = 0 := by linear_combination 16 * hs3

lemma faceSlope_pair_eq_clifford (idx : Fin 8) :
    ∃ c : ℂ, c ≠ 0 ∧
      (fun x : BitString 1 => ∑ y, faceClifford idx x y * singleVec 1 faceAlpha y) =
      fun x => c * (if x 0 then faceSlope idx else 1) := by
  have hα := faceAlpha_ne_zero
  fin_cases idx
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [faceClifford, faceSlope, singleVec, Matrix.one_apply, one_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne; have : x ≠ y := fun h => hne h.symm; simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨1, one_ne_zero, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordZ, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h]
  · refine ⟨1, one_ne_zero, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordS, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h]
  · refine ⟨1, one_ne_zero, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordZ, cliffordS, mat1_mul, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h]
  · refine ⟨faceAlpha, hα, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordX, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h, hα]
  · refine ⟨-faceAlpha, neg_ne_zero.mpr hα, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordX, cliffordZ, mat1_mul, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h, hα]
  · refine ⟨Complex.I * faceAlpha, mul_ne_zero Complex.I_ne_zero hα, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordX, cliffordS, mat1_mul, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h]
    field_simp [hα, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  · refine ⟨-Complex.I * faceAlpha, mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hα, ?_⟩
    dsimp only [faceClifford, faceSlope]; rw [cliffordX, cliffordZ, cliffordS, mat1_mul, mat1_mul, singleVec_apply_mat1]
    funext x; cases h : x 0 <;> simp [singleVec, h]
    field_simp [hα, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-! ## Section 5: `HasStabilizerExpansion` algebra, Dicke vectors, and `HasCommonList` -/

/-- Hamming weight of a bitstring. -/
def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  (Finset.univ.filter (fun q => x q = true)).card

/-- Unnormalized Dicke basis vector of weight `d`. -/
def dickeVec (n d : ℕ) : QubitVector n := fun x =>
  if hammingWeight x = d then 1 else 0

/-- Existence of a common stabilizer list of length `k` spanning all Dicke vectors on `n` qubits. -/
def HasCommonList (n k : ℕ) : Prop :=
  ∃ (state : Fin k → QubitVector n) (poly : Fin k → Fin (n + 1) → ℂ),
    (∀ j, IsStabilizer (state j)) ∧
    ∀ (x : BitString n) (d : Fin (n + 1)),
      dickeVec n d.val x = ∑ j : Fin k, poly j d * state j x

lemma hasCommonList_zero : HasCommonList 0 1 := by
  refine ⟨fun _ x => if x = fun _ => false then 1 else 0,
          fun _ _ => 1,
          fun _ => isStabilizer_zero_state,
          fun x d => ?_⟩
  have hx : x = fun _ => false := funext fun q => q.elim0
  have hd : d.val = 0 := by omega
  simp [dickeVec, hammingWeight, hx, hd]

lemma hasCommonList_basis (n : ℕ) : HasCommonList n (2 ^ n) := by
  let e : Fin (2 ^ n) ≃ BitString n := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun j x => if x = e j then 1 else 0,
          fun j d => if hammingWeight (e j) = d.val then 1 else 0,
          fun j => isStabilizer_basis (e j),
          fun x d => ?_⟩
  rw [Finset.sum_eq_single (e.symm x)]
  · simp [dickeVec]
  · intro j _ hne
    have : x ≠ e j := fun h => hne (by simp [h])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hasCommonList_add_comp {n r k : ℕ} (h : HasCommonList n k) :
    HasCommonList (n + r) (2 ^ r * k) := by
  rcases h with ⟨state, poly, hst, hexp⟩
  let er : Fin (2 ^ r) ≃ BitString r := (Fintype.equivFinOfCardEq (by simp)).symm
  let ep : Fin (2 ^ r * k) ≃ Fin (2 ^ r) × Fin k := finProdFinEquiv.symm
  refine ⟨fun idx => vecKron (state (ep idx).2) (fun y => if y = er (ep idx).1 then 1 else 0),
          fun idx d => if h : hammingWeight (er (ep idx).1) ≤ d.val ∧
              d.val - hammingWeight (er (ep idx).1) ≤ n then
            poly (ep idx).2 ⟨d.val - hammingWeight (er (ep idx).1), Nat.lt_succ_of_le h.2⟩ else 0,
          fun idx => isStabilizer_vecKron (hst _) (isStabilizer_basis _),
          fun x d => ?_⟩
  rw [← Equiv.sum_comp ep.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (er.symm (bitSplit n r x).2)]
  · simp only [vecKron, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    have hwt : hammingWeight x = hammingWeight (bitSplit n r x).1 + hammingWeight (bitSplit n r x).2 := by
      unfold hammingWeight
      have hdisj : Disjoint
          ((Finset.univ.filter (fun i : Fin n => (bitSplit n r x).1 i = true)).map (Fin.castAddEmb r))
          ((Finset.univ.filter (fun j : Fin r => (bitSplit n r x).2 j = true)).map (Fin.natAddEmb n)) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rcases Finset.mem_map.mp hq1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hq2 with ⟨j, _, heq⟩
        have := congr_arg Fin.val heq; simp at this; omega
      have hunion : Finset.univ.filter (fun q : Fin (n + r) => x q = true) =
          ((Finset.univ.filter (fun i : Fin n => (bitSplit n r x).1 i = true)).map (Fin.castAddEmb r)) ∪
          ((Finset.univ.filter (fun j : Fin r => (bitSplit n r x).2 j = true)).map (Fin.natAddEmb n)) := by
        ext q; refine Fin.addCases ?_ ?_ q
        · intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            Fin.castAddEmb_apply, Fin.natAddEmb_apply, bitSplit]
          constructor
          · intro h; left; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [bitSplit] using h⟩, rfl⟩
          · rintro (⟨i', hi', heq⟩ | ⟨j', _, heq⟩)
            · have : i' = i := Fin.ext (by have := congr_arg Fin.val heq; simpa using this)
              subst this; exact (Finset.mem_filter.mp hi').2
            · have := congr_arg Fin.val heq; simp at this; omega
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            Fin.castAddEmb_apply, Fin.natAddEmb_apply, bitSplit]
          constructor
          · intro h; right; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [bitSplit] using h⟩, rfl⟩
          · rintro (⟨i', _, heq⟩ | ⟨j', hj', heq⟩)
            · have := congr_arg Fin.val heq; simp at this; omega
            · have : j' = j := Fin.ext (by have := congr_arg Fin.val heq; simp at this; omega)
              subst this; exact (Finset.mem_filter.mp hj').2
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    by_cases hcond : hammingWeight (bitSplit n r x).2 ≤ d.val ∧
        d.val - hammingWeight (bitSplit n r x).2 ≤ n
    · simp only [hcond, and_self, ↓reduceIte, ↓reduceDIte]
      rw [← hexp (bitSplit n r x).1 ⟨d.val - hammingWeight (bitSplit n r x).2, Nat.lt_succ_of_le hcond.2⟩]
      unfold dickeVec
      have hiff : hammingWeight x = d.val ↔ hammingWeight (bitSplit n r x).1 = d.val - hammingWeight (bitSplit n r x).2 := by
        omega
      simp [hiff]
    · simp only [hcond, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      unfold dickeVec
      have hle1 : hammingWeight (bitSplit n r x).1 ≤ n :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hne : hammingWeight x ≠ d.val := by omega
      simp [hne]
  · intro a _ hne
    have : (bitSplit n r x).2 ≠ er a := fun h => hne (by simp [h])
    simp [vecKron, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Minimum length of a common stabilizer list for `Sym^n(ℂ^2)`. -/
noncomputable def commonListLen (n : ℕ) : ℕ :=
  @Nat.find (HasCommonList n) (Classical.decPred _) ⟨2 ^ n, hasCommonList_basis n⟩

lemma commonListLen_spec (n : ℕ) : HasCommonList n (commonListLen n) :=
  @Nat.find_spec (HasCommonList n) (Classical.decPred _) ⟨2 ^ n, hasCommonList_basis n⟩

lemma commonListLen_le {n k : ℕ} (h : HasCommonList n k) : commonListLen n ≤ k :=
  @Nat.find_min' (HasCommonList n) (Classical.decPred _) ⟨2 ^ n, hasCommonList_basis n⟩ k h

lemma commonListLen_zero : commonListLen 0 = 1 := by
  apply le_antisymm (commonListLen_le hasCommonList_zero)
  by_contra h
  have h0 : commonListLen 0 = 0 := by omega
  have hsp := commonListLen_spec 0
  rw [h0] at hsp
  rcases hsp with ⟨state, poly, _, hexp⟩
  have := hexp (fun q => q.elim0) ⟨0, by omega⟩
  simp [dickeVec, hammingWeight] at this

lemma commonListLen_pos (n : ℕ) : 1 ≤ commonListLen n := by
  by_contra h
  have h0 : commonListLen n = 0 := by omega
  have hsp := commonListLen_spec n
  rw [h0] at hsp
  rcases hsp with ⟨state, poly, _, hexp⟩
  have := hexp (fun _ => false) ⟨0, by omega⟩
  simp [dickeVec, hammingWeight] at this

lemma commonListLen_add_le (n r : ℕ) :
    commonListLen (n + r) ≤ 2 ^ r * commonListLen n :=
  commonListLen_le (hasCommonList_add_comp (commonListLen_spec n))

lemma prod_spinor_eq_sum_dicke {R : Type*} [CommRing R] [Algebra ℂ R]
    {n : ℕ} (u v : R) (x : BitString n) :
    (∏ q : Fin n, if x q then v else u) =
      ∑ d : Fin (n + 1), algebraMap ℂ R (dickeVec n d.val x) * (u ^ (n - d.val) * v ^ d.val) := by
  have hle : hammingWeight x ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  rw [Finset.sum_eq_single ⟨hammingWeight x, Nat.lt_succ_of_le hle⟩]
  · simp only [dickeVec, ↓reduceIte, map_one, one_mul]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun q : Fin n => ¬ x q = true)).card = n - hammingWeight x := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun q : Fin n => x q = true)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      unfold hammingWeight; omega
    rw [hcomp, mul_comm]; rfl
  · intro d _ hne
    have : hammingWeight x ≠ d.val := fun h => hne (Fin.ext h.symm)
    simp [dickeVec, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hasCommonList_eval {R : Type*} [CommRing R] [Algebra ℂ R]
    {n k : ℕ} (h : HasCommonList n k) :
    ∃ (state : Fin k → QubitVector n) (poly : Fin k → Fin (n + 1) → ℂ),
      (∀ j, IsStabilizer (state j)) ∧
      ∀ (u v : R) (x : BitString n),
        (∏ q : Fin n, if x q then v else u) =
          ∑ j : Fin k,
            (∑ d : Fin (n + 1), algebraMap ℂ R (poly j d) * (u ^ (n - d.val) * v ^ d.val)) *
            algebraMap ℂ R (state j x) := by
  rcases h with ⟨state, poly, hst, hexp⟩
  refine ⟨state, poly, hst, fun u v x => ?_⟩
  rw [prod_spinor_eq_sum_dicke u v x]
  have h1 : ∀ d : Fin (n + 1),
      algebraMap ℂ R (dickeVec n d.val x) =
        ∑ j : Fin k, algebraMap ℂ R (poly j d) * algebraMap ℂ R (state j x) := fun d => by
    rw [hexp x d, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_mul _ _ _
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun d _ => by ring

lemma hasCommonList_implies_magic {n k : ℕ} (h : HasCommonList n k) :
    HasStabilizerExpansion (hadamardMagicPower n) k := by
  rcases hasCommonList_eval (R := ℂ) h with ⟨state, poly, hst, hexp⟩
  refine ⟨fun j => ∑ d : Fin (n + 1),
      poly j d * ((Real.cos (Real.pi / 8) : ℂ) ^ (n - d.val) * (Real.sin (Real.pi / 8) : ℂ) ^ d.val),
    state, hst, fun x => ?_⟩
  have hmag : hadamardMagicPower n x =
      ∏ q : Fin n, if x q then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ) := by
    unfold hadamardMagicPower
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun q _ => by cases x q <;> simp
  rw [hmag]
  simpa using hexp (Real.cos (Real.pi / 8) : ℂ) (Real.sin (Real.pi / 8) : ℂ) x

/-- Clean tensor product of `g` common stabilizer lists indexed by `sz : Fin g → ℕ`. -/
lemma prod_stabilizer_lists : ∀ {g : ℕ} (sz : Fin g → ℕ),
    let K := ∏ r : Fin g, commonListLen (sz r)
    ∃ (stab : Fin K → QubitVector (∑ r : Fin g, sz r))
      (poly : Fin K → ((r : Fin g) → Fin (sz r + 1)) → ℂ),
      (∀ idx, IsStabilizer (stab idx)) ∧
      ∀ (u v : Fin g → PowerSeries ℂ) (x : BitString (∑ r : Fin g, sz r)),
        (∏ r : Fin g, ∏ i : Fin (sz r),
          if x ((finSigmaFinEquiv ⟨r, i⟩).cast (by simp)) then v r else u r) =
        ∑ idx : Fin K,
          (∑ d : ((r : Fin g) → Fin (sz r + 1)),
            algebraMap ℂ (PowerSeries ℂ) (poly idx d) *
            ∏ r : Fin g, (u r) ^ (sz r - (d r).val) * (v r) ^ (d r).val) *
          algebraMap ℂ (PowerSeries ℂ) (stab idx x) := by
  intro g sz
  induction g with
  | zero =>
    refine ⟨fun _ x => if x = fun _ => false then 1 else 0,
            fun _ _ => 1,
            fun _ => isStabilizer_zero_state,
            fun _ _ x => ?_⟩
    have hx : x = fun _ => false := funext fun q => (Nat.not_lt_zero _ q.isLt).elim
    simp [hx]
  | succ g ih =>
    rcases ih (fun r => sz r.castSucc) with ⟨stabT, polyT, hstT, hexpT⟩
    rcases hasCommonList_eval (R := PowerSeries ℂ) (commonListLen_spec (sz (Fin.last g)))
      with ⟨stabH, polyH, hstH, hexpH⟩
    let KT := ∏ r : Fin g, commonListLen (sz r.castSucc)
    let KH := commonListLen (sz (Fin.last g))
    let K := ∏ r : Fin (g + 1), commonListLen (sz r)
    have hK : K = KT * KH := Fin.prod_univ_castSucc _
    have hS : (∑ r : Fin (g + 1), sz r) = (∑ r : Fin g, sz r.castSucc) + sz (Fin.last g) :=
      Fin.sum_univ_castSucc _
    let eK : Fin K ≃ Fin KT × Fin KH := (finCongr hK).trans finProdFinEquiv.symm
    let eDom : Fin ((∑ r : Fin g, sz r.castSucc) + sz (Fin.last g)) ≃
        Fin (∑ r : Fin (g + 1), sz r) := finCongr hS.symm
    let eD : ((r : Fin (g + 1)) → Fin (sz r + 1)) ≃
        ((r : Fin g) → Fin (sz r.castSucc + 1)) × Fin (sz (Fin.last g) + 1) :=
      { toFun := fun d => (fun r => d r.castSucc, d (Fin.last g))
        invFun := fun p r => Fin.lastCases p.2 p.1 r
        left_inv := fun d => funext fun r => Fin.lastCases (by simp) (fun i => by simp) r
        right_inv := fun p => Prod.ext (funext fun i => by simp) (by simp) }
    refine ⟨fun idx => qubitEquivVec eDom (vecKron (stabT (eK idx).1) (stabH (eK idx).2)),
            fun idx d => polyT (eK idx).1 (eD d).1 * polyH (eK idx).2 (eD d).2,
            fun idx => isStabilizer_qubitEquivVec eDom (isStabilizer_vecKron (hstT _) (hstH _)),
            fun u v x => ?_⟩
    let xT : BitString (∑ r : Fin g, sz r.castSucc) := fun i => x (eDom (Fin.castAdd _ i))
    let xH : BitString (sz (Fin.last g)) := fun j => x (eDom (Fin.natAdd _ j))
    have hsplit_lhs :
        (∏ r : Fin (g + 1), ∏ i : Fin (sz r),
          if x ((finSigmaFinEquiv ⟨r, i⟩).cast (by simp)) then v r else u r) =
        (∏ r : Fin g, ∏ i : Fin (sz r.castSucc),
          if xT ((finSigmaFinEquiv (n := fun r : Fin g => sz r.castSucc) ⟨r, i⟩).cast (by simp)) then v r.castSucc else u r.castSucc) *
        (∏ j : Fin (sz (Fin.last g)), if xH j then v (Fin.last g) else u (Fin.last g)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
        have hidx : eDom (Fin.castAdd (sz (Fin.last g))
            ((finSigmaFinEquiv (n := fun r : Fin g => sz r.castSucc) ⟨r, i⟩).cast (by simp))) =
            (finSigmaFinEquiv (n := sz) ⟨r.castSucc, i⟩).cast (by simp) := by
          apply Fin.ext
          simp only [eDom, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_castAdd,
            finSigmaFinEquiv_apply]
          congr 1
        change (if x ((finSigmaFinEquiv (n := sz) ⟨r.castSucc, i⟩).cast (by simp)) = true then v r.castSucc else u r.castSucc) =
          if x (eDom (Fin.castAdd (sz (Fin.last g)) ((finSigmaFinEquiv (n := fun r : Fin g => sz r.castSucc) ⟨r, i⟩).cast (by simp)))) = true then v r.castSucc else u r.castSucc
        rw [hidx]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hidx : eDom (Fin.natAdd (∑ r : Fin g, sz r.castSucc) j) =
            (finSigmaFinEquiv ⟨Fin.last g, j⟩).cast (by simp) := by
          apply Fin.ext
          simp only [eDom, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd,
            finSigmaFinEquiv_apply]
          congr 1
        change (if x ((finSigmaFinEquiv (n := sz) ⟨Fin.last g, j⟩).cast (by simp)) = true then v (Fin.last g) else u (Fin.last g)) =
          if x (eDom (Fin.natAdd (∑ r : Fin g, sz r.castSucc) j)) = true then v (Fin.last g) else u (Fin.last g)
        rw [hidx]
    rw [hsplit_lhs, hexpT (fun r => u r.castSucc) (fun r => v r.castSucc) xT,
        hexpH (u (Fin.last g)) (v (Fin.last g)) xH, Finset.sum_mul_sum]
    rw [← Equiv.sum_comp eK.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun iT _ => Finset.sum_congr rfl fun iH _ => ?_
    have hstab_eq : qubitEquivVec eDom (vecKron (stabT iT) (stabH iH)) x =
        stabT iT xT * stabH iH xH := by simp [qubitEquivVec, vecKron, bitSplit, xT, xH]
    rw [hstab_eq, map_mul]
    rw [← Equiv.sum_comp eD.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    calc _ = (∑ dT, algebraMap ℂ (PowerSeries ℂ) (polyT iT dT) *
                ∏ r : Fin g, (u r.castSucc) ^ (sz r.castSucc - (dT r).val) * (v r.castSucc) ^ (dT r).val) *
              (∑ dH, algebraMap ℂ (PowerSeries ℂ) (polyH iH dH) *
                ((u (Fin.last g)) ^ (sz (Fin.last g) - dH.val) *
                 (v (Fin.last g)) ^ dH.val)) *
              (algebraMap ℂ (PowerSeries ℂ) (stabT iT xT) *
               algebraMap ℂ (PowerSeries ℂ) (stabH iH xH)) := by ring
      _ = _ := by
          rw [Finset.sum_mul_sum]; congr 1
          refine Finset.sum_congr rfl fun dT _ => Finset.sum_congr rfl fun dH _ => ?_
          rw [map_mul, Fin.prod_univ_castSucc]
          simp only [eD, Equiv.coe_fn_symm_mk, Fin.lastCases_last, Fin.lastCases_castSucc]; ring

/-- Main bridge theorem from Part A to Part C/D. -/
lemma branch_mask_common_span
    {N fP fF g kF : ℕ} (sz : Fin g → ℕ)
    (eSite : Fin (fP + fF + ∑ r : Fin g, sz r) ≃ Fin N)
    (pScalar : Fin fP → ℂ) (pVec : Fin fP → QubitVector 1)
    (hpStab : ∀ i, IsStabilizer (pVec i))
    (fScalar : Fin fF → ℂ) (fCliff : Fin fF → QubitMatrix 1)
    (hfCliff : ∀ i, IsClifford (fCliff i))
    (hfaceExp : HasStabilizerExpansion
      (fun x : BitString fF => ∏ i : Fin fF, if x i then faceAlpha else 1) kF) :
    let K := kF * ∏ r : Fin g, commonListLen (sz r)
    ∃ (stab : Fin K → QubitVector N),
      (∀ idx, IsStabilizer (stab idx)) ∧
      ∀ (u v : Fin g → PowerSeries ℂ) (j : ℕ),
        ∃ coeff : Fin K → ℂ, ∀ x : BitString N,
          PowerSeries.coeff j
            ((∏ i : Fin fP, algebraMap ℂ (PowerSeries ℂ) (pScalar i * pVec i (fun _ => x (eSite (Fin.castAdd _ (Fin.castAdd fF i)))))) *
             (∏ i : Fin fF, algebraMap ℂ (PowerSeries ℂ) (fScalar i * ∑ y, fCliff i (fun _ => x (eSite (Fin.castAdd _ (Fin.natAdd fP i)))) y * singleVec 1 faceAlpha y)) *
             (∏ r : Fin g, ∏ i : Fin (sz r), if x (eSite (Fin.natAdd (fP + fF) ((finSigmaFinEquiv ⟨r, i⟩).cast (by simp)))) then v r else u r))
          = ∑ idx : Fin K, coeff idx * stab idx x := by
  intro K
  rcases hfaceExp with ⟨fCoeff, fState, hfStab, hfaceEq⟩
  rcases prod_stabilizer_lists sz with ⟨gStab, gPoly, hgStab, hgEq⟩
  let KG := ∏ r : Fin g, commonListLen (sz r)
  let eK : Fin K ≃ Fin kF × Fin KG := finProdFinEquiv.symm
  let pFull : QubitVector fP := fun x => ∏ i : Fin fP, pVec i (fun _ => x i)
  have hpFull : IsStabilizer pFull := by
    have := isStabilizer_local_single (fun _ => (1 : QubitMatrix 1)) pVec
      (fun _ => isClifford_one) hpStab
    convert this using 1
    funext x; refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (fun _ => x i)]
    · simp
    · intro y _ hne; have : (fun _ : Fin 1 => x i) ≠ y := fun h => hne h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let fApplied : Fin kF → QubitVector fF := fun a x =>
    ∑ y : BitString fF, tensorSingle fCliff x y * fState a y
  have hfApplied : ∀ a, IsStabilizer (fApplied a) := fun a =>
    isStabilizer_applyClifford (isClifford_tensorSingle fCliff hfCliff) (hfStab a)
  refine ⟨fun idx => qubitEquivVec eSite (vecKron (vecKron pFull (fApplied (eK idx).1)) (gStab (eK idx).2)),
          fun idx => isStabilizer_qubitEquivVec eSite
            (isStabilizer_vecKron (isStabilizer_vecKron hpFull (hfApplied _)) (hgStab _)),
          fun u v j => ?_⟩
  let cP : ℂ := ∏ i : Fin fP, pScalar i
  let cF : ℂ := ∏ i : Fin fF, fScalar i
  refine ⟨fun idx =>
      cP * cF * fCoeff (eK idx).1 *
      PowerSeries.coeff j (∑ d : ((r : Fin g) → Fin (sz r + 1)),
        algebraMap ℂ (PowerSeries ℂ) (gPoly (eK idx).2 d) *
        ∏ r : Fin g, (u r) ^ (sz r - (d r).val) * (v r) ^ (d r).val),
    fun x => ?_⟩
  let xP : BitString fP := fun i => x (eSite (Fin.castAdd _ (Fin.castAdd fF i)))
  let xF : BitString fF := fun i => x (eSite (Fin.castAdd _ (Fin.natAdd fP i)))
  let xG : BitString (∑ r : Fin g, sz r) := fun i => x (eSite (Fin.natAdd (fP + fF) i))
  have hf_expand :
      (∏ i : Fin fF, ∑ y : BitString 1, fCliff i (fun _ => xF i) y * singleVec 1 faceAlpha y) =
      ∑ a : Fin kF, fCoeff a * fApplied a xF := by
    have hlhs :
        (∏ i : Fin fF, ∑ y : BitString 1, fCliff i (fun _ => xF i) y * singleVec 1 faceAlpha y) =
        ∑ y : BitString fF, tensorSingle fCliff xF y * (∏ i : Fin fF, if y i then faceAlpha else 1) := by
      have h2 := congr_fun (tensorSingle_apply_prod fCliff (fun _ => singleVec 1 faceAlpha)) xF
      calc (∏ i : Fin fF, ∑ y : BitString 1, fCliff i (fun _ => xF i) y * singleVec 1 faceAlpha y)
          = ∏ i : Fin fF, ∑ b : Bool, fCliff i (fun _ => xF i) (fun _ => b) * singleVec 1 faceAlpha (fun _ => b) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [show (Finset.univ : Finset (BitString 1)) = {fun _ => false, fun _ => true} by
              ext y; simp [fin1_bool_cases y]]
            rw [Finset.sum_pair (by intro h; have := congr_fun h 0; simp at this)]
            simp [add_comm]
        _ = ∑ y : BitString fF, tensorSingle fCliff xF y * ∏ i : Fin fF, singleVec 1 faceAlpha (fun _ => y i) := h2.symm
        _ = ∑ y : BitString fF, tensorSingle fCliff xF y * (∏ i : Fin fF, if y i then faceAlpha else 1) := rfl
    rw [hlhs]; simp_rw [hfaceEq, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [fApplied, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  have hP_eq :
      (∏ i : Fin fP, algebraMap ℂ (PowerSeries ℂ) (pScalar i * pVec i (fun _ => xP i))) =
      algebraMap ℂ (PowerSeries ℂ) (cP * pFull xP) := by
    rw [← map_prod, Finset.prod_mul_distrib]
  have hF_eq :
      (∏ i : Fin fF, algebraMap ℂ (PowerSeries ℂ) (fScalar i * ∑ y, fCliff i (fun _ => xF i) y * singleVec 1 faceAlpha y)) =
      algebraMap ℂ (PowerSeries ℂ) (cF * ∑ a : Fin kF, fCoeff a * fApplied a xF) := by
    rw [← map_prod, Finset.prod_mul_distrib, hf_expand]
  rw [show (∏ i : Fin fP, algebraMap ℂ (PowerSeries ℂ) (pScalar i * pVec i (fun _ => x (eSite (Fin.castAdd _ (Fin.castAdd fF i)))))) =
        algebraMap ℂ (PowerSeries ℂ) (cP * pFull xP) from hP_eq]
  rw [show (∏ i : Fin fF, algebraMap ℂ (PowerSeries ℂ) (fScalar i * ∑ y, fCliff i (fun _ => x (eSite (Fin.castAdd _ (Fin.natAdd fP i)))) y * singleVec 1 faceAlpha y)) =
        algebraMap ℂ (PowerSeries ℂ) (cF * ∑ a : Fin kF, fCoeff a * fApplied a xF) from hF_eq]
  rw [show (∏ r : Fin g, ∏ i : Fin (sz r), if x (eSite (Fin.natAdd (fP + fF) ((finSigmaFinEquiv ⟨r, i⟩).cast (by simp)))) then v r else u r) =
        ∑ idx : Fin KG,
          (∑ d : ((r : Fin g) → Fin (sz r + 1)),
            algebraMap ℂ (PowerSeries ℂ) (gPoly idx d) *
            ∏ r : Fin g, (u r) ^ (sz r - (d r).val) * (v r) ^ (d r).val) *
          algebraMap ℂ (PowerSeries ℂ) (gStab idx xG) from hgEq u v xG]
  rw [← map_mul, Finset.mul_sum, map_sum]
  rw [← Equiv.sum_comp eK.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have hre_lhs :
      ∑ b : Fin KG, PowerSeries.coeff j
        (algebraMap ℂ (PowerSeries ℂ) (cP * pFull xP * (cF * ∑ a : Fin kF, fCoeff a * fApplied a xF)) *
          ((∑ d, algebraMap ℂ (PowerSeries ℂ) (gPoly b d) *
            ∏ r, u r ^ (sz r - (d r).val) * v r ^ (d r).val) *
           algebraMap ℂ (PowerSeries ℂ) (gStab b xG))) =
      ∑ b : Fin KG, ∑ a : Fin kF, PowerSeries.coeff j
        (algebraMap ℂ (PowerSeries ℂ) (cP * pFull xP * (cF * (fCoeff a * fApplied a xF))) *
          ((∑ d, algebraMap ℂ (PowerSeries ℂ) (gPoly b d) *
            ∏ r, u r ^ (sz r - (d r).val) * v r ^ (d r).val) *
           algebraMap ℂ (PowerSeries ℂ) (gStab b xG))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, Finset.sum_mul, map_sum]
  rw [hre_lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hstab : qubitEquivVec eSite (vecKron (vecKron pFull (fApplied a)) (gStab b)) x =
      pFull xP * fApplied a xF * gStab b xG := by simp [qubitEquivVec, vecKron, bitSplit, xP, xF, xG]
  rw [hstab]
  have hcoef :
      algebraMap ℂ (PowerSeries ℂ) (cP * pFull xP * (cF * (fCoeff a * fApplied a xF))) *
        ((∑ d, algebraMap ℂ (PowerSeries ℂ) (gPoly b d) *
          ∏ r, u r ^ (sz r - (d r).val) * v r ^ (d r).val) *
         algebraMap ℂ (PowerSeries ℂ) (gStab b xG)) =
      algebraMap ℂ (PowerSeries ℂ) (cP * cF * fCoeff a * (pFull xP * fApplied a xF * gStab b xG)) *
        (∑ d, algebraMap ℂ (PowerSeries ℂ) (gPoly b d) *
          ∏ r, u r ^ (sz r - (d r).val) * v r ^ (d r).val) := by
    simp only [map_mul]; ring
  rw [hcoef]
  change PowerSeries.coeff j (PowerSeries.C (cP * cF * fCoeff a * (pFull xP * fApplied a xF * gStab b xG)) * _) = _
  rw [PowerSeries.coeff_C_mul]; ring

end PC000294.Stab
end


-- ===== Part B: Face tensor power stabilizer expansion (prop:face) =====
section

namespace PC000294.Face

open scoped BigOperators Matrix

set_option autoImplicit false

/-- The amplitude parameter of the face state `F` with Bloch vector `(1, 1, 1) / √3`. -/
noncomputable def faceAlpha : ℂ := (1 + Complex.I) / (1 + (Real.sqrt 3 : ℂ))

/-- Unnormalized `n`-fold tensor power of the face state `(1, faceAlpha)`. -/
noncomputable def facePow (n : ℕ) : QubitVector n := fun x =>
  ∏ q : Fin n, if x q then faceAlpha else 1

/-! ### Section 1: Pauli, Clifford, Stabilizer, and Expansion Helpers -/

private lemma complex_I_pow_fin4_add (p q : Fin 4) :
    Complex.I ^ (p + q).val = Complex.I ^ p.val * Complex.I ^ q.val := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [Fin.val_add, ← pow_add]
  have h := Nat.div_add_mod (p.val + q.val) 4
  conv_rhs => rw [← h, pow_add, pow_mul, hI4, one_pow, one_mul]

private lemma complex_I_pow_fin4_neg (p : Fin 4) :
    star (Complex.I ^ p.val) = Complex.I ^ (-p).val := by
  fin_cases p <;> norm_num [pow_succ, Complex.I_sq]
  · change -1 = Complex.I ^ 2; exact Complex.I_sq.symm
  · change Complex.I = Complex.I ^ 1; simp

private lemma complex_I_pow_two_mul_ite (b : Bool) :
    Complex.I ^ (if b then (2 : Fin 4) else 0).val = if b then (-1 : ℂ) else 1 := by
  cases b <;> simp [Complex.I_sq]

private lemma bit_xor_self (b : Bool) : b ^^ b = false := by cases b <;> rfl
private lemma bit_xor_assoc (a b c : Bool) : (a ^^ b) ^^ c = a ^^ (b ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma bit_xor_comm (a b : Bool) : a ^^ b = b ^^ a := by cases a <;> cases b <;> rfl
private lemma bit_xor_false (a : Bool) : a ^^ false = a := by cases a <;> rfl
private lemma bit_false_xor (a : Bool) : false ^^ a = a := by cases a <;> rfl

private lemma pauliSign_xor {n : ℕ} (s c f : BitString n) :
    (∏ q : Fin n, if s q && (c q ^^ f q) then (-1 : ℂ) else 1) =
    (∏ q : Fin n, if s q && f q then (-1 : ℂ) else 1) *
    (∏ q : Fin n, if s q && c q then (-1 : ℂ) else 1) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  cases s q <;> cases c q <;> cases f q <;> norm_num

private lemma prod_neg_one_eq_I_pow {n : ℕ} (b : Fin n → Bool) :
    (∏ q : Fin n, if b q then (-1 : ℂ) else 1) =
    Complex.I ^ (∑ q : Fin n, if b q then (2 : Fin 4) else 0).val := by
  have h : ∀ (S : Finset (Fin n)),
      (∏ q ∈ S, if b q then (-1 : ℂ) else 1) =
      Complex.I ^ (∑ q ∈ S, if b q then (2 : Fin 4) else 0).val := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, complex_I_pow_fin4_add, ← ih, complex_I_pow_two_mul_ite]
  exact h Finset.univ

private lemma pauliMatrix_mul {n : ℕ} (p₁ p₂ : Fin 4) (f₁ s₁ f₂ s₂ : BitString n) :
    pauliMatrix p₁ f₁ s₁ * pauliMatrix p₂ f₂ s₂ =
    pauliMatrix (p₁ + p₂ + ∑ q : Fin n, if s₁ q && f₂ q then (2 : Fin 4) else 0)
      (fun q => f₁ q ^^ f₂ q) (fun q => s₁ q ^^ s₂ q) := by
  ext row col
  simp only [Matrix.mul_apply, pauliMatrix]
  have hmid : (∑ mid : BitString n,
      (if row = fun q => mid q ^^ f₁ q then
        Complex.I ^ p₁.val * ∏ q, if s₁ q && mid q then (-1 : ℂ) else 1
      else 0) *
      (if mid = fun q => col q ^^ f₂ q then
        Complex.I ^ p₂.val * ∏ q, if s₂ q && col q then (-1 : ℂ) else 1
      else 0)) =
      (if row = fun q => (col q ^^ f₂ q) ^^ f₁ q then
        (Complex.I ^ p₁.val * ∏ q, if s₁ q && (col q ^^ f₂ q) then (-1 : ℂ) else 1) *
        (Complex.I ^ p₂.val * ∏ q, if s₂ q && col q then (-1 : ℂ) else 1)
      else 0) := by
    rw [Finset.sum_eq_single (fun q => col q ^^ f₂ q)]
    · by_cases h : row = fun q => (col q ^^ f₂ q) ^^ f₁ q <;> simp [h]
    · intro mid _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hmid]
  have hfun : (fun q => (col q ^^ f₂ q) ^^ f₁ q) = (fun q => col q ^^ (f₁ q ^^ f₂ q)) := by
    funext q; cases col q <;> cases f₁ q <;> cases f₂ q <;> rfl
  simp only [hfun]
  split_ifs with h
  · rw [pauliSign_xor, prod_neg_one_eq_I_pow, complex_I_pow_fin4_add, complex_I_pow_fin4_add]
    have hsc : (∏ q, if s₁ q && col q then (-1 : ℂ) else 1) *
        (∏ q, if s₂ q && col q then (-1 : ℂ) else 1) =
        ∏ q, if (s₁ q ^^ s₂ q) && col q then (-1 : ℂ) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      cases s₁ q <;> cases s₂ q <;> cases col q <;> norm_num
    linear_combination Complex.I ^ p₁.val * Complex.I ^ p₂.val *
      Complex.I ^ (∑ q, if s₁ q && f₂ q then (2 : Fin 4) else 0).val * hsc
  · rfl

private lemma pauliMatrix_conjTranspose {n : ℕ} (p : Fin 4) (f s : BitString n) :
    (pauliMatrix p f s)ᴴ =
    pauliMatrix (-p + ∑ q : Fin n, if s q && f q then (2 : Fin 4) else 0) f s := by
  ext row col
  simp only [Matrix.conjTranspose_apply, pauliMatrix]
  have hiff : (col = fun q => row q ^^ f q) ↔ (row = fun q => col q ^^ f q) := by
    constructor <;> intro h <;> funext q <;> have hq := congr_fun h q <;>
      cases hr : row q <;> cases hc : col q <;> cases hf : f q <;> simp_all
  by_cases h : row = fun q => col q ^^ f q
  · have h' : col = fun q => row q ^^ f q := hiff.mpr h
    rw [ite_eq_left h', ite_eq_left h]
    change star (Complex.I ^ p.val * ∏ q : Fin n, if s q && row q then (-1 : ℂ) else 1) = _
    rw [star_mul', star_prod]
    have hstar_prod : (∏ q : Fin n, star (if s q && row q then (-1 : ℂ) else 1)) =
        ∏ q : Fin n, if s q && row q then (-1 : ℂ) else 1 := by
      refine Finset.prod_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [hstar_prod]
    have hrow_eq : (∏ q : Fin n, if s q && row q then (-1 : ℂ) else 1) =
        ∏ q : Fin n, if s q && (col q ^^ f q) then (-1 : ℂ) else 1 :=
      Finset.prod_congr rfl fun q _ => by
        have hq : row q = (col q ^^ f q) := congr_fun h q
        rw [hq]
    rw [hrow_eq, pauliSign_xor, prod_neg_one_eq_I_pow, complex_I_pow_fin4_add,
        complex_I_pow_fin4_neg]
    ring
  · have h' : ¬ (col = fun q => row q ^^ f q) := fun hc => h (hiff.mp hc)
    rw [ite_eq_right h', ite_eq_right h, star_zero]

private lemma pauliMatrix_zero_one {n : ℕ} :
    pauliMatrix (0 : Fin 4) (fun _ : Fin n => false) (fun _ => false) = 1 := by
  ext row col
  simp [pauliMatrix, Matrix.one_apply]

private lemma isPauli_one {n : ℕ} : IsPauli (1 : QubitMatrix n) :=
  ⟨0, fun _ => false, fun _ => false, pauliMatrix_zero_one.symm⟩

private lemma isPauli_mul {n : ℕ} {P Q : QubitMatrix n} (hP : IsPauli P) (hQ : IsPauli Q) :
    IsPauli (P * Q) := by
  rcases hP with ⟨p₁, f₁, s₁, rfl⟩
  rcases hQ with ⟨p₂, f₂, s₂, rfl⟩
  exact ⟨_, _, _, pauliMatrix_mul p₁ p₂ f₁ s₁ f₂ s₂⟩

private lemma isPauli_smul_I_pow {n : ℕ} (k : Fin 4) {P : QubitMatrix n} (hP : IsPauli P) :
    IsPauli ((Complex.I ^ k.val) • P) := by
  rcases hP with ⟨p, f, s, rfl⟩
  refine ⟨k + p, f, s, ?_⟩
  ext row col
  simp only [Matrix.smul_apply, smul_eq_mul, pauliMatrix, complex_I_pow_fin4_add]
  split_ifs <;> ring

private lemma unitary_mul_conj {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conj_mul_self {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma pauliMatrix_mem_unitary {n : ℕ} (p : Fin 4) (f s : BitString n) :
    pauliMatrix p f s ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliMatrix_conjTranspose,
      pauliMatrix_mul]
  convert pauliMatrix_zero_one (n := n) using 1
  congr 1
  · have h2 : (∑ q : Fin n, if s q && f q then (2 : Fin 4) else 0) +
        (∑ q : Fin n, if s q && f q then (2 : Fin 4) else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      cases h : s q && f q <;> decide
    set d : Fin 4 := ∑ q : Fin n, if s q && f q then (2 : Fin 4) else 0
    have hd : d + d = 0 := h2
    calc p + (-p + d) + d = (p + -p) + (d + d) := by abel
      _ = 0 := by rw [add_neg_cancel, hd, add_zero]
  · funext q; cases f q <;> rfl
  · funext q; cases s q <;> rfl

private noncomputable def pauliX {n : ℕ} (q : Fin n) : QubitMatrix n :=
  pauliMatrix 0 (fun i => decide (i = q)) (fun _ => false)

private noncomputable def pauliZ {n : ℕ} (q : Fin n) : QubitMatrix n :=
  pauliMatrix 0 (fun _ => false) (fun i => decide (i = q))

private lemma isClifford_of_unitary_conj_pauli {n : ℕ} (U : QubitMatrix n)
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hfwd : ∀ P, IsPauli P → IsPauli (U * P * Uᴴ))
    (hbwd : ∀ P, IsPauli P → IsPauli (Uᴴ * P * U)) :
    IsClifford U := by
  refine ⟨hU, fun P => ⟨fun h => ?_, hfwd P⟩⟩
  have h1 : Uᴴ * U = 1 := unitary_conj_mul_self hU
  have heq : P = Uᴴ * (U * P * Uᴴ) * U := by
    calc P = 1 * P * 1 := by simp
      _ = (Uᴴ * U) * P * (Uᴴ * U) := by rw [h1]
      _ = Uᴴ * (U * P * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact hbwd _ h

private lemma unitary_conj_mul {n : ℕ} {U : QubitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (A B : QubitMatrix n) :
    U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
  have h1 : Uᴴ * U = 1 := unitary_conj_mul_self hU
  calc U * (A * B) * Uᴴ = U * A * 1 * B * Uᴴ := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [h1]
    _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]

private lemma isPauli_conj_of_generators {n : ℕ} (U : QubitMatrix n)
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hX : ∀ q : Fin n, IsPauli (U * pauliX q * Uᴴ))
    (hZ : ∀ q : Fin n, IsPauli (U * pauliZ q * Uᴴ)) :
    ∀ P : QubitMatrix n, IsPauli P → IsPauli (U * P * Uᴴ) := by
  have hXset : ∀ S : Finset (Fin n),
      IsPauli (U * pauliMatrix 0 (fun i => decide (i ∈ S)) (fun _ => false) * Uᴴ) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      have : pauliMatrix (0 : Fin 4) (fun i : Fin n => decide (i ∈ (∅ : Finset (Fin n))))
          (fun _ => false) = 1 := by
        simpa using (pauliMatrix_zero_one (n := n))
      rw [this, Matrix.mul_one, unitary_mul_conj hU]
      exact isPauli_one
    | cons a s ha ih =>
      have hfac : pauliMatrix (0 : Fin 4) (fun i => decide (i ∈ Finset.cons a s ha))
          (fun _ => false) =
          pauliX a * pauliMatrix 0 (fun i => decide (i ∈ s)) (fun _ => false) := by
        rw [pauliX, pauliMatrix_mul]
        congr 1
        · simp
        · funext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
      rw [hfac, unitary_conj_mul hU]
      exact isPauli_mul (hX a) ih
  have hZset : ∀ S : Finset (Fin n),
      IsPauli (U * pauliMatrix 0 (fun _ => false) (fun i => decide (i ∈ S)) * Uᴴ) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      have : pauliMatrix (0 : Fin 4) (fun _ : Fin n => false)
          (fun i => decide (i ∈ (∅ : Finset (Fin n)))) = 1 := by
        simpa using (pauliMatrix_zero_one (n := n))
      rw [this, Matrix.mul_one, unitary_mul_conj hU]
      exact isPauli_one
    | cons a s ha ih =>
      have hfac : pauliMatrix (0 : Fin 4) (fun _ => false)
          (fun i => decide (i ∈ Finset.cons a s ha)) =
          pauliZ a * pauliMatrix 0 (fun _ => false) (fun i => decide (i ∈ s)) := by
        rw [pauliZ, pauliMatrix_mul]
        congr 1
        · simp
        · funext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
      rw [hfac, unitary_conj_mul hU]
      exact isPauli_mul (hZ a) ih
  intro P ⟨p, f, s, hP⟩
  subst hP
  have hdecomp : pauliMatrix p f s =
      (Complex.I ^ p.val) •
        (pauliMatrix 0 (fun i => decide (i ∈ Finset.univ.filter (fun i => f i = true)))
          (fun _ => false) *
         pauliMatrix 0 (fun _ => false)
          (fun i => decide (i ∈ Finset.univ.filter (fun i => s i = true)))) := by
    rw [pauliMatrix_mul]
    ext row col
    simp only [Matrix.smul_apply, smul_eq_mul, pauliMatrix, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, add_zero, Finset.mem_filter, Finset.mem_univ,
      true_and, Bool.decide_eq_true]
    have hff : (fun q => col q ^^ (f q ^^ false)) = fun q => col q ^^ f q :=
      funext fun q => by cases f q <;> rfl
    have hss : (fun q => false ^^ s q) = s :=
      funext fun q => by cases s q <;> rfl
    simp only [hff]
    split_ifs <;> simp
  rw [hdecomp, Matrix.mul_smul, Matrix.smul_mul, unitary_conj_mul hU]
  exact isPauli_smul_I_pow p (isPauli_mul (hXset _) (hZset _))

private lemma isClifford_of_generators {n : ℕ} (U : QubitMatrix n)
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hX : ∀ q : Fin n, IsPauli (U * pauliX q * Uᴴ))
    (hZ : ∀ q : Fin n, IsPauli (U * pauliZ q * Uᴴ))
    (hX' : ∀ q : Fin n, IsPauli (Uᴴ * pauliX q * U))
    (hZ' : ∀ q : Fin n, IsPauli (Uᴴ * pauliZ q * U)) :
    IsClifford U := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
    exact unitary_conj_mul_self hU
  refine isClifford_of_unitary_conj_pauli U hU
    (isPauli_conj_of_generators U hU hX hZ) ?_
  intro P hP
  have := isPauli_conj_of_generators Uᴴ hU'
    (by simpa [Matrix.conjTranspose_conjTranspose] using hX')
    (by simpa [Matrix.conjTranspose_conjTranspose] using hZ') P hP
  simpa [Matrix.conjTranspose_conjTranspose] using this

private lemma isClifford_one {n : ℕ} : IsClifford (1 : QubitMatrix n) :=
  ⟨one_mem _, fun P => by simp⟩

private lemma isClifford_mul {n : ℕ} {U V : QubitMatrix n}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun P => ?_⟩
  rw [Matrix.conjTranspose_mul]
  have heq : U * V * P * (Vᴴ * Uᴴ) = U * (V * P * Vᴴ) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [heq, hU.2, hV.2]

private lemma isClifford_conjTranspose {n : ℕ} {U : QubitMatrix n} (hU : IsClifford U) :
    IsClifford Uᴴ := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (BitString n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
    exact unitary_conj_mul_self hU.1
  refine ⟨hU', fun P => ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  have hUU : U * Uᴴ = 1 := unitary_mul_conj hU.1
  have heq : U * (Uᴴ * P * U) * Uᴴ = P := by
    calc U * (Uᴴ * P * U) * Uᴴ = (U * Uᴴ) * P * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hUU]; simp
  conv_rhs => rw [← heq]
  exact (hU.2 (Uᴴ * P * U)).symm

private lemma isClifford_pauli {n : ℕ} (p : Fin 4) (f s : BitString n) :
    IsClifford (pauliMatrix p f s) := by
  have hU := pauliMatrix_mem_unitary p f s
  refine isClifford_of_unitary_conj_pauli _ hU ?_ ?_
  · intro P hP
    rw [pauliMatrix_conjTranspose]
    exact isPauli_mul (isPauli_mul ⟨p, f, s, rfl⟩ hP) ⟨_, _, _, rfl⟩
  · intro P hP
    rw [pauliMatrix_conjTranspose]
    exact isPauli_mul (isPauli_mul ⟨_, _, _, rfl⟩ hP) ⟨p, f, s, rfl⟩

/-! ### Tensor product and qubit reindexing -/

private def bitLeft {n m : ℕ} (x : BitString (n + m)) : BitString n :=
  fun i => x (Fin.castAdd m i)

private def bitRight {n m : ℕ} (x : BitString (n + m)) : BitString m :=
  fun j => x (Fin.natAdd n j)

private def bitJoin {n m : ℕ} (x : BitString n) (y : BitString m) : BitString (n + m) :=
  Fin.append x y

private lemma bitLeft_bitJoin {n m : ℕ} (x : BitString n) (y : BitString m) :
    bitLeft (bitJoin x y) = x := by
  funext i; simp [bitLeft, bitJoin, Fin.append_left]

private lemma bitRight_bitJoin {n m : ℕ} (x : BitString n) (y : BitString m) :
    bitRight (bitJoin x y) = y := by
  funext j; simp [bitRight, bitJoin, Fin.append_right]

private lemma bitJoin_bitLeft_bitRight {n m : ℕ} (x : BitString (n + m)) :
    bitJoin (bitLeft x) (bitRight x) = x := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro a; simp [bitJoin, bitLeft, Fin.append_left]
  · intro b; simp [bitJoin, bitRight, Fin.append_right]

private def bitSumEquiv (n m : ℕ) : BitString (n + m) ≃ BitString n × BitString m where
  toFun x := (bitLeft x, bitRight x)
  invFun p := bitJoin p.1 p.2
  left_inv := bitJoin_bitLeft_bitRight
  right_inv p := Prod.ext (bitLeft_bitJoin p.1 p.2) (bitRight_bitJoin p.1 p.2)

private def kronMat {n m : ℕ} (U : QubitMatrix n) (V : QubitMatrix m) : QubitMatrix (n + m) :=
  fun r c => U (bitLeft r) (bitLeft c) * V (bitRight r) (bitRight c)

private def kronVec {n m : ℕ} (ψ : QubitVector n) (φ : QubitVector m) : QubitVector (n + m) :=
  fun x => ψ (bitLeft x) * φ (bitRight x)

private lemma kronMat_one {n m : ℕ} : kronMat (1 : QubitMatrix n) (1 : QubitMatrix m) = 1 := by
  ext r c
  simp only [kronMat, Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · have h' : ¬ (bitLeft r = bitLeft c ∧ bitRight r = bitRight c) := fun ⟨hl, hr⟩ =>
      h (by rw [← bitJoin_bitLeft_bitRight r, ← bitJoin_bitLeft_bitRight c, hl, hr])
    by_cases hl : bitLeft r = bitLeft c
    · have hr : bitRight r ≠ bitRight c := fun hr => h' ⟨hl, hr⟩
      simp [h, hl, hr]
    · simp [h, hl]

private lemma kronMat_conjTranspose {n m : ℕ} (U : QubitMatrix n) (V : QubitMatrix m) :
    (kronMat U V)ᴴ = kronMat Uᴴ Vᴴ := by
  ext r c; simp [kronMat, Matrix.conjTranspose_apply]

private lemma kronMat_mul {n m : ℕ} (U₁ U₂ : QubitMatrix n) (V₁ V₂ : QubitMatrix m) :
    kronMat U₁ V₁ * kronMat U₂ V₂ = kronMat (U₁ * U₂) (V₁ * V₂) := by
  ext r c
  simp only [Matrix.mul_apply, kronMat]
  rw [Fintype.sum_equiv (bitSumEquiv n m)
    (fun k => U₁ (bitLeft r) (bitLeft k) * V₁ (bitRight r) (bitRight k) *
              (U₂ (bitLeft k) (bitLeft c) * V₂ (bitRight k) (bitRight c)))
    (fun p => U₁ (bitLeft r) p.1 * V₁ (bitRight r) p.2 *
              (U₂ p.1 (bitLeft c) * V₂ p.2 (bitRight c)))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma kronMat_mem_unitary {n m : ℕ} {U : QubitMatrix n} {V : QubitMatrix m}
    (hU : U ∈ Matrix.unitaryGroup (BitString n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (BitString m) ℂ) :
    kronMat U V ∈ Matrix.unitaryGroup (BitString (n + m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kronMat_conjTranspose,
      kronMat_mul, unitary_mul_conj hU, unitary_mul_conj hV, kronMat_one]

private lemma kronMat_pauli {n m : ℕ} (p₁ p₂ : Fin 4)
    (f₁ s₁ : BitString n) (f₂ s₂ : BitString m) :
    kronMat (pauliMatrix p₁ f₁ s₁) (pauliMatrix p₂ f₂ s₂) =
    pauliMatrix (p₁ + p₂) (bitJoin f₁ f₂) (bitJoin s₁ s₂) := by
  ext r c
  simp only [kronMat, pauliMatrix]
  have hiff : (r = fun q => c q ^^ bitJoin f₁ f₂ q) ↔
      (bitLeft r = fun i => bitLeft c i ^^ f₁ i) ∧
      (bitRight r = fun j => bitRight c j ^^ f₂ j) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · simpa [bitLeft, bitJoin, Fin.append_left] using congr_fun h (Fin.castAdd m i)
      · simpa [bitRight, bitJoin, Fin.append_right] using congr_fun h (Fin.natAdd n j)
    · intro ⟨hl, hr⟩
      funext q
      refine Fin.addCases ?_ ?_ q
      · intro i; simpa [bitLeft, bitJoin, Fin.append_left] using congr_fun hl i
      · intro j; simpa [bitRight, bitJoin, Fin.append_right] using congr_fun hr j
  by_cases hl : bitLeft r = fun i => bitLeft c i ^^ f₁ i <;>
  by_cases hr : bitRight r = fun j => bitRight c j ^^ f₂ j
  · have htot : r = fun q => c q ^^ bitJoin f₁ f₂ q := hiff.mpr ⟨hl, hr⟩
    rw [ite_eq_left hl, ite_eq_left hr, ite_eq_left htot, Fin.prod_univ_add,
        complex_I_pow_fin4_add]
    have hlp : (∏ i : Fin n, if bitJoin s₁ s₂ (Fin.castAdd m i) && c (Fin.castAdd m i)
        then (-1 : ℂ) else 1) = ∏ i : Fin n, if s₁ i && bitLeft c i then (-1 : ℂ) else 1 :=
      Finset.prod_congr rfl fun i _ => by simp [bitJoin, bitLeft, Fin.append_left]
    have hrp : (∏ j : Fin m, if bitJoin s₁ s₂ (Fin.natAdd n j) && c (Fin.natAdd n j)
        then (-1 : ℂ) else 1) = ∏ j : Fin m, if s₂ j && bitRight c j then (-1 : ℂ) else 1 :=
      Finset.prod_congr rfl fun j _ => by simp [bitJoin, bitRight, Fin.append_right]
    rw [hlp, hrp]; ring
  · have htot : ¬ (r = fun q => c q ^^ bitJoin f₁ f₂ q) := fun h => hr (hiff.mp h).2
    simp [hl, hr, htot]
  · have htot : ¬ (r = fun q => c q ^^ bitJoin f₁ f₂ q) := fun h => hl (hiff.mp h).1
    simp [hl, hr, htot]
  · have htot : ¬ (r = fun q => c q ^^ bitJoin f₁ f₂ q) := fun h => hl (hiff.mp h).1
    simp [hl, hr, htot]

private lemma castAdd_ne_natAdd' {n m : ℕ} (a : Fin n) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro h
  have := congr_arg Fin.val h
  dsimp at this; omega

private lemma pauliX_castAdd {n m : ℕ} (q : Fin n) :
    pauliX (Fin.castAdd m q) = kronMat (pauliX q) (1 : QubitMatrix m) := by
  rw [← pauliMatrix_zero_one (n := m), pauliX, pauliX, kronMat_pauli]
  congr 1
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [bitJoin, Fin.append_left]
    · intro b; simp [bitJoin, Fin.append_right, (castAdd_ne_natAdd' q b).symm]
  · funext i
    refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [bitJoin, Fin.append_left, Fin.append_right]

private lemma pauliX_natAdd {n m : ℕ} (q : Fin m) :
    pauliX (Fin.natAdd n q) = kronMat (1 : QubitMatrix n) (pauliX q) := by
  rw [← pauliMatrix_zero_one (n := n), pauliX, pauliX, kronMat_pauli]
  congr 1
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [bitJoin, Fin.append_left, castAdd_ne_natAdd' a q]
    · intro b; simp [bitJoin, Fin.append_right]
  · funext i
    refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [bitJoin, Fin.append_left, Fin.append_right]

private lemma pauliZ_castAdd {n m : ℕ} (q : Fin n) :
    pauliZ (Fin.castAdd m q) = kronMat (pauliZ q) (1 : QubitMatrix m) := by
  rw [← pauliMatrix_zero_one (n := m), pauliZ, pauliZ, kronMat_pauli]
  congr 1
  · funext i
    refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [bitJoin, Fin.append_left, Fin.append_right]
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [bitJoin, Fin.append_left]
    · intro b; simp [bitJoin, Fin.append_right, (castAdd_ne_natAdd' q b).symm]

private lemma pauliZ_natAdd {n m : ℕ} (q : Fin m) :
    pauliZ (Fin.natAdd n q) = kronMat (1 : QubitMatrix n) (pauliZ q) := by
  rw [← pauliMatrix_zero_one (n := n), pauliZ, pauliZ, kronMat_pauli]
  congr 1
  · funext i
    refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [bitJoin, Fin.append_left, Fin.append_right]
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [bitJoin, Fin.append_left, castAdd_ne_natAdd' a q]
    · intro b; simp [bitJoin, Fin.append_right]

private lemma isPauli_kron {n m : ℕ} {P : QubitMatrix n} {Q : QubitMatrix m}
    (hP : IsPauli P) (hQ : IsPauli Q) : IsPauli (kronMat P Q) := by
  rcases hP with ⟨p₁, f₁, s₁, rfl⟩
  rcases hQ with ⟨p₂, f₂, s₂, rfl⟩
  exact ⟨_, _, _, kronMat_pauli p₁ p₂ f₁ s₁ f₂ s₂⟩

private lemma isClifford_kron {n m : ℕ} {U : QubitMatrix n} {V : QubitMatrix m}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (kronMat U V) := by
  have hconj : ∀ (A : QubitMatrix n) (B : QubitMatrix m),
      IsClifford A → IsClifford B →
      ∀ P, IsPauli P → IsPauli (kronMat A B * P * (kronMat A B)ᴴ) := by
    intro A B hA hB
    refine isPauli_conj_of_generators _ (kronMat_mem_unitary hA.1 hB.1) ?_ ?_
    · intro q
      refine Fin.addCases ?_ ?_ q
      · intro i
        rw [pauliX_castAdd, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
            unitary_mul_conj hB.1]
        exact isPauli_kron ((hA.2 _).mpr ⟨0, _, _, rfl⟩) isPauli_one
      · intro j
        rw [pauliX_natAdd, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
            unitary_mul_conj hA.1]
        exact isPauli_kron isPauli_one ((hB.2 _).mpr ⟨0, _, _, rfl⟩)
    · intro q
      refine Fin.addCases ?_ ?_ q
      · intro i
        rw [pauliZ_castAdd, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
            unitary_mul_conj hB.1]
        exact isPauli_kron ((hA.2 _).mpr ⟨0, _, _, rfl⟩) isPauli_one
      · intro j
        rw [pauliZ_natAdd, kronMat_conjTranspose, kronMat_mul, kronMat_mul, Matrix.mul_one,
            unitary_mul_conj hA.1]
        exact isPauli_kron isPauli_one ((hB.2 _).mpr ⟨0, _, _, rfl⟩)
  refine isClifford_of_unitary_conj_pauli _ (kronMat_mem_unitary hU.1 hV.1)
    (hconj U V hU hV) ?_
  intro P hP
  have h1 := hconj Uᴴ Vᴴ (isClifford_conjTranspose hU) (isClifford_conjTranspose hV) P hP
  simpa [kronMat_conjTranspose, Matrix.conjTranspose_conjTranspose] using h1

private def reindexMat {m n : ℕ} (e : Fin m ≃ Fin n) (U : QubitMatrix m) : QubitMatrix n :=
  fun r c => U (r ∘ e) (c ∘ e)

private def reindexVec {m n : ℕ} (e : Fin m ≃ Fin n) (ψ : QubitVector m) : QubitVector n :=
  fun x => ψ (x ∘ e)

private def bitPermEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : BitString n ≃ BitString m where
  toFun x := x ∘ e
  invFun y := y ∘ e.symm
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

private lemma reindexMat_one {m n : ℕ} (e : Fin m ≃ Fin n) :
    reindexMat e (1 : QubitMatrix m) = 1 := by
  ext r c
  simp only [reindexMat, Matrix.one_apply]
  have h : (r ∘ e = c ∘ e) ↔ (r = c) := (bitPermEquiv e).injective.eq_iff
  simp [h]

private lemma reindexMat_mul {m n : ℕ} (e : Fin m ≃ Fin n) (U V : QubitMatrix m) :
    reindexMat e U * reindexMat e V = reindexMat e (U * V) := by
  ext r c
  simp only [Matrix.mul_apply, reindexMat]
  exact Fintype.sum_equiv (bitPermEquiv e)
    (fun k => U (r ∘ e) (k ∘ e) * V (k ∘ e) (c ∘ e))
    (fun k' => U (r ∘ e) k' * V k' (c ∘ e))
    (fun _ => rfl)

private lemma reindexMat_conjTranspose {m n : ℕ} (e : Fin m ≃ Fin n) (U : QubitMatrix m) :
    (reindexMat e U)ᴴ = reindexMat e Uᴴ := by
  ext r c; rfl

private lemma reindexMat_pauli {m n : ℕ} (e : Fin m ≃ Fin n)
    (p : Fin 4) (f s : BitString m) :
    reindexMat e (pauliMatrix p f s) = pauliMatrix p (f ∘ e.symm) (s ∘ e.symm) := by
  ext r c
  simp only [reindexMat, pauliMatrix]
  have hiff : (r ∘ e = fun q => c (e q) ^^ f q) ↔ (r = fun i => c i ^^ f (e.symm i)) := by
    constructor
    · intro h; funext i; simpa using congr_fun h (e.symm i)
    · intro h; funext q; simpa using congr_fun h (e q)
  by_cases h : r = fun i => c i ^^ f (e.symm i)
  · have h' : r ∘ e = fun q => c (e q) ^^ f q := hiff.mpr h
    change (if r ∘ e = fun q => c (e q) ^^ f q then _ else _) =
      (if r = fun i => c i ^^ f (e.symm i) then _ else _)
    rw [ite_eq_left h', ite_eq_left h]
    congr 1
    exact Fintype.prod_equiv e
      (fun q => if s q && c (e q) then (-1 : ℂ) else 1)
      (fun i => if s (e.symm i) && c i then (-1 : ℂ) else 1)
      (fun q => by simp [Equiv.symm_apply_apply])
  · have h' : ¬ (r ∘ e = fun q => c (e q) ^^ f q) := fun hc => h (hiff.mp hc)
    change (if r ∘ e = fun q => c (e q) ^^ f q then _ else _) =
      (if r = fun i => c i ^^ f (e.symm i) then _ else _)
    rw [ite_eq_right h', ite_eq_right h]

private lemma isPauli_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {P : QubitMatrix m} (hP : IsPauli P) :
    IsPauli (reindexMat e P) := by
  rcases hP with ⟨p, f, s, rfl⟩
  exact ⟨p, f ∘ e.symm, s ∘ e.symm, reindexMat_pauli e p f s⟩

private lemma isClifford_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {U : QubitMatrix m}
    (hU : IsClifford U) : IsClifford (reindexMat e U) := by
  refine ⟨?_, fun P => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, reindexMat_conjTranspose,
        reindexMat_mul, unitary_mul_conj hU.1, reindexMat_one]
  · have hPeq : P = reindexMat e (reindexMat e.symm P) := by
      ext r c; simp [reindexMat, Function.comp_assoc]
    conv_lhs => rw [hPeq]
    conv_rhs => rw [hPeq]
    rw [reindexMat_conjTranspose, reindexMat_mul, reindexMat_mul]
    have h1 : ∀ Q : QubitMatrix m, IsPauli (reindexMat e Q) ↔ IsPauli Q := fun Q =>
      ⟨fun h => by
        have := isPauli_reindex e.symm h
        convert this using 1; ext r c; simp [reindexMat, Function.comp_assoc],
       isPauli_reindex e⟩
    rw [h1, hU.2, h1]

/-! ### Concrete Clifford gates and stabilizer states -/

private noncomputable def hadamard1 : QubitMatrix 1 :=
  fun r c => ((Real.sqrt 2 : ℂ)⁻¹) * (if r 0 && c 0 then (-1 : ℂ) else 1)

private noncomputable def phaseS1 : QubitMatrix 1 :=
  fun r c => if r = c then (if r 0 then Complex.I else 1) else 0

private def cz2 : QubitMatrix 2 :=
  fun r c => if r = c then (if r 0 && r 1 then (-1 : ℂ) else 1) else 0

private lemma bit1_sum {α : Type*} [AddCommMonoid α] (f : BitString 1 → α) :
    (∑ x : BitString 1, f x) = f (fun _ => false) + f (fun _ => true) := by
  let e : BitString 1 ≃ Bool :=
    { toFun := fun x => x 0
      invFun := fun b _ => b
      left_inv := fun x => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => by
    congr 1; funext i; fin_cases i; rfl)
  rw [h]; simp [add_comm]

private lemma bit1_ext {x y : BitString 1} (h : x 0 = y 0) : x = y := by
  funext i; fin_cases i; exact h

private lemma bit2_ext {x y : BitString 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i; fin_cases i <;> assumption

private lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq]
  congr 1
  norm_cast
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma hadamard1_conjTranspose : hadamard1ᴴ = hadamard1 := by
  ext r c
  simp only [Matrix.conjTranspose_apply, hadamard1, map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  cases r 0 <;> cases c 0 <;> simp

private lemma hadamard1_mem_unitary : hadamard1 ∈ Matrix.unitaryGroup (BitString 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamard1_conjTranspose]
  ext r c
  rw [Matrix.mul_apply, bit1_sum, Matrix.one_apply]
  cases hr : r 0 <;> cases hc : c 0
  · have hrc : r = c := bit1_ext (hr.trans hc.symm)
    simp only [hrc, ↓reduceIte, hadamard1, hr, hc, Bool.false_and, Bool.and_false]
    norm_num; linear_combination 2 * sqrt2_inv_sq
  · have hrc : r ≠ c := fun h => by have := congr_fun h 0; simp [hr, hc] at this
    simp only [hrc, ↓reduceIte, hadamard1, hr, hc, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false]
    ring
  · have hrc : r ≠ c := fun h => by have := congr_fun h 0; simp [hr, hc] at this
    simp only [hrc, ↓reduceIte, hadamard1, hr, hc, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false]
    ring
  · have hrc : r = c := bit1_ext (hr.trans hc.symm)
    simp only [hrc, ↓reduceIte, hadamard1, hr, hc, Bool.true_and]
    norm_num; linear_combination 2 * sqrt2_inv_sq

private lemma isClifford_hadamard1 : IsClifford hadamard1 := by
  have hX : hadamard1 * pauliX 0 * hadamard1ᴴ = pauliZ 0 := by
    rw [hadamard1_conjTranspose]
    ext r c
    simp only [Matrix.mul_apply, bit1_sum, pauliX, pauliZ, pauliMatrix, Fin.val_zero, pow_zero,
      one_mul, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one,
      Fin.prod_univ_one]
    have hflip : ∀ (a b : BitString 1),
        (a = fun q => b q ^^ decide (q = 0)) ↔ a 0 = !b 0 := fun a b =>
      ⟨fun h => by simpa using congr_fun h 0, fun h => bit1_ext (by simpa using h)⟩
    have hz_eq : ∀ (a b : BitString 1), (a = fun q => b q ^^ false) ↔ a = b := fun a b => by
      simp
    simp only [hz_eq, hflip]
    cases hr : r 0 <;> cases hc : c 0
    · have hrc : r = c := bit1_ext (hr.trans hc.symm)
      simp only [hrc, hadamard1, hr, hc, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false]
      norm_num; linear_combination 2 * sqrt2_inv_sq
    · have hrc : r ≠ c := fun h => by have := congr_fun h 0; simp [hr, hc] at this
      simp only [hrc, hadamard1, hr, hc, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_true]
      norm_num
    · have hrc : r ≠ c := fun h => by have := congr_fun h 0; simp [hr, hc] at this
      simp only [hrc, hadamard1, hr, hc, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false]
      norm_num
    · have hrc : r = c := bit1_ext (hr.trans hc.symm)
      simp only [hrc, hadamard1, hr, hc, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_true]
      norm_num; linear_combination -2 * sqrt2_inv_sq
  have hZ : hadamard1 * pauliZ 0 * hadamard1ᴴ = pauliX 0 := by
    rw [hadamard1_conjTranspose]
    ext r c
    simp only [Matrix.mul_apply, bit1_sum, pauliX, pauliZ, pauliMatrix, Fin.val_zero, pow_zero,
      one_mul, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one,
      Fin.prod_univ_one]
    have hflip : ∀ (a b : BitString 1),
        (a = fun q => b q ^^ decide (q = 0)) ↔ a 0 = !b 0 := fun a b =>
      ⟨fun h => by simpa using congr_fun h 0, fun h => bit1_ext (by simpa using h)⟩
    have hz_eq : ∀ (a b : BitString 1), (a = fun q => b q ^^ false) ↔ a = b := fun a b => by
      simp
    simp only [hz_eq, hflip]
    have h1f : ∀ (a : BitString 1), (a = fun _ => false) ↔ a 0 = false := fun a =>
      ⟨fun h => by simpa using congr_fun h 0, fun h => bit1_ext h⟩
    have h1t : ∀ (a : BitString 1), (a = fun _ => true) ↔ a 0 = true := fun a =>
      ⟨fun h => by simpa using congr_fun h 0, fun h => bit1_ext h⟩
    simp only [h1f, h1t]
    cases hr : r 0 <;> cases hc : c 0 <;>
    · simp only [hadamard1, hr, hc, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
        Bool.not_true]
      norm_num
      try ring
      try linear_combination 2 * sqrt2_inv_sq
  refine isClifford_of_generators hadamard1 hadamard1_mem_unitary ?_ ?_ ?_ ?_
  · intro q; fin_cases q; change IsPauli (hadamard1 * pauliX 0 * hadamard1ᴴ)
    rw [hX]; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (hadamard1 * pauliZ 0 * hadamard1ᴴ)
    rw [hZ]; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (hadamard1ᴴ * pauliX 0 * hadamard1)
    have hX' : hadamard1ᴴ * pauliX 0 * hadamard1 = pauliZ 0 := by
      have h := hX; rw [hadamard1_conjTranspose] at h ⊢; exact h
    rw [hX']; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (hadamard1ᴴ * pauliZ 0 * hadamard1)
    have hZ' : hadamard1ᴴ * pauliZ 0 * hadamard1 = pauliX 0 := by
      have h := hZ; rw [hadamard1_conjTranspose] at h ⊢; exact h
    rw [hZ']; exact ⟨_, _, _, rfl⟩

private lemma phaseS1_conjTranspose :
    phaseS1ᴴ = Matrix.of (fun r c => if r = c then (if r 0 then -Complex.I else 1) else 0) := by
  ext r c
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, phaseS1]
  by_cases h : r = c
  · subst h; cases r 0 <;> simp
  · have h' : c ≠ r := Ne.symm h
    simp [h, h']

private lemma phaseS1_mem_unitary : phaseS1 ∈ Matrix.unitaryGroup (BitString 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseS1_conjTranspose]
  ext r c
  rw [Matrix.mul_apply]
  simp only [phaseS1, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · by_cases h : r = c
    · subst h; cases r 0 <;> simp [Complex.I_sq]
    · simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def diag1 (d : Bool → ℂ) : QubitMatrix 1 :=
  fun a b => if a = b then d (a 0) else 0

private lemma phaseS1_conjTranspose' :
    phaseS1ᴴ = diag1 (fun b => if b then -Complex.I else 1) := by
  ext r c
  have h := congr_fun (congr_fun phaseS1_conjTranspose r) c
  simpa [diag1] using h

private lemma diag1_conj (d d' : Bool → ℂ) (P : QubitMatrix 1) (r c : BitString 1) :
    (diag1 d * P * diag1 d') r c = d (r 0) * P r c * d' (c 0) := by
  simp only [Matrix.mul_apply, diag1]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma isClifford_phaseS1 : IsClifford phaseS1 := by
  have hX : phaseS1 * pauliX 0 * phaseS1ᴴ =
      pauliMatrix 1 (fun _ => true) (fun _ => true) := by
    rw [phaseS1_conjTranspose']
    ext r c
    rw [show phaseS1 = diag1 (fun b => if b then Complex.I else 1) from rfl]
    rw [diag1_conj (fun b => if b then Complex.I else 1) (fun b => if b then -Complex.I else 1)
      (pauliX 0) r c]
    simp only [pauliX, pauliMatrix, Fin.val_zero, pow_zero, one_mul, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one, Fin.val_one, pow_one,
      Fin.prod_univ_one, Bool.true_and]
    have hfun : (fun q : Fin 1 => c q ^^ decide (q = 0)) = fun q => c q ^^ true := by
      funext q; fin_cases q; simp
    simp only [hfun]
    by_cases h : r = fun q => c q ^^ true
    · have hr : r 0 = !c 0 := by simpa using congr_fun h 0
      simp only [h, ↓reduceIte]
      cases hc : c 0 <;> simp [hr, hc]
    · have h' : ¬ (r = fun q => !c q) := by simpa using h
      simp [h']
  have hZ : phaseS1 * pauliZ 0 * phaseS1ᴴ = pauliZ 0 := by
    rw [phaseS1_conjTranspose']
    ext r c
    rw [show phaseS1 = diag1 (fun b => if b then Complex.I else 1) from rfl]
    rw [diag1_conj (fun b => if b then Complex.I else 1) (fun b => if b then -Complex.I else 1)
      (pauliZ 0) r c]
    simp only [pauliZ, pauliMatrix, show (fun q : Fin 1 => c q ^^ false) = c from
      funext fun q => by simp]
    by_cases h : r = c
    · subst h; cases h0 : r 0 <;> simp [h0]
    · simp [h]
  have hX' : phaseS1ᴴ * pauliX 0 * phaseS1 =
      pauliMatrix 3 (fun _ => true) (fun _ => true) := by
    rw [phaseS1_conjTranspose']
    ext r c
    rw [show phaseS1 = diag1 (fun b => if b then Complex.I else 1) from rfl]
    rw [diag1_conj (fun b => if b then -Complex.I else 1) (fun b => if b then Complex.I else 1)
      (pauliX 0) r c]
    simp only [pauliX, pauliMatrix, Fin.val_zero, pow_zero, one_mul, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one,
      Fin.prod_univ_one, Bool.true_and]
    have hfun : (fun q : Fin 1 => c q ^^ decide (q = 0)) = fun q => c q ^^ true := by
      funext q; fin_cases q; simp
    simp only [hfun]
    by_cases h : r = fun q => c q ^^ true
    · have hr : r 0 = !c 0 := by simpa using congr_fun h 0
      simp only [h, ↓reduceIte]
      cases hc : c 0 <;> simp [hr, hc, pow_succ, Complex.I_sq]
    · have h' : ¬ (r = fun q => !c q) := by simpa using h
      simp [h']
  have hZ' : phaseS1ᴴ * pauliZ 0 * phaseS1 = pauliZ 0 := by
    rw [phaseS1_conjTranspose']
    ext r c
    rw [show phaseS1 = diag1 (fun b => if b then Complex.I else 1) from rfl]
    rw [diag1_conj (fun b => if b then -Complex.I else 1) (fun b => if b then Complex.I else 1)
      (pauliZ 0) r c]
    simp only [pauliZ, pauliMatrix, show (fun q : Fin 1 => c q ^^ false) = c from
      funext fun q => by simp]
    by_cases h : r = c
    · subst h; cases h0 : r 0 <;> simp [h0]
    · simp [h]
  refine isClifford_of_generators phaseS1 phaseS1_mem_unitary ?_ ?_ ?_ ?_
  · intro q; fin_cases q; change IsPauli (phaseS1 * pauliX 0 * phaseS1ᴴ)
    rw [hX]; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (phaseS1 * pauliZ 0 * phaseS1ᴴ)
    rw [hZ]; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (phaseS1ᴴ * pauliX 0 * phaseS1)
    rw [hX']; exact ⟨_, _, _, rfl⟩
  · intro q; fin_cases q; change IsPauli (phaseS1ᴴ * pauliZ 0 * phaseS1)
    rw [hZ']; exact ⟨_, _, _, rfl⟩

private lemma cz2_conjTranspose : cz2ᴴ = cz2 := by
  ext r c
  simp only [Matrix.conjTranspose_apply, cz2]
  by_cases h : r = c
  · subst h; cases r 0 <;> cases r 1 <;> simp
  · simp [h, Ne.symm h]

private lemma cz2_mem_unitary : cz2 ∈ Matrix.unitaryGroup (BitString 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cz2_conjTranspose]
  ext r c
  simp only [Matrix.mul_apply, cz2, Matrix.one_apply]
  rw [Finset.sum_eq_single c]
  · by_cases h : r = c
    · subst h; cases r 0 <;> cases r 1 <;> simp
    · simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma cz2_conj_entry (P : QubitMatrix 2) (r c : BitString 2) :
    (cz2 * P * cz2) r c =
    (if r 0 && r 1 then (-1 : ℂ) else 1) * P r c * (if c 0 && c 1 then (-1 : ℂ) else 1) := by
  simp only [Matrix.mul_apply, cz2]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma isClifford_cz2 : IsClifford cz2 := by
  have hX : ∀ q : Fin 2, IsPauli (cz2 * pauliX q * cz2ᴴ) := by
    intro q
    rw [cz2_conjTranspose]
    fin_cases q
    · refine ⟨0, fun i => decide (i = 0), fun i => decide (i = 1), ?_⟩
      ext r c
      rw [cz2_conj_entry]
      simp only [pauliX, pauliMatrix, Fin.val_zero, pow_zero, one_mul, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one, Fin.prod_univ_two,
        Fin.isValue, Fin.reduceEq, decide_true, decide_false, Bool.true_and, Bool.false_and]
      by_cases h : r = fun i => c i ^^ decide (i = 0)
      · have hr0 : r 0 = !c 0 := by simpa using congr_fun h 0
        have hr1 : r 1 = c 1 := by simpa using congr_fun h 1
        simp only [h, ↓reduceIte]
        cases hc0 : c 0 <;> cases hc1 : c 1 <;> simp [hr0, hr1, hc0, hc1]
      · simp [h]
    · refine ⟨0, fun i => decide (i = 1), fun i => decide (i = 0), ?_⟩
      ext r c
      rw [cz2_conj_entry]
      simp only [pauliX, pauliMatrix, Fin.val_zero, pow_zero, one_mul, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one, Fin.prod_univ_two,
        Fin.isValue, Fin.reduceEq, decide_true, decide_false, Bool.true_and, Bool.false_and]
      by_cases h : r = fun i => c i ^^ decide (i = 1)
      · have hr0 : r 0 = c 0 := by simpa using congr_fun h 0
        have hr1 : r 1 = !c 1 := by simpa using congr_fun h 1
        simp only [h, ↓reduceIte]
        cases hc0 : c 0 <;> cases hc1 : c 1 <;> simp [hr0, hr1, hc0, hc1]
      · simp [h]
  have hZ : ∀ q : Fin 2, IsPauli (cz2 * pauliZ q * cz2ᴴ) := by
    intro q
    rw [cz2_conjTranspose]
    refine ⟨0, fun _ => false, fun i => decide (i = q), ?_⟩
    ext r c
    rw [cz2_conj_entry]
    simp only [pauliZ, pauliMatrix, show (fun i : Fin 2 => c i ^^ false) = c from
      funext fun i => by simp]
    by_cases h : r = c
    · subst h; fin_cases q <;> cases h0 : r 0 <;> cases h1 : r 1 <;> simp [h0, h1]
    · simp [h]
  refine isClifford_of_generators cz2 cz2_mem_unitary hX hZ ?_ ?_
  · intro q; simpa [cz2_conjTranspose] using hX q
  · intro q; simpa [cz2_conjTranspose] using hZ q

/-! ### Stabilizer and HasStabilizerExpansion closure lemmas -/

private lemma isStabilizer_zero (n : ℕ) :
    IsStabilizer (fun x : BitString n => if x = fun _ => false then (1 : ℂ) else 0) :=
  ⟨1, isClifford_one, by ext x; simp [Matrix.one_apply]⟩

private lemma isStabilizer_compBasis {n : ℕ} (y : BitString n) :
    IsStabilizer (fun x : BitString n => if x = y then (1 : ℂ) else 0) := by
  refine ⟨pauliMatrix 0 y (fun _ => false), isClifford_pauli 0 y (fun _ => false), ?_⟩
  ext x
  simp [pauliMatrix]

private lemma isStabilizer_apply_clifford {n : ℕ} {U : QubitMatrix n} {ψ : QubitVector n}
    (hU : IsClifford U) (hψ : IsStabilizer ψ) :
    IsStabilizer (U.mulVec ψ) := by
  rcases hψ with ⟨V, hV, rfl⟩
  refine ⟨U * V, isClifford_mul hU hV, ?_⟩
  ext x
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma isStabilizer_kron {n m : ℕ} {ψ : QubitVector n} {φ : QubitVector m}
    (hψ : IsStabilizer ψ) (hφ : IsStabilizer φ) :
    IsStabilizer (kronVec ψ φ) := by
  rcases hψ with ⟨U, hU, rfl⟩
  rcases hφ with ⟨V, hV, rfl⟩
  refine ⟨kronMat U V, isClifford_kron hU hV, ?_⟩
  ext x
  simp [kronVec, kronMat]
  rfl

private lemma isStabilizer_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {ψ : QubitVector m}
    (hψ : IsStabilizer ψ) : IsStabilizer (reindexVec e ψ) := by
  rcases hψ with ⟨U, hU, rfl⟩
  refine ⟨reindexMat e U, isClifford_reindex e hU, ?_⟩
  ext x
  simp [reindexVec, reindexMat, Function.comp_def]

private lemma hasExp_zero {n : ℕ} : HasStabilizerExpansion (0 : QubitVector n) 0 :=
  ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun _ => by simp⟩

private lemma hasExp_single {n : ℕ} {ψ : QubitVector n} (c : ℂ) (hψ : IsStabilizer ψ) :
    HasStabilizerExpansion (c • ψ) 1 :=
  ⟨fun _ => c, fun _ => ψ, fun _ => hψ, fun _ => by simp⟩

private lemma hasExp_smul {n k : ℕ} {ψ : QubitVector n} (c : ℂ)
    (h : HasStabilizerExpansion ψ k) : HasStabilizerExpansion (c • ψ) k := by
  rcases h with ⟨coeff, state, hst, heq⟩
  refine ⟨fun j => c * coeff j, state, hst, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, heq x, Finset.mul_sum, mul_assoc]

private lemma hasExp_add {n k₁ k₂ : ℕ} {ψ φ : QubitVector n}
    (h₁ : HasStabilizerExpansion ψ k₁) (h₂ : HasStabilizerExpansion φ k₂) :
    HasStabilizerExpansion (ψ + φ) (k₁ + k₂) := by
  rcases h₁ with ⟨c₁, s₁, hst₁, heq₁⟩
  rcases h₂ with ⟨c₂, s₂, hst₂, heq₂⟩
  refine ⟨Fin.addCases c₁ c₂, Fin.addCases s₁ s₂, ?_, ?_⟩
  · intro j; refine Fin.addCases ?_ ?_ j
    · intro i; simpa using hst₁ i
    · intro i; simpa using hst₂ i
  · intro x
    rw [Fin.sum_univ_add]
    simp [heq₁ x, heq₂ x]

private lemma hasExp_mono {n k₁ k₂ : ℕ} {ψ : QubitVector n}
    (h : HasStabilizerExpansion ψ k₁) (hle : k₁ ≤ k₂) :
    HasStabilizerExpansion ψ k₂ := by
  rcases h with ⟨c, s, hst, heq⟩
  refine ⟨fun j => if hj : j.val < k₁ then c ⟨j.val, hj⟩ else 0,
    fun j => if hj : j.val < k₁ then s ⟨j.val, hj⟩ else fun x => if x = fun _ => false then 1 else 0,
    fun j => by dsimp only; split_ifs; exact hst _; exact isStabilizer_zero n, fun x => ?_⟩
  rw [heq x]
  symm
  calc ∑ j : Fin k₂, (if hj : j.val < k₁ then c ⟨j.val, hj⟩ else 0) *
          (if hj : j.val < k₁ then s ⟨j.val, hj⟩ else fun x => if x = fun _ => false then 1 else 0) x
      = ∑ j ∈ Finset.univ.filter (fun j : Fin k₂ => j.val < k₁),
          if hj : j.val < k₁ then c ⟨j.val, hj⟩ * s ⟨j.val, hj⟩ x else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ i : Fin k₁, c i * s i x := by
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; ext; exact congr_arg (fun t : Fin k₁ => t.val) h
        · intro i _; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · intro j hj; simp [(Finset.mem_filter.mp hj).2]

private lemma hasExp_kron {n m k₁ k₂ : ℕ} {ψ : QubitVector n} {φ : QubitVector m}
    (h₁ : HasStabilizerExpansion ψ k₁) (h₂ : HasStabilizerExpansion φ k₂) :
    HasStabilizerExpansion (kronVec ψ φ) (k₁ * k₂) := by
  rcases h₁ with ⟨c₁, s₁, hst₁, heq₁⟩
  rcases h₂ with ⟨c₂, s₂, hst₂, heq₂⟩
  let e : Fin (k₁ * k₂) ≃ Fin k₁ × Fin k₂ := finProdFinEquiv.symm
  refine ⟨fun j => c₁ (e j).1 * c₂ (e j).2,
    fun j => kronVec (s₁ (e j).1) (s₂ (e j).2),
    fun j => isStabilizer_kron (hst₁ _) (hst₂ _), fun x => ?_⟩
  simp only [kronVec, heq₁ (bitLeft x), heq₂ (bitRight x), Finset.sum_mul_sum]
  symm
  rw [Fintype.sum_equiv e
    (fun j => c₁ (e j).1 * c₂ (e j).2 * (s₁ (e j).1 (bitLeft x) * s₂ (e j).2 (bitRight x)))
    (fun p => c₁ p.1 * c₂ p.2 * (s₁ p.1 (bitLeft x) * s₂ p.2 (bitRight x)))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma hasExp_reindex {m n k : ℕ} (e : Fin m ≃ Fin n) {ψ : QubitVector m}
    (h : HasStabilizerExpansion ψ k) : HasStabilizerExpansion (reindexVec e ψ) k := by
  rcases h with ⟨c, s, hst, heq⟩
  refine ⟨c, fun j => reindexVec e (s j), fun j => isStabilizer_reindex e (hst j), fun x => ?_⟩
  exact heq (x ∘ e)

private lemma hasExp_any {n : ℕ} (ψ : QubitVector n) :
    HasStabilizerExpansion ψ (2 ^ n) := by
  have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
  let e : Fin (2 ^ n) ≃ BitString n := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => ψ (e j),
    fun j x => if x = e j then (1 : ℂ) else 0,
    fun j => isStabilizer_compBasis (e j), fun x => ?_⟩
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro j _ hne
    have : x ≠ e j := fun h => hne (e.symm_apply_eq.mpr h).symm
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### The three two-qubit face embedding letters -/

private inductive Letter : Type
  | a | b | c
  deriving DecidableEq

private instance : Fintype Letter where
  elems := {.a, .b, .c}
  complete := fun l => by cases l <;> simp

private def iotaLetter : Letter → QubitVector 2
  | .a => fun x => if x 0 && x 1 then -Complex.I else Complex.I
  | .b => fun x => match x 0, x 1 with
      | false, false => 1 - Complex.I
      | true, true => 1 + Complex.I
      | _, _ => 0
  | .c => fun x => match x 0, x 1 with
      | false, false => 1
      | true, true => 1
      | _, _ => Complex.I

private lemma iotaA_eq_smul_stab :
    ∃ ψ : QubitVector 2, IsStabilizer ψ ∧ iotaLetter .a = (2 * Complex.I) • ψ := by
  let U : QubitMatrix 2 := cz2 * kronMat hadamard1 hadamard1
  have hU : IsClifford U := isClifford_mul isClifford_cz2
    (isClifford_kron isClifford_hadamard1 isClifford_hadamard1)
  refine ⟨fun x => U x (fun _ => false), ⟨U, hU, rfl⟩, ?_⟩
  ext x
  simp only [iotaLetter, Pi.smul_apply, smul_eq_mul, U, Matrix.mul_apply, cz2, kronMat, hadamard1]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, bitLeft, bitRight, Bool.and_false, Bool.false_eq_true, mul_one]
    have hsq := sqrt2_inv_sq
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [hx0, hx1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · linear_combination -2 * Complex.I * hsq
    · linear_combination -2 * Complex.I * hsq
    · linear_combination -2 * Complex.I * hsq
    · linear_combination 2 * Complex.I * hsq
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma iotaB_eq_smul_stab :
    ∃ ψ : QubitVector 2, IsStabilizer ψ ∧
      iotaLetter .b = ((Real.sqrt 2 : ℂ) * (1 - Complex.I)) • ψ := by
  let U : QubitMatrix 2 :=
    kronMat (1 : QubitMatrix 1) hadamard1 * cz2 *
    kronMat phaseS1 (1 : QubitMatrix 1) * kronMat hadamard1 hadamard1
  have hU : IsClifford U :=
    isClifford_mul
      (isClifford_mul
        (isClifford_mul (isClifford_kron isClifford_one isClifford_hadamard1) isClifford_cz2)
        (isClifford_kron isClifford_phaseS1 isClifford_one))
      (isClifford_kron isClifford_hadamard1 isClifford_hadamard1)
  refine ⟨fun x => U x (fun _ => false), ⟨U, hU, rfl⟩, ?_⟩
  have hbit2_sum : ∀ (f : BitString 2 → ℂ),
      (∑ y : BitString 2, f y) =
      f (fun i => match i with | 0 => false | 1 => false) +
      f (fun i => match i with | 0 => false | 1 => true) +
      f (fun i => match i with | 0 => true | 1 => false) +
      f (fun i => match i with | 0 => true | 1 => true) := by
    intro f
    let e : BitString 2 ≃ Bool × Bool :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun p i => match i with | 0 => p.1 | 1 => p.2
        left_inv := fun y => bit2_ext rfl rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e f (fun p => f (e.symm p)) (fun y => by
      congr 1; exact (e.symm_apply_apply y).symm)]
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, e]; ring
  ext x
  have hUval : U x (fun _ => false) =
      (Real.sqrt 2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ *
      (∑ b : Bool, (if x 1 && b then (-1 : ℂ) else 1) *
        (if x 0 then Complex.I else 1) * (if x 0 && b then (-1 : ℂ) else 1)) := by
    simp only [U, Matrix.mul_assoc]
    have h1 : ∀ y : BitString 2,
        (cz2 * (kronMat phaseS1 (1 : QubitMatrix 1) * kronMat hadamard1 hadamard1))
          y (fun _ => false) =
        (if y 0 && y 1 then (-1 : ℂ) else 1) *
        (if y 0 then Complex.I else 1) * (2 : ℂ)⁻¹ := by
      intro y
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · simp only [cz2, ↓reduceIte, Matrix.mul_apply]
        rw [Finset.sum_eq_single y]
        · simp only [kronMat, phaseS1, Matrix.one_apply, hadamard1, bitLeft, bitRight,
            Fin.castAdd_zero, Fin.natAdd_zero, Fin.reduceEq, ↓reduceIte, mul_one,
            Bool.and_false, Bool.false_eq_true, mul_assoc, sqrt2_inv_sq]
          rfl
        · intro k _ hk
          have hne : ¬ (bitLeft (n := 1) (m := 1) y = bitLeft (n := 1) (m := 1) k ∧
                        bitRight (n := 1) (m := 1) y = bitRight (n := 1) (m := 1) k) := by
            intro ⟨hl, hr⟩; exact hk (bit2_ext (congr_fun hl 0).symm (congr_fun hr 0).symm)
          by_cases hl : bitLeft (n := 1) (m := 1) y = bitLeft (n := 1) (m := 1) k
          · have hr : bitRight (n := 1) (m := 1) y ≠ bitRight (n := 1) (m := 1) k :=
              fun h => hne ⟨hl, h⟩
            simp [kronMat, Matrix.one_apply, hr]
          · simp [kronMat, phaseS1, hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk; simp [cz2, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Matrix.mul_apply, hbit2_sum]
    simp only [h1, kronMat, Matrix.one_apply, hadamard1, Fintype.sum_bool]
    have hbl_eq : ∀ y : BitString 2,
        (bitLeft (n := 1) (m := 1) x = bitLeft (n := 1) (m := 1) y) ↔ x 0 = y 0 := fun y =>
      ⟨fun h => congr_fun h 0, fun h => bit1_ext h⟩
    have hnat : ∀ y : BitString 2, bitRight (n := 1) (m := 1) y 0 = y 1 := fun _ => rfl
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    · simp only [hbl_eq, hnat, Fin.isValue, hx0, hx1, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, mul_zero, add_zero, zero_add,
        Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true]
      ring
  rw [Pi.smul_apply, smul_eq_mul, hUval]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [iotaLetter, hx0, hx1, Fintype.sum_bool, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hsqrt] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma iotaC_eq_smul_stab :
    ∃ ψ : QubitVector 2, IsStabilizer ψ ∧ iotaLetter .c = (2 : ℂ) • ψ := by
  let U : QubitMatrix 2 :=
    cz2 * kronMat phaseS1 phaseS1 * kronMat hadamard1 hadamard1
  have hU : IsClifford U :=
    isClifford_mul
      (isClifford_mul isClifford_cz2 (isClifford_kron isClifford_phaseS1 isClifford_phaseS1))
      (isClifford_kron isClifford_hadamard1 isClifford_hadamard1)
  refine ⟨fun x => U x (fun _ => false), ⟨U, hU, rfl⟩, ?_⟩
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, U, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [cz2, kronMat, phaseS1, hadamard1, bitLeft, bitRight, ↓reduceIte,
        Fin.castAdd_zero, Fin.natAdd_zero, Fin.reduceEq, Bool.and_false, Bool.false_eq_true,
        mul_one]
      change _ = 2 * ((if x 0 && x 1 then (-1 : ℂ) else 1) *
        ((if x 0 then Complex.I else 1) * (if x 1 then Complex.I else 1) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)))
      have hsq := sqrt2_inv_sq
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp only [iotaLetter, hx0, hx1, Bool.false_and, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, mul_one, one_mul]
      · linear_combination -2 * hsq
      · linear_combination -2 * Complex.I * hsq
      · linear_combination -2 * Complex.I * hsq
      · rw [hsq, ← sq, Complex.I_sq]; norm_num
    · intro k _ hk
      have hne : ¬ (bitLeft (n := 1) (m := 1) x = bitLeft (n := 1) (m := 1) k ∧
                    bitRight (n := 1) (m := 1) x = bitRight (n := 1) (m := 1) k) := by
        intro ⟨hl, hr⟩; exact hk (bit2_ext (congr_fun hl 0).symm (congr_fun hr 0).symm)
      by_cases hl : bitLeft (n := 1) (m := 1) x = bitLeft (n := 1) (m := 1) k
      · have hr : bitRight (n := 1) (m := 1) x ≠ bitRight (n := 1) (m := 1) k :=
          fun h => hne ⟨hl, h⟩
        simp [kronMat, phaseS1, hr]
      · simp [kronMat, phaseS1, hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [cz2, Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma iotaLetter_eq_smul_stab (l : Letter) :
    ∃ (c : ℂ) (ψ : QubitVector 2), IsStabilizer ψ ∧ iotaLetter l = c • ψ := by
  cases l
  · obtain ⟨ψ, hψ, heq⟩ := iotaA_eq_smul_stab; exact ⟨2 * Complex.I, ψ, hψ, heq⟩
  · obtain ⟨ψ, hψ, heq⟩ := iotaB_eq_smul_stab
    exact ⟨(Real.sqrt 2 : ℂ) * (1 - Complex.I), ψ, hψ, heq⟩
  · obtain ⟨ψ, hψ, heq⟩ := iotaC_eq_smul_stab; exact ⟨2, ψ, hψ, heq⟩

/-! ### Section 2: Symbolic Word Algebra and the 4017-Term Identity for `v^{⊗16}` -/

private noncomputable def faceZ : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private lemma faceZ_sq : faceZ ^ 2 = faceZ - 1 := by
  unfold faceZ
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq, hs]
  ring

private noncomputable def letterVec : Letter → Bool → ℂ
  | .a, false => 1
  | .a, true  => 0
  | .b, false => 0
  | .b, true  => 1
  | .c, _     => 1

private noncomputable def vVec : Bool → ℂ
  | false => 1
  | true  => faceZ

private abbrev Word (k : ℕ) := Fin k → Letter

private noncomputable def evalWord {k : ℕ} (w : Word k) : QubitVector k := fun x =>
  ∏ i : Fin k, letterVec (w i) (x i)

private noncomputable def vPow (k : ℕ) : QubitVector k := fun x =>
  ∏ i : Fin k, vVec (x i)

private noncomputable def evalList {k : ℕ} : List (ℂ × Word k) → QubitVector k
  | [] => 0
  | (α, w) :: L => α • evalWord w + evalList L

private lemma evalList_nil {k : ℕ} : evalList ([] : List (ℂ × Word k)) = 0 := rfl

private lemma evalList_cons {k : ℕ} (α : ℂ) (w : Word k) (L : List (ℂ × Word k)) :
    evalList ((α, w) :: L) = α • evalWord w + evalList L := rfl

private lemma evalList_append {k : ℕ} (L₁ L₂ : List (ℂ × Word k)) :
    evalList (L₁ ++ L₂) = evalList L₁ + evalList L₂ := by
  induction L₁ with
  | nil => simp [evalList]
  | cons t L ih => rcases t with ⟨α, w⟩; simp [evalList, ih, add_assoc]

private lemma evalList_flatMap {α : Type*} {k : ℕ} (xs : List α) (f : α → List (ℂ × Word k)) :
    evalList (xs.flatMap f) = (xs.map (fun a => evalList (f a))).sum := by
  induction xs with
  | nil => simp [evalList]
  | cons a xs ih => simp [List.flatMap_cons, evalList_append, ih]

private def scaleList {k : ℕ} (s : ℂ) (L : List (ℂ × Word k)) : List (ℂ × Word k) :=
  L.map (fun t => (s * t.1, t.2))

private lemma scaleList_length {k : ℕ} (s : ℂ) (L : List (ℂ × Word k)) :
    (scaleList s L).length = L.length := by
  simp [scaleList]

private lemma evalList_scaleList {k : ℕ} (s : ℂ) (L : List (ℂ × Word k)) :
    evalList (scaleList s L) = s • evalList L := by
  induction L with
  | nil => simp [scaleList, evalList]
  | cons t L ih =>
    rcases t with ⟨α, w⟩
    change (s * α) • evalWord w + evalList (scaleList s L) = s • (α • evalWord w + evalList L)
    rw [ih, smul_add, mul_smul]

private def concatWord {k₁ k₂ : ℕ} (w₁ : Word k₁) (w₂ : Word k₂) : Word (k₁ + k₂) :=
  Fin.append w₁ w₂

private lemma evalWord_concat {k₁ k₂ : ℕ} (w₁ : Word k₁) (w₂ : Word k₂) :
    evalWord (concatWord w₁ w₂) = kronVec (evalWord w₁) (evalWord w₂) := by
  ext x
  simp only [evalWord, kronVec, concatWord, bitLeft, bitRight]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]

private def mulList {k₁ k₂ : ℕ} (L₁ : List (ℂ × Word k₁)) (L₂ : List (ℂ × Word k₂)) :
    List (ℂ × Word (k₁ + k₂)) :=
  L₁.flatMap (fun t₁ => L₂.map (fun t₂ => (t₁.1 * t₂.1, concatWord t₁.2 t₂.2)))

private lemma mulList_length {k₁ k₂ : ℕ} (L₁ : List (ℂ × Word k₁)) (L₂ : List (ℂ × Word k₂)) :
    (mulList L₁ L₂).length = L₁.length * L₂.length := by
  simp [mulList, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

private lemma evalList_mulList {k₁ k₂ : ℕ} (L₁ : List (ℂ × Word k₁)) (L₂ : List (ℂ × Word k₂)) :
    evalList (mulList L₁ L₂) = kronVec (evalList L₁) (evalList L₂) := by
  have hk_add : ∀ (a b : QubitVector k₁) (c : QubitVector k₂),
      kronVec (a + b) c = kronVec a c + kronVec b c := fun _ _ _ => by
    ext x; simp [kronVec, add_mul]
  have hk_add_r : ∀ (a : QubitVector k₁) (b c : QubitVector k₂),
      kronVec a (b + c) = kronVec a b + kronVec a c := fun _ _ _ => by
    ext x; simp [kronVec, mul_add]
  have hk_smul : ∀ (α : ℂ) (a : QubitVector k₁) (b : QubitVector k₂),
      kronVec (α • a) b = α • kronVec a b := fun _ _ _ => by
    ext x; simp [kronVec, mul_assoc]
  have hk_smul_r : ∀ (α : ℂ) (a : QubitVector k₁) (b : QubitVector k₂),
      kronVec a (α • b) = α • kronVec a b := fun _ _ _ => by
    ext x; simp [kronVec]; ring
  have hk_zero_l : ∀ (b : QubitVector k₂), kronVec (0 : QubitVector k₁) b = 0 := fun _ => by
    ext x; simp [kronVec]
  have hk_zero_r : ∀ (a : QubitVector k₁), kronVec a (0 : QubitVector k₂) = 0 := fun _ => by
    ext x; simp [kronVec]
  induction L₁ with
  | nil => simp [mulList, evalList, hk_zero_l]
  | cons t₁ L₁ ih₁ =>
    rcases t₁ with ⟨α₁, w₁⟩
    simp only [mulList, List.flatMap_cons, evalList_append, evalList_cons, hk_add, hk_smul]
    congr 1
    have hinner : ∀ (M : List (ℂ × Word k₂)),
        evalList (M.map (fun t₂ => (α₁ * t₂.1, concatWord w₁ t₂.2))) =
        kronVec (α₁ • evalWord w₁) (evalList M) := by
      intro M
      induction M with
      | nil => simp [evalList, hk_zero_r]
      | cons t₂ M ihM =>
        rcases t₂ with ⟨α₂, w₂⟩
        ext x
        simp only [List.map_cons, evalList_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          ihM, evalWord_concat, kronVec]
        ring
    rw [hinner L₂, hk_smul]

private def mkW4 (l₀ l₁ l₂ l₃ : Letter) : Word 4 := ![l₀, l₁, l₂, l₃]
private def constW4 (l : Letter) : Word 4 := fun _ => l
private def symW4 (α : ℂ) (w₁ w₂ : Word 4) : List (ℂ × Word 4) := [(α, w₁), (α, w₂)]

/-- Non-constant word lists for the matrix `𝓜` from Section `sec:face`. -/
private noncomputable def Mnc : Fin 3 → Fin 3 → List (ℂ × Word 4)
  | 0, 0 => symW4 1 (mkW4 .a .c .a .c) (mkW4 .c .a .c .a)
  | 0, 1 => symW4 (-faceZ) (mkW4 .a .b .b .a) (mkW4 .b .a .a .b)
  | 0, 2 => symW4 (1 - faceZ) (mkW4 .b .b .c .c) (mkW4 .c .c .b .b)
  | 1, 0 => symW4 1 (mkW4 .a .a .b .b) (mkW4 .b .b .a .a)
  | 1, 1 => symW4 (-faceZ) (mkW4 .b .c .b .c) (mkW4 .c .b .c .b)
  | 1, 2 => symW4 (1 - faceZ) (mkW4 .a .c .c .a) (mkW4 .c .a .a .c)
  | 2, 0 => symW4 (-1) (mkW4 .b .c .c .b) (mkW4 .c .b .b .c)
  | 2, 1 => symW4 faceZ (mkW4 .a .a .c .c) (mkW4 .c .c .a .a)
  | 2, 2 => symW4 (faceZ - 1) (mkW4 .a .b .a .b) (mkW4 .b .a .b .a)

/-- Constant word lists for the matrix `𝓜` from Section `sec:face`. -/
private noncomputable def Mc : Fin 3 → Fin 3 → List (ℂ × Word 4)
  | 0, 0 => []
  | 0, 1 => [(2 * faceZ - 1, constW4 .b)]
  | 0, 2 => []
  | 1, 0 => [(faceZ - 2, constW4 .a)]
  | 1, 1 => []
  | 1, 2 => [(2 * faceZ - 1, constW4 .c)]
  | 2, 0 => [(2 - faceZ, constW4 .b), (1 + faceZ, constW4 .c)]
  | 2, 1 => [(1 - 2 * faceZ, constW4 .a)]
  | 2, 2 => []

private noncomputable def mConstCoeff : Fin 3 → Fin 3 → Letter → ℂ
  | 0, 1, .b => 2 * faceZ - 1
  | 1, 0, .a => faceZ - 2
  | 1, 2, .c => 2 * faceZ - 1
  | 2, 0, .b => 2 - faceZ
  | 2, 0, .c => 1 + faceZ
  | 2, 1, .a => 1 - 2 * faceZ
  | _, _, _  => 0

private lemma evalList_Mc_eq (i j : Fin 3) :
    evalList (Mc i j) =
    mConstCoeff i j .a • evalWord (constW4 .a) +
    mConstCoeff i j .b • evalWord (constW4 .b) +
    mConstCoeff i j .c • evalWord (constW4 .c) := by
  fin_cases i <;> fin_cases j <;> simp [Mc, mConstCoeff, evalList, add_assoc]

/-- Transposed matrix `T = 𝓜ᵀ`. -/
private noncomputable def Tnc (i j : Fin 3) : List (ℂ × Word 4) := Mnc j i
private noncomputable def Tc (i j : Fin 3) : List (ℂ × Word 4) := Mc j i
private noncomputable def tConstCoeff (i j : Fin 3) (l : Letter) : ℂ := mConstCoeff j i l
private noncomputable def Tmat (i j : Fin 3) : QubitVector 4 :=
  evalList (Tnc i j) + evalList (Tc i j)

private noncomputable def nCoeff : Letter → ℂ
  | .a => faceZ - 1
  | .b => faceZ - 1
  | .c => -faceZ

private noncomputable def dCoeff : Letter → ℂ
  | .a => 1
  | .b => -faceZ
  | .c => 1

private noncomputable def Nvec : QubitVector 4 :=
  nCoeff .a • evalWord (constW4 .a) +
  nCoeff .b • evalWord (constW4 .b) +
  nCoeff .c • evalWord (constW4 .c)

private noncomputable def Dvec : QubitVector 4 :=
  dCoeff .a • evalWord (constW4 .a) +
  dCoeff .b • evalWord (constW4 .b) +
  dCoeff .c • evalWord (constW4 .c)

private lemma evalWord_mkW4 (l₀ l₁ l₂ l₃ : Letter) (y : BitString 4) :
    evalWord (mkW4 l₀ l₁ l₂ l₃) y =
    letterVec l₀ (y 0) * letterVec l₁ (y 1) * letterVec l₂ (y 2) * letterVec l₃ (y 3) := by
  simp only [evalWord, mkW4, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

private lemma evalWord_constW4 (l : Letter) (y : BitString 4) :
    evalWord (constW4 l) y =
    letterVec l (y 0) * letterVec l (y 1) * letterVec l (y 2) * letterVec l (y 3) := by
  simp only [evalWord, constW4, Fin.prod_univ_four]

private lemma vPow4_eval (y : BitString 4) :
    vPow 4 y = vVec (y 0) * vVec (y 1) * vVec (y 2) * vVec (y 3) := by
  simp only [vPow, Fin.prod_univ_four]

private lemma faceZ_pow3 : faceZ ^ 3 = -1 := by
  linear_combination (faceZ + 1) * faceZ_sq

private lemma faceZ_pow4 : faceZ ^ 4 = -faceZ := by
  linear_combination (faceZ ^ 2 + faceZ) * faceZ_sq

private lemma faceZ_mul_self : faceZ * faceZ = faceZ - 1 := by
  simpa [sq] using faceZ_sq

private lemma Tmat_eig_n0 (i : Fin 3) (y : BitString 4) :
    Tmat i 0 y + Tmat i 1 y - Tmat i 2 y =
    (match i with | 0 => 1 | 1 => 1 | 2 => -1) * Nvec y := by
  have hz := faceZ_sq
  fin_cases i <;>
  · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hy3 : y 3 <;>
    · simp only [Tmat, Tnc, Tc, Mnc, Mc, symW4, evalList, Pi.add_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, evalWord_mkW4, evalWord_constW4, Nvec, nCoeff,
        letterVec, hy0, hy1, hy2, hy3]
      first
      | ring
      | linear_combination hz
      | linear_combination -hz
      | linear_combination 2 * hz
      | linear_combination -2 * hz
      | linear_combination (faceZ + 1) * hz
      | linear_combination -(faceZ + 1) * hz
      | linear_combination (faceZ ^ 2 + faceZ) * hz
      | linear_combination -(faceZ ^ 2 + faceZ) * hz

private lemma faceZ_close (p q : ℂ)
    (h : p = q) : p = q := h

private lemma Tmat_eig_e (j : Fin 3) (y : BitString 4) :
    (-faceZ) * Tmat 0 j y + Tmat 1 j y + (1 - faceZ) * Tmat 2 j y =
    (match j with | 0 => -faceZ | 1 => 1 | 2 => 1 - faceZ) * Dvec y := by
  have hs2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by rw [pow_succ, hs2]
  have hs4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3, neg_mul, ← sq, hI2]; norm_num
  fin_cases j <;>
  · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hy3 : y 3 <;>
    · simp only [Tmat, Tnc, Tc, Mnc, Mc, symW4, evalList, Pi.add_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, evalWord_mkW4, evalWord_constW4, Dvec, dCoeff,
        letterVec, hy0, hy1, hy2, hy3, faceZ]
      ring_nf
      try (simp only [hI4, hI3, hI2, hs4, hs3, hs2]; ring)

private lemma Tmat_mid_diag (y : BitString 4) :
    (Tmat 0 0 y + faceZ * Tmat 0 1 y) + (Tmat 2 0 y + faceZ * Tmat 2 1 y) = vPow 4 y := by
  have hs2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by rw [pow_succ, hs2]
  have hs4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3, neg_mul, ← sq, hI2]; norm_num
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> cases hy3 : y 3 <;>
  · simp only [Tmat, Tnc, Tc, Mnc, Mc, symW4, evalList, Pi.add_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, evalWord_mkW4, evalWord_constW4, vPow4_eval, vVec,
      letterVec, hy0, hy1, hy2, hy3, faceZ]
    ring_nf
    try (simp only [hI4, hI3, hI2, hs4, hs3, hs2]; ring)

private noncomputable def basisP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 0;
     1, faceZ, 1;
     -1, 0, 0]

private noncomputable def basisPinv : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, -1;
     1, 0, 1;
     -faceZ, 1, 1 - faceZ]

private lemma basisPinv_mul_P : basisPinv * basisP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisPinv, basisP, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma basisP_mul_Pinv : basisP * basisPinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisPinv, basisP, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma conj_Tmat_upper (y : BitString 4) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Tmat i j y
    let U := basisPinv * A * basisP
    U 1 0 = 0 ∧ U 2 0 = 0 ∧ U 2 1 = 0 ∧
    U 0 0 = Nvec y ∧ U 1 1 = vPow 4 y ∧ U 2 2 = Dvec y := by
  intro A U
  have hcol0 : ∀ i : Fin 3, (A * basisP) i 0 =
      (match i with | 0 => 1 | 1 => 1 | 2 => -1) * Nvec y := by
    intro i
    have h := Tmat_eig_n0 i y
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;>
    · simp only [A, basisP, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one] at h ⊢
      linear_combination h
  have hrow2 : ∀ j : Fin 3, (basisPinv * A) 2 j =
      (match j with | 0 => -faceZ | 1 => 1 | 2 => 1 - faceZ) * Dvec y := by
    intro j
    have h := Tmat_eig_e j y
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;>
    · simp only [A, basisPinv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one] at h ⊢
      linear_combination h
  have hU_assoc : U = basisPinv * (A * basisP) := Matrix.mul_assoc basisPinv A basisP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hcol0, basisPinv, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · rw [hU_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hcol0, basisPinv, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · simp only [U, Matrix.mul_apply, Fin.sum_univ_three, hrow2, basisP, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · rw [hU_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hcol0, basisPinv, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · rw [hU_assoc]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [A, basisPinv, basisP, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
    have h := Tmat_mid_diag y
    linear_combination h
  · simp only [U, Matrix.mul_apply, Fin.sum_univ_three, hrow2, basisP, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring

private lemma trace_mul4_upper (U₀ U₁ U₂ U₃ : Matrix (Fin 3) (Fin 3) ℂ)
    (h₀ : U₀ 1 0 = 0 ∧ U₀ 2 0 = 0 ∧ U₀ 2 1 = 0)
    (h₁ : U₁ 1 0 = 0 ∧ U₁ 2 0 = 0 ∧ U₁ 2 1 = 0)
    (h₂ : U₂ 1 0 = 0 ∧ U₂ 2 0 = 0 ∧ U₂ 2 1 = 0)
    (h₃ : U₃ 1 0 = 0 ∧ U₃ 2 0 = 0 ∧ U₃ 2 1 = 0) :
    (U₀ * U₁ * U₂ * U₃).trace =
    U₀ 0 0 * U₁ 0 0 * U₂ 0 0 * U₃ 0 0 +
    U₀ 1 1 * U₁ 1 1 * U₂ 1 1 * U₃ 1 1 +
    U₀ 2 2 * U₁ 2 2 * U₂ 2 2 * U₃ 2 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    h₀.1, h₀.2.1, h₀.2.2, h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2,
    h₃.1, h₃.2.1, h₃.2.2]
  ring

private noncomputable def tens4 (f₀ f₁ f₂ f₃ : QubitVector 4) : QubitVector 16 :=
  kronVec (kronVec f₀ f₁) (kronVec f₂ f₃)

private lemma tens4_eq_eval (f₀ f₁ f₂ f₃ : QubitVector 4) (x : BitString 16) :
    tens4 f₀ f₁ f₂ f₃ x =
    f₀ (fun q => x ⟨q.val, by omega⟩) *
    f₁ (fun q => x ⟨4 + q.val, by omega⟩) *
    f₂ (fun q => x ⟨8 + q.val, by omega⟩) *
    f₃ (fun q => x ⟨12 + q.val, by omega⟩) := by
  unfold tens4 kronVec bitLeft bitRight
  have h0 : (fun i : Fin 4 => x (Fin.castAdd 8 (Fin.castAdd 4 i))) =
      fun q => x ⟨q.val, by omega⟩ := by funext q; congr 1
  have h1 : (fun i : Fin 4 => x (Fin.castAdd 8 (Fin.natAdd 4 i))) =
      fun q => x ⟨4 + q.val, by omega⟩ := by funext q; congr 1
  have h2 : (fun i : Fin 4 => x (Fin.natAdd 8 (Fin.castAdd 4 i))) =
      fun q => x ⟨8 + q.val, by omega⟩ := by funext q; congr 1
  have h3 : (fun i : Fin 4 => x (Fin.natAdd 8 (Fin.natAdd 4 i))) =
      fun q => x ⟨12 + q.val, by omega⟩ := by funext q; congr 1; ext; dsimp; omega
  rw [h0, h1, h2, h3]; ring

private lemma vPow16_eq_tens4 : vPow 16 = tens4 (vPow 4) (vPow 4) (vPow 4) (vPow 4) := by
  ext x
  unfold vPow tens4 kronVec bitLeft bitRight
  have h16 := Fin.prod_univ_add (fun q : Fin ((4 + 4) + (4 + 4)) => vVec (x q))
  have hl := Fin.prod_univ_add (fun q : Fin (4 + 4) => vVec (x (Fin.castAdd 8 q)))
  have hr := Fin.prod_univ_add (fun q : Fin (4 + 4) => vVec (x (Fin.natAdd 8 q)))
  exact h16.trans (by rw [hl, hr])

private lemma trT4_eq (x : BitString 16) :
    (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      tens4 (Tmat i₀ i₁) (Tmat i₁ i₂) (Tmat i₂ i₃) (Tmat i₃ i₀) x) =
    vPow 16 x + tens4 Nvec Nvec Nvec Nvec x + tens4 Dvec Dvec Dvec Dvec x := by
  let y₀ : BitString 4 := fun q => x ⟨q.val, by omega⟩
  let y₁ : BitString 4 := fun q => x ⟨4 + q.val, by omega⟩
  let y₂ : BitString 4 := fun q => x ⟨8 + q.val, by omega⟩
  let y₃ : BitString 4 := fun q => x ⟨12 + q.val, by omega⟩
  let A₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Tmat i j y₀
  let A₁ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Tmat i j y₁
  let A₂ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Tmat i j y₂
  let A₃ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => Tmat i j y₃
  have hlhs : (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      tens4 (Tmat i₀ i₁) (Tmat i₁ i₂) (Tmat i₂ i₃) (Tmat i₃ i₀) x) =
      (A₀ * A₁ * A₂ * A₃).trace := by
    simp only [tens4_eq_eval, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    symm
    calc (A₀ * A₁ * A₂ * A₃) i₀ i₀
        = ∑ i₃ : Fin 3, (A₀ * A₁ * A₂) i₀ i₃ * A₃ i₃ i₀ := Matrix.mul_apply
      _ = ∑ i₃ : Fin 3, (∑ i₂ : Fin 3, (A₀ * A₁) i₀ i₂ * A₂ i₂ i₃) * A₃ i₃ i₀ :=
            Finset.sum_congr rfl fun i₃ _ => by rw [Matrix.mul_apply]
      _ = ∑ i₃ : Fin 3, ∑ i₂ : Fin 3, (A₀ * A₁) i₀ i₂ * A₂ i₂ i₃ * A₃ i₃ i₀ :=
            Finset.sum_congr rfl fun i₃ _ => Finset.sum_mul _ _ _
      _ = ∑ i₃ : Fin 3, ∑ i₂ : Fin 3,
            (∑ i₁ : Fin 3, A₀ i₀ i₁ * A₁ i₁ i₂) * A₂ i₂ i₃ * A₃ i₃ i₀ :=
            Finset.sum_congr rfl fun i₃ _ =>
              Finset.sum_congr rfl fun i₂ _ => by rw [Matrix.mul_apply]
      _ = ∑ i₃ : Fin 3, ∑ i₂ : Fin 3, ∑ i₁ : Fin 3,
            A₀ i₀ i₁ * A₁ i₁ i₂ * A₂ i₂ i₃ * A₃ i₃ i₀ :=
            Finset.sum_congr rfl fun i₃ _ =>
              Finset.sum_congr rfl fun i₂ _ => by
                rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i₂ : Fin 3, ∑ i₃ : Fin 3, ∑ i₁ : Fin 3,
            A₀ i₀ i₁ * A₁ i₁ i₂ * A₂ i₂ i₃ * A₃ i₃ i₀ := Finset.sum_comm
      _ = ∑ i₂ : Fin 3, ∑ i₁ : Fin 3, ∑ i₃ : Fin 3,
            A₀ i₀ i₁ * A₁ i₁ i₂ * A₂ i₂ i₃ * A₃ i₃ i₀ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
            A₀ i₀ i₁ * A₁ i₁ i₂ * A₂ i₂ i₃ * A₃ i₃ i₀ := Finset.sum_comm
  rw [hlhs]
  have htr : (A₀ * A₁ * A₂ * A₃).trace =
      ((basisPinv * A₀ * basisP) * (basisPinv * A₁ * basisP) *
       (basisPinv * A₂ * basisP) * (basisPinv * A₃ * basisP)).trace := by
    have heq : (basisPinv * A₀ * basisP) * (basisPinv * A₁ * basisP) *
        (basisPinv * A₂ * basisP) * (basisPinv * A₃ * basisP) =
        basisPinv * (A₀ * A₁ * A₂ * A₃ * basisP) := by
      calc (basisPinv * A₀ * basisP) * (basisPinv * A₁ * basisP) *
            (basisPinv * A₂ * basisP) * (basisPinv * A₃ * basisP)
          = basisPinv * A₀ * (basisP * basisPinv) * A₁ * (basisP * basisPinv) *
            A₂ * (basisP * basisPinv) * A₃ * basisP := by simp only [Matrix.mul_assoc]
        _ = basisPinv * (A₀ * A₁ * A₂ * A₃ * basisP) := by
            rw [basisP_mul_Pinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [heq, Matrix.trace_mul_comm basisPinv (A₀ * A₁ * A₂ * A₃ * basisP)]
    have hcancel : A₀ * A₁ * A₂ * A₃ * basisP * basisPinv = A₀ * A₁ * A₂ * A₃ := by
      rw [Matrix.mul_assoc, basisP_mul_Pinv, Matrix.mul_one]
    rw [hcancel]
  rw [htr]
  obtain ⟨h0a, h0b, h0c, h00, h01, h02⟩ := conj_Tmat_upper y₀
  obtain ⟨h1a, h1b, h1c, h10, h11, h12⟩ := conj_Tmat_upper y₁
  obtain ⟨h2a, h2b, h2c, h20, h21, h22⟩ := conj_Tmat_upper y₂
  obtain ⟨h3a, h3b, h3c, h30, h31, h32⟩ := conj_Tmat_upper y₃
  rw [trace_mul4_upper _ _ _ _ ⟨h0a, h0b, h0c⟩ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ ⟨h3a, h3b, h3c⟩,
      h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  rw [vPow16_eq_tens4, tens4_eq_eval, tens4_eq_eval, tens4_eq_eval]
  ring

private def mulList4 (L₀ L₁ L₂ L₃ : List (ℂ × Word 4)) : List (ℂ × Word 16) :=
  mulList (mulList L₀ L₁) (mulList L₂ L₃)

private lemma mulList4_length (L₀ L₁ L₂ L₃ : List (ℂ × Word 4)) :
    (mulList4 L₀ L₁ L₂ L₃).length = L₀.length * L₁.length * L₂.length * L₃.length := by
  unfold mulList4
  rw [mulList_length, mulList_length, mulList_length]
  ring

private lemma evalList_mulList4 (L₀ L₁ L₂ L₃ : List (ℂ × Word 4)) :
    evalList (mulList4 L₀ L₁ L₂ L₃) =
    tens4 (evalList L₀) (evalList L₁) (evalList L₂) (evalList L₃) := by
  simp only [mulList4, evalList_mulList, tens4]

private noncomputable def Tpart (i j : Fin 3) : Bool → List (ℂ × Word 4)
  | false => Tnc i j
  | true  => Tc i j

private def allBool4 : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun b₀ =>
  [false, true].flatMap fun b₁ =>
  [false, true].flatMap fun b₂ =>
  [false, true].map fun b₃ => (b₀, b₁, b₂, b₃)

private def allNonConstBool4 : List (Bool × Bool × Bool × Bool) :=
  allBool4.filter (fun b => !(b.1 && b.2.1 && b.2.2.1 && b.2.2.2))

private def allIdx4 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  [0, 1, 2].flatMap fun i₀ =>
  [0, 1, 2].flatMap fun i₁ =>
  [0, 1, 2].flatMap fun i₂ =>
  [0, 1, 2].map fun i₃ => (i₀, i₁, i₂, i₃)

private def allLetters : List Letter := [.a, .b, .c]

private def allConstLetter4 : List (Letter × Letter × Letter × Letter) :=
  allLetters.flatMap fun l₀ =>
  allLetters.flatMap fun l₁ =>
  allLetters.flatMap fun l₂ =>
  allLetters.map fun l₃ => (l₀, l₁, l₂, l₃)

private noncomputable def nonConstList : List (ℂ × Word 16) :=
  allIdx4.flatMap fun i =>
  allNonConstBool4.flatMap fun b =>
  mulList4 (Tpart i.1 i.2.1 b.1) (Tpart i.2.1 i.2.2.1 b.2.1)
           (Tpart i.2.2.1 i.2.2.2 b.2.2.1) (Tpart i.2.2.2 i.1 b.2.2.2)

private noncomputable def constCoeff16 (l₀ l₁ l₂ l₃ : Letter) : ℂ :=
  (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
    tConstCoeff i₀ i₁ l₀ * tConstCoeff i₁ i₂ l₁ *
    tConstCoeff i₂ i₃ l₂ * tConstCoeff i₃ i₀ l₃) -
  nCoeff l₀ * nCoeff l₁ * nCoeff l₂ * nCoeff l₃ -
  dCoeff l₀ * dCoeff l₁ * dCoeff l₂ * dCoeff l₃

private noncomputable def constList : List (ℂ × Word 16) :=
  allConstLetter4.map fun l =>
    (constCoeff16 l.1 l.2.1 l.2.2.1 l.2.2.2,
     Fin.append (Fin.append (constW4 l.1) (constW4 l.2.1))
                (Fin.append (constW4 l.2.2.1) (constW4 l.2.2.2)))

private noncomputable def v16List : List (ℂ × Word 16) := nonConstList ++ constList

private lemma sum_allIdx4 {α : Type*} [AddCommMonoid α]
    (f : Fin 3 × Fin 3 × Fin 3 × Fin 3 → α) :
    (allIdx4.map f).sum = ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      f (i₀, i₁, i₂, i₃) := by
  simp [allIdx4, Fin.sum_univ_three, add_assoc]

private lemma sum_allConstLetter4 {α : Type*} [AddCommMonoid α]
    (f : Letter × Letter × Letter × Letter → α) :
    (allConstLetter4.map f).sum = ∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter,
      f (l₀, l₁, l₂, l₃) := by
  have hl : ∀ g : Letter → α, (∑ l : Letter, g l) = g .a + g .b + g .c := by
    intro g
    let e : Letter ≃ Fin 3 :=
      { toFun := fun | .a => 0 | .b => 1 | .c => 2
        invFun := fun | 0 => .a | 1 => .b | 2 => .c
        left_inv := fun l => by cases l <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Fintype.sum_equiv e g (fun i => g (e.symm i)) (fun l => by cases l <;> rfl)]
    simp [Fin.sum_univ_three, e, add_assoc]
  simp [allConstLetter4, allLetters, hl, add_assoc]

private lemma sum_allBool4 {α : Type*} [AddCommMonoid α]
    (f : Bool × Bool × Bool × Bool → α) :
    (allBool4.map f).sum = ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      f (b₀, b₁, b₂, b₃) := by
  simp [allBool4, Fintype.sum_bool, add_comm, add_assoc]

private lemma nonConstList_length : nonConstList.length = 3936 := by
  have hlen : nonConstList.length =
      (allIdx4.map fun i =>
        (allNonConstBool4.map fun b =>
          (Tpart i.1 i.2.1 b.1).length * (Tpart i.2.1 i.2.2.1 b.2.1).length *
          (Tpart i.2.2.1 i.2.2.2 b.2.2.1).length * (Tpart i.2.2.2 i.1 b.2.2.2).length).sum).sum := by
    simp [nonConstList, List.length_flatMap, mulList4_length]
  rw [hlen]
  have hsub : ∀ i : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      (allNonConstBool4.map fun b =>
        (Tpart i.1 i.2.1 b.1).length * (Tpart i.2.1 i.2.2.1 b.2.1).length *
        (Tpart i.2.2.1 i.2.2.2 b.2.2.1).length * (Tpart i.2.2.2 i.1 b.2.2.2).length).sum +
      (Tc i.1 i.2.1).length * (Tc i.2.1 i.2.2.1).length *
      (Tc i.2.2.1 i.2.2.2).length * (Tc i.2.2.2 i.1).length =
      ((Tnc i.1 i.2.1).length + (Tc i.1 i.2.1).length) *
      ((Tnc i.2.1 i.2.2.1).length + (Tc i.2.1 i.2.2.1).length) *
      ((Tnc i.2.2.1 i.2.2.2).length + (Tc i.2.2.1 i.2.2.2).length) *
      ((Tnc i.2.2.2 i.1).length + (Tc i.2.2.2 i.1).length) := by
    intro i
    simp [allNonConstBool4, allBool4, Tpart]
    ring
  have hM : ∀ i j : Fin 3, (Tnc i j).length + (Tc i j).length =
      match j, i with
      | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 2
      | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 3
      | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hM0 : ∀ i j : Fin 3, (Tc i j).length =
      match j, i with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have htotal : (allIdx4.map fun i =>
      (allNonConstBool4.map fun b =>
        (Tpart i.1 i.2.1 b.1).length * (Tpart i.2.1 i.2.2.1 b.2.1).length *
        (Tpart i.2.2.1 i.2.2.2 b.2.2.1).length * (Tpart i.2.2.2 i.1 b.2.2.2).length).sum).sum +
      (allIdx4.map fun i =>
        (Tc i.1 i.2.1).length * (Tc i.2.1 i.2.2.1).length *
        (Tc i.2.2.1 i.2.2.2).length * (Tc i.2.2.2 i.1).length).sum =
      (allIdx4.map fun i =>
        ((Tnc i.1 i.2.1).length + (Tc i.1 i.2.1).length) *
        ((Tnc i.2.1 i.2.2.1).length + (Tc i.2.1 i.2.2.1).length) *
        ((Tnc i.2.2.1 i.2.2.2).length + (Tc i.2.2.1 i.2.2.2).length) *
        ((Tnc i.2.2.2 i.1).length + (Tc i.2.2.2 i.1).length)).sum := by
    have hadd : ∀ (L : List (Fin 3 × Fin 3 × Fin 3 × Fin 3))
        (f g : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℕ),
        (L.map f).sum + (L.map g).sum = (L.map (fun i => f i + g i)).sum := by
      intro L f g; induction L with
      | nil => simp
      | cons a L ih => simp [List.map_cons, List.sum_cons, ← ih]; omega
    rw [hadd]
    exact congr_arg List.sum (List.map_congr_left fun i _ => hsub i)
  have hsumM : (allIdx4.map fun i =>
      ((Tnc i.1 i.2.1).length + (Tc i.1 i.2.1).length) *
      ((Tnc i.2.1 i.2.2.1).length + (Tc i.2.1 i.2.2.1).length) *
      ((Tnc i.2.2.1 i.2.2.2).length + (Tc i.2.2.1 i.2.2.2).length) *
      ((Tnc i.2.2.2 i.1).length + (Tc i.2.2.2 i.1).length)).sum = 3944 := by
    simp only [sum_allIdx4, hM, Fin.sum_univ_three]
    norm_num
  have hsumM0 : (allIdx4.map fun i =>
      (Tc i.1 i.2.1).length * (Tc i.2.1 i.2.2.1).length *
      (Tc i.2.2.1 i.2.2.2).length * (Tc i.2.2.2 i.1).length).sum = 8 := by
    simp only [sum_allIdx4, hM0, Fin.sum_univ_three]
    norm_num
  omega

private lemma constList_length : constList.length = 81 := by
  simp [constList, allConstLetter4, allLetters]

private lemma v16List_length : v16List.length = 4017 := by
  simp [v16List, nonConstList_length, constList_length]

private lemma evalList_constList_eq (x : BitString 16) :
    evalList constList x =
    (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
      tens4 (evalList (Tc i₀ i₁)) (evalList (Tc i₁ i₂))
            (evalList (Tc i₂ i₃)) (evalList (Tc i₃ i₀)) x) -
    tens4 Nvec Nvec Nvec Nvec x - tens4 Dvec Dvec Dvec Dvec x := by
  have heval_map : ∀ (L : List (Letter × Letter × Letter × Letter))
      (c : Letter × Letter × Letter × Letter → ℂ),
      evalList (L.map fun l => (c l,
        Fin.append (Fin.append (constW4 l.1) (constW4 l.2.1))
                   (Fin.append (constW4 l.2.2.1) (constW4 l.2.2.2)))) x =
      (L.map fun l => c l * tens4 (evalWord (constW4 l.1)) (evalWord (constW4 l.2.1))
                                  (evalWord (constW4 l.2.2.1)) (evalWord (constW4 l.2.2.2)) x).sum := by
    intro L c
    induction L with
    | nil => simp [evalList]
    | cons l L ih =>
      simp only [List.map_cons, evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih,
        List.sum_cons]
      congr 1
      change c l * evalWord (concatWord (concatWord (constW4 l.1) (constW4 l.2.1))
                                        (concatWord (constW4 l.2.2.1) (constW4 l.2.2.2))) x = _
      simp only [evalWord_concat, tens4]
  rw [constList, heval_map, sum_allConstLetter4]
  have hsum4 : ∀ (a₀ a₁ a₂ a₃ : Letter → ℂ),
      (∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter,
        (a₀ l₀ * a₁ l₁ * a₂ l₂ * a₃ l₃) *
        tens4 (evalWord (constW4 l₀)) (evalWord (constW4 l₁))
              (evalWord (constW4 l₂)) (evalWord (constW4 l₃)) x) =
      tens4 (∑ l, a₀ l • evalWord (constW4 l))
            (∑ l, a₁ l • evalWord (constW4 l))
            (∑ l, a₂ l • evalWord (constW4 l))
            (∑ l, a₃ l • evalWord (constW4 l)) x := by
    intro a₀ a₁ a₂ a₃
    have hmul_sum4 : ∀ (f₀ f₁ f₂ f₃ : Letter → ℂ),
        (∑ l₀, f₀ l₀) * (∑ l₁, f₁ l₁) * (∑ l₂, f₂ l₂) * (∑ l₃, f₃ l₃) =
        ∑ l₀, ∑ l₁, ∑ l₂, ∑ l₃, f₀ l₀ * f₁ l₁ * f₂ l₂ * f₃ l₃ := by
      intro f₀ f₁ f₂ f₃
      rw [Finset.sum_mul_sum]
      calc (∑ i, ∑ j, f₀ i * f₁ j) * (∑ k, f₂ k) * (∑ m, f₃ m)
          = (∑ i, ∑ j, f₀ i * f₁ j) * ((∑ k, f₂ k) * (∑ m, f₃ m)) := by ring
        _ = (∑ i, ∑ j, f₀ i * f₁ j) * (∑ k, ∑ m, f₂ k * f₃ m) := by rw [Finset.sum_mul_sum]
        _ = ∑ i, (∑ j, f₀ i * f₁ j) * (∑ k, ∑ m, f₂ k * f₃ m) := by rw [Finset.sum_mul]
        _ = ∑ i, ∑ j, (f₀ i * f₁ j) * (∑ k, ∑ m, f₂ k * f₃ m) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ i, ∑ j, ∑ k, (f₀ i * f₁ j) * (∑ m, f₂ k * f₃ m) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ i, ∑ j, ∑ k, ∑ m, f₀ i * f₁ j * f₂ k * f₃ m := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    simp only [tens4_eq_eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmul_sum4]
    refine Finset.sum_congr rfl fun l₀ _ =>
      Finset.sum_congr rfl fun l₁ _ =>
      Finset.sum_congr rfl fun l₂ _ =>
      Finset.sum_congr rfl fun l₃ _ => by ring
  have hconst_sum : ∀ (f : Letter → ℂ),
      (∑ l : Letter, f l • evalWord (constW4 l)) =
      f .a • evalWord (constW4 .a) + f .b • evalWord (constW4 .b) +
      f .c • evalWord (constW4 .c) := by
    intro f
    ext y
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    let e : Letter ≃ Fin 3 :=
      { toFun := fun | .a => 0 | .b => 1 | .c => 2
        invFun := fun | 0 => .a | 1 => .b | 2 => .c
        left_inv := fun l => by cases l <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    rw [Fintype.sum_equiv e (fun l => f l * evalWord (constW4 l) y)
      (fun i => f (e.symm i) * evalWord (constW4 (e.symm i)) y) (fun l => by cases l <;> rfl)]
    simp [Fin.sum_univ_three, e, add_assoc]
  have hTc_eq : ∀ i j : Fin 3,
      evalList (Tc i j) = ∑ l : Letter, tConstCoeff i j l • evalWord (constW4 l) := by
    intro i j; rw [hconst_sum]; exact evalList_Mc_eq j i
  have hN_eq : Nvec = ∑ l : Letter, nCoeff l • evalWord (constW4 l) := by
    rw [hconst_sum]; rfl
  have hD_eq : Dvec = ∑ l : Letter, dCoeff l • evalWord (constW4 l) := by
    rw [hconst_sum]; rfl
  have hsum_push : ∀ (α β : Type) [Fintype α] [Fintype β] (f : α → Letter → Letter → Letter → Letter → ℂ),
      (∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter, ∑ a : α, f a l₀ l₁ l₂ l₃) =
      (∑ a : α, ∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter, f a l₀ l₁ l₂ l₃) := by
    intro α _ _ _ f
    have s1 : ∀ g : Letter → α → ℂ, (∑ l, ∑ a, g l a) = ∑ a, ∑ l, g l a := fun _ => Finset.sum_comm
    calc (∑ l₀, ∑ l₁, ∑ l₂, ∑ l₃, ∑ a, f a l₀ l₁ l₂ l₃)
        = ∑ l₀, ∑ l₁, ∑ l₂, ∑ a, ∑ l₃, f a l₀ l₁ l₂ l₃ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => s1 _
      _ = ∑ l₀, ∑ l₁, ∑ a, ∑ l₂, ∑ l₃, f a l₀ l₁ l₂ l₃ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => s1 _
      _ = ∑ l₀, ∑ a, ∑ l₁, ∑ l₂, ∑ l₃, f a l₀ l₁ l₂ l₃ := by
            refine Finset.sum_congr rfl fun _ _ => s1 _
      _ = ∑ a, ∑ l₀, ∑ l₁, ∑ l₂, ∑ l₃, f a l₀ l₁ l₂ l₃ := s1 _
  simp_rw [constCoeff16, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib,
    hTc_eq, hN_eq, hD_eq, ← hsum4]
  have hmain : (∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter,
      ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
        tConstCoeff i₀ i₁ l₀ * tConstCoeff i₁ i₂ l₁ *
        tConstCoeff i₂ i₃ l₂ * tConstCoeff i₃ i₀ l₃ *
        tens4 (evalWord (constW4 l₀)) (evalWord (constW4 l₁))
              (evalWord (constW4 l₂)) (evalWord (constW4 l₃)) x) =
      (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
        ∑ l₀ : Letter, ∑ l₁ : Letter, ∑ l₂ : Letter, ∑ l₃ : Letter,
          tConstCoeff i₀ i₁ l₀ * tConstCoeff i₁ i₂ l₁ *
          tConstCoeff i₂ i₃ l₂ * tConstCoeff i₃ i₀ l₃ *
          tens4 (evalWord (constW4 l₀)) (evalWord (constW4 l₁))
                (evalWord (constW4 l₂)) (evalWord (constW4 l₃)) x) := by
    rw [hsum_push (Fin 3) (Fin 3)]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [hsum_push (Fin 3) (Fin 3)]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [hsum_push (Fin 3) (Fin 3)]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    exact hsum_push (Fin 3) (Fin 3) _
  rw [hmain]

private lemma evalList_v16List : evalList v16List = vPow 16 := by
  ext x
  have hnon : evalList nonConstList x +
      (∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
        tens4 (evalList (Tc i₀ i₁)) (evalList (Tc i₁ i₂))
              (evalList (Tc i₂ i₃)) (evalList (Tc i₃ i₀)) x) =
      ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
        tens4 (Tmat i₀ i₁) (Tmat i₁ i₂) (Tmat i₂ i₃) (Tmat i₃ i₀) x := by
    have hsum_eval : ∀ {α : Type} (L : List α) (f : α → List (ℂ × Word 16)),
        evalList (L.flatMap f) x = (L.map fun a => evalList (f a) x).sum := by
      intro α L f
      induction L with
      | nil => simp [evalList]
      | cons a L ih =>
        simp only [List.flatMap_cons, evalList_append, Pi.add_apply, ih, List.map_cons,
          List.sum_cons]
    have hnc : evalList nonConstList x =
        (allIdx4.map fun i => (allNonConstBool4.map fun b =>
          tens4 (evalList (Tpart i.1 i.2.1 b.1)) (evalList (Tpart i.2.1 i.2.2.1 b.2.1))
                (evalList (Tpart i.2.2.1 i.2.2.2 b.2.2.1))
                (evalList (Tpart i.2.2.2 i.1 b.2.2.2)) x).sum).sum := by
      unfold nonConstList
      rw [hsum_eval allIdx4]
      exact congr_arg List.sum (List.map_congr_left fun i _ => by
        rw [hsum_eval allNonConstBool4]
        exact congr_arg List.sum (List.map_congr_left fun b _ => by rw [evalList_mulList4]))
    rw [hnc, sum_allIdx4]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₀ _ =>
      Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ => ?_
    simp [allNonConstBool4, allBool4, Tpart, Tmat, tens4_eq_eval]
    ring
  rw [v16List, evalList_append, Pi.add_apply, evalList_constList_eq]
  have htr := trT4_eq x
  linear_combination hnon + htr

/-! ### Section 3: Site-0 Split, Rotations `φ₀, φ₁, φ₂`, Pigeonhole, and Induction -/

private def splitFirst : List (ℂ × Word 16) →
    List (ℂ × Word 15) × List (ℂ × Word 15) × List (ℂ × Word 15)
  | [] => ([], [], [])
  | (α, w) :: L =>
    let (LA, LB, LC) := splitFirst L
    match w 0 with
    | .a => ((α, w ∘ Fin.succ) :: LA, LB, LC)
    | .b => (LA, (α, w ∘ Fin.succ) :: LB, LC)
    | .c => (LA, LB, (α, w ∘ Fin.succ) :: LC)

private lemma splitFirst_length (L : List (ℂ × Word 16)) :
    let (LA, LB, LC) := splitFirst L
    LA.length + LB.length + LC.length = L.length := by
  induction L with
  | nil => simp [splitFirst]
  | cons t L ih =>
    rcases t with ⟨α, w⟩
    simp only [splitFirst]
    cases w 0 <;> simp only [List.length_cons] <;> omega

private lemma splitFirst_eval (L : List (ℂ × Word 16)) (b : Bool) (y : BitString 15) :
    let (LA, LB, LC) := splitFirst L
    evalList L (Fin.cons b y) =
    if b then evalList LB y + evalList LC y else evalList LA y + evalList LC y := by
  induction L with
  | nil => cases b <;> simp [splitFirst, evalList]
  | cons t L ih =>
    rcases t with ⟨α, w⟩
    have hw : evalWord w (Fin.cons b y) = letterVec (w 0) b * evalWord (w ∘ Fin.succ) y := by
      simp [evalWord, Fin.prod_univ_succ]
    simp only [splitFirst]
    cases hw0 : w 0 <;> cases b <;>
    · simp only [evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, hw0, letterVec,
        Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero] at ih ⊢
      rw [ih]; ring

private lemma v16_split_exists :
    ∃ (LA LB LC : List (ℂ × Word 15)),
      LA.length + LB.length + LC.length = 4017 ∧
      evalList LA + evalList LC = vPow 15 ∧
      evalList LB + evalList LC = faceZ • vPow 15 := by
  have haux : ∀ (L : List (ℂ × Word 16)),
      L.length = 4017 → evalList L = vPow 16 →
      ∃ (LA LB LC : List (ℂ × Word 15)),
        LA.length + LB.length + LC.length = 4017 ∧
        evalList LA + evalList LC = vPow 15 ∧
        evalList LB + evalList LC = faceZ • vPow 15 := by
    intro L hlen heval
    refine ⟨(splitFirst L).1, (splitFirst L).2.1, (splitFirst L).2.2, ?_, ?_, ?_⟩
    · have h := splitFirst_length L; dsimp only at h; exact h.trans hlen
    · ext y
      have h := splitFirst_eval L false y
      dsimp only at h
      rw [ite_eq_right (by decide), heval] at h
      have hv : vPow 16 (Fin.cons false y) = vPow 15 y := by
        simp [vPow, Fin.prod_univ_succ, vVec]
      rw [hv] at h; exact h.symm
    · ext y
      have h := splitFirst_eval L true y
      dsimp only at h
      rw [ite_eq_left rfl, heval] at h
      have hv : vPow 16 (Fin.cons true y) = faceZ * vPow 15 y := by
        simp [vPow, Fin.prod_univ_succ, vVec]
      rw [hv] at h; exact h.symm
  exact haux v16List v16List_length evalList_v16List

private noncomputable def v16LA : List (ℂ × Word 15) := v16_split_exists.choose
private noncomputable def v16LB : List (ℂ × Word 15) := v16_split_exists.choose_spec.choose
private noncomputable def v16LC : List (ℂ × Word 15) :=
  v16_split_exists.choose_spec.choose_spec.choose

private lemma v16_split_length : v16LA.length + v16LB.length + v16LC.length = 4017 :=
  v16_split_exists.choose_spec.choose_spec.choose_spec.1

private lemma v16_AC_eq : evalList v16LA + evalList v16LC = vPow 15 :=
  v16_split_exists.choose_spec.choose_spec.choose_spec.2.1

private lemma v16_BC_eq : evalList v16LB + evalList v16LC = faceZ • vPow 15 :=
  v16_split_exists.choose_spec.choose_spec.choose_spec.2.2

/-- The three rotated substitution rules `φ₀, φ₁, φ₂ : Letter → List (ℂ × Word 15)`. -/
private noncomputable def rotSub : Fin 3 → Letter → List (ℂ × Word 15)
  | 0, .a => v16LC
  | 0, .b => scaleList (1 - faceZ) v16LA
  | 0, .c => scaleList (-faceZ) v16LB
  | 1, .a => scaleList faceZ v16LA
  | 1, .b => scaleList (-1) v16LB
  | 1, .c => scaleList (1 - faceZ) v16LC
  | 2, .a => scaleList (1 - faceZ) v16LB
  | 2, .b => scaleList (-faceZ) v16LC
  | 2, .c => v16LA

private lemma rotSub_cost_sum (l : Letter) :
    (rotSub 0 l).length + (rotSub 1 l).length + (rotSub 2 l).length = 4017 := by
  have h := v16_split_length
  cases l <;> simp only [rotSub, scaleList_length] <;> omega

private lemma rotSub_linear (r : Fin 3) :
    evalList (rotSub r .a) + evalList (rotSub r .b) = evalList (rotSub r .c) := by
  ext y
  have hAC : evalList v16LA y + evalList v16LC y = vPow 15 y := congr_fun v16_AC_eq y
  have hBC : evalList v16LB y + evalList v16LC y = faceZ * vPow 15 y := congr_fun v16_BC_eq y
  have hz := faceZ_sq
  fin_cases r <;> simp only [rotSub, evalList_scaleList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (1 - faceZ) * hAC + faceZ * hBC + vPow 15 y * hz
  · linear_combination faceZ * hAC - hBC
  · linear_combination -hAC + (1 - faceZ) * hBC - vPow 15 y * hz

private lemma rotSub_on_v (r : Fin 3) :
    evalList (rotSub r .a) + faceZ • evalList (rotSub r .b) = vPow 15 := by
  ext y
  have hAC : evalList v16LA y + evalList v16LC y = vPow 15 y := congr_fun v16_AC_eq y
  have hBC : evalList v16LB y + evalList v16LC y = faceZ * vPow 15 y := congr_fun v16_BC_eq y
  have hz := faceZ_sq
  fin_cases r <;> simp only [rotSub, evalList_scaleList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination hAC - evalList v16LA y * hz
  · linear_combination faceZ * hAC - faceZ * hBC - vPow 15 y * hz
  · linear_combination (1 - faceZ) * hBC - (vPow 15 y + evalList v16LC y) * hz

private lemma rotSub_eval_letter (r : Fin 3) (l : Letter) (y : BitString 15) :
    evalList (rotSub r l) y =
    letterVec l false * evalList (rotSub r .a) y +
    letterVec l true * evalList (rotSub r .b) y := by
  have hlin := congr_fun (rotSub_linear r) y
  cases l <;> simp only [letterVec, one_mul, zero_mul, add_zero, zero_add]
  exact hlin.symm

private noncomputable def expandFirst {k : ℕ} (r : Fin 3)
    (L : List (ℂ × Word (k + 1))) : List (ℂ × Word (15 + k)) :=
  L.flatMap fun t =>
    (rotSub r (t.2 0)).map fun u => (t.1 * u.1, concatWord u.2 (t.2 ∘ Fin.succ))

private lemma expandFirst_eval {k : ℕ} (r : Fin 3) (L : List (ℂ × Word (k + 1)))
    (hL : evalList L = vPow (k + 1)) :
    evalList (expandFirst r L) = vPow (15 + k) := by
  have hstep : ∀ (M : List (ℂ × Word (k + 1))) (x : BitString (15 + k)),
      evalList (expandFirst r M) x =
      evalList (rotSub r .a) (bitLeft x) * evalList M (Fin.cons false (bitRight x)) +
      evalList (rotSub r .b) (bitLeft x) * evalList M (Fin.cons true (bitRight x)) := by
    intro M x
    induction M with
    | nil => simp [expandFirst, evalList]
    | cons t M ih =>
      rcases t with ⟨α, w⟩
      have hmap : ∀ (U : List (ℂ × Word 15)),
          evalList (U.map fun u => (α * u.1, concatWord u.2 (w ∘ Fin.succ))) x =
          α * evalList U (bitLeft x) * evalWord (w ∘ Fin.succ) (bitRight x) := by
        intro U
        induction U with
        | nil => simp [evalList]
        | cons u U ihU =>
          rcases u with ⟨β, w'⟩
          simp only [List.map_cons, evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ihU, evalWord_concat, kronVec]
          ring
      have hw : ∀ b : Bool,
          evalWord w (Fin.cons b (bitRight x)) =
          letterVec (w 0) b * evalWord (w ∘ Fin.succ) (bitRight x) := fun b => by
        simp [evalWord, Fin.prod_univ_succ]
      have htail : evalList (expandFirst r M) x =
          evalList (rotSub r .a) (bitLeft x) * evalList M (Fin.cons false (bitRight x)) +
          evalList (rotSub r .b) (bitLeft x) * evalList M (Fin.cons true (bitRight x)) := ih
      change evalList (((rotSub r (w 0)).map fun u =>
          (α * u.1, concatWord u.2 (w ∘ Fin.succ))) ++ expandFirst r M) x = _
      rw [evalList_append, Pi.add_apply, hmap (rotSub r (w 0)), htail]
      simp only [evalList_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw,
        rotSub_eval_letter r (w 0) (bitLeft x)]
      ring
  ext x
  rw [hstep L x, hL]
  have hv_cons : ∀ b : Bool,
      vPow (k + 1) (Fin.cons b (bitRight x)) = vVec b * vPow k (bitRight x) := fun b => by
    simp [vPow, Fin.prod_univ_succ]
  have hv_add : vPow (15 + k) x = vPow 15 (bitLeft x) * vPow k (bitRight x) := by
    simp [vPow, bitLeft, bitRight, Fin.prod_univ_add]
  rw [hv_cons false, hv_cons true, hv_add]
  have hon := congr_fun (rotSub_on_v r) (bitLeft x)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vVec] at hon ⊢
  linear_combination hon * vPow k (bitRight x)

private lemma expandFirst_length_sum {k : ℕ} (L : List (ℂ × Word (k + 1))) :
    (expandFirst 0 L).length + (expandFirst 1 L).length + (expandFirst 2 L).length =
    4017 * L.length := by
  induction L with
  | nil => simp [expandFirst]
  | cons t L ih =>
    rcases t with ⟨α, w⟩
    have hc := rotSub_cost_sum (w 0)
    simp only [expandFirst, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    omega

private lemma vPow_hasWordList : ∀ t : ℕ,
    ∃ L : List (ℂ × Word (1 + 14 * t)), L.length ≤ 2 * 1339 ^ t ∧ evalList L = vPow (1 + 14 * t)
  | 0 => by
    refine ⟨[(1, fun _ => .a), (faceZ, fun _ => .b)], by simp, ?_⟩
    ext x
    simp only [evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero,
      one_mul, evalWord, vPow, Fin.prod_univ_one]
    cases hx : x 0 <;> simp [hx, letterVec, vVec]
  | t + 1 => by
    obtain ⟨L, hlen, heval⟩ := vPow_hasWordList t
    have hidx : 1 + 14 * t = 14 * t + 1 := by omega
    let L' : List (ℂ × Word (14 * t + 1)) :=
      L.map fun p => (p.1, p.2 ∘ finCongr hidx.symm)
    have hL'_len : L'.length = L.length := by simp [L']
    have hL'_eval : evalList L' = vPow (14 * t + 1) := by
      ext x
      have hconv : ∀ M : List (ℂ × Word (1 + 14 * t)),
          evalList (M.map fun p => (p.1, p.2 ∘ finCongr hidx.symm)) x =
          evalList M (x ∘ finCongr hidx) := by
        intro M; induction M with
        | nil => simp [evalList]
        | cons p M ih =>
          rcases p with ⟨α, w⟩
          simp only [List.map_cons, evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
          congr 2
          exact Fintype.prod_equiv (finCongr hidx.symm)
            (fun i => letterVec (w (finCongr hidx.symm i)) (x i))
            (fun j => letterVec (w j) (x (finCongr hidx j)))
            (fun i => by simp)
      rw [hconv L, heval]
      exact Fintype.prod_equiv (finCongr hidx)
        (fun i => vVec (x (finCongr hidx i)))
        (fun j => vVec (x j))
        (fun _ => rfl)
    have hsum := expandFirst_length_sum L'
    have hex : ∃ r : Fin 3, (expandFirst r L').length ≤ 1339 * L'.length := by
      by_contra h
      push Not at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    obtain ⟨r, hr⟩ := hex
    have hidx2 : 15 + 14 * t = 1 + 14 * (t + 1) := by omega
    refine ⟨(expandFirst r L').map fun p => (p.1, p.2 ∘ finCongr hidx2.symm), ?_, ?_⟩
    · simp only [List.length_map]
      calc (expandFirst r L').length ≤ 1339 * L'.length := hr
        _ = 1339 * L.length := by rw [hL'_len]
        _ ≤ 1339 * (2 * 1339 ^ t) := Nat.mul_le_mul_left _ hlen
        _ = 2 * 1339 ^ (t + 1) := by ring
    · ext x
      have hconv : ∀ M : List (ℂ × Word (15 + 14 * t)),
          evalList (M.map fun p => (p.1, p.2 ∘ finCongr hidx2.symm)) x =
          evalList M (x ∘ finCongr hidx2) := by
        intro M; induction M with
        | nil => simp [evalList]
        | cons p M ih =>
          rcases p with ⟨α, w⟩
          simp only [List.map_cons, evalList, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
          congr 2
          exact Fintype.prod_equiv (finCongr hidx2.symm)
            (fun i => letterVec (w (finCongr hidx2.symm i)) (x i))
            (fun j => letterVec (w j) (x (finCongr hidx2 j)))
            (fun i => by simp)
      rw [hconv, expandFirst_eval r L' hL'_eval]
      exact Fintype.prod_equiv (finCongr hidx2)
        (fun i => vVec (x (finCongr hidx2 i)))
        (fun j => vVec (x j))
        (fun _ => rfl)

/-! ### Section 4: Transfer to `facePow` and Main Theorem -/

private noncomputable def iotaBit (b : Bool) : QubitVector 2 :=
  if b then iotaLetter .b else iotaLetter .a

private noncomputable def iotaScale : ℂ := ((1 + (Real.sqrt 3 : ℂ)) / 2) * (1 + Complex.I)

private lemma iotaScale_ne_zero : iotaScale ≠ 0 := by
  unfold iotaScale
  have h1 : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
    exact_mod_cast this.ne'
  have h2 : (1 + Complex.I) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
  exact mul_ne_zero (div_ne_zero h1 (by norm_num)) h2

private lemma iota1_vVec (p : BitString 2) :
    iotaBit false p + faceZ * iotaBit true p = iotaScale * facePow 2 p := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hden : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
    exact_mod_cast this.ne'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  cases hp0 : p 0 <;> cases hp1 : p 1 <;>
  · simp only [iotaBit, iotaLetter, faceZ, iotaScale, facePow, faceAlpha,
      Fin.prod_univ_two, hp0, hp1, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
    field_simp [hden]
    ring_nf
    simp only [hI3, hI, hs]
    ring

private lemma iota1_letter (l : Letter) (p : BitString 2) :
    letterVec l false * iotaBit false p + letterVec l true * iotaBit true p =
    iotaLetter l p := by
  cases l <;> cases hp0 : p 0 <;> cases hp1 : p 1 <;>
    simp [letterVec, iotaBit, iotaLetter, hp0, hp1] <;> ring

private def pairAt {k : ℕ} (x : BitString (2 * k)) (i : Fin k) : BitString 2 :=
  fun j => x ⟨2 * i.val + j.val, by omega⟩

private noncomputable def iotaPow {k : ℕ} (f : QubitVector k) : QubitVector (2 * k) := fun x =>
  ∑ y : BitString k, f y * ∏ i : Fin k, iotaBit (y i) (pairAt x i)

private lemma iotaPow_zero {k : ℕ} : iotaPow (0 : QubitVector k) = 0 := by
  ext x; simp [iotaPow]

private lemma iotaPow_add {k : ℕ} (f g : QubitVector k) :
    iotaPow (f + g) = iotaPow f + iotaPow g := by
  ext x
  simp only [iotaPow, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma iotaPow_smul {k : ℕ} (c : ℂ) (f : QubitVector k) :
    iotaPow (c • f) = c • iotaPow f := by
  ext x
  simp only [iotaPow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma iotaPow_pure {k : ℕ} (u : Fin k → Bool → ℂ) (x : BitString (2 * k)) :
    iotaPow (fun y => ∏ i : Fin k, u i (y i)) x =
    ∏ i : Fin k, (u i false * iotaBit false (pairAt x i) +
                  u i true * iotaBit true (pairAt x i)) := by
  rw [iotaPow]
  have hprod : (∏ i : Fin k, (u i false * iotaBit false (pairAt x i) +
        u i true * iotaBit true (pairAt x i))) =
      ∏ i : Fin k, ∑ b : Bool, u i b * iotaBit b (pairAt x i) :=
    Finset.prod_congr rfl fun i _ => by simp [Fintype.sum_bool, add_comm]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma iotaPow_evalWord {k : ℕ} (w : Word k) :
    iotaPow (evalWord w) = fun x => ∏ i : Fin k, iotaLetter (w i) (pairAt x i) := by
  ext x
  rw [show evalWord w = fun y => ∏ i : Fin k, letterVec (w i) (y i) from rfl, iotaPow_pure]
  exact Finset.prod_congr rfl fun i _ => iota1_letter (w i) (pairAt x i)

private lemma iotaPow_vPow (k : ℕ) :
    iotaPow (vPow k) = (iotaScale ^ k) • facePow (2 * k) := by
  ext x
  rw [show vPow k = fun y => ∏ i : Fin k, vVec (y i) from rfl, iotaPow_pure]
  have h : (∏ i : Fin k, (vVec false * iotaBit false (pairAt x i) +
        vVec true * iotaBit true (pairAt x i))) =
      ∏ i : Fin k, (iotaScale * facePow 2 (pairAt x i)) :=
    Finset.prod_congr rfl fun i _ => by
      simp only [vVec, one_mul]; exact iota1_vVec (pairAt x i)
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [facePow, Fin.prod_univ_two, pairAt]
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun q => (⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩)
      left_inv := fun ⟨i, j⟩ => by ext <;> dsimp <;> omega
      right_inv := fun q => by ext; dsimp; omega }
  rw [← Fintype.prod_equiv e
    (fun p => if x (e p) then faceAlpha else 1)
    (fun q => if x q then faceAlpha else 1)
    (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => by simp [Fin.prod_univ_two, e]

private lemma evalIotaWord_hasExp : ∀ {k : ℕ} (w : Word k),
    HasStabilizerExpansion (fun x : BitString (2 * k) => ∏ i : Fin k, iotaLetter (w i) (pairAt x i)) 1
  | 0, _ => by
    have h := hasExp_single (1 : ℂ) (isStabilizer_zero 0)
    convert h using 1
    ext x
    have hx : x = fun _ => false := funext fun i => i.elim0
    simp [hx]
  | k + 1, w => by
    have ih := evalIotaWord_hasExp (w ∘ Fin.succ)
    obtain ⟨c0, ψ0, hψ0, heq0⟩ := iotaLetter_eq_smul_stab (w 0)
    have h0 : HasStabilizerExpansion (iotaLetter (w 0)) 1 := by
      rw [heq0]; exact hasExp_single c0 hψ0
    have hkron := hasExp_kron h0 ih
    simp only [mul_one] at hkron
    have hre := hasExp_reindex (finCongr (show 2 + 2 * k = 2 * (k + 1) by omega)) hkron
    convert hre using 1
    ext x
    simp only [reindexVec, kronVec, Fin.prod_univ_succ, Function.comp_apply]
    congr 1
    · congr 1; funext j; simp [pairAt, bitLeft]; rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; funext j; simp [pairAt, bitRight]; congr 1; ext; dsimp; omega

private lemma iotaPow_evalList_hasExp {k : ℕ} (L : List (ℂ × Word k)) :
    HasStabilizerExpansion (iotaPow (evalList L)) L.length := by
  induction L with
  | nil =>
    rw [evalList_nil, iotaPow_zero]
    exact hasExp_zero
  | cons t L ih =>
    rcases t with ⟨α, w⟩
    rw [evalList_cons, iotaPow_add, iotaPow_smul, iotaPow_evalWord]
    have h1 := hasExp_smul α (evalIotaWord_hasExp w)
    have hadd := hasExp_add h1 ih
    simpa [Nat.add_comm] using hadd

private lemma facePow_step_hasExp (t : ℕ) :
    HasStabilizerExpansion (facePow (2 + 28 * t)) (2 * 1339 ^ t) := by
  obtain ⟨L, hlen, heval⟩ := vPow_hasWordList t
  have h := iotaPow_evalList_hasExp L
  rw [heval, iotaPow_vPow] at h
  have hsc : iotaScale ^ (1 + 14 * t) ≠ 0 := pow_ne_zero _ iotaScale_ne_zero
  have hsmul := hasExp_smul (iotaScale ^ (1 + 14 * t))⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ hsc, one_smul] at hsmul
  have hre := hasExp_reindex (finCongr (show 2 * (1 + 14 * t) = 2 + 28 * t by omega)) hsmul
  have hfp : reindexVec (finCongr (show 2 * (1 + 14 * t) = 2 + 28 * t by omega))
      (facePow (2 * (1 + 14 * t))) = facePow (2 + 28 * t) := by
    ext x
    simp only [reindexVec, facePow]
    exact Fintype.prod_equiv (finCongr (show 2 * (1 + 14 * t) = 2 + 28 * t by omega))
      (fun i => if x (finCongr _ i) then faceAlpha else 1)
      (fun j => if x j then faceAlpha else 1)
      (fun _ => rfl)
  rw [hfp] at hre
  exact hasExp_mono hre hlen

private lemma facePow_add_eq_kron (a b : ℕ) :
    facePow (a + b) = kronVec (facePow a) (facePow b) := by
  ext x
  simp only [facePow, kronVec, bitLeft, bitRight]
  exact Fin.prod_univ_add (fun q => if x q then faceAlpha else 1)

private lemma base_ratio_bound : (1339 : ℝ) ≤ (983 / 760 : ℝ) ^ 28 := by
  norm_num

/-- Proposition `prop:face`: deterministic stabilizer expansion of `F^{⊗ n}` has length
at most `C_F * (983 / 760)^n` (noting `1339 < (983 / 760)^28`). -/
theorem face_hasStabilizerExpansion :
    ∃ (C_F : ℝ), 0 < C_F ∧
    ∀ n : ℕ, ∃ k : ℕ,
      HasStabilizerExpansion (facePow n) k ∧
        (k : ℝ) ≤ C_F * (983 / 760 : ℝ) ^ n := by
  refine ⟨(2 : ℝ) ^ 28, by positivity, fun n => ?_⟩
  by_cases hn : n < 2
  · refine ⟨2 ^ n, hasExp_any (facePow n), ?_⟩
    have hpow : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ 28 := by
      have : 2 ^ n ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ (983 / 760 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    calc ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ 28 := hpow
      _ = (2 : ℝ) ^ 28 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 28 * (983 / 760 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  · set t : ℕ := (n - 2) / 28
    set rem : ℕ := (n - 2) % 28
    have hrem : rem < 28 := Nat.mod_lt _ (by norm_num)
    have hneq : (2 + 28 * t) + rem = n := by omega
    have hexp1 := facePow_step_hasExp t
    have hexp2 := hasExp_any (facePow rem)
    have hkron := hasExp_kron hexp1 hexp2
    rw [← facePow_add_eq_kron] at hkron
    have hre := hasExp_reindex (finCongr hneq) hkron
    have hfp : reindexVec (finCongr hneq) (facePow ((2 + 28 * t) + rem)) = facePow n := by
      ext x
      simp only [reindexVec, facePow]
      exact Fintype.prod_equiv (finCongr hneq)
        (fun i => if x (finCongr hneq i) then faceAlpha else 1)
        (fun j => if x j then faceAlpha else 1)
        (fun _ => rfl)
    rw [hfp] at hre
    refine ⟨2 * 1339 ^ t * 2 ^ rem, hre, ?_⟩
    have h2 : (2 * 1339 ^ t * 2 ^ rem : ℝ) ≤ (2 : ℝ) ^ 28 * (1339 : ℝ) ^ t := by
      have : 2 * 2 ^ rem ≤ 2 ^ 28 := by
        rw [show 2 * 2 ^ rem = 2 ^ (rem + 1) by ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast : (2 * 2 ^ rem : ℝ) ≤ (2 : ℝ) ^ 28 := by exact_mod_cast this
      calc (2 * 1339 ^ t * 2 ^ rem : ℝ)
          = (2 * 2 ^ rem : ℝ) * (1339 : ℝ) ^ t := by ring
        _ ≤ (2 : ℝ) ^ 28 * (1339 : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
    have h1339 : (1339 : ℝ) ^ t ≤ (983 / 760 : ℝ) ^ (28 * t) := by
      calc (1339 : ℝ) ^ t ≤ ((983 / 760 : ℝ) ^ 28) ^ t :=
            pow_le_pow_left₀ (by norm_num) base_ratio_bound t
        _ = (983 / 760 : ℝ) ^ (28 * t) := by rw [← pow_mul]
    have hmono : (983 / 760 : ℝ) ^ (28 * t) ≤ (983 / 760 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2 * 1339 ^ t * 2 ^ rem : ℕ) : ℝ)
        = (2 * 1339 ^ t * 2 ^ rem : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ 28 * (1339 : ℝ) ^ t := h2
      _ ≤ (2 : ℝ) ^ 28 * (983 / 760 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (h1339.trans hmono) (by positivity)

end PC000294.Face
end


-- ===== Part C: Recursive rate lemma and Boolean layer cubature (lem:rec, eq:cubature) =====
section

namespace PC000294.Rec

open scoped BigOperators
open Polynomial

set_option autoImplicit false

/-! ## Section 1: Recursive rate lemma (`lem:rec`, deterministic version) -/

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfg_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg_a hih hprod0 (le_trans ha0 hfg_a)

theorem rate_of_recursion
    (L : ℕ → ℝ) (d K₀ : ℕ) (θ b ε : ℝ)
    (hd : 1 ≤ d) (hK₀ : 1 ≤ K₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hb : 0 < b) (hε : 0 < ε)
    (hL0 : L 0 = 1) (hLge1 : ∀ n, 1 ≤ L n)
    (hrem : ∀ q r : ℕ, r < d → L (d * q + r) ≤ (2 : ℝ) ^ r * L (d * q))
    (N₀ : ℕ)
    (hstep : ∀ q : ℕ, N₀ ≤ d * q →
      let N := d * q
      ∃ (ι : Type) (_ : Fintype ι) (cost : ι → ℝ) (k : ι → ℕ) (w : (α : ι) → Fin (k α) → ℕ),
        (∀ α, 0 ≤ cost α) ∧
        (∀ α, k α ≤ K₀) ∧
        (∀ α i, w α i ≤ N ∧ (w α i : ℝ) ≤ θ * (N : ℝ)) ∧
        (∀ α, ∑ i : Fin (k α), w α i ≤ N) ∧
        L N ≤ ∑ α, cost α * ∏ i : Fin (k α), L (w α i) ∧
        ∑ α, cost α * (2 : ℝ) ^ (-b * ((N - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-ε * (N : ℝ))) :
    ∃ (a : ℝ) (n₀ : ℕ), 0 ≤ a ∧ a < b ∧
      ∀ n : ℕ, n₀ ≤ n → L n ≤ (2 : ℝ) ^ (a * (n : ℝ)) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, L n ≤ C * (2 : ℝ) ^ (t * (n : ℝ))}
  have hL_pow_mono : ∀ {t₁ t₂ : ℝ} (n : ℕ), t₁ ≤ t₂ →
      (2 : ℝ) ^ (t₁ * (n : ℝ)) ≤ (2 : ℝ) ^ (t₂ * (n : ℝ)) := fun n h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))
  have hS_nonempty : S.Nonempty := by
    let M : ℝ := (Finset.range (N₀ + d)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ L
    have hM1 : 1 ≤ M := by
      have h0 : L 0 ≤ M := Finset.le_sup' L (Finset.mem_range.mpr (by omega))
      linarith [hL0]
    let t : ℝ := max (max b 1) (Real.log M / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htb : b ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have htM : M ≤ (2 : ℝ) ^ t := by
      have h1 : Real.log M / Real.log 2 ≤ t := le_max_right _ _
      have h2 : Real.log M ≤ t * Real.log 2 := (div_le_iff₀ hlog2).mp h1
      calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (t * Real.log 2) := Real.exp_le_exp.mpr h2
        _ = (2 : ℝ) ^ t := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    refine ⟨t, by linarith, 1, le_refl 1, fun n => ?_⟩
    rw [one_mul]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < N₀ + d
      · by_cases h0 : n = 0
        · subst h0; simp [hL0]
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          calc L n ≤ M := Finset.le_sup' L (Finset.mem_range.mpr hlt)
            _ ≤ (2 : ℝ) ^ t := htM
            _ = (2 : ℝ) ^ (t * 1) := by simp
            _ ≤ (2 : ℝ) ^ (t * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hn1 (by linarith))
      · push Not at hlt
        let q := n / d
        let r := n % d
        have hn_eq : n = d * q + r := (Nat.div_add_mod n d).symm
        have hr_lt : r < d := Nat.mod_lt n (by omega)
        have hq_ge : N₀ ≤ d * q := by omega
        have hdq_le : d * q ≤ n := by omega
        rcases hstep q hq_ge with ⟨ι, hfin, cost, k, w, hcost, hk, hw, hsumw, hLN, hnorm⟩
        have hLdq : L (d * q) ≤ (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) := by
          have hdq_pos : 0 < d * q := by
            have : 0 < d := by omega
            omega
          calc L (d * q) ≤ ∑ α, cost α * ∏ i : Fin (k α), L (w α i) := hLN
            _ ≤ ∑ α, cost α * ∏ i : Fin (k α), (2 : ℝ) ^ (t * (w α i : ℝ)) := by
                refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hcost α)
                refine prod_le_prod_nonneg _ _ _ (fun j _ => by linarith [hLge1 (w α j)]) (fun j _ => ?_)
                have hwj_lt : w α j < n := by
                  have h1 : (w α j : ℝ) ≤ θ * ((d * q : ℕ) : ℝ) := (hw α j).2
                  have h2 : θ * ((d * q : ℕ) : ℝ) < ((d * q : ℕ) : ℝ) := by
                    nlinarith [show (0 : ℝ) < ((d * q : ℕ) : ℝ) by exact_mod_cast hdq_pos]
                  have h3 : (w α j : ℝ) < (n : ℝ) :=
                    lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (by exact_mod_cast hdq_le))
                  exact_mod_cast h3
                exact ih (w α j) hwj_lt
            _ = ∑ α, cost α * (2 : ℝ) ^ (t * ((∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                congr 1
                rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
                congr 1
                rw [Nat.cast_sum, Finset.mul_sum]
            _ = (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) *
                ∑ α, cost α * (2 : ℝ) ^ (-t * ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                have hsub : ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ) =
                    ((d * q : ℕ) : ℝ) - ((∑ i : Fin (k α), w α i : ℕ) : ℝ) :=
                  Nat.cast_sub (hsumw α)
                rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsub]
                congr 2; ring
            _ ≤ (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) *
                ∑ α, cost α * (2 : ℝ) ^ (-b * ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
                refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hcost α)
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
            _ ≤ (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) * (2 : ℝ) ^ (-ε * ((d * q : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (by norm_num) _)
            _ ≤ (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
                exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
            _ = (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) := mul_one _
        calc L n = L (d * q + r) := by rw [← hn_eq]
          _ ≤ (2 : ℝ) ^ r * L (d * q) := hrem q r hr_lt
          _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLdq (pow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((r : ℝ) + t * ((d * q : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (2 : ℝ) ^ (t * (n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hn_cast : (n : ℝ) = ((d * q : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
              rw [hn_cast]
              nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hdrop : ∀ t ∈ S, b ≤ t → max 0 (t - ε) ∈ S := by
    intro t ⟨ht0, C, hC1, hLC⟩ htb
    let t' := max 0 (t - ε)
    have ht'0 : 0 ≤ t' := le_max_left _ _
    have hte_le : t - ε ≤ t' := le_max_right _ _
    let C₁ : ℝ := (2 : ℝ) ^ (d : ℝ) * C ^ K₀
    let M : ℝ := (Finset.range (N₀ + d)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ L
    refine ⟨ht'0, max (max 1 C₁) M, le_trans (le_max_left _ _) (le_max_left _ _), fun n => ?_⟩
    by_cases hlt : n < N₀ + d
    · have hLM : L n ≤ M := Finset.le_sup' L (Finset.mem_range.mpr hlt)
      have hMle : M ≤ max (max 1 C₁) M := le_max_right _ _
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (t' * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg ht'0 (Nat.cast_nonneg n))
      calc L n ≤ M := hLM
        _ ≤ max (max 1 C₁) M := hMle
        _ ≤ max (max 1 C₁) M * (2 : ℝ) ^ (t' * (n : ℝ)) :=
            le_mul_of_one_le_right
              (le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))) h1pow
    · push Not at hlt
      let q := n / d
      let r := n % d
      have hn_eq : n = d * q + r := (Nat.div_add_mod n d).symm
      have hr_lt : r < d := Nat.mod_lt n (by omega)
      have hq_ge : N₀ ≤ d * q := by omega
      rcases hstep q hq_ge with ⟨ι, hfin, cost, k, w, hcost, hk, hw, hsumw, hLN, hnorm⟩
      have hLdq : L (d * q) ≤ C ^ K₀ * (2 : ℝ) ^ ((t - ε) * ((d * q : ℕ) : ℝ)) := by
        calc L (d * q) ≤ ∑ α, cost α * ∏ i : Fin (k α), L (w α i) := hLN
          _ ≤ ∑ α, cost α * ∏ i : Fin (k α), (C * (2 : ℝ) ^ (t * (w α i : ℝ))) := by
              refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hcost α)
              exact prod_le_prod_nonneg _ _ _ (fun j _ => by linarith [hLge1 (w α j)]) (fun j _ => hLC (w α j))
          _ = ∑ α, cost α * (C ^ (k α) * (2 : ℝ) ^ (t * ((∑ i : Fin (k α), w α i : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              congr 1
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 2; rw [Nat.cast_sum, Finset.mul_sum]
          _ ≤ ∑ α, cost α * (C ^ K₀ * (2 : ℝ) ^ (t * ((∑ i : Fin (k α), w α i : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hcost α)
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (hk α))
                (Real.rpow_nonneg (by norm_num) _)
          _ = C ^ K₀ * (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) *
              ∑ α, cost α * (2 : ℝ) ^ (-t * ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              have hsub : ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ) =
                  ((d * q : ℕ) : ℝ) - ((∑ i : Fin (k α), w α i : ℕ) : ℝ) :=
                Nat.cast_sub (hsumw α)
              have hmul : (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-t * ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) =
                  (2 : ℝ) ^ (t * ((∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsub]; congr 1; ring
              rw [← hmul]; ring
          _ ≤ C ^ K₀ * (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) *
              ∑ α, cost α * (2 : ℝ) ^ (-b * ((d * q - ∑ i : Fin (k α), w α i : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by norm_num) _))
              refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ (hcost α)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          _ ≤ C ^ K₀ * (2 : ℝ) ^ (t * ((d * q : ℕ) : ℝ)) * (2 : ℝ) ^ (-ε * ((d * q : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hnorm
                (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by norm_num) _))
          _ = C ^ K₀ * (2 : ℝ) ^ ((t - ε) * ((d * q : ℕ) : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
      have hC₁_le : C₁ ≤ max (max 1 C₁) M := le_trans (le_max_right _ _) (le_max_left _ _)
      calc L n = L (d * q + r) := by rw [← hn_eq]
        _ ≤ (2 : ℝ) ^ r * L (d * q) := hrem q r hr_lt
        _ ≤ (2 : ℝ) ^ (d : ℝ) * (C ^ K₀ * (2 : ℝ) ^ ((t - ε) * ((d * q : ℕ) : ℝ))) := by
            refine mul_le_mul ?_ hLdq (by linarith [hLge1 (d * q)]) (Real.rpow_nonneg (by norm_num) _)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast le_of_lt hr_lt)
        _ = C₁ * (2 : ℝ) ^ ((t - ε) * ((d * q : ℕ) : ℝ)) := by dsimp [C₁]; ring
        _ ≤ C₁ * (2 : ℝ) ^ (t' * ((d * q : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hL_pow_mono (d * q) hte_le)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _))
        _ ≤ C₁ * (2 : ℝ) ^ (t' * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : d * q ≤ n)) ht'0))
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _))
        _ ≤ max (max 1 C₁) M * (2 : ℝ) ^ (t' * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC₁_le (Real.rpow_nonneg (by norm_num) _)
  have hBdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hg_lt_b : sInf S < b := by
    by_contra hgb
    push Not at hgb
    rcases exists_lt_of_csInf_lt hS_nonempty (show sInf S < sInf S + ε / 2 by linarith) with
      ⟨t, htS, htg⟩
    have hgt : sInf S ≤ t := csInf_le hBdd htS
    have hnew : max 0 (t - ε) ∈ S := hdrop t htS (le_trans hgb hgt)
    have hle_new : sInf S ≤ max 0 (t - ε) := csInf_le hBdd hnew
    have hmax_lt : max 0 (t - ε) < sInf S := max_lt (lt_of_lt_of_le hb hgb) (by linarith)
    linarith
  rcases exists_lt_of_csInf_lt hS_nonempty hg_lt_b with ⟨t, ⟨ht0, C, hC1, hLC⟩, htb⟩
  let a := (t + b) / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  have hta : 0 < a - t := by dsimp [a]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a, Nat.ceil (Real.log C / ((a - t) * Real.log 2)), ha0, hab, fun n hn => ?_⟩
  have hn_real : Real.log C / ((a - t) * Real.log 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hC_le : C ≤ (2 : ℝ) ^ ((a - t) * (n : ℝ)) := by
    have h1 : Real.log C ≤ (a - t) * (n : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ (mul_pos hta hlog2)).mp hn_real
      linarith
    calc C = Real.exp (Real.log C) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((a - t) * (n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ ((a - t) * (n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  calc L n ≤ C * (2 : ℝ) ^ (t * (n : ℝ)) := hLC n
    _ ≤ (2 : ℝ) ^ ((a - t) * (n : ℝ)) * (2 : ℝ) ^ (t * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (a * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-! ## Section 2: Boolean layer cubature (`eq:cubature`) -/

def maskWeight {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => y i = true)).card

private lemma neg_binom_ps_mul_one_sub_pow (p : ℕ) :
    PowerSeries.mk (fun k => (Nat.choose (p + k) p : ℂ)) *
      (1 - PowerSeries.X : PowerSeries ℂ) ^ (p + 1) = 1 := by
  induction p with
  | zero =>
    ext k
    simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, pow_one, mul_sub, mul_one,
      map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_mul_X]
    | succ k => simp [PowerSeries.coeff_succ_mul_X]
  | succ p ih =>
    have hstep : PowerSeries.mk (fun k => (Nat.choose (p + 1 + k) (p + 1) : ℂ)) *
        (1 - PowerSeries.X : PowerSeries ℂ) =
        PowerSeries.mk (fun k => (Nat.choose (p + k) p : ℂ)) := by
      ext k
      simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
      cases k with
      | zero => simp [PowerSeries.coeff_zero_mul_X]
      | succ k =>
        rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
        have hc : Nat.choose (p + 1 + (k + 1)) (p + 1) =
            Nat.choose (p + 1 + k) p + Nat.choose (p + 1 + k) (p + 1) := by
          rw [show p + 1 + (k + 1) = (p + 1 + k) + 1 by omega]
          exact Nat.choose_succ_succ (p + 1 + k) p
        have hc' : Nat.choose (p + (k + 1)) p = Nat.choose (p + 1 + k) p := by
          congr 1; omega
        rw [hc, hc', Nat.cast_add]; ring
    calc PowerSeries.mk (fun k => (Nat.choose (p + 1 + k) (p + 1) : ℂ)) *
            (1 - PowerSeries.X : PowerSeries ℂ) ^ (p + 2)
        = (PowerSeries.mk (fun k => (Nat.choose (p + 1 + k) (p + 1) : ℂ)) *
            (1 - PowerSeries.X : PowerSeries ℂ)) * (1 - PowerSeries.X : PowerSeries ℂ) ^ (p + 1) := by
          rw [pow_succ]; ring
      _ = PowerSeries.mk (fun k => (Nat.choose (p + k) p : ℂ)) *
            (1 - PowerSeries.X : PowerSeries ℂ) ^ (p + 1) := by rw [hstep]
      _ = 1 := ih

private lemma one_sub_X_pow_expand (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * PowerSeries.X ^ j := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one]
  have h1 : (-PowerSeries.X : PowerSeries ℂ) ^ j =
      PowerSeries.C ((-1 : ℂ) ^ j) * PowerSeries.X ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    rw [map_pow PowerSeries.C (-1 : ℂ) j, map_neg, map_one]
  have h2 : (Nat.choose n j : PowerSeries ℂ) = PowerSeries.C (Nat.choose n j : ℂ) := by
    exact (map_natCast PowerSeries.C _).symm
  rw [h1, h2, map_mul]; ring

lemma cubature_coeff_identity (m a h : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) (hh : h ≤ m - a) :
    ∑ w ∈ Finset.Icc a m,
      ((-1 : ℂ) ^ (w - a)) *
        ((if h ≤ w then (Nat.choose (m - h) (w - h) : ℂ) else 0) * (Nat.choose (w - 1) (a - 1) : ℂ)) =
    if h = 0 then 1 else 0 := by
  have hps :
      PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
        (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h) =
      (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h - a) := by
    have hpow : m - h = a + (m - h - a) := by omega
    have ha_eq : a = (a - 1) + 1 := by omega
    calc PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
            (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h)
        = (PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
            (1 - PowerSeries.X : PowerSeries ℂ) ^ ((a - 1) + 1)) *
            (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h - a) := by
          conv_lhs => rw [hpow]
          rw [pow_add, ← ha_eq, mul_assoc]
      _ = (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h - a) := by
          rw [neg_binom_ps_mul_one_sub_pow (a - 1), one_mul]
  have hcoeff := congr_arg (PowerSeries.coeff (m - a)) hps
  have hrhs : PowerSeries.coeff (m - a) ((1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h - a)) =
      if h = 0 then (-1 : ℂ) ^ (m - a) else 0 := by
    rw [one_sub_X_pow_expand (m - h - a), map_sum]
    split_ifs with hh0
    · subst hh0
      simp only [Nat.sub_zero]
      rw [Finset.sum_eq_single (m - a)]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
      · intro j _ hne
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < m - h - a + 1 := Finset.mem_range.mp hj
      have hne : m - a ≠ j := by omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne, mul_zero]
  have hlhs : PowerSeries.coeff (m - a)
      (PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
        (1 - PowerSeries.X : PowerSeries ℂ) ^ (m - h)) =
      (-1 : ℂ) ^ (m - a) *
      ∑ w ∈ Finset.Icc a m,
        (-1 : ℂ) ^ (w - a) *
          ((if h ≤ w then (Nat.choose (m - h) (w - h) : ℂ) else 0) * (Nat.choose (w - 1) (a - 1) : ℂ)) := by
    rw [one_sub_X_pow_expand (m - h), Finset.mul_sum, map_sum, Finset.mul_sum]
    have hre : ∑ j ∈ Finset.range (m - h + 1),
        PowerSeries.coeff (m - a) (PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
          (PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ)) * PowerSeries.X ^ j)) =
      ∑ j ∈ Finset.range (min (m - a) (m - h) + 1),
        (-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ) * (Nat.choose (a - 1 + (m - a - j)) (a - 1) : ℂ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : min (m - a) (m - h) + 1 ≤ m - h + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ m - a := by have := Finset.mem_range.mp hj; omega
        rw [show PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
              (PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ)) * PowerSeries.X ^ j) =
              PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ)) *
              (PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) * PowerSeries.X ^ j) by ring]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
        simp [hjle]
      · intro j hj hnot
        have hjlt : j < m - h + 1 := Finset.mem_range.mp hj
        have hjgt : m - a < j := by simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [show PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) *
              (PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ)) * PowerSeries.X ^ j) =
              PowerSeries.C ((-1 : ℂ) ^ j * (Nat.choose (m - h) j : ℂ)) *
              (PowerSeries.mk (fun k => (Nat.choose (a - 1 + k) (a - 1) : ℂ)) * PowerSeries.X ^ j) by ring]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
        simp [not_le.mpr hjgt]
    rw [hre]
    -- Restrict RHS sum to `w ∈ Icc (max a h) m`
    have hrhs_filter :
        ∑ w ∈ Finset.Icc a m, (-1 : ℂ) ^ (m - a) * ((-1 : ℂ) ^ (w - a) *
          ((if h ≤ w then (Nat.choose (m - h) (w - h) : ℂ) else 0) * (Nat.choose (w - 1) (a - 1) : ℂ))) =
        ∑ w ∈ Finset.Icc (max a h) m, (-1 : ℂ) ^ (m - a) * ((-1 : ℂ) ^ (w - a) *
          ((Nat.choose (m - h) (w - h) : ℂ) * (Nat.choose (w - 1) (a - 1) : ℂ))) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (le_max_left a h) (le_refl m))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hhw : h ≤ w := le_trans (le_max_right a h) (Finset.mem_Icc.mp hw).1
        simp [hhw]
      · intro w hw hnot
        simp only [Finset.mem_Icc] at hw hnot
        have hlt : ¬ h ≤ w := fun hle => hnot ⟨max_le hw.1 hle, hw.2⟩
        simp [hlt]
    rw [hrhs_filter]
    refine Finset.sum_bij (fun j hj => m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro w hw; simp only [Finset.mem_Icc] at hw
      exact ⟨m - w, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjle : j ≤ min (m - a) (m - h) := by have := Finset.mem_range.mp hj; omega
      have hsym : Nat.choose (m - h) j = Nat.choose (m - h) (m - j - h) := by
        rw [← Nat.choose_symm (by omega : j ≤ m - h)]; congr 1; omega
      have h1 : a - 1 + (m - a - j) = m - j - 1 := by omega
      have hsign : (-1 : ℂ) ^ (m - a) * (-1 : ℂ) ^ (m - j - a) = (-1 : ℂ) ^ j := by
        rw [← pow_add]
        have heven : m - a + (m - j - a) = j + 2 * (m - a - j) := by omega
        rw [heven, pow_add, pow_mul]; norm_num
      rw [hsym, h1]
      calc (-1 : ℂ) ^ j * (Nat.choose (m - h) (m - j - h) : ℂ) * (Nat.choose (m - j - 1) (a - 1) : ℂ)
          = ((-1 : ℂ) ^ (m - a) * (-1 : ℂ) ^ (m - j - a)) *
            ((Nat.choose (m - h) (m - j - h) : ℂ) * (Nat.choose (m - j - 1) (a - 1) : ℂ)) := by
            rw [hsign]; ring
        _ = (-1 : ℂ) ^ (m - a) * ((-1 : ℂ) ^ (m - j - a) *
            ((Nat.choose (m - h) (m - j - h) : ℂ) * (Nat.choose (m - j - 1) (a - 1) : ℂ))) := by ring
  rw [hlhs, hrhs] at hcoeff
  apply mul_left_cancel₀ (pow_ne_zero (m - a) (by norm_num : (-1 : ℂ) ≠ 0))
  rw [hcoeff]; split_ifs <;> simp

/-- For any subset `S : Finset (Fin m)` with `|S| ≤ m - a`, Boolean layer cubature
    recovers `1` if `S = ∅` and `0` if `S ≠ ∅`. -/
lemma cubature_indicator {m a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (S : Finset (Fin m)) (hS : S.card ≤ m - a) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
      ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) *
      (if ∀ i ∈ S, y i = true then (1 : ℂ) else 0) =
    if S = ∅ then 1 else 0 := by
  let h := S.card
  have hgroup :
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
        ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) *
        (if ∀ i ∈ S, y i = true then (1 : ℂ) else 0) =
      ∑ w ∈ Finset.Icc a m,
        (-1 : ℂ) ^ (w - a) *
          ((if h ≤ w then (Nat.choose (m - h) (w - h) : ℂ) else 0) * (Nat.choose (w - 1) (a - 1) : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc a m) (g := maskWeight)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hconst :
          ∑ y ∈ (Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y)).filter
              (fun y => maskWeight y = w),
            ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) *
            (if ∀ i ∈ S, y i = true then (1 : ℂ) else 0) =
          ((-1 : ℂ) ^ (w - a) * (Nat.choose (w - 1) (a - 1) : ℂ)) *
            ((Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = w ∧ ∀ i ∈ S, y i = true)).card : ℂ) := by
        rw [Finset.sum_congr rfl (fun y hy => by
          have hwy : maskWeight y = w := (Finset.mem_filter.mp hy).2
          rw [hwy])]
        rw [← Finset.mul_sum, Finset.sum_boole]
        congr 2
        refine congrArg Finset.card ?_
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩,
               fun ⟨h1, h2⟩ => ⟨⟨by have := (Finset.mem_Icc.mp hw).1; omega, h1⟩, h2⟩⟩
      rw [hconst]
      have hcard :
          (Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = w ∧ ∀ i ∈ S, y i = true)).card =
          if h ≤ w then Nat.choose (m - h) (w - h) else 0 := by
        by_cases hhw : h ≤ w
        · rw [if_pos hhw]
          have hcompl : (Finset.univ \ S).card = m - h := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          rw [← hcompl, ← Finset.card_powersetCard (w - h) (Finset.univ \ S)]
          refine Finset.card_bij (fun y _ => (Finset.univ.filter (fun i => y i = true)) \ S) ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine Finset.mem_powersetCard.mpr ⟨fun i hi => by
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢; exact hi.2, ?_⟩
            have hsub : S ⊆ Finset.univ.filter (fun i => y i = true) := fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2 i hi⟩
            rw [Finset.card_sdiff_of_subset hsub]
            exact congrArg (· - h) hy.1
          · intro y₁ hy₁ y₂ hy₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
            funext i
            by_cases hi : i ∈ S
            · rw [hy₁.2 i hi, hy₂.2 i hi]
            · have hiff := congr_arg (i ∈ ·) heq
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hi,
                not_false_eq_true, and_true, eq_iff_iff] at hiff
              cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
          · intro T hT
            rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
            refine ⟨fun i => decide (i ∈ T ∪ S), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, fun i hi => by simp [hi]⟩
              unfold maskWeight
              have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun i hiT hiS =>
                (Finset.mem_sdiff.mp (hTsub hiT)).2 hiS
              have hfeq : Finset.univ.filter (fun i => decide (i ∈ T ∪ S) = true) = T ∪ S := by
                ext i; simp
              rw [hfeq, Finset.card_union_of_disjoint hdisj, hTcard]; omega
            · ext i
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq, Finset.mem_union]
              exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2,
                     fun hiT => ⟨Or.inl hiT, (Finset.mem_sdiff.mp (hTsub hiT)).2⟩⟩
        · rw [if_neg hhw]
          have hempty : (Finset.univ.filter (fun y : Fin m → Bool =>
              maskWeight y = w ∧ ∀ i ∈ S, y i = true)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro y _ ⟨hwy, hyS⟩
            have hsub : S ⊆ Finset.univ.filter (fun i => y i = true) := fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS i hi⟩
            have hle := Finset.card_le_card hsub
            unfold maskWeight at hwy; omega
          rw [hempty, Finset.card_empty]
      rw [hcard]
      by_cases hhw : h ≤ w <;> simp [hhw] <;> ring
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_Icc.mpr ⟨hy, (Finset.card_filter_le _ _).trans (by simp)⟩
  rw [hgroup, cubature_coeff_identity m a h ha1 ham hS]
  by_cases h0 : S = ∅ <;> simp [h, h0]

/-- Boolean layer cubature for any finite linear combination of products of `≤ m - a`
    Boolean indicator variables `∏_{t ∈ range k} (if y (f t) then 1 else 0)`. -/
lemma cubature_bool_monomial {m a k : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hk : k ≤ m - a)
    (idx : Fin k → Fin m) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
      ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) *
      (∏ t : Fin k, if y (idx t) then (1 : ℂ) else 0) =
    if k = 0 then 1 else 0 := by
  let S : Finset (Fin m) := Finset.univ.image idx
  have hS_le : S.card ≤ m - a :=
    le_trans (Finset.card_image_le.trans (by simp)) hk
  have hprod : ∀ y : Fin m → Bool,
      (∏ t : Fin k, if y (idx t) then (1 : ℂ) else 0) =
      if ∀ i ∈ S, y i = true then 1 else 0 := fun y => by
    by_cases hall : ∀ i ∈ S, y i = true
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun t _ => by simp [hall (idx t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i, hi, hni⟩
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hni])
  simp_rw [hprod]
  rw [cubature_indicator ha1 ham S hS_le]
  by_cases h0 : k = 0
  · subst h0; simp [S]
  · have hSne : S ≠ ∅ := by
      have : (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.nonempty_iff_ne_empty.mp ⟨idx ⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_image_of_mem _ this⟩
    simp [h0, hSne]

/-- Cubature for a product of `N` affine power series `v i + (1 - ∑_{p ∈ row i} y p) * Δ i`
    where each `Δ i` has zero constant term! -/
lemma cubature_prod_affine_powerSeries
    {m a N j : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hj : j ≤ m - a)
    (v Δ : Fin N → PowerSeries ℂ) (hΔ0 : ∀ i, PowerSeries.constantCoeff (Δ i) = 0)
    (row : Fin N → List (Fin m)) :
    PowerSeries.coeff j (∏ i : Fin N, (v i + Δ i)) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
        ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) *
        PowerSeries.coeff j
          (∏ i : Fin N, (v i + PowerSeries.C (1 - ((row i).countP (fun p => y p) : ℂ)) * Δ i)) := by
  let wt (y : Fin m → Bool) : ℂ :=
    (-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)
  -- Expand `∏ i, (v i + s i * Δ i) = ∑ S : Finset (Fin N), (∏ i ∉ S, v i) * (∏ i ∈ S, Δ i) * (∏ i ∈ S, s i)`!
  have hexpand : ∀ (s : Fin N → ℂ),
      (∏ i : Fin N, (v i + PowerSeries.C (s i) * Δ i)) =
        ∑ S : Finset (Fin N),
          PowerSeries.C (∏ i ∈ S, s i) * ((∏ i ∈ S, Δ i) * (∏ i ∈ Sᶜ, v i)) := by
    intro s
    simp_rw [add_comm (v _)]
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod PowerSeries.C s S]
    ring
  conv_lhs =>
    rw [show (∏ i : Fin N, (v i + Δ i)) =
      ∏ i : Fin N, (v i + PowerSeries.C (1 : ℂ) * Δ i) by simp]
    rw [hexpand (fun _ => 1), map_sum]
  conv_rhs =>
    arg 2; ext y
    rw [hexpand (fun i => 1 - ((row i).countP (fun p => y p) : ℂ)), map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hScard : j < S.card
  · -- Both sides vanish because `X^S.card ∣ ∏ i ∈ S, Δ i`, hence `coeff j = 0`!
    have hdvd : PowerSeries.X ^ S.card ∣ (∏ i ∈ S, Δ i) := by
      have h1 : ∀ i : Fin N, PowerSeries.X ∣ Δ i := fun i =>
        PowerSeries.X_dvd_iff.mpr (hΔ0 i)
      calc PowerSeries.X ^ S.card = ∏ _i ∈ S, (PowerSeries.X : PowerSeries ℂ) := by
            rw [Finset.prod_const]
        _ ∣ ∏ i ∈ S, Δ i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h1 i
    rcases hdvd with ⟨q, hq⟩
    have hzero : PowerSeries.coeff j ((∏ i ∈ S, Δ i) * (∏ i ∈ Sᶜ, v i)) = 0 := by
      rw [hq, mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hScard]
    rw [Finset.prod_const_one, map_one, one_mul, hzero]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [PowerSeries.coeff_C_mul, hzero, mul_zero, mul_zero]
  · push Not at hScard
    have hS_le : S.card ≤ m - a := le_trans hScard hj
    -- Suffices to show `1 = ∑ y, wt y * ∏ i ∈ S, (1 - countP (row i) y)`!
    simp only [Finset.prod_const_one, map_one, one_mul, PowerSeries.coeff_C_mul]
    suffices hbool : (1 : ℂ) = ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
        wt y * ∏ i ∈ S, (1 - ((row i).countP (fun p => y p) : ℂ)) by
      conv_lhs => rw [show PowerSeries.coeff j ((∏ i ∈ S, Δ i) * (∏ i ∈ Sᶜ, v i)) =
        1 * PowerSeries.coeff j ((∏ i ∈ S, Δ i) * (∏ i ∈ Sᶜ, v i)) by ring, hbool, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    -- Expand `∏ i ∈ S, (1 - ∑_{t : Fin (row i).length} y ((row i)[t]))`
    -- into a finite sum of `± ∏_{i ∈ T} y (pick i)` with `|T| ≤ |S| ≤ m - a`!
    have hcountP : ∀ (l : List (Fin m)) (y : Fin m → Bool),
        (l.countP (fun p => y p) : ℂ) = ∑ t : Fin l.length, if y (l.get t) then (1 : ℂ) else 0 := by
      intro l y
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.countP_cons, Nat.cast_add]
        change _ = ∑ t : Fin (l.length + 1), if y ((a :: l).get t) = true then (1 : ℂ) else 0
        rw [Fin.sum_univ_succ]
        rw [add_comm]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ, ih]
        by_cases hya : y a = true <;> simp [hya]
    have hprod_exp : ∀ y : Fin m → Bool,
        (∏ i ∈ S, (1 - ((row i).countP (fun p => y p) : ℂ))) =
        ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
          ∏ i ∈ T, (∑ t : Fin (row i).length, if y ((row i).get t) then (1 : ℂ) else 0) := by
      intro y
      simp_rw [hcountP, sub_eq_add_neg, add_comm (1 : ℂ)]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    simp_rw [hprod_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ∅]
    · simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, mul_one]
      have := cubature_indicator ha1 ham (∅ : Finset (Fin m)) (by simp)
      simpa [wt] using this.symm
    · intro T hT hTne
      have hTcard_le : T.card ≤ m - a := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hT)) hS_le
      have hTpos : T.card ≠ 0 := by intro h; exact hTne (Finset.card_eq_zero.mp h)
      -- Expand `∏ i ∈ T, ∑ t, y (get t)` via `Fintype.prod_sum` (pi over `T`)!
      have hpi : ∀ y : Fin m → Bool,
          (∏ i ∈ T, ∑ t : Fin (row i).length, if y ((row i).get t) then (1 : ℂ) else 0) =
          ∑ f : (i : T) → Fin (row i.1).length, ∏ i : T, if y ((row i.1).get (f i)) then (1 : ℂ) else 0 := by
        intro y
        rw [← Finset.prod_attach T]
        exact Fintype.prod_sum (fun (i : T) t => if y ((row i.1).get t) then (1 : ℂ) else 0)
      simp_rw [hpi, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      have hre : ∀ y : Fin m → Bool,
          (∏ i : T, if y ((row i.1).get (f i)) then (1 : ℂ) else 0) =
          ∏ r : Fin T.card, if y ((row (eT r).1).get (f (eT r))) then (1 : ℂ) else 0 :=
        fun y => (Fintype.prod_equiv eT _ _ (fun _ => rfl)).symm
      have hmul :
          ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
            wt y * ((-1 : ℂ) ^ T.card * ∏ i : T, if y ((row i.1).get (f i)) then (1 : ℂ) else 0) =
          (-1 : ℂ) ^ T.card *
          ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => a ≤ maskWeight y),
            wt y * ∏ r : Fin T.card, if y ((row (eT r).1).get (f (eT r))) then (1 : ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [hre y]; ring
      rw [hmul, cubature_bool_monomial ha1 ham hTcard_le]
      simp [hTpos]
    · intro h; exact absurd (Finset.empty_mem_powerset S) h

/-! ## Section 3: Hermite interpolation at 7 distinct points `{1, ..., 7}` -/

lemma hermite_eval_at_zero (M : ℕ) (hM : 1 ≤ M) :
    ∃ (w : Fin 7 → Fin M → ℂ),
      ∀ p : Polynomial ℂ, p.natDegree < 7 * M →
        p.eval 0 = ∑ c : Fin 7, ∑ j : Fin M,
          w c j * (p.comp (Polynomial.C ((c.val + 1 : ℕ) : ℂ) + Polynomial.X)).coeff j.val := by
  let toPoly : (Fin (7 * M) → ℂ) →ₗ[ℂ] Polynomial ℂ :=
    { toFun := fun f => ∑ k : Fin (7 * M), Polynomial.C (f k) * Polynomial.X ^ k.val
      map_add' := fun f g => by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
          Finset.mul_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => by ring }
  let Φ : (Fin (7 * M) → ℂ) →ₗ[ℂ] (Fin 7 × Fin M → ℂ) :=
    { toFun := fun f cj =>
        ((toPoly f).comp (Polynomial.C ((cj.1.val + 1 : ℕ) : ℂ) + Polynomial.X)).coeff cj.2.val
      map_add' := fun f g => funext fun cj => by
        simp [map_add, Polynomial.add_comp, Polynomial.coeff_add]
      map_smul' := fun r f => funext fun cj => by
        simp [map_smul, Polynomial.smul_comp, Polynomial.coeff_smul] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let p := toPoly f
    suffices hp0 : p = 0 by
      funext k
      have hk := congr_arg (Polynomial.coeff · k.val) hp0
      simp only [p, toPoly, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro j _ hne
        have : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_contra hne
    have hdeg_lt : p.natDegree < 7 * M := by
      have hle : (∑ k : Fin (7 * M), Polynomial.C (f k) * Polynomial.X ^ k.val).natDegree ≤ 7 * M - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun k _ => ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        have hc : (Polynomial.C (f k)).natDegree = 0 := Polynomial.natDegree_C _
        have hx : (Polynomial.X ^ k.val : Polynomial ℂ).natDegree = k.val := Polynomial.natDegree_X_pow _
        omega
      change (∑ k : Fin (7 * M), Polynomial.C (f k) * Polynomial.X ^ k.val).natDegree < 7 * M
      omega
    have hdvd_each : ∀ c : Fin 7, (Polynomial.X - Polynomial.C ((c.val + 1 : ℕ) : ℂ)) ^ M ∣ p := by
      intro c
      let a : ℂ := ((c.val + 1 : ℕ) : ℂ)
      have hXq : Polynomial.X ^ M ∣ p.comp (Polynomial.C a + Polynomial.X) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro j hj
        exact congr_fun hf (c, ⟨j, hj⟩)
      rcases hXq with ⟨r, hr⟩
      refine ⟨r.comp (Polynomial.X - Polynomial.C a), ?_⟩
      have hcomp := congr_arg (fun s : Polynomial ℂ => s.comp (Polynomial.X - Polynomial.C a)) hr
      have hcancel : (Polynomial.C a + Polynomial.X).comp (Polynomial.X - Polynomial.C a) =
          Polynomial.X := by
        rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]; ring
      rw [Polynomial.comp_assoc, hcancel, Polynomial.comp_X,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      exact hcomp
    have hpair : ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).Pairwise fun c₁ c₂ =>
        IsCoprime ((Polynomial.X - Polynomial.C ((c₁.val + 1 : ℕ) : ℂ)) ^ M)
                  ((Polynomial.X - Polynomial.C ((c₂.val + 1 : ℕ) : ℂ)) ^ M) := by
      intro c₁ _ c₂ _ hne_c
      apply IsCoprime.pow
      have hdiff : ((c₁.val + 1 : ℕ) : ℂ) - ((c₂.val + 1 : ℕ) : ℂ) ≠ 0 := by
        have hnat : c₁.val + 1 ≠ c₂.val + 1 := by omega
        exact sub_ne_zero.mpr (by exact_mod_cast hnat)
      refine ⟨Polynomial.C (-(((c₁.val + 1 : ℕ) : ℂ) - ((c₂.val + 1 : ℕ) : ℂ))⁻¹),
              Polynomial.C ((((c₁.val + 1 : ℕ) : ℂ) - ((c₂.val + 1 : ℕ) : ℂ))⁻¹), ?_⟩
      calc _ = Polynomial.C ((((c₁.val + 1 : ℕ) : ℂ) - ((c₂.val + 1 : ℕ) : ℂ))⁻¹ *
                (((c₁.val + 1 : ℕ) : ℂ) - ((c₂.val + 1 : ℕ) : ℂ))) := by
              simp [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
    have hdvd_prod : (∏ c : Fin 7, (Polynomial.X - Polynomial.C ((c.val + 1 : ℕ) : ℂ)) ^ M) ∣ p :=
      Finset.prod_dvd_of_coprime hpair (fun c _ => hdvd_each c)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_prod hne
    have hprod_deg : (∏ c : Fin 7, (Polynomial.X - Polynomial.C ((c.val + 1 : ℕ) : ℂ)) ^ M).natDegree = 7 * M := by
      rw [Polynomial.natDegree_prod_of_monic Finset.univ (fun c : Fin 7 => (Polynomial.X - Polynomial.C ((c.val + 1 : ℕ) : ℂ)) ^ M)
        (fun c _ => (Polynomial.monic_X_sub_C _).pow M)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hdim_eq : Module.finrank ℂ (Fin (7 * M) → ℂ) = Module.finrank ℂ (Fin 7 × Fin M → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hbij : Function.Bijective Φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩
  let e := LinearEquiv.ofBijective Φ hbij
  let ev0 : (Fin (7 * M) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => (toPoly f).eval 0
      map_add' := fun f g => by simp [map_add, Polynomial.eval_add]
      map_smul' := fun r f => by simp [map_smul, Polynomial.eval_smul] }
  let ψ : (Fin 7 × Fin M → ℂ) →ₗ[ℂ] ℂ := ev0.comp e.symm.toLinearMap
  refine ⟨fun c j => ψ (Pi.single (c, j) 1), fun p hp => ?_⟩
  let fp : Fin (7 * M) → ℂ := fun k => p.coeff k.val
  have hp_eq : toPoly fp = p := by
    ext n
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, fp]
    by_cases hn : n < 7 * M
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro k _ hne; have : n ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : n ≠ k.val := by omega
      simp [this]
  have hval : p.eval 0 = ψ (Φ fp) := by
    change p.eval 0 = ev0 (e.symm (e fp))
    simp [ev0, hp_eq]
  rw [hval]
  have hdecomp : Φ fp = ∑ cj : Fin 7 × Fin M, Φ fp cj • Pi.single cj (1 : ℂ) := by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hp_eq]; ring

/-! ## Section 4: Input interpolation at `N + 1` distinct points `x_*` -/

lemma input_lagrange_dicke (N : ℕ) (xs : Fin (N + 1) → ℂ) (hinj : Function.Injective xs) :
    ∃ (w : Fin (N + 1) → Fin (N + 1) → ℂ),
      ∀ (f : Fin (N + 1) → ℂ) (d : Fin (N + 1)),
        f d = ∑ i : Fin (N + 1), w i d *
          (∑ k : Fin (N + 1), f k * (1 - 2 * xs i) ^ (N - k.val) * (xs i) ^ k.val) := by
  let Ψ : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    { toFun := fun f i => ∑ k : Fin (N + 1), f k * (1 - 2 * xs i) ^ (N - k.val) * (xs i) ^ k.val
      map_add' := fun f g => funext fun i => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hΨinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let p : Polynomial ℂ :=
      ∑ k : Fin (N + 1), Polynomial.C (f k) * (1 - 2 * Polynomial.X) ^ (N - k.val) * Polynomial.X ^ k.val
    have hp_deg : p.natDegree ≤ N := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      refine Finset.sup_le fun k _ => ?_
      calc (Polynomial.C (f k) * (1 - 2 * Polynomial.X) ^ (N - k.val) * Polynomial.X ^ k.val).natDegree
          ≤ (Polynomial.C (f k) * (1 - 2 * Polynomial.X) ^ (N - k.val)).natDegree +
            (Polynomial.X ^ k.val : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (f k)).natDegree + ((1 - 2 * Polynomial.X : Polynomial ℂ) ^ (N - k.val)).natDegree) +
            (Polynomial.X ^ k.val : Polynomial ℂ).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ (0 + (N - k.val) * 1) + k.val := by
            have h1 : (1 - 2 * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
              calc (1 - 2 * Polynomial.X : Polynomial ℂ).natDegree
                  ≤ max (1 : Polynomial ℂ).natDegree (2 * Polynomial.X : Polynomial ℂ).natDegree :=
                    Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by
                    refine max_le (by simp) ?_
                    calc (2 * Polynomial.X : Polynomial ℂ).natDegree
                        ≤ (2 : Polynomial ℂ).natDegree + (Polynomial.X : Polynomial ℂ).natDegree :=
                          Polynomial.natDegree_mul_le
                      _ ≤ 0 + 1 := by simp [Polynomial.natDegree_X]
            refine Nat.add_le_add (Nat.add_le_add (by simp) ?_) (by simp)
            exact le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ h1)
        _ = N := by omega
    have hp_roots : ∀ i : Fin (N + 1), p.eval (xs i) = 0 := by
      intro i
      have := congr_fun hf i
      simpa [p, Ψ, Polynomial.eval_finsetSum] using this
    have hp_zero : p = 0 := by
      by_contra hne
      have hsub : Finset.univ.image xs ⊆ p.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp_roots i))
      have hcard_le : (Finset.univ.image xs).card ≤ p.roots.card :=
        le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
      have hroots_le : p.roots.card ≤ N := le_trans (Polynomial.card_roots' p) hp_deg
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    have hsum_zero : ∑ k : Fin (N + 1), Polynomial.C (f k) * Polynomial.X ^ k.val = (0 : Polynomial ℂ) := by
      let q : Polynomial ℂ := ∑ k : Fin (N + 1), Polynomial.C (f k) * Polynomial.X ^ k.val
      suffices ∀ s : ℂ, 1 + 2 * s ≠ 0 → q.eval s = 0 by
        by_contra hqne
        have hinf : ((Set.univ : Set ℂ) \ {-1/2}).Infinite :=
          Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton _)
        have hfin : {s : ℂ | q.eval s = 0}.Finite :=
          q.roots.toFinset.finite_toSet.subset fun s hs =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr hs)
        exact hinf (hfin.subset fun s hs => this s (fun h => hs.2 (by
          simp only [Set.mem_singleton_iff]; linear_combination h / 2)))
      intro s hs
      have hev := congr_arg (Polynomial.eval (s / (1 + 2 * s))) hp_zero
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_zero] at hev
      have hmul := congr_arg ((1 + 2 * s) ^ N * ·) hev
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : 1 - 2 * (s / (1 + 2 * s)) = 1 / (1 + 2 * s) := by field_simp; ring
      rw [h1, div_pow, div_pow, one_pow]
      have hpow : (1 + 2 * s) ^ N = (1 + 2 * s) ^ (N - k.val) * (1 + 2 * s) ^ k.val := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp
    funext k
    have hk := congr_arg (Polynomial.coeff · k.val) hsum_zero
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro j _ hne
      have : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbij : Function.Bijective Ψ :=
    ⟨hΨinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hΨinj⟩
  let e := LinearEquiv.ofBijective Ψ hbij
  refine ⟨fun i d => e.symm (Pi.single i 1) d, fun f d => ?_⟩
  have hdecomp : Ψ f = ∑ i : Fin (N + 1), Ψ f i • Pi.single i (1 : ℂ) := by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  have hf : f = e.symm (Ψ f) := (e.symm_apply_apply f).symm
  conv_lhs => rw [hf, hdecomp, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Ψ f i * e.symm (Pi.single i 1) d = e.symm (Pi.single i 1) d * Ψ f i
  ring

end PC000294.Rec
end


-- ===== Part D: Formal power series trace & balanced interpolation (lem:trace, prop:balanced) =====
section

namespace PC000294.Trace

open scoped BigOperators
open Polynomial

set_option autoImplicit false

/-! ## Section 1: Formal power series `r`-th roots and compositional inverse -/

private noncomputable def psRootCoeff (r : ℕ) (f : PowerSeries ℂ) (c : ℂ) : ℕ → ℂ
  | 0 => c
  | n + 1 =>
    let prev : PowerSeries ℂ :=
      PowerSeries.mk fun k => if k < n + 1 then psRootCoeff r f c k else 0
    (PowerSeries.coeff (n + 1) f - PowerSeries.coeff (n + 1) (prev ^ r)) / ((r : ℂ) * c ^ (r - 1))
termination_by n => n

lemma ps_exists_nth_root (r : ℕ) (hr : 1 ≤ r) (f : PowerSeries ℂ) (c : ℂ)
    (hc : c ^ r = PowerSeries.constantCoeff f) (hc0 : c ≠ 0) :
    ∃ g : PowerSeries ℂ, PowerSeries.constantCoeff g = c ∧ g ^ r = f := by
  let g : PowerSeries ℂ := PowerSeries.mk (psRootCoeff r f c)
  have hg0 : PowerSeries.constantCoeff g = c := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, psRootCoeff]
  refine ⟨g, hg0, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hg0, hc]
  | succ n =>
    let prev : PowerSeries ℂ :=
      PowerSeries.mk fun k => if k < n + 1 then psRootCoeff r f c k else 0
    have hagree : ∀ k < n + 1, PowerSeries.coeff k g = PowerSeries.coeff k prev := fun k hk => by
      simp only [g, prev, PowerSeries.coeff_mk, ite_eq_left hk]
    have hp_zero : PowerSeries.coeff (n + 1) prev = 0 := by
      simp only [prev, PowerSeries.coeff_mk, lt_irrefl, ↓reduceIte]
    have hp0 : PowerSeries.constantCoeff prev = c := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [prev, PowerSeries.coeff_mk, Nat.zero_lt_succ, ↓reduceIte, psRootCoeff]
    have hrc_ne : (r : ℂ) * c ^ (r - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by omega : r ≠ 0)) (pow_ne_zero _ hc0)
    have hlin : PowerSeries.coeff (n + 1) (g ^ r) =
        PowerSeries.coeff (n + 1) (prev ^ r) +
          (r : ℂ) * c ^ (r - 1) * PowerSeries.coeff (n + 1) g := by
      let δ := g - prev
      have hδ_lt : ∀ k < n + 1, PowerSeries.coeff k δ = 0 := fun k hk => by
        simp [δ, map_sub, hagree k hk]
      have hdvd_δ : PowerSeries.X ^ (n + 1) ∣ δ := PowerSeries.X_pow_dvd_iff.mpr hδ_lt
      rcases hdvd_δ with ⟨q, hq⟩
      have hq0 : PowerSeries.constantCoeff q = PowerSeries.coeff (n + 1) g := by
        have hδn : PowerSeries.coeff (n + 1) δ = PowerSeries.coeff (n + 1) g := by
          simp [δ, map_sub, hp_zero]
        rw [← hδn, hq, PowerSeries.coeff_X_pow_mul']
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      have hg_eq : g = δ + prev := by simp [δ]
      conv_lhs => rw [hg_eq, add_pow, map_sum]
      have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (r + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      conv_lhs => rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hrest : ∑ m ∈ ((Finset.range (r + 1)).erase 0).erase 1,
          PowerSeries.coeff (n + 1) (δ ^ m * prev ^ (r - m) * (Nat.choose r m : PowerSeries ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
        have hne0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm2 : 2 ≤ m := by omega
        have hlt : n + 1 < m * (n + 1) := by nlinarith
        rw [hq, mul_pow, ← pow_mul, mul_comm (n + 1) m,
            show PowerSeries.X ^ (m * (n + 1)) * q ^ m * prev ^ (r - m) * (Nat.choose r m : PowerSeries ℂ) =
              PowerSeries.X ^ (m * (n + 1)) * (q ^ m * prev ^ (r - m) * (Nat.choose r m : PowerSeries ℂ)) by ring,
            PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]
      rw [hrest, add_zero]
      simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
        mul_one, pow_one, Nat.choose_one_right]
      congr 1
      rw [hq, show PowerSeries.X ^ (n + 1) * q * prev ^ (r - 1) * (r : PowerSeries ℂ) =
        PowerSeries.X ^ (n + 1) * (PowerSeries.C (r : ℂ) * prev ^ (r - 1) * q) by
          rw [show (r : PowerSeries ℂ) = PowerSeries.C (r : ℂ) from (map_natCast PowerSeries.C r).symm]; ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_mul, map_pow, PowerSeries.constantCoeff_C, hp0, hq0]
    rw [hlin]
    have hgn : PowerSeries.coeff (n + 1) g =
        (PowerSeries.coeff (n + 1) f - PowerSeries.coeff (n + 1) (prev ^ r)) /
          ((r : ℂ) * c ^ (r - 1)) := by
      simp only [g, prev, PowerSeries.coeff_mk]; rw [psRootCoeff]
    rw [hgn, mul_div_cancel₀ _ hrc_ne]; ring

private noncomputable def psInvCoeff (φ : PowerSeries ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => (PowerSeries.coeff 1 φ)⁻¹
  | n + 2 =>
    -(PowerSeries.coeff (n + 2)
        (φ.subst (PowerSeries.mk fun k => if _hk : k < n + 2 then psInvCoeff φ k else 0))) /
      PowerSeries.coeff 1 φ
termination_by n => n

lemma ps_exists_comp_inv (φ : PowerSeries ℂ)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ ≠ 0) :
    ∃ ψ : PowerSeries ℂ,
      PowerSeries.constantCoeff ψ = 0 ∧
      PowerSeries.coeff 1 ψ = (PowerSeries.coeff 1 φ)⁻¹ ∧
      φ.subst ψ = PowerSeries.X := by
  let ψ : PowerSeries ℂ := PowerSeries.mk (psInvCoeff φ)
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [ψ, psInvCoeff]
  have hψ1 : PowerSeries.coeff 1 ψ = (PowerSeries.coeff 1 φ)⁻¹ := by
    simp [ψ, psInvCoeff]
  have hsub_ψ : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero hψ0
  refine ⟨ψ, hψ0, hψ1, ?_⟩
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (φ.subst ψ) = PowerSeries.constantCoeff PowerSeries.X
    rw [PowerSeries.constantCoeff_subst_eq_zero hψ0 φ h0, PowerSeries.constantCoeff_X]
  | succ m =>
    cases m with
    | zero =>
      rw [PowerSeries.coeff_subst' hsub_ψ φ 1, finsum_eq_single _ 1]
      · simp [hψ1, mul_inv_cancel₀ h1]
      · intro d hd
        cases d with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, h0]
        | succ d =>
          have hdvd : PowerSeries.X ^ (d + 1) ∣ ψ ^ (d + 1) :=
            pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hψ0) _
          rcases hdvd with ⟨q, hq⟩
          rw [hq, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by omega : 1 < d + 1)), smul_zero]
    | succ n =>
      let prev : PowerSeries ℂ :=
        PowerSeries.mk fun k => if k < n + 2 then psInvCoeff φ k else 0
      have hp0 : PowerSeries.constantCoeff prev = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [prev, psInvCoeff]
      have hsub_p : PowerSeries.HasSubst prev := PowerSeries.HasSubst.of_constantCoeff_zero hp0
      have hagree : ∀ k < n + 2, PowerSeries.coeff k ψ = PowerSeries.coeff k prev := fun k hk => by
        simp only [ψ, prev, PowerSeries.coeff_mk, ite_eq_left hk]
      have hp_zero : PowerSeries.coeff (n + 2) prev = 0 := by
        simp only [prev, PowerSeries.coeff_mk, lt_irrefl, ↓reduceIte]
      have hdiff : PowerSeries.coeff (n + 2) (φ.subst ψ) =
          PowerSeries.coeff (n + 2) (φ.subst prev) + PowerSeries.coeff 1 φ * PowerSeries.coeff (n + 2) ψ := by
        rw [PowerSeries.coeff_subst' hsub_ψ φ (n + 2), PowerSeries.coeff_subst' hsub_p φ (n + 2)]
        have hfin_eq : ∀ d : ℕ, d ≠ 1 →
            PowerSeries.coeff (n + 2) (ψ ^ d) = PowerSeries.coeff (n + 2) (prev ^ d) := by
          intro d hd
          cases d with
          | zero => simp
          | succ d =>
            let δ := ψ - prev
            have hdvd_δ : PowerSeries.X ^ (n + 2) ∣ δ :=
              PowerSeries.X_pow_dvd_iff.mpr fun k hk => by simp [δ, map_sub, hagree k hk]
            have hψ_eq : ψ = δ + prev := by simp [δ]
            rw [hψ_eq, add_pow, map_sum, Finset.sum_eq_single 0]
            · simp
            · intro m hm hm0
              have hm_le : m ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rcases hdvd_δ with ⟨q, hq⟩
              have hdvd_p : PowerSeries.X ^ (d + 1 - m) ∣ prev ^ (d + 1 - m) :=
                pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hp0) _
              rcases hdvd_p with ⟨qp, hqp⟩
              have hexp : n + 2 < m * (n + 2) + (d + 1 - m) := by
                by_cases hmd : m = 1
                · subst hmd
                  have hd1 : 1 ≤ d := by omega
                  omega
                · have hm2 : 2 ≤ m := by omega
                  nlinarith
              rw [hq, hqp, mul_pow, ← pow_mul, mul_comm (n + 2) m,
                  show PowerSeries.X ^ (m * (n + 2)) * q ^ m * (PowerSeries.X ^ (d + 1 - m) * qp) *
                      (Nat.choose (d + 1) m : PowerSeries ℂ) =
                    PowerSeries.X ^ (m * (n + 2) + (d + 1 - m)) *
                      (q ^ m * qp * (Nat.choose (d + 1) m : PowerSeries ℂ)) by rw [pow_add]; ring,
                  PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hexp)]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        have hs1 := PowerSeries.coeff_subst_finite' hsub_ψ φ (n + 2)
        have hs2 := PowerSeries.coeff_subst_finite' hsub_p φ (n + 2)
        have hsub :
            (finsum fun d => PowerSeries.coeff d φ • PowerSeries.coeff (n + 2) (ψ ^ d)) -
            (finsum fun d => PowerSeries.coeff d φ • PowerSeries.coeff (n + 2) (prev ^ d)) =
            PowerSeries.coeff 1 φ * (PowerSeries.coeff (n + 2) ψ - PowerSeries.coeff (n + 2) prev) := by
          rw [← finsum_sub_distrib hs1 hs2, finsum_eq_single _ 1]
          · simp [smul_eq_mul, mul_sub]
          · intro d hd; simp [hfin_eq d hd]
        rw [hp_zero, sub_zero] at hsub
        linear_combination hsub
      rw [hdiff]
      have hψn : PowerSeries.coeff (n + 2) ψ =
          -(PowerSeries.coeff (n + 2) (φ.subst prev)) / PowerSeries.coeff 1 φ := by
        simp only [ψ, prev, PowerSeries.coeff_mk]; rw [psInvCoeff]
        simp only [dite_eq_ite]
      rw [hψn, mul_div_cancel₀ _ h1]
      have hXn : PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℂ) = 0 := by
        rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
      rw [hXn]; ring

/-! ## Section 2: The Klein polynomials `P, Q, A, B` and their roots -/

noncomputable def P_poly : Polynomial ℂ :=
  (1 - 2 * X) * X * ((1 - 2 * X) ^ 4 - X ^ 4)

noncomputable def Q_poly : Polynomial ℂ :=
  (1 - 2 * X) ^ 8 + 14 * (1 - 2 * X) ^ 4 * X ^ 4 + X ^ 8

noncomputable def A_poly : Polynomial ℂ := P_poly ^ 4
noncomputable def B_poly : Polynomial ℂ := Q_poly ^ 3

def a24 : ℂ := (-30 : ℂ) ^ 4
def b24 : ℂ := (481 : ℂ) ^ 3

lemma a24_ne_zero : a24 ≠ 0 := by norm_num [a24]
lemma b24_ne_zero : b24 ≠ 0 := by norm_num [b24]

noncomputable def pauliRoot (idx : Fin 6) : ℂ :=
  match idx with
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1 / 3
  | 3 => 1
  | 4 => (2 + Complex.I) / 5
  | 5 => (2 - Complex.I) / 5

noncomputable def faceAlpha : ℂ := (1 + Complex.I) / (1 + (Real.sqrt 3 : ℂ))

noncomputable def faceSlope (idx : Fin 8) : ℂ :=
  match idx with
  | 0 => faceAlpha
  | 1 => -faceAlpha
  | 2 => Complex.I * faceAlpha
  | 3 => -Complex.I * faceAlpha
  | 4 => faceAlpha⁻¹
  | 5 => -faceAlpha⁻¹
  | 6 => -Complex.I * faceAlpha⁻¹
  | 7 => Complex.I * faceAlpha⁻¹

lemma faceAlpha_ne_zero : faceAlpha ≠ 0 := by
  unfold faceAlpha
  apply div_ne_zero
  · intro h; have := congr_arg Complex.re h; norm_num at this
  · intro h; have hre : (1 : ℝ) + Real.sqrt 3 = 0 := by
      have := congr_arg Complex.re h; simpa using this
    linarith [Real.sqrt_nonneg 3]

lemma faceAlpha_pow_four : faceAlpha ^ 4 = -7 + 4 * (Real.sqrt 3 : ℂ) := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hd : (1 : ℂ) + (Real.sqrt 3 : ℂ) ≠ 0 := by
    intro h; have hre : (1 : ℝ) + Real.sqrt 3 = 0 := by
      have := congr_arg Complex.re h; simpa using this
    linarith [Real.sqrt_nonneg 3]
  unfold faceAlpha; rw [div_pow]
  have hnum : (1 + Complex.I) ^ 4 = -4 := by
    calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by congr 1; ring_nf; simp [Complex.I_sq]
      _ = -4 := by ring_nf; simp [Complex.I_sq]
  have hden : (1 + (Real.sqrt 3 : ℂ)) ^ 4 = 28 + 16 * (Real.sqrt 3 : ℂ) := by
    calc (1 + (Real.sqrt 3 : ℂ)) ^ 4
        = (1 + 2 * (Real.sqrt 3 : ℂ) + (Real.sqrt 3 : ℂ) ^ 2) ^ 2 := by ring
      _ = (4 + 2 * (Real.sqrt 3 : ℂ)) ^ 2 := by rw [hs3]; ring
      _ = 16 + 16 * (Real.sqrt 3 : ℂ) + 4 * (Real.sqrt 3 : ℂ) ^ 2 := by ring
      _ = 28 + 16 * (Real.sqrt 3 : ℂ) := by rw [hs3]; ring
  rw [hnum, hden, div_eq_iff (by rw [← hden]; exact pow_ne_zero 4 hd)]
  linear_combination -64 * hs3

lemma faceSlope_poly (idx : Fin 8) :
    faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1 = 0 := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hα4 := faceAlpha_pow_four
  have hαinv4 : (faceAlpha⁻¹) ^ 4 = -7 - 4 * (Real.sqrt 3 : ℂ) := by
    rw [inv_pow, inv_eq_of_mul_eq_one_right]; rw [hα4]; linear_combination -16 * hs3
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hmI4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, hI4]; norm_num
  have hs4 : faceSlope idx ^ 4 = -7 + 4 * (Real.sqrt 3 : ℂ) ∨
      faceSlope idx ^ 4 = -7 - 4 * (Real.sqrt 3 : ℂ) := by
    fin_cases idx
    · left; exact hα4
    · left; show (-faceAlpha) ^ 4 = _; rw [neg_pow, hα4]; norm_num
    · left; show (Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hI4, one_mul, hα4]
    · left; show (-Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hα4]
    · right; exact hαinv4
    · right; show (-faceAlpha⁻¹) ^ 4 = _; rw [neg_pow, hαinv4]; norm_num
    · right; show (-Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hαinv4]
    · right; show (Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hI4, one_mul, hαinv4]
  rcases hs4 with h | h
  · calc faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1
        = (faceSlope idx ^ 4) ^ 2 + 14 * faceSlope idx ^ 4 + 1 := by ring
      _ = (-7 + 4 * (Real.sqrt 3 : ℂ)) ^ 2 + 14 * (-7 + 4 * (Real.sqrt 3 : ℂ)) + 1 := by rw [h]
      _ = 0 := by linear_combination 16 * hs3
  · calc faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1
        = (faceSlope idx ^ 4) ^ 2 + 14 * faceSlope idx ^ 4 + 1 := by ring
      _ = (-7 - 4 * (Real.sqrt 3 : ℂ)) ^ 2 + 14 * (-7 - 4 * (Real.sqrt 3 : ℂ)) + 1 := by rw [h]
      _ = 0 := by linear_combination 16 * hs3

lemma faceSlope_denom_ne_zero (idx : Fin 8) : 1 + 2 * faceSlope idx ≠ 0 := by
  intro h
  have hs : faceSlope idx = -1 / 2 := by linear_combination h / 2
  have hp := faceSlope_poly idx
  rw [hs] at hp; norm_num at hp

noncomputable def faceRoot (idx : Fin 8) : ℂ :=
  faceSlope idx / (1 + 2 * faceSlope idx)

lemma pauliRoot_injective : Function.Injective pauliRoot := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [pauliRoot, Complex.ext_iff] at h
    norm_num at h

lemma faceSlope_injective : Function.Injective faceSlope := by
  have hα_ne := faceAlpha_ne_zero
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hα4 := faceAlpha_pow_four
  have hαinv4 : (faceAlpha⁻¹) ^ 4 = -7 - 4 * (Real.sqrt 3 : ℂ) := by
    rw [inv_pow, inv_eq_of_mul_eq_one_right]; rw [hα4]; linear_combination -16 * hs3
  have hα4_ne : faceAlpha ^ 4 ≠ faceAlpha⁻¹ ^ 4 := by
    intro h; rw [hα4, hαinv4] at h
    have := congr_arg Complex.re h; simp at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hmI4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, hI4]; norm_num
  have hα_eq : faceAlpha = (1 + Complex.I) / ((1 + Real.sqrt 3 : ℝ) : ℂ) := by
    simp [faceAlpha]
  have hα_pos_re : 0 < faceAlpha.re := by
    have hd : 0 < (1 : ℝ) + Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
    rw [hα_eq, Complex.div_ofReal_re]; simp; exact hd
  have hα_pos_im : 0 < faceAlpha.im := by
    have hd : 0 < (1 : ℝ) + Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]
    rw [hα_eq, Complex.div_ofReal_im]; simp; exact hd
  have hαinv_pos_re : 0 < (faceAlpha⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hα_pos_re (Complex.normSq_pos.mpr hα_ne)
  have hαinv_neg_im : (faceAlpha⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith [hα_pos_im]) (Complex.normSq_pos.mpr hα_ne)
  let grp (i : Fin 8) : Bool := decide (4 ≤ i.val)
  let quad (i : Fin 8) : Bool × Bool := (decide (0 < (faceSlope i).re), decide (0 < (faceSlope i).im))
  have hgrp : ∀ i : Fin 8,
      faceSlope i ^ 4 = if grp i then -7 - 4 * (Real.sqrt 3 : ℂ) else -7 + 4 * (Real.sqrt 3 : ℂ) := by
    intro i; fin_cases i
    · change faceAlpha ^ 4 = _; simp [grp, hα4]
    · change (-faceAlpha) ^ 4 = _; rw [neg_pow, hα4]; simp [grp]; norm_num
    · change (Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hI4, one_mul, hα4]; simp [grp]
    · change (-Complex.I * faceAlpha) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hα4]; simp [grp]
    · change (faceAlpha⁻¹) ^ 4 = _; simp [grp, hαinv4]
    · change (-faceAlpha⁻¹) ^ 4 = _; rw [neg_pow, hαinv4]; simp [grp]; norm_num
    · change (-Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hmI4, one_mul, hαinv4]; simp [grp]
    · change (Complex.I * faceAlpha⁻¹) ^ 4 = _; rw [mul_pow, hI4, one_mul, hαinv4]; simp [grp]
  have hquad : ∀ i : Fin 8, quad i = match i with
      | 0 => (true, true) | 1 => (false, false) | 2 => (false, true) | 3 => (true, false)
      | 4 => (true, false) | 5 => (false, true) | 6 => (false, false) | 7 => (true, true) := by
    intro i; fin_cases i <;>
      simp only [quad, faceSlope, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, neg_mul, zero_sub, zero_add, neg_neg,
        Prod.mk.injEq, decide_eq_true_iff, decide_eq_false_iff_not, not_lt] <;>
      exact ⟨by linarith [hα_pos_re, hα_pos_im, hαinv_pos_re, hαinv_neg_im],
             by linarith [hα_pos_re, hα_pos_im, hαinv_pos_re, hαinv_neg_im]⟩
  intro i j h
  have hgi : grp i = grp j := by
    by_contra hne
    have h4 := congr_arg (· ^ 4) h
    rw [hgrp i, hgrp j] at h4
    cases h1 : grp i <;> cases h2 : grp j
    · exact hne (h1.trans h2.symm)
    · rw [h1, h2] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
      exact hα4_ne (by rw [hα4, hαinv4]; exact h4)
    · rw [h1, h2] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
      exact hα4_ne (by rw [hα4, hαinv4]; exact h4.symm)
    · exact hne (h1.trans h2.symm)
  have hqi : quad i = quad j := by dsimp [quad]; rw [h]
  rw [hquad i, hquad j] at hqi
  clear h hα_ne hs3 hα4 hαinv4 hα4_ne hI4 hmI4 hα_eq hα_pos_re hα_pos_im hαinv_pos_re hαinv_neg_im hgrp hquad
  fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hgi (by decide)) | (exact absurd hqi (by decide))

lemma faceRoot_injective : Function.Injective faceRoot := by
  intro i j h
  apply faceSlope_injective
  have di := faceSlope_denom_ne_zero i
  have dj := faceSlope_denom_ne_zero j
  dsimp only [faceRoot] at h
  rw [div_eq_div_iff di dj] at h
  linear_combination h

lemma P_poly_factored :
    P_poly = C (-30 : ℂ) * ∏ idx : Fin 6, (X - C (pauliRoot idx)) := by
  apply Polynomial.funext; intro x
  simp only [P_poly, eval_mul, eval_sub, eval_one, eval_ofNat, eval_X, eval_pow,
    eval_C, Fin.prod_univ_six, pauliRoot]
  ring_nf; rw [Complex.I_sq]; ring

lemma A_poly_factored :
    A_poly = C a24 * ∏ idx : Fin 6, (X - C (pauliRoot idx)) ^ 4 := by
  unfold A_poly a24
  rw [P_poly_factored, mul_pow, ← map_pow, Finset.prod_pow]

lemma Q_poly_eval_faceRoot (idx : Fin 8) : Q_poly.eval (faceRoot idx) = 0 := by
  have hd := faceSlope_denom_ne_zero idx
  unfold Q_poly faceRoot
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X]
  have h1 : 1 - 2 * (faceSlope idx / (1 + 2 * faceSlope idx)) = 1 / (1 + 2 * faceSlope idx) := by
    field_simp [hd]; ring
  rw [h1]
  have hmul : (1 + 2 * faceSlope idx) ^ 8 *
      ((1 / (1 + 2 * faceSlope idx)) ^ 8 +
       14 * (1 / (1 + 2 * faceSlope idx)) ^ 4 * (faceSlope idx / (1 + 2 * faceSlope idx)) ^ 4 +
       (faceSlope idx / (1 + 2 * faceSlope idx)) ^ 8) =
      faceSlope idx ^ 8 + 14 * faceSlope idx ^ 4 + 1 := by
    field_simp [hd]; ring
  have hz : (1 + 2 * faceSlope idx) ^ 8 *
      ((1 / (1 + 2 * faceSlope idx)) ^ 8 +
       14 * (1 / (1 + 2 * faceSlope idx)) ^ 4 * (faceSlope idx / (1 + 2 * faceSlope idx)) ^ 4 +
       (faceSlope idx / (1 + 2 * faceSlope idx)) ^ 8) = 0 := by
    rw [hmul, faceSlope_poly idx]
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 8 hd)

lemma Q_poly_expanded :
    Q_poly = C 481 * X ^ 8 - C 1472 * X ^ 7 + C 2128 * X ^ 6 - C 1904 * X ^ 5 +
      C 1134 * X ^ 4 - C 448 * X ^ 3 + C 112 * X ^ 2 - C 16 * X + C 1 := by
  apply Polynomial.funext; intro x
  simp only [Q_poly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat, eval_X, eval_C]
  ring

lemma Q_poly_natDegree : Q_poly.natDegree = 8 := by
  rw [Q_poly_expanded]
  have h8 : (C (481 : ℂ) * X ^ 8 - C 1472 * X ^ 7 + C 2128 * X ^ 6 - C 1904 * X ^ 5 +
      C 1134 * X ^ 4 - C 448 * X ^ 3 + C 112 * X ^ 2 - C 16 * X + C 1).coeff 8 = 481 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hle : (C (481 : ℂ) * X ^ 8 - C 1472 * X ^ 7 + C 2128 * X ^ 6 - C 1904 * X ^ 5 +
      C 1134 * X ^ 4 - C 448 * X ^ 3 + C 112 * X ^ 2 - C 16 * X + C 1).natDegree ≤ 8 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_add_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by exact (natDegree_C_mul_le _ _).trans (by simp)))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [h8]; norm_num))

lemma Q_poly_leadingCoeff : Q_poly.leadingCoeff = 481 := by
  rw [Polynomial.leadingCoeff, Q_poly_natDegree, Q_poly_expanded]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

lemma Q_poly_factored :
    Q_poly = C (481 : ℂ) * ∏ idx : Fin 8, (X - C (faceRoot idx)) := by
  have hmon : (∏ idx : Fin 8, (X - C (faceRoot idx))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdvd : (∏ idx : Fin 8, (X - C (faceRoot idx))) ∣ Q_poly := by
    refine Finset.prod_dvd_of_coprime ?_ (fun idx _ => dvd_iff_isRoot.mpr (Q_poly_eval_faceRoot idx))
    intro i _ j _ hne
    have hdiff : faceRoot j - faceRoot i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (faceRoot_injective h.symm))
    refine ⟨C (faceRoot j - faceRoot i)⁻¹, C (-(faceRoot j - faceRoot i)⁻¹), ?_⟩
    calc _ = C ((faceRoot j - faceRoot i)⁻¹ * (faceRoot j - faceRoot i)) := by
            simp [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hq
    have := Q_poly_leadingCoeff; rw [hq] at this; simp at this
  have hq_deg : q.natDegree = 0 := by
    have hprod_deg : (∏ idx : Fin 8, (X - C (faceRoot idx))).natDegree = 8 := by
      rw [natDegree_prod_of_monic Finset.univ (fun idx : Fin 8 => X - C (faceRoot idx))
        (fun _ _ => monic_X_sub_C _)]
      simp
    have := Q_poly_natDegree
    rw [hq, natDegree_mul hmon.ne_zero hq_ne, hprod_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hq_deg] at hq
  have hlc := Q_poly_leadingCoeff
  rw [hq, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  rw [hq, hlc, mul_comm]

lemma B_poly_factored :
    B_poly = C b24 * ∏ idx : Fin 8, (X - C (faceRoot idx)) ^ 3 := by
  unfold B_poly b24
  rw [Q_poly_factored, mul_pow, ← map_pow, Finset.prod_pow]

lemma A_poly_natDegree : A_poly.natDegree = 24 := by
  rw [A_poly_factored, natDegree_C_mul a24_ne_zero,
      natDegree_prod_of_monic Finset.univ (fun idx : Fin 6 => (X - C (pauliRoot idx)) ^ 4)
        (fun _ _ => (monic_X_sub_C _).pow 4)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma A_poly_leadingCoeff : A_poly.leadingCoeff = a24 := by
  rw [A_poly_factored, leadingCoeff_mul, leadingCoeff_C,
      (monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow 4).leadingCoeff, mul_one]

lemma B_poly_natDegree : B_poly.natDegree = 24 := by
  rw [B_poly_factored, natDegree_C_mul b24_ne_zero,
      natDegree_prod_of_monic Finset.univ (fun idx : Fin 8 => (X - C (faceRoot idx)) ^ 3)
        (fun _ _ => (monic_X_sub_C _).pow 3)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma B_poly_leadingCoeff : B_poly.leadingCoeff = b24 := by
  rw [B_poly_factored, leadingCoeff_mul, leadingCoeff_C,
      (monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow 3).leadingCoeff, mul_one]

lemma Q_poly_eval_pauliRoot_ne_zero (idx : Fin 6) : Q_poly.eval (pauliRoot idx) ≠ 0 := by
  fin_cases idx
  · simp [Q_poly, pauliRoot]
  · simp [Q_poly, pauliRoot]
  · simp only [Q_poly, pauliRoot, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X]
    norm_num
  · simp only [Q_poly, pauliRoot, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X]
    norm_num
  · simp only [Q_poly, pauliRoot, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X]
    intro h
    have hsimp : ((1 - 2 * ((2 + Complex.I) / 5)) ^ 8 +
        14 * (1 - 2 * ((2 + Complex.I) / 5)) ^ 4 * ((2 + Complex.I) / 5) ^ 4 +
        ((2 + Complex.I) / 5) ^ 8) = (16 : ℂ) / 390625 * (1 - 2 * Complex.I) ^ 8 := by
      have hI4 : ((2 + Complex.I) / 5) ^ 4 = ((1 - 2 * Complex.I) / 5) ^ 4 := by
        calc ((2 + Complex.I) / 5) ^ 4 = (Complex.I * ((1 - 2 * Complex.I) / 5)) ^ 4 := by
              congr 1; linear_combination (2 : ℂ) / 5 * Complex.I_sq
          _ = ((1 - 2 * Complex.I) / 5) ^ 4 := by rw [mul_pow, Complex.I_pow_four, one_mul]
      have h1 : 1 - 2 * ((2 + Complex.I) / 5) = (1 - 2 * Complex.I) / 5 := by ring
      rw [h1, show ((2 + Complex.I) / 5) ^ 8 = (((2 + Complex.I) / 5) ^ 4) ^ 2 by ring, hI4]
      ring
    rw [hsimp] at h
    have hne : (1 - 2 * Complex.I : ℂ) ≠ 0 := by
      intro hz; have := congr_arg Complex.re hz; norm_num at this
    exact mul_ne_zero (by norm_num) (pow_ne_zero 8 hne) h
  · simp only [Q_poly, pauliRoot, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X]
    intro h
    have hsimp : ((1 - 2 * ((2 - Complex.I) / 5)) ^ 8 +
        14 * (1 - 2 * ((2 - Complex.I) / 5)) ^ 4 * ((2 - Complex.I) / 5) ^ 4 +
        ((2 - Complex.I) / 5) ^ 8) = (16 : ℂ) / 390625 * (1 + 2 * Complex.I) ^ 8 := by
      have hI4 : ((2 - Complex.I) / 5) ^ 4 = ((1 + 2 * Complex.I) / 5) ^ 4 := by
        calc ((2 - Complex.I) / 5) ^ 4 = ((-Complex.I) * ((1 + 2 * Complex.I) / 5)) ^ 4 := by
              congr 1; linear_combination (2 : ℂ) / 5 * Complex.I_sq
          _ = ((1 + 2 * Complex.I) / 5) ^ 4 := by rw [mul_pow, neg_pow, Complex.I_pow_four]; norm_num
      have h1 : 1 - 2 * ((2 - Complex.I) / 5) = (1 + 2 * Complex.I) / 5 := by ring
      rw [h1, show ((2 - Complex.I) / 5) ^ 8 = (((2 - Complex.I) / 5) ^ 4) ^ 2 by ring, hI4]
      ring
    rw [hsimp] at h
    have hne : (1 + 2 * Complex.I : ℂ) ≠ 0 := by
      intro hz; have := congr_arg Complex.re hz; norm_num at this
    exact mul_ne_zero (by norm_num) (pow_ne_zero 8 hne) h

lemma P_poly_eval_faceRoot_ne_zero (idx : Fin 8) : P_poly.eval (faceRoot idx) ≠ 0 := by
  have hd := faceSlope_denom_ne_zero idx
  intro h
  unfold P_poly faceRoot at h
  simp only [eval_mul, eval_sub, eval_one, eval_ofNat, eval_X, eval_pow] at h
  have h1 : 1 - 2 * (faceSlope idx / (1 + 2 * faceSlope idx)) = 1 / (1 + 2 * faceSlope idx) := by
    field_simp [hd]; ring
  rw [h1] at h
  have hmul : (1 + 2 * faceSlope idx) ^ 6 *
      (1 / (1 + 2 * faceSlope idx) * (faceSlope idx / (1 + 2 * faceSlope idx)) *
        ((1 / (1 + 2 * faceSlope idx)) ^ 4 - (faceSlope idx / (1 + 2 * faceSlope idx)) ^ 4)) =
      faceSlope idx * (1 - faceSlope idx ^ 4) := by field_simp [hd]
  rw [h, mul_zero] at hmul
  rcases mul_eq_zero.mp hmul.symm with hs0 | hs4
  · have := faceSlope_poly idx; rw [hs0] at this; norm_num at this
  · have h4 : faceSlope idx ^ 4 = 1 := by linear_combination -hs4
    have := faceSlope_poly idx
    rw [show faceSlope idx ^ 8 = (faceSlope idx ^ 4) ^ 2 by ring, h4] at this; norm_num at this

lemma A_poly_eval_faceRoot_ne_zero (idx : Fin 8) : A_poly.eval (faceRoot idx) ≠ 0 := by
  unfold A_poly; rw [eval_pow]; exact pow_ne_zero 4 (P_poly_eval_faceRoot_ne_zero idx)

lemma B_poly_eval_pauliRoot_ne_zero (idx : Fin 6) : B_poly.eval (pauliRoot idx) ≠ 0 := by
  unfold B_poly; rw [eval_pow]; exact pow_ne_zero 3 (Q_poly_eval_pauliRoot_ne_zero idx)

lemma AB_no_common_root (x : ℂ) : A_poly.eval x ≠ 0 ∨ B_poly.eval x ≠ 0 := by
  by_contra h; push Not at h; rcases h with ⟨hA, hB⟩
  rw [A_poly_factored, eval_mul, eval_C, eval_prod] at hA
  have hAp := (mul_eq_zero.mp hA).resolve_left a24_ne_zero
  rcases Finset.prod_eq_zero_iff.mp hAp with ⟨idx, _, hidx⟩
  rw [eval_pow, eval_sub, eval_X, eval_C] at hidx
  have hx : x = pauliRoot idx := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hidx)
  rw [hx] at hB; exact B_poly_eval_pauliRoot_ne_zero idx hB

/-! ## Section 3: Algebraic trace and selection (`lem:trace`) -/

/-- Degree bound for the Fundamental Theorem of Symmetric Polynomials:
    if a symmetric polynomial `p` in `n` variables has degree `≤ d` in variable `0`,
    then its preimage `q` under `esymmAlgEquiv` has `totalDegree ≤ d`. -/
private lemma esymm_preimage_totalDegree_aux {n d : ℕ} (hn : 1 ≤ n)
    (p q : MvPolynomial (Fin n) ℂ)
    (h1 : (MvPolynomial.esymmAlgHom (Fin n) ℂ n q).val = p)
    (hdeg : ∀ t ∈ p.support, t ⟨0, hn⟩ ≤ d) :
    q.totalDegree ≤ d := by
  by_cases hq0 : q = 0
  · rw [hq0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  have hsupp_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  have hp_eq : p = ∑ s ∈ q.support, MvPolynomial.esymmAlgHomMonomial (Fin n) s (q.coeff s) := by
    rw [← h1]
    conv_lhs => rw [q.as_sum]
    rw [map_sum (MvPolynomial.esymmAlgHom (Fin n) ℂ n), AddSubmonoidClass.coe_finsetSum]
    simp only [MvPolynomial.esymmAlgHomMonomial]
  -- Pick `s₀ ∈ q.support` maximizing `toLex (Fin.accumulate n n s)`.
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    Finset.exists_max_image q.support (fun s => toLex (Fin.accumulate n n s)) hsupp_ne
  -- Show `accumulate n n s₀` lies in `p.support` (its coeff equals `q.coeff s₀ ≠ 0`).
  let t₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.accumulate n n s₀)
  have ht₀_coeff : p.coeff t₀ = q.coeff s₀ := by
    rw [hp_eq, MvPolynomial.coeff_sum, Finset.sum_eq_single s₀]
    · have hsup := MvPolynomial.supDegree_esymmAlgHomMonomial (R := ℂ) (n := n) (m := n)
        (MvPolynomial.mem_support_iff.mp hs₀_mem) s₀ le_rfl
      have hlc := MvPolynomial.leadingCoeff_esymmAlgHomMonomial (R := ℂ) (n := n) (m := n)
        (r := q.coeff s₀) s₀ le_rfl
      conv_rhs => rw [← hlc, MvPolynomial.leadingCoeff_toLex]
      refine congr_arg (fun t => (MvPolynomial.esymmAlgHomMonomial (Fin n) s₀ (q.coeff s₀)).coeff t) ?_
      ext i
      have := congr_fun hsup i
      simpa [t₀] using this.symm
    · intro s hs hne
      have hlt : toLex (Fin.accumulate n n s) < toLex (Fin.accumulate n n s₀) :=
        lt_of_le_of_ne (hs₀_max s hs) (fun heq => hne (by
          ext i
          have hinj := Fin.accumulate_injective (n := n) (m := n) le_rfl (ofLex_inj.mpr heq)
          exact congr_fun hinj i))
      have hsup := MvPolynomial.supDegree_esymmAlgHomMonomial (R := ℂ) (n := n) (m := n)
        (MvPolynomial.mem_support_iff.mp hs) s le_rfl
      by_contra hnz
      have hle : toLex t₀ ≤ (MvPolynomial.esymmAlgHomMonomial (Fin n) s (q.coeff s)).supDegree toLex :=
        Finset.le_sup (f := toLex) (MvPolynomial.mem_support_iff.mpr hnz)
      have heq_s : (MvPolynomial.esymmAlgHomMonomial (Fin n) s (q.coeff s)).supDegree toLex =
          toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate n n s)) := by
        rw [← ofLex_inj]; ext i; exact congr_fun hsup i
      rw [heq_s] at hle
      exact not_lt_of_ge hle hlt
    · intro h; exact absurd hs₀_mem h
  have ht₀_mem : t₀ ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (by rw [ht₀_coeff]; exact MvPolynomial.mem_support_iff.mp hs₀_mem)
  have ht₀_0 : Fin.accumulate n n s₀ ⟨0, hn⟩ ≤ d := by
    have := hdeg t₀ ht₀_mem
    simpa [t₀] using this
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hle_lex : toLex (Fin.accumulate n n s) ≤ toLex (Fin.accumulate n n s₀) := hs₀_max s hs
  have hle0 : Fin.accumulate n n s ⟨0, hn⟩ ≤ Fin.accumulate n n s₀ ⟨0, hn⟩ := by
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hle_lex ⟨⟨0, hn⟩, fun j hj => absurd hj (by simp [Fin.lt_def]), hgt⟩
  have hsum_eq : s.sum (fun _ e => e) = Fin.accumulate n n s ⟨0, hn⟩ := by
    simp [Fin.accumulate_apply, Finsupp.sum_fintype]
  omega

lemma esymm_preimage_totalDegree_le {n d : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin n) ℂ) (hp : p.IsSymmetric)
    (hdeg : ∀ t ∈ p.support, t ⟨0, hn⟩ ≤ d) :
    let q := (MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).symm ⟨p, hp⟩
    q.totalDegree ≤ d := by
  intro q
  have h1 : (MvPolynomial.esymmAlgHom (Fin n) ℂ n q).val = p :=
    congr_arg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).apply_symm_apply ⟨p, hp⟩)
  exact esymm_preimage_totalDegree_aux hn p q h1 hdeg

/-- Single-variable degree helper: `t ⟨0, _⟩ ≤ d` for every monomial in `MvPolynomial.eval₂`. -/
private lemma mv_deg0_le_mul {n : ℕ} (hn : 1 ≤ n) {p q : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hp : ∀ t ∈ p.support, t ⟨0, hn⟩ ≤ d₁) (hq : ∀ t ∈ q.support, t ⟨0, hn⟩ ≤ d₂) :
    ∀ t ∈ (p * q).support, t ⟨0, hn⟩ ≤ d₁ + d₂ := by
  intro t ht
  have hsub := MvPolynomial.support_mul p q ht
  rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma mv_deg0_le_add {n : ℕ} (hn : 1 ≤ n) {p q : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : ∀ t ∈ p.support, t ⟨0, hn⟩ ≤ d) (hq : ∀ t ∈ q.support, t ⟨0, hn⟩ ≤ d) :
    ∀ t ∈ (p + q).support, t ⟨0, hn⟩ ≤ d := by
  intro t ht
  rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h | h
  · exact hp t h
  · exact hq t h

private lemma mv_deg0_le_sum {n : ℕ} (hn : 1 ≤ n) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℂ) {d : ℕ}
    (hf : ∀ i ∈ s, ∀ t ∈ (f i).support, t ⟨0, hn⟩ ≤ d) :
    ∀ t ∈ (∑ i ∈ s, f i).support, t ⟨0, hn⟩ ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t ht; simp at ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mv_deg0_le_add hn (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv_deg0_le_eval₂_poly {n : ℕ} (hn : 1 ≤ n) (p : Polynomial ℂ) (r : Fin n) :
    ∀ t ∈ (p.eval₂ MvPolynomial.C (MvPolynomial.X r)).support,
      t ⟨0, hn⟩ ≤ if r = ⟨0, hn⟩ then p.natDegree else 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine mv_deg0_le_sum hn _ _ fun k hk => ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : ∀ t ∈ (MvPolynomial.C (p.coeff k) : MvPolynomial (Fin n) ℂ).support, t ⟨0, hn⟩ ≤ 0 := by
    intro t ht
    have h0 : t = 0 := by
      by_contra hne
      have := MvPolynomial.mem_support_iff.mp ht
      simp [MvPolynomial.coeff_C, Ne.symm hne] at this
    subst h0; simp
  have hx : ∀ t ∈ ((MvPolynomial.X r : MvPolynomial (Fin n) ℂ) ^ k).support,
      t ⟨0, hn⟩ ≤ if r = ⟨0, hn⟩ then k else 0 := by
    intro t ht
    have ht_eq : t = Finsupp.single r k := by
      by_contra hne
      have := MvPolynomial.mem_support_iff.mp ht
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at this
      exact this rfl
    subst ht_eq
    by_cases hr : r = ⟨0, hn⟩
    · subst hr; simp
    · simp [hr, Finsupp.single_eq_of_ne (Ne.symm hr)]
  intro t ht
  have := mv_deg0_le_mul hn hc hx t ht
  by_cases hr : r = ⟨0, hn⟩ <;> simp only [hr, ↓reduceIte] at this ⊢ <;> omega

/-- Homogenized bivariate evaluation of `q : MvPolynomial (Fin 24) ℂ` (of total degree `≤ D`)
    at the Vieta coefficients `v_i(U, V)` and leading coefficient `L(U, V)` of
    `V * A_poly(X) - U * B_poly(X)`. Here `X 0 = U`, `X 1 = V`. -/
noncomputable def L_uv : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C a24 * MvPolynomial.X 1 - MvPolynomial.C b24 * MvPolynomial.X 0

noncomputable def v_uv (i : Fin 24) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((-1 : ℂ) ^ (i.val + 1)) *
    (MvPolynomial.C (A_poly.coeff (24 - (i.val + 1))) * MvPolynomial.X 1 -
     MvPolynomial.C (B_poly.coeff (24 - (i.val + 1))) * MvPolynomial.X 0)

noncomputable def homVieta (D : ℕ) (q : MvPolynomial (Fin 24) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ q.support,
    MvPolynomial.C (q.coeff s) * (∏ i : Fin 24, v_uv i ^ s i) * L_uv ^ (D - s.sum (fun _ e => e))

lemma homVieta_isHomogeneous {D : ℕ} {q : MvPolynomial (Fin 24) ℂ} (hq : q.totalDegree ≤ D) :
    (homVieta D q).IsHomogeneous D := by
  have hCX : ∀ (c : ℂ) (j : Fin 2), (MvPolynomial.C c * MvPolynomial.X j).IsHomogeneous 1 :=
    fun c j => by
      have := (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X ℂ j)
      simpa [zero_add] using this
  have hL : L_uv.IsHomogeneous 1 := (hCX a24 1).sub (hCX b24 0)
  have hv : ∀ i : Fin 24, (v_uv i).IsHomogeneous 1 := fun i => by
    unfold v_uv
    have h1 := (hCX (A_poly.coeff (24 - (i.val + 1))) 1).sub (hCX (B_poly.coeff (24 - (i.val + 1))) 0)
    have := (MvPolynomial.isHomogeneous_C (Fin 2) ((-1 : ℂ) ^ (i.val + 1))).mul h1
    simpa [zero_add] using this
  unfold homVieta
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs_le : s.sum (fun _ e => e) ≤ D :=
    le_trans (Finset.le_sup (f := fun s => s.sum fun _ e => e) hs) hq
  have hprod : (∏ i : Fin 24, v_uv i ^ s i).IsHomogeneous (∑ i : Fin 24, s i) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => v_uv i ^ s i) (fun i => s i)
      (fun i _ => by simpa [one_mul] using (hv i).pow (s i))
  have hsum_eq : (∑ i : Fin 24, s i) = s.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum_eq] at hprod
  have h1 := ((MvPolynomial.isHomogeneous_C (Fin 2) (q.coeff s)).mul hprod).mul (hL.pow (D - s.sum (fun _ e => e)))
  simpa [zero_add, one_mul, Nat.add_sub_of_le hs_le] using h1

/-- Vieta identity: if `w * A_poly.map φ - u * B_poly.map φ = C (w * a24 - u * b24) * ∏ r, (X - C (roots r))`
    over ANY commutative `ℂ`-algebra `R`, then evaluating `homVieta D q` at `(u, w)` equals
    `(w * a24 - u * b24)^D * aeval roots (esymmAlgHom _ _ _ q).val`. -/
lemma aeval_homVieta {R : Type*} [CommRing R] [Algebra ℂ R]
    {D : ℕ} {q : MvPolynomial (Fin 24) ℂ} (hq : q.totalDegree ≤ D)
    (u w : R) (roots : Fin 24 → R)
    (hfac : Polynomial.C w * A_poly.map (algebraMap ℂ R) -
            Polynomial.C u * B_poly.map (algebraMap ℂ R) =
            Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
            ∏ r : Fin 24, (X - Polynomial.C (roots r))) :
    MvPolynomial.aeval ![u, w] (homVieta D q) =
      (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ D *
      MvPolynomial.aeval roots (MvPolynomial.esymmAlgHom (Fin 24) ℂ 24 q).val := by
  let ℓ : R := w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24
  have hL_ev : MvPolynomial.aeval ![u, w] L_uv = ℓ := by
    simp [L_uv, ℓ, mul_comm]
  have hv_ev : ∀ i : Fin 24,
      MvPolynomial.aeval ![u, w] (v_uv i) =
        ℓ * MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1)) := by
    intro i
    have hcoeff := congr_arg (Polynomial.coeff · (24 - (i.val + 1))) hfac
    have hlhs : (Polynomial.C w * A_poly.map (algebraMap ℂ R) -
        Polynomial.C u * B_poly.map (algebraMap ℂ R)).coeff (24 - (i.val + 1)) =
        w * algebraMap ℂ R (A_poly.coeff (24 - (i.val + 1))) -
        u * algebraMap ℂ R (B_poly.coeff (24 - (i.val + 1))) := by
      simp [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have hms : ((Finset.univ : Finset (Fin 24)).val.map roots).card = 24 := by simp
    have hprod_coeff : (∏ r : Fin 24, (X - Polynomial.C (roots r))).coeff (24 - (i.val + 1)) =
        (-1 : R) ^ (i.val + 1) * (((Finset.univ : Finset (Fin 24)).val.map roots).esymm (i.val + 1)) := by
      rw [show (∏ r : Fin 24, (X - Polynomial.C (roots r))) =
        (((Finset.univ : Finset (Fin 24)).val.map roots).map (fun a => X - Polynomial.C a)).prod by
          simp [Finset.prod_eq_multiset_prod]]
      have := Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin 24)).val.map roots)
        (k := 24 - (i.val + 1)) (by omega)
      rw [hms] at this
      rwa [show 24 - (24 - (i.val + 1)) = i.val + 1 by omega] at this
    have hrhs : (Polynomial.C ℓ * ∏ r : Fin 24, (X - Polynomial.C (roots r))).coeff (24 - (i.val + 1)) =
        ℓ * ((-1 : R) ^ (i.val + 1) * MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1))) := by
      rw [Polynomial.coeff_C_mul, hprod_coeff, MvPolynomial.aeval_esymm_eq_multiset_esymm]
    rw [hlhs, hrhs] at hcoeff
    simp only [v_uv, map_mul, map_sub, map_pow, map_neg, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show algebraMap ℂ R (A_poly.coeff (24 - (i.val + 1))) * w -
      algebraMap ℂ R (B_poly.coeff (24 - (i.val + 1))) * u =
      w * algebraMap ℂ R (A_poly.coeff (24 - (i.val + 1))) -
      u * algebraMap ℂ R (B_poly.coeff (24 - (i.val + 1))) by ring, hcoeff]
    have hsign : (-1 : R) ^ (i.val + 1) * (-1 : R) ^ (i.val + 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (ℓ * MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1))) * hsign
  unfold homVieta
  rw [MvPolynomial.esymmAlgHom_apply, map_sum]
  conv_rhs => rw [q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le : s.sum (fun _ e => e) ≤ D :=
    le_trans (Finset.le_sup (f := fun s => s.sum fun _ e => e) hs) hq
  rw [map_mul, map_mul, map_prod, map_pow, hL_ev, MvPolynomial.aeval_C]
  simp_rw [map_pow, hv_ev, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_eq : (∑ i : Fin 24, s i) = s.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum_eq, MvPolynomial.aeval_monomial]
  have hpow : ℓ ^ s.sum (fun _ e => e) * ℓ ^ (D - s.sum (fun _ e => e)) = ℓ ^ D := by
    rw [← pow_add, Nat.add_sub_of_le hs_le]
  rw [show (∏ i : Fin 24, MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1)) ^ s i) =
      s.prod (fun i e => MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1)) ^ e) by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]]
  calc algebraMap ℂ R (q.coeff s) *
        (ℓ ^ s.sum (fun _ e => e) *
          s.prod (fun i e => MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1)) ^ e)) *
        ℓ ^ (D - s.sum (fun _ e => e))
      = (ℓ ^ s.sum (fun _ e => e) * ℓ ^ (D - s.sum (fun _ e => e))) *
        (algebraMap ℂ R (q.coeff s) *
          s.prod (fun i e => MvPolynomial.aeval roots (MvPolynomial.esymm (Fin 24) ℂ (i.val + 1)) ^ e)) := by ring
    _ = ℓ ^ D * (MvPolynomial.aeval roots)
          ((MvPolynomial.aeval fun i : Fin 24 => MvPolynomial.esymm (Fin 24) ℂ (i.val + 1))
            ((MvPolynomial.monomial s) (q.coeff s))) := by
        rw [hpow, MvPolynomial.aeval_monomial, map_mul, AlgHom.commutes]
        refine congr_arg (ℓ ^ D * ·) (congr_arg (algebraMap ℂ R (q.coeff s) * ·) ?_)
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        exact Finset.prod_congr rfl fun i _ => (map_pow (MvPolynomial.aeval roots) _ _).symm
    _ = (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ D *
          (MvPolynomial.aeval roots)
            ((algebraMap ℂ (MvPolynomial (Fin 24) ℂ)) (q.coeff s) *
              s.prod fun i k => MvPolynomial.esymm (Fin 24) ℂ (i.val + 1) ^ k) := by
        rw [MvPolynomial.aeval_monomial]

/-- Double-product constant for `B_poly`. -/
noncomputable def C0_res : ℂ :=
  b24 ^ 24 * ∏ idx : Fin 8, (A_poly.eval (faceRoot idx)) ^ 3

/-- Double-product constant for `A_poly`. -/
noncomputable def C1_res : ℂ :=
  a24 ^ 24 * ∏ idx : Fin 6, (B_poly.eval (pauliRoot idx)) ^ 4

lemma C0_res_ne_zero : C0_res ≠ 0 :=
  mul_ne_zero (pow_ne_zero 24 b24_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun idx _ => pow_ne_zero 3 (A_poly_eval_faceRoot_ne_zero idx))

lemma C1_res_ne_zero : C1_res ≠ 0 :=
  mul_ne_zero (pow_ne_zero 24 a24_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun idx _ => pow_ne_zero 4 (B_poly_eval_pauliRoot_ne_zero idx))

lemma double_prod_B {R : Type*} [CommRing R] [Algebra ℂ R]
    (u w : R) (roots : Fin 24 → R)
    (hfac : Polynomial.C w * A_poly.map (algebraMap ℂ R) -
            Polynomial.C u * B_poly.map (algebraMap ℂ R) =
            Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
            ∏ r : Fin 24, (X - Polynomial.C (roots r))) :
    (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ 24 *
      (∏ r : Fin 24, B_poly.eval₂ (algebraMap ℂ R) (roots r)) =
    algebraMap ℂ R C0_res * w ^ 24 := by
  let ℓ : R := w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24
  have hB_ev : ∀ x : R, B_poly.eval₂ (algebraMap ℂ R) x =
      algebraMap ℂ R b24 * ∏ idx : Fin 8, (x - algebraMap ℂ R (faceRoot idx)) ^ 3 := fun x => by
    rw [B_poly_factored, eval₂_mul, eval₂_C, eval₂_finsetProd]
    congr 1; refine Finset.prod_congr rfl fun idx _ => by
      simp [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
  have hev_fac : ∀ idx : Fin 8,
      ℓ * ∏ r : Fin 24, (algebraMap ℂ R (faceRoot idx) - roots r) =
      w * algebraMap ℂ R (A_poly.eval (faceRoot idx)) := fun idx => by
    have h1 := congr_arg (Polynomial.eval (algebraMap ℂ R (faceRoot idx))) hfac
    have hB0 : (B_poly.map (algebraMap ℂ R)).eval (algebraMap ℂ R (faceRoot idx)) = 0 := by
      rw [eval_map, eval₂_hom, B_poly_factored, eval_mul, eval_C, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ idx) (by simp), mul_zero, map_zero]
    have hA_eq : (A_poly.map (algebraMap ℂ R)).eval (algebraMap ℂ R (faceRoot idx)) =
        algebraMap ℂ R (A_poly.eval (faceRoot idx)) := by
      rw [eval_map, eval₂_hom]
    simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_X, hB0, hA_eq, mul_zero, sub_zero] at h1
    exact h1.symm
  calc ℓ ^ 24 * ∏ r : Fin 24, B_poly.eval₂ (algebraMap ℂ R) (roots r)
      = ℓ ^ 24 * (algebraMap ℂ R b24 ^ 24 *
          ∏ r : Fin 24, ∏ idx : Fin 8, (roots r - algebraMap ℂ R (faceRoot idx)) ^ 3) := by
        congr 1; simp_rw [hB_ev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = algebraMap ℂ R b24 ^ 24 *
          ∏ idx : Fin 8, (ℓ * ∏ r : Fin 24, (algebraMap ℂ R (faceRoot idx) - roots r)) ^ 3 := by
        rw [Finset.prod_comm]
        have hswap : ∀ idx : Fin 8,
            (∏ r : Fin 24, (roots r - algebraMap ℂ R (faceRoot idx)) ^ 3) =
            (∏ r : Fin 24, (algebraMap ℂ R (faceRoot idx) - roots r)) ^ 3 := fun idx => by
          rw [Finset.prod_pow]
          have hneg : (∏ r : Fin 24, (roots r - algebraMap ℂ R (faceRoot idx))) =
              ∏ r : Fin 24, (algebraMap ℂ R (faceRoot idx) - roots r) := by
            have := Finset.prod_neg (s := Finset.univ) (f := fun r : Fin 24 => algebraMap ℂ R (faceRoot idx) - roots r)
            simpa [neg_sub, show (-1 : R) ^ 24 = 1 by norm_num] using this
          rw [hneg]
        simp_rw [hswap, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum : (∑ _idx : Fin 8, (3 : ℕ)) = 24 := by simp
        rw [hsum]; ring
    _ = algebraMap ℂ R b24 ^ 24 *
          ∏ idx : Fin 8, (w * algebraMap ℂ R (A_poly.eval (faceRoot idx))) ^ 3 := by
        congr 1; refine Finset.prod_congr rfl fun idx _ => by rw [hev_fac idx]
    _ = algebraMap ℂ R C0_res * w ^ 24 := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum : (∑ _idx : Fin 8, (3 : ℕ)) = 24 := by simp
        rw [hsum]; simp only [C0_res, map_mul, map_pow, map_prod]; ring

lemma double_prod_A {R : Type*} [CommRing R] [Algebra ℂ R]
    (u w : R) (roots : Fin 24 → R)
    (hfac : Polynomial.C w * A_poly.map (algebraMap ℂ R) -
            Polynomial.C u * B_poly.map (algebraMap ℂ R) =
            Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
            ∏ r : Fin 24, (X - Polynomial.C (roots r))) :
    (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ 24 *
      (∏ r : Fin 24, A_poly.eval₂ (algebraMap ℂ R) (roots r)) =
    algebraMap ℂ R C1_res * u ^ 24 := by
  let ℓ : R := w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24
  have hA_ev : ∀ x : R, A_poly.eval₂ (algebraMap ℂ R) x =
      algebraMap ℂ R a24 * ∏ idx : Fin 6, (x - algebraMap ℂ R (pauliRoot idx)) ^ 4 := fun x => by
    rw [A_poly_factored, eval₂_mul, eval₂_C, eval₂_finsetProd]
    congr 1; refine Finset.prod_congr rfl fun idx _ => by
      simp [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
  have hev_fac : ∀ idx : Fin 6,
      ℓ * ∏ r : Fin 24, (algebraMap ℂ R (pauliRoot idx) - roots r) =
      -(u * algebraMap ℂ R (B_poly.eval (pauliRoot idx))) := fun idx => by
    have h1 := congr_arg (Polynomial.eval (algebraMap ℂ R (pauliRoot idx))) hfac
    have hA0 : (A_poly.map (algebraMap ℂ R)).eval (algebraMap ℂ R (pauliRoot idx)) = 0 := by
      rw [eval_map, eval₂_hom, A_poly_factored, eval_mul, eval_C, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ idx) (by simp), mul_zero, map_zero]
    have hB_eq : (B_poly.map (algebraMap ℂ R)).eval (algebraMap ℂ R (pauliRoot idx)) =
        algebraMap ℂ R (B_poly.eval (pauliRoot idx)) := by
      rw [eval_map, eval₂_hom]
    simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_X, hA0, hB_eq, mul_zero, zero_sub] at h1
    exact h1.symm
  calc ℓ ^ 24 * ∏ r : Fin 24, A_poly.eval₂ (algebraMap ℂ R) (roots r)
      = ℓ ^ 24 * (algebraMap ℂ R a24 ^ 24 *
          ∏ r : Fin 24, ∏ idx : Fin 6, (roots r - algebraMap ℂ R (pauliRoot idx)) ^ 4) := by
        congr 1; simp_rw [hA_ev, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = algebraMap ℂ R a24 ^ 24 *
          ∏ idx : Fin 6, (ℓ * ∏ r : Fin 24, (algebraMap ℂ R (pauliRoot idx) - roots r)) ^ 4 := by
        rw [Finset.prod_comm]
        have hswap : ∀ idx : Fin 6,
            (∏ r : Fin 24, (roots r - algebraMap ℂ R (pauliRoot idx)) ^ 4) =
            (∏ r : Fin 24, (algebraMap ℂ R (pauliRoot idx) - roots r)) ^ 4 := fun idx => by
          rw [Finset.prod_pow]
          have hneg : (∏ r : Fin 24, (roots r - algebraMap ℂ R (pauliRoot idx))) =
              ∏ r : Fin 24, (algebraMap ℂ R (pauliRoot idx) - roots r) := by
            have := Finset.prod_neg (s := Finset.univ) (f := fun r : Fin 24 => algebraMap ℂ R (pauliRoot idx) - roots r)
            simpa [neg_sub, show (-1 : R) ^ 24 = 1 by norm_num] using this
          rw [hneg]
        simp_rw [hswap, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum : (∑ _idx : Fin 6, (4 : ℕ)) = 24 := by simp
        rw [hsum]; ring
    _ = algebraMap ℂ R a24 ^ 24 *
          ∏ idx : Fin 6, (-(u * algebraMap ℂ R (B_poly.eval (pauliRoot idx)))) ^ 4 := by
        congr 1; refine Finset.prod_congr rfl fun idx _ => by rw [hev_fac idx]
    _ = algebraMap ℂ R C1_res * u ^ 24 := by
        have h4neg : ∀ z : R, (-z) ^ 4 = z ^ 4 := fun z => by rw [neg_pow]; norm_num
        simp_rw [h4neg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum : (∑ _idx : Fin 6, (4 : ℕ)) = 24 := by simp
        rw [hsum]; simp only [C1_res, map_mul, map_pow, map_prod]; ring

private lemma mv2_term_eq_monomial (c : ℂ) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]

/-- Helper: every homogeneous polynomial in `MvPolynomial (Fin 2) ℂ` of degree `D`
    equals `∑ d ∈ range (D+1), C c_d * X 0^d * X 1^(D - d)`. -/
private lemma mv2_homogeneous_expand {D : ℕ} (P : MvPolynomial (Fin 2) ℂ) (hP : P.IsHomogeneous D) :
    P = ∑ d ∈ Finset.range (D + 1),
      MvPolynomial.C (P.coeff (Finsupp.single 0 d + Finsupp.single 1 (D - d))) *
      MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ (D - d) := by
  ext s
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s.sum (fun _ e => e) = D
  · have hsum2 : s 0 + s 1 = D := by
      have := Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
      rw [Fin.sum_univ_two] at this; linarith
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (D - s 0) := by
      ext i; fin_cases i <;> simp <;> omega
    rw [Finset.sum_eq_single (s 0)]
    · rw [mv2_term_eq_monomial, ← hs_eq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro d _ hne
      rw [mv2_term_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq; apply hne
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq
      simp at this
      exact this
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · have hc0 : P.coeff s = 0 := by
      by_contra hne
      exact hs (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP hne)
    rw [hc0]; symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mv2_term_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq; apply hs
    rw [← heq, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; simp; omega

/-- Main Lemma `lem:trace` (algebraic version):
    For any `k : ℕ` and any `g : Polynomial ℂ` with `g.natDegree ≤ 24 * k`,
    there exists a homogeneous polynomial `T : MvPolynomial (Fin 2) ℂ` of degree `k`
    such that for ANY commutative `ℂ`-algebra `R`, ANY `u, w : R`, and ANY `roots : Fin 24 → R`
    with `w * A_poly - u * B_poly = (w * a24 - u * b24) * ∏ r, (X - roots r)`:
    - If `w`, `ℓ = w * a24 - u * b24`, and all `B_poly(roots r)` are units (given via inverses `invB`),
      then `T(u, w) = w^k * ∑ r, g(roots r) * (invB r)^k`.
    - If `u`, `ℓ`, and all `A_poly(roots r)` are units (given via inverses `invA`),
      then `T(u, w) = u^k * ∑ r, g(roots r) * (invA r)^k`. -/
theorem trace_poly_exists (k : ℕ) (g : Polynomial ℂ) (hg : g.natDegree ≤ 24 * k) :
    ∃ T : MvPolynomial (Fin 2) ℂ,
      T.IsHomogeneous k ∧
      ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u w : R) (roots : Fin 24 → R),
        Polynomial.C w * A_poly.map (algebraMap ℂ R) -
          Polynomial.C u * B_poly.map (algebraMap ℂ R) =
          Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
          ∏ r : Fin 24, (X - Polynomial.C (roots r)) →
        (∀ (invB : Fin 24 → R),
          (∀ r, B_poly.eval₂ (algebraMap ℂ R) (roots r) * invB r = 1) →
          IsUnit w → IsUnit (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) →
          MvPolynomial.aeval ![u, w] T =
            w ^ k * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invB r) ^ k) ∧
        (∀ (invA : Fin 24 → R),
          (∀ r, A_poly.eval₂ (algebraMap ℂ R) (roots r) * invA r = 1) →
          IsUnit u → IsUnit (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) →
          MvPolynomial.aeval ![u, w] T =
            u ^ k * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invA r) ^ k) := by
  let F_B : MvPolynomial (Fin 24) ℂ :=
    ∑ r : Fin 24, g.eval₂ MvPolynomial.C (MvPolynomial.X r) *
      (∏ s ∈ Finset.univ.erase r, B_poly.eval₂ MvPolynomial.C (MvPolynomial.X s)) ^ k
  let F_A : MvPolynomial (Fin 24) ℂ :=
    ∑ r : Fin 24, g.eval₂ MvPolynomial.C (MvPolynomial.X r) *
      (∏ s ∈ Finset.univ.erase r, A_poly.eval₂ MvPolynomial.C (MvPolynomial.X s)) ^ k
  have hFB_sym : F_B.IsSymmetric := fun σ => by
    unfold F_B; rw [map_sum]
    refine Fintype.sum_equiv σ _ _ fun r => ?_
    rw [map_mul, map_pow, map_prod]
    have hg_r : MvPolynomial.rename σ (g.eval₂ MvPolynomial.C (MvPolynomial.X r)) =
        g.eval₂ MvPolynomial.C (MvPolynomial.X (σ r)) := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hg_r]; congr 2
    refine Finset.prod_bij (fun s _ => σ s)
      (fun s hs => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hs).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun t ht => ⟨σ.symm t, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp ht).1 (by rw [← h]; simp), Finset.mem_univ _⟩, by simp⟩)
      (fun s _ => by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp)
  have hFA_sym : F_A.IsSymmetric := fun σ => by
    unfold F_A; rw [map_sum]
    refine Fintype.sum_equiv σ _ _ fun r => ?_
    rw [map_mul, map_pow, map_prod]
    have hg_r : MvPolynomial.rename σ (g.eval₂ MvPolynomial.C (MvPolynomial.X r)) =
        g.eval₂ MvPolynomial.C (MvPolynomial.X (σ r)) := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hg_r]; congr 2
    refine Finset.prod_bij (fun s _ => σ s)
      (fun s hs => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hs).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun t ht => ⟨σ.symm t, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp ht).1 (by rw [← h]; simp), Finset.mem_univ _⟩, by simp⟩)
      (fun s _ => by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp)
  have hdeg0_prod : ∀ (Q : Polynomial ℂ) (dQ : ℕ) (hdQ : Q.natDegree ≤ dQ) (r : Fin 24),
      ∀ t ∈ ((∏ s ∈ Finset.univ.erase r, Q.eval₂ MvPolynomial.C (MvPolynomial.X s)) ^ k).support,
        t 0 ≤ if r = 0 then 0 else dQ * k := by
    intro Q dQ hdQ r
    have hprod : ∀ t ∈ (∏ s ∈ Finset.univ.erase r, Q.eval₂ MvPolynomial.C (MvPolynomial.X s)).support,
        t 0 ≤ if r = 0 then 0 else dQ := by
      have haux : ∀ (S : Finset (Fin 24)),
          ∀ t ∈ (∏ s ∈ S, Q.eval₂ MvPolynomial.C (MvPolynomial.X s)).support,
            t 0 ≤ if (0 : Fin 24) ∈ S then dQ else 0 := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty =>
          intro t ht; have : t = 0 := by
            by_contra hne; have := MvPolynomial.mem_support_iff.mp ht
            simp [MvPolynomial.coeff_one, Ne.symm hne] at this
          subst this; simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          intro t ht
          have h1 : t 0 ≤ (if a = 0 then Q.natDegree else 0) + if (0 : Fin 24) ∈ S then dQ else 0 :=
            mv_deg0_le_mul (by omega : 1 ≤ 24)
              (mv_deg0_le_eval₂_poly (by omega) Q a) ih t ht
          by_cases ha0 : a = 0
          · rw [ha0] at ha h1 ⊢
            simp only [Finset.mem_insert_self, ↓reduceIte, ha] at h1 ⊢; omega
          · by_cases hmem : (0 : Fin 24) ∈ S
            · simp only [Finset.mem_insert, ha0, hmem, or_true, ↓reduceIte] at h1 ⊢; omega
            · simp only [Finset.mem_insert, ha0, hmem, ↓reduceIte] at h1 ⊢; omega
      intro t ht
      have h1 := haux (Finset.univ.erase r) t ht
      by_cases hr : r = 0
      · rw [hr] at h1 ⊢
        simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h1 ⊢
        exact h1
      · have hmem : (0 : Fin 24) ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ _⟩
        simp only [hr, hmem, ↓reduceIte] at h1 ⊢; exact h1
    have hpow : ∀ (m : ℕ) (p : MvPolynomial (Fin 24) ℂ) (d : ℕ),
        (∀ t ∈ p.support, t 0 ≤ d) →
        ∀ t ∈ (p ^ m).support, t 0 ≤ d * m := by
      intro m p d hp; induction m with
      | zero =>
        intro t ht; have : t = 0 := by
          by_contra hne; have := MvPolynomial.mem_support_iff.mp ht
          simp [MvPolynomial.coeff_one, Ne.symm hne] at this
        subst this; simp
      | succ m ih =>
        rw [pow_succ]; intro t ht
        have hmul := mv_deg0_le_mul (by omega : 1 ≤ 24) ih hp t ht
        change t 0 ≤ d * m + d at hmul; linarith
    have := hpow k _ _ hprod
    split_ifs at this ⊢ <;> simpa using this
  have hFB_deg : ∀ t ∈ F_B.support, t ⟨0, by omega⟩ ≤ 24 * k := by
    refine mv_deg0_le_sum (by omega) _ _ fun r _ t ht => ?_
    have h1 : t 0 ≤ (if r = 0 then g.natDegree else 0) + (if r = 0 then 0 else 24 * k) :=
      mv_deg0_le_mul (by omega : 1 ≤ 24)
        (mv_deg0_le_eval₂_poly (by omega) g r)
        (hdeg0_prod B_poly 24 (le_of_eq B_poly_natDegree) r) t ht
    change t 0 ≤ 24 * k
    by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte] at h1 <;> omega
  have hFA_deg : ∀ t ∈ F_A.support, t ⟨0, by omega⟩ ≤ 24 * k := by
    refine mv_deg0_le_sum (by omega) _ _ fun r _ t ht => ?_
    have h1 : t 0 ≤ (if r = 0 then g.natDegree else 0) + (if r = 0 then 0 else 24 * k) :=
      mv_deg0_le_mul (by omega : 1 ≤ 24)
        (mv_deg0_le_eval₂_poly (by omega) g r)
        (hdeg0_prod A_poly 24 (le_of_eq A_poly_natDegree) r) t ht
    change t 0 ≤ 24 * k
    by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte] at h1 <;> omega
  let qB := (MvPolynomial.esymmAlgEquiv (Fin 24) ℂ (Fintype.card_fin 24)).symm ⟨F_B, hFB_sym⟩
  let qA := (MvPolynomial.esymmAlgEquiv (Fin 24) ℂ (Fintype.card_fin 24)).symm ⟨F_A, hFA_sym⟩
  have hqB_deg : qB.totalDegree ≤ 24 * k := esymm_preimage_totalDegree_le (by omega) F_B hFB_sym hFB_deg
  have hqA_deg : qA.totalDegree ≤ 24 * k := esymm_preimage_totalDegree_le (by omega) F_A hFA_sym hFA_deg
  let N : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (C0_res⁻¹ ^ k) * homVieta (24 * k) qB
  let M : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (C1_res⁻¹ ^ k) * homVieta (24 * k) qA
  have hN_hom : N.IsHomogeneous (24 * k) := by
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (homVieta_isHomogeneous hqB_deg)
  have hM_hom : M.IsHomogeneous (24 * k) := by
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (homVieta_isHomogeneous hqA_deg)
  -- Helper: evaluate `F_B` and `F_A` at `roots` when `B(roots r)` / `A(roots r)` are inverted.
  have hFB_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u w : R) (roots : Fin 24 → R)
      (invB : Fin 24 → R),
      Polynomial.C w * A_poly.map (algebraMap ℂ R) - Polynomial.C u * B_poly.map (algebraMap ℂ R) =
        Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) →
      (∀ r, B_poly.eval₂ (algebraMap ℂ R) (roots r) * invB r = 1) →
      MvPolynomial.aeval ![u, w] N =
        w ^ (24 * k) * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invB r) ^ k := by
    intro R _ _ u w roots invB hfac hinvB
    have h1 := aeval_homVieta hqB_deg u w roots hfac
    have hsym_eq : (MvPolynomial.esymmAlgHom (Fin 24) ℂ 24 qB).val = F_B :=
      congr_arg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin 24) ℂ (Fintype.card_fin 24)).apply_symm_apply ⟨F_B, hFB_sym⟩)
    rw [hsym_eq] at h1
    have hFB_ev : MvPolynomial.aeval roots F_B =
        (∏ r : Fin 24, B_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k *
        ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invB r) ^ k := by
      unfold F_B; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, map_prod]
      have hgr : MvPolynomial.aeval roots (g.eval₂ MvPolynomial.C (MvPolynomial.X r)) =
          g.eval₂ (algebraMap ℂ R) (roots r) := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      have hBr : ∀ s : Fin 24, MvPolynomial.aeval roots (B_poly.eval₂ MvPolynomial.C (MvPolynomial.X s)) =
          B_poly.eval₂ (algebraMap ℂ R) (roots s) := fun s => by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hgr]; simp_rw [hBr]
      have hsplit : (∏ s : Fin 24, B_poly.eval₂ (algebraMap ℂ R) (roots s)) =
          B_poly.eval₂ (algebraMap ℂ R) (roots r) *
          ∏ s ∈ Finset.univ.erase r, B_poly.eval₂ (algebraMap ℂ R) (roots s) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
      rw [hsplit, mul_pow]
      have hcancel : B_poly.eval₂ (algebraMap ℂ R) (roots r) ^ k * invB r ^ k = 1 := by
        rw [← mul_pow, hinvB r, one_pow]
      calc g.eval₂ (algebraMap ℂ R) (roots r) *
            (∏ s ∈ Finset.univ.erase r, B_poly.eval₂ (algebraMap ℂ R) (roots s)) ^ k
          = (B_poly.eval₂ (algebraMap ℂ R) (roots r) ^ k * invB r ^ k) *
            (g.eval₂ (algebraMap ℂ R) (roots r) *
              (∏ s ∈ Finset.univ.erase r, B_poly.eval₂ (algebraMap ℂ R) (roots s)) ^ k) := by
              rw [hcancel, one_mul]
        _ = _ := by ring
    have hdp := congr_arg (· ^ k) (double_prod_B u w roots hfac)
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hdp
    simp only [N, map_mul, MvPolynomial.aeval_C, h1, hFB_ev]
    rw [show algebraMap ℂ R (C0_res⁻¹ ^ k) * ((w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ (24 * k) *
          ((∏ r, B_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k *
            ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invB r ^ k)) =
        algebraMap ℂ R (C0_res⁻¹ ^ k) * ((w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ (24 * k) *
          (∏ r, B_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k) *
          ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invB r ^ k by ring, hdp]
    have hC0c : algebraMap ℂ R (C0_res⁻¹ ^ k) * algebraMap ℂ R C0_res ^ k = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ C0_res_ne_zero, one_pow, map_one]
    linear_combination (w ^ (24 * k) * ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invB r ^ k) * hC0c
  have hFA_eval : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u w : R) (roots : Fin 24 → R)
      (invA : Fin 24 → R),
      Polynomial.C w * A_poly.map (algebraMap ℂ R) - Polynomial.C u * B_poly.map (algebraMap ℂ R) =
        Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) →
      (∀ r, A_poly.eval₂ (algebraMap ℂ R) (roots r) * invA r = 1) →
      MvPolynomial.aeval ![u, w] M =
        u ^ (24 * k) * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invA r) ^ k := by
    intro R _ _ u w roots invA hfac hinvA
    have h1 := aeval_homVieta hqA_deg u w roots hfac
    have hsym_eq : (MvPolynomial.esymmAlgHom (Fin 24) ℂ 24 qA).val = F_A :=
      congr_arg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin 24) ℂ (Fintype.card_fin 24)).apply_symm_apply ⟨F_A, hFA_sym⟩)
    rw [hsym_eq] at h1
    have hFA_ev : MvPolynomial.aeval roots F_A =
        (∏ r : Fin 24, A_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k *
        ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invA r) ^ k := by
      unfold F_A; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, map_prod]
      have hgr : MvPolynomial.aeval roots (g.eval₂ MvPolynomial.C (MvPolynomial.X r)) =
          g.eval₂ (algebraMap ℂ R) (roots r) := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      have hAr : ∀ s : Fin 24, MvPolynomial.aeval roots (A_poly.eval₂ MvPolynomial.C (MvPolynomial.X s)) =
          A_poly.eval₂ (algebraMap ℂ R) (roots s) := fun s => by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hgr]; simp_rw [hAr]
      have hsplit : (∏ s : Fin 24, A_poly.eval₂ (algebraMap ℂ R) (roots s)) =
          A_poly.eval₂ (algebraMap ℂ R) (roots r) *
          ∏ s ∈ Finset.univ.erase r, A_poly.eval₂ (algebraMap ℂ R) (roots s) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
      rw [hsplit, mul_pow]
      have hcancel : A_poly.eval₂ (algebraMap ℂ R) (roots r) ^ k * invA r ^ k = 1 := by
        rw [← mul_pow, hinvA r, one_pow]
      calc g.eval₂ (algebraMap ℂ R) (roots r) *
            (∏ s ∈ Finset.univ.erase r, A_poly.eval₂ (algebraMap ℂ R) (roots s)) ^ k
          = (A_poly.eval₂ (algebraMap ℂ R) (roots r) ^ k * invA r ^ k) *
            (g.eval₂ (algebraMap ℂ R) (roots r) *
              (∏ s ∈ Finset.univ.erase r, A_poly.eval₂ (algebraMap ℂ R) (roots s)) ^ k) := by
              rw [hcancel, one_mul]
        _ = _ := by ring
    have hdp := congr_arg (· ^ k) (double_prod_A u w roots hfac)
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hdp
    simp only [M, map_mul, MvPolynomial.aeval_C, h1, hFA_ev]
    rw [show algebraMap ℂ R (C1_res⁻¹ ^ k) * ((w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ (24 * k) *
          ((∏ r, A_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k *
            ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invA r ^ k)) =
        algebraMap ℂ R (C1_res⁻¹ ^ k) * ((w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) ^ (24 * k) *
          (∏ r, A_poly.eval₂ (algebraMap ℂ R) (roots r)) ^ k) *
          ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invA r ^ k by ring, hdp]
    have hC1c : algebraMap ℂ R (C1_res⁻¹ ^ k) * algebraMap ℂ R C1_res ^ k = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ C1_res_ne_zero, one_pow, map_one]
    linear_combination (u ^ (24 * k) * ∑ r, g.eval₂ (algebraMap ℂ R) (roots r) * invA r ^ k) * hC1c
  -- Deduce `X 0 ^ (23 * k) * N = X 1 ^ (23 * k) * M` by evaluating at `(u, 1)` for infinitely many `u ∈ ℂ`!
  let cN (d : ℕ) : ℂ := N.coeff (Finsupp.single 0 d + Finsupp.single 1 (24 * k - d))
  let cM (d : ℕ) : ℂ := M.coeff (Finsupp.single 0 d + Finsupp.single 1 (24 * k - d))
  have hN_exp := mv2_homogeneous_expand N hN_hom
  have hM_exp := mv2_homogeneous_expand M hM_hom
  have hrel_eval : ∀ u : ℂ, u ≠ 0 → a24 - u * b24 ≠ 0 →
      u ^ (23 * k) * MvPolynomial.aeval ![u, 1] N = MvPolynomial.aeval ![u, 1] M := by
    intro u hu hℓ
    let H : Polynomial ℂ := Polynomial.C 1 * A_poly - Polynomial.C u * B_poly
    have hH_coeff24 : H.coeff 24 = a24 - u * b24 := by
      simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hA : A_poly.coeff 24 = a24 := by
        rw [← A_poly_natDegree, ← Polynomial.leadingCoeff, A_poly_leadingCoeff]
      have hB : B_poly.coeff 24 = b24 := by
        rw [← B_poly_natDegree, ← Polynomial.leadingCoeff, B_poly_leadingCoeff]
      rw [hA, hB, one_mul]
    have hH_deg : H.natDegree = 24 := by
      have hle : H.natDegree ≤ 24 := (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq A_poly_natDegree))
        ((Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq B_poly_natDegree)))
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hH_coeff24]; exact hℓ))
    have hH_lc : H.leadingCoeff = a24 - u * b24 := by
      rw [Polynomial.leadingCoeff, hH_deg, hH_coeff24]
    have hsplits : H.Splits := IsAlgClosed.splits H
    have hcard : H.roots.card = 24 := by
      rw [← hH_deg]; exact hsplits.natDegree_eq_card_roots.symm
    let eR : Fin 24 ≃ Fin H.roots.toList.length := finCongr (by rw [Multiset.length_toList, hcard])
    let roots : Fin 24 → ℂ := fun r => H.roots.toList.get (eR r)
    have hfac : Polynomial.C (1 : ℂ) * A_poly.map (algebraMap ℂ ℂ) -
        Polynomial.C u * B_poly.map (algebraMap ℂ ℂ) =
        Polynomial.C (1 * algebraMap ℂ ℂ a24 - u * algebraMap ℂ ℂ b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
      have hp := hsplits.eq_prod_roots
      rw [show Polynomial.C (1 : ℂ) * A_poly.map (algebraMap ℂ ℂ) -
            Polynomial.C u * B_poly.map (algebraMap ℂ ℂ) = H by simp [H]]
      rw [hp, hH_lc]
      simp only [one_mul, show algebraMap ℂ ℂ = RingHom.id ℂ from rfl]
      congr 1
      have hlist : (H.roots.map fun a => X - Polynomial.C a).prod =
          ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
        rw [← Multiset.coe_toList H.roots, Multiset.map_coe, Multiset.prod_coe]
        rw [show H.roots.toList.map (fun a => X - Polynomial.C a) =
            List.ofFn (fun j : Fin H.roots.toList.length => X - Polynomial.C (H.roots.toList.get j)) by
          apply List.ext_getElem <;> simp]
        rw [List.prod_ofFn]
        exact (Fintype.prod_equiv eR _ _ (fun _ => rfl)).symm
      exact hlist
    have hroot_eq : ∀ r : Fin 24, A_poly.eval (roots r) = u * B_poly.eval (roots r) := fun r => by
      have hr : H.eval (roots r) = 0 := by
        have hmem := congr_arg (Polynomial.eval (roots r)) hfac
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hmem
        have h0 : ∏ s : Fin 24, (roots r - roots s) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
        rw [h0, mul_zero] at hmem
        simpa [H] using hmem
      simp only [H, eval_sub, eval_mul, eval_C, one_mul] at hr
      linear_combination hr
    have hBne : ∀ r : Fin 24, B_poly.eval (roots r) ≠ 0 := fun r hB0 => by
      have hA0 : A_poly.eval (roots r) = 0 := by rw [hroot_eq r, hB0, mul_zero]
      exact (AB_no_common_root (roots r)).elim (· hA0) (· hB0)
    have hAne : ∀ r : Fin 24, A_poly.eval (roots r) ≠ 0 := fun r hA0 => by
      rw [hroot_eq r] at hA0
      exact hBne r ((mul_eq_zero.mp hA0).resolve_left hu)
    have hNB := hFB_eval (R := ℂ) u 1 roots (fun r => (B_poly.eval (roots r))⁻¹) hfac
      (fun r => by rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, Polynomial.eval₂_id]; exact mul_inv_cancel₀ (hBne r))
    have hMA := hFA_eval (R := ℂ) u 1 roots (fun r => (A_poly.eval (roots r))⁻¹) hfac
      (fun r => by rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, Polynomial.eval₂_id]; exact mul_inv_cancel₀ (hAne r))
    rw [hNB, hMA, one_pow, one_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinv : (A_poly.eval (roots r))⁻¹ = u⁻¹ * (B_poly.eval (roots r))⁻¹ := by
      rw [hroot_eq r, mul_inv]
    rw [hinv, mul_pow, show u ^ (24 * k) = u ^ (23 * k) * u ^ k by rw [← pow_add]; congr 1; omega]
    have hcancel : u ^ k * (u⁻¹) ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
    calc u ^ (23 * k) * (g.eval (roots r) * (B_poly.eval (roots r))⁻¹ ^ k)
        = (u ^ k * (u⁻¹) ^ k) * (u ^ (23 * k) * (g.eval (roots r) * (B_poly.eval (roots r))⁻¹ ^ k)) := by
            rw [hcancel, one_mul]
      _ = u ^ (23 * k) * u ^ k * (g.eval (roots r) * ((u⁻¹) ^ k * (B_poly.eval (roots r))⁻¹ ^ k)) := by ring
  -- Convert to univariate polynomial identity `X^(23*k) * pN = pM`!
  let pN : Polynomial ℂ := ∑ d ∈ Finset.range (24 * k + 1), Polynomial.C (cN d) * X ^ d
  let pM : Polynomial ℂ := ∑ d ∈ Finset.range (24 * k + 1), Polynomial.C (cM d) * X ^ d
  have hpoly_eq : X ^ (23 * k) * pN = pM := by
    by_contra hne
    have hsub_ne : X ^ (23 * k) * pN - pM ≠ 0 := sub_ne_zero.mpr hne
    have hinf : ((Set.univ : Set ℂ) \ {0, a24 / b24}).Infinite :=
      Set.Infinite.sdiff Set.infinite_univ (Set.toFinite _)
    have hfin : {u : ℂ | (X ^ (23 * k) * pN - pM).eval u = 0}.Finite :=
      (X ^ (23 * k) * pN - pM).roots.toFinset.finite_toSet.subset fun u hu =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr hu)
    refine hinf (hfin.subset fun u hu => ?_)
    have hu0 : u ≠ 0 := fun h => hu.2 (by simp [h])
    have hℓ : a24 - u * b24 ≠ 0 := fun h => hu.2 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; right
      exact (eq_div_iff b24_ne_zero).mpr (by linear_combination -h))
    have he := hrel_eval u hu0 hℓ
    have heN : MvPolynomial.aeval ![u, 1] N = pN.eval u := by
      conv_lhs => rw [hN_exp]
      simp [pN, cN, Polynomial.eval_finsetSum]
    have heM : MvPolynomial.aeval ![u, 1] M = pM.eval u := by
      conv_lhs => rw [hM_exp]
      simp [pM, cM, Polynomial.eval_finsetSum]
    rw [heN, heM] at he
    simp [he]
  have hcN_zero : ∀ d, k < d → d ≤ 24 * k → cN d = 0 := fun d hd1 hd2 => by
    have h := congr_arg (Polynomial.coeff · (d + 23 * k)) hpoly_eq
    rw [Polynomial.coeff_X_pow_mul] at h
    simp only [pN, pM, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    have hl : ∑ x ∈ Finset.range (24 * k + 1), cN x * (if d = x then 1 else 0) = cN d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    have hr : ∑ x ∈ Finset.range (24 * k + 1), cM x * (if d + 23 * k = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have := Finset.mem_range.mp hx; simp [show d + 23 * k ≠ x by omega]
    rwa [hl, hr] at h
  have hcM_zero : ∀ d, d < 23 * k → cM d = 0 := fun d hd => by
    have h := congr_arg (Polynomial.coeff · d) hpoly_eq
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd)] at h
    simp only [pM, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    rw [Finset.sum_eq_single d] at h
    · simpa using h.symm
    · intro x _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
  have hcNM : ∀ d, d ≤ k → cN d = cM (d + 23 * k) := fun d hd => by
    have h := congr_arg (Polynomial.coeff · (d + 23 * k)) hpoly_eq
    rw [Polynomial.coeff_X_pow_mul] at h
    simp only [pN, pM, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    have hl : ∑ x ∈ Finset.range (24 * k + 1), cN x * (if d = x then 1 else 0) = cN d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    have hr : ∑ x ∈ Finset.range (24 * k + 1), cM x * (if d + 23 * k = x then 1 else 0) = cM (d + 23 * k) := by
      rw [Finset.sum_eq_single (d + 23 * k)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    rwa [hl, hr] at h
  -- Define `T := ∑ d ∈ range (k + 1), C (cN d) * X 0 ^ d * X 1 ^ (k - d)`.
  let T : MvPolynomial (Fin 2) ℂ :=
    ∑ d ∈ Finset.range (k + 1),
      MvPolynomial.C (cN d) * MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ (k - d)
  have hT_hom : T.IsHomogeneous k :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => by
      have hd_le : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have := ((MvPolynomial.isHomogeneous_C (Fin 2) (cN d)).mul ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow d)).mul
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (k - d))
      simpa [zero_add, Nat.add_sub_of_le hd_le] using this
  have hN_eq : N = MvPolynomial.X 1 ^ (23 * k) * T := by
    calc N = ∑ d ∈ Finset.range (24 * k + 1),
            MvPolynomial.C (cN d) * MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ (24 * k - d) := hN_exp
      _ = ∑ d ∈ Finset.range (k + 1),
            MvPolynomial.C (cN d) * MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ (24 * k - d) := by
          symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun d hd hnot => ?_
          have hd1 : k < d := by simp only [Finset.mem_range, not_lt] at hnot; omega
          have hd2 : d ≤ 24 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          rw [hcN_zero d hd1 hd2, map_zero, zero_mul, zero_mul]
      _ = MvPolynomial.X 1 ^ (23 * k) * T := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_le : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have hpow : 24 * k - d = 23 * k + (k - d) := by omega
          rw [hpow, pow_add]; ring
  have hM_eq : M = MvPolynomial.X 0 ^ (23 * k) * T := by
    calc M = ∑ d ∈ Finset.range (24 * k + 1),
            MvPolynomial.C (cM d) * MvPolynomial.X 0 ^ d * MvPolynomial.X 1 ^ (24 * k - d) := hM_exp
      _ = ∑ j ∈ Finset.Ico (23 * k) (24 * k + 1),
            MvPolynomial.C (cM j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (24 * k - j) := by
          symm; refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun j hj hnot => ?_
          have hj_lt : j < 23 * k := by
            simp only [Finset.mem_Ico, not_and, not_lt] at hnot
            have := Finset.mem_range.mp hj; by_contra h; push Not at h; omega
          rw [hcM_zero j hj_lt, map_zero, zero_mul, zero_mul]
      _ = MvPolynomial.X 0 ^ (23 * k) * T := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun d _ => d + 23 * k)
            (fun d hd => by have := Finset.mem_range.mp hd; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun j hj => by have := Finset.mem_Ico.mp hj; exact ⟨j - 23 * k, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun d hd => ?_)
          have hd_le : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          rw [← hcNM d hd_le, show 24 * k - (d + 23 * k) = k - d by omega, pow_add]; ring
  refine ⟨T, hT_hom, fun {R} _ _ u w roots hfac => ⟨?_, ?_⟩⟩
  · intro invB hinvB huw _
    have h1 := hFB_eval u w roots invB hfac hinvB
    have h2 : MvPolynomial.aeval ![u, w] N = w ^ (23 * k) * MvPolynomial.aeval ![u, w] T := by
      rw [hN_eq, map_mul, map_pow, MvPolynomial.aeval_X]; simp
    rw [h2, show w ^ (24 * k) = w ^ (23 * k) * w ^ k by rw [← pow_add]; congr 1; omega, mul_assoc] at h1
    exact (huw.pow (23 * k)).mul_left_cancel h1
  · intro invA hinvA huu _
    have h1 := hFA_eval u w roots invA hfac hinvA
    have h2 : MvPolynomial.aeval ![u, w] M = u ^ (23 * k) * MvPolynomial.aeval ![u, w] T := by
      rw [hM_eq, map_mul, map_pow, MvPolynomial.aeval_X]; simp
    rw [h2, show u ^ (24 * k) = u ^ (23 * k) * u ^ k by rw [← pow_add]; congr 1; omega, mul_assoc] at h1
    exact (huu.pow (23 * k)).mul_left_cancel h1


/-! ## Section 4: Five-register balanced interpolation (`prop:balanced`) -/

def pauliNodes (i : Fin 5) : Finset (Fin 7) :=
  match i with
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}
  | 3 => {1, 3, 5}
  | 4 => {2, 4, 6}

def regWidth (U : ℕ) (i : Fin 5) : ℕ :=
  match i with
  | 0 => 2 * U | 1 => 2 * U | 2 => 2 * U | 3 => 4 * U | 4 => 4 * U

lemma pauliNodes_card (i : Fin 5) : (pauliNodes i).card = 3 := by
  fin_cases i <;> decide

lemma faceNodes_card (i : Fin 5) : (pauliNodes i)ᶜ.card = 4 := by
  fin_cases i <;> decide

lemma sum_regWidth (U : ℕ) : ∑ i : Fin 5, regWidth U i = 14 * U := by
  simp [Fin.sum_univ_five, regWidth]; ring

lemma sum_pauli_width (U : ℕ) (node : Fin 7) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => node ∈ pauliNodes i), regWidth U i = 6 * U := by
  have h : ∀ n : Fin 7, Finset.univ.filter (fun i : Fin 5 => n ∈ pauliNodes i) =
      match n with
      | 0 => {0, 1, 2} | 1 => {0, 3} | 2 => {0, 4} | 3 => {1, 3}
      | 4 => {1, 4} | 5 => {2, 3} | 6 => {2, 4} := by decide
  rw [h node]
  fin_cases node <;> (simp [regWidth]; try ring)

lemma sum_face_width (U : ℕ) (node : Fin 7) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => node ∉ pauliNodes i), regWidth U i = 8 * U := by
  have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
    (p := fun i => node ∈ pauliNodes i) (f := regWidth U)
  rw [sum_pauli_width U node, sum_regWidth U] at htot; omega

lemma regWidth_le (U : ℕ) (i : Fin 5) : regWidth U i ≤ 4 * U := by
  fin_cases i <;> simp [regWidth] <;> omega

lemma reg_deg_bound (U : ℕ) (hU : 1 ≤ U) :
    12 * ∑ i : Fin 5, (regWidth U i + 46) / 24 < 7 * (U + 17) := by
  simp only [Fin.sum_univ_five, regWidth]
  omega

/-- Auxiliary: if `roots : Fin n → R` are pairwise distinct roots of `f : R[X]`
    over an integral domain `R`, then `∏ r, (X - C (roots r)) ∣ f`. -/
lemma prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (f : Polynomial R) (roots : Fin n → R)
    (hinj : Function.Injective roots) (hroots : ∀ r, f.eval (roots r) = 0) :
    (∏ r : Fin n, (X - Polynomial.C (roots r))) ∣ f := by
  classical
  have haux : ∀ (S : Finset (Fin n)), (∏ r ∈ S, (X - Polynomial.C (roots r))) ∣ f := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with ⟨q, hq⟩
      have ha_root : q.eval (roots a) = 0 := by
        have h1 := hroots a
        rw [hq, eval_mul, eval_prod] at h1
        have hpne : (∏ r ∈ S, (roots a - roots r)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr =>
            sub_ne_zero.mpr (fun heq => ha (by rw [hinj heq]; exact hr))
        have h1' : (∏ r ∈ S, (roots a - roots r)) * q.eval (roots a) = 0 := by
          simpa [eval_sub, eval_X, eval_C] using h1
        exact (mul_eq_zero.mp h1').resolve_left hpne
      rcases dvd_iff_isRoot.mpr ha_root with ⟨q', hq'⟩
      refine ⟨q', by rw [hq, hq']; ring⟩
  exact haux Finset.univ

/-- Exact factorization of a degree-24 polynomial over an integral domain `R`
    given 24 pairwise distinct roots and matching leading coefficient. -/
lemma eq_C_mul_prod_of_24_roots {R : Type*} [CommRing R] [IsDomain R]
    (H : Polynomial R) (ℓ : R) (hℓ : ℓ ≠ 0) (roots : Fin 24 → R)
    (hdeg : H.natDegree ≤ 24) (hc24 : H.coeff 24 = ℓ)
    (hinj : Function.Injective roots) (hroots : ∀ r, H.eval (roots r) = 0) :
    H = Polynomial.C ℓ * ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
  have hdvd := prod_X_sub_C_dvd_of_roots H roots hinj hroots
  rcases hdvd with ⟨q, hq⟩
  have hmon : (∏ r : Fin 24, (X - Polynomial.C (roots r))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hp_deg : (∏ r : Fin 24, (X - Polynomial.C (roots r))).natDegree = 24 := by
    rw [natDegree_prod_of_monic Finset.univ (fun r : Fin 24 => X - Polynomial.C (roots r))
      (fun _ _ => monic_X_sub_C _)]
    simp
  have hH_ne : H ≠ 0 := by intro h; rw [h, coeff_zero] at hc24; exact hℓ hc24.symm
  have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hH_ne hq
  have hq_deg : q.natDegree = 0 := by
    have := hdeg
    rw [hq, natDegree_mul hmon.ne_zero hq_ne, hp_deg] at this; omega
  have hq_eq : q = Polynomial.C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg
  have hH_deg : H.natDegree = 24 := le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hc24]; exact hℓ))
  have hlc : H.leadingCoeff = ℓ := by rw [leadingCoeff, hH_deg, hc24]
  rw [hq, hq_eq, leadingCoeff_mul, hmon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  rw [hq, hq_eq, hlc, mul_comm]

/-- Helper: `PowerSeries.subst` of a polynomial coerced to `PowerSeries ℂ` equals `Polynomial.aeval`. -/
private lemma ps_eval₂_eq_subst {R : Type*} [CommRing R] [Algebra ℂ R]
    (p : Polynomial ℂ) (x : PowerSeries ℂ) (hx : PowerSeries.constantCoeff x = 0) :
    p.eval₂ (algebraMap ℂ (PowerSeries ℂ)) x = (p : PowerSeries ℂ).subst x := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hx
  rw [PowerSeries.subst_coe hsub p, Polynomial.aeval_def]

/-- Helper: shift a polynomial `p` by `x0 : ℂ` inside `PowerSeries ℂ`. -/
private lemma ps_eval₂_shift (p : Polynomial ℂ) (x0 : ℂ) (u : PowerSeries ℂ)
    (hu : PowerSeries.constantCoeff u = 0) :
    p.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (PowerSeries.C x0 + u) =
      ((p.comp (Polynomial.C x0 + X) : Polynomial ℂ) : PowerSeries ℂ).subst u := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [PowerSeries.subst_coe hsub, Polynomial.aeval_comp, Polynomial.aeval_add,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_def]; rfl

/-- Helper: `coeff 1 (φ.subst u) = coeff 1 φ * coeff 1 u` when `u(0) = 0`. -/
private lemma ps_coeff_one_subst (φ u : PowerSeries ℂ) (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.coeff 1 (φ.subst u) = PowerSeries.coeff 1 φ * PowerSeries.coeff 1 u := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [PowerSeries.coeff_subst' hsub φ 1, finsum_eq_single _ 1]
  · simp [smul_eq_mul]
  · intro d hd
    cases d with
    | zero =>
      have : PowerSeries.coeff 1 (1 : PowerSeries ℂ) = 0 := by simp [PowerSeries.coeff_one]
      simp [this]
    | succ d =>
      have hdvd : PowerSeries.X ^ (d + 1) ∣ u ^ (d + 1) :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) _
      rcases hdvd with ⟨q, hq⟩
      rw [hq, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by omega : 1 < d + 1)), smul_zero]

/-- Helper: factor out `(X - C r)` from a polynomial `p` with a simple root at `r`. -/
private lemma shift_simple_root_ps (p : Polynomial ℂ) (r : ℂ)
    (hr : p.eval r = 0) (hd : (Polynomial.derivative p).eval r ≠ 0) :
    ∃ ptilde : PowerSeries ℂ,
      PowerSeries.constantCoeff ptilde ≠ 0 ∧
      ((p.comp (Polynomial.C r + X) : Polynomial ℂ) : PowerSeries ℂ) =
        PowerSeries.X * ptilde := by
  rcases dvd_iff_isRoot.mpr hr with ⟨q, hq⟩
  refine ⟨((q.comp (Polynomial.C r + X) : Polynomial ℂ) : PowerSeries ℂ), ?_, ?_⟩
  · have hq_ev : q.eval r ≠ 0 := by
      have hderiv := congr_arg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul] at hderiv
      have hev := congr_arg (Polynomial.eval r) hderiv
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
      rwa [← hev]
    rw [show PowerSeries.constantCoeff ((q.comp (Polynomial.C r + X) : Polynomial ℂ) : PowerSeries ℂ) =
        (q.comp (Polynomial.C r + X)).eval 0 by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]]
    simpa [Polynomial.eval_comp] using hq_ev
  · have hcomp : p.comp (Polynomial.C r + X) = X * q.comp (Polynomial.C r + X) := by
      rw [hq, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
    rw [hcomp, Polynomial.coe_mul, Polynomial.coe_X]

/-- Pauli-node 24 formal power series branches in `PowerSeries ℂ`:
    Given `atilde, btilde : PowerSeries ℂ` with nonzero constant terms,
    there exist 24 distinct power series `roots : Fin 24 → PowerSeries ℂ`
    and `invB : Fin 24 → PowerSeries ℂ` such that:
    - `C btilde * A_poly - C (X^4 * atilde) * B_poly = C ℓ * ∏ r, (X - C (roots r))`,
    - `B_poly(roots r) * invB r = 1`,
    - Each `roots r` has `constantCoeff (roots r) = pauliRoot (branch_pauli r)`! -/
lemma pauli_node_24_branches (atilde btilde : PowerSeries ℂ)
    (ha0 : PowerSeries.constantCoeff atilde ≠ 0)
    (hb0 : PowerSeries.constantCoeff btilde ≠ 0) :
    ∃ (roots invB : Fin 24 → PowerSeries ℂ) (pIdx : Fin 24 → Fin 6),
      (∀ r, PowerSeries.constantCoeff (roots r) = pauliRoot (pIdx r)) ∧
      (∀ r, B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * invB r = 1) ∧
      Polynomial.C btilde * A_poly.map (algebraMap ℂ (PowerSeries ℂ)) -
        Polynomial.C (PowerSeries.X ^ 4 * atilde) * B_poly.map (algebraMap ℂ (PowerSeries ℂ)) =
        Polynomial.C (btilde * algebraMap ℂ (PowerSeries ℂ) a24 -
          (PowerSeries.X ^ 4 * atilde) * algebraMap ℂ (PowerSeries ℂ) b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
  have hb_unit : IsUnit btilde := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb0)
  rcases hb_unit with ⟨bu, hbu⟩
  let binv : PowerSeries ℂ := ↑(bu⁻¹)
  have hbb : btilde * binv = 1 := by rw [← hbu]; exact bu.mul_inv
  have hbinv0 : PowerSeries.constantCoeff binv = (PowerSeries.constantCoeff btilde)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hbb, map_one]
  -- Extract 4th root `w` of `atilde * binv`
  have hw_c_ne : PowerSeries.constantCoeff (atilde * binv) ≠ 0 := by
    rw [map_mul, hbinv0]; exact mul_ne_zero ha0 (inv_ne_zero hb0)
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff (atilde * binv)) (by omega : 0 < 4)
  have hw0_ne : w0 ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hw0; exact hw_c_ne hw0.symm
  obtain ⟨w, hw_c, hw_pow⟩ := ps_exists_nth_root 4 (by omega) (atilde * binv) w0 hw0 hw0_ne
  -- Four 4th roots of unity
  let ζ (j : Fin 4) : ℂ := match j with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I
  have hζ4 : ∀ j : Fin 4, ζ j ^ 4 = 1 := fun j => by
    fin_cases j
    · change (1 : ℂ) ^ 4 = 1; norm_num
    · change Complex.I ^ 4 = 1; exact Complex.I_pow_four
    · change (-1 : ℂ) ^ 4 = 1; norm_num
    · change (-Complex.I) ^ 4 = 1; rw [neg_pow, Complex.I_pow_four]; norm_num
  have hζ_inj : Function.Injective ζ := fun a b h => by
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals simp only [ζ, Complex.ext_iff] at h; norm_num at h
  -- For each `idx : Fin 6`, construct the local compositional inverse `ψ idx`!
  have hlocal : ∀ idx : Fin 6, ∃ (ψ : PowerSeries ℂ),
      PowerSeries.constantCoeff ψ = 0 ∧
      PowerSeries.coeff 1 ψ ≠ 0 ∧
      ∀ (arg : PowerSeries ℂ), PowerSeries.constantCoeff arg = 0 →
        let x := PowerSeries.C (pauliRoot idx) + ψ.subst arg
        A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) x =
          arg ^ 4 * B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) x := by
    intro idx
    have hP0 : P_poly.eval (pauliRoot idx) = 0 := by
      rw [P_poly_factored, eval_mul, eval_C, eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ idx) (by simp))
    have hPd_ne : (Polynomial.derivative P_poly).eval (pauliRoot idx) ≠ 0 := by
      have hprod_deriv : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) (a0 : ι),
          (Polynomial.derivative (∏ j ∈ S, (X - C (f j)))).eval (f a0) =
            ∑ j ∈ S, ∏ k ∈ S.erase j, (f a0 - f k) := fun S f a0 => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
              eval_add, eval_mul, eval_sub, eval_X, eval_C, ih, eval_prod,
              Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          · simp [eval_sub, eval_X, eval_C]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ a := fun heq => ha (heq ▸ hj)
            rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
      rw [P_poly_factored, Polynomial.derivative_C_mul, eval_mul, eval_C,
          hprod_deriv Finset.univ pauliRoot idx, Finset.sum_eq_single idx]
      · exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (pauliRoot_injective h.symm)))
      · intro j _ hne
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ idx⟩) (sub_self _)
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨ptilde, hpt0, hP_fac⟩ := shift_simple_root_ps P_poly (pauliRoot idx) hP0 hPd_ne
    let qtilde : PowerSeries ℂ := ((Q_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ)
    have hqt0 : PowerSeries.constantCoeff qtilde ≠ 0 := by
      rw [show PowerSeries.constantCoeff qtilde = (Q_poly.comp (Polynomial.C (pauliRoot idx) + X)).eval 0 by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]]
      simpa [Polynomial.eval_comp] using Q_poly_eval_pauliRoot_ne_zero idx
    obtain ⟨q0, hq0⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff qtilde) (by omega : 0 < 4)
    have hq0_ne : q0 ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hq0; exact hqt0 hq0.symm
    obtain ⟨r4, hr4_c, hr4_pow⟩ := ps_exists_nth_root 4 (by omega) qtilde q0 hq0 hq0_ne
    have hr4_u : IsUnit r4 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by rw [hr4_c]; exact hq0_ne))
    rcases hr4_u with ⟨r4u, hr4u⟩
    let r4inv : PowerSeries ℂ := ↑(r4u⁻¹)
    have hr4_mul : r4 * r4inv = 1 := by rw [← hr4u]; exact r4u.mul_inv
    have hr4inv0 : PowerSeries.constantCoeff r4inv ≠ 0 := by
      intro h; have := congr_arg PowerSeries.constantCoeff hr4_mul
      rw [map_mul, h, mul_zero, map_one] at this; exact zero_ne_one this
    let φ : PowerSeries ℂ := PowerSeries.X * ptilde * r4inv ^ 3
    have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ]
    have hφ1 : PowerSeries.coeff 1 φ ≠ 0 := by
      have h1 : PowerSeries.coeff 1 φ = PowerSeries.constantCoeff (ptilde * r4inv ^ 3) := by
        rw [show φ = PowerSeries.X * (ptilde * r4inv ^ 3) by dsimp [φ]; ring,
            show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_zero_eq_constantCoeff]
      rw [h1, map_mul, map_pow]
      exact mul_ne_zero hpt0 (pow_ne_zero 3 hr4inv0)
    obtain ⟨ψ, hψ0, hψ1, hcomp⟩ := ps_exists_comp_inv φ hφ0 hφ1
    refine ⟨ψ, hψ0, by rw [hψ1]; exact inv_ne_zero hφ1, fun arg harg0 => ?_⟩
    let u := ψ.subst arg
    have hu0 : PowerSeries.constantCoeff u = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero harg0 ψ hψ0
    have hφu : φ.subst u = arg := by
      rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hψ0)
            (PowerSeries.HasSubst.of_constantCoeff_zero harg0) φ, hcomp,
          PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero harg0)]
    have hsub_u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    have hφ4 : (φ.subst u) ^ 4 = arg ^ 4 := by rw [hφu]
    have hφ_pow : φ ^ 4 = ((P_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) ^ 4 *
        r4inv ^ 12 := by
      dsimp only [φ]; rw [hP_fac]; ring
    have hq_cancel : qtilde * r4inv ^ 4 = 1 := by
      rw [← hr4_pow, ← mul_pow, hr4_mul, one_pow]
    have hsub_eq :
        ((A_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u =
        arg ^ 4 * ((B_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u := by
      have hA_c : ((A_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) =
          ((P_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) ^ 4 := by
        unfold A_poly; rw [Polynomial.pow_comp, Polynomial.coe_pow]
      have hB_c : ((B_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) = qtilde ^ 3 := by
        unfold B_poly qtilde; rw [Polynomial.pow_comp, Polynomial.coe_pow]
      rw [hA_c, hB_c]
      have hl := congr_arg (PowerSeries.subst u) hφ_pow
      rw [PowerSeries.subst_pow hsub_u, hφu, PowerSeries.subst_mul hsub_u,
          PowerSeries.subst_pow hsub_u, PowerSeries.subst_pow hsub_u] at hl
      have hqc := congr_arg (fun t => t.subst u) hq_cancel
      rw [PowerSeries.subst_mul hsub_u, PowerSeries.subst_pow hsub_u,
          show (1 : PowerSeries ℂ).subst u = 1 by
            ext k; rw [PowerSeries.coeff_subst' hsub_u 1 k, finsum_eq_single _ 0]
            · simp [PowerSeries.coeff_zero_eq_constantCoeff]
            · intro d hd; simp [PowerSeries.coeff_one, hd]] at hqc
      -- Multiply `hl` by `(qtilde.subst u)^3`!
      have hqc3 : (qtilde.subst u) ^ 3 * (r4inv.subst u) ^ 12 = 1 := by
        calc (qtilde.subst u) ^ 3 * (r4inv.subst u) ^ 12
            = (qtilde.subst u * (r4inv.subst u) ^ 4) ^ 3 := by ring
          _ = 1 ^ 3 := by rw [hqc]
          _ = 1 := one_pow 3
      rw [PowerSeries.subst_pow hsub_u, PowerSeries.subst_pow hsub_u]
      calc (((P_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 4
          = (((P_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 4 *
            ((r4inv.subst u) ^ 12 * (qtilde.subst u) ^ 3) := by rw [mul_comm _ ((qtilde.subst u)^3), hqc3, mul_one]
        _ = ((((P_poly.comp (Polynomial.C (pauliRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 4 *
              (r4inv.subst u) ^ 12) * (qtilde.subst u) ^ 3 := by ring
        _ = arg ^ 4 * (qtilde.subst u) ^ 3 := by rw [← hl]
    rwa [← ps_eval₂_shift A_poly (pauliRoot idx) u hu0,
         ← ps_eval₂_shift B_poly (pauliRoot idx) u hu0] at hsub_eq
  choose ψ hψ0 hψ1 hψ_eq using hlocal
  let e24 : Fin 24 ≃ Fin 6 × Fin 4 := (finProdFinEquiv (m := 6) (n := 4)).symm
  let roots (r : Fin 24) : PowerSeries ℂ :=
    PowerSeries.C (pauliRoot (e24 r).1) + (ψ (e24 r).1).subst (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w)
  have hroots_c : ∀ r : Fin 24, PowerSeries.constantCoeff (roots r) = pauliRoot (e24 r).1 := fun r => by
    have harg0 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) = 0 := by simp
    have hsz : PowerSeries.constantCoeff ((ψ (e24 r).1).subst (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero harg0 _ (hψ0 _)
    dsimp only [roots]; rw [map_add, PowerSeries.constantCoeff_C, hsz, add_zero]
  have hroots_inj : Function.Injective roots := fun r₁ r₂ h => by
    have h1 : (e24 r₁).1 = (e24 r₂).1 := by
      have hc := congr_arg PowerSeries.constantCoeff h
      rw [hroots_c r₁, hroots_c r₂] at hc
      exact pauliRoot_injective hc
    have h2 : (e24 r₁).2 = (e24 r₂).2 := by
      have harg1 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r₁).2) * PowerSeries.X * w) = 0 := by simp
      have harg2 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r₂).2) * PowerSeries.X * w) = 0 := by simp
      have hc1 := congr_arg (PowerSeries.coeff 1) h
      simp only [roots, h1, map_add, PowerSeries.coeff_C, ite_eq_right (by omega : (1 : ℕ) ≠ 0), zero_add] at hc1
      rw [ps_coeff_one_subst _ _ harg1, ps_coeff_one_subst _ _ harg2] at hc1
      have hw_c1 : ∀ j : Fin 4, PowerSeries.coeff 1 (PowerSeries.C (ζ j) * PowerSeries.X * w) = ζ j * w0 := fun j => by
        rw [show PowerSeries.C (ζ j) * PowerSeries.X * w = PowerSeries.X * (PowerSeries.C (ζ j) * w) by ring,
            show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C, hw_c]
      rw [hw_c1, hw_c1] at hc1
      have hψne := hψ1 (e24 r₂).1
      have := mul_left_cancel₀ hψne hc1
      exact hζ_inj (mul_right_cancel₀ hw0_ne this)
    exact e24.injective (Prod.ext h1 h2)
  have hinvB_ex : ∀ r : Fin 24, ∃ inv : PowerSeries ℂ,
      B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * inv = 1 := fun r => by
    have hu : IsUnit (B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      have hev : PowerSeries.constantCoeff (B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r)) =
          B_poly.eval (pauliRoot (e24 r).1) := by
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp [hroots_c r]
      rw [hev]; exact B_poly_eval_pauliRoot_ne_zero _
    rcases hu with ⟨u, hu⟩
    exact ⟨↑(u⁻¹), by rw [← hu]; exact u.mul_inv⟩
  choose invB hinvB using hinvB_ex
  let H : Polynomial (PowerSeries ℂ) :=
    Polynomial.C btilde * A_poly.map (algebraMap ℂ (PowerSeries ℂ)) -
    Polynomial.C (PowerSeries.X ^ 4 * atilde) * B_poly.map (algebraMap ℂ (PowerSeries ℂ))
  have hH_roots : ∀ r : Fin 24, H.eval (roots r) = 0 := fun r => by
    have harg0 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) = 0 := by simp
    have hAB := hψ_eq (e24 r).1 _ harg0
    have harg4 : (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) ^ 4 = PowerSeries.X ^ 4 * atilde * binv := by
      rw [mul_pow, mul_pow, ← map_pow PowerSeries.C, hζ4, map_one, one_mul, hw_pow]; ring
    rw [harg4] at hAB
    simp only [H, eval_sub, eval_mul, eval_C, eval_map]
    rw [hAB]
    calc btilde * (PowerSeries.X ^ 4 * atilde * binv * B_poly.eval₂ _ (roots r)) -
          PowerSeries.X ^ 4 * atilde * B_poly.eval₂ _ (roots r)
        = (btilde * binv - 1) * (PowerSeries.X ^ 4 * atilde * B_poly.eval₂ _ (roots r)) := by ring
      _ = 0 := by rw [hbb, sub_self, zero_mul]
  have hH_deg : H.natDegree ≤ 24 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_of_eq A_poly_natDegree)))
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_of_eq B_poly_natDegree))))
  have hℓ : btilde * algebraMap ℂ (PowerSeries ℂ) a24 -
      (PowerSeries.X ^ 4 * atilde) * algebraMap ℂ (PowerSeries ℂ) b24 ≠ 0 := by
    intro h
    have hc := congr_arg PowerSeries.constantCoeff h
    simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 4 ≠ 0),
      zero_mul, sub_zero, map_zero] at hc
    exact mul_ne_zero hb0 a24_ne_zero hc
  have hH_c24 : H.coeff 24 = btilde * algebraMap ℂ (PowerSeries ℂ) a24 -
      (PowerSeries.X ^ 4 * atilde) * algebraMap ℂ (PowerSeries ℂ) b24 := by
    simp only [H, coeff_sub, coeff_C_mul, coeff_map]
    rw [show A_poly.coeff 24 = a24 by rw [← A_poly_natDegree, ← leadingCoeff, A_poly_leadingCoeff],
        show B_poly.coeff 24 = b24 by rw [← B_poly_natDegree, ← leadingCoeff, B_poly_leadingCoeff]]
  exact ⟨roots, invB, fun r => (e24 r).1, hroots_c, hinvB,
    eq_C_mul_prod_of_24_roots H _ hℓ roots hH_deg hH_c24 hroots_inj hH_roots⟩

/-- Face-node 24 formal power series branches in `PowerSeries ℂ` (mirror of `pauli_node_24_branches`). -/
lemma face_node_24_branches (atilde btilde : PowerSeries ℂ)
    (ha0 : PowerSeries.constantCoeff atilde ≠ 0)
    (hb0 : PowerSeries.constantCoeff btilde ≠ 0) :
    ∃ (roots invA : Fin 24 → PowerSeries ℂ) (fIdx : Fin 24 → Fin 8),
      (∀ r, PowerSeries.constantCoeff (roots r) = faceRoot (fIdx r)) ∧
      (∀ r, A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * invA r = 1) ∧
      Polynomial.C (PowerSeries.X ^ 3 * btilde) * A_poly.map (algebraMap ℂ (PowerSeries ℂ)) -
        Polynomial.C atilde * B_poly.map (algebraMap ℂ (PowerSeries ℂ)) =
        Polynomial.C ((PowerSeries.X ^ 3 * btilde) * algebraMap ℂ (PowerSeries ℂ) a24 -
          atilde * algebraMap ℂ (PowerSeries ℂ) b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
  have ha_unit : IsUnit atilde := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha0)
  rcases ha_unit with ⟨au, hau⟩
  let ainv : PowerSeries ℂ := ↑(au⁻¹)
  have haa : atilde * ainv = 1 := by rw [← hau]; exact au.mul_inv
  have hainv0 : PowerSeries.constantCoeff ainv = (PowerSeries.constantCoeff atilde)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right; rw [← map_mul, haa, map_one]
  have hw_c_ne : PowerSeries.constantCoeff (btilde * ainv) ≠ 0 := by
    rw [map_mul, hainv0]; exact mul_ne_zero hb0 (inv_ne_zero ha0)
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff (btilde * ainv)) (by omega : 0 < 3)
  have hw0_ne : w0 ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hw0; exact hw_c_ne hw0.symm
  obtain ⟨w, hw_c, hw_pow⟩ := ps_exists_nth_root 3 (by omega) (btilde * ainv) w0 hw0 hw0_ne
  let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    dsimp [ω]; ring_nf; rw [Complex.I_sq, hs3]; ring
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hω_im : ω.im ≠ 0 := by
    dsimp [ω]; have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp
  let ζ (j : Fin 3) : ℂ := match j with | 0 => 1 | 1 => ω | 2 => ω ^ 2
  have hζ3 : ∀ j : Fin 3, ζ j ^ 3 = 1 := fun j => by
    fin_cases j
    · change (1 : ℂ) ^ 3 = 1; norm_num
    · change ω ^ 3 = 1; exact hω3
    · change (ω ^ 2) ^ 3 = 1
      calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω3]; norm_num
  have hζ_inj : Function.Injective ζ := fun a b h => by
    have hω2_im : (ω ^ 2).im = -ω.im := by
      have : ω ^ 2 = -ω - 1 := by linear_combination hω_sq
      rw [this]; simp
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      dsimp [ζ] at h
      have him := congr_arg Complex.im h
      simp only [Complex.one_im, hω2_im] at him
      exact absurd (by linarith : ω.im = 0) hω_im
  have hlocal : ∀ idx : Fin 8, ∃ (ψ : PowerSeries ℂ),
      PowerSeries.constantCoeff ψ = 0 ∧
      PowerSeries.coeff 1 ψ ≠ 0 ∧
      ∀ (arg : PowerSeries ℂ), PowerSeries.constantCoeff arg = 0 →
        let x := PowerSeries.C (faceRoot idx) + ψ.subst arg
        B_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) x =
          arg ^ 3 * A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) x := by
    intro idx
    have hQ0 : Q_poly.eval (faceRoot idx) = 0 := Q_poly_eval_faceRoot idx
    have hQd_ne : (Polynomial.derivative Q_poly).eval (faceRoot idx) ≠ 0 := by
      have hprod_deriv : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) (a0 : ι),
          (Polynomial.derivative (∏ j ∈ S, (X - C (f j)))).eval (f a0) =
            ∑ j ∈ S, ∏ k ∈ S.erase j, (f a0 - f k) := fun S f a0 => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
              eval_add, eval_mul, eval_sub, eval_X, eval_C, ih, eval_prod,
              Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          · simp [eval_sub, eval_X, eval_C]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ a := fun heq => ha (heq ▸ hj)
            rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
      rw [Q_poly_factored, Polynomial.derivative_C_mul, eval_mul, eval_C,
          hprod_deriv Finset.univ faceRoot idx, Finset.sum_eq_single idx]
      · exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (faceRoot_injective h.symm)))
      · intro j _ hne
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ idx⟩) (sub_self _)
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨qtilde, hqt0, hQ_fac⟩ := shift_simple_root_ps Q_poly (faceRoot idx) hQ0 hQd_ne
    let ptilde : PowerSeries ℂ := ((P_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ)
    have hpt0 : PowerSeries.constantCoeff ptilde ≠ 0 := by
      rw [show PowerSeries.constantCoeff ptilde = (P_poly.comp (Polynomial.C (faceRoot idx) + X)).eval 0 by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]]
      simpa [Polynomial.eval_comp] using P_poly_eval_faceRoot_ne_zero idx
    obtain ⟨p0, hp0⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff ptilde) (by omega : 0 < 3)
    have hp0_ne : p0 ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hp0; exact hpt0 hp0.symm
    obtain ⟨r3, hr3_c, hr3_pow⟩ := ps_exists_nth_root 3 (by omega) ptilde p0 hp0 hp0_ne
    have hr3_u : IsUnit r3 := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by rw [hr3_c]; exact hp0_ne))
    rcases hr3_u with ⟨r3u, hr3u⟩
    let r3inv : PowerSeries ℂ := ↑(r3u⁻¹)
    have hr3_mul : r3 * r3inv = 1 := by rw [← hr3u]; exact r3u.mul_inv
    have hr3inv0 : PowerSeries.constantCoeff r3inv ≠ 0 := by
      intro h; have := congr_arg PowerSeries.constantCoeff hr3_mul
      rw [map_mul, h, mul_zero, map_one] at this; exact zero_ne_one this
    let φ : PowerSeries ℂ := PowerSeries.X * qtilde * r3inv ^ 4
    have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ]
    have hφ1 : PowerSeries.coeff 1 φ ≠ 0 := by
      have h1 : PowerSeries.coeff 1 φ = PowerSeries.constantCoeff (qtilde * r3inv ^ 4) := by
        rw [show φ = PowerSeries.X * (qtilde * r3inv ^ 4) by dsimp [φ]; ring,
            show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_zero_eq_constantCoeff]
      rw [h1, map_mul, map_pow]; exact mul_ne_zero hqt0 (pow_ne_zero 4 hr3inv0)
    obtain ⟨ψ, hψ0, hψ1, hcomp⟩ := ps_exists_comp_inv φ hφ0 hφ1
    refine ⟨ψ, hψ0, by rw [hψ1]; exact inv_ne_zero hφ1, fun arg harg0 => ?_⟩
    let u := ψ.subst arg
    have hu0 : PowerSeries.constantCoeff u = 0 := PowerSeries.constantCoeff_subst_eq_zero harg0 ψ hψ0
    have hφu : φ.subst u = arg := by
      rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hψ0)
            (PowerSeries.HasSubst.of_constantCoeff_zero harg0) φ, hcomp,
          PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero harg0)]
    have hsub_u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    have hφ_pow : φ ^ 3 = ((Q_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) ^ 3 *
        r3inv ^ 12 := by dsimp only [φ]; rw [hQ_fac]; ring
    have hp_cancel : ptilde * r3inv ^ 3 = 1 := by rw [← hr3_pow, ← mul_pow, hr3_mul, one_pow]
    have hsub_eq :
        ((B_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u =
        arg ^ 3 * ((A_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u := by
      have hB_c : ((B_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) =
          ((Q_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) ^ 3 := by
        unfold B_poly; rw [Polynomial.pow_comp, Polynomial.coe_pow]
      have hA_c : ((A_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ) = ptilde ^ 4 := by
        unfold A_poly ptilde; rw [Polynomial.pow_comp, Polynomial.coe_pow]
      rw [hB_c, hA_c]
      have hl := congr_arg (PowerSeries.subst u) hφ_pow
      rw [PowerSeries.subst_pow hsub_u, hφu, PowerSeries.subst_mul hsub_u,
          PowerSeries.subst_pow hsub_u, PowerSeries.subst_pow hsub_u] at hl
      have hpc := congr_arg (fun t => t.subst u) hp_cancel
      rw [PowerSeries.subst_mul hsub_u, PowerSeries.subst_pow hsub_u,
          show (1 : PowerSeries ℂ).subst u = 1 by
            ext k; rw [PowerSeries.coeff_subst' hsub_u 1 k, finsum_eq_single _ 0]
            · simp [PowerSeries.coeff_zero_eq_constantCoeff]
            · intro d hd; simp [PowerSeries.coeff_one, hd]] at hpc
      have hpc4 : (ptilde.subst u) ^ 4 * (r3inv.subst u) ^ 12 = 1 := by
        calc (ptilde.subst u) ^ 4 * (r3inv.subst u) ^ 12
            = (ptilde.subst u * (r3inv.subst u) ^ 3) ^ 4 := by ring
          _ = 1 := by rw [hpc, one_pow]
      rw [PowerSeries.subst_pow hsub_u, PowerSeries.subst_pow hsub_u]
      calc (((Q_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 3
          = (((Q_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 3 *
            ((r3inv.subst u) ^ 12 * (ptilde.subst u) ^ 4) := by rw [mul_comm _ ((ptilde.subst u)^4), hpc4, mul_one]
        _ = ((((Q_poly.comp (Polynomial.C (faceRoot idx) + X) : Polynomial ℂ) : PowerSeries ℂ).subst u) ^ 3 *
              (r3inv.subst u) ^ 12) * (ptilde.subst u) ^ 4 := by ring
        _ = arg ^ 3 * (ptilde.subst u) ^ 4 := by rw [← hl]
    rwa [← ps_eval₂_shift B_poly (faceRoot idx) u hu0,
         ← ps_eval₂_shift A_poly (faceRoot idx) u hu0] at hsub_eq
  choose ψ hψ0 hψ1 hψ_eq using hlocal
  let e24 : Fin 24 ≃ Fin 8 × Fin 3 := (finProdFinEquiv (m := 8) (n := 3)).symm
  let roots (r : Fin 24) : PowerSeries ℂ :=
    PowerSeries.C (faceRoot (e24 r).1) + (ψ (e24 r).1).subst (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w)
  have hroots_c : ∀ r : Fin 24, PowerSeries.constantCoeff (roots r) = faceRoot (e24 r).1 := fun r => by
    have harg0 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) = 0 := by simp
    have hsz : PowerSeries.constantCoeff ((ψ (e24 r).1).subst (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero harg0 _ (hψ0 _)
    dsimp only [roots]; rw [map_add, PowerSeries.constantCoeff_C, hsz, add_zero]
  have hroots_inj : Function.Injective roots := fun r₁ r₂ h => by
    have h1 : (e24 r₁).1 = (e24 r₂).1 := by
      have hc := congr_arg PowerSeries.constantCoeff h
      rw [hroots_c r₁, hroots_c r₂] at hc; exact faceRoot_injective hc
    have h2 : (e24 r₁).2 = (e24 r₂).2 := by
      have harg1 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r₁).2) * PowerSeries.X * w) = 0 := by simp
      have harg2 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r₂).2) * PowerSeries.X * w) = 0 := by simp
      have hc1 := congr_arg (PowerSeries.coeff 1) h
      simp only [roots, h1, map_add, PowerSeries.coeff_C, ite_eq_right (by omega : (1 : ℕ) ≠ 0), zero_add] at hc1
      rw [ps_coeff_one_subst _ _ harg1, ps_coeff_one_subst _ _ harg2] at hc1
      have hw_c1 : ∀ j : Fin 3, PowerSeries.coeff 1 (PowerSeries.C (ζ j) * PowerSeries.X * w) = ζ j * w0 := fun j => by
        rw [show PowerSeries.C (ζ j) * PowerSeries.X * w = PowerSeries.X * (PowerSeries.C (ζ j) * w) by ring,
            show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_C, hw_c]
      rw [hw_c1, hw_c1] at hc1
      exact hζ_inj (mul_right_cancel₀ hw0_ne (mul_left_cancel₀ (hψ1 (e24 r₂).1) hc1))
    exact e24.injective (Prod.ext h1 h2)
  have hinvA_ex : ∀ r : Fin 24, ∃ inv : PowerSeries ℂ,
      A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * inv = 1 := fun r => by
    have hu : IsUnit (A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      have hev : PowerSeries.constantCoeff (A_poly.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r)) =
          A_poly.eval (faceRoot (e24 r).1) := by
        rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp [hroots_c r]
      rw [hev]; exact A_poly_eval_faceRoot_ne_zero _
    rcases hu with ⟨u, hu⟩; exact ⟨↑(u⁻¹), by rw [← hu]; exact u.mul_inv⟩
  choose invA hinvA using hinvA_ex
  let H : Polynomial (PowerSeries ℂ) :=
    Polynomial.C (PowerSeries.X ^ 3 * btilde) * A_poly.map (algebraMap ℂ (PowerSeries ℂ)) -
    Polynomial.C atilde * B_poly.map (algebraMap ℂ (PowerSeries ℂ))
  have hH_roots : ∀ r : Fin 24, H.eval (roots r) = 0 := fun r => by
    have harg0 : PowerSeries.constantCoeff (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) = 0 := by simp
    have hBA := hψ_eq (e24 r).1 _ harg0
    have harg3 : (PowerSeries.C (ζ (e24 r).2) * PowerSeries.X * w) ^ 3 = PowerSeries.X ^ 3 * btilde * ainv := by
      rw [mul_pow, mul_pow, ← map_pow PowerSeries.C, hζ3, map_one, one_mul, hw_pow]; ring
    rw [harg3] at hBA
    simp only [H, eval_sub, eval_mul, eval_C, eval_map]
    rw [hBA]
    calc PowerSeries.X ^ 3 * btilde * A_poly.eval₂ _ (roots r) -
          atilde * (PowerSeries.X ^ 3 * btilde * ainv * A_poly.eval₂ _ (roots r))
        = (1 - atilde * ainv) * (PowerSeries.X ^ 3 * btilde * A_poly.eval₂ _ (roots r)) := by ring
      _ = 0 := by rw [haa, sub_self, zero_mul]
  have hH_deg : H.natDegree ≤ 24 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_of_eq A_poly_natDegree)))
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_of_eq B_poly_natDegree))))
  have hℓ : (PowerSeries.X ^ 3 * btilde) * algebraMap ℂ (PowerSeries ℂ) a24 -
      atilde * algebraMap ℂ (PowerSeries ℂ) b24 ≠ 0 := by
    intro h
    have hc := congr_arg PowerSeries.constantCoeff h
    simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 3 ≠ 0),
      zero_mul, zero_sub, neg_eq_zero, map_zero] at hc
    exact mul_ne_zero ha0 b24_ne_zero hc
  have hH_c24 : H.coeff 24 = (PowerSeries.X ^ 3 * btilde) * algebraMap ℂ (PowerSeries ℂ) a24 -
      atilde * algebraMap ℂ (PowerSeries ℂ) b24 := by
    simp only [H, coeff_sub, coeff_C_mul, coeff_map]
    rw [show A_poly.coeff 24 = a24 by rw [← A_poly_natDegree, ← leadingCoeff, A_poly_leadingCoeff],
        show B_poly.coeff 24 = b24 by rw [← B_poly_natDegree, ← leadingCoeff, B_poly_leadingCoeff]]
  exact ⟨roots, invA, fun r => (e24 r).1, hroots_c, hinvA,
    eq_C_mul_prod_of_24_roots H _ hℓ roots hH_deg hH_c24 hroots_inj hH_roots⟩

/-- The finite exceptional polynomial whose roots are the forbidden `x_*` values. -/
noncomputable def badPoly : Polynomial ℂ :=
  P_poly * Q_poly * (B_poly * C a24 - A_poly * C b24) *
    (4 * Polynomial.derivative P_poly * Q_poly - 3 * P_poly * Polynomial.derivative Q_poly)

lemma badPoly_ne_zero : badPoly ≠ 0 := by
  unfold badPoly
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · intro h; have := congr_arg (Polynomial.eval (1/4 : ℂ)) h
    simp [P_poly] at this; norm_num at this
  · intro h; have := congr_arg (Polynomial.eval (0 : ℂ)) h
    simp [Q_poly] at this
  · intro h; have := congr_arg (Polynomial.eval (0 : ℂ)) h
    simp [A_poly, B_poly, P_poly, Q_poly, a24] at this
  · intro h; have := congr_arg (Polynomial.eval (1/4 : ℂ)) h
    have hP_exp : P_poly = C (-30 : ℂ) * X ^ 6 + C 79 * X ^ 5 - C 80 * X ^ 4 +
        C 40 * X ^ 3 - C 10 * X ^ 2 + C 1 * X := by
      apply Polynomial.funext; intro x
      simp only [P_poly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat, eval_X, eval_C]
      ring
    have hP_val : P_poly.eval (1/4 : ℂ) = 15 / 2048 := by
      rw [hP_exp]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
    have hQ_val : Q_poly.eval (1/4 : ℂ) = 481 / 65536 := by
      rw [Q_poly_expanded]; simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
    have hdP : (Polynomial.derivative P_poly).eval (1/4 : ℂ) = -17 / 128 := by
      rw [hP_exp]
      simp only [map_add, map_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_natCast]
      norm_num
    have hdQ : (Polynomial.derivative Q_poly).eval (1/4 : ℂ) = -255 / 2048 := by
      rw [Q_poly_expanded]
      simp only [map_add, map_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C,
        eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_natCast]
      norm_num
    simp only [eval_sub, eval_mul, eval_ofNat, hP_val, hQ_val, hdP, hdQ] at this
    norm_num at this

/-- Register polynomials `A_reg xStar i` and `B_reg xStar i`. -/
noncomputable def A_reg (xStar : ℂ) (i : Fin 5) : Polynomial ℂ :=
  C (A_poly.eval xStar) * ∏ j ∈ pauliNodes i, (1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 4

noncomputable def B_reg (xStar : ℂ) (i : Fin 5) : Polynomial ℂ :=
  C (B_poly.eval xStar) * ∏ j ∈ (pauliNodes i)ᶜ, (1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 3

lemma A_reg_eval_zero (xStar : ℂ) (i : Fin 5) : (A_reg xStar i).eval 0 = A_poly.eval xStar := by
  simp [A_reg, eval_prod, Finset.prod_eq_one]

lemma B_reg_eval_zero (xStar : ℂ) (i : Fin 5) : (B_reg xStar i).eval 0 = B_poly.eval xStar := by
  simp [B_reg, eval_prod, Finset.prod_eq_one]

private lemma natDegree_one_sub_C_mul_X_le (c : ℂ) : (1 - C c * X).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    show k ≠ 0 by omega, show 1 ≠ k by omega]

private lemma natDegree_prod_le_aux {ι : Type} (s : Finset ι) (f : ι → Polynomial ℂ) :
    (∏ j ∈ s, f j).natDegree ≤ ∑ j ∈ s, (f j).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact natDegree_mul_le.trans (Nat.add_le_add_left ih _)

private lemma natDegree_pow_le_aux (p : Polynomial ℂ) (n : ℕ) :
    (p ^ n).natDegree ≤ n * p.natDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add_right ih _)

lemma A_reg_natDegree_le (xStar : ℂ) (i : Fin 5) : (A_reg xStar i).natDegree ≤ 12 := by
  have h1 : (A_reg xStar i).natDegree ≤
      ∑ j ∈ pauliNodes i, ((1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 4).natDegree :=
    (natDegree_C_mul_le _ _).trans (natDegree_prod_le_aux (pauliNodes i) _)
  have h2 : ∑ j ∈ pauliNodes i, ((1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 4).natDegree ≤
      ∑ _j ∈ pauliNodes i, 4 :=
    Finset.sum_le_sum fun j _ =>
      (natDegree_pow_le_aux _ 4).trans
        (Nat.mul_le_mul_left 4 (natDegree_one_sub_C_mul_X_le _))
  have h3 : (∑ _j ∈ pauliNodes i, (4 : ℕ)) = 12 := by
    rw [Finset.sum_const, pauliNodes_card]; rfl
  exact h1.trans (h2.trans h3.le)

lemma B_reg_natDegree_le (xStar : ℂ) (i : Fin 5) : (B_reg xStar i).natDegree ≤ 12 := by
  have h1 : (B_reg xStar i).natDegree ≤
      ∑ j ∈ (pauliNodes i)ᶜ, ((1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 3).natDegree :=
    (natDegree_C_mul_le _ _).trans (natDegree_prod_le_aux (pauliNodes i)ᶜ _)
  have h2 : ∑ j ∈ (pauliNodes i)ᶜ, ((1 - C (((j.val + 1 : ℕ) : ℂ)⁻¹) * X) ^ 3).natDegree ≤
      ∑ _j ∈ (pauliNodes i)ᶜ, 3 :=
    Finset.sum_le_sum fun j _ =>
      (natDegree_pow_le_aux _ 3).trans
        (Nat.mul_le_mul_left 3 (natDegree_one_sub_C_mul_X_le _))
  have h3 : (∑ _j ∈ (pauliNodes i)ᶜ, (3 : ℕ)) = 12 := by
    rw [Finset.sum_const, faceNodes_card]; rfl
  exact h1.trans (h2.trans h3.le)

/-- Main Proposition `prop:balanced`:
    For any `U ≥ 1` and any `xStar : ℂ` with `badPoly.eval xStar ≠ 0`,
    there exist 5 register trace families `Wreg i d : Polynomial ℂ` (for `d : Fin (regWidth U i + 1)`)
    such that:
    1. `∀ i d, (Wreg i d).natDegree ≤ 12 * ((regWidth U i + 46) / 24)` (so product has degree `< 7 * (U + 17)`).
    2. `∀ i d, (Wreg i d).eval 0 = (1 - 2 * xStar)^(regWidth U i - d.val) * xStar^d.val`.
    3. Near each `node : Fin 7`, for each register `i : Fin 5`, there exist 24 scalar power series
       `wt : Fin 24 → PowerSeries ℂ`, 24 branch power series `roots : Fin 24 → PowerSeries ℂ`,
       and node labels (`pauliRoot` if `node ∈ pauliNodes i`, `faceRoot` if `node ∉ pauliNodes i`)
       with `constantCoeff (roots r) = nodeRoot r` and
       `((Wreg i d).comp (C (node + 1) + X) : PowerSeries ℂ) =
         ∑ r : Fin 24, wt r * (1 - 2 * roots r)^(regWidth U i - d.val) * (roots r)^d.val`! -/
theorem balanced_interpolation (U : ℕ) (hU : 1 ≤ U) (xStar : ℂ) (hgood : badPoly.eval xStar ≠ 0) :
    ∃ (Wreg : (i : Fin 5) → Fin (regWidth U i + 1) → Polynomial ℂ),
      (∀ i d, (Wreg i d).natDegree ≤ 12 * ((regWidth U i + 46) / 24)) ∧
      (∀ i d, (Wreg i d).eval 0 = (1 - 2 * xStar) ^ (regWidth U i - d.val) * xStar ^ d.val) ∧
      (∀ (node : Fin 7) (i : Fin 5),
        ∃ (wt : Fin 24 → PowerSeries ℂ) (roots : Fin 24 → PowerSeries ℂ),
          (if node ∈ pauliNodes i then
            ∃ pIdx : Fin 24 → Fin 6, ∀ r, PowerSeries.constantCoeff (roots r) = pauliRoot (pIdx r)
           else
            ∃ fIdx : Fin 24 → Fin 8, ∀ r, PowerSeries.constantCoeff (roots r) = faceRoot (fIdx r)) ∧
          ∀ d : Fin (regWidth U i + 1),
            (((Wreg i d).comp (C ((node.val + 1 : ℕ) : ℂ) + X) : Polynomial ℂ) : PowerSeries ℂ) =
              ∑ r : Fin 24, wt r * ((1 - 2 * roots r) ^ (regWidth U i - d.val) * (roots r) ^ d.val)) := by
  have hP_ne : P_poly.eval xStar ≠ 0 := fun h => hgood (by simp [badPoly, h])
  have hQ_ne : Q_poly.eval xStar ≠ 0 := fun h => hgood (by simp [badPoly, h])
  have hA_ne : A_poly.eval xStar ≠ 0 := by unfold A_poly; rw [eval_pow]; exact pow_ne_zero 4 hP_ne
  have hB_ne : B_poly.eval xStar ≠ 0 := by unfold B_poly; rw [eval_pow]; exact pow_ne_zero 3 hQ_ne
  have hℓ0 : B_poly.eval xStar * a24 - A_poly.eval xStar * b24 ≠ 0 :=
    fun h => hgood (by simp [badPoly, h])
  have hW_ne : 4 * (Polynomial.derivative P_poly).eval xStar * Q_poly.eval xStar -
      3 * P_poly.eval xStar * (Polynomial.derivative Q_poly).eval xStar ≠ 0 :=
    fun h => hgood (by simp [badPoly, h])
  -- Selection polynomial `sSel` of degree `≤ 23` at `xStar`
  let Hstar : Polynomial ℂ := C (B_poly.eval xStar) * A_poly - C (A_poly.eval xStar) * B_poly
  have hHstar_root : Hstar.eval xStar = 0 := by simp [Hstar]; ring
  have hHstar_deg : Hstar.natDegree ≤ 24 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (le_of_eq A_poly_natDegree))
      ((natDegree_C_mul_le _ _).trans (le_of_eq B_poly_natDegree)))
  have hHstar_d : (Polynomial.derivative Hstar).eval xStar ≠ 0 := by
    have heq : (Polynomial.derivative Hstar).eval xStar =
        P_poly.eval xStar ^ 3 * Q_poly.eval xStar ^ 2 *
        (4 * (Polynomial.derivative P_poly).eval xStar * Q_poly.eval xStar -
         3 * P_poly.eval xStar * (Polynomial.derivative Q_poly).eval xStar) := by
      simp only [Hstar, A_poly, B_poly, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
        Polynomial.derivative_pow, eval_sub, eval_mul, eval_C, eval_pow, eval_ofNat]
      ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hP_ne) (pow_ne_zero 2 hQ_ne)) hW_ne
  rcases dvd_iff_isRoot.mpr hHstar_root with ⟨qSel, hqSel⟩
  have hqSel_ne : qSel ≠ 0 := by
    intro h; rw [h, mul_zero] at hqSel; rw [hqSel] at hHstar_d; simp at hHstar_d
  have hqSel_deg : qSel.natDegree ≤ 23 := by
    have h1 := hHstar_deg
    rw [hqSel, natDegree_mul (X_sub_C_ne_zero xStar) hqSel_ne, natDegree_X_sub_C] at h1; omega
  have hqSel_ev : qSel.eval xStar ≠ 0 := by
    have hd := congr_arg Polynomial.derivative hqSel
    conv_rhs at hd => rw [Polynomial.derivative_mul, map_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    have he := congr_arg (Polynomial.eval xStar) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at he
    rwa [← he]
  let sSel : Polynomial ℂ := C (qSel.eval xStar)⁻¹ * qSel
  have hsSel_deg : sSel.natDegree ≤ 23 := (natDegree_C_mul_le _ _).trans hqSel_deg
  have hsSel_at : sSel.eval xStar = 1 := by simp [sSel, inv_mul_cancel₀ hqSel_ev]
  have hsSel_other : ∀ x : ℂ, Hstar.eval x = 0 → x ≠ xStar → sSel.eval x = 0 := fun x hx hne => by
    rw [hqSel, eval_mul, eval_sub, eval_X, eval_C] at hx
    have hq0 := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)
    simp [sSel, hq0]
  -- Construct `T_reg i d` using `trace_poly_exists`!
  have hT_ex : ∀ (i : Fin 5) (d : Fin (regWidth U i + 1)),
      let k := (regWidth U i + 46) / 24
      let g := sSel * (1 - 2 * X) ^ (regWidth U i - d.val) * X ^ d.val
      ∃ T : MvPolynomial (Fin 2) ℂ,
        T.IsHomogeneous k ∧
        ∀ {R : Type} [CommRing R] [Algebra ℂ R] (u w : R) (roots : Fin 24 → R),
          Polynomial.C w * A_poly.map (algebraMap ℂ R) - Polynomial.C u * B_poly.map (algebraMap ℂ R) =
            Polynomial.C (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) *
            ∏ r : Fin 24, (X - Polynomial.C (roots r)) →
          (∀ invB : Fin 24 → R,
            (∀ r, B_poly.eval₂ (algebraMap ℂ R) (roots r) * invB r = 1) →
            IsUnit w → IsUnit (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) →
            MvPolynomial.aeval ![u, w] T =
              w ^ k * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invB r) ^ k) ∧
          (∀ invA : Fin 24 → R,
            (∀ r, A_poly.eval₂ (algebraMap ℂ R) (roots r) * invA r = 1) →
            IsUnit u → IsUnit (w * algebraMap ℂ R a24 - u * algebraMap ℂ R b24) →
            MvPolynomial.aeval ![u, w] T =
              u ^ k * ∑ r : Fin 24, g.eval₂ (algebraMap ℂ R) (roots r) * (invA r) ^ k) := by
    intro i d k g
    refine trace_poly_exists k g ?_
    have hd1 : (1 - 2 * X : Polynomial ℂ).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    have hdeg_g : g.natDegree ≤ 23 + regWidth U i := by
      calc g.natDegree ≤ (sSel * (1 - 2 * X) ^ (regWidth U i - d.val)).natDegree +
              (X ^ d.val : Polynomial ℂ).natDegree := natDegree_mul_le
        _ ≤ (sSel.natDegree + ((1 - 2 * X : Polynomial ℂ) ^ (regWidth U i - d.val)).natDegree) +
              d.val := Nat.add_le_add natDegree_mul_le (by simp)
        _ ≤ (23 + (regWidth U i - d.val) * 1) + d.val :=
              Nat.add_le_add_right (Nat.add_le_add hsSel_deg (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd1))) _
        _ = 23 + regWidth U i := by omega
    have h24k : 23 + regWidth U i ≤ 24 * k := by dsimp [k]; omega
    exact le_trans hdeg_g h24k
  choose T_reg hT_hom hT_eval using hT_ex
  let Wreg (i : Fin 5) (d : Fin (regWidth U i + 1)) : Polynomial ℂ :=
    MvPolynomial.aeval ![A_reg xStar i, B_reg xStar i] (T_reg i d)
  refine ⟨Wreg, ?_, ?_, ?_⟩
  · -- Degree bound: `≤ 12 * k_i`
    intro i d
    let k := (regWidth U i + 46) / 24
    have hhom := hT_hom i d
    have hexp := mv2_homogeneous_expand (T_reg i d) hhom
    change (MvPolynomial.aeval ![A_reg xStar i, B_reg xStar i] (T_reg i d)).natDegree ≤ 12 * k
    rw [hexp, map_sum]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (natDegree_mul_le).trans ?_
    refine (Nat.add_le_add (natDegree_mul_le) natDegree_pow_le).trans ?_
    calc (Polynomial.C _).natDegree + (A_reg xStar i ^ j).natDegree + (k - j) * (B_reg xStar i).natDegree
        ≤ 0 + j * (A_reg xStar i).natDegree + (k - j) * (B_reg xStar i).natDegree :=
          Nat.add_le_add_right (Nat.add_le_add (by simp) natDegree_pow_le) _
      _ ≤ 0 + j * 12 + (k - j) * 12 :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (A_reg_natDegree_le xStar i)) _)
            (Nat.mul_le_mul_left _ (B_reg_natDegree_le xStar i))
      _ = 12 * k := by omega
  · -- Value at `t = 0`
    intro i d
    have hev : (Wreg i d).eval 0 = MvPolynomial.aeval ![A_poly.eval xStar, B_poly.eval xStar] (T_reg i d) := by
      dsimp only [Wreg]
      change (Polynomial.aeval (0 : ℂ)) (MvPolynomial.aeval ![A_reg xStar i, B_reg xStar i] (T_reg i d)) = _
      rw [← AlgHom.comp_apply]
      congr 1; ext j; fin_cases j <;> simp [A_reg_eval_zero, B_reg_eval_zero]
    rw [hev]
    have hH_c24 : Hstar.coeff 24 = B_poly.eval xStar * a24 - A_poly.eval xStar * b24 := by
      simp only [Hstar, coeff_sub, coeff_C_mul]
      rw [show A_poly.coeff 24 = a24 by rw [← A_poly_natDegree, ← leadingCoeff, A_poly_leadingCoeff],
          show B_poly.coeff 24 = b24 by rw [← B_poly_natDegree, ← leadingCoeff, B_poly_leadingCoeff]]
    have hH_deg24 : Hstar.natDegree = 24 :=
      le_antisymm hHstar_deg (le_natDegree_of_ne_zero (by rw [hH_c24]; exact hℓ0))
    have hsplits : Hstar.Splits := IsAlgClosed.splits Hstar
    have hcard : Hstar.roots.card = 24 := by rw [← hH_deg24]; exact hsplits.natDegree_eq_card_roots.symm
    let eR : Fin 24 ≃ Fin Hstar.roots.toList.length := finCongr (by rw [Multiset.length_toList, hcard])
    let roots : Fin 24 → ℂ := fun r => Hstar.roots.toList.get (eR r)
    have hfac : Polynomial.C (B_poly.eval xStar) * A_poly.map (algebraMap ℂ ℂ) -
        Polynomial.C (A_poly.eval xStar) * B_poly.map (algebraMap ℂ ℂ) =
        Polynomial.C (B_poly.eval xStar * algebraMap ℂ ℂ a24 - A_poly.eval xStar * algebraMap ℂ ℂ b24) *
        ∏ r : Fin 24, (X - Polynomial.C (roots r)) := by
      simp only [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, Polynomial.map_id]
      change Hstar = _
      rw [hsplits.eq_prod_roots, leadingCoeff, hH_deg24, hH_c24]; congr 1
      rw [← Multiset.coe_toList Hstar.roots, Multiset.map_coe, Multiset.prod_coe]
      rw [show Hstar.roots.toList.map (fun a => X - C a) =
          List.ofFn (fun j : Fin Hstar.roots.toList.length => X - C (Hstar.roots.toList.get j)) by
        apply List.ext_getElem <;> simp]
      rw [List.prod_ofFn]
      exact (Fintype.prod_equiv eR _ _ (fun _ => rfl)).symm
    have hroots_mem : ∀ r : Fin 24, Hstar.eval (roots r) = 0 := fun r => by
      have hm := congr_arg (Polynomial.eval (roots r)) hfac
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hm
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _), mul_zero] at hm
      simpa [Hstar] using hm
    have hB_roots_ne : ∀ r : Fin 24, B_poly.eval (roots r) ≠ 0 := fun r hB0 => by
      have hr := hroots_mem r
      simp only [Hstar, eval_sub, eval_mul, eval_C, hB0, mul_zero, sub_zero] at hr
      have hA0 := (mul_eq_zero.mp hr).resolve_left hB_ne
      exact (AB_no_common_root (roots r)).elim (· hA0) (· hB0)
    have hT0 := (hT_eval i d (R := ℂ) (A_poly.eval xStar) (B_poly.eval xStar) roots hfac).1
      (fun r => (B_poly.eval (roots r))⁻¹)
      (fun r => by rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, eval₂_id]; exact mul_inv_cancel₀ (hB_roots_ne r))
      (isUnit_iff_ne_zero.mpr hB_ne) (isUnit_iff_ne_zero.mpr hℓ0)
    rw [hT0]
    -- Exactly one `r₀ : Fin 24` equals `xStar`!
    have hx_in : xStar ∈ Hstar.roots :=
      (Polynomial.mem_roots (by intro h; rw [h, coeff_zero] at hH_c24; exact hℓ0 hH_c24.symm)).mpr hHstar_root
    have hx_list : xStar ∈ Hstar.roots.toList := Multiset.mem_toList.mpr hx_in
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.mp hx_list
    let r₀ : Fin 24 := eR.symm j₀
    have hr₀ : roots r₀ = xStar := by simpa [roots, r₀, List.get_eq_getElem] using hj₀
    rw [Finset.sum_eq_single r₀]
    · simp only [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, eval₂_id, hr₀, eval_mul, eval_pow, eval_sub, eval_one, eval_ofNat, eval_X, hsSel_at, one_mul]
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hB_ne, one_pow, mul_one]
    · intro r _ hne
      have hneq : roots r ≠ xStar := fun heq => by
        have hnodup_x : Hstar.roots.count xStar = 1 := by
          have h1 : qSel.eval xStar ≠ 0 := hqSel_ev
          rw [hqSel, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero xStar) hqSel_ne),
              Polynomial.roots_X_sub_C, Multiset.count_add, Multiset.count_singleton_self]
          have hc0 : qSel.roots.count xStar = 0 :=
            Multiset.count_eq_zero.mpr fun hm => h1 (Polynomial.isRoot_of_mem_roots hm)
          omega
        have hcount_list : Hstar.roots.toList.count xStar = 1 := by
          rw [← Multiset.coe_count, Multiset.coe_toList]; exact hnodup_x
        have hget1 : Hstar.roots.toList.get (eR r) = xStar := heq
        have hget2 : Hstar.roots.toList.get (eR r₀) = xStar := hr₀
        have heq_j : eR r = eR r₀ := by
          by_contra hjeq
          have h2 : 2 ≤ Hstar.roots.toList.count xStar := by
            have hle : ({eR r, eR r₀} : Finset (Fin Hstar.roots.toList.length)).card ≤
                (Finset.univ.filter (fun j : Fin Hstar.roots.toList.length => Hstar.roots.toList.get j = xStar)).card :=
              Finset.card_le_card fun j hj => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget1⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget2⟩
            rw [Finset.card_pair hjeq] at hle
            have hcard_eq : (Finset.univ.filter (fun j : Fin Hstar.roots.toList.length =>
                Hstar.roots.toList.get j = xStar)).card = Hstar.roots.toList.count xStar := by
              clear hle hget1 hget2 hjeq
              induction Hstar.roots.toList with
              | nil => simp
              | cons a l ih =>
                rw [List.count_cons]
                have hsplit : (Finset.univ.filter (fun j : Fin (a :: l).length => (a :: l).get j = xStar)).card =
                    (if a = xStar then 1 else 0) +
                    (Finset.univ.filter (fun j : Fin l.length => l.get j = xStar)).card := by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
                  change (∑ j : Fin (l.length + 1), if (a :: l).get j = xStar then 1 else 0) = _
                  rw [Fin.sum_univ_succ]; simp; rfl
                rw [hsplit, ih]
                by_cases hax : a = xStar <;> simp [hax, add_comm]
            omega
          omega
        exact hne (eR.injective heq_j)
      simp only [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, eval₂_id, eval_mul, hsSel_other (roots r) (hroots_mem r) hneq, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Expansion near each node `node : Fin 7` in `PowerSeries ℂ`
    intro node i
    let aNode : ℂ := ((node.val + 1 : ℕ) : ℂ)
    have haNode_ne : aNode ≠ 0 := by dsimp [aNode]; exact Nat.cast_ne_zero.mpr (by omega)
    have hshift_eval : ∀ (d : Fin (regWidth U i + 1)),
        (((Wreg i d).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
        MvPolynomial.aeval ![(((A_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ),
                             (((B_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ)] (T_reg i d) := by
      intro d
      dsimp only [Wreg]
      have h1 : ∀ p : Polynomial ℂ,
          ((p.comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
          Polynomial.aeval (PowerSeries.C aNode + PowerSeries.X) p := fun p => by
        induction p using Polynomial.induction_on with
        | C c => simp [Polynomial.C_comp]
        | add p q ihp ihq => rw [Polynomial.add_comp, Polynomial.coe_add, map_add, ihp, ihq]
        | monomial n c ih =>
          simp only [pow_succ, ← mul_assoc] at ih ⊢
          rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.coe_mul, map_mul, ih,
              Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X, Polynomial.aeval_X]
      rw [h1]
      change ((Polynomial.aeval (PowerSeries.C aNode + PowerSeries.X)).comp
        (MvPolynomial.aeval ![A_reg xStar i, B_reg xStar i])) (T_reg i d) = _
      congr 1; ext j; fin_cases j <;> simp [h1]
    by_cases hPnode : node ∈ pauliNodes i
    · -- Pauli node: `A_reg(aNode + s) = s^4 * atilde`, `B_reg(aNode + s) = btilde`
      let atilde : PowerSeries ℂ :=
        PowerSeries.C (A_poly.eval xStar * (-aNode⁻¹) ^ 4) *
        ∏ j ∈ (pauliNodes i).erase node,
          (1 - PowerSeries.C (((j.val + 1 : ℕ) : ℂ)⁻¹) * (PowerSeries.C aNode + PowerSeries.X)) ^ 4
      let btilde : PowerSeries ℂ :=
        PowerSeries.C (B_poly.eval xStar) *
        ∏ j ∈ (pauliNodes i)ᶜ,
          (1 - PowerSeries.C (((j.val + 1 : ℕ) : ℂ)⁻¹) * (PowerSeries.C aNode + PowerSeries.X)) ^ 3
      have hA_ps : (((A_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
          PowerSeries.X ^ 4 * atilde := by
        unfold A_reg
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
            ← Finset.mul_prod_erase _ _ hPnode, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hlin : (1 - C aNode⁻¹ * (C aNode + X) : Polynomial ℂ) = C (-aNode⁻¹) * X := by
          rw [mul_add, ← map_mul, inv_mul_cancel₀ haNode_ne, map_one, map_neg]; ring
        rw [hlin, mul_pow, ← map_pow]
        simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
          atilde, map_mul]
        have hpr : ((∏ j ∈ (pauliNodes i).erase node, ((1 - C ((j.val + 1 : ℕ) : ℂ)⁻¹ * X) ^ 4).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
            ∏ j ∈ (pauliNodes i).erase node,
              (1 - PowerSeries.C ((j.val + 1 : ℕ) : ℂ)⁻¹ * (PowerSeries.C aNode + PowerSeries.X)) ^ 4 := by
          change Polynomial.coeToPowerSeries.ringHom _ = _
          rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by
            simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.pow_comp, Polynomial.sub_comp,
              Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
              Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
              Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X]
        rw [hpr]; ring
      have hB_ps : (((B_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) = btilde := by
        unfold B_reg
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.coe_mul, Polynomial.coe_C]
        change PowerSeries.C (B_poly.eval xStar) *
          (Polynomial.coeToPowerSeries.ringHom (∏ j ∈ (pauliNodes i)ᶜ, ((1 - C ((j.val + 1 : ℕ) : ℂ)⁻¹ * X) ^ 3).comp (C aNode + X))) = btilde
        rw [map_prod]; congr 1
        refine Finset.prod_congr rfl fun j _ => by
          simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
            Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X]
      have ha0 : PowerSeries.constantCoeff atilde ≠ 0 := by
        simp only [atilde, map_mul, map_pow, map_neg, map_inv₀, map_prod, map_sub, map_one, map_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        refine mul_ne_zero (mul_ne_zero hA_ne (pow_ne_zero 4 (neg_ne_zero.mpr (inv_ne_zero haNode_ne)))) ?_
        refine Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero 4 ?_
        have hne : j ≠ node := (Finset.mem_erase.mp hj).1
        have hdiff : ((j.val + 1 : ℕ) : ℂ) ≠ aNode := by
          dsimp [aNode]; exact_mod_cast (show j.val + 1 ≠ node.val + 1 by omega)
        have hne0 : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j.val + 1 ≠ 0)
        intro hz
        exact hdiff (by
          have := mul_left_cancel₀ (inv_ne_zero hne0)
            (show ((j.val + 1 : ℕ) : ℂ)⁻¹ * aNode = ((j.val + 1 : ℕ) : ℂ)⁻¹ * ((j.val + 1 : ℕ) : ℂ) by
              rw [inv_mul_cancel₀ hne0]; linear_combination -hz)
          exact this.symm)
      have hb0 : PowerSeries.constantCoeff btilde ≠ 0 := by
        simp only [btilde, map_mul, map_prod, map_pow, map_sub, map_one, map_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        refine mul_ne_zero hB_ne (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero 3 ?_)
        have hne : j ≠ node := fun heq => (Finset.mem_compl.mp hj) (heq ▸ hPnode)
        have hdiff : ((j.val + 1 : ℕ) : ℂ) ≠ aNode := by
          dsimp [aNode]; exact_mod_cast (show j.val + 1 ≠ node.val + 1 by omega)
        have hne0 : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j.val + 1 ≠ 0)
        intro hz
        exact hdiff (by
          have := mul_left_cancel₀ (inv_ne_zero hne0)
            (show ((j.val + 1 : ℕ) : ℂ)⁻¹ * aNode = ((j.val + 1 : ℕ) : ℂ)⁻¹ * ((j.val + 1 : ℕ) : ℂ) by
              rw [inv_mul_cancel₀ hne0]; linear_combination -hz)
          exact this.symm)
      obtain ⟨roots, invB, pIdx, hrc, hinvB, hfac⟩ := pauli_node_24_branches atilde btilde ha0 hb0
      have hbu : IsUnit btilde := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb0)
      have hℓu : IsUnit (btilde * algebraMap ℂ (PowerSeries ℂ) a24 -
          (PowerSeries.X ^ 4 * atilde) * algebraMap ℂ (PowerSeries ℂ) b24) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 4 ≠ 0),
          zero_mul, sub_zero]
        exact mul_ne_zero hb0 a24_ne_zero
      let k := (regWidth U i + 46) / 24
      refine ⟨fun r => btilde ^ k * sSel.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * (invB r) ^ k,
              roots, by rw [ite_eq_left hPnode]; exact ⟨pIdx, hrc⟩, fun d => ?_⟩
      rw [hshift_eval d, hA_ps, hB_ps, (hT_eval i d (PowerSeries.X ^ 4 * atilde) btilde roots hfac).1 invB hinvB hbu hℓu,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_ofNat, eval₂_X]; ring
    · -- Face node: `A_reg(aNode + s) = atilde`, `B_reg(aNode + s) = s^3 * btilde`
      let atilde : PowerSeries ℂ :=
        PowerSeries.C (A_poly.eval xStar) *
        ∏ j ∈ pauliNodes i,
          (1 - PowerSeries.C (((j.val + 1 : ℕ) : ℂ)⁻¹) * (PowerSeries.C aNode + PowerSeries.X)) ^ 4
      let btilde : PowerSeries ℂ :=
        PowerSeries.C (B_poly.eval xStar * (-aNode⁻¹) ^ 3) *
        ∏ j ∈ (pauliNodes i)ᶜ.erase node,
          (1 - PowerSeries.C (((j.val + 1 : ℕ) : ℂ)⁻¹) * (PowerSeries.C aNode + PowerSeries.X)) ^ 3
      have hFnode : node ∈ (pauliNodes i)ᶜ := Finset.mem_compl.mpr hPnode
      have hA_ps : (((A_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) = atilde := by
        unfold A_reg
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.coe_mul, Polynomial.coe_C]
        change PowerSeries.C (A_poly.eval xStar) *
          (Polynomial.coeToPowerSeries.ringHom (∏ j ∈ pauliNodes i, ((1 - C ((j.val + 1 : ℕ) : ℂ)⁻¹ * X) ^ 4).comp (C aNode + X))) = atilde
        rw [map_prod]; congr 1
        refine Finset.prod_congr rfl fun j _ => by
          simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
            Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X]
      have hB_ps : (((B_reg xStar i).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
          PowerSeries.X ^ 3 * btilde := by
        unfold B_reg
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
            ← Finset.mul_prod_erase _ _ hFnode, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hlin : (1 - C aNode⁻¹ * (C aNode + X) : Polynomial ℂ) = C (-aNode⁻¹) * X := by
          rw [mul_add, ← map_mul, inv_mul_cancel₀ haNode_ne, map_one, map_neg]; ring
        rw [hlin, mul_pow, ← map_pow]
        simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
          btilde, map_mul]
        have hpr : ((∏ j ∈ (pauliNodes i)ᶜ.erase node, ((1 - C ((j.val + 1 : ℕ) : ℂ)⁻¹ * X) ^ 3).comp (C aNode + X) : Polynomial ℂ) : PowerSeries ℂ) =
            ∏ j ∈ (pauliNodes i)ᶜ.erase node,
              (1 - PowerSeries.C ((j.val + 1 : ℕ) : ℂ)⁻¹ * (PowerSeries.C aNode + PowerSeries.X)) ^ 3 := by
          change Polynomial.coeToPowerSeries.ringHom _ = _
          rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by
            simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.pow_comp, Polynomial.sub_comp,
              Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
              Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
              Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X]
        rw [hpr]; ring
      have ha0 : PowerSeries.constantCoeff atilde ≠ 0 := by
        simp only [atilde, map_mul, map_prod, map_pow, map_sub, map_one, map_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        refine mul_ne_zero hA_ne (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero 4 ?_)
        have hne : j ≠ node := fun heq => hPnode (heq ▸ hj)
        have hdiff : ((j.val + 1 : ℕ) : ℂ) ≠ aNode := by
          dsimp [aNode]; exact_mod_cast (show j.val + 1 ≠ node.val + 1 by omega)
        have hne0 : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j.val + 1 ≠ 0)
        intro hz
        exact hdiff (by
          have := mul_left_cancel₀ (inv_ne_zero hne0)
            (show ((j.val + 1 : ℕ) : ℂ)⁻¹ * aNode = ((j.val + 1 : ℕ) : ℂ)⁻¹ * ((j.val + 1 : ℕ) : ℂ) by
              rw [inv_mul_cancel₀ hne0]; linear_combination -hz)
          exact this.symm)
      have hb0 : PowerSeries.constantCoeff btilde ≠ 0 := by
        simp only [btilde, map_mul, map_pow, map_neg, map_inv₀, map_prod, map_sub, map_one, map_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        refine mul_ne_zero (mul_ne_zero hB_ne (pow_ne_zero 3 (neg_ne_zero.mpr (inv_ne_zero haNode_ne)))) ?_
        refine Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero 3 ?_
        have hne : j ≠ node := (Finset.mem_erase.mp hj).1
        have hdiff : ((j.val + 1 : ℕ) : ℂ) ≠ aNode := by
          dsimp [aNode]; exact_mod_cast (show j.val + 1 ≠ node.val + 1 by omega)
        have hne0 : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j.val + 1 ≠ 0)
        intro hz
        exact hdiff (by
          have := mul_left_cancel₀ (inv_ne_zero hne0)
            (show ((j.val + 1 : ℕ) : ℂ)⁻¹ * aNode = ((j.val + 1 : ℕ) : ℂ)⁻¹ * ((j.val + 1 : ℕ) : ℂ) by
              rw [inv_mul_cancel₀ hne0]; linear_combination -hz)
          exact this.symm)
      obtain ⟨roots, invA, fIdx, hrc, hinvA, hfac⟩ := face_node_24_branches atilde btilde ha0 hb0
      have hau : IsUnit atilde := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha0)
      have hℓu : IsUnit ((PowerSeries.X ^ 3 * btilde) * algebraMap ℂ (PowerSeries ℂ) a24 -
          atilde * algebraMap ℂ (PowerSeries ℂ) b24) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 3 ≠ 0),
          zero_mul, zero_sub, neg_eq_zero]
        rw [show algebraMap ℂ (PowerSeries ℂ) b24 = PowerSeries.C b24 from rfl, PowerSeries.constantCoeff_C]
        exact neg_ne_zero.mpr (mul_ne_zero ha0 b24_ne_zero)
      let k := (regWidth U i + 46) / 24
      refine ⟨fun r => atilde ^ k * sSel.eval₂ (algebraMap ℂ (PowerSeries ℂ)) (roots r) * (invA r) ^ k,
              roots, by rw [ite_eq_right hPnode]; exact ⟨fIdx, hrc⟩, fun d => ?_⟩
      rw [hshift_eval d, hA_ps, hB_ps, (hT_eval i d atilde (PowerSeries.X ^ 3 * btilde) roots hfac).2 invA hinvA hau hℓu,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_ofNat, eval₂_X]; ring

end PC000294.Trace
end


-- ===== Part E: Rational pure-tail mask layout density bound (sec:density) =====
section

open scoped BigOperators
open Finset

namespace PC000294.Density

/-! ## Section 1: Constants and Scalar Functions -/

noncomputable def qC : ℝ := 19 / 25
noncomputable def cC : ℝ := 17 / 1000
noncomputable def etaC : ℝ := 1 / 1000
noncomputable def invQC : ℝ := 25 / 19

lemma qC_pos : 0 < qC := by unfold qC; norm_num
lemma qC_lt_one : qC < 1 := by unfold qC; norm_num
lemma invQC_eq : invQC = 1 / qC := by unfold invQC qC; norm_num
lemma one_sub_cC : 1 - cC = (983 / 1000 : ℝ) := by unfold cC; norm_num

noncomputable def H_fn (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

noncomputable def F_poly (x : ℝ) : ℝ :=
  x * ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ)

noncomputable def F_fn (x : ℝ) : ℝ :=
  -(1 - x) * Real.log (1 - x) + F_poly x

noncomputable def pTail (k : ℕ) : ℝ :=
  if 9 ≤ k ∧ k ≤ 1999 then 8 / ((k : ℝ) * ((k : ℝ) - 1))
  else if k = 2000 then 8 / 1999
  else 0

noncomputable def A_fn (k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * x * (1 - x) ^ (k - 1)

noncomputable def tailHit (x : ℝ) : ℝ :=
  ∑ k ∈ Icc (9 : ℕ) 2000, pTail k * A_fn k x

noncomputable def P_fn (V W u v : ℝ) : ℝ :=
  (1 - u) * (1 - v) + qC * V * u * (1 - v) + qC * W * v * (1 - u) + V * W * u * v

noncomputable def R_fn (W v : ℝ) : ℝ :=
  (1 - v) ^ 2 + 2 * qC * W * v * (1 - v) + W ^ 2 * v ^ 2

noncomputable def h_fn (U0 w : ℝ) : ℝ := 1 - w + U0 * w

noncomputable def S_fn (U0 w : ℝ) : ℝ :=
  (h_fn U0 w) ^ 7 - 7 * (1 - qC) * U0 * w * (1 - w) ^ 6

noncomputable def D_fn (z x : ℝ) : ℝ :=
  z * Real.log (z / x) + (1 - z) * Real.log ((1 - z) / (1 - x))

noncomputable def u_of (x t : ℝ) : ℝ := x + 3 * t / 5
noncomputable def v_of (x t : ℝ) : ℝ := x - 2 * t / 5
noncomputable def w_of (x t : ℝ) : ℝ := x - 4 * t / 35

noncomputable def g_fn (U0 V W x t : ℝ) : ℝ :=
  let u := u_of x t
  let v := v_of x t
  let w := w_of x t
  4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) + (3 / 5) * Real.log (S_fn U0 w)
    - 4 * u * Real.log V - 6 * v * Real.log W - (21 / 5) * w * Real.log U0
    + (2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u

noncomputable def G_fn (U0 V W x t : ℝ) : ℝ :=
  g_fn U0 V W x t - (2 / 5) * D_fn (u_of x t) x - (3 / 5) * D_fn (v_of x t) x

noncomputable def P_u_fn (V W v : ℝ) : ℝ :=
  (qC * V - 1) * (1 - v) + W * (V - qC) * v

noncomputable def P_v_fn (V W u : ℝ) : ℝ :=
  (qC * W - 1) * (1 - u) + V * (W - qC) * u

noncomputable def R_v_fn (W v : ℝ) : ℝ :=
  2 * (qC * W - 1) * (1 - v) + 2 * W * (W - qC) * v

noncomputable def S_w_fn (U0 w : ℝ) : ℝ :=
  7 * (U0 - 1) * (h_fn U0 w) ^ 6 - 7 * (1 - qC) * U0 * (1 - w) ^ 5 * (1 - 7 * w)

noncomputable def S_ww_fn (U0 w : ℝ) : ℝ :=
  42 * (U0 - 1) ^ 2 * (h_fn U0 w) ^ 5 + 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w)

noncomputable def au_fn (lam0 x : ℝ) : ℝ := 1 + (3 * lam0 / 5) * (1 - x)
noncomputable def bu_fn (lam0 x : ℝ) : ℝ := 1 - (3 * lam0 / 5) * x
noncomputable def av_fn (lam0 x : ℝ) : ℝ := 1 - (2 * lam0 / 5) * (1 - x)
noncomputable def bv_fn (lam0 x : ℝ) : ℝ := 1 + (2 * lam0 / 5) * x

noncomputable def dG_t_fn (lam0 U0 V W x : ℝ) : ℝ :=
  let t0 := lam0 * x * (1 - x)
  let u := u_of x t0
  let v := v_of x t0
  let w := w_of x t0
  4 * ((3 / 5) * P_u_fn V W v - (2 / 5) * P_v_fn V W u) / P_fn V W u v
    + (-2 / 5) * R_v_fn W v / R_fn W v
    + (3 / 5) * (-4 / 35) * S_w_fn U0 w / S_fn U0 w
    - (12 / 5) * Real.log V + (12 / 5) * Real.log W + (12 / 25) * Real.log U0
    + (6 / 25) * Real.log qC + (18 / 5) * etaC * (invQC - 1)
    - (6 / 25) * (Real.log (au_fn lam0 x) - Real.log (bu_fn lam0 x))
    + (6 / 25) * (Real.log (av_fn lam0 x) - Real.log (bv_fn lam0 x))

noncomputable def FG_fn (lam0 U0 V W x : ℝ) : ℝ :=
  let t0 := lam0 * x * (1 - x)
  let u := u_of x t0
  let v := v_of x t0
  let w := w_of x t0
  F_fn x
    + 4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) + (3 / 5) * Real.log (S_fn U0 w)
    - 4 * u * Real.log V - 6 * v * Real.log W - (21 / 5) * w * Real.log U0
    + (2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u
    - (2 / 5) * (u * Real.log (au_fn lam0 x) + (1 - u) * Real.log (bu_fn lam0 x))
    - (3 / 5) * (v * Real.log (av_fn lam0 x) + (1 - v) * Real.log (bv_fn lam0 x))

noncomputable def B_fn (lam0 U0 V W x : ℝ) : ℝ :=
  FG_fn lam0 U0 V W x + (125 / 24) * x * (1 - x) * (dG_t_fn lam0 U0 V W x) ^ 2

/-! ## Section 2: Rational Log Enclosure -/

private lemma abs_log_artanh_sub_le {t : ℝ} (ht : |t| ≤ 1 / 5) :
    |Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)| ≤ 1 / 200000 := by
  let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
  have hderiv : ∀ s : ℝ, |s| < 1 → HasDerivAt f (2 * s ^ 6 / (1 - s ^ 2)) s := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
    have h2 : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
    have hd_num : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    have hd_den : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hd_div : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) s :=
      hd_num.div hd_den (ne_of_gt h2)
    have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) / ((1 + s) / (1 - s))) s :=
      hd_div.log (ne_of_gt (div_pos h1 h2))
    have hd_poly : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5))
        (2 * (1 + s ^ 2 + s ^ 4)) s := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s :=
        ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (s ^ 4) s :=
        ((hasDerivAt_pow 5 s).div_const 5).congr_deriv (by norm_num)
      exact (((hasDerivAt_id s).add h1).add h2).const_mul 2 |>.congr_deriv (by ring)
    convert hd_log.sub hd_poly using 1
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [h1, h2]
    field_simp [ne_of_gt h1, ne_of_gt h2, h1s2]
    ring
  have hnonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 5 → 0 ≤ f s ∧ f s ≤ 1 / 200000 := by
    intro s hs0 hs1
    have hcont_f : ContinuousOn f (Set.Icc 0 (1 / 5)) := fun x hx =>
      (hderiv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).continuousAt.continuousWithinAt
    have hmono_f : MonotoneOn f (Set.Icc 0 (1 / 5)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) hcont_f
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).deriv]
        have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact div_nonneg (by positivity) hx2.le
    let g : ℝ → ℝ := fun x => (25 / 84) * x ^ 7 - f x
    have hcont_g : ContinuousOn g (Set.Icc 0 (1 / 5)) :=
      (continuousOn_const.mul (continuousOn_pow 7)).sub hcont_f
    have hmono_g : MonotoneOn g (Set.Icc 0 (1 / 5)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) hcont_g
      · intro x hx; rw [interior_Icc] at hx
        exact (((hasDerivAt_pow 7 x).const_mul (25 / 84)).sub
          (hderiv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]))).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hdg : HasDerivAt g ((25 / 12) * x ^ 6 - 2 * x ^ 6 / (1 - x ^ 2)) x := by
          have h := ((hasDerivAt_pow 7 x).const_mul (25 / 84)).sub
            (hderiv x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]))
          convert h using 1; ring
        rw [hdg.deriv]
        have hx2 : 24 / 25 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hx6 : 0 ≤ x ^ 6 := by positivity
        have : 2 * x ^ 6 / (1 - x ^ 2) ≤ 2 * x ^ 6 / (24 / 25) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hx2
        linarith
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hlo : 0 ≤ f s := by
      rw [← hf0]
      exact hmono_f ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    have hhi1 : 0 ≤ g s := by
      rw [← hg0]
      exact hmono_g ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    have hs7 : s ^ 7 ≤ (1 / 5 : ℝ) ^ 7 := pow_le_pow_left₀ hs0 hs1 7
    exact ⟨hlo, by dsimp [g] at hhi1; linarith⟩
  change |f t| ≤ 1 / 200000
  by_cases hts : 0 ≤ t
  · have ⟨h1, h2⟩ := hnonneg t hts (abs_le.mp ht).2
    rw [abs_of_nonneg h1]; exact h2
  · push Not at hts
    have hodd : f t = -f (-t) := by
      simp only [f]
      have h1 : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
      have h2 : 0 < 1 - t := by linarith
      have : (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ := by
        field_simp [ne_of_gt h1, ne_of_gt h2]; ring
      rw [this, Real.log_inv]; ring
    have ⟨h1, h2⟩ := hnonneg (-t) (by linarith) (by linarith [(abs_le.mp ht).1])
    rw [hodd, abs_neg, abs_of_nonneg h1]; exact h2

private lemma log_bounds_of_t {r : ℝ} (k : ℤ) (t_lo t_hi lb ub : ℝ)
    (hr : 0 < r)
    (ht_lo : -1 / 5 ≤ t_lo) (ht_hi : t_hi ≤ 1 / 5) (ht_ord : t_lo ≤ t_hi)
    (hm_lo : (1 + t_lo) / (1 - t_lo) ≤ r * (2 : ℝ) ^ (-k))
    (hm_hi : r * (2 : ℝ) ^ (-k) ≤ (1 + t_hi) / (1 - t_hi))
    (hlb : lb ≤ (if 0 ≤ k then (k : ℝ) * (6931471803 / 10 ^ 10) else (k : ℝ) * (6931471808 / 10 ^ 10))
      + 2 * (t_lo + t_lo ^ 3 / 3 + t_lo ^ 5 / 5) - 1 / 200000)
    (hub : (if 0 ≤ k then (k : ℝ) * (6931471808 / 10 ^ 10) else (k : ℝ) * (6931471803 / 10 ^ 10))
      + 2 * (t_hi + t_hi ^ 3 / 3 + t_hi ^ 5 / 5) + 1 / 200000 ≤ ub) :
    lb ≤ Real.log r ∧ Real.log r ≤ ub := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
  have hlog_eq : Real.log r = (k : ℝ) * Real.log 2 + Real.log (r * (2 : ℝ) ^ (-k)) := by
    rw [Real.log_mul (ne_of_gt hr) (ne_of_gt h2pos), Real.log_zpow]
    push_cast; ring
  have h1lo : 0 < (1 + t_lo) / (1 - t_lo) := div_pos (by linarith) (by linarith)
  have hlog_lo_m : Real.log ((1 + t_lo) / (1 - t_lo)) ≤ Real.log (r * (2 : ℝ) ^ (-k)) :=
    Real.log_le_log h1lo hm_lo
  have hlog_hi_m : Real.log (r * (2 : ℝ) ^ (-k)) ≤ Real.log ((1 + t_hi) / (1 - t_hi)) :=
    Real.log_le_log (mul_pos hr h2pos) hm_hi
  have he_lo := abs_log_artanh_sub_le (show |t_lo| ≤ 1 / 5 by rw [abs_le]; constructor <;> linarith)
  have he_hi := abs_log_artanh_sub_le (show |t_hi| ≤ 1 / 5 by rw [abs_le]; constructor <;> linarith)
  have hln2_lo : (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln2_hi : Real.log 2 ≤ (6931471808 / 10 ^ 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hk_lo : (if 0 ≤ k then (k : ℝ) * (6931471803 / 10 ^ 10) else (k : ℝ) * (6931471808 / 10 ^ 10))
      ≤ (k : ℝ) * Real.log 2 := by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left hln2_lo (by exact_mod_cast hk)
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hk))
      exact mul_le_mul_of_nonpos_left hln2_hi this
  have hk_hi : (k : ℝ) * Real.log 2 ≤
      (if 0 ≤ k then (k : ℝ) * (6931471808 / 10 ^ 10) else (k : ℝ) * (6931471803 / 10 ^ 10)) := by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left hln2_hi (by exact_mod_cast hk)
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hk))
      exact mul_le_mul_of_nonpos_left hln2_lo this
  constructor
  · linarith [(abs_le.mp he_lo).1]
  · linarith [(abs_le.mp he_hi).2]

private lemma log_bounds_at (r : ℝ) (k : ℤ) (t_lo t_hi lb ub : ℝ)
    (hr : 0 < r)
    (ht_lo : -1 / 5 ≤ t_lo) (ht_hi : t_hi ≤ 1 / 5) (ht_ord : t_lo ≤ t_hi)
    (hm_lo : (1 + t_lo) / (1 - t_lo) ≤ r * (2 : ℝ) ^ (-k))
    (hm_hi : r * (2 : ℝ) ^ (-k) ≤ (1 + t_hi) / (1 - t_hi))
    (hlb : lb ≤ (if 0 ≤ k then (k : ℝ) * (6931471803 / 10 ^ 10) else (k : ℝ) * (6931471808 / 10 ^ 10))
      + 2 * (t_lo + t_lo ^ 3 / 3 + t_lo ^ 5 / 5) - 1 / 200000)
    (hub : (if 0 ≤ k then (k : ℝ) * (6931471808 / 10 ^ 10) else (k : ℝ) * (6931471803 / 10 ^ 10))
      + 2 * (t_hi + t_hi ^ 3 / 3 + t_hi ^ 5 / 5) + 1 / 200000 ≤ ub)
    {x : ℝ} (hx : x = r) :
    lb ≤ Real.log x ∧ Real.log x ≤ ub :=
  hx ▸ log_bounds_of_t k t_lo t_hi lb ub hr ht_lo ht_hi ht_ord hm_lo hm_hi hlb hub

private lemma log_q_bounds :
    (-13723 / 50000 : ℝ) ≤ Real.log qC ∧ Real.log qC ≤ (-13721 / 50000 : ℝ) := by
  unfold qC
  exact log_bounds_of_t 0 (-13637 / 100000) (-3409 / 25000)
    (-13723 / 50000) (-13721 / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Section 3: Generic Interval Certificate Verifier -/

private lemma mul_mem_Icc {a a0 a1 b b0 b1 lo hi : ℝ}
    (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1)
    (hlo : lo ≤ a0 * b0 ∧ lo ≤ a0 * b1 ∧ lo ≤ a1 * b0 ∧ lo ≤ a1 * b1)
    (hhi : a0 * b0 ≤ hi ∧ a0 * b1 ≤ hi ∧ a1 * b0 ≤ hi ∧ a1 * b1 ≤ hi) :
    lo ≤ a * b ∧ a * b ≤ hi := by
  have h1 : (a - a0) * (b - b0) ≥ 0 := mul_nonneg (by linarith [ha.1]) (by linarith [hb.1])
  have h2 : (a1 - a) * (b1 - b) ≥ 0 := mul_nonneg (by linarith [ha.2]) (by linarith [hb.2])
  have h3 : (a - a0) * (b1 - b) ≥ 0 := mul_nonneg (by linarith [ha.1]) (by linarith [hb.2])
  have h4 : (a1 - a) * (b - b0) ≥ 0 := mul_nonneg (by linarith [ha.2]) (by linarith [hb.1])
  by_cases haeq : a0 = a1
  · have ha_eq : a = a0 := le_antisymm (haeq ▸ ha.2) ha.1
    rw [ha_eq]
    by_cases ha0 : 0 ≤ a0
    · constructor <;> nlinarith [hb.1, hb.2, hlo.1, hlo.2.1, hhi.1, hhi.2.1]
    · constructor <;> nlinarith [hb.1, hb.2, hlo.1, hlo.2.1, hhi.1, hhi.2.1]
  · have hda : 0 < a1 - a0 := sub_pos.mpr (lt_of_le_of_ne (le_trans ha.1 ha.2) haeq)
    by_cases hbeq : b0 = b1
    · have hb_eq : b = b0 := le_antisymm (hbeq ▸ hb.2) hb.1
      rw [hb_eq]
      by_cases hb0 : 0 ≤ b0
      · constructor <;> nlinarith [ha.1, ha.2, hlo.1, hlo.2.2.1, hhi.1, hhi.2.2.1]
      · constructor <;> nlinarith [ha.1, ha.2, hlo.1, hlo.2.2.1, hhi.1, hhi.2.2.1]
    · have hdb : 0 < b1 - b0 := sub_pos.mpr (lt_of_le_of_ne (le_trans hb.1 hb.2) hbeq)
      have hab : (a1 - a0) * (b1 - b0) * (a * b) =
          (a1 - a) * (b1 - b) * (a0 * b0) + (a1 - a) * (b - b0) * (a0 * b1) +
          (a - a0) * (b1 - b) * (a1 * b0) + (a - a0) * (b - b0) * (a1 * b1) := by ring
      have hpos : 0 < (a1 - a0) * (b1 - b0) := mul_pos hda hdb
      have hsum : (a1 - a) * (b1 - b) + (a1 - a) * (b - b0) +
          (a - a0) * (b1 - b) + (a - a0) * (b - b0) = (a1 - a0) * (b1 - b0) := by ring
      constructor
      · nlinarith [h1, h2, h3, h4, hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2, hab, hsum, hpos]
      · nlinarith [h1, h2, h3, h4, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2, hab, hsum, hpos]

private lemma taylor_upper_of_d2 {f f' f'' : ℝ → ℝ} {a b z M2 : ℝ}
    (hz : z ∈ Set.Icc a b) (_hM2 : 0 ≤ M2)
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, f'' x ≤ M2)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x ≤ f z + f' z * (x - z) + M2 / 2 * (x - z) ^ 2 := by
  let φ : ℝ → ℝ := fun t => f z + f' z * (t - z) + M2 / 2 * (t - z) ^ 2 - f t
  let φ' : ℝ → ℝ := fun t => f' z + M2 * (t - z) - f' t
  have hφd1 : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => f z + f' z * (s - z)) (f' z) t := by
      simpa using (((hasDerivAt_id t).sub_const z).const_mul (f' z)).const_add (f z)
    have h2 : HasDerivAt (fun s : ℝ => M2 / 2 * (s - z) ^ 2) (M2 * (t - z)) t := by
      have hsq := ((hasDerivAt_id t).sub_const z).pow 2
      have hm := hsq.const_mul (M2 / 2)
      exact hm.congr_deriv (by norm_num; ring)
    exact (h1.add h2).sub (hd1 t ht)
  have hφd2 : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (M2 - f'' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => f' z + M2 * (s - z)) M2 t := by
      simpa using (((hasDerivAt_id t).sub_const z).const_mul M2).const_add (f' z)
    exact h1.sub (hd2 t ht)
  have hφ'_mono : MonotoneOn φ' (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hφd2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφd2 t (interior_subset ht)).deriv]
      linarith [hbound t (interior_subset ht)]
  have hφ'_z : φ' z = 0 := by simp [φ']
  have hφ_z : φ z = 0 := by simp [φ]
  have hnonneg : 0 ≤ φ x := by
    rcases le_total z x with hzx | hxz
    · have hmono : MonotoneOn φ (Set.Icc z x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc z x)
        · exact fun t ht => (hφd1 t ⟨le_trans hz.1 ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt
        · exact fun t ht => (hφd1 t ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc a b := ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩
          rw [(hφd1 t ht').deriv, ← hφ'_z]
          exact hφ'_mono hz ht' (interior_subset ht).1
      rw [← hφ_z]
      exact hmono ⟨le_rfl, hzx⟩ ⟨hzx, le_rfl⟩ hzx
    · have hanti : AntitoneOn φ (Set.Icc x z) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x z)
        · exact fun t ht => (hφd1 t ⟨le_trans hx.1 ht.1, le_trans ht.2 hz.2⟩).continuousAt.continuousWithinAt
        · exact fun t ht => (hφd1 t ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Icc a b := ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩
          rw [(hφd1 t ht').deriv, ← hφ'_z]
          exact hφ'_mono ht' hz (interior_subset ht).2
      rw [← hφ_z]
      exact hanti ⟨le_rfl, hxz⟩ ⟨hxz, le_rfl⟩ hxz
  dsimp [φ] at hnonneg; linarith

private lemma lip_abs_of_deriv_le {f f' : ℝ → ℝ} {a b z M : ℝ}
    (hz : z ∈ Set.Icc a b) (_hM : 0 ≤ M)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc a b, |f' x| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x| ≤ |f z| + M * |x - z| := by
  have h1 : f x - f z ≤ M * |x - z| := by
    have hhi : f x ≤ f z + M * |x - z| := by
      rcases le_total z x with hzx | hxz
      · have hmono : MonotoneOn (fun t => f z + M * (t - z) - f t) (Set.Icc z x) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc z x)
          · exact fun t ht => ((hasDerivAt_const t (f z)).add (((hasDerivAt_id t).sub_const z).const_mul M) |>.sub
              (hd t ⟨le_trans hz.1 ht.1, le_trans ht.2 hx.2⟩)).continuousAt.continuousWithinAt
          · exact fun t ht => ((hasDerivAt_const t (f z)).add (((hasDerivAt_id t).sub_const z).const_mul M) |>.sub
              (hd t ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc a b := ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩
            have hd' : HasDerivAt (fun s => f z + M * (s - z) - f s) (M - f' t) t := by
              have h1 := ((hasDerivAt_id t).sub_const z).const_mul M |>.const_add (f z)
              exact (h1.sub (hd t ht')).congr_deriv (by ring)
            rw [hd'.deriv]; linarith [(abs_le.mp (hb t ht')).2]
        have := hmono ⟨le_rfl, hzx⟩ ⟨hzx, le_rfl⟩ hzx
        rw [abs_of_nonneg (sub_nonneg.mpr hzx)]; linarith
      · have hanti : AntitoneOn (fun t => f z + M * (z - t) - f t) (Set.Icc x z) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc x z)
          · exact fun t ht => ((hasDerivAt_const t (f z)).add (((hasDerivAt_const t z).sub (hasDerivAt_id t)).const_mul M) |>.sub
              (hd t ⟨le_trans hx.1 ht.1, le_trans ht.2 hz.2⟩)).continuousAt.continuousWithinAt
          · exact fun t ht => ((hasDerivAt_const t (f z)).add (((hasDerivAt_const t z).sub (hasDerivAt_id t)).const_mul M) |>.sub
              (hd t ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc a b := ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩
            have hd' : HasDerivAt (fun s => f z + M * (z - s) - f s) (-M - f' t) t := by
              have h1 := ((hasDerivAt_id t).const_sub z).const_mul M |>.const_add (f z)
              exact (h1.sub (hd t ht')).congr_deriv (by ring)
            rw [hd'.deriv]; linarith [(abs_le.mp (hb t ht')).1]
        have := hanti ⟨le_rfl, hxz⟩ ⟨hxz, le_rfl⟩ hxz
        rw [abs_of_nonpos (sub_nonpos.mpr hxz)]; linarith
    linarith
  have h2 : f z - f x ≤ M * |x - z| := by
    have hhi : -f x ≤ -f z + M * |x - z| := by
      rcases le_total z x with hzx | hxz
      · have hmono : MonotoneOn (fun t => -f z + M * (t - z) + f t) (Set.Icc z x) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc z x)
          · exact fun t ht => ((hasDerivAt_const t (-f z)).add (((hasDerivAt_id t).sub_const z).const_mul M) |>.add
              (hd t ⟨le_trans hz.1 ht.1, le_trans ht.2 hx.2⟩)).continuousAt.continuousWithinAt
          · exact fun t ht => ((hasDerivAt_const t (-f z)).add (((hasDerivAt_id t).sub_const z).const_mul M) |>.add
              (hd t ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc a b := ⟨le_trans hz.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hx.2⟩
            have hd' : HasDerivAt (fun s => -f z + M * (s - z) + f s) (M + f' t) t := by
              have h1 := ((hasDerivAt_id t).sub_const z).const_mul M |>.const_add (-f z)
              exact (h1.add (hd t ht')).congr_deriv (by ring)
            rw [hd'.deriv]; linarith [(abs_le.mp (hb t ht')).1]
        have := hmono ⟨le_rfl, hzx⟩ ⟨hzx, le_rfl⟩ hzx
        rw [abs_of_nonneg (sub_nonneg.mpr hzx)]; linarith
      · have hanti : AntitoneOn (fun t => -f z + M * (z - t) + f t) (Set.Icc x z) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc x z)
          · exact fun t ht => ((hasDerivAt_const t (-f z)).add (((hasDerivAt_const t z).sub (hasDerivAt_id t)).const_mul M) |>.add
              (hd t ⟨le_trans hx.1 ht.1, le_trans ht.2 hz.2⟩)).continuousAt.continuousWithinAt
          · exact fun t ht => ((hasDerivAt_const t (-f z)).add (((hasDerivAt_const t z).sub (hasDerivAt_id t)).const_mul M) |>.add
              (hd t ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht' : t ∈ Set.Icc a b := ⟨le_trans hx.1 (interior_subset ht).1, le_trans (interior_subset ht).2 hz.2⟩
            have hd' : HasDerivAt (fun s => -f z + M * (z - s) + f s) (-M + f' t) t := by
              have h1 := ((hasDerivAt_id t).const_sub z).const_mul M |>.const_add (-f z)
              exact (h1.add (hd t ht')).congr_deriv (by ring)
            rw [hd'.deriv]; linarith [(abs_le.mp (hb t ht')).2]
        have := hanti ⟨le_rfl, hxz⟩ ⟨hxz, le_rfl⟩ hxz
        rw [abs_of_nonpos (sub_nonpos.mpr hxz)]; linarith
    linarith
  have : |f x - f z| ≤ M * |x - z| := abs_le.mpr ⟨by linarith, h1⟩
  have htri : |f x| ≤ |f z| + |f x - f z| := by
    have := abs_add_le (f z) (f x - f z); simpa using this
  linarith

/-! ### Derivatives of `FG_fn` and `dG_t_fn` -/

private noncomputable def lin_of (α x : ℝ) : ℝ := x + α * x * (1 - x)
private noncomputable def dlin_of (α x : ℝ) : ℝ := 1 + α * (1 - 2 * x)
private noncomputable def a_lin (α x : ℝ) : ℝ := 1 + α * (1 - x)
private noncomputable def b_lin (α x : ℝ) : ℝ := 1 - α * x

private lemma sum_Icc_1_7 (f : ℕ → ℝ) :
    ∑ j ∈ Icc (1 : ℕ) 7, f j = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have : Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [this]; simp [add_assoc]

private lemma sum_Icc_1_6 (f : ℕ → ℝ) :
    ∑ j ∈ Icc (1 : ℕ) 6, f j = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have : Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [this]; simp [add_assoc]

private lemma hasDerivAt_lin_of (α x : ℝ) : HasDerivAt (lin_of α) (dlin_of α x) x := by
  have h : HasDerivAt (fun s => (1 + α) * s - α * s ^ 2) ((1 + α) * 1 - α * (2 * x)) x := by
    have h1 := (hasDerivAt_id x).const_mul (1 + α)
    have h2 : HasDerivAt (fun s : ℝ => α * s ^ 2) (α * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul α).congr_deriv (by norm_num)
    exact h1.sub h2
  have heq : lin_of α = fun s => (1 + α) * s - α * s ^ 2 := by ext s; unfold lin_of; ring
  rw [heq]; exact h.congr_deriv (by unfold dlin_of; ring)

private lemma hasDerivAt_dlin_of (α x : ℝ) : HasDerivAt (dlin_of α) (-2 * α) x := by
  have h := ((hasDerivAt_id x).const_mul (2 * α)).const_sub (1 + α)
  have heq : dlin_of α = fun s => (1 + α) - 2 * α * s := by ext s; unfold dlin_of; ring
  rw [heq]; exact h.congr_deriv (by ring)

private lemma hasDerivAt_a_lin (α x : ℝ) : HasDerivAt (a_lin α) (-α) x := by
  have h := ((hasDerivAt_id x).const_mul α).const_sub (1 + α)
  have heq : a_lin α = fun s => (1 + α) - α * s := by ext s; unfold a_lin; ring
  rw [heq]; exact h.congr_deriv (by ring)

private lemma hasDerivAt_b_lin (α x : ℝ) : HasDerivAt (b_lin α) (-α) x := by
  have h := ((hasDerivAt_id x).const_mul α).const_sub 1
  have heq : b_lin α = fun s => 1 - α * s := by ext s; unfold b_lin; ring
  rw [heq]; exact h.congr_deriv (by ring)

private noncomputable def F_d1 (x : ℝ) : ℝ :=
  Real.log (1 - x) + 1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ)
    - x * ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1)

private noncomputable def F_d2 (x : ℝ) : ℝ :=
  -1 / (1 - x) - 2 * ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1)
    + x * ∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - x) ^ (j - 1)

private lemma hasDerivAt_F_fn {x : ℝ} (hx1 : x < 1) : HasDerivAt F_fn (F_d1 x) x := by
  have hy : 0 < 1 - x := by linarith
  have hdy : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hd_log : HasDerivAt (fun s : ℝ => -(1 - s) * Real.log (1 - s))
      (Real.log (1 - x) + 1) x :=
    ((hdy.neg).mul (hdy.log (ne_of_gt hy))).congr_deriv (by simp; field_simp [ne_of_gt hy]; ring)
  have hd_sum : HasDerivAt (fun s : ℝ => ∑ j ∈ Icc (1 : ℕ) 7, (1 - s) ^ j / (j : ℝ))
      (-∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1)) x := by
    have h : ∀ j ∈ Icc (1 : ℕ) 7, HasDerivAt (fun s : ℝ => (1 - s) ^ j / (j : ℝ)) (-(1 - x) ^ (j - 1)) x := by
      intro j hj
      have hjpos : (j : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hj).1; omega : j ≠ 0)
      exact ((hdy.pow j).div_const (j : ℝ)).congr_deriv (by field_simp [hjpos])
    exact (HasDerivAt.fun_sum h).congr_deriv (by rw [← Finset.sum_neg_distrib])
  have hd_poly : HasDerivAt F_poly
      (∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ) - x * ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1)) x :=
    ((hasDerivAt_id x).mul hd_sum).congr_deriv (by simp; ring)
  exact (hd_log.add hd_poly).congr_deriv (by unfold F_d1; ring)

private lemma hasDerivAt_F_d1 {x : ℝ} (hx1 : x < 1) : HasDerivAt F_d1 (F_d2 x) x := by
  have hy : 0 < 1 - x := by linarith
  have hdy : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s) + 1) (-1 / (1 - x)) x :=
    ((hdy.log (ne_of_gt hy)).add_const 1).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ => ∑ j ∈ Icc (1 : ℕ) 7, (1 - s) ^ j / (j : ℝ))
      (-∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1)) x := by
    have h : ∀ j ∈ Icc (1 : ℕ) 7, HasDerivAt (fun s : ℝ => (1 - s) ^ j / (j : ℝ)) (-(1 - x) ^ (j - 1)) x := by
      intro j hj
      have hjpos : (j : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hj).1; omega : j ≠ 0)
      exact ((hdy.pow j).div_const (j : ℝ)).congr_deriv (by field_simp [hjpos])
    exact (HasDerivAt.fun_sum h).congr_deriv (by rw [← Finset.sum_neg_distrib])
  have hd3 : HasDerivAt (fun s : ℝ => ∑ j ∈ Icc (1 : ℕ) 7, (1 - s) ^ (j - 1))
      (-∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - x) ^ (j - 1)) x := by
    have h : HasDerivAt (fun s : ℝ => ∑ j ∈ Icc (1 : ℕ) 7, (1 - s) ^ (j - 1))
        (∑ j ∈ Icc (1 : ℕ) 7, ((j - 1 : ℕ) : ℝ) * (1 - x) ^ (j - 2) * (-1)) x :=
      HasDerivAt.fun_sum fun j _ => hdy.pow (j - 1)
    refine h.congr_deriv ?_
    rw [sum_Icc_1_7, sum_Icc_1_6]; norm_num; ring
  have hprod := (hasDerivAt_id x).mul hd3
  exact ((hd1.add hd2).sub hprod).congr_deriv (by simp; unfold F_d2; ring)

private noncomputable def FG_d1 (lam0 U0 V W x : ℝ) : ℝ :=
  let au := 3 * lam0 / 5
  let av := -2 * lam0 / 5
  let aw := -4 * lam0 / 35
  let u := lin_of au x; let v := lin_of av x; let w := lin_of aw x
  let du := dlin_of au x; let dv := dlin_of av x; let dw := dlin_of aw x
  F_d1 x
    + 4 * (P_u_fn V W v * du + P_v_fn V W u * dv) / P_fn V W u v
    + R_v_fn W v * dv / R_fn W v
    + (3 / 5) * S_w_fn U0 w * dw / S_fn U0 w
    - 4 * du * Real.log V - 6 * dv * Real.log W - (21 / 5) * dw * Real.log U0
    + (2 / 5) * du * Real.log qC + 6 * etaC * (invQC - 1) * du
    + (2 / 5) * au + (3 / 5) * av
    - (2 / 5) * du * (Real.log (a_lin au x) - Real.log (b_lin au x))
    - (3 / 5) * dv * (Real.log (a_lin av x) - Real.log (b_lin av x))

private noncomputable def FG_d2 (lam0 U0 V W x : ℝ) : ℝ :=
  let au := 3 * lam0 / 5
  let av := -2 * lam0 / 5
  let aw := -4 * lam0 / 35
  let u := lin_of au x; let v := lin_of av x; let w := lin_of aw x
  let du := dlin_of au x; let dv := dlin_of av x; let dw := dlin_of aw x
  let P := P_fn V W u v; let Pu := P_u_fn V W v; let Pv := P_v_fn V W u
  let Puv := 1 - qC * (V + W) + V * W
  let Px := Pu * du + Pv * dv
  let Pxx := -2 * au * Pu - 2 * av * Pv + 2 * Puv * du * dv
  let R := R_fn W v; let Rv := R_v_fn W v; let Rvv := 2 * (1 - 2 * qC * W + W ^ 2)
  let Rx := Rv * dv; let Rxx := -2 * av * Rv + Rvv * dv ^ 2
  let S := S_fn U0 w; let Sw := S_w_fn U0 w; let Sww := S_ww_fn U0 w
  let Sx := Sw * dw; let Sxx := -2 * aw * Sw + Sww * dw ^ 2
  F_d2 x
    + 4 * (Pxx / P - (Px / P) ^ 2)
    + (Rxx / R - (Rx / R) ^ 2)
    + (3 / 5) * (Sxx / S - (Sx / S) ^ 2)
    + 8 * au * Real.log V + 12 * av * Real.log W + (42 / 5) * aw * Real.log U0
    - (4 / 5) * au * Real.log qC - 12 * etaC * (invQC - 1) * au
    + (2 / 5) * (2 * au * (Real.log (a_lin au x) - Real.log (b_lin au x))
      - au ^ 2 * du / (a_lin au x * b_lin au x))
    + (3 / 5) * (2 * av * (Real.log (a_lin av x) - Real.log (b_lin av x))
      - av ^ 2 * dv / (a_lin av x * b_lin av x))

private noncomputable def dG_t_d1 (lam0 U0 V W x : ℝ) : ℝ :=
  let au := 3 * lam0 / 5
  let av := -2 * lam0 / 5
  let aw := -4 * lam0 / 35
  let u := lin_of au x; let v := lin_of av x; let w := lin_of aw x
  let du := dlin_of au x; let dv := dlin_of av x; let dw := dlin_of aw x
  let P := P_fn V W u v; let Pu := P_u_fn V W v; let Pv := P_v_fn V W u
  let Puv := 1 - qC * (V + W) + V * W
  let Px := Pu * du + Pv * dv
  let dPt := (3 / 5) * Pu - (2 / 5) * Pv
  let dPt_x := Puv * ((3 / 5) * dv - (2 / 5) * du)
  let R := R_fn W v; let Rv := R_v_fn W v; let Rvv := 2 * (1 - 2 * qC * W + W ^ 2)
  let S := S_fn U0 w; let Sw := S_w_fn U0 w; let Sww := S_ww_fn U0 w
  4 * (dPt_x / P - dPt * Px / P ^ 2)
    + (-2 / 5) * (Rvv / R - (Rv / R) ^ 2) * dv
    + (-12 / 175) * (Sww / S - (Sw / S) ^ 2) * dw
    + (-6 / 25) * au ^ 2 / (a_lin au x * b_lin au x)
    + (6 / 25) * av ^ 2 / (a_lin av x * b_lin av x)

private lemma hasDerivAt_kl_lin (α x : ℝ) (ha : 0 < a_lin α x) (hb : 0 < b_lin α x) :
    HasDerivAt (fun s => lin_of α s * Real.log (a_lin α s) + (1 - lin_of α s) * Real.log (b_lin α s))
      (dlin_of α x * (Real.log (a_lin α x) - Real.log (b_lin α x)) - α) x := by
  have hd_u := hasDerivAt_lin_of α x
  have hd_a := (hasDerivAt_a_lin α x).log (ne_of_gt ha)
  have hd_b := (hasDerivAt_b_lin α x).log (ne_of_gt hb)
  have h := (hd_u.mul hd_a).add ((hd_u.const_sub 1).mul hd_b)
  refine h.congr_deriv ?_
  have hua : lin_of α x = x * a_lin α x := by unfold lin_of a_lin; ring
  have h1ub : 1 - lin_of α x = (1 - x) * b_lin α x := by unfold lin_of b_lin; ring
  rw [show 1 - lin_of α x = (1 - x) * b_lin α x from h1ub, hua]
  field_simp [ne_of_gt ha, ne_of_gt hb]; ring

private lemma hasDerivAt_log_ab_lin (α x : ℝ) (ha : 0 < a_lin α x) (hb : 0 < b_lin α x) :
    HasDerivAt (fun s => Real.log (a_lin α s) - Real.log (b_lin α s))
      (α ^ 2 / (a_lin α x * b_lin α x)) x := by
  have h := ((hasDerivAt_a_lin α x).log (ne_of_gt ha)).sub
    ((hasDerivAt_b_lin α x).log (ne_of_gt hb))
  refine h.congr_deriv ?_
  have hab : a_lin α x - b_lin α x = α := by unfold a_lin b_lin; ring
  field_simp [ne_of_gt ha, ne_of_gt hb]
  nlinarith [hab]

private lemma hasDerivAt_P_lin (V W au av x : ℝ) :
    HasDerivAt (fun s => P_fn V W (lin_of au s) (lin_of av s))
      (P_u_fn V W (lin_of av x) * dlin_of au x + P_v_fn V W (lin_of au x) * dlin_of av x) x := by
  have hu := hasDerivAt_lin_of au x; have hv := hasDerivAt_lin_of av x
  have h1u := hu.const_sub 1; have h1v := hv.const_sub 1
  have h := (((h1u.mul h1v).add ((hu.mul h1v).const_mul (qC * V))).add
    ((hv.mul h1u).const_mul (qC * W))).add ((hu.mul hv).const_mul (V * W))
  have heq : (fun s => P_fn V W (lin_of au s) (lin_of av s)) =
      fun s => (1 - lin_of au s) * (1 - lin_of av s) + qC * V * (lin_of au s * (1 - lin_of av s)) +
        qC * W * (lin_of av s * (1 - lin_of au s)) + V * W * (lin_of au s * lin_of av s) := by
    ext s; unfold P_fn; ring
  rw [heq]; exact h.congr_deriv (by unfold P_u_fn P_v_fn; ring)

private lemma hasDerivAt_R_lin (W av x : ℝ) :
    HasDerivAt (fun s => R_fn W (lin_of av s))
      (R_v_fn W (lin_of av x) * dlin_of av x) x := by
  have hv := hasDerivAt_lin_of av x; have h1v := hv.const_sub 1
  have h := ((h1v.pow 2).add ((hv.mul h1v).const_mul (2 * qC * W))).add ((hv.pow 2).const_mul (W ^ 2))
  have heq : (fun s => R_fn W (lin_of av s)) =
      fun s => (1 - lin_of av s) ^ 2 + 2 * qC * W * (lin_of av s * (1 - lin_of av s)) + W ^ 2 * lin_of av s ^ 2 := by
    ext s; unfold R_fn; ring
  rw [heq]; exact h.congr_deriv (by unfold R_v_fn; norm_num; ring)

private lemma hasDerivAt_S_lin (U0 aw x : ℝ) :
    HasDerivAt (fun s => S_fn U0 (lin_of aw s))
      (S_w_fn U0 (lin_of aw x) * dlin_of aw x) x := by
  have hw := hasDerivAt_lin_of aw x; have h1w := hw.const_sub 1
  have hh : HasDerivAt (fun s => h_fn U0 (lin_of aw s)) ((U0 - 1) * dlin_of aw x) x :=
    ((hw.const_sub 1).add (hw.const_mul U0)).congr_deriv (by ring)
  have h := (hh.pow 7).sub ((hw.mul (h1w.pow 6)).const_mul (7 * (1 - qC) * U0))
  have heq : (fun s => S_fn U0 (lin_of aw s)) =
      fun s => (h_fn U0 (lin_of aw s)) ^ 7 - 7 * (1 - qC) * U0 * (lin_of aw s * (1 - lin_of aw s) ^ 6) := by
    ext s; unfold S_fn; ring
  rw [heq]; exact h.congr_deriv (by unfold S_w_fn; norm_num; ring)

private lemma hasDerivAt_FG_fn {lam0 U0 V W x : ℝ}
    (hx1 : x < 1)
    (hP : 0 < P_fn V W (lin_of (3 * lam0 / 5) x) (lin_of (-2 * lam0 / 5) x))
    (hR : 0 < R_fn W (lin_of (-2 * lam0 / 5) x))
    (hS : 0 < S_fn U0 (lin_of (-4 * lam0 / 35) x))
    (hau : 0 < a_lin (3 * lam0 / 5) x) (hbu : 0 < b_lin (3 * lam0 / 5) x)
    (hav : 0 < a_lin (-2 * lam0 / 5) x) (hbv : 0 < b_lin (-2 * lam0 / 5) x) :
    HasDerivAt (FG_fn lam0 U0 V W) (FG_d1 lam0 U0 V W x) x := by
  let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
  have hF := hasDerivAt_F_fn hx1
  have hlogP := ((hasDerivAt_P_lin V W au av x).log (ne_of_gt hP)).const_mul 4
  have hlogR := (hasDerivAt_R_lin W av x).log (ne_of_gt hR)
  have hlogS := ((hasDerivAt_S_lin U0 aw x).log (ne_of_gt hS)).const_mul (3 / 5)
  have hu := hasDerivAt_lin_of au x
  have hv := hasDerivAt_lin_of av x
  have hw := hasDerivAt_lin_of aw x
  have hlin := (((((hu.mul_const (-4 * Real.log V)).add
    (hv.mul_const (-6 * Real.log W))).add
    (hw.mul_const (-(21 / 5) * Real.log U0))).add
    (hu.mul_const ((2 / 5) * Real.log qC))).add
    (hu.mul_const (6 * etaC * (invQC - 1))))
  have hDu := (hasDerivAt_kl_lin au x hau hbu).const_mul (-(2 / 5))
  have hDv := (hasDerivAt_kl_lin av x hav hbv).const_mul (-(3 / 5))
  have hall := (((((hF.add hlogP).add hlogR).add hlogS).add hlin).add hDu).add hDv
  exact (hall.congr_deriv (by unfold FG_d1; simp [au, av, aw]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by
      simp only [FG_fn, u_of, v_of, w_of, lin_of, au_fn, bu_fn, av_fn, bv_fn, a_lin, b_lin, au, av, aw, Pi.add_apply]; ring)

private lemma hasDerivAt_FG_d1 {lam0 U0 V W x : ℝ}
    (hx1 : x < 1)
    (hP : 0 < P_fn V W (lin_of (3 * lam0 / 5) x) (lin_of (-2 * lam0 / 5) x))
    (hR : 0 < R_fn W (lin_of (-2 * lam0 / 5) x))
    (hS : 0 < S_fn U0 (lin_of (-4 * lam0 / 35) x))
    (hau : 0 < a_lin (3 * lam0 / 5) x) (hbu : 0 < b_lin (3 * lam0 / 5) x)
    (hav : 0 < a_lin (-2 * lam0 / 5) x) (hbv : 0 < b_lin (-2 * lam0 / 5) x) :
    HasDerivAt (FG_d1 lam0 U0 V W) (FG_d2 lam0 U0 V W x) x := by
  let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
  have hF := hasDerivAt_F_d1 hx1
  have hu := hasDerivAt_lin_of au x; have hv := hasDerivAt_lin_of av x; have hw := hasDerivAt_lin_of aw x
  have hdu := hasDerivAt_dlin_of au x; have hdv := hasDerivAt_dlin_of av x; have hdw := hasDerivAt_dlin_of aw x
  have hPu : HasDerivAt (fun s => P_u_fn V W (lin_of av s))
      ((1 - qC * (V + W) + V * W) * dlin_of av x) x := by
    have h := ((hv.const_sub 1).const_mul (qC * V - 1)).add (hv.const_mul (W * (V - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold P_u_fn; simp)
  have hPv : HasDerivAt (fun s => P_v_fn V W (lin_of au s))
      ((1 - qC * (V + W) + V * W) * dlin_of au x) x := by
    have h := ((hu.const_sub 1).const_mul (qC * W - 1)).add (hu.const_mul (V * (W - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold P_v_fn; simp)
  have hPx := (hPu.mul hdu).add (hPv.mul hdv)
  have hPd := ((hPx.div (hasDerivAt_P_lin V W au av x) (ne_of_gt hP)).const_mul 4)
  have hRv : HasDerivAt (fun s => R_v_fn W (lin_of av s))
      (2 * (1 - 2 * qC * W + W ^ 2) * dlin_of av x) x := by
    have h := ((hv.const_sub 1).const_mul (2 * (qC * W - 1))).add (hv.const_mul (2 * W * (W - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold R_v_fn; simp)
  have hRd := (hRv.mul hdv).div (hasDerivAt_R_lin W av x) (ne_of_gt hR)
  have hSw : HasDerivAt (fun s => S_w_fn U0 (lin_of aw s))
      (S_ww_fn U0 (lin_of aw x) * dlin_of aw x) x := by
    have h1w := hw.const_sub 1
    have hh : HasDerivAt (fun s => h_fn U0 (lin_of aw s)) ((U0 - 1) * dlin_of aw x) x :=
      ((hw.const_sub 1).add (hw.const_mul U0)).congr_deriv (by ring)
    have h17w : HasDerivAt (fun s => 1 - 7 * lin_of aw s) (-7 * dlin_of aw x) x :=
      ((hw.const_mul 7).const_sub 1).congr_deriv (by ring)
    have h := ((hh.pow 6).const_mul (7 * (U0 - 1))).sub
      (((h1w.pow 5).mul h17w).const_mul (7 * (1 - qC) * U0))
    exact (h.congr_deriv (by unfold S_ww_fn; norm_num; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by unfold S_w_fn; simp; ring)
  have hSd := ((hSw.mul hdw).div (hasDerivAt_S_lin U0 aw x) (ne_of_gt hS)).const_mul (3 / 5)
  have hlin := (((((hdu.mul_const (-4 * Real.log V)).add
    (hdv.mul_const (-6 * Real.log W))).add
    (hdw.mul_const (-(21 / 5) * Real.log U0))).add
    (hdu.mul_const ((2 / 5) * Real.log qC))).add
    (hdu.mul_const (6 * etaC * (invQC - 1))))
  have hDu := (hdu.mul (hasDerivAt_log_ab_lin au x hau hbu)).const_mul (-(2 / 5))
  have hDv := (hdv.mul (hasDerivAt_log_ab_lin av x hav hbv)).const_mul (-(3 / 5))
  have hall := ((((((hF.add hPd).add hRd).add hSd).add hlin).add_const ((2 / 5) * au + (3 / 5) * av)).add hDu).add hDv
  exact (hall.congr_deriv (by
    simp only [FG_d2, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, id_eq]
    dsimp only [au, av, aw] at *
    field_simp [ne_of_gt hP, ne_of_gt hR, ne_of_gt hS, ne_of_gt hau, ne_of_gt hbu, ne_of_gt hav, ne_of_gt hbv]
    ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [FG_d1, au, av, aw, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply, id_eq]; ring)

private lemma hasDerivAt_dG_t_fn {lam0 U0 V W x : ℝ}
    (hP : 0 < P_fn V W (lin_of (3 * lam0 / 5) x) (lin_of (-2 * lam0 / 5) x))
    (hR : 0 < R_fn W (lin_of (-2 * lam0 / 5) x))
    (hS : 0 < S_fn U0 (lin_of (-4 * lam0 / 35) x))
    (hau : 0 < a_lin (3 * lam0 / 5) x) (hbu : 0 < b_lin (3 * lam0 / 5) x)
    (hav : 0 < a_lin (-2 * lam0 / 5) x) (hbv : 0 < b_lin (-2 * lam0 / 5) x) :
    HasDerivAt (dG_t_fn lam0 U0 V W) (dG_t_d1 lam0 U0 V W x) x := by
  let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
  have hu := hasDerivAt_lin_of au x; have hv := hasDerivAt_lin_of av x; have hw := hasDerivAt_lin_of aw x
  have hPu : HasDerivAt (fun s => P_u_fn V W (lin_of av s))
      ((1 - qC * (V + W) + V * W) * dlin_of av x) x := by
    have h := ((hv.const_sub 1).const_mul (qC * V - 1)).add (hv.const_mul (W * (V - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold P_u_fn; simp)
  have hPv : HasDerivAt (fun s => P_v_fn V W (lin_of au s))
      ((1 - qC * (V + W) + V * W) * dlin_of au x) x := by
    have h := ((hu.const_sub 1).const_mul (qC * W - 1)).add (hu.const_mul (V * (W - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold P_v_fn; simp)
  have hdPt := (hPu.const_mul (3 / 5)).sub (hPv.const_mul (2 / 5))
  have hPd := (hdPt.div (hasDerivAt_P_lin V W au av x) (ne_of_gt hP)).const_mul 4
  have hRv : HasDerivAt (fun s => R_v_fn W (lin_of av s))
      (2 * (1 - 2 * qC * W + W ^ 2) * dlin_of av x) x := by
    have h := ((hv.const_sub 1).const_mul (2 * (qC * W - 1))).add (hv.const_mul (2 * W * (W - qC)))
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold R_v_fn; simp)
  have hRd := (hRv.div (hasDerivAt_R_lin W av x) (ne_of_gt hR)).const_mul (-2 / 5)
  have hSw : HasDerivAt (fun s => S_w_fn U0 (lin_of aw s))
      (S_ww_fn U0 (lin_of aw x) * dlin_of aw x) x := by
    have h1w := hw.const_sub 1
    have hh : HasDerivAt (fun s => h_fn U0 (lin_of aw s)) ((U0 - 1) * dlin_of aw x) x :=
      ((hw.const_sub 1).add (hw.const_mul U0)).congr_deriv (by ring)
    have h17w : HasDerivAt (fun s => 1 - 7 * lin_of aw s) (-7 * dlin_of aw x) x :=
      ((hw.const_mul 7).const_sub 1).congr_deriv (by ring)
    have h := ((hh.pow 6).const_mul (7 * (U0 - 1))).sub
      (((h1w.pow 5).mul h17w).const_mul (7 * (1 - qC) * U0))
    exact (h.congr_deriv (by unfold S_ww_fn; norm_num; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by unfold S_w_fn; simp; ring)
  have hSd := (hSw.div (hasDerivAt_S_lin U0 aw x) (ne_of_gt hS)).const_mul ((3 / 5) * (-4 / 35))
  have hDu := (hasDerivAt_log_ab_lin au x hau hbu).const_mul (-6 / 25)
  have hDv := (hasDerivAt_log_ab_lin av x hav hbv).const_mul (6 / 25)
  let cval : ℝ := -(12 / 5) * Real.log V + (12 / 5) * Real.log W + (12 / 25) * Real.log U0
    + (6 / 25) * Real.log qC + (18 / 5) * etaC * (invQC - 1)
  have hall := ((((hPd.add hRd).add hSd).add_const cval).add hDu).add hDv
  exact (hall.congr_deriv (by
    simp only [dG_t_d1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, id_eq]
    dsimp only [au, av, aw] at *
    field_simp [ne_of_gt hP, ne_of_gt hR, ne_of_gt hS, ne_of_gt hau, ne_of_gt hbu, ne_of_gt hav, ne_of_gt hbv]
    ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [dG_t_fn, u_of, v_of, w_of, lin_of, au_fn, bu_fn, av_fn, bv_fn, a_lin, b_lin, au, av, aw, cval, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply, id_eq]; ring)

/-! ### Interval arithmetic helpers on `ℝ × ℝ` for `FG_d2` and `dG_t_d1` -/

private abbrev Iv := ℝ × ℝ

private def memI (x : ℝ) (p : Iv) : Prop := p.1 ≤ x ∧ x ≤ p.2
private def ivConst (c : ℝ) : Iv := (c, c)
private def ivAdd (p q : Iv) : Iv := (p.1 + q.1, p.2 + q.2)
private def ivSub (p q : Iv) : Iv := (p.1 - q.2, p.2 - q.1)
private noncomputable def ivScale (c : ℝ) (p : Iv) : Iv := if 0 ≤ c then (c * p.1, c * p.2) else (c * p.2, c * p.1)
private def ivMul (p q : Iv) : Iv :=
  (min (min (p.1 * q.1) (p.1 * q.2)) (min (p.2 * q.1) (p.2 * q.2)),
   max (max (p.1 * q.1) (p.1 * q.2)) (max (p.2 * q.1) (p.2 * q.2)))
private def ivPowPos (p : Iv) (n : ℕ) : Iv := (p.1 ^ n, p.2 ^ n)
private noncomputable def ivDivPos (p q : Iv) : Iv := ivMul p (1 / q.2, 1 / q.1)
private def ivAbsMax (p : Iv) : ℝ := max (-p.1) p.2

private lemma memI_const (c : ℝ) : memI c (ivConst c) := ⟨le_rfl, le_rfl⟩
private lemma memI_add {x y : ℝ} {p q : Iv} (hx : memI x p) (hy : memI y q) :
    memI (x + y) (ivAdd p q) := ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
private lemma memI_sub {x y : ℝ} {p q : Iv} (hx : memI x p) (hy : memI y q) :
    memI (x - y) (ivSub p q) := ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩
private lemma memI_scale (c : ℝ) {x : ℝ} {p : Iv} (hx : memI x p) :
    memI (c * x) (ivScale c p) := by
  unfold ivScale; split_ifs with hc
  · exact ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩
  · have hc' : c ≤ 0 := le_of_lt (not_le.mp hc)
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hc', mul_le_mul_of_nonpos_left hx.1 hc'⟩
private lemma memI_mul {x y : ℝ} {p q : Iv} (hx : memI x p) (hy : memI y q) :
    memI (x * y) (ivMul p q) :=
  mul_mem_Icc hx hy
    ⟨le_trans (min_le_left _ _) (min_le_left _ _),
     le_trans (min_le_left _ _) (min_le_right _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_right _ _)⟩
    ⟨le_trans (le_max_left _ _) (le_max_left _ _),
     le_trans (le_max_right _ _) (le_max_left _ _),
     le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (le_max_right _ _) (le_max_right _ _)⟩
private lemma memI_pow_pos {x : ℝ} {p : Iv} (hp0 : 0 ≤ p.1) (hx : memI x p) (n : ℕ) :
    memI (x ^ n) (ivPowPos p n) :=
  ⟨pow_le_pow_left₀ hp0 hx.1 n, pow_le_pow_left₀ (le_trans hp0 hx.1) hx.2 n⟩
private lemma memI_div_pos {x y : ℝ} {p q : Iv} (hq0 : 0 < q.1) (hx : memI x p) (hy : memI y q) :
    memI (x / y) (ivDivPos p q) := by
  rw [div_eq_mul_inv]
  have hinv : memI y⁻¹ ((1 / q.2, 1 / q.1) : Iv) := by
    constructor
    · change 1 / q.2 ≤ y⁻¹; rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le hq0 hy.1) hy.2
    · change y⁻¹ ≤ 1 / q.1; rw [one_div]; exact inv_anti₀ hq0 hy.1
  exact memI_mul hx hinv
private lemma abs_le_ivAbsMax {x : ℝ} {p : Iv} (hx : memI x p) : |x| ≤ ivAbsMax p := by
  rw [abs_le]; unfold ivAbsMax
  exact ⟨by linarith [le_max_left (-p.1) p.2, hx.1], le_trans hx.2 (le_max_right _ _)⟩
private lemma memI_sq_pos {x : ℝ} {p : Iv} (hx : memI x p) :
    memI (x ^ 2) (0, (ivAbsMax p) ^ 2) := by
  refine ⟨sq_nonneg x, ?_⟩
  have h := abs_le_ivAbsMax hx
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

private noncomputable def certM2 (a b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi : ℝ) : ℝ :=
  let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
  let u_iv : Iv := (lin_of au a, lin_of au b)
  let v_iv : Iv := (lin_of av a, lin_of av b)
  let w_iv : Iv := (lin_of aw a, lin_of aw b)
  let du_iv : Iv := (min (dlin_of au a) (dlin_of au b), max (dlin_of au a) (dlin_of au b))
  let dv_iv : Iv := (min (dlin_of av a) (dlin_of av b), max (dlin_of av a) (dlin_of av b))
  let dw_iv : Iv := (min (dlin_of aw a) (dlin_of aw b), max (dlin_of aw a) (dlin_of aw b))
  let au_iv : Iv := (min (a_lin au a) (a_lin au b), max (a_lin au a) (a_lin au b))
  let bu_iv : Iv := (min (b_lin au a) (b_lin au b), max (b_lin au a) (b_lin au b))
  let av_iv : Iv := (min (a_lin av a) (a_lin av b), max (a_lin av a) (a_lin av b))
  let bv_iv : Iv := (min (b_lin av a) (b_lin av b), max (b_lin av a) (b_lin av b))
  let one_u : Iv := (1 - u_iv.2, 1 - u_iv.1)
  let one_v : Iv := (1 - v_iv.2, 1 - v_iv.1)
  let one_w : Iv := (1 - w_iv.2, 1 - w_iv.1)
  let P_lo := one_u.1 * one_v.1 + qC * V * u_iv.1 * one_v.1 + qC * W * v_iv.1 * one_u.1 + V * W * u_iv.1 * v_iv.1
  let R_lo := one_v.1 ^ 2 + 2 * qC * W * v_iv.1 * one_v.1 + W ^ 2 * v_iv.1 ^ 2
  let h_iv : Iv := (min (h_fn U0 w_iv.1) (h_fn U0 w_iv.2), max (h_fn U0 w_iv.1) (h_fn U0 w_iv.2))
  let S_lo := max (qC * h_iv.1 ^ 7) (h_iv.1 ^ 7 - 7 * (1 - qC) * U0 * w_iv.2 * one_w.2 ^ 6)
  let Pu_iv : Iv := (min (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2), max (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2))
  let Pv_iv : Iv := (min (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2), max (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2))
  let Puv := 1 - qC * (V + W) + V * W
  let Rv_iv : Iv := (min (R_v_fn W v_iv.1) (R_v_fn W v_iv.2), max (R_v_fn W v_iv.1) (R_v_fn W v_iv.2))
  let Rvv := 2 * (1 - 2 * qC * W + W ^ 2)
  let Sw_iv := ivSub (ivScale (7 * (U0 - 1)) (ivPowPos h_iv 6))
    (ivScale (7 * (1 - qC) * U0) (ivMul (ivPowPos one_w 5) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1)))
  let Sww_iv := ivAdd (ivScale (42 * (U0 - 1) ^ 2) (ivPowPos h_iv 5))
    (ivScale (42 * (1 - qC) * U0) (ivMul (ivPowPos one_w 4) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1)))
  let M2_F := b * (∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - a) ^ (j - 1))
    - 2 * (∑ j ∈ Icc (1 : ℕ) 7, (1 - b) ^ (j - 1)) - 1 / (1 - a)
  let P_d2 := ivAdd (ivAdd (ivScale (-2 * au) Pu_iv) (ivScale (-2 * av) Pv_iv))
    (ivScale (2 * Puv) (ivMul du_iv dv_iv))
  let R_d2 := ivAdd (ivScale (-2 * av) Rv_iv) (ivScale Rvv (ivPowPos dv_iv 2))
  let S_d2 := ivAdd (ivScale (-2 * aw) Sw_iv) (ivMul Sww_iv (ivPowPos dw_iv 2))
  let L_d2 := ivAdd (ivAdd (ivScale (8 * au) (lV_lo, lV_hi)) (ivScale (12 * av) (lW_lo, lW_hi)))
    (ivAdd (ivScale (42 / 5 * aw) (lU0_lo, lU0_hi))
      (ivScale (-4 / 5 * au) (-13723 / 50000, -13721 / 50000)))
  let M2_D := (4 / 5) * au ^ 2 / min au_iv.1 bu_iv.1 + (6 / 5) * av ^ 2 / min av_iv.1 bv_iv.1
  max 0 (M2_F + 4 * max 0 P_d2.2 / P_lo + max 0 R_d2.2 / R_lo + (3 / 5) * max 0 S_d2.2 / S_lo
    + (L_d2.2 - 12 * etaC * (invQC - 1) * au) + M2_D)

private noncomputable def certMdG (a b lam0 U0 V W : ℝ) : ℝ :=
  let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
  let u_iv : Iv := (lin_of au a, lin_of au b)
  let v_iv : Iv := (lin_of av a, lin_of av b)
  let w_iv : Iv := (lin_of aw a, lin_of aw b)
  let du_iv : Iv := (min (dlin_of au a) (dlin_of au b), max (dlin_of au a) (dlin_of au b))
  let dv_iv : Iv := (min (dlin_of av a) (dlin_of av b), max (dlin_of av a) (dlin_of av b))
  let dw_iv : Iv := (min (dlin_of aw a) (dlin_of aw b), max (dlin_of aw a) (dlin_of aw b))
  let au_iv : Iv := (min (a_lin au a) (a_lin au b), max (a_lin au a) (a_lin au b))
  let bu_iv : Iv := (min (b_lin au a) (b_lin au b), max (b_lin au a) (b_lin au b))
  let av_iv : Iv := (min (a_lin av a) (a_lin av b), max (a_lin av a) (a_lin av b))
  let bv_iv : Iv := (min (b_lin av a) (b_lin av b), max (b_lin av a) (b_lin av b))
  let one_u : Iv := (1 - u_iv.2, 1 - u_iv.1)
  let one_v : Iv := (1 - v_iv.2, 1 - v_iv.1)
  let one_w : Iv := (1 - w_iv.2, 1 - w_iv.1)
  let P_iv : Iv :=
    (one_u.1 * one_v.1 + qC * V * u_iv.1 * one_v.1 + qC * W * v_iv.1 * one_u.1 + V * W * u_iv.1 * v_iv.1,
     one_u.2 * one_v.2 + qC * V * u_iv.2 * one_v.2 + qC * W * v_iv.2 * one_u.2 + V * W * u_iv.2 * v_iv.2)
  let R_iv : Iv :=
    (one_v.1 ^ 2 + 2 * qC * W * v_iv.1 * one_v.1 + W ^ 2 * v_iv.1 ^ 2,
     one_v.2 ^ 2 + 2 * qC * W * v_iv.2 * one_v.2 + W ^ 2 * v_iv.2 ^ 2)
  let h_iv : Iv := (min (h_fn U0 w_iv.1) (h_fn U0 w_iv.2), max (h_fn U0 w_iv.1) (h_fn U0 w_iv.2))
  let S_iv : Iv :=
    (max (qC * h_iv.1 ^ 7) (h_iv.1 ^ 7 - 7 * (1 - qC) * U0 * w_iv.2 * one_w.2 ^ 6),
     h_iv.2 ^ 7)
  let Pu_iv : Iv := (min (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2), max (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2))
  let Pv_iv : Iv := (min (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2), max (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2))
  let Puv := 1 - qC * (V + W) + V * W
  let Rv_iv : Iv := (min (R_v_fn W v_iv.1) (R_v_fn W v_iv.2), max (R_v_fn W v_iv.1) (R_v_fn W v_iv.2))
  let Rvv := 2 * (1 - 2 * qC * W + W ^ 2)
  let Sw_iv := ivSub (ivScale (7 * (U0 - 1)) (ivPowPos h_iv 6))
    (ivScale (7 * (1 - qC) * U0) (ivMul (ivPowPos one_w 5) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1)))
  let Sww_iv := ivAdd (ivScale (42 * (U0 - 1) ^ 2) (ivPowPos h_iv 5))
    (ivScale (42 * (1 - qC) * U0) (ivMul (ivPowPos one_w 4) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1)))
  let dPt_iv := ivSub (ivScale (3 / 5) Pu_iv) (ivScale (2 / 5) Pv_iv)
  let dPt_x_iv := ivScale Puv (ivSub (ivScale (3 / 5) dv_iv) (ivScale (2 / 5) du_iv))
  let Px_iv := ivAdd (ivMul Pu_iv du_iv) (ivMul Pv_iv dv_iv)
  let dG_P := ivScale 4 (ivSub (ivDivPos dPt_x_iv P_iv) (ivDivPos (ivMul dPt_iv Px_iv) (ivPowPos P_iv 2)))
  let lnR_d2 := ivSub (ivDivPos (ivConst Rvv) R_iv) (0, (ivAbsMax (ivDivPos Rv_iv R_iv)) ^ 2)
  let dG_R := ivScale (-2 / 5) (ivMul lnR_d2 dv_iv)
  let lnS_d2 := ivSub (ivDivPos Sww_iv S_iv) (0, (ivAbsMax (ivDivPos Sw_iv S_iv)) ^ 2)
  let dG_S := ivScale (-12 / 175) (ivMul lnS_d2 dw_iv)
  let dG_D := ivAdd
    (ivDivPos (ivConst ((-6 / 25) * au ^ 2)) (ivMul au_iv bu_iv))
    (ivDivPos (ivConst ((6 / 25) * av ^ 2)) (ivMul av_iv bv_iv))
  ivAbsMax (ivAdd (ivAdd dG_P dG_R) (ivAdd dG_S dG_D))

private lemma affine_mem_min_max {c0 c1 t t0 t1 : ℝ} (ht : t0 ≤ t ∧ t ≤ t1) :
    memI (c0 + c1 * t) (min (c0 + c1 * t0) (c0 + c1 * t1), max (c0 + c1 * t0) (c0 + c1 * t1)) := by
  by_cases hc : 0 ≤ c1
  · constructor
    · exact le_trans (min_le_left _ _) (by nlinarith [ht.1])
    · exact le_trans (by nlinarith [ht.2]) (le_max_right _ _)
  · have hc' : c1 ≤ 0 := le_of_lt (not_le.mp hc)
    constructor
    · exact le_trans (min_le_right _ _) (by nlinarith [ht.2])
    · exact le_trans (by nlinarith [ht.1]) (le_max_left _ _)

private lemma lin_of_bounds {α a b x : ℝ} (hα : |α| ≤ 3 / 10)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hx : x ∈ Set.Icc a b) :
    0 ≤ lin_of α a ∧ lin_of α a ≤ lin_of α x ∧ lin_of α x ≤ lin_of α b ∧ lin_of α b ≤ 1 ∧
    0 < a_lin α x ∧ 0 < b_lin α x ∧
    memI (dlin_of α x) (min (dlin_of α a) (dlin_of α b), max (dlin_of α a) (dlin_of α b)) ∧
    0 ≤ dlin_of α x ∧
    memI (a_lin α x) (min (a_lin α a) (a_lin α b), max (a_lin α a) (a_lin α b)) ∧
    memI (b_lin α x) (min (b_lin α a) (b_lin α b), max (b_lin α a) (b_lin α b)) := by
  have hα_lo := (abs_le.mp hα).1
  have hα_hi := (abs_le.mp hα).2
  have hda : ∀ s ∈ Set.Icc a b, 7 / 10 ≤ dlin_of α s := by
    intro s hs; unfold dlin_of
    have : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    nlinarith [(abs_le.mp this).1, (abs_le.mp this).2]
  have hmono : MonotoneOn (lin_of α) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun s _ => (hasDerivAt_lin_of α s).continuousAt.continuousWithinAt
    · exact fun s _ => (hasDerivAt_lin_of α s).differentiableAt.differentiableWithinAt
    · intro s hs; rw [(hasDerivAt_lin_of α s).deriv]; linarith [hda s (interior_subset hs)]
  have ha_pos : ∀ s, 0 ≤ s → s ≤ 1 → 7 / 10 ≤ a_lin α s := by
    intro s hs0 hs1; unfold a_lin; nlinarith
  have hb_pos : ∀ s, 0 ≤ s → s ≤ 1 → 7 / 10 ≤ b_lin α s := by
    intro s hs0 hs1; unfold b_lin; nlinarith
  have hlin_a : 0 ≤ lin_of α a := by
    have : lin_of α a = a * a_lin α a := by unfold lin_of a_lin; ring
    rw [this]; exact mul_nonneg ha0 (by linarith [ha_pos a ha0 (le_trans hx.1 (le_trans hx.2 hb1))])
  have hlin_b : lin_of α b ≤ 1 := by
    have : 1 - lin_of α b = (1 - b) * b_lin α b := by unfold lin_of b_lin; ring
    have hb0 : 0 ≤ b := le_trans ha0 (le_trans hx.1 hx.2)
    have : 0 ≤ 1 - lin_of α b := by rw [this]; exact mul_nonneg (by linarith) (by linarith [hb_pos b hb0 hb1])
    linarith
  refine ⟨hlin_a, hmono ⟨le_rfl, le_trans hx.1 hx.2⟩ hx hx.1,
    hmono hx ⟨le_trans hx.1 hx.2, le_rfl⟩ hx.2, hlin_b,
    by linarith [ha_pos x (le_trans ha0 hx.1) (le_trans hx.2 hb1)],
    by linarith [hb_pos x (le_trans ha0 hx.1) (le_trans hx.2 hb1)], ?_, by linarith [hda x hx], ?_, ?_⟩
  · have := affine_mem_min_max (c0 := 1 + α) (c1 := -2 * α) ⟨hx.1, hx.2⟩
    simpa only [show ∀ s : ℝ, dlin_of α s = 1 + α + -2 * α * s by intro s; unfold dlin_of; ring] using this
  · simpa [a_lin, mul_add, add_mul, sub_eq_add_neg, add_assoc] using
      affine_mem_min_max (c0 := 1 + α) (c1 := -α) ⟨hx.1, hx.2⟩
  · simpa [b_lin, mul_add, add_mul, sub_eq_add_neg, add_assoc] using
      affine_mem_min_max (c0 := 1) (c1 := -α) ⟨hx.1, hx.2⟩

set_option maxHeartbeats 600000 in
private lemma interval_pointwise_bounds
    {a b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi : ℝ}
    (ha0 : 0 ≤ a) (hb99 : b ≤ 99 / 100) (hlam : |lam0| ≤ 1 / 2)
    (hU0 : qC ≤ U0 ∧ U0 ≤ invQC) (hV : qC ≤ V ∧ V ≤ invQC) (hW : qC ≤ W ∧ W ≤ invQC)
    (hlV : lV_lo ≤ Real.log V ∧ Real.log V ≤ lV_hi)
    (hlW : lW_lo ≤ Real.log W ∧ Real.log W ≤ lW_hi)
    (hlU0 : lU0_lo ≤ Real.log U0 ∧ Real.log U0 ≤ lU0_hi)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 < P_fn V W (lin_of (3 * lam0 / 5) x) (lin_of (-2 * lam0 / 5) x) ∧
    0 < R_fn W (lin_of (-2 * lam0 / 5) x) ∧
    0 < S_fn U0 (lin_of (-4 * lam0 / 35) x) ∧
    0 < a_lin (3 * lam0 / 5) x ∧ 0 < b_lin (3 * lam0 / 5) x ∧
    0 < a_lin (-2 * lam0 / 5) x ∧ 0 < b_lin (-2 * lam0 / 5) x ∧
    FG_d2 lam0 U0 V W x ≤ certM2 a b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi ∧
    |dG_t_d1 lam0 U0 V W x| ≤ certMdG a b lam0 U0 V W := by
  have hb1 : b ≤ 1 := by linarith
  have hU0_pos : 0 < U0 := lt_of_lt_of_le qC_pos hU0.1
  have hV_pos : 0 < V := lt_of_lt_of_le qC_pos hV.1
  have hW_pos : 0 < W := lt_of_lt_of_le qC_pos hW.1
  have h1q : 0 ≤ 1 - qC := by linarith [qC_lt_one]
  set au := 3 * lam0 / 5
  set av := -2 * lam0 / 5
  set aw := -4 * lam0 / 35
  have hau_abs : |au| ≤ 3 / 10 := by
    rw [abs_le] at hlam ⊢; dsimp only [au]; constructor <;> linarith
  have hav_abs : |av| ≤ 3 / 10 := by
    rw [abs_le] at hlam ⊢; dsimp only [av]; constructor <;> linarith
  have haw_abs : |aw| ≤ 3 / 10 := by
    rw [abs_le] at hlam ⊢; dsimp only [aw]; constructor <;> linarith
  obtain ⟨hu0, hux1, hux2, hu1, hau_p, hbu_p, hdu_m, hdu0, hau_m, hbu_m⟩ := lin_of_bounds hau_abs ha0 hb1 hx
  obtain ⟨hv0, hvx1, hvx2, hv1, hav_p, hbv_p, hdv_m, hdv0, hav_m, hbv_m⟩ := lin_of_bounds hav_abs ha0 hb1 hx
  obtain ⟨hw0, hwx1, hwx2, hw1, _, _, hdw_m, hdw0, _, _⟩ := lin_of_bounds haw_abs ha0 hb1 hx
  set u := lin_of au x; set v := lin_of av x; set w := lin_of aw x
  set u_iv : Iv := (lin_of au a, lin_of au b)
  set v_iv : Iv := (lin_of av a, lin_of av b)
  set w_iv : Iv := (lin_of aw a, lin_of aw b)
  set du_iv : Iv := (min (dlin_of au a) (dlin_of au b), max (dlin_of au a) (dlin_of au b))
  set dv_iv : Iv := (min (dlin_of av a) (dlin_of av b), max (dlin_of av a) (dlin_of av b))
  set dw_iv : Iv := (min (dlin_of aw a) (dlin_of aw b), max (dlin_of aw a) (dlin_of aw b))
  set au_iv : Iv := (min (a_lin au a) (a_lin au b), max (a_lin au a) (a_lin au b))
  set bu_iv : Iv := (min (b_lin au a) (b_lin au b), max (b_lin au a) (b_lin au b))
  set av_iv : Iv := (min (a_lin av a) (a_lin av b), max (a_lin av a) (a_lin av b))
  set bv_iv : Iv := (min (b_lin av a) (b_lin av b), max (b_lin av a) (b_lin av b))
  have h1u_lo : 0 ≤ 1 - u_iv.2 := by change 0 ≤ 1 - lin_of au b; linarith
  have h1v_lo : 0 ≤ 1 - v_iv.2 := by change 0 ≤ 1 - lin_of av b; linarith
  have h1w_lo : 0 ≤ 1 - w_iv.2 := by change 0 ≤ 1 - lin_of aw b; linarith
  have h1u : 1 - u_iv.2 ≤ 1 - u ∧ 1 - u ≤ 1 - u_iv.1 := ⟨by linarith, by linarith⟩
  have h1v : 1 - v_iv.2 ≤ 1 - v ∧ 1 - v ≤ 1 - v_iv.1 := ⟨by linarith, by linarith⟩
  have h1w : 1 - w_iv.2 ≤ 1 - w ∧ 1 - w ≤ 1 - w_iv.1 := ⟨by linarith, by linarith⟩
  set P_iv : Iv :=
    ((1 - u_iv.2) * (1 - v_iv.2) + qC * V * u_iv.1 * (1 - v_iv.2) +
       qC * W * v_iv.1 * (1 - u_iv.2) + V * W * u_iv.1 * v_iv.1,
     (1 - u_iv.1) * (1 - v_iv.1) + qC * V * u_iv.2 * (1 - v_iv.1) +
       qC * W * v_iv.2 * (1 - u_iv.1) + V * W * u_iv.2 * v_iv.2)
  set R_iv : Iv :=
    ((1 - v_iv.2) ^ 2 + 2 * qC * W * v_iv.1 * (1 - v_iv.2) + W ^ 2 * v_iv.1 ^ 2,
     (1 - v_iv.1) ^ 2 + 2 * qC * W * v_iv.2 * (1 - v_iv.1) + W ^ 2 * v_iv.2 ^ 2)
  set h_iv : Iv := (min (h_fn U0 w_iv.1) (h_fn U0 w_iv.2), max (h_fn U0 w_iv.1) (h_fn U0 w_iv.2))
  set S_iv : Iv :=
    (max (qC * h_iv.1 ^ 7) (h_iv.1 ^ 7 - 7 * (1 - qC) * U0 * w_iv.2 * (1 - w_iv.1) ^ 6),
     h_iv.2 ^ 7)
  have hP_mem : memI (P_fn V W u v) P_iv := by
    have hqV : 0 ≤ qC * V := (mul_pos qC_pos hV_pos).le
    have hqW : 0 ≤ qC * W := (mul_pos qC_pos hW_pos).le
    have hVW : 0 ≤ V * W := (mul_pos hV_pos hW_pos).le
    have ht1_lo := mul_le_mul h1u.1 h1v.1 h1v_lo (by linarith)
    have ht1_hi := mul_le_mul h1u.2 h1v.2 (by linarith) (by linarith)
    have ht2_lo := mul_le_mul_of_nonneg_left (mul_le_mul hux1 h1v.1 h1v_lo (by linarith)) hqV
    have ht2_hi := mul_le_mul_of_nonneg_left (mul_le_mul hux2 h1v.2 (by linarith) (by linarith)) hqV
    have ht3_lo := mul_le_mul_of_nonneg_left (mul_le_mul hvx1 h1u.1 h1u_lo (by linarith)) hqW
    have ht3_hi := mul_le_mul_of_nonneg_left (mul_le_mul hvx2 h1u.2 (by linarith) (by linarith)) hqW
    have ht4_lo := mul_le_mul_of_nonneg_left (mul_le_mul hux1 hvx1 hv0 (by linarith)) hVW
    have ht4_hi := mul_le_mul_of_nonneg_left (mul_le_mul hux2 hvx2 (by linarith) (by linarith)) hVW
    constructor <;> (unfold P_fn; dsimp only [P_iv, u_iv, v_iv]; linarith)
  have hR_mem : memI (R_fn W v) R_iv := by
    have hqW : 0 ≤ 2 * qC * W := mul_nonneg (mul_nonneg (by norm_num) qC_pos.le) hW_pos.le
    have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
    have ht1_lo := pow_le_pow_left₀ h1v_lo h1v.1 2
    have ht1_hi := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - v) h1v.2 2
    have ht2_lo := mul_le_mul_of_nonneg_left (mul_le_mul hvx1 h1v.1 h1v_lo (by linarith)) hqW
    have ht2_hi := mul_le_mul_of_nonneg_left (mul_le_mul hvx2 h1v.2 (by linarith) (by linarith)) hqW
    have ht3_lo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvx1 2) hW2
    have ht3_hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ v) hvx2 2) hW2
    constructor <;> (unfold R_fn; dsimp only [R_iv, v_iv]; linarith)
  have hh_mem : memI (h_fn U0 w) h_iv := by
    have h1 : memI (1 + (U0 - 1) * w)
        (min (1 + (U0 - 1) * w_iv.1) (1 + (U0 - 1) * w_iv.2),
         max (1 + (U0 - 1) * w_iv.1) (1 + (U0 - 1) * w_iv.2)) :=
      affine_mem_min_max ⟨hwx1, hwx2⟩
    have heq : ∀ s : ℝ, 1 + (U0 - 1) * s = h_fn U0 s := fun s => by unfold h_fn; ring
    simpa only [heq] using h1
  have hh_lo_pos : 0 < h_iv.1 := by
    have hq_le_h : ∀ s, 0 ≤ s → s ≤ 1 → qC ≤ h_fn U0 s := by
      intro s hs0 hs1; unfold h_fn; nlinarith [hU0.1, qC_lt_one]
    exact lt_of_lt_of_le qC_pos (le_min (hq_le_h w_iv.1 hw0 (by linarith)) (hq_le_h w_iv.2 (by linarith) hw1))
  have hh_pos : 0 < h_fn U0 w := lt_of_lt_of_le hh_lo_pos hh_mem.1
  have hS_ge_qh7 : qC * (h_fn U0 w) ^ 7 ≤ S_fn U0 w := by
    unfold S_fn
    have hbin : 7 * U0 * w * (1 - w) ^ 6 ≤ (h_fn U0 w) ^ 7 := by
      have hh_eq : h_fn U0 w = (1 - w) + U0 * w := by unfold h_fn; ring
      rw [hh_eq, add_pow]
      have hmem : (1 : ℕ) ∈ range (7 + 1) := by decide
      have hnonneg : ∀ i ∈ range (7 + 1), 0 ≤ (1 - w) ^ i * (U0 * w) ^ (7 - i) * (Nat.choose 7 i : ℝ) := by
        intro i _; have : 0 ≤ 1 - w := by linarith
        have : 0 ≤ U0 * w := mul_nonneg hU0_pos.le (by linarith)
        positivity
      -- Easier: index 6 gives choose 7 6 * (1-w)^6 * (U0*w)^1!
      have := Finset.single_le_sum hnonneg (show (6 : ℕ) ∈ range (7 + 1) by decide)
      norm_num at this
      linarith
    linarith [mul_le_mul_of_nonneg_left hbin h1q]
  have hS_mem : memI (S_fn U0 w) S_iv := by
    constructor
    · apply max_le
      · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_lo_pos.le hh_mem.1 7) qC_pos.le) hS_ge_qh7
      · unfold S_fn
        have h1 : h_iv.1 ^ 7 ≤ (h_fn U0 w) ^ 7 := pow_le_pow_left₀ hh_lo_pos.le hh_mem.1 7
        have h2 : w * (1 - w) ^ 6 ≤ w_iv.2 * (1 - w_iv.1) ^ 6 :=
          mul_le_mul hwx2 (pow_le_pow_left₀ (by linarith) h1w.2 6) (by positivity) (by linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) h1q) hU0_pos.le)
        linarith [h1, h3]
    · unfold S_fn
      have h1 : (h_fn U0 w) ^ 7 ≤ h_iv.2 ^ 7 := pow_le_pow_left₀ hh_pos.le hh_mem.2 7
      have h2 : 0 ≤ 7 * (1 - qC) * U0 * w * (1 - w) ^ 6 := by
        have : 0 ≤ 1 - w := by linarith
        have : 0 ≤ w := by linarith
        positivity
      linarith
  have hP_lo_pos : 0 < P_iv.1 := by
    have h1 : qC ^ 2 ≤ 1 := by unfold qC; norm_num
    have h2 : qC ^ 2 ≤ qC * V := by rw [sq]; exact mul_le_mul_of_nonneg_left hV.1 qC_pos.le
    have h3 : qC ^ 2 ≤ qC * W := by rw [sq]; exact mul_le_mul_of_nonneg_left hW.1 qC_pos.le
    have h4 : qC ^ 2 ≤ V * W := by rw [sq]; exact mul_le_mul hV.1 hW.1 qC_pos.le hV_pos.le
    have h1u_pos : 0 < 1 - u_iv.2 := by
      have : 1 - lin_of au b = (1 - b) * b_lin au b := by unfold lin_of b_lin; ring
      have hb_p' : 0 < b_lin au b := by
        unfold b_lin; have := (abs_le.mp hau_abs).2
        have : au * b ≤ (3 / 10) * 1 := mul_le_mul this hb1 (le_trans ha0 (le_trans hx.1 hx.2)) (by norm_num)
        linarith
      change 0 < 1 - lin_of au b; rw [this]; exact mul_pos (by linarith) hb_p'
    have h1v_pos : 0 < 1 - v_iv.2 := by
      have : 1 - lin_of av b = (1 - b) * b_lin av b := by unfold lin_of b_lin; ring
      have hb_p' : 0 < b_lin av b := by
        unfold b_lin; have := (abs_le.mp hav_abs).2
        have : av * b ≤ (3 / 10) * 1 := mul_le_mul this hb1 (le_trans ha0 (le_trans hx.1 hx.2)) (by norm_num)
        linarith
      change 0 < 1 - lin_of av b; rw [this]; exact mul_pos (by linarith) hb_p'
    have hterm1 : 0 < (1 - u_iv.2) * (1 - v_iv.2) := mul_pos h1u_pos h1v_pos
    have hterm2 : 0 ≤ qC * V * u_iv.1 * (1 - v_iv.2) :=
      mul_nonneg (mul_nonneg (mul_nonneg qC_pos.le hV_pos.le) hu0) h1v_lo
    have hterm3 : 0 ≤ qC * W * v_iv.1 * (1 - u_iv.2) :=
      mul_nonneg (mul_nonneg (mul_nonneg qC_pos.le hW_pos.le) hv0) h1u_lo
    have hterm4 : 0 ≤ V * W * u_iv.1 * v_iv.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg hV_pos.le hW_pos.le) hu0) hv0
    dsimp only [P_iv]; linarith
  have hR_lo_pos : 0 < R_iv.1 := by
    have h1v_pos : 0 < 1 - v_iv.2 := by
      have : 1 - lin_of av b = (1 - b) * b_lin av b := by unfold lin_of b_lin; ring
      have hb_p' : 0 < b_lin av b := by
        unfold b_lin; have := (abs_le.mp hav_abs).2
        have : av * b ≤ (3 / 10) * 1 := mul_le_mul this hb1 (le_trans ha0 (le_trans hx.1 hx.2)) (by norm_num)
        linarith
      change 0 < 1 - lin_of av b; rw [this]; exact mul_pos (by linarith) hb_p'
    have ht1 : 0 < (1 - v_iv.2) ^ 2 := sq_pos_of_pos h1v_pos
    have ht2 : 0 ≤ 2 * qC * W * v_iv.1 * (1 - v_iv.2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) qC_pos.le) hW_pos.le) hv0) h1v_lo
    have ht3 : 0 ≤ W ^ 2 * v_iv.1 ^ 2 := mul_nonneg (sq_nonneg W) (sq_nonneg _)
    dsimp only [R_iv]; linarith
  have hS_lo_pos : 0 < S_iv.1 := lt_of_lt_of_le (mul_pos qC_pos (pow_pos hh_lo_pos 7)) (le_max_left _ _)
  have hP_pos : 0 < P_fn V W u v := lt_of_lt_of_le hP_lo_pos hP_mem.1
  have hR_pos : 0 < R_fn W v := lt_of_lt_of_le hR_lo_pos hR_mem.1
  have hS_pos : 0 < S_fn U0 w := lt_of_lt_of_le hS_lo_pos hS_mem.1
  -- Interval bounds for Pu, Pv, Rv, Sw, Sww
  set Pu_iv : Iv := (min (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2), max (P_u_fn V W v_iv.1) (P_u_fn V W v_iv.2))
  set Pv_iv : Iv := (min (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2), max (P_v_fn V W u_iv.1) (P_v_fn V W u_iv.2))
  set Rv_iv : Iv := (min (R_v_fn W v_iv.1) (R_v_fn W v_iv.2), max (R_v_fn W v_iv.1) (R_v_fn W v_iv.2))
  have hPu_m : memI (P_u_fn V W v) Pu_iv := by
    have h1 : memI (qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * v)
        (min (qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * v_iv.1) (qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * v_iv.2),
         max (qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * v_iv.1) (qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * v_iv.2)) :=
      affine_mem_min_max ⟨hvx1, hvx2⟩
    have heq : ∀ s : ℝ, qC * V - 1 + (W * (V - qC) - (qC * V - 1)) * s = P_u_fn V W s := fun s => by unfold P_u_fn; ring
    simpa only [heq] using h1
  have hPv_m : memI (P_v_fn V W u) Pv_iv := by
    have h1 : memI (qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * u)
        (min (qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * u_iv.1) (qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * u_iv.2),
         max (qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * u_iv.1) (qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * u_iv.2)) :=
      affine_mem_min_max ⟨hux1, hux2⟩
    have heq : ∀ s : ℝ, qC * W - 1 + (V * (W - qC) - (qC * W - 1)) * s = P_v_fn V W s := fun s => by unfold P_v_fn; ring
    simpa only [heq] using h1
  have hRv_m : memI (R_v_fn W v) Rv_iv := by
    have h1 : memI (2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * v)
        (min (2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * v_iv.1) (2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * v_iv.2),
         max (2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * v_iv.1) (2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * v_iv.2)) :=
      affine_mem_min_max ⟨hvx1, hvx2⟩
    have heq : ∀ s : ℝ, 2 * (qC * W - 1) + (2 * W * (W - qC) - 2 * (qC * W - 1)) * s = R_v_fn W s := fun s => by unfold R_v_fn; ring
    simpa only [heq] using h1
  set one_w : Iv := (1 - w_iv.2, 1 - w_iv.1)
  have hSw_m : memI (S_w_fn U0 w)
      (ivSub (ivScale (7 * (U0 - 1)) (ivPowPos h_iv 6))
        (ivScale (7 * (1 - qC) * U0) (ivMul (ivPowPos one_w 5) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1)))) := by
    unfold S_w_fn
    have h1 : memI (1 - 7 * w) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1) := ⟨by linarith, by linarith⟩
    have hm := memI_mul (memI_pow_pos (p := one_w) h1w_lo h1w 5) h1
    rw [show 7 * (1 - qC) * U0 * (1 - w) ^ 5 * (1 - 7 * w) =
        7 * (1 - qC) * U0 * ((1 - w) ^ 5 * (1 - 7 * w)) by ring]
    exact memI_sub (memI_scale _ (memI_pow_pos hh_lo_pos.le hh_mem 6)) (memI_scale _ hm)
  have hSww_m : memI (S_ww_fn U0 w)
      (ivAdd (ivScale (42 * (U0 - 1) ^ 2) (ivPowPos h_iv 5))
        (ivScale (42 * (1 - qC) * U0) (ivMul (ivPowPos one_w 4) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1)))) := by
    unfold S_ww_fn
    have h1 : memI (2 - 7 * w) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1) := ⟨by linarith, by linarith⟩
    have hm := memI_mul (memI_pow_pos (p := one_w) h1w_lo h1w 4) h1
    rw [show 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w) =
        42 * (1 - qC) * U0 * ((1 - w) ^ 4 * (2 - 7 * w)) by ring]
    exact memI_add (memI_scale _ (memI_pow_pos hh_lo_pos.le hh_mem 5)) (memI_scale _ hm)
  -- Bound FG_d2 ≤ certM2
  have hFGd2 : FG_d2 lam0 U0 V W x ≤ certM2 a b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi := by
    -- 1. F_d2
    have hFd2 : F_d2 x ≤ b * (∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - a) ^ (j - 1))
        - 2 * (∑ j ∈ Icc (1 : ℕ) 7, (1 - b) ^ (j - 1)) - 1 / (1 - a) := by
      unfold F_d2
      have h1 : 1 / (1 - a) ≤ 1 / (1 - x) := one_div_le_one_div_of_le (by linarith [hx.2, hb99]) (by linarith [hx.1])
      have hneg : -1 / (1 - x) = -(1 / (1 - x)) := by ring
      rw [hneg]
      have h2 : ∑ j ∈ Icc (1 : ℕ) 7, (1 - b) ^ (j - 1) ≤ ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ (j - 1) :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith [hb99]) (by linarith [hx.2]) _
      have h3 : ∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - x) ^ (j - 1) ≤ ∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - a) ^ (j - 1) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) _) (Nat.cast_nonneg j)
      have h4 : x * ∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - x) ^ (j - 1) ≤
          b * ∑ j ∈ Icc (1 : ℕ) 6, (j : ℝ) * (1 - a) ^ (j - 1) :=
        mul_le_mul hx.2 h3 (Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg j) (pow_nonneg (by linarith [hx.2]) _)) (by linarith [hx.1, hx.2])
      linarith
    -- 2. P, R, S terms
    have hdlin_nn : ∀ {α s : ℝ}, |α| ≤ 3 / 10 → 0 ≤ s → s ≤ 1 → 0 ≤ dlin_of α s := by
      intro α s hα hs0 hs1; unfold dlin_of
      have h1 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |α * (1 - 2 * s)| ≤ 3 / 10 := by
        rw [abs_mul]; exact le_trans (mul_le_mul hα h1 (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp h2).1]
    have hdu_lo : 0 ≤ du_iv.1 := le_min (hdlin_nn hau_abs ha0 (le_trans hx.1 (le_trans hx.2 hb1)))
      (hdlin_nn hau_abs (le_trans ha0 (le_trans hx.1 hx.2)) hb1)
    have hdv_lo : 0 ≤ dv_iv.1 := le_min (hdlin_nn hav_abs ha0 (le_trans hx.1 (le_trans hx.2 hb1)))
      (hdlin_nn hav_abs (le_trans ha0 (le_trans hx.1 hx.2)) hb1)
    have hdw_lo : 0 ≤ dw_iv.1 := le_min (hdlin_nn haw_abs ha0 (le_trans hx.1 (le_trans hx.2 hb1)))
      (hdlin_nn haw_abs (le_trans ha0 (le_trans hx.1 hx.2)) hb1)
    have hPd2_m := memI_add (memI_add (memI_scale (-2 * au) hPu_m) (memI_scale (-2 * av) hPv_m))
      (memI_scale (2 * (1 - qC * (V + W) + V * W)) (memI_mul hdu_m hdv_m))
    have hRd2_m := memI_add (memI_scale (-2 * av) hRv_m)
      (memI_scale (2 * (1 - 2 * qC * W + W ^ 2)) (memI_pow_pos hdv_lo hdv_m 2))
    have hSd2_m := memI_add (memI_scale (-2 * aw) hSw_m)
      (memI_mul hSww_m (memI_pow_pos hdw_lo hdw_m 2))
    have hP_term : 4 * ((-2 * au * P_u_fn V W v - 2 * av * P_v_fn V W u +
        2 * (1 - qC * (V + W) + V * W) * dlin_of au x * dlin_of av x) / P_fn V W u v -
        ((P_u_fn V W v * dlin_of au x + P_v_fn V W u * dlin_of av x) / P_fn V W u v) ^ 2)
        ≤ 4 * max 0 (ivAdd (ivAdd (ivScale (-2 * au) Pu_iv) (ivScale (-2 * av) Pv_iv))
          (ivScale (2 * (1 - qC * (V + W) + V * W)) (ivMul du_iv dv_iv))).2 / P_iv.1 := by
      have hsq : 0 ≤ ((P_u_fn V W v * dlin_of au x + P_v_fn V W u * dlin_of av x) / P_fn V W u v) ^ 2 := sq_nonneg _
      have hnum : -2 * au * P_u_fn V W v - 2 * av * P_v_fn V W u +
          2 * (1 - qC * (V + W) + V * W) * dlin_of au x * dlin_of av x ≤
          max 0 (ivAdd (ivAdd (ivScale (-2 * au) Pu_iv) (ivScale (-2 * av) Pv_iv))
            (ivScale (2 * (1 - qC * (V + W) + V * W)) (ivMul du_iv dv_iv))).2 := by
        refine le_trans ?_ (le_max_right _ _); linarith [hPd2_m.2]
      have hdiv := div_le_div₀ (le_max_left 0 _) hnum hP_lo_pos hP_mem.1
      calc _ ≤ 4 * (max 0 _ / P_iv.1) := by linarith
        _ = _ := by ring
    have hR_term : (-2 * av * R_v_fn W v + 2 * (1 - 2 * qC * W + W ^ 2) * (dlin_of av x) ^ 2) / R_fn W v -
        (R_v_fn W v * dlin_of av x / R_fn W v) ^ 2 ≤
        max 0 (ivAdd (ivScale (-2 * av) Rv_iv)
          (ivScale (2 * (1 - 2 * qC * W + W ^ 2)) (ivPowPos dv_iv 2))).2 / R_iv.1 := by
      have hsq := sq_nonneg (R_v_fn W v * dlin_of av x / R_fn W v)
      have hnum : -2 * av * R_v_fn W v + 2 * (1 - 2 * qC * W + W ^ 2) * (dlin_of av x) ^ 2 ≤
          max 0 (ivAdd (ivScale (-2 * av) Rv_iv)
            (ivScale (2 * (1 - 2 * qC * W + W ^ 2)) (ivPowPos dv_iv 2))).2 :=
        le_trans (by linarith [hRd2_m.2]) (le_max_right _ _)
      linarith [div_le_div₀ (le_max_left 0 _) hnum hR_lo_pos hR_mem.1]
    have hS_term : (3 / 5) * ((-2 * aw * S_w_fn U0 w + S_ww_fn U0 w * (dlin_of aw x) ^ 2) / S_fn U0 w -
        (S_w_fn U0 w * dlin_of aw x / S_fn U0 w) ^ 2) ≤
        (3 / 5) * max 0 (ivAdd (ivScale (-2 * aw)
          (ivSub (ivScale (7 * (U0 - 1)) (ivPowPos h_iv 6))
            (ivScale (7 * (1 - qC) * U0) (ivMul (ivPowPos one_w 5) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1)))))
          (ivMul (ivAdd (ivScale (42 * (U0 - 1) ^ 2) (ivPowPos h_iv 5))
            (ivScale (42 * (1 - qC) * U0) (ivMul (ivPowPos one_w 4) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1))))
            (ivPowPos dw_iv 2))).2 / S_iv.1 := by
      have hsq := sq_nonneg (S_w_fn U0 w * dlin_of aw x / S_fn U0 w)
      have hnum : -2 * aw * S_w_fn U0 w + S_ww_fn U0 w * (dlin_of aw x) ^ 2 ≤
          max 0 (ivAdd (ivScale (-2 * aw)
            (ivSub (ivScale (7 * (U0 - 1)) (ivPowPos h_iv 6))
              (ivScale (7 * (1 - qC) * U0) (ivMul (ivPowPos one_w 5) (1 - 7 * w_iv.2, 1 - 7 * w_iv.1)))))
            (ivMul (ivAdd (ivScale (42 * (U0 - 1) ^ 2) (ivPowPos h_iv 5))
              (ivScale (42 * (1 - qC) * U0) (ivMul (ivPowPos one_w 4) (2 - 7 * w_iv.2, 2 - 7 * w_iv.1))))
              (ivPowPos dw_iv 2))).2 :=
        le_trans (by linarith [hSd2_m.2]) (le_max_right _ _)
      have hdiv := div_le_div₀ (le_max_left 0 _) hnum hS_lo_pos hS_mem.1
      have hsub_le : (-2 * aw * S_w_fn U0 w + S_ww_fn U0 w * (dlin_of aw x) ^ 2) / S_fn U0 w -
          (S_w_fn U0 w * dlin_of aw x / S_fn U0 w) ^ 2 ≤ _ / S_iv.1 := le_trans (sub_le_self _ hsq) hdiv
      have hmul := mul_le_mul_of_nonneg_left hsub_le (by norm_num : (0 : ℝ) ≤ 3 / 5)
      calc _ ≤ (3 / 5) * (max 0 _ / S_iv.1) := hmul
        _ = _ := by ring
    -- 3. Linear term L_d2
    have hL_m := memI_add (memI_add (memI_scale (8 * au) (show memI _ (lV_lo, lV_hi) from hlV)) (memI_scale (12 * av) (show memI _ (lW_lo, lW_hi) from hlW)))
      (memI_add (memI_scale (42 / 5 * aw) (show memI _ (lU0_lo, lU0_hi) from hlU0)) (memI_scale (-4 / 5 * au) (show memI _ (-13723 / 50000, -13721 / 50000) from log_q_bounds)))
    -- 4. Divergence terms: 2 * α * ln(a/b) ≤ 2 * α^2 / min(a, b)
    have halin_pos : ∀ {α s : ℝ}, |α| ≤ 3 / 10 → 0 ≤ s → s ≤ 1 → 0 < a_lin α s := by
      intro α s hα hs0 hs1; unfold a_lin
      have h1 : |α * (1 - s)| ≤ 3 / 10 := by
        rw [abs_mul]; have h1s : |1 - s| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        exact le_trans (mul_le_mul hα h1s (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp h1).1]
    have hblin_pos : ∀ {α s : ℝ}, |α| ≤ 3 / 10 → 0 ≤ s → s ≤ 1 → 0 < b_lin α s := by
      intro α s hα hs0 hs1; unfold b_lin
      have h1 : |α * s| ≤ 3 / 10 := by
        rw [abs_mul]; have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
        exact le_trans (mul_le_mul hα hs' (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp h1).2]
    have hb0 : 0 ≤ b := le_trans ha0 (le_trans hx.1 hx.2)
    have ha1 : a ≤ 1 := le_trans hx.1 (le_trans hx.2 hb1)
    have hau_min : 0 < min au_iv.1 bu_iv.1 := lt_min
      (lt_min (halin_pos hau_abs ha0 ha1) (halin_pos hau_abs hb0 hb1))
      (lt_min (hblin_pos hau_abs ha0 ha1) (hblin_pos hau_abs hb0 hb1))
    have hav_min : 0 < min av_iv.1 bv_iv.1 := lt_min
      (lt_min (halin_pos hav_abs ha0 ha1) (halin_pos hav_abs hb0 hb1))
      (lt_min (hblin_pos hav_abs ha0 ha1) (hblin_pos hav_abs hb0 hb1))
    have hDu_ub : 2 * au * (Real.log (a_lin au x) - Real.log (b_lin au x)) -
        au ^ 2 * dlin_of au x / (a_lin au x * b_lin au x) ≤ 2 * au ^ 2 / min au_iv.1 bu_iv.1 := by
      have hd_nn : 0 ≤ au ^ 2 * dlin_of au x / (a_lin au x * b_lin au x) :=
        div_nonneg (mul_nonneg (sq_nonneg au) hdu0) (mul_pos hau_p hbu_p).le
      have hlog : 2 * au * (Real.log (a_lin au x) - Real.log (b_lin au x)) ≤ 2 * au ^ 2 / min au_iv.1 bu_iv.1 := by
        have hab : a_lin au x - b_lin au x = au := by unfold a_lin b_lin; ring
        by_cases hα0 : 0 ≤ au
        · rw [← Real.log_div (ne_of_gt hau_p) (ne_of_gt hbu_p)]
          have hle := Real.log_le_sub_one_of_pos (div_pos hau_p hbu_p)
          have heq : a_lin au x / b_lin au x - 1 = au / b_lin au x := by field_simp [ne_of_gt hbu_p]; linarith
          have h1 : 2 * au * Real.log (a_lin au x / b_lin au x) ≤ 2 * au ^ 2 / b_lin au x := by
            rw [heq] at hle; calc 2 * au * Real.log (a_lin au x / b_lin au x)
                ≤ 2 * au * (au / b_lin au x) := mul_le_mul_of_nonneg_left hle (by linarith)
              _ = 2 * au ^ 2 / b_lin au x := by ring
          exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hau_min (le_trans (min_le_right _ _) hbu_m.1))
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hbu_p hau_p)
          have heq : b_lin au x / a_lin au x - 1 = (-au) / a_lin au x := by field_simp [ne_of_gt hau_p]; linarith
          have h2 : Real.log (a_lin au x) - Real.log (b_lin au x) = -Real.log (b_lin au x / a_lin au x) := by
            rw [Real.log_div (ne_of_gt hbu_p) (ne_of_gt hau_p)]; ring
          rw [h2]; rw [heq] at h1
          have h3 : 2 * (-au) * Real.log (b_lin au x / a_lin au x) ≤ 2 * au ^ 2 / a_lin au x := by
            calc 2 * (-au) * Real.log (b_lin au x / a_lin au x)
                ≤ 2 * (-au) * ((-au) / a_lin au x) := mul_le_mul_of_nonneg_left h1 (by linarith)
              _ = 2 * au ^ 2 / a_lin au x := by ring
          calc 2 * au * -Real.log (b_lin au x / a_lin au x) = 2 * (-au) * Real.log (b_lin au x / a_lin au x) := by ring
            _ ≤ 2 * au ^ 2 / a_lin au x := h3
            _ ≤ 2 * au ^ 2 / min au_iv.1 bu_iv.1 :=
                div_le_div_of_nonneg_left (by positivity) hau_min (le_trans (min_le_left _ _) hau_m.1)
      linarith
    have hDv_ub : 2 * av * (Real.log (a_lin av x) - Real.log (b_lin av x)) -
        av ^ 2 * dlin_of av x / (a_lin av x * b_lin av x) ≤ 2 * av ^ 2 / min av_iv.1 bv_iv.1 := by
      have hd_nn : 0 ≤ av ^ 2 * dlin_of av x / (a_lin av x * b_lin av x) :=
        div_nonneg (mul_nonneg (sq_nonneg av) hdv0) (mul_pos hav_p hbv_p).le
      have hlog : 2 * av * (Real.log (a_lin av x) - Real.log (b_lin av x)) ≤ 2 * av ^ 2 / min av_iv.1 bv_iv.1 := by
        have hab : a_lin av x - b_lin av x = av := by unfold a_lin b_lin; ring
        by_cases hα0 : 0 ≤ av
        · rw [← Real.log_div (ne_of_gt hav_p) (ne_of_gt hbv_p)]
          have hle := Real.log_le_sub_one_of_pos (div_pos hav_p hbv_p)
          have heq : a_lin av x / b_lin av x - 1 = av / b_lin av x := by field_simp [ne_of_gt hbv_p]; linarith
          have h1 : 2 * av * Real.log (a_lin av x / b_lin av x) ≤ 2 * av ^ 2 / b_lin av x := by
            rw [heq] at hle; calc 2 * av * Real.log (a_lin av x / b_lin av x)
                ≤ 2 * av * (av / b_lin av x) := mul_le_mul_of_nonneg_left hle (by linarith)
              _ = 2 * av ^ 2 / b_lin av x := by ring
          exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hav_min (le_trans (min_le_right _ _) hbv_m.1))
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hbv_p hav_p)
          have heq : b_lin av x / a_lin av x - 1 = (-av) / a_lin av x := by field_simp [ne_of_gt hav_p]; linarith
          have h2 : Real.log (a_lin av x) - Real.log (b_lin av x) = -Real.log (b_lin av x / a_lin av x) := by
            rw [Real.log_div (ne_of_gt hbv_p) (ne_of_gt hav_p)]; ring
          rw [h2]; rw [heq] at h1
          have h3 : 2 * (-av) * Real.log (b_lin av x / a_lin av x) ≤ 2 * av ^ 2 / a_lin av x := by
            calc 2 * (-av) * Real.log (b_lin av x / a_lin av x)
                ≤ 2 * (-av) * ((-av) / a_lin av x) := mul_le_mul_of_nonneg_left h1 (by linarith)
              _ = 2 * av ^ 2 / a_lin av x := by ring
          calc 2 * av * -Real.log (b_lin av x / a_lin av x) = 2 * (-av) * Real.log (b_lin av x / a_lin av x) := by ring
            _ ≤ 2 * av ^ 2 / a_lin av x := h3
            _ ≤ 2 * av ^ 2 / min av_iv.1 bv_iv.1 :=
                div_le_div_of_nonneg_left (by positivity) hav_min (le_trans (min_le_left _ _) hav_m.1)
      linarith
    unfold FG_d2 certM2
    refine le_trans ?_ (le_max_right 0 _)
    have hL2 : 8 * au * Real.log V + 12 * av * Real.log W + (42 / 5 * aw * Real.log U0 + -4 / 5 * au * Real.log qC) ≤ _ := hL_m.2
    have hDu' : (2 / 5) * (2 * au * (Real.log (a_lin au x) - Real.log (b_lin au x)) -
        au ^ 2 * dlin_of au x / (a_lin au x * b_lin au x)) ≤ (4 / 5) * au ^ 2 / min au_iv.1 bu_iv.1 := by
      have := mul_le_mul_of_nonneg_left hDu_ub (by norm_num : (0 : ℝ) ≤ 2 / 5)
      calc _ ≤ (2 / 5) * (2 * au ^ 2 / min au_iv.1 bu_iv.1) := this
        _ = _ := by ring
    have hDv' : (3 / 5) * (2 * av * (Real.log (a_lin av x) - Real.log (b_lin av x)) -
        av ^ 2 * dlin_of av x / (a_lin av x * b_lin av x)) ≤ (6 / 5) * av ^ 2 / min av_iv.1 bv_iv.1 := by
      have := mul_le_mul_of_nonneg_left hDv_ub (by norm_num : (0 : ℝ) ≤ 3 / 5)
      calc _ ≤ (3 / 5) * (2 * av ^ 2 / min av_iv.1 bv_iv.1) := this
        _ = _ := by ring
    dsimp only [au, av, aw, u, v, w, u_iv, v_iv, w_iv, du_iv, dv_iv, dw_iv, au_iv, bu_iv, av_iv, bv_iv, P_iv, R_iv, h_iv, S_iv, Pu_iv, Pv_iv, Rv_iv, one_w] at hP_term hR_term hS_term hL2 hDu' hDv' ⊢
    linarith [hFd2, hP_term, hR_term, hS_term, hL2, hDu', hDv']
  -- Bound |dG_t_d1| ≤ certMdG
  have hdGd1 : |dG_t_d1 lam0 U0 V W x| ≤ certMdG a b lam0 U0 V W := by
    unfold dG_t_d1 certMdG
    apply abs_le_ivAbsMax
    have hP2_lo : 0 < (ivPowPos P_iv 2).1 := pow_pos hP_lo_pos 2
    have hP2_m : memI (P_fn V W u v ^ 2) (ivPowPos P_iv 2) := memI_pow_pos hP_lo_pos.le hP_mem 2
    have hdPt_m := memI_sub (memI_scale (3 / 5) hPu_m) (memI_scale (2 / 5) hPv_m)
    have hdPtx_m := memI_scale (1 - qC * (V + W) + V * W)
      (memI_sub (memI_scale (3 / 5) hdv_m) (memI_scale (2 / 5) hdu_m))
    have hPx_m := memI_add (memI_mul hPu_m hdu_m) (memI_mul hPv_m hdv_m)
    have hdGP_m := memI_scale 4 (memI_sub (memI_div_pos hP_lo_pos hdPtx_m hP_mem)
      (memI_div_pos hP2_lo (memI_mul hdPt_m hPx_m) hP2_m))
    have hlnR_m := memI_sub (memI_div_pos hR_lo_pos (memI_const (2 * (1 - 2 * qC * W + W ^ 2))) hR_mem)
      (memI_sq_pos (memI_div_pos hR_lo_pos hRv_m hR_mem))
    have hdGR_m := memI_scale (-2 / 5) (memI_mul hlnR_m hdv_m)
    have hlnS_m := memI_sub (memI_div_pos hS_lo_pos hSww_m hS_mem)
      (memI_sq_pos (memI_div_pos hS_lo_pos hSw_m hS_mem))
    have hdGS_m := memI_scale (-12 / 175) (memI_mul hlnS_m hdw_m)
    have halin_pos : ∀ {α s : ℝ}, |α| ≤ 3 / 10 → 0 ≤ s → s ≤ 1 → 0 < a_lin α s := by
      intro α s hα hs0 hs1; unfold a_lin
      have h1 : |α * (1 - s)| ≤ 3 / 10 := by
        rw [abs_mul]; have h1s : |1 - s| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        exact le_trans (mul_le_mul hα h1s (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp h1).1]
    have hblin_pos : ∀ {α s : ℝ}, |α| ≤ 3 / 10 → 0 ≤ s → s ≤ 1 → 0 < b_lin α s := by
      intro α s hα hs0 hs1; unfold b_lin
      have h1 : |α * s| ≤ 3 / 10 := by
        rw [abs_mul]; have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
        exact le_trans (mul_le_mul hα hs' (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith [(abs_le.mp h1).2]
    have hb0 : 0 ≤ b := le_trans ha0 (le_trans hx.1 hx.2)
    have ha1 : a ≤ 1 := le_trans hx.1 (le_trans hx.2 hb1)
    have hau_lo : 0 < au_iv.1 := lt_min (halin_pos hau_abs ha0 ha1) (halin_pos hau_abs hb0 hb1)
    have hbu_lo : 0 < bu_iv.1 := lt_min (hblin_pos hau_abs ha0 ha1) (hblin_pos hau_abs hb0 hb1)
    have hav_lo : 0 < av_iv.1 := lt_min (halin_pos hav_abs ha0 ha1) (halin_pos hav_abs hb0 hb1)
    have hbv_lo : 0 < bv_iv.1 := lt_min (hblin_pos hav_abs ha0 ha1) (hblin_pos hav_abs hb0 hb1)
    have haubu_m := memI_mul hau_m hbu_m
    have haubu_lo : 0 < (ivMul au_iv bu_iv).1 := by
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
        exact mul_pos (lt_of_lt_of_le hau_lo (by first | exact le_rfl | exact le_trans (min_le_left _ _) (le_max_left _ _) | exact le_trans (min_le_right _ _) (le_max_right _ _) | exact le_min (min_le_left _ _ |>.trans (le_max_left _ _)) (min_le_right _ _ |>.trans (le_max_right _ _))))
          (lt_of_lt_of_le hbu_lo (by first | exact le_rfl | exact le_trans (min_le_left _ _) (le_max_left _ _) | exact le_trans (min_le_right _ _) (le_max_right _ _) | exact le_min (min_le_left _ _ |>.trans (le_max_left _ _)) (min_le_right _ _ |>.trans (le_max_right _ _))))
    have havbv_m := memI_mul hav_m hbv_m
    have havbv_lo : 0 < (ivMul av_iv bv_iv).1 := by
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
        exact mul_pos (lt_of_lt_of_le hav_lo (by first | exact le_rfl | exact le_trans (min_le_left _ _) (le_max_left _ _) | exact le_trans (min_le_right _ _) (le_max_right _ _) | exact le_min (min_le_left _ _ |>.trans (le_max_left _ _)) (min_le_right _ _ |>.trans (le_max_right _ _))))
          (lt_of_lt_of_le hbv_lo (by first | exact le_rfl | exact le_trans (min_le_left _ _) (le_max_left _ _) | exact le_trans (min_le_right _ _) (le_max_right _ _) | exact le_min (min_le_left _ _ |>.trans (le_max_left _ _)) (min_le_right _ _ |>.trans (le_max_right _ _))))
    have hdGD_m := memI_add (memI_div_pos haubu_lo (memI_const ((-6 / 25) * au ^ 2)) haubu_m)
      (memI_div_pos havbv_lo (memI_const ((6 / 25) * av ^ 2)) havbv_m)
    have hall := memI_add (memI_add hdGP_m hdGR_m) (memI_add hdGS_m hdGD_m)
    have hval : 4 * ((1 - qC * (V + W) + V * W) * (3 / 5 * dlin_of av x - 2 / 5 * dlin_of au x) / P_fn V W u v -
          (3 / 5 * P_u_fn V W v - 2 / 5 * P_v_fn V W u) * (P_u_fn V W v * dlin_of au x + P_v_fn V W u * dlin_of av x) / P_fn V W u v ^ 2) +
        (-2 / 5) * ((2 * (1 - 2 * qC * W + W ^ 2) / R_fn W v - (R_v_fn W v / R_fn W v) ^ 2) * dlin_of av x) +
        ((-12 / 175) * ((S_ww_fn U0 w / S_fn U0 w - (S_w_fn U0 w / S_fn U0 w) ^ 2) * dlin_of aw x) +
        ((-6 / 25) * au ^ 2 / (a_lin au x * b_lin au x) + (6 / 25) * av ^ 2 / (a_lin av x * b_lin av x))) =
        4 * ((1 - qC * (V + W) + V * W) * (3 / 5 * dlin_of av x - 2 / 5 * dlin_of au x) / P_fn V W u v -
          (3 / 5 * P_u_fn V W v - 2 / 5 * P_v_fn V W u) * (P_u_fn V W v * dlin_of au x + P_v_fn V W u * dlin_of av x) / P_fn V W u v ^ 2) +
        (-2 / 5) * (2 * (1 - 2 * qC * W + W ^ 2) / R_fn W v - (R_v_fn W v / R_fn W v) ^ 2) * dlin_of av x +
        (-12 / 175) * (S_ww_fn U0 w / S_fn U0 w - (S_w_fn U0 w / S_fn U0 w) ^ 2) * dlin_of aw x +
        (-6 / 25) * au ^ 2 / (a_lin au x * b_lin au x) + (6 / 25) * av ^ 2 / (a_lin av x * b_lin av x) := by ring
    convert hall using 1; simpa only [add_assoc] using hval.symm
  exact ⟨hP_pos, hR_pos, hS_pos, hau_p, hbu_p, hav_p, hbv_p, hFGd2, hdGd1⟩

private theorem B_le_of_cert
    (a b lam0 U0 V W M2 MdG : ℝ)
    (ly_lo ly_hi lP_lo lP_hi lR_lo lR_hi lS_lo lS_hi
     lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi
     lau_lo lau_hi lbu_lo lbu_hi lav_lo lav_hi lbv_lo lbv_hi : ℝ)
    (h_dom : 0 ≤ a ∧ a < b ∧ b ≤ 99 / 100 ∧ |lam0| ≤ 1 / 2 ∧
      qC ≤ U0 ∧ U0 ≤ invQC ∧ qC ≤ V ∧ V ≤ invQC ∧ qC ≤ W ∧ W ≤ invQC)
    (h_M2_nn : 0 ≤ M2) (h_MdG_nn : 0 ≤ MdG)
    (hly : let z := (a + b) / 2; ly_lo ≤ Real.log (1 - z) ∧ Real.log (1 - z) ≤ ly_hi)
    (hlP : let z := (a + b) / 2
      lP_lo ≤ Real.log (P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)) ∧
      Real.log (P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)) ≤ lP_hi)
    (hlR : let z := (a + b) / 2
      lR_lo ≤ Real.log (R_fn W (lin_of (-2 * lam0 / 5) z)) ∧
      Real.log (R_fn W (lin_of (-2 * lam0 / 5) z)) ≤ lR_hi)
    (hlS : let z := (a + b) / 2
      lS_lo ≤ Real.log (S_fn U0 (lin_of (-4 * lam0 / 35) z)) ∧
      Real.log (S_fn U0 (lin_of (-4 * lam0 / 35) z)) ≤ lS_hi)
    (hlV : lV_lo ≤ Real.log V ∧ Real.log V ≤ lV_hi)
    (hlW : lW_lo ≤ Real.log W ∧ Real.log W ≤ lW_hi)
    (hlU0 : lU0_lo ≤ Real.log U0 ∧ Real.log U0 ≤ lU0_hi)
    (hlau : let z := (a + b) / 2; lau_lo ≤ Real.log (a_lin (3 * lam0 / 5) z) ∧ Real.log (a_lin (3 * lam0 / 5) z) ≤ lau_hi)
    (hlbu : let z := (a + b) / 2; lbu_lo ≤ Real.log (b_lin (3 * lam0 / 5) z) ∧ Real.log (b_lin (3 * lam0 / 5) z) ≤ lbu_hi)
    (hlav : let z := (a + b) / 2; lav_lo ≤ Real.log (a_lin (-2 * lam0 / 5) z) ∧ Real.log (a_lin (-2 * lam0 / 5) z) ≤ lav_hi)
    (hlbv : let z := (a + b) / 2; lbv_lo ≤ Real.log (b_lin (-2 * lam0 / 5) z) ∧ Real.log (b_lin (-2 * lam0 / 5) z) ≤ lbv_hi)
    (h_M2 : certM2 a b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi ≤ M2)
    (h_MdG : certMdG a b lam0 U0 V W ≤ MdG)
    (h_final :
      let z := (a + b) / 2; let r := (b - a) / 2
      let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
      let u0 := lin_of au z; let v0 := lin_of av z; let w0 := lin_of aw z
      let du0 := dlin_of au z; let dv0 := dlin_of av z; let dw0 := dlin_of aw z
      let P0 := P_fn V W u0 v0; let R0 := R_fn W v0; let S0 := S_fn U0 w0
      let Pu0 := P_u_fn V W v0; let Pv0 := P_v_fn V W u0
      let Rv0 := R_v_fn W v0; let Sw0 := S_w_fn U0 w0
      let lq : Iv := (-13723 / 50000, -13721 / 50000)
      let F_iv := ivAdd (ivScale (-(1 - z)) (ly_lo, ly_hi)) (ivConst (F_poly z))
      let G_iv :=
        ivAdd (ivAdd (ivAdd (ivScale 4 (lP_lo, lP_hi)) (lR_lo, lR_hi))
          (ivAdd (ivScale (3 / 5) (lS_lo, lS_hi)) (ivScale (-4 * u0) (lV_lo, lV_hi))))
        (ivAdd (ivAdd (ivScale (-6 * v0) (lW_lo, lW_hi)) (ivScale (-21 / 5 * w0) (lU0_lo, lU0_hi)))
          (ivAdd (ivAdd (ivScale (2 / 5 * u0) lq) (ivConst (6 * etaC * (invQC - 1) * u0)))
            (ivAdd (ivAdd (ivScale (-2 / 5 * u0) (lau_lo, lau_hi)) (ivScale (-2 / 5 * (1 - u0)) (lbu_lo, lbu_hi)))
              (ivAdd (ivScale (-3 / 5 * v0) (lav_lo, lav_hi)) (ivScale (-3 / 5 * (1 - v0)) (lbv_lo, lbv_hi))))))
      let FG_iv := ivAdd F_iv G_iv
      let dF_iv := ivAdd (ly_lo, ly_hi) (ivConst (1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ j / (j : ℝ) - z * ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ (j - 1)))
      let dG_rat := 4 * (Pu0 * du0 + Pv0 * dv0) / P0 + Rv0 * dv0 / R0 + (3 / 5) * Sw0 * dw0 / S0
        + 6 * etaC * (invQC - 1) * du0 + (2 / 5) * au + (3 / 5) * av
      let dG_iv :=
        ivAdd (ivAdd (ivConst dG_rat) (ivScale (-4 * du0) (lV_lo, lV_hi)))
        (ivAdd (ivAdd (ivScale (-6 * dv0) (lW_lo, lW_hi)) (ivScale (-21 / 5 * dw0) (lU0_lo, lU0_hi)))
          (ivAdd (ivScale (2 / 5 * du0) lq)
            (ivAdd (ivScale (-2 / 5 * du0) (ivSub (lau_lo, lau_hi) (lbu_lo, lbu_hi)))
              (ivScale (-3 / 5 * dv0) (ivSub (lav_lo, lav_hi) (lbv_lo, lbv_hi))))))
      let dFG_iv := ivAdd dF_iv dG_iv
      let dGt_rat := 4 * ((3 / 5) * Pu0 - (2 / 5) * Pv0) / P0 + (-2 / 5) * Rv0 / R0
        + (3 / 5) * (-4 / 35) * Sw0 / S0 + (18 / 5) * etaC * (invQC - 1)
      let dGt_iv :=
        ivAdd (ivAdd (ivConst dGt_rat) (ivScale (-12 / 5) (lV_lo, lV_hi)))
        (ivAdd (ivAdd (ivScale (12 / 5) (lW_lo, lW_hi)) (ivScale (12 / 25) (lU0_lo, lU0_hi)))
          (ivAdd (ivScale (6 / 25) lq)
            (ivAdd (ivScale (-6 / 25) (ivSub (lau_lo, lau_hi) (lbu_lo, lbu_hi)))
              (ivScale (6 / 25) (ivSub (lav_lo, lav_hi) (lbv_lo, lbv_hi))))))
      let max_xy := if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then (1 / 4 : ℝ) else max (a * (1 - a)) (b * (1 - b))
      FG_iv.2 + r * ivAbsMax dFG_iv + M2 / 2 * r ^ 2
        + (125 / 24) * max_xy * (ivAbsMax dGt_iv + r * MdG) ^ 2 ≤ -1 / 10000)
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    B_fn lam0 U0 V W x ≤ -1 / 10000 := by
  obtain ⟨ha0, hab, hb99, hlam, hU01, hU02, hV1, hV2, hW1, hW2⟩ := h_dom
  let z := (a + b) / 2
  let r := (b - a) / 2
  have hz : z ∈ Set.Icc a b := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hx : x ∈ Set.Icc a b := ⟨hxa, hxb⟩
  have hxz : |x - z| ≤ r := abs_le.mpr ⟨by dsimp [z, r]; linarith, by dsimp [z, r]; linarith⟩
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hpw : ∀ t ∈ Set.Icc a b,
      0 < P_fn V W (lin_of (3 * lam0 / 5) t) (lin_of (-2 * lam0 / 5) t) ∧
      0 < R_fn W (lin_of (-2 * lam0 / 5) t) ∧
      0 < S_fn U0 (lin_of (-4 * lam0 / 35) t) ∧
      0 < a_lin (3 * lam0 / 5) t ∧ 0 < b_lin (3 * lam0 / 5) t ∧
      0 < a_lin (-2 * lam0 / 5) t ∧ 0 < b_lin (-2 * lam0 / 5) t ∧
      FG_d2 lam0 U0 V W t ≤ M2 ∧ |dG_t_d1 lam0 U0 V W t| ≤ MdG := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      interval_pointwise_bounds ha0 hb99 hlam ⟨hU01, hU02⟩ ⟨hV1, hV2⟩ ⟨hW1, hW2⟩ hlV hlW hlU0 ht
    exact ⟨h1, h2, h3, h4, h5, h6, h7, le_trans h8 h_M2, le_trans h9 h_MdG⟩
  have hFG_tay := taylor_upper_of_d2 hz h_M2_nn
    (fun t ht => have p := hpw t ht; hasDerivAt_FG_fn (by linarith [ht.2]) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => have p := hpw t ht; hasDerivAt_FG_d1 (by linarith [ht.2]) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => (hpw t ht).2.2.2.2.2.2.2.1) hx
  have hdG_lip := lip_abs_of_deriv_le hz h_MdG_nn
    (fun t ht => have p := hpw t ht; hasDerivAt_dG_t_fn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => (hpw t ht).2.2.2.2.2.2.2.2) hx
  let lq : Iv := (-13723 / 50000, -13721 / 50000)
  let FGz_iv := ivAdd (ivAdd (ivScale (-(1 - z)) (ly_lo, ly_hi)) (ivConst (F_poly z)))
    (ivAdd (ivAdd (ivAdd (ivScale 4 (lP_lo, lP_hi)) (lR_lo, lR_hi))
      (ivAdd (ivScale (3 / 5) (lS_lo, lS_hi)) (ivScale (-4 * lin_of (3 * lam0 / 5) z) (lV_lo, lV_hi))))
    (ivAdd (ivAdd (ivScale (-6 * lin_of (-2 * lam0 / 5) z) (lW_lo, lW_hi))
        (ivScale (-21 / 5 * lin_of (-4 * lam0 / 35) z) (lU0_lo, lU0_hi)))
      (ivAdd (ivAdd (ivScale (2 / 5 * lin_of (3 * lam0 / 5) z) lq)
          (ivConst (6 * etaC * (invQC - 1) * lin_of (3 * lam0 / 5) z)))
        (ivAdd (ivAdd (ivScale (-2 / 5 * lin_of (3 * lam0 / 5) z) (lau_lo, lau_hi))
            (ivScale (-2 / 5 * (1 - lin_of (3 * lam0 / 5) z)) (lbu_lo, lbu_hi)))
          (ivAdd (ivScale (-3 / 5 * lin_of (-2 * lam0 / 5) z) (lav_lo, lav_hi))
            (ivScale (-3 / 5 * (1 - lin_of (-2 * lam0 / 5) z)) (lbv_lo, lbv_hi)))))))
  have hFGz_m : memI (FG_fn lam0 U0 V W z) FGz_iv := by
    have hF_m := memI_add (memI_scale (-(1 - z)) (show memI (Real.log (1 - z)) (ly_lo, ly_hi) from hly)) (memI_const (F_poly z))
    have hG_m :=
      memI_add (memI_add (memI_add (memI_scale 4 (show memI _ (lP_lo, lP_hi) from hlP)) (show memI _ (lR_lo, lR_hi) from hlR))
        (memI_add (memI_scale (3 / 5) (show memI _ (lS_lo, lS_hi) from hlS)) (memI_scale (-4 * lin_of (3 * lam0 / 5) z) (show memI _ (lV_lo, lV_hi) from hlV))))
      (memI_add (memI_add (memI_scale (-6 * lin_of (-2 * lam0 / 5) z) (show memI _ (lW_lo, lW_hi) from hlW))
          (memI_scale (-21 / 5 * lin_of (-4 * lam0 / 35) z) (show memI _ (lU0_lo, lU0_hi) from hlU0)))
        (memI_add (memI_add (memI_scale (2 / 5 * lin_of (3 * lam0 / 5) z) (show memI _ lq from log_q_bounds))
            (memI_const (6 * etaC * (invQC - 1) * lin_of (3 * lam0 / 5) z)))
          (memI_add (memI_add (memI_scale (-2 / 5 * lin_of (3 * lam0 / 5) z) (show memI _ (lau_lo, lau_hi) from hlau))
              (memI_scale (-2 / 5 * (1 - lin_of (3 * lam0 / 5) z)) (show memI _ (lbu_lo, lbu_hi) from hlbu)))
            (memI_add (memI_scale (-3 / 5 * lin_of (-2 * lam0 / 5) z) (show memI _ (lav_lo, lav_hi) from hlav))
              (memI_scale (-3 / 5 * (1 - lin_of (-2 * lam0 / 5) z)) (show memI _ (lbv_lo, lbv_hi) from hlbv))))))
    have := memI_add hF_m hG_m
    convert this using 1
    simp only [FG_fn, F_fn, u_of, v_of, w_of, lin_of, au_fn, bu_fn, av_fn, bv_fn, a_lin, b_lin, z]; ring
  let dFGz_iv := ivAdd (ivAdd (ly_lo, ly_hi) (ivConst (1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ j / (j : ℝ) - z * ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ (j - 1))))
    (ivAdd (ivAdd (ivConst (4 * (P_u_fn V W (lin_of (-2 * lam0 / 5) z) * dlin_of (3 * lam0 / 5) z +
        P_v_fn V W (lin_of (3 * lam0 / 5) z) * dlin_of (-2 * lam0 / 5) z) / P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)
      + R_v_fn W (lin_of (-2 * lam0 / 5) z) * dlin_of (-2 * lam0 / 5) z / R_fn W (lin_of (-2 * lam0 / 5) z)
      + (3 / 5) * S_w_fn U0 (lin_of (-4 * lam0 / 35) z) * dlin_of (-4 * lam0 / 35) z / S_fn U0 (lin_of (-4 * lam0 / 35) z)
      + 6 * etaC * (invQC - 1) * dlin_of (3 * lam0 / 5) z + (2 / 5) * (3 * lam0 / 5) + (3 / 5) * (-2 * lam0 / 5)))
      (ivScale (-4 * dlin_of (3 * lam0 / 5) z) (lV_lo, lV_hi)))
    (ivAdd (ivAdd (ivScale (-6 * dlin_of (-2 * lam0 / 5) z) (lW_lo, lW_hi))
        (ivScale (-21 / 5 * dlin_of (-4 * lam0 / 35) z) (lU0_lo, lU0_hi)))
      (ivAdd (ivScale (2 / 5 * dlin_of (3 * lam0 / 5) z) lq)
        (ivAdd (ivScale (-2 / 5 * dlin_of (3 * lam0 / 5) z) (ivSub (lau_lo, lau_hi) (lbu_lo, lbu_hi)))
          (ivScale (-3 / 5 * dlin_of (-2 * lam0 / 5) z) (ivSub (lav_lo, lav_hi) (lbv_lo, lbv_hi)))))))
  have hdFGz_m : memI (FG_d1 lam0 U0 V W z) dFGz_iv := by
    have hF_m := memI_add (show memI _ (ly_lo, ly_hi) from hly) (memI_const (1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ j / (j : ℝ) - z * ∑ j ∈ Icc (1 : ℕ) 7, (1 - z) ^ (j - 1)))
    have hG_m :=
      memI_add (memI_add (memI_const (4 * (P_u_fn V W (lin_of (-2 * lam0 / 5) z) * dlin_of (3 * lam0 / 5) z +
            P_v_fn V W (lin_of (3 * lam0 / 5) z) * dlin_of (-2 * lam0 / 5) z) / P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)
          + R_v_fn W (lin_of (-2 * lam0 / 5) z) * dlin_of (-2 * lam0 / 5) z / R_fn W (lin_of (-2 * lam0 / 5) z)
          + (3 / 5) * S_w_fn U0 (lin_of (-4 * lam0 / 35) z) * dlin_of (-4 * lam0 / 35) z / S_fn U0 (lin_of (-4 * lam0 / 35) z)
          + 6 * etaC * (invQC - 1) * dlin_of (3 * lam0 / 5) z + (2 / 5) * (3 * lam0 / 5) + (3 / 5) * (-2 * lam0 / 5)))
          (memI_scale (-4 * dlin_of (3 * lam0 / 5) z) (show memI _ (lV_lo, lV_hi) from hlV)))
      (memI_add (memI_add (memI_scale (-6 * dlin_of (-2 * lam0 / 5) z) (show memI _ (lW_lo, lW_hi) from hlW))
          (memI_scale (-21 / 5 * dlin_of (-4 * lam0 / 35) z) (show memI _ (lU0_lo, lU0_hi) from hlU0)))
        (memI_add (memI_scale (2 / 5 * dlin_of (3 * lam0 / 5) z) (show memI _ lq from log_q_bounds))
          (memI_add (memI_scale (-2 / 5 * dlin_of (3 * lam0 / 5) z) (memI_sub (show memI _ (lau_lo, lau_hi) from hlau) (show memI _ (lbu_lo, lbu_hi) from hlbu)))
            (memI_scale (-3 / 5 * dlin_of (-2 * lam0 / 5) z) (memI_sub (show memI _ (lav_lo, lav_hi) from hlav) (show memI _ (lbv_lo, lbv_hi) from hlbv))))))
    have := memI_add hF_m hG_m
    convert this using 1
    simp only [FG_d1, F_d1, z]; ring
  let dGtz_iv := ivAdd (ivAdd (ivConst (4 * ((3 / 5) * P_u_fn V W (lin_of (-2 * lam0 / 5) z) - (2 / 5) * P_v_fn V W (lin_of (3 * lam0 / 5) z)) / P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)
      + (-2 / 5) * R_v_fn W (lin_of (-2 * lam0 / 5) z) / R_fn W (lin_of (-2 * lam0 / 5) z)
      + (3 / 5) * (-4 / 35) * S_w_fn U0 (lin_of (-4 * lam0 / 35) z) / S_fn U0 (lin_of (-4 * lam0 / 35) z)
      + (18 / 5) * etaC * (invQC - 1)))
      (ivScale (-12 / 5) (lV_lo, lV_hi)))
    (ivAdd (ivAdd (ivScale (12 / 5) (lW_lo, lW_hi)) (ivScale (12 / 25) (lU0_lo, lU0_hi)))
      (ivAdd (ivScale (6 / 25) lq)
        (ivAdd (ivScale (-6 / 25) (ivSub (lau_lo, lau_hi) (lbu_lo, lbu_hi)))
          (ivScale (6 / 25) (ivSub (lav_lo, lav_hi) (lbv_lo, lbv_hi))))))
  have hdGtz_m : memI (dG_t_fn lam0 U0 V W z) dGtz_iv := by
    have :=
      memI_add (memI_add (memI_const (4 * ((3 / 5) * P_u_fn V W (lin_of (-2 * lam0 / 5) z) - (2 / 5) * P_v_fn V W (lin_of (3 * lam0 / 5) z)) / P_fn V W (lin_of (3 * lam0 / 5) z) (lin_of (-2 * lam0 / 5) z)
          + (-2 / 5) * R_v_fn W (lin_of (-2 * lam0 / 5) z) / R_fn W (lin_of (-2 * lam0 / 5) z)
          + (3 / 5) * (-4 / 35) * S_w_fn U0 (lin_of (-4 * lam0 / 35) z) / S_fn U0 (lin_of (-4 * lam0 / 35) z)
          + (18 / 5) * etaC * (invQC - 1)))
          (memI_scale (-12 / 5) (show memI _ (lV_lo, lV_hi) from hlV)))
      (memI_add (memI_add (memI_scale (12 / 5) (show memI _ (lW_lo, lW_hi) from hlW)) (memI_scale (12 / 25) (show memI _ (lU0_lo, lU0_hi) from hlU0)))
        (memI_add (memI_scale (6 / 25) (show memI _ lq from log_q_bounds))
          (memI_add (memI_scale (-6 / 25) (memI_sub (show memI _ (lau_lo, lau_hi) from hlau) (show memI _ (lbu_lo, lbu_hi) from hlbu)))
            (memI_scale (6 / 25) (memI_sub (show memI _ (lav_lo, lav_hi) from hlav) (show memI _ (lbv_lo, lbv_hi) from hlbv))))))
    convert this using 1
    simp only [dG_t_fn, u_of, v_of, w_of, lin_of, au_fn, bu_fn, av_fn, bv_fn, a_lin, b_lin, z]; ring
  have hxy : x * (1 - x) ≤ if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then (1 / 4 : ℝ) else max (a * (1 - a)) (b * (1 - b)) := by
    split_ifs with hhalf
    · linarith [sq_nonneg (x - 1 / 2)]
    · by_cases h1 : b < 1 / 2
      · have : b * (1 - b) - x * (1 - x) = (b - x) * (1 - b - x) := by ring
        have hnn := mul_nonneg (by linarith : 0 ≤ b - x) (by linarith : 0 ≤ 1 - b - x)
        exact le_trans (by linarith) (le_max_right _ _)
      · have h2 : 1 / 2 < a := by by_contra h; exact hhalf ⟨le_of_not_gt h, le_of_not_gt h1⟩
        have : a * (1 - a) - x * (1 - x) = (x - a) * (x + a - 1) := by ring
        have hnn := mul_nonneg (by linarith : 0 ≤ x - a) (by linarith : 0 ≤ x + a - 1)
        exact le_trans (by linarith) (le_max_left _ _)
  have hlin_term : FG_d1 lam0 U0 V W z * (x - z) ≤ r * ivAbsMax dFGz_iv :=
    le_trans (le_abs_self _) (by
      rw [abs_mul, mul_comm r]
      exact mul_le_mul (abs_le_ivAbsMax hdFGz_m) hxz (abs_nonneg _)
        (le_trans (abs_nonneg _) (abs_le_ivAbsMax hdFGz_m)))
  have hquad_term : M2 / 2 * (x - z) ^ 2 ≤ M2 / 2 * r ^ 2 := by
    have : (x - z) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (x - z)]; exact pow_le_pow_left₀ (abs_nonneg _) hxz 2
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hdG_sq : (dG_t_fn lam0 U0 V W x) ^ 2 ≤ (ivAbsMax dGtz_iv + r * MdG) ^ 2 := by
    rw [← sq_abs (dG_t_fn lam0 U0 V W x)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc |dG_t_fn lam0 U0 V W x|
        ≤ |dG_t_fn lam0 U0 V W z| + MdG * |x - z| := hdG_lip
      _ ≤ ivAbsMax dGtz_iv + r * MdG := by
          have := mul_le_mul_of_nonneg_left hxz h_MdG_nn
          linarith [abs_le_ivAbsMax hdGtz_m, this]
  have hxy_nn : 0 ≤ x * (1 - x) := mul_nonneg (le_trans ha0 hxa) (by linarith [hxb, hb99])
  have henv : (125 / 24) * x * (1 - x) * (dG_t_fn lam0 U0 V W x) ^ 2 ≤
      (125 / 24) * (if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then (1 / 4 : ℝ) else max (a * (1 - a)) (b * (1 - b))) *
      (ivAbsMax dGtz_iv + r * MdG) ^ 2 := by
    have h := mul_le_mul hxy hdG_sq (sq_nonneg _) (le_trans hxy_nn hxy)
    linarith
  have hfin : FGz_iv.2 + r * ivAbsMax dFGz_iv + M2 / 2 * r ^ 2 +
      (125 / 24) * (if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then (1 / 4 : ℝ) else max (a * (1 - a)) (b * (1 - b))) *
      (ivAbsMax dGtz_iv + r * MdG) ^ 2 ≤ -1 / 10000 := h_final
  unfold B_fn
  linarith [hFG_tay, hFGz_m.2, hlin_term, hquad_term, henv, hfin]

private theorem B_slope_le_of_cert
    (b lam0 U0 V W M2 MdG : ℝ)
    (lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi lau_lo lau_hi lav_lo lav_hi : ℝ)
    (h_dom : 0 < b ∧ b ≤ 99 / 100 ∧ |lam0| ≤ 1 / 2 ∧
      qC ≤ U0 ∧ U0 ≤ invQC ∧ qC ≤ V ∧ V ≤ invQC ∧ qC ≤ W ∧ W ≤ invQC)
    (h_M2_nn : 0 ≤ M2) (h_MdG_nn : 0 ≤ MdG)
    (hlV : lV_lo ≤ Real.log V ∧ Real.log V ≤ lV_hi)
    (hlW : lW_lo ≤ Real.log W ∧ Real.log W ≤ lW_hi)
    (hlU0 : lU0_lo ≤ Real.log U0 ∧ Real.log U0 ≤ lU0_hi)
    (hlau : lau_lo ≤ Real.log (1 + 3 * lam0 / 5) ∧ Real.log (1 + 3 * lam0 / 5) ≤ lau_hi)
    (hlav : lav_lo ≤ Real.log (1 - 2 * lam0 / 5) ∧ Real.log (1 - 2 * lam0 / 5) ≤ lav_hi)
    (h_M2 : certM2 0 b lam0 U0 V W lV_lo lV_hi lW_lo lW_hi lU0_lo lU0_hi ≤ M2)
    (h_MdG : certMdG 0 b lam0 U0 V W ≤ MdG)
    (h_final :
      let au := 3 * lam0 / 5; let av := -2 * lam0 / 5; let aw := -4 * lam0 / 35
      let du0 := 1 + au; let dv0 := 1 + av; let dw0 := 1 + aw
      let Pu0 := qC * V - 1; let Pv0 := qC * W - 1; let Rv0 := 2 * (qC * W - 1); let Sw0 := 7 * (qC * U0 - 1)
      let lq : Iv := (-13723 / 50000, -13721 / 50000)
      let dF0 := 1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 : ℝ) / (j : ℝ)
      let dG_rat := 4 * (Pu0 * du0 + Pv0 * dv0) + Rv0 * dv0 + (3 / 5) * Sw0 * dw0
        + 6 * etaC * (invQC - 1) * du0 + (2 / 5) * au + (3 / 5) * av
      let dFG_iv :=
        ivAdd (ivAdd (ivConst (dF0 + dG_rat)) (ivScale (-4 * du0) (lV_lo, lV_hi)))
        (ivAdd (ivAdd (ivScale (-6 * dv0) (lW_lo, lW_hi)) (ivScale (-21 / 5 * dw0) (lU0_lo, lU0_hi)))
          (ivAdd (ivScale (2 / 5 * du0) lq)
            (ivAdd (ivScale (-2 / 5 * du0) (lau_lo, lau_hi))
              (ivScale (-3 / 5 * dv0) (lav_lo, lav_hi)))))
      let dGt_rat := 4 * ((3 / 5) * Pu0 - (2 / 5) * Pv0) + (-2 / 5) * Rv0
        + (3 / 5) * (-4 / 35) * Sw0 + (18 / 5) * etaC * (invQC - 1)
      let dGt_iv :=
        ivAdd (ivAdd (ivConst dGt_rat) (ivScale (-12 / 5) (lV_lo, lV_hi)))
        (ivAdd (ivAdd (ivScale (12 / 5) (lW_lo, lW_hi)) (ivScale (12 / 25) (lU0_lo, lU0_hi)))
          (ivAdd (ivScale (6 / 25) lq)
            (ivAdd (ivScale (-6 / 25) (lau_lo, lau_hi))
              (ivScale (6 / 25) (lav_lo, lav_hi)))))
      dFG_iv.2 + M2 / 2 * b + (125 / 24) * (ivAbsMax dGt_iv + b * MdG) ^ 2 ≤ -1 / 5)
    {x : ℝ} (hx0 : 0 < x) (hxb : x ≤ b) :
    B_fn lam0 U0 V W x ≤ (-1 / 5) * x := by
  obtain ⟨hb0, hb99, hlam, hU01, hU02, hV1, hV2, hW1, hW2⟩ := h_dom
  have hz : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb0.le⟩
  have hx : x ∈ Set.Icc 0 b := ⟨hx0.le, hxb⟩
  have hpw : ∀ t ∈ Set.Icc 0 b,
      0 < P_fn V W (lin_of (3 * lam0 / 5) t) (lin_of (-2 * lam0 / 5) t) ∧
      0 < R_fn W (lin_of (-2 * lam0 / 5) t) ∧
      0 < S_fn U0 (lin_of (-4 * lam0 / 35) t) ∧
      0 < a_lin (3 * lam0 / 5) t ∧ 0 < b_lin (3 * lam0 / 5) t ∧
      0 < a_lin (-2 * lam0 / 5) t ∧ 0 < b_lin (-2 * lam0 / 5) t ∧
      FG_d2 lam0 U0 V W t ≤ M2 ∧ |dG_t_d1 lam0 U0 V W t| ≤ MdG := by
    intro t ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      interval_pointwise_bounds le_rfl hb99 hlam ⟨hU01, hU02⟩ ⟨hV1, hV2⟩ ⟨hW1, hW2⟩ hlV hlW hlU0 ht
    exact ⟨h1, h2, h3, h4, h5, h6, h7, le_trans h8 h_M2, le_trans h9 h_MdG⟩
  have hFG_tay := taylor_upper_of_d2 hz h_M2_nn
    (fun t ht => have p := hpw t ht; hasDerivAt_FG_fn (by linarith [ht.2]) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => have p := hpw t ht; hasDerivAt_FG_d1 (by linarith [ht.2]) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => (hpw t ht).2.2.2.2.2.2.2.1) hx
  have hdG_lip := lip_abs_of_deriv_le hz h_MdG_nn
    (fun t ht => have p := hpw t ht; hasDerivAt_dG_t_fn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1)
    (fun t ht => (hpw t ht).2.2.2.2.2.2.2.2) hx
  have hFG0 : FG_fn lam0 U0 V W 0 = 0 := by
    simp [FG_fn, F_fn, F_poly, u_of, v_of, w_of, P_fn, R_fn, S_fn, h_fn, au_fn, bu_fn, av_fn, bv_fn]
  let lq : Iv := (-13723 / 50000, -13721 / 50000)
  let dFG0_iv := ivAdd (ivAdd (ivConst ((1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 : ℝ) / (j : ℝ)) +
        (4 * ((qC * V - 1) * (1 + 3 * lam0 / 5) + (qC * W - 1) * (1 + -2 * lam0 / 5)) +
          2 * (qC * W - 1) * (1 + -2 * lam0 / 5) +
          (3 / 5) * (7 * (qC * U0 - 1)) * (1 + -4 * lam0 / 35) +
          6 * etaC * (invQC - 1) * (1 + 3 * lam0 / 5) + (2 / 5) * (3 * lam0 / 5) + (3 / 5) * (-2 * lam0 / 5))))
        (ivScale (-4 * (1 + 3 * lam0 / 5)) (lV_lo, lV_hi)))
      (ivAdd (ivAdd (ivScale (-6 * (1 + -2 * lam0 / 5)) (lW_lo, lW_hi))
          (ivScale (-21 / 5 * (1 + -4 * lam0 / 35)) (lU0_lo, lU0_hi)))
        (ivAdd (ivScale (2 / 5 * (1 + 3 * lam0 / 5)) lq)
          (ivAdd (ivScale (-2 / 5 * (1 + 3 * lam0 / 5)) (lau_lo, lau_hi))
            (ivScale (-3 / 5 * (1 + -2 * lam0 / 5)) (lav_lo, lav_hi)))))
  have hdFG0_m : memI (FG_d1 lam0 U0 V W 0) dFG0_iv := by
    have :=
      memI_add (memI_add (memI_const ((1 + ∑ j ∈ Icc (1 : ℕ) 7, (1 : ℝ) / (j : ℝ)) +
          (4 * ((qC * V - 1) * (1 + 3 * lam0 / 5) + (qC * W - 1) * (1 + -2 * lam0 / 5)) +
            2 * (qC * W - 1) * (1 + -2 * lam0 / 5) +
            (3 / 5) * (7 * (qC * U0 - 1)) * (1 + -4 * lam0 / 35) +
            6 * etaC * (invQC - 1) * (1 + 3 * lam0 / 5) + (2 / 5) * (3 * lam0 / 5) + (3 / 5) * (-2 * lam0 / 5))))
          (memI_scale (-4 * (1 + 3 * lam0 / 5)) (show memI _ (lV_lo, lV_hi) from hlV)))
      (memI_add (memI_add (memI_scale (-6 * (1 + -2 * lam0 / 5)) (show memI _ (lW_lo, lW_hi) from hlW))
          (memI_scale (-21 / 5 * (1 + -4 * lam0 / 35)) (show memI _ (lU0_lo, lU0_hi) from hlU0)))
        (memI_add (memI_scale (2 / 5 * (1 + 3 * lam0 / 5)) (show memI _ lq from log_q_bounds))
          (memI_add (memI_scale (-2 / 5 * (1 + 3 * lam0 / 5)) (show memI _ (lau_lo, lau_hi) from hlau))
            (memI_scale (-3 / 5 * (1 + -2 * lam0 / 5)) (show memI _ (lav_lo, lav_hi) from hlav)))))
    convert this using 1
    simp [FG_d1, F_d1, lin_of, dlin_of, a_lin, b_lin, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn]
    ring
  let dGt0_iv := ivAdd (ivAdd (ivConst (4 * ((3 / 5) * (qC * V - 1) - (2 / 5) * (qC * W - 1)) +
        (-2 / 5) * (2 * (qC * W - 1)) + (3 / 5) * (-4 / 35) * (7 * (qC * U0 - 1)) + (18 / 5) * etaC * (invQC - 1)))
        (ivScale (-12 / 5) (lV_lo, lV_hi)))
      (ivAdd (ivAdd (ivScale (12 / 5) (lW_lo, lW_hi)) (ivScale (12 / 25) (lU0_lo, lU0_hi)))
        (ivAdd (ivScale (6 / 25) lq)
          (ivAdd (ivScale (-6 / 25) (lau_lo, lau_hi))
            (ivScale (6 / 25) (lav_lo, lav_hi)))))
  have hdGt0_m : memI (dG_t_fn lam0 U0 V W 0) dGt0_iv := by
    have :=
      memI_add (memI_add (memI_const (4 * ((3 / 5) * (qC * V - 1) - (2 / 5) * (qC * W - 1)) +
          (-2 / 5) * (2 * (qC * W - 1)) + (3 / 5) * (-4 / 35) * (7 * (qC * U0 - 1)) + (18 / 5) * etaC * (invQC - 1)))
          (memI_scale (-12 / 5) (show memI _ (lV_lo, lV_hi) from hlV)))
      (memI_add (memI_add (memI_scale (12 / 5) (show memI _ (lW_lo, lW_hi) from hlW)) (memI_scale (12 / 25) (show memI _ (lU0_lo, lU0_hi) from hlU0)))
        (memI_add (memI_scale (6 / 25) (show memI _ lq from log_q_bounds))
          (memI_add (memI_scale (-6 / 25) (show memI _ (lau_lo, lau_hi) from hlau))
            (memI_scale (6 / 25) (show memI _ (lav_lo, lav_hi) from hlav)))))
    convert this using 1
    simp [dG_t_fn, u_of, v_of, w_of, au_fn, bu_fn, av_fn, bv_fn, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn]
    ring
  have hdG_sq : (dG_t_fn lam0 U0 V W x) ^ 2 ≤ (ivAbsMax dGt0_iv + b * MdG) ^ 2 := by
    rw [← sq_abs (dG_t_fn lam0 U0 V W x)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc |dG_t_fn lam0 U0 V W x|
        ≤ |dG_t_fn lam0 U0 V W 0| + MdG * |x - 0| := hdG_lip
      _ ≤ ivAbsMax dGt0_iv + b * MdG := by
          rw [sub_zero, abs_of_pos hx0]; nlinarith [abs_le_ivAbsMax hdGt0_m, hxb, h_MdG_nn]
  have h1x : 1 - x ≤ 1 := by linarith
  have hM2_x : M2 / 2 * (x - 0) ^ 2 ≤ M2 / 2 * b * x := by
    rw [sub_zero]; calc M2 / 2 * x ^ 2 = (M2 / 2 * x) * x := by ring
      _ ≤ (M2 / 2 * x) * b := mul_le_mul_of_nonneg_left hxb (mul_nonneg (by linarith) hx0.le)
      _ = M2 / 2 * b * x := by ring
  unfold B_fn
  rw [hFG0, zero_add] at hFG_tay
  have h1 := mul_le_mul_of_nonneg_right hdFG0_m.2 hx0.le
  have h2 := mul_le_mul_of_nonneg_left hdG_sq (by linarith [hx0] : 0 ≤ (125 / 24) * x)
  have h3 : (125 / 24) * x * (1 - x) * (dG_t_fn lam0 U0 V W x) ^ 2 ≤
      (125 / 24) * x * (dG_t_fn lam0 U0 V W x) ^ 2 := by
    nlinarith [sq_nonneg (dG_t_fn lam0 U0 V W x), hx0]
  have h4 : (dFG0_iv.2 + M2 / 2 * b + (125 / 24) * (ivAbsMax dGt0_iv + b * MdG) ^ 2) * x ≤ (-1 / 5) * x :=
    mul_le_mul_of_nonneg_right h_final hx0.le
  linarith [hFG_tay, hM2_x, h1, h2, h3, h4]

/-! ### Certified subintervals covering `[1/2000, 99/100]` -/

private lemma cert_0 {x : ℝ} (hx0 : 0 < x) (hxb : x ≤ 1 / 50) :
    B_fn (7 / 25) (131 / 100) (131 / 100) (131 / 100) x ≤ (-1 / 5) * x := by
  exact B_slope_le_of_cert (1 / 50) (7 / 25) (131 / 100) (131 / 100) (131 / 100) (59 / 5) (39 / 10)
    (27 / 100) (6751 / 25000)
    (27 / 100) (6751 / 25000)
    (27 / 100) (6751 / 25000)
    (1941 / 12500) (3883 / 25000)
    (-11881 / 100000) (-11877 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (131 / 100) (0) (13419 / 100000) (671 / 5000) (27 / 100) (6751 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_at (131 / 100) (0) (13419 / 100000) (671 / 5000) (27 / 100) (6751 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_at (131 / 100) (0) (13419 / 100000) (671 / 5000) (27 / 100) (6751 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_at (146 / 125) (0) (7749 / 100000) (31 / 400) (1941 / 12500) (3883 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_at (111 / 125) (0) (-5933 / 100000) (-1483 / 25000) (-11881 / 100000) (-11877 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hx0 hxb

private lemma cert_1 {x : ℝ} (hxa : 1 / 50 ≤ x) (hxb : x ≤ 2 / 25) :
    B_fn (-1 / 50) (57 / 50) (127 / 100) (127 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (1 / 50) (2 / 25) (-1 / 50) (57 / 50) (127 / 100) (127 / 100) (113 / 10) (14 / 5)
    (-1283 / 25000) (-641 / 12500)
    (-179 / 100000) (-7 / 4000)
    (-179 / 100000) (-7 / 4000)
    (-2057 / 100000) (-2053 / 100000)
    (239 / 1000) (747 / 3125)
    (239 / 1000) (747 / 3125)
    (6551 / 50000) (6553 / 50000)
    (-1149 / 100000) (-229 / 20000)
    (57 / 100000) (61 / 100000)
    (151 / 20000) (759 / 100000)
    (-43 / 100000) (-39 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (19 / 20) (0) (-513 / 20000) (-641 / 25000) (-1283 / 25000) (-641 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1996452460841 / 2000000000000) (0) (-89 / 100000) (-11 / 12500) (-179 / 100000) (-7 / 4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (998225835553 / 1000000000000) (0) (-89 / 100000) (-11 / 12500) (-179 / 100000) (-7 / 4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (549580806852681899203703859849848094779371135361 / 560994148254394531250000000000000000000000000000) (0) (-257 / 25000) (-1027 / 100000) (-2057 / 100000) (-2053 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (127 / 100) (0) (5947 / 50000) (2379 / 20000) (239 / 1000) (747 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (127 / 100) (0) (5947 / 50000) (2379 / 20000) (239 / 1000) (747 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (57 / 50) (0) (3271 / 50000) (6543 / 100000) (6551 / 50000) (6553 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (4943 / 5000) (0) (-287 / 50000) (-573 / 100000) (-1149 / 100000) (-229 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (5003 / 5000) (0) (29 / 100000) (3 / 10000) (57 / 100000) (61 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2519 / 2500) (0) (189 / 50000) (379 / 100000) (151 / 20000) (759 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2499 / 2500) (0) (-21 / 100000) (-1 / 5000) (-43 / 100000) (-39 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_2 {x : ℝ} (hxa : 2 / 25 ≤ x) (hxb : x ≤ 7 / 50) :
    B_fn (-3 / 20) (103 / 100) (61 / 50) (123 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (2 / 25) (7 / 50) (-3 / 20) (103 / 100) (61 / 50) (123 / 100) (34 / 5) (3 / 2)
    (-1457 / 12500) (-2913 / 25000)
    (-749 / 100000) (-149 / 20000)
    (-651 / 100000) (-647 / 100000)
    (-1849 / 25000) (-231 / 3125)
    (9941 / 50000) (9943 / 50000)
    (20699 / 100000) (20703 / 100000)
    (2953 / 100000) (2957 / 100000)
    (-261 / 3125) (-2087 / 25000)
    (983 / 100000) (987 / 100000)
    (13 / 250) (1301 / 25000)
    (-133 / 20000) (-661 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (89 / 100) (0) (-5821 / 100000) (-291 / 5000) (-1457 / 12500) (-2913 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2481415380587949 / 2500000000000000) (0) (-187 / 50000) (-373 / 100000) (-749 / 100000) (-149 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2483818701168577 / 2500000000000000) (0) (-13 / 4000) (-81 / 25000) (-651 / 100000) (-647 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (4668269938346704898595237287380452919505871064355518977271 / 5026507568359375000000000000000000000000000000000000000000) (0) (-231 / 6250) (-739 / 20000) (-1849 / 25000) (-231 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (61 / 50) (0) (9909 / 100000) (991 / 10000) (9941 / 50000) (9943 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (123 / 100) (0) (10313 / 100000) (5157 / 50000) (20699 / 100000) (20703 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (103 / 100) (0) (1477 / 100000) (739 / 50000) (2953 / 100000) (2957 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (9199 / 10000) (0) (-4173 / 100000) (-1043 / 25000) (-261 / 3125) (-2087 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (10099 / 10000) (0) (123 / 25000) (493 / 100000) (983 / 100000) (987 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (5267 / 5000) (0) (13 / 500) (2601 / 100000) (13 / 250) (1301 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (4967 / 5000) (0) (-83 / 25000) (-331 / 100000) (-133 / 20000) (-661 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_3 {x : ℝ} (hxa : 7 / 50 ≤ x) (hxb : x ≤ 1 / 5) :
    B_fn (-9 / 50) (49 / 50) (117 / 100) (119 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (7 / 50) (1 / 5) (-9 / 50) (49 / 50) (117 / 100) (119 / 100) (23 / 5) (4 / 5)
    (-3727 / 20000) (-18631 / 100000)
    (-357 / 20000) (-1781 / 100000)
    (-1487 / 100000) (-1483 / 100000)
    (-3057 / 25000) (-382 / 3125)
    (15699 / 100000) (15703 / 100000)
    (17393 / 100000) (17397 / 100000)
    (-2023 / 100000) (-2019 / 100000)
    (-4697 / 50000) (-939 / 10000)
    (1817 / 100000) (1821 / 100000)
    (5803 / 100000) (5807 / 100000)
    (-1233 / 100000) (-1229 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (83 / 100) (0) (-929 / 10000) (-9289 / 100000) (-3727 / 20000) (-18631 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (30697562054988939 / 31250000000000000) (0) (-223 / 25000) (-891 / 100000) (-357 / 20000) (-1781 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (15394764092646873 / 15625000000000000) (0) (-743 / 100000) (-371 / 50000) (-1487 / 100000) (-1483 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (21209751036935434879658447809348719436762522478014966482351 / 23968255845829844474792480468750000000000000000000000000000) (0) (-3053 / 50000) (-1221 / 20000) (-3057 / 25000) (-382 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (117 / 100) (0) (3917 / 50000) (1567 / 20000) (15699 / 100000) (15703 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (119 / 100) (0) (347 / 4000) (2169 / 25000) (17393 / 100000) (17397 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (49 / 50) (0) (-1011 / 100000) (-101 / 10000) (-2023 / 100000) (-2019 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (22759 / 25000) (0) (-4693 / 100000) (-1173 / 25000) (-4697 / 50000) (-939 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25459 / 25000) (0) (909 / 100000) (91 / 10000) (1817 / 100000) (1821 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (13247 / 12500) (0) (2901 / 100000) (1451 / 50000) (5803 / 100000) (5807 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (12347 / 12500) (0) (-77 / 12500) (-123 / 20000) (-1233 / 100000) (-1229 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_4 {x : ℝ} (hxa : 1 / 5 ≤ x) (hxb : x ≤ 13 / 50) :
    B_fn (-19 / 100) (24 / 25) (113 / 100) (23 / 20) x ≤ -1 / 10000 := by
  exact B_le_of_cert (1 / 5) (13 / 50) (-19 / 100) (24 / 25) (113 / 100) (23 / 20) (33 / 10) (2 / 5)
    (-26139 / 100000) (-5227 / 20000)
    (-3187 / 100000) (-3183 / 100000)
    (-2769 / 100000) (-553 / 20000)
    (-15077 / 100000) (-15073 / 100000)
    (611 / 5000) (382 / 3125)
    (6987 / 50000) (6989 / 50000)
    (-1021 / 25000) (-51 / 1250)
    (-9189 / 100000) (-1837 / 20000)
    (2587 / 100000) (2591 / 100000)
    (1137 / 20000) (5689 / 100000)
    (-353 / 20000) (-1761 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (77 / 100) (0) (-2599 / 20000) (-6497 / 50000) (-26139 / 100000) (-5227 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (121080762381602799 / 125000000000000000) (0) (-1593 / 100000) (-199 / 12500) (-3187 / 100000) (-3183 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (12158753452375949 / 12500000000000000) (0) (-173 / 12500) (-1383 / 100000) (-2769 / 100000) (-553 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25030830437423780889191541875877333868676024532427557 / 29103830456733703613281250000000000000000000000000000) (0) (-1881 / 25000) (-7523 / 100000) (-15077 / 100000) (-15073 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (113 / 100) (0) (6103 / 100000) (763 / 12500) (611 / 5000) (382 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23 / 20) (0) (218 / 3125) (6977 / 100000) (6987 / 50000) (6989 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24 / 25) (0) (-2041 / 100000) (-51 / 2500) (-1021 / 25000) (-51 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (45611 / 50000) (0) (-4591 / 100000) (-459 / 10000) (-9189 / 100000) (-1837 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (51311 / 50000) (0) (647 / 50000) (259 / 20000) (2587 / 100000) (2591 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (26463 / 25000) (0) (1421 / 50000) (2843 / 100000) (1137 / 20000) (5689 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24563 / 25000) (0) (-441 / 50000) (-881 / 100000) (-353 / 20000) (-1761 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_5 {x : ℝ} (hxa : 13 / 50 ≤ x) (hxb : x ≤ 8 / 25) :
    B_fn (-9 / 50) (19 / 20) (11 / 10) (111 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (13 / 50) (8 / 25) (-9 / 50) (19 / 20) (11 / 10) (111 / 100) (5 / 2) (2 / 5)
    (-8563 / 25000) (-4281 / 12500)
    (-2429 / 50000) (-2427 / 50000)
    (-2289 / 50000) (-2287 / 50000)
    (-2129 / 12500) (-4257 / 25000)
    (1191 / 12500) (2383 / 25000)
    (5217 / 50000) (5219 / 50000)
    (-1283 / 25000) (-641 / 12500)
    (-7979 / 100000) (-319 / 4000)
    (3081 / 100000) (617 / 20000)
    (623 / 12500) (1247 / 25000)
    (-2113 / 100000) (-2109 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (71 / 100) (0) (-106 / 625) (-16959 / 100000) (-8563 / 25000) (-4281 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (14884402683996219 / 15625000000000000) (0) (-607 / 25000) (-2427 / 100000) (-2429 / 50000) (-2427 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (14926279800514489 / 15625000000000000) (0) (-143 / 6250) (-2287 / 100000) (-2289 / 50000) (-2287 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (33120692639308282440115480334317920050145489257615322639 / 39269590377807617187500000000000000000000000000000000000) (0) (-1699 / 20000) (-4247 / 50000) (-2129 / 12500) (-4257 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (11 / 10) (0) (4761 / 100000) (2381 / 50000) (1191 / 12500) (2383 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (111 / 100) (0) (5213 / 100000) (2607 / 50000) (5217 / 50000) (5219 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (19 / 20) (0) (-513 / 20000) (-641 / 25000) (-1283 / 25000) (-641 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23083 / 25000) (0) (-3987 / 100000) (-1993 / 50000) (-7979 / 100000) (-319 / 4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25783 / 25000) (0) (1541 / 100000) (771 / 50000) (3081 / 100000) (617 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (13139 / 12500) (0) (623 / 25000) (2493 / 100000) (623 / 12500) (1247 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (12239 / 12500) (0) (-33 / 3125) (-211 / 20000) (-2113 / 100000) (-2109 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_6 {x : ℝ} (hxa : 8 / 25 ≤ x) (hxb : x ≤ 19 / 50) :
    B_fn (-9 / 50) (24 / 25) (53 / 50) (27 / 25) x ≤ -1 / 10000 := by
  exact B_le_of_cert (8 / 25) (19 / 50) (-9 / 50) (24 / 25) (53 / 50) (27 / 25) (5 / 2) (2 / 5)
    (-1077 / 2500) (-10769 / 25000)
    (-1737 / 25000) (-217 / 3125)
    (-6281 / 100000) (-6277 / 100000)
    (-14677 / 100000) (-14673 / 100000)
    (233 / 4000) (5829 / 100000)
    (1539 / 20000) (7699 / 100000)
    (-1021 / 25000) (-51 / 1250)
    (-91 / 1250) (-1819 / 25000)
    (3707 / 100000) (3711 / 100000)
    (1143 / 25000) (143 / 3125)
    (-511 / 20000) (-2551 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (13 / 20) (-1) (13043 / 100000) (3261 / 25000) (-1077 / 2500) (-10769 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (728820691327 / 781250000000) (0) (-217 / 6250) (-3471 / 100000) (-1737 / 25000) (-217 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (183424916201 / 195312500000) (0) (-3139 / 100000) (-1569 / 50000) (-6281 / 100000) (-6277 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (32168129696836699786066063426080852229277 / 37252902984619140625000000000000000000000) (0) (-293 / 4000) (-1831 / 25000) (-14677 / 100000) (-14673 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (53 / 50) (0) (91 / 3125) (2913 / 100000) (233 / 4000) (5829 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (27 / 25) (0) (1923 / 50000) (3847 / 100000) (1539 / 20000) (7699 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24 / 25) (0) (-2041 / 100000) (-51 / 2500) (-1021 / 25000) (-51 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (4649 / 5000) (0) (-1819 / 50000) (-3637 / 100000) (-91 / 1250) (-1819 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (5189 / 5000) (0) (927 / 50000) (371 / 20000) (3707 / 100000) (3711 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2617 / 2500) (0) (1143 / 50000) (2287 / 100000) (1143 / 25000) (143 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2437 / 2500) (0) (-1277 / 100000) (-319 / 25000) (-511 / 20000) (-2551 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_7 {x : ℝ} (hxa : 19 / 50 ≤ x) (hxb : x ≤ 11 / 25) :
    B_fn (-9 / 50) (97 / 100) (103 / 100) (21 / 20) x ≤ -1 / 10000 := by
  exact B_le_of_cert (19 / 50) (11 / 25) (-9 / 50) (97 / 100) (103 / 100) (21 / 20) (14 / 5) (2 / 5)
    (-26383 / 50000) (-26381 / 50000)
    (-1833 / 20000) (-9161 / 100000)
    (-2089 / 25000) (-261 / 3125)
    (-471 / 4000) (-11771 / 100000)
    (2953 / 100000) (2957 / 100000)
    (2439 / 50000) (2441 / 50000)
    (-3047 / 100000) (-3043 / 100000)
    (-1317 / 20000) (-6581 / 100000)
    (1083 / 25000) (271 / 6250)
    (2079 / 50000) (2081 / 50000)
    (-2999 / 100000) (-599 / 20000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (59 / 100) (-1) (258 / 3125) (8257 / 100000) (-26383 / 50000) (-26381 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (28513635041417239 / 31250000000000000) (0) (-4579 / 100000) (-2289 / 50000) (-1833 / 20000) (-9161 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2874542582959733 / 3125000000000000) (0) (-167 / 4000) (-2087 / 50000) (-2089 / 25000) (-261 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2727187116373576420538532175332048754323382435726862000881333 / 3067936748266220092773437500000000000000000000000000000000000) (0) (-147 / 2500) (-5879 / 100000) (-471 / 4000) (-11771 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (103 / 100) (0) (1477 / 100000) (739 / 50000) (2953 / 100000) (2957 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (21 / 20) (0) (2439 / 100000) (61 / 2500) (2439 / 50000) (2441 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (97 / 100) (0) (-1523 / 100000) (-761 / 50000) (-3047 / 100000) (-3043 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23407 / 25000) (0) (-3291 / 100000) (-329 / 10000) (-1317 / 20000) (-6581 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (26107 / 25000) (0) (1083 / 50000) (2167 / 100000) (1083 / 25000) (271 / 6250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (13031 / 12500) (0) (2079 / 100000) (13 / 625) (2079 / 50000) (2081 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (12131 / 12500) (0) (-1499 / 100000) (-749 / 50000) (-2999 / 100000) (-599 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_8 {x : ℝ} (hxa : 11 / 25 ≤ x) (hxb : x ≤ 1 / 2) :
    B_fn (-17 / 100) (49 / 50) (1) (51 / 50) x ≤ -1 / 10000 := by
  exact B_le_of_cert (11 / 25) (1 / 2) (-17 / 100) (49 / 50) (1) (51 / 50) (29 / 10) (2 / 5)
    (-6349 / 10000) (-31743 / 50000)
    (-11793 / 100000) (-11789 / 100000)
    (-2711 / 25000) (-271 / 2500)
    (-169 / 2000) (-4223 / 50000)
    (-1 / 100000) (1 / 100000)
    (1979 / 100000) (1983 / 100000)
    (-2023 / 100000) (-2019 / 100000)
    (-139 / 2500) (-1389 / 25000)
    (117 / 2500) (1171 / 25000)
    (3539 / 100000) (3543 / 100000)
    (-3249 / 100000) (-649 / 20000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (53 / 100) (-1) (91 / 3125) (2913 / 100000) (-6349 / 10000) (-31743 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (6943656185841219 / 7812500000000000) (0) (-5889 / 100000) (-184 / 3125) (-11793 / 100000) (-11789 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (560784949402041 / 625000000000000) (0) (-677 / 12500) (-1083 / 20000) (-2711 / 25000) (-271 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2819394296650235253942225618050640489784501039904537259995137 / 3067936748266220092773437500000000000000000000000000000000000) (0) (-2111 / 50000) (-4221 / 100000) (-169 / 2000) (-4223 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (51 / 50) (0) (99 / 10000) (991 / 100000) (1979 / 100000) (1983 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (49 / 50) (0) (-1011 / 100000) (-101 / 10000) (-2023 / 100000) (-2019 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (47297 / 50000) (0) (-2779 / 100000) (-1389 / 50000) (-139 / 2500) (-1389 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (52397 / 50000) (0) (117 / 5000) (2341 / 100000) (117 / 2500) (1171 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25901 / 25000) (0) (177 / 10000) (1771 / 100000) (3539 / 100000) (3543 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24201 / 25000) (0) (-203 / 12500) (-1623 / 100000) (-3249 / 100000) (-649 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_9 {x : ℝ} (hxa : 1 / 2 ≤ x) (hxb : x ≤ 14 / 25) :
    B_fn (-17 / 100) (49 / 50) (49 / 50) (99 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (1 / 2) (14 / 25) (-17 / 100) (49 / 50) (49 / 50) (99 / 100) (29 / 10) (3 / 10)
    (-4719 / 6250) (-151 / 200)
    (-287 / 2000) (-7173 / 50000)
    (-551 / 4000) (-13771 / 100000)
    (-531 / 6250) (-2123 / 25000)
    (-2023 / 100000) (-2019 / 100000)
    (-1007 / 100000) (-1003 / 100000)
    (-2023 / 100000) (-2019 / 100000)
    (-2457 / 50000) (-491 / 10000)
    (2631 / 50000) (2633 / 50000)
    (3143 / 100000) (3147 / 100000)
    (-3673 / 100000) (-3669 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (47 / 100) (-1) (-3093 / 100000) (-773 / 25000) (-4719 / 6250) (-151 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (10829313250552629 / 12500000000000000) (0) (-3581 / 50000) (-7161 / 100000) (-287 / 2000) (-7173 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (54458632690897977 / 62500000000000000) (0) (-1719 / 25000) (-11 / 160) (-551 / 4000) (-13771 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2818092278128542659247382002788476963025223849984455670920137 / 3067936748266220092773437500000000000000000000000000000000000) (0) (-849 / 20000) (-1061 / 25000) (-531 / 6250) (-2123 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (49 / 50) (0) (-1011 / 100000) (-101 / 10000) (-2023 / 100000) (-2019 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (99 / 100) (0) (-503 / 100000) (-251 / 50000) (-1007 / 100000) (-1003 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (49 / 50) (0) (-1011 / 100000) (-101 / 10000) (-2023 / 100000) (-2019 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (47603 / 50000) (0) (-307 / 12500) (-491 / 20000) (-2457 / 50000) (-491 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (52703 / 50000) (0) (2631 / 100000) (329 / 12500) (2631 / 50000) (2633 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25799 / 25000) (0) (393 / 25000) (1573 / 100000) (3143 / 100000) (3147 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24099 / 25000) (0) (-459 / 25000) (-367 / 20000) (-3673 / 100000) (-3669 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_10 {x : ℝ} (hxa : 14 / 25 ≤ x) (hxb : x ≤ 31 / 50) :
    B_fn (-4 / 25) (99 / 100) (19 / 20) (24 / 25) x ≤ -1 / 10000 := by
  exact B_le_of_cert (14 / 25) (31 / 50) (-4 / 25) (99 / 100) (19 / 20) (24 / 25) (14 / 5) (1 / 5)
    (-89163 / 100000) (-89159 / 100000)
    (-1783 / 10000) (-8913 / 50000)
    (-17191 / 100000) (-17187 / 100000)
    (-1159 / 25000) (-579 / 12500)
    (-1283 / 25000) (-641 / 12500)
    (-1021 / 25000) (-51 / 1250)
    (-1007 / 100000) (-1003 / 100000)
    (-2009 / 50000) (-2007 / 50000)
    (1377 / 25000) (689 / 12500)
    (2589 / 100000) (2593 / 100000)
    (-3851 / 100000) (-3847 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (41 / 100) (-1) (-9891 / 100000) (-989 / 10000) (-89163 / 100000) (-89159 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (102137529253617 / 122070312500000) (0) (-8891 / 100000) (-889 / 10000) (-1783 / 10000) (-8913 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (51396183782641 / 61035156250000) (0) (-4287 / 50000) (-8573 / 100000) (-17191 / 100000) (-17187 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (22883088600088223225891491602188895682394506972706945257899 / 23968255845829844474792480468750000000000000000000000000000) (0) (-2317 / 100000) (-579 / 25000) (-1159 / 25000) (-579 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (19 / 20) (0) (-513 / 20000) (-641 / 25000) (-1283 / 25000) (-641 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24 / 25) (0) (-2041 / 100000) (-51 / 2500) (-1021 / 25000) (-51 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (99 / 100) (0) (-503 / 100000) (-251 / 50000) (-1007 / 100000) (-1003 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3002 / 3125) (0) (-251 / 12500) (-2007 / 100000) (-2009 / 50000) (-2007 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3302 / 3125) (0) (1377 / 50000) (551 / 20000) (1377 / 25000) (689 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3207 / 3125) (0) (259 / 20000) (81 / 6250) (2589 / 100000) (2593 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3007 / 3125) (0) (-77 / 4000) (-481 / 25000) (-3851 / 100000) (-3847 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_11 {x : ℝ} (hxa : 31 / 50 ≤ x) (hxb : x ≤ 17 / 25) :
    B_fn (-4 / 25) (1) (23 / 25) (93 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (31 / 50) (17 / 25) (-4 / 25) (1) (23 / 25) (93 / 100) (13 / 5) (1 / 5)
    (-20997 / 20000) (-104981 / 100000)
    (-21831 / 100000) (-21827 / 100000)
    (-21121 / 100000) (-21117 / 100000)
    (-191 / 100000) (-187 / 100000)
    (-417 / 5000) (-521 / 6250)
    (-3629 / 50000) (-3627 / 50000)
    (-1 / 100000) (1 / 100000)
    (-3419 / 100000) (-683 / 20000)
    (6051 / 100000) (1211 / 20000)
    (2213 / 100000) (2217 / 100000)
    (-1063 / 25000) (-531 / 12500)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (7 / 20) (-1) (-1103 / 6250) (-17647 / 100000) (-20997 / 20000) (-104981 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (78504492609 / 97656250000) (0) (-1359 / 12500) (-10871 / 100000) (-21831 / 100000) (-21827 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1265022101737 / 1562500000000) (0) (-10521 / 100000) (-263 / 2500) (-21121 / 100000) (-21117 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (594925656571192505227261278787 / 596046447753906250000000000000) (0) (-19 / 20000) (-47 / 50000) (-191 / 100000) (-187 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23 / 25) (0) (-4167 / 100000) (-2083 / 50000) (-417 / 5000) (-521 / 6250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (93 / 100) (0) (-3627 / 100000) (-1813 / 50000) (-3629 / 50000) (-3627 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (604 / 625) (0) (-1709 / 100000) (-427 / 25000) (-3419 / 100000) (-683 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (664 / 625) (0) (121 / 4000) (1513 / 50000) (6051 / 100000) (1211 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (639 / 625) (0) (1107 / 100000) (277 / 25000) (2213 / 100000) (2217 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (599 / 625) (0) (-17 / 800) (-531 / 25000) (-1063 / 25000) (-531 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_12 {x : ℝ} (hxa : 17 / 25 ≤ x) (hxb : x ≤ 37 / 50) :
    B_fn (-4 / 25) (1) (9 / 10) (91 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (17 / 25) (37 / 50) (-4 / 25) (1) (9 / 10) (91 / 100) (23 / 10) (1 / 5)
    (-123789 / 100000) (-24757 / 20000)
    (-3103 / 12500) (-1241 / 5000)
    (-6001 / 25000) (-6 / 25)
    (-67 / 100000) (-63 / 100000)
    (-10539 / 100000) (-2107 / 20000)
    (-4717 / 50000) (-943 / 10000)
    (-1 / 100000) (1 / 100000)
    (-113 / 4000) (-2821 / 100000)
    (6591 / 100000) (1319 / 20000)
    (1837 / 100000) (1841 / 100000)
    (-1163 / 25000) (-581 / 12500)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (29 / 100) (-2) (7407 / 100000) (463 / 6250) (-123789 / 100000) (-24757 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (190475197761869 / 244140625000000) (0) (-3087 / 25000) (-12347 / 100000) (-3103 / 12500) (-1241 / 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (768184040082001 / 976562500000000) (0) (-1493 / 12500) (-11943 / 100000) (-6001 / 25000) (-6 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (427722308820710237631177226692528863812731637 / 428004568675532937049865722656250000000000000) (0) (-33 / 100000) (-1 / 3125) (-67 / 100000) (-63 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (9 / 10) (0) (-329 / 6250) (-5263 / 100000) (-10539 / 100000) (-2107 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (91 / 100) (0) (-4713 / 100000) (-589 / 12500) (-4717 / 50000) (-943 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3038 / 3125) (0) (-353 / 25000) (-1411 / 100000) (-113 / 4000) (-2821 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3338 / 3125) (0) (659 / 20000) (103 / 3125) (6591 / 100000) (1319 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (3183 / 3125) (0) (919 / 100000) (23 / 2500) (1837 / 100000) (1841 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2983 / 3125) (0) (-93 / 4000) (-581 / 25000) (-1163 / 25000) (-581 / 12500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_13 {x : ℝ} (hxa : 37 / 50 ≤ x) (hxb : x ≤ 4 / 5) :
    B_fn (-17 / 100) (1) (87 / 100) (22 / 25) x ≤ -1 / 10000 := by
  exact B_le_of_cert (37 / 50) (4 / 5) (-17 / 100) (1) (87 / 100) (22 / 25) (19 / 10) (1 / 5)
    (-146969 / 100000) (-29393 / 20000)
    (-29791 / 100000) (-29787 / 100000)
    (-3611 / 12500) (-7221 / 25000)
    (-19 / 100000) (-3 / 20000)
    (-13927 / 100000) (-13923 / 100000)
    (-799 / 6250) (-639 / 5000)
    (-1 / 100000) (1 / 100000)
    (-19 / 800) (-2371 / 100000)
    (7559 / 100000) (7563 / 100000)
    (1549 / 100000) (1553 / 100000)
    (-269 / 5000) (-168 / 3125)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (23 / 100) (-2) (-4167 / 100000) (-2083 / 50000) (-146969 / 100000) (-29393 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23199512619181117 / 31250000000000000) (0) (-7393 / 50000) (-2957 / 20000) (-29791 / 100000) (-29787 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (2926241298135577 / 3906250000000000) (0) (-1793 / 12500) (-14343 / 100000) (-3611 / 12500) (-7221 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (59594170917463380868113200538343079307540379 / 59604644775390625000000000000000000000000000) (0) (-9 / 100000) (-1 / 12500) (-19 / 100000) (-3 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (87 / 100) (0) (-869 / 12500) (-6951 / 100000) (-13927 / 100000) (-13923 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (22 / 25) (0) (-6383 / 100000) (-3191 / 50000) (-799 / 6250) (-639 / 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (48827 / 50000) (0) (-1187 / 100000) (-593 / 50000) (-19 / 800) (-2371 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (53927 / 50000) (0) (1889 / 50000) (3779 / 100000) (7559 / 100000) (7563 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25391 / 25000) (0) (31 / 4000) (97 / 12500) (1549 / 100000) (1553 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23691 / 25000) (0) (-2689 / 100000) (-84 / 3125) (-269 / 5000) (-168 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_14 {x : ℝ} (hxa : 4 / 5 ≤ x) (hxb : x ≤ 43 / 50) :
    B_fn (-17 / 100) (1) (21 / 25) (17 / 20) x ≤ -1 / 10000 := by
  exact B_le_of_cert (4 / 5) (43 / 50) (-17 / 100) (1) (21 / 25) (17 / 20) (11 / 10) (3 / 10)
    (-177197 / 100000) (-177193 / 100000)
    (-35377 / 100000) (-35373 / 100000)
    (-8597 / 25000) (-2149 / 6250)
    (-1 / 20000) (-1 / 100000)
    (-17437 / 100000) (-17433 / 100000)
    (-3251 / 20000) (-16251 / 100000)
    (-1 / 100000) (1 / 100000)
    (-1751 / 100000) (-1747 / 100000)
    (13 / 160) (8129 / 100000)
    (1147 / 100000) (1151 / 100000)
    (-5811 / 100000) (-5807 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (17 / 100) (-2) (-2381 / 12500) (-19047 / 100000) (-177197 / 100000) (-177193 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (10969393397066741 / 15625000000000000) (0) (-8753 / 50000) (-3501 / 20000) (-35377 / 100000) (-35373 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (8862933692931509 / 12500000000000000) (0) (-8513 / 50000) (-681 / 4000) (-8597 / 25000) (-2149 / 6250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (7012212060757414599719727709617341087737564147051 / 7012426853179931640625000000000000000000000000000) (0) (-1 / 50000) (-1 / 100000) (-1 / 20000) (-1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (21 / 25) (0) (-1087 / 12500) (-1739 / 20000) (-17437 / 100000) (-17433 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (17 / 20) (0) (-8109 / 100000) (-2027 / 25000) (-3251 / 20000) (-16251 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (49133 / 50000) (0) (-7 / 800) (-437 / 50000) (-1751 / 100000) (-1747 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (54233 / 50000) (0) (4061 / 100000) (2031 / 50000) (13 / 160) (8129 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (25289 / 25000) (0) (287 / 50000) (23 / 4000) (1147 / 100000) (1151 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (23589 / 25000) (0) (-363 / 12500) (-2903 / 100000) (-5811 / 100000) (-5807 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_15 {x : ℝ} (hxa : 43 / 50 ≤ x) (hxb : x ≤ 23 / 25) :
    B_fn (-9 / 50) (1) (41 / 50) (41 / 50) x ≤ -1 / 10000 := by
  exact B_le_of_cert (43 / 50) (23 / 25) (-9 / 50) (1) (41 / 50) (41 / 50) (0) (3 / 10)
    (-220729 / 100000) (-8829 / 4000)
    (-8109 / 20000) (-40541 / 100000)
    (-4053 / 10000) (-20263 / 50000)
    (-3 / 100000) (1 / 100000)
    (-2481 / 12500) (-4961 / 25000)
    (-2481 / 12500) (-4961 / 25000)
    (-1 / 100000) (1 / 100000)
    (-1197 / 100000) (-1193 / 100000)
    (367 / 4000) (9179 / 100000)
    (787 / 100000) (791 / 100000)
    (-53 / 800) (-6621 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (11 / 100) (-3) (-6383 / 100000) (-3191 / 50000) (-220729 / 100000) (-8829 / 4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1041704068464781 / 1562500000000000) (0) (-19999 / 100000) (-9999 / 50000) (-8109 / 20000) (-40541 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (520925589407573 / 781250000000000) (0) (-2499 / 12500) (-19991 / 100000) (-4053 / 10000) (-20263 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (54784454610127361651658876584244330983361639437 / 54784584790468215942382812500000000000000000000) (0) (-1 / 100000) (0) (-3 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (41 / 50) (0) (-9891 / 100000) (-989 / 10000) (-2481 / 12500) (-4961 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (41 / 50) (0) (-9891 / 100000) (-989 / 10000) (-2481 / 12500) (-4961 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (24703 / 25000) (0) (-299 / 50000) (-597 / 100000) (-1197 / 100000) (-1193 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (27403 / 25000) (0) (917 / 20000) (2293 / 50000) (367 / 4000) (9179 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (12599 / 12500) (0) (197 / 50000) (79 / 20000) (787 / 100000) (791 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (11699 / 12500) (0) (-3311 / 100000) (-331 / 10000) (-53 / 800) (-6621 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma cert_16 {x : ℝ} (hxa : 23 / 25 ≤ x) (hxb : x ≤ 99 / 100) :
    B_fn (-19 / 100) (1) (39 / 50) (79 / 100) x ≤ -1 / 10000 := by
  exact B_le_of_cert (23 / 25) (99 / 100) (-19 / 100) (1) (39 / 50) (79 / 100) (0) (2 / 5)
    (-9691 / 3125) (-77527 / 25000)
    (-12141 / 25000) (-607 / 1250)
    (-23673 / 50000) (-23671 / 50000)
    (-3 / 100000) (1 / 100000)
    (-1553 / 6250) (-6211 / 25000)
    (-11787 / 50000) (-2357 / 10000)
    (-1 / 100000) (1 / 100000)
    (-517 / 100000) (-513 / 100000)
    (2583 / 25000) (323 / 3125)
    (339 / 100000) (343 / 100000)
    (-7537 / 100000) (-7533 / 100000)
    (by unfold qC invQC; norm_num) (by norm_num) (by norm_num)
    (log_bounds_at (9 / 200) (-4) (-407 / 2500) (-16279 / 100000) (-9691 / 3125) (-77527 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (123063182361121251 / 200000000000000000) (-1) (10339 / 100000) (517 / 5000) (-12141 / 25000) (-607 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (622859082542618593 / 1000000000000000000) (-1) (10941 / 100000) (5471 / 50000) (-23673 / 50000) (-23671 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (114891600211373930307312124676473912285714938886146337 / 114891601562500000000000000000000000000000000000000000) (0) (-1 / 100000) (0) (-3 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (39 / 50) (0) (-309 / 2500) (-12359 / 100000) (-1553 / 6250) (-6211 / 25000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (79 / 100) (0) (-2933 / 25000) (-11731 / 100000) (-11787 / 50000) (-2357 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (1) (0) (0) (0) (-1 / 100000) (1 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (99487 / 100000) (0) (-129 / 50000) (-257 / 100000) (-517 / 100000) (-513 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (110887 / 100000) (0) (2581 / 50000) (5163 / 100000) (2583 / 25000) (323 / 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (50171 / 50000) (0) (17 / 10000) (171 / 100000) (339 / 100000) (343 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (log_bounds_at (46371 / 50000) (0) (-1883 / 50000) (-753 / 20000) (-7537 / 100000) (-7533 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by first | rfl | (norm_num; done) | (simp only [P_fn, R_fn, S_fn, h_fn, lin_of, a_lin, b_lin, qC]; norm_num)))
    (by simp only [certM2, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivAdd, ivSub, ivScale, ivMul, ivPowPos, sum_Icc_1_6, sum_Icc_1_7]; norm_num)
    (by simp only [certMdG, qC, invQC, etaC, lin_of, dlin_of, a_lin, b_lin, h_fn, P_u_fn, P_v_fn, R_v_fn, ivConst, ivAdd, ivSub, ivScale, ivMul, ivPowPos, ivDivPos, ivAbsMax]; norm_num)
    (by simp only [qC, invQC, etaC, F_poly, lin_of, dlin_of, P_fn, R_fn, S_fn, h_fn, P_u_fn, P_v_fn, R_v_fn, S_w_fn, ivConst, ivAdd, ivSub, ivScale, ivAbsMax, sum_Icc_1_7]; norm_num)
    hxa hxb

private lemma exists_params_B_le {x : ℝ} (hx0 : 1 / 2000 ≤ x) (hx1 : x ≤ 99 / 100) :
    ∃ lam0 U0 V W : ℝ, |lam0| ≤ 1 / 2 ∧ qC ≤ U0 ∧ U0 ≤ invQC ∧ qC ≤ V ∧ V ≤ invQC ∧
      qC ≤ W ∧ W ≤ invQC ∧ B_fn lam0 U0 V W x ≤ -1 / 10000 := by
  by_cases h0 : x ≤ 1 / 50
  · exact ⟨7 / 25, 131 / 100, 131 / 100, 131 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, le_trans (cert_0 (by linarith) h0) (by linarith)⟩
  by_cases h1 : x ≤ 2 / 25
  · exact ⟨-1 / 50, 57 / 50, 127 / 100, 127 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_1 (by linarith) h1⟩
  by_cases h2 : x ≤ 7 / 50
  · exact ⟨-3 / 20, 103 / 100, 61 / 50, 123 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_2 (by linarith) h2⟩
  by_cases h3 : x ≤ 1 / 5
  · exact ⟨-9 / 50, 49 / 50, 117 / 100, 119 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_3 (by linarith) h3⟩
  by_cases h4 : x ≤ 13 / 50
  · exact ⟨-19 / 100, 24 / 25, 113 / 100, 23 / 20, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_4 (by linarith) h4⟩
  by_cases h5 : x ≤ 8 / 25
  · exact ⟨-9 / 50, 19 / 20, 11 / 10, 111 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_5 (by linarith) h5⟩
  by_cases h6 : x ≤ 19 / 50
  · exact ⟨-9 / 50, 24 / 25, 53 / 50, 27 / 25, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_6 (by linarith) h6⟩
  by_cases h7 : x ≤ 11 / 25
  · exact ⟨-9 / 50, 97 / 100, 103 / 100, 21 / 20, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_7 (by linarith) h7⟩
  by_cases h8 : x ≤ 1 / 2
  · exact ⟨-17 / 100, 49 / 50, 1, 51 / 50, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_8 (by linarith) h8⟩
  by_cases h9 : x ≤ 14 / 25
  · exact ⟨-17 / 100, 49 / 50, 49 / 50, 99 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_9 (by linarith) h9⟩
  by_cases h10 : x ≤ 31 / 50
  · exact ⟨-4 / 25, 99 / 100, 19 / 20, 24 / 25, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_10 (by linarith) h10⟩
  by_cases h11 : x ≤ 17 / 25
  · exact ⟨-4 / 25, 1, 23 / 25, 93 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_11 (by linarith) h11⟩
  by_cases h12 : x ≤ 37 / 50
  · exact ⟨-4 / 25, 1, 9 / 10, 91 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_12 (by linarith) h12⟩
  by_cases h13 : x ≤ 4 / 5
  · exact ⟨-17 / 100, 1, 87 / 100, 22 / 25, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_13 (by linarith) h13⟩
  by_cases h14 : x ≤ 43 / 50
  · exact ⟨-17 / 100, 1, 21 / 25, 17 / 20, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_14 (by linarith) h14⟩
  by_cases h15 : x ≤ 23 / 25
  · exact ⟨-9 / 50, 1, 41 / 50, 41 / 50, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_15 (by linarith) h15⟩
  · exact ⟨-19 / 100, 1, 39 / 50, 79 / 100, by norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, by unfold qC; norm_num, by unfold invQC; norm_num, cert_16 (by linarith) hx1⟩

/-! ## Section 4: Curvature Lemma at Fixed Total Density -/

private lemma P_pos_of_mem {V W u v : ℝ} (hV : 0 < V) (hW : 0 < W)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < P_fn V W u v := by
  unfold P_fn
  set m := min (1 : ℝ) (min (qC * V) (min (qC * W) (V * W)))
  have hm : 0 < m := lt_min (by norm_num) (lt_min (mul_pos qC_pos hV) (lt_min (mul_pos qC_pos hW) (mul_pos hV hW)))
  have h1 : m ≤ 1 := min_le_left _ _
  have h2 : m ≤ qC * V := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : m ≤ qC * W := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : m ≤ V * W := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have : m ≤ (1 - u) * (1 - v) + qC * V * u * (1 - v) + qC * W * v * (1 - u) + V * W * u * v := by
    have hsum : (1 - u) * (1 - v) + u * (1 - v) + v * (1 - u) + u * v = 1 := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 1 - v),
               mul_nonneg hu0 (by linarith : 0 ≤ 1 - v),
               mul_nonneg hv0 (by linarith : 0 ≤ 1 - u),
               mul_nonneg hu0 hv0]
  linarith

private lemma R_ge_qW {W v : ℝ} (hW1 : qC ≤ W) (hW2 : W ≤ invQC)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    qC * W ≤ R_fn W v := by
  unfold R_fn
  have h1 : qC * W ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hW2 qC_pos.le
    rw [invQC_eq, mul_one_div_cancel (ne_of_gt qC_pos)] at this; exact this
  have h2 : qC * W ≤ W ^ 2 := by nlinarith [lt_of_lt_of_le qC_pos hW1]
  have hsum : (1 - v) ^ 2 + 2 * v * (1 - v) + v ^ 2 = 1 := by ring
  nlinarith [sq_nonneg (1 - v), sq_nonneg v, mul_nonneg hv0 (by linarith : 0 ≤ 1 - v)]

private lemma S_ge_qh7 {U0 w : ℝ} (hU0 : qC ≤ U0) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    qC * (h_fn U0 w) ^ 7 ≤ S_fn U0 w := by
  have hU0_pos : 0 < U0 := lt_of_lt_of_le qC_pos hU0
  unfold S_fn
  have hbin : 7 * U0 * w * (1 - w) ^ 6 ≤ (h_fn U0 w) ^ 7 := by
    have hh_eq : h_fn U0 w = (1 - w) + U0 * w := by unfold h_fn; ring
    rw [hh_eq, add_pow]
    have hnn : ∀ i ∈ range (7 + 1), 0 ≤ (1 - w) ^ i * (U0 * w) ^ (7 - i) * (Nat.choose 7 i : ℝ) := by
      intro i _
      have h1w : 0 ≤ 1 - w := by linarith
      positivity
    have hle := Finset.single_le_sum hnn (show (6 : ℕ) ∈ range (7 + 1) by decide)
    norm_num at hle; linarith
  nlinarith [qC_lt_one, hbin]

private lemma h_fn_pos {U0 w : ℝ} (hU0 : qC ≤ U0) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    qC ≤ h_fn U0 w := by
  unfold h_fn; nlinarith [qC_lt_one]

private lemma one_sub_w_pow4_le_h7 {U0 w : ℝ} (hU0 : qC ≤ U0) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w) ^ 4 ≤ (h_fn U0 w) ^ 7 := by
  let f : ℝ → ℝ := fun s => (h_fn U0 s) ^ 7 - (1 - s) ^ 4
  -- Better: (1-s)^4 / h(s)^7 is decreasing on [0, 1] since U0 ≥ qC = 19/25 > 3/7
  let g : ℝ → ℝ := fun s => (1 - s) ^ 4 / (h_fn U0 s) ^ 7
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · intro s hs
      have hh : 0 < h_fn U0 s := lt_of_lt_of_le qC_pos (h_fn_pos hU0 hs.1 hs.2)
      exact (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).pow 4 |>.div
        (((hasDerivAt_const s 1).sub (hasDerivAt_id s) |>.add ((hasDerivAt_id s).const_mul U0)).pow 7)
        (pow_ne_zero 7 (ne_of_gt hh))).continuousAt.continuousWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hh : 0 < h_fn U0 s := lt_of_lt_of_le qC_pos (h_fn_pos hU0 hs'.1 hs'.2)
      exact (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).pow 4 |>.div
        (((hasDerivAt_const s 1).sub (hasDerivAt_id s) |>.add ((hasDerivAt_id s).const_mul U0)).pow 7)
        (pow_ne_zero 7 (ne_of_gt hh))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hh : 0 < h_fn U0 s := lt_of_lt_of_le qC_pos (h_fn_pos hU0 hs'.1 hs'.2)
      have hd1 : HasDerivAt (fun r => (1 - r) ^ 4) (-4 * (1 - s) ^ 3) s :=
        (((hasDerivAt_id s).const_sub 1).pow 4).congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun r => (h_fn U0 r) ^ 7) (7 * (U0 - 1) * (h_fn U0 s) ^ 6) s := by
        have hh_d : HasDerivAt (h_fn U0) (U0 - 1) s :=
          (((hasDerivAt_id s).const_sub 1).add ((hasDerivAt_id s).const_mul U0)).congr_deriv (by ring)
        exact (hh_d.pow 7).congr_deriv (by ring)
      have hdg : HasDerivAt g
          ((-4 * (1 - s) ^ 3 * (h_fn U0 s) ^ 7 - (1 - s) ^ 4 * (7 * (U0 - 1) * (h_fn U0 s) ^ 6)) /
            ((h_fn U0 s) ^ 7) ^ 2) s := hd1.div hd2 (pow_ne_zero 7 (ne_of_gt hh))
      rw [hdg.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hfac : -4 * (1 - s) ^ 3 * (h_fn U0 s) ^ 7 - (1 - s) ^ 4 * (7 * (U0 - 1) * (h_fn U0 s) ^ 6) =
          (1 - s) ^ 3 * (h_fn U0 s) ^ 6 * (3 * (U0 - 1) * s - (7 * U0 - 3)) := by
        unfold h_fn; ring
      rw [hfac]
      have hlin : 3 * (U0 - 1) * s - (7 * U0 - 3) ≤ 0 := by
        by_cases hU : 1 ≤ U0
        · nlinarith [hs'.2]
        · have : 3 * (U0 - 1) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs'.1
          have : 3 / 7 ≤ qC := by unfold qC; norm_num
          linarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pow_nonneg (by linarith [hs'.2]) 3) (pow_nonneg hh.le 6)) hlin
  have hg_le : g w ≤ g 0 := hanti ⟨le_rfl, by norm_num⟩ ⟨hw0, hw1⟩ hw0
  have hg0 : g 0 = 1 := by simp [g, h_fn]
  rw [hg0] at hg_le
  have hh : 0 < (h_fn U0 w) ^ 7 := pow_pos (lt_of_lt_of_le qC_pos (h_fn_pos hU0 hw0 hw1)) 7
  exact (div_le_one hh).mp hg_le

private lemma P_D0_ge {V W u v : ℝ}
    (hV1 : qC ≤ V) (hV2 : V ≤ invQC) (hW1 : qC ≤ W) (hW2 : W ≤ invQC)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - qC ^ 2) * P_fn V W u v ≤ 1 - qC * (V + W) + V * W := by
  set D0 := 1 - qC * (V + W) + V * W
  have h00 : (1 - qC ^ 2) * 1 ≤ D0 := by
    have : D0 - (1 - qC ^ 2) = (V - qC) * (W - qC) := by simp [D0]; ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ V - qC) (by linarith : 0 ≤ W - qC)]
  have h11 : (1 - qC ^ 2) * (V * W) ≤ D0 := by
    have : D0 - (1 - qC ^ 2) * (V * W) = (1 - qC * V) * (1 - qC * W) := by simp [D0]; ring
    have hV' : qC * V ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hV2 qC_pos.le
      rw [invQC_eq, mul_one_div_cancel (ne_of_gt qC_pos)] at this; exact this
    have hW' : qC * W ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hW2 qC_pos.le
      rw [invQC_eq, mul_one_div_cancel (ne_of_gt qC_pos)] at this; exact this
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - qC * V) (by linarith : 0 ≤ 1 - qC * W)]
  have h10 : (1 - qC ^ 2) * (qC * V) ≤ D0 := by
    have hV' : qC * V ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hV2 qC_pos.le
      rw [invQC_eq, mul_one_div_cancel (ne_of_gt qC_pos)] at this; exact this
    have h1q2 : 0 ≤ 1 - qC ^ 2 := by unfold qC; norm_num
    nlinarith [h00]
  have h01 : (1 - qC ^ 2) * (qC * W) ≤ D0 := by
    have hW' : qC * W ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hW2 qC_pos.le
      rw [invQC_eq, mul_one_div_cancel (ne_of_gt qC_pos)] at this; exact this
    have h1q2 : 0 ≤ 1 - qC ^ 2 := by unfold qC; norm_num
    nlinarith [h00]
  unfold P_fn
  have hsum : (1 - u) * (1 - v) + u * (1 - v) + v * (1 - u) + u * v = 1 := by ring
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 1 - v),
             mul_nonneg hu0 (by linarith : 0 ≤ 1 - v),
             mul_nonneg hv0 (by linarith : 0 ≤ 1 - u),
             mul_nonneg hu0 hv0]

private lemma g_fn_d2_t_le_zero {U0 V W x t : ℝ}
    (hU01 : qC ≤ U0) (hU02 : U0 ≤ invQC)
    (hV1 : qC ≤ V) (hV2 : V ≤ invQC)
    (hW1 : qC ≤ W) (hW2 : W ≤ invQC)
    (hu0 : 0 ≤ u_of x t) (hu1 : u_of x t ≤ 1)
    (hv0 : 0 ≤ v_of x t) (hv1 : v_of x t ≤ 1) :
    let u := u_of x t; let v := v_of x t; let w := w_of x t
    let D0 := 1 - qC * (V + W) + V * W
    let Pt := (3 / 5) * P_u_fn V W v - (2 / 5) * P_v_fn V W u
    let Ptt := -(12 / 25) * D0
    let Rt := -(2 / 5) * R_v_fn W v
    let Rtt := (4 / 25) * (2 * (1 - 2 * qC * W + W ^ 2))
    let St := -(4 / 35) * S_w_fn U0 w
    let Stt := (16 / 1225) * S_ww_fn U0 w
    4 * (Ptt / P_fn V W u v - (Pt / P_fn V W u v) ^ 2)
      + (Rtt / R_fn W v - (Rt / R_fn W v) ^ 2)
      + (3 / 5) * (Stt / S_fn U0 w - (St / S_fn U0 w) ^ 2) ≤ 0 := by
  intro u v w D0 Pt Ptt Rt Rtt St Stt
  have hw0 : 0 ≤ w := by dsimp only [w]; unfold w_of; unfold u_of at hu0; unfold v_of at hv0; linarith
  have hw1 : w ≤ 1 := by dsimp only [w]; unfold w_of; unfold u_of at hu1; unfold v_of at hv1; linarith
  have hV_pos : 0 < V := lt_of_lt_of_le qC_pos hV1
  have hW_pos : 0 < W := lt_of_lt_of_le qC_pos hW1
  have hU0_pos : 0 < U0 := lt_of_lt_of_le qC_pos hU01
  have hP_pos : 0 < P_fn V W u v := P_pos_of_mem hV_pos hW_pos hu0 hu1 hv0 hv1
  have hR_ge : qC * W ≤ R_fn W v := R_ge_qW hW1 hW2 hv0 hv1
  have hR_pos : 0 < R_fn W v := lt_of_lt_of_le (mul_pos qC_pos hW_pos) hR_ge
  have hh_ge : qC ≤ h_fn U0 w := h_fn_pos hU01 hw0 hw1
  have hh_pos : 0 < h_fn U0 w := lt_of_lt_of_le qC_pos hh_ge
  have hS_ge : qC * (h_fn U0 w) ^ 7 ≤ S_fn U0 w := S_ge_qh7 hU01 hw0 hw1
  have hS_pos : 0 < S_fn U0 w := lt_of_lt_of_le (mul_pos qC_pos (pow_pos hh_pos 7)) hS_ge
  -- 1. 4 * (ln P)'' ≤ -(48/25) * (1 - q^2)
  have hP_ub : 4 * (Ptt / P_fn V W u v - (Pt / P_fn V W u v) ^ 2) ≤ -(48 / 25) * (1 - qC ^ 2) := by
    have hD := P_D0_ge hV1 hV2 hW1 hW2 hu0 hu1 hv0 hv1
    have hdiv : 1 - qC ^ 2 ≤ D0 / P_fn V W u v := (le_div_iff₀ hP_pos).mpr hD
    have hsq := sq_nonneg (Pt / P_fn V W u v)
    have : Ptt / P_fn V W u v = -(12 / 25) * (D0 / P_fn V W u v) := by simp [Ptt]; ring
    rw [this]; linarith
  -- 2. (ln R)'' ≤ (8/25) * (invQC^2 - 1)
  have hR_ub : Rtt / R_fn W v - (Rt / R_fn W v) ^ 2 ≤ (8 / 25) * (invQC ^ 2 - 1) := by
    have hsq := sq_nonneg (Rt / R_fn W v)
    have hnum_nn : 0 ≤ 1 - 2 * qC * W + W ^ 2 := by
      have : 1 - 2 * qC * W + W ^ 2 = (W - qC) ^ 2 + (1 - qC ^ 2) := by ring
      rw [this]; have : 0 ≤ 1 - qC ^ 2 := by unfold qC; norm_num
      positivity
    have hratio : (1 - 2 * qC * W + W ^ 2) / (qC * W) ≤ invQC ^ 2 - 1 := by
      rw [div_le_iff₀ (mul_pos qC_pos hW_pos)]
      have hfac : (W - qC) * (invQC - W) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      unfold qC invQC at *; nlinarith
    have h1 : (1 - 2 * qC * W + W ^ 2) / R_fn W v ≤ (1 - 2 * qC * W + W ^ 2) / (qC * W) :=
      div_le_div_of_nonneg_left hnum_nn (mul_pos qC_pos hW_pos) hR_ge
    have : Rtt / R_fn W v = (8 / 25) * ((1 - 2 * qC * W + W ^ 2) / R_fn W v) := by simp [Rtt]; ring
    rw [this]; linarith
  -- 3. (3/5) * (ln S)'' ≤ (3/5) * (16/1225) * (42 * (invQC - 1)^2 / qC + 84 * (1 - qC) / qC^2)
  have hS_ub : (3 / 5) * (Stt / S_fn U0 w - (St / S_fn U0 w) ^ 2) ≤
      (3 / 5) * (16 / 1225) * (42 * (invQC - 1) ^ 2 / qC + 84 * (1 - qC) / qC ^ 2) := by
    have hsq := sq_nonneg (St / S_fn U0 w)
    have h1 : |U0 - 1| / h_fn U0 w ≤ invQC - 1 := by
      rw [div_le_iff₀ hh_pos]
      have h1' : U0 - 1 ≤ (invQC - 1) * h_fn U0 w := by
        unfold h_fn; unfold qC invQC at *; nlinarith
      have h2' : 1 - U0 ≤ (invQC - 1) * h_fn U0 w := by
        unfold h_fn; unfold qC invQC at *; nlinarith
      rw [abs_le]; constructor <;> linarith
    have ht1 : 42 * (U0 - 1) ^ 2 * (h_fn U0 w) ^ 5 / S_fn U0 w ≤ 42 * (invQC - 1) ^ 2 / qC := by
      have hstep : 42 * (U0 - 1) ^ 2 * (h_fn U0 w) ^ 5 / S_fn U0 w ≤
          42 * (U0 - 1) ^ 2 * (h_fn U0 w) ^ 5 / (qC * (h_fn U0 w) ^ 7) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos qC_pos (pow_pos hh_pos 7)) hS_ge
      have hsimp : 42 * (U0 - 1) ^ 2 * (h_fn U0 w) ^ 5 / (qC * (h_fn U0 w) ^ 7) =
          42 * (|U0 - 1| / h_fn U0 w) ^ 2 / qC := by
        rw [div_pow, sq_abs]; field_simp [ne_of_gt hh_pos, ne_of_gt qC_pos]
      have hsq_le : (|U0 - 1| / h_fn U0 w) ^ 2 ≤ (invQC - 1) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hh_pos.le) h1 2
      rw [hsimp] at hstep
      exact le_trans hstep (div_le_div_of_nonneg_right (by linarith) qC_pos.le)
    have ht2 : 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w) / S_fn U0 w ≤ 84 * (1 - qC) / qC ^ 2 := by
      have h2w : 2 - 7 * w ≤ 2 := by linarith
      have hnum_le : 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w) ≤ 84 * (1 - qC) * U0 * (1 - w) ^ 4 := by
        have : 0 ≤ 42 * (1 - qC) * U0 * (1 - w) ^ 4 := by
          have h1q : 0 ≤ 1 - qC := by linarith [qC_lt_one]
          positivity
        nlinarith
      have hstep : 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w) / S_fn U0 w ≤
          84 * (1 - qC) * U0 * (1 - w) ^ 4 / (qC * (h_fn U0 w) ^ 7) := by
        have h1q : 0 ≤ 1 - qC := by linarith [qC_lt_one]
        calc 42 * (1 - qC) * U0 * (1 - w) ^ 4 * (2 - 7 * w) / S_fn U0 w
            ≤ 84 * (1 - qC) * U0 * (1 - w) ^ 4 / S_fn U0 w :=
              div_le_div_of_nonneg_right hnum_le hS_pos.le
          _ ≤ 84 * (1 - qC) * U0 * (1 - w) ^ 4 / (qC * (h_fn U0 w) ^ 7) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos qC_pos (pow_pos hh_pos 7)) hS_ge
      have hpow4 : (1 - w) ^ 4 ≤ (h_fn U0 w) ^ 7 := one_sub_w_pow4_le_h7 hU01 hw0 hw1
      have hU0_div : U0 / qC ≤ 1 / qC ^ 2 := by
        rw [invQC_eq] at hU02
        calc U0 / qC ≤ (1 / qC) / qC := div_le_div_of_nonneg_right hU02 qC_pos.le
          _ = 1 / qC ^ 2 := by ring
      have hfinal : 84 * (1 - qC) * U0 * (1 - w) ^ 4 / (qC * (h_fn U0 w) ^ 7) ≤ 84 * (1 - qC) / qC ^ 2 := by
        have h1q : 0 ≤ 84 * (1 - qC) := by linarith [qC_lt_one]
        calc 84 * (1 - qC) * U0 * (1 - w) ^ 4 / (qC * (h_fn U0 w) ^ 7)
            = 84 * (1 - qC) * (U0 / qC) * ((1 - w) ^ 4 / (h_fn U0 w) ^ 7) := by
              field_simp [ne_of_gt qC_pos, ne_of_gt hh_pos]
          _ ≤ 84 * (1 - qC) * (U0 / qC) * 1 := by
              apply mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hh_pos 7)).mpr hpow4)
              exact mul_nonneg h1q (div_nonneg hU0_pos.le qC_pos.le)
          _ = 84 * (1 - qC) * (U0 / qC) := mul_one _
          _ ≤ 84 * (1 - qC) * (1 / qC ^ 2) := mul_le_mul_of_nonneg_left hU0_div h1q
          _ = 84 * (1 - qC) / qC ^ 2 := by ring
      exact le_trans hstep hfinal
    have hSww_ub : S_ww_fn U0 w / S_fn U0 w ≤ 42 * (invQC - 1) ^ 2 / qC + 84 * (1 - qC) / qC ^ 2 := by
      unfold S_ww_fn; rw [add_div]; exact add_le_add ht1 ht2
    have : Stt / S_fn U0 w = (16 / 1225) * (S_ww_fn U0 w / S_fn U0 w) := by simp [Stt]; ring
    rw [this]; linarith
  have hnum : -(48 / 25) * (1 - qC ^ 2) + (8 / 25) * (invQC ^ 2 - 1) +
      (3 / 5) * (16 / 1225) * (42 * (invQC - 1) ^ 2 / qC + 84 * (1 - qC) / qC ^ 2) ≤ 0 := by
    unfold qC invQC; norm_num
  linarith

set_option maxHeartbeats 400000 in
private lemma G_le_envelope {lam0 U0 V W x t : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hlam : |lam0| ≤ 1 / 2)
    (hU01 : qC ≤ U0) (hU02 : U0 ≤ invQC)
    (hV1 : qC ≤ V) (hV2 : V ≤ invQC)
    (hW1 : qC ≤ W) (hW2 : W ≤ invQC)
    (hu0 : 0 ≤ u_of x t) (hu1 : u_of x t ≤ 1)
    (hv0 : 0 ≤ v_of x t) (hv1 : v_of x t ≤ 1) :
    G_fn U0 V W x t ≤ G_fn U0 V W x (lam0 * x * (1 - x))
      + (125 / 24) * x * (1 - x) * (dG_t_fn lam0 U0 V W x) ^ 2 := by
  set t0 := lam0 * x * (1 - x)
  set t_lo := max (-5 * x / 3) (5 * (x - 1) / 2)
  set t_hi := min (5 * (1 - x) / 3) (5 * x / 2)
  have ht_mem : t ∈ Set.Icc t_lo t_hi := by
    refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩ <;> unfold u_of v_of at * <;> linarith
  have ht0_mem : t0 ∈ Set.Ioo t_lo t_hi := by
    have hl1 := (abs_le.mp hlam).1; have hl2 := (abs_le.mp hlam).2
    have hxy : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    refine ⟨max_lt ?_ ?_, lt_min ?_ ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hfeas : ∀ s ∈ Set.Icc t_lo t_hi,
      0 ≤ u_of x s ∧ u_of x s ≤ 1 ∧ 0 ≤ v_of x s ∧ v_of x s ≤ 1 ∧
      0 ≤ w_of x s ∧ w_of x s ≤ 1 := by
    intro s hs
    have h1 := le_trans (le_max_left _ _) hs.1
    have h2 := le_trans (le_max_right _ _) hs.1
    have h3 := le_trans hs.2 (min_le_left _ _)
    have h4 := le_trans hs.2 (min_le_right _ _)
    refine ⟨by unfold u_of; linarith, by unfold u_of; linarith,
            by unfold v_of; linarith, by unfold v_of; linarith,
            by unfold w_of; linarith, by unfold w_of; linarith⟩
  have hfeas_oo : ∀ s ∈ Set.Ioo t_lo t_hi,
      0 < u_of x s ∧ u_of x s < 1 ∧ 0 < v_of x s ∧ v_of x s < 1 := by
    intro s hs
    have h1 := lt_of_le_of_lt (le_max_left _ _) hs.1
    have h2 := lt_of_le_of_lt (le_max_right _ _) hs.1
    have h3 := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have h4 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    exact ⟨by unfold u_of; linarith, by unfold u_of; linarith,
           by unfold v_of; linarith, by unfold v_of; linarith⟩
  have hV_pos : 0 < V := lt_of_lt_of_le qC_pos hV1
  have hW_pos : 0 < W := lt_of_lt_of_le qC_pos hW1
  have hU0_pos : 0 < U0 := lt_of_lt_of_le qC_pos hU01
  set c0 := 6 / (125 * x * (1 - x))
  have hc0_pos : 0 < c0 := div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hx0) (by linarith))
  -- Define G'(s) and G''(s) on Ioo t_lo t_hi
  let Gp : ℝ → ℝ := fun s =>
    let u := u_of x s; let v := v_of x s; let w := w_of x s
    4 * ((3 / 5) * P_u_fn V W v - (2 / 5) * P_v_fn V W u) / P_fn V W u v
      + (-2 / 5) * R_v_fn W v / R_fn W v
      + (3 / 5) * (-4 / 35) * S_w_fn U0 w / S_fn U0 w
      - (12 / 5) * Real.log V + (12 / 5) * Real.log W + (12 / 25) * Real.log U0
      + (6 / 25) * Real.log qC + (18 / 5) * etaC * (invQC - 1)
      - (6 / 25) * (Real.log (u / x) - Real.log ((1 - u) / (1 - x)))
      + (6 / 25) * (Real.log (v / x) - Real.log ((1 - v) / (1 - x)))
  let Gpp : ℝ → ℝ := fun s =>
    let u := u_of x s; let v := v_of x s; let w := w_of x s
    let D0 := 1 - qC * (V + W) + V * W
    let Pt := (3 / 5) * P_u_fn V W v - (2 / 5) * P_v_fn V W u
    let Ptt := -(12 / 25) * D0
    let Rt := -(2 / 5) * R_v_fn W v
    let Rtt := (4 / 25) * (2 * (1 - 2 * qC * W + W ^ 2))
    let St := -(4 / 35) * S_w_fn U0 w
    let Stt := (16 / 1225) * S_ww_fn U0 w
    4 * (Ptt / P_fn V W u v - (Pt / P_fn V W u v) ^ 2)
      + (Rtt / R_fn W v - (Rt / R_fn W v) ^ 2)
      + (3 / 5) * (Stt / S_fn U0 w - (St / S_fn U0 w) ^ 2)
      - (18 / 125) / (u * (1 - u)) - (12 / 125) / (v * (1 - v))
  have hGp_t0 : Gp t0 = dG_t_fn lam0 U0 V W x := by
    simp only [Gp, dG_t_fn]
    have hu_eq : u_of x t0 / x = au_fn lam0 x := by
      unfold u_of au_fn t0; field_simp [ne_of_gt hx0]
    have h1u_eq : (1 - u_of x t0) / (1 - x) = bu_fn lam0 x := by
      unfold u_of bu_fn t0; field_simp [ne_of_gt (show 0 < 1 - x by linarith)]; ring
    have hv_eq : v_of x t0 / x = av_fn lam0 x := by
      unfold v_of av_fn t0; field_simp [ne_of_gt hx0]
    have h1v_eq : (1 - v_of x t0) / (1 - x) = bv_fn lam0 x := by
      unfold v_of bv_fn t0; field_simp [ne_of_gt (show 0 < 1 - x by linarith)]; ring
    rw [hu_eq, h1u_eq, hv_eq, h1v_eq]
  have hGd1 : ∀ s ∈ Set.Ioo t_lo t_hi, HasDerivAt (G_fn U0 V W x) (Gp s) s := by
    intro s hs
    obtain ⟨hu0', hu1', hv0', hv1'⟩ := hfeas_oo s hs
    have ⟨_, _, _, _, hw0', hw1'⟩ := hfeas s ⟨hs.1.le, hs.2.le⟩
    have hP_pos := P_pos_of_mem hV_pos hW_pos hu0'.le hu1'.le hv0'.le hv1'.le
    have hR_pos := lt_of_lt_of_le (mul_pos qC_pos hW_pos) (R_ge_qW hW1 hW2 hv0'.le hv1'.le)
    have hS_pos := lt_of_lt_of_le (mul_pos qC_pos (pow_pos (lt_of_lt_of_le qC_pos (h_fn_pos hU01 hw0' hw1')) 7))
      (S_ge_qh7 hU01 hw0' hw1')
    have hdu : HasDerivAt (u_of x) (3 / 5) s :=
      ((((hasDerivAt_id s).const_mul 3).div_const 5).const_add x).congr_deriv (by norm_num)
    have hdv : HasDerivAt (v_of x) (-2 / 5) s :=
      ((((hasDerivAt_id s).const_mul 2).div_const 5).const_sub x).congr_deriv (by norm_num)
    have hdw : HasDerivAt (w_of x) (-4 / 35) s :=
      ((((hasDerivAt_id s).const_mul 4).div_const 35).const_sub x).congr_deriv (by norm_num)
    have h1u : HasDerivAt (fun r => 1 - u_of x r) (-3 / 5) s := (hdu.const_sub 1).congr_deriv (by ring)
    have h1v : HasDerivAt (fun r => 1 - v_of x r) (2 / 5) s := (hdv.const_sub 1).congr_deriv (by ring)
    have h1w : HasDerivAt (fun r => 1 - w_of x r) (4 / 35) s := (hdw.const_sub 1).congr_deriv (by ring)
    have hPd : HasDerivAt (fun r => P_fn V W (u_of x r) (v_of x r))
        ((3 / 5) * P_u_fn V W (v_of x s) - (2 / 5) * P_v_fn V W (u_of x s)) s := by
      have h := (((h1u.mul h1v).add ((hdu.mul h1v).const_mul (qC * V))).add
        ((hdv.mul h1u).const_mul (qC * W))).add ((hdu.mul hdv).const_mul (V * W))
      exact (h.congr_deriv (by unfold P_u_fn P_v_fn; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [P_fn, Pi.add_apply, Pi.mul_apply]; ring)
    have hRd : HasDerivAt (fun r => R_fn W (v_of x r)) (-(2 / 5) * R_v_fn W (v_of x s)) s := by
      have h := ((h1v.pow 2).add ((hdv.mul h1v).const_mul (2 * qC * W))).add ((hdv.pow 2).const_mul (W ^ 2))
      exact (h.congr_deriv (by unfold R_v_fn; norm_num; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [R_fn, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
    have hSd : HasDerivAt (fun r => S_fn U0 (w_of x r)) (-(4 / 35) * S_w_fn U0 (w_of x s)) s := by
      have hh : HasDerivAt (fun r => h_fn U0 (w_of x r)) ((U0 - 1) * (-4 / 35)) s :=
        ((hdw.const_sub 1).add (hdw.const_mul U0)).congr_deriv (by ring)
      have h := (hh.pow 7).sub ((hdw.mul (h1w.pow 6)).const_mul (7 * (1 - qC) * U0))
      exact (h.congr_deriv (by unfold S_w_fn; norm_num; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [S_fn, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
    have hDu : HasDerivAt (fun r => D_fn (u_of x r) x)
        ((3 / 5) * (Real.log (u_of x s / x) - Real.log ((1 - u_of x s) / (1 - x)))) s := by
      have h1 := hdu.mul ((hdu.div_const x).log (ne_of_gt (div_pos hu0' hx0)))
      have h2 := h1u.mul ((h1u.div_const (1 - x)).log (ne_of_gt (div_pos (by linarith) (by linarith))))
      exact (h1.add h2).congr_deriv (by
        field_simp [ne_of_gt hx0, ne_of_gt (show 0 < 1 - x by linarith), ne_of_gt hu0', ne_of_gt (show 0 < 1 - u_of x s by linarith)]
        ring)
    have hDv : HasDerivAt (fun r => D_fn (v_of x r) x)
        ((-2 / 5) * (Real.log (v_of x s / x) - Real.log ((1 - v_of x s) / (1 - x)))) s := by
      have h1 := hdv.mul ((hdv.div_const x).log (ne_of_gt (div_pos hv0' hx0)))
      have h2 := h1v.mul ((h1v.div_const (1 - x)).log (ne_of_gt (div_pos (by linarith) (by linarith))))
      exact (h1.add h2).congr_deriv (by
        field_simp [ne_of_gt hx0, ne_of_gt (show 0 < 1 - x by linarith), ne_of_gt hv0', ne_of_gt (show 0 < 1 - v_of x s by linarith)]
        ring)
    have hlin := ((((hdu.mul_const (-4 * Real.log V)).add (hdv.mul_const (-6 * Real.log W))).add
      (hdw.mul_const (-(21 / 5) * Real.log U0))).add (hdu.mul_const ((2 / 5) * Real.log qC))).add
      (hdu.mul_const (6 * etaC * (invQC - 1)))
    have hall := (((((hPd.log (ne_of_gt hP_pos)).const_mul 4).add (hRd.log (ne_of_gt hR_pos))).add
      ((hSd.log (ne_of_gt hS_pos)).const_mul (3 / 5))).add hlin).sub
      ((hDu.const_mul (2 / 5)).add (hDv.const_mul (3 / 5)))
    exact (hall.congr_deriv (by simp only [Gp]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by simp only [G_fn, g_fn, Pi.add_apply, Pi.sub_apply]; ring)
  have hGd2 : ∀ s ∈ Set.Ioo t_lo t_hi, HasDerivAt Gp (Gpp s) s := by
    intro s hs
    obtain ⟨hu0', hu1', hv0', hv1'⟩ := hfeas_oo s hs
    have ⟨_, _, _, _, hw0', hw1'⟩ := hfeas s ⟨hs.1.le, hs.2.le⟩
    have hP_pos := P_pos_of_mem hV_pos hW_pos hu0'.le hu1'.le hv0'.le hv1'.le
    have hR_pos := lt_of_lt_of_le (mul_pos qC_pos hW_pos) (R_ge_qW hW1 hW2 hv0'.le hv1'.le)
    have hS_pos := lt_of_lt_of_le (mul_pos qC_pos (pow_pos (lt_of_lt_of_le qC_pos (h_fn_pos hU01 hw0' hw1')) 7))
      (S_ge_qh7 hU01 hw0' hw1')
    have hdu : HasDerivAt (u_of x) (3 / 5) s :=
      ((((hasDerivAt_id s).const_mul 3).div_const 5).const_add x).congr_deriv (by norm_num)
    have hdv : HasDerivAt (v_of x) (-2 / 5) s :=
      ((((hasDerivAt_id s).const_mul 2).div_const 5).const_sub x).congr_deriv (by norm_num)
    have hdw : HasDerivAt (w_of x) (-4 / 35) s :=
      ((((hasDerivAt_id s).const_mul 4).div_const 35).const_sub x).congr_deriv (by norm_num)
    have h1u : HasDerivAt (fun r => 1 - u_of x r) (-3 / 5) s := (hdu.const_sub 1).congr_deriv (by ring)
    have h1v : HasDerivAt (fun r => 1 - v_of x r) (2 / 5) s := (hdv.const_sub 1).congr_deriv (by ring)
    have h1w : HasDerivAt (fun r => 1 - w_of x r) (4 / 35) s := (hdw.const_sub 1).congr_deriv (by ring)
    have hPu : HasDerivAt (fun r => P_u_fn V W (v_of x r)) ((1 - qC * (V + W) + V * W) * (-2 / 5)) s :=
      (((h1v.const_mul (qC * V - 1)).add (hdv.const_mul (W * (V - qC)))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by unfold P_u_fn; simp)
    have hPv : HasDerivAt (fun r => P_v_fn V W (u_of x r)) ((1 - qC * (V + W) + V * W) * (3 / 5)) s :=
      (((h1u.const_mul (qC * W - 1)).add (hdu.const_mul (V * (W - qC)))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by unfold P_v_fn; simp)
    have hPd : HasDerivAt (fun r => P_fn V W (u_of x r) (v_of x r))
        ((3 / 5) * P_u_fn V W (v_of x s) - (2 / 5) * P_v_fn V W (u_of x s)) s := by
      have h := (((h1u.mul h1v).add ((hdu.mul h1v).const_mul (qC * V))).add
        ((hdv.mul h1u).const_mul (qC * W))).add ((hdu.mul hdv).const_mul (V * W))
      exact (h.congr_deriv (by unfold P_u_fn P_v_fn; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [P_fn, Pi.add_apply, Pi.mul_apply]; ring)
    have hRd : HasDerivAt (fun r => R_fn W (v_of x r)) (-(2 / 5) * R_v_fn W (v_of x s)) s := by
      have h := ((h1v.pow 2).add ((hdv.mul h1v).const_mul (2 * qC * W))).add ((hdv.pow 2).const_mul (W ^ 2))
      exact (h.congr_deriv (by unfold R_v_fn; norm_num; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [R_fn, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
    have hRv : HasDerivAt (fun r => R_v_fn W (v_of x r)) (2 * (1 - 2 * qC * W + W ^ 2) * (-2 / 5)) s :=
      (((h1v.const_mul (2 * (qC * W - 1))).add (hdv.const_mul (2 * W * (W - qC)))).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by unfold R_v_fn; simp)
    have hSd : HasDerivAt (fun r => S_fn U0 (w_of x r)) (-(4 / 35) * S_w_fn U0 (w_of x s)) s := by
      have hh : HasDerivAt (fun r => h_fn U0 (w_of x r)) ((U0 - 1) * (-4 / 35)) s :=
        ((hdw.const_sub 1).add (hdw.const_mul U0)).congr_deriv (by ring)
      have h := (hh.pow 7).sub ((hdw.mul (h1w.pow 6)).const_mul (7 * (1 - qC) * U0))
      exact (h.congr_deriv (by unfold S_w_fn; norm_num; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp only [S_fn, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)
    have hSw : HasDerivAt (fun r => S_w_fn U0 (w_of x r)) (S_ww_fn U0 (w_of x s) * (-4 / 35)) s := by
      have hh : HasDerivAt (fun r => h_fn U0 (w_of x r)) ((U0 - 1) * (-4 / 35)) s :=
        ((hdw.const_sub 1).add (hdw.const_mul U0)).congr_deriv (by ring)
      have h17w : HasDerivAt (fun r => 1 - 7 * w_of x r) (28 / 35) s :=
        ((hdw.const_mul 7).const_sub 1).congr_deriv (by norm_num)
      have h := ((hh.pow 6).const_mul (7 * (U0 - 1))).sub
        (((h1w.pow 5).mul h17w).const_mul (7 * (1 - qC) * U0))
      exact (h.congr_deriv (by unfold S_ww_fn; norm_num; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by unfold S_w_fn; simp; ring)
    have hPt := (((hPu.const_mul (3 / 5)).sub (hPv.const_mul (2 / 5))).div hPd (ne_of_gt hP_pos)).const_mul 4
    have hRt := ((hRv.const_mul (-2 / 5)).div hRd (ne_of_gt hR_pos))
    have hSt := ((hSw.const_mul ((3 / 5) * (-4 / 35))).div hSd (ne_of_gt hS_pos))
    have hDu := (((hdu.div_const x).log (ne_of_gt (div_pos hu0' hx0))).sub
      ((h1u.div_const (1 - x)).log (ne_of_gt (div_pos (by linarith) (by linarith))))).const_mul (-6 / 25)
    have hDv := (((hdv.div_const x).log (ne_of_gt (div_pos hv0' hx0))).sub
      ((h1v.div_const (1 - x)).log (ne_of_gt (div_pos (by linarith) (by linarith))))).const_mul (6 / 25)
    let cval : ℝ := -(12 / 5) * Real.log V + (12 / 5) * Real.log W + (12 / 25) * Real.log U0
      + (6 / 25) * Real.log qC + (18 / 5) * etaC * (invQC - 1)
    have hall := ((((hPt.add hRt).add hSt).add_const cval).add hDu).add hDv
    exact (hall.congr_deriv (by
      simp only [Gpp, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, id_eq]
      field_simp [ne_of_gt hP_pos, ne_of_gt hR_pos, ne_of_gt hS_pos,
        ne_of_gt hx0, ne_of_gt (show 0 < 1 - x by linarith),
        ne_of_gt hu0', ne_of_gt (show 0 < 1 - u_of x s by linarith),
        ne_of_gt hv0', ne_of_gt (show 0 < 1 - v_of x s by linarith)]
      ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        simp only [Gp, cval, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply, id_eq]; ring)
  have hGpp_le : ∀ s ∈ Set.Ioo t_lo t_hi, Gpp s ≤ -2 * c0 := by
    intro s hs
    obtain ⟨hu0', hu1', hv0', hv1'⟩ := hfeas_oo s hs
    have hg := g_fn_d2_t_le_zero hU01 hU02 hV1 hV2 hW1 hW2 hu0'.le hu1'.le hv0'.le hv1'.le
    -- Concavity: (2/5)u(1-u) + (3/5)v(1-v) ≤ x(1-x), so both ≤ (5/2)x(1-x)
    have hconc : (2 / 5) * (u_of x s * (1 - u_of x s)) + (3 / 5) * (v_of x s * (1 - v_of x s)) ≤ x * (1 - x) := by
      have : x * (1 - x) - ((2 / 5) * (u_of x s * (1 - u_of x s)) + (3 / 5) * (v_of x s * (1 - v_of x s))) =
          (6 / 25) * s ^ 2 := by unfold u_of v_of; ring
      nlinarith [sq_nonneg s]
    have hu_pos : 0 < u_of x s * (1 - u_of x s) := mul_pos hu0' (by linarith)
    have hv_pos : 0 < v_of x s * (1 - v_of x s) := mul_pos hv0' (by linarith)
    have hu_ub : u_of x s * (1 - u_of x s) ≤ (5 / 2) * x * (1 - x) := by linarith
    have hv_ub : v_of x s * (1 - v_of x s) ≤ (5 / 2) * x * (1 - x) := by linarith
    have h1 : (18 / 125) / ((5 / 2) * x * (1 - x)) ≤ (18 / 125) / (u_of x s * (1 - u_of x s)) :=
      div_le_div_of_nonneg_left (by norm_num) hu_pos hu_ub
    have h2 : (12 / 125) / ((5 / 2) * x * (1 - x)) ≤ (12 / 125) / (v_of x s * (1 - v_of x s)) :=
      div_le_div_of_nonneg_left (by norm_num) hv_pos hv_ub
    have hsum : (18 / 125) / ((5 / 2) * x * (1 - x)) + (12 / 125) / ((5 / 2) * x * (1 - x)) = 2 * c0 := by
      simp only [c0]; field_simp [ne_of_gt hx0, ne_of_gt (show 0 < 1 - x by linarith)]; ring
    simp only [Gpp]; linarith
  -- Continuity of G on Icc t_lo t_hi
  have hcont_G : ContinuousOn (G_fn U0 V W x) (Set.Icc t_lo t_hi) := by
    have hcu : Continuous (u_of x) := by unfold u_of; fun_prop
    have hcv : Continuous (v_of x) := by unfold v_of; fun_prop
    have hcw : Continuous (w_of x) := by unfold w_of; fun_prop
    have hcP : ContinuousOn (fun s => Real.log (P_fn V W (u_of x s) (v_of x s))) (Set.Icc t_lo t_hi) :=
      (by unfold P_fn; fun_prop : Continuous _).continuousOn.log fun s hs => by
        have f := hfeas s hs; exact ne_of_gt (P_pos_of_mem hV_pos hW_pos f.1 f.2.1 f.2.2.1 f.2.2.2.1)
    have hcR : ContinuousOn (fun s => Real.log (R_fn W (v_of x s))) (Set.Icc t_lo t_hi) :=
      (by unfold R_fn; fun_prop : Continuous _).continuousOn.log fun s hs => by
        have f := hfeas s hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos qC_pos hW_pos) (R_ge_qW hW1 hW2 f.2.2.1 f.2.2.2.1))
    have hcS : ContinuousOn (fun s => Real.log (S_fn U0 (w_of x s))) (Set.Icc t_lo t_hi) :=
      (by unfold S_fn h_fn; fun_prop : Continuous _).continuousOn.log fun s hs => by
        have f := hfeas s hs
        exact ne_of_gt (lt_of_lt_of_le (mul_pos qC_pos (pow_pos (lt_of_lt_of_le qC_pos (h_fn_pos hU01 f.2.2.2.2.1 f.2.2.2.2.2)) 7))
          (S_ge_qh7 hU01 f.2.2.2.2.1 f.2.2.2.2.2))
    have hc_mul_log : ∀ (f : ℝ → ℝ) (d : ℝ), Continuous f → 0 < d →
        Continuous (fun s => f s * Real.log (f s / d)) := by
      intro f d hcf hd
      have heq : (fun s => f s * Real.log (f s / d)) =
          fun s => f s * Real.log (f s) - Real.log d * f s := by
        ext s; by_cases hfs : f s = 0
        · simp [hfs]
        · rw [Real.log_div hfs (ne_of_gt hd)]; ring
      rw [heq]
      exact (Real.continuous_mul_log.comp hcf).sub (continuous_const.mul hcf)
    have hcDu : Continuous (fun s => D_fn (u_of x s) x) := by
      unfold D_fn; exact (hc_mul_log _ _ hcu hx0).add (hc_mul_log _ _ (continuous_const.sub hcu) (by linarith))
    have hcDv : Continuous (fun s => D_fn (v_of x s) x) := by
      unfold D_fn; exact (hc_mul_log _ _ hcv hx0).add (hc_mul_log _ _ (continuous_const.sub hcv) (by linarith))
    have hcg : ContinuousOn (g_fn U0 V W x) (Set.Icc t_lo t_hi) := by
      unfold g_fn
      exact (((((continuousOn_const.mul hcP).add hcR).add (continuousOn_const.mul hcS)).sub
        ((continuousOn_const.mul hcu.continuousOn).mul continuousOn_const)).sub
        ((continuousOn_const.mul hcv.continuousOn).mul continuousOn_const)).sub
        ((continuousOn_const.mul hcw.continuousOn).mul continuousOn_const)
        |>.add ((continuousOn_const.mul hcu.continuousOn).mul continuousOn_const)
        |>.add (continuousOn_const.mul hcu.continuousOn)
    exact (hcg.sub (continuousOn_const.mul hcDu.continuousOn)).sub (continuousOn_const.mul hcDv.continuousOn)
  -- Define φ(s) = G(s) - G(t0) - Gp(t0)*(s - t0) + c0*(s - t0)^2
  let φ : ℝ → ℝ := fun s => G_fn U0 V W x s - G_fn U0 V W x t0 - Gp t0 * (s - t0) + c0 * (s - t0) ^ 2
  let φ' : ℝ → ℝ := fun s => Gp s - Gp t0 + 2 * c0 * (s - t0)
  have hφ_cont : ContinuousOn φ (Set.Icc t_lo t_hi) :=
    ((hcont_G.sub continuousOn_const).sub (by fun_prop : Continuous _).continuousOn).add (by fun_prop : Continuous _).continuousOn
  have hφd1 : ∀ s ∈ Set.Ioo t_lo t_hi, HasDerivAt φ (φ' s) s := by
    intro s hs
    have h1 := ((hGd1 s hs).sub_const (G_fn U0 V W x t0)).sub (((hasDerivAt_id s).sub_const t0).const_mul (Gp t0))
    have h2 := (((hasDerivAt_id s).sub_const t0).pow 2).const_mul c0
    exact (h1.add h2).congr_deriv (by simp only [φ']; norm_num; ring)
  have hφd2 : ∀ s ∈ Set.Ioo t_lo t_hi, HasDerivAt φ' (Gpp s + 2 * c0) s := by
    intro s hs
    have h1 := ((hGd2 s hs).sub_const (Gp t0)).add (((hasDerivAt_id s).sub_const t0).const_mul (2 * c0))
    exact (h1.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by simp only [φ', Pi.add_apply, id_eq])
  have hφ'_anti : AntitoneOn φ' (Set.Ioo t_lo t_hi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo t_lo t_hi)
    · exact fun s hs => (hφd2 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hφd2 s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [(hφd2 s (interior_subset hs)).deriv]; linarith [hGpp_le s (interior_subset hs)]
  have hφ_t0 : φ t0 = 0 := by simp [φ]
  have hφ'_t0 : φ' t0 = 0 := by simp [φ']
  have hφ_le : φ t ≤ 0 := by
    rw [← hφ_t0]
    rcases le_total t0 t with hle | hle
    · have hanti : AntitoneOn φ (Set.Icc t0 t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 t)
        · exact hφ_cont.mono fun s hs => ⟨le_trans ht0_mem.1.le hs.1, le_trans hs.2 ht_mem.2⟩
        · intro s hs; rw [interior_Icc] at hs
          exact (hφd1 s ⟨lt_trans ht0_mem.1 hs.1, lt_of_lt_of_le hs.2 ht_mem.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hso : s ∈ Set.Ioo t_lo t_hi := ⟨lt_trans ht0_mem.1 hs.1, lt_of_lt_of_le hs.2 ht_mem.2⟩
          rw [(hφd1 s hso).deriv, ← hφ'_t0]; exact hφ'_anti ht0_mem hso hs.1.le
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hmono : MonotoneOn φ (Set.Icc t t0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t t0)
        · exact hφ_cont.mono fun s hs => ⟨le_trans ht_mem.1 hs.1, le_trans hs.2 ht0_mem.2.le⟩
        · intro s hs; rw [interior_Icc] at hs
          exact (hφd1 s ⟨lt_of_le_of_lt ht_mem.1 hs.1, lt_trans hs.2 ht0_mem.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hso : s ∈ Set.Ioo t_lo t_hi := ⟨lt_of_le_of_lt ht_mem.1 hs.1, lt_trans hs.2 ht0_mem.2⟩
          rw [(hφd1 s hso).deriv, ← hφ'_t0]; exact hφ'_anti hso ht0_mem hs.2.le
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  -- Complete the square: Gp(t0)*(t - t0) - c0*(t - t0)^2 ≤ Gp(t0)^2 / (4 * c0)
  have hsq : Gp t0 * (t - t0) - c0 * (t - t0) ^ 2 ≤ (Gp t0) ^ 2 / (4 * c0) := by
    have : (Gp t0) ^ 2 / (4 * c0) - (Gp t0 * (t - t0) - c0 * (t - t0) ^ 2) =
        c0 * (t - t0 - Gp t0 / (2 * c0)) ^ 2 := by
      field_simp [ne_of_gt hc0_pos]; ring
    linarith [mul_nonneg hc0_pos.le (sq_nonneg (t - t0 - Gp t0 / (2 * c0)))]
  have h4c0 : (Gp t0) ^ 2 / (4 * c0) = (125 / 24) * x * (1 - x) * (dG_t_fn lam0 U0 V W x) ^ 2 := by
    rw [hGp_t0]; simp only [c0]; field_simp [ne_of_gt hx0, ne_of_gt (show 0 < 1 - x by linarith)]; ring
  dsimp [φ] at hφ_le; linarith

/-! ## Section 5: Tail Bound, Entropy, and High-x Bound -/

private lemma pTail_nonneg (k : ℕ) : 0 ≤ pTail k := by
  unfold pTail; split_ifs with h1 h2
  · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    positivity
  · norm_num
  · norm_num

private lemma sum_pTail_eq_one : ∑ k ∈ Icc (9 : ℕ) 2000, pTail k = 1 := by
  have hsplit : Icc (9 : ℕ) 2000 = insert 2000 (Icc (9 : ℕ) 1999) := by ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have h2000 : pTail 2000 = 8 / 1999 := by unfold pTail; norm_num
  have htel : ∀ n : ℕ, 8 ≤ n → ∑ k ∈ Icc (9 : ℕ) n, (8 / ((k : ℝ) - 1) - 8 / (k : ℝ)) = 1 - 8 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsp : Icc (9 : ℕ) (m + 1) = insert (m + 1) (Icc (9 : ℕ) m) := by ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp only [mem_Icc]; omega), ih]; push_cast; ring
  have hsum : ∑ k ∈ Icc (9 : ℕ) 1999, pTail k = ∑ k ∈ Icc (9 : ℕ) 1999, (8 / ((k : ℝ) - 1) - 8 / (k : ℝ)) := by
    apply Finset.sum_congr rfl; intro k hk
    have hmem := mem_Icc.mp hk
    unfold pTail; rw [if_pos hmem]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    field_simp [hk0, hk1]; ring
  rw [h2000, hsum, htel 1999 (by norm_num)]; norm_num

private lemma A_fn_le_one {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    A_fn k x ≤ 1 := by
  unfold A_fn
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hbin : ((k : ℝ) * x * (1 - x) ^ (k - 1)) ≤ (x + (1 - x)) ^ k := by
      rw [add_pow]
      have hnn : ∀ i ∈ range (k + 1), 0 ≤ x ^ i * (1 - x) ^ (k - i) * (Nat.choose k i : ℝ) := by
        intro i _
        have h1x : 0 ≤ 1 - x := by linarith
        positivity
      have hle := Finset.single_le_sum hnn (show (1 : ℕ) ∈ range (k + 1) by rw [mem_range]; omega)
      simp only [pow_one, Nat.choose_one_right] at hle; linarith
    simpa using hbin

private lemma tailHit_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ tailHit x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pTail_nonneg k) (by
    unfold A_fn; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hx0) (pow_nonneg (sub_nonneg.mpr hx1) _))

private lemma tailHit_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : tailHit x ≤ 1 := by
  calc tailHit x ≤ ∑ k ∈ Icc (9 : ℕ) 2000, pTail k * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (A_fn_le_one hx0 hx1) (pTail_nonneg k)
    _ = 1 := by simpa using sum_pTail_eq_one

private lemma tailHit_ge {x : ℝ} (hx0 : 1 / 2000 ≤ x) (hx1 : x ≤ 1) :
    8 * x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ)) ≤ tailHit x := by
  set y := 1 - x
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y < 1 := by linarith
  have hdec : ∀ k : ℕ, 2000 ≤ k → A_fn k x ≤ A_fn 2000 x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine le_trans ?_ ih
      unfold A_fn
      have hpow : y ^ (m + 1 - 1) = y * y ^ (m - 1) := by
        have : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow]
      have hrat : ((m + 1 : ℕ) : ℝ) * y ≤ (m : ℝ) := by
        have hm' : (2000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hy' : y ≤ 1999 / 2000 := by linarith
        push_cast; nlinarith
      have hnn : 0 ≤ x * y ^ (m - 1) := by positivity
      nlinarith
  have hpartial : ∀ N : ℕ, 2000 ≤ N →
      8 * x * (∑ j ∈ Icc 1 (N - 1), y ^ j / (j : ℝ) - ∑ j ∈ Icc (1 : ℕ) 7, y ^ j / (j : ℝ)) ≤ tailHit x := by
    intro N hN
    have hsplit : Icc (1 : ℕ) (N - 1) = Icc (1 : ℕ) 7 ∪ Icc (8 : ℕ) (N - 1) := by ext j; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc (1 : ℕ) 7) (Icc (8 : ℕ) (N - 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj, add_sub_cancel_left]
    have hshift : 8 * x * ∑ j ∈ Icc (8 : ℕ) (N - 1), y ^ j / (j : ℝ) =
        ∑ k ∈ Icc (9 : ℕ) N, (8 / ((k : ℝ) * ((k : ℝ) - 1))) * A_fn k x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; exact ⟨k - 1, by rw [mem_Icc] at hk ⊢; omega, by rw [mem_Icc] at hk; omega⟩
      · intro j hj; rw [mem_Icc] at hj
        unfold A_fn; push_cast
        have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj0, hj1]; ring
    rw [hshift]
    have hsplitN : Icc (9 : ℕ) N = Icc (9 : ℕ) 1999 ∪ Icc (2000 : ℕ) N := by ext k; simp only [mem_Icc, mem_union]; omega
    have hdisjN : Disjoint (Icc (9 : ℕ) 1999) (Icc (2000 : ℕ) N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hsplitN, sum_union hdisjN]
    unfold tailHit
    have hsplitT : Icc (9 : ℕ) 2000 = insert 2000 (Icc (9 : ℕ) 1999) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplitT, sum_insert (by simp)]
    have hlow : ∑ k ∈ Icc (9 : ℕ) 1999, (8 / ((k : ℝ) * ((k : ℝ) - 1))) * A_fn k x =
        ∑ k ∈ Icc (9 : ℕ) 1999, pTail k * A_fn k x := by
      apply Finset.sum_congr rfl; intro k hk; unfold pTail; rw [if_pos (mem_Icc.mp hk)]
    have htel : ∀ M : ℕ, 1999 ≤ M → ∑ k ∈ Icc (2000 : ℕ) M, (8 / ((k : ℝ) - 1) - 8 / (k : ℝ)) = 8 / 1999 - 8 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsp : Icc (2000 : ℕ) (m + 1) = insert (m + 1) (Icc (2000 : ℕ) m) := by ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, sum_insert (by simp only [mem_Icc]; omega), ih]; push_cast; ring
    have htail : ∑ k ∈ Icc (2000 : ℕ) N, (8 / ((k : ℝ) * ((k : ℝ) - 1))) * A_fn k x ≤
        pTail 2000 * A_fn 2000 x := by
      calc ∑ k ∈ Icc (2000 : ℕ) N, (8 / ((k : ℝ) * ((k : ℝ) - 1))) * A_fn k x
          ≤ ∑ k ∈ Icc (2000 : ℕ) N, (8 / ((k : ℝ) * ((k : ℝ) - 1))) * A_fn 2000 x :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hdec k (mem_Icc.mp hk).1) (by
              have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 2 ≤ k)
              have : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
              positivity)
        _ = (∑ k ∈ Icc (2000 : ℕ) N, (8 / ((k : ℝ) - 1) - 8 / (k : ℝ))) * A_fn 2000 x := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k hk
            congr 1
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : k ≠ 0)
            have hk1 : (k : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hk).1; omega : 2 ≤ k)
              linarith
            field_simp [hk0, hk1]; ring
        _ = (8 / 1999 - 8 / (N : ℝ)) * A_fn 2000 x := by rw [htel N (by omega)]
        _ ≤ (8 / 1999) * A_fn 2000 x := by
            apply mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
            unfold A_fn; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (pow_nonneg (sub_nonneg.mpr hx1) _)
        _ = pTail 2000 * A_fn 2000 x := by unfold pTail; norm_num
    linarith
  have hhasSum : HasSum (fun n : ℕ => y ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log x) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
    have hx_eq : 1 - y = x := by simp [y]
    rw [hx_eq] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htend : Filter.Tendsto (fun N : ℕ => 8 * x * (∑ j ∈ Icc (1 : ℕ) (N - 1), y ^ j / (j : ℝ) - ∑ j ∈ Icc (1 : ℕ) 7, y ^ j / (j : ℝ)))
      Filter.atTop (nhds (8 * x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, y ^ j / (j : ℝ)))) := by
    have ht0 := hhasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, ∑ j ∈ Icc (1 : ℕ) (N - 1), y ^ j / (j : ℝ) = ∑ i ∈ range (N - 1), y ^ (i + 1) / ((i + 1 : ℕ) : ℝ) := by
      intro N; refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro i hi; rw [mem_range] at hi; exact ⟨i + 1, by rw [mem_Icc]; omega, by omega⟩
      · intro j hj; simp only [Nat.sub_add_cancel (mem_Icc.mp hj).1]
    have ht1 : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Icc (1 : ℕ) (N - 1), y ^ j / (j : ℝ)) Filter.atTop (nhds (-Real.log x)) := by
      simpa only [Function.comp_def, heq] using ht0.comp (Filter.tendsto_sub_atTop_nat 1)
    exact (ht1.sub_const _).const_mul (8 * x)
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2000, fun N hN => hpartial N hN⟩)

private lemma one_sub_c_tailHit_pow_le {ℓ : ℕ} {x : ℝ} (hx0 : 1 / 2000 ≤ x) (hx1 : x ≤ 1) :
    let m : ℝ := (2000 * ℓ : ℕ)
    Real.exp (m * H_fn x) * (1 - cC * tailHit x) ^ (15800 * ℓ) ≤ Real.exp (m * F_fn x) := by
  intro m
  have h1 : 1 - cC * tailHit x ≤ Real.exp (-cC * tailHit x) := by
    have := Real.add_one_le_exp (-cC * tailHit x); linarith
  have hnn : 0 ≤ 1 - cC * tailHit x := by
    have := tailHit_le_one (by linarith) hx1; unfold cC; linarith
  have hpow : (1 - cC * tailHit x) ^ (15800 * ℓ) ≤ Real.exp (-(15800 * ℓ : ℝ) * cC * tailHit x) := by
    calc (1 - cC * tailHit x) ^ (15800 * ℓ)
        ≤ (Real.exp (-cC * tailHit x)) ^ (15800 * ℓ) := pow_le_pow_left₀ hnn h1 _
      _ = Real.exp ((15800 * ℓ : ℕ) * (-cC * tailHit x)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(15800 * ℓ : ℝ) * cC * tailHit x) := by push_cast; ring
  have htail := tailHit_ge hx0 hx1
  have hdiff_nn : 0 ≤ -Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ) := by
    -- By partial sums of log(1 - y) = -sum y^j/j
    set y := 1 - x
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y < 1 := by linarith
    have hhasSum : HasSum (fun n : ℕ => y ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log x) := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
      have hx_eq : 1 - y = x := by simp [y]
      rw [hx_eq] at h
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hsum7 : ∑ j ∈ Icc (1 : ℕ) 7, y ^ j / (j : ℝ) = ∑ i ∈ range 7, y ^ (i + 1) / ((i + 1 : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro i hi; rw [mem_range] at hi; exact ⟨i + 1, by rw [mem_Icc]; omega, by omega⟩
      · intro j hj; simp only [Nat.sub_add_cancel (mem_Icc.mp hj).1]
    rw [hsum7]
    have := hhasSum.summable.sum_le_tsum (s := range 7) (fun _ _ => by positivity)
    rw [hhasSum.tsum_eq] at this; linarith
  have hcoef : (15800 * ℓ : ℝ) * cC * tailHit x ≥ m * x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ)) := by
    have hm_eq : m = 2000 * (ℓ : ℝ) := by simp [m]
    have hcoeff : (15800 * ℓ : ℝ) * cC * 8 ≥ m := by
      rw [hm_eq]; unfold cC; have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ; linarith
    calc (15800 * ℓ : ℝ) * cC * tailHit x
        ≥ (15800 * ℓ : ℝ) * cC * (8 * x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ))) :=
          mul_le_mul_of_nonneg_left htail (by unfold cC; positivity)
      _ = ((15800 * ℓ : ℝ) * cC * 8) * (x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ))) := by ring
      _ ≥ m * (x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by linarith) hdiff_nn)
      _ = m * x * (-Real.log x - ∑ j ∈ Icc (1 : ℕ) 7, (1 - x) ^ j / (j : ℝ)) := by ring
  calc Real.exp (m * H_fn x) * (1 - cC * tailHit x) ^ (15800 * ℓ)
      ≤ Real.exp (m * H_fn x) * Real.exp (-(15800 * ℓ : ℝ) * cC * tailHit x) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (m * H_fn x - (15800 * ℓ : ℝ) * cC * tailHit x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (m * F_fn x) := by
        apply Real.exp_le_exp.mpr
        unfold H_fn F_fn F_poly; linarith

private lemma choose_le_exp_entropy {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ Real.exp ((n : ℝ) * H_fn ((k : ℝ) / (n : ℝ))) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [H_fn]
  rcases eq_or_ne k n with rfl | hkn
  · have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    simp [H_fn, div_self hk0']
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set p : ℝ := (k : ℝ) / n
    have hp0 : 0 < p := div_pos (by exact_mod_cast (Nat.pos_of_ne_zero hk0)) hn_pos
    have h1p0 : 0 < 1 - p := by
      have : (k : ℝ) < n := by exact_mod_cast (lt_of_le_of_ne hk hkn)
      simp only [p]; linarith [div_lt_one hn_pos |>.mpr this]
    have hbin : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
      have h := Finset.single_le_sum
        (f := fun i => p ^ i * (1 - p) ^ (n - i) * (Nat.choose n i : ℝ))
        (fun i _ => by positivity) (show k ∈ range (n + 1) by simp; omega)
      rw [← add_pow] at h; simp only [add_sub_cancel, one_pow] at h; linarith
    have hexp : p ^ k * (1 - p) ^ (n - k) = Real.exp (-(n : ℝ) * H_fn p) := by
      rw [← Real.exp_log (mul_pos (pow_pos hp0 k) (pow_pos h1p0 (n - k)))]
      congr 1
      rw [Real.log_mul (ne_of_gt (pow_pos hp0 k)) (ne_of_gt (pow_pos h1p0 (n - k))),
          Real.log_pow, Real.log_pow]
      unfold H_fn
      have hk_eq : (k : ℝ) = n * p := by simp [p]; field_simp [ne_of_gt hn_pos]
      have hnk_eq : ((n - k : ℕ) : ℝ) = n * (1 - p) := by
        rw [Nat.cast_sub hk, hk_eq]; ring
      rw [hk_eq, hnk_eq]; ring
    rw [mul_assoc, hexp] at hbin
    have hpos := Real.exp_pos ((n : ℝ) * H_fn p)
    have hmul := mul_le_mul_of_nonneg_right hbin hpos.le
    rw [mul_assoc, ← Real.exp_add] at hmul
    simpa using hmul

private lemma entropy_split_eq {u v x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx_eq : (2 / 5) * u + (3 / 5) * v = x) :
    (2 / 5) * H_fn u + (3 / 5) * H_fn v = H_fn x - (2 / 5) * D_fn u x - (3 / 5) * D_fn v x := by
  have hmul_log_div : ∀ (z d : ℝ), d ≠ 0 → z * Real.log (z / d) = z * Real.log z - z * Real.log d := by
    intro z d hd; by_cases hz : z = 0
    · simp [hz]
    · rw [Real.log_div hz hd]; ring
  unfold H_fn D_fn
  rw [hmul_log_div u x (ne_of_gt hx0), hmul_log_div (1 - u) (1 - x) (by linarith),
      hmul_log_div v x (ne_of_gt hx0), hmul_log_div (1 - v) (1 - x) (by linarith)]
  have h1 : (2 / 5) * u + (3 / 5) * v = x := hx_eq
  linear_combination (Real.log (1 - x) - Real.log x) * h1

private lemma H_fn_anti_on_half_one : AntitoneOn H_fn (Set.Icc (1 / 2) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
  · unfold H_fn
    have h1 : Continuous (fun x : ℝ => -(x * Real.log x)) := continuous_neg.comp Real.continuous_mul_log
    have h2 : Continuous (fun x : ℝ => -((1 - x) * Real.log (1 - x))) :=
      continuous_neg.comp (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
    have hH : (fun x => -x * Real.log x - (1 - x) * Real.log (1 - x)) = fun x => -(x * Real.log x) + -((1 - x) * Real.log (1 - x)) := by
      ext x; ring
    rw [hH]; exact (h1.add h2).continuousOn
  · intro x hx; rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun s => -s * Real.log s) (-(Real.log x + 1)) x :=
      (((hasDerivAt_id x).neg).mul (Real.hasDerivAt_log (ne_of_gt hx0))).congr_deriv
        (by simp; field_simp [ne_of_gt hx0]; ring)
    have hd2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - x) + 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      exact (h1.mul (h1.log (ne_of_gt hx1))).congr_deriv (by field_simp [ne_of_gt hx1]; ring)
    have hd : HasDerivAt H_fn (Real.log (1 - x) - Real.log x) x :=
      (hd1.sub hd2).congr_deriv (by ring)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun s => -s * Real.log s) (-(Real.log x + 1)) x :=
      (((hasDerivAt_id x).neg).mul (Real.hasDerivAt_log (ne_of_gt hx0))).congr_deriv
        (by simp; field_simp [ne_of_gt hx0]; ring)
    have hd2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - x) + 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      exact (h1.mul (h1.log (ne_of_gt hx1))).congr_deriv (by field_simp [ne_of_gt hx1]; ring)
    have hd : HasDerivAt H_fn (Real.log (1 - x) - Real.log x) x :=
      (hd1.sub hd2).congr_deriv (by ring)
    rw [hd.deriv]
    have : Real.log (1 - x) ≤ Real.log x := Real.log_le_log hx1 (by linarith [hx.1])
    linarith

private lemma high_x_exponent_le :
    H_fn (99 / 100) + (384 / 1000) * Real.log qC ≤ -1 / 10000 := by
  have hl1 : (-460519 / 100000 : ℝ) ≤ Real.log (1 / 100) ∧ Real.log (1 / 100) ≤ (-92103 / 20000 : ℝ) :=
    log_bounds_of_t (-7) (307 / 2500) (12281 / 100000) (-460519 / 100000) (-92103 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl99 : (-1007 / 100000 : ℝ) ≤ Real.log (99 / 100) ∧ Real.log (99 / 100) ≤ (-1003 / 100000 : ℝ) :=
    log_bounds_of_t 0 (-503 / 100000) (-251 / 50000) (-1007 / 100000) (-1003 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold H_fn
  have h1 : (1 - (99 / 100 : ℝ)) = 1 / 100 := by norm_num
  rw [h1]
  linarith [hl1.1, hl99.1, log_q_bounds.2]

private lemma poly_exp_le {m : ℝ} (hm : 1 ≤ m) :
    (6 * m + 1) ^ 5 * Real.exp (-(1 / 10000) * m) ≤ (240 * (140000 : ℝ) ^ 5 / 2) * Real.exp (-(1 / 20000) * m) := by
  have ht : 0 ≤ m / 20000 := by linarith
  have hpow := Real.pow_div_factorial_le_exp (m / 20000) ht 5
  have h5f : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [h5f] at hpow
  have hexp : Real.exp (-(1 / 20000) * m) ≤ 120 * (20000 : ℝ) ^ 5 / m ^ 5 := by
    have hpos := Real.exp_pos (m / 20000)
    have hmul : (m / 20000) ^ 5 / 120 * Real.exp (-(1 / 20000) * m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(1 / 20000) * m)).le
      rw [← Real.exp_add, show m / 20000 + -(1 / 20000) * m = 0 by ring, Real.exp_zero] at this; exact this
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < m) 5)]
    have hpos' : (0 : ℝ) < 120 * (20000 : ℝ) ^ 5 := by positivity
    nlinarith [show (m / 20000) ^ 5 / 120 = m ^ 5 / (120 * (20000 : ℝ) ^ 5) by ring]
  have h6m : (6 * m + 1) ^ 5 ≤ (7 * m) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hsplit : Real.exp (-(1 / 10000) * m) = Real.exp (-(1 / 20000) * m) * Real.exp (-(1 / 20000) * m) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc (6 * m + 1) ^ 5 * Real.exp (-(1 / 20000) * m)
      ≤ (7 * m) ^ 5 * (120 * (20000 : ℝ) ^ 5 / m ^ 5) :=
        mul_le_mul h6m hexp (Real.exp_pos _).le (by positivity)
    _ = 120 * (140000 : ℝ) ^ 5 := by field_simp [ne_of_gt (by linarith : 0 < m)]; ring
    _ = 240 * (140000 : ℝ) ^ 5 / 2 := by ring

/-! ## Section 6: Finite Probabilistic Layout, Conditioning, and Extraction -/

private lemma exists_le_of_weighted_sum_le {α : Type*} [Fintype α]
    (w : α → ℝ) (f : α → ℝ) (B : ℝ)
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    (havg : ∑ a, w a * f a ≤ B) :
    ∃ a, f a ≤ B := by
  by_contra h
  push Not at h
  have hlt : ∑ a, w a * B < ∑ a, w a * f a := by
    apply Finset.sum_lt_sum
    · intro a _; exact mul_le_mul_of_nonneg_left (h a).le (hw_nn a)
    · by_contra hall; push Not at hall
      have hz : ∑ a, w a = 0 := Finset.sum_eq_zero fun a _ => by
        have h1 := hall a (mem_univ a)
        have h2 := hw_nn a
        by_contra hwne
        have hwp : 0 < w a := lt_of_le_of_ne h2 (Ne.symm hwne)
        linarith [mul_lt_mul_of_pos_left (h a) hwp]
      linarith
  rw [← Finset.sum_mul, hw_sum, one_mul] at hlt
  linarith

private lemma choose_ratio_le_pow {k n r : ℕ} (hk : k ≤ n) :
    (Nat.choose k r : ℝ) / (Nat.choose n r : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ r := by
  by_cases hrk : r ≤ k
  · induction r with
    | zero => simp
    | succ j ih =>
      have hj : j ≤ k := by omega
      have hjn : j < n := by omega
      have hcn_pos : (0 : ℝ) < Nat.choose n j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
      have hcn1_pos : (0 : ℝ) < Nat.choose n (j + 1) := by exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ n)
      have hstep_k : (Nat.choose k (j + 1) : ℝ) * (j + 1) = (Nat.choose k j : ℝ) * (k - j) := by
        have := Nat.choose_succ_right_eq k j
        have h1 : (k - j : ℝ) = ((k - j : ℕ) : ℝ) := (Nat.cast_sub (by omega : j ≤ k)).symm
        rw [h1]; exact_mod_cast this
      have hstep_n : (Nat.choose n (j + 1) : ℝ) * (j + 1) = (Nat.choose n j : ℝ) * (n - j) := by
        have := Nat.choose_succ_right_eq n j
        have h1 : (n - j : ℝ) = ((n - j : ℕ) : ℝ) := (Nat.cast_sub (by omega : j ≤ n)).symm
        rw [h1]; exact_mod_cast this
      have hnj_pos : (0 : ℝ) < (n : ℝ) - j := by
        have hjlt : (j : ℝ) < n := by exact_mod_cast hjn
        linarith
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : (Nat.choose k (j + 1) : ℝ) / Nat.choose n (j + 1) =
          ((Nat.choose k j : ℝ) / Nat.choose n j) * (((k : ℝ) - j) / ((n : ℝ) - j)) := by
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ne_of_gt hcn_pos, ne_of_gt hcn1_pos, ne_of_gt hnj_pos]
        have : (Nat.choose k (j + 1) : ℝ) * (Nat.choose n j : ℝ) * ((n : ℝ) - j) * (j + 1) =
            (Nat.choose k j : ℝ) * (Nat.choose n (j + 1) : ℝ) * ((k : ℝ) - j) * (j + 1) := by
          calc (Nat.choose k (j + 1) : ℝ) * Nat.choose n j * (n - j) * (j + 1)
              = ((Nat.choose k (j + 1) : ℝ) * (j + 1)) * (Nat.choose n j * (n - j)) := by ring
            _ = (Nat.choose k j * (k - j)) * (Nat.choose n (j + 1) * (j + 1)) := by rw [hstep_k, hstep_n]
            _ = Nat.choose k j * Nat.choose n (j + 1) * (k - j) * (j + 1) := by ring
        nlinarith [mul_right_cancel₀ hj1 this]
      have hle_kn : ((k : ℝ) - j) / ((n : ℝ) - j) ≤ (k : ℝ) / n := by
        rw [div_le_div_iff₀ hnj_pos hn_pos]
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rw [hfrac, pow_succ]
      exact mul_le_mul (ih hj) hle_kn (div_nonneg (by
        have hjle : (j : ℝ) ≤ k := by exact_mod_cast hj
        linarith) hnj_pos.le) (by positivity)
  · have : Nat.choose k r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; simp; positivity

private lemma omit_singletons_exp_le {n s : ℕ} (hsn : s ≤ n) (hn : 0 < n)
    (A : Finset (Fin n)) {t : ℝ} (ht : 1 ≤ t) :
    let Ω := (univ : Finset (Fin n)).powersetCard s
    (∑ S ∈ Ω, t ^ (S ∩ A).card) / (Ω.card : ℝ) ≤
      (1 + (t - 1) * ((A.card : ℝ) / n)) ^ s := by
  intro Ω
  have hΩ_card : Ω.card = Nat.choose n s := by simp [Ω, Finset.card_powersetCard]
  have hΩ_pos : (0 : ℝ) < Ω.card := by rw [hΩ_card]; exact_mod_cast Nat.choose_pos hsn
  have hswap : ∑ S ∈ Ω, t ^ (S ∩ A).card =
      ∑ r ∈ range (s + 1), (t - 1) ^ r * ∑ S ∈ Ω, (Nat.choose (S ∩ A).card r : ℝ) := by
    calc ∑ S ∈ Ω, t ^ (S ∩ A).card
        = ∑ S ∈ Ω, ∑ r ∈ range (s + 1), (t - 1) ^ r * (Nat.choose (S ∩ A).card r : ℝ) := by
          apply Finset.sum_congr rfl; intro S hS
          have hcard : (S ∩ A).card ≤ s := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := A))
            rw [(Finset.mem_powersetCard.mp hS).2] at this; exact this
          calc t ^ (S ∩ A).card = ((t - 1) + 1) ^ (S ∩ A).card := by ring_nf
            _ = ∑ r ∈ range ((S ∩ A).card + 1), (t - 1) ^ r * 1 ^ ((S ∩ A).card - r) * Nat.choose (S ∩ A).card r := by
                rw [add_pow]
            _ = ∑ r ∈ range (s + 1), (t - 1) ^ r * Nat.choose (S ∩ A).card r := by
                simp only [one_pow, mul_one]
                apply Finset.sum_subset (Finset.range_mono (by omega))
                intro r _ hr
                have : (S ∩ A).card < r := by simp [mem_range] at hr; omega
                simp [Nat.choose_eq_zero_of_lt this]
      _ = ∑ r ∈ range (s + 1), ∑ S ∈ Ω, (t - 1) ^ r * (Nat.choose (S ∩ A).card r : ℝ) := Finset.sum_comm
      _ = ∑ r ∈ range (s + 1), (t - 1) ^ r * ∑ S ∈ Ω, (Nat.choose (S ∩ A).card r : ℝ) := by
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
  have hcount : ∀ r ∈ range (s + 1),
      ∑ S ∈ Ω, (Nat.choose (S ∩ A).card r : ℝ) = (Nat.choose A.card r * Nat.choose (n - r) (s - r) : ℝ) := by
    intro r hr
    have hrs : r ≤ s := by simp [mem_range] at hr; omega
    have hnat : ∑ S ∈ Ω, Nat.choose (S ∩ A).card r = Nat.choose A.card r * Nat.choose (n - r) (s - r) := by
      calc ∑ S ∈ Ω, Nat.choose (S ∩ A).card r
          = ∑ S ∈ Ω, ((S ∩ A).powersetCard r).card := by
            apply Finset.sum_congr rfl; intro S _; rw [Finset.card_powersetCard]
        _ = ∑ S ∈ Ω, ∑ R ∈ A.powersetCard r, if R ⊆ S then 1 else 0 := by
            apply Finset.sum_congr rfl; intro S _
            rw [← Finset.card_filter]
            congr 1; ext R; simp [Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
        _ = ∑ R ∈ A.powersetCard r, (Ω.filter (fun S => R ⊆ S)).card := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro R _; rw [Finset.card_filter]
        _ = ∑ R ∈ A.powersetCard r, Nat.choose (n - r) (s - r) := by
            apply Finset.sum_congr rfl; intro R hR
            have hRc : R.card = r := (Finset.mem_powersetCard.mp hR).2
            have hbij : (Ω.filter (fun S => R ⊆ S)).card = ((univ \ R).powersetCard (s - r)).card := by
              refine Finset.card_bij (fun S _ => S \ R) ?_ ?_ ?_
              · intro S hS
                simp only [mem_filter, Ω, Finset.mem_powersetCard, mem_sdiff] at hS ⊢
                refine ⟨fun x hx => by simp only [mem_sdiff] at hx ⊢; exact ⟨mem_univ x, hx.2⟩, ?_⟩
                rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hRc]
              · intro S1 h1 S2 h2 heq
                simp only [mem_filter] at h1 h2
                rw [← Finset.sdiff_union_of_subset h1.2, ← Finset.sdiff_union_of_subset h2.2, heq]
              · intro T hT
                simp only [Finset.mem_powersetCard] at hT
                refine ⟨T ∪ R, ?_, ?_⟩
                · simp only [mem_filter, Ω, Finset.mem_powersetCard]
                  have hdisj : Disjoint T R := Finset.disjoint_left.mpr fun x hxT hxR =>
                    (mem_sdiff.mp (hT.1 hxT)).2 hxR
                  exact ⟨⟨subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hT.2, hRc]; omega⟩,
                    Finset.subset_union_right⟩
                · have hdisj : Disjoint T R := Finset.disjoint_left.mpr fun x hxT hxR =>
                    (mem_sdiff.mp (hT.1 hxT)).2 hxR
                  ext x; simp only [mem_sdiff, mem_union]
                  constructor
                  · rintro ⟨hxT | hxR, hxr⟩; exact hxT; exact absurd hxR hxr
                  · intro hxT; exact ⟨Or.inl hxT, fun hxr => Finset.disjoint_left.mp hdisj hxT hxr⟩
            rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hRc]
        _ = Nat.choose A.card r * Nat.choose (n - r) (s - r) := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    exact_mod_cast hnat
  rw [hswap, Finset.sum_div]
  have hrhs : (1 + (t - 1) * ((A.card : ℝ) / n)) ^ s =
      ∑ r ∈ range (s + 1), (t - 1) ^ r * ((Nat.choose s r : ℝ) * ((A.card : ℝ) / n) ^ r) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro r _; simp only [one_pow, mul_one, mul_pow]; ring
  rw [hrhs]
  apply Finset.sum_le_sum; intro r hr
  have hrs : r ≤ s := by simp [mem_range] at hr; omega
  rw [hcount r hr, hΩ_card, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) r)
  have hcmul : (Nat.choose n s * Nat.choose s r : ℝ) = (Nat.choose n r * Nat.choose (n - r) (s - r) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := n) hrs : n.choose s * s.choose r = n.choose r * (n - r).choose (s - r))
  have hcnr_pos : (0 : ℝ) < Nat.choose n r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have hcns_pos : (0 : ℝ) < Nat.choose n s := by exact_mod_cast Nat.choose_pos hsn
  have heq : (Nat.choose A.card r * Nat.choose (n - r) (s - r) : ℝ) / Nat.choose n s =
      (Nat.choose s r : ℝ) * ((Nat.choose A.card r : ℝ) / Nat.choose n r) := by
    field_simp [ne_of_gt hcns_pos, ne_of_gt hcnr_pos]
    linear_combination (Nat.choose A.card r : ℝ) * hcmul.symm
  rw [heq]
  exact mul_le_mul_of_nonneg_left (choose_ratio_le_pow (by simpa using Finset.card_le_univ A)) (Nat.cast_nonneg _)

private lemma binom_mode_ge {n K : ℕ} (hK : K ≤ n) (hn : 0 < n) :
    let z : ℝ := (K : ℝ) / n
    1 / ((n : ℝ) + 1) ≤ (Nat.choose n K : ℝ) * z ^ K * (1 - z) ^ (n - K) := by
  intro z
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let p : ℕ → ℝ := fun j => (Nat.choose n j : ℝ) * z ^ j * (1 - z) ^ (n - j)
  have hsum : ∑ j ∈ range (n + 1), p j = 1 := by
    have : ∑ j ∈ range (n + 1), p j = (z + (1 - z)) ^ n := by
      rw [add_pow]; apply Finset.sum_congr rfl; intro j _; simp only [p]; ring
    rw [this]; simp
  have hmax : ∀ j ∈ range (n + 1), p j ≤ p K := by
    intro j hj
    have hjn : j ≤ n := by simp [mem_range] at hj; omega
    rcases eq_or_ne K 0 with rfl | hK0
    · simp [p, z]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · simp [zero_pow hj0]
    rcases eq_or_ne K n with rfl | hKn
    · have hz1 : z = 1 := div_self (ne_of_gt hn_pos)
      simp [p, hz1]
      rcases eq_or_ne j K with rfl | hjn'
      · simp
      · simp [zero_pow (by omega : K - j ≠ 0)]
    have hz0 : 0 < z := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hK0) hn_pos
    have h1z0 : 0 < 1 - z := by
      have : (K : ℝ) < n := by exact_mod_cast lt_of_le_of_ne hK hKn
      simp only [z]; linarith [(div_lt_one hn_pos).mpr this]
    have hratio : ∀ i : ℕ, i < n →
        p (i + 1) * ((i + 1 : ℕ) : ℝ) * (1 - z) = p i * ((n - i : ℕ) : ℝ) * z := by
      intro i hi
      simp only [p]
      have hch : (Nat.choose n (i + 1) : ℝ) * (i + 1) = (Nat.choose n i : ℝ) * (n - i) := by
        have := Nat.choose_succ_right_eq n i
        have h1 : (n - i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub hi.le).symm
        rw [h1]; exact_mod_cast this
      have hpow1 : z ^ (i + 1) = z ^ i * z := pow_succ z i
      have hpow2 : (1 - z) ^ (n - i) = (1 - z) ^ (n - (i + 1)) * (1 - z) := by
        have : n - i = (n - (i + 1)) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow1, hpow2]
      calc (Nat.choose n (i + 1) : ℝ) * (z ^ i * z) * (1 - z) ^ (n - (i + 1)) * ((i + 1 : ℕ) : ℝ) * (1 - z)
          = ((Nat.choose n (i + 1) : ℝ) * (i + 1)) * (z ^ i * z * (1 - z) ^ (n - (i + 1)) * (1 - z)) := by push_cast; ring
        _ = (Nat.choose n i * (n - i)) * (z ^ i * z * (1 - z) ^ (n - (i + 1)) * (1 - z)) := by rw [hch]
        _ = Nat.choose n i * z ^ i * ((1 - z) ^ (n - (i + 1)) * (1 - z)) * ((n - i : ℕ) : ℝ) * z := by rw [Nat.cast_sub hi.le]; ring
    have hup : ∀ i : ℕ, i < K → p i ≤ p (i + 1) := by
      intro i hi
      have hr := hratio i (by omega)
      have hden_pos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - z) := mul_pos (by positivity) h1z0
      have hcmp : ((i + 1 : ℕ) : ℝ) * (1 - z) ≤ ((n - i : ℕ) : ℝ) * z := by
        have h1 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (by omega : i ≤ n)
        have h1' : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
        rw [h1]; simp only [z]
        rw [show ((i + 1 : ℕ) : ℝ) * (1 - (K : ℝ) / n) = (((i : ℝ) + 1) * ((n : ℝ) - K)) / n by push_cast; field_simp [ne_of_gt hn_pos],
            show ((n : ℝ) - i) * ((K : ℝ) / n) = (((n : ℝ) - i) * K) / n by field_simp [ne_of_gt hn_pos]]
        exact div_le_div_of_nonneg_right (by nlinarith [hn_pos]) hn_pos.le
      have hpi_nn : 0 ≤ p i := by simp only [p]; positivity
      have := mul_le_mul_of_nonneg_left hcmp hpi_nn
      have hpos_den : 0 < ((i + 1 : ℕ) : ℝ) * (1 - z) := hden_pos
      nlinarith [hr, this, hpos_den]
    have hdn : ∀ i : ℕ, K ≤ i → i < n → p (i + 1) ≤ p i := by
      intro i hKi hin
      have hr := hratio i hin
      have hden_pos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - z) := mul_pos (by positivity) h1z0
      have hcmp : ((n - i : ℕ) : ℝ) * z ≤ ((i + 1 : ℕ) : ℝ) * (1 - z) := by
        have h1 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hin.le
        have h1' : (K : ℝ) ≤ i := by exact_mod_cast hKi
        have h2' : (K : ℝ) ≤ n := by exact_mod_cast hK
        rw [h1]; simp only [z]
        rw [show ((n : ℝ) - i) * ((K : ℝ) / n) = (((n : ℝ) - i) * K) / n by field_simp [ne_of_gt hn_pos],
            show ((i + 1 : ℕ) : ℝ) * (1 - (K : ℝ) / n) = (((i : ℝ) + 1) * ((n : ℝ) - K)) / n by push_cast; field_simp [ne_of_gt hn_pos]]
        exact div_le_div_of_nonneg_right (by nlinarith [hn_pos]) hn_pos.le
      have hpi_nn : 0 ≤ p i := by simp only [p]; positivity
      have := mul_le_mul_of_nonneg_left hcmp hpi_nn
      have hpos_den : 0 < ((i + 1 : ℕ) : ℝ) * (1 - z) := hden_pos
      nlinarith [hr, this, hpos_den]
    rcases le_total j K with hjK | hKj
    · have hstep : ∀ d : ℕ, j + d ≤ K → p j ≤ p (j + d) := by
        intro d hd; induction d with
        | zero => simp
        | succ e ih => exact le_trans (ih (by omega)) (by simpa [Nat.add_assoc] using hup (j + e) (by omega))
      simpa [Nat.add_sub_of_le hjK] using hstep (K - j) (by omega)
    · have hstep : ∀ d : ℕ, K + d ≤ n → p (K + d) ≤ p K := by
        intro d hd; induction d with
        | zero => simp
        | succ e ih => exact le_trans (by simpa [Nat.add_assoc] using hdn (K + e) (by omega) (by omega)) (ih (by omega))
      simpa [Nat.add_sub_of_le hKj] using hstep (j - K) (by omega)
  have hbound : 1 ≤ ((n : ℝ) + 1) * p K := by
    calc (1 : ℝ) = ∑ j ∈ range (n + 1), p j := hsum.symm
      _ ≤ ∑ _j ∈ range (n + 1), p K := Finset.sum_le_sum hmax
      _ = ((n : ℝ) + 1) * p K := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  linarith

private lemma perm_avg_eq_powersetCard_avg {n : ℕ} (b : Fin n → Bool)
    (Φ : (Fin n → Bool) → ℝ) :
    let K := (univ.filter (fun i : Fin n => b i = true)).card
    let Ω := (univ : Finset (Fin n)).powersetCard K
    (∑ π : Equiv.Perm (Fin n), Φ (fun i => b (π i))) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ s ∈ Ω, Φ (fun i => decide (i ∈ s))) / (Ω.card : ℝ) := by
  intro K Ω
  let φ : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => univ.filter (fun i => b (π i) = true)
  have hmem : ∀ π : Equiv.Perm (Fin n), φ π ∈ Ω := by
    intro π; simp only [Ω, Finset.mem_powersetCard, subset_univ, true_and]
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi; simp only [φ, mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · intro i1 _ i2 _ h; exact π.injective h
    · intro j hj; exact ⟨π.symm j, by simp only [φ, mem_filter, mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩
  have hfib_eq : ∀ s1 ∈ Ω, ∀ s2 ∈ Ω,
      (univ.filter (fun π : Equiv.Perm (Fin n) => φ π = s1)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => φ π = s2)).card := by
    intro s1 hs1 s2 hs2
    have hc1 : s1.card = K := (Finset.mem_powersetCard.mp hs1).2
    have hc2 : s2.card = K := (Finset.mem_powersetCard.mp hs2).2
    have hcc : s1ᶜ.card = s2ᶜ.card := by simp [Finset.card_compl, hc1, hc2]
    let e1 : {x : Fin n // x ∈ s1} ≃ {x : Fin n // x ∈ s2} :=
      Fintype.equivOfCardEq (by simp [hc1, hc2])
    let e2 : {x : Fin n // x ∉ s1} ≃ {x : Fin n // x ∉ s2} :=
      Fintype.equivOfCardEq (by
        have : ∀ s : Finset (Fin n), Fintype.card {x : Fin n // x ∉ s} = sᶜ.card := fun s => by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [this, this, hcc])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ s1 then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
        invFun := fun y => if hy : y ∈ s2 then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ s1
          · simp [hx, (e1 ⟨x, hx⟩).2]
          · simp [hx, (e2 ⟨x, hx⟩).2]
        right_inv := fun y => by
          by_cases hy : y ∈ s2
          · simp [hy, (e1.symm ⟨y, hy⟩).2]
          · simp [hy, (e2.symm ⟨y, hy⟩).2] }
    have hσ_mem : ∀ x : Fin n, x ∈ s1 ↔ σ x ∈ s2 := fun x => by
      by_cases hx : x ∈ s1
      · simp [σ, hx, (e1 ⟨x, hx⟩).2]
      · simp [σ, hx, (e2 ⟨x, hx⟩).2]
    refine Finset.card_bij (fun π _ => σ.symm.trans π) ?_ ?_ ?_
    · intro π hπ; simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      ext i; simp only [φ, mem_filter, mem_univ, true_and, Equiv.trans_apply]
      have h1 : b (π (σ.symm i)) = true ↔ σ.symm i ∈ s1 := by
        have := Finset.ext_iff.mp hπ (σ.symm i); simpa [φ] using this
      exact (mem_filter.trans (and_iff_right (mem_univ i))).trans (h1.trans (by rw [hσ_mem, Equiv.apply_symm_apply]))
    · intro π1 _ π2 _ h; apply Equiv.ext; intro x
      have := congrArg (fun p : Equiv.Perm (Fin n) => p (σ x)) h
      simpa [Equiv.trans_apply] using this
    · intro π hπ; refine ⟨σ.trans π, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        ext i; simp only [φ, mem_filter, mem_univ, true_and, Equiv.trans_apply]
        have h1 : b (π (σ i)) = true ↔ σ i ∈ s2 := by
          have := Finset.ext_iff.mp hπ (σ i); simpa [φ] using this
        exact (mem_filter.trans (and_iff_right (mem_univ i))).trans (h1.trans (hσ_mem i).symm)
      · ext x; simp [Equiv.trans_apply]
  have hΩ_ne : Ω.Nonempty := by
    have : Ω.card = Nat.choose n K := by simp [Ω, Finset.card_powersetCard]
    exact Finset.card_pos.mp (by rw [this]; exact Nat.choose_pos (by simpa using Finset.card_le_univ (univ.filter (fun i : Fin n => b i = true))))
  obtain ⟨s0, hs0⟩ := hΩ_ne
  set M := (univ.filter (fun π : Equiv.Perm (Fin n) => φ π = s0)).card
  have hfib_sum : ∑ π : Equiv.Perm (Fin n), Φ (fun i => b (π i)) =
      (M : ℝ) * ∑ s ∈ Ω, Φ (fun i => decide (i ∈ s)) := by
    rw [Finset.mul_sum]
    calc ∑ π : Equiv.Perm (Fin n), Φ (fun i => b (π i))
        = ∑ s ∈ Ω, ∑ π ∈ univ.filter (fun π => φ π = s), Φ (fun i => b (π i)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmem π)]
      _ = ∑ s ∈ Ω, ∑ π ∈ univ.filter (fun π => φ π = s), Φ (fun i => decide (i ∈ s)) := by
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro π hπ
          have hps := (mem_filter.mp hπ).2
          congr 1; ext i; rw [← hps]; simp [φ]
      _ = ∑ s ∈ Ω, (M : ℝ) * Φ (fun i => decide (i ∈ s)) := by
          apply Finset.sum_congr rfl; intro s hs
          rw [Finset.sum_const, nsmul_eq_mul, hfib_eq s hs s0 hs0]
  have hcard_eq : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (M : ℝ) * (Ω.card : ℝ) := by
    have hnat : Fintype.card (Equiv.Perm (Fin n)) = Ω.card * M := by
      calc Fintype.card (Equiv.Perm (Fin n))
          = (univ : Finset (Equiv.Perm (Fin n))).card := rfl
        _ = ∑ s ∈ Ω, (univ.filter (fun π => φ π = s)).card := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (fun π _ => hmem π)]
            apply Finset.sum_congr rfl; intro s _; simp
        _ = ∑ _s ∈ Ω, M := Finset.sum_congr rfl fun s hs => hfib_eq s hs s0 hs0
        _ = Ω.card * M := by simp
    have h' : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (Ω.card : ℝ) * (M : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_ne : (M : ℝ) ≠ 0 := by
    intro hM0
    rw [hM0, zero_mul] at hcard_eq
    have : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    linarith
  rw [hfib_sum, hcard_eq, mul_div_mul_left _ _ hM_ne]

private lemma weight_sum_eq_pow {n : ℕ} (a b : ℝ) :
    ∑ f : Fin n → Bool, (∏ i : Fin n, if f i then a else b) = (a + b) ^ n := by
  have := (Fintype.prod_sum (fun (_ : Fin n) (x : Bool) => if x then a else b)).symm
  simpa [Fintype.sum_bool] using this

private lemma shuffle_tilt_le {n K : ℕ} (hK : K ≤ n) (hn : 0 < n)
    {V : ℝ} (hV : 0 < V)
    (Φ : (Fin n → Bool) → ℝ) (hΦ : ∀ f, 0 ≤ Φ f) :
    let z : ℝ := (K : ℝ) / n
    let Ω := (univ : Finset (Fin n)).powersetCard K
    (∑ s ∈ Ω, Φ (fun i => decide (i ∈ s))) / (Ω.card : ℝ) ≤
      ((n : ℝ) + 1) * V ^ (-(K : ℤ)) *
        ∑ f : Fin n → Bool, (∏ i : Fin n, if f i then V * z else 1 - z) * Φ f := by
  intro z Ω
  let wt : (Fin n → Bool) → ℝ := fun f => ∏ i : Fin n, if f i then V * z else 1 - z
  have hwt_nn : ∀ f, 0 ≤ wt f := fun f => Finset.prod_nonneg fun i _ => by
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hK)
    split_ifs <;> nlinarith
  have hwt_const : ∀ s ∈ Ω, wt (fun i => decide (i ∈ s)) = V ^ K * z ^ K * (1 - z) ^ (n - K) := by
    intro s hs
    have hsc : s.card = K := (Finset.mem_powersetCard.mp hs).2
    have hprod : wt (fun i => decide (i ∈ s)) = (∏ _i ∈ s, (V * z)) * (∏ _i ∈ sᶜ, (1 - z)) := by
      simp only [wt, decide_eq_true_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n => i ∈ s)]
      congr 1
      · apply Finset.prod_congr (by ext i; simp) (fun i hi => by simp [hi])
      · apply Finset.prod_congr (by ext i; simp) (fun i hi => by simp [mem_compl.mp hi])
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin, hsc, mul_pow]
  have hΩ_card : Ω.card = Nat.choose n K := by simp [Ω, Finset.card_powersetCard]
  have hmode := binom_mode_ge hK hn
  have hsum_le : (∑ s ∈ Ω, wt (fun i => decide (i ∈ s)) * Φ (fun i => decide (i ∈ s))) ≤
      ∑ f : Fin n → Bool, wt f * Φ f := by
    have hinj : ∀ s1 ∈ Ω, ∀ s2 ∈ Ω, (fun i => decide (i ∈ s1)) = (fun i => decide (i ∈ s2)) → s1 = s2 := by
      intro s1 _ s2 _ h; ext i; simpa using congrFun h i
    calc ∑ s ∈ Ω, wt (fun i => decide (i ∈ s)) * Φ (fun i => decide (i ∈ s))
        = ∑ f ∈ Ω.image (fun s i => decide (i ∈ s)), wt f * Φ f :=
          (Finset.sum_image (f := fun f => wt f * Φ f) hinj).symm
      _ ≤ ∑ f : Fin n → Bool, wt f * Φ f :=
          Finset.sum_le_univ_sum_of_nonneg (fun f => mul_nonneg (hwt_nn f) (hΦ f))
  have hlhs : (∑ s ∈ Ω, wt (fun i => decide (i ∈ s)) * Φ (fun i => decide (i ∈ s))) =
      (V ^ K * z ^ K * (1 - z) ^ (n - K)) * ∑ s ∈ Ω, Φ (fun i => decide (i ∈ s)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs; rw [hwt_const s hs]
  rw [hlhs] at hsum_le
  have hden_pos : (0 : ℝ) < (Nat.choose n K : ℝ) * z ^ K * (1 - z) ^ (n - K) :=
    lt_of_lt_of_le (by positivity) hmode
  have hcz_pos : (0 : ℝ) < z ^ K * (1 - z) ^ (n - K) := by
    by_contra h; push Not at h
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hK)
    have : z ^ K * (1 - z) ^ (n - K) = 0 := le_antisymm h (mul_nonneg (pow_nonneg hz0 _) (pow_nonneg (by linarith) _))
    rw [mul_assoc, this] at hden_pos; simp at hden_pos
  have hΩ_pos : (0 : ℝ) < Ω.card := by rw [hΩ_card]; exact_mod_cast Nat.choose_pos hK
  have hstep1 : (∑ s ∈ Ω, Φ (fun i => decide (i ∈ s))) / (Ω.card : ℝ) ≤
      (∑ f : Fin n → Bool, wt f * Φ f) / (V ^ K * ((Nat.choose n K : ℝ) * z ^ K * (1 - z) ^ (n - K))) := by
    rw [hΩ_card, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hK) (mul_pos (pow_pos hV K) hden_pos)]
    linarith [mul_le_mul_of_nonneg_right hsum_le (by exact_mod_cast (Nat.choose_pos hK).le : (0 : ℝ) ≤ Nat.choose n K)]
  have hstep2 : (∑ f : Fin n → Bool, wt f * Φ f) / (V ^ K * ((Nat.choose n K : ℝ) * z ^ K * (1 - z) ^ (n - K))) ≤
      (∑ f : Fin n → Bool, wt f * Φ f) / (V ^ K * (1 / ((n : ℝ) + 1))) :=
    div_le_div_of_nonneg_left (Finset.sum_nonneg fun f _ => mul_nonneg (hwt_nn f) (hΦ f))
      (mul_pos (pow_pos hV K) (by positivity))
      (mul_le_mul_of_nonneg_left hmode (pow_pos hV K).le)
  have hstep3 : (∑ f : Fin n → Bool, wt f * Φ f) / (V ^ K * (1 / ((n : ℝ) + 1))) =
      ((n : ℝ) + 1) * V ^ (-(K : ℤ)) * ∑ f : Fin n → Bool, wt f * Φ f := by
    rw [zpow_neg, zpow_natCast]; field_simp [ne_of_gt (pow_pos hV K), ne_of_gt (by positivity : (0 : ℝ) < n + 1)]
  rw [← hstep3]; exact le_trans hstep1 hstep2

private lemma shuffle_tilt2_le {nA KA nB KB : ℕ}
    (hKA : KA ≤ nA) (hnA : 0 < nA) (hKB : KB ≤ nB) (hnB : 0 < nB)
    {V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    (Φ : (Fin nA → Bool) → (Fin nB → Bool) → ℝ) (hΦ : ∀ f g, 0 ≤ Φ f g) :
    let u : ℝ := (KA : ℝ) / nA
    let v : ℝ := (KB : ℝ) / nB
    let ΩA := (univ : Finset (Fin nA)).powersetCard KA
    let ΩB := (univ : Finset (Fin nB)).powersetCard KB
    (∑ sA ∈ ΩA, ∑ sB ∈ ΩB, Φ (fun i => decide (i ∈ sA)) (fun j => decide (j ∈ sB))) /
      ((ΩA.card : ℝ) * (ΩB.card : ℝ)) ≤
      ((nA : ℝ) + 1) * ((nB : ℝ) + 1) * V ^ (-(KA : ℤ)) * W ^ (-(KB : ℤ)) *
        ∑ f : Fin nA → Bool, ∑ g : Fin nB → Bool,
          (∏ i : Fin nA, if f i then V * u else 1 - u) *
          (∏ j : Fin nB, if g j then W * v else 1 - v) * Φ f g := by
  intro u v ΩA ΩB
  let wtA : (Fin nA → Bool) → ℝ := fun f => ∏ i, if f i then V * u else 1 - u
  let wtB : (Fin nB → Bool) → ℝ := fun g => ∏ j, if g j then W * v else 1 - v
  let Ψ : (Fin nA → Bool) → ℝ := fun f => (∑ sB ∈ ΩB, Φ f (fun j => decide (j ∈ sB))) / (ΩB.card : ℝ)
  have h1 : (∑ sA ∈ ΩA, Ψ (fun i => decide (i ∈ sA))) / (ΩA.card : ℝ) ≤
      ((nA : ℝ) + 1) * V ^ (-(KA : ℤ)) * ∑ f : Fin nA → Bool, wtA f * Ψ f :=
    shuffle_tilt_le hKA hnA hV Ψ (fun f => div_nonneg (Finset.sum_nonneg fun sB _ => hΦ f _) (Nat.cast_nonneg _))
  have h2 : ∀ f : Fin nA → Bool,
      (∑ sB ∈ ΩB, Φ f (fun j => decide (j ∈ sB))) / (ΩB.card : ℝ) ≤
        ((nB : ℝ) + 1) * W ^ (-(KB : ℤ)) * ∑ g : Fin nB → Bool, wtB g * Φ f g :=
    fun f => shuffle_tilt_le hKB hnB hW (Φ f) (fun g => hΦ f g)
  have hwtA_nn : ∀ f, 0 ≤ wtA f := fun f => Finset.prod_nonneg fun i _ => by
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one (by exact_mod_cast hnA)).mpr (by exact_mod_cast hKA)
    split_ifs <;> nlinarith
  have hlhs : (∑ sA ∈ ΩA, ∑ sB ∈ ΩB, Φ (fun i => decide (i ∈ sA)) (fun j => decide (j ∈ sB))) /
      ((ΩA.card : ℝ) * (ΩB.card : ℝ)) =
      (∑ sA ∈ ΩA, (∑ sB ∈ ΩB, Φ (fun i => decide (i ∈ sA)) (fun j => decide (j ∈ sB))) / (ΩB.card : ℝ)) / (ΩA.card : ℝ) := by
    rw [mul_comm (ΩA.card : ℝ), ← div_div, Finset.sum_div]
  rw [hlhs]
  calc _ ≤ ((nA : ℝ) + 1) * V ^ (-(KA : ℤ)) *
          ∑ f : Fin nA → Bool, wtA f * ((∑ sB ∈ ΩB, Φ f (fun j => decide (j ∈ sB))) / (ΩB.card : ℝ)) := h1
    _ ≤ ((nA : ℝ) + 1) * V ^ (-(KA : ℤ)) *
          ∑ f : Fin nA → Bool, wtA f * (((nB : ℝ) + 1) * W ^ (-(KB : ℤ)) * ∑ g : Fin nB → Bool, wtB g * Φ f g) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h2 f) (hwtA_nn f)
    _ = ((nA : ℝ) + 1) * ((nB : ℝ) + 1) * V ^ (-(KA : ℤ)) * W ^ (-(KB : ℤ)) *
          ∑ f : Fin nA → Bool, ∑ g : Fin nB → Bool, wtA f * wtB g * Φ f g := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro f _
        apply Finset.sum_congr rfl; intro g _; ring

private lemma pair_sum_eq_P_R {ℓ : ℕ} {V W u v : ℝ} :
    let qRow : Bool → Bool → ℝ := fun a b => if (a != b) then qC else 1
    ∑ f : Fin (8000 * ℓ) → Bool, ∑ g : Fin (12000 * ℓ) → Bool,
      (∏ i : Fin (8000 * ℓ), if f i then V * u else 1 - u) *
      (∏ j : Fin (12000 * ℓ), if g j then W * v else 1 - v) *
      ((∏ i : Fin (8000 * ℓ), qRow (f i) (g ⟨i.val, by omega⟩)) *
       (∏ j : Fin (2000 * ℓ), qRow (g ⟨8000 * ℓ + 2 * j.val, by omega⟩) (g ⟨8000 * ℓ + 2 * j.val + 1, by omega⟩))) =
      (P_fn V W u v) ^ (8000 * ℓ) * (R_fn W v) ^ (2000 * ℓ) := by
  intro qRow
  let eB : Fin (8000 * ℓ) ⊕ (Fin (2000 * ℓ) × Fin 2) ≃ Fin (12000 * ℓ) :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (j, r) => ⟨8000 * ℓ + 2 * j.val + r.val, by omega⟩
      invFun := fun k => if hk : k.val < 8000 * ℓ then Sum.inl ⟨k.val, hk⟩
        else Sum.inr (⟨(k.val - 8000 * ℓ) / 2, by omega⟩, ⟨(k.val - 8000 * ℓ) % 2, by omega⟩)
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr p => obtain ⟨j, r⟩ := p; simp only [show ¬ (8000 * ℓ + 2 * j.val + r.val < 8000 * ℓ) by omega, ↓reduceDIte]; congr 1; apply Prod.ext <;> (ext; simp; omega)
      right_inv := fun k => by
        by_cases hk : k.val < 8000 * ℓ
        · simp [hk]
        · ext; simp [hk]; omega }
  let eSplit : (Fin (8000 * ℓ) → Bool) × (Fin (12000 * ℓ) → Bool) ≃
      (Fin (8000 * ℓ) → Bool × Bool) × (Fin (2000 * ℓ) → Bool × Bool) :=
    { toFun := fun (f, g) =>
        (fun i => (f i, g (eB (Sum.inl i))),
         fun j => (g (eB (Sum.inr (j, 0))), g (eB (Sum.inr (j, 1)))))
      invFun := fun (ab, bb) =>
        (fun i => (ab i).1,
         fun k => match eB.symm k with
           | Sum.inl i => (ab i).2
           | Sum.inr (j, ⟨0, _⟩) => (bb j).1
           | Sum.inr (j, ⟨1, _⟩) => (bb j).2)
      left_inv := fun (f, g) => by
        ext k
        · rfl
        · cases h : eB.symm k with
          | inl i =>
            have hk : k = eB (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
            simp [hk]
          | inr p =>
            obtain ⟨j, ⟨r, hr⟩⟩ := p
            have hk : k = eB (Sum.inr (j, ⟨r, hr⟩)) := by rw [← h, Equiv.apply_symm_apply]
            interval_cases r <;> simp [hk]
      right_inv := fun (ab, bb) => by
        apply Prod.ext
        · funext i; dsimp; rw [eB.symm_apply_apply]
        · funext j; apply Prod.ext <;> (dsimp; rw [eB.symm_apply_apply]) }
  let termAB : Bool × Bool → ℝ := fun p =>
    (if p.1 then V * u else 1 - u) * (if p.2 then W * v else 1 - v) * qRow p.1 p.2
  let termBB : Bool × Bool → ℝ := fun p =>
    (if p.1 then W * v else 1 - v) * (if p.2 then W * v else 1 - v) * qRow p.1 p.2
  have hsumAB : ∑ p : Bool × Bool, termAB p = P_fn V W u v := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, termAB, qRow, P_fn, bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, Bool.true_eq_false, ↓reduceIte]; ring
  have hsumBB : ∑ p : Bool × Bool, termBB p = R_fn W v := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, termBB, qRow, R_fn, bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, Bool.true_eq_false, ↓reduceIte]; ring
  rw [← Fintype.sum_prod_type']
  have hre : ∀ (fg : (Fin (8000 * ℓ) → Bool) × (Fin (12000 * ℓ) → Bool)),
      (∏ i : Fin (8000 * ℓ), if fg.1 i then V * u else 1 - u) *
      (∏ j : Fin (12000 * ℓ), if fg.2 j then W * v else 1 - v) *
      ((∏ i : Fin (8000 * ℓ), qRow (fg.1 i) (fg.2 ⟨i.val, by omega⟩)) *
       (∏ j : Fin (2000 * ℓ), qRow (fg.2 ⟨8000 * ℓ + 2 * j.val, by omega⟩) (fg.2 ⟨8000 * ℓ + 2 * j.val + 1, by omega⟩))) =
      (∏ i : Fin (8000 * ℓ), termAB ((eSplit fg).1 i)) *
      (∏ j : Fin (2000 * ℓ), termBB ((eSplit fg).2 j)) := by
    intro (f, g)
    have hprodB : ∏ k : Fin (12000 * ℓ), (if g k then W * v else 1 - v) =
        (∏ i : Fin (8000 * ℓ), if g (eB (Sum.inl i)) then W * v else 1 - v) *
        (∏ j : Fin (2000 * ℓ), (if g (eB (Sum.inr (j, 0))) then W * v else 1 - v) *
          (if g (eB (Sum.inr (j, 1))) then W * v else 1 - v)) := by
      rw [← Equiv.prod_comp eB, Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1; apply Finset.prod_congr rfl; intro j _; simp [Fin.prod_univ_two]
    have h0eq : ∀ j : Fin (2000 * ℓ), eB (Sum.inr (j, (0 : Fin 2))) = ⟨8000 * ℓ + 2 * j.val, by omega⟩ := fun j => by
      ext; simp [eB]
    have h1eq : ∀ j : Fin (2000 * ℓ), eB (Sum.inr (j, (1 : Fin 2))) = ⟨8000 * ℓ + 2 * j.val + 1, by omega⟩ := fun j => by
      ext; simp [eB]
    rw [hprodB]
    simp only [eSplit, Equiv.coe_fn_mk, termAB, termBB, Finset.prod_mul_distrib, h0eq, h1eq]
    have hlin_eq : ∀ i : Fin (8000 * ℓ), eB (Sum.inl i) = ⟨i.val, by omega⟩ := fun i => by ext; simp [eB]
    simp_rw [hlin_eq]
    ring
  rw [Fintype.sum_equiv eSplit _ (fun y => (∏ i : Fin (8000 * ℓ), termAB (y.1 i)) * ∏ j : Fin (2000 * ℓ), termBB (y.2 j)) hre, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum, ← Fintype.prod_sum]
  simp [hsumAB, hsumBB]

private lemma seven_sum_eq_S {ℓ : ℕ} {U0 w : ℝ} :
    let wt : Bool → ℝ := fun b => if b then U0 * w else 1 - w
    ∑ f : Fin (8400 * ℓ) → Bool,
      (∏ i : Fin (8400 * ℓ), wt (f i)) *
      (∏ j : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 => f ⟨7 * j.val + r.val, by omega⟩ = true)).card = 1 then qC else 1) =
      (S_fn U0 w) ^ (1200 * ℓ) := by
  intro wt
  let e7 : Fin (1200 * ℓ) × Fin 7 ≃ Fin (8400 * ℓ) :=
    { toFun := fun (j, r) => ⟨7 * j.val + r.val, by omega⟩
      invFun := fun k => (⟨k.val / 7, by omega⟩, ⟨k.val % 7, by omega⟩)
      left_inv := fun (j, r) => by ext <;> simp <;> omega
      right_inv := fun k => by ext; simp; omega }
  let eF : (Fin (8400 * ℓ) → Bool) ≃ (Fin (1200 * ℓ) → Fin 7 → Bool) :=
    { toFun := fun f j r => f (e7 (j, r))
      invFun := fun g k => g (e7.symm k).1 (e7.symm k).2
      left_inv := fun f => by ext k; simp
      right_inv := fun g => by ext j r; simp }
  let term7 : (Fin 7 → Bool) → ℝ := fun b =>
    (∏ r : Fin 7, wt (b r)) * (if (univ.filter (fun r : Fin 7 => b r = true)).card = 1 then qC else 1)
  have hsum7 : ∑ b : Fin 7 → Bool, term7 b = S_fn U0 w := by
    have hsplit : ∀ b : Fin 7 → Bool,
        term7 b = (∏ r : Fin 7, wt (b r)) -
          (1 - qC) * (if (univ.filter (fun r : Fin 7 => b r = true)).card = 1 then ∏ r : Fin 7, wt (b r) else 0) := by
      intro b; simp only [term7]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htot : ∑ b : Fin 7 → Bool, ∏ r : Fin 7, wt (b r) = (h_fn U0 w) ^ 7 := by
      rw [← Fintype.prod_sum]
      simp [Fintype.sum_bool, wt, h_fn]; ring
    have h1s : ∑ b : Fin 7 → Bool,
        (if (univ.filter (fun r : Fin 7 => b r = true)).card = 1 then ∏ r : Fin 7, wt (b r) else 0) =
        7 * U0 * w * (1 - w) ^ 6 := by
      rw [← Finset.sum_filter]
      have hbij : ∑ b ∈ univ.filter (fun b : Fin 7 → Bool => (univ.filter (fun r : Fin 7 => b r = true)).card = 1),
          ∏ r : Fin 7, wt (b r) = ∑ r0 : Fin 7, ∏ r : Fin 7, wt (decide (r = r0)) := by
        refine (Finset.sum_bij (fun r0 _ => fun r : Fin 7 => decide (r = r0)) ?_ ?_ ?_ ?_).symm
        · intro r0 _; simp only [mem_filter, mem_univ, true_and]
          have : univ.filter (fun r : Fin 7 => decide (r = r0) = true) = {r0} := by ext r; simp
          rw [this, Finset.card_singleton]
        · intro r1 _ r2 _ h
          have := congrFun h r1; simp at this; exact this
        · intro b hb
          simp only [mem_filter, mem_univ, true_and] at hb
          obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hb
          refine ⟨r0, mem_univ r0, ?_⟩
          funext r; have hiff : b r = true ↔ r = r0 := by
            have := Finset.ext_iff.mp hr0 r; simpa using this
          cases hbr : b r <;> simp_all
        · intro _ _; rfl
      rw [hbij]
      have heach : ∀ r0 : Fin 7, ∏ r : Fin 7, wt (decide (r = r0)) = U0 * w * (1 - w) ^ 6 := by
        intro r0
        rw [← Finset.prod_filter_mul_prod_filter_not univ (fun r : Fin 7 => r = r0)]
        have hf1 : univ.filter (fun r : Fin 7 => r = r0) = {r0} := by ext r; simp
        have hf2 : (univ.filter (fun r : Fin 7 => ¬ r = r0)).card = 6 := by
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun r => r = r0)
          rw [hf1] at this; simp at this; omega
        rw [hf1, Finset.prod_singleton]
        have hp2 : ∏ r ∈ univ.filter (fun r : Fin 7 => ¬ r = r0), wt (decide (r = r0)) = (1 - w) ^ 6 := by
          calc _ = ∏ _r ∈ univ.filter (fun r : Fin 7 => ¬ r = r0), (1 - w) :=
                Finset.prod_congr rfl fun r hr => by simp [(mem_filter.mp hr).2, wt]
            _ = (1 - w) ^ 6 := by rw [Finset.prod_const, hf2]
        rw [hp2]; simp [wt]
      simp_rw [heach]; simp; ring
    rw [htot, h1s]; unfold S_fn; ring
  have hre : ∀ f : Fin (8400 * ℓ) → Bool,
      (∏ i : Fin (8400 * ℓ), wt (f i)) *
      (∏ j : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 => f ⟨7 * j.val + r.val, by omega⟩ = true)).card = 1 then qC else 1) =
      ∏ j : Fin (1200 * ℓ), term7 (eF f j) := by
    intro f
    rw [← Equiv.prod_comp e7, Fintype.prod_prod_type]
    simp only [term7, eF, e7, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  rw [Fintype.sum_equiv eF _ (fun y => ∏ j : Fin (1200 * ℓ), term7 (y j)) hre, ← Fintype.prod_sum]
  simp [hsum7]

private abbrev FaceSample (m : ℕ) := (k : Fin 1992) × (Fin (k.val + 9) → Fin m)

private noncomputable def faceWt (m : ℕ) (s : FaceSample m) : ℝ :=
  pTail (s.1.val + 9) / (m : ℝ) ^ (s.1.val + 9)

private lemma faceWt_nonneg (m : ℕ) (s : FaceSample m) : 0 ≤ faceWt m s :=
  div_nonneg (pTail_nonneg _) (by positivity)

private lemma faceWt_sum_eq_one {m : ℕ} (hm : 0 < m) :
    ∑ s : FaceSample m, faceWt m s = 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Fintype.sum_sigma]
  have hinner : ∀ k : Fin 1992, ∑ _f : Fin (k.val + 9) → Fin m, pTail (k.val + 9) / (m : ℝ) ^ (k.val + 9) = pTail (k.val + 9) := by
    intro k; simp [Fintype.card_fun, Fintype.card_fin]
    field_simp [ne_of_gt (pow_pos hm_pos (k.val + 9))]
  simp_rw [faceWt, hinner]
  have hbij : ∑ k : Fin 1992, pTail (k.val + 9) = ∑ j ∈ Icc (9 : ℕ) 2000, pTail j := by
    refine Finset.sum_bij (fun k _ => k.val + 9) ?_ ?_ ?_ ?_
    · intro k _; rw [mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro j hj; rw [mem_Icc] at hj; exact ⟨⟨j - 9, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hbij, sum_pTail_eq_one]

private lemma face_row_avg_eq {m : ℕ} (hm : 0 < m) (y : Fin m → Bool) :
    let x : ℝ := ((univ.filter (fun j : Fin m => y j = true)).card : ℝ) / m
    ∑ s : FaceSample m, faceWt m s *
      (if (List.ofFn s.2).countP (fun j => y j) = 1 then 1 - cC else 1) =
      1 - cC * tailHit x := by
  intro x
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  set K := (univ.filter (fun j : Fin m => y j = true)).card
  have hKm : K ≤ m := by simpa using Finset.card_le_univ (univ.filter (fun j : Fin m => y j = true))
  have hcount_eq : ∀ {d : ℕ} (f : Fin d → Fin m),
      (List.ofFn f).countP (fun j => y j) = (univ.filter (fun r : Fin d => y (f r) = true)).card := by
    intro d f
    rw [List.countP_eq_length_filter]
    induction d with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.filter_cons]
      have hcard_split : (univ.filter (fun r : Fin (n + 1) => y (f r) = true)).card =
          (if y (f 0) = true then 1 else 0) + (univ.filter (fun r : Fin n => y (f r.succ) = true)).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        have hmap : (Finset.map ⟨Fin.succ, Fin.succ_injective n⟩ univ).filter (fun r => y (f r) = true) =
            (univ.filter (fun r : Fin n => y (f r.succ) = true)).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext r; cases r using Fin.cases <;> simp
        split_ifs with h0
        · rw [Finset.card_cons, hmap, Finset.card_map]; omega
        · rw [hmap, Finset.card_map]; simp
      split_ifs with h0
      · simp [List.length_cons, ih (fun r => f r.succ), hcard_split, h0, add_comm]
      · simp [ih (fun r => f r.succ), hcard_split, h0]
  have hinner : ∀ k : Fin 1992,
      ∑ f : Fin (k.val + 9) → Fin m, (if (univ.filter (fun r => y (f r) = true)).card = 1 then (1 : ℝ) - cC else 1) =
        (m : ℝ) ^ (k.val + 9) * (1 - cC * A_fn (k.val + 9) x) := by
    intro k
    set d := k.val + 9
    have hrewrite : ∀ f : Fin d → Fin m,
        (if (univ.filter (fun r => y (f r) = true)).card = 1 then (1 : ℝ) - cC else 1) =
          1 - cC * (if (univ.filter (fun r => y (f r) = true)).card = 1 then 1 else 0) := by
      intro f; split_ifs <;> ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htot : ∑ _f : Fin d → Fin m, (1 : ℝ) = (m : ℝ) ^ d := by simp [Fintype.card_fun, Fintype.card_fin]
    have hhit : ∑ f : Fin d → Fin m, (if (univ.filter (fun r => y (f r) = true)).card = 1 then (1 : ℝ) else 0) =
        (m : ℝ) ^ d * A_fn d x := by
      have hcard_nat : (univ.filter (fun f : Fin d → Fin m => (univ.filter (fun r => y (f r) = true)).card = 1)).card =
          d * K * (m - K) ^ (d - 1) := by
        let T := univ.filter (fun j : Fin m => y j = true)
        let F := univ.filter (fun j : Fin m => y j = false)
        have hFc : F.card = m - K := by
          have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (p := fun j => y j = true)
          have hFeq : F = univ.filter (fun j => ¬ y j = true) := by ext j; simp [F]
          rw [hFeq]; simp only [card_univ, Fintype.card_fin] at this; omega
        have hpart : (univ.filter (fun f : Fin d → Fin m => (univ.filter (fun r => y (f r) = true)).card = 1)).card =
            ∑ r0 : Fin d, (univ.filter (fun f : Fin d → Fin m => univ.filter (fun r => y (f r) = true) = {r0})).card := by
          have heq_set : univ.filter (fun f : Fin d → Fin m => (univ.filter (fun r => y (f r) = true)).card = 1) =
              univ.biUnion (fun r0 : Fin d => univ.filter (fun f : Fin d → Fin m => univ.filter (fun r => y (f r) = true) = {r0})) := by
            ext f; simp only [mem_filter, mem_univ, true_and, mem_biUnion, Finset.card_eq_one]
          rw [heq_set, Finset.card_biUnion]
          intro r1 _ r2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f h1 h2
          simp only [mem_filter, mem_univ, true_and] at h1 h2
          exact hne (Finset.singleton_injective (by rw [← h1, h2]))
        rw [hpart]
        have heach : ∀ r0 : Fin d,
            (univ.filter (fun f : Fin d → Fin m => univ.filter (fun r => y (f r) = true) = {r0})).card =
              K * (m - K) ^ (d - 1) := by
          intro r0
          have hbij : Fintype.card ({j : Fin m // j ∈ T} × ({r : Fin d // r ≠ r0} → {j : Fin m // j ∈ F})) =
              Fintype.card {f : Fin d → Fin m // univ.filter (fun r => y (f r) = true) = {r0}} := by
            refine Fintype.card_of_bijective (f := fun (p : {j // j ∈ T} × ({r : Fin d // r ≠ r0} → {j // j ∈ F})) =>
              (⟨fun r => if hr : r = r0 then p.1.1 else (p.2 ⟨r, hr⟩).1, by
                ext r; simp only [mem_singleton, mem_filter, mem_univ, true_and]
                by_cases hr : r = r0
                · simp [hr, (mem_filter.mp p.1.2).2]
                · simp [hr, (mem_filter.mp (p.2 ⟨r, hr⟩).2).2]⟩ :
                {f : Fin d → Fin m // univ.filter (fun r => y (f r) = true) = {r0}})) ?_
            constructor
            · rintro ⟨⟨j1, hj1⟩, g1⟩ ⟨⟨j2, hj2⟩, g2⟩ heq
              have hfun : ∀ r, (if hr : r = r0 then j1 else (g1 ⟨r, hr⟩).1) = (if hr : r = r0 then j2 else (g2 ⟨r, hr⟩).1) :=
                fun r => congrFun (congrArg Subtype.val heq) r
              have hj : j1 = j2 := by simpa using hfun r0
              subst hj; congr 1; funext ⟨r, hr⟩; exact Subtype.ext (by simpa [hr] using hfun r)
            · rintro ⟨f, hf⟩
              have hf0 : y (f r0) = true := by
                have := Finset.ext_iff.mp hf r0; simpa using this
              have hfr : ∀ r, r ≠ r0 → y (f r) = false := by
                intro r hr; have := Finset.ext_iff.mp hf r
                simpa [hr] using this
              refine ⟨(⟨f r0, by simp [T, hf0]⟩, fun ⟨r, hr⟩ => ⟨f r, by simp [F, hfr r hr]⟩), ?_⟩
              ext r; by_cases hr : r = r0 <;> simp [hr]
          rw [← Fintype.card_coe,
              Fintype.card_congr (Equiv.subtypeEquivRight (q := fun f : Fin d → Fin m => univ.filter (fun r => y (f r) = true) = {r0}) (fun f => by simp)),
              ← hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hFc,
              Fintype.card_subtype_compl, Fintype.card_fin,
              show Fintype.card {x : Fin d // x = r0} = 1 from Fintype.card_unique]
        simp_rw [heach]; simp [mul_assoc]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_nat]
      unfold A_fn; simp only [x]
      have h1x : 1 - (K : ℝ) / m = ((m - K : ℕ) : ℝ) / m := by
        rw [Nat.cast_sub hKm]; field_simp [ne_of_gt hm_pos]
      rw [h1x, div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hm_pow : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        calc (m : ℝ) ^ d = (m : ℝ) ^ ((d - 1) + 1) := congrArg ((m : ℝ) ^ ·) hd_eq
          _ = (m : ℝ) * (m : ℝ) ^ (d - 1) := by rw [pow_succ]; ring
      rw [hm_pow]; field_simp [ne_of_gt hm_pos, ne_of_gt (pow_pos hm_pos (d - 1))]; ring
    rw [htot, hhit]; ring
  rw [Fintype.sum_sigma]
  simp_rw [faceWt, hcount_eq, ← Finset.mul_sum, hinner]
  have hsimp : ∀ k : Fin 1992, pTail (k.val + 9) / (m : ℝ) ^ (k.val + 9) * ((m : ℝ) ^ (k.val + 9) * (1 - cC * A_fn (k.val + 9) x)) =
      pTail (k.val + 9) - cC * (pTail (k.val + 9) * A_fn (k.val + 9) x) := by
    intro k; field_simp [ne_of_gt (pow_pos hm_pos (k.val + 9))]
  simp_rw [hsimp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbij1 : ∑ k : Fin 1992, pTail (k.val + 9) = ∑ j ∈ Icc (9 : ℕ) 2000, pTail j := by
    refine Finset.sum_bij (fun k _ => k.val + 9) ?_ ?_ ?_ ?_
    · intro k _; rw [mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro j hj; rw [mem_Icc] at hj; exact ⟨⟨j - 9, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  have hbij2 : ∑ k : Fin 1992, pTail (k.val + 9) * A_fn (k.val + 9) x = tailHit x := by
    unfold tailHit
    refine Finset.sum_bij (fun k _ => k.val + 9) ?_ ?_ ?_ ?_
    · intro k _; rw [mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro j hj; rw [mem_Icc] at hj; exact ⟨⟨j - 9, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hbij1, hbij2, sum_pTail_eq_one]

/-! ### Main Theorem -/

set_option maxHeartbeats 1200000 in
theorem exists_good_mask_layout :
    ∃ (ε : ℝ) (C_Z : ℝ), 0 < ε ∧ 0 < C_Z ∧
    ∀ ℓ : ℕ, 1 ≤ ℓ →
      let m := 2000 * ℓ
      let a := ℓ
      let U := 1998 * ℓ
      ∃ (pauliRows : Fin (6 * U) → List (Fin m))
        (faceRows : Fin (8 * U) → List (Fin m)),
        (∀ i, (pauliRows i).length ≤ 7) ∧
        (∀ i, (faceRows i).length ≤ 2000) ∧
        (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool =>
              a ≤ (Finset.univ.filter (fun j => y j = true)).card),
          (19 / 25 : ℝ) ^ (Finset.univ.filter (fun i : Fin (6 * U) =>
              (pauliRows i).countP (fun j => y j) = 1)).card *
          (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun i : Fin (8 * U) =>
              (faceRows i).countP (fun j => y j) = 1)).card)
        ≤ C_Z * Real.exp (-ε * (m : ℝ)) := by
  refine ⟨1 / 20000, 240 * (140000 : ℝ) ^ 5, by norm_num, by positivity, ?_⟩
  intro ℓ hℓ m a U
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have h6U : 6 * U = 11988 * ℓ := by omega
  have h8U : 8 * U = 15984 * ℓ := by omega
  -- Variable assignments for A (first 800*ℓ vars) and B (remaining 1200*ℓ vars)
  let aVar : Fin (8000 * ℓ) → Fin m := fun i =>
    ⟨i.val % (800 * ℓ), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
  let bVar : Fin (12000 * ℓ) → Fin m := fun i =>
    ⟨800 * ℓ + i.val % (1200 * ℓ), by have := Nat.mod_lt i.val (by omega : 0 < 1200 * ℓ); omega⟩
  let s7Var : Fin (8400 * ℓ) → Fin m := fun i =>
    if h : i.val < 2400 * ℓ then ⟨i.val % (800 * ℓ), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨800 * ℓ + (i.val - 2400 * ℓ) % (1200 * ℓ), by have := Nat.mod_lt (i.val - 2400 * ℓ) (by omega : 0 < 1200 * ℓ); omega⟩
  -- Randomness spaces
  let ΩOmit := (univ : Finset (Fin (800 * ℓ))).powersetCard (12 * ℓ)
  let ΩFace := Fin (15800 * ℓ) → FaceSample m
  let wOmit : Finset (Fin (800 * ℓ)) → ℝ := fun S => if S ∈ ΩOmit then 1 / (ΩOmit.card : ℝ) else 0
  let wFace : ΩFace → ℝ := fun ω => ∏ i : Fin (15800 * ℓ), faceWt m (ω i)
  have hΩO_pos : 0 < ΩOmit.card := by
    simp only [ΩOmit, Finset.card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have hΩO_rpos : (0 : ℝ) < ΩOmit.card := by exact_mod_cast hΩO_pos
  -- Build deterministic layout from a realization (S, πA, πB, π7, ωF)
  let mkPauli : (S : Finset (Fin (800 * ℓ))) → Equiv.Perm (Fin (8000 * ℓ)) →
      Equiv.Perm (Fin (12000 * ℓ)) → Equiv.Perm (Fin (8400 * ℓ)) →
      Fin (6 * U) → List (Fin m) := fun S πA πB π7 i =>
    if h1 : i.val < 788 * ℓ then
      if hS : (univ \ S).card = 788 * ℓ then
        [⟨((univ \ S).orderEmbOfFin hS ⟨i.val, h1⟩).val, by omega⟩]
      else []
    else if h2 : i.val < 8788 * ℓ then
      let k := i.val - 788 * ℓ
      [aVar (πA ⟨k, by omega⟩), bVar (πB ⟨k, by omega⟩)]
    else if h3 : i.val < 10788 * ℓ then
      let k := i.val - 8788 * ℓ
      [bVar (πB ⟨8000 * ℓ + 2 * k, by omega⟩), bVar (πB ⟨8000 * ℓ + 2 * k + 1, by omega⟩)]
    else
      let k := i.val - 10788 * ℓ
      List.ofFn (fun r : Fin 7 => s7Var (π7 ⟨7 * k + r.val, by omega⟩))
  let mkFace : ΩFace → Fin (8 * U) → List (Fin m) := fun ωF i =>
    if h : i.val < 15800 * ℓ then List.ofFn (ωF ⟨i.val, h⟩).2 else []
  have hlen_pauli : ∀ S πA πB π7 i, (mkPauli S πA πB π7 i).length ≤ 7 := by
    intro S πA πB π7 i; simp only [mkPauli]
    split_ifs <;> simp
  have hlen_face : ∀ ωF i, (mkFace ωF i).length ≤ 2000 := by
    intro ωF i; simp only [mkFace]
    split_ifs with h
    · simp; omega
    · simp
  let Yset := (univ : Finset (Fin m → Bool)).filter (fun y => a ≤ (univ.filter (fun j => y j = true)).card)
  let Zof := fun S πA πB π7 ωF =>
    ∑ y ∈ Yset,
      qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
      (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card
  -- Factor Pauli weight for fixed (y, S, πA, πB, π7)
  have hpauli_factor : ∀ (y : Fin m → Bool) (S : Finset (Fin (800 * ℓ)))
      (hS : S ∈ ΩOmit) (πA : Equiv.Perm (Fin (8000 * ℓ)))
      (πB : Equiv.Perm (Fin (12000 * ℓ))) (π7 : Equiv.Perm (Fin (8400 * ℓ))),
      qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card =
        (qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) *
        ((∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
         (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
            y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) *
        (∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
            y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) := by
    intro y S hS πA πB π7
    have hSc : S.card = 12 * ℓ := (Finset.mem_powersetCard.mp hS).2
    have hSdiff : (univ \ S).card = 788 * ℓ := by
      rw [Finset.card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hSc]; omega
    have hprod_all : qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card =
        ∏ i : Fin (6 * U), if (mkPauli S πA πB π7 i).countP (fun j => y j) = 1 then qC else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hprod_all]
    let eP : Fin (788 * ℓ) ⊕ (Fin (8000 * ℓ) ⊕ (Fin (2000 * ℓ) ⊕ Fin (1200 * ℓ))) ≃ Fin (6 * U) :=
      { toFun := fun x => match x with
          | Sum.inl k => ⟨k.val, by omega⟩
          | Sum.inr (Sum.inl k) => ⟨788 * ℓ + k.val, by omega⟩
          | Sum.inr (Sum.inr (Sum.inl k)) => ⟨8788 * ℓ + k.val, by omega⟩
          | Sum.inr (Sum.inr (Sum.inr k)) => ⟨10788 * ℓ + k.val, by omega⟩
        invFun := fun i =>
          if h1 : i.val < 788 * ℓ then Sum.inl ⟨i.val, h1⟩
          else if h2 : i.val < 8788 * ℓ then Sum.inr (Sum.inl ⟨i.val - 788 * ℓ, by omega⟩)
          else if h3 : i.val < 10788 * ℓ then Sum.inr (Sum.inr (Sum.inl ⟨i.val - 8788 * ℓ, by omega⟩))
          else Sum.inr (Sum.inr (Sum.inr ⟨i.val - 10788 * ℓ, by omega⟩))
        left_inv := fun x => by
          rcases x with k | k | k | k
          · simp [k.isLt]
          · simp [show ¬ (788 * ℓ + k.val < 788 * ℓ) by omega, show 788 * ℓ + k.val < 8788 * ℓ by omega]
          · simp [show ¬ (8788 * ℓ + k.val < 788 * ℓ) by omega, show ¬ (8788 * ℓ + k.val < 8788 * ℓ) by omega, show 8788 * ℓ + k.val < 10788 * ℓ by omega]
          · simp [show ¬ (10788 * ℓ + k.val < 788 * ℓ) by omega, show ¬ (10788 * ℓ + k.val < 8788 * ℓ) by omega, show ¬ (10788 * ℓ + k.val < 10788 * ℓ) by omega]
        right_inv := fun i => by
          by_cases h1 : i.val < 788 * ℓ
          · simp [h1]
          · by_cases h2 : i.val < 8788 * ℓ
            · ext; simp [h1, h2]; omega
            · by_cases h3 : i.val < 10788 * ℓ
              · ext; simp [h1, h2, h3]; omega
              · ext; simp [h1, h2, h3]; omega }
    rw [← Equiv.prod_comp eP, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have h1 : ∏ k : Fin (788 * ℓ), (if (mkPauli S πA πB π7 (eP (Sum.inl k))).countP (fun j => y j) = 1 then qC else 1) =
        qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card := by
      have heq_f : ∀ k : Fin (788 * ℓ),
          (mkPauli S πA πB π7 (eP (Sum.inl k))).countP (fun j => y j) = 1 ↔
          y ⟨((univ \ S).orderEmbOfFin hSdiff k).val, by omega⟩ = true := by
        intro k; simp only [mkPauli, eP, Equiv.coe_fn_mk, dif_pos k.isLt, dif_pos hSdiff, List.countP_singleton]
        cases y _ <;> simp
      simp_rw [heq_f]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      refine Finset.card_bij (fun k _ => (univ \ S).orderEmbOfFin hSdiff k) ?_ ?_ ?_
      · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢
        exact ⟨Finset.orderEmbOfFin_mem (univ \ S) hSdiff k, hk⟩
      · intro k1 _ k2 _ h; exact ((univ \ S).orderEmbOfFin hSdiff).injective h
      · intro j hj; simp only [mem_filter] at hj
        obtain ⟨k, hk⟩ := (univ \ S).orderIsoOfFin hSdiff |>.surjective ⟨j, hj.1⟩
        refine ⟨k, ?_, congrArg Subtype.val hk⟩
        simp only [mem_filter, mem_univ, true_and]
        have : (univ \ S).orderEmbOfFin hSdiff k = j := congrArg Subtype.val hk
        simpa [this] using hj.2
    have h2 : ∏ k : Fin (8000 * ℓ), (if (mkPauli S πA πB π7 (eP (Sum.inr (Sum.inl k)))).countP (fun j => y j) = 1 then qC else 1) =
        ∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1 := by
      apply Finset.prod_congr rfl; intro k _
      have ha1 : ¬ (788 * ℓ + k.val < 788 * ℓ) := by omega
      have ha2 : 788 * ℓ + k.val < 8788 * ℓ := by omega
      simp only [mkPauli, eP, Equiv.coe_fn_mk, dif_neg ha1, dif_pos ha2, show 788 * ℓ + k.val - 788 * ℓ = k.val by omega,
        List.countP_cons, List.countP_nil]
      cases y (aVar (πA k)) <;> cases y (bVar (πB ⟨k.val, by omega⟩)) <;> simp
    have h3 : ∏ k : Fin (2000 * ℓ), (if (mkPauli S πA πB π7 (eP (Sum.inr (Sum.inr (Sum.inl k))))).countP (fun j => y j) = 1 then qC else 1) =
        ∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
          y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1 := by
      apply Finset.prod_congr rfl; intro k _
      have ha1 : ¬ (8788 * ℓ + k.val < 788 * ℓ) := by omega
      have ha2 : ¬ (8788 * ℓ + k.val < 8788 * ℓ) := by omega
      have ha3 : 8788 * ℓ + k.val < 10788 * ℓ := by omega
      simp only [mkPauli, eP, Equiv.coe_fn_mk, dif_neg ha1, dif_neg ha2, dif_pos ha3,
        show 8788 * ℓ + k.val - 8788 * ℓ = k.val by omega, List.countP_cons, List.countP_nil]
      cases y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) <;>
        cases y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩)) <;> simp
    have h4 : ∏ k : Fin (1200 * ℓ), (if (mkPauli S πA πB π7 (eP (Sum.inr (Sum.inr (Sum.inr k))))).countP (fun j => y j) = 1 then qC else 1) =
        ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
          y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1 := by
      apply Finset.prod_congr rfl; intro k _
      have ha1 : ¬ (10788 * ℓ + k.val < 788 * ℓ) := by omega
      have ha2 : ¬ (10788 * ℓ + k.val < 8788 * ℓ) := by omega
      have ha3 : ¬ (10788 * ℓ + k.val < 10788 * ℓ) := by omega
      simp only [mkPauli, eP, Equiv.coe_fn_mk, dif_neg ha1, dif_neg ha2, dif_neg ha3,
        show 10788 * ℓ + k.val - 10788 * ℓ = k.val by omega]
      have hcp : ∀ (f : Fin 7 → Fin m), (List.ofFn f).countP (fun j => y j) = (univ.filter (fun r : Fin 7 => y (f r) = true)).card := by
        intro f; rw [List.countP_eq_length_filter]
        have heq_list : ∀ {d : ℕ} (g : Fin d → Fin m),
            ((List.ofFn g).filter (fun j => y j)).length = (univ.filter (fun r : Fin d => y (g r) = true)).card := by
          intro d; induction d with
          | zero => intro g; simp
          | succ n ih =>
            intro g; rw [List.ofFn_succ, List.filter_cons]
            have hcard_split : (univ.filter (fun r : Fin (n + 1) => y (g r) = true)).card =
                (if y (g 0) = true then 1 else 0) + (univ.filter (fun r : Fin n => y (g r.succ) = true)).card := by
              rw [Fin.univ_succ, Finset.filter_cons]
              have hmap : (Finset.map ⟨Fin.succ, Fin.succ_injective n⟩ univ).filter (fun r => y (g r) = true) =
                  (univ.filter (fun r : Fin n => y (g r.succ) = true)).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
                ext r; cases r using Fin.cases <;> simp
              split_ifs with h0
              · rw [Finset.card_cons, hmap, Finset.card_map]; omega
              · rw [hmap, Finset.card_map]; simp
            split_ifs with h0
            · simp [List.length_cons, ih (fun r => g r.succ), hcard_split, h0]; omega
            · simp [ih (fun r => g r.succ), hcard_split, h0]
        exact heq_list f
      rw [hcp]
    rw [h1, h2, h3, h4]; ring
  -- Factor face weight for fixed (y, ωF)
  have hface_factor : ∀ (y : Fin m → Bool) (ωF : ΩFace),
      (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card =
        ∏ k : Fin (15800 * ℓ), if (List.ofFn (ωF k).2).countP (fun j => y j) = 1 then 1 - cC else 1 := by
    intro y ωF
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    refine Finset.card_bij (fun i hi => ⟨i.val, by
      by_contra h; simp only [mem_filter, mem_univ, true_and, mkFace, dif_neg h, List.countP_nil] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and, mkFace] at hi ⊢
      have hlt : i.val < 15800 * ℓ := by by_contra h; rw [dif_neg h, List.countP_nil] at hi; omega
      rw [dif_pos hlt] at hi; exact hi
    · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk; refine ⟨⟨k.val, by omega⟩, ?_, by ext; simp⟩
      simp only [mem_filter, mem_univ, true_and, mkFace, dif_pos k.isLt] at hk ⊢; exact hk
  -- Counts of true bits in aVar, bVar, s7Var
  let kA_of : (Fin m → Bool) → ℕ := fun y => (univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card
  let kB_of : (Fin m → Bool) → ℕ := fun y => (univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true)).card
  have hdm : ∀ (r c j : ℕ), 0 < c → j < c → (r * c + j) / c = r ∧ (r * c + j) % c = j := by
    intro r c j hc hj
    rw [show r * c + j = j + c * r by ring, Nat.add_mul_div_left _ _ hc, Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, zero_add]
    exact ⟨rfl, rfl⟩
  have hcount_aVar : ∀ y, (univ.filter (fun i : Fin (8000 * ℓ) => y (aVar i) = true)).card = 10 * kA_of y := by
    intro y
    have hc : 0 < 800 * ℓ := by omega
    let e : Fin 10 × Fin (800 * ℓ) ≃ Fin (8000 * ℓ) :=
      { toFun := fun (r, j) => ⟨r.val * (800 * ℓ) + j.val, by nlinarith [r.isLt, j.isLt]⟩
        invFun := fun i => (⟨i.val / (800 * ℓ), Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩, ⟨i.val % (800 * ℓ), Nat.mod_lt _ hc⟩)
        left_inv := fun (r, j) => by
          have ⟨hd, hm'⟩ := hdm r.val (800 * ℓ) j.val hc j.isLt
          exact Prod.ext (Fin.ext hd) (Fin.ext hm')
        right_inv := fun i => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod i.val (800 * ℓ)) }
    have hbij : (univ.filter (fun i : Fin (8000 * ℓ) => y (aVar i) = true)).card =
        ((univ : Finset (Fin 10)) ×ˢ univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card := by
      refine (Finset.card_bij (fun p _ => e p) ?_ ?_ ?_).symm
      · rintro ⟨r, j⟩ hp; simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
        simp only [aVar, e, Equiv.coe_fn_mk, (hdm r.val (800 * ℓ) j.val hc j.isLt).2]; exact hp
      · intro p1 _ p2 _ h; exact e.injective h
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
        simp only [mem_product, mem_filter, mem_univ, true_and, e, Equiv.coe_fn_symm_mk]
        exact hi
    rw [hbij, Finset.card_product, card_univ, Fintype.card_fin]
  have hcount_bVar : ∀ y, (univ.filter (fun i : Fin (12000 * ℓ) => y (bVar i) = true)).card = 10 * kB_of y := by
    intro y
    have hc : 0 < 1200 * ℓ := by omega
    let e : Fin 10 × Fin (1200 * ℓ) ≃ Fin (12000 * ℓ) :=
      { toFun := fun (r, j) => ⟨r.val * (1200 * ℓ) + j.val, by nlinarith [r.isLt, j.isLt]⟩
        invFun := fun i => (⟨i.val / (1200 * ℓ), Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩, ⟨i.val % (1200 * ℓ), Nat.mod_lt _ hc⟩)
        left_inv := fun (r, j) => by
          have ⟨hd, hm'⟩ := hdm r.val (1200 * ℓ) j.val hc j.isLt
          exact Prod.ext (Fin.ext hd) (Fin.ext hm')
        right_inv := fun i => Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod i.val (1200 * ℓ)) }
    have hbij : (univ.filter (fun i : Fin (12000 * ℓ) => y (bVar i) = true)).card =
        ((univ : Finset (Fin 10)) ×ˢ univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true)).card := by
      refine (Finset.card_bij (fun p _ => e p) ?_ ?_ ?_).symm
      · rintro ⟨r, j⟩ hp; simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
        simp only [bVar, e, Equiv.coe_fn_mk, (hdm r.val (1200 * ℓ) j.val hc j.isLt).2]; exact hp
      · intro p1 _ p2 _ h; exact e.injective h
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
        simp only [mem_product, mem_filter, mem_univ, true_and, e, Equiv.coe_fn_symm_mk]
        exact hi
    rw [hbij, Finset.card_product, card_univ, Fintype.card_fin]
  have hcount_s7Var : ∀ y, (univ.filter (fun i : Fin (8400 * ℓ) => y (s7Var i) = true)).card = 3 * kA_of y + 5 * kB_of y := by
    intro y
    have hcA : 0 < 800 * ℓ := by omega
    have hcB : 0 < 1200 * ℓ := by omega
    let e : (Fin 3 × Fin (800 * ℓ)) ⊕ (Fin 5 × Fin (1200 * ℓ)) ≃ Fin (8400 * ℓ) :=
      { toFun := fun x => match x with
          | Sum.inl (r, j) => ⟨r.val * (800 * ℓ) + j.val, by nlinarith [r.isLt, j.isLt]⟩
          | Sum.inr (r, j) => ⟨2400 * ℓ + r.val * (1200 * ℓ) + j.val, by nlinarith [r.isLt, j.isLt]⟩
        invFun := fun i =>
          if h : i.val < 2400 * ℓ then Sum.inl (⟨i.val / (800 * ℓ), Nat.div_lt_of_lt_mul (by linarith)⟩, ⟨i.val % (800 * ℓ), Nat.mod_lt _ hcA⟩)
          else Sum.inr (⟨(i.val - 2400 * ℓ) / (1200 * ℓ), Nat.div_lt_of_lt_mul (by omega)⟩, ⟨(i.val - 2400 * ℓ) % (1200 * ℓ), Nat.mod_lt _ hcB⟩)
        left_inv := fun x => by
          rcases x with ⟨r, j⟩ | ⟨r, j⟩
          · simp only [show r.val * (800 * ℓ) + j.val < 2400 * ℓ by nlinarith [r.isLt, j.isLt], ↓reduceDIte]
            have ⟨hd, hm'⟩ := hdm r.val (800 * ℓ) j.val hcA j.isLt
            congr 1; exact Prod.ext (Fin.ext hd) (Fin.ext hm')
          · simp only [show ¬ (2400 * ℓ + r.val * (1200 * ℓ) + j.val < 2400 * ℓ) by omega, ↓reduceDIte,
              show 2400 * ℓ + r.val * (1200 * ℓ) + j.val - 2400 * ℓ = r.val * (1200 * ℓ) + j.val by omega]
            have ⟨hd, hm'⟩ := hdm r.val (1200 * ℓ) j.val hcB j.isLt
            congr 1; exact Prod.ext (Fin.ext hd) (Fin.ext hm')
        right_inv := fun i => by
          by_cases h : i.val < 2400 * ℓ
          · apply Fin.ext; simp only [h, ↓reduceDIte]; rw [mul_comm]; exact Nat.div_add_mod i.val (800 * ℓ)
          · apply Fin.ext; simp only [h, ↓reduceDIte]; rw [add_assoc, mul_comm ((i.val - 2400 * ℓ) / (1200 * ℓ)), Nat.div_add_mod]; omega }
    let sL := (univ : Finset (Fin 3)) ×ˢ univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)
    let sR := (univ : Finset (Fin 5)) ×ˢ univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true)
    have hbij : (univ.filter (fun i : Fin (8400 * ℓ) => y (s7Var i) = true)).card = (sL.disjSum sR).card := by
      refine (Finset.card_bij (fun p _ => e p) ?_ ?_ ?_).symm
      · rintro (⟨r, j⟩ | ⟨r, j⟩) hp
        · simp only [Finset.mem_disjSum, sL, mem_product, mem_filter, mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨r', j'⟩, h1, h2⟩ | ⟨_, _, h2⟩
          · cases h2
            simp only [s7Var, e, Equiv.coe_fn_mk, dif_pos (show r.val * (800 * ℓ) + j.val < 2400 * ℓ by nlinarith [r.isLt, j.isLt]),
              (hdm r.val (800 * ℓ) j.val hcA j.isLt).2]; exact h1
          · cases h2
        · simp only [Finset.mem_disjSum, sR, mem_product, mem_filter, mem_univ, true_and] at hp ⊢
          rcases hp with ⟨_, _, h2⟩ | ⟨⟨r', j'⟩, h1, h2⟩
          · cases h2
          · cases h2
            simp only [s7Var, e, Equiv.coe_fn_mk, dif_neg (show ¬ (2400 * ℓ + r.val * (1200 * ℓ) + j.val < 2400 * ℓ) by omega),
              show 2400 * ℓ + r.val * (1200 * ℓ) + j.val - 2400 * ℓ = r.val * (1200 * ℓ) + j.val by omega,
              (hdm r.val (1200 * ℓ) j.val hcB j.isLt).2]; exact h1
      · intro p1 _ p2 _ h; exact e.injective h
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
        by_cases h : i.val < 2400 * ℓ
        · simp only [e, Equiv.coe_fn_symm_mk, dif_pos h, Finset.mem_disjSum, sL, mem_product, mem_filter, mem_univ, true_and]
          simp only [s7Var, dif_pos h] at hi; exact Or.inl ⟨_, hi, rfl⟩
        · simp only [e, Equiv.coe_fn_symm_mk, dif_neg h, Finset.mem_disjSum, sR, mem_product, mem_filter, mem_univ, true_and]
          simp only [s7Var, dif_neg h] at hi; exact Or.inr ⟨_, hi, rfl⟩
    rw [hbij, Finset.card_disjSum, Finset.card_product, Finset.card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hk_sum : ∀ y, (univ.filter (fun j : Fin m => y j = true)).card = kA_of y + kB_of y := by
    intro y
    let sA := univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)
    let sB := univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true)
    have hbij : (univ.filter (fun j : Fin m => y j = true)).card = (sA.disjSum sB).card := by
      refine (Finset.card_bij (fun p _ => match p with
        | Sum.inl j => (⟨j.val, by omega⟩ : Fin m)
        | Sum.inr j => ⟨800 * ℓ + j.val, by omega⟩) ?_ ?_ ?_).symm
      · rintro (j | j) hp
        · simp only [Finset.mem_disjSum, sA, sB, mem_filter, mem_univ, true_and] at hp ⊢
          rcases hp with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
          · cases heq; exact ha'
          · cases heq
        · simp only [Finset.mem_disjSum, sA, sB, mem_filter, mem_univ, true_and] at hp ⊢
          rcases hp with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
          · cases heq
          · cases heq; exact hb'
      · rintro (j1 | j1) _ (j2 | j2) _ h <;> simp only [Fin.ext_iff] at h
        · exact congrArg Sum.inl (Fin.ext h)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        by_cases h : i.val < 800 * ℓ
        · exact ⟨Sum.inl ⟨i.val, h⟩, by simp [sA, hi], by ext; simp⟩
        · exact ⟨Sum.inr ⟨i.val - 800 * ℓ, by omega⟩, by simp [sB, show 800 * ℓ + (i.val - 800 * ℓ) = i.val by omega, hi], by ext; simp; omega⟩
    rw [hbij, Finset.card_disjSum]
  -- Evaluate the expectation of Z over all 5 independent randomness choices!
  have hE_face_eq : ∀ y : Fin m → Bool,
      ∑ ωF : ΩFace, wFace ωF *
        (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card =
        (1 - cC * tailHit (((univ.filter (fun j : Fin m => y j = true)).card : ℝ) / m)) ^ (15800 * ℓ) := by
    intro y
    simp_rw [hface_factor y, wFace, ← Finset.prod_mul_distrib]
    rw [show (∑ ωF : ΩFace, ∏ k : Fin (15800 * ℓ), faceWt m (ωF k) * if (List.ofFn (ωF k).2).countP (fun j => y j) = 1 then 1 - cC else 1) =
        ∏ _k : Fin (15800 * ℓ), ∑ s : FaceSample m, faceWt m s * if (List.ofFn s.2).countP (fun j => y j) = 1 then 1 - cC else 1 from
        (Fintype.prod_sum (fun (_ : Fin (15800 * ℓ)) (s : FaceSample m) => faceWt m s * if (List.ofFn s.2).countP (fun j => y j) = 1 then 1 - cC else 1)).symm,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ (15800 * ℓ)) (face_row_avg_eq hm_pos y)
  -- Main expectation bound per mask y
  have hE_mask_le : ∀ y ∈ Yset,
      ((∑ S ∈ ΩOmit,
        ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
          ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∑ ωF : ΩFace, wFace ωF *
              (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
               (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card))
          / ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
             (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
             (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))))
        / (ΩOmit.card : ℝ))
      ≤ (6 * (m : ℝ) + 1) ^ 3 *
          (if (kA_of y + kB_of y : ℝ) / m < 99 / 100 then
            Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA_of y : ℝ) / (800 * ℓ))
              - (3 / 5) * H_fn ((kB_of y : ℝ) / (1200 * ℓ)) - 1 / 10000))
          else
            qC ^ (768 * ℓ)) := by
    intro y hy
    have hya : a ≤ (univ.filter (fun j : Fin m => y j = true)).card := (mem_filter.mp hy).2
    set kA := kA_of y; set kB := kB_of y
    have hkA_le : kA ≤ 800 * ℓ := by simpa using Finset.card_le_univ (univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true))
    have hkB_le : kB ≤ 1200 * ℓ := by simpa using Finset.card_le_univ (univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true))
    set u : ℝ := (kA : ℝ) / (800 * ℓ)
    set v : ℝ := (kB : ℝ) / (1200 * ℓ)
    set x : ℝ := (kA + kB : ℝ) / m
    set t : ℝ := u - v
    set w : ℝ := (3 * kA + 5 * kB : ℝ) / (8400 * ℓ)
    have hx_eq : (2 / 5) * u + (3 / 5) * v = x := by
      simp only [u, v, x, m]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
    have hw_eq : w = w_of x t := by
      simp only [w, w_of, t, u, v, x, m]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
    have hu_eq : u = u_of x t := by simp only [u_of, t]; linarith
    have hv_eq : v = v_of x t := by simp only [v_of, t]; linarith
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkA_le)
    have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hv1 : v ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkB_le)
    have hx_lo : 1 / 2000 ≤ x := by
      have hℓ_le : (ℓ : ℝ) ≤ (kA + kB : ℝ) := by exact_mod_cast (by rw [← hk_sum y]; exact hya)
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
      change (1 / 2000 : ℝ) ≤ (kA + kB : ℝ) / (2000 * ℓ : ℕ)
      rw [show (1 / 2000 : ℝ) = (ℓ : ℝ) / (2000 * ℓ : ℕ) by push_cast; field_simp [hℓ_ne]]
      exact div_le_div_of_nonneg_right hℓ_le (by positivity)
    have hx_hi : x ≤ 1 := by
      have : (kA + kB : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : kA + kB ≤ m)
      exact (div_le_one hm_rpos).mpr this
    -- Separate the 4 independent expectations!
    have hfactor :
        (∑ S ∈ ΩOmit,
          ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
              ∑ ωF : ΩFace, wFace ωF *
                (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
                 (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card))
            / ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))))
          / (ΩOmit.card : ℝ) =
        ((∑ S ∈ ΩOmit, qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) / (ΩOmit.card : ℝ)) *
        ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
            (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
              y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) /
          ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ))) *
        ((∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
              y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) /
          (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)) *
        ((1 - cC * tailHit x) ^ (15800 * ℓ)) := by
      have hsub : ∀ S ∈ ΩOmit,
          (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
              ∑ ωF : ΩFace, wFace ωF *
                (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
                 (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card)) =
          qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card *
          (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
            (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
              y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) *
          (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
              y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) *
          ((1 - cC * tailHit x) ^ (15800 * ℓ)) := by
        intro S hS
        have hstep : ∀ πA πB π7,
            ∑ ωF : ΩFace, wFace ωF *
              (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
               (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card) =
            qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
              (1 - cC * tailHit x) ^ (15800 * ℓ) := by
          intro πA πB π7
          have h1 : ∀ ωF, wFace ωF * (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
              (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card) =
              qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
              (wFace ωF * (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum, hE_face_eq y]
          congr 2; rw [hk_sum y]; push_cast; rfl
        let fS : ℝ := qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card
        let fF : ℝ := (1 - cC * tailHit x) ^ (15800 * ℓ)
        let fAB : Equiv.Perm (Fin (8000 * ℓ)) → Equiv.Perm (Fin (12000 * ℓ)) → ℝ := fun πA πB =>
          (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
          (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
            y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)
        let f7 : Equiv.Perm (Fin (8400 * ℓ)) → ℝ := fun π7 =>
          ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
            y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1
        calc ∑ πA, ∑ πB, ∑ π7, ∑ ωF, wFace ωF *
                (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
                 (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card)
            = ∑ πA, ∑ πB, ∑ π7, (fS * (fAB πA πB * f7 π7) * fF) := by
              apply Finset.sum_congr rfl; intro πA _
              apply Finset.sum_congr rfl; intro πB _
              apply Finset.sum_congr rfl; intro π7 _
              rw [hstep πA πB π7, hpauli_factor y S hS]; ring
          _ = fS * (∑ πA, ∑ πB, fAB πA πB) * (∑ π7, f7 π7) * fF := by
              have hinner : ∀ πA πB, ∑ π7, fS * (fAB πA πB * f7 π7) * fF = (fS * fF) * fAB πA πB * ∑ π7, f7 π7 := by
                intro πA πB; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro π7 _; ring
              simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      calc _ = (∑ S ∈ ΩOmit,
              qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card *
              (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
                (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
                (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
                  y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) *
              (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
                ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
                  y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) *
              ((1 - cC * tailHit x) ^ (15800 * ℓ)) /
              ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))) / (ΩOmit.card : ℝ) := by
            congr 1; apply Finset.sum_congr rfl; intro S hS; rw [hsub S hS]
        _ = _ := by
            simp_rw [show ∀ qS A B C D : ℝ, qS * A * B * C / D = qS * (A * B * C / D) by intros; ring]
            rw [← Finset.sum_mul]; ring
    rw [hfactor]
    by_cases hhigh : x < 99 / 100
    · rw [if_pos hhigh]
      obtain ⟨lam0, U0, V, W, hlam, hU01, hU02, hV1, hV2, hW1, hW2, hB⟩ := exists_params_B_le hx_lo hhigh.le
      have hU0_pos : 0 < U0 := lt_of_lt_of_le qC_pos hU01
      have hV_pos : 0 < V := lt_of_lt_of_le qC_pos hV1
      have hW_pos : 0 < W := lt_of_lt_of_le qC_pos hW1
      -- 1. Singleton expectation bound
      have hE_sing : (∑ S ∈ ΩOmit, qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) / (ΩOmit.card : ℝ) ≤
          Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u)) := by
        let Aset : Finset (Fin (800 * ℓ)) := univ.filter (fun j => y ⟨j.val, by omega⟩ = true)
        have hsing_eq : ∀ S ∈ ΩOmit,
            qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card =
              qC ^ kA * (invQC) ^ (S ∩ Aset).card := by
          intro S _
          have hcard_add : ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card + (S ∩ Aset).card = kA := by
            have hd : Disjoint ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)) (S ∩ Aset) :=
              Finset.disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_inter.mp h2).1
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext j; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and, mem_inter, Aset]
            by_cases hj : j ∈ S <;> simp [hj]
          rw [invQC_eq, one_div, inv_pow, ← hcard_add, pow_add, mul_assoc,
              mul_inv_cancel₀ (ne_of_gt (pow_pos qC_pos (S ∩ Aset).card)), mul_one]
        have hsum_eq : (∑ S ∈ ΩOmit, qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) / (ΩOmit.card : ℝ) =
            qC ^ kA * ((∑ S ∈ ΩOmit, invQC ^ (S ∩ Aset).card) / (ΩOmit.card : ℝ)) := by
          rw [← mul_div_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl hsing_eq
        rw [hsum_eq]
        have homit := omit_singletons_exp_le (n := 800 * ℓ) (s := 12 * ℓ) (by omega) (by omega) Aset
          (t := invQC) (by unfold invQC; norm_num)
        have hpow_le : (1 + (invQC - 1) * u) ^ (12 * ℓ) ≤ Real.exp ((12 * ℓ : ℝ) * (invQC - 1) * u) := by
          calc (1 + (invQC - 1) * u) ^ (12 * ℓ)
              ≤ (Real.exp ((invQC - 1) * u)) ^ (12 * ℓ) := pow_le_pow_left₀ (by unfold invQC; nlinarith) (by linarith [Real.add_one_le_exp ((invQC - 1) * u)]) _
            _ = Real.exp ((12 * ℓ : ℕ) * ((invQC - 1) * u)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp ((12 * ℓ : ℝ) * (invQC - 1) * u) := by push_cast; ring
        have hqkA : qC ^ kA = Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC)) := by
          rw [← Real.exp_log (pow_pos qC_pos kA), Real.log_pow]; congr 1
          simp only [u, m]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
        rw [hqkA]
        calc Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC)) *
              ((∑ S ∈ ΩOmit, invQC ^ (S ∩ Aset).card) / (ΩOmit.card : ℝ))
            ≤ Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC)) * (1 + (invQC - 1) * u) ^ (12 * ℓ) :=
              mul_le_mul_of_nonneg_left (by simpa [ΩOmit, Aset, kA, u, Finset.card_powersetCard] using homit) (Real.exp_pos _).le
          _ ≤ Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC)) * Real.exp ((12 * ℓ : ℝ) * (invQC - 1) * u) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u)) := by
              rw [← Real.exp_add]; congr 1; simp only [m, etaC]; push_cast; ring
      -- 2. Pair shuffle expectation bound
      have hE_pair :
          (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
            (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
              y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) /
          ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) ≤
          ((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) *
            Real.exp ((m : ℝ) * (4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) - 4 * u * Real.log V - 6 * v * Real.log W)) := by
        let ΦAB : (Fin (8000 * ℓ) → Bool) → (Fin (12000 * ℓ) → Bool) → ℝ := fun f g =>
          (∏ k : Fin (8000 * ℓ), if (f k != g ⟨k.val, by omega⟩) then qC else 1) *
          (∏ k : Fin (2000 * ℓ), if (g ⟨8000 * ℓ + 2 * k.val, by omega⟩ != g ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩) then qC else 1)
        let ΩA' := (univ : Finset (Fin (8000 * ℓ))).powersetCard (10 * kA)
        let ΩB' := (univ : Finset (Fin (12000 * ℓ))).powersetCard (10 * kB)
        let ΨAB : (Fin (8000 * ℓ) → Bool) → ℝ := fun f =>
          (∑ sB ∈ ΩB', ΦAB f (fun j => decide (j ∈ sB))) / (ΩB'.card : ℝ)
        have hperm : (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            ΦAB (fun i => y (aVar (πA i))) (fun j => y (bVar (πB j)))) /
            ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) =
            (∑ sA ∈ ΩA', ∑ sB ∈ ΩB', ΦAB (fun i => decide (i ∈ sA)) (fun j => decide (j ∈ sB))) /
            ((ΩA'.card : ℝ) * (ΩB'.card : ℝ)) := by
          have hB_eq : ∀ f, (∑ πB : Equiv.Perm (Fin (12000 * ℓ)), ΦAB f (fun j => y (bVar (πB j)))) /
              (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) = ΨAB f := by
            intro f; have h := perm_avg_eq_powersetCard_avg (fun j => y (bVar j)) (ΦAB f)
            rwa [hcount_bVar y] at h
          have hA_eq : (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ΨAB (fun i => y (aVar (πA i)))) /
              (Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) =
              (∑ sA ∈ ΩA', ΨAB (fun i => decide (i ∈ sA))) / (ΩA'.card : ℝ) := by
            have h := perm_avg_eq_powersetCard_avg (fun i => y (aVar i)) ΨAB
            rwa [hcount_aVar y] at h
          calc (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
                  ΦAB (fun i => y (aVar (πA i))) (fun j => y (bVar (πB j)))) /
                ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ))
              = (∑ πA : Equiv.Perm (Fin (8000 * ℓ)),
                  (∑ πB : Equiv.Perm (Fin (12000 * ℓ)), ΦAB (fun i => y (aVar (πA i))) (fun j => y (bVar (πB j)))) /
                    (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) /
                (Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) := by
                  rw [mul_comm (Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ), ← div_div, Finset.sum_div]
            _ = (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ΨAB (fun i => y (aVar (πA i)))) /
                (Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) := by simp_rw [hB_eq]
            _ = (∑ sA ∈ ΩA', ΨAB (fun i => decide (i ∈ sA))) / (ΩA'.card : ℝ) := hA_eq
            _ = (∑ sA ∈ ΩA', ∑ sB ∈ ΩB', ΦAB (fun i => decide (i ∈ sA)) (fun j => decide (j ∈ sB))) /
                ((ΩA'.card : ℝ) * (ΩB'.card : ℝ)) := by
                  simp only [ΨAB]; rw [← Finset.sum_div, div_div, mul_comm (ΩB'.card : ℝ)]
        rw [show (∑ πA, ∑ πB, _) / _ = _ from hperm]
        have htilt := shuffle_tilt2_le (nA := 8000 * ℓ) (KA := 10 * kA) (nB := 12000 * ℓ) (KB := 10 * kB)
          (by omega) (by omega) (by omega) (by omega) hV_pos hW_pos ΦAB
          (fun f g => mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])
            (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos]))
        have hu_r : ((10 * kA : ℕ) : ℝ) / (8000 * ℓ : ℕ) = u := by
          simp only [u]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
        have hv_r : ((10 * kB : ℕ) : ℝ) / (12000 * ℓ : ℕ) = v := by
          simp only [v]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
        rw [hu_r, hv_r] at htilt
        dsimp only at htilt
        have hPR : ∑ f : Fin (8000 * ℓ) → Bool, ∑ g : Fin (12000 * ℓ) → Bool,
            (∏ i, if f i then V * u else 1 - u) * (∏ j, if g j then W * v else 1 - v) * ΦAB f g =
            (P_fn V W u v) ^ (8000 * ℓ) * (R_fn W v) ^ (2000 * ℓ) := pair_sum_eq_P_R
        rw [hPR] at htilt
        have hP_pos := P_pos_of_mem hV_pos hW_pos hu0 hu1 hv0 hv1
        have hR_pos := lt_of_lt_of_le (mul_pos qC_pos hW_pos) (R_ge_qW hW1 hW2 hv0 hv1)
        have hexp_eq : V ^ (-(10 * kA : ℤ)) * W ^ (-(10 * kB : ℤ)) *
            ((P_fn V W u v) ^ (8000 * ℓ) * (R_fn W v) ^ (2000 * ℓ)) =
            Real.exp ((m : ℝ) * (4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) - 4 * u * Real.log V - 6 * v * Real.log W)) := by
          have hpos_lhs : 0 < V ^ (-(10 * kA : ℤ)) * W ^ (-(10 * kB : ℤ)) * ((P_fn V W u v) ^ (8000 * ℓ) * (R_fn W v) ^ (2000 * ℓ)) :=
            mul_pos (mul_pos (zpow_pos hV_pos _) (zpow_pos hW_pos _)) (mul_pos (pow_pos hP_pos _) (pow_pos hR_pos _))
          rw [← Real.exp_log hpos_lhs]; congr 1
          rw [Real.log_mul (ne_of_gt (mul_pos (zpow_pos hV_pos _) (zpow_pos hW_pos _))) (ne_of_gt (mul_pos (pow_pos hP_pos _) (pow_pos hR_pos _))),
              Real.log_mul (ne_of_gt (zpow_pos hV_pos _)) (ne_of_gt (zpow_pos hW_pos _)),
              Real.log_mul (ne_of_gt (pow_pos hP_pos _)) (ne_of_gt (pow_pos hR_pos _)),
              Real.log_zpow, Real.log_zpow, Real.log_pow, Real.log_pow]
          simp only [u, v, m]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
        refine le_trans htilt ?_
        rw [show ((8000 * ℓ : ℕ) : ℝ) + 1 = (8000 * ℓ : ℝ) + 1 by push_cast; rfl,
            show ((12000 * ℓ : ℕ) : ℝ) + 1 = (12000 * ℓ : ℝ) + 1 by push_cast; rfl,
            show -(10 * kA : ℕ) = -(10 * kA : ℤ) by push_cast; rfl,
            show -(10 * kB : ℕ) = -(10 * kB : ℤ) by push_cast; rfl,
            show ((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) * V ^ (-(10 * kA : ℤ)) * W ^ (-(10 * kB : ℤ)) *
                (P_fn V W u v ^ (8000 * ℓ) * R_fn W v ^ (2000 * ℓ)) =
                ((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) *
                (V ^ (-(10 * kA : ℤ)) * W ^ (-(10 * kB : ℤ)) * (P_fn V W u v ^ (8000 * ℓ) * R_fn W v ^ (2000 * ℓ))) by ring,
            hexp_eq]
      -- 3. 7-tuple shuffle expectation bound
      have hE_seven :
          (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
              y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) /
          (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ) ≤
          ((8400 * ℓ : ℝ) + 1) *
            Real.exp ((m : ℝ) * ((3 / 5) * Real.log (S_fn U0 w) - (21 / 5) * w * Real.log U0)) := by
        let Φ7 : (Fin (8400 * ℓ) → Bool) → ℝ := fun f =>
          ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 => f ⟨7 * k.val + r.val, by omega⟩ = true)).card = 1 then qC else 1
        have hperm := perm_avg_eq_powersetCard_avg (fun i => y (s7Var i)) Φ7
        rw [hcount_s7Var y] at hperm
        rw [show (∑ π7, _) / _ = _ from hperm]
        have htilt := shuffle_tilt_le (n := 8400 * ℓ) (K := 3 * kA + 5 * kB) (by omega) (by omega) hU0_pos Φ7
          (fun f => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])
        have hw_r : ((3 * kA + 5 * kB : ℕ) : ℝ) / (8400 * ℓ : ℕ) = w := by simp only [w]; push_cast; rfl
        rw [hw_r] at htilt
        dsimp only at htilt
        have hS_eq : ∑ f : Fin (8400 * ℓ) → Bool, (∏ i, if f i then U0 * w else 1 - w) * Φ7 f = (S_fn U0 w) ^ (1200 * ℓ) :=
          seven_sum_eq_S
        rw [hS_eq] at htilt
        have hw0 : 0 ≤ w := div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by positivity)
        have hw1 : w ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 3 * kA + 5 * kB ≤ 8400 * ℓ))
        have hS_pos := lt_of_lt_of_le (mul_pos qC_pos (pow_pos (lt_of_lt_of_le qC_pos (h_fn_pos hU01 hw0 hw1)) 7))
          (S_ge_qh7 hU01 hw0 hw1)
        have hexp_eq : U0 ^ (-(3 * kA + 5 * kB : ℤ)) * (S_fn U0 w) ^ (1200 * ℓ) =
            Real.exp ((m : ℝ) * ((3 / 5) * Real.log (S_fn U0 w) - (21 / 5) * w * Real.log U0)) := by
          have hpos_lhs : 0 < U0 ^ (-(3 * kA + 5 * kB : ℤ)) * (S_fn U0 w) ^ (1200 * ℓ) :=
            mul_pos (zpow_pos hU0_pos _) (pow_pos hS_pos _)
          rw [← Real.exp_log hpos_lhs]; congr 1
          rw [Real.log_mul (ne_of_gt (zpow_pos hU0_pos _)) (ne_of_gt (pow_pos hS_pos _)), Real.log_zpow, Real.log_pow]
          simp only [w, m]; push_cast; field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast (by omega : ℓ ≠ 0)]; ring
        refine le_trans htilt ?_
        rw [show ((8400 * ℓ : ℕ) : ℝ) + 1 = (8400 * ℓ : ℝ) + 1 by push_cast; rfl,
            show -(3 * kA + 5 * kB : ℕ) = -(3 * kA + 5 * kB : ℤ) by push_cast; rfl,
            mul_assoc, hexp_eq]
      -- 4. Combine all 4 factors!
      have hface_nn : 0 ≤ (1 - cC * tailHit x) ^ (15800 * ℓ) :=
        pow_nonneg (by have := tailHit_le_one (by linarith) hx_hi; unfold cC; linarith) _
      have hpoly_le : ((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) * ((8400 * ℓ : ℝ) + 1) ≤ (6 * (m : ℝ) + 1) ^ 3 := by
        have h1 : (8000 * ℓ : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
        have h2 : (12000 * ℓ : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
        have h3 : (8400 * ℓ : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
        calc ((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) * ((8400 * ℓ : ℝ) + 1)
            ≤ (6 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          _ = (6 * (m : ℝ) + 1) ^ 3 := by ring
      have hface_exp := one_sub_c_tailHit_pow_le (ℓ := ℓ) hx_lo hx_hi
      have hG_env := G_le_envelope (by linarith : 0 < x) (by linarith : x < 1) hlam hU01 hU02 hV1 hV2 hW1 hW2
        (by rwa [← hu_eq]) (by rwa [← hu_eq]) (by rwa [← hv_eq]) (by rwa [← hv_eq])
      have hent_split := entropy_split_eq (by linarith : 0 < x) (by linarith : x < 1) hx_eq
      have hFG_eq : F_fn x + G_fn U0 V W x (lam0 * x * (1 - x)) = FG_fn lam0 U0 V W x := by
        unfold FG_fn G_fn g_fn D_fn
        have hua : u_of x (lam0 * x * (1 - x)) / x = au_fn lam0 x := by
          unfold u_of au_fn; field_simp [ne_of_gt (by linarith : 0 < x)]
        have hub : (1 - u_of x (lam0 * x * (1 - x))) / (1 - x) = bu_fn lam0 x := by
          unfold u_of bu_fn; field_simp [ne_of_gt (by linarith : 0 < 1 - x)]; ring
        have hva : v_of x (lam0 * x * (1 - x)) / x = av_fn lam0 x := by
          unfold v_of av_fn; field_simp [ne_of_gt (by linarith : 0 < x)]
        have hvb : (1 - v_of x (lam0 * x * (1 - x))) / (1 - x) = bv_fn lam0 x := by
          unfold v_of bv_fn; field_simp [ne_of_gt (by linarith : 0 < 1 - x)]; ring
        rw [hua, hub, hva, hvb]; ring
      have hg_eq : g_fn U0 V W x t =
          4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) + (3 / 5) * Real.log (S_fn U0 w)
          - 4 * u * Real.log V - 6 * v * Real.log W - (21 / 5) * w * Real.log U0
          + (2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u := by
        unfold g_fn; rw [← hu_eq, ← hv_eq, ← hw_eq]
      have hpauli_all :
          ((∑ S ∈ ΩOmit, qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) / (ΩOmit.card : ℝ)) *
          ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
              (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
              (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
                y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) /
            ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ))) *
          ((∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
              ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
                y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) /
            (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)) ≤
          (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * g_fn U0 V W x t) := by
        have h12 : _ * _ ≤ (Real.exp _) * (((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) * Real.exp _) :=
          mul_le_mul hE_sing hE_pair (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])
              (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])) (by positivity)) (Real.exp_pos _).le
        have h123 := mul_le_mul h12 hE_seven (div_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos]) (by positivity)) (by positivity)
        refine le_trans h123 ?_
        have heq_comb : Real.exp ((m : ℝ) * ((2 / 5) * u * Real.log qC + 6 * etaC * (invQC - 1) * u)) *
            (((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) *
              Real.exp ((m : ℝ) * (4 * Real.log (P_fn V W u v) + Real.log (R_fn W v) - 4 * u * Real.log V - 6 * v * Real.log W))) *
            (((8400 * ℓ : ℝ) + 1) * Real.exp ((m : ℝ) * ((3 / 5) * Real.log (S_fn U0 w) - (21 / 5) * w * Real.log U0))) =
            (((8000 * ℓ : ℝ) + 1) * ((12000 * ℓ : ℝ) + 1) * ((8400 * ℓ : ℝ) + 1)) *
            Real.exp ((m : ℝ) * g_fn U0 V W x t) := by
          have hrearr : ∀ a b c d e f : ℝ, a * (b * c * d) * (e * f) = (b * c * e) * (a * d * f) := fun _ _ _ _ _ _ => by ring
          rw [hrearr, ← Real.exp_add, ← Real.exp_add, hg_eq]; congr 2; ring
        rw [heq_comb]
        exact mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      calc _ ≤ (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * g_fn U0 V W x t) * (1 - cC * tailHit x) ^ (15800 * ℓ) :=
            mul_le_mul_of_nonneg_right hpauli_all hface_nn
        _ = (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * (g_fn U0 V W x t - H_fn x)) *
            (Real.exp ((m : ℝ) * H_fn x) * (1 - cC * tailHit x) ^ (15800 * ℓ)) := by
            rw [show (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * (g_fn U0 V W x t - H_fn x)) *
                (Real.exp ((m : ℝ) * H_fn x) * (1 - cC * tailHit x) ^ (15800 * ℓ)) =
                (6 * (m : ℝ) + 1) ^ 3 * (Real.exp ((m : ℝ) * (g_fn U0 V W x t - H_fn x)) * Real.exp ((m : ℝ) * H_fn x)) *
                (1 - cC * tailHit x) ^ (15800 * ℓ) by ring, ← Real.exp_add]
            congr 2; congr 1; ring
        _ ≤ (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * (g_fn U0 V W x t - H_fn x)) * Real.exp ((m : ℝ) * F_fn x) :=
            mul_le_mul_of_nonneg_left hface_exp (by positivity)
        _ = (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * (F_fn x + G_fn U0 V W x t - (2 / 5) * H_fn u - (3 / 5) * H_fn v)) := by
            rw [mul_assoc, ← Real.exp_add, ← mul_add]
            congr 2; congr 1
            unfold G_fn; rw [← hu_eq, ← hv_eq]; linarith [hent_split]
        _ ≤ (6 * (m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) * (-(2 / 5) * H_fn u - (3 / 5) * H_fn v - 1 / 10000)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left _ hm_rpos.le
            unfold B_fn at hB; linarith [hG_env, hFG_eq, hB]
    · -- High-x case: x ≥ 99/100
      push Not at hhigh
      rw [if_neg (not_lt.mpr hhigh)]
      have hsing_le : ∀ S ∈ ΩOmit,
          qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card ≤ qC ^ (768 * ℓ) := by
        intro S hS
        apply pow_le_pow_of_le_one qC_pos.le qC_lt_one.le
        have hSc : S.card = 12 * ℓ := (Finset.mem_powersetCard.mp hS).2
        have hsum_ge : 1980 * ℓ ≤ kA + kB := by
          have : (99 / 100 : ℝ) * m ≤ (kA + kB : ℝ) := (le_div_iff₀ hm_rpos).mp hhigh
          have : (1980 * ℓ : ℝ) ≤ (kA + kB : ℝ) := by simp only [m] at this; push_cast at this; linarith
          exact_mod_cast this
        have hkA_ge : 780 * ℓ ≤ kA := by omega
        have hcard_ge : kA - 12 * ℓ ≤ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card := by
          have h1 : (univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card ≤
              ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card + S.card := by
            calc _ ≤ (((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)) ∪ S).card := by
                  apply Finset.card_le_card; intro j hj; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and] at hj ⊢
                  by_cases hjs : j ∈ S; exact Or.inr hjs; exact Or.inl ⟨hjs, hj⟩
              _ ≤ _ := Finset.card_union_le _ _
          change kA ≤ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card + S.card at h1
          omega
        omega
      have h1 : (∑ S ∈ ΩOmit, qC ^ ((univ \ S).filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true)).card) / (ΩOmit.card : ℝ) ≤ qC ^ (768 * ℓ) := by
        calc _ ≤ (∑ _S ∈ ΩOmit, qC ^ (768 * ℓ)) / (ΩOmit.card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hsing_le) hΩO_rpos.le
          _ = qC ^ (768 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hΩO_rpos)]
      have hprod_ite_le : ∀ {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p],
          ∏ i ∈ s, (if p i then qC else 1) ≤ 1 := fun s p _ =>
        Finset.induction_on s (by simp) fun a t hat ih => by
          rw [Finset.prod_insert hat]
          exact mul_le_one₀ (by split_ifs <;> linarith [qC_lt_one])
            (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos]) ih
      have h2 : (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
            (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
              y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) /
          ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc _ ≤ ∑ _πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ _πB : Equiv.Perm (Fin (12000 * ℓ)), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                mul_le_one₀ (hprod_ite_le _ _)
                  (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])
                  (hprod_ite_le _ _)
          _ = _ := by simp
      have h3 : (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
              y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) /
          (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc _ ≤ ∑ _π7 : Equiv.Perm (Fin (8400 * ℓ)), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => hprod_ite_le _ _
          _ = _ := by simp
      have h4 : (1 - cC * tailHit x) ^ (15800 * ℓ) ≤ 1 :=
        pow_le_one₀ (by have := tailHit_le_one (by linarith) hx_hi; unfold cC; linarith)
          (by have := tailHit_nonneg (by linarith) hx_hi; unfold cC; linarith)
      have hpoly_ge : (1 : ℝ) ≤ (6 * (m : ℝ) + 1) ^ 3 := by
        have : (1 : ℝ) ≤ 6 * (m : ℝ) + 1 := by linarith
        exact one_le_pow₀ this
      have hnn1 : 0 ≤ (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
          (∏ k : Fin (8000 * ℓ), if (y (aVar (πA k)) != y (bVar (πB ⟨k.val, by omega⟩))) then qC else 1) *
          (∏ k : Fin (2000 * ℓ), if (y (bVar (πB ⟨8000 * ℓ + 2 * k.val, by omega⟩)) !=
            y (bVar (πB ⟨8000 * ℓ + 2 * k.val + 1, by omega⟩))) then qC else 1)) /
        ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) * (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])
            (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos])) (by positivity)
      have hnn2 : 0 ≤ (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
          ∏ k : Fin (1200 * ℓ), if (univ.filter (fun r : Fin 7 =>
            y (s7Var (π7 ⟨7 * k.val + r.val, by omega⟩)) = true)).card = 1 then qC else 1) /
        (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [qC_pos]) (by positivity)
      have hnn3 : 0 ≤ (1 - cC * tailHit x) ^ (15800 * ℓ) :=
        pow_nonneg (by have := tailHit_le_one (by linarith) hx_hi; unfold cC; linarith) _
      calc _ ≤ qC ^ (768 * ℓ) * 1 * 1 * 1 := by
            have h12 := mul_le_mul h1 h2 hnn1 (pow_nonneg qC_pos.le _)
            have h123 := mul_le_mul h12 h3 hnn2 (mul_nonneg (pow_nonneg qC_pos.le _) zero_le_one)
            exact mul_le_mul h123 h4 hnn3 (mul_nonneg (mul_nonneg (pow_nonneg qC_pos.le _) zero_le_one) zero_le_one)
        _ = 1 * qC ^ (768 * ℓ) := by ring
        _ ≤ (6 * (m : ℝ) + 1) ^ 3 * qC ^ (768 * ℓ) := mul_le_mul_of_nonneg_right hpoly_ge (pow_nonneg qC_pos.le _)
  -- Sum over all masks y ∈ Yset!
  have hEZ_le :
      (∑ S ∈ ΩOmit,
        ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
          ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
            ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF)
          / ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
             (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
             (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))))
      / (ΩOmit.card : ℝ) ≤ (240 * (140000 : ℝ) ^ 5) * Real.exp (-(1 / 20000) * (m : ℝ)) := by
    have hswap :
        (∑ S ∈ ΩOmit,
          ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
            ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
              ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF)
            / ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
               (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))))
        / (ΩOmit.card : ℝ) =
        ∑ y ∈ Yset,
          ((∑ S ∈ ΩOmit,
            ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
              ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
                ∑ ωF : ΩFace, wFace ωF *
                  (qC ^ (univ.filter (fun i : Fin (6 * U) => (mkPauli S πA πB π7 i).countP (fun j => y j) = 1)).card *
                   (1 - cC) ^ (univ.filter (fun i : Fin (8 * U) => (mkFace ωF i).countP (fun j => y j) = 1)).card))
              / ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
                 (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
                 (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))))
            / (ΩOmit.card : ℝ)) := by
      simp_rw [Zof, Finset.mul_sum, Finset.sum_comm (s := (univ : Finset ΩFace)),
        Finset.sum_comm (s := (univ : Finset (Equiv.Perm (Fin (8400 * ℓ))))),
        Finset.sum_comm (s := (univ : Finset (Equiv.Perm (Fin (12000 * ℓ))))),
        Finset.sum_comm (s := (univ : Finset (Equiv.Perm (Fin (8000 * ℓ))))),
        Finset.sum_div, Finset.sum_comm (s := ΩOmit)]
    rw [hswap]
    have hsum1 := Finset.sum_le_sum hE_mask_le
    rw [← Finset.mul_sum] at hsum1
    have hsplit : ∑ y ∈ Yset,
        (if (kA_of y + kB_of y : ℝ) / m < 99 / 100 then
          Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA_of y : ℝ) / (800 * ℓ))
            - (3 / 5) * H_fn ((kB_of y : ℝ) / (1200 * ℓ)) - 1 / 10000))
        else qC ^ (768 * ℓ)) ≤
        (∑ y ∈ Yset.filter (fun y => (kA_of y + kB_of y : ℝ) / m < 99 / 100),
          Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA_of y : ℝ) / (800 * ℓ))
            - (3 / 5) * H_fn ((kB_of y : ℝ) / (1200 * ℓ)) - 1 / 10000))) +
        (∑ _y ∈ Yset.filter (fun y => ¬ (kA_of y + kB_of y : ℝ) / m < 99 / 100), qC ^ (768 * ℓ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Yset (fun y => (kA_of y + kB_of y : ℝ) / m < 99 / 100)]
      apply add_le_add
      · apply Finset.sum_le_sum; intro y hy; rw [if_pos (mem_filter.mp hy).2]
      · apply Finset.sum_le_sum; intro y hy; rw [if_neg (mem_filter.mp hy).2]
    -- Bound the low/mid-x sum by grouping over (kA, kB)!
    have hlow_sum : ∑ y ∈ Yset.filter (fun y => (kA_of y + kB_of y : ℝ) / m < 99 / 100),
        Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA_of y : ℝ) / (800 * ℓ))
          - (3 / 5) * H_fn ((kB_of y : ℝ) / (1200 * ℓ)) - 1 / 10000)) ≤
        (6 * (m : ℝ) + 1) ^ 2 * Real.exp (-(1 / 10000) * (m : ℝ)) := by
      let Pset := (range (800 * ℓ + 1)) ×ˢ (range (1200 * ℓ + 1))
      have hmaps : ∀ y ∈ Yset.filter (fun y => (kA_of y + kB_of y : ℝ) / m < 99 / 100), (kA_of y, kB_of y) ∈ Pset := by
        intro y _; simp only [Pset, mem_product, mem_range]
        exact ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true))),
               Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true)))⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_card : ∀ p ∈ Pset,
          ((Yset.filter (fun y => (kA_of y + kB_of y : ℝ) / m < 99 / 100)).filter (fun y => (kA_of y, kB_of y) = p)).card ≤
            Nat.choose (800 * ℓ) p.1 * Nat.choose (1200 * ℓ) p.2 := by
        rintro ⟨kA, kB⟩ hp
        let ΩA := (univ : Finset (Fin (800 * ℓ))).powersetCard kA
        let ΩB := (univ : Finset (Fin (1200 * ℓ))).powersetCard kB
        calc _ ≤ (ΩA ×ˢ ΩB).card := by
              refine Finset.card_le_card_of_injOn
                (fun y => (univ.filter (fun j : Fin (800 * ℓ) => y ⟨j.val, by omega⟩ = true),
                           univ.filter (fun j : Fin (1200 * ℓ) => y ⟨800 * ℓ + j.val, by omega⟩ = true))) ?_ ?_
              · intro y hy; have heq := (mem_filter.mp hy).2
                simp only [Prod.mk.injEq] at heq
                simp only [ΩA, ΩB, Finset.mem_coe, mem_product, Finset.mem_powersetCard, subset_univ, true_and]
                exact ⟨heq.1, heq.2⟩
              · intro y1 _ y2 _ heq
                simp only [Prod.mk.injEq] at heq
                funext i
                by_cases hi : i.val < 800 * ℓ
                · have := Finset.ext_iff.mp heq.1 ⟨i.val, hi⟩; simp at this; exact this
                · have := Finset.ext_iff.mp heq.2 ⟨i.val - 800 * ℓ, by omega⟩
                  simp [show 800 * ℓ + (i.val - 800 * ℓ) = i.val by omega] at this; exact this
          _ = Nat.choose (800 * ℓ) kA * Nat.choose (1200 * ℓ) kB := by
              rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      calc ∑ p ∈ Pset, ∑ y ∈ (Yset.filter _).filter (fun y => (kA_of y, kB_of y) = p), _
          = ∑ p ∈ Pset, (((Yset.filter _).filter (fun y => (kA_of y, kB_of y) = p)).card : ℝ) *
              Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((p.1 : ℝ) / (800 * ℓ))
                - (3 / 5) * H_fn ((p.2 : ℝ) / (1200 * ℓ)) - 1 / 10000)) := by
            apply Finset.sum_congr rfl; intro p _
            calc _ = ∑ _y ∈ (Yset.filter _).filter (fun y => (kA_of y, kB_of y) = p),
                  Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((p.1 : ℝ) / (800 * ℓ))
                    - (3 / 5) * H_fn ((p.2 : ℝ) / (1200 * ℓ)) - 1 / 10000)) :=
                  Finset.sum_congr rfl fun y hy => by have h := (mem_filter.mp hy).2; rw [← h]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ Pset, Real.exp (-(1 / 10000) * (m : ℝ)) := by
            apply Finset.sum_le_sum; intro ⟨kA, kB⟩ hp
            simp only [Pset, mem_product, mem_range] at hp
            have hA_ent := choose_le_exp_entropy (n := 800 * ℓ) (k := kA) (by omega)
            have hB_ent := choose_le_exp_entropy (n := 1200 * ℓ) (k := kB) (by omega)
            have hch_le : ((Nat.choose (800 * ℓ) kA * Nat.choose (1200 * ℓ) kB : ℕ) : ℝ) ≤
                Real.exp ((m : ℝ) * ((2 / 5) * H_fn ((kA : ℝ) / (800 * ℓ)) + (3 / 5) * H_fn ((kB : ℝ) / (1200 * ℓ)))) := by
              rw [Nat.cast_mul]
              calc (Nat.choose (800 * ℓ) kA : ℝ) * Nat.choose (1200 * ℓ) kB
                  ≤ Real.exp ((800 * ℓ : ℕ) * H_fn ((kA : ℝ) / (800 * ℓ : ℕ))) *
                    Real.exp ((1200 * ℓ : ℕ) * H_fn ((kB : ℝ) / (1200 * ℓ : ℕ))) :=
                    mul_le_mul hA_ent hB_ent (Nat.cast_nonneg _) (Real.exp_pos _).le
                _ = Real.exp ((m : ℝ) * ((2 / 5) * H_fn ((kA : ℝ) / (800 * ℓ)) + (3 / 5) * H_fn ((kB : ℝ) / (1200 * ℓ)))) := by
                    rw [← Real.exp_add]; congr 1; simp only [m]; push_cast; ring
            calc _ ≤ ((Nat.choose (800 * ℓ) kA * Nat.choose (1200 * ℓ) kB : ℕ) : ℝ) *
                    Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA : ℝ) / (800 * ℓ)) - (3 / 5) * H_fn ((kB : ℝ) / (1200 * ℓ)) - 1 / 10000)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card (kA, kB) (by simp [Pset, hp])) (Real.exp_pos _).le
              _ ≤ Real.exp ((m : ℝ) * ((2 / 5) * H_fn ((kA : ℝ) / (800 * ℓ)) + (3 / 5) * H_fn ((kB : ℝ) / (1200 * ℓ)))) *
                    Real.exp ((m : ℝ) * (-(2 / 5) * H_fn ((kA : ℝ) / (800 * ℓ)) - (3 / 5) * H_fn ((kB : ℝ) / (1200 * ℓ)) - 1 / 10000)) :=
                  mul_le_mul_of_nonneg_right hch_le (Real.exp_pos _).le
              _ = Real.exp (-(1 / 10000) * (m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = (Pset.card : ℝ) * Real.exp (-(1 / 10000) * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (m : ℝ) + 1) ^ 2 * Real.exp (-(1 / 10000) * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            simp only [Pset, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hA_le : (800 * ℓ : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
            have hB_le : (1200 * ℓ : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by simp only [m]; push_cast; linarith
            rw [sq]; exact mul_le_mul hA_le hB_le (by positivity) (by positivity)
    -- Bound the high-x sum by grouping over total weight k ≥ 1980*ℓ!
    have hhigh_sum : ∑ _y ∈ Yset.filter (fun y => ¬ (kA_of y + kB_of y : ℝ) / m < 99 / 100), qC ^ (768 * ℓ) ≤
        (6 * (m : ℝ) + 1) ^ 2 * Real.exp (-(1 / 10000) * (m : ℝ)) := by
      have hmaps : ∀ y ∈ Yset.filter (fun y => ¬ (kA_of y + kB_of y : ℝ) / m < 99 / 100),
          (univ.filter (fun j : Fin m => y j = true)).card ∈ Icc (1980 * ℓ) m := by
        intro y hy
        have hnot := (mem_filter.mp hy).2
        push Not at hnot
        have hge : 1980 * ℓ ≤ kA_of y + kB_of y := by
          have : (99 / 100 : ℝ) * m ≤ (kA_of y + kB_of y : ℝ) := (le_div_iff₀ hm_rpos).mp hnot
          have : (1980 * ℓ : ℝ) ≤ (kA_of y + kB_of y : ℝ) := by simp only [m] at this; push_cast at this; linarith
          exact_mod_cast this
        rw [mem_Icc, hk_sum y]
        exact ⟨hge, by rw [← hk_sum y]; simpa using Finset.card_le_univ (univ.filter (fun j : Fin m => y j = true))⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_le : ∀ k ∈ Icc (1980 * ℓ) m,
          ∑ _y ∈ (Yset.filter (fun y => ¬ (kA_of y + kB_of y : ℝ) / m < 99 / 100)).filter (fun y => (univ.filter (fun j : Fin m => y j = true)).card = k), qC ^ (768 * ℓ) ≤
            Real.exp (-(1 / 10000) * (m : ℝ)) := by
        intro k hk
        have hkm : k ≤ m := (mem_Icc.mp hk).2
        have hk_ge : 1980 * ℓ ≤ k := (mem_Icc.mp hk).1
        have hcard_le : ((Yset.filter (fun y => ¬ (kA_of y + kB_of y : ℝ) / m < 99 / 100)).filter (fun y => (univ.filter (fun j : Fin m => y j = true)).card = k)).card ≤ Nat.choose m k := by
          calc _ ≤ ((univ : Finset (Fin m)).powersetCard k).card := by
                refine Finset.card_le_card_of_injOn (fun y => univ.filter (fun j : Fin m => y j = true)) ?_ ?_
                · intro y hy; simp only [Finset.mem_coe, Finset.mem_powersetCard, subset_univ, true_and]; exact (mem_filter.mp hy).2
                · intro y1 _ y2 _ heq; funext j; have := Finset.ext_iff.mp heq j; simp at this; exact this
            _ = Nat.choose m k := by rw [Finset.card_powersetCard, card_univ, Fintype.card_fin]
        have hH_le : H_fn ((k : ℝ) / m) ≤ H_fn (99 / 100) := by
          have hk_r : (1980 * ℓ : ℝ) ≤ k := by exact_mod_cast hk_ge
          have hℓ_nn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
          apply H_fn_anti_on_half_one ⟨by norm_num, by norm_num⟩ ⟨?_, (div_le_one hm_rpos).mpr (by exact_mod_cast hkm)⟩ ?_
          · rw [div_le_div_iff₀ (by norm_num) hm_rpos]; simp only [m]; push_cast; linarith
          · rw [div_le_div_iff₀ (by norm_num) hm_rpos]; simp only [m]; push_cast; linarith
        have hq_exp : qC ^ (768 * ℓ) = Real.exp ((m : ℝ) * ((384 / 1000) * Real.log qC)) := by
          rw [← Real.exp_log (pow_pos qC_pos (768 * ℓ)), Real.log_pow]; congr 1
          simp only [m]; push_cast; ring
        rw [Finset.sum_const, nsmul_eq_mul, hq_exp]
        calc _ ≤ (Nat.choose m k : ℝ) * Real.exp ((m : ℝ) * ((384 / 1000) * Real.log qC)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.exp_pos _).le
          _ ≤ Real.exp ((m : ℝ) * H_fn ((k : ℝ) / m)) * Real.exp ((m : ℝ) * ((384 / 1000) * Real.log qC)) :=
              mul_le_mul_of_nonneg_right (choose_le_exp_entropy hkm) (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * (H_fn ((k : ℝ) / m) + (384 / 1000) * Real.log qC)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 / 10000) * (m : ℝ)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [hH_le, high_x_exponent_le, hm_rpos]
      calc ∑ k ∈ Icc (1980 * ℓ) m, _ ≤ ∑ _k ∈ Icc (1980 * ℓ) m, Real.exp (-(1 / 10000) * (m : ℝ)) :=
            Finset.sum_le_sum hfib_le
        _ = ((Icc (1980 * ℓ) m).card : ℝ) * Real.exp (-(1 / 10000) * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (m : ℝ) + 1) ^ 2 * Real.exp (-(1 / 10000) * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have h1 : (Icc (1980 * ℓ) m).card ≤ m + 1 := by simp [Nat.card_Icc]
            have h2 : ((m + 1 : ℕ) : ℝ) ≤ (6 * (m : ℝ) + 1) ^ 2 := by push_cast; nlinarith
            exact le_trans (by exact_mod_cast h1) h2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hpoly := poly_exp_le hm1
    calc _ ≤ (6 * (m : ℝ) + 1) ^ 3 * (2 * (6 * (m : ℝ) + 1) ^ 2 * Real.exp (-(1 / 10000) * (m : ℝ))) :=
          le_trans hsum1 (mul_le_mul_of_nonneg_left (by linarith [hsplit, hlow_sum, hhigh_sum]) (by positivity))
      _ = 2 * ((6 * (m : ℝ) + 1) ^ 5 * Real.exp (-(1 / 10000) * (m : ℝ))) := by ring
      _ ≤ 2 * ((240 * (140000 : ℝ) ^ 5 / 2) * Real.exp (-(1 / 20000) * (m : ℝ))) := by linarith
      _ = (240 * (140000 : ℝ) ^ 5) * Real.exp (-(1 / 20000) * (m : ℝ)) := by ring
  -- Extract a single deterministic realization by applying `exists_le_of_weighted_sum_le` 5 times!
  set B := (240 * (140000 : ℝ) ^ 5) * Real.exp (-(1 / 20000) * (m : ℝ))
  have hS_ex : ∃ S : Finset (Fin (800 * ℓ)),
      (∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
        ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
      ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
       (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
       (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)) ≤ B := by
    apply exists_le_of_weighted_sum_le wOmit _ B
    · intro S; unfold wOmit
      by_cases hS : S ∈ ΩOmit
      · rw [if_pos hS]; exact div_nonneg zero_le_one hΩO_rpos.le
      · rw [if_neg hS]
    · have hflt : univ.filter (fun S => S ∈ ΩOmit) = ΩOmit := by ext S; simp
      have hsum_w : ∑ S : Finset (Fin (800 * ℓ)), wOmit S = ∑ _S ∈ ΩOmit, (1 / (ΩOmit.card : ℝ)) := by
        simp only [wOmit, ← Finset.sum_filter, hflt]
      rw [hsum_w, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hΩO_rpos)]
    · have hflt : univ.filter (fun S => S ∈ ΩOmit) = ΩOmit := by ext S; simp
      calc ∑ S : Finset (Fin (800 * ℓ)), wOmit S *
              ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
                ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
               ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)))
          = ∑ S : Finset (Fin (800 * ℓ)), if S ∈ ΩOmit then (1 / (ΩOmit.card : ℝ)) *
              ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
                ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
               ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ))) else 0 := by
              apply Finset.sum_congr rfl; intro S _; unfold wOmit; split_ifs <;> ring
        _ = (∑ S ∈ ΩOmit,
              ((∑ πA : Equiv.Perm (Fin (8000 * ℓ)), ∑ πB : Equiv.Perm (Fin (12000 * ℓ)),
                ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
               ((Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
                (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)))) / (ΩOmit.card : ℝ) := by
              rw [← Finset.sum_filter, hflt, ← Finset.mul_sum]; ring
        _ ≤ B := hEZ_le
  obtain ⟨S, hS⟩ := hS_ex
  have hcA : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) := Nat.cast_pos.mpr Fintype.card_pos
  have hcB : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) := Nat.cast_pos.mpr Fintype.card_pos
  have hc7 : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) := Nat.cast_pos.mpr Fintype.card_pos
  have hπA_ex : ∃ πA : Equiv.Perm (Fin (8000 * ℓ)),
      (∑ πB : Equiv.Perm (Fin (12000 * ℓ)), ∑ π7 : Equiv.Perm (Fin (8400 * ℓ)),
        ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
      ((Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ) *
       (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)) ≤ B := by
    apply exists_le_of_weighted_sum_le (fun _ => 1 / (Fintype.card (Equiv.Perm (Fin (8000 * ℓ))) : ℝ)) _ B
    · intro _; exact div_nonneg zero_le_one hcA.le
    · simp [ne_of_gt hcA]
    · rw [← Finset.mul_sum, ← Finset.sum_div]
      convert hS using 1; field_simp [ne_of_gt hcA, ne_of_gt hcB, ne_of_gt hc7]
  obtain ⟨πA, hπA⟩ := hπA_ex
  have hπB_ex : ∃ πB : Equiv.Perm (Fin (12000 * ℓ)),
      (∑ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF) /
      (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ) ≤ B := by
    apply exists_le_of_weighted_sum_le (fun _ => 1 / (Fintype.card (Equiv.Perm (Fin (12000 * ℓ))) : ℝ)) _ B
    · intro _; exact div_nonneg zero_le_one hcB.le
    · simp [ne_of_gt hcB]
    · rw [← Finset.mul_sum, ← Finset.sum_div]
      convert hπA using 1; field_simp [ne_of_gt hcB, ne_of_gt hc7]
  obtain ⟨πB, hπB⟩ := hπB_ex
  have hπ7_ex : ∃ π7 : Equiv.Perm (Fin (8400 * ℓ)), ∑ ωF : ΩFace, wFace ωF * Zof S πA πB π7 ωF ≤ B := by
    apply exists_le_of_weighted_sum_le (fun _ => 1 / (Fintype.card (Equiv.Perm (Fin (8400 * ℓ))) : ℝ)) _ B
    · intro _; exact div_nonneg zero_le_one hc7.le
    · simp [ne_of_gt hc7]
    · rw [← Finset.mul_sum]
      convert hπB using 1; ring
  obtain ⟨π7, hπ7⟩ := hπ7_ex
  have hωF_ex : ∃ ωF : ΩFace, Zof S πA πB π7 ωF ≤ B := by
    apply exists_le_of_weighted_sum_le wFace _ B
    · intro ωF; exact Finset.prod_nonneg fun i _ => faceWt_nonneg m (ωF i)
    · simp only [wFace]; rw [← Fintype.prod_sum, faceWt_sum_eq_one hm_pos, Finset.prod_const_one]
    · exact hπ7
  obtain ⟨ωF, hωF⟩ := hωF_ex
  refine ⟨mkPauli S πA πB π7, mkFace ωF, hlen_pauli S πA πB π7, hlen_face ωF, ?_⟩
  simpa only [Zof, Yset, qC, one_sub_cC] using hωF


end PC000294.Density
end


-- ===== Main Assembly: PC000294.exactRank_improvedUpperExponent =====
/-! ## Section 5: Main assembly proving `PC000294.exactRank_improvedUpperExponent` -/

namespace PC000294

open scoped BigOperators
open Polynomial

set_option autoImplicit false

private lemma faceAlpha_stab_eq_face : Stab.faceAlpha = Face.faceAlpha := rfl
private lemma faceAlpha_stab_eq_trace : Stab.faceAlpha = Trace.faceAlpha := rfl
private lemma pauliRoot_stab_eq_trace : Stab.pauliRoot = Trace.pauliRoot := rfl
private lemma faceSlope_stab_eq_trace : Stab.faceSlope = Trace.faceSlope := rfl

private lemma commonListLen_add_le_pow (n r : ℕ) :
    Stab.commonListLen (n + r) ≤ 2 ^ r * Stab.commonListLen n :=
  Stab.commonListLen_add_le n r

private lemma hasCommonList_of_family {N : ℕ} {ι : Type} [Fintype ι]
    (K : ι → ℕ) (stab : (α : ι) → Fin (K α) → QubitVector N)
    (poly : (α : ι) → Fin (K α) → Fin (N + 1) → ℂ)
    (hst : ∀ α j, IsStabilizer (stab α j))
    (hexp : ∀ (x : BitString N) (d : Fin (N + 1)),
      Stab.dickeVec N d.val x = ∑ α : ι, ∑ j : Fin (K α), poly α j d * stab α j x) :
    Stab.HasCommonList N (∑ α : ι, K α) := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsum : ∑ i : Fin (Fintype.card ι), K (eι i) = ∑ α : ι, K α :=
    Fintype.sum_equiv eι (fun i => K (eι i)) K (fun _ => rfl)
  let eTot : Fin (∑ α : ι, K α) ≃ Σ i : Fin (Fintype.card ι), Fin (K (eι i)) :=
    (finCongr hsum.symm).trans finSigmaFinEquiv.symm
  refine ⟨fun idx => stab (eι (eTot idx).1) (eTot idx).2,
          fun idx d => poly (eι (eTot idx).1) (eTot idx).2 d,
          fun idx => hst _ _,
          fun x d => ?_⟩
  rw [hexp x d]
  have h1 := Fintype.sum_equiv eTot.symm
    (fun p : Σ i : Fin (Fintype.card ι), Fin (K (eι i)) =>
      poly (eι p.1) p.2 d * stab (eι p.1) p.2 x)
    (fun idx : Fin (∑ α : ι, K α) =>
      poly (eι (eTot idx).1) (eTot idx).2 d * stab (eι (eTot idx).1) (eTot idx).2 x)
    (fun p => by rw [eTot.apply_symm_apply])
  rw [← h1, Fintype.sum_sigma]
  exact (Fintype.sum_equiv eι (fun i => ∑ j : Fin (K (eι i)), poly (eι i) j d * stab (eι i) j x)
    (fun α => ∑ j : Fin (K α), poly α j d * stab α j x) (fun _ => rfl)).symm

private lemma exists_good_xs (N : ℕ) :
    ∃ xs : Fin (N + 1) → ℂ, Function.Injective xs ∧
      ∀ i : Fin (N + 1), Trace.badPoly.eval (xs i) ≠ 0 := by
  let bad := Trace.badPoly.roots.toFinset
  let M : ℕ := bad.sup (fun z : ℂ => Nat.ceil ‖z‖) + 1
  refine ⟨fun i => ((M + i.val : ℕ) : ℂ), ?_, ?_⟩
  · intro i j h
    dsimp only at h
    have : M + i.val = M + j.val := by exact_mod_cast h
    exact Fin.ext (by omega)
  · intro i hev
    have hmem : ((M + i.val : ℕ) : ℂ) ∈ bad :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots Trace.badPoly_ne_zero).mpr hev)
    have hle : Nat.ceil ‖((M + i.val : ℕ) : ℂ)‖ ≤ bad.sup (fun z : ℂ => Nat.ceil ‖z‖) :=
      Finset.le_sup (f := fun z : ℂ => Nat.ceil ‖z‖) hmem
    have hnorm : ‖((M + i.val : ℕ) : ℂ)‖ = ((M + i.val : ℕ) : ℝ) := Complex.norm_natCast _
    rw [hnorm, Nat.ceil_natCast] at hle
    omega

private lemma faceRoot_eq_scaled_clifford (idx : Fin 8) :
    ∃ (c : ℂ), c ≠ 0 ∧
      ∀ b : Bool,
        (if b then Trace.faceRoot idx else 1 - 2 * Trace.faceRoot idx) =
        c * ∑ y : BitString 1,
          Stab.faceClifford idx (fun _ => b) y * Stab.singleVec 1 Stab.faceAlpha y := by
  rcases Stab.faceSlope_pair_eq_clifford idx with ⟨c₀, hc₀, heq⟩
  have hd : 1 + 2 * Trace.faceSlope idx ≠ 0 := Trace.faceSlope_denom_ne_zero idx
  refine ⟨(1 + 2 * Trace.faceSlope idx)⁻¹ * c₀⁻¹,
          mul_ne_zero (inv_ne_zero hd) (inv_ne_zero hc₀), fun b => ?_⟩
  have hcl : ∑ y : BitString 1,
      Stab.faceClifford idx (fun _ => b) y * Stab.singleVec 1 Stab.faceAlpha y =
      c₀ * (if b then Stab.faceSlope idx else 1) := by
    have := congr_fun heq (fun _ => b)
    simpa using this
  rw [hcl]
  have hc_cancel : ((1 + 2 * Trace.faceSlope idx)⁻¹ * c₀⁻¹) * (c₀ * (if b then Stab.faceSlope idx else 1)) =
      (1 + 2 * Trace.faceSlope idx)⁻¹ * (if b then Stab.faceSlope idx else 1) := by
    calc _ = (1 + 2 * Trace.faceSlope idx)⁻¹ * (c₀⁻¹ * c₀) * (if b then Stab.faceSlope idx else 1) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc₀, mul_one]
  rw [hc_cancel]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    change 1 - 2 * (Trace.faceSlope idx / (1 + 2 * Trace.faceSlope idx)) = (1 + 2 * Trace.faceSlope idx)⁻¹
    field_simp [hd]; ring
  · simp only [↓reduceIte]
    change Trace.faceSlope idx / (1 + 2 * Trace.faceSlope idx) = (1 + 2 * Trace.faceSlope idx)⁻¹ * Trace.faceSlope idx
    rw [div_eq_inv_mul]

private lemma spinor_eq_prod {N : ℕ} (u v : ℂ) (x : BitString N) :
    (1 - 2 * (0 : ℂ)) = 1 ∧
      (∏ s : Fin N, if x s then v else u) =
        u ^ (N - Stab.hammingWeight x) * v ^ Stab.hammingWeight x := by
  refine ⟨by norm_num, ?_⟩
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcomp : (Finset.univ.filter (fun q : Fin N => ¬ x q = true)).card = N - Stab.hammingWeight x := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun q : Fin N => x q = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold Stab.hammingWeight; omega
  rw [hcomp, mul_comm]; rfl

private lemma spinor_eq_prod_ring {R : Type*} [CommRing R] {N : ℕ} (u v : R) (x : BitString N) :
    (∏ s : Fin N, if x s then v else u) =
      u ^ (N - Stab.hammingWeight x) * v ^ Stab.hammingWeight x := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcomp : (Finset.univ.filter (fun q : Fin N => ¬ x q = true)).card = N - Stab.hammingWeight x := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun q : Fin N => x q = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold Stab.hammingWeight; omega
  rw [hcomp, mul_comm]; rfl

private lemma hammingWeight_le {N : ℕ} (x : BitString N) : Stab.hammingWeight x ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma poly_to_ps_eval {n : ℕ} (p : Polynomial ℂ) :
    (p : PowerSeries ℂ).coeff n = p.coeff n := by
  exact Polynomial.coeff_coe p n

private lemma exists_mask_step_bound
    (C_F C_Z ε_m : ℝ) (hCF : 0 < C_F) (hCZ : 0 < C_Z) (hεm : 0 < ε_m) :
    ∃ ℓ₀ : ℕ, 17 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ((27972 * ℓ + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F * C_Z *
        Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(ε_m / 14) * ((27972 * ℓ : ℕ) : ℝ)) := by
  let C : ℝ := 7 * (24 : ℝ) ^ 5 * C_F * C_Z
  have hC_pos : 0 < C := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  let ℓ₀ : ℕ := max 17 (Nat.ceil (C * 27973 / (2 * ε_m ^ 2)) + 1)
  refine ⟨ℓ₀, le_max_left _ _, fun ℓ hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ_big : C * 27973 / (2 * ε_m ^ 2) ≤ (ℓ : ℝ) := by
    have h1 : Nat.ceil (C * 27973 / (2 * ε_m ^ 2)) ≤ ℓ := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hpoly_le : ((27972 * ℓ + 1 : ℕ) : ℝ) * C ≤ Real.exp (2 * ε_m * (ℓ : ℝ)) := by
    have hx_nn : 0 ≤ 2 * ε_m * (ℓ : ℝ) := by positivity
    have hquad : (2 * ε_m * (ℓ : ℝ)) ^ 2 / 2 ≤ Real.exp (2 * ε_m * (ℓ : ℝ)) := by
      have hs := Real.sum_le_exp_of_nonneg hx_nn 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hs
      linarith
    have h1 : ((27972 * ℓ + 1 : ℕ) : ℝ) * C ≤ C * 27973 * (ℓ : ℝ) := by
      have hcast : ((27972 * ℓ + 1 : ℕ) : ℝ) = 27972 * (ℓ : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith
    have h2 : C * 27973 * (ℓ : ℝ) ≤ 2 * ε_m ^ 2 * (ℓ : ℝ) ^ 2 := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε_m ^ 2)).mp hℓ_big
      nlinarith
    have h3 : 2 * ε_m ^ 2 * (ℓ : ℝ) ^ 2 = (2 * ε_m * (ℓ : ℝ)) ^ 2 / 2 := by ring
    linarith
  have hexp_cmp :
      Real.exp (2 * ε_m * (ℓ : ℝ)) * Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(ε_m / 14) * ((27972 * ℓ : ℕ) : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hc1 : ((2000 * ℓ : ℕ) : ℝ) = 2000 * (ℓ : ℝ) := by push_cast; ring
    have hc2 : ((27972 * ℓ : ℕ) : ℝ) = 27972 * (ℓ : ℝ) := by push_cast; ring
    rw [hc1, hc2]
    have hpos : 0 < ε_m * (ℓ : ℝ) := by positivity
    nlinarith [hlog2_lt1, hpos]
  calc ((27972 * ℓ + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F * C_Z *
          Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ))
      = (((27972 * ℓ + 1 : ℕ) : ℝ) * C) * Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ)) := by
          dsimp [C]; ring
    _ ≤ Real.exp (2 * ε_m * (ℓ : ℝ)) * Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_le (le_of_lt (Real.exp_pos _))
    _ ≤ (2 : ℝ) ^ (-(ε_m / 14) * ((27972 * ℓ : ℕ) : ℝ)) := hexp_cmp

theorem exactRank_improvedUpperExponent :
    ∃ (a : ℝ) (n₀ : ℕ),
      0 ≤ a ∧
      a < Real.log 3 / (4 * Real.log 2) ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∃ k : ℕ, HasStabilizerExpansion (hadamardMagicPower n) k ∧
          (k : ℝ) ≤ (2 : ℝ) ^ (a * (n : ℝ)) := by
  let b : ℝ := Real.log (25 / 19 : ℝ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_pos : 0 < b := div_pos (Real.log_pos (by norm_num)) hlog2
  have hb_lt : b < Real.log 3 / (4 * Real.log 2) := by
    dsimp [b]
    rw [div_lt_div_iff₀ hlog2 (by positivity)]
    have h4 : 4 * Real.log (25 / 19 : ℝ) = Real.log ((25 / 19 : ℝ) ^ 4) := by
      rw [Real.log_pow]; norm_num
    have hlt : Real.log ((25 / 19 : ℝ) ^ 4) < Real.log 3 :=
      Real.log_lt_log (by positivity) (by norm_num)
    nlinarith
  have h2negb : (2 : ℝ) ^ (-b) = 19 / 25 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 * -b = -Real.log (25 / 19 : ℝ) := by
      dsimp [b]; field_simp [ne_of_gt hlog2]
    rw [hmul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rcases Face.face_hasStabilizerExpansion with ⟨C_F, hCF, hface_exp⟩
  rcases Density.exists_good_mask_layout with ⟨ε_m, C_Z, hεm, hCZ, hmask_layout⟩
  rcases exists_mask_step_bound C_F C_Z ε_m hCF hCZ hεm with ⟨ℓ₀, hℓ₀_ge, hℓ_bound⟩
  let d : ℕ := 27972
  let K₀ : ℕ := 5 * 2001
  let θ : ℝ := 2 / 7
  let ε : ℝ := ε_m / 14
  have hrec := Rec.rate_of_recursion
    (fun n => (Stab.commonListLen n : ℝ)) d K₀ θ b ε
    (by omega) (by omega) (by norm_num) (by norm_num) hb_pos (by positivity)
    (by exact_mod_cast Stab.commonListLen_zero)
    (fun n => by exact_mod_cast Stab.commonListLen_pos n)
    (fun q r _ => by
      have h := commonListLen_add_le_pow (d * q) r
      exact_mod_cast h)
    (d * ℓ₀)
    (fun ℓ hℓ_ge => by
      have hℓ_ge0 : ℓ₀ ≤ ℓ := by
        dsimp [d] at hℓ_ge; omega
      have hℓ17 : 17 ≤ ℓ := le_trans hℓ₀_ge hℓ_ge0
      let m : ℕ := 2000 * ℓ
      let aMask : ℕ := ℓ
      let U : ℕ := 1998 * ℓ
      let N : ℕ := d * ℓ
      let M : ℕ := U + 17
      have hN_eq : N = 14 * U := by dsimp [N, d, U]; ring
      have hM_ge1 : 1 ≤ M := by omega
      have ha1 : 1 ≤ aMask := by omega
      have ham : aMask ≤ m := by dsimp [aMask, m]; omega
      have hM_le_ma : M ≤ m - aMask := by dsimp [M, U, m, aMask]; omega
      have hU1 : 1 ≤ U := by dsimp [U]; omega
      let maskSet : Finset (Fin m → Bool) :=
        Finset.univ.filter (fun y : Fin m → Bool => aMask ≤ Rec.maskWeight y)
      rcases hmask_layout ℓ (by omega) with ⟨pauliRows, faceRows, hpLen, hfLen, hZbound⟩
      rcases exists_good_xs N with ⟨xs, hxs_inj, hxs_good⟩
      rcases Rec.input_lagrange_dicke N xs hxs_inj with ⟨wLag, hwLag⟩
      rcases Rec.hermite_eval_at_zero M hM_ge1 with ⟨wHerm, hwHerm⟩
      -- Register decomposition of `Fin N`
      let eReg : (Σ i : Fin 5, Fin (Trace.regWidth U i)) ≃ Fin N :=
        finSigmaFinEquiv.trans (finCongr (by rw [Trace.sum_regWidth U, hN_eq]))
      let regOf (s : Fin N) : Fin 5 := (eReg.symm s).1
      -- Partition `Fin N` into Pauli sites (`6*U`) and Face sites (`8*U`) for each `node : Fin 7`
      have hPauliCard : ∀ node : Fin 7,
          (Finset.univ.filter (fun s : Fin N => node ∈ Trace.pauliNodes (regOf s))).card = 6 * U := by
        intro node
        have hbij :
            (Finset.univ.filter (fun s : Fin N => node ∈ Trace.pauliNodes (regOf s))).card =
            (Finset.univ.filter (fun p : Σ i : Fin 5, Fin (Trace.regWidth U i) =>
              node ∈ Trace.pauliNodes p.1)).card :=
          Finset.card_bij (fun s _ => eReg.symm s)
            (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
            (fun _ _ _ _ h => eReg.symm.injective h)
            (fun p hp => ⟨eReg p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [regOf] using (Finset.mem_filter.mp hp).2⟩, eReg.symm_apply_apply p⟩)
        rw [hbij]
        have hsum :
            (Finset.univ.filter (fun p : Σ i : Fin 5, Fin (Trace.regWidth U i) =>
              node ∈ Trace.pauliNodes p.1)).card =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => node ∈ Trace.pauliNodes i),
              Trace.regWidth U i := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : node ∈ Trace.pauliNodes i <;> simp [hi]
        rw [hsum, Trace.sum_pauli_width U node]
      have hFaceCard : ∀ node : Fin 7,
          (Finset.univ.filter (fun s : Fin N => node ∉ Trace.pauliNodes (regOf s))).card = 8 * U := by
        intro node
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin N))) (p := fun s => node ∈ Trace.pauliNodes (regOf s))
        rw [hPauliCard node, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      let ePauli (node : Fin 7) :
          {s : Fin N // node ∈ Trace.pauliNodes (regOf s)} ≃ Fin (6 * U) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hPauliCard node)
      let eFace (node : Fin 7) :
          {s : Fin N // node ∉ Trace.pauliNodes (regOf s)} ≃ Fin (8 * U) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hFaceCard node)
      let rowOf (node : Fin 7) (s : Fin N) : List (Fin m) :=
        if h : node ∈ Trace.pauliNodes (regOf s) then pauliRows (ePauli node ⟨s, h⟩)
        else faceRows (eFace node ⟨s, h⟩)
      have hrow_len : ∀ node s, (rowOf node s).length ≤ 2000 := fun node s => by
        dsimp [rowOf]; split_ifs with h
        · exact le_trans (hpLen _) (by norm_num)
        · exact hfLen _
      -- Fixed Pauli / Face counts for `(node, y)`
      let fP (node : Fin 7) (y : Fin m → Bool) : ℕ :=
        (Finset.univ.filter (fun s : Fin N =>
          node ∈ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)).card
      let fF (node : Fin 7) (y : Fin m → Bool) : ℕ :=
        (Finset.univ.filter (fun s : Fin N =>
          node ∉ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)).card
      have hfP_eq : ∀ node y,
          fP node y = (Finset.univ.filter (fun i : Fin (6 * U) =>
            (pauliRows i).countP (fun p => y p) = 1)).card := by
        intro node y
        refine Finset.card_bij (fun s hs => ePauli node ⟨s, (Finset.mem_filter.mp hs).2.1⟩)
          (fun s hs => by
            rcases (Finset.mem_filter.mp hs).2 with ⟨hP, hcnt⟩
            simp only [rowOf, dite_eq_left hP] at hcnt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt⟩)
          (fun s₁ hs₁ s₂ hs₂ h => by
            have := (ePauli node).injective h
            exact congr_arg Subtype.val this)
          (fun i hi => by
            let s := (ePauli node).symm i
            refine ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, ?_⟩, ?_⟩
            · simp only [rowOf, dite_eq_left s.2]
              have hval : ePauli node s = i := (ePauli node).apply_symm_apply i
              rw [show (⟨s.1, s.2⟩ : {s : Fin N // node ∈ Trace.pauliNodes (regOf s)}) = s from rfl, hval]
              exact (Finset.mem_filter.mp hi).2
            · exact (ePauli node).apply_symm_apply i)
      have hfF_eq : ∀ node y,
          fF node y = (Finset.univ.filter (fun i : Fin (8 * U) =>
            (faceRows i).countP (fun p => y p) = 1)).card := by
        intro node y
        refine Finset.card_bij (fun s hs => eFace node ⟨s, (Finset.mem_filter.mp hs).2.1⟩)
          (fun s hs => by
            rcases (Finset.mem_filter.mp hs).2 with ⟨hF, hcnt⟩
            simp only [rowOf, dite_eq_right hF] at hcnt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt⟩)
          (fun s₁ hs₁ s₂ hs₂ h => by
            have := (eFace node).injective h
            exact congr_arg Subtype.val this)
          (fun i hi => by
            let s := (eFace node).symm i
            refine ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, ?_⟩, ?_⟩
            · simp only [rowOf, dite_eq_right s.2]
              have hval : eFace node s = i := (eFace node).apply_symm_apply i
              rw [show (⟨s.1, s.2⟩ : {s : Fin N // node ∉ Trace.pauliNodes (regOf s)}) = s from rfl, hval]
              exact (Finset.mem_filter.mp hi).2
            · exact (eFace node).apply_symm_apply i)
      -- Face stabilizer expansion length choices
      choose kFace hkFace_exp hkFace_le using hface_exp
      -- Moving group decomposition indexed by `Fin K₀` (`Fin 5 × Fin 2001`)
      let eGrp : Fin K₀ ≃ Fin 5 × Fin 2001 := finProdFinEquiv.symm
      let sz (node : Fin 7) (y : Fin m → Bool) (r : Fin K₀) : ℕ :=
        (Finset.univ.filter (fun s : Fin N =>
          (rowOf node s).countP (fun p => y p) ≠ 1 ∧
          regOf s = (eGrp r).1 ∧
          (rowOf node s).countP (fun p => y p) = (eGrp r).2.val)).card
      have hsz_le : ∀ node y r, sz node y r ≤ 4 * U := fun node y r => by
        have hsub : (Finset.univ.filter (fun s : Fin N =>
            (rowOf node s).countP (fun p => y p) ≠ 1 ∧
            regOf s = (eGrp r).1 ∧
            (rowOf node s).countP (fun p => y p) = (eGrp r).2.val)) ⊆
            Finset.univ.filter (fun s : Fin N => regOf s = (eGrp r).1) :=
          fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2.1⟩
        have hcard_reg : (Finset.univ.filter (fun s : Fin N => regOf s = (eGrp r).1)).card =
            Trace.regWidth U (eGrp r).1 := by
          refine (Finset.card_bij (fun s hs =>
              (eReg.symm s).2.cast (congr_arg (Trace.regWidth U) (Finset.mem_filter.mp hs).2))
            (fun _ _ => Finset.mem_univ _)
            (fun s₁ hs₁ s₂ hs₂ h => by
              apply eReg.symm.injective
              have h1 : (eReg.symm s₁).1 = (eGrp r).1 := (Finset.mem_filter.mp hs₁).2
              have h2 : (eReg.symm s₂).1 = (eGrp r).1 := (Finset.mem_filter.mp hs₂).2
              exact Sigma.ext (h1.trans h2.symm) (by
                have hval : (eReg.symm s₁).2.val = (eReg.symm s₂).2.val := by
                  have := congr_arg Fin.val h; simpa using this
                exact Fin.heq_ext_iff (congr_arg (Trace.regWidth U) (h1.trans h2.symm)) |>.mpr hval))
            (fun q _ => by
              refine ⟨eReg ⟨(eGrp r).1, q⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (eReg.symm (eReg ⟨(eGrp r).1, q⟩)).1 = (eGrp r).1; rw [eReg.symm_apply_apply]⟩,
                ?_⟩
              apply Fin.ext
              change ((eReg.symm (eReg ⟨(eGrp r).1, q⟩)).2).val = q.val
              rw [eReg.symm_apply_apply])).trans (by simp)
        exact le_trans (Finset.card_le_card hsub) (by rw [hcard_reg]; exact Trace.regWidth_le U _)
      have hsz_sum : ∀ node y, fP node y + fF node y + ∑ r : Fin K₀, sz node y r = N := by
        intro node y
        let S_fixP := Finset.univ.filter (fun s : Fin N =>
          node ∈ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)
        let S_fixF := Finset.univ.filter (fun s : Fin N =>
          node ∉ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)
        let S_mov := Finset.univ.filter (fun s : Fin N =>
          (rowOf node s).countP (fun p => y p) ≠ 1)
        have hfix : fP node y + fF node y =
            (Finset.univ.filter (fun s : Fin N => (rowOf node s).countP (fun p => y p) = 1)).card := by
          dsimp [fP, fF]
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          · rw [Finset.disjoint_left]; intro s h1 h2
            exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hmov : ∑ r : Fin K₀, sz node y r = S_mov.card := by
          dsimp [sz, S_mov]
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hne1 : (rowOf node s).countP (fun p => y p) ≠ 1
          · have hlt : (rowOf node s).countP (fun p => y p) < 2001 := by
              have hle1 : (rowOf node s).countP (fun p => y p) ≤ (rowOf node s).length :=
                List.countP_le_length
              have hle2 := hrow_len node s; omega
            let r₀ := eGrp.symm (regOf s, ⟨(rowOf node s).countP (fun p => y p), hlt⟩)
            rw [Finset.sum_eq_single r₀]
            · simp [r₀, hne1]
            · intro r _ hne
              have : ¬ ((rowOf node s).countP (fun p => y p) ≠ 1 ∧ regOf s = (eGrp r).1 ∧
                  (rowOf node s).countP (fun p => y p) = (eGrp r).2.val) := by
                rintro ⟨_, h1, h2⟩; apply hne
                apply eGrp.injective
                simp only [r₀, Equiv.apply_symm_apply]
                exact Prod.ext h1.symm (Fin.ext h2.symm)
              rw [ite_eq_right this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hne1]
        rw [hfix, hmov]
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun s => (rowOf node s).countP (fun p => y p) = 1)
        simpa [Finset.card_univ, Fintype.card_fin] using this
      -- Apply `balanced_interpolation` at each `xs i`
      choose Wreg hW_deg hW_eval0 hW_node using
        fun i : Fin (N + 1) => Trace.balanced_interpolation U hU1 (xs i) (hxs_good i)
      -- Index type for the recursive sum
      let ι : Type := Fin (N + 1) × Fin 7 × (Fin 5 → Fin 24) × {y : Fin m → Bool // y ∈ maskSet}
      let K_fn (α : ι) : ℕ :=
        kFace (fF α.2.1 α.2.2.2.1) * ∏ r : Fin K₀, Stab.commonListLen (sz α.2.1 α.2.2.2.1 r)
      -- Build the stabilizer list and polynomial coefficients for each `α : ι`
      have hα_list : ∀ α : ι,
          ∃ (stab : Fin (K_fn α) → QubitVector N)
            (poly : Fin (K_fn α) → Fin (N + 1) → ℂ),
            (∀ idx, IsStabilizer (stab idx)) ∧
            ∀ (x : BitString N) (d : Fin (N + 1)),
              ∑ idx : Fin (K_fn α), poly idx d * stab idx x =
              let i := α.1
              let node := α.2.1
              let br := α.2.2.1
              let y := α.2.2.2.1
              let wtNode (j : Fin 5) := (hW_node i node j).choose
              let rtNode (j : Fin 5) := (hW_node i node j).choose_spec.choose
              let Wprod : PowerSeries ℂ := ∏ j : Fin 5, wtNode j (br j)
              let wtMask : ℂ := (-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
                (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)
              wLag i d * wtMask *
                ∑ j : Fin M, wHerm node j *
                  ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                    PowerSeries.coeff pq.1 Wprod *
                    PowerSeries.coeff pq.2
                      (∏ s : Fin N,
                        let R := rtNode (regOf s) (br (regOf s))
                        let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
                        let Δ := R - R0
                        let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
                        if x s then R0 + PowerSeries.C (1 - mult) * Δ
                        else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)) := by
        intro α
        let i := α.1
        let node := α.2.1
        let br := α.2.2.1
        let y := α.2.2.2.1
        let wtNode (j : Fin 5) := (hW_node i node j).choose
        let rtNode (j : Fin 5) := (hW_node i node j).choose_spec.choose
        have hrt_kind : ∀ j : Fin 5,
            if node ∈ Trace.pauliNodes j then
              ∃ pIdx : Fin 24 → Fin 6, ∀ r, PowerSeries.constantCoeff (rtNode j r) = Trace.pauliRoot (pIdx r)
            else
              ∃ fIdx : Fin 24 → Fin 8, ∀ r, PowerSeries.constantCoeff (rtNode j r) = Trace.faceRoot (fIdx r) :=
          fun j => (hW_node i node j).choose_spec.choose_spec.1
        -- Construct bijection `eSite` partitioning `Fin N` into fixedP, fixedF, moving groups
        let S_fixP := Finset.univ.filter (fun s : Fin N =>
          node ∈ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)
        let S_fixF := Finset.univ.filter (fun s : Fin N =>
          node ∉ Trace.pauliNodes (regOf s) ∧ (rowOf node s).countP (fun p => y p) = 1)
        let S_grp (r : Fin K₀) := Finset.univ.filter (fun s : Fin N =>
          (rowOf node s).countP (fun p => y p) ≠ 1 ∧
          regOf s = (eGrp r).1 ∧
          (rowOf node s).countP (fun p => y p) = (eGrp r).2.val)
        let eP : Fin (fP node y) ≃ S_fixP := (Fintype.equivFinOfCardEq (Fintype.card_coe S_fixP)).symm
        let eF : Fin (fF node y) ≃ S_fixF := (Fintype.equivFinOfCardEq (Fintype.card_coe S_fixF)).symm
        let eG (r : Fin K₀) : Fin (sz node y r) ≃ S_grp r :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (S_grp r))).symm
        let fMap : Fin (fP node y + fF node y + ∑ r : Fin K₀, sz node y r) → Fin N :=
          fun idx =>
            match finSumFinEquiv.symm idx with
            | Sum.inl p =>
              match finSumFinEquiv.symm p with
              | Sum.inl a => (eP a).1
              | Sum.inr b => (eF b).1
            | Sum.inr g =>
              let ri := finSigmaFinEquiv.symm g
              (eG ri.1 ri.2).1
        have hfMap_inj : Function.Injective fMap := by
          intro a b hab
          dsimp [fMap] at hab
          cases ha : finSumFinEquiv.symm a with
          | inl pa =>
            cases hb : finSumFinEquiv.symm b with
            | inl pb =>
              rw [ha, hb] at hab; dsimp only at hab
              cases hpa : finSumFinEquiv.symm pa with
              | inl a1 =>
                cases hpb : finSumFinEquiv.symm pb with
                | inl b1 =>
                  rw [hpa, hpb] at hab; dsimp only at hab
                  have : a1 = b1 := eP.injective (Subtype.ext hab)
                  subst this
                  exact finSumFinEquiv.symm.injective (by rw [ha, hb]; congr 1; exact finSumFinEquiv.symm.injective (by rw [hpa, hpb]))
                | inr b2 =>
                  rw [hpa, hpb] at hab; dsimp only at hab
                  exfalso
                  have h1 := (Finset.mem_filter.mp (eP a1).2).2.1
                  have h2 := (Finset.mem_filter.mp (eF b2).2).2.1
                  rw [hab] at h1; exact h2 h1
              | inr a2 =>
                cases hpb : finSumFinEquiv.symm pb with
                | inl b1 =>
                  rw [hpa, hpb] at hab; dsimp only at hab
                  exfalso
                  have h1 := (Finset.mem_filter.mp (eF a2).2).2.1
                  have h2 := (Finset.mem_filter.mp (eP b1).2).2.1
                  rw [hab] at h1; exact h1 h2
                | inr b2 =>
                  rw [hpa, hpb] at hab; dsimp only at hab
                  have : a2 = b2 := eF.injective (Subtype.ext hab)
                  subst this
                  exact finSumFinEquiv.symm.injective (by rw [ha, hb]; congr 1; exact finSumFinEquiv.symm.injective (by rw [hpa, hpb]))
            | inr gb =>
              rw [ha, hb] at hab; dsimp only at hab
              exfalso
              have hne1 := (Finset.mem_filter.mp (eG (finSigmaFinEquiv.symm gb).1 (finSigmaFinEquiv.symm gb).2).2).2.1
              cases hpa : finSumFinEquiv.symm pa with
              | inl a1 =>
                rw [hpa] at hab; dsimp only at hab
                have heq1 := (Finset.mem_filter.mp (eP a1).2).2.2
                rw [hab] at heq1; exact hne1 heq1
              | inr a2 =>
                rw [hpa] at hab; dsimp only at hab
                have heq1 := (Finset.mem_filter.mp (eF a2).2).2.2
                rw [hab] at heq1; exact hne1 heq1
          | inr ga =>
            cases hb : finSumFinEquiv.symm b with
            | inl pb =>
              rw [ha, hb] at hab; dsimp only at hab
              exfalso
              have hne1 := (Finset.mem_filter.mp (eG (finSigmaFinEquiv.symm ga).1 (finSigmaFinEquiv.symm ga).2).2).2.1
              cases hpb : finSumFinEquiv.symm pb with
              | inl b1 =>
                rw [hpb] at hab; dsimp only at hab
                have heq1 := (Finset.mem_filter.mp (eP b1).2).2.2
                rw [← hab] at heq1; exact hne1 heq1
              | inr b2 =>
                rw [hpb] at hab; dsimp only at hab
                have heq1 := (Finset.mem_filter.mp (eF b2).2).2.2
                rw [← hab] at heq1; exact hne1 heq1
            | inr gb =>
              rw [ha, hb] at hab; dsimp only at hab
              have hsig_eq : finSigmaFinEquiv.symm ga = finSigmaFinEquiv.symm gb := by
                generalize finSigmaFinEquiv.symm ga = s1 at hab ⊢
                generalize finSigmaFinEquiv.symm gb = s2 at hab ⊢
                rcases s1 with ⟨r1, q1⟩; rcases s2 with ⟨r2, q2⟩
                dsimp only at hab
                have h1 := (Finset.mem_filter.mp (eG r1 q1).2).2
                have h2 := (Finset.mem_filter.mp (eG r2 q2).2).2
                rw [hab] at h1
                have hr_eq : r1 = r2 := eGrp.injective
                  (Prod.ext (h1.2.1.symm.trans h2.2.1) (Fin.ext (h1.2.2.symm.trans h2.2.2)))
                subst hr_eq
                have hq_eq : q1 = q2 := (eG r1).injective (Subtype.ext hab)
                subst hq_eq; rfl
              exact finSumFinEquiv.symm.injective (by rw [ha, hb]; congr 1; exact finSigmaFinEquiv.symm.injective hsig_eq)
        have hfMap_bij : Function.Bijective fMap :=
          (Fintype.bijective_iff_injective_and_card fMap).mpr
            ⟨hfMap_inj, by simp [hsz_sum node y]⟩
        let eSite : Fin (fP node y + fF node y + ∑ r : Fin K₀, sz node y r) ≃ Fin N :=
          Equiv.ofBijective fMap hfMap_bij
        -- Extract stabilizer data for each fixed Pauli site and Clifford for each fixed Face site
        have hPdata : ∀ t : Fin (fP node y),
            ∃ (c : ℂ) (ψ : QubitVector 1), IsStabilizer ψ ∧
              ∀ b : Bool,
                let R0 := PowerSeries.constantCoeff (rtNode (regOf (eP t).1) (br (regOf (eP t).1)))
                (if b then R0 else 1 - 2 * R0) = c * ψ (fun _ => b) := by
          intro t
          have hPn : node ∈ Trace.pauliNodes (regOf (eP t).1) := (Finset.mem_filter.mp (eP t).2).2.1
          have hk := hrt_kind (regOf (eP t).1)
          rw [ite_eq_left hPn] at hk
          rcases hk with ⟨pIdx, hpc⟩
          rcases Stab.pauli_pair_is_stab (pIdx (br (regOf (eP t).1))) with ⟨c, ψ, _, hψ, heq⟩
          refine ⟨c, ψ, hψ, fun b => ?_⟩
          rw [hpc (br (regOf (eP t).1))]
          exact heq b
        choose pScalar pVec hpStab hpEq using hPdata
        have hFdata : ∀ t : Fin (fF node y),
            ∃ (c : ℂ) (U : QubitMatrix 1), IsClifford U ∧
              ∀ b : Bool,
                let R0 := PowerSeries.constantCoeff (rtNode (regOf (eF t).1) (br (regOf (eF t).1)))
                (if b then R0 else 1 - 2 * R0) =
                  c * ∑ z : BitString 1, U (fun _ => b) z * Stab.singleVec 1 Stab.faceAlpha z := by
          intro t
          have hFn : node ∉ Trace.pauliNodes (regOf (eF t).1) := (Finset.mem_filter.mp (eF t).2).2.1
          have hk := hrt_kind (regOf (eF t).1)
          rw [ite_eq_right hFn] at hk
          rcases hk with ⟨fIdx, hfc⟩
          rcases faceRoot_eq_scaled_clifford (fIdx (br (regOf (eF t).1))) with ⟨c, _, heq⟩
          refine ⟨c, Stab.faceClifford (fIdx (br (regOf (eF t).1))),
                  Stab.isClifford_faceClifford _, fun b => ?_⟩
          rw [hfc (br (regOf (eF t).1))]
          exact heq b
        choose fScalar fCliff hfCliff hfEq using hFdata
        -- Apply `branch_mask_common_span`!
        rcases Stab.branch_mask_common_span (sz node y) eSite pScalar pVec hpStab fScalar fCliff hfCliff
            (hkFace_exp (fF node y)) with ⟨stab, hst, hspan⟩
        let uG (r : Fin K₀) : PowerSeries ℂ :=
          let R := rtNode (eGrp r).1 (br (eGrp r).1)
          let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
          let Δ := R - R0
          (1 - 2 * R0) + PowerSeries.C (1 - ((eGrp r).2.val : ℂ)) * (-2 * Δ)
        let vG (r : Fin K₀) : PowerSeries ℂ :=
          let R := rtNode (eGrp r).1 (br (eGrp r).1)
          let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
          let Δ := R - R0
          R0 + PowerSeries.C (1 - ((eGrp r).2.val : ℂ)) * Δ
        choose coeffG hcoeffG using fun k : ℕ => hspan uG vG k
        let Wprod : PowerSeries ℂ := ∏ j : Fin 5, wtNode j (br j)
        let wtMask : ℂ := (-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
          (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)
        refine ⟨stab, fun idx d =>
            wLag i d * wtMask *
              ∑ j : Fin M, wHerm node j *
                ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                  PowerSeries.coeff pq.1 Wprod * coeffG pq.2 idx,
          hst, fun x d => ?_⟩
        -- Match the product across `eSite`!
        have hprod_match :
            (∏ s : Fin N,
              let R := rtNode (regOf s) (br (regOf s))
              let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
              let Δ := R - R0
              let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
              if x s then R0 + PowerSeries.C (1 - mult) * Δ
              else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)) =
            (∏ t : Fin (fP node y),
              algebraMap ℂ (PowerSeries ℂ) (pScalar t * pVec t (fun _ => x (eSite (Fin.castAdd _ (Fin.castAdd (fF node y) t)))))) *
            (∏ t : Fin (fF node y),
              algebraMap ℂ (PowerSeries ℂ) (fScalar t * ∑ z, fCliff t (fun _ => x (eSite (Fin.castAdd _ (Fin.natAdd (fP node y) t)))) z * Stab.singleVec 1 Stab.faceAlpha z)) *
            (∏ r : Fin K₀, ∏ q : Fin (sz node y r),
              if x (eSite (Fin.natAdd (fP node y + fF node y) ((finSigmaFinEquiv ⟨r, q⟩).cast (by simp)))) then vG r else uG r) := by
          have hsiteP : ∀ t : Fin (fP node y),
              eSite (Fin.castAdd _ (Fin.castAdd (fF node y) t)) = (eP t).1 := fun t => by
            change fMap (Fin.castAdd _ (Fin.castAdd (fF node y) t)) = (eP t).1
            dsimp only [fMap]
            rw [finSumFinEquiv_symm_apply_castAdd]; dsimp only
            rw [finSumFinEquiv_symm_apply_castAdd]
          have hsiteF : ∀ t : Fin (fF node y),
              eSite (Fin.castAdd _ (Fin.natAdd (fP node y) t)) = (eF t).1 := fun t => by
            change fMap (Fin.castAdd _ (Fin.natAdd (fP node y) t)) = (eF t).1
            dsimp only [fMap]
            rw [finSumFinEquiv_symm_apply_castAdd]; dsimp only
            rw [finSumFinEquiv_symm_apply_natAdd]
          have hsiteG : ∀ (r : Fin K₀) (q : Fin (sz node y r)),
              eSite (Fin.natAdd (fP node y + fF node y) ((finSigmaFinEquiv ⟨r, q⟩).cast (by simp))) =
                (eG r q).1 := fun r q => by
            change fMap (Fin.natAdd (fP node y + fF node y) ((finSigmaFinEquiv ⟨r, q⟩).cast (by simp))) = (eG r q).1
            dsimp only [fMap]
            rw [finSumFinEquiv_symm_apply_natAdd]; dsimp only
            rw [Fin.cast_eq_self, finSigmaFinEquiv.symm_apply_apply]
          let F_site (s : Fin N) : PowerSeries ℂ :=
            let R := rtNode (regOf s) (br (regOf s))
            let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
            let Δ := R - R0
            let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
            if x s then R0 + PowerSeries.C (1 - mult) * Δ
            else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)
          have hF_split : (∏ s : Fin N, F_site s) =
              (∏ t : Fin (fP node y), F_site (eSite (Fin.castAdd _ (Fin.castAdd (fF node y) t)))) *
              (∏ t : Fin (fF node y), F_site (eSite (Fin.castAdd _ (Fin.natAdd (fP node y) t)))) *
              (∏ q : Fin (∑ r : Fin K₀, sz node y r), F_site (eSite (Fin.natAdd (fP node y + fF node y) q))) := by
            rw [← Fintype.prod_equiv eSite (fun idx => F_site (eSite idx)) F_site (fun _ => rfl)]
            rw [Fin.prod_univ_add (a := fP node y + fF node y) (b := ∑ r : Fin K₀, sz node y r)]
            rw [Fin.prod_univ_add (a := fP node y) (b := fF node y)]
          change (∏ s : Fin N, F_site s) = _
          rw [hF_split]
          refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
          · refine Finset.prod_congr rfl fun t _ => ?_
            have hcnt : (rowOf node (eP t).1).countP (fun p => y p) = 1 :=
              (Finset.mem_filter.mp (eP t).2).2.2
            rw [hsiteP t]; dsimp only [F_site]
            rw [hcnt, Nat.cast_one, sub_self, map_zero, zero_mul, add_zero]
            have he := hpEq t (x (eP t).1)
            cases hx : x (eP t).1 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at he ⊢
            · rw [show (1 - 2 * PowerSeries.C (PowerSeries.constantCoeff (rtNode (regOf (eP t).1) (br (regOf (eP t).1))))) =
                  PowerSeries.C (1 - 2 * PowerSeries.constantCoeff (rtNode (regOf (eP t).1) (br (regOf (eP t).1)))) by
                  rw [map_sub, map_one, map_mul, map_ofNat]]
              exact congr_arg (algebraMap ℂ (PowerSeries ℂ)) he
            · exact congr_arg (algebraMap ℂ (PowerSeries ℂ)) he
          · refine Finset.prod_congr rfl fun t _ => ?_
            have hcnt : (rowOf node (eF t).1).countP (fun p => y p) = 1 :=
              (Finset.mem_filter.mp (eF t).2).2.2
            rw [hsiteF t]; dsimp only [F_site]
            rw [hcnt, Nat.cast_one, sub_self, map_zero, zero_mul, add_zero]
            have he := hfEq t (x (eF t).1)
            cases hx : x (eF t).1 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at he ⊢
            · rw [show (1 - 2 * PowerSeries.C (PowerSeries.constantCoeff (rtNode (regOf (eF t).1) (br (regOf (eF t).1))))) =
                  PowerSeries.C (1 - 2 * PowerSeries.constantCoeff (rtNode (regOf (eF t).1) (br (regOf (eF t).1)))) by
                  rw [map_sub, map_one, map_mul, map_ofNat]]
              exact congr_arg (algebraMap ℂ (PowerSeries ℂ)) he
            · exact congr_arg (algebraMap ℂ (PowerSeries ℂ)) he
          · rw [← Fintype.prod_equiv (finSigmaFinEquiv (n := sz node y))
              (fun p => if x (eSite (Fin.natAdd (fP node y + fF node y) ((finSigmaFinEquiv p).cast (by simp)))) then vG p.1 else uG p.1)
              (fun q => F_site (eSite (Fin.natAdd (fP node y + fF node y) q)))
              (fun p => by
                have hmem := (Finset.mem_filter.mp (eG p.1 p.2).2).2
                have hsg : eSite (Fin.natAdd (fP node y + fF node y) (finSigmaFinEquiv p)) = (eG p.1 p.2).1 := by
                  simpa only [Fin.cast_eq_self] using hsiteG p.1 p.2
                rw [hsiteG p.1 p.2, hsg]; dsimp only [F_site, uG, vG]
                rw [hmem.2.1, hmem.2.2]),
              Fintype.prod_sigma]
        have hrhs_eq :
            ∑ j : Fin M, wHerm node j *
              ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                PowerSeries.coeff pq.1 Wprod *
                PowerSeries.coeff pq.2
                  (∏ s : Fin N,
                    let R := rtNode (regOf s) (br (regOf s))
                    let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
                    let Δ := R - R0
                    let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
                    if x s then R0 + PowerSeries.C (1 - mult) * Δ
                    else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)) =
            ∑ j : Fin M, wHerm node j *
              ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                PowerSeries.coeff pq.1 Wprod *
                ∑ idx : Fin (K_fn α), coeffG pq.2 idx * stab idx x := by
          refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
          refine Finset.sum_congr rfl fun pq _ => congrArg _ ?_
          rw [hprod_match]
          exact hcoeffG pq.2 x
        dsimp only
        rw [hrhs_eq]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ => ?_
        refine Finset.sum_congr rfl fun idx _ => by dsimp only [i, wtMask]; ring
      choose stabF polyF hstF hpolyF using hα_list
      -- Show the disjoint union spans all Dicke vectors on `N` qubits!
      have hcommon : Stab.HasCommonList N (∑ α : ι, K_fn α) := by
        refine hasCommonList_of_family K_fn stabF polyF hstF fun x d => ?_
        have hsum_eq : ∑ α : ι, ∑ idx : Fin (K_fn α), polyF α idx d * stabF α idx x =
            ∑ i : Fin (N + 1), wLag i d *
              (∏ j : Fin 5, Trace.regWidth U j |> fun _ =>
                (1 - 2 * xs i) ^ (N - Stab.hammingWeight x) * (xs i) ^ Stab.hammingWeight x) := by
          simp_rw [hpolyF]
          dsimp only [ι]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpull : ∀ (S : Fin 7 → (Fin 5 → Fin 24) → ↥maskSet → ℂ),
              ∑ x_1, ∑ x_2, ∑ x_3, wLag i d * S x_1 x_2 x_3 =
              wLag i d * ∑ x_1, ∑ x_2, ∑ x_3, S x_1 x_2 x_3 := fun S => by
            simp_rw [← Finset.mul_sum]
          simp_rw [mul_assoc]
          rw [hpull]
          congr 1
          -- Build the register polynomial `p_x`
          let xReg (j : Fin 5) : BitString (Trace.regWidth U j) := fun q => x (eReg ⟨j, q⟩)
          let dReg (j : Fin 5) : Fin (Trace.regWidth U j + 1) :=
            ⟨Stab.hammingWeight (xReg j), Nat.lt_succ_of_le (hammingWeight_le _)⟩
          let px : Polynomial ℂ := ∏ j : Fin 5, Wreg i j (dReg j)
          have hwt_sum : ∑ j : Fin 5, (dReg j).val = Stab.hammingWeight x := by
            dsimp [dReg, xReg, Stab.hammingWeight]
            simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [← Equiv.sum_comp eReg, Fintype.sum_sigma]
          have hpx_deg : px.natDegree < 7 * M := by
            calc px.natDegree
                ≤ ∑ j : Fin 5, (Wreg i j (dReg j)).natDegree := Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ j : Fin 5, 12 * ((Trace.regWidth U j + 46) / 24) :=
                    Finset.sum_le_sum fun j _ => hW_deg i j (dReg j)
              _ = 12 * ∑ j : Fin 5, (Trace.regWidth U j + 46) / 24 := (Finset.mul_sum _ _ _).symm
              _ < 7 * M := Trace.reg_deg_bound U hU1
          have hpx_ev0 : px.eval 0 =
              (1 - 2 * xs i) ^ (N - Stab.hammingWeight x) * (xs i) ^ Stab.hammingWeight x := by
            simp only [px, Polynomial.eval_prod, hW_eval0]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hwt_sum]
            have hsub_sum : ∑ j : Fin 5, (Trace.regWidth U j - (dReg j).val) = N - Stab.hammingWeight x := by
              have hle : ∀ j : Fin 5, (dReg j).val ≤ Trace.regWidth U j := fun j => hammingWeight_le _
              have : (∑ j : Fin 5, (Trace.regWidth U j - (dReg j).val)) + ∑ j : Fin 5, (dReg j).val =
                  ∑ j : Fin 5, Trace.regWidth U j := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
              rw [hwt_sum, Trace.sum_regWidth U, ← hN_eq] at this; omega
            rw [hsub_sum]
          rw [← hpx_ev0, hwHerm px hpx_deg]
          refine Finset.sum_congr rfl fun node _ => ?_
          -- Apply `hW_node`, expand `∏ j : Fin 5, ∑ r : Fin 24`, then apply `cubature_prod_affine_powerSeries`!
          let wtNode (j : Fin 5) := (hW_node i node j).choose
          let rtNode (j : Fin 5) := (hW_node i node j).choose_spec.choose
          have hnode_eq : ∀ j : Fin 5,
              (((Wreg i j (dReg j)).comp (Polynomial.C ((node.val + 1 : ℕ) : ℂ) + Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
                ∑ r : Fin 24, wtNode j r *
                  ((1 - 2 * rtNode j r) ^ (Trace.regWidth U j - (dReg j).val) * (rtNode j r) ^ (dReg j).val) :=
            fun j => (hW_node i node j).choose_spec.choose_spec.2 (dReg j)
          have hpx_ps :
              ((px.comp (Polynomial.C ((node.val + 1 : ℕ) : ℂ) + Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
              ∑ br : Fin 5 → Fin 24,
                (∏ j : Fin 5, wtNode j (br j)) *
                (∏ s : Fin N, if x s then rtNode (regOf s) (br (regOf s))
                              else 1 - 2 * rtNode (regOf s) (br (regOf s))) := by
            change Polynomial.coeToPowerSeries.ringHom (px.comp (Polynomial.C ((node.val + 1 : ℕ) : ℂ) + Polynomial.X)) = _
            dsimp only [px]
            rw [Polynomial.prod_comp, map_prod]
            have hnode_eq' : ∀ j : Fin 5,
                Polynomial.coeToPowerSeries.ringHom ((Wreg i j (dReg j)).comp (Polynomial.C ((node.val + 1 : ℕ) : ℂ) + Polynomial.X)) =
                ∑ r : Fin 24, wtNode j r *
                  ((1 - 2 * rtNode j r) ^ (Trace.regWidth U j - (dReg j).val) * (rtNode j r) ^ (dReg j).val) :=
              hnode_eq
            simp_rw [hnode_eq']
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun br _ => ?_
            rw [Finset.prod_mul_distrib]; congr 1
            rw [← Equiv.prod_comp eReg, Fintype.prod_sigma]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hreg_eReg : ∀ q : Fin (Trace.regWidth U j), regOf (eReg ⟨j, q⟩) = j := fun q =>
              congrArg Sigma.fst (eReg.symm_apply_apply ⟨j, q⟩)
            simp_rw [hreg_eReg]
            exact (spinor_eq_prod_ring (1 - 2 * rtNode j (br j)) (rtNode j (br j)) (xReg j)).symm
          have hcoeff_j : ∀ j : Fin M,
              (px.comp (Polynomial.C ((node.val + 1 : ℕ) : ℂ) + Polynomial.X)).coeff j.val =
              ∑ br : Fin 5 → Fin 24, ∑ y ∈ maskSet,
                ((-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
                  (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)) *
                ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                  PowerSeries.coeff pq.1 (∏ k : Fin 5, wtNode k (br k)) *
                  PowerSeries.coeff pq.2
                    (∏ s : Fin N,
                      let R := rtNode (regOf s) (br (regOf s))
                      let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
                      let Δ := R - R0
                      let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
                      if x s then R0 + PowerSeries.C (1 - mult) * Δ
                      else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)) := by
            intro j
            rw [← poly_to_ps_eval, hpx_ps, map_sum]
            refine Finset.sum_congr rfl fun br _ => ?_
            rw [PowerSeries.coeff_mul]
            let vSite (s : Fin N) : PowerSeries ℂ :=
              let R0 := PowerSeries.C (PowerSeries.constantCoeff (rtNode (regOf s) (br (regOf s))))
              if x s then R0 else 1 - 2 * R0
            let ΔSite (s : Fin N) : PowerSeries ℂ :=
              let R := rtNode (regOf s) (br (regOf s))
              let Δ := R - PowerSeries.C (PowerSeries.constantCoeff R)
              if x s then Δ else -2 * Δ
            have hΔ0 : ∀ s, PowerSeries.constantCoeff (ΔSite s) = 0 := fun s => by
              dsimp only [ΔSite]; cases x s <;> simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, PowerSeries.constantCoeff_C, sub_self, mul_zero]
            have hsum_eq' : ∀ s,
                vSite s + ΔSite s =
                  if x s then rtNode (regOf s) (br (regOf s))
                  else 1 - 2 * rtNode (regOf s) (br (regOf s)) := fun s => by
              dsimp only [vSite, ΔSite]; cases x s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
            have hcub : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                PowerSeries.coeff pq.2 (∏ s : Fin N, (vSite s + ΔSite s)) =
                ∑ y ∈ maskSet,
                  ((-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
                    (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)) *
                  PowerSeries.coeff pq.2
                    (∏ s : Fin N,
                      (vSite s + PowerSeries.C (1 - ((rowOf node s).countP (fun p => y p) : ℂ)) * ΔSite s)) := by
              intro pq hpq
              have hq_le : pq.2 ≤ m - aMask := by
                have := (Finset.HasAntidiagonal.mem_antidiagonal).mp hpq; omega
              exact Rec.cubature_prod_affine_powerSeries ha1 ham hq_le vSite ΔSite hΔ0 (rowOf node)
            calc ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                    PowerSeries.coeff pq.1 (∏ k : Fin 5, wtNode k (br k)) *
                    PowerSeries.coeff pq.2 (∏ s : Fin N, if x s then rtNode (regOf s) (br (regOf s))
                      else 1 - 2 * rtNode (regOf s) (br (regOf s)))
                = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
                    PowerSeries.coeff pq.1 (∏ k : Fin 5, wtNode k (br k)) *
                    ∑ y ∈ maskSet,
                      ((-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
                        (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)) *
                      PowerSeries.coeff pq.2
                        (∏ s : Fin N, (vSite s + PowerSeries.C (1 - ((rowOf node s).countP (fun p => y p) : ℂ)) * ΔSite s)) := by
                  refine Finset.sum_congr rfl fun pq hpq => by
                    simp_rw [← hsum_eq']; rw [hcub pq hpq]
              _ = _ := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  refine Finset.sum_congr rfl fun pq _ => ?_
                  have hterm : ∀ s : Fin N,
                      vSite s + PowerSeries.C (1 - ((rowOf node s).countP (fun p => y p) : ℂ)) * ΔSite s =
                      (let R := rtNode (regOf s) (br (regOf s))
                       let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
                       let Δ := R - R0
                       let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
                       if x s then R0 + PowerSeries.C (1 - mult) * Δ
                       else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)) := fun s => by
                    dsimp only [vSite, ΔSite]; cases x s <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [Finset.prod_congr rfl fun s _ => hterm s]
                  ring
          refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (wHerm node j * ·) (hcoeff_j j).symm)
          simp only [Finset.mul_sum]
          refine Eq.trans (Finset.sum_congr rfl fun br _ => ?_) Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ y ∈ maskSet, ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal j.val,
            wHerm node j * (((-1 : ℂ) ^ (Rec.maskWeight y - aMask) *
              (Nat.choose (Rec.maskWeight y - 1) (aMask - 1) : ℂ)) *
              (PowerSeries.coeff pq.1 (∏ k : Fin 5, wtNode k (br k)) *
               PowerSeries.coeff pq.2
                 (∏ s : Fin N,
                   let R := rtNode (regOf s) (br (regOf s))
                   let R0 := PowerSeries.C (PowerSeries.constantCoeff R)
                   let Δ := R - R0
                   let mult : ℂ := ((rowOf node s).countP (fun p => y p) : ℂ)
                   if x s then R0 + PowerSeries.C (1 - mult) * Δ
                   else (1 - 2 * R0) + PowerSeries.C (1 - mult) * (-2 * Δ)))))
          · rw [← Finset.sum_coe_sort maskSet]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun pq _ => ?_
            change _ * (_ * (_ * _)) = _ * (_ * (_ * _))
            ring
          · rfl
        rw [hsum_eq]
        -- Finish with `hwLag` applied to `f k := if Stab.hammingWeight x = k.val then 1 else 0`
        have hfx := hwLag (fun k => if Stab.hammingWeight x = k.val then 1 else 0) d
        have hrhs : ∀ i : Fin (N + 1),
            (∑ k : Fin (N + 1), (if Stab.hammingWeight x = k.val then (1 : ℂ) else 0) *
              (1 - 2 * xs i) ^ (N - k.val) * (xs i) ^ k.val) =
            (1 - 2 * xs i) ^ (N - Stab.hammingWeight x) * (xs i) ^ Stab.hammingWeight x := by
          intro i
          rw [Finset.sum_eq_single ⟨Stab.hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩]
          · simp
          · intro k _ hne; have : Stab.hammingWeight x ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hrhs] at hfx
        simpa only [Stab.dickeVec] using hfx
      -- Package the recursion step for `rate_of_recursion`!
      refine ⟨ι, inferInstance,
              fun α => (kFace (fF α.2.1 α.2.2.2.1) : ℝ),
              fun _ => K₀,
              fun α r => sz α.2.1 α.2.2.2.1 r,
              fun _ => Nat.cast_nonneg _,
              fun _ => le_refl _,
              fun α r => ⟨?_, ?_⟩,
              fun α => by
                dsimp only; have := hsz_sum α.2.1 α.2.2.2.1; omega,
              ?_, ?_⟩
      · have h1 := hsz_le α.2.1 α.2.2.2.1 r; dsimp [N, d, U] at *; omega
      · have h1 := hsz_le α.2.1 α.2.2.2.1 r
        have h1r : (sz α.2.1 α.2.2.2.1 r : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast h1
        have hNr : (N : ℝ) = 14 * (U : ℝ) := by exact_mod_cast hN_eq
        rw [hNr]; dsimp [θ]; linarith
      · have hle_nat := Stab.commonListLen_le hcommon
        have hcast : (Stab.commonListLen N : ℝ) ≤ ∑ α : ι, (K_fn α : ℝ) := by
          exact_mod_cast hle_nat
        refine hcast.trans_eq ?_
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [K_fn, Nat.cast_mul, Nat.cast_prod]
      · -- Normalized cost bound using `hZbound`, `hkFace_le`, and `hℓ_bound`
        have hterm : ∀ α : ι,
            (kFace (fF α.2.1 α.2.2.2.1) : ℝ) *
              (2 : ℝ) ^ (-b * ((N - ∑ r : Fin K₀, sz α.2.1 α.2.2.2.1 r : ℕ) : ℝ)) ≤
            C_F *
              (19 / 25 : ℝ) ^ (Finset.univ.filter (fun p : Fin (6 * U) =>
                (pauliRows p).countP (fun q => α.2.2.2.1 q) = 1)).card *
              (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun p : Fin (8 * U) =>
                (faceRows p).countP (fun q => α.2.2.2.1 q) = 1)).card := by
          intro α
          have hsub : N - ∑ r : Fin K₀, sz α.2.1 α.2.2.2.1 r = fP α.2.1 α.2.2.2.1 + fF α.2.1 α.2.2.2.1 := by
            have := hsz_sum α.2.1 α.2.2.2.1; omega
          rw [hsub, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2negb, Real.rpow_natCast, pow_add]
          rw [← hfP_eq α.2.1 α.2.2.2.1, ← hfF_eq α.2.1 α.2.2.2.1]
          calc (kFace (fF α.2.1 α.2.2.2.1) : ℝ) *
                  ((19 / 25 : ℝ) ^ fP α.2.1 α.2.2.2.1 * (19 / 25 : ℝ) ^ fF α.2.1 α.2.2.2.1)
              ≤ (C_F * (983 / 760 : ℝ) ^ fF α.2.1 α.2.2.2.1) *
                  ((19 / 25 : ℝ) ^ fP α.2.1 α.2.2.2.1 * (19 / 25 : ℝ) ^ fF α.2.1 α.2.2.2.1) :=
                mul_le_mul_of_nonneg_right (hkFace_le _) (by positivity)
            _ = C_F * (19 / 25 : ℝ) ^ fP α.2.1 α.2.2.2.1 *
                  ((983 / 760 : ℝ) * (19 / 25 : ℝ)) ^ fF α.2.1 α.2.2.2.1 := by
                rw [mul_pow]; ring
            _ = C_F * (19 / 25 : ℝ) ^ fP α.2.1 α.2.2.2.1 * (983 / 1000 : ℝ) ^ fF α.2.1 α.2.2.2.1 := by
                norm_num
        calc ∑ α : ι, (kFace (fF α.2.1 α.2.2.2.1) : ℝ) *
                (2 : ℝ) ^ (-b * ((N - ∑ r : Fin K₀, sz α.2.1 α.2.2.2.1 r : ℕ) : ℝ))
            ≤ ∑ α : ι, C_F *
                (19 / 25 : ℝ) ^ (Finset.univ.filter (fun p : Fin (6 * U) =>
                  (pauliRows p).countP (fun q => α.2.2.2.1 q) = 1)).card *
                (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun p : Fin (8 * U) =>
                  (faceRows p).countP (fun q => α.2.2.2.1 q) = 1)).card :=
              Finset.sum_le_sum fun α _ => hterm α
          _ = ((N + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F *
                ∑ y ∈ maskSet,
                  (19 / 25 : ℝ) ^ (Finset.univ.filter (fun p : Fin (6 * U) =>
                    (pauliRows p).countP (fun q => y q) = 1)).card *
                  (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun p : Fin (8 * U) =>
                    (faceRows p).countP (fun q => y q) = 1)).card := by
              dsimp only [ι]
              simp only [Fintype.sum_prod_type]
              let gMask (y : Fin m → Bool) : ℝ :=
                (19 / 25 : ℝ) ^ (Finset.univ.filter (fun p : Fin (6 * U) =>
                  (pauliRows p).countP (fun q => y q) = 1)).card *
                (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun p : Fin (8 * U) =>
                  (faceRows p).countP (fun q => y q) = 1)).card
              have hinner : ∑ y : {y : Fin m → Bool // y ∈ maskSet}, C_F * gMask y.1 =
                  C_F * ∑ y ∈ maskSet, gMask y := by
                rw [Finset.sum_coe_sort maskSet (fun y => C_F * gMask y), Finset.mul_sum]
              change ∑ _i : Fin (N + 1), ∑ _node : Fin 7, ∑ _br : Fin 5 → Fin 24,
                  ∑ y : {y : Fin m → Bool // y ∈ maskSet},
                    C_F * (19 / 25 : ℝ) ^ _ * (983 / 1000 : ℝ) ^ _ =
                ((N + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F * ∑ y ∈ maskSet, gMask y
              have hmul_assoc : ∀ y : Fin m → Bool,
                  C_F * (19 / 25 : ℝ) ^ (Finset.univ.filter (fun p : Fin (6 * U) =>
                    (pauliRows p).countP (fun q => y q) = 1)).card *
                  (983 / 1000 : ℝ) ^ (Finset.univ.filter (fun p : Fin (8 * U) =>
                    (faceRows p).countP (fun q => y q) = 1)).card = C_F * gMask y :=
                fun _ => by dsimp [gMask]; ring
              simp_rw [hmul_assoc, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast; norm_num; ring
          _ ≤ ((N + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F * (C_Z * Real.exp (-ε_m * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hZbound (by positivity)
          _ = ((27972 * ℓ + 1 : ℕ) : ℝ) * 7 * (24 : ℝ) ^ 5 * C_F * C_Z *
                Real.exp (-ε_m * ((2000 * ℓ : ℕ) : ℝ)) := by
              dsimp [N, d, m]; ring
          _ ≤ (2 : ℝ) ^ (-ε * (N : ℝ)) := by
              dsimp [ε, N, d]; exact hℓ_bound ℓ hℓ_ge0)
  rcases hrec with ⟨a, n₀, ha0, hab, hbound⟩
  refine ⟨a, n₀, ha0, lt_trans hab hb_lt, fun n hn =>
    ⟨Stab.commonListLen n, Stab.hasCommonList_implies_magic (Stab.commonListLen_spec n), hbound n hn⟩⟩

end PC000294
