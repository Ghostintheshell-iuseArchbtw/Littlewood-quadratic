import Littlewood.FirstKindConverse
import Littlewood.FirstKind

namespace Littlewood

noncomputable section

open Polynomial
open scoped Matrix

/-- Dickson polynomials over an arbitrary coefficient ring, so the
parameter may itself be a polynomial before specialization. -/
def universalDickson {R : Type*} [CommRing R] (A : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * universalDickson A (n + 1) + C A * universalDickson A n

theorem universalDickson_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : R) (n : ℕ) :
    (universalDickson A n).map f = universalDickson (f A) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · simp [universalDickson]
    · simp [universalDickson]
    · have htwo : (2 : R[X]).map f = (2 : S[X]) := by
        change (C (2 : R)).map f = C (2 : S)
        rw [Polynomial.map_C, map_ofNat]
      simp only [universalDickson, Polynomial.map_add, Polynomial.map_mul,
        htwo, Polynomial.map_X, Polynomial.map_C, ih n (by omega),
        ih (n + 1) (by omega)]

theorem universalDickson_eq_dickson {F : Type*} [Field F] (A : F) (n : ℕ) :
    universalDickson A n = (dicksonPair A n).1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · rfl
    · rfl
    · simp only [universalDickson, dicksonPair, ih n (by omega), ih (n + 1) (by omega)]

/-- At parameter zero the Dickson coordinates become scaled monomials.
This is an algebraic specialization, not an approximation assertion for
the rational series at parameter zero. -/
theorem universalDickson_zero {R : Type*} [CommRing R] (n : ℕ) :
    universalDickson (0 : R) n = C (2 ^ (n - 1) : R) * X ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · simp [universalDickson]
    · simp [universalDickson]
    · rw [universalDickson, ih (n + 1) (by omega), C_0, zero_mul, add_zero,
        show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega]
      rw [pow_succ (2 : R), map_mul, pow_succ (X : R[X]) (n + 1)]
      simp only [map_ofNat]
      ring

/-- A square matrix over the parameter polynomial ring whose determinant
is nonzero at zero retains a nonzero determinant after evaluation at
a transcendental constant. This isolates the exact specialization
step used in the counterexample proof. -/
theorem determinant_nonzero_at_transcendental
    {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    (s : K) (hs : Transcendental k s) (B : Matrix ι ι k[X])
    (h0 : ((Polynomial.evalRingHom (0 : k)).mapMatrix B).det ≠ 0) :
    (((Polynomial.aeval s : k[X] →ₐ[k] K).toRingHom.mapMatrix B)).det ≠ 0 := by
  have hd : B.det ≠ 0 := by
    intro h
    apply h0
    rw [← RingHom.map_det, h, map_zero]
  rw [← RingHom.map_det]
  intro h
  exact hd ((transcendental_iff.mp hs) _ h)

/-- The specialized matrix has trivial kernel after transcendental
evaluation, even for coefficient vectors in the whole constant field. -/
theorem transcendental_specialized_matrix_kernel
    {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    (s : K) (hs : Transcendental k s) (B : Matrix ι ι k[X])
    (h0 : ((Polynomial.evalRingHom (0 : k)).mapMatrix B).det ≠ 0)
    (v : ι → K)
    (hv : ((Polynomial.aeval s : k[X] →ₐ[k] K).toRingHom.mapMatrix B) *ᵥ v = 0) :
    v = 0 := by
  by_contra hne
  exact determinant_nonzero_at_transcendental s hs B h0
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)

end
end Littlewood
