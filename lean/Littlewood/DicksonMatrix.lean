import Littlewood.DicksonConstraints

namespace Littlewood

noncomputable section

open Polynomial
open scoped Matrix

/-- The columns are the high-order Dickson families at the two centers.
There are b columns of orders a,...,a+b-1 at zero and a columns of orders
b,...,a+b-1 at one. Their sum has degree strictly below a+b. This is a
dual square-system formulation of the manuscript's coordinate test:
a common nonzero polynomial gives a dependence between the two families. -/
def highDicksonColumn {R : Type*} [CommRing R] (A B : R) (a b : ℕ) :
    Fin b ⊕ Fin a → R[X]
  | Sum.inl j => shiftedDickson 0 A (a + j.val)
  | Sum.inr j => shiftedDickson 1 B (b + j.val)

def highDicksonMatrix {R : Type*} [CommRing R] (A B : R) (a b : ℕ) :
    Matrix (Fin b ⊕ Fin a) (Fin b ⊕ Fin a) R :=
  fun i j => (highDicksonColumn A B a b j).coeff
    ((finSumFinEquiv i : Fin (b + a)) : ℕ)

theorem highDicksonMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : R) (a b : ℕ) :
    f.mapMatrix (highDicksonMatrix A B a b) =
      highDicksonMatrix (f A) (f B) a b := by
  ext i j
  change f ((highDicksonColumn A B a b j).coeff _) =
    (highDicksonColumn (f A) (f B) a b j).coeff _
  cases j with
  | inl j =>
    simp only [highDicksonColumn, ← coeff_map, shiftedDickson_map, map_zero]
  | inr j =>
    simp only [highDicksonColumn, ← coeff_map, shiftedDickson_map, map_one]

variable {F : Type*} [Field F]

/-- A high Dickson expansion is unique: a largest index with nonzero
coefficient would give a nonzero leading coefficient of the sum. -/
theorem shiftedDickson_high_sum_zero (c A : F) (h₂ : (2 : F) ≠ 0)
    (r n : ℕ) (v : Fin n → F)
    (h : (∑ j : Fin n, C (v j) * shiftedDickson c A (r + j.val)) = 0) :
    v = 0 := by
  classical
  by_contra hv
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! hn
    apply hv
    funext j
    exact hn j
  let s : Finset (Fin n) := Finset.univ.filter (fun j => v j ≠ 0)
  obtain ⟨i, hi⟩ := hex
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := s.max' hs
  have hj : j ∈ s := Finset.max'_mem s hs
  have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hother (k : Fin n) (hk : k ≠ j) :
      (C (v k) * shiftedDickson c A (r + k.val)).coeff (r + j.val) = 0 := by
    rw [coeff_C_mul]
    by_cases hz : v k = 0
    · rw [hz, zero_mul]
    · have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hz⟩
      have hle : k ≤ j := Finset.le_max' s k hks
      have hlt : k < j := lt_of_le_of_ne hle hk
      have hvlt : k.val < j.val := hlt
      have hd := (shiftedDickson_degree_leading c A h₂ (r + k.val)).1
      have hz' : (shiftedDickson c A (r + k.val)).coeff (r + j.val) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
      rw [hz', mul_zero]
  have he := congrArg (fun P : F[X] => P.coeff (r + j.val)) h
  change (∑ k : Fin n, C (v k) * shiftedDickson c A (r + k.val)).coeff
    (r + j.val) = (0 : F[X]).coeff (r + j.val) at he
  rw [finset_sum_coeff, coeff_zero] at he
  have hsum : (∑ k : Fin n,
      (C (v k) * shiftedDickson c A (r + k.val)).coeff (r + j.val)) =
      (C (v j) * shiftedDickson c A (r + j.val)).coeff (r + j.val) :=
    Finset.sum_eq_single j (fun k _ hk => hother k hk)
      (fun hj' => (hj' (Finset.mem_univ j)).elim)
  rw [hsum, coeff_C_mul] at he
  obtain ⟨hd, hl⟩ := shiftedDickson_degree_leading c A h₂ (r + j.val)
  have hc : (shiftedDickson c A (r + j.val)).coeff (r + j.val) = 2 ^ (r + j.val - 1) := by
    calc
      _ = (shiftedDickson c A (r + j.val)).coeff
          (shiftedDickson c A (r + j.val)).natDegree :=
        congrArg (fun k => (shiftedDickson c A (r + j.val)).coeff k) hd.symm
      _ = (shiftedDickson c A (r + j.val)).leadingCoeff := coeff_natDegree
      _ = _ := hl
  rw [hc] at he
  exact (mul_ne_zero hvj (pow_ne_zero _ h₂)) he

/-- The two finite expansions used to express a matrix dependence. -/
def highDicksonSum (c A : F) (r n : ℕ) (v : Fin n → F) : F[X] :=
  ∑ j : Fin n, C (v j) * shiftedDickson c A (r + j.val)

theorem highDicksonSum_degree_le (c A : F) (h₂ : (2 : F) ≠ 0)
    (r n d : ℕ) (h : r + n ≤ d + 1) (v : Fin n → F) :
    (highDicksonSum c A r n v).natDegree ≤ d := by
  unfold highDicksonSum
  apply natDegree_sum_le_of_forall_le
  intro j hj
  calc
    _ ≤ (C (v j)).natDegree + (shiftedDickson c A (r + j.val)).natDegree :=
      natDegree_mul_le
    _ ≤ d := by
      rw [natDegree_C, (shiftedDickson_degree_leading c A h₂ (r + j.val)).1, zero_add]
      have := j.isLt
      omega

/-- At zero parameter every high expansion is divisible by the
corresponding shifted monomial. -/
theorem highDicksonSum_zero_parameter_dvd (c : F) (r n : ℕ) (v : Fin n → F) :
    (X - C c) ^ r ∣ highDicksonSum c 0 r n v := by
  unfold highDicksonSum
  apply Finset.dvd_sum
  intro j hj
  rw [shiftedDickson_zero_parameter, pow_add]
  refine ⟨C (v j) * C (2 ^ (r + j.val - 1) : F) * (X - C c) ^ j.val, ?_⟩
  ring

/-- A vector in the matrix kernel gives a polynomial relation between
the two families, because its degree is below the number of rows. -/
theorem highDicksonMatrix_kernel_relation (A B : F) (h₂ : (2 : F) ≠ 0)
    (a b : ℕ) (v : Fin b ⊕ Fin a → F)
    (hv : highDicksonMatrix A B a b *ᵥ v = 0) :
    highDicksonSum 0 A a b (fun j => v (Sum.inl j)) +
      highDicksonSum 1 B b a (fun j => v (Sum.inr j)) = 0 := by
  let P := highDicksonSum 0 A a b (fun j => v (Sum.inl j))
  let Q := highDicksonSum 1 B b a (fun j => v (Sum.inr j))
  have hPd : P.natDegree ≤ a + b - 1 :=
    highDicksonSum_degree_le 0 A h₂ a b (a + b - 1) (by omega) _
  have hQd : Q.natDegree ≤ a + b - 1 :=
    highDicksonSum_degree_le 1 B h₂ b a (a + b - 1) (by omega) _
  have hd : (P + Q).natDegree ≤ a + b - 1 := natDegree_add_le_of_degree_le hPd hQd
  change P + Q = 0
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    simp [P, Q, highDicksonSum]
  · ext k
    rw [coeff_zero]
    by_cases hk : k < b + a
    · let i : Fin b ⊕ Fin a := finSumFinEquiv.symm ⟨k, hk⟩
      have he := congrFun hv i
      have hi : ((finSumFinEquiv i : Fin (b + a)) : ℕ) = k := by
        simp [i]
      change (∑ j, (highDicksonColumn A B a b j).coeff
        ((finSumFinEquiv i : Fin (b + a)) : ℕ) * v j) = 0 at he
      rw [hi] at he
      simp only [Fintype.sum_sum_type, highDicksonColumn] at he
      simp only [P, Q, highDicksonSum, coeff_add, finset_sum_coeff, coeff_C_mul]
      simpa only [mul_comm] using he
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The concrete square matrix is nonsingular at zero: the two polynomial
sums are divisible by coprime powers, so each is zero, and uniqueness
then kills the coefficient vector. -/
theorem highDicksonMatrix_zero_det_ne_zero (h₂ : (2 : F) ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (highDicksonMatrix (0 : F) 0 a b).det ≠ 0 := by
  classical
  intro he
  obtain ⟨v, hvn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let P := highDicksonSum 0 (0 : F) a b (fun j => v (Sum.inl j))
  let Q := highDicksonSum 1 (0 : F) b a (fun j => v (Sum.inr j))
  have hsum : P + Q = 0 := highDicksonMatrix_kernel_relation 0 0 h₂ a b v hv
  have hPd : P.natDegree < a + b := by
    have h := highDicksonSum_degree_le 0 (0 : F) h₂ a b (a + b - 1) (by omega)
      (fun j => v (Sum.inl j))
    change P.natDegree ≤ a + b - 1 at h
    omega
  have hPa : (X : F[X]) ^ a ∣ P := by
    simpa only [map_zero, sub_zero] using
      highDicksonSum_zero_parameter_dvd (0 : F) a b (fun j => v (Sum.inl j))
  have hQb : (X - 1 : F[X]) ^ b ∣ Q := by
    simpa only [map_one] using
      highDicksonSum_zero_parameter_dvd (1 : F) b a (fun j => v (Sum.inr j))
  have hPQ : P = -Q := eq_neg_of_add_eq_zero_left hsum
  have hPb : (X - 1 : F[X]) ^ b ∣ P := by
    obtain ⟨T, hT⟩ := hQb
    refine ⟨-T, ?_⟩
    rw [hPQ, hT, mul_neg]
  have hP0 := specialized_constraints_kernel P a b hPd hPa hPb
  have hQ0 : Q = 0 := by simpa only [hP0, zero_add] using hsum
  have hvl : (fun j : Fin b => v (Sum.inl j)) = 0 :=
    shiftedDickson_high_sum_zero 0 0 h₂ a b _ hP0
  have hvr : (fun j : Fin a => v (Sum.inr j)) = 0 :=
    shiftedDickson_high_sum_zero 1 0 h₂ b a _ hQ0
  apply hvn
  funext j
  cases j with
  | inl j => exact congrFun hvl j
  | inr j => exact congrFun hvr j

/-- The actual two-family coefficient matrix is nonsingular over any
extension containing a transcendental parameter s when A and B are
polynomials in s with zero constant term. -/
theorem highDicksonMatrix_transcendental_det_ne_zero
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (h₂ : (2 : k) ≠ 0) (s : K) (hs : Transcendental k s)
    (U V : k[X]) (hU : U.eval 0 = 0) (hV : V.eval 0 = 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (highDicksonMatrix (Polynomial.aeval s U) (Polynomial.aeval s V) a b).det ≠ 0 := by
  let M := highDicksonMatrix U V a b
  have h0 : ((Polynomial.evalRingHom (0 : k)).mapMatrix M).det ≠ 0 := by
    change ((Polynomial.evalRingHom (0 : k)).mapMatrix
      (highDicksonMatrix U V a b)).det ≠ 0
    rw [highDicksonMatrix_map]
    change (highDicksonMatrix (U.eval 0) (V.eval 0) a b).det ≠ 0
    rw [hU, hV]
    exact highDicksonMatrix_zero_det_ne_zero h₂ a b ha hb
  have h := determinant_nonzero_at_transcendental s hs M h0
  change (((Polynomial.aeval s : k[X] →ₐ[k] K).toRingHom.mapMatrix
    (highDicksonMatrix U V a b))).det ≠ 0 at h
  rw [highDicksonMatrix_map] at h
  exact h

end
end Littlewood
