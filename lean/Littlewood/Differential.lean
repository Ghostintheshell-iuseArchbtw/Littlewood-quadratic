import Littlewood.Sections

namespace Littlewood

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

def dop (D f : F[X]) : F[X] := C 2 * D * f.derivative + D.derivative * f

theorem dop_power (D : F[X]) (k : ℕ) :
    dop D (D ^ k) = C ((2 * k + 1 : ℕ) : F) * D.derivative * D ^ k := by
  cases k with
  | zero => simp [dop]
  | succ k =>
    rw [dop, derivative_pow_succ]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    rw [pow_succ]
    ring

theorem dop_digitPolynomial {p : ℕ} [CharP F p] (hp : Odd p) (A B : F) :
    dop (quartic A B) (digitPolynomial p A B) = 0 := by
  obtain ⟨k, hk⟩ := hp
  have e : (p - 1) / 2 = k := by omega
  rw [digitPolynomial, e, dop_power, ← hk, CharP.cast_eq_zero F p, map_zero, zero_mul, zero_mul]

theorem derivative_zero_is_power {p : ℕ} [Fact p.Prime] [CharP F p]
    [PerfectRing F p] (P : F[X]) (h : P.derivative = 0) : ∃ V : F[X], V ^ p = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨(contract p P).map (frobeniusEquiv F p).symm, ?_⟩
  rw [← polynomial_expand_eq, expand_contract p h hp]

theorem squarefree_derivative_obstruction {p : ℕ} [Fact p.Prime] [CharP F p]
    [PerfectRing F p] (D L : F[X]) (hD : Squarefree D) (hL : L ≠ 0)
    (hdeg : D.natDegree + 2 * L.natDegree < p * D.natDegree)
    (h : (D * L ^ 2).derivative = 0) : False := by
  obtain ⟨V, hV⟩ := derivative_zero_is_power _ h
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hDV : D ∣ V := (hD.dvd_pow_iff_dvd hp).mp (hV ▸ dvd_mul_right D (L ^ 2))
  have hV₀ : V ≠ 0 := by
    intro e
    have hneq := mul_ne_zero hD.ne_zero (pow_ne_zero 2 hL)
    rw [e, zero_pow hp] at hV
    exact hneq hV.symm
  have h₁ := natDegree_le_of_dvd hDV hV₀
  have h₂ := congrArg Polynomial.natDegree hV
  rw [natDegree_pow, natDegree_mul hD.ne_zero (pow_ne_zero 2 hL), natDegree_pow] at h₂
  exact (not_lt_of_ge (Nat.mul_le_mul_left p h₁)) (h₂ ▸ hdeg)

theorem quartic_split_multiplicity_contradiction {p : ℕ} [Fact p.Prime] [CharP F p]
    [PerfectRing F p] (D L : F[X]) (hD : Squarefree D) (hD₄ : D.natDegree = 4)
    (hL : L ≠ 0) (hLn : L.natDegree ≤ p - 2) (h : dop D L = 0) : False := by
  have hdp : (D * L ^ 2).derivative = 0 := by
    have e : (D * L ^ 2).derivative = L * dop D L := by
      rw [derivative_mul, derivative_pow, dop]
      norm_num
      ring
    rw [e, h, mul_zero]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply squarefree_derivative_obstruction D L hD hL _ hdp
  rw [hD₄]
  omega

theorem dop_degree_bound {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (D f : F[X]) (hD : D.natDegree ≤ 4) (hf : f.natDegree ≤ p - 2) :
    (dop D f).natDegree ≤ p := by
  have hD' : D.derivative.natDegree ≤ 3 := (natDegree_derivative_le D).trans (by omega)
  have hf' : f.derivative.natDegree ≤ p - 3 := (natDegree_derivative_le f).trans (by omega)
  have h₁ : (D * f.derivative).natDegree ≤ 4 + (p - 3) :=
    natDegree_mul_le.trans (Nat.add_le_add hD hf')
  have h₂ : (D.derivative * f).natDegree ≤ 3 + (p - 2) :=
    natDegree_mul_le.trans (Nat.add_le_add hD' hf)
  have he : 4 + (p - 3) = p + 1 := by omega
  have he' : 3 + (p - 2) = p + 1 := by omega
  have hdeg : (dop D f).natDegree ≤ p + 1 := by
    unfold dop
    rw [mul_assoc]
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (he ▸ h₁)) (he' ▸ h₂))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases h : n = p + 1
  · subst n
    unfold dop
    rw [mul_assoc, coeff_add, coeff_C_mul]
    conv_lhs =>
      congr
      · congr
        · skip
        · rw [← he, coeff_mul_add_eq_of_natDegree_le hD hf',
            coeff_derivative, ← Nat.cast_succ, show p - 3 + 1 = p - 2 by omega]
      · rw [← he', coeff_mul_add_eq_of_natDegree_le hD' hf, coeff_derivative]
    have e : 2 * ((p - 2 : ℕ) : F) + 4 = 0 := by
      have e' : ((p - 2 : ℕ) : F) + 2 = (p : F) := by
        have hNat : p - 2 + 2 = p := by omega
        simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : F)) hNat
      rw [CharP.cast_eq_zero F p] at e'
      linear_combination 2 * e'
    rw [show (p - 3).succ = p - 2 by omega]
    linear_combination D.coeff 4 * f.coeff (p - 2) * e
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem dop_split {p : ℕ} [CharP F p] (D L U : F[X]) :
    dop D (L + X ^ p * U) = dop D L + X ^ p * dop D U := by
  unfold dop
  rw [derivative_add, derivative_mul, derivative_X_pow, CharP.cast_eq_zero F p, map_zero]
  ring

theorem dop_at_zero (D f : F[X]) :
    (dop D f).coeff 0 = 2 * D.coeff 0 * f.coeff 1 + D.coeff 1 * f.coeff 0 := by
  rw [dop, coeff_add, mul_coeff_zero, mul_coeff_zero, mul_coeff_zero,
    coeff_C_zero, coeff_derivative, coeff_derivative]
  simp

theorem dop_split_singular {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    (D L U : F[X]) (hD : D.natDegree ≤ 4) (hL : L.natDegree ≤ p - 2)
    (hL₀ : L.coeff 0 = 1)
    (hz : dop D (L + X ^ p * U) = 0) (hs : U.coeff 1 = L.coeff 1 * U.coeff 0) :
    dop D L = 0 ∧ dop D U = 0 := by
  rw [dop_split] at hz
  have hcoeff (j : ℕ) :
      (dop D L).coeff (p + j) + (dop D U).coeff j = 0 := by
    have e := congrArg (fun P : F[X] => P.coeff (p + j)) hz
    change (dop D L + X ^ p * dop D U).coeff (p + j) = (0 : F[X]).coeff (p + j) at e
    rw [coeff_add, add_comm p j, coeff_X_pow_mul, coeff_zero] at e
    simpa only [add_comm j p] using e
  have e₀ : (dop D L).coeff 0 = 0 := by
    have e := congrArg (fun P : F[X] => P.coeff 0) hz
    change (dop D L + X ^ p * dop D U).coeff 0 = (0 : F[X]).coeff 0 at e
    simpa only [coeff_add, coeff_X_pow_mul', if_neg (show ¬ p ≤ 0 by omega),
      coeff_zero, add_zero] using e
  have e₀' : (dop D U).coeff 0 = 0 := by
    rw [dop_at_zero, hL₀, mul_one] at e₀
    rw [dop_at_zero, hs]
    linear_combination U.coeff 0 * e₀
  have hdz : dop D U = 0 := by
    ext j
    cases j with
    | zero => simpa only [coeff_zero] using e₀'
    | succ j =>
      have hdeg := dop_degree_bound hp D L hD hL
      have h := hcoeff (j + 1)
      rw [coeff_eq_zero_of_natDegree_lt (show (dop D L).natDegree < p + (j + 1) by omega),
        zero_add] at h
      simpa only [coeff_zero] using h
  rw [hdz, mul_zero, add_zero] at hz
  exact ⟨hz, hdz⟩

open scoped PowerSeries

theorem split_at_missing_coefficient {p : ℕ} (hp : 3 ≤ p) (T : F[X])
    (hT : T.natDegree ≤ 2 * p - 2) (hH : T.coeff (p - 1) = 0) :
    ∃ L U : F[X], L.natDegree ≤ p - 2 ∧ T = L + X ^ p * U ∧
      L.coeff 0 = T.coeff 0 ∧ L.coeff 1 = T.coeff 1 ∧
      U.coeff 0 = T.coeff p ∧ U.coeff 1 = T.coeff (p + 1) := by
  let L := PowerSeries.trunc (p - 1) (T : F⟦X⟧)
  let U := PowerSeries.trunc (p - 1) (PowerSeries.mk (fun n => T.coeff (p + n)))
  have hl (j : ℕ) : L.coeff j = if j < p - 1 then T.coeff j else 0 := by
    simp only [L, PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  have hu (j : ℕ) : U.coeff j = if j < p - 1 then T.coeff (p + j) else 0 := by
    simp only [U, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
  refine ⟨L, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hl, if_neg (by omega)]
  · ext j
    rw [coeff_add, coeff_X_pow_mul', hl]
    by_cases h₁ : j < p - 1
    · rw [if_pos h₁, if_neg (by omega), add_zero]
    · by_cases h₂ : p ≤ j
      · rw [if_neg h₁, if_pos h₂, zero_add, hu, Nat.add_sub_of_le h₂]
        split_ifs with e
        · rfl
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [if_neg h₁, if_neg h₂, add_zero, show j = p - 1 by omega, hH]
  · rw [hl, if_pos (by omega)]
  · rw [hl, if_pos (by omega)]
  · rw [hu, if_pos (by omega), add_zero]
  · rw [hu, if_pos (by omega)]

theorem at_least_one_invertible_digit {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : 3 ≤ p) (hodd : Odd p) (A B : F) (hA : A ≠ 0)
    (hD : Squarefree (quartic A B)) :
    let T := digitPolynomial p A B
    det (column p T 0) (column p T (-1)) ≠ 0 ∨
      det (column p T 1) (column p T 0) ≠ 0 := by
  dsimp only
  let T := digitPolynomial p A B
  change det (column p T 0) (column p T (-1)) ≠ 0 ∨
    det (column p T 1) (column p T 0) ≠ 0
  have hT₀ : T.coeff 0 = 1 := by
    dsimp [T, digitPolynomial]
    rw [coeff_zero_eq_eval_zero, eval_pow, eval_quartic]
    simp
  have hv₀ : column p T 0 = (1, T.coeff p) := by
    change (intCoeff T ((0 : ℕ) : ℤ), intCoeff T ((p : ℤ) + 0)) = _
    rw [add_zero, intCoeff_natCast, intCoeff_natCast, hT₀]
  by_cases hH : T.coeff (p - 1) = 0
  · right
    intro hd
    have hv₁ : column p T 1 = (T.coeff 1, T.coeff (p + 1)) := by
      change (intCoeff T ((1 : ℕ) : ℤ), intCoeff T ((p : ℤ) + 1)) = _
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, intCoeff_natCast, intCoeff_natCast]
    rw [hv₁, hv₀] at hd
    have hs : T.coeff (p + 1) = T.coeff 1 * T.coeff p := by
      unfold det at hd
      simp only [mul_one] at hd
      exact (sub_eq_zero.mp hd).symm
    obtain ⟨L, U, hL, hsplit, hL₀, hL₁, hU₀, hU₁⟩ :=
      split_at_missing_coefficient hp T (digitPolynomial_natDegree p hodd A B hA).le hH
    have he : dop (quartic A B) (L + X ^ p * U) = 0 := by
      rw [← hsplit]
      exact dop_digitPolynomial hodd A B
    have hL₀' := hL₀.trans hT₀
    have hdp := (dop_split_singular hp _ _ _ (quartic_natDegree_le A B) hL hL₀' he
      (by rwa [hU₁, hU₀, hL₁])).1
    have hLne : L ≠ 0 := by
      intro e
      rw [e, coeff_zero] at hL₀'
      exact zero_ne_one hL₀'
    exact quartic_split_multiplicity_contradiction _ _ hD (quartic_natDegree A B hA) hLne hL hdp
  · left
    rwa [column_neg_one _ (by omega), hv₀, det, one_mul, mul_zero, sub_zero]

theorem singular_system_has_no_trap {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : 3 ≤ p) (hodd : Odd p) (A B : F) (hA : A ≠ 0)
    (hD : Squarefree (quartic A B)) {h : F⟦X⟧}
    (hh : (quartic A B : F⟦X⟧) * h ^ 2 = 1)
    (hsing : ∃ r : ℤ, 0 ≤ r ∧ r < p ∧
      det (column p (digitPolynomial p A B) r)
        (column p (digitPolynomial p A B) (r - 1)) = 0) :
    trappedStates h = ∅ := by
  let T := digitPolynomial p A B
  let v := column p T
  let σ := (frobeniusEquiv F p).symm
  let S := trappedStates h
  have hdeg : T.natDegree = 2 * p - 2 := digitPolynomial_natDegree p hodd A B hA
  have hfix : h = (T : F⟦X⟧) * h ^ p := by
    simpa only [T, digitPolynomial, Polynomial.coe_pow] using
      inverse_square_root_cartier_form _ h hodd hh
  have hfwd (r : ℤ) (hr : 0 ≤ r) (hrp : r < p) :
      Set.MapsTo (step σ (v r) (v (r - 1))) S S := by
    have hrₙ : r.toNat < p := by omega
    have e := Int.toNat_of_nonneg hr
    simpa only [v, σ, S, e] using
      trapped_forward hrₙ (show T.natDegree + 2 ≤ 2 * p by omega) hfix
  obtain ⟨hz, hi⟩ := trapped_excludes_zero_and_infinity h
  have hlast : (v ((p : ℤ) - 1)).2 = 0 := by
    exact intCoeff_above_degree _ _ (by omega)
  have hlead : (v ((p : ℤ) - 2)).2 ≠ 0 := by
    have e : (p : ℤ) + ((p : ℤ) - 2) = (T.natDegree : ℤ) := by omega
    change intCoeff T _ ≠ 0
    rw [e, intCoeff_natCast, coeff_natDegree]
    have hTd : T.natDegree ≠ 0 := by omega
    exact leadingCoeff_ne_zero.mpr (fun h => hTd (by simp [h]))
  have haxis := zero_not_trapped σ v p (by omega) S hi hz hfwd hlast hlead
  have hinv : ∃ r : ℤ, 0 ≤ r ∧ r < p ∧ det (v r) (v (r - 1)) ≠ 0 := by
    rcases at_least_one_invertible_digit hp hodd A B hA hD with h₀ | h₁
    · exact ⟨0, by omega, by omega, h₀⟩
    · exact ⟨1, by omega, by omega, h₁⟩
  by_contra hne
  exact no_mixed_rank_invariant σ v p S (Set.nonempty_iff_ne_empty.mpr hne)
    hz hi haxis hfwd hinv hsing

theorem singular_first_section_zero {p r : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hp : 3 ≤ p) (hodd : Odd p) (hr₀ : 0 < r) (hr : r < p)
    (A B : F) (hA : A ≠ 0) (hD : Squarefree (quartic A B))
    {h : F⟦X⟧} (hh : (quartic A B : F⟦X⟧) * h ^ 2 = 1)
    (hsing : ∃ j : ℤ, 0 ≤ j ∧ j < p ∧
      det (column p (digitPolynomial p A B) j)
        (column p (digitPolynomial p A B) (j - 1)) = 0) :
    ∃ n, PowerSeries.coeff (p * n + r) (distinguishedNumerator A * h) = 0 := by
  classical
  let T := digitPolynomial p A B
  have hd : T.natDegree + 2 ≤ 2 * p := by
    change (digitPolynomial p A B).natDegree + 2 ≤ 2 * p
    rw [digitPolynomial_natDegree p hodd A B hA]
    omega
  have hfix : h = (T : F⟦X⟧) * h ^ p := by
    simpa only [T, digitPolynomial, Polynomial.coe_pow] using
      inverse_square_root_cartier_form _ h hodd hh
  by_contra hnone
  have hf : zeroFree (cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h)) := by
    intro n
    rw [coeff_cartier, ← map_zero (frobeniusEquiv F p).symm,
      (frobeniusEquiv F p).symm.injective.ne_iff]
    exact fun e => hnone ⟨n, e⟩
  rw [cartier_first_section hr hr₀ hd hfix, ← state_mem_trapped_iff] at hf
  rw [singular_system_has_no_trap hp hodd A B hA hD hh hsing] at hf
  exact hf

end

end Littlewood
