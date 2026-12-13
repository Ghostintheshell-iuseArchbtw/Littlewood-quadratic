import Littlewood.Cartier
import Littlewood.Projective
import Littlewood.Quartic
import Littlewood.SquareRoot

namespace Littlewood

open PowerSeries
open scoped Polynomial PowerSeries

noncomputable section

variable {F : Type*} [Field F]

def intCoeff (T : F[X]) (i : ℤ) : F :=
  if 0 ≤ i then T.coeff i.toNat else 0

@[simp] theorem intCoeff_natCast (T : F[X]) (i : ℕ) : intCoeff T (i : ℤ) = T.coeff i := by
  simp [intCoeff]

def column (p : ℕ) (T : F[X]) (i : ℤ) : F × F :=
  (intCoeff T i, intCoeff T ((p : ℤ) + i))

theorem column_neg_one (p : ℕ) (hp : 0 < p) (T : F[X]) :
    column p T (-1) = (0, T.coeff (p - 1)) := by
  have e : ((p : ℤ) + -1) = ((p - 1 : ℕ) : ℤ) := by omega
  simp [column, e, intCoeff]

def digitPolynomial (p : ℕ) (A B : F) : F[X] := quartic A B ^ ((p - 1) / 2)

theorem digitPolynomial_natDegree (p : ℕ) (hp : Odd p) (A B : F) (hA : A ≠ 0) :
    (digitPolynomial p A B).natDegree = 2 * p - 2 := by
  rw [digitPolynomial, Polynomial.natDegree_pow, quartic_natDegree A B hA]
  obtain ⟨m, hm⟩ := hp
  omega

theorem quartic_normalized_series (A B : F) (h₂ : (2 : F) ≠ 0) :
    ∃! h : F⟦X⟧, constantCoeff h = 1 ∧ (quartic A B : F⟦X⟧) * h ^ 2 = 1 := by
  apply exists_unique_inverse_square_root _ h₂
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, quartic_coeff_zero]

theorem coeff_polynomial_mul_X_pow (T : F[X]) (n j : ℕ) :
    coeff n ((T : F⟦X⟧) * PowerSeries.X ^ j) = intCoeff T ((n : ℤ) - j) := by
  rw [coeff_mul_X_pow']
  by_cases h : j ≤ n
  · rw [if_pos h, Polynomial.coeff_coe, show (n : ℤ) - j = ((n - j : ℕ) : ℤ) by omega,
      intCoeff_natCast]
  · rw [if_neg h, intCoeff, if_neg (by omega)]

def linearNumerator (v : F × F) : F⟦X⟧ := C v.1 + C v.2 * PowerSeries.X

def distinguishedNumerator (A : F) : F⟦X⟧ := 1 + C A * PowerSeries.X ^ 2

theorem linearNumerator_coeff (T : F[X]) (v : F × F) (n : ℕ) :
    coeff n (linearNumerator v * (T : F⟦X⟧)) =
      v.1 * intCoeff T n + v.2 * intCoeff T ((n : ℤ) - 1) := by
  rw [linearNumerator, add_mul, map_add, mul_assoc, mul_comm PowerSeries.X,
    coeff_C_mul, coeff_C_mul, ← pow_one PowerSeries.X, coeff_polynomial_mul_X_pow,
    Polynomial.coeff_coe, intCoeff_natCast, Nat.cast_one]

theorem distinguishedNumerator_coeff (T : F[X]) (A : F) (n : ℕ) :
    coeff n (distinguishedNumerator A * (T : F⟦X⟧)) =
      intCoeff T n + A * intCoeff T ((n : ℤ) - 2) := by
  rw [distinguishedNumerator, add_mul, one_mul, map_add, mul_assoc,
    mul_comm (PowerSeries.X ^ 2), coeff_C_mul, coeff_polynomial_mul_X_pow,
    Polynomial.coeff_coe, intCoeff_natCast, Nat.cast_ofNat]

def initialColumn (p : ℕ) (T : F[X]) (A : F) (r : ℤ) : F × F :=
  (intCoeff T r + A * intCoeff T (r - 2),
    intCoeff T ((p : ℤ) + r) + A * intCoeff T ((p : ℤ) + (r - 2)))

theorem intCoeff_above_degree (T : F[X]) (i : ℤ) (hi : (T.natDegree : ℤ) < i) :
    intCoeff T i = 0 := by
  rw [intCoeff, if_pos (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem cartier_linear_numerator {p r : ℕ}
    (σ : F ≃+* F) (T : F[X]) (hd : T.natDegree + 2 ≤ 2 * p)
    (v : F × F) :
    cartier σ p r (linearNumerator v * (T : F⟦X⟧)) =
      linearNumerator (transport σ.symm (column p T r) (column p T ((r : ℤ) - 1)) v) := by
  ext n
  rw [coeff_cartier, linearNumerator_coeff]
  rcases n with _ | (_ | n)
  · simp [linearNumerator, transport, columnMap, column]
  · simp [linearNumerator, transport, columnMap, column, add_sub_assoc]
  · have he : 2 * p ≤ p * (n + 1 + 1) := by
      simpa [mul_comm p 2] using Nat.mul_le_mul_left p (show 2 ≤ n + 1 + 1 by omega)
    have hn : 2 * (p : ℤ) ≤ ((p * (n + 1 + 1) + r : ℕ) : ℤ) := by omega
    rw [intCoeff_above_degree _ _ (by omega), intCoeff_above_degree _ _ (by omega)]
    simp [linearNumerator]

theorem cartier_distinguished_numerator {p r : ℕ} (hr : 0 < r)
    (σ : F ≃+* F) (T : F[X]) (hd : T.natDegree + 2 ≤ 2 * p) (A : F) :
    cartier σ p r (distinguishedNumerator A * (T : F⟦X⟧)) =
      linearNumerator ((fun w : F × F => (σ.symm w.1, σ.symm w.2)) (initialColumn p T A r)) := by
  ext n
  rw [coeff_cartier, distinguishedNumerator_coeff]
  rcases n with _ | (_ | n)
  · simp [linearNumerator, initialColumn]
  · simp [linearNumerator, initialColumn, add_sub_assoc]
  · have he : 2 * p ≤ p * (n + 1 + 1) := by
      simpa [mul_comm p 2] using Nat.mul_le_mul_left p (show 2 ≤ n + 1 + 1 by omega)
    have hn : 2 * (p : ℤ) < ((p * (n + 1 + 1) + r : ℕ) : ℤ) := by omega
    rw [intCoeff_above_degree _ _ (by omega), intCoeff_above_degree _ _ (by omega)]
    simp [linearNumerator]

theorem cartier_linear_section {p r : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hr : r < p) {T : F[X]} (hd : T.natDegree + 2 ≤ 2 * p)
    {h : F⟦X⟧} (hfix : h = (T : F⟦X⟧) * h ^ p) (v : F × F) :
    cartier (frobeniusEquiv F p) p r (linearNumerator v * h) =
      linearNumerator (transport (frobeniusEquiv F p).symm
        (column p T r) (column p T ((r : ℤ) - 1)) v) * h := by
  have e : linearNumerator v * h = (linearNumerator v * (T : F⟦X⟧)) * h ^ p := by
    rw [mul_assoc, ← hfix]
  rw [e, cartier_mul_power hr, cartier_linear_numerator _ _ hd]

theorem cartier_first_section {p r : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hr : r < p) (hr₀ : 0 < r) {T : F[X]} (hd : T.natDegree + 2 ≤ 2 * p)
    {h : F⟦X⟧} (hfix : h = (T : F⟦X⟧) * h ^ p) (A : F) :
    cartier (frobeniusEquiv F p) p r (distinguishedNumerator A * h) =
      linearNumerator ((fun w : F × F =>
        ((frobeniusEquiv F p).symm w.1, (frobeniusEquiv F p).symm w.2))
        (initialColumn p T A r)) * h := by
  have e : distinguishedNumerator A * h =
      (distinguishedNumerator A * (T : F⟦X⟧)) * h ^ p := by
    rw [mul_assoc, ← hfix]
  rw [e, cartier_mul_power hr, cartier_distinguished_numerator hr₀ _ _ hd]

def zeroFree (f : F⟦X⟧) : Prop := ∀ n, coeff n f ≠ 0

def trappedStates (h : F⟦X⟧) : Set (State F) :=
  {s | zeroFree (linearNumerator (representative s) * h)}

theorem zeroFree_cartier (σ : F ≃+* F) (p r : ℕ) {f : F⟦X⟧} (hf : zeroFree f) :
    zeroFree (cartier σ p r f) := by
  intro n
  rw [coeff_cartier, ← map_zero σ.symm, σ.symm.injective.ne_iff]
  exact hf _

theorem linearNumerator_scale (c : F) (v : F × F) :
    linearNumerator (scale c v) = C c * linearNumerator v := by
  simp only [linearNumerator, scale, map_mul, mul_add, mul_assoc]

theorem state_mem_trapped_iff (v : F × F) (h : F⟦X⟧) :
    state v ∈ trappedStates h ↔ zeroFree (linearNumerator v * h) := by
  obtain ⟨c, hc, e⟩ := exists_scale_representative v
  change zeroFree (linearNumerator (representative (state v)) * h) ↔ _
  have es : linearNumerator v = C c * linearNumerator (representative (state v)) :=
    (congrArg linearNumerator e).trans (linearNumerator_scale c _)
  rw [es, mul_assoc]
  simp only [zeroFree, coeff_C_mul, mul_ne_zero_iff]
  exact ⟨fun hf n => ⟨hc, hf n⟩, fun hf n => (hf n).2⟩

theorem trapped_excludes_zero_and_infinity (h : F⟦X⟧) :
    (none : State F) ∉ trappedStates h ∧ (some none : State F) ∉ trappedStates h := by
  constructor <;> intro hf
  · exact hf 0 (by simp [linearNumerator, representative])
  · exact hf 0 (by simp [linearNumerator, representative])

theorem trapped_forward {p r : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    (hr : r < p) {T : F[X]} (hd : T.natDegree + 2 ≤ 2 * p)
    {h : F⟦X⟧} (hfix : h = (T : F⟦X⟧) * h ^ p) :
    Set.MapsTo (step (frobeniusEquiv F p).symm (column p T r)
      (column p T ((r : ℤ) - 1))) (trappedStates h) (trappedStates h) := by
  intro s hs
  change state (transport _ _ _ _) ∈ trappedStates h
  rw [state_mem_trapped_iff, ← cartier_linear_section hr hd hfix]
  exact zeroFree_cartier _ p r hs

theorem distinguished_initial_coefficients {A B : F} {h : F⟦X⟧} (h₂ : (2 : F) ≠ 0)
    (h₀ : constantCoeff h = 1) (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    coeff 0 (distinguishedNumerator A * h) = 1 ∧
      coeff 1 (distinguishedNumerator A * h) = 2 := by
  have hd₀ : constantCoeff (quartic A B : F⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, quartic_coeff_zero]
  have hd₁ : coeff 1 (quartic A B : F⟦X⟧) = -4 := by
    rw [Polynomial.coeff_coe, quartic_expand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X]
    norm_num
  have h₁ : coeff 1 h = 2 := by
    have e := congrArg (coeff 1) hD
    change coeff 1 ((quartic A B : F⟦X⟧) * h ^ 2) = coeff 1 (1 : F⟦X⟧) at e
    rw [coeff_one_mul, hd₁, hd₀, map_pow, h₀, coeff_one_pow, h₀, coeff_one] at e
    have e' : (2 : F) * (coeff 1 h - 2) = 0 := by
      norm_num at e
      linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left h₂)
  have e (n : ℕ) (hn : n < 2) : coeff n (distinguishedNumerator A * h) = coeff n h := by
    rw [distinguishedNumerator, add_mul, one_mul, map_add, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul', if_neg (Nat.not_le_of_lt hn), mul_zero, add_zero]
  rw [e 0 (by decide), e 1 (by decide), coeff_zero_eq_constantCoeff_apply, h₀, h₁]
  exact ⟨rfl, rfl⟩

end

end Littlewood
