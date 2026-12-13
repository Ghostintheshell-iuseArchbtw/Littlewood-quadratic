import Littlewood.CommonNumerator

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- The shared-square construction is the specialization of the
common-numerator construction with U=C₀=S and V=W=1. -/
theorem shared_square_fractional_degree {p : ℕ} [ExpChar F p]
    (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (S H : F[X]) (hS : S ≠ 0) (hH : H ≠ 0)
    (hr : H.natDegree < S.natDegree) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity (S ^ 2 + H))
    (hγd : laurentDegree γ = S.natDegree) (hγl : γ.leadingCoeff = S.leadingCoeff)
    (hcut : (S.natDegree : ℤ) < (p ^ m : ℕ)) :
    laurentDegree (fractionalPart (atInfinity (S ^ p ^ m) * γ)) =
      (S.natDegree : ℤ) + (p ^ m : ℕ) * ((H.natDegree : ℤ) - S.natDegree) := by
  have hlt : H.natDegree < (S ^ 2).natDegree := by
    rw [natDegree_pow]
    omega
  have hd : (S ^ 2 + H).natDegree = (S ^ 2).natDegree :=
    natDegree_add_eq_left_of_natDegree_lt hlt
  have hD : S ^ 2 + H ≠ 0 := by
    intro h
    rw [h, natDegree_zero, natDegree_pow] at hd
    omega
  have hres : (S ^ 2 + H) * (1 : F[X]) ^ 2 - S ^ 2 = H := by ring
  have hrz : (H.natDegree : ℤ) - S.natDegree ≤ -1 := by omega
  have hm := mul_le_mul_of_nonneg_left hrz (show (0 : ℤ) ≤ (p ^ m : ℕ) by positivity)
  have hneg : (S.natDegree : ℤ) + (p ^ m : ℕ) *
      ((H.natDegree : ℤ) - S.natDegree) < 0 := by linarith
  have hneg' : laurentDegree γ + (p ^ m : ℕ) *
      ((S.natDegree : ℤ) - 2 * S.natDegree +
        ((S ^ 2 + H) * (1 : F[X]) ^ 2 - S ^ 2).natDegree) < 0 := by
    rw [hγd, hres]
    convert hneg using 1 <;> ring
  have e := common_numerator_fractional_degree m k hQ (S ^ 2 + H) S 1 S 1
    hD hS one_ne_zero one_ne_zero (by simp) h₂ γ hγ
    (by simp [hγd]) (by simp [hγl]) (by rw [hres]; exact hH) hneg'
  rw [hγd, hres] at e
  convert e using 1 <;> ring

/-- Product of powers over a finite index set, with integer exponents. -/
theorem radical_tuple_prod_zpow {ι : Type*} (s : Finset ι)
    (ρ : ℝ) (hρ : ρ ≠ 0) (e : ι → ℤ) :
    (∏ i ∈ s, ρ ^ e i) = ρ ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hρ]

/-- Exact simultaneous product for any finite tuple sharing a square
part. The number of components is unrestricted. -/
theorem shared_square_tuple_product {p : ℕ} [ExpChar F p]
    {ι : Type*} [Fintype ι] (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (S : F[X]) (H : ι → F[X]) (hS : S ≠ 0)
    (hH : ∀ i, H i ≠ 0) (hr : ∀ i, (H i).natDegree < S.natDegree)
    (h₂ : (2 : F) ≠ 0) (γ : ι → F⸨X⸩)
    (hγ : ∀ i, γ i ^ 2 = atInfinity (S ^ 2 + H i))
    (hγd : ∀ i, laurentDegree (γ i) = S.natDegree)
    (hγl : ∀ i, (γ i).leadingCoeff = S.leadingCoeff)
    (hcut : (S.natDegree : ℤ) < (p ^ m : ℕ))
    (ρ : ℝ) (hρ : 1 < ρ) :
    polynomialNorm ρ (S ^ p ^ m) *
      (∏ i, fractionalNorm ρ (atInfinity (S ^ p ^ m) * γ i)) =
      ρ ^ ((Fintype.card ι : ℤ) * S.natDegree + (p ^ m : ℕ) *
        ((∑ i, ((H i).natDegree : ℤ)) - ((Fintype.card ι : ℤ) - 1) * S.natDegree)) := by
  classical
  have hρn : ρ ≠ 0 := by positivity
  have e (i : ι) := shared_square_fractional_degree m k hQ S (H i)
    hS (hH i) (hr i) h₂ (γ i) (hγ i) (hγd i) (hγl i) hcut
  have hf (i : ι) : fractionalPart (atInfinity (S ^ p ^ m) * γ i) ≠ 0 := by
    intro hz
    have hrz : ((H i).natDegree : ℤ) - S.natDegree ≤ -1 := by have := hr i; omega
    have hm := mul_le_mul_of_nonneg_left hrz (show (0 : ℤ) ≤ (p ^ m : ℕ) by positivity)
    have hn : laurentDegree (fractionalPart (atInfinity (S ^ p ^ m) * γ i)) < 0 := by
      rw [e i]
      linarith
    rw [hz] at hn
    simp [laurentDegree] at hn
  unfold polynomialNorm fractionalNorm
  simp only [if_neg (pow_ne_zero _ hS), if_neg (hf _)]
  have hp : (∏ i, (if fractionalPart (atInfinity (S ^ p ^ m) * γ i) = 0
      then 0 else ρ ^ laurentDegree (fractionalPart (atInfinity (S ^ p ^ m) * γ i)))) =
      ∏ i, ρ ^ ((S.natDegree : ℤ) + (p ^ m : ℕ) * ((H i).natDegree - (S.natDegree : ℤ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (hf i), e i]
  simp only [if_neg (hf _)] at hp
  rw [hp, radical_tuple_prod_zpow _ ρ hρn, ← zpow_add₀ hρn]
  congr 1
  rw [natDegree_pow, Nat.cast_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact individual error in the common-factor construction.
Here Q=p^m=2k+1, and the denominator is S^k. -/
theorem common_factor_fractional_degree {p : ℕ} [ExpChar F p]
    (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (S H : F[X]) (hS : S ≠ 0) (hH : H ≠ 0)
    (hr : H.natDegree < S.natDegree) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity (S * (S + H)))
    (hγd : laurentDegree γ = S.natDegree) (hγl : γ.leadingCoeff = S.leadingCoeff)
    (hneg : (p ^ m : ℕ) * (H.natDegree : ℤ) - (k : ℤ) * S.natDegree < 0) :
    laurentDegree (fractionalPart (atInfinity (S ^ k) * γ)) =
      (p ^ m : ℕ) * (H.natDegree : ℤ) - (k : ℤ) * S.natDegree := by
  haveI : ExpChar F[X] p := expChar_of_injective_ringHom Polynomial.C_injective p
  let T := S + H
  let N := S ^ k
  let P := T ^ (k + 1)
  let D := S * T
  have hTd : T.natDegree = S.natDegree := natDegree_add_eq_left_of_natDegree_lt hr
  have hTl : T.leadingCoeff = S.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree hr)
  have hT : T ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hTd
    omega
  have hN : N ≠ 0 := pow_ne_zero _ hS
  have hP : P ≠ 0 := pow_ne_zero _ hT
  have hγn : γ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hγ
    exact atInfinity_ne_zero (mul_ne_zero hS hT) hγ.symm
  have hPd : (P.natDegree : ℤ) = (N.natDegree : ℤ) + laurentDegree γ := by
    dsimp only [P, N]
    rw [natDegree_pow, natDegree_pow, hTd, hγd]
    push_cast
    ring
  have hPl : P.leadingCoeff = N.leadingCoeff * γ.leadingCoeff := by
    dsimp only [P, N]
    rw [leadingCoeff_pow, leadingCoeff_pow, hTl, hγl, pow_succ]
  have hres : P ^ 2 - D * N ^ 2 = T * H ^ p ^ m :=
    common_factor_residual S H m k hQ
  have hR : P ^ 2 - D * N ^ 2 ≠ 0 := hres.trans_ne (mul_ne_zero hT (pow_ne_zero _ hH))
  have hRd : ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ =
      (p ^ m : ℕ) * (H.natDegree : ℤ) - (k : ℤ) * S.natDegree := by
    rw [hres, natDegree_mul hT (pow_ne_zero _ hH), natDegree_pow, hTd, hγd]
    dsimp only [N]
    rw [natDegree_pow]
    push_cast
    ring
  have e := general_radical_fractional_degree_of_residual N P D hN hP h₂ γ hγn hγ hPd hPl hR
    (by rw [hRd]; exact hneg)
  rw [hRd] at e
  exact e

/-- The manuscript's common-factor saving condition supplies both
negative error degrees as soon as Q exceeds the shared degree. -/
theorem common_factor_cutoff (h r₁ r₂ Q k : ℤ)
    (hQ : Q = 2 * k + 1) (hQn : 0 ≤ Q) (hcut : h < Q)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs : 2 * (r₁ + r₂) < h) :
    Q * r₁ - k * h < 0 ∧ Q * r₂ - k * h < 0 := by
  have e₁ : 2 * r₁ - h ≤ -1 := by omega
  have e₂ : 2 * r₂ - h ≤ -1 := by omega
  have b₁ := mul_le_mul_of_nonneg_left e₁ hQn
  have b₂ := mul_le_mul_of_nonneg_left e₂ hQn
  have he := congrArg (fun x : ℤ => x * h) hQ
  constructor <;> nlinarith only [b₁, b₂, he, hcut]

/-- Exact common-factor pair product, with an explicit sufficient cutoff. -/
theorem common_factor_pair_product {p : ℕ} [ExpChar F p]
    (m k : ℕ) (hQ : p ^ m = 2 * k + 1)
    (S H₁ H₂ : F[X]) (hS : S ≠ 0) (hH₁ : H₁ ≠ 0) (hH₂ : H₂ ≠ 0)
    (hr₁ : H₁.natDegree < S.natDegree) (hr₂ : H₂.natDegree < S.natDegree)
    (h₂ : (2 : F) ≠ 0) (α β : F⸨X⸩)
    (ha : α ^ 2 = atInfinity (S * (S + H₁)))
    (hb : β ^ 2 = atInfinity (S * (S + H₂)))
    (had : laurentDegree α = S.natDegree) (hbd : laurentDegree β = S.natDegree)
    (hal : α.leadingCoeff = S.leadingCoeff) (hbl : β.leadingCoeff = S.leadingCoeff)
    (hs : 2 * ((H₁.natDegree : ℤ) + H₂.natDegree) < S.natDegree)
    (hcut : (S.natDegree : ℤ) < (p ^ m : ℕ)) (ρ : ℝ) (hρ : 1 < ρ) :
    littlewoodProduct ρ α β (S ^ k) =
      ρ ^ ((p ^ m : ℕ) * ((H₁.natDegree : ℤ) + H₂.natDegree) -
        (k : ℤ) * S.natDegree) := by
  have hQi : ((p ^ m : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hQ
  obtain ⟨hn₁, hn₂⟩ := common_factor_cutoff S.natDegree H₁.natDegree H₂.natDegree
    (p ^ m : ℕ) k hQi (by positivity) hcut (by positivity) (by positivity) hs
  have ea := common_factor_fractional_degree m k hQ S H₁ hS hH₁ hr₁ h₂ α ha had hal hn₁
  have eb := common_factor_fractional_degree m k hQ S H₂ hS hH₂ hr₂ h₂ β hb hbd hbl hn₂
  have hfa : fractionalPart (atInfinity (S ^ k) * α) ≠ 0 := by
    intro hz
    have hn : laurentDegree (fractionalPart (atInfinity (S ^ k) * α)) < 0 := ea ▸ hn₁
    rw [hz] at hn
    simp [laurentDegree] at hn
  have hfb : fractionalPart (atInfinity (S ^ k) * β) ≠ 0 := by
    intro hz
    have hn : laurentDegree (fractionalPart (atInfinity (S ^ k) * β)) < 0 := eb ▸ hn₂
    rw [hz] at hn
    simp [laurentDegree] at hn
  rw [radical_product_exponent ρ (by positivity) α β _ (pow_ne_zero _ hS) hfa hfb]
  congr 1
  unfold radicalScore
  rw [ea, eb, natDegree_pow, Nat.cast_mul]
  ring

end
end Littlewood
