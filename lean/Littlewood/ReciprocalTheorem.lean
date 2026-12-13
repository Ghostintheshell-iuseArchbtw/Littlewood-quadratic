import Littlewood.ReciprocalAffine

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries Classical

variable {F : Type*} [Field F]

def polynomialNorm (ρ : ℝ) (P : F[X]) : ℝ :=
  if P = 0 then 0 else ρ ^ (P.natDegree : ℤ)

def fractionalNorm (ρ : ℝ) (x : F⸨X⸩) : ℝ :=
  if fractionalPart x = 0 then 0 else ρ ^ laurentDegree (fractionalPart x)

def littlewoodProduct (ρ : ℝ) (θ φ : F⸨X⸩) (P : F[X]) : ℝ :=
  polynomialNorm ρ P * fractionalNorm ρ (atInfinity P * θ) * fractionalNorm ρ (atInfinity P * φ)

theorem reciprocal_product_exponent (ρ : ℝ) (hρ : ρ ≠ 0) (α β : F⸨X⸩) (M : F[X])
    (hM : M ≠ 0) (hα : fractionalPart (atInfinity M / α) ≠ 0)
    (hβ : fractionalPart (atInfinity M / β) ≠ 0) :
    littlewoodProduct ρ α⁻¹ β⁻¹ M = ρ ^ (-reciprocalScore α β M - 2) := by
  unfold littlewoodProduct polynomialNorm fractionalNorm
  simp only [← div_eq_mul_inv, if_neg hM, if_neg hα, if_neg hβ, ← zpow_add₀ hρ]
  congr 1
  unfold reciprocalScore reciprocalOrder
  ring

theorem reciprocalOrder_frobenius {p : ℕ} [ExpChar F p] (m : ℕ) (hp : Odd p)
    (M D : F[X]) (γ : F⸨X⸩) (hD : D.natDegree = 2) (hγ : γ ^ 2 = atInfinity D)
    (hγ₀ : γ ≠ 0) (hE : fractionalPart (atInfinity M / γ) ≠ 0)
    (hκ : 0 ≤ reciprocalOrder γ M) :
    reciprocalOrder γ (M ^ p ^ m) = (p ^ m : ℕ) * reciprocalOrder γ M := by
  obtain ⟨k, hQ⟩ := hp.pow (n := m)
  let x := atInfinity M / γ
  have hD₀ : D ≠ 0 := by intro e; rw [e, natDegree_zero] at hD; omega
  have hsum : x = atInfinity (polynomialPart x) + fractionalPart x := by unfold fractionalPart; ring
  have hdeg : laurentDegree (fractionalPart x) = -reciprocalOrder γ M - 1 := by
    unfold reciprocalOrder
    ring
  have e := reciprocal_scaled_error M (polynomialPart x) D γ (fractionalPart x) m k
    hQ hD hD₀ hγ hγ₀ hE hsum (reciprocalOrder γ M) hκ hdeg
  change -laurentDegree (fractionalPart (atInfinity (M ^ p ^ m) / γ)) - 1 = _
  rw [e]
  ring

theorem reciprocal_witness_power_identity {p : ℕ} [Fact p.Prime] [CharP F p] [Fintype F]
    (hp : Odd p) (ρ : ℝ) (hρ : 1 < ρ) (M D₁ D₂ : F[X]) (α β : F⸨X⸩)
    (hM : M ≠ 0) (hD₁ : D₁.natDegree = 2) (hD₂ : D₂.natDegree = 2)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂)
    (hα : α ^ 2 = atInfinity D₁) (hβ : β ^ 2 = atInfinity D₂) (hα₀ : α ≠ 0) (hβ₀ : β ≠ 0)
    (hκ₁ : 0 ≤ reciprocalOrder α M) (hκ₂ : 0 ≤ reciprocalOrder β M) (m : ℕ) :
    littlewoodProduct ρ α⁻¹ β⁻¹ (M ^ (Fintype.card F) ^ m) =
      ρ ^ (-((Fintype.card F ^ m : ℕ) : ℤ) * reciprocalScore α β M - 2) := by
  obtain ⟨e, _, he⟩ := FiniteField.card F p
  have hq : Fintype.card F ^ m = p ^ ((e : ℕ) * m) := by rw [he, pow_mul]
  have hnα (N : F[X]) (hN : N ≠ 0) : fractionalPart (atInfinity N / α) ≠ 0 :=
    reciprocal_fractionalPart_ne_zero D₁ N hs₁ (by omega) hN α hα₀ hα
  have hnβ (N : F[X]) (hN : N ≠ 0) : fractionalPart (atInfinity N / β) ≠ 0 :=
    reciprocal_fractionalPart_ne_zero D₂ N hs₂ (by omega) hN β hβ₀ hβ
  let N := M ^ (Fintype.card F) ^ m
  have hN : N ≠ 0 := pow_ne_zero _ hM
  change littlewoodProduct ρ α⁻¹ β⁻¹ N = _
  rw [reciprocal_product_exponent ρ (by positivity) α β N hN (hnα N hN) (hnβ N hN)]
  congr 1
  unfold reciprocalScore
  have ea : reciprocalOrder α N = (Fintype.card F ^ m : ℕ) * reciprocalOrder α M := by
    unfold N
    rw [hq]
    exact reciprocalOrder_frobenius _ hp M D₁ α hD₁ hα hα₀ (hnα M hM) hκ₁
  have eb : reciprocalOrder β N = (Fintype.card F ^ m : ℕ) * reciprocalOrder β M := by
    unfold N
    rw [hq]
    exact reciprocalOrder_frobenius _ hp M D₂ β hD₂ hβ hβ₀ (hnβ M hM) hκ₂
  have hNd : N.natDegree = Fintype.card F ^ m * M.natDegree := natDegree_pow _ _
  rw [ea, eb, hNd]
  push_cast
  ring

theorem reciprocal_quadratic_power_saving [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (a b A B : F) (hA : A ≠ 0) (hB : B ≠ 0)
    (α β : F⸨X⸩) (hα : α ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hβ : β ^ 2 = atInfinity ((X - C b) ^ 2 + C B))
    (hα₀ : α.coeff (-1) = 1) (hβ₀ : β.coeff (-1) = 1)
    (hαb : ∀ i < -1, α.coeff i = 0) (hβb : ∀ i < -1, β.coeff i = 0) :
    ∃ M : F[X], 0 < M.natDegree ∧ 1 ≤ reciprocalOrder α M ∧ 1 ≤ reciprocalOrder β M ∧
      1 ≤ reciprocalScore α β M ∧ ∀ ρ : ℝ, 1 < ρ → ∀ m : ℕ,
      littlewoodProduct ρ α⁻¹ β⁻¹ (M ^ (Fintype.card F) ^ m) =
        ρ ^ (-((Fintype.card F ^ m : ℕ) : ℤ) * reciprocalScore α β M - 2) := by
  obtain ⟨M, hMd, hκ₁, hκ₂, hL⟩ := reciprocal_witness hp h₂ a b A B hA hB α β hα hβ hα₀ hβ₀ hαb hβb
  have hM : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hMd; omega
  have hαn : α ≠ 0 := by intro e; simp [e] at hα₀
  have hβn : β ≠ 0 := by intro e; simp [e] at hβ₀
  refine ⟨M, hMd, hκ₁, hκ₂, hL, fun ρ hρ m => ?_⟩
  exact reciprocal_witness_power_identity hp ρ hρ M _ _ α β hM
    (quadratic_radicand_degree a A) (quadratic_radicand_degree b B)
    (quadratic_radicand_separable a A h₂ hA).squarefree (quadratic_radicand_separable b B h₂ hB).squarefree
    hα hβ hαn hβn (by omega) (by omega) m

theorem power_saving_implies_littlewood {q : ℕ} (hq : 1 < q) {ρ : ℝ} (hρ : 1 < ρ)
    (M : F[X]) (hM : M ≠ 0) (θ φ : F⸨X⸩) (c L : ℤ) (hL : 1 ≤ L)
    (h : ∀ m : ℕ, littlewoodProduct ρ θ φ (M ^ q ^ m) = ρ ^ (c - (q ^ m : ℕ) * L)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N < ε := by
  intro ε hε
  have hρ₀ : 0 < ρ := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ hρ₀).mpr hρ)
  let m := n + c.toNat
  have hm : m ≤ q ^ m := Nat.le_of_lt (Nat.lt_pow_self hq)
  have hm' : (m : ℤ) ≤ (q ^ m : ℕ) := by exact_mod_cast hm
  have he : c - (q ^ m : ℕ) * L ≤ -(n : ℤ) := by
    have hh : c ≤ (c.toNat : ℤ) := by omega
    have hmEq : (m : ℤ) = (n : ℤ) + (c.toNat : ℤ) := Nat.cast_add n c.toNat
    have hmul : ((q ^ m : ℕ) : ℤ) ≤ (q ^ m : ℕ) * L := le_mul_of_one_le_right (by positivity) hL
    omega
  refine ⟨M ^ q ^ m, pow_ne_zero _ hM, ?_⟩
  rw [h m]
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le he)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

theorem littlewoodProduct_nonneg (ρ : ℝ) (hρ : 0 < ρ) (θ φ : F⸨X⸩) (N : F[X]) :
    0 ≤ littlewoodProduct ρ θ φ N := by
  have hN : 0 ≤ polynomialNorm ρ N := by unfold polynomialNorm; split <;> positivity
  have hf (x : F⸨X⸩) : 0 ≤ fractionalNorm ρ x := by unfold fractionalNorm; split <;> positivity
  exact mul_nonneg (mul_nonneg hN (hf _)) (hf _)

theorem littlewood_infimum_zero (ρ : ℝ) (hρ : 0 < ρ) (θ φ : F⸨X⸩)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N < ε) :
    sInf {x : ℝ | ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N = x} = 0 := by
  let S : Set ℝ := {x | ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N = x}
  have hb : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨n, hn, rfl⟩
    exact littlewoodProduct_nonneg ρ hρ θ φ n
  have hS : S.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  apply le_antisymm _ (le_csInf hS hb)
  by_contra! hp
  obtain ⟨N, hN, hlt⟩ := h (sInf S) hp
  exact (csInf_le ⟨0, hb⟩ (show littlewoodProduct ρ θ φ N ∈ S from ⟨N, hN, rfl⟩)).not_gt hlt

theorem polynomialNorm_power_saving_conversion (ρ : ℝ) (hρ : 1 < ρ)
    (M : F[X]) (hd : 0 < M.natDegree) (Q : ℕ) (c L : ℤ) :
    ρ ^ (c - (Q : ℤ) * L) = ρ ^ c * (polynomialNorm ρ (M ^ Q)) ^ (-(L : ℝ) / (M.natDegree : ℝ)) := by
  have hM : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hd; omega
  have hr : 0 < ρ := by linarith
  have hd' : (M.natDegree : ℝ) ≠ 0 := by positivity
  rw [polynomialNorm, if_neg (pow_ne_zero _ hM), natDegree_pow]
  simp only [← Real.rpow_intCast]
  rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  push_cast
  field_simp
  ring

end
end Littlewood
