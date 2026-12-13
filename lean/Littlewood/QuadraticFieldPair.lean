import Littlewood.FieldPair
import Littlewood.QuadraticFieldRepresentation

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

theorem separable_quadratic_completing_square (D : F[X]) (hd : D.natDegree = 2)
    (hs : D.Separable) (hL : IsSquare D.leadingCoeff) (h₂ : (2 : F) ≠ 0) :
    ∃ s a A : F, s ≠ 0 ∧ A ≠ 0 ∧ D = C (s ^ 2) * ((X - C a) ^ 2 + C A) := by
  obtain ⟨s, hls⟩ := hL
  have hs₀ : s ≠ 0 := by
    intro h
    have hD : D ≠ 0 := by intro e; rw [e, natDegree_zero] at hd; omega
    exact (leadingCoeff_ne_zero.mpr hD) (by simpa [h] using hls)
  let u := s ^ 2
  have hu : u ≠ 0 := pow_ne_zero _ hs₀
  let a := -(D.coeff 1 / (2 * u))
  let A := D.coeff 0 / u - a ^ 2
  have e₁ : -(2 * u * a) = D.coeff 1 := by dsimp only [a]; field_simp
  have e₀ : u * (a ^ 2 + A) = D.coeff 0 := by dsimp only [A]; field_simp; ring
  have el : D.coeff 2 = u := by rw [← hd, coeff_natDegree, hls]; exact (pow_two s).symm
  have e : D = C u * ((X - C a) ^ 2 + C A) := by
    calc
      _ = C (D.coeff 0) + C (D.coeff 1) * X + C u * X ^ 2 := by
        conv_lhs => rw [D.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one, el]
      _ = _ := by
        rw [← e₀, ← e₁]
        simp only [map_mul, map_neg, map_add, map_pow, map_ofNat]
        ring
  have hA : A ≠ 0 := by
    intro z
    have hunit : IsUnit (X - C a) := hs.squarefree _ (by
      use C u
      rw [e, z, map_zero, add_zero, pow_two, mul_comm])
    have hdeg := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_X_sub_C] at hdeg
    omega
  exact ⟨s, a, A, hs₀, hA, e⟩

theorem normalized_radical_for_quadratic (D : F[X]) (hd : D.natDegree = 2)
    (hs : D.Separable) (hL : IsSquare D.leadingCoeff) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D) :
    ∃ (s a A : F) (α : F⸨X⸩), s ≠ 0 ∧ A ≠ 0 ∧
      α ^ 2 = atInfinity ((X - C a) ^ 2 + C A) ∧ α.coeff (-1) = 1 ∧
      (∀ i < -1, α.coeff i = 0) ∧ γ = HahnSeries.C s * α := by
  obtain ⟨s, a, A, hsn, hA, e⟩ := separable_quadratic_completing_square D hd hs hL h₂
  obtain ⟨α, hα, hα₀, hαb⟩ := exists_normalized_quadratic_radical a A h₂
  have he : γ ^ 2 = (HahnSeries.C s * α) ^ 2 := by
    rw [hγ, mul_pow, hα, e, map_mul, atInfinity_C, map_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eh | eh
  · exact ⟨s, a, A, α, hsn, hA, hα, hα₀, hαb, eh⟩
  · refine ⟨-s, a, A, α, neg_ne_zero.mpr hsn, hA, hα, hα₀, hαb, ?_⟩
    rw [map_neg, neg_mul]
    exact eh

attribute [local instance] rationalLaurentAlgebra

theorem quadratic_field_representation_normalized (D : F[X]) (hd : D.natDegree = 2)
    (hs : D.Separable) (hL : IsSquare D.leadingCoeff) (h₂ : (2 : F) ≠ 0)
    (γ θ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩)) (hirr : ¬ IsLaurentRational θ) :
    ∃ (a A : F) (α : F⸨X⸩) (P Q R : F[X]), A ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧
      α ^ 2 = atInfinity ((X - C a) ^ 2 + C A) ∧ α.coeff (-1) = 1 ∧
      (∀ i < -1, α.coeff i = 0) ∧ θ = (atInfinity P + atInfinity Q * α) / atInfinity R := by
  obtain ⟨P, Q, R, hQ, hR, eθ⟩ := quadratic_adjoin_polynomial_representation D γ θ hγ hθ hirr
  obtain ⟨s, a, A, α, hs, hA, hα, hα₀, hαb, eγ⟩ := normalized_radical_for_quadratic D hd hs hL h₂ γ hγ
  refine ⟨a, A, α, P, Q * C s, R, hA, mul_ne_zero hQ (C_ne_zero.mpr hs), hR, hα, hα₀, hαb, ?_⟩
  rw [eθ, eγ, ← mul_assoc, ← atInfinity_C s, ← map_mul]

theorem quadratic_fieldpair_power_saving [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (D₁ D₂ : F[X])
    (hD₁ : D₁.natDegree = 2) (hD₂ : D₂.natDegree = 2)
    (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hl₁ : IsSquare D₁.leadingCoeff) (hl₂ : IsSquare D₂.leadingCoeff)
    (γ δ θ φ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D₁) (hδ : δ ^ 2 = atInfinity D₂)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩))
    (hφ : φ ∈ IntermediateField.adjoin (RatFunc F) ({δ} : Set F⸨X⸩))
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ) :
    ∃ C₀ M : F[X], C₀ ≠ 0 ∧ 0 < M.natDegree ∧ ∃ c L : ℤ, 1 ≤ L ∧
      ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
        let N := C₀ * M ^ (Fintype.card F) ^ m
        N ≠ 0 ∧ N.natDegree = C₀.natDegree + Fintype.card F ^ m * M.natDegree ∧
        littlewoodProduct ρ θ φ N = ρ ^ (c - (Fintype.card F ^ m : ℕ) * L) := by
  obtain ⟨a, A, α, A₁, B₁, C₁, hA, hB₁, hC₁, hα, hα₀, hαb, eθ⟩ :=
    quadratic_field_representation_normalized D₁ hD₁ hs₁ hl₁ h₂ γ θ hγ hθ hirr₁
  obtain ⟨b, B, β, A₂, B₂, C₂, hB, hB₂, hC₂, hβ, hβ₀, hβb, eφ⟩ :=
    quadratic_field_representation_normalized D₂ hD₂ hs₂ hl₂ h₂ δ φ hδ hφ hirr₂
  obtain ⟨M, hMd, hκ₁, hκ₂, hL⟩ := reciprocal_witness hp h₂ a b A B hA hB α β hα hβ hα₀ hβ₀ hαb hβb
  obtain ⟨cutoff, hcutoff⟩ := fieldpair_power_saving_of_witness hp M _ _ A₁ B₁ C₁ A₂ B₂ C₂ α β hMd
    (quadratic_radicand_degree a A) (quadratic_radicand_degree b B)
    (quadratic_radicand_separable a A h₂ hA).squarefree (quadratic_radicand_separable b B h₂ hB).squarefree
    hα hβ (by intro e; simp [e] at hα₀) (by intro e; simp [e] at hβ₀) hB₁ hB₂ hC₁ hC₂ hκ₁ hκ₂
  let c : ℤ := 2 + (C₁ * C₂).natDegree + (C₂ * B₁).natDegree + (C₁ * B₂).natDegree
  refine ⟨C₁ * C₂, M, mul_ne_zero hC₁ hC₂, hMd, c, reciprocalScore α β M, hL, cutoff, ?_⟩
  intro m hm ρ hρ
  rw [eθ, eφ]
  exact hcutoff m hm ρ hρ

end
end Littlewood
