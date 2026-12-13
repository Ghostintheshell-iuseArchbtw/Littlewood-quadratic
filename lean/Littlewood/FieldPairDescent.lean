import Littlewood.FieldPair
import Littlewood.FiniteDescent

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries Classical

variable {F E : Type*} [Field F] [Field E]

theorem fractionalNorm_coefficientMap (f : F →+* E) (ρ : ℝ) (x : F⸨X⸩) :
    fractionalNorm ρ (laurentCoefficientMap f x) = fractionalNorm ρ x := by
  unfold fractionalNorm
  rw [fractionalPart_coefficientMap, laurentDegree_coefficientMap]
  simp only [map_eq_zero_iff _ (laurentCoefficientMap_injective f)]

theorem littlewoodProduct_coefficientMap (f : F →+* E) (ρ : ℝ) (θ φ : F⸨X⸩) (P : F[X]) :
    littlewoodProduct ρ (laurentCoefficientMap f θ) (laurentCoefficientMap f φ) (P.map f) =
      littlewoodProduct ρ θ φ P := by
  unfold littlewoodProduct polynomialNorm
  simp only [Polynomial.map_eq_zero_iff f.injective, Polynomial.natDegree_map_eq_of_injective f.injective,
    ← atInfinity_coefficientMap, ← map_mul, fractionalNorm_coefficientMap]

theorem normalized_radical_coefficientMap (f : F →+* E) (a A : F) (h₂ : (2 : E) ≠ 0)
    (α : F⸨X⸩) (β : E⸨X⸩)
    (hα : α ^ 2 = atInfinity ((X - C a) ^ 2 + C A)) (hα₀ : α.coeff (-1) = 1)
    (hβ : β ^ 2 = atInfinity ((X - C (f a)) ^ 2 + C (f A))) (hβ₀ : β.coeff (-1) = 1) :
    laurentCoefficientMap f α = β := by
  apply normalized_quadratic_radical_unique _ _ h₂ _ hβ₀
  · rw [← map_pow, hα, atInfinity_coefficientMap, hβ]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  · rw [coeff_laurentCoefficientMap, hα₀, map_one]

theorem finite_descent_normalized_fieldpair {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (a b A B : F) (hA : A ≠ 0) (hB : B ≠ 0)
    (A₁ B₁ C₁ A₂ B₂ C₂ : F[X]) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (α β θ φ : F⸨X⸩)
    (hα : α ^ 2 = atInfinity ((X - C a) ^ 2 + C A)) (hα₀ : α.coeff (-1) = 1)
    (hβ : β ^ 2 = atInfinity ((X - C b) ^ 2 + C B)) (hβ₀ : β.coeff (-1) = 1)
    (hθ : θ = (atInfinity A₁ + atInfinity B₁ * α) / atInfinity C₁)
    (hφ : φ = (atInfinity A₂ + atInfinity B₂ * β) / atInfinity C₂) :
    ∃ q : ℕ, 1 < q ∧ ∃ C₀ M : F[X], C₀ ≠ 0 ∧ 0 < M.natDegree ∧ ∃ c L : ℤ, 1 ≤ L ∧
      ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
        let N := C₀ * M ^ q ^ m
        N ≠ 0 ∧ N.natDegree = C₀.natDegree + q ^ m * M.natDegree ∧
        littlewoodProduct ρ θ φ N = ρ ^ (c - (q ^ m : ℕ) * L) := by
  obtain ⟨K, hK, hmem, hpol⟩ := finite_subfield_polynomial_models (p := p) {a,b,A,B} {A₁,B₁,C₁,A₂,B₂,C₂}
  letI : Fintype K := Fintype.ofFinite K
  let f : K →+* F := K.val.toRingHom
  haveI : CharP K p := RingHom.charP f f.injective p
  let a₀ : K := ⟨a, hmem a (by simp)⟩
  let b₀ : K := ⟨b, hmem b (by simp)⟩
  let A₀ : K := ⟨A, hmem A (by simp)⟩
  let B₀ : K := ⟨B, hmem B (by simp)⟩
  have hA₀ : A₀ ≠ 0 := fun e => hA (congrArg f e)
  have hB₀ : B₀ ≠ 0 := fun e => hB (congrArg f e)
  have h₂₀ : (2 : K) ≠ 0 := fun e => h₂ (by simpa only [map_zero, map_ofNat] using congrArg f e)
  obtain ⟨A₁', eA₁⟩ := hpol A₁ (by simp)
  obtain ⟨B₁', eB₁⟩ := hpol B₁ (by simp)
  obtain ⟨C₁', eC₁⟩ := hpol C₁ (by simp)
  obtain ⟨A₂', eA₂⟩ := hpol A₂ (by simp)
  obtain ⟨B₂', eB₂⟩ := hpol B₂ (by simp)
  obtain ⟨C₂', eC₂⟩ := hpol C₂ (by simp)
  change A₁'.map f = A₁ at eA₁
  change B₁'.map f = B₁ at eB₁
  change C₁'.map f = C₁ at eC₁
  change A₂'.map f = A₂ at eA₂
  change B₂'.map f = B₂ at eB₂
  change C₂'.map f = C₂ at eC₂
  have hp₁ {P₀ : K[X]} {P : F[X]} (e : P₀.map f = P) (hP : P ≠ 0) : P₀ ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at e
    exact hP e.symm
  obtain ⟨α₀, hαs, hαl, hαb⟩ := exists_normalized_quadratic_radical a₀ A₀ h₂₀
  obtain ⟨β₀, hβs, hβl, hβb⟩ := exists_normalized_quadratic_radical b₀ B₀ h₂₀
  have ha : laurentCoefficientMap f α₀ = α :=
    normalized_radical_coefficientMap f a₀ A₀ h₂ α₀ α hαs hαl hα hα₀
  have hb : laurentCoefficientMap f β₀ = β :=
    normalized_radical_coefficientMap f b₀ B₀ h₂ β₀ β hβs hβl hβ hβ₀
  let θ₀ := (atInfinity A₁' + atInfinity B₁' * α₀) / atInfinity C₁'
  let φ₀ := (atInfinity A₂' + atInfinity B₂' * β₀) / atInfinity C₂'
  have hθ₀ : laurentCoefficientMap f θ₀ = θ := by
    simp only [θ₀, hθ, map_div₀, map_add, map_mul, atInfinity_coefficientMap, eA₁, eB₁, eC₁, ha]
  have hφ₀ : laurentCoefficientMap f φ₀ = φ := by
    simp only [φ₀, hφ, map_div₀, map_add, map_mul, atInfinity_coefficientMap, eA₂, eB₂, eC₂, hb]
  obtain ⟨M, hMd, hk₁, hk₂, hL⟩ := reciprocal_witness hp h₂₀ a₀ b₀ A₀ B₀ hA₀ hB₀ α₀ β₀
    hαs hβs hαl hβl hαb hβb
  obtain ⟨cutoff, hsave⟩ := fieldpair_power_saving_of_witness hp M _ _ A₁' B₁' C₁' A₂' B₂' C₂' α₀ β₀ hMd
    (quadratic_radicand_degree a₀ A₀) (quadratic_radicand_degree b₀ B₀)
    (quadratic_radicand_separable a₀ A₀ h₂₀ hA₀).squarefree
    (quadratic_radicand_separable b₀ B₀ h₂₀ hB₀).squarefree
    hαs hβs (by intro e; simp [e] at hαl) (by intro e; simp [e] at hβl)
    (hp₁ eB₁ hB₁) (hp₁ eB₂ hB₂) (hp₁ eC₁ hC₁) (hp₁ eC₂ hC₂) hk₁ hk₂
  let C₀ := C₁' * C₂'
  have hC₀ : C₀ ≠ 0 := mul_ne_zero (hp₁ eC₁ hC₁) (hp₁ eC₂ hC₂)
  let c : ℤ := 2 + C₀.natDegree + (C₂' * B₁').natDegree + (C₁' * B₂').natDegree
  have hn (P : K[X]) : (P.map f).natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective f.injective P
  refine ⟨Fintype.card K, Fintype.one_lt_card, C₀.map f, M.map f,
    fun e => hC₀ (Polynomial.map_eq_zero_iff f.injective |>.mp e), by rwa [hn],
    c, reciprocalScore α₀ β₀ M, hL, cutoff, ?_⟩
  intro m hm ρ hρ
  let N := C₀ * M ^ (Fintype.card K) ^ m
  obtain ⟨hnz, hnd, hprod⟩ := hsave m hm ρ hρ
  change N ≠ 0 at hnz
  change N.natDegree = _ at hnd
  change littlewoodProduct ρ θ₀ φ₀ N = _ at hprod
  have he : C₀.map f * (M.map f) ^ (Fintype.card K) ^ m = N.map f := by
    simp only [N, Polynomial.map_mul, Polynomial.map_pow]
  dsimp only
  rw [he, hn, hn, hn, ← hθ₀, ← hφ₀, littlewoodProduct_coefficientMap]
  exact ⟨fun e => hnz (Polynomial.map_eq_zero_iff f.injective |>.mp e), hnd, hprod⟩

end
end Littlewood
