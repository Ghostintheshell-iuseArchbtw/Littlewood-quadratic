import Littlewood.QuadraticFieldPair
import Littlewood.FieldPairDescent

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

attribute [local instance] rationalLaurentAlgebra

/-- The exact power-saving conclusion of cor:fieldpair extends to every
constant field algebraic over its prime field, with the exponent base
coming from a finite subfield containing the polynomial models. -/
theorem algebraic_quadratic_fieldpair_power_saving {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0) (D₁ D₂ : F[X])
    (hd₁ : D₁.natDegree = 2) (hd₂ : D₂.natDegree = 2)
    (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hl₁ : IsSquare D₁.leadingCoeff) (hl₂ : IsSquare D₂.leadingCoeff)
    (γ δ θ φ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D₁) (hδ : δ ^ 2 = atInfinity D₂)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩))
    (hφ : φ ∈ IntermediateField.adjoin (RatFunc F) ({δ} : Set F⸨X⸩))
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ) :
    ∃ q : ℕ, 1 < q ∧ ∃ C₀ M : F[X], C₀ ≠ 0 ∧ 0 < M.natDegree ∧ ∃ c L : ℤ, 1 ≤ L ∧
      ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
        let N := C₀ * M ^ q ^ m
        N ≠ 0 ∧ N.natDegree = C₀.natDegree + q ^ m * M.natDegree ∧
        littlewoodProduct ρ θ φ N = ρ ^ (c - (q ^ m : ℕ) * L) := by
  obtain ⟨a, A, α, A₁, B₁, C₁, hA, hB₁, hC₁, hα, hα₀, _, eθ⟩ :=
    quadratic_field_representation_normalized D₁ hd₁ hs₁ hl₁ h₂ γ θ hγ hθ hirr₁
  obtain ⟨b, B, β, A₂, B₂, C₂, hB, hB₂, hC₂, hβ, hβ₀, _, eφ⟩ :=
    quadratic_field_representation_normalized D₂ hd₂ hs₂ hl₂ h₂ δ φ hδ hφ hirr₂
  exact finite_descent_normalized_fieldpair hp h₂ a b A B hA hB
    A₁ B₁ C₁ A₂ B₂ C₂ hB₁ hB₂ hC₁ hC₂ α β θ φ hα hα₀ hβ hβ₀ eθ eφ

/-- Positive genus-zero direction on separable polynomial models. The only
geometric input is the explicitly documented tame double-cover formula.
No genus or geometric theorem is assumed about the approximation scores. -/
theorem genus_zero_model_pair_power_saving {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0)
    (geometricGenus : F[X] → ℕ) (hRH : TameQuadraticGenusFormula geometricGenus)
    (D₁ D₂ : F[X]) (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hpos₁ : 0 < D₁.natDegree) (hpos₂ : 0 < D₂.natDegree)
    (he₁ : Even D₁.natDegree) (he₂ : Even D₂.natDegree)
    (hl₁ : IsSquare D₁.leadingCoeff) (hl₂ : IsSquare D₂.leadingCoeff)
    (hg₁ : geometricGenus D₁ = 0) (hg₂ : geometricGenus D₂ = 0)
    (γ δ θ φ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D₁) (hδ : δ ^ 2 = atInfinity D₂)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩))
    (hφ : φ ∈ IntermediateField.adjoin (RatFunc F) ({δ} : Set F⸨X⸩))
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ) :
    ∃ q : ℕ, 1 < q ∧ ∃ C₀ M : F[X], C₀ ≠ 0 ∧ 0 < M.natDegree ∧ ∃ c L : ℤ, 1 ≤ L ∧
      ∃ cutoff : ℕ, ∀ m ≥ cutoff, ∀ ρ : ℝ, 1 < ρ →
        let N := C₀ * M ^ q ^ m
        N ≠ 0 ∧ N.natDegree = C₀.natDegree + q ^ m * M.natDegree ∧
        littlewoodProduct ρ θ φ N = ρ ^ (c - (q ^ m : ℕ) * L) := by
  have hd₁ := (tame_quadratic_genus_zero_iff_degree_two geometricGenus hRH h₂
    D₁ hs₁ hpos₁ he₁).mp hg₁
  have hd₂ := (tame_quadratic_genus_zero_iff_degree_two geometricGenus hRH h₂
    D₂ hs₂ hpos₂ he₂).mp hg₂
  exact algebraic_quadratic_fieldpair_power_saving hp h₂ D₁ D₂ hd₁ hd₂
    hs₁ hs₂ hl₁ hl₂ γ δ θ φ hγ hδ hθ hφ hirr₁ hirr₂

/-- Eventual exact power saving along C₀ M^(q^m) gives the ordinary
Littlewood property. Unlike the reciprocal-only lemma, this permits
a fixed denominator-clearing multiplier and an initial cutoff. -/
theorem eventual_fieldpair_power_saving_implies_littlewood {q : ℕ} (hq : 1 < q)
    {ρ : ℝ} (hρ : 1 < ρ) (C₀ M : F[X]) (hC : C₀ ≠ 0) (hM : M ≠ 0)
    (θ φ : F⸨X⸩) (c L : ℤ) (hL : 1 ≤ L) (cutoff : ℕ)
    (h : ∀ m ≥ cutoff, littlewoodProduct ρ θ φ (C₀ * M ^ q ^ m) =
      ρ ^ (c - (q ^ m : ℕ) * L)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N < ε := by
  intro ε hε
  have hρ₀ : 0 < ρ := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((inv_lt_one₀ hρ₀).mpr hρ)
  let m := n + c.toNat + cutoff
  have hcut : cutoff ≤ m := by dsimp [m]; omega
  have hm : m ≤ q ^ m := Nat.le_of_lt (Nat.lt_pow_self hq)
  have hm' : (m : ℤ) ≤ (q ^ m : ℕ) := by exact_mod_cast hm
  have he : c - (q ^ m : ℕ) * L ≤ -(n : ℤ) := by
    have hh : c ≤ (c.toNat : ℤ) := by omega
    have hmEq : (m : ℤ) = (n : ℤ) + (c.toNat : ℤ) + (cutoff : ℤ) := by
      dsimp [m]
      simp only [Nat.cast_add]
    have hmul : ((q ^ m : ℕ) : ℤ) ≤ (q ^ m : ℕ) * L :=
      le_mul_of_one_le_right (by positivity) hL
    omega
  refine ⟨C₀ * M ^ q ^ m, mul_ne_zero hC (pow_ne_zero _ hM), ?_⟩
  rw [h m hcut]
  apply lt_of_le_of_lt (zpow_le_zpow_right₀ hρ.le he)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

/-- The ordinary infimum-zero conclusion on genus-zero polynomial models,
over an algebraic extension of the prime field. -/
theorem genus_zero_model_pair_infimum_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0)
    (geometricGenus : F[X] → ℕ) (hRH : TameQuadraticGenusFormula geometricGenus)
    (D₁ D₂ : F[X]) (hs₁ : D₁.Separable) (hs₂ : D₂.Separable)
    (hpos₁ : 0 < D₁.natDegree) (hpos₂ : 0 < D₂.natDegree)
    (he₁ : Even D₁.natDegree) (he₂ : Even D₂.natDegree)
    (hl₁ : IsSquare D₁.leadingCoeff) (hl₂ : IsSquare D₂.leadingCoeff)
    (hg₁ : geometricGenus D₁ = 0) (hg₂ : geometricGenus D₂ = 0)
    (γ δ θ φ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D₁) (hδ : δ ^ 2 = atInfinity D₂)
    (hθ : θ ∈ IntermediateField.adjoin (RatFunc F) ({γ} : Set F⸨X⸩))
    (hφ : φ ∈ IntermediateField.adjoin (RatFunc F) ({δ} : Set F⸨X⸩))
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ)
    (ρ : ℝ) (hρ : 1 < ρ) :
    sInf {x : ℝ | ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N = x} = 0 := by
  obtain ⟨q, hq, C₀, M, hC, hMd, c, L, hL, cutoff, hs⟩ :=
    genus_zero_model_pair_power_saving hp h₂ geometricGenus hRH D₁ D₂
      hs₁ hs₂ hpos₁ hpos₂ he₁ he₂ hl₁ hl₂ hg₁ hg₂ γ δ θ φ hγ hδ hθ hφ hirr₁ hirr₂
  have hM : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hMd; omega
  apply littlewood_infimum_zero ρ (by linarith) θ φ
  apply eventual_fieldpair_power_saving_implies_littlewood hq hρ C₀ M hC hM θ φ c L hL cutoff
  intro m hm
  exact (hs m hm ρ hρ).2.2

end
end Littlewood
