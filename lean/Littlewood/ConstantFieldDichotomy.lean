import Littlewood.TranscendentalWitness
import Littlewood.GenusQuadraticModel

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- The ordinary multiplicative Littlewood property, for a fixed norm base. -/
def LaurentLittlewood (ρ : ℝ) (θ φ : F⸨X⸩) : Prop :=
  sInf {x : ℝ | ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N = x} = 0

/-- A strictly positive uniform bound excludes the Littlewood property. -/
theorem not_laurentLittlewood_of_lower_bound (ρ l : ℝ) (hl : 0 < l)
    (θ φ : F⸨X⸩)
    (h : ∀ N : F[X], N ≠ 0 → l ≤ littlewoodProduct ρ θ φ N) :
    ¬ LaurentLittlewood ρ θ φ := by
  intro hzero
  let S : Set ℝ := {x | ∃ N : F[X], N ≠ 0 ∧ littlewoodProduct ρ θ φ N = x}
  have hS : S.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  have hlb : ∀ x ∈ S, l ≤ x := by
    rintro x ⟨N, hN, rfl⟩
    exact h N hN
  have he := le_csInf hS hlb
  change sInf S = 0 at hzero
  rw [hzero] at he
  exact (not_le_of_gt hl) he

/-- The full family of transcendental constant-field counterexamples,
with both uniform lower bounds from Section 9 of the manuscript. -/
theorem transcendental_constant_field_bounds
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : Odd p) (h₂k : (2 : k) ≠ 0) (h₂ : (2 : K) ≠ 0)
    (s : K) (hs : Transcendental k s) (U V : k[X])
    (hU : U.eval 0 = 0) (hV : V.eval 0 = 0)
    (hA : Polynomial.aeval s U ≠ 0) (hB : Polynomial.aeval s V ≠ 0)
    (α β : K⸨X⸩)
    (ha : α ^ 2 = atInfinity ((X - C (0 : K)) ^ 2 + C (Polynomial.aeval s U)))
    (hb : β ^ 2 = atInfinity ((X - C (1 : K)) ^ 2 + C (Polynomial.aeval s V)))
    (ha₀ : α.coeff (-1) = 1) (hb₀ : β.coeff (-1) = 1)
    (hab : ∀ i < -1, α.coeff i = 0) (hbb : ∀ i < -1, β.coeff i = 0)
    (ρ : ℝ) (hρ : 1 < ρ) :
    ∀ N : K[X], N ≠ 0 →
      ρ ^ (-2 : ℤ) ≤ littlewoodProduct ρ α⁻¹ β⁻¹ N ∧
      ρ ^ (-4 : ℤ) ≤ littlewoodProduct ρ α β N := by
  let D₁ : K[X] := (X - C (0 : K)) ^ 2 + C (Polynomial.aeval s U)
  let D₂ : K[X] := (X - C (1 : K)) ^ 2 + C (Polynomial.aeval s V)
  have hd₁ : D₁.natDegree = 2 := quadratic_radicand_degree 0 _
  have hd₂ : D₂.natDegree = 2 := quadratic_radicand_degree 1 _
  have hs₁ : Squarefree D₁ := (quadratic_radicand_separable 0 _ h₂ hA).squarefree
  have hs₂ : Squarefree D₂ := (quadratic_radicand_separable 1 _ h₂ hB).squarefree
  have han : α ≠ 0 := by intro h; simp [h] at ha₀
  have hbn : β ≠ 0 := by intro h; simp [h] at hb₀
  have hno := transcendental_no_positive_witness h₂k h₂ s hs U V hU hV hA hB
    α β ha hb ha₀ hb₀ hab hbb
  intro N hN
  exact ⟨reciprocal_lower_bound_of_no_witness ρ hρ D₁ D₂ N hs₁ hs₂
      (by omega) (by omega) hN α β han hbn ha hb hno,
    radical_lower_bound_of_no_witness hp ρ hρ D₁ D₂ N hs₁ hs₂
      hd₁ hd₂ hN α β han hbn ha hb hno⟩

/-- The specific pair A=s, B=s² in the main dichotomy. Both square roots
are constructed, not assumed to exist. The conclusion holds for all
norm bases and all nonzero denominators simultaneously. -/
theorem explicit_transcendental_counterexample
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : Odd p) (h₂k : (2 : k) ≠ 0) (h₂ : (2 : K) ≠ 0)
    (s : K) (hs : Transcendental k s) :
    s ≠ 0 ∧ s ^ 2 ≠ 0 ∧
    ∃ α β : K⸨X⸩,
      α ^ 2 = atInfinity ((X - C (0 : K)) ^ 2 + C s) ∧
      β ^ 2 = atInfinity ((X - C (1 : K)) ^ 2 + C (s ^ 2)) ∧
      α.coeff (-1) = 1 ∧ β.coeff (-1) = 1 ∧
      (∀ i < -1, α.coeff i = 0) ∧ (∀ i < -1, β.coeff i = 0) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ N : K[X], N ≠ 0 →
        ρ ^ (-2 : ℤ) ≤ littlewoodProduct ρ α⁻¹ β⁻¹ N ∧
        ρ ^ (-4 : ℤ) ≤ littlewoodProduct ρ α β N := by
  have hs0 : s ≠ 0 := by
    intro h
    have hx : Polynomial.aeval s (X : k[X]) = 0 := by simpa only [aeval_X] using h
    exact X_ne_zero ((transcendental_iff.mp hs) _ hx)
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs0
  obtain ⟨α, ha, ha₀, hab⟩ := exists_normalized_quadratic_radical 0 s h₂
  obtain ⟨β, hb, hb₀, hbb⟩ := exists_normalized_quadratic_radical 1 (s ^ 2) h₂
  refine ⟨hs0, hs2, α, β, ha, hb, ha₀, hb₀, hab, hbb, ?_⟩
  intro ρ hρ N hN
  have e := transcendental_constant_field_bounds hp h₂k h₂ s hs
    (X : k[X]) (X ^ 2) (by simp) (by simp)
    (by simpa only [aeval_X] using hs0)
    (by simpa only [map_pow, aeval_X] using hs2)
    α β (by simpa only [aeval_X] using ha)
    (by simpa only [map_pow, aeval_X] using hb)
    ha₀ hb₀ hab hbb ρ hρ N hN
  exact e

/-- A squarefree positive-degree radicand yields a Laurent irrational. -/
theorem squarefree_radical_not_rational (D : F[X]) (hD : Squarefree D)
    (hd : 0 < D.natDegree) (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D) :
    ¬ IsLaurentRational γ := by
  rintro ⟨P, Q, hQ, e⟩
  have hγn : γ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hγ
    exact atInfinity_ne_zero hD.ne_zero hγ.symm
  have hP : P ≠ 0 := by
    intro h
    apply hγn
    rw [e, h, map_zero, zero_div]
  have ee : atInfinity P = γ * atInfinity Q :=
    ((eq_div_iff (atInfinity_ne_zero hQ)).mp e).symm
  have es := congrArg (fun z : F⸨X⸩ => z ^ 2) ee
  change (atInfinity P) ^ 2 = (γ * atInfinity Q) ^ 2 at es
  rw [mul_pow, hγ, ← map_pow, ← map_pow, ← map_mul] at es
  exact squarefree_not_ratio_square D hD hd P Q hP (atInfinity_injective es)

attribute [local instance] rationalLaurentAlgebra

/-- A normalized nondegenerate quadratic radical is an irrational
genus-zero model, under the explicitly named classical genus formula. -/
theorem normalized_radical_genus_zero (geometricGenus : F[X] → ℕ)
    (hRH : TameQuadraticGenusFormula geometricGenus)
    (h₂ : (2 : F) ≠ 0) (a A : F) (hA : A ≠ 0)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity ((X - C a) ^ 2 + C A))
    (hγ₀ : γ.coeff (-1) = 1) (hγb : ∀ i < -1, γ.coeff i = 0) :
    HasGenusZeroQuadraticModel geometricGenus γ ∧ ¬ IsLaurentRational γ := by
  let D := (X - C a) ^ 2 + C A
  have hd : D.natDegree = 2 := quadratic_radicand_degree a A
  have hs : D.Separable := quadratic_radicand_separable a A h₂ hA
  have hpos : 0 < D.natDegree := by omega
  have heven : Even D.natDegree := by rw [hd]; decide
  obtain ⟨_, hγl⟩ := laurent_leadingCoeff_of_normalized γ hγ₀ hγb
  have hl : D.leadingCoeff = 1 := by
    have e := congrArg HahnSeries.leadingCoeff hγ
    rwa [laurent_leadingCoeff_pow, hγl, one_pow, atInfinity_leadingCoeff D hs.squarefree.ne_zero, eq_comm] at e
  have hsq : IsSquare D.leadingCoeff := by rw [hl]; exact ⟨1, by simp⟩
  have hg := (tame_quadratic_genus_zero_iff_degree_two geometricGenus hRH h₂ D hs hpos heven).mpr hd
  exact ⟨⟨D, γ, ⟨hs, hpos, heven, hsq, hγ, rfl⟩, hg⟩,
    squarefree_radical_not_rational D hs.squarefree hpos γ hγ⟩

/-- The positive direction of the dichotomy for genuine embedded
genus-zero models. -/
theorem algebraic_genus_zero_laurentLittlewood {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hp : Odd p) (h₂ : (2 : F) ≠ 0)
    (geometricGenus : F[X] → ℕ) (hRH : TameQuadraticGenusFormula geometricGenus)
    (θ φ : F⸨X⸩) (hθ : HasGenusZeroQuadraticModel geometricGenus θ)
    (hφ : HasGenusZeroQuadraticModel geometricGenus φ)
    (hirr₁ : ¬ IsLaurentRational θ) (hirr₂ : ¬ IsLaurentRational φ)
    (ρ : ℝ) (hρ : 1 < ρ) : LaurentLittlewood ρ θ φ := by
  obtain ⟨q, hq, C₀, M, hC, hMd, c, L, hL, cutoff, hs⟩ :=
    genus_zero_quadratic_pair_power_saving hp h₂ geometricGenus hRH θ φ hθ hφ hirr₁ hirr₂
  have hM : M ≠ 0 := by intro e; rw [e, natDegree_zero] at hMd; omega
  unfold LaurentLittlewood
  apply littlewood_infimum_zero ρ (by linarith) θ φ
  apply eventual_fieldpair_power_saving_implies_littlewood hq hρ C₀ M hC hM θ φ c L hL cutoff
  intro m hm
  exact (hs m hm ρ hρ).2.2

/-- The two universally quantified approximation assertions in the
main constant-field dichotomy. The genus interface is explicit. -/
def AllGenusZeroLittlewood (geometricGenus : F[X] → ℕ) (ρ : ℝ) : Prop :=
  ∀ θ φ : F⸨X⸩, HasGenusZeroQuadraticModel geometricGenus θ →
    HasGenusZeroQuadraticModel geometricGenus φ →
    ¬ IsLaurentRational θ → ¬ IsLaurentRational φ → LaurentLittlewood ρ θ φ

def AllNormalizedRadicalsLittlewood (ρ : ℝ) : Prop :=
  ∀ A B : F, A ≠ 0 → B ≠ 0 → ∀ α β : F⸨X⸩,
    α ^ 2 = atInfinity ((X - C (0 : F)) ^ 2 + C A) →
    β ^ 2 = atInfinity ((X - C (1 : F)) ^ 2 + C B) →
    α.coeff (-1) = 1 → β.coeff (-1) = 1 →
    (∀ i < -1, α.coeff i = 0) → (∀ i < -1, β.coeff i = 0) →
    LaurentLittlewood ρ α β

/-- Odd prime characteristic implies two is nonzero. -/
theorem two_ne_zero_of_odd_prime_char (K : Type*) [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : Odd p) : (2 : K) ≠ 0 := by
  intro h
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hge := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := hp
  omega

/-- The three-way constant-field dichotomy, for every fixed norm base.
The geometric genus formula is the same documented external hypothesis
used by the genus classification module. -/
theorem genus_zero_constant_field_dichotomy {p : ℕ} [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] (hp : Odd p)
    (geometricGenus : F[X] → ℕ) (hRH : TameQuadraticGenusFormula geometricGenus)
    (ρ : ℝ) (hρ : 1 < ρ) :
    (Algebra.IsAlgebraic (ZMod p) F ↔ AllGenusZeroLittlewood geometricGenus ρ) ∧
    (AllGenusZeroLittlewood geometricGenus ρ ↔ AllNormalizedRadicalsLittlewood (F := F) ρ) := by
  have h₂ : (2 : F) ≠ 0 := two_ne_zero_of_odd_prime_char F hp
  have h₂k : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime_char (ZMod p) hp
  have h12 : Algebra.IsAlgebraic (ZMod p) F → AllGenusZeroLittlewood geometricGenus ρ := by
    intro h
    letI : Algebra.IsAlgebraic (ZMod p) F := h
    intro θ φ hθ hφ hirr₁ hirr₂
    exact algebraic_genus_zero_laurentLittlewood hp h₂ geometricGenus hRH θ φ hθ hφ hirr₁ hirr₂ ρ hρ
  have h23 : AllGenusZeroLittlewood geometricGenus ρ → AllNormalizedRadicalsLittlewood (F := F) ρ := by
    intro h A B hA hB α β ha hb ha₀ hb₀ hab hbb
    obtain ⟨hα, hirr₁⟩ := normalized_radical_genus_zero geometricGenus hRH h₂ 0 A hA α ha ha₀ hab
    obtain ⟨hβ, hirr₂⟩ := normalized_radical_genus_zero geometricGenus hRH h₂ 1 B hB β hb hb₀ hbb
    exact h α β hα hβ hirr₁ hirr₂
  have h31 : AllNormalizedRadicalsLittlewood (F := F) ρ → Algebra.IsAlgebraic (ZMod p) F := by
    intro h
    by_contra hn
    obtain ⟨s, hs⟩ := Algebra.transcendental_def.mp (Algebra.transcendental_iff_not_isAlgebraic.mpr hn)
    obtain ⟨hs₀, hs₂, α, β, ha, hb, ha₀, hb₀, hab, hbb, he⟩ :=
      explicit_transcendental_counterexample hp h₂k h₂ s hs
    have hL := h s (s ^ 2) hs₀ hs₂ α β ha hb ha₀ hb₀ hab hbb
    have hnot := not_laurentLittlewood_of_lower_bound ρ (ρ ^ (-4 : ℤ))
      (by positivity) α β (fun N hN => (he ρ hρ N hN).2)
    exact hnot hL
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end
end Littlewood
