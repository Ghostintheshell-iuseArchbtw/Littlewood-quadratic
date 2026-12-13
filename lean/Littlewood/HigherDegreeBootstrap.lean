import Littlewood.ConstantFieldDichotomy
import Littlewood.LaurentAmplification

namespace Littlewood

noncomputable section

open Polynomial
open scoped LaurentSeries

variable {F : Type*} [Field F]

/-- A nonzero denominator times an irrational Laurent series has a
nonzero fractional part. No squarefree hypothesis is required. -/
theorem irrational_radical_fractionalPart_ne_zero (γ : F⸨X⸩)
    (hirr : ¬ IsLaurentRational γ) (N : F[X]) (hN : N ≠ 0) :
    fractionalPart (atInfinity N * γ) ≠ 0 := by
  intro h
  let P := polynomialPart (atInfinity N * γ)
  change atInfinity N * γ - atInfinity P = 0 at h
  have he := sub_eq_zero.mp h
  apply hirr
  refine ⟨P, N, hN, (eq_div_iff (atInfinity_ne_zero hN)).mpr ?_⟩
  rw [mul_comm]
  exact he

/-- The residual formula of Section 10, for arbitrary even-degree
radicals (not only quadratics). The error itself is nonzero whenever
the polynomial residual is nonzero. -/
theorem general_radical_residual_degree
    (N P D : F[X]) (hN : N ≠ 0) (hP : P ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγn : γ ≠ 0) (hγ : γ ^ 2 = atInfinity D)
    (hPd : (P.natDegree : ℤ) = (N.natDegree : ℤ) + laurentDegree γ)
    (hPl : P.leadingCoeff = N.leadingCoeff * γ.leadingCoeff)
    (hR : P ^ 2 - D * N ^ 2 ≠ 0) :
    laurentDegree (atInfinity P - atInfinity N * γ) =
      ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ := by
  let x := atInfinity P
  let y := atInfinity N * γ
  let R := P ^ 2 - D * N ^ 2
  have hxn : x ≠ 0 := atInfinity_ne_zero hP
  have hyn : y ≠ 0 := mul_ne_zero (atInfinity_ne_zero hN) hγn
  have hxd : laurentDegree x = P.natDegree := atInfinity_degree P hP
  have hyd : laurentDegree y = (N.natDegree : ℤ) + laurentDegree γ := by
    rw [show y = atInfinity N * γ from rfl, laurentDegree_mul _ _ (atInfinity_ne_zero hN) hγn,
      atInfinity_degree N hN]
  have hxl : x.leadingCoeff = P.leadingCoeff := atInfinity_leadingCoeff P hP
  have hyl : y.leadingCoeff = N.leadingCoeff * γ.leadingCoeff := by
    rw [show y = atInfinity N * γ from rfl, laurent_leadingCoeff_mul, atInfinity_leadingCoeff N hN]
  have hl : x.leadingCoeff + y.leadingCoeff ≠ 0 := by
    rw [hxl, hyl, ← hPl, ← two_mul]
    exact mul_ne_zero h₂ (leadingCoeff_ne_zero.mpr hP)
  have hsum := laurentDegree_add_of_matching x y hxn hyn (hxd.trans (hPd.trans hyd.symm)) hl
  have he : x ^ 2 - y ^ 2 = atInfinity R := by
    dsimp only [x, y, R]
    simp only [map_sub, map_mul, map_pow, mul_pow, hγ]
    ring
  have hprod : (x - y) * (x + y) ≠ 0 := by
    rw [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring, he]
    exact atInfinity_ne_zero hR
  change laurentDegree (x - y) = _
  rw [polynomial_residual_degree _ _ (mul_ne_zero_iff.mp hprod).1
    (mul_ne_zero_iff.mp hprod).2, he, hsum, atInfinity_degree R hR, hxd, hPd]
  ring

/-- The polynomial residual gives the exact fractional degree once the
leading terms agree and the residual degree is small enough. -/
theorem general_radical_fractional_degree_of_residual
    (N P D : F[X]) (hN : N ≠ 0) (hP : P ≠ 0) (h₂ : (2 : F) ≠ 0)
    (γ : F⸨X⸩) (hγn : γ ≠ 0) (hγ : γ ^ 2 = atInfinity D)
    (hPd : (P.natDegree : ℤ) = (N.natDegree : ℤ) + laurentDegree γ)
    (hPl : P.leadingCoeff = N.leadingCoeff * γ.leadingCoeff)
    (hR : P ^ 2 - D * N ^ 2 ≠ 0)
    (hneg : ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ < 0) :
    laurentDegree (fractionalPart (atInfinity N * γ)) =
      ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ := by
  have e := general_radical_residual_degree N P D hN hP h₂ γ hγn hγ hPd hPl hR
  have hn : atInfinity P - atInfinity N * γ ≠ 0 := by
    intro h
    rw [h] at e
    simp [laurentDegree] at e
    omega
  have hneg' : laurentDegree (atInfinity N * γ - atInfinity P) =
      ((P ^ 2 - D * N ^ 2).natDegree : ℤ) - N.natDegree - laurentDegree γ := by
    rw [show atInfinity N * γ - atInfinity P = -(atInfinity P - atInfinity N * γ) by ring]
    simpa only [laurentDegree, HahnSeries.order_neg] using e
  have hp := polynomialPart_eq_of_negative_error (atInfinity N * γ) P (by rw [hneg']; exact hneg)
  rw [fractionalPart, hp, hneg']

/-- A single Frobenius bootstrap step for a radical, when G = D*W.
Discarding the polynomial part never increases the degree of the error. -/
theorem radical_bootstrap_error_step {p : ℕ} [ExpChar F p]
    (k : ℕ) (hp : p = 2 * k + 1)
    (N D W G : F[X]) (hN : N ≠ 0) (hD : D ≠ 0) (hW : W ≠ 0)
    (hG : G = D * W)
    (γ : F⸨X⸩) (hγ : γ ^ 2 = atInfinity D)
    (hirr : ¬ IsLaurentRational γ) :
    laurentDegree (fractionalPart (atInfinity (N ^ p * G ^ k) * γ)) ≤
      (p : ℤ) * laurentDegree (fractionalPart (atInfinity N * γ)) +
        (k : ℤ) * ((G.natDegree : ℤ) - D.natDegree) := by
  haveI : ExpChar F⸨X⸩ p := expChar_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ)) p
  let P := polynomialPart (atInfinity N * γ)
  let E := fractionalPart (atInfinity N * γ)
  have hE : E ≠ 0 := irrational_radical_fractionalPart_ne_zero γ hirr N hN
  have hGn : G ≠ 0 := hG.trans_ne (mul_ne_zero hD hW)
  have hs : atInfinity N * γ = atInfinity P + E := by
    dsimp only [P, E, fractionalPart]
    ring
  have hγp : γ ^ p = γ * atInfinity D ^ k := by
    rw [hp, pow_succ, pow_mul, hγ, mul_comm]
  have hdecomp : atInfinity (N ^ p * G ^ k) * γ =
      atInfinity W ^ k * (atInfinity N * γ) ^ p := by
    simp only [hG, map_mul, map_pow, mul_pow, hγp]
    ring
  have hsplit : atInfinity (N ^ p * G ^ k) * γ =
      atInfinity (W ^ k * P ^ p) + atInfinity W ^ k * E ^ p := by
    rw [hdecomp, hs]
    have hF := add_pow_expChar_pow (atInfinity P) E p 1
    simp only [pow_one] at hF
    rw [hF, mul_add, map_mul, map_pow, map_pow]
  have hf := irrational_radical_fractionalPart_ne_zero γ hirr (N ^ p * G ^ k)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hGn))
  rw [hsplit, fractionalPart_add_atInfinity] at hf ⊢
  have hb := fractional_degree_le_original (atInfinity W ^ k * E ^ p) hf
  have he : laurentDegree (atInfinity W ^ k * E ^ p) =
      (p : ℤ) * laurentDegree E + (k : ℤ) * ((G.natDegree : ℤ) - D.natDegree) := by
    rw [laurentDegree_mul _ _ (pow_ne_zero _ (atInfinity_ne_zero hW)) (pow_ne_zero _ hE),
      laurentDegree_pow, laurentDegree_pow, atInfinity_degree W hW,
      hG, natDegree_mul hD hW, Nat.cast_add]
    ring
  exact hb.trans_eq he

/-- The doubled score recurrence, with c = 3 deg G - deg D1 - deg D2.
Using doubled integers avoids any parity assumption on the LCM degree. -/
theorem radical_bootstrap_score_step {p : ℕ} [ExpChar F p]
    (k : ℕ) (hp : p = 2 * k + 1)
    (N D₁ D₂ W₁ W₂ G : F[X]) (hN : N ≠ 0)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hW₁ : W₁ ≠ 0) (hW₂ : W₂ ≠ 0)
    (hG₁ : G = D₁ * W₁) (hG₂ : G = D₂ * W₂)
    (α β : F⸨X⸩) (ha : α ^ 2 = atInfinity D₁) (hb : β ^ 2 = atInfinity D₂)
    (hia : ¬ IsLaurentRational α) (hib : ¬ IsLaurentRational β) :
    let c : ℤ := 3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree
    2 * radicalScore α β (N ^ p * G ^ k) + c ≤
      (p : ℤ) * (2 * radicalScore α β N + c) := by
  have hGn : G ≠ 0 := hG₁.trans_ne (mul_ne_zero hD₁ hW₁)
  have ea := radical_bootstrap_error_step k hp N D₁ W₁ G hN hD₁ hW₁ hG₁ α ha hia
  have eb := radical_bootstrap_error_step k hp N D₂ W₂ G hN hD₂ hW₂ hG₂ β hb hib
  have hd : ((N ^ p * G ^ k).natDegree : ℤ) =
      (p : ℤ) * N.natDegree + (k : ℤ) * G.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hN) (pow_ne_zero _ hGn), natDegree_pow, natDegree_pow]
    push_cast
    ring
  have hpz : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hp
  dsimp only
  unfold radicalScore
  rw [hd]
  nlinarith only [ea, eb, hpz, congrArg (fun z : ℤ => z *
    (3 * (G.natDegree : ℤ) - D₁.natDegree - D₂.natDegree)) hpz]

end
end Littlewood
