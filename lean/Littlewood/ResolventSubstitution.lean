import Littlewood.DicksonGenerating
import Littlewood.QuadraticRadical
import Littlewood.Sections

namespace Littlewood

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries
open PowerSeries

variable {F : Type*} [Field F]

def resolventLinear (β : F⸨X⸩) : F[X] →ₗ[F] F where
  toFun := resolventMoment β
  map_add' P Q := by simp [resolventMoment, add_div, HahnSeries.coeff_add]
  map_smul' a P := by
    simp only [Polynomial.smul_eq_C_mul, RingHom.id_apply, smul_eq_mul]
    rw [resolventMoment, map_mul, atInfinity_C, mul_div_assoc]
    change (HahnSeries.single (0 : ℤ) a * _).coeff 1 = _
    nth_rw 1 [show (1 : ℤ) = 1 + 0 by simp]
    rw [HahnSeries.coeff_single_mul_add]
    rfl

/-- Apply a linear functional on polynomials to each coefficient of a series. -/
def seriesLinear (L : F[X] →ₗ[F] F) (f : F[X]⟦X⟧) : F⟦X⟧ :=
  PowerSeries.mk fun n => L (coeff n f)

@[simp] theorem coeff_seriesLinear (L : F[X] →ₗ[F] F) (f : F[X]⟦X⟧) (n : ℕ) :
    coeff n (seriesLinear L f) = L (coeff n f) := coeff_mk _ _

theorem seriesLinear_mul_map (L : F[X] →ₗ[F] F) (f : F⟦X⟧) (g : F[X]⟦X⟧) :
    seriesLinear L (PowerSeries.map Polynomial.C f * g) = f * seriesLinear L g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_seriesLinear, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map, coeff_seriesLinear]
  simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul] using
    L.map_smul (coeff i.1 f) (coeff i.2 g)

theorem seriesLinear_subst (L : F[X] →ₗ[F] F) (f : F[X]⟦X⟧) (w : F⟦X⟧)
    (hw : constantCoeff w = 0) :
    seriesLinear L (f.subst (PowerSeries.map Polynomial.C w)) = (seriesLinear L f).subst w := by
  let h := HasSubst.of_constantCoeff_zero' hw
  have he : constantCoeff (PowerSeries.map Polynomial.C w) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hw, map_zero]
  let hm := HasSubst.of_constantCoeff_zero' he
  apply PowerSeries.ext
  intro n
  rw [coeff_seriesLinear, coeff_subst' hm, coeff_subst' h]
  change L.toAddMonoidHom _ = _
  rw [L.toAddMonoidHom.map_finsum (coeff_subst_finite' hm f n)]
  apply finsum_congr
  intro d
  rw [← map_pow, coeff_map, coeff_seriesLinear]
  simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul, mul_comm] using
    L.map_smul (coeff n (w ^ d)) (coeff d f)

def geometricPolynomial : F[X]⟦X⟧ := PowerSeries.mk fun n => Polynomial.X ^ n

theorem geometricPolynomial_identity :
    (1 - C (Polynomial.X : F[X]) * (X : F[X]⟦X⟧)) * geometricPolynomial = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul,
    ← pow_one (X : F[X]⟦X⟧), coeff_X_pow_mul']
  cases n with
  | zero => simp [geometricPolynomial]
  | succ n => simp [geometricPolynomial, pow_succ, mul_comm]

theorem geometricPolynomial_substituted (w : F⟦X⟧) (hw : constantCoeff w = 0) :
    let w' := PowerSeries.map Polynomial.C w
    (1 - C (Polynomial.X : F[X]) * w') * ((geometricPolynomial (F := F)).subst w') = 1 := by
  dsimp only
  have he : constantCoeff (PowerSeries.map Polynomial.C w) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hw, map_zero]
  let hw' := HasSubst.of_constantCoeff_zero' he
  let hs := substAlgHom (R := F[X]) hw'
  have hC : hs (C (Polynomial.X : F[X])) = C Polynomial.X := by
    simpa only [Polynomial.coe_C, Polynomial.aeval_C] using
      (substAlgHom_coe hw' (Polynomial.C (Polynomial.X : F[X])))
  have e := congrArg hs (geometricPolynomial_identity (F := F))
  simpa only [map_mul, map_sub, map_one, hC, substAlgHom_X, hs, coe_substAlgHom] using e

set_option maxHeartbeats 1000000 in
theorem geometric_moments_quadratic (a B : F) (h₂ : (2 : F) ≠ 0) (β : F⸨X⸩)
    (hβ : β ^ 2 = atInfinity ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C B))
    (hlead : β.coeff (-1) = 1) :
    let k := seriesLinear (resolventLinear β) geometricPolynomial
    constantCoeff k = 1 ∧ quadraticUnitSeries a B * k ^ 2 = 1 := by
  dsimp only
  obtain ⟨u, hu, husq⟩ := exists_normalized_series_square_root _ h₂ (constantCoeff_quadraticUnitSeries a B)
  obtain ⟨hsq, hlead', _⟩ := quadratic_radical_of_series a B u hu husq
  have he := normalized_quadratic_radical_unique β _ h₂ hlead hlead' (hβ.trans hsq.symm)
  let k := u⁻¹
  have hk : constantCoeff k = 1 := by simp [k, constantCoeff_inv, hu]
  have e : u * k = 1 := PowerSeries.mul_inv_cancel u (hu ▸ one_ne_zero)
  have ecast : (u : F⸨X⸩) * (k : F⸨X⸩) = 1 := by
    simpa only [PowerSeries.coe_mul, PowerSeries.coe_one] using congrArg (HahnSeries.ofPowerSeries ℤ F) e
  have hki : quadraticUnitSeries a B * k ^ 2 = 1 := by rw [← husq, ← mul_pow, e, one_pow]
  let z : F⸨X⸩ := HahnSeries.single (1 : ℤ) 1
  have hprod : β * (z * (k : F⸨X⸩)) = 1 := by
    rw [he, atInfinity_X]
    calc
      _ = (HahnSeries.single (-1 : ℤ) (1 : F) * z) * ((u : F⸨X⸩) * (k : F⸨X⸩)) := by ring
      _ = _ := by
        rw [ecast, mul_one]
        simp [z, HahnSeries.single_mul_single]
  have hinv : β⁻¹ = z * (k : F⸨X⸩) := inv_eq_of_mul_eq_one_right hprod
  have hk' : seriesLinear (resolventLinear β) geometricPolynomial = k := by
    apply PowerSeries.ext
    intro n
    rw [coeff_seriesLinear, geometricPolynomial, coeff_mk]
    change resolventMoment β (Polynomial.X ^ n) = coeff n k
    rw [resolvent_monomial_moment, hinv]
    change (HahnSeries.single (1 : ℤ) (1 : F) * (k : F⸨X⸩)).coeff ((n : ℤ) + 1) = _
    rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]
  rw [hk']
  exact ⟨hk, hki⟩

theorem dickson_generating_substituted (A : F) :
    let D := (1 : F⟦X⟧) - C A * X ^ 2
    let w := (C 2 * X) * D⁻¹
    dicksonGenerating A = PowerSeries.map Polynomial.C (distinguishedNumerator A * D⁻¹) *
      ((geometricPolynomial (F := F)).subst (PowerSeries.map Polynomial.C w)) := by
  dsimp only
  let D : F⟦X⟧ := 1 - C A * X ^ 2
  let w := (C 2 * X) * D⁻¹
  let M : F⟦X⟧ →+* F[X]⟦X⟧ := PowerSeries.map Polynomial.C
  let t : F[X]⟦X⟧ := C Polynomial.X
  let G := (geometricPolynomial (F := F)).subst (M w)
  let E : F[X]⟦X⟧ := 1 - C (2 * (Polynomial.X : F[X])) * X - C (Polynomial.C A) * X ^ 2
  have hd0 : constantCoeff D = 1 := by simp [D]
  have hd : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (hd0 ▸ one_ne_zero)
  have hw0 : constantCoeff w = 0 := by simp [w]
  have hwD : D * w = C 2 * X := by rw [show D*w = (C 2 * X) * (D * D⁻¹) by dsimp [w]; ring, hd, mul_one]
  have hE : E = M D * (1 - t * M w) := by
    calc
      _ = M D - t * M (D * w) := by
        dsimp [E, D, M, t]
        rw [hwD]
        simp only [map_sub, map_one, map_mul, map_pow, map_C, map_X]
        rw [map_ofNat, map_ofNat, map_ofNat]
        ring
      _ = _ := by rw [map_mul]; ring
  have hE0 : E ≠ 0 := by
    intro e
    have ee := congrArg constantCoeff e
    simp [E] at ee
  change dicksonGenerating A = M (distinguishedNumerator A * D⁻¹) * G
  apply mul_left_cancel₀ hE0
  calc
    E * dicksonGenerating A = M (distinguishedNumerator A) := by
      simpa [E, M, distinguishedNumerator, map_add, map_mul, map_pow] using dickson_generating_identity A
    _ = E * (M (distinguishedNumerator A * D⁻¹) * G) := by
      symm
      rw [hE, M.map_mul (distinguishedNumerator A) D⁻¹]
      calc
        _ = (M D * M D⁻¹) * ((1 - t * M w) * G) * M (distinguishedNumerator A) := by ring
        _ = _ := by
          have hG : (1 - t * M w) * G = 1 := geometricPolynomial_substituted w hw0
          rw [hG, ← M.map_mul D D⁻¹, hd, map_one, mul_one, one_mul]

set_option maxHeartbeats 1000000 in
theorem dickson_moments_distinguished (A B : F) (h₂ : (2 : F) ≠ 0) (β : F⸨X⸩)
    (hβ : β ^ 2 = atInfinity ((Polynomial.X - 1) ^ 2 + Polynomial.C B))
    (hlead : β.coeff (-1) = 1) (h : F⟦X⟧) (h₀ : constantCoeff h = 1)
    (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) :
    seriesLinear (resolventLinear β) (dicksonGenerating A) = distinguishedNumerator A * h := by
  let D : F⟦X⟧ := 1 - C A * X ^ 2
  let w := (C 2 * X) * D⁻¹
  let L := resolventLinear β
  let k := seriesLinear L geometricPolynomial
  let J : F⟦X⟧ := quadraticUnitSeries 1 B
  let h' := D⁻¹ * k.subst w
  obtain ⟨hk0, hk⟩ := geometric_moments_quadratic 1 B h₂ β (by simpa using hβ) hlead
  change constantCoeff k = 1 at hk0
  change J * k ^ 2 = 1 at hk
  have hd0 : constantCoeff D = 1 := by simp [D]
  have hd : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (hd0 ▸ one_ne_zero)
  have hw0 : constantCoeff w = 0 := by simp [w]
  have hwD : D * w = C 2 * X := by rw [show D*w = (C 2 * X) * (D * D⁻¹) by dsimp [w]; ring, hd, mul_one]
  let hs := substAlgHom (R := F) (HasSubst.of_constantCoeff_zero' hw0)
  have hsApply (f : F⟦X⟧) : hs f = f.subst w := congrFun (coe_substAlgHom _) f
  have hJ : J.subst w = (1 - w) ^ 2 + C B * w ^ 2 := by
    have hSC (a : F) : hs (C a) = C a := by
      simpa only [Polynomial.coe_C, Polynomial.aeval_C] using
        (substAlgHom_coe (HasSubst.of_constantCoeff_zero' hw0) (Polynomial.C a))
    rw [← hsApply J]
    simp only [J, quadraticUnitSeries, map_add, map_sub, map_pow, map_mul, map_one,
      hSC, one_mul, hs, substAlgHom_X]
  have hDexp : (quartic A B : F⟦X⟧) = D ^ 2 * J.subst w := by
    rw [hJ]
    calc
      _ = (D - C 2 * X) ^ 2 + C B * (C 2 * X) ^ 2 := by
        simp only [quartic, D, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
          Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, map_ofNat]
        rw [show (((2 : F[X]) : F⟦X⟧)) = (2 : F⟦X⟧) by
          rw [show (2 : F[X]) = Polynomial.C (2 : F) from rfl, Polynomial.coe_C, map_ofNat]]
        norm_num [map_mul, map_ofNat]; ring
      _ = _ := by rw [← hwD]; ring
  have hh' : (quartic A B : F⟦X⟧) * h' ^ 2 = 1 := by
    have hks : J.subst w * (k.subst w) ^ 2 = 1 := by
      rw [← hsApply J, ← hsApply k]
      rw [← map_pow, ← map_mul, hk, map_one]
    rw [hDexp]
    calc
      _ = (D * D⁻¹) ^ 2 * (J.subst w * (k.subst w) ^ 2) := by dsimp [h']; ring
      _ = _ := by rw [hd, hks, one_pow, mul_one]
  have hh₀ : constantCoeff h' = 1 := by
    change constantCoeff (D⁻¹ * (k.subst w)) = _
    rw [map_mul, constantCoeff_inv, hd0, inv_one, one_mul]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hw0)]
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, hw0]
    rw [finsum_eq_single _ 0 (by intro i hi; rw [zero_pow hi, smul_zero])]
    simp [hk0]
  have eh : h' = h := (quartic_normalized_series A B h₂).unique ⟨hh₀, hh'⟩ ⟨h₀, hD⟩
  change seriesLinear L (dicksonGenerating A) = _
  rw [dickson_generating_substituted, seriesLinear_mul_map, seriesLinear_subst L _ w hw0]
  change (distinguishedNumerator A * D⁻¹) * k.subst w = _
  rw [mul_assoc, show D⁻¹ * k.subst w = h' from rfl, eh]

theorem distinguished_coeff_resolvent_moment (A B : F) (h₂ : (2 : F) ≠ 0) (β : F⸨X⸩)
    (hβ : β ^ 2 = atInfinity ((Polynomial.X - 1) ^ 2 + Polynomial.C B))
    (hlead : β.coeff (-1) = 1) (h : F⟦X⟧) (h₀ : constantCoeff h = 1)
    (hD : (quartic A B : F⟦X⟧) * h ^ 2 = 1) (n : ℕ) (hn : 0 < n) :
    coeff n (distinguishedNumerator A * h) = 2 * resolventMoment β (dicksonPair A n).1 := by
  rw [← dickson_moments_distinguished A B h₂ β hβ hlead h h₀ hD, coeff_seriesLinear]
  rw [dicksonGenerating, coeff_mk, if_neg hn.ne']
  simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul, map_ofNat] using
    (resolventLinear β).map_smul (2 : F) (dicksonPair A n).1

end
end Littlewood
