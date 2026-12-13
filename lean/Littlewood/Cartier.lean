import Mathlib

namespace Littlewood

open scoped PowerSeries
open PowerSeries

variable {F : Type*} [Field F]

/-- The section extracts indices congruent to the digit and twists by the
inverse Frobenius. The equivalence argument allows iterating the construction. -/
noncomputable def cartier (σ : F ≃+* F) (p r : ℕ) (f : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.mk fun n => σ.symm (coeff (p * n + r) f)

@[simp] theorem coeff_cartier (σ : F ≃+* F) (p r n : ℕ) (f : F⟦X⟧) :
    coeff n (cartier σ p r f) = σ.symm (coeff (p * n + r) f) :=
  coeff_mk _ _

def digitValue (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + p * digitValue p rs

noncomputable def digitSections (σ : F ≃+* F) (p : ℕ) (rs : List ℕ) (f : F⟦X⟧) :
    F⟦X⟧ :=
  rs.foldl (fun u r => cartier σ p r u) f

theorem coeff_digitSections (σ : F ≃+* F) (p : ℕ) (rs : List ℕ) (f : F⟦X⟧)
    (n : ℕ) :
    coeff n (digitSections σ p rs f) =
      (σ.symm ^ rs.length) (coeff (p ^ rs.length * n + digitValue p rs) f) := by
  induction rs generalizing f with
  | nil => simp [digitSections, digitValue]; rfl
  | cons r rs ih =>
    change coeff n (digitSections σ p rs (cartier σ p r f)) = _
    rw [ih, coeff_cartier, List.length_cons, pow_succ, digitValue]
    change (σ.symm ^ rs.length) (σ.symm (coeff _ f)) =
      (σ.symm ^ rs.length) (σ.symm (coeff _ f))
    have e : p * (p ^ rs.length * n + digitValue p rs) + r =
        p ^ rs.length * p * n + (r + p * digitValue p rs) := by ring
    rw [e, pow_succ]

theorem coeff_frobenius_power {p : ℕ} [Fact p.Prime] [CharP F p]
    (f : F⟦X⟧) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then coeff (n / p) f ^ p else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e : coeff n (f ^ p) = ((trunc (n + 1) f) ^ p).coeff n := by
    calc
      coeff n (f ^ p) = (trunc (n + 1) (f ^ p)).coeff n := by
        rw [coeff_trunc, if_pos (Nat.lt_succ_self n)]
      _ = _ := by
        rw [← trunc_trunc_pow f, coeff_trunc, if_pos (Nat.lt_succ_self n),
          ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [e, ← Polynomial.expand_char, Polynomial.coeff_map, Polynomial.coeff_expand hp]
  split_ifs with hn
  · rw [coeff_trunc, if_pos (Nat.lt_succ_of_le (Nat.div_le_self _ _))]
    rfl
  · exact map_zero _

theorem cartier_mul_power {p : ℕ} [Fact p.Prime] [CharP F p] [Finite F]
    {r : ℕ} (hr : r < p) (f u : F⟦X⟧) :
    cartier (frobeniusEquiv F p) p r (f * u ^ p) =
      cartier (frobeniusEquiv F p) p r f * u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let σ := frobeniusEquiv F p
  ext n
  rw [coeff_cartier, coeff_mul, coeff_mul, map_sum]
  let I := (Finset.antidiagonal (p * n + r)).filter (fun ij => p ∣ ij.2)
  let term := fun ij : ℕ × ℕ => σ.symm (coeff ij.1 f * coeff ij.2 (u ^ p))
  change ∑ ij ∈ Finset.antidiagonal (p * n + r), term ij =
    ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 (cartier σ p r f) * coeff ij.2 u
  have e : ∑ ij ∈ I, term ij = ∑ ij ∈ Finset.antidiagonal (p * n + r), term ij :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x hx hx'
      have hnd : ¬ p ∣ x.2 := fun h => hx' (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp [term, coeff_frobenius_power, hnd])
  rw [← e]
  symm
  refine Finset.sum_bij (fun ij _ => (p * ij.1 + r, p * ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    have h := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by
      change (p * ij.1 + r) + p * ij.2 = p * n + r
      rw [← h]; ring),
      dvd_mul_right _ _⟩
  · intro a ha b hb h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext ((Nat.mul_left_cancel hp) (Nat.add_right_cancel h₁)) (Nat.mul_left_cancel hp h₂)
  · intro ij hij
    obtain ⟨hij, hd⟩ := Finset.mem_filter.mp hij
    have hij' := Finset.mem_antidiagonal.mp hij
    obtain ⟨k, hk⟩ := hd
    have hk' : k ≤ n := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      change p * (n + 1) ≤ p * k at hm
      rw [Nat.mul_add, mul_one] at hm
      omega
    have hf : ij.1 = p * (n - k) + r := by
      rw [Nat.mul_sub_left_distrib]
      have hm := Nat.mul_le_mul_left p hk'
      omega
    refine ⟨(n - k, k), Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hk'), ?_⟩
    exact Prod.ext hf.symm hk.symm
  · intro ij hij
    simp only [term, coeff_cartier, coeff_frobenius_power, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left _ hp, map_mul]
    rw [← frobeniusEquiv_def F p, σ.symm_apply_apply]

end Littlewood
