import Littlewood.Quartic

namespace Littlewood

section LargeCharacteristic

variable {F : Type*} [Field F]

def elimF (A B s : F) : F :=
  A ^ 2 - A * B - 4 * A * s - 2 * A + 2 * B * s + 3 * s ^ 2 + 2 * s

def elimK (A B s : F) : F :=
  -A ^ 2 - 2 * A * s ^ 2 + B * s ^ 2 + 2 * s ^ 3 + s ^ 2

theorem elimination_second (A B s : F) :
    ((A - 2 * B + 4) + A) * (-A + 2 * s) - (2 + s) * (-4 * A + 6 * s) =
      -2 * elimF A B s := by
  unfold elimF
  ring

theorem elimination_third (A B s V₃ : F)
    (h : 3 * V₃ = -5 * A ^ 2 + 8 * A * B + 8 * A * s - 32 * A - 16 * B * s + 44 * s) :
    3 * ((4 * (A - 3 * B + 2) + 2 * A) * ((-4 * A + 6 * s) + s * (-A + 2 * s)) -
          ((A - 2 * B + 4) + 2 * s) * (V₃ + A * (-A + 2 * s))) =
      8 * ((A - 2 * B + 2 * s - 2) * elimF A B s - 3 * elimK A B s) := by
  unfold elimF elimK
  linear_combination -((A - 2 * B + 4) + 2 * s) * h

theorem elimination_combination (A B s : F) :
    s ^ 2 * elimF A B s + (A - 2 * s) * elimK A B s =
      -(A - s) ^ 2 * (A + s ^ 2) := by
  unfold elimF elimK
  ring

theorem elimination_impossible (A B s : F) (h₂ : (2 : F) ≠ 0)
    (hB : B ≠ 0) (hs : s ≠ 0) (hR : resultant A B ≠ 0)
    (hf : elimF A B s = 0) (hk : elimK A B s = 0) : False := by
  have e := elimination_combination A B s
  rw [hf, hk, mul_zero, mul_zero, add_zero, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · have ha : A = s := sub_eq_zero.mp (pow_eq_zero (neg_eq_zero.mp e))
    subst A
    have h : s * B = 0 := by unfold elimF at hf; linear_combination hf
    exact mul_ne_zero hs hB h
  · have ha : A = -s ^ 2 := by linear_combination e
    subst A
    have h : s ^ 2 * (B + (s + 1) ^ 2) = 0 := by unfold elimK at hk; linear_combination hk
    have hB' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs)
    apply hR
    refine (resultant_eq_zero_iff _ _ h₂).2 ⟨-s, by ring, ?_⟩
    linear_combination hB'

theorem large_characteristic_elimination {A B s V₃ : F} (h₂ : (2 : F) ≠ 0)
    (h₃ : (3 : F) ≠ 0) (hB : B ≠ 0) (hs : s ≠ 0) (hR : resultant A B ≠ 0)
    (hV : 3 * V₃ = -5 * A ^ 2 + 8 * A * B + 8 * A * s - 32 * A - 16 * B * s + 44 * s)
    (he₂ : ((A - 2 * B + 4) + A) * (-A + 2 * s) - (2 + s) * (-4 * A + 6 * s) = 0)
    (he₃ : (4 * (A - 3 * B + 2) + 2 * A) * ((-4 * A + 6 * s) + s * (-A + 2 * s)) -
      ((A - 2 * B + 4) + 2 * s) * (V₃ + A * (-A + 2 * s)) = 0) : False := by
  have hf := elimination_second A B s
  rw [he₂, eq_comm, mul_eq_zero] at hf
  have hf₀ := hf.resolve_left (neg_ne_zero.mpr h₂)
  have hk := elimination_third _ _ _ _ hV
  rw [he₃, hf₀, mul_zero, mul_zero, zero_sub, eq_comm, mul_eq_zero] at hk
  have h₈ : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 ^ 3 by ring]
    exact pow_ne_zero _ h₂
  exact elimination_impossible A B s h₂ hB hs hR hf₀
    ((mul_eq_zero.mp (neg_eq_zero.mp (hk.resolve_left h₈))).resolve_left h₃)

end LargeCharacteristic

section CharacteristicThree

variable {F : Type*} [Field F] [CharP F 3]

theorem char_three_first_identity (A l : F) :
    (l - 1) ^ 2 * (2 - A + 2 * A * l * (l - 1)) - l =
      -(l + 1) ^ 2 * (A * (l ^ 2 + l + 1) + 1) := by
  have h₃ := CharP.cast_eq_zero F 3
  linear_combination (A * l ^ 4 - A * l ^ 3 + 3 * A * l ^ 2 + A * l + l ^ 2 - l + 1) * h₃

theorem char_three_resultant_identity (A B d l : F) (hd : d = 1 + A + B)
    (hl : d * l = 2 - A) :
    resultant A B * l ^ 2 = (A + 1) * (A * (l ^ 2 + l + 1) + 1) := by
  have h₃ := CharP.cast_eq_zero F 3
  have hR : resultant A B = A ^ 2 - A * d + A + d ^ 2 := by
    subst d
    unfold resultant
    linear_combination -(A * B) * h₃
  rw [hR]
  calc
    _ = (A ^ 2 + A) * l ^ 2 - A * (d * l) * l + (d * l) ^ 2 := by ring
    _ = _ := by
      rw [hl]
      linear_combination (1 - 2 * A - A * l) * h₃

theorem char_three_elimination {A B d l s : F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hR : resultant A B ≠ 0) (hl₀ : l ≠ 0)
    (hd : d = 1 + A + B) (hl : d * l = 2 - A)
    (hs : s = A * (l - 1)) (hfix : s ^ 2 * (d + 2 * s) = A ^ 2) : False := by
  rw [hs] at hfix
  have e : A ^ 2 * ((l - 1) ^ 2 * (2 - A + 2 * A * l * (l - 1)) - l) = 0 := by
    linear_combination l * hfix - A ^ 2 * (l - 1) ^ 2 * hl
  have e₀ := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hA)
  rw [char_three_first_identity, mul_eq_zero] at e₀
  have hfac : A * (l ^ 2 + l + 1) + 1 ≠ 0 := by
    intro h
    have he := char_three_resultant_identity A B d l hd hl
    rw [h, mul_zero] at he
    exact mul_ne_zero hR (pow_ne_zero _ hl₀) he
  have el : l = -1 := by
    have h := pow_eq_zero (neg_eq_zero.mp (e₀.resolve_right hfac))
    linear_combination h
  rw [el, hd] at hl
  have h₃ := CharP.cast_eq_zero F 3
  apply hB
  linear_combination -hl - h₃

end CharacteristicThree

end Littlewood
