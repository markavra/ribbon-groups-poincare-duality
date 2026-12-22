module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Finite integer moments detect all fiber sums

All calculations take place in ℤ. Products of linear factors isolate fibers.
In particular we need neither polynomial interpolation over a field nor a
Vandermonde determinant.
-/

@[expose] public section

namespace Ribbon

variable {S : Type*} [Fintype S]

/-- Multiplying the coefficients by a linear factor preserves zero moments. -/
theorem moments_mul_linear (a t : S → ℤ)
    (h : ∀ n : ℕ, ∑ s, a s * t s ^ n = 0) (y : ℤ) (n : ℕ) :
    ∑ s, a s * (t s - y) * t s ^ n = 0 := by
  calc
    _ = ∑ s, (a s * t s ^ (n+1) - (a s * t s ^ n) * y) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_sub, sub_mul, pow_succ]
      simp only [mul_assoc, mul_comm]
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, h, zero_mul, sub_zero]

/-- The integral functional annihilates products of linear factors. -/
theorem sum_mul_factors_eq_zero (a t : S → ℤ)
    (h : ∀ n : ℕ, ∑ s, a s * t s ^ n = 0) (ys : Finset ℤ) :
    ∑ s, a s * ∏ y ∈ ys, (t s - y) = 0 := by
  induction ys using Finset.induction_on generalizing a with
  | empty => simpa using h 0
  | @insert y ys hy ih =>
    simpa only [Finset.prod_insert hy, mul_assoc] using
      ih (fun s => a s * (t s - y)) (moments_mul_linear a t h y)

/-- Zero integer moments imply a zero sum on each individual fiber. -/
theorem fiber_sum_eq_zero_of_moments (a t : S → ℤ)
    (h : ∀ n : ℕ, ∑ s, a s * t s ^ n = 0) (z : ℤ) :
    ∑ s, (if t s = z then a s else 0) = 0 := by
  let ys := (Finset.univ.image t).erase z
  have hn : (∏ y ∈ ys, (z-y)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  apply (mul_eq_zero.mp (show (∑ s, (if t s = z then a s else 0)) *
      (∏ y ∈ ys, (z-y)) = 0 from ?_)).resolve_right hn
  rw [Finset.sum_mul]
  refine Eq.trans ?_ (sum_mul_factors_eq_zero a t h ys)
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases he : t s = z
  · simp only [he, ite_true]
  · have hmem : t s ∈ ys :=
      Finset.mem_erase.mpr ⟨he, Finset.mem_image_of_mem t (Finset.mem_univ s)⟩
    have hz : ∏ y ∈ ys, (t s - y) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [ite_eq_right he, hz, zero_mul, mul_zero]

/-- Consequently, any additional weight depending only on the fiber value
preserves vanishing of all the moments. -/
theorem weighted_sum_eq_zero_of_moments (a t : S → ℤ)
    (h : ∀ n : ℕ, ∑ s, a s * t s ^ n = 0) (n : ℕ) (u : ℤ → ℤ) :
    ∑ s, a s * t s ^ n * u (t s) = 0 := by
  calc
    _ = ∑ s, ∑ z ∈ Finset.univ.image t, (if t s = z then a s else 0) * (z ^ n * u z) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single_of_mem (t s) (Finset.mem_image_of_mem t (Finset.mem_univ s))]
      · rw [ite_eq_left rfl, mul_assoc]
      · intro z _ hz
        rw [ite_eq_right hz.symm, zero_mul]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [← Finset.sum_mul, fiber_sum_eq_zero_of_moments a t h z, zero_mul]

/-- A version for a finite support inside an arbitrary ambient type. -/
theorem finset_weight_zero {S : Type*} (s : Finset S) (a t : S → ℤ)
    (h : ∀ n : ℕ, ∑ x ∈ s, a x * t x ^ n = 0) (u : ℤ → ℤ) :
    ∑ x ∈ s, a x * u (t x) = 0 := by
  have hs (n : ℕ) : ∑ x : s, a x * t x ^ n = 0 :=
    (Finset.sum_coe_sort s (fun x => a x * t x ^ n)).trans (h n)
  rw [← Finset.sum_coe_sort s]
  simpa only [pow_zero, mul_one] using
    weighted_sum_eq_zero_of_moments (fun x : s => a x) (fun x => t x) hs 0 u

/-- A translation does not alter the first potentially nonzero moment. -/
theorem finset_shift_moment {S : Type*} (s : Finset S) (a t : S → ℤ) (n : ℕ)
    (h : ∀ k : ℕ, k < n → ∑ x ∈ s, a x * t x ^ k = 0) (c : ℤ) :
    ∑ x ∈ s, a x * (t x + c) ^ n = ∑ x ∈ s, a x * t x ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h₀ : ∑ x ∈ s, a x * (t x + c) ^ n = 0 :=
      (ih a (fun k hk => h k (Nat.lt_succ_of_lt hk))).trans (h n (Nat.lt_succ_self n))
    have h₁ (k : ℕ) (hk : k < n) : ∑ x ∈ s, a x * t x * t x ^ k = 0 := by
      simpa only [pow_succ', mul_assoc] using h (k+1) (Nat.succ_lt_succ hk)
    calc
      _ = (∑ x ∈ s, a x * t x * (t x + c) ^ n) +
          (∑ x ∈ s, a x * (t x + c) ^ n) * c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ', ← mul_assoc, mul_add, add_mul, mul_right_comm (a x) c]
      _ = _ := by
        rw [h₀, zero_mul, add_zero, ih (fun x => a x * t x) h₁]
        simp only [pow_succ', mul_assoc]

end Ribbon
