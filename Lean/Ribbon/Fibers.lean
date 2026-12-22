module

public import Ribbon.Moments
public import Mathlib.GroupTheory.Coset.Defs

/-!
The moment conditions on coarse cosets imply the corresponding test against
every function that is constant on the refined cosets, on a finite support.
-/

@[expose] public section

namespace Ribbon
universe u

theorem refine_test {G : Type u} [Group G] (S : Finset G) (L K : Subgroup G)
    (t : G → ℤ) (fine : ∀ x y : G, x⁻¹ * y ∈ K ↔ x⁻¹ * y ∈ L ∧ t x = t y)
    (a : G → ℤ)
    (h : ∀ m : ℕ, ∀ b : G → ℤ,
      (∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ L → b x = b y) →
      ∑ x ∈ S, a x * t x ^ m * b x = 0)
    (f : G → ℤ) (hf : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ K → f x = f y) :
    ∑ x ∈ S, a x * f x = 0 := by
  classical
  -- On a fixed height fiber the test descends to the coarse coset space.
  have single (z : ℤ) : ∑ x ∈ S, (if t x = z then a x * f x else 0) = 0 := by
    let rep (c : G ⧸ L) := ∃ y ∈ S, (QuotientGroup.mk y : G ⧸ L) = c ∧ t y = z
    let B (c : G ⧸ L) := if hc : rep c then f hc.choose else 0
    let b (x : G) := B (QuotientGroup.mk x)
    have hb : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ L → b x = b y :=
      fun _ _ _ _ hxy => congrArg B (QuotientGroup.eq.mpr hxy)
    have heq (x : G) (hx : x ∈ S) (ht : t x = z) : b x = f x := by
      have hc : rep (QuotientGroup.mk x) := ⟨x, hx, rfl, ht⟩
      change B (QuotientGroup.mk x) = f x
      unfold B
      rw [dite_eq_left hc]
      obtain ⟨hy, hyx, hty⟩ := hc.choose_spec
      exact hf _ hy _ hx ((fine _ _).mpr ⟨QuotientGroup.eq.mp hyx, hty.trans ht.symm⟩)
    have hm (m : ℕ) : ∑ x ∈ S, a x * b x * t x ^ m = 0 := by
      simpa only [mul_right_comm (a _) (b _) _] using h m b hb
    refine Eq.trans ?_ (finset_weight_zero S (fun x => a x * b x) t hm
      (fun y => if y = z then 1 else 0))
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases ht : t x = z
    · simp only [ite_eq_left ht, heq x hx ht, mul_one]
    · simp only [ite_eq_right ht, mul_zero]
  -- Reassemble the finitely many height fibers.
  calc
    _ = ∑ x ∈ S, ∑ z ∈ S.image t, (if t x = z then a x * f x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single_of_mem (t x) (Finset.mem_image_of_mem t hx)]
      · exact (ite_eq_left rfl).symm
      · exact fun _ _ hz => ite_eq_right hz.symm
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun z _ => single z

end Ribbon
