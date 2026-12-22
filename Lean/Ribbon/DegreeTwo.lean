module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# The degree-two dual

The cohomological five-term sequence, Poincaré duality in dimension three,
and the ends calculation supply input data here. The module represented by
H is H¹(G; ℤ[G]) with sides switched. Its action is trivial both when H is
zero and when G is infinite cyclic. We use no domain assumption on ℤ[G].
-/
@[expose] public section

namespace Ribbon
open MonoidAlgebra
universe u v
variable {G : Type u} [Group G] [Infinite G]

/-- No nonzero finitely supported vector is fixed by every left translation. -/
theorem zero_of_translation_invariant (w : MonoidAlgebra ℤ G)
    (h : ∀ g : G, single g (1 : ℤ) * w = w) : w = 0 := by
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset w.coeff.support
  have hz : w.coeff k = 0 := by simpa using hk
  ext g
  have he := congrArg (fun a : MonoidAlgebra ℤ G => a.coeff g) (h (g * k⁻¹))
  simpa [mul_assoc, hz] using he.symm

variable {B H A : Type v} [AddCommGroup B] [Module (MonoidAlgebra ℤ G) B]
    [AddCommGroup H] [Module (MonoidAlgebra ℤ G) H]
    [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]

/-- The dual of a module with trivial group action vanishes for infinite G. -/
theorem dual_trivial_action
    (h : ∀ (g : G) (x : H), single g (1 : ℤ) • x = x) :
    Subsingleton (H →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G) := by
  refine subsingleton_of_forall_eq 0 (fun f => ?_)
  apply LinearMap.ext
  intro x
  apply zero_of_translation_invariant
  intro g
  exact (f.map_smul (single g (1 : ℤ)) x).symm.trans (congrArg f (h g x))

/-- Inflation-restriction and boundary duality reduced to their exact module segment.
The right-hand term is the *actual* group-ring dual, not an abstract zero object. -/
theorem degree_two_dual_of_exact
    (hA : Subsingleton (A →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G))
    (j : H →ₗ[MonoidAlgebra ℤ G] B)
    (k : B →+ (A →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G))
    (hex : ∀ b : B, k b = 0 ↔ ∃ x : H, j x = b)
    (haction : ∀ (g : G) (x : H), single g (1 : ℤ) • x = x) :
    Subsingleton (B →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G) := by
  apply dual_trivial_action
  intro g b
  obtain ⟨x, rfl⟩ := (hex b).mp (hA.elim _ _)
  rw [← j.map_smul, haction]

#print axioms degree_two_dual_of_exact
end Ribbon
