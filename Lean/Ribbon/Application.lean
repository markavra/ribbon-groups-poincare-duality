module

public import Ribbon.Indicable
public import Ribbon.Duality

/-!
# Duality over the integral group ring with its canonical involution

Combine the finite-support argument with the obstruction calculation. We build
the involution explicitly to ensure that the ring here really is ℤ[G] and that
the coefficient sides are switched by g ↦ g⁻¹.
-/
@[expose] public section

namespace Ribbon
open MonoidAlgebra CategoryTheory CategoryTheory.Abelian
universe u
variable {G : Type u} [Group G]

noncomputable def conjugateGR (G : Type u) [Group G] :
    MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ G :=
  liftNC (singleAddHom (1 : G)) (fun g => single g⁻¹ 1)

@[simp] theorem conjugateGR_single (g : G) (z : ℤ) :
    conjugateGR G (single g z) = single g⁻¹ z := by
  simp [conjugateGR]

@[instance_reducible] noncomputable def groupRingStar (G : Type u) [Group G] :
    StarRing (MonoidAlgebra ℤ G) where
  star := conjugateGR G
  star_involutive := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g z => simp
  star_add := map_add (conjugateGR G)
  star_mul := by
    intro a b
    change conjugateGR G (a * b) = conjugateGR G b * conjugateGR G a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    | single g z =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [add_mul, mul_add, hx, hy]
      | single h w => simp [mul_comm z w]

attribute [local instance] groupRingStar

/-- The relative, two-degree obstruction test specializes to just Ext¹.
The assumption on the second homology of the boundary is absent.
This conclusion is at the level of the relative cochain complex. -/
theorem relative_vanishing_iff_ext (li : IndicableLocally G)
    {A P D E : Type u} [AddCommGroup A] [AddCommGroup P] [AddCommGroup D] [AddCommGroup E]
    [Module (MonoidAlgebra ℤ G) A] [Module (MonoidAlgebra ℤ G) P]
    [Module (MonoidAlgebra ℤ G) D] [Module (MonoidAlgebra ℤ G) E]
    [Module.Finite (MonoidAlgebra ℤ G) A] [Module.Projective (MonoidAlgebra ℤ G) P]
    (hA : Subsingleton (A ⧸ (RingHom.ker (augmentation G) •
      (⊤ : Submodule (MonoidAlgebra ℤ G) A))))
    (q : P →ₗ[MonoidAlgebra ℤ G] A) (hq : Function.Surjective q)
    (d : D →ₗ[MonoidAlgebra ℤ G] LinearMap.ker q) (hd : Function.Surjective d)
    (e : E →ₗ[MonoidAlgebra ℤ G] D) (de : ∀ y, d (e y) = 0) (c : Connecting q d e) :
    (H2Zero q d ∧ H3Zero q d e) ↔
    Subsingleton (Ext (ModuleCat.of (MonoidAlgebra ℤ G) A)
      (ModuleCat.of (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G)) 1) := by
  rw [relative_criterion q hq d hd e de c]
  exact and_iff_right (dual_vanishes_of_indicable li hA)

#print axioms relative_vanishing_iff_ext
end Ribbon
