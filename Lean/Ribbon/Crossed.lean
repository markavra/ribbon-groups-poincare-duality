module

public import Ribbon.Tree

/-!
# Degree-one classes descend

For a quotient of a normally one-generated finitely generated group onto a
locally indicable group with a finite tree presentation, every crossed
homomorphism with regular coefficients factors uniquely through the quotient.
The explicit cocycle identity below uses the left regular action.
-/

@[expose] public section
namespace Ribbon
open MonoidAlgebra
universe u v
variable {G P : Type u} [Group G] [Group P] {ι : Type}
local notation "R" => MonoidAlgebra ℤ G

def Crossed (φ : P →* G) (c : P → MonoidAlgebra ℤ G) : Prop :=
  ∀ x y, c (x*y) = c x + single (φ x) 1 * c y

/-- This gives the Hom-vanishing conclusion for every specified module A
with a surjective equivariant kernel map. In particular one can take the
abelianization of the kernel with its induced action. -/
theorem tree_degree_one [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    {A : Type v} [AddCommGroup A] [Module R A]
    (π : φ.ker →* Multiplicative A) (hπ : Function.Surjective π)
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (π z).toAdd = single (φ x) (1 : ℤ) • (π y).toAdd) :
    Subsingleton (A →ₗ[R] R) := by
  refine subsingleton_of_forall_eq 0 (fun f => ?_)
  let ψ : φ.ker →* Multiplicative R := (f.toAddMonoidHom.toMultiplicative).comp π
  have hz : ∀ y, ψ y = 1 := by
    apply tree_kernel_vanishing T li φ hφ m hm
    intro x y z h
    change f (π z).toAdd = single (φ x) 1 * f (π y).toAdd
    rw [he x y z h, map_smul, smul_eq_mul]
  apply LinearMap.ext
  intro a
  obtain ⟨y, hy⟩ := hπ (Multiplicative.ofAdd a)
  have hya : (π y).toAdd = a := congrArg Multiplicative.toAdd hy
  rw [← hya]
  exact congrArg Multiplicative.toAdd (hz y)

theorem tree_cocycle_descends [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    (c : P → R) (hc : Crossed φ c) :
    ∃! b : G → R, Crossed (MonoidHom.id G) b ∧ ∀ x, b (φ x) = c x := by
  have hone : c 1 = 0 := by
    have h := hc 1 1
    simpa [show single (1 : G) (1 : ℤ) = (1 : R) from rfl] using h
  have add (x : φ.ker) (y : P) : c (x * y) = c x + c y := by
    rw [hc, MonoidHom.mem_ker.mp x.property]
    change c x + (1 : R) * c y = _
    rw [one_mul]
  let f : φ.ker →* Multiplicative R :=
    { toFun := fun x => Multiplicative.ofAdd (c x)
      map_one' := congrArg Multiplicative.ofAdd hone
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (add x y) }
  have hz : ∀ y, f y = 1 := by
    apply tree_kernel_vanishing T li φ hφ m hm
    intro x y z he
    have eq : (z : P) * x = x * y := by rw [he, mul_assoc, inv_mul_cancel, mul_one]
    have h := (add z x).symm.trans ((congrArg c eq).trans (hc x y))
    rw [add_comm (c z)] at h
    exact add_left_cancel h
  have same (x y : P) (he : φ x = φ y) : c x = c y := by
    let z : φ.ker := ⟨x * y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
    have hzy : (z : P) * y = x := by simp [z]
    have hz0 : c z = 0 := congrArg Multiplicative.toAdd (hz z)
    have heq := add z y
    rwa [hzy, hz0, zero_add] at heq
  let b := fun g => c (Function.surjInv hφ g)
  have hb (x : P) : b (φ x) = c x := same _ _ (Function.surjInv_eq hφ _)
  refine ⟨b, ⟨?_, hb⟩, ?_⟩
  · intro g h
    obtain ⟨x, rfl⟩ := hφ g
    obtain ⟨y, rfl⟩ := hφ h
    rw [← map_mul, hb, hb, hb]
    exact hc x y
  · intro b' hb'
    funext g
    obtain ⟨x, rfl⟩ := hφ g
    exact (hb'.2 x).trans (hb x).symm

#print axioms tree_degree_one
#print axioms tree_cocycle_descends
end Ribbon

