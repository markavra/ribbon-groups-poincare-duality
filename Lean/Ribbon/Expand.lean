module

public import Ribbon.Conservativity

/-!
# Finite tests of an integral group-ring system

A single pair of finite supports works for every row, column and test function.
No ordering or finiteness of the group is required.
-/

@[expose] public section

namespace Ribbon

universe u

variable {G : Type u} [Group G]

omit [Group G] in
private theorem padded_single (a : MonoidAlgebra ℤ G) (S : Finset G)
    (h : a.coeff.support ⊆ S) :
    (∑ x ∈ S, MonoidAlgebra.single x (a.coeff x)) = a := by
  classical
  refine Eq.trans ?_ (MonoidAlgebra.sum_coeff_single a)
  symm
  apply Finset.sum_subset h
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx, MonoidAlgebra.single_zero]

/-- Expand a fixed point equation over the integral group ring against any
integer-valued test function. The same finite sets work for all tests. -/
theorem expand_fixed {n : ℕ}
    (T : Fin n → Fin n → MonoidAlgebra ℤ G) (v : Fin n → MonoidAlgebra ℤ G)
    (hT : ∀ i j, T i j ∈ RingHom.ker (augmentation G))
    (hv : ∀ i, (∑ j, T i j * v j) = v i) :
    ∃ (S U : Finset G), (∀ i g, g ∉ S → (v i).coeff g = 0) ∧
      (∀ i j, ∑ g ∈ U, (T i j).coeff g = 0) ∧
      (∀ (i : Fin n) (f : G → ℤ), ∑ j, ∑ g ∈ U, ∑ x ∈ S,
        (T i j).coeff g * ((v j).coeff x * f (g*x)) = ∑ x ∈ S, (v i).coeff x * f x) := by
  classical
  let S := Finset.univ.biUnion fun i => (v i).coeff.support
  let U := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (T i j).coeff.support
  have hs (i) : (v i).coeff.support ⊆ S :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hu (i j) : (T i j).coeff.support ⊆ U :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩⟩
  refine ⟨S, U, ?_, ?_, ?_⟩
  · intro i g hg
    exact Finsupp.notMem_support_iff.mp fun hx => hg (hs i hx)
  · intro i j
    have h := RingHom.mem_ker.mp (hT i j)
    rw [← padded_single _ U (hu i j), map_sum] at h
    simpa only [augmentation_single] using h
  · intro i f
    have e : (∑ j, (∑ g ∈ U, MonoidAlgebra.single g ((T i j).coeff g)) *
        (∑ x ∈ S, MonoidAlgebra.single x ((v j).coeff x))) =
        ∑ x ∈ S, MonoidAlgebra.single x ((v i).coeff x) := by
      rw [padded_single _ _ (hs i), ← hv i]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· * ·) (padded_single _ _ (hu i j)) (padded_single _ _ (hs j))
    simp only [Finset.sum_mul] at e
    have he := congrArg (MonoidAlgebra.liftNC (AddMonoidHom.id ℤ) f) e
    simpa only [Finset.mul_sum, MonoidAlgebra.single_mul_single,
      map_sum, MonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, mul_assoc] using he

end Ribbon
