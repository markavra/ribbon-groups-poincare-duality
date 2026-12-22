module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Equivariant images of finitely normally generated kernels

The subgroup need not be finitely generated as an abstract group. Its
normal generators suffice after applying an additive, conjugation-equivariant
map into a group-ring module. The proof takes place in the original group.
-/

@[expose] public section

namespace Ribbon

universe u v

/-- The image of a finite normal generating set spans all kernel values.
The target may be any left module over the integral group ring. -/
theorem kernel_span_finite_module {P G : Type u} [Group P] [Group G]
    {A : Type v} [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]
    (φ : P →* G) (h : φ.ker.IsFinitelyNormallyGenerated)
    (f : φ.ker →* Multiplicative A)
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (f z).toAdd = MonoidAlgebra.single (φ x) (1 : ℤ) • (f y).toAdd) :
    Module.Finite (MonoidAlgebra ℤ G)
      ↥(Submodule.span (MonoidAlgebra ℤ G) (Set.range fun y : φ.ker => (f y).toAdd)) := by
  obtain ⟨S, hfin, hS⟩ := h
  have hker : Subgroup.closure (Group.conjugatesOfSet S) ≤ φ.ker := le_of_eq hS
  have hsub : S ⊆ φ.ker := fun _ hx => hker (Subgroup.subset_normalClosure hx)
  let gen (s : S) : φ.ker := ⟨s.val, hsub s.property⟩
  let T := Set.range (fun s : S => (f (gen s)).toAdd)
  let N := Submodule.span (MonoidAlgebra ℤ G) T
  have hmem (s : S) : (f (gen s)).toAdd ∈ N := Submodule.subset_span (Set.mem_range_self s)
  have hall (a : P) (ha : a ∈ Subgroup.closure (Group.conjugatesOfSet S)) :
      (f ⟨a, hker ha⟩).toAdd ∈ N := by
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨b, hb, hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
      obtain ⟨x, hx⟩ := isConj_iff.mp hc
      rw [he x (gen ⟨b, hb⟩) _ hx.symm]
      exact N.smul_mem _ (hmem _)
    | one =>
      change (f 1).toAdd ∈ N
      rw [map_one]
      exact N.zero_mem
    | mul x y hx hy ihx ihy =>
      change (f (⟨x, hker hx⟩ * ⟨y, hker hy⟩)).toAdd ∈ N
      rw [map_mul]
      exact N.add_mem ihx ihy
    | inv x hx ih =>
      change (f (⟨x, hker hx⟩ : φ.ker)⁻¹).toAdd ∈ N
      rw [map_inv]
      exact N.neg_mem ih
  let : Finite S := hfin
  apply Module.Finite.iff_fg.mpr
  refine Submodule.fg_def.mpr ⟨T, Set.finite_range _, le_antisymm ?_ ?_⟩
  · apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    exact ⟨gen s, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact hall y ((le_of_eq hS.symm) y.property)

/-- Specialization to the regular integral group ring. -/
theorem kernel_span_finite {P G : Type u} [Group P] [Group G]
    (φ : P →* G) (h : φ.ker.IsFinitelyNormallyGenerated)
    (f : φ.ker →* Multiplicative (MonoidAlgebra ℤ G))
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (f z).toAdd = MonoidAlgebra.single (φ x) 1 * (f y).toAdd) :
    Module.Finite (MonoidAlgebra ℤ G)
      ↥(Submodule.span (MonoidAlgebra ℤ G) (Set.range fun y : φ.ker => (f y).toAdd)) :=
  kernel_span_finite_module φ h f he

#print axioms kernel_span_finite

end Ribbon

