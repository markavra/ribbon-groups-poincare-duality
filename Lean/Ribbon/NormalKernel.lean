module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Normal generation of a kernel

Given an epimorphism from a finitely generated group onto a finitely
presented group, lift the finite target presentation to the source.
The lifted relators alone need not suffice. For each source generator add
the discrepancy between it and a lifted word with the same image.
-/

@[expose] public section

namespace Ribbon

universe u

/-- The kernel is finitely generated as a normal subgroup. This does not
assert it is finitely generated as an abstract group. -/
theorem normalGen_kernel {P G : Type u} [Group P] [Group G]
    [Group.FG P] [Group.IsFinitelyPresented G] (φ : P →* G)
    (hφ : Function.Surjective φ) : φ.ker.IsFinitelyNormallyGenerated := by
  classical
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG P)
  obtain ⟨n, π, hπ, T, hT, hrel⟩ := Group.IsFinitelyPresented.out (G := G)
  -- Lift each generator independently. Freeness extends the lifts to a map.
  let f : FreeGroup (Fin n) →* P :=
    FreeGroup.lift (fun i => Function.surjInv hφ (π (FreeGroup.of i)))
  have hf : φ.comp f = π := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, f, FreeGroup.lift_apply_of]
    exact Function.surjInv_eq hφ _
  have hword (w : FreeGroup (Fin n)) : φ (f w) = π w := DFunLike.congr_fun hf w
  let word (x : P) := Function.surjInv hπ (φ x)
  have hw (x : P) : π (word x) = φ x := Function.surjInv_eq hπ _
  let δ (x : P) := (f (word x))⁻¹ * x
  let A := (f '' T) ∪ (δ '' S)
  let N := Subgroup.normalClosure A
  refine ⟨A, (hT.image f).union (hS.image δ), le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨w, hwT, rfl⟩ | ⟨x, _, rfl⟩)
    · have h : w ∈ π.ker := hrel ▸ (Subgroup.subset_normalClosure hwT)
      exact MonoidHom.mem_ker.mpr ((hword w).trans (MonoidHom.mem_ker.mp h))
    · apply MonoidHom.mem_ker.mpr
      change φ ((f (word x))⁻¹ * x) = 1
      rw [map_mul, map_inv, hword, hw, inv_mul_cancel]
  · -- The composite through P/N kills all target relators, so descends to G.
    let q := QuotientGroup.mk' N
    have hq : q.ker = N := QuotientGroup.ker_mk' N
    have kill (x : P) (hx : x ∈ A) : q x = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [hq]
      exact Subgroup.subset_normalClosure hx
    have hker : π.ker ≤ (q.comp f).ker := by
      rw [← hrel]
      apply Subgroup.normalClosure_le_normal
      intro w hwT
      exact MonoidHom.mem_ker.mpr (kill (f w) (Or.inl ⟨w, hwT, rfl⟩))
    let g : G →* (P ⧸ N) := π.liftOfSurjective hπ ⟨q.comp f, hker⟩
    have hg (w : FreeGroup (Fin n)) : g (π w) = q (f w) :=
      π.liftOfRightInverse_comp_apply (Function.surjInv hπ)
        (Function.rightInverse_surjInv hπ) ⟨q.comp f, hker⟩ w
    -- The discrepancy relators force the composite G ← P to agree with q.
    have heq : g.comp φ = q := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      have hd := kill (δ x) (Or.inr ⟨x, hx, rfl⟩)
      change q ((f (word x))⁻¹ * x) = 1 at hd
      rw [map_mul, map_inv, inv_mul_eq_one] at hd
      rw [MonoidHom.comp_apply, ← hw x, hg, hd]
    intro x hx
    change x ∈ N
    rw [← hq, ← heq, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx,
      map_one]

end Ribbon

