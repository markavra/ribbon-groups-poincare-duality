module

public import Mathlib.GroupTheory.Presentation
public import Ribbon.KernelVanishing
public import Ribbon.Meridian

/-!
# The degree-one assertion for groups with a finite tree presentation

A rooted tree has one generator for each vertex and, for each non-root vertex,
one relation conjugating its parent to it. Conjugators are arbitrary words.
We prove directly that every central extension splits. No group homology
sequence, assumption of vanishing H₂, or assumption on the kernel module is used.
-/
@[expose] public section

namespace Ribbon

universe u
variable {G : Type u} [Group G] {ι : Type}

def treeWord (par : ι → ι) (word : ι → FreeGroup ι) (i : ι) : FreeGroup ι :=
  (FreeGroup.of i)⁻¹ * (word i * FreeGroup.of (par i) * (word i)⁻¹)

structure TreePresentation (G : Type u) [Group G] (ι : Type) where
  gen : ι → G
  root : ι
  par : ι → ι
  level : ι → ℕ
  earlier : ∀ i, i ≠ root → level (par i) < level i
  word : ι → FreeGroup ι
  onto : Function.Surjective (FreeGroup.lift gen)
  relations : (FreeGroup.lift gen).ker =
    Subgroup.normalClosure (treeWord par word '' {i | i ≠ root})

namespace TreePresentation
variable (T : TreePresentation G ι)

include T in
theorem finite [Finite ι] : Group.IsFinitelyPresented G := by
  let A := treeWord T.par T.word '' {i | i ≠ T.root}
  exact (Group.Presentation.ofFreeGroupHom _ T.onto A T.relations).isFinitelyPresented
    ((Set.toFinite _).image _)

theorem relation (i : ι) (hi : i ≠ T.root) :
    T.gen i = FreeGroup.lift T.gen (T.word i) * T.gen (T.par i) *
      (FreeGroup.lift T.gen (T.word i))⁻¹ := by
  have h : treeWord T.par T.word i ∈ (FreeGroup.lift T.gen).ker := by
    rw [T.relations]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ hi)
  simpa only [MonoidHom.mem_ker, treeWord, map_mul, map_inv,
    FreeGroup.lift_apply_of, inv_mul_eq_one] using h

/-- Construct the homomorphism on the whole group using only the edge equations. -/
theorem descend {Q : Type*} [Group Q] (a : ι → Q)
    (ha : ∀ i, i ≠ T.root → a i =
        FreeGroup.lift a (T.word i) * a (T.par i) * (FreeGroup.lift a (T.word i))⁻¹) :
    ∃ s : G →* Q, ∀ i, s (T.gen i) = a i := by
  have hker : (FreeGroup.lift T.gen).ker ≤ (FreeGroup.lift a).ker := by
    rw [T.relations]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, hi, rfl⟩
    change treeWord T.par T.word i ∈ (FreeGroup.lift a).ker
    simpa only [MonoidHom.mem_ker, treeWord, map_mul, map_inv,
      FreeGroup.lift_apply_of, inv_mul_eq_one] using ha i hi
  let π := FreeGroup.lift T.gen
  let s := π.liftOfSurjective T.onto ⟨FreeGroup.lift a, hker⟩
  have hs (x : FreeGroup ι) : s (π x) = FreeGroup.lift a x :=
    π.liftOfRightInverse_comp_apply (Function.surjInv T.onto)
      (Function.rightInverse_surjInv T.onto) ⟨FreeGroup.lift a, hker⟩ x
  exact ⟨s, fun i => by simpa only [π, FreeGroup.lift_apply_of] using hs (FreeGroup.of i)⟩

include T in
theorem cyclic_quotient : ∃ q : G →* Multiplicative ℤ, Function.Surjective q := by
  obtain ⟨q, hq⟩ := T.descend (fun _ => Multiplicative.ofAdd (1 : ℤ))
    (fun i _ => by simp [mul_comm _ (Multiplicative.ofAdd (1 : ℤ)), mul_assoc])
  refine ⟨q, fun z => ⟨T.gen T.root ^ z.toAdd, ?_⟩⟩
  rw [map_zpow, hq]
  apply Multiplicative.toAdd.injective
  simp

private theorem conj_eq {Q : Type*} [Group Q] (p : Q →* G)
    (hc : p.ker ≤ Subgroup.center Q) (a b x : Q) (hab : p a = p b) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  have h : b⁻¹ * a ∈ Subgroup.center Q := by
    apply hc
    rw [MonoidHom.mem_ker, map_mul, map_inv, hab, inv_mul_cancel]
  have he := Subgroup.mem_center_iff.mp h x
  have he' := congrArg (fun y => b * y * a⁻¹) he
  simpa [mul_assoc] using he'.symm

include T in
/-- Given a lift of the root, propagate it down the tree using fixed
lifts of the conjugators. All choices of lift induce the same conjugation. -/
theorem split (Q : Type u) [Group Q] (p : Q →* G) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center Q) : ∃ s : G →* Q, p.comp s = MonoidHom.id G := by
  classical
  let h (i : ι) := Function.surjInv hp (FreeGroup.lift T.gen (T.word i))
  let a (i : ι) := (measure T.level).wf.fix
    (C := fun _ => Q) (fun j recu => if hj : j = T.root then Function.surjInv hp (T.gen j)
      else h j * recu (T.par j) (T.earlier j hj) * (h j)⁻¹) i
  have step (i : ι) : a i = if i = T.root then Function.surjInv hp (T.gen i)
      else h i * a (T.par i) * (h i)⁻¹ := by
    unfold a
    rw [WellFounded.fix_eq]
    split <;> rename_i hroot <;> simp [hroot]
  have lift (i : ι) : p (a i) = T.gen i := by
    induction i using (measure T.level).wf.induction with
    | h i ih =>
      rw [step]
      split
      · exact Function.surjInv_eq hp _
      · rename_i hi
        have hh : p (h i) = FreeGroup.lift T.gen (T.word i) := Function.surjInv_eq hp _
        rw [map_mul, map_mul, map_inv, hh, ih (T.par i) (T.earlier i hi)]
        exact (T.relation i hi).symm
  have wordmap : p.comp (FreeGroup.lift a) = FreeGroup.lift T.gen := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, lift]
  have good (i : ι) (hi : i ≠ T.root) : a i =
      FreeGroup.lift a (T.word i) * a (T.par i) * (FreeGroup.lift a (T.word i))⁻¹ := by
    rw [step i, ite_eq_right hi]
    apply conj_eq p hc
    exact (Function.surjInv_eq hp _).trans (DFunLike.congr_fun wordmap (T.word i)).symm
  obtain ⟨s, hs⟩ := T.descend a good
  refine ⟨s, ?_⟩
  apply MonoidHom.eq_of_eqOn_dense
    (FreeGroup.lift_surjective_iff_closure_range_eq_top.mp T.onto)
  rintro _ ⟨i, rfl⟩
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hs, lift]

end TreePresentation

/-- Degree one, expressed in terms of additive equivariant homomorphisms
from the kernel, before the identification with covering space homology. -/
theorem tree_kernel_vanishing {P : Type u} [Group P] [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    (f : φ.ker →* Multiplicative (MonoidAlgebra ℤ G))
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (f z).toAdd = MonoidAlgebra.single (φ x) 1 * (f y).toAdd) :
    ∀ y, f y = 1 := by
  let _ := T.finite
  obtain ⟨q, hq⟩ := T.cyclic_quotient
  exact kernel_vanishing li φ hφ (kernel_le_commutator φ hφ m hm q hq) T.split f he

#print axioms tree_kernel_vanishing
end Ribbon

