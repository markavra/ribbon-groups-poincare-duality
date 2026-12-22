module

public import Ribbon.KernelModule
public import Ribbon.NormalKernel
public import Ribbon.Indicable
public import Ribbon.CentralKernel

/-!
# Equivariant homomorphisms out of a group kernel

The action on an equivariant image becomes trivial on coinvariants.
The central-extension argument therefore annihilates the image there.
We subsequently apply the integral conservativity result to the span of
the original image. No exact sequence of group homology is assumed.
-/

@[expose] public section

namespace Ribbon

universe u v

/-- A conjugation-equivariant image of the kernel has zero coinvariants
whenever every central extension of G splits and the kernel lies in the
commutator subgroup. No finiteness conditions are needed for this step. -/
theorem kernel_span_coinvariants {P G : Type u} [Group P] [Group G]
    (φ : P →* G) (hφ : Function.Surjective φ) (hab : φ.ker ≤ commutator P)
    (split : ∀ (Q : Type u) [Group Q] (p : Q →* G), Function.Surjective p →
      p.ker ≤ Subgroup.center Q → ∃ s : G →* Q, p.comp s = MonoidHom.id G)
    {A : Type v} [AddCommGroup A] [Module (MonoidAlgebra ℤ G) A]
    (f : φ.ker →* Multiplicative A)
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (f z).toAdd = MonoidAlgebra.single (φ x) (1 : ℤ) • (f y).toAdd) :
    let V := Submodule.span (MonoidAlgebra ℤ G) (Set.range fun y : φ.ker => (f y).toAdd)
    Subsingleton (V ⧸ (RingHom.ker (augmentation G) •
      (⊤ : Submodule (MonoidAlgebra ℤ G) V))) := by
  intro V
  let I := RingHom.ker (augmentation G)
  let J := I • (⊤ : Submodule (MonoidAlgebra ℤ G) V)
  let w (y : φ.ker) : V := ⟨(f y).toAdd, Submodule.subset_span (Set.mem_range_self y)⟩
  have wone : w 1 = 0 := by
    apply Subtype.ext
    change (f 1).toAdd = 0
    rw [map_one]
    rfl
  have wmul (x y : φ.ker) : w (x * y) = w x + w y := by
    apply Subtype.ext
    change (f (x * y)).toAdd = (f x).toAdd + (f y).toAdd
    rw [map_mul]
    rfl
  let f' : φ.ker →* Multiplicative (V ⧸ J) :=
    { toFun := fun y => Multiplicative.ofAdd (J.mkQ (w y))
      map_one' := by rw [wone, map_zero]; rfl
      map_mul' := fun x y => by rw [wmul, map_add]; rfl }
  have hinv (x : P) (y z : φ.ker) (hz : (z : P) = x * (y : P) * x⁻¹) :
      f' z = f' y := by
    have hw : w z = MonoidAlgebra.single (φ x) (1 : ℤ) • w y :=
      Subtype.ext (he x y z hz)
    have hm : MonoidAlgebra.single (φ x) (1 : ℤ) - 1 ∈ I := by
      simp [I]
    suffices J.mkQ (w z) = J.mkQ (w y) from congrArg Multiplicative.ofAdd this
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [hw]
    simpa only [sub_smul, one_smul] using
      (Submodule.smul_mem_smul hm (show w y ∈ (⊤ : Submodule (MonoidAlgebra ℤ G) V)
        from Submodule.mem_top))
  have hzero := kernel_eq_one_of_split φ hφ hab split f' hinv
  have hv : V ≤ I • V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    have hq : J.mkQ (w y) = 0 := congrArg Multiplicative.toAdd (hzero y)
    exact (Submodule.mem_smul_top_iff I V (w y)).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hq)
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro x _
  exact (Submodule.mem_smul_top_iff I V x).mpr (hv x.property)

/-- For a finitely generated source and finitely presented locally indicable
target, an equivariant homomorphism from the kernel into the additive group
of ℤ[G] vanishes under the indicated group-theoretic hypotheses. -/
theorem kernel_vanishing {P G : Type u} [Group P] [Group G]
    [Group.FG P] [Group.IsFinitelyPresented G]
    (li : IndicableLocally G) (φ : P →* G) (hφ : Function.Surjective φ)
    (hab : φ.ker ≤ commutator P)
    (split : ∀ (Q : Type u) [Group Q] (p : Q →* G), Function.Surjective p →
      p.ker ≤ Subgroup.center Q → ∃ s : G →* Q, p.comp s = MonoidHom.id G)
    (f : φ.ker →* Multiplicative (MonoidAlgebra ℤ G))
    (he : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ →
      (f z).toAdd = MonoidAlgebra.single (φ x) 1 * (f y).toAdd) : ∀ y, f y = 1 := by
  let V := Submodule.span (MonoidAlgebra ℤ G) (Set.range fun y : φ.ker => (f y).toAdd)
  have : Module.Finite (MonoidAlgebra ℤ G) V :=
    kernel_span_finite φ (normalGen_kernel φ hφ) f he
  have hc := kernel_span_coinvariants φ hφ hab split f he
  have hd := dual_vanishes_of_indicable (A := V) li hc
  have hsub : V.subtype = 0 := hd.elim _ _
  intro y
  let v : V := ⟨(f y).toAdd, Submodule.subset_span (Set.mem_range_self y)⟩
  exact Multiplicative.toAdd.injective (DFunLike.congr_fun hsub v)

#print axioms kernel_vanishing

end Ribbon
