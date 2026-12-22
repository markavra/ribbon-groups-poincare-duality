module

public import Ribbon.Crossed
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The kernel abelianization and a degree-one cocycle test

We work on the actual abelianization of the kernel. Equivariance is expressed
by the conjugation action of P with coefficients acted on via φ. We also
test the dual of the space of crossed homomorphisms modulo the principal
ones. The ends input on G, in explicit cocycle form, is still a hypothesis.
-/
@[expose] public section
namespace Ribbon
open MonoidAlgebra
universe u
variable {G P : Type u} [Group G] [Group P] {ι : Type}
local notation "R" => MonoidAlgebra ℤ G

/-- No arbitrary module, five-term sequence, or homological finiteness
hypothesis appears in this statement. Both abelianization and conjugation
are the actual mathlib constructions. -/
theorem tree_abelianization_dual [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    (f : Group.Abelianization φ.ker →* Multiplicative R)
    (he : ∀ (x : P) (a : Group.Abelianization φ.ker),
      (f (Group.Abelianization.map (MulAut.conjNormal x).toMonoidHom a)).toAdd =
      single (φ x) 1 * (f a).toAdd) : f = 1 := by
  have hv := tree_kernel_vanishing T li φ hφ m hm
    (f.comp Group.Abelianization.of) (by
      intro x y z hz
      have h : z = MulAut.conjNormal x y := Subtype.ext hz
      rw [h]
      exact he x (Group.Abelianization.of y))
  apply MonoidHom.ext
  intro a
  obtain ⟨y, rfl⟩ := Group.Abelianization.surjective_of _ a
  exact hv y

/-- The alternative supplied in the application by the one-ended case
(all derivations are principal) or the infinite cyclic case. -/
def EndsInput (G : Type u) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∨
  (∀ b : G → MonoidAlgebra ℤ G, Crossed (MonoidHom.id G) b →
    ∃ r : MonoidAlgebra ℤ G, ∀ g, b g = single g 1 * r - r)

/-- Right translations on crossed homomorphisms differ from identity by
principal cocycles. In the commutative case this is proved directly. -/
theorem crossed_difference [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    (hends : EndsInput G) (c : P → R) (hc : Crossed φ c) (g : G) :
    ∃ r : R, ∀ x, c x * single g 1 - c x = single (φ x) 1 * r - r := by
  obtain ⟨b, ⟨hb, hbc⟩, _⟩ := tree_cocycle_descends T li φ hφ m hm c hc
  rcases hends with comm | one
  · refine ⟨b g, fun x => ?_⟩
    have h := hb (φ x) g
    rw [comm (φ x) g, hb g (φ x), MonoidHom.id_apply, MonoidHom.id_apply, hbc] at h
    have move (a : R) : a * single g 1 = single g 1 * a := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb' => rw [add_mul, mul_add, ha, hb']
      | single y z => simp [comm y g]
    rw [move, sub_eq_sub_iff_add_eq_add, add_comm _ (b g), h, add_comm]
  · obtain ⟨r, hr⟩ := one b hb
    refine ⟨r * single g 1 - r, fun x => ?_⟩
    rw [← hbc x, hr, sub_mul, mul_sub, mul_assoc]
    abel

/-- For a right-equivariant functional on cocycle classes, represented here
by a function on cocycles that respects principal differences, the value
must be fixed by all translations and therefore zero. -/
theorem tree_cocycle_dual [Group.FG P] [Finite ι]
    (T : TreePresentation G ι) (li : IndicableLocally G)
    (φ : P →* G) (hφ : Function.Surjective φ)
    (m : P) (hm : Subgroup.normalClosure ({m} : Set P) = ⊤)
    (hends : EndsInput G)
    (F : (P → R) → R)
    (hequiv : ∀ (c : P → R), Crossed φ c → ∀ g : G,
      F (fun x => c x * single g 1) = single g⁻¹ 1 * F c)
    (hclass : ∀ (c c' : P → R), Crossed φ c → Crossed φ c' →
      (∃ r : R, ∀ x, c' x - c x = single (φ x) 1 * r - r) → F c' = F c)
    (c : P → R) (hc : Crossed φ c) : F c = 0 := by
  obtain ⟨q, hq⟩ := T.cyclic_quotient
  let _ : Infinite G := Infinite.of_surjective q hq
  apply zero_of_translation_invariant
  intro g
  have h' : Crossed φ (fun x => c x * single g⁻¹ 1) := by
    intro x y
    simp only [hc x y, add_mul, mul_assoc]
  have h := hclass c _ hc h' (crossed_difference T li φ hφ m hm hends c hc g⁻¹)
  rwa [hequiv c hc, inv_inv] at h

#print axioms tree_abelianization_dual
#print axioms tree_cocycle_dual
end Ribbon

