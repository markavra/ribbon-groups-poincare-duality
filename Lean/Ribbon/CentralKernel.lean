module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Conjugation-invariant quotients of a kernel

Use a splitting of a central extension in place of the five-term homology
sequence.  The splitting hypothesis is explicit.
-/

@[expose] public section

namespace Ribbon

universe u v

/-- In a central extension, the discrepancy between two lifts of the same
homomorphism is a homomorphism into the center, hence kills commutators. -/
private theorem lifts_agree {P Q G : Type u} [Group P] [Group Q] [Group G]
    (a b : P →* Q) (p : Q →* G) (hc : p.ker ≤ Subgroup.center Q)
    (he : ∀ x, p (a x) = p (b x)) {x : P} (hx : x ∈ commutator P) : a x = b x := by
  have hz (t : P) : a t * (b t)⁻¹ ∈ Subgroup.center Q := by
    apply hc
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  let d : P →* Subgroup.center Q :=
    { toFun := fun t => ⟨a t * (b t)⁻¹, hz t⟩
      map_one' := by apply Subtype.ext; change a 1 * (b 1)⁻¹ = 1; simp
      map_mul' := by
        intro t r
        apply Subtype.ext
        change a (t*r) * (b (t*r))⁻¹ = a t * (b t)⁻¹ * (a r * (b r)⁻¹)
        have h := Subgroup.mem_center_iff.mp (hz r) (b t)⁻¹
        rw [map_mul, map_mul, mul_inv_rev, mul_assoc (a t) (b t)⁻¹, h]
        simp only [mul_assoc] }
  have h := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker d hx)
  exact mul_inv_eq_one.mp (congrArg Subtype.val h)

/-- If central extensions of G split and the kernel lies in the commutator
subgroup of P, all conjugation-invariant characters of the kernel vanish. -/
theorem kernel_eq_one_of_split {P G : Type u} [Group P] [Group G]
    (φ : P →* G) (hφ : Function.Surjective φ) (hab : φ.ker ≤ commutator P)
    (split : ∀ (Q : Type u) [Group Q] (p : Q →* G), Function.Surjective p →
      p.ker ≤ Subgroup.center Q → ∃ s : G →* Q, p.comp s = MonoidHom.id G)
    {A : Type v} [CommGroup A] (f : φ.ker →* A)
    (hinv : ∀ (x : P) (y z : φ.ker), (z : P) = x * (y : P) * x⁻¹ → f z = f y) :
    ∀ y, f y = 1 := by
  let K := f.ker.map φ.ker.subtype
  have hle : K ≤ φ.ker := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hconj (x : P) (y : φ.ker) : x * (y : P) * x⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp y.property,
      mul_one, mul_inv_cancel]
  have : K.Normal := by
    constructor
    rintro _ ⟨y, hy, rfl⟩ x
    exact ⟨⟨_, hconj x y⟩, MonoidHom.mem_ker.mpr
      ((hinv x y _ rfl).trans (MonoidHom.mem_ker.mp hy)), rfl⟩
  let q := QuotientGroup.mk' K
  let p := QuotientGroup.lift K φ hle
  have hp : Function.Surjective p := QuotientGroup.lift_surjective_of_surjective K φ hφ hle
  have hc : p.ker ≤ Subgroup.center (P ⧸ K) := by
    intro r hr
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K r
    have hy : y ∈ φ.ker := hr
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K t
    let a : φ.ker := ⟨y, hy⟩
    let b : φ.ker := ⟨_, hconj x a⟩
    have hm : x * y * x⁻¹ * y⁻¹ ∈ K := by
      refine ⟨b * a⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
      rw [map_mul, map_inv, hinv x a b rfl, mul_inv_cancel]
    have hq : q (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hq
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hq)
  obtain ⟨s, hs⟩ := split (P ⧸ K) p hp hc
  have he (x : P) : p (q x) = p ((s.comp φ) x) := (DFunLike.congr_fun hs (φ x)).symm
  intro y
  have h := lifts_agree q (s.comp φ) p hc he (hab y.property)
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp y.property, map_one] at h
  have hm : (y : P) ∈ K := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨z, hz, heq⟩ := hm
  have hzy : z = y := Subtype.ext heq
  exact hzy ▸ MonoidHom.mem_ker.mp hz

#print axioms kernel_eq_one_of_split

end Ribbon
