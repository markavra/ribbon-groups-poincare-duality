module

public import Ribbon.Indicable

/-!
# Conservativity for projectives over the integral group ring

An augmented left inverse to a map from a projective module can be lifted
when the target is projective. For the injectivity test only the lifted map
and its congruence modulo the augmentation ideal are needed.
-/

@[expose] public section

namespace Ribbon

universe u v w
variable {G : Type u} [Group G]

local notation "R" => MonoidAlgebra ℤ G
local notation "I" => RingHom.ker (augmentation G)

/-- Coefficient inversion changes a left system into a right system. -/
noncomputable def reverseCoeffs (G : Type u) [Group G] :
    MonoidAlgebra ℤ G ≃+ MonoidAlgebra ℤ G :=
  MonoidAlgebra.mapDomainAddEquiv ℤ (Equiv.inv G)

@[simp] theorem reverseCoeffs_single (g : G) (n : ℤ) :
    reverseCoeffs G (MonoidAlgebra.single g n) = MonoidAlgebra.single g⁻¹ n :=
  MonoidAlgebra.mapDomainAddEquiv_single (Equiv.inv G) n g

@[simp] theorem augmentation_reverseCoeffs (a : R) :
    augmentation G (reverseCoeffs G a) = augmentation G a := by
  rw [← MonoidAlgebra.sum_coeff_single a]
  simp only [Finsupp.sum, map_sum, reverseCoeffs_single, augmentation_single]

theorem reverseCoeffs_mul (a b : R) :
    reverseCoeffs G (a * b) = reverseCoeffs G b * reverseCoeffs G a := by
  rw [← MonoidAlgebra.sum_coeff_single a, ← MonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, reverseCoeffs_single, mul_inv_rev]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg _ (mul_comm _ _)

/-- Finite supports need not be given an order. -/
theorem left_fixed_zero (li : IndicableLocally G) {S : Type v} [Fintype S]
    (c : S → S → R) (v : S → R)
    (hc : ∀ i j, c i j ∈ I)
    (hv : ∀ j, ∑ i, v i * c i j = v j) : ∀ i, v i = 0 := by
  let e := (Fintype.equivFin S).symm
  let T := fun i j => reverseCoeffs G (c (e j) (e i))
  let x := fun i => reverseCoeffs G (v (e i))
  have hT : ∀ i j, T i j ∈ I := by
    intro i j
    simpa only [T, RingHom.mem_ker, augmentation_reverseCoeffs] using hc (e j) (e i)
  have hx : ∀ i, ∑ j, T i j * x j = x i := by
    intro i
    have h := (e.sum_comp (fun j => v j * c j (e i))).trans (hv (e i))
    simpa only [T, x, map_sum, reverseCoeffs_mul] using congrArg (reverseCoeffs G) h
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  apply (reverseCoeffs G).injective
  rw [map_zero]
  exact matrixConservative_of_indicable li _ T hT x hx j

variable {P : Type v} {Q : Type w} [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
  [AddCommGroup Q] [Module (MonoidAlgebra ℤ G) Q]

/-- For a projective source P, if the endomorphism 1−rf takes its values in
IP, the map f is injective. This does not require a finite basis of P. -/
theorem injective_of_split_augmentation_projective (li : IndicableLocally G)
    [Module.Projective R P] (f : P →ₗ[R] Q) (r : Q →ₗ[R] P)
    (hs : ∀ x, x - r (f x) ∈ I • (⊤ : Submodule R P)) : Function.Injective f := by
  classical
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨s, hleft⟩ := Module.Projective.out (P := P) («R» := R)
  let T : P →ₗ[R] P := LinearMap.id - r.comp f
  have hTx : T x = x := by
    change x - r (f x) = x
    rw [hx, map_zero, sub_zero]
  let U := (s x).support
  let ℓ (j : P) : P →ₗ[R] R := (Finsupp.lapply j).comp s
  have expand : (∑ i : U, s x i • (i : P)) = x := by
    rw [Finset.sum_coe_sort U (fun i => s x i • i)]
    exact hleft x
  let c (i j : U) := ℓ j (T i)
  have hc : ∀ i j, c i j ∈ I := by
    intro i j
    have hm : T i ∈ I • (⊤ : Submodule R P) := hs i
    change ℓ j (T i) ∈ I
    exact Submodule.smul_induction_on hm
      (fun a ha y _ => by rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha)
      (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz)
  have hv (j : U) : ∑ i : U, s x i * c i j = s x j := by
    have h := congrArg (ℓ j) ((congrArg T expand).trans hTx)
    change ∑ i : U, s x i * c i j = ℓ j x
    simpa only [map_sum, map_smul, smul_eq_mul, c] using h
  have hz := left_fixed_zero li c (fun i : U => s x i) hc hv
  apply hleft.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change s x i = 0
  by_cases hi : i ∈ U
  · exact hz ⟨i, hi⟩
  · exact Finsupp.notMem_support_iff.mp hi

theorem injective_of_split_augmentation (li : IndicableLocally G)
    [Module.Free R P] (f : P →ₗ[R] Q) (r : Q →ₗ[R] P)
    (hs : ∀ x, x - r (f x) ∈ I • (⊤ : Submodule R P)) : Function.Injective f :=
  injective_of_split_augmentation_projective li f r hs

/-- This version starts with a left inverse on the *quotients* P/IP and
Q/IQ. Projectivity of Q supplies a lift. It is not necessary for the original
map to be split before reduction. -/
theorem injective_of_split_coinvariants (li : IndicableLocally G)
    [Module.Projective R P] [Module.Projective R Q] (f : P →ₗ[R] Q)
    (s : (Q ⧸ (I • (⊤ : Submodule R Q))) →ₗ[R] (P ⧸ (I • (⊤ : Submodule R P))))
    (hs : ∀ x : P, s ((I • (⊤ : Submodule R Q)).mkQ (f x)) =
      (I • (⊤ : Submodule R P)).mkQ x) : Function.Injective f := by
  let p := (I • (⊤ : Submodule R P)).mkQ
  let q := (I • (⊤ : Submodule R Q)).mkQ
  obtain ⟨r, hr⟩ := Module.projective_lifting_property p (s.comp q)
    (Submodule.mkQ_surjective _)
  apply injective_of_split_augmentation_projective li f r
  intro x
  have he : p (r (f x)) = s (q (f x)) := DFunLike.congr_fun hr (f x)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change p (x - r (f x)) = 0
  rw [map_sub, he, show s (q (f x)) = p x from hs x, sub_self]

/-- On coinvariants, the action of any group-ring element is multiplication
by its augmentation. -/
theorem smul_coinvariants (a : R) (x : P ⧸ (I • (⊤ : Submodule R P))) :
    a • x = augmentation G a • x := by
  obtain ⟨y, rfl⟩ := (I • (⊤ : Submodule R P)).mkQ_surjective x
  rw [← Int.cast_smul_eq_zsmul R, ← sub_eq_zero, ← sub_smul, ← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  simp only [RingHom.mem_ker, map_sub, map_intCast, Int.cast_id, sub_self]

/-- A splitting as a map of *abelian groups* already suffices. -/
theorem injective_of_additive_split_coinvariants (li : IndicableLocally G)
    [Module.Projective R P] [Module.Projective R Q] (f : P →ₗ[R] Q)
    (s : (Q ⧸ (I • (⊤ : Submodule R Q))) →+ (P ⧸ (I • (⊤ : Submodule R P))))
    (hs : ∀ x : P, s ((I • (⊤ : Submodule R Q)).mkQ (f x)) =
      (I • (⊤ : Submodule R P)).mkQ x) : Function.Injective f := by
  refine injective_of_split_coinvariants li f
    { toAddHom := s.toAddHom
      map_smul' := ?_ } hs
  intro a x
  change s (a • x) = a • s x
  rw [smul_coinvariants, smul_coinvariants, map_zsmul]

#print axioms injective_of_additive_split_coinvariants

end Ribbon
