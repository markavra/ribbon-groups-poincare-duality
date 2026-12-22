module

public import Ribbon.Asphericity
public import Ribbon.SplitInjection

/-!
# An integral chain criterion for disc exteriors

The hypothesis in degree two is a splitting over the ordinary chains. In the
geometric application it comes from H₂(W; ℤ) = 0 and freeness of H₁(W; ℤ).
There is no appeal to a mod-p comparison theorem in this result.
-/
@[expose] public section

namespace Ribbon.Asphericity
universe u v
variable {G : Type u} [Group G]
local notation "R" => MonoidAlgebra ℤ G

noncomputable abbrev reduced (G : Type u) [Group G] (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] :=
  RingHom.ker (augmentation G) • (⊤ : Submodule (MonoidAlgebra ℤ G) M)

/-- An ordinary injective boundary with projective cokernel has a left
inverse. For a disc system the cokernel is an extension of the ordinary
degree-zero boundaries by the free group H₁, hence is free abelian. -/
theorem ordinary_split {X Y Z : Type v} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module.Projective ℤ Z] (f : X →ₗ[ℤ] Y) (g : Y →ₗ[ℤ] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    ∃ r : Y →+ X, ∀ x, r (f x) = x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let proj : Y →ₗ[ℤ] Y := LinearMap.id - s.comp g
  have hr (y : Y) : proj y ∈ LinearMap.range f := by
    rw [hex]
    change g (y - s (g y)) = 0
    have hy : g (s (g y)) = g y := DFunLike.congr_fun hs (g y)
    rw [map_sub, hy, sub_self]
  let e := LinearEquiv.ofInjective f hf
  let r := e.symm.toLinearMap.comp (proj.codRestrict _ hr)
  refine ⟨r.toAddMonoidHom, fun x => ?_⟩
  apply e.injective
  change e (e.symm _) = e x
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change f x - s (g (f x)) = f x
  have hz : g (f x) = 0 :=
    LinearMap.mem_ker.mp (hex ▸ (show f x ∈ LinearMap.range f from ⟨x,rfl⟩))
  rw [hz, map_zero, sub_zero]

/-- A partially contracted integral complex is exact from degree two up
after application of integral conservativity to its shortened boundary. -/
theorem integral_acyclic (li : IndicableLocally G)
    (C : ℕ → Type v) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [Module.Projective R (C 2)] [Module.Projective R (C 1)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n)
    (dsq : ∀ n, (d n).comp (d (n + 1)) = 0)
    (hv : ∀ n, CohomologyVanishes (d (n + 3)) (d (n + 2)))
    (s : (C 1 ⧸ reduced G (C 1)) →+
      ((C 2 ⧸ LinearMap.range (d 2)) ⧸ reduced G (C 2 ⧸ LinearMap.range (d 2))))
    (hs : ∀ x : C 2, s ((reduced G (C 1)).mkQ (d 1 x)) =
      (reduced G (C 2 ⧸ LinearMap.range (d 2))).mkQ ((LinearMap.range (d 2)).mkQ x)) :
    ∀ n : ℕ, LinearMap.range (d (n + 2)) = LinearMap.ker (d (n + 1)) := by
  intro n
  cases n with
  | succ n =>
    exact (split_of_cohomology (d (n + 3)) (d (n + 2)) (dsq (n + 2)) (hv n)).1
  | zero =>
    obtain ⟨_, j, hj⟩ := split_of_cohomology (d 3) (d 2) (dsq 2) (hv 0)
    have hle : LinearMap.range (d 2) ≤ LinearMap.ker (d 1) := by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun (dsq 1) x
    let q := (LinearMap.range (d 2)).mkQ
    let bd := (LinearMap.range (d 2)).liftQ (d 1) hle
    let _ : Module.Projective R (C 2 ⧸ LinearMap.range (d 2)) :=
      Module.Projective.of_split j q hj
    have inj : Function.Injective bd := by
      apply injective_of_additive_split_coinvariants li bd s
      intro z
      obtain ⟨x, rfl⟩ := (LinearMap.range (d 2)).mkQ_surjective z
      exact hs x
    refine le_antisymm hle ?_
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply inj
    rw [map_zero]
    exact hx

#print axioms integral_acyclic
end Ribbon.Asphericity
