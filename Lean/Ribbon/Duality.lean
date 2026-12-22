module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Star.Basic

/-!
# Relative cochains and the two obstructions

Over an arbitrary ring with involution, consider the bottom of a reduced relative
chain complex in degrees 4,3,2. Use a projective presentation
E --e--> D --d--> ker q ⊆ P --q--> A --> 0.
Here d is the degree-three boundary with codomain restricted to its image.
The theorem at the end concerns actual linear maps and mathlib's derived Ext.
It is algebraic. It does not assume, define or prove any theorem about knots.
-/
open CategoryTheory CategoryTheory.Abelian

@[expose] public section

namespace Ribbon
universe u

variable {R P A D E : Type u} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- Degree-two relative cohomology vanishes, in terms of cochains. -/
def H2Zero (q : P →ₗ[R] A) (d : D →ₗ[R] LinearMap.ker q) : Prop :=
  ∀ g : P →ₗ[R] R, (∀ x, g (d x : P) = 0) → g = 0

/-- Every degree-three relative cocycle is a coboundary. -/
def H3Zero (q : P →ₗ[R] A) (d : D →ₗ[R] LinearMap.ker q) (e : E →ₗ[R] D) : Prop :=
  ∀ z : D →ₗ[R] R, (∀ y, z (e y) = 0) → ∃ g : P →ₗ[R] R, ∀ x, z x = g (d x : P)

/-- A rephrasing of the short exact sequence for Ext, with no
commutativity requirement on the coefficient ring. -/
theorem ext_one_iff_extension [Module.Projective R P]
    (q : P →ₗ[R] A) (hq : Function.Surjective q) :
    Subsingleton (Ext (ModuleCat.of R A) (ModuleCat.of R R) 1) ↔
    ∀ f : LinearMap.ker q →ₗ[R] R, ∃ g : P →ₗ[R] R, ∀ x : LinearMap.ker q, g x = f x := by
  let S := q.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hq
  have hP : Projective S.X₂ := by
    change Projective (ModuleCat.of R P)
    infer_instance
  refine (Ext.one_subsingleton_iff_of_projective (ModuleCat.of R R) S hS hP).trans ?_
  constructor
  · intro h f
    obtain ⟨a, ha⟩ := h (Ext.mk₀ (ModuleCat.ofHom f))
    rw [Ext.bilinearComp_apply_apply, ← Ext.mk₀_addEquiv₀_apply a, Ext.mk₀_comp_mk₀] at ha
    have he := (Ext.mk₀_bijective _ _).1 ha
    exact ⟨(Ext.addEquiv₀ a).hom, fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x⟩
  · intro h a
    obtain ⟨g, hg⟩ := h (Ext.addEquiv₀ a).hom
    refine ⟨Ext.mk₀ (ModuleCat.ofHom g), ?_⟩
    rw [Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀, ← Ext.mk₀_addEquiv₀_apply a]
    apply congrArg Ext.mk₀
    apply ModuleCat.hom_ext
    exact LinearMap.ext hg

theorem h2_iff (q : P →ₗ[R] A) (hq : Function.Surjective q)
    (d : D →ₗ[R] LinearMap.ker q) (hd : Function.Surjective d) :
    H2Zero q d ↔ Subsingleton (A →ₗ[R] R) := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 (fun f => ?_)
    have h0 := h (f.comp q) (fun x => by
      change f (q (d x)) = 0
      rw [show q (d x) = 0 from (d x).property, map_zero])
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := hq a
    exact DFunLike.congr_fun h0 x
  · intro h g hg
    have le : LinearMap.ker q ≤ LinearMap.ker g := by
      intro x hx
      obtain ⟨y, hy⟩ := hd ⟨x, hx⟩
      change g x = 0
      simpa only [hy] using hg y
    have hz : q.liftOfSurjective hq ⟨g, le⟩ = 0 := Subsingleton.elim _ _
    apply LinearMap.ext
    intro x
    simpa using DFunLike.congr_fun hz (q x)

theorem ext_of_h3 [Module.Projective R P] (q : P →ₗ[R] A) (hq : Function.Surjective q)
    (d : D →ₗ[R] LinearMap.ker q) (hd : Function.Surjective d)
    (e : E →ₗ[R] D) (de : ∀ y, d (e y) = 0)
    (h : H3Zero q d e) :
    Subsingleton (Ext (ModuleCat.of R A) (ModuleCat.of R R) 1) := by
  apply (ext_one_iff_extension q hq).mpr
  intro f
  obtain ⟨g, hg⟩ := h (f.comp d) (fun y => by simp [de])
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := hd x
  exact (hg y).symm

variable [StarRing R]

/-- Cochain representatives for a surjective connecting map from the
side-switched A to H³. Representatives need only be additive and
conjugate-linear modulo coboundaries. No vanishing on ker d is assumed. -/
structure Connecting (q : P →ₗ[R] A) (d : D →ₗ[R] LinearMap.ker q) (e : E →ₗ[R] D) where
  rep : A → (D →ₗ[R] R)
  cycle : ∀ a y, rep a (e y) = 0
  add : ∀ a b, ∃ g : P →ₗ[R] R, ∀ x, rep (a + b) x = rep a x + rep b x + g (d x : P)
  smul : ∀ (r : R) (a : A), ∃ g : P →ₗ[R] R, ∀ x,
    rep (r • a) x = rep a x * star r + g (d x : P)
  onto : ∀ z : D →ₗ[R] R, (∀ y, z (e y) = 0) →
    ∃ a : A, ∃ g : P →ₗ[R] R, ∀ x, z x = rep a x + g (d x : P)

/-- Evaluation at a relative cycle, followed by conjugation, is linear.
This is the step which avoids assuming the dual of H₂ of the boundary is zero. -/
def Connecting.evalCycle {q : P →ₗ[R] A} {d : D →ₗ[R] LinearMap.ker q} {e : E →ₗ[R] D}
    (c : Connecting q d e) (x : D) (hx : d x = 0) : A →ₗ[R] R where
  toFun a := star (c.rep a x)
  map_add' a b := by
    obtain ⟨g, hg⟩ := c.add a b
    simp [hg x, hx]
  map_smul' r a := by
    obtain ⟨g, hg⟩ := c.smul r a
    simp [hg x, hx, star_mul]

theorem h3_of_ext [Module.Projective R P] (q : P →ₗ[R] A) (hq : Function.Surjective q)
    (d : D →ₗ[R] LinearMap.ker q) (hd : Function.Surjective d)
    (e : E →ₗ[R] D) (c : Connecting q d e)
    (hdual : Subsingleton (A →ₗ[R] R))
    (hext : Subsingleton (Ext (ModuleCat.of R A) (ModuleCat.of R R) 1)) :
    H3Zero q d e := by
  intro z hz
  obtain ⟨a, g, hg⟩ := c.onto z hz
  have le : LinearMap.ker d ≤ LinearMap.ker z := by
    intro x hx
    change d x = 0 at hx
    have ev : c.evalCycle x hx = 0 := Subsingleton.elim _ _
    have ha : star (c.rep a x) = 0 := DFunLike.congr_fun ev a
    have ha' : c.rep a x = 0 := by simpa using congrArg star ha
    change z x = 0
    simp [hg x, hx, ha']
  obtain ⟨f, hf⟩ := (ext_one_iff_extension q hq).mp hext (d.liftOfSurjective hd ⟨z, le⟩)
  exact ⟨f, fun x => by simpa using (hf (d x)).symm⟩

/-- Algebraic vanishing criterion for the reduced relative complex. -/
theorem relative_criterion [Module.Projective R P] (q : P →ₗ[R] A) (hq : Function.Surjective q)
    (d : D →ₗ[R] LinearMap.ker q) (hd : Function.Surjective d)
    (e : E →ₗ[R] D) (de : ∀ y, d (e y) = 0) (c : Connecting q d e) :
    (H2Zero q d ∧ H3Zero q d e) ↔
    (Subsingleton (A →ₗ[R] R) ∧ Subsingleton (Ext (ModuleCat.of R A) (ModuleCat.of R R) 1)) := by
  constructor
  · exact fun h => ⟨(h2_iff q hq d hd).mp h.1, ext_of_h3 q hq d hd e de h.2⟩
  · exact fun h => ⟨(h2_iff q hq d hd).mpr h.1, h3_of_ext q hq d hd e c h.1 h.2⟩

#print axioms relative_criterion
end Ribbon
