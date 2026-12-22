module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Nat.Log

/-!
# The chain argument for asphericity

This file proves statements about linear maps over an arbitrary (possibly
noncommutative) ring. In the intended application these are three consecutive
maps in the integral chains of a universal cover. The geometric and
conservativity inputs are explicit hypotheses, not axioms.
-/

@[expose] public section

namespace Ribbon.Asphericity

universe u v

open LinearMap

variable {R : Type v} [Ring R]
variable {U V W D : Type u}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup D] [Module R D]

/-- Every cocycle with values in an arbitrary coefficient module is a
coboundary in the degree represented by V. -/
def CohomologyVanishes (a : U →ₗ[R] V) (b : V →ₗ[R] W) : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module R E] (f : V →ₗ[R] E),
    f.comp a = 0 → ∃ g : W →ₗ[R] E, g.comp b = f

/-- Exactness and a section of the next quotient map. This only uses
cohomology vanishing with coefficients in V / range a. -/
theorem split_of_cohomology (a : U →ₗ[R] V) (b : V →ₗ[R] W)
    (hab : b.comp a = 0) (hv : CohomologyVanishes a b) :
    LinearMap.range a = LinearMap.ker b ∧
    ∃ j : (W ⧸ LinearMap.range b) →ₗ[R] W,
      (LinearMap.range b).mkQ.comp j = LinearMap.id := by
  have hle : LinearMap.range a ≤ LinearMap.ker b := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hab x
  have ha : (LinearMap.range a).mkQ.comp a = 0 := by
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := hv _ (LinearMap.range a).mkQ ha
  have hs' (x : V) : s (b x) = (LinearMap.range a).mkQ x :=
    DFunLike.congr_fun hs x
  let i := (LinearMap.range a).liftQ b hle
  have hi (x : V) : i ((LinearMap.range a).mkQ x) = b x := rfl
  refine ⟨le_antisymm hle ?_, ?_⟩
  · intro x hx
    change b x = 0 at hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range a).mkQ x = 0
    rw [← hs', hx, map_zero]
  · let t : W →ₗ[R] W := LinearMap.id - i.comp s
    have ht : LinearMap.range b ≤ LinearMap.ker t := by
      rintro _ ⟨x, rfl⟩
      change b x - i (s (b x)) = 0
      rw [hs', hi, sub_self]
    refine ⟨(LinearMap.range b).liftQ t ht, ?_⟩
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (LinearMap.range b).mkQ_surjective z
    change (LinearMap.range b).mkQ (w - i (s w)) = (LinearMap.range b).mkQ w
    obtain ⟨y, hy⟩ := (LinearMap.range a).mkQ_surjective (s w)
    rw [← hy, hi, map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩

/-- A projective abelian group is separated for the filtration by powers of
any natural number p ≥ 2. No finite generation is needed. -/
theorem separated {P : Type u} [AddCommGroup P] [Module.Projective ℤ P]
    {p : ℕ} (hp : 2 ≤ p) (x : P) (hx : ∀ n : ℕ, ∃ y : P, x = p ^ n • y) :
    x = 0 := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := ℤ) (P := P)
  apply hs.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change s x i = 0
  by_contra h
  let m := (s x i).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr h
  have hd : p ^ m ∣ m := by
    obtain ⟨y, hy⟩ := hx m
    refine ⟨(s y i).natAbs, ?_⟩
    have hz : s x i = (p ^ m : ℕ) • (s y i) := by
      conv => lhs; rw [hy, map_nsmul]
      rfl
    rw [nsmul_eq_mul] at hz
    change (s x i).natAbs = _
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp m)).not_ge
    (Nat.le_of_dvd hm hd)

/-- Dividing a kernel element by p preserves the kernel when the target has
no p-torsion. Iterating this step gives integral injectivity. -/
theorem injective_of_reduction {P : Type u} [AddCommGroup P] [Module R P]
    [Module.Projective ℤ P] (d : P →ₗ[R] D)
    {p : ℕ} (hp : 2 ≤ p) (htors : ∀ y : D, p • y = 0 → y = 0)
    (hmod : ∀ x : P, d x = 0 → ∃ y : P, x = p • y) :
    Function.Injective d := by
  apply (injective_iff_map_eq_zero d).mpr
  intro x hx
  apply separated hp x
  intro n
  have aux : ∃ y : P, x = p ^ n • y ∧ d y = 0 := by
    induction n with
    | zero => exact ⟨x, by rw [pow_zero, one_smul], hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨z, hz⟩ := hmod y hdy
      refine ⟨z, ?_, htors (d z) ?_⟩
      · rw [hy, hz, pow_succ, mul_smul]
      · rwa [← map_nsmul, ← hz]
  exact ⟨aux.choose, aux.choose_spec.1⟩

/-- Four consecutive terms of a chain complex. The last hypothesis says
that every cycle modulo p on the *cover* is a boundary modulo p. In the
paper this is the point at which the conservativity theorem is needed.
The conclusion includes integral exactness in both middle degrees and the
projectivity of the shortened degree-two term. -/
theorem two_degrees [Module.Projective R W] [Module.Projective ℤ W]
    (a : U →ₗ[R] V) (b : V →ₗ[R] W) (c : W →ₗ[R] D)
    (hab : b.comp a = 0) (hbc : c.comp b = 0)
    (hv : CohomologyVanishes a b)
    {p : ℕ} (hp : 2 ≤ p) (htors : ∀ y : D, p • y = 0 → y = 0)
    (hmod : ∀ x : W, ∀ y : D, c x = p • y →
      ∃ z : W, x - p • z ∈ LinearMap.range b) :
    LinearMap.range a = LinearMap.ker b ∧
    Module.Projective R (W ⧸ LinearMap.range b) ∧
    LinearMap.range b = LinearMap.ker c := by
  obtain ⟨hex, j, hj⟩ := split_of_cohomology a b hab hv
  let q := (LinearMap.range b).mkQ
  have : Module.Projective ℤ (W ⧸ LinearMap.range b) :=
    Module.Projective.of_split (j.restrictScalars ℤ) (q.restrictScalars ℤ)
      (LinearMap.ext fun x => DFunLike.congr_fun hj x)
  have hle : LinearMap.range b ≤ LinearMap.ker c := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hbc x
  let d := (LinearMap.range b).liftQ c hle
  have hinj : Function.Injective d := by
    apply injective_of_reduction d hp htors
    intro v hv'
    obtain ⟨x, rfl⟩ := (LinearMap.range b).mkQ_surjective v
    change c x = 0 at hv'
    obtain ⟨z, hz⟩ := hmod x 0 (by rw [hv', smul_zero])
    refine ⟨q z, ?_⟩
    change q x = p • q z
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz
  refine ⟨hex, Module.Projective.of_split j q hj, le_antisymm hle ?_⟩
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply hinj
  rw [map_zero]
  exact hx

/-- Submodule killed by base change modulo the ideal generated by I.
For a group ring the intended I is the kernel of augmentation modulo p. -/
def relations (I : Set R) (M : Type u) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Submodule.span R {x | ∃ r ∈ I, ∃ y : M, x = r • y}

theorem relations_map (I : Set R) (f : V →ₗ[R] W) {x : V}
    (hx : x ∈ relations I V) : f x ∈ relations I W := by
  suffices relations I V ≤ (relations I W).comap f from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨r, hr, y, rfl⟩
  change f (r • y) ∈ relations I W
  exact Submodule.subset_span ⟨r, hr, f y, map_smul f r y⟩

/-- The precise reflection assumption needed for two fixed modules.
For free W and D over an integral group ring this is the special case
of conservativity applied to maps W → D × W, reduced modulo p.
No unproved assertion about locally indicable groups is built in. -/
def ReflectsReduction (I : Set R) (p : ℕ)
    (W D : Type u) [AddCommGroup W] [Module R W] [AddCommGroup D] [Module R D] :
    Prop :=
  ∀ f : W →ₗ[R] D × W,
    (∀ x, f x ∈ relations I (D × W) → x ∈ relations I W) →
    ∀ x y, f x = p • y → ∃ z, x = p • z

/-- A stabilization argument takes exactness over the trivial coefficients
to exactness over the cover modulo p. We apply reflection only to a map on
the original chains: no reflection for arbitrary projectives is assumed. -/
theorem exact_mod_of_base (b : V →ₗ[R] W) (c : W →ₗ[R] D)
    (hbc : c.comp b = 0)
    (j : (W ⧸ LinearMap.range b) →ₗ[R] W)
    (hj : (LinearMap.range b).mkQ.comp j = LinearMap.id)
    {I : Set R} {p : ℕ}
    (hreflect : ReflectsReduction I p W D)
    (hbase : ∀ x : W, c x ∈ relations I D →
      ∃ v : V, x - b v ∈ relations I W) :
    ∀ x : W, ∀ y : D, c x = p • y → ∃ z : W, x - p • z ∈ LinearMap.range b := by
  let q := (LinearMap.range b).mkQ
  have hqj (a : W ⧸ LinearMap.range b) : q (j a) = a :=
    DFunLike.congr_fun hj a
  have hqb (a : V) : q (b a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  let t : W →ₗ[R] W := LinearMap.id - j.comp q
  let f := c.prod t
  have hf : ∀ x, f x ∈ relations I (D × W) → x ∈ relations I W := by
    intro x hx
    have hcx : c x ∈ relations I D :=
      relations_map I (LinearMap.fst R D W) hx
    have htx : t x ∈ relations I W :=
      relations_map I (LinearMap.snd R D W) hx
    obtain ⟨v, hv⟩ := hbase x hcx
    have hz := relations_map I (j.comp q) hv
    rw [LinearMap.comp_apply, map_sub, hqb, sub_zero] at hz
    have hsum := (relations I W).add_mem htx hz
    change x - j (q x) + j (q x) ∈ relations I W at hsum
    rwa [sub_add_cancel] at hsum
  intro x y hxy
  have hmem : x - j (q x) ∈ LinearMap.range b := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change q (x - j (q x)) = 0
    rw [map_sub, hqj, sub_self]
  have hcx : c (j (q x)) = c x := by
    obtain ⟨v, hv⟩ := hmem
    have h : c (b v) = 0 := DFunLike.congr_fun hbc v
    rw [hv, map_sub] at h
    exact (sub_eq_zero.mp h).symm
  have hfx : f (j (q x)) = p • (y, (0 : W)) := by
    apply Prod.ext
    · change c (j (q x)) = p • y
      rw [hcx, hxy]
    · change j (q x) - j (q (j (q x))) = p • (0 : W)
      rw [hqj, sub_self, smul_zero]
  obtain ⟨z, hz⟩ := hreflect f hf (j (q x)) (y, 0) hfx
  exact ⟨z, hz ▸ hmem⟩

/-- Integral homology vanishes in the two middle degrees under the listed
cohomology, base-homology, reflection and torsion hypotheses. -/
theorem chain_criterion [Module.Projective R W] [Module.Projective ℤ W]
    (a : U →ₗ[R] V) (b : V →ₗ[R] W) (c : W →ₗ[R] D)
    (hab : b.comp a = 0) (hbc : c.comp b = 0)
    (hv : CohomologyVanishes a b)
    {I : Set R} {p : ℕ} (hp : 2 ≤ p)
    (htors : ∀ y : D, p • y = 0 → y = 0)
    (hreflect : ReflectsReduction I p W D)
    (hbase : ∀ x : W, c x ∈ relations I D →
      ∃ v : V, x - b v ∈ relations I W) :
    LinearMap.range a = LinearMap.ker b ∧
    Module.Projective R (W ⧸ LinearMap.range b) ∧
    LinearMap.range b = LinearMap.ker c := by
  obtain ⟨_, j, hj⟩ := split_of_cohomology a b hab hv
  exact two_degrees a b c hab hbc hv hp htors
    (exact_mod_of_base b c hbc j hj hreflect hbase)

/-- Nonnegative chain complexes written with d n : C (n+1) → C n.
This gives precisely vanishing of homology in degrees 2 and above.
Vanishing of cohomology with arbitrary coefficients in degrees 3 and
above must be supplied separately, as must the reflection hypothesis. -/
theorem acyclic_from_degree_two
    (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [Module.Projective R (C 2)] [Module.Projective ℤ (C 2)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n)
    (dsq : ∀ n, (d n).comp (d (n + 1)) = 0)
    (hv : ∀ n, CohomologyVanishes (d (n + 3)) (d (n + 2)))
    {I : Set R} {p : ℕ} (hp : 2 ≤ p)
    (htors : ∀ y : C 1, p • y = 0 → y = 0)
    (hreflect : ReflectsReduction I p (C 2) (C 1))
    (hbase : ∀ x : C 2, d 1 x ∈ relations I (C 1) →
      ∃ v : C 3, x - d 2 v ∈ relations I (C 2)) :
    ∀ n : ℕ, LinearMap.range (d (n + 2)) = LinearMap.ker (d (n + 1)) := by
  intro n
  cases n with
  | zero =>
    exact (chain_criterion (d 3) (d 2) (d 1) (dsq 2) (dsq 1) (hv 0)
      hp htors hreflect hbase).2.2
  | succ n =>
    exact (split_of_cohomology (d (n + 3)) (d (n + 2)) (dsq (n + 2)) (hv n)).1

/-- Low relative degrees before duality. Given exactness at V and a
surjection onto W, construct a partial contraction. Both identities survive
any additive change of coefficients. -/
theorem contract_low_degrees [Module.Projective R V] [Module.Projective R W]
    (a : U →ₗ[R] V) (b : V →ₗ[R] W)
    (hex : LinearMap.range a = LinearMap.ker b) (honto : Function.Surjective b) :
    ∃ (s : W →ₗ[R] V) (t : V →ₗ[R] U),
      b.comp s = LinearMap.id ∧ a.comp t + s.comp b = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property b LinearMap.id honto
  let e : V →ₗ[R] V := LinearMap.id - s.comp b
  have he (x : V) : e x ∈ LinearMap.range a := by
    rw [hex]
    change b (x - s (b x)) = 0
    have hx : b (s (b x)) = b x := DFunLike.congr_fun hs (b x)
    rw [map_sub, hx, sub_self]
  let f := e.codRestrict (LinearMap.range a) he
  obtain ⟨t, ht⟩ := Module.projective_lifting_property a.rangeRestrict f
    (by rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩)
  refine ⟨s, t, hs, ?_⟩
  apply LinearMap.ext
  intro x
  have h : a (t x) = x - s (b x) :=
    congrArg Subtype.val (DFunLike.congr_fun ht x)
  change a (t x) + s (b x) = x
  rw [h, sub_add_cancel]

/-- A low-degree contraction implies exactness, including after applying
any additive functor to its two identities. -/
theorem exact_of_contraction (a : U →ₗ[R] V) (b : V →ₗ[R] W)
    (s : W →ₗ[R] V) (t : V →ₗ[R] U)
    (hab : b.comp a = 0)
    (hs : b.comp s = LinearMap.id) (ht : a.comp t + s.comp b = LinearMap.id) :
    LinearMap.range a = LinearMap.ker b ∧ Function.Surjective b := by
  refine ⟨le_antisymm ?_ ?_, fun w => ⟨s w, DFunLike.congr_fun hs w⟩⟩
  · rintro _ ⟨u, rfl⟩
    exact DFunLike.congr_fun hab u
  · intro v hv
    change b v = 0 at hv
    have h : a (t v) + s (b v) = v := DFunLike.congr_fun ht v
    rw [hv, map_zero, add_zero] at h
    exact ⟨t v, h⟩

end Ribbon.Asphericity
