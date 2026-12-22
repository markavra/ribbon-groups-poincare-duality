module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Ring

/-!
# Refining a projected system of equations on a finite support

Tests are functions on the group that are constant on left cosets of H.
A solution of the projected system is only required to pass those tests.
The conclusion of Good also allows tests constant just on the support.
-/
@[expose] public section

namespace Ribbon.Descent
open Finset
universe u
variable {G : Type u} [Group G] {n : ℕ}

def Invariant (H : Subgroup G) (f : G → ℤ) : Prop :=
  ∀ x y : G, x⁻¹ * y ∈ H → f x = f y

def OnSupport (S : Finset G) (H : Subgroup G) (f : G → ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ H → f x = f y

variable (S U : Finset G) (T : Fin n → Fin n → G → ℤ)

def System (H : Subgroup G) (w : Fin n → G → ℤ) : Prop :=
  ∀ i : Fin n, ∀ f : G → ℤ, Invariant H f →
    ∑ j, ∑ g ∈ U, ∑ x ∈ S, T i j g * (w j x * f (g*x)) = ∑ x ∈ S, w i x * f x

def Good (H : Subgroup G) : Prop :=
  ∀ w, System S U T H w → ∀ i : Fin n, ∀ f, OnSupport S H f → ∑ x ∈ S, w i x * f x = 0

theorem good_top (hT : ∀ i j, ∑ g ∈ U, T i j g = 0) : Good S U T ⊤ := by
  intro w hw i f hf
  have htotal : ∑ x ∈ S, w i x = 0 := by
    have h := hw i (fun _ => 1) (fun _ _ _ => rfl)
    simpa only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hT, zero_mul, Finset.sum_const_zero]
      using h.symm
  by_cases hs : S.Nonempty
  · obtain ⟨y, hy⟩ := hs
    calc
      _ = ∑ x ∈ S, w i x * f y := sum_congr rfl (fun x hx => by rw [hf x hx y hy (by simp)])
      _ = 0 := by rw [← Finset.sum_mul, htotal, zero_mul]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem good_restrict {L H : Subgroup G} (h : Good S U T H) (hl : L ≤ H)
    (same : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ H → x⁻¹ * y ∈ L) : Good S U T L := by
  intro w hw i f hf
  exact h w (fun j a ha => hw j a fun x y hxy => ha x y (hl hxy)) i f
    (fun x hx y hy hxy => hf x hx y hy (same x hx y hy hxy))

/-- Moving a power of a height function across a translation changes only
lower moments. The proof uses no division and works entirely over ℤ. -/
theorem shift_sum (H : Subgroup G) (w t s : G → ℤ) (m : ℕ)
    (low : ∀ k < m, ∀ b, OnSupport S H b → ∑ x ∈ S, w x * t x ^ k * b x = 0)
    (hs : OnSupport S H (fun x => s x - t x)) (p k : ℕ) (hk : p + k ≤ m)
    (b : G → ℤ) (hb : OnSupport S H b) :
    ∑ x ∈ S, w x * t x ^ k * s x ^ p * b x =
    ∑ x ∈ S, w x * t x ^ (p + k) * b x := by
  induction p generalizing k b with
  | zero => simp
  | succ p ih =>
    let c : G → ℤ := fun x => (s x - t x) * b x
    have hc : OnSupport S H c := fun x hx y hy hxy =>
      congrArg₂ (· * ·) (hs x hx y hy hxy) (hb x hx y hy hxy)
    calc
      _ = ∑ x ∈ S, (w x * t x ^ (k+1) * s x ^ p * b x +
                     w x * t x ^ k * s x ^ p * c x) := by
          apply sum_congr rfl
          intro x _
          dsimp [c]
          ring
      _ = _ := by
          rw [sum_add_distrib, ih (k+1) (by omega) b hb, ih k (by omega) c hc,
            low (p+k) (by omega) c hc, add_zero, show p+(k+1)=p.succ+k by omega]

theorem moments {L K : Subgroup G} (h : Good S U T L) (hkl : K ≤ L)
    (t : G → ℤ) (shift : ∀ x y g : G, x⁻¹*y ∈ L → t (g*x)-t x = t (g*y)-t y)
    (fine : ∀ x y : G, x⁻¹*y ∈ K ↔ x⁻¹*y ∈ L ∧ t x=t y)
    (w : Fin n → G → ℤ) (hw : System S U T K w) :
    ∀ m : ℕ, ∀ i : Fin n, ∀ b, OnSupport S L b → ∑ x ∈ S, w i x * t x ^ m * b x = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    apply h (fun i x => w i x * t x ^ m)
    intro i f hf
    have hf' : Invariant K (fun x => t x ^ m * f x) := by
      intro x y hxy
      dsimp only
      rw [((fine x y).mp hxy).2, hf x y (hkl hxy)]
    have base := hw i _ hf'
    simp only [← mul_assoc] at base ⊢
    refine Eq.trans ?_ base
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro g _
    have hb : OnSupport S L (fun x => f (g*x)) := by
      intro x _ y _ hxy
      apply hf
      simpa [mul_assoc] using hxy
    have hh := shift_sum S L (w j) t (fun x => t (g*x)) m (fun k hk => ih k hk j)
      (fun x _ y _ hxy => shift x y g hxy) m 0 (by omega) _ hb
    simpa only [pow_zero, mul_one, Nat.add_zero, Finset.mul_sum, ← mul_assoc]
      using congrArg (fun z : ℤ => T i j g * z) hh.symm

end Ribbon.Descent
