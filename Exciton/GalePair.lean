module

public import Exciton.GaleSweep
public import Exciton.VortCommon

/-! Deleting two endpoint stars leaves at most one normalized direction to integrate. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

def awayPair (x y : Point N) := (univ.erase x).erase y

theorem star_sum (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    ∑ x : Point N, starG A x = 0 := by
  let p := ∑ x : Point N, starG A x
  have h₀ : grad A (fun _ : Point N => (1:ℝ)) = 0 := by
    apply wind_ext
    rintro (i|i) x <;> simp [grad,fd]
  have h : dot p p = 0 := by
    have hu := grad_dot A (fun _ => (1:ℝ)) p
    rw [h₀,dot_swap,map_zero] at hu
    simp only [one_mul] at hu
    change dot p (∑ x : Point N, starG A x) = 0
    rw [map_sum]
    exact (sum_congr rfl fun x _ => (dot_swap ..).trans (star_dot A x p)).trans hu.symm
  rw [dot_self,sq_eq_zero_iff,norm_eq_zero] at h
  exact h

theorem pair_complete (h : Patch A (awayPair x y) l₀) :
    ∃ b : List (Wind N), b.length ≤ 1 ∧ Patch A univ (l₀++b) := by
  obtain ⟨b,hh,hs⟩ := h.insert x
  have hi : univ.erase y ⊆ insert x (awayPair x y) := by
    intro z hz
    by_cases hx : z = x
    · exact mem_insert.mpr (Or.inl hx)
    exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hz).1,mem_erase.mpr ⟨hx,mem_univ _⟩⟩)
  have he := star_sum A N
  rw [← add_sum_erase _ _ (mem_univ y)] at he
  have he' := congrArg (cov (l₀++b)) he
  rw [map_add,map_sum,map_zero,sum_congr rfl (fun i hi' => hs.fix i (hi hi'))] at he'
  refine ⟨b,hh,hs.frame,fun i _ => ?_,fun M hm => hs.span _ (fun i _ => hm i (mem_univ _))⟩
  by_cases hy : i = y
  · subst i
    exact add_right_cancel (he'.trans he.symm)
  exact hs.fix _ (hi (mem_erase.mpr ⟨hy,mem_univ _⟩))

theorem patch_potential (h : Patch A X l₀) (hp : p ∈ l₀) : ∃ u, p = grad A u := by
  have hm := h.span (LinearMap.range (pinnedMap N A 1))
    (fun i _ => grad_in_pinned A zero_lt_one (fun x => if x=i then 1 else 0)) _ hp
  obtain ⟨t,rfl⟩ := hm
  exact ⟨_,pinnedMap_grad ..⟩

theorem pair_zero {d : Wind N →ₗ[ℝ] ℝ} (h : Patch A (awayPair x y) l₀)
    (hd : ∀ u, d (grad A u) = u x - u y) (hp : p ∈ l₀) : d p = 0 := by
  refine LinearMap.mem_ker.mp (h.span (LinearMap.ker d) ?_ _ hp)
  intro i hi
  have hh := mem_erase.mp hi
  apply LinearMap.mem_ker.mpr
  rw [starG,hd,ite_eq_right (mem_erase.mp hh.2).1.symm,ite_eq_right hh.1.symm,sub_zero]

end Exciton.Boreas.Vortex
