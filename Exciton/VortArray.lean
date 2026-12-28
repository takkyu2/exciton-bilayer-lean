module

public import Exciton.VortTestable

/-! Indexing the full assignment by points instead of an auxiliary enumeration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}

variable (d : Palette N U D R)


def Palette.factor (u : Point N → U) := ∏ x, d.weight (u x)

def Palette.array (u : Point N → U) := ∑ x, d.raw x (u x)

def Palette.value (f : Raw N → ℝ) (u : Point N → U) := d.factor u * f (d.array u)

theorem Palette.all (h : testable B D R f) (hs : Summable (d.value f)) :
    0 ≤ ∑' u, d.value f u := by
  let I := (univ : Finset (Point N)).toList
  have hi : I.Nodup := nodup_toList _
  let e := Equiv.ofBijective I.get ⟨List.nodup_iff_injective_get.mp hi,
    fun x => List.mem_iff_get.mp (mem_toList.mpr (mem_univ x))⟩
  let g := e.arrowCongr (Equiv.refl U)
  have he : d.value f ∘ g = d.score I f := by
    funext a
    change d.factor (g a) * f (d.array (g a)) = _
    rw [Palette.factor,Palette.array,← e.prod_comp (fun x => d.weight (g a x)),
      ← e.sum_comp (fun x => d.raw x (g a x))]
    simp only [g,Equiv.arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
    rfl
  rw [← g.tsum_eq (d.value f)]
  change 0 ≤ ∑' a, (d.value f ∘ g) a
  rw [he]
  exact d.pass h hi (he ▸ g.summable_iff.mpr hs)

theorem Palette.factor_pos (u : Point N → U) : 0 < d.factor u :=
  prod_pos fun _ _ => d.pos _

theorem Palette.compare {g h : Raw N → ℝ} {c : ℝ}
    (ht : testable B D R (fun x => c*f x - (g x+h x)))
    (hf : Summable (d.value f)) (hg : Summable (d.value g)) (hh : Summable (d.value h)) :
    (∑' a, d.value g a) + (∑' a, d.value h a) ≤ c * ∑' a, d.value f a := by
  have he : d.value (fun x => c*f x - (g x+h x)) =
      fun a => c*d.value f a - (d.value g a+d.value h a) := by
    funext a; unfold Palette.value; ring
  have hu := d.all ht (he.symm ▸ (hf.mul_left c).sub (hg.add hh))
  rw [he,(hf.mul_left c).tsum_sub (hg.add hh),hg.tsum_add hh,tsum_mul_left] at hu
  exact sub_nonneg.mp hu

end Exciton.Boreas.Vortex
