module

public import Exciton.FlintIsland

/-! On both particle factors the same cell potential cancels a gradient in the hopping phase. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {U β : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {a c : T} {i : ι}
    {θ : R → ℝ} {V : ι → Mat (Fock Z)} {s : Finset T} {F I : Finset ι}
variable (D : Layout T Z U) (u : T → ℝ)

omit [DecidableEq T] in
theorem counted (b : Bool) (v : Fock Z) :
    ∑ a, u a * D.resident a b v = ∑ x ∈ (if b then v.2 else v.1), u (D.label x) := by
  let S := if b then v.2 else v.1
  have he := (Equiv.ofBijective D.atSite D.bijective).sum_comp
    (fun z => if z ∈ S then u (D.label z) else 0)
  rw [Fintype.sum_sigma,← sum_filter,filter_mem_eq_inter,univ_inter] at he
  simpa only [resident,mul_sum,mul_ite,mul_one,mul_zero,Equiv.ofBijective_apply,atSite,
    D.label_p,S] using he

omit [DecidableEq T] in
theorem booked (v : Fock Z) : physical D u v =
    (∑ x ∈ v.1, u (D.label x)) + ∑ x ∈ v.2, u (D.label x) := by
  simp only [physical,mul_add,sum_add_distrib,counted]
  rfl

theorem jumped {x y : Z} {s r : Finset Z} (v : Z → ℝ) (he : singleHop x y s r ≠ 0) :
    (∑ i ∈ r, v i) - ∑ i ∈ s, v i = v y - v x := by
  obtain ⟨hx,hy,hh⟩ := singleHop_support he
  rw [hh,sum_insert hy,← add_sum_erase _ _ hx]
  ring

omit [DecidableEq T] in
theorem hopped (x y : Z) :
    rotate (physical D u) (bondOp x y) =
      Virtual.phase (u (D.label y) - u (D.label x)) • bondOp x y := by
  apply scalar
  intro w z hh
  rw [booked,booked]
  simp only [bondOp,liftField,Virtual.channel,Matrix.add_apply,kroneckerMap_apply,
    Matrix.map_apply] at hh
  by_cases he : w.1 = z.1
  · by_cases ht : w.2 = z.2
    · have hm : singleHop x y w.1 z.1 ≠ 0 ∨ singleHop x y w.2 z.2 ≠ 0 := by
        by_contra! hf
        simp [hf.1,hf.2] at hh
      rcases hm with hm|hm
      · rw [ht,add_sub_add_right_eq_sub]
        exact jumped (u ∘ D.label) hm
      rw [he,add_sub_add_left_eq_sub]
      exact jumped (u ∘ D.label) hm
    rw [he,add_sub_add_left_eq_sub]
    apply jumped (u ∘ D.label)
    intro e; simp [ht,e] at hh
  have ht : w.2 = z.2 := by by_contra e; simp [e,he] at hh
  rw [ht,add_sub_add_right_eq_sub]
  apply jumped (u ∘ D.label)
  intro e; simp [he,e] at hh

omit [DecidableEq T] [Fintype ι] in
theorem linked (hθ : ∀ r, α r = i → θ r = u (D.label (g.dst r)) - u (D.label (g.src r))) :
    rotate (physical D u) (bundle α g θ i) = bundle α g 0 i := by
  rw [bundle,bundle,map_sum]
  refine sum_congr rfl fun r hr => ?_
  have he : weight (g.amp r) (θ r) * Virtual.phase (u (D.label (g.src r)) -
      u (D.label (g.dst r))) = weight (g.amp r) 0 := by
    change (g.amp r : ℂ) * Virtual.phase (θ r) * _ = (g.amp r : ℂ) * Virtual.phase 0
    rw [mul_assoc,compose,hθ r (mem_filter.mp hr).2,sub_add_sub_cancel,sub_self]
  rw [Embed.link,Embed.link,singleLink,singleLink,map_neg,map_add,adjoint,map_smul,hopped,smul_smul,he,
    Pi.zero_apply]

end Exciton.Flint
