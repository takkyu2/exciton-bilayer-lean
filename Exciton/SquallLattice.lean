module

public import Mathlib

/-! A dimension-dependent but box-independent geometric majorant on the winding lattice. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {J : Type} [Fintype J]


def travel (k : J → ℤ) := ∑ i, (k i).natAbs

def decay (k : J → ℤ) := (1/2:ℝ) ^ travel k

theorem int_line (s : Finset ℤ) : ∑ z ∈ s, (1/2:ℝ)^z.natAbs ≤ 4 := by
  let u := s.image Int.natAbs
  let e : ℤ → Bool × ℕ := fun z => (decide (0 ≤ z),z.natAbs)
  have hi : Function.Injective e := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [e,decide_eq_decide] at h₁ h₂
    omega
  have he : s.image e ⊆ univ ×ˢ u := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  have hg := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hb : ∑ n ∈ u, (1/2:ℝ)^n ≤ (1-(1/2:ℝ))⁻¹ :=
    (hg.summable.sum_le_tsum u (fun n _ => by positivity)).trans hg.tsum_eq.le
  refine (sum_le_sum_of_injOn (g:=fun z : Bool × ℕ => (1/2:ℝ)^z.2)
    e hi.injOn he (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans ?_
  simp only [sum_product,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  norm_num at hb ⊢
  linarith

theorem lattice_sum (s : Finset (J → ℤ)) : ∑ w ∈ s, decay w ≤ 4 ^ Fintype.card J := by
  classical
  let t (i : J) := s.image (fun w => w i)
  let F := fun i (z : ↥(t i)) => (1/2:ℝ)^z.val.natAbs
  let e (w : ↥s) (i : J) : ↥(t i) := ⟨w.val i,mem_image_of_mem _ w.property⟩
  have hi : Function.Injective e := fun x y h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))
  have hb (i : J) : ∑ z, F i z ≤ 4 := by
    exact (sum_attach (t i) (fun z => (1/2:ℝ)^z.natAbs)).le.trans (int_line _)
  rw [← sum_attach s]
  refine (sum_le_sum_of_injOn (t:=univ) (g:=fun w => ∏ i, F i (w i))
    e hi.injOn (subset_univ _) (fun w _ => ?_)
    (fun _ _ _ => prod_nonneg fun _ _ => by unfold F; positivity)).trans ?_
  · simp only [F,e,prod_pow_eq_pow_sum,decay,travel,le_refl]
  rw [← Fintype.prod_sum F]
  have ht := prod_le_prod₀ (s:=univ) (f:=fun i => ∑ z, F i z)
    (g:=fun _ => (4:ℝ)) (fun _ _ => sum_nonneg fun _ _ => by unfold F; positivity)
      (fun i _ => hb i)
  rwa [prod_const,card_univ] at ht

theorem lattice_shift (c : J → ℤ) (s : Finset (J → ℤ)) :
    ∑ w ∈ s, decay (w-c) ≤ 4 ^ Fintype.card J := by
  classical
  have he := lattice_sum (s.image (fun w => w-c))
  rwa [sum_image (fun _ _ _ _ hh => by simpa using hh)] at he


end Exciton.Glaze
