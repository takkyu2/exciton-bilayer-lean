module

public import Exciton.SleetSweep

/-! The total and all remaining covariances of an orthonormal list are contractions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}

structure Frame (l : List E) : Prop where
  unit : ∀ a ∈ l, ‖a‖ = 1
  orth : l.Pairwise (fun a b => dot a b = 0)

theorem Frame.cons (h : Frame (a::l)) :
    ‖a‖ = 1 ∧ (∀ b ∈ l, dot a b = 0) ∧ Frame l := by
  obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp h.orth
  exact ⟨h.unit a List.mem_cons_self,h₀,
    fun b hb => h.unit b (List.mem_cons_of_mem _ hb),h₁⟩

theorem Frame.suffix (h : Frame (l++m)) : Frame m := by
  exact ⟨fun a ha => h.unit a (List.mem_append.mpr (Or.inr ha)),
    (List.pairwise_append.mp h.orth).2.1⟩

theorem dot_cov (l : List E) (x y : E) : dot x (cov l y) = dot (cov l x) y := by
  induction l with
  | nil => simp only [cov,LinearMap.zero_apply,map_zero,dot_swap (0:E)]
  | cons a l ih =>
    rw [dot_swap (cov (a::l) x) y,cov,LinearMap.add_apply,LinearMap.add_apply,
      ray_apply,ray_apply,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ih,
      dot_swap (cov l x),dot_swap x a,dot_swap y a,mul_comm]

theorem dot_cov_zero (h : ∀ b ∈ l, dot a b = 0) (x : E) :
    dot a (cov l x) = 0 := by
  induction l with
  | nil => rw [cov,LinearMap.zero_apply,map_zero]
  | cons b l ih =>
    rw [cov,LinearMap.add_apply,ray_apply,map_add,map_smul,h b List.mem_cons_self,
      smul_zero,add_zero,ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem cov_zero (h : ∀ b ∈ l, dot a b = 0) : cov l a = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [cov,LinearMap.add_apply,ray_apply,dot_swap b,h b List.mem_cons_self,
      zero_smul,add_zero,ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem Frame.fix (h : Frame l) (ha : a ∈ l) : cov l a = a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb,h₁,h₂⟩ := h.cons
    rw [cov,LinearMap.add_apply,ray_apply]
    rcases List.mem_cons.mp ha with rfl|he
    · rw [cov_zero h₁,dot_self,hb,one_pow,one_smul,zero_add]
    rw [ih h₂ he,h₁ a he,zero_smul,add_zero]

theorem map_cov (h : ∀ a ∈ l, B a = a) (y : E) : B (cov l y) = cov l y := by
  induction l with
  | nil => rw [cov,LinearMap.zero_apply,map_zero]
  | cons a l ih =>
    rw [cov,LinearMap.add_apply,ray_apply,map_add,map_smul,h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem Frame.project (h : Frame l) (x : E) : cov l (cov l x) = cov l x :=
  map_cov (fun _ ha => h.fix ha) x

theorem Frame.pythagoras (h : Frame l) (x : E) :
    ‖x-cov l x‖^2+‖cov l x‖^2 = ‖x‖^2 := by
  have he : inner ℝ x (cov l x) = ‖cov l x‖^2 := by
    rw [← dot_self,← dot_cov,h.project]
    rfl
  rw [norm_sub_sq_real,he]
  ring

theorem Frame.contract (h : Frame l) (x : E) : ‖cov l x‖ ≤ ‖x‖ := by
  exact le_of_sq_le_sq (by linarith only [h.pythagoras x,sq_nonneg ‖x-cov l x‖]) (norm_nonneg _)

theorem Frame.safe (h : Frame l) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    Safe LinearMap.id 0 l d := by
  intro u v he
  subst l
  rw [zero_add]
  exact (fits_iff hd).mpr fun p =>
    (mul_le_of_le_one_left (norm_nonneg _) hd').trans (h.suffix.contract _)

theorem Frame.small (h : Frame l) (hK : 2*K ≤ 1/4) : ∀ a ∈ l, 2*K*‖a‖^2 ≤ 1/4 := by
  intro a ha
  rwa [h.unit a ha,one_pow,mul_one]

end Exciton.Glaze
