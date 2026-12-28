module

public import Exciton.SleetFrame

/-! Raw integration along a list and orthogonal projection of the background field. -/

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

def cap (l : List E) : E →ₗ[ℝ] E := LinearMap.id - cov l

theorem cap_apply (l : List E) (y : E) : cap l y = y - cov l y := rfl

theorem cap_empty (y : E) : cap [] y = y := by rw [cap_apply,cov,LinearMap.zero_apply,sub_zero]

theorem cap_one (a y : E) : cap [a] y = y - dot a y • a := by
  rw [cap_apply,cov,cov,zero_add,ray_apply]

theorem Frame.cap_step (h : Frame (a::l)) (x : E) : cap l (cap [a] x) = cap (a::l) x := by
  rw [cap_apply,cap_one,cap_apply,map_sub,map_smul,cov_zero h.cons.2.1,
    smul_zero,sub_zero,cov,LinearMap.add_apply,ray_apply]
  abel

theorem cap_symm (l : List E) (x y : E) : dot x (cap l y) = dot (cap l x) y := by
  rw [dot_swap (cap l x) y,cap_apply,cap_apply,map_sub,map_sub,dot_cov,dot_swap x y,dot_swap (cov l x)]

theorem Frame.cap_bound (h : Frame l) (x : E) : ‖cap l x‖ ≤ ‖x‖ := by
  rw [cap_apply]
  exact le_of_sq_le_sq (by linarith only [h.pythagoras x,sq_nonneg ‖cov l x‖]) (norm_nonneg _)

theorem Frame.fixed (h : Frame l) (x : E) : cap l (cap l x) = cap l x := by
  simp only [cap_apply,map_sub,h.project,sub_self,sub_zero]

def pool : List E → (E → ℝ) → E → ℝ
  | [], u => u
  | a::l, u => pool l (fun x => ∫ t : ℝ, u (x+t • a))

def shell (f : E → ℝ) (x : E) := Real.exp (-(‖x‖^2)/2-f x)

theorem pool_affine (h : ∀ a ∈ l, B a = a) (f : E → ℝ) (w x : E) :
    pool l (fun y => f (B y+w)) x = pool l f (B x+w) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    let v := fun y => ∫ t : ℝ, f (y+t • a)
    rw [pool,pool,← ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) v]
    have he (y : E) (t : ℝ) : B (y+t • a)+w = (B y+w)+t • a := by
      rw [map_add,map_smul,h a List.mem_cons_self]
      abel
    simp only [v,he]

theorem pool_shift (l : List E) (f : E → ℝ) (w x : E) :
    pool l (fun y => f (y+w)) x = pool l f (x+w) :=
  pool_affine (B:=LinearMap.id) (fun _ _ => rfl) f w x

theorem pool_cap (h : ∀ a ∈ l, B a = a) (f : E → ℝ) (x : E) :
    pool l (fun y => f (B y)) x = pool l f (B x) := by
  simpa only [add_zero] using pool_affine h f 0 x

theorem grain_shift (ha : ‖a‖ = 1) (x : E) (t : ℝ) (f : E → ℝ) :
    shell f (x+t • a) =
      Real.exp (-(‖cap [a] x‖^2)/2) * grain f a (cap [a] x) (dot a x + t) := by
  have hz : dot a (cap [a] x) = 0 := by
    rw [cap_one,map_sub,map_smul,dot_self,ha,one_pow,smul_eq_mul,mul_one,sub_self]
  have he : x+t • a = cap [a] x + (dot a x+t) • a := by rw [cap_one,add_smul]; abel
  have hi : inner ℝ (cap [a] x) a = 0 := (dot_swap _ _).trans hz
  rw [shell,he,grain,← Real.exp_add,norm_add_sq_real,real_inner_smul_right,hi,
      norm_smul,Real.norm_eq_abs,ha,mul_one,sq_abs]
  congr 1
  ring

theorem Mild.integrates (j : Mild f g H D a) (ha : ‖a‖ = 1) (x : E) :
    Integrable (fun t : ℝ => shell f (x+t • a)) := by
  simp only [grain_shift ha x _ f]
  exact ((j.tail (cap [a] x)).finite.comp_add_left (dot a x)).const_mul _

theorem Mild.complete (j : Mild f g H D a) (ha : ‖a‖ = 1) (x : E) :
    (∫ t : ℝ, shell f (x+t • a)) = shell (smooth f a) (cap [a] x) := by
  simp only [grain_shift ha x _ f]
  rw [integral_const_mul,integral_add_left_eq_self,shell,smooth,sub_neg_eq_add,Real.exp_add,
    Real.exp_log (j.mass_pos _)]
  rfl

end Exciton.Glaze
