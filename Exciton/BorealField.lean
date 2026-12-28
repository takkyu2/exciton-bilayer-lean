module

public import Exciton.BorealBand
public import Exciton.HailSingle

/-! Edge fields, auxiliary shifts and two scalar sources with the unnormalized Euclidean norm. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


abbrev Slot (ι : Type) := ι ⊕ (ι ⊕ Bool)
abbrev Wind (N : ι → ℕ) := EuclideanSpace ℝ (Point N × Slot ι)

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


def pack (f : Point N → Slot ι → ℝ) : Wind N := WithLp.toLp 2 (Function.uncurry f)

def col (p : Wind N) (k : Slot ι) (x : Point N) := p (x,k)

def weight (w : Point N → ℝ) : Wind N →ₗ[ℝ] Wind N where
  toFun p := pack fun x k => w x * col p k x
  map_add' p q := PiLp.ext fun ⟨x,k⟩ => mul_add (w x) (col p k x) (col q k x)
  map_smul' c p := PiLp.ext fun ⟨x,k⟩ => mul_left_comm (w x) c (col p k x)

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
@[simp] theorem col_pack (f : Point N → Slot ι → ℝ) (k : Slot ι) (x : Point N) :
    col (pack f) k x = f x k := rfl

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
@[simp] theorem col_weight (u : Point N → ℝ) (p : Wind N) (k : Slot ι) (x : Point N) :
    col (weight u p) k x = u x * col p k x := rfl

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem wind_ext (h : ∀ k x, col p k x = col q k x) : p = q :=
  PiLp.ext fun ⟨x,k⟩ => h k x

theorem wind_dot (p q : Wind N) : dot p q = ∑ x, ∑ k, col p k x * col q k x := by
  change inner ℝ p q = _
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by
    rw [Real.inner_apply]; rfl

theorem wind_norm (p : Wind N) : ‖p‖^2 = ∑ x, ∑ k, (col p k x)^2 := by
  rw [← dot_self,wind_dot]
  simp only [sq]

theorem weight_sym (u : Point N → ℝ) (p q : Wind N) :
    dot p (weight u q) = dot (weight u p) q := by
  simp only [wind_dot,col_weight,mul_left_comm (u _),mul_assoc]

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem weight_inv (hu : ∀ x, u x * v x = 1) (p : Wind N) : weight u (weight v p) = p := by
  apply wind_ext
  simp only [col_weight,← mul_assoc,hu,one_mul,implies_true]

theorem weight_dual (hu : ∀ x, u x * v x = 1) (p q : Wind N) :
    dot (weight u p) (weight v q) = dot p q := by rw [← weight_sym,weight_inv hu]

end Exciton.Boreas
