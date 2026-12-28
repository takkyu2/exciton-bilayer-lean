module

public import Exciton.BlockCover
public import Exciton.Small

/-! From a block excitation energy to a uniform bound on its perturbed commutator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Weak

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}

    {a b U r : ℝ}

def Tuned (K F : Op I) (r : ℝ) := bracket F K = r • F

theorem Tuned.mul (ha : Tuned K A a) (hb : Tuned K B b) : Tuned K (A*B) (a+b) := by
  have ht : bracket (A*B) K = A * bracket B K + bracket A K * B := by
    change A*B*K-K*(A*B) = A*(B*K-K*B)+(A*K-K*A)*B
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [Tuned,ht,ha,hb,Matrix.smul_mul,Matrix.mul_smul,add_smul,add_comm]

theorem Tuned.turn (ha : Tuned K A a) (hs : Kᵀ = K) : Tuned K Aᵀ (-a) := by
  change A*K-K*A = a • A at ha
  have ht := congrArg transpose ha
  rw [transpose_sub,transpose_mul,transpose_mul,hs,transpose_smul] at ht
  change Aᵀ*K-K*Aᵀ = -a • Aᵀ
  rw [neg_smul,← ht,neg_sub]

theorem Tuned.hollow (ha : Tuned K (bit x true) a) (hs : Kᵀ = K) :
    Tuned K (Cold.hollow x) 0 := by
  have ht := (ha.turn hs).mul ha
  rw [bit_transpose,Bool.not_true,neg_add_cancel] at ht
  exact ht

theorem Tuned.gain (ha : Tuned K F a) (hf : F*P = 0) (hl : P*F = F) (U : ℝ) :
    Tuned (K-U • P) F (a+U) := by
  have hq : bracket F P = -F := by
    change F*P-P*F = _
    rw [hf,hl,zero_sub]
  rw [Tuned,map_sub,bracket_real,hq,smul_neg,sub_neg_eq_add,ha,add_smul]

theorem Tuned.stay (ha : Tuned K F a) (hf : F*P = 0) (hl : P*F = 0) (U : ℝ) :
    Tuned (K-U • P) F a := by
  have hq : bracket F P = 0 := by
    change F*P-P*F = _
    rw [hf,hl,sub_self]
  rw [Tuned,map_sub,bracket_real,hq,smul_zero,sub_zero,ha]

def accelerate (U : ℝ) := 10000/U

theorem Tuned.light (ht : Tuned K F r) (hu : 0 < U) (hr : U/32 ≤ r) (h : Graded S F)
    (hc : Cost K 0 F 10) (hd : Cost K 0 (bracket F R) (r/16000)) :
    Light (accelerate U • (K+R)) S F := by
  have ha : 0 < accelerate U := by unfold accelerate; positivity
  refine ⟨⟨((accelerate U*r:ℝ):ℂ),?_,?_⟩,h,hc.change⟩
  · rw [Complex.ofReal_re,accelerate,div_mul_eq_mul_div,le_div_iff₀ hu]
    linarith
  have he : defect (accelerate U • (K+R)) F ((accelerate U*r:ℝ):ℂ) =
      -((accelerate U:ℂ) • bracket F R) := by
    have hx : ∀ L : Op I, ∀ a : ℝ, defect L F (a:ℂ) = a • F - bracket F L := by
      intro L a
      change L*F - F*L + (a:ℂ) • F = a • F - (F*L - L*F)
      rw [Complex.coe_smul]; abel
    rw [hx,bracket_real,map_add,ht,smul_add,← smul_smul,Complex.coe_smul]
    abel
  rw [he,Complex.ofReal_re]
  apply (hd.change.smul (accelerate U:ℂ)).neg.mono
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_div_assoc]

end Exciton.Cold
