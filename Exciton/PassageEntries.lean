module

public import Exciton.PassageExterior

/-! Individual boundary matrix elements and the actual island matrix units have dimension-free bounds. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

variable {a c : T}

theorem spinUnit_norm (u v : D.Config) : ‖D.spinUnit u v‖ = 1 := by
  have ht : ‖D.spinUnit v v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro he
    have hx := D.units_trace v
    rw [show D.units univ v v = 0 from he,trace_zero] at hx
    exact zero_ne_one hx
  have h₁ := l2_opNorm_conjTranspose_mul_self (D.spinUnit v v)
  have h₂ := l2_opNorm_conjTranspose_mul_self (D.spinUnit u v)
  have ha (x y : D.Config) : (D.spinUnit x y)ᴴ * D.spinUnit x y = D.spinUnit y y := by
    rw [show (D.spinUnit x y)ᴴ = D.spinUnit y x from D.units_star _ _ _,D.spin_mul,ite_eq_left rfl]
  rw [ha] at h₁ h₂
  have hv : ‖D.spinUnit v v‖ = 1 := by
    apply mul_left_cancel₀ ht
    rw [mul_one,← h₁]
  nlinarith [norm_nonneg (D.spinUnit u v)]

theorem join_entry (hac : a ≠ c) (V : Mat (D.Spin a × D.Spin c))
    (i j : D.Spin a × D.Spin c) :
    ‖V i j‖ ≤ ‖D.joinOp a c V‖ := by
  let f := D.putTwo D.baseConfig a c
  have he (k : D.Spin a × D.Spin c) : (f k a, f k c) = k := by
    simp [f,putTwo,put,hac.symm]
  have hi : Function.Injective f := fun _ _ h => by
    simpa only [he] using congrArg (fun u : D.Config => (u a,u c)) h
  have hu : D.spinUnit (f i) (f i) * (D.joinOp a c V * D.spinUnit (f j) (f i)) =
      V i j • D.spinUnit (f i) (f i) := by
    have hf (k : D.Spin a × D.Spin c) : D.putTwo (f j) a c k = f k := by
      funext p
      by_cases h : p = a
      · subst p; simp [putTwo,put,f]
      by_cases h' : p = c
      · subst p; simp [putTwo,put,f,hac.symm]
      simp [putTwo,put,f,h,h']
    rw [D.join_action _ _ hac,he,Matrix.mul_sum]
    simp only [Matrix.mul_smul,hf,D.spin_mul,hi.eq_iff]
    simp [smul_ite]
  have hz := (norm_mul_le (D.spinUnit (f i) (f i)) (D.joinOp a c V * D.spinUnit (f j) (f i))).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))
  rwa [hu,norm_smul,D.spinUnit_norm,D.spinUnit_norm,mul_one,mul_one,one_mul] at hz

omit [Fintype T] in
theorem unit_force (a : T) (i j : D.Spin a) (s : Finset T) :
    Commute (D.force s) (D.unit a i j) := by
  refine (D.force_comm ?_).symm
  intro c _
  by_cases he : a = c
  · subst c
    exact (D.unit_out ..).trans (D.unit_in ..).symm
  rw [← D.unit_proj]
  exact Commute.sum_right _ _ _ fun _ _ => D.unit_commute he _ _ _ _

omit [Fintype T] [DecidableEq T] in
theorem unit_price (a : T) (i j : D.Spin a) (d : ℕ) :
    Priced D.label d (D.unit a i j) (Real.exp (2*d)) := by
  refine Or.inr ⟨{a},D.unit_based (e:=id) (mem_singleton_self _) _ _,?_⟩
  simp only [card_singleton,Nat.cast_one,one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (D.one_norm ..)

end Embed.Layout

end Exciton
