module

public import Exciton.RidgeRatio

/-! A summable majorant for tails on any two- or three-dimensional torus. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}


theorem volume (o : Point N) (r : ℕ) (hd : Fintype.card ι ≤ 3) :
    (ball o r).card ≤ (2*r+1)^3 := by
  let f : ↥(ball o r) → ∀ i, ↥(Plane.band (N i) r) := fun x i =>
    ⟨x.val i - o i,mem_filter.mpr ⟨mem_univ _,(single_le_sum
      (f:=fun j => Plane.rad (x.val j - o j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (mem_ball.mp x.property)⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => (show x.val i = y.val i by
      have e : x.val i-o i = y.val i-o i := congrArg Subtype.val (congrFun h i)
      simpa using congrArg (· + o i) e))
  have ht := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_pi,Fintype.card_coe] at ht
  refine ht.trans ((prod_le_prod (fun i (_ : i ∈ univ) => Plane.band_card (N i) r)).trans ?_)
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (by omega) hd

def decay (r : ℕ) : ℝ := 1/(1+(r:ℝ))^5

theorem price_decay (r : ℕ) :
    (((2*r+1)^3:ℕ):ℝ) * decay r ≤ 16 * (1/(1+(r:ℝ))-1/(1+(r:ℝ)+1)) := by
  have h₁ : 0 < 1+(r:ℝ) := by positivity
  have h₂ : 0 < 1+(r:ℝ)+1 := by positivity
  have h₃ : (2*(r:ℝ)+1)^3 ≤ (2*(1+r))^3 := by gcongr; linarith
  push_cast
  rw [decay,div_sub_div _ _ h₁.ne' h₂.ne']
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le,
    mul_le_mul_of_nonneg_left (show (1+(r:ℝ))+1 ≤ 2*(1+r) by linarith) (pow_nonneg h₁.le 3)]

theorem sum_decay (r : ℕ) : ∑ k ∈ range r, (((2*k+1)^3:ℕ):ℝ) * decay k ≤ 16 := by
  refine (sum_le_sum (s:=range r) (fun k _ => price_decay k)).trans ?_
  have ht := sum_range_sub' (fun k => 1/(1+(k:ℝ))) r
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,one_div,inv_one,
    ← add_assoc] at ht
  rw [← mul_sum]
  simp only [one_div,ht]
  linarith only [show (0:ℝ) ≤ (1+r:ℝ)⁻¹ by positivity]

end Exciton.Boreas
