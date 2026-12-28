module

public import Exciton.GaleDeficit

/-! Factor the angular observable out of a sweep avoiding its two endpoints. -/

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

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

theorem pool_extract (hg : ∀ a ∈ l₀, ∀ p (t : ℝ), g (p+t • a) = g p)
    (f : Wind N → ℝ) (p : Wind N) :
    pool l₀ (fun w => g w * f w) p = g p * pool l₀ f p := by
  induction l₀ generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [pool,hg a List.mem_cons_self,integral_const_mul]
    exact ih (fun b hb => hg b (List.mem_cons_of_mem _ hb)) _

theorem pool_deficit (ha : Coeff A) (hΛ : 0 < Λ) (h : Patch A (awayPair x y) l₀)
    (z : Row F → Lines N) (f : Wind N → ℝ) (p : Wind N) :
    let v := Bath.total (shifts A Λ F (fun i => castLines (z i)))
    let b := Bath.total (fees F)
    pool l₀ (addFields v b (fun w => deficit A Λ x y w * f w)) p =
      deficit A Λ x y p * pool l₀ (addFields v b f) p := by
  intro v b
  have hm : addFields v b (fun w => deficit A Λ x y w * f w) =
      fun w => deficit A Λ x y w * addFields v b f w := by
    funext w
    rw [addFields,addFields,mul_sum]
    apply sum_congr rfl
    intro σ _
    obtain ⟨k,hk⟩ := pairSignal_total ha x y z σ Λ
    have hv : pairSignal A x y (v σ) = Λ*k := hk
    rw [deficit_translate hΛ hv,mul_left_comm]
  rw [hm]
  apply pool_extract
  intro a ha' p t
  rw [deficit,deficit,map_add,map_smul,pair_zero h (pairSignal_grad ha x y) ha',
    smul_zero,add_zero]

end Exciton.Boreas.Vortex
