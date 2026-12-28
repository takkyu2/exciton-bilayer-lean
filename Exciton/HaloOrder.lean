module

public import Exciton.Halo

/-! Restoring a configuration by a fixed order of sites and a second telescoping sum in radius. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}
variable {i j : I} {T B : Finset I} {k : ℕ} {r : ℝ}

omit [Fintype I] in
theorem restore_order (S : Finset I) :
    ∃ A : I → Finset I, ∀ g : Finset I → ℝ,
      ∑ i ∈ S, (g (insert i (A i))-g (A i)) = g S-g ∅ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨Function.update A i S,fun g => ?_⟩
    rw [sum_insert hi,Function.update_self]
    have he (o : I) (ho : o ∈ S) : Function.update A i S o = A o :=
      Function.update_of_ne (ne_of_mem_of_not_mem ho hi) _ _
    rw [sum_congr rfl (g:=fun o => g (insert o (A o))-g (A o))
      (fun o ho => by rw [he o ho]),hA]
    ring

def nearBy (l : I → I → ℕ) (i : I) (S : Finset I) (k : ℕ) :=
  S.filter fun j => l i j ≤ k+1

def raiseAt (F : (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I) (S : Finset I) (k : ℕ)
    (t : I → ℝ) :=
  let A := nearBy l i S k
  limb F (insert i A) t - limb F A t

def layerAt (F : (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I) (S : Finset I) :
    ℕ → (I → ℝ) → ℝ
  | 0 => raiseAt F l i S 0
  | k+1 => fun t => raiseAt F l i S (k+1) t - raiseAt F l i S k t

omit [Fintype I] in
theorem layers (F : (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I) (S : Finset I)
    (k : ℕ) (t : I → ℝ) :
    ∑ n ∈ range (k+1), layerAt F l i S n t = raiseAt F l i S k t := by
  induction k with
  | zero => simp [layerAt]
  | succ k ih => rw [sum_range_succ,ih,layerAt]; ring

theorem assemble (F : (I → ℝ) → ℝ) (hr : Rigid F) (l : I → I → ℕ) (k : ℕ)
    (hl : ∀ i j, l i j ≤ k+1) :
    ∃ A : I → Finset I, ∀ t, F t = F 0+∑ i, ∑ n ∈ range (k+1), layerAt F l i (A i) n t := by
  obtain ⟨A,hA⟩ := restore_order (univ : Finset I)
  refine ⟨A,fun t => ?_⟩
  have he (i : I) : nearBy l i (A i) k = A i := filter_true_of_mem (fun j _ => hl i j)
  have hc (c : ℝ) : F (fun _ => c) = F 0 := by simpa using hr 0 c
  have h₁ : limb F univ t = F t := by
    have hh (c) : pool univ t c = t := by ext; simp [pool]
    simp only [limb,hh,avg_const]
  have h₂ : limb F ∅ t = F 0 := by
    have hh (c) : pool ∅ t c = (fun _ => c) := by ext; simp [pool]
    simp only [limb,hh,hc,avg_const]
  have hh := hA (fun S => limb F S t)
  simp only [layers,raiseAt,he]
  rw [h₁,h₂] at hh
  rw [hh]
  ring

end Knots

end Exciton
