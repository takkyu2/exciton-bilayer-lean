module

public import Exciton.ReserveStep

/-! Resum the unrestricted contacts, charging only the marked contacts and the queried boundary. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion Cascade
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

def restored (G : Links T ι) (α : R → ι) (g : Net Z R) (m : ℕ) (β t : ℝ)
    (N : Mat (Fock Z)) (Ω I : Finset ι) :=
  (exp (D.blend G (bundle α g 0) (Ω \ I) β t) * sectionAt Z m m * N).trace

def doubleRead (G : Links T ι) (α : R → ι) (g : Net Z R) (m : ℕ) (β t : ℝ)
    (M N : Mat (Fock Z)) (k : ℕ) (Ω I : Finset ι) :=
  let A := D.blend G (bundle α g 0) (Ω \ I) β t
  twins A A (sectionAt Z m m) M N (dt (k+k))
namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

variable [Nonempty T] (hc : D.concord G g α Ω) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ mixingRadius p K d γ b x (Expansion.small c₀))
include hc hx ht

theorem control_restored {f : Finset ι → ℂ}
    (hh : ∀ Y ⊆ Ω, ∀ I ⊆ Ω, Disjoint Y I →
      ‖Expansion.mixed (fun A => f (Y ∪ (I \ A))) I‖ ≤
        Expansion.small c₀ ^ I.card * 9 * D.blendedZ G α g m β t Y) :
    Control (Expansion.mixed (fun I => f (Ω \ I))) Ω (9 * D.packet α g 0 m β t) c₀ := by
  intro I hi F _ hd
  let Y := Ω \ (I ∪ F)
  have hy : Y ⊆ Ω := sdiff_subset
  have hY : D.concord G g α Y := fun i h => hc i (hy h)
  have hd' : Disjoint Y I := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ h')
  have he (A : Finset ι) (ha : A ⊆ I) : Ω \ (A ∪ F) = Y ∪ (I \ A) := by
    ext i
    have h₁ : i ∈ A → i ∈ I := fun h => ha h
    have h₂ : i ∈ I → i ∈ Ω := fun h => hi h
    have h₃ : i ∈ I → i ∉ F := fun h => disjoint_left.mp hd h
    simp only [Y,mem_sdiff,mem_union]
    tauto
  rw [subtotal_eq _ hd,mixed_congr (g:=fun A => f (Y ∪ (I \ A)))
    (fun A ha => congrArg f (he A ha))]
  have := small_pos c₀
  refine (hh _ hy _ hi hd').trans ((mul_le_mul_of_nonneg_left (q.missing_cost hY hx ht)
    (by positivity)).trans_eq ?_)
  unfold Y
  ring

theorem single_control (hN : ‖N‖ ≤ 1) :
    Control (Expansion.mixed (D.restored G α g m β t N Ω)) Ω (9 * D.packet α g 0 m β t) c₀ := by
  refine q.control_restored hc hx ht (f:=fun Y =>
    (exp (D.blend G (bundle α g 0) Y β t) * sectionAt Z m m * N).trace) ?_
  intro Y hy I _ hd
  exact q.reserve_equal (fun i h => hc i (hy h)) (small_pos _) hx ht hN hd

theorem double_control (hk : 0 < k) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) :
    Control (Expansion.mixed (D.doubleRead G α g m β t M N k Ω)) Ω (9 * D.packet α g 0 m β t) c₀ := by
  refine q.control_restored hc hx ht (f:=fun Y =>
    let A := D.blend G (bundle α g 0) Y β t
    twins A A (sectionAt Z m m) M N (dt (k+k))) ?_
  intro Y hy I _ hd
  exact q.reserve_exchange (θ₁:=0) (θ₂:=0)
    (fun i h => hc i (hy h)) (small_pos _) hx ht hd
    q.route q.bound (fun _ _ => rfl) q.route q.bound (fun _ _ => rfl) hk hM hN

end Budget
end Layout

end Embed

end Exciton
