module

public import Exciton.CargoField
public import Exciton.CargoBond

/-! The complete correction is charged to the number of islands replaced, including its boundary. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {k : ℕ} {a c : T} {z w : ℂ} {ι' : Type} {H' : ι' → Mat (Fock Z)}

def amendmentBudget (d k : ℕ) (b γ x C : ℝ) :=
  (Real.exp (2*d)*(2*C*k) + C*k) +
    x*d*(bondBudget d k b γ + bondBudget d k b γ)

variable [Nonempty Y]

theorem source_budget (e : Y ≃ D.Config)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hz : ‖z‖+‖w‖ ≤ C)
    (s : Finset T) (d : ℕ) :
    Dressed D.label d H' 0 (s.card*(Real.exp (2*d)*(2*C*k) + C*k))
      (fun _ => D.sourceChange e s z w) := by
  rw [mul_add]
  have hi : Dressed D.label d H' 0 (s.card*(Real.exp (2*d)*(2*C*k)))
      (fun _ => innerCopy Y (D.subSource s z w)) := by
    simp only [subSource,map_sum]
    rw [← nsmul_eq_mul,← sum_const]
    refine Dressed.sum _ fun a _ => Dressed.entry (Or.inr ⟨{a},?_,?_⟩)
    · simpa only [subSource,sum_singleton] using D.source_based {a} z w
    simp only [card_singleton,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_left (D.island_norm (hk a) hz) (Real.exp_pos _).le
  exact hi.sub ((Dressed.bare _).raise (D.spin_source_norm e hk ((norm_add_le z w).trans hz) s))

theorem amendments_budget (e : Y ≃ D.Config) (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hG : G.Degree d) (hg : D.uniform γ) (hv : Bound α g b)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hz : ‖z‖+‖w‖ ≤ C)
    (s : Finset T) (F : Finset ι) {u : ℝ} (hu : |u| ≤ x) :
    Dressed D.label d H' 0 (s.card*amendmentBudget d k b γ x C)
      (fun _ => D.amendments e s G g α δ ϕ u F z w) := by
  rw [amendmentBudget,mul_add]
  let c := bondBudget d k b γ + bondBudget d k b γ
  have hi : Dressed D.label d H' 0 (∑ _ ∈ incident G s, c)
      (fun _ => ∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i) :=
    Dressed.sum _ fun i _ => D.change_budget e hr hθ hg hv hk s F i d
  refine (D.source_budget e hk hz s d).add ((hi.real (-u)).raise ?_)
  rw [sum_const,nsmul_eq_mul,abs_neg]
  have hc : 0 ≤ c := by have := hg.1; unfold c bondBudget; positivity
  have hI : ((incident G s).card:ℝ) ≤ s.card*(d:ℝ) := by exact_mod_cast incident_count hG s
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_right hI hc) (by positivity)
    ((abs_nonneg _).trans hu)).trans_eq ?_
  unfold c
  ring

end Embed.Layout

end Exciton
