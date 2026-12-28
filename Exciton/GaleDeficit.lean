module

public import Exciton.GaleLink

/-! The endpoint cosine deficit survives every integer translation and all earlier integrations. -/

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

def deficit (A : ι → ℝ) (Λ : ℝ) (x y : Point N) (p : Wind N) :=
  1 - cos (2*π * pairSignal A x y p / Λ)

theorem deficit_range (A : ι → ℝ) (Λ : ℝ) (x y : Point N) (p : Wind N) :
    deficit A Λ x y p ∈ Set.Icc (0:ℝ) 2 :=
  ⟨sub_nonneg.mpr (cos_le_one _),by unfold deficit; linarith [neg_one_le_cos (2*π * pairSignal A x y p / Λ)]⟩

@[simp] theorem deficit_zero (A : ι → ℝ) (Λ : ℝ) (x y : Point N) :
    deficit A Λ x y 0 = 0 := by simp [deficit]

theorem deficit_cont (A : ι → ℝ) (Λ : ℝ) (x y : Point N) :
    Continuous (deficit A Λ x y) := by
  unfold deficit
  have := (pairSignal A x y).continuous_of_finiteDimensional
  fun_prop

theorem deficit_translate (hΛ : 0 < Λ) {w : Wind N} {k : ℤ}
    (hw : pairSignal A x y w = Λ * k) (p : Wind N) :
    deficit A Λ x y (p+w) = deficit A Λ x y p := by
  rw [deficit,deficit,map_add,hw,show 2*π*(pairSignal A x y p + Λ*k)/Λ =
    2*π*pairSignal A x y p/Λ + k*(2*π) by field_simp,cos_add_int_mul_two_pi]

theorem pairSignal_turn (ha : Coeff A) (x y : Point N) (z : Lines N)
    (b : Point N → ι → ℝ) (Λ : ℝ) :
    ∃ k : ℤ, pairSignal A x y (lift A Λ (castLines z) b) = Λ * k := by
  have he : decoder A N (lift A Λ (castLines z) b) =
      Λ • (fun e : Edge N => (z e.2 e.1:ℝ)) := by
    funext e
    change physical _ e.1 e.2 / A e.2 = Λ * (z e.2 e.1:ℝ)
    rw [physical_lift,castLines,mul_assoc,mul_div_cancel_left₀ _
      (zero_lt_one.trans_le (ha.lo _)).ne']
  obtain ⟨k,hk⟩ := (chain_link x y).int z
  exact ⟨k,by rw [pairSignal,LinearMap.comp_apply,he,map_smul,hk,smul_eq_mul]⟩

theorem pairSignal_total (ha : Coeff A) (x y : Point N) (z : Row F → Lines N)
    (σ : Row F → Label) (Λ : ℝ) :
    ∃ k : ℤ, pairSignal A x y (Bath.total (shifts A Λ F (fun i => castLines (z i))) σ) = Λ*k := by
  have hi (i : Row F) :
      ∃ k : ℤ, pairSignal A x y (shifts A Λ F (fun i => castLines (z i)) i (σ i)) = Λ*k := by
    obtain ⟨k,hk⟩ := pairSignal_turn ha x y (z i) (packAt F i).val.2 Λ
    unfold shifts
    rcases σ i with _|(_|_)
    · exact ⟨0,by simp [signed]⟩
    · exact ⟨-k,by simp [signed,hk]⟩
    exact ⟨k,hk⟩
  choose k hk using hi
  exact ⟨∑ i, k i,by rw [Bath.total,map_sum,Int.cast_sum,mul_sum]; exact sum_congr rfl fun i _ => hk i⟩

end Exciton.Boreas.Vortex
