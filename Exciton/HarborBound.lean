module

public import Exciton.HarborShell
public import Exciton.HarborOrbit

/-! A strong rectangle estimate and the true charged reading on every integer orbit. -/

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

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

open Torus.Trails
variable {Q₁ : ι → Arc} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}
    {v₀ : Raw N} {k₁ : ι → ℤ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {H : (Edge N → ℝ) → ℝ}
    {χ : (Point N → ℝ) → ℂ} {ξ η : ℝ} {K₀ : Edge N → Edge N → ℝ} {Z : Wind N → ℂ}
    {d₀ : ℝ} {b : Knots.Basin (spread G) K₀ (sizeR N) d₀}

omit [DecidableEq ι] in
theorem strong_bill (hd : Fintype.card ι ≤ 3) :
    65 * (1/10^6:ℝ) + 65 * rowBill ι ι whisper ≤ 1/15000 := by
  have h₁ : exp 20 ≤ (3:ℝ)^20 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have h₂ : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
  unfold rowBill whisper
  refine le_trans ?_ (show 65 * (1/10^6:ℝ) + 65 * (1/10^60 * 3^20 * 3 * 15^3) ≤
    1/15000 by norm_num)
  gcongr
  norm_num

theorem Layers.fixed_strong (h : Layers G α) (hd : ∀ i, 10^21 ≤ (Q₁ i).depth) (hx : |ξ| ≤ 1/4) :
    Rectangles (fixedFee Q₁ G ξ) (1/15000) := by
  have hc := h.pos
  have hf (i : Point N) (k : ℕ) :
      Knots.FlatBound (portion G ξ i k) (Trails.budget (128*α) i k) :=
    transfer_flat (by positivity) (h.pieces _ hx _ _)
  have hg (i : Point N) := Knots.FlatBound.sum (range (last N+1)) (hf i)
  have hu : Knots.FlatBound (spread G ξ) (rawMatrix N ι whisper) :=
    (((Knots.FlatBound.sum univ hg).bound (sum_budget (by positivity) _)).bound h.toll_le).const_add _
  exact ((fee_rectangles (N:=N) (by norm_num : 0 ≤ (1/10^6:ℝ)) (deep_fee hd)).add
    (radian_rectangles Q₁ hu whisper_pos.le).minus).mono (strong_bill h.dim)

theorem Trial.charged (h : Trial x y G b.low χ ξ g₀ U₁ V₁)
    (hz : Carried Q₁ χ Z) (ht : Tuning Q₁ A D R Λ) (L : List (Packet N)) :
    combined A Λ L (observed (fixedFee Q₁ G ξ)
      (phaseRead A Λ x y (V₁ ∘ radianMap N Q₁))) 0 =
    combined A Λ L (observed (lowFee b Q₁) (phaseRead A Λ x y Z)) 0 := by
  refine ht.full_congr (fun p u hp => ?_) _
  have hh := congrArg (fun z => (phasor (electrode A Λ x y) p * z).re) (h.transfer hp)
  rw [← hz.value p u hp,mul_left_comm,mul_left_comm _ (shell (lowFee b Q₁) p:ℂ),
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hh
  exact hh

end Exciton.Boreas.Vortex
