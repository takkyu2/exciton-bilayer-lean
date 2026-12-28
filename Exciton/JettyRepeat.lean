module

public import Exciton.HarborCompact
public import Exciton.DriftFine

/-! Exact periodicity of the charged reading on a free angle mesh. -/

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

variable {K : ι → ℝ} {M : List (Packet N)} {φ₀ : Wind N → ℝ}
    {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ}

open Drift
variable {W J₀ : (Point N → ℝ) → ℝ}

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem turns_back (θ : Point N → ℝ) (a : ℝ) (k : Point N → ℤ) :
    Wound (Trails.slope θ) (fun x => θ x + a - k x*(2*π)) := by
  refine ⟨fun e => k (tip e) - k e.1,?_⟩
  funext e
  simp only [Trails.slope,Int.cast_sub]
  ring

theorem Transmission.invariant (h : Transmission x y G H χ) : Invariant (pairMode x y χ) := by
  intro θ a k
  obtain ⟨g,U,V,ht⟩ := h.trial 0 (by norm_num)
  have he := (ht.value _ _ (turns_back θ a k)).symm.trans (ht.value _ _ (Wound.slope_self θ))
  have hn : (exp (H (Trails.slope θ)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hh := mul_left_cancel₀ hn he
  rw [pairMode,pairMode,hh,show θ x + a - k x*(2*π) - (θ y+a-k y*(2*π)) =
    (θ x - θ y) + ((k y-k x:ℤ):ℝ)*(2*π) by rw [Int.cast_sub]; ring,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,add_mul,Complex.exp_add]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc _ _ Complex.I,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem Transmission.pinned_cont (h : Transmission x y G b.low χ) (d : CoolingData K)
    (hc : Centered G α) : Continuous fun t => pairMode x y χ (unitAngle t) := by
  have hφ := hc.extend b d.room
  obtain ⟨Z,hz⟩ := h.carry (hφ.window 0 (Saddle.mem.mpr (by norm_num))).envelope.1 hφ.least.envelope.1
  exact hz.real_cont d.tuned d.ratios d.low.positive x y

end Exciton.Boreas.Vortex
