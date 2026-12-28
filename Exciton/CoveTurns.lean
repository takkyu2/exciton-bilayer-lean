module

public import Exciton.CoveExterior

/-! The exact real lift of each distant packet gives an integer turn. -/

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

open Saddle
variable {ξ η : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}
    {x₀ y₀ : Point N}


variable {u : Point N → ℝ} {q : Faces N} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}

theorem remote_turn (hd : Fintype.card ι = 2) (hw : regular N) (ha : Coeff A)
    (hΛ : 0 < Λ) (hx : gap m ≤ distance o x) (hy : gap m ≤ distance o y)
    (hu : represents q b₀) (hp : Light o m α (lift A Λ b₀ b₁)) :
    ∃ k : ℤ, pairSignal A x y (lift A Λ b₀ b₁) = Λ * k := by
  obtain ⟨p,l,hpl,hp,_⟩ := hp
  have hb (i) : boxed o (rad m) (b₀ i) := by
    intro t j ht
    have h₁ : rad p < distance o t := by
      by_contra! hh
      exact ht.not_ge (((mem_filter.mp (axis_band hh j)).2).trans (rad_mono (by omega)))
    have h₂ := hp _ h₁
    rw [← recover_lift ha hΛ b₀ b₁]
    simp [recover,physical,first,other,mainCol,h₂]
  obtain ⟨z,u,_,rfl⟩ := hu
  obtain ⟨k,hk⟩ := remote_integer hd hw hx hy hb
  obtain ⟨v,hv⟩ := (chain_link x y).int z
  have he : decoder A N (lift A Λ (castLines z + delta u) b₁) =
      Λ • ((fun e : Edge N => (z e.2 e.1:ℝ)) + (fun e => fd u e.2 e.1)) := by
    funext e
    change physical _ e.1 e.2 / A e.2 = Λ * ((z e.2 e.1:ℝ) + fd u e.2 e.1)
    rw [physical_lift,mul_assoc,mul_div_cancel_left₀ _ (zero_lt_one.trans_le (ha.lo _)).ne']
    rfl
  exact ⟨v+k,by rw [pairSignal,LinearMap.comp_apply,he,map_smul,map_add,hv,
    (chain_link x y).real,hk,smul_eq_mul,Int.cast_add]⟩

theorem Suite.remote_turns (h : Suite A Λ a F c e) (hd : Fintype.card ι = 2)
    (hw : regular N) (hΛ : 0 < Λ) (x y : Point N)
    (σ : Remote c (genAt F) x y → Label) :
    ∃ k : ℤ, pairSignal A x y (Bath.total (outV A Λ c e x y) σ) = Λ*k := by
  have hi (i : Remote c (genAt F) x y) :
      ∃ k : ℤ, pairSignal A x y (outV A Λ c e x y i (σ i)) = Λ*k := by
    have hh := h.waves.light i.val (some true) none
    simp only [shifts,signed,sub_zero] at hh
    have hu := i.property
    unfold nearRow at hu
    push Not at hu
    obtain ⟨k,hk⟩ := remote_turn hd hw h.waves.coef hΛ hu.1 hu.2 (h.integer i.val) hh
    unfold outV farMap shifts
    rcases σ i with _|(_|_)
    · exact ⟨0,by simp [signed]⟩
    · exact ⟨-k,by simp [signed,hk]⟩
    exact ⟨k,hk⟩
  choose k hk using hi
  exact ⟨∑ i, k i,by rw [Bath.total,map_sum,Int.cast_sum,mul_sum]; exact sum_congr rfl fun i _ => hk i⟩

end Exciton.Boreas.Vortex
