module

public import Exciton.CoveLower
public import Exciton.FloeShare

/-! A winding gap allowing a logarithmic loss when the terminal packet is present. -/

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

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem rank_last (N : ι → ℕ) : scaleRank (∑ i, N i) ≤ lastStage N := by
  have he : (∑ i, N i) ≤ 256*scale (lastStage N) :=
    Nat.find_spec (first_scale _)
  have hh : scale (lastStage N) ≤ rad (lastStage N) :=
    Nat.pow_le_pow_left (by decide : 16 ≤ 1000000000000000000) _
  apply Nat.find_min' (rank_exists _)
  rw [rad_succ]
  omega

open scoped Classical in
def Tail.tiltFee (T : Tail L J) (n : ℕ) (j : J) := T.fee j + if j = T.base then 0 else (n:ℝ)+1

theorem Tail.tilt_gap (T : Tail L J) (h : Ready B D R F L) (ha : Coeff A)
    (hc : Cold B D R Λ) (hb : broad N) (hn : n ≤ lastStage N) :
    Gap T.base (whole A N ∘ lattice A Λ (T.field A Λ)) (T.tiltFee n)
      (offsets A Λ (T.field A Λ)) := by
  classical
  have hg := T.gap h ha hc hb
  refine ⟨hg.zero,by simp [Tail.tiltFee,T.zeroFee],hg.angle,hg.main,?_⟩
  intro j hj v
  obtain ⟨P,hp,he,hf,_⟩ := T.active h hj
  have hw : realizes (recover A Λ (whole A N (T.field A Λ j + winding A N Λ v)))
      P.val.1 univ := by
    intro x hx i k
    rw [recover_winding ha hc.positive,Tail.field,recover_lift ha hc.positive,he]
    exact (T.integer j).realizes x hx i k
  have hu := hp.projected_fee hc.start ha hc.positive hc.large hc.marked hw
  rw [hf] at hu
  have hn' := Nat.cast_le (α:=ℝ) |>.mpr hn
  simp only [Function.comp_apply,lattice,offsets,Tail.tiltFee,ite_eq_right hj]
  have ht := hc.toColdEnough.rise ha hb (T.field A Λ j) v
  linarith only [ht,hu,hn',sq_nonneg ‖whole A N (T.field A Λ j + winding A N Λ v)‖]

end Exciton.Boreas.Vortex
