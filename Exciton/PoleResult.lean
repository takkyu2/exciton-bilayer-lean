module

public import Exciton.PoleApprox
public import Exciton.PoleDifference

/-! Leading exchange from a one-body Sylvester equation, without resolving any neutral spin excitation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}

variable {i : Magnet.Band L} {j : Magnet.Band O'}
    {V T : Mat (Both X Y)} {ε : ℝ}


theorem exchange_asymptotic (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hf : Proper f) (ks : Alternating f O') (kr : Minimal f O')
    (hc : Aligned L O' C 1) (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (he : restricted g f (transport g f B') = restricted g f C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U, ∀ k : Connected f U,
      ‖(U:ℂ) * (Virtual.bond h k hx hy C * (width L:ℂ) * (width O':ℂ)) -
        ((2*rate g f C B':ℝ):ℂ)‖ < ε := by
  have hp : 0 < ε/4 := by positivity
  obtain ⟨r₁,h₁,e₁⟩ := approx_return (i:=north hx.le) (j:=north hy.le) hg hs hf ks
    (reverse_flip C) (leave_full ks kr g C L.card) hp
  obtain ⟨r₂,h₂,e₂⟩ := approx_return (i:=north hx.le) (j:=north hy.le) hg hs hf ks
    (hop_flip C) (enter_full hs hr f C O'.card) hp
  obtain ⟨r₃,h₃,e₃⟩ := approx_return (i:=north hx.le) (j:=south hy.le) hg hs hf ks
    (reverse_flip C) (enter_empty hs hr ks kr he) hp
  obtain ⟨r₄,h₄,e₄⟩ := approx_return (i:=north hx.le) (j:=south hy.le) hg hs hf ks
    (hop_flip C) (enter_full hs hr f C O'ᶜ.card) hp
  refine ⟨min (min r₁ r₂) (min r₃ r₄),by positivity,fun U hu h k => ?_⟩
  simp only [le_min_iff] at hu
  rw [price_difference h hs k ks hc hx hy,price_returns,price_returns]
  exact four_returns _ (e₁ U hu.1.1 h k) (e₂ U hu.1.2 h k)
    (e₃ U hu.2.1 h k) (e₄ U hu.2.2 h k)

end Fermi

end Exciton
