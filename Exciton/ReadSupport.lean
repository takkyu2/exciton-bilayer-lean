module

public import Exciton.ReadLimit
public import Exciton.CensusResum

/-! Locality of the exact word and of its error, at arbitrary complex angles. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}

open Census

def ear (n : ℕ) (o : Point N) :=
  univ.filter (fun p : Beats (Event N) n => hear o p.2 ≠ none)

theorem hears_iff (o : Point N) (p : Beats (Event N) n') :
    p ∈ ear n' o ↔ o = origin p.2 ∨ o = arrival p.2 := by
  simp only [ear,mem_filter,mem_univ,true_and,hear]
  split_ifs <;> simp_all

theorem same_stream (o : Point N) (T : Finset (Beats (Event N) n'))
    (hs : ∀ p ∈ ear n' o, p ∈ S ↔ p ∈ T) :
    stream l₀ (B o) (hear o) S = stream l₀ (B o) (hear o) T := by
  unfold stream
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hh : hear o p.2 = none
  · simp [whenPicked,hh]
  have he := hs p (mem_filter.mpr ⟨mem_univ p,hh⟩)
  simp [whenPicked,he]

include hN in
theorem supported_read (v₂ : ℝ) (n : ℕ) :
    Supported (ear (N:=N) n) (fun o p => display κ θ v₂ o p.2)
      (fun S => mismatch D κ B t₀ θ l₀ S v₂) := by
  have hd (o : Point N) (p : Beats (Event N) n) (hp : p ∉ ear n o) :
      display κ θ v₂ o p.2 = 1 := by
    simp [ear] at hp
    simp [display,hp,nameOf]
  refine ⟨hd,?_⟩
  intro o S T he
  have hh (A : Finset (Beats (Event N) n)) :
      ∏ p ∈ A, display κ θ v₂ o p.2 = ∏ p ∈ A ∩ ear n o, display κ θ v₂ o p.2 := by
    symm
    exact prod_subset inter_subset_left fun p hp hh => hd o p (fun h => hh (mem_inter.mpr ⟨hp,h⟩))
  have ha : S ∩ ear n o = T ∩ ear n o := by
    ext p
    by_cases hp : p ∈ ear n o
    · simp [hp,he p hp]
    simp [hp]
  simp only [mismatch,tree_word hN]
  rw [same_stream B l₀ S o T he,hh S,ha,← hh T]

end Atlas

end Exciton
