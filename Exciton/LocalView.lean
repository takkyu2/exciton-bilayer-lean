module

public import Exciton.PhysicalExchange

/-! A representation-independent criterion for embedding a local two-species operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
abbrev View (X Z : Type) := Matrix (Finset X) (Finset Z) ℂ

def Reads (p : X → Z) (V : View X Z) :=
  ∀ x b, Through V (bit x b) (bit (p x) b)

def Delivers (p : X → Z) (A : Mat (Fock X)) (B : Mat (Fock Z)) :=
  ∀ V W, Reads p V → Reads p W → Through (channel V W) A B

variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}

theorem Reads.adjoint (h : Reads p V) (x : X) (b : Bool) :
    Through Vᴴ (bit (p x) b) (bit x b) := by
  simpa only [Through,conjTranspose_mul,bit_adj,Bool.not_not] using
    congrArg Matrix.conjTranspose (h x (!b)).symm

theorem Reads.scalar (h : Reads p V) (k : Reads p W) :
    ∃ c : ℂ, V * Wᴴ = c • (1:Mat (Finset X)) := by
  refine ⟨_,Orbital.commutant_scalar ?_⟩
  exact fun x b => (in_order (h x b) (k.adjoint x b)).symm

theorem overlap (hv : Reads p V) (hw : Reads p W) (hs : Reads p S) (ht : Reads p T)
    (A : Mat (Fock X)) : Commute A (channel V W * (channel S T)ᴴ) := by
  obtain ⟨c,hc⟩ := hv.scalar hs
  obtain ⟨d,hd⟩ := hw.scalar ht
  have hl : channel V W * (channel S T)ᴴ = (c * conj d) • (1:Mat (Fock X)) := by
    rw [channel_adjoint,channel_mul,hc,hd,← channel_one (I:=Finset X) (J:=Finset X)]
    ext i j
    simp only [channel,kroneckerMap_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    ring
  rw [hl]
  exact (Commute.one_right _).smul_right _

theorem view_extend {ι : Type} [Fintype ι] {F G : ι → View X Z}
    (hf : ∀ i, Reads p (F i)) (hg : ∀ i, Reads p (G i))
    (hq : ∑ i, (channel (F i) (G i))ᴴ * channel (F i) (G i) = 1)
    (hr : ∀ i, Through (channel (F i) (G i)) A B) : Delivers p A B := by
  intro V W hv hw
  have hs (i : ι) :
      A * (channel V W * ((channel (F i) (G i))ᴴ * channel (F i) (G i))) =
      channel V W * ((channel (F i) (G i))ᴴ * channel (F i) (G i)) * B := by
    rw [← Matrix.mul_assoc (channel V W),← Matrix.mul_assoc A,(overlap hv hw (hf i) (hg i) A).eq,
      Matrix.mul_assoc,hr i]
    simp only [Matrix.mul_assoc]
  have hu := sum_congr (s₁:=univ) rfl fun i _ => hs i
  simp only [← Matrix.mul_sum,← Matrix.sum_mul,hq,Matrix.mul_one] at hu
  exact hu


end Embed

end Exciton
