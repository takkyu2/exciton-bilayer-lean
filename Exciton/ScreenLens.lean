module

public import Exciton.ScreenTree

/-! A local angle measurement whose average is the identity on every energy level. -/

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

open Layout Thermal Ribbon Expansion
variable {Q Q' : Finset (Point N)} {κ₀ : ℝ} {z : ℂ}
  {θ : Point N → ℂ} {L : ℕ}

variable {A B : Point N → Mat (Fock (Sites s r N))} {Y W : Point N → Mat (TreeState d r)}

def lens (o : Point N) (κ : ℝ) (z : ℂ) :=
  1 + treeEmbed h hu hw o (rotor (Fan.count (Arm d) r) κ z - 1)

theorem lens_real (o : Point N) (κ : ℝ) (hz : z.im = 0) :
    (lens h hu hw o κ z).IsHermitian := by
  rw [IsHermitian,lens,conjTranspose_add,conjTranspose_one,tree_star,conjTranspose_sub,
    conjTranspose_one,rotor_adj,Complex.conj_eq_iff_im.mpr hz]

theorem lens_sum (o : Point N) (κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) :
    ∑ j, lens h hu hw o κ (mesh L j) = (L:ℂ) • 1 := by
  simp only [lens,sum_add_distrib,← map_sum,sum_sub_distrib,rotor_sum _ κ hL,
    sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,sub_self,map_zero,add_zero]

structure Reports (A : Point N → Mat (Fock (Sites s r N))) (Y : Point N → Mat (TreeState d r)) :
    Prop where
  place : ∀ o, Based (building h hu hw N).label (fullCells s r {o}) (A o)
  action : ∀ o, (building h hu hw N).MovesAs (A o)
    ((Desk.pull (basis h hu hw N)).symm (insertAt Register (spineId s r o) (Y o)))

def meterAt (r : ℕ) (κ : ℝ) (θ : Point N → ℂ) (o : Point N) :=
  rotor (Fan.count (Arm d) r) κ (θ o)

def lenses (κ : ℝ) (θ : Point N → ℂ) (o : Point N) := lens h hu hw o κ (θ o)

theorem reports_lens (κ : ℝ) (θ : Point N → ℂ) :
    Reports h hu hw (lenses h hu hw κ θ) (meterAt r κ θ) where
  place o := Based.one.plus (tree_based h hu hw (mem_singleton_self o) _)
  action o := by
    let j := spineId s r o
    let e := (Desk.pull (basis h hu hw N)).symm
    let B := inclusion Register j
    let V := meterAt r κ θ o
    have he : 1 + e (B (V - 1)) = e (B V) := by
      rw [map_sub B,map_one B,map_sub e,map_one e]
      abel
    change (building h hu hw N).MovesAs (1 + treeEmbed h hu hw o (V - 1)) (e (B V))
    rw [← he]
    exact (building h hu hw N).moves_one.add (tree_action h hu hw o (V - 1))

end Atlas

end Exciton
