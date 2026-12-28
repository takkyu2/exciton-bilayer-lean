module

public import Exciton.SlotRead

/-! Each dimer is exactly centered. The two trees see their usual magnetic quantum numbers and the singletons their occupation bits. -/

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

def quantum (σ : Board s r N) (a : Place s r N) : ℝ :=
  ((writeBoard h hu hw σ a).val : ℝ) - Fintype.card ((building h hu hw N).piece a).X / 2

theorem placed_number (σ : Board s r N) :
    ∑ a, quantum h hu hw σ a =
    ((building h hu hw N).filling (writeBoard h hu hw σ):ℝ) - Fintype.card (Sites s r N)/2 := by
  have hs : Fintype.card (Sites s r N) =
      ∑ a, Fintype.card ((building h hu hw N).piece a).X := by
    let D := building h hu hw N
    rw [← Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective),Fintype.card_sigma]
  rw [hs,Layout.filling]
  simp only [quantum,Finset.sum_sub_distrib,Nat.cast_sum,Finset.sum_div]

theorem on_tree (σ : Board s r N) (o : Point N) (b : Bool) :
    quantum h hu hw σ (treePlace s r o b) = Coupled.coord (armCoord b (forestState σ o)) := by
  have he := number_value (count_width (Arm d) s r) (armCoord b (forestState σ o))
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,sub_zero] at hr
  change ((numbers (count_width (Arm d) s r) (armCoord b (forestState σ o))).val:ℝ) -
    Fintype.card (Wood d s r)/2 = _
  change (2:ℝ) * ((numbers (count_width (Arm d) s r) (armCoord b (forestState σ o))).val:ℝ) -
    Fintype.card (Wood d s r) = 2 * Coupled.coord (armCoord b (forestState σ o)) at hr
  linarith

theorem on_dimer (σ : Board s r N) (o : Point N) (e : Duo d s r) :
    quantum h hu hw σ (.inr (.inl e),o) = 0 := by
  change (↑(1:ℕ) : ℝ) - Fintype.card Bool/2 = 0
  norm_num

theorem on_single (σ : Board s r N) (o : Point N) (i : Rack d s r) (l : Bin i) :
    quantum h hu hw σ (lonePlace o l.val) =
    (if l ∈ trayState σ o i then 1 else 0 : ℝ) - 1/2 := by
  unfold quantum
  rw [write_atom h hu hw σ o i l]
  change ((Atom.asBit _).val:ℝ) - Fintype.card Unit/2 = _
  by_cases hl : l ∈ trayState σ o i <;> simp [Atom.asBit,Atom.mark,hl]

end Atlas

end Exciton
