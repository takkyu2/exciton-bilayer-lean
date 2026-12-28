module

public import Exciton.ScreenReal

/-! Reality on every real slice before either pair-number extraction or difference-angle averaging. -/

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
variable {θ : BlockId s r N → ℂ} {L : ℕ}
    {C : Point N → Option Letter} {β τ₀ a : ℝ} {M : Mat (Fock (Sites s r N))}
    {H : Mat (Board s r N)} {δ : BayPair h hu hw N → ℝ}

theorem inter_meter (κ : ℝ) (θ : Point N → ℂ) :
    interchange (Sites s r N) (fullMeter h hu hw κ θ) = fullMeter h hu hw κ θ := by
  have hh (o : Point N) :
      interchange (Sites s r N) (lenses h hu hw κ θ o) = lenses h hu hw κ θ o := by
    rw [lenses,lens,map_add,map_one,treeEmbed,Layout.inter_pair]
  have hl := reports_lens h hu hw κ θ
  exact noncommProd_induction univ (lenses h hu hw κ θ) (fun _ _ _ _ ho => hl.apart ho)
    (fun x => interchange (Sites s r N) x = x)
    (fun _ _ h k => by rw [map_mul,h,k]) (map_one _) fun o _ => hh o

theorem read_real (β v κ : ℝ) (m : ℕ) {θ : Point N → ℂ} (hr : ∀ o, (θ o).im = 0)
    (u : ℝ) {ψ : ℂ} (hψ : ψ.im = 0) :
    (readSource h hu hw ρ β v κ m θ (noneAt N) u ψ).im = 0 := by
  rw [read_tag,reading,word_blank,Matrix.mul_one]
  exact (building h hu hw N).heat_real (assign h hu hw N) (routes h hu hw N)
    (cellAngle h hu hw N ρ) β v (full_meter_real h hu hw κ hr)
      (inter_meter h hu hw κ θ) m u hψ

theorem micro_real (β v κ : ℝ) (m : ℕ) {θ : Point N → ℂ} (hr : ∀ o, (θ o).im = 0) :
    (microSector h hu hw ρ β v κ m θ (noneAt N)).im = 0 := by
  let D := building h hu hw N
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  have hH := (exp_positive (D.thermal_adj (bundle_adj (assign h hu hw N) (routes h hu hw N)
    (cellAngle h hu hw N ρ)) β v)).isHermitian
  have he := D.thermal_keep (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
    β v m
  rw [microSector,reading,word_blank,Matrix.mul_one,← Complex.conj_eq_iff_im,← Complex.star_def,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    (section_cut _ m m).1,hH.eq,(full_meter_real h hu hw κ hr).eq,← he.exp_left.eq,
    Matrix.trace_mul_comm]

end Atlas

end Exciton
