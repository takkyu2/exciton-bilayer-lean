module

public import Exciton.VortArray

/-! A centered difference bound with every combination of the site labels included. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}

variable (d : Palette N U D R)

open Glaze
variable {A : ι → ℝ} {Λ α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem readout_slope (f g : Raw N → ℝ) (c : ℝ) (L : List (Packet N)) (v) :
    readout L (fun x => c*f x - g x) v = c*readout L f v - readout L g v := by
  induction L generalizing v with
  | nil => rfl
  | cons P L ih => simp only [readout,triSum,ih]; ring

def drawIntegrand (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N) :=
  d.value (orbitTest A Λ (shell φ) p)

theorem Palette.fall (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : MildField φ α) (he : α ≤ 1/64)
    (hev : ∀ p, φ (-p) = φ p) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : Summable (drawIntegrand d A Λ φ 0)) (hu : Summable (drawIntegrand d A Λ φ p))
    (hv : Summable (drawIntegrand d A Λ φ (-p))) :
    (∑' a, drawIntegrand d A Λ φ p a) + (∑' a, drawIntegrand d A Λ φ (-p) a) ≤
      (2-‖whole A N p‖^2/8) * ∑' a, drawIntegrand d A Λ φ 0 a := by
  refine d.compare (B:=B) ?_ hz hu hv
  intro L hg hl
  rw [readout_slope,readout_add,sub_nonneg]
  exact mixture_fall hd ha hc hb hw
    (decompose ha.dim hc.start (last_covers N) hg hl) hφ he hev hp hn

end Exciton.Boreas.Vortex
