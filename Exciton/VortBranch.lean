module

public import Exciton.VortLattice

/-! An actual branch obtained from the fusion algorithm obeys the uniform centered-loss inequality. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

variable {c : Row F → Point N} {e : Row F → Edges N}

variable {J : Type} [Fintype J] {a : ι}

open Real


open Glaze

variable {φ : Wind N → ℝ} {α : ℝ}

def branch (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N)) (e : Row F → Edges N)
    (T : Tail L J) (l : List (Wind N)) (φ : Wind N → ℝ) :=
  fullMass l φ (shifts A Λ F e) (fees F) (lattice A Λ (T.field A Λ)) T.fee

theorem Ready.loss (h : Ready B D R F L) (hc : Cold B D R Λ) (hb : broad N)
    (hs : Suite A Λ a F c e) (T : Tail L J)
    (hφ : MildField φ α) (he : α ≤ 1/64) (hev : ∀ p, φ (-p) = φ p) :
    ∃ l, Patch A univ l ∧
      (∀ p, Admissible A c (genAt F) p → Summable (branch A Λ F e T l φ p)) ∧
      ∀ p, Admissible A c (genAt F) p → ‖whole A N p‖ ≤ 1/4 →
        (∑' z, branch A Λ F e T l φ p z) + (∑' z, branch A Λ F e T l φ (-p) z) ≤
          (2-‖whole A N p‖^2/8) * ∑' z, branch A Λ F e T l φ 0 z :=
  hs.waves.loss (symmetric_shifts ..) hφ he hev (T.gap h hs.waves.coef hc hb) T.small
    (T.admissible h hc hs)

end Exciton.Boreas.Vortex
