module

public import Exciton.ReservoirHeats

/-! The tilt theorem for the actual finite spectra, with only cardinality conditions on the components. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {X E : T → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (E i)]
    {V ω δ η g : ℝ} (α β : ∀ i, E i → X i)

def components (b : ℝ) := fun i => piece (α i) (β i) b
def sizes (X : T → Type) [∀ i, Fintype (X i)] := fun i => (Fintype.card (X i):ℝ)

structure Geometry (X E : T → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (E i)]
    (n : ℕ) (V ω K L : ℝ) : Prop where
  volume : 0 < V
  interior : 0 < ω
  narrow : ω ≤ 1/2
  ratio : (1-ω)*V ≤ population (sizes X)
  total : population (sizes X) ≤ V
  degree : ∀ i, Fintype.card (E i) ≤ 3*Fintype.card (X i)
  bounded : ∀ i, sizes X i ≤ L
  size : 1 ≤ L
  width : (n:ℝ)^2 ≤ K*V

namespace Geometry
variable (h : Geometry X E n V ω K L)
include h

theorem realize (hb : 1 ≤ b) (hu : b ≤ B) (g : ℝ) :
    Cell (tower n g) (components α β b) (sizes X) b B n V ω K L :=
  ⟨h.volume,h.interior,h.narrow,hb,hu,h.ratio,h.total,
    ⟨fun i => block (α i) (β i) hb (h.degree i),h.bounded⟩,
    h.size,tower_bound n g,tower_balanced ..,h.width⟩

theorem tuned (hb : 1 ≤ b) (hu : b ≤ B) (g : ℝ)
    (hd : 0 < δ) (ht : δ ≤ η) (he : η ≤ 1-2*ω) :
    ∃ F ∈ Set.Icc (cold B K L δ) (hot ω),
      expected (tower n g) (components α β b) (b*F) = η*V/2 ∧
      ∀ F', expected (tower n g) (components α β b) (b*F') = η*V/2 → F'=F :=
  (h.realize α β hb hu g).field_exists hd ht he

end Geometry

end Reservoir

end Exciton
