module

public import Exciton.GaugeBook
public import Exciton.SpinBell

/-! An isolated marked total-charge current has zero linear response, including all internal hops. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}

omit [DecidableEq ι] in
theorem Generator.isolated {D : Layout T Z U} (h : D.Generator G V D.raiser)
    (hA : 𝒜 ⊆ ℰ) (hn : (reach (root o) (loop G) ℰ).card < depth o.1)
    (δ : ι → ℝ) (M : Mat (Fock Z)) (τ t : ℝ) :
    D.response G V (jab G V D.localQ δ) M τ t o 𝒜 = 0 := by
  by_cases ho : o ∈ 𝒜
  swap
  · exact D.response_dead ho
  let S := reach (root o) (loop G) ℰ
  have hf : ∀ a ∈ slit S 0, Commute ((1 : T → ℂ) a • D.raiser a) M := by
    simp [S,short_slit hn]
  have hw := (h.stitch hA hf).stationary τ t (h.on_play hA o)
      (poke G (jab G V (fun a => (D.raiser a)ᴴ) δ) (mask 𝒜) o)
  rw [response]
  refine Eq.trans (congrArg _ ?_) hw
  ext1 j
  rw [poke,poke,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases ha : feed G (fun a => mask 𝒜 (j,a)) i = 0
  · rw [ha,zero_smul,zero_smul]
  by_cases he : (j,G.l i) = o
  swap
  · simp [note,he]
  have hm : G.l i ∈ slit S j.succ :=
    (slit_edge hA o ha).1.mpr (by rw [he]; exact root_mem (hA ho) (loop G))
  rw [note,note,ite_eq_left he,ite_eq_left he,jab,jab,map_smul]
  have hc := D.bridge_spin _ _ _ hm
  change _ = feed G (fun a => mask 𝒜 (j,a)) i • (δ i : ℂ) • bracket (bridge D.raiser 1 S j.succ)
    ((D.raiser (G.l i))ᴴ * V i - V i * (D.raiser (G.l i))ᴴ)
  rw [map_sub,bracket_mul,bracket_mul,hc,h.on_link hA o ha,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add]
  rfl

end Layout


end Embed

end Exciton
