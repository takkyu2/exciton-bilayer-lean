module

public import Exciton.CoupledMist

/-! First prescribe an error tolerance, then choose the spin width independently of the number of insertions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

open Filter Topology
variable {c₀ c₁ d : ℝ}

theorem mist_limit (hc : 0 < c₀) (c₁ d : ℝ) : Tendsto (fun n : ℕ => mist n c₀ c₁ d) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (Real.tendsto_sqrt_atTop.comp hn).const_mul_atTop hc
  have hf : Tendsto (fun n : ℕ => fraction n c₀) atTop (𝓝 0) := by
    simpa only [fraction,zero_add,Function.comp_def] using
      (hs.const_div_atTop (4:ℝ)).add (hn.const_div_atTop (2:ℝ))
  have ht := ((hn.const_div_atTop (1:ℝ)).add (hf.const_mul 2).sqrt).const_mul (4+c₁)
  have he := ((hf.const_mul (2+256/d^2)).sqrt).const_mul 4
  simpa only [mist,mul_zero,Real.sqrt_zero,zero_add] using ht.add he

def Accurate (n : ℕ) (v g ε : ℝ) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : List ι), Whole l →
  ∀ (x : ι → Letter) (τ : ι → ℝ), Times τ →
  ∀ (K : Mat (Pair n)), Commute (mag n) K → ∀ z : ℂ, |z.im| ≤ 1 →
  ‖(K * rotor n (factor n v) z * string n v g (factor n v) x l (fun i => (τ i:ℂ))).trace -
      phase z (degreeOf x) * (gainOf v (factor n v) x • (exp (gas n v g) * K).trace)‖ ≤
    (exp (gas n v g)).trace.re * (‖K‖ * (6144^(Fintype.card ι) * ε))

theorem accurate (hc : 0 < c₀) (c₁ d : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v g : ℝ, Window n v g c₀ c₁ d → Accurate n v g ε := by
  filter_upwards [(mist_limit hc c₁ d).eventually (gt_mem_nhds
    (show 0 < ε/4496 by positivity))] with n hn v g w
  intro ι _ _ l hl x τ ht K hk z hz
  have hh : mist n c₀ c₁ d < ε/4496 := hn
  have hp := w.zone.gas_positive
  apply (w.zone.angular hl x ht hk hz).trans
  rw [mul_comm (4496:ℝ),mul_assoc (6144 ^ _)]
  gcongr
  linarith [w.small]

end Coupled

end Exciton
