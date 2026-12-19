import ZephyrShearRun261
import ZephyrShearFlip261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Shear
variable (h:Shear p d s w)
include h
def pull (_:Shear p d s w) (u:ℝ→ℝ) (y:ℝ):=s/w*u (y/w)
theorem pull_rate (u v:ℝ→ℝ) (hy:0<y)
    (hv:∀{x},0<x→HasDerivAt u (v x/x) x):
    HasDerivAt (h.pull u) (h.pull v y/y) y:=by
  have he:=((hv (div_pos hy h.width)).comp y ((hasDerivAt_id' y).div_const w)).const_mul (s/w)
  convert he using 1 <;> first | rfl | (unfold pull;field_simp [h.width.ne',hy.ne'])
theorem pull_bound (u:ℝ→ℝ) (hv:∃C,0<C ∧∀y,0<y→|u y|≤C):
    ∃C,0<C ∧∀y,0<y→|h.pull u y|≤C:=by
  obtain ⟨C,hC,hv⟩:=hv
  have hp:=div_pos h.pos h.width
  refine ⟨s/w*C,mul_pos hp hC,?_⟩
  intro y hy
  rw [pull,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hv _ (div_pos hy h.width)) hp.le
theorem pull_limit (u:ℝ→ℝ) (a:ℝ) (hu:Tendsto u atTop (𝓝 a)):
    Tendsto (h.pull u) atTop (𝓝 (s/w*a)):=by
  exact tendsto_const_nhds.mul (hu.comp (tendsto_id.atTop_div_const h.width))
theorem mul_div (y:ℝ):w*(y/w)=y:=by field_simp [h.width.ne']
theorem active (u:Flight d) (hy:0<y):0<Flight.run p (h.pull u.tangent y) y:=by
  have hr:=h.run (u.tangent (y/w)) (y/w)
  rw [h.mul_div] at hr
  rw [pull,hr]
  exact mul_pos (mul_pos h.pos h.width) (u.run_pos (div_pos hy h.width))
def tent (hs:w<s) (u:Flight d):Tent p:=by
  have hu:=u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
  refine ⟨h.sun,_,h.lesser _ hu.2.2.1 hu.2.1,h.pull u.tangent,h.pull u.ratioTerm,
    fun hy=>h.pull_rate _ _ hy u.tangent_rate,h.pull_bound _ u.tangent_bound,h.pull_bound _ u.ratio_bound,
    h.pull_limit _ _ u.end_high,by simpa only [mul_zero] using h.pull_limit _ 0 u.ratioTerm_high,?_⟩
  intro y hy
  have he:=h.response (u.tangent (y/w)) (y/w)
  have hr:=h.run (u.tangent (y/w)) (y/w)
  rw [h.mul_div] at he hr
  have hp:=u.run_pos (div_pos hy h.width)
  have hm:u.ratioTerm (y/w)*Flight.run d (u.tangent (y/w)) (y/w)=res d (u.tangent (y/w)) (y/w):=div_mul_cancel₀ _ hp.ne'
  rw [←hm] at he
  unfold pull
  rw [hr]
  have hh:0<s/w-1:=sub_pos.mpr ((one_lt_div h.width).mpr hs)
  have hf:=mul_pos (mul_pos (mul_pos hh h.pos) h.width) hp
  rw [show s/w*u.ratioTerm (y/w)*(s*w*Flight.run d (u.tangent (y/w)) (y/w))=
    s^2*(u.ratioTerm (y/w)*Flight.run d (u.tangent (y/w)) (y/w)) by field_simp [h.width.ne'],←he]
  exact lt_add_of_pos_right _ hf
theorem slopes (a:Bay p m) (hs:w<s) (u:Flight d):0<a.tent (h.tent hs u):=by
  apply (a.tent_at _ 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨a.upper,?_⟩
  rw [Tent.span_run,←evalu,a.zero,Prod.snd_zero,sub_zero]
  exact h.active u a.upper
end Shear

end Zephyr
end Chambers.Ascend.Dune
